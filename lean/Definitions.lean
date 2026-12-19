import Conclusion

/- An explicit primitive positive argument on the 33-element set.
   Variables can repeat. Slot zero is the output of a graph or the new
   witness in an existential quantifier. -/
namespace Compact
abbrev Rel (n : Nat) := (Fin n → K) → Prop
def head {n : Nat} (x : K) (a : Fin n → K) : Fin (n+1) → K :=
  Fin.cases (motive := fun _ => K) x a

def graph {n : Nat} (f : Op n) : Rel (n+1) :=
  fun x => f (fun i => x i.succ) = x 0

inductive PP (S : Family) : (n : Nat) → Rel n → Prop where
  | truth {n} : PP S n (fun _ => True)
  | eqn {n} (i j : Fin n) : PP S n (fun x => x i = x j)
  | atom {n r} {f : Op r} (hf : S r f) (p : Fin r → Fin n) (q : Fin n) :
      PP S n (fun x => f (fun j => x (p j)) = x q)
  | conj {n} {P Q : Rel n} : PP S n P → PP S n Q → PP S n (fun x => P x ∧ Q x)
  | ex {n} {P : Rel (n+1)} : PP S (n+1) P → PP S n (fun x => ∃ w, P (head w x))

def Preserves {m n : Nat} (h : Op m) (P : Rel n) :=
  ∀ a : Fin m → Fin n → K, (∀ i, P (a i)) → P (fun j => h (fun i => a i j))

theorem pp_preserved {S : Family} {m n : Nat} {h : Op m} (hh : star S m h)
    {P : Rel n} (pr : PP S n P) : Preserves h P := by
  induction pr with
  | truth => exact fun _ _ => trivial
  | eqn i j =>
    intro a ok
    exact congrArg h (funext ok)
  | @atom n r f hf p q =>
    intro a ok
    exact (hh.2 r f hf (fun i j => a i (p j))).symm.trans (congrArg h (funext ok))
  | conj _ _ hp hq =>
    intro a ok
    exact ⟨hp a (fun i => (ok i).1), hq a (fun i => (ok i).2)⟩
  | @ex n P _ ih =>
    intro a ok
    let w := fun i => Classical.choose (ok i)
    have hw := ih (fun i => head (w i) (a i)) (fun i => Classical.choose_spec (ok i))
    refine ⟨h w, ?_⟩
    have e : (fun j => h (fun i => head (w i) (a i) j)) =
        head (h w) (fun j => h (fun i => a i j)) := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [e] at hw
    exact hw

theorem pp_commute {S : Family} {m n : Nat} {h : Op m} {f : Op n}
    (hh : star S m h) (pr : PP S (n+1) (graph f)) : Commute h f := by
  intro a
  have e := pp_preserved hh pr (fun i => head (f (a i)) (a i)) (fun _ => rfl)
  exact e.symm

def PPClosed (S : Family) := ∀ n, 0 < n → ∀ f : Op n, PP S (n+1) (graph f) → S n f

theorem star_closed (S : Family) (pos : ∀ n f, S n f → 0 < n) : PPClosed (star S) := by
  intro n hn f pf
  refine ⟨hn, ?_⟩
  intro m h hs
  have hh : star (star S) m h :=
    ⟨pos m h hs, fun _ _ hu => symmetry (hu.2 _ _ hs)⟩
  exact symmetry (pp_commute hh pf)

theorem not_pp {k : Nat} (lt : k < 36) : ¬ PP (through k F) 37 (graph H) := by
  intro pr
  exact obstruction.2 (symmetry (pp_commute (binary_short lt) pr))

/-- A pp-closed family of positive-arity operations contains a 36-ary
    member whose graph has no pp definition from the part through 33. -/
theorem burris_willard :
    PPClosed F ∧ F 36 H ∧ ¬ PP (through 33 F) 37 (graph H) := by
  refine ⟨star_closed Generators ?_, obstruction.1, not_pp (by decide)⟩
  intro n f hf
  cases hf
  decide

inductive WithTest : (n : Nat) → Op n → Prop where
  | old {n f} : Generators n f → WithTest n f
  | extra : WithTest 2 binary

theorem agree_through_35 :
    through 35 (star WithTest) = through 35 F ∧ star WithTest ≠ F := by
  constructor
  · funext n f
    apply propext
    constructor
    · rintro ⟨lim,hn,good⟩
      exact ⟨lim,hn,fun m u hu => good m u (.old hu)⟩
    · rintro ⟨lim,hf⟩
      refine ⟨lim,hf.1,?_⟩
      intro m u hu
      cases hu with
      | old hg => exact hf.2 _ _ hg
      | extra => exact symmetry ((binary_short (k := 35) (by decide)).2 n f ⟨lim,hf⟩)
  · intro eq
    have h : star WithTest 36 H := eq.symm ▸ obstruction.1
    exact obstruction.2 (h.2 2 binary .extra)

/- Projections and all positive-arity substitutions. -/
def IsClone (S : Family) : Prop :=
  (∀ n, ∀ i : Fin n, S n (fun x => x i)) ∧
  (∀ m n, 0 < n → ∀ f : Op m, S m f →
    ∀ u : Fin m → Op n, (∀ i, S n (u i)) → S n (fun x => f (fun i => u i x)))

theorem star_clone (S : Family) : IsClone (star S) := by
  constructor
  · intro n i
    exact ⟨Nat.zero_lt_of_lt i.isLt, fun _ _ _ _ => rfl⟩
  · intro m n hn f hf u hu
    refine ⟨hn, ?_⟩
    intro r g hg a
    have e : (fun i => u i (fun j => g (a j))) =
        (fun i => g (fun j => u i (fun k => a k j))) :=
      funext fun i => (hu i).2 r g hg a
    exact (congrArg f e).trans (hf.2 r g hg (fun i j => u i (fun k => a k j)))

/-- Two distinct primitive positive clones agree in every arity
    through 35. This also rules out iterative pp generation through 33. -/
theorem two_clones :
    IsClone F ∧ PPClosed F ∧ IsClone (star WithTest) ∧ PPClosed (star WithTest) ∧
    through 35 (star WithTest) = through 35 F ∧ star WithTest ≠ F := by
  refine ⟨star_clone _, burris_willard.1, star_clone _, star_closed _ ?_, agree_through_35⟩
  intro n f hf
  cases hf with
  | old h => cases h; decide
  | extra => decide

end Compact
