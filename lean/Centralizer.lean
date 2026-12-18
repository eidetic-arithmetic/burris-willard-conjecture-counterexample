-- [WITNESS-CHECK] [FIDELITY-FINITE-SHADOW] Lean 4.19.0 with Std. See README.md for scope.
import Long

/- The centralizer statement, with arity recorded and nullaries excluded.
   Build from clean sources with the commands in README.md. -/
namespace MissingRow

abbrev Op (n : Nat) := (Fin n → K) → K
abbrev Family := (n : Nat) → Op n → Prop

def Commute {m n : Nat} (f : Op m) (h : Op n) : Prop :=
  ∀ a : Fin m → Fin n → K,
    f (fun i => h (a i)) = h (fun j => f (fun i => a i j))

theorem symmetry {m n : Nat} {f : Op m} {h : Op n} (e : Commute f h) :
    Commute h f := fun a => (e (fun i j => a j i)).symm

def star (S : Family) : Family :=
  fun n f => 0 < n ∧ ∀ m h, S m h → Commute f h

def through (k : Nat) (S : Family) : Family :=
  fun n f => n ≤ k ∧ S n f

def unary (u : K → K) : Op 1 := fun a => u (a 0)

inductive Generators : (n : Nat) → Op n → Prop where
  | basic (u : K → K) : Rule u → Generators 1 (unary u)

abbrev F := star Generators

def binary : Op 2 := fun a => g (a 0) (a 1)

theorem full {n : Nat} {h : Op n} : F n h ↔ 0 < n ∧ Central h := by
  constructor
  · rintro ⟨hn, hh⟩
    refine ⟨hn, ?_⟩
    intro u hu a
    exact hh 1 _ (.basic u hu) (fun i _ => a i)
  · rintro ⟨hn, hh⟩
    refine ⟨hn, ?_⟩
    intro m f hf a
    cases hf with
    | basic u hu => exact hh u hu (fun i => a i 0)

theorem pass_iff {n : Nat} {h : Op n} : Pass h ↔ Commute h binary := by
  constructor
  · intro hp a
    exact hp (fun i => a i 0) (fun i => a i 1)
  · intro hp x y
    exact hp (fun i j => if j = 0 then x i else y i)

theorem fixed : star (star F) = F := by
  funext n h
  apply propext
  constructor
  · rintro ⟨hn, hh⟩
    refine ⟨hn, ?_⟩
    intro m u hu
    apply hh m u
    refine ⟨?_, ?_⟩
    · cases hu
      decide
    · intro r f hf
      exact symmetry (hf.2 m u hu)
  · intro hf
    refine ⟨hf.1, ?_⟩
    intro m u hu
    exact symmetry (hu.2 n h hf)

theorem binary_short {k : Nat} (lt : k < 144) :
    star (through k F) 2 binary := by
  refine ⟨by decide, ?_⟩
  rintro m p ⟨hm, hp⟩
  exact symmetry (pass_iff.mp (all_short (Nat.lt_of_le_of_lt hm lt) (full.mp hp).2))

theorem obstruction : F 144 H ∧ ¬ Commute H binary :=
  ⟨full.mpr ⟨by decide, H_central⟩, fun e => H_fails (pass_iff.mpr e)⟩

theorem strict {k : Nat} (lt : k < 144) :
    ¬ star (star (through k F)) 144 H := by
  intro h
  exact obstruction.2 (h.2 2 binary (binary_short lt))

/-- On Fin 135, a centralizer of unary operations is not generated under
    double centralization by its part of arity up to the carrier size. -/
theorem counterexample :
    (∀ n u, Generators n u → n = 1) ∧
    F = star Generators ∧ star (star F) = F ∧
    star (through 143 F) 2 binary ∧ F 144 H ∧ ¬ Commute H binary ∧
    star (star (through 135 F)) ≠ F := by
  refine ⟨?_, rfl, fixed, binary_short (by decide), obstruction.1, obstruction.2, ?_⟩
  · intro n u hu
    cases hu
    rfl
  · intro e
    have no := strict (k := 135) (by decide)
    rw [e] at no
    exact no obstruction.1

#print axioms counterexample

end MissingRow
