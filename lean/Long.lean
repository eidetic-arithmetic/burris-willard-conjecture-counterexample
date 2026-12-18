-- [WITNESS-CHECK] [FIDELITY-FINITE-SHADOW] Lean 4.19.0 with Std. See README.md for scope.
import Short

/- A combination of 144 inputs which commutes with every specified
   unary map and fails to preserve the binary test. -/
namespace MissingRow
open Place
open Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def Active (f : I → D) (x : I → X) : Prop := ∃ d : D, ∀ j, x j = dat (f j + d)

def hx (x : I → X) : X :=
  if Active row x then 1 else if Active col x then 2 else 0

theorem rotated {f : I → D} {x : I → X} (a : D)
    (v : Active f x) : Active f (fun i => shift a (x i)) := by
  have assoc : ∀ b c d : D, b + c + d = b + (c + d) := by decide
  obtain ⟨d,hd⟩ := v
  refine ⟨d+a, fun i => ?_⟩
  simp only [hd, shift_data, assoc]

theorem rotate_iff (a : D) (f : I → D) (x : I → X) :
    Active f (fun i => shift a (x i)) ↔ Active f x := by
  constructor
  · intro v
    simpa only [inv_shift] using rotated (neg a) v
  · exact rotated a

theorem hx_shift (a : D) (x : I → X) :
    hx (fun i => shift a (x i)) = shift a (hx x) := by
  have fixed : ∀ a : D, shift a 1 = 1 ∧ shift a 2 = 2 ∧ shift a 0 = 0 := by decide
  simp only [hx, rotate_iff]
  split
  · exact (fixed a).1.symm
  split
  · exact (fixed a).2.1.symm
  · exact (fixed a).2.2.symm

theorem special (x : I → X) : hx x = 0 ∨ hx x = 1 ∨ hx x = 2 := by
  unfold hx
  split <;> simp_all
  split <;> simp_all

theorem hx_absorb (x : I → X) (j : I) (e : x j = 0) : hx x = 0 := by
  have nonzero : ∀ d : D, (0 : X) ≠ dat d := by decide
  have no : ∀ f, ¬ Active f x := by
    rintro f ⟨d, hd⟩
    exact nonzero _ (e.symm.trans (hd j))
  simp only [hx, if_neg (no row), if_neg (no col)]

theorem hx_left (x : I → X) (e : hx x = 1) : Active row x := by
  unfold hx at e
  split at e
  · assumption
  split at e <;> contradiction

theorem hx_right (x : I → X) (e : hx x = 2) : Active col x := by
  unfold hx at e
  split at e
  · contradiction
  split at e
  · assumption
  · contradiction

theorem no_joint {x y : I → X} (avoid : ∀ j, ¬ (x j = dat 0 ∧ y j = dat 0)) :
    Active row x → Active col y → False := by
  rintro ⟨d,hd⟩ ⟨e,he⟩
  have minus : ∀ a : D, neg a + a = 0 := by decide
  apply avoid (cell (neg d) (neg e))
  rw [hd, he, row_cell, col_cell, minus, minus]
  exact ⟨rfl,rfl⟩

def CanLeft (w : I → W) := ∃ x : I → X, (∀ j, entry false (w j) (x j)) ∧ Active row x

def hw (w : I → W) : W :=
  if ∃ j, w j = 0 then 0 else if CanLeft w then 4 else 2

theorem hw_top (w : I → W) : top (hw w) = 0 := by
  unfold hw
  split
  · rfl
  split <;> rfl

theorem hw_absorb (w : I → W) (j : I) (e : w j = 0) : hw w = 0 := by
  exact if_pos ⟨j,e⟩

theorem respects_entry (b : Bool) (w : I → W) (x : I → X)
    (ok : ∀ j, entry b (w j) (x j)) : entry b (hw w) (hx x) := by
  have base : ∀ b x, entry b 0 x → x = 0 := by decide
  have four : ∀ b x, (x = 0 ∨ x = 1 ∨ x = 2) →
      (b = true → x ≠ 2) → entry b 4 x := by decide
  have two : ∀ b x, (x = 0 ∨ x = 1 ∨ x = 2) →
      (b = false → x ≠ 1) → entry b 2 x := by decide
  unfold hw
  split
  · rename_i e
    obtain ⟨j,hj⟩ := e
    have ox := ok j
    rw [hj] at ox
    rw [hx_absorb x j (base _ _ ox)]
    cases b <;> rfl
  split
  · rename_i yes
    apply four b _ (special x)
    rintro rfl e
    obtain ⟨u,hu,active⟩ := yes
    exact no_joint (fun j => (safety _ _ _ (hu j) (ok j)).2) active (hx_right x e)
  · rename_i no
    apply two b _ (special x)
    rintro rfl e
    exact no ⟨x,ok,hx_left _ e⟩

def he (b : Bool) (a : I → E) : E :=
  edge b (hw (fun i => box b (a i))) (hx (fun i => value b (a i)))

theorem he_proj (b : Bool) (a : I → E) :
    box b (he b a) = hw (fun i => box b (a i)) ∧
    value b (he b a) = hx (fun i => value b (a i)) := by
  exact edge_ok b _ _ (respects_entry b _ _ (fun i => incidence b (a i)))

theorem he_absorb (b : Bool) (a : I → E) (j : I) (e : a j = 0) : he b a = 0 := by
  have b0 := (base_edge b).2.1
  have x0 := (base_edge b).2.2
  have w0 := hw_absorb (fun i => box b (a i)) j (by simp only [e, b0])
  have v0 := hx_absorb (fun i => value b (a i)) j (by simp only [e, x0])
  unfold he
  rw [w0, v0]
  exact (base_edge b).1


/- Assemble the five sorted operations into one function on K. -/
def result : (s : Place) → (I → El s) → El s
  | data => hx
  | answer => fun _ => 0
  | boxes => hw
  | inc b => he b

theorem absorb (s : Place) (x : I → El s) (i : I) (e : x i = 0) : result s x = 0 := by
  cases s with
  | data => exact hx_absorb x i e
  | answer => rfl
  | boxes => exact hw_absorb x i e
  | inc b => exact he_absorb b x i e

theorem joint (v : I → K) : ∃ y : K, ∀ s : Place,
    read s y = result s (fun i => read s (v i)) := by
  by_cases nonzero : ∃ s, result s (fun i => read s (v i)) ≠ 0
  · obtain ⟨s, hs⟩ := nonzero
    refine ⟨put s (result s (fun i => read s (v i))), fun t => ?_⟩
    by_cases eqst : t = s
    · subst t
      exact read_put s _
    rw [read_other eqst]
    rcases disjoint t s eqst (v 0) with zero | zero
    · exact (absorb t _ 0 zero).symm
    · exact False.elim (hs (absorb s _ 0 zero))
  · refine ⟨0, fun t => ?_⟩
    rw [read_zero]
    exact (Classical.byContradiction fun bad => nonzero ⟨t,bad⟩).symm

def H (v : I → K) : K := choose (joint v)

theorem proj (s : Place) (v : I → K) :
    read s (H v) = result s (fun i => read s (v i)) := (choose_spec (joint v)) s

theorem read_unique (s : Place) : ∀ z : K, read s z ≠ 0 → put s (read s z) = z := by
  cases s with
  | inc b => cases b <;> decide
  | _ => decide

theorem zero_by_read : ∀ z : K, read data z = 0 → read answer z = 0 →
    read boxes z = 0 → read (inc false) z = 0 → read (inc true) z = 0 → z = 0 :=
  by decide

theorem same_read (x y : K) (e : ∀ s, read s x = read s y) : x = y := by
  by_cases hx0 : ∃ s, read s x ≠ 0
  · obtain ⟨s,hx0⟩ := hx0
    have hy0 : read s y ≠ 0 := by rw [← e s]; exact hx0
    exact (read_unique s x hx0).symm.trans
      ((congrArg (put s) (e s)).trans (read_unique s y hy0))
  · have x0 : ∀ s, read s x = 0 := fun s =>
      Classical.byContradiction fun ne => hx0 ⟨s,ne⟩
    have y0 : ∀ s, read s y = 0 := fun s => (e s).symm.trans (x0 s)
    exact (zero_by_read x (x0 _) (x0 _) (x0 _) (x0 _) (x0 _)).trans
          (zero_by_read y (y0 _) (y0 _) (y0 _) (y0 _) (y0 _)).symm

theorem on_sort (s : Place) (x : I → El s) :
    H (fun i => put s (x i)) = put s (result s x) := by
  apply same_read
  intro t
  rw [proj]
  by_cases eqst : t = s
  · subst t
    simp only [read_put]
  · rw [read_other eqst]
    exact absorb t _ 0 (read_other eqst _)

theorem lifting (s t : Place) (f : El s → El t)
    (ok : ∀ x, result t (fun i => f (x i)) = f (result s x))
    (a : I → K) : H (fun i => wire s t f (a i)) = wire s t f (H a) := by
  unfold wire
  rw [on_sort, proj]
  exact congrArg (put t) (ok _)

theorem H_central : Central H := by
  intro u rule
  cases rule with
  | retract s => exact lifting s s id (fun _ => rfl)
  | rotate d => exact lifting data data (shift d) (hx_shift d)
  | label => exact lifting boxes answer top (fun w => (hw_top w).symm)
  | toBox b => exact lifting (inc b) boxes (box b) (fun e => (he_proj b e).1.symm)
  | toX b => exact lifting (inc b) data (value b) (fun e => (he_proj b e).2.symm)


theorem rows_active (f : I → D) : Active f (fun i => dat (f i)) := by
  have zero : ∀ d : D, d + 0 = d := by decide
  refine ⟨0, fun i => ?_⟩
  rw [zero]

theorem hx_row : hx (fun i => dat (row i)) = 1 := if_pos (rows_active row)

theorem hx_col : hx (fun i => dat (col i)) = 2 := by
  have nope : ¬ Active row (fun i => dat (col i)) := by
    rintro ⟨d,hd⟩
    have a := hd (cell 0 0)
    have b := hd (cell 0 1)
    simp only [row_cell, col_cell] at a b
    exact (by decide : dat 0 ≠ dat 1) (a.trans b.symm)
  simp only [hx, if_neg nope, if_pos (rows_active col)]

theorem H_fails : ¬ Pass H := by
  intro h
  have e := h (fun i => put data (dat (row i))) (fun i => put data (dat (col i)))
  unfold g at e
  rw [on_sort, on_sort, on_sort] at e
  simp only [result, hx_row, hx_col, read_put] at e
  exact (by decide : put answer 0 ≠ put answer (test 1 2)) e

end
end MissingRow
