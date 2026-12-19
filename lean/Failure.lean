import Passage

/- The 36-place witness. An active list is a translated coordinate
   projection on the entire grid. No enumeration of operations is used. -/
namespace Compact
open Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def coord (s : Bool) := if s then col else row
def Active (s : Bool) (x : I → X) : Prop := ∃ d : D, ∀ j, x j = dat (coord s j + d)
def hx (s : Bool) (x : I → X) : X := if Active s x then 1 else 0

theorem rotated {s : Bool} {x : I → X} (a : D)
    (v : Active s x) : Active s (fun i => shift a (x i)) := by
  have assoc : ∀ b c d : D, b + c + d = b + (c + d) := by decide
  obtain ⟨d,hd⟩ := v
  refine ⟨d+a, fun i => ?_⟩
  simp only [hd, shift_data, assoc]

theorem rotate_iff (a : D) (s : Bool) (x : I → X) :
    Active s (fun i => shift a (x i)) ↔ Active s x := by
  constructor
  · intro v
    simpa only [inv_shift] using rotated (neg a) v
  · exact rotated a

theorem hx_shift (s : Bool) (a : D) (x : I → X) :
    hx s (fun i => shift a (x i)) = shift a (hx s x) := by
  simp only [hx, rotate_iff]
  split <;> rfl

theorem special (s : Bool) (x : I → X) : hx s x = 0 ∨ hx s x = 1 := by
  unfold hx
  split <;> simp

theorem hx_absorb (s : Bool) (x : I → X) (j : I) (e : x j = 0) : hx s x = 0 := by
  apply ite_eq_right
  rintro ⟨d, hd⟩
  exact (by decide : ∀ d : D, (0 : X) ≠ dat d) _ (e.symm.trans (hd j))

theorem hx_active {s : Bool} {x : I → X} (e : hx s x = 1) : Active s x := by
  unfold hx at e
  split at e
  · assumption
  · contradiction

theorem no_joint {x y : I → X} (avoid : ∀ j, ¬ (x j = dat 0 ∧ y j = dat 0)) :
    Active false x → Active true y → False := by
  rintro ⟨d,hd⟩ ⟨e,he⟩
  have minus : ∀ a : D, neg a + a = 0 := by decide
  apply avoid (cell (neg d) (neg e))
  simp only [hd, he, coord, Bool.false_eq_true, ↓reduceIte, row_cell, col_cell, minus]
  exact ⟨trivial, trivial⟩

def CanLeft (w : I → W) := ∃ x : I → X, (∀ j, entry false (w j) (x j)) ∧ Active false x
def hw (w : I → W) : W := if (∃ j, w j = 0) ∨ CanLeft w then 0 else 1

theorem hw_top (w : I → W) : top (hw w) = 0 := by
  unfold hw
  split <;> rfl

theorem hw_absorb (w : I → W) (j : I) (e : w j = 0) : hw w = 0 :=
  ite_eq_left (Or.inl ⟨j,e⟩)

theorem respects_entry (s : Bool) (w : I → W) (x : I → X)
    (ok : ∀ j, entry s (w j) (x j)) : entry s (hw w) (hx s x) := by
  have z : ∀ s x, (x = 0 ∨ x = 1) →
      (s = true → x ≠ 1) → entry s 0 x := by decide
  have y : ∀ s x, (x = 0 ∨ x = 1) →
      (s = false → x ≠ 1) → entry s 1 x := by decide
  unfold hw
  split
  · rename_i yes
    apply z s _ (special s x)
    rintro rfl e
    rcases yes with ⟨j,hj⟩ | ⟨u,hu,active⟩
    · have oj := ok j
      rw [hj] at oj
      have base : ∀ t, entry true 0 t → t = 0 := by decide
      rw [hx_absorb true x j (base _ oj)] at e
      contradiction
    · exact no_joint (fun j => (safety _ _ _ (hu j) (ok j)).2) active (hx_active e)
  · rename_i no
    apply y s _ (special s x)
    rintro rfl e
    exact no (Or.inr ⟨x,ok,hx_active e⟩)

def he (s : Bool) (a : I → E) : E :=
  edge s (hw (fun i => box s (a i))) (hx s (fun i => value (a i)))

theorem he_proj (s : Bool) (a : I → E) :
    box s (he s a) = hw (fun i => box s (a i)) ∧
    value (he s a) = hx s (fun i => value (a i)) := by
  exact edge_ok s _ _ (respects_entry s _ _ (fun i => incidence s (a i)))

theorem he_absorb (s : Bool) (a : I → E) (j : I) (e : a j = 0) : he s a = 0 := by
  have w0 := hw_absorb (fun i => box s (a i)) j (by rw [e]; rfl)
  have v0 := hx_absorb s (fun i => value (a i)) j (by rw [e]; rfl)
  unfold he
  rw [w0, v0]
  cases s <;> rfl

/- There is a unique result with the two prescribed retractions.
   A base letter forces the base on each side. -/
theorem joint (v : I → K) : ∃ y : K, ∀ s : Bool,
    read s y = he s (fun i => read s (v i)) := by
  by_cases nonzero : ∃ s, he s (fun i => read s (v i)) ≠ 0
  · obtain ⟨s, hs⟩ := nonzero
    refine ⟨put s (he s (fun i => read s (v i))), fun t => ?_⟩
    by_cases eqst : t = s
    · subst t
      exact read_put s _
    rw [read_other eqst]
    rcases disjoint t s eqst (v 0) with zero | zero
    · exact (he_absorb t _ 0 zero).symm
    · exact False.elim (hs (he_absorb s _ 0 zero))
  · refine ⟨0, fun t => ?_⟩
    rw [read_zero]
    exact (Classical.byContradiction fun bad => nonzero ⟨t,bad⟩).symm

def H (v : I → K) : K := choose (joint v)

theorem proj (s : Bool) (v : I → K) :
    read s (H v) = he s (fun i => read s (v i)) := (choose_spec (joint v)) s

theorem on_sort (s : Bool) (a : I → E) :
    H (fun i => put s (a i)) = put s (he s a) := by
  apply same_read
  intro t
  rw [proj]
  by_cases eqst : t = s
  · subst t
    simp only [read_put]
  · rw [read_other eqst]
    exact he_absorb t _ 0 (read_other eqst _)

theorem rows_active (s : Bool) : Active s (fun i => dat (coord s i)) := by
  have zero : ∀ d : D, d + 0 = d := by decide
  refine ⟨0, fun i => ?_⟩
  rw [zero]

theorem covers {s : Bool} {x : I → X} (h : Active s x) (d : D) :
    ∃ j, x j = dat d := by
  have subadd : ∀ b c : D, b - c + c = b := by decide
  obtain ⟨a,ha⟩ := h
  refine ⟨cell (d-a) (d-a), ?_⟩
  rw [ha]
  cases s <;> simp only [coord, Bool.false_eq_true, ↓reduceIte, row_cell, col_cell, subadd]

theorem left_section (x : I → X) : hw (fun i => box false (sec false (x i))) = 0 := by
  have z : ∀ x, box false (sec false x) ≠ 0 → box false (sec false x) = 3 := by decide
  have admits : ∀ d, entry false 3 (dat d) := by decide
  apply ite_eq_left
  by_cases h : ∃ i, box false (sec false (x i)) = 0
  · exact Or.inl h
  · refine Or.inr ⟨_, ?_, rows_active false⟩
    intro j
    change entry false (box false (sec false (x j))) (dat (coord false j))
    rw [z _ (fun e => h ⟨j,e⟩)]
    exact admits _

theorem right_section (x : I → X) : hw (fun i => box true (sec true (x i))) = 1 := by
  have z : ∀ x, box true (sec true x) ≠ 0 := by decide
  have excludes : ∀ x, ¬ entry false (box true (sec true x)) (dat 0) := by decide
  apply ite_eq_right
  rintro (⟨j,hj⟩ | ⟨a,ha,active⟩)
  · exact z _ hj
  · obtain ⟨j,hj⟩ := covers active 0
    have e := ha j
    rw [hj] at e
    exact excludes _ e

theorem he_sec (s : Bool) (x : I → X) : he s (fun i => sec s (x i)) = sec s (hx s x) := by
  have edges : ∀ s x, (x = 0 ∨ x = 1) →
      edge s (if s then 1 else 0) x = sec s x := by decide
  simp only [he, value_sec]
  cases s
  · rw [left_section]
    exact edges false _ (special false x)
  · rw [right_section]
    exact edges true _ (special true x)

theorem he_code (w : I → W) : he false (fun i => code (w i)) = code (hw w) := by
  have no : ¬ Active false (fun i => value (code (w i))) := by
    intro h
    obtain ⟨j,hj⟩ := covers h 1
    exact (by decide : ∀ a, value (code a) ≠ dat 1) (w j) hj
  simp only [he, box_code, hx, ite_eq_right no]
  unfold hw
  split <;> rfl

theorem hx_top (w : I → W) : hx false (fun i => top (w i)) = top (hw w) := by
  rw [hw_top]
  apply ite_eq_right
  intro h
  obtain ⟨j,hj⟩ := covers h 0
  exact (by decide : ∀ a, top a ≠ dat 0) (w j) hj

theorem on_letter (s : Bool) (x : I → X) :
    H (fun i => letter s (x i)) = letter s (hx s x) := by
  unfold letter
  rw [on_sort, he_sec]

theorem on_name (w : I → W) : H (fun i => name (w i)) = name (hw w) := by
  unfold name
  rw [on_sort, he_code]

theorem H_central : Central H := by
  intro u rule a
  cases rule with
  | retract s => simp only [on_sort, proj]
  | rotate s d =>
    rw [on_letter, hx_shift]
    simp only [sample, proj, (he_proj _ _).2]
  | toBox s =>
    simp only [on_name, proj, (he_proj _ _).1]
  | label =>
    simp only [on_letter, hx_top, proj, (he_proj _ _).1]

theorem H_fails : ¬ Pass H := by
  intro h
  let x := fun i => dat (coord false i)
  let y := fun i => dat (coord true i)
  have e := h (fun i => letter false (x i)) (fun i => letter true (y i))
  have hx1 : hx false x = 1 := ite_eq_left (rows_active false)
  have hy1 : hx true y = 1 := ite_eq_left (rows_active true)
  have off : ∀ a b, test (dat a) (dat b) = 0 := by decide
  unfold g at e
  rw [on_letter, on_letter, on_letter] at e
  simp only [hx1, hy1, sample_letter] at e
  rw [hx_absorb false _ 0 (off _ _)] at e
  exact (by decide : letter false 0 ≠ letter false (test 1 1)) e

end
end Compact
