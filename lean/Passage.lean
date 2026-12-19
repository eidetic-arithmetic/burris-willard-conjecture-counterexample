import Carrier
import Short

/- The only lemma reused from the 135-point construction is a counting
   lemma on ordinary lists of natural numbers. -/
namespace Compact
set_option maxRecDepth 4096

def cell (a b : D) : I := ⟨6*a.val+b.val, by omega⟩
def row (j : I) : D := ⟨j.val/6, by omega⟩
def col (j : I) : D := ⟨j.val%6, by omega⟩
theorem row_cell : ∀ a b, row (cell a b) = a := by decide
theorem col_cell : ∀ a b, col (cell a b) = b := by decide

def number (x y : X) : Nat := 6*(x.val-2)+(y.val-2)

theorem number_cell : ∀ j : I, number (dat (row j)) (dat (col j)) = j.val := by
  decide

theorem hole {n : Nat} (hn : n < 36) (x y : Fin n → X) :
    ∃ a b : D, ∀ i, ¬ (x i = dat a ∧ y i = dat b) := by
  apply Classical.byContradiction
  intro fail
  let t := List.ofFn (fun i => number (x i) (y i))
  have full : ∀ u, u ∈ List.range 36 → u ∈ t := by
    intro u hu
    let j : I := ⟨u, List.mem_range.mp hu⟩
    have occurs : ∃ i, x i = dat (row j) ∧ y i = dat (col j) := by
      exact Classical.byContradiction fun no =>
        fail ⟨row j, col j, fun i e => no ⟨i,e⟩⟩
    obtain ⟨i, hi, hj⟩ := occurs
    apply List.mem_ofFn.mpr
    refine ⟨i, ?_⟩
    simpa only [hi, hj] using number_cell j
  have h := MissingRow.cover_count _ _ List.nodup_range full
  simp only [List.length_range, t, List.length_ofFn] at h
  exact Nat.not_le_of_gt hn h

variable {n : Nat} {h : (Fin n → K) → K}

def combine (h : (Fin n → K) → K) (s : Bool) (x : Fin n → X) : X :=
  sample s (h (fun j => letter s (x j)))

theorem closed (ch : Central h) (s : Bool) (x : Fin n → X) :
    h (fun j => letter s (x j)) = letter s (combine h s x) := by
  simpa only [combine, sample_letter, shift_zero] using
    ch _ (Rule.rotate s 0) (fun j => letter s (x j))

theorem restrict (ch : Central h) (s : Bool) (a : Fin n → K) :
    combine h s (fun j => sample s (a j)) = sample s (h a) := by
  have u := congrArg (sample s) (ch _ (Rule.rotate s 0) a)
  simpa only [combine, sample_letter, shift_zero] using u

theorem rotate (ch : Central h) (s : Bool) (d : D) (x : Fin n → X) :
    combine h s (fun j => shift d (x j)) = shift d (combine h s x) := by
  have u := congrArg (sample s) (ch _ (Rule.rotate s d) (fun j => letter s (x j)))
  simpa only [combine, sample_letter] using u

def labels (h : (Fin n → K) → K) (w : Fin n → W) : W :=
  box false (read false (h (fun i => name (w i))))

theorem common_label (ch : Central h) (s : Bool) (a : Fin n → K) :
    labels h (fun j => box s (read s (a j))) = box s (read s (h a)) := by
  unfold labels
  rw [ch _ (Rule.toBox s) a]
  simp only [name, read_put, box_code]

theorem stays (ch : Central h) (s : Bool) (w : Fin n → W) (x : Fin n → X)
    (hw : ∀ j, entry s (w j) (x j)) :
    entry s (labels h w) (combine h s x) := by
  let a := fun j => put s (edge s (w j) (x j))
  have ew : (fun j => box s (read s (a j))) = w := by
    funext j
    simp only [a, read_put, (edge_ok s _ _ (hw j)).1]
  have ex : (fun j => sample s (a j)) = x := by
    funext j
    simp only [sample, a, read_put, (edge_ok s _ _ (hw j)).2]
  have bw := common_label ch s a
  have vx := restrict ch s a
  rw [ew] at bw
  rw [ex] at vx
  rw [bw, vx]
  exact incidence _ _

theorem label_top (ch : Central h) (w : Fin n → W) :
    combine h false (fun i => top (w i)) = top (labels h w) := by
  have p := congrArg (sample false) (ch _ Rule.label (fun i => name (w i)))
  simp only [sample_letter] at p
  simpa only [combine, labels, name, read_put, box_code] using p

theorem avoids (ch : Central h) (x y : Fin n → X)
    (avoid : ∀ j, ¬ (x j = dat 0 ∧ y j = dat 0)) :
    combine h false (fun j => test (x j) (y j)) =
    test (combine h false x) (combine h true y) := by
  let w := fun j => pick (x j) (y j)
  have l : ∀ j, entry false (w j) (x j) := fun j => (pick_ok _ _ (avoid j)).1
  have r : ∀ j, entry true (w j) (y j) := fun j => (pick_ok _ _ (avoid j)).2
  have rows : (fun j => test (x j) (y j)) = (fun j => top (w j)) :=
    funext fun j => (safety _ _ _ (l j) (r j)).1.symm
  rw [rows, label_top ch]
  exact (safety _ _ _ (stays ch false w x l) (stays ch true w y r)).1

theorem sorted_pass (ch : Central h) (hn : n < 36) (x y : Fin n → X) :
    combine h false (fun j => test (x j) (y j)) =
    test (combine h false x) (combine h true y) := by
  obtain ⟨d,e,miss⟩ := hole hn x y
  have empty : ∀ j, ¬ (shift (neg d) (x j) = dat 0 ∧ shift (neg e) (y j) = dat 0) :=
    fun j bad => miss j ⟨(shift_hole _ _).mp bad.1, (shift_hole _ _).mp bad.2⟩
  have p := avoids ch (fun i => shift (neg d) (x i)) (fun i => shift (neg e) (y i)) empty
  rw [rotate ch false (neg d) x, rotate ch true (neg e) y] at p
  simpa only [shift_test] using p

theorem all_short (hn : n < 36) (ch : Central h) : Pass h := by
  intro a b
  let x := fun i => sample false (a i)
  let y := fun i => sample true (b i)
  have e := closed ch false (fun j => test (x j) (y j))
  rw [sorted_pass ch hn x y] at e
  unfold x y at e
  rw [restrict ch, restrict ch] at e
  exact e

end Compact
