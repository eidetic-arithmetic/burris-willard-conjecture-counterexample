import SquareTables

/- Every operation in the centralizer with fewer than 144 inputs
   preserves the proposed binary test. -/
namespace MissingRow
open Place
set_option maxRecDepth 4096

theorem cover_count (s t : List Nat) (distinct : s.Nodup)
    (cover : ∀ a, a ∈ s → a ∈ t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons a l ih =>
    obtain ⟨notin, nd⟩ := List.nodup_cons.mp distinct
    have occurs : a ∈ t := cover a (by simp)
    have c : ∀ b, b ∈ l → b ∈ t.erase a := by
      intro b hb
      have diff : b ≠ a := fun he => notin (he ▸ hb)
      exact (List.mem_erase_of_ne diff).mpr (cover b (by simp [hb]))
    have h := ih (t.erase a) nd c
    rw [List.length_erase_of_mem occurs] at h
    have : t.length > 0 := List.length_pos_of_mem occurs
    simp only [List.length_cons]
    omega

def cell (a b : D) : I := ⟨12*a.val+b.val, by omega⟩
def row (j : I) : D := ⟨j.val/12, by omega⟩
def col (j : I) : D := ⟨j.val%12, by omega⟩
theorem row_cell : ∀ a b, row (cell a b) = a := by decide
theorem col_cell : ∀ a b, col (cell a b) = b := by decide

def number (x y : X) : Nat := 12*(x.val-3)+(y.val-3)

theorem number_cell : ∀ j : I, number (dat (row j)) (dat (col j)) = j.val := by
  decide

theorem hole {n : Nat} (hn : n < 144) (x y : Fin n → X) :
    ∃ a b : D, ∀ i, ¬ (x i = dat a ∧ y i = dat b) := by
  apply Classical.byContradiction
  intro fail
  let t := List.ofFn (fun i => number (x i) (y i))
  have full : ∀ u, u ∈ List.range 144 → u ∈ t := by
    intro u hu
    let j : I := ⟨u, List.mem_range.mp hu⟩
    have occurs : ∃ i, x i = dat (row j) ∧ y i = dat (col j) := by
      exact Classical.byContradiction fun no =>
        fail ⟨row j, col j, fun i e => no ⟨i,e⟩⟩
    obtain ⟨i, hi, hj⟩ := occurs
    apply List.mem_ofFn.mpr
    refine ⟨i, ?_⟩
    simpa only [hi, hj] using number_cell j
  have h := cover_count _ _ List.nodup_range full
  simp only [List.length_range, t, List.length_ofFn] at h
  exact Nat.not_le_of_gt hn h

variable {n : Nat} {h : (Fin n → K) → K}

def combine (h : (Fin n → K) → K) (s : Place) (x : Fin n → El s) : El s :=
  read s (h (fun j => put s (x j)))

theorem transfer (ch : Central h) {s t} {f : El s → El t} (hf : Rule (wire s t f))
    (x : Fin n → El s) :
    combine h t (fun i => f (x i)) = f (combine h s x) := by
  have := congrArg (read t) (ch _ hf (fun i => put s (x i)))
  simpa only [wire, combine, read_put] using this

theorem restrict (ch : Central h) (s : Place) (a : Fin n → K) :
    combine h s (fun i => read s (a i)) = read s (h a) := by
  have := congrArg (read s) (ch _ (Rule.retract s) a)
  simpa only [wire, combine, id_eq, read_put] using this

theorem closed (ch : Central h) (s : Place) (a : Fin n → El s) :
    h (fun i => put s (a i)) = put s (combine h s a) := by
  simpa only [wire, combine, id_eq, read_put] using
    ch _ (Rule.retract s) (fun i => put s (a i))

theorem stays (ch : Central h) (b : Bool) (w : Fin n → W) (x : Fin n → X)
    (hw : ∀ j, entry b (w j) (x j)) :
    entry b (combine h boxes w) (combine h data x) := by
  let a : Fin n → E := fun j => edge b (w j) (x j)
  have hw' : (fun j => box b (a j)) = w :=
    funext fun j => (edge_ok b _ _ (hw j)).1
  have hx' : (fun j => value b (a j)) = x :=
    funext fun j => (edge_ok b _ _ (hw j)).2
  have rw0 := transfer ch (Rule.toBox b) a
  have rx0 := transfer ch (Rule.toX b) a
  rw [hw'] at rw0
  rw [hx'] at rx0
  rw [rw0, rx0]
  exact incidence _ _

theorem avoids (ch : Central h) (x y : Fin n → X)
    (avoid : ∀ j, ¬ (x j = dat 0 ∧ y j = dat 0)) :
    combine h answer (fun j => test (x j) (y j)) =
    test (combine h data x) (combine h data y) := by
  let w := fun j => pick (x j) (y j)
  have l : ∀ j, entry false (w j) (x j) := fun j => (pick_ok _ _ (avoid j)).1
  have r : ∀ j, entry true (w j) (y j) := fun j => (pick_ok _ _ (avoid j)).2
  have rows : (fun j => test (x j) (y j)) = (fun j => top (w j)) :=
    funext fun j => (safety _ _ _ (l j) (r j)).1.symm
  rw [rows, transfer ch Rule.label w]
  exact (safety _ _ _ (stays ch false w x l) (stays ch true w y r)).1


theorem sorted_pass (ch : Central h) (hn : n < 144) (x y : Fin n → X) :
    combine h answer (fun j => test (x j) (y j)) =
    test (combine h data x) (combine h data y) := by
  obtain ⟨d,e,miss⟩ := hole hn x y
  have empty : ∀ j, ¬ (shift (neg d) (x j) = dat 0 ∧ shift (neg e) (y j) = dat 0) :=
    fun j bad => miss j ⟨(shift_hole _ _).mp bad.1, (shift_hole _ _).mp bad.2⟩
  have fix := avoids ch (fun i => shift (neg d) (x i)) (fun i => shift (neg e) (y i)) empty
  rw [transfer ch (Rule.rotate (neg d)) x, transfer ch (Rule.rotate (neg e)) y] at fix
  have rows : (fun j => test (shift (neg d) (x j)) (shift (neg e) (y j))) =
      (fun j => test (x j) (y j)) := funext fun j => shift_test _ _ _ _
  exact (congrArg (combine h answer) rows.symm).trans
    (fix.trans (shift_test (neg d) (neg e) (combine h data x) (combine h data y)))

theorem all_short (hn : n < 144) (ch : Central h) : Pass h := by
  intro a b
  let x := fun i => read data (a i)
  let y := fun i => read data (b i)
  have e := closed ch answer (fun j => test (x j) (y j))
  rw [sorted_pass ch hn x y] at e
  unfold x y at e
  rw [restrict ch, restrict ch] at e
  exact e

end MissingRow
