import Std

/- A second, independent set of tables for the 33-point construction.
   false is left, true is right. The two incidence sets share only point 0. -/
namespace Compact
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev K := Fin 33
abbrev E := Fin 17
abbrev W := Fin 5
abbrev X := Fin 8
abbrev D := Fin 6
abbrev I := Fin 36

/- X has bottom 0, signal 1, and six data letters starting at 2. -/
def dat (d : D) : X := ⟨d.val + 2, by omega⟩
def test (x y : X) : X := if x = 1 ∧ y = 1 then 1 else 0
def neg (d : D) : D := 0 - d
def shift (d : D) (x : X) : X :=
  if x.val < 2 then x else dat (Fin.ofNat 6 ((x.val - 2) + d.val))

theorem shift_test : ∀ (d e : D) (x y : X),
    test (shift d x) (shift e y) = test x y := by decide
theorem shift_hole : ∀ (d : D) (x : X), shift (neg d) x = dat 0 ↔ x = dat d :=
  by decide
theorem shift_data : ∀ (d e : D), shift d (dat e) = dat (e + d) := by decide
theorem inv_shift : ∀ (d : D) (x : X), shift (neg d) (shift d x) = x := by decide
@[simp] theorem shift_zero : ∀ x, shift 0 x = x := by decide

/- W is Z, Y, T, P, Q in that order. -/
def top (w : W) : X := if w = 2 then 1 else 0

def entry (s : Bool) (w : W) (x : X) : Bool :=
  if w = 0 then x == 0 || (!s && x == 1)
  else if w = 1 then x == 0 || (s && x == 1)
  else if w = 2 then x == 1
  else if (w == 3) != s then x.val ≥ 2 else x != dat 0

theorem safety : ∀ w x y, entry false w x → entry true w y →
    top w = test x y ∧ ¬ (x = dat 0 ∧ y = dat 0) := by decide

def pick (x y : X) : W :=
  if x.val ≥ 2 ∧ y ≠ dat 0 then 3
  else if y.val ≥ 2 ∧ x ≠ dat 0 then 4
  else if x = 1 ∧ y = 1 then 2 else if x = 1 then 0 else 1

theorem pick_ok : ∀ x y, ¬ (x = dat 0 ∧ y = dat 0) →
    entry false (pick x y) x ∧ entry true (pick x y) y := by decide

/- E indices 0..3 encode the small boxes. The remaining 13 incidences
   range over the data, then all letters except the data letter zero. -/
def box (s : Bool) (e : E) : W :=
  if e = 0 then 0 else if e = 1 then 1
  else if e = 2 then (if s then 1 else 0)
  else if e = 3 then 2 else if (decide (e.val < 10)) = s then 4 else 3

def value (e : E) : X :=
  Fin.ofNat 8 (if e.val < 2 then 0 else if e.val < 4 then 1
    else if e.val < 10 then e.val - 2
    else if e.val < 12 then e.val - 10 else e.val - 9)

def edge (s : Bool) (w : W) (x : X) : E :=
  Fin.ofNat 17 (if w.val < 2 then (if x = 0 then w.val else 2)
    else if w = 2 then 3 else if (w == 3) != s then x.val + 2
    else if x.val < 2 then x.val + 10 else x.val + 9)

theorem edge_ok : ∀ s w x, entry s w x →
    box s (edge s w x) = w ∧ value (edge s w x) = x := by decide
theorem incidence : ∀ s e, entry s (box s e) (value e) := by decide
theorem edge_inverse : ∀ s e, edge s (box s e) (value e) = e := by decide

def put (s : Bool) (e : E) : K :=
  if e = 0 then 0 else Fin.ofNat 33 (e.val + if s then 16 else 0)
def read (s : Bool) (k : K) : E :=
  if s then Fin.ofNat 17 (k.val - 16) else if k.val ≤ 16 then Fin.ofNat 17 k.val else 0

@[simp] theorem read_put : ∀ s e, read s (put s e) = e := by decide
@[simp] theorem read_zero : ∀ s, read s 0 = 0 := by decide
@[simp] theorem put_zero : ∀ s, put s 0 = 0 := by decide
theorem disjoint : ∀ s t, s ≠ t → ∀ z, read s z = 0 ∨ read t z = 0 := by decide
theorem read_other : ∀ {s t}, s ≠ t → ∀ e, read s (put t e) = 0 := by decide
theorem same_read : ∀ x y, (∀ s, read s x = read s y) → x = y := by decide

/- The value and label sections use points already in the incidence sets. -/
def sec (s : Bool) (x : X) : E :=
  if x = 0 then (if s then 1 else 0) else if x = 1 then 2 else Fin.ofNat 17 (x.val + 2)
def code (w : W) : E :=
  if w = 0 then 0 else if w = 1 then 1 else if w = 2 then 3 else if w = 3 then 4 else 10
@[simp] theorem value_sec : ∀ s x, value (sec s x) = x := by decide
@[simp] theorem box_code : ∀ w, box false (code w) = w := by decide
def letter (s : Bool) (x : X) := put s (sec s x)
def name (w : W) := put false (code w)
def sample (s : Bool) (z : K) := value (read s z)
@[simp] theorem sample_letter (s x) : sample s (letter s x) = x := by
  simp only [sample, letter, read_put, value_sec]

inductive Rule : (K → K) → Prop where
  | retract (s) : Rule (fun z => put s (read s z))
  | rotate (s d) : Rule (fun z => letter s (shift d (sample s z)))
  | toBox (s) : Rule (fun z => name (box s (read s z)))
  | label : Rule (fun z => letter false (top (box false (read false z))))

def g (x y : K) : K := letter false (test (sample false x) (sample true y))
def Central {n : Nat} (h : (Fin n → K) → K) : Prop :=
  ∀ u, Rule u → ∀ a, h (fun j => u (a j)) = u (h a)
def Pass {n : Nat} (h : (Fin n → K) → K) : Prop :=
  ∀ a b, h (fun j => g (a j) (b j)) = g (h a) (h b)

end Compact
