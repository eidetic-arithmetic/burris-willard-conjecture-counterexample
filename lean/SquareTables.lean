-- [WITNESS-CHECK] [FIDELITY-FINITE-SHADOW] Lean 4.19.0 with Std. See README.md for scope.
/-
  The square with one missing row, for m = 12.
  Lean 4.19.0, standard library only.
  Run    python3 verify.py
  No decision procedure depending on compiled-code trust is used.
-/
import Std

namespace MissingRow

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev K := Fin 135
abbrev D := Fin 12
abbrev X := Fin 15
abbrev T := Fin 2
abbrev W := Fin 6
abbrev E := Fin 58
abbrev I := Fin 144

/- The common point is 0. Within X, the two distinguished points are
   1 and 2. Data d = 0,...,11 are represented by 3 + d. -/
def dat (d : D) : X := ⟨3 + d.val, by omega⟩

def test (x y : X) : T := if x = 1 ∧ y = 2 then 1 else 0

def neg (d : D) : D := 0 - d

def shift (d : D) (x : X) : X :=
  if x.val < 3 then x else dat (Fin.ofNat' 12 ((x.val - 3) + d.val))

theorem shift_test (d e : D) (x y : X) :
    test (shift d x) (shift e y) = test x y := by
  have z : ∀ (s : D) (v : X), (shift s v = 1 ↔ v = 1) ∧
                              (shift s v = 2 ↔ v = 2) := by decide
  simp only [test, (z d x).1, (z e y).2]

theorem shift_hole : ∀ (d : D) (x : X), shift (neg d) x = dat 0 ↔ x = dat d :=
  by decide

theorem shift_data : ∀ (d e : D), shift d (dat e) = dat (e + d) :=
  by decide

theorem inv_shift : ∀ (d : D) (x : X), shift (neg d) (shift d x) = x :=
  by decide

/- W = 0 is the base box. W = 1 gives the unique true row. For the other
   boxes, 2,3 forbid the distinguished letter on the left, 4,5 on the right.
   Also 2,4 forbid zero data on the left, 3,5 on the right.
   false denotes the left and true denotes the right incidence. -/
def top (w : W) : T := if w = 1 then 1 else 0

def entry (b : Bool) (w : W) (x : X) : Bool :=
  if w = 0 then x == 0
  else if w = 1 then x == (if b then 2 else 1)
  else if b then (!(w == 4 || w == 5) || x != 2) &&
                   (!(w == 3 || w == 5) || x != dat 0)
       else (!(w == 2 || w == 3) || x != 1) &&
            (!(w == 2 || w == 4) || x != dat 0)

theorem safety : ∀ w x y, entry false w x → entry true w y →
    top w = test x y ∧ ¬ (x = dat 0 ∧ y = dat 0) := by decide

def pick (x y : X) : W :=
  if x = 1 ∧ y = 2 then 1
  else if x ≠ 1 then (if x ≠ dat 0 then 2 else 3)
  else if x ≠ dat 0 then 4 else 5

theorem pick_ok : ∀ x y, ¬ (x = dat 0 ∧ y = dat 0) →
    entry false (pick x y) x ∧ entry true (pick x y) y := by decide

/- Explicit coordinates on the 58 incidences. The right incidence has
   the same indexing with the sides exchanged. -/
def turnW (b : Bool) (w : W) : W :=
  if b && w.val ≥ 2 then Fin.ofNat' 6 (7 - w.val) else w

def turnX (b : Bool) (x : X) : X :=
  if b then if x = 1 then 2 else if x = 2 then 1 else x else x

def box (b : Bool) (e : E) : W :=
  turnW b (if e.val < 1 then 0 else if e.val < 2 then 1
    else if e.val < 15 then 2 else if e.val < 29 then 3
    else if e.val < 43 then 4 else 5)

def value (b : Bool) (e : E) : X :=
  turnX b (Fin.ofNat' 15 (
    let a := e.val
    if a < 1 then 0 else if a < 2 then 1
    else if a < 15 then (if a = 2 then 0 else if a = 3 then 2 else a)
    else if a < 29 then (if a = 15 then 0 else a-14)
    else if a < 43 then (if a < 32 then a-29 else a-28)
    else a-43))

def edge (b : Bool) (w : W) (x : X) : E :=
  Fin.ofNat' 58 (
    let i := (turnW b w).val
    let u := (turnX b x).val
    if i < 2 then i else if i = 2 then (if u = 0 then 2 else if u = 2 then 3 else u)
    else if i = 3 then (if u = 0 then 15 else u+14)
    else if i = 4 then (if u < 3 then u+29 else u+28)
    else u+43)

theorem edge_ok : ∀ b w x, entry b w x →
    box b (edge b w x) = w ∧ value b (edge b w x) = x := by decide

theorem incidence : ∀ b e, entry b (box b e) (value b e) := by decide

theorem base_edge : ∀ b, edge b 0 0 = 0 ∧ box b 0 = 0 ∧ value b 0 = 0 := by decide

/- The five sorts meet only at 0 in the same carrier K. -/
inductive Place where
  | data | answer | boxes | inc (side : Bool)
  deriving DecidableEq

open Place

def lastIdx : Place → Nat
  | data => 14
  | answer => 1
  | boxes => 5
  | inc _ => 57

def start : Place → Nat
  | data => 0
  | answer => 14
  | boxes => 15
  | inc false => 20
  | inc true => 77

abbrev El (s : Place) := Fin (lastIdx s + 1)

def put (s : Place) (z : El s) : K :=
  if z.val = 0 then 0 else Fin.ofNat' 135 (z.val + start s)

def read (s : Place) (z : K) : El s :=
  if z.val - start s ≤ lastIdx s then Fin.ofNat' _ (z.val - start s) else 0

@[simp] theorem read_put (s : Place) : ∀ z, read s (put s z) = z := by
  cases s with
  | inc b => cases b <;> decide
  | _ => decide

@[simp] theorem read_zero (s : Place) : read s 0 = 0 := by
  cases s with
  | inc b => cases b <;> decide
  | _ => decide

@[simp] theorem put_zero (s : Place) : put s 0 = 0 := by rfl

theorem disjoint (s t : Place) (ne : s ≠ t) :
    ∀ z, read s z = 0 ∨ read t z = 0 := by
  cases s <;> cases t <;>
    repeat' first | contradiction | (rename_i b; cases b)
  all_goals decide

theorem read_other {s t : Place} (ne : s ≠ t) (z : El t) :
    read s (put t z) = 0 := by
  rcases disjoint s t ne (put t z) with h | h
  · exact h
  · rw [read_put] at h
    rw [h, put_zero, read_zero]

def wire (s t : Place) (f : El s → El t) (v : K) : K := put t (f (read s v))

inductive Rule : (K → K) → Prop where
  | retract (s) : Rule (wire s s id)
  | rotate (d) : Rule (wire data data (shift d))
  | label : Rule (wire boxes answer top)
  | toBox (b) : Rule (wire (inc b) boxes (box b))
  | toX (b) : Rule (wire (inc b) data (value b))

def g (x y : K) : K := put answer (test (read data x) (read data y))

def Central {n : Nat} (h : (Fin n → K) → K) : Prop :=
  ∀ u, Rule u → ∀ a, h (fun j => u (a j)) = u (h a)

def Pass {n : Nat} (h : (Fin n → K) → K) : Prop :=
  ∀ a b, h (fun j => g (a j) (b j)) = g (h a) (h b)

end MissingRow
