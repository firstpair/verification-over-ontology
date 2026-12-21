/-
  Verification over Ontology | Lean 4.37.1, no external packages.

  One fixed cap, one authoritative total, natural-number amounts in a single
  unit. Each request runs on the preceding result. There are no external writes.
  A rejected request leaves the total alone. Zero is a legal no-op.
-/
namespace Budget

def step (cap used amount : Nat) : Nat :=
  if used + amount ≤ cap then used + amount else used

theorem fits (cap used amount : Nat) (h : used + amount ≤ cap) :
    step cap used amount = used + amount := by
  exact ite_eq_left h

theorem exceeds (cap used amount : Nat) (h : cap < used + amount) :
    step cap used amount = used := by
  exact ite_eq_right (Nat.not_le_of_lt h)

theorem step_safe (cap used amount : Nat) (h : used ≤ cap) :
    step cap used amount ≤ cap := by
  unfold step
  split
  · assumption
  · exact h

def run (cap used : Nat) : List Nat → Nat
  | [] => used
  | x :: xs => run cap (step cap used x) xs

theorem run_safe (cap used : Nat) (xs : List Nat) (h : used ≤ cap) :
    run cap used xs ≤ cap := by
  induction xs generalizing used with
  | nil => exact h
  | cons x xs ih => exact ih _ (step_safe cap used x h)

-- Whole dollars in the examples. These equalities compute by reduction.
example : run 10000 0 [6000, 5000] = 6000 := rfl
example : run 10000 0 [5000, 6000] = 5000 := rfl
example : run 10000 0 [6000, 4000] = 10000 := rfl
example : run 10000 0 [6000, 5000, 4000] = 10000 := rfl
-- Two independent decisions on the same starting state can overcommit.
example : step 10000 0 6000 + step 10000 0 5000 = 11000 := rfl

#print axioms fits
#print axioms exceeds
#print axioms run_safe

end Budget
