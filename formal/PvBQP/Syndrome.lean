import Mathlib

/-! M2. Evaluate a product of local weights against any function of the
joint syndrome. The final function can include a constraint and a phase. -/
namespace PvBQP.Syndrome
open Finset

variable {S X K : Type} [AddCommGroup S] [Fintype S] [Fintype X] [CommSemiring K]

structure Block (S X K : Type) where
  report : X → S
  weight : X → K

/-- Sum over the full assignment tree, in block order. -/
def direct : List (Block S X K) → (S → K) → K
  | [], v => v 0
  | b :: bs, v => ∑ x, b.weight x * direct bs (fun s => v (s + b.report x))

def update (t : S → K) (b : Block S X K) (s : S) : K :=
  ∑ x, b.weight x * t (s - b.report x)

def pair (t v : S → K) : K := ∑ s, t s * v s

theorem step (t v : S → K) (b : Block S X K) :
    pair (update t b) v = ∑ x, b.weight x * pair t (fun s => v (s + b.report x)) := by
  unfold pair update
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let f : S → K := fun s => b.weight x * t (s - b.report x) * v s
  have h := Equiv.sum_comp (Equiv.addRight (b.report x)) f
  simpa [f, mul_assoc] using h.symm

theorem invariant (bs : List (Block S X K)) (t v : S → K) :
    pair (bs.foldr (fun b a => update a b) t) v =
      ∑ s, t s * direct bs (fun u => v (s + u)) := by
  induction bs generalizing v with
  | nil => simp [direct,pair]
  | cons b bs ih =>
    rw [List.foldr_cons,step]
    simp only [ih, direct, mul_sum, add_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
    rw [mul_left_comm]

theorem exact_sum [DecidableEq S] (bs : List (Block S X K)) (v : S → K) :
    pair (bs.foldr (fun b a => update a b) (fun s => if s = 0 then 1 else 0)) v =
      direct bs v := by
  rw [invariant]
  simp [ite_mul]

omit [AddCommGroup S] in
/-- One multiply-add per letter and syndrome for each block and conditioning.
Zero padding allows unequal alphabet sizes. -/
theorem updates (n k r d l a : ℕ) (used : d ≤ 2*k*r) (phase : l ≤ 2*r)
    (capacity : Fintype.card S ≤ 2^(l+a)) :
    2^d * (n * (Fintype.card S * Fintype.card X)) ≤
      2^(2*k*r+2*r+a) * (n * Fintype.card X) := by
  calc
    _ = (2^d * Fintype.card S) * (n * Fintype.card X) := by ring
    _ ≤ (2^d * 2^(l+a)) * (n * Fintype.card X) := by gcongr
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms exact_sum
end PvBQP.Syndrome
