import Mathlib

/-! M6. The five-bit block and the edge controls factor independently.
The count is over vertex indicator strings, including the empty set. -/
namespace PvBQP.CubicBias
open Finset
noncomputable section

abbrev Five := Bool × Bool × Bool × Bool × Bool

def cubic (a b c d e : Bool) : Bool :=
  [a && b && c, a && b && d, a && b && e,
   a && c && d, a && c && e, a && d && e,
   b && c && d, b && c && e, b && d && e, c && d && e].foldl
    (fun x y => x != y) false

theorem parity : ∀ a b c d e : Bool, cubic a b c d e = true ↔
    a.toNat + b.toNat + c.toNat + d.toNat + e.toNat = 3 := by decide

def block (p : Five) : ℝ :=
  if cubic p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 then -1 else 1

theorem block_sum : (∑ p : Five, block p) = 12 := by
  norm_num [Five, Fintype.sum_prod_type, Fintype.sum_bool, block, parity]

theorem all_blocks (m : ℕ) :
    (∑ y : Fin m → Five, ∏ i, block (y i)) = 12^m := by
  calc
    _ = ∏ _i : Fin m, ∑ p : Five, block p := by
      simp only [prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by simp only [block_sum, prod_const, card_univ, Fintype.card_fin]

def control (a t : Bool) : ℝ := if a && t then -1 else 1

theorem one_edge (a : Bool) :
    (∑ t : Bool, control a t) = if a = false then 2 else 0 := by
  cases a <;> norm_num [control, Fintype.sum_bool]

theorem all_edges {q : ℕ} (a : Fin q → Bool) :
    (∑ t : Fin q → Bool, ∏ i, control (a i) (t i)) =
      if ∀ i, a i = false then 2^q else 0 := by
  calc
    _ = ∏ i, ∑ t : Bool, control (a i) t := by
      simp only [prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by
      simp only [one_edge]
      by_cases h : ∀ i, a i = false
      · simp [h]
      · rw [if_neg h]
        obtain ⟨i,hi⟩ := not_forall.mp h
        exact prod_eq_zero (mem_univ i) (if_neg hi)

variable {m q : ℕ} (edge : Fin q → Fin m × Fin m)

def occupied (x : Fin m → Bool) (i : Fin q) := x (edge i).1 && x (edge i).2

def independent : Finset (Fin m → Bool) :=
  univ.filter fun x => ∀ i, occupied edge x i = false

/-- The optional unused padding bit contributes a factor one. -/
theorem bias :
    (∑ x : Fin m → Bool, ∑ t : Fin q → Bool, ∑ y : Fin m → Five,
      (∏ i, control (occupied edge x i) (t i)) * ∏ j, block (y j)) /
      ((2:ℝ)^m * 2^q * 32^m) = (3/8:ℝ)^m * (independent edge).card / 2^m := by
  simp only [← mul_sum, all_blocks, ← sum_mul, all_edges]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  unfold independent
  rw [show (12:ℝ)^m = (3/8:ℝ)^m * 32^m by rw [← mul_pow]; norm_num]
  field_simp

end
end PvBQP.CubicBias
