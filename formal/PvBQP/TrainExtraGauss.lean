import Mathlib

/-! M5. Exact open Gaussian contraction in symplectic coordinates.
The retained coordinates only enter as parameters of the normal form. -/
namespace PvBQP.TrainGaussian
open Finset
noncomputable section

def sign (b : Bool) : ℝ := if b then -1 else 1

def pairTerm (α β : Bool) (p : Bool × Bool) : ℝ :=
  sign (p.1 && p.2) * sign (α && p.1) * sign (β && p.2)

theorem pair_sum (α β : Bool) :
    (∑ p : Bool × Bool, pairTerm α β p) = 2 * sign (α && β) := by
  cases α <;> cases β <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, pairTerm, sign]

theorem radical_sum (γ : Bool) :
    (∑ z : Bool, sign (γ && z)) = if γ = false then 2 else 0 := by
  cases γ <;> norm_num [Fintype.sum_bool, sign]

theorem eliminate_pairs {r : ℕ} (α β : Fin r → Bool) :
    (∑ p : Fin r → Bool × Bool, ∏ i, pairTerm (α i) (β i) (p i)) =
    2^r * ∏ i, sign (α i && β i) := by
  calc
    _ = ∏ i, ∑ p : Bool × Bool, pairTerm (α i) (β i) p := by
      simp only [prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by simp only [pair_sum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem eliminate_radical {k : ℕ} (γ : Fin k → Bool) :
    (∑ z : Fin k → Bool, ∏ j, sign (γ j && z j)) =
    if ∀ j, γ j = false then 2^k else 0 := by
  calc
    _ = ∏ j, ∑ z : Bool, sign (γ j && z) := by
      simp only [prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by
      simp only [radical_sum]
      by_cases h : ∀ j, γ j = false
      · simp [h]
      · rw [if_neg h]
        obtain ⟨j,hj⟩ := not_forall.mp h
        exact prod_eq_zero (mem_univ j) (if_neg hj)

/-- Pointwise in y, including empty sets of pairs and radical directions.
The residual constraint is the conjunction of the affine radical equations. -/
theorem open_sum {Y : Type*} {r k : ℕ} (c : ℝ) (q : Y → Bool)
    (α β : Y → Fin r → Bool) (γ : Y → Fin k → Bool) (y : Y) :
    (∑ p : Fin r → Bool × Bool, ∑ z : Fin k → Bool,
      c * sign (q y) * (∏ i, pairTerm (α y i) (β y i) (p i)) *
      ∏ j, sign (γ y j && z j)) =
      if ∀ j, γ y j = false then
        c * 2^(r+k) * sign (q y) * ∏ i, sign (α y i && β y i) else 0 := by
  simp only [← mul_sum, eliminate_radical]
  rw [← sum_mul, ← mul_sum, eliminate_pairs, pow_add]
  split <;> ring

end
end PvBQP.TrainGaussian
