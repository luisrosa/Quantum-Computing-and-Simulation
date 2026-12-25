import PvBQP.MixedExtraWalsh

/-! M4. The constant-gap example in the paired-bit representation.
Swapping each pair implements the polarization of its quadratic. -/
namespace PvBQP.Stress
open Finset PvBQP.WalshPair
noncomputable section
variable {k : ℕ}

def zero (k : ℕ) : Bits k := fun _ => (false,false)
def swap (p : Bits k) : Bits k := fun i => (p i).swap

theorem neutral (p : Bits k) : shift p (zero k) = p := by
  funext i
  simp [shift,plus,zero]

theorem character_sum (p : Bits k) : (∑ z, dot (swap p) z) =
    if p = zero k then (Fintype.card (Bits k) : ℝ) else 0 := by
  have eq : swap p = zero k ↔ p = zero k := by
    constructor
    · intro h
      exact congrArg swap h
    · rintro rfl
      rfl
  simpa [L,neutral,quadratic,block,sign,eq] using delta (swap p) (zero k)

theorem transformed (p : Bits k) :
    (∑ w, dot p w * quadratic true w) = 2^k * quadratic true p := by
  simpa only [L,neutral,quadratic,block,Bool.true_and] using dual p (zero k)

theorem bias (k : ℕ) : ∑ p : Bits k, quadratic true p = 2^k := by
  simpa [dot,zero,character,quadratic,block,sign] using transformed (zero k)

/-- The filter is (1 - sign of the paired polar constraint)/2. -/
def raw (k : ℕ) : ℝ := ∑ p : Bits k, ∑ z, ∑ w,
  (1 - quadratic true p * dot (swap p) z) / 2 * (dot p w * quadratic true w)

theorem value (k : ℕ) :
    raw k / (4^k)^2 = (1 - 1/2^k)/2 := by
  have card : (Fintype.card (Bits k) : ℝ) = (2^k)^2 := by
    rw [width,← pow_mul,mul_comm k,pow_mul]
    norm_num
  have sq (p : Bits k) : quadratic true p ^ 2 = 1 :=
    product_sq _ (fun _ => sign_sq _)
  have point (p : Bits k) :
      (∑ z, ∑ w, (1 - quadratic true p * dot (swap p) z) / 2 *
        (dot p w * quadratic true w)) =
      (2^k)^2 * 2^k / 2 * quadratic true p -
        (2^k / 2) * (if p = zero k then (2^k)^2 else 0) := by
    simp only [← mul_sum, transformed]
    rw [← sum_mul,← sum_div,sum_sub_distrib,← mul_sum,character_sum,sum_const,
      card_univ,nsmul_eq_mul,card]
    generalize (if p = zero k then ((2:ℝ)^k)^2 else 0) = b
    linear_combination -(2^k*b/2) * sq p
  unfold raw
  have pw : (4:ℝ)^k = (2^k)^2 := (width k).symm.trans card
  simp only [point]
  rw [sum_sub_distrib, ← mul_sum, bias, ← mul_sum, sum_ite_eq', if_pos (mem_univ _), pw]
  have nz : (2:ℝ)^k ≠ 0 := by positivity
  generalize (2:ℝ)^k = T at nz ⊢
  field_simp

theorem promised (k : ℕ) (h : 2 ≤ k) : (1:ℝ)/3 ≤ raw k / (4^k)^2 := by
  rw [value]
  have p : (4:ℝ) ≤ 2^k := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  have q : (1:ℝ)/2^k ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) p
  linarith

#print axioms promised
end
end PvBQP.Stress
