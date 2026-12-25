import PvBQP.MixedExtraCut
import PvBQP.MixedExtraGrowth

/-! M6. Apply sparse elimination on each normalized slice and average
over the specified diagonal controls of an induced matching. -/
namespace PvBQP.M6
open Finset

variable {I B A S E : Type*} [Fintype I] [Fintype B] [Fintype A] [Fintype S]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Bessel's inequality for the explicit row coordinates, obtained
from the energy identity of the cofactor frame. -/
theorem coordinates_contract {d : ℕ} (V : Matrix (Fin d) B ℂ)
    (hv : ∀ i k, (∑ j, V i j * star (V k j)) = if i = k then 1 else 0)
    (w : B → ℂ) : (∑ k, ‖coord V w k‖^2) ≤ ∑ j, ‖w j‖^2 := by
  rw [← row_energy V hv w]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

/-- In the flat model each row is proportional to one member of an
orthonormal family. The total squared weight of its copies is bounded
by r. The row phases may vary across repetitions. -/
theorem repeated_rows {d : ℕ} (F : Matrix (Fin d) B ℂ)
    (orth : ∀ i k, (∑ j, F i j * star (F k j)) = if i = k then 1 else 0)
    (index : I → Fin d) (a : I → ℂ) (W : I → B → ℂ)
    (copy : ∀ i j, W i j = a i * F (index i) j)
    (r : ℝ) (pos : 0 ≤ r)
    (multiplicity : ∀ k, (∑ i, if index i = k then ‖a i‖^2 else 0) ≤ r)
    (v : B → ℂ) (unit : ∑ j, ‖v j‖^2 = 1) :
    (∑ i, ‖∑ j, W i j * star (v j)‖^2) ≤ r := by
  have one (i : I) : ‖∑ j, W i j * star (v j)‖^2 =
      ∑ k, (if index i = k then ‖a i‖^2 else 0) * ‖coord F v k‖^2 := by
    have h : (∑ j, W i j * star (v j)) = a i * star (coord F v (index i)) := by
      simp only [copy, coord, star_sum, star_mul, star_star, mul_sum, mul_assoc]
    rw [h, norm_mul, norm_star, mul_pow, sum_eq_single_of_mem (index i) (mem_univ _)]
    · rw [if_pos rfl]
    · intro k _ ne
      rw [if_neg ne.symm, zero_mul]
  simp only [one]
  rw [sum_comm]
  calc
    _ ≤ ∑ k, r * ‖coord F v k‖^2 := by
      apply sum_le_sum
      intro k _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (multiplicity k) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right pos ((coordinates_contract F orth v).trans_eq unit)

/-- Each cut can have a different row basis and actual dimension.
The weights in a stabilizer sum have been absorbed into the atoms. -/
structure Slice (I B E : Type*) [Fintype I] [Fintype B]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (dict : Set E) (J D : ℕ) (δ r : ℝ) where
  d : ℕ
  cap : d ≤ D
  V : Matrix (Fin d) B ℂ
  orth : ∀ i k, (∑ j, V i j * star (V k j)) = if i = k then 1 else 0
  c : E
  W : I → B → ℂ
  mass : ∑ i, ∑ j, ‖W i j‖^2 = 1
  spec : ∀ v : B → ℂ, (∑ j, ‖v j‖^2) = 1 →
    (∑ i, ‖∑ j, W i j * star (v j)‖^2) ≤ r
  gap : ∀ g : Fin (d+1) → Fin J → E, (∀ k l, g k l ∈ dict) →
    δ ≤ ‖c - ∑ k, ∑ l, g k l‖^2
  G : I → B → Fin J → E
  atoms : ∀ i j l, G i j l ∈ dict
  U : I → Fin d → E
  R : I → B → E
  split : ∀ i j, W i j • c = (∑ l, G i j l) + (∑ t, V t j • U i t) + R i j

/-- Multiplying the two finite lower bounds is valid even for complex
coefficients with arbitrary cancellation between the two summands. -/
theorem finite_product (dict : Set E)
    (closed : ∀ a : ℂ, ∀ x ∈ dict, a • x ∈ dict) (e : A → E →ₗ[ℂ] ℂ)
    (parseval : ∀ v : E, ‖v‖^2 = ∑ a, ‖e a v‖^2)
    (J D p : ℕ) (x : ℝ) (bits : S → Fin p → Bool)
    (weight r : S → ℝ) (hw : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (fair : ∀ g : (Fin p → Bool) → ℝ,
      (∑ s, weight s * g (bits s)) = (∑ f, g f) / 2^p)
    (pos : ∀ s, 0 ≤ r s) (rank : ∀ s, r s ≤ ∏ i, bitFactor (bits s i))
    (L : ∀ s, Slice I B E dict J D (max (1-(J:ℝ)*((D:ℝ)+1)*((2:ℝ)^(-x))) 0) (r s)) :
    max (1-(J:ℝ)*((D:ℝ)+1)*((2:ℝ)^(-x))) 0 * max (1-(D:ℝ)*(3/4)^p) 0 ≤
      ∑ s, weight s * ∑ i, ∑ j, ‖(L s).R i j‖^2 := by
  refine matching_bound p bits weight r (fun s => ∑ i, ∑ j, ‖(L s).R i j‖^2)
    hw total fair rank _ _ (le_max_right _ _) (by positivity) ?_
  intro s
  exact cut_slice (L s).V (L s).orth e parseval dict closed (L s).c _ _ _
    (le_max_right _ _) (L s).gap (L s).W (L s).G (L s).U (L s).R (L s).atoms (L s).split
    (by exact_mod_cast (L s).cap) (pos s) (L s).mass (L s).spec

end PvBQP.M6
