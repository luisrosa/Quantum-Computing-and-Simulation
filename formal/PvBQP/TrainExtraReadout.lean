import PvBQP.TrainBound

/-! M5. Measuring after a projection chain. All real inner products here
can also be taken on the realification of a complex Hilbert space. -/
namespace PvBQP.M5
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A product observable need not be symmetric in this estimate. -/
theorem observable (O : E →ₗ[ℝ] E) (bound : ∀ z, ‖O z‖ ≤ ‖z‖)
    (x y : E) (hx : x ≠ 0) (hy : ‖y‖ ≤ ‖x‖) (ε : ℝ) (err : ‖x-y‖^2 ≤ ε) :
    |inner ℝ x (O x) / ‖x‖^2 - inner ℝ y (O y) / ‖x‖^2| ≤
      2 * Real.sqrt (ε / ‖x‖^2) := by
  have pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have e : 0 ≤ ε := (sq_nonneg _).trans err
  have d : ‖x-y‖ ≤ Real.sqrt ε := by
    nlinarith [Real.sq_sqrt e, Real.sqrt_nonneg ε]
  have h : |inner ℝ x (O x) - inner ℝ y (O y)| ≤ 2 * ‖x‖ * Real.sqrt ε := by
    rw [show inner ℝ x (O x) - inner ℝ y (O y) =
        inner ℝ (x-y) (O x) + inner ℝ y (O (x-y)) by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring]
    refine (abs_add_le _ _).trans ?_
    have a := (abs_real_inner_le_norm (x-y) (O x)).trans
      (mul_le_mul d (bound x) (norm_nonneg _) (Real.sqrt_nonneg _))
    have b := (abs_real_inner_le_norm y (O (x-y))).trans
      (mul_le_mul hy ((bound _).trans d) (norm_nonneg _) pos.le)
    linarith
  rw [← sub_div, abs_div, abs_of_pos (pow_pos pos 2), Real.sqrt_div e,
    Real.sqrt_sq pos.le, div_le_iff₀ (pow_pos pos 2)]
  apply h.trans
  apply le_of_eq
  field_simp

/-- Readout at the original normalization, with independent numerical noise. -/
theorem promise_sign (x y z γ : ℝ) (pos : 0 < γ) (gap : γ ≤ |x|)
    (approx : |x-y| ≤ γ/4) (noise : |y-z| ≤ γ/4) :
    (0 < x ↔ 0 < z) ∧ (x < 0 ↔ z < 0) := by
  have h := (abs_sub_le x y z).trans (add_le_add approx noise)
  rw [abs_le] at h
  rcases le_total x 0 with neg | nonneg
  · rw [abs_of_nonpos neg] at gap
    constructor <;> constructor <;> intro <;> linarith
  · rw [abs_of_nonneg nonneg] at gap
    constructor <;> constructor <;> intro <;> linarith

/-- P is an event projection, including a union of computational basis
outcomes or the inverse image of a marginal event. -/
structure Event (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  P : E →ₗ[ℝ] E
  orth : ∀ x y, inner ℝ (P x) (y - P y) = 0

theorem reflect (A : Event E) (x : E) :
    ‖x - (2:ℝ) • A.P x‖ = ‖x‖ := by
  have ax := A.orth x x
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at ax
  have h : ‖x - (2:ℝ) • A.P x‖^2 = ‖x‖^2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Cauchy–Schwarz on a sum and the reflected difference gives the
sharp event estimate without diagonalizing a rank-two operator. -/
theorem event_sq (A : Event E) (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (‖A.P u‖^2 - ‖A.P v‖^2)^2 ≤ 1 - (inner ℝ u v)^2 := by
  have pair (x y : E) : inner ℝ x (A.P y) = inner ℝ (A.P x) (A.P y) := by
    have h := A.orth y x
    rw [inner_sub_right] at h
    calc
      _ = inner ℝ (A.P y) x := real_inner_comm _ _
      _ = inner ℝ (A.P y) (A.P x) := sub_eq_zero.mp h
      _ = _ := real_inner_comm _ _
  have h := abs_real_inner_le_norm (u+v) ((u-v) - (2:ℝ) • A.P (u-v))
  rw [reflect] at h
  have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, norm_add_sq_real, norm_sub_sq_real, hu, hv] at sq
  have id : inner ℝ (u+v) ((u-v) - (2:ℝ) • A.P (u-v)) =
      -2 * (‖A.P u‖^2 - ‖A.P v‖^2) := by
    rw [inner_sub_right, real_inner_smul_right, pair, map_add, map_sub]
    simp only [inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq, hu, hv]
    rw [real_inner_comm u v, real_inner_comm (A.P u) (A.P v)]
    ring
  rw [id] at sq
  nlinarith only [sq]

/-- The bound is simultaneous over events, the variational definition
of total variation. The two vectors may have different norms. -/
theorem physical_tv (A : Event E) (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (r s δ : ℝ) (hr : 0 < r) (err : ‖r • u - s • v‖ ≤ r * δ) :
    |‖A.P u‖^2 - ‖A.P v‖^2| ≤ min 1 δ := by
  have bd := event_sq A u v hu hv
  have hd : 0 ≤ δ := by nlinarith [norm_nonneg (r • u - s • v)]
  have sq := pow_le_pow_left₀ (norm_nonneg _) err 2
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hv, mul_one, mul_one,
    sq_abs, sq_abs] at sq
  have line : 1 - (inner ℝ u v)^2 ≤ δ^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    nlinarith only [sq, sq_nonneg (s - r * inner ℝ u v)]
  apply le_min
  · nlinarith [sq_abs (‖A.P u‖^2 - ‖A.P v‖^2), sq_nonneg (inner ℝ u v)]
  · nlinarith [sq_abs (‖A.P u‖^2 - ‖A.P v‖^2)]

theorem normalized_output (A : Event E) (x y : E) (ε : ℝ)
    (small : ε < ‖x‖^2) (err : ‖x - y‖^2 ≤ ε) :
    y ≠ 0 ∧
    |‖A.P (‖x‖⁻¹ • x)‖^2 - ‖A.P (‖y‖⁻¹ • y)‖^2| ≤ Real.sqrt (ε / ‖x‖^2) := by
  have e := (sq_nonneg _).trans err
  have pos : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
  have ne : y ≠ 0 := by
    intro h
    rw [h, sub_zero] at err
    exact (not_lt_of_ge err) small
  have unit (z : E) (h : 0 < ‖z‖) : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  have py := norm_pos_iff.mpr ne
  refine ⟨ne, (physical_tv A _ _ (unit x pos) (unit y py) ‖x‖ ‖y‖ _ pos ?_).trans
    (min_le_right _ _)⟩
  rw [smul_inv_smul₀ pos.ne', smul_inv_smul₀ py.ne', Real.sqrt_div e,
    Real.sqrt_sq pos.le, mul_div_cancel₀ _ pos.ne']
  nlinarith [Real.sq_sqrt e, Real.sqrt_nonneg ε]

theorem static_tv (A : Event E) (x : E) (xs : List (CutSearch x)) (ε : ℝ)
    (small : ε < ‖x‖^2) (budget : (xs.map CutSearch.e).sum ≤ ε) :
    let y := run x (xs.map CutSearch.cut)
    y ≠ 0 ∧ |‖A.P (‖x‖⁻¹ • x)‖^2 - ‖A.P (‖y‖⁻¹ • y)‖^2| ≤ Real.sqrt (ε / ‖x‖^2) :=
  normalized_output A _ _ ε small ((train_budget x xs).1.trans budget)

end PvBQP.M5
