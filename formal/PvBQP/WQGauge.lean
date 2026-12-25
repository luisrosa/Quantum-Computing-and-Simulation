import PvBQP.WQLinear

/-! M2. Phase transfers and their effect on the absolute Fourier mass.
Squared ratios avoid logarithms in the certificate. -/
namespace PvBQP.WQGauge
open Finset Module
open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

noncomputable def scan : List (V →ₗ[K] K) → (V →ₗ[K] V →ₗ[K] K) →
    (V →ₗ[K] V →ₗ[K] K) × ℕ
  | [], B => (B,0)
  | l :: ls, B =>
      if ∃ r, B r = 0 ∧ l r = 1 then
        let nextForm := scan ls (B + l.smulRight l)
        (nextForm.1, nextForm.2 + 1)
      else scan ls B

noncomputable def polarRank (B : V →ₗ[K] V →ₗ[K] K) : ℕ :=
  finrank K (LinearMap.range B)

theorem scan_rank [FiniteDimensional K V] (ls : List (V →ₗ[K] K))
    (B : V →ₗ[K] V →ₗ[K] K) (sym : ∀ x y, B x y = B y x) :
    (∀ x, (scan ls B).1 x = 0 ↔ B x = 0 ∧ ∀ l ∈ ls, l x = 0) ∧
    polarRank (scan ls B).1 = polarRank B + (scan ls B).2 := by
  induction ls generalizing B with
  | nil => simp [scan]
  | cons l ls ih =>
    rw [scan]
    split_ifs with h
    · obtain ⟨r,hr,one⟩ := h
      have symmetric : ∀ x y, (B + l.smulRight l) x y = (B + l.smulRight l) y x := by
        intro x y
        change B x y + l x * l y = B y x + l y * l x
        rw [sym, mul_comm]
      obtain ⟨ker,rank⟩ := ih _ symmetric
      constructor
      · intro x
        have eq : (B + l.smulRight l) x = 0 ↔ B x = 0 ∧ l x = 0 := by
          change x ∈ LinearMap.ker (B + l.smulRight l) ↔ _
          rw [WQLinear.rank_one_radical B l sym r hr one]
          rfl
        change (scan ls (B + l.smulRight l)).1 x = 0 ↔ _
        rw [ker,eq]
        simp [and_assoc]
      · have gain : polarRank (B + l.smulRight l) = polarRank B + 1 :=
          WQLinear.rank_one_gain B l sym r hr one
        change polarRank (scan ls (B + l.smulRight l)).1 =
          polarRank B + ((scan ls (B + l.smulRight l)).2 + 1)
        rw [rank, gain]
        omega
    · obtain ⟨ker,rank⟩ := ih _ sym
      refine ⟨fun x => ?_,rank⟩
      have vanish (hx : B x = 0) : l x = 0 := by
        by_contra ne
        apply h
        exact ⟨(l x)⁻¹ • x, by rw [map_smul,hx,smul_zero],
          by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ne]⟩
      rw [ker]
      simp only [List.forall_mem_cons]
      exact ⟨fun e => ⟨e.1,vanish e.1,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩

theorem transfer (φ g u : ℂ) (unit : ‖u‖ = 1) :
    (φ*u)*(u⁻¹*g) = φ*g ∧ ‖u⁻¹*g‖ = ‖g‖ := by
  have nz : u ≠ 0 := norm_pos_iff.mp (by rw [unit]; norm_num)
  constructor
  · rw [← mul_assoc, mul_assoc φ u, mul_inv_cancel₀ nz, mul_one]
  · rw [norm_mul, norm_inv, unit, inv_one, one_mul]

theorem unary (x : ℝ) (small : x^2 ≤ 1/2) :
    ‖1 + (x : ℂ)*Complex.I‖^2 = 1+x^2 ∧ ‖1 - (x : ℂ)*Complex.I‖^2 = 1+x^2 ∧
    1+x^2 ≤ 3/2 := by
  refine ⟨?_,?_,by linarith⟩
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]

/-- With forbidden point (0,0), the three nonzero entries contribute
a, b, and ab against any binary character. -/
theorem plane_one (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    let a := (s : ℂ) * Complex.I
    let b := (t : ℂ)
    ‖a + b + a*b‖^2 = if t = 1 then 5 else 1 := by
  dsimp only
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

theorem plane_two (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    let a := (s : ℂ) * Complex.I
    let b := (t : ℂ) * Complex.I
    ‖a + b + a*b‖^2 = if s = t then 5 else 1 := by
  dsimp only
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

theorem plane_ratio :
    ((1+Real.sqrt 5)/3)^2 ≤ 3/2 ∧ 1/8 ≤ 1/(2*(1+Real.sqrt 5)) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  constructor
  · nlinarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- t is the total number of moved independent forms. Accounting for
the increased Gauss rank divides the squared coefficient mass by 2^t. -/
theorem decrease {I : Type} [Fintype I] (d : I → ℕ) (ratio : I → ℝ)
    (local_bound : ∀ i, (ratio i)^2 ≤ (3/2)^(d i)) :
    ((∏ i, ratio i)^2) / 2^(∑ i, d i) ≤ (3/4)^(∑ i, d i) := by
  have h : (∏ i, (ratio i)^2) ≤ ∏ i, (3/2 : ℝ)^(d i) :=
    prod_le_prod (fun i _ => sq_nonneg _) (fun i _ => local_bound i)
  rw [Finset.prod_pow, prod_pow_eq_pow_sum] at h
  apply (div_le_div_of_nonneg_right h (by positivity)).trans
  rw [← div_pow, show ((3/2)/2 : ℝ) = 3/4 by norm_num]

#print axioms scan_rank
#print axioms decrease
end PvBQP.WQGauge
