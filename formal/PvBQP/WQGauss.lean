import Mathlib

/-! M2. Work with normalized phases φ = i^(F-F(0)). The argument works
for any finite additive subgroup, including a subgroup of size one. -/
namespace PvBQP.WQGauss
open Finset
variable {V K : Type*} [AddCommGroup V] [AddCommGroup K]

/-- The character represented by the offset is linear in the new argument. -/
theorem affine_phase (φ : V → ℂ) (B : V → V → ℂ)
    (polar : ∀ x y, φ (x+y) = φ x * φ y * B x y)
    (right : ∀ x y z, B x (y+z) = B x y * B x z)
    (L : K →+ V) (t : V) :
    let ψ := fun x => φ (L x) * B t (L x)
    (∀ x, φ (t + L x) = φ t * ψ x) ∧
      ∀ x y, ψ (x+y) = ψ x * ψ y * B (L x) (L y) := by
  dsimp only
  constructor
  · intro x
    exact (polar _ _).trans (mul_assoc _ _ _)
  · intro x y
    rw [map_add, polar, right]
    ring

variable [Fintype K]

theorem coset (φ : V → ℂ) (i : K →+ V) (y : V) (v : K) :
    (∑ k, φ (y + i v + i k)) = ∑ k, φ (y + i k) := by
  simp only [add_assoc, ← map_add]
  exact Equiv.sum_comp (Equiv.addLeft v) (fun k => φ (y + i k))

theorem character_sum (f : K → ℂ) (t : K) (b : ℂ)
    (shift : ∀ k, f (k+t) = f k * b) (nontriv : b ≠ 1) : ∑ k, f k = 0 := by
  have eq : ∑ k, f (k+t) = ∑ k, f k := Equiv.sum_comp (Equiv.addRight t) f
  simp only [shift, ← sum_mul] at eq
  by_contra h
  exact nontriv (mul_left_cancel₀ h (eq.trans (mul_one _).symm))

/-- Orthogonality and the two autocorrelation identities for an arbitrary
unit-valued quadratic phase. The subgroup K is presented by its inclusion i.
Counting elements in the radical works even if all directions are radical. -/
theorem partial_gauss (φ : V → ℂ) (B : V → V → ℂ)
    (origin : φ 0 = 1) (phase : ∀ x, ‖φ x‖ = 1)
    (polar : ∀ x y, φ (x+y) = φ x * φ y * B x y)
    (left : ∀ x y z, B (x+y) z = B x z * B y z)
    (i : K →+ V) (y : V)
    (rad : K → Prop) [DecidablePred rad]
    (kernel : ∀ h, rad h ↔ ∀ k, B (i k) (i h) = 1) :
    let S := ∑ k, φ (y + i k)
    let R := univ.filter rad
    let ok := ∀ h, rad h → B y (i h) = (φ (i h))⁻¹
    (S ≠ 0 ↔ ok) ∧ (ok → ‖S‖ = Real.sqrt ((Fintype.card K : ℝ) * R.card)) := by
  classical
  let q := fun k => φ (y + i k)
  let c := fun h => φ (i h) * B y (i h)
  let R := univ.filter rad
  let ok := ∀ h, rad h → B y (i h) = (φ (i h))⁻¹
  have step (k h : K) : q (k+h) = q k * c h * B (i k) (i h) := by
    unfold q c
    rw [map_add, ← add_assoc, polar (y + i k), left]
    ring
  have nonzero (x : V) : φ x ≠ 0 := norm_pos_iff.mp (by rw [phase]; norm_num)
  have compat (h : K) : c h = 1 ↔ B y (i h) = (φ (i h))⁻¹ := by
    unfold c
    constructor
    · intro eq
      exact mul_left_cancel₀ (nonzero (i h)) (eq.trans (mul_inv_cancel₀ (nonzero (i h))).symm)
    · intro eq
      rw [eq, mul_inv_cancel₀ (nonzero (i h))]
  have requires : (∑ k, q k) ≠ 0 → ok := by
    intro nz h rh
    apply (compat h).mp
    by_contra nc
    apply nz
    refine character_sum q h (c h) ?_ nc
    intro k
    rw [step, (kernel h).mp rh k, mul_one]
  have energy (good : ok) : ‖∑ k, q k‖ ^ 2 = (Fintype.card K : ℝ) * R.card := by
    have inner (h : K) :
        ∑ k, q (k+h) * star (q k) = if rad h then (Fintype.card K : ℂ) else 0 := by
      have e (k : K) : q (k+h) * star (q k) = c h * B (i k) (i h) := by
        have unit : q k * star (q k) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp [q, phase]
        rw [step]
        calc
          _ = (q k * star (q k)) * (c h * B (i k) (i h)) := by ring
          _ = _ := by rw [unit, one_mul]
      simp only [e, ← mul_sum]
      by_cases rh : rad h
      · rw [if_pos rh, (compat h).mpr (good h rh)]
        simp [(kernel h).mp rh]
      · rw [if_neg rh]
        obtain ⟨t,ht⟩ := not_forall.mp (mt (kernel h).mpr rh)
        have van := character_sum (fun k => B (i k) (i h)) t (B (i t) (i h))
          (fun k => by rw [map_add, left]) ht
        rw [van, mul_zero]
    apply Complex.ofReal_injective
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum]
    have total (k : K) : ∑ h, q (k+h) = ∑ h, q h := Equiv.sum_comp (Equiv.addLeft k) q
    calc
      _ = ∑ k, ∑ h, q (k+h) * star (q k) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by rw [← sum_mul, total]
      _ = ∑ h, ∑ k, q (k+h) * star (q k) := sum_comm
      _ = _ := by
        simp only [inner, ← sum_filter, sum_const, nsmul_eq_mul]
        simp [R, mul_comm]
  refine ⟨⟨requires, ?_⟩, ?_⟩
  · intro good hz
    have zero : rad 0 := by
      apply (kernel 0).mpr
      intro k
      rw [map_zero]
      have e := polar (i k) 0
      rw [add_zero, origin, mul_one] at e
      exact mul_left_cancel₀ (nonzero (i k)) (e.symm.trans (mul_one _).symm)
    have pos : 0 < R.card := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, zero⟩⟩
    have hp : 0 < (Fintype.card K : ℝ) * R.card := by positivity
    have e := energy good
    change (∑ k, q k) = 0 at hz
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at e
    exact hp.ne e
  · intro good
    rw [← energy good, Real.sqrt_sq (norm_nonneg _)]

#print axioms partial_gauss
end PvBQP.WQGauss
