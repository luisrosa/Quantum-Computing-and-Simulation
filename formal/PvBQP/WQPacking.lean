import Mathlib

/-! M2. Pulling back a product along a surjective joint report.
Averaging over translations avoids the need to choose a splitting. -/
namespace PvBQP.WQPacking
open Finset

variable {W Z : Type*} [AddCommGroup W] [Fintype W] [AddCommGroup Z] [Fintype Z]

theorem uniform (L : W →+ Z) (onto : Function.Surjective L) (f : Z → ℝ) :
    (Fintype.card Z : ℝ) * (∑ y, f (L y)) =
      (Fintype.card W : ℝ) * ∑ z, f z := by
  have col (z : Z) : ∑ y, f (L y + z) = ∑ y, f (L y) := by
    obtain ⟨x,rfl⟩ := onto z
    simp only [← map_add]
    exact Equiv.sum_comp (Equiv.addRight x) (fun y => f (L y))
  have row (y : W) : ∑ z, f (L y + z) = ∑ z, f z :=
    Equiv.sum_comp (Equiv.addLeft (L y)) f
  calc
    _ = ∑ z, ∑ y, f (L y + z) := by simp only [col, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ y, ∑ z, f (L y + z) := sum_comm
    _ = _ := by simp only [row, sum_const, card_univ, nsmul_eq_mul]

noncomputable def avg {A : Type*} [Fintype A] (g : A → ℝ) :=
  (∑ x, g x) / Fintype.card A

variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*}
  [∀ i, AddCommGroup (R i)] [∀ i, Fintype (R i)]

/-- f includes the phase and the discarded factors, which have modulus
at most one. g lists the retained magnitudes. -/
theorem independent (L : W →+ (∀ i, R i)) (onto : Function.Surjective L)
    (f : W → ℂ) (g : ∀ i, R i → ℝ) (major : ∀ w, ‖f w‖ ≤ ∏ i, g i (L w i)) :
    ‖∑ w, f w‖ / Fintype.card W ≤ ∏ i, avg (g i) := by
  let h := fun z : ∀ i, R i => ∏ i, g i (z i)
  have e : (∑ w, h (L w)) / Fintype.card W = avg h := by
    unfold avg
    rw [div_eq_div_iff (by positivity) (by positivity), mul_comm, mul_comm _ (Fintype.card W : ℝ)]
    exact uniform L onto h
  calc
    _ ≤ (∑ w, h (L w)) / Fintype.card W := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (norm_sum_le _ _).trans (sum_le_sum fun w _ => major w)
    _ = avg h := e
    _ = _ := by
      unfold avg h
      rw [prod_div_distrib, Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod]

/-- A single attenuated entry is enough, including in the presence of
unit entries at every other point. -/
theorem gap [DecidableEq Z] (g : Z → ℝ) (η : ℝ) (r : ℕ) (pos : 0 ≤ η)
    (size : Fintype.card Z ≤ 2^r) (small : ∃ z, g z ≤ 1-η) (unit : ∀ z, g z ≤ 1) :
    avg g ≤ 1 - η / 2^r := by
  obtain ⟨a,ha⟩ := small
  have c : 0 < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : (∑ z, g z) ≤ (Fintype.card Z : ℝ) - η := by
    calc
      _ ≤ ∑ z, ((1 : ℝ) - if z = a then η else 0) := by
        apply sum_le_sum
        intro z _
        by_cases eq : z = a
        · simpa [eq] using ha
        · simpa [eq] using unit z
      _ = _ := by simp [sum_sub_distrib]
  calc
    _ ≤ ((Fintype.card Z : ℝ) - η) / Fintype.card Z := div_le_div_of_nonneg_right h c.le
    _ = 1 - η / Fintype.card Z := by rw [sub_div, div_self c.ne']
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_left pos c (by exact_mod_cast size)) _

theorem attenuation (L : W →+ (∀ i, R i)) (onto : Function.Surjective L)
    (f : W → ℂ) (g : ∀ i, R i → ℝ) (major : ∀ w, ‖f w‖ ≤ ∏ i, g i (L w i))
    (η : ℝ) (r : ℕ) (pos : 0 ≤ η) (size : ∀ i, Fintype.card (R i) ≤ 2^r)
    (small : ∀ i, ∃ z, g i z ≤ 1-η) (unit : ∀ i z, g i z ≤ 1)
    (nonneg : ∀ i z, 0 ≤ g i z) :
    ‖∑ w, f w‖ / Fintype.card W ≤ (1 - η / 2^r)^Fintype.card I := by
  classical
  apply (independent L onto f g major).trans
  calc
    _ ≤ ∏ _i : I, (1 - η / 2^r) := prod_le_prod
      (fun i _ => div_nonneg (sum_nonneg fun z _ => nonneg i z) (by positivity))
      (fun i _ => gap (g i) η r pos (size i) (small i) (unit i))
    _ = _ := by simp

/-- The map T is restriction of linear reports to the varying directions
of a fiber. Every conditioned report vanishes on these directions. -/
theorem rank_drop {K V X : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup X] [Module K X]
    (U S : Submodule K V) (maximal : ¬ Disjoint S U)
    (T : V →ₗ[K] X) (zero : ∀ x ∈ S, T x = 0) :
    Module.finrank K (LinearMap.range (T.comp U.subtype)) < Module.finrank K U := by
  have pos : 0 < Module.finrank K (LinearMap.ker (T.comp U.subtype)) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    by_contra h
    apply maximal
    apply Submodule.disjoint_def.mpr
    intro x hx hu
    by_contra ne
    apply h
    refine ⟨⟨⟨x, hu⟩, zero x hx⟩, ?_⟩
    intro eq
    exact ne (congrArg (fun z : LinearMap.ker (T.comp U.subtype) => z.val.val) eq)
  have eq := (T.comp U.subtype).finrank_range_add_finrank_ker
  omega

omit [AddCommGroup Z] in
theorem exceptional [DecidableEq Z] (a : Z) (x y : ℝ) :
    avg (fun z => if z = a then x else y) =
      ((Fintype.card Z : ℝ) * y + (x-y)) / Fintype.card Z := by
  have e (z : Z) : (if z = a then x else y) = y + if z = a then x-y else 0 := by
    split_ifs <;> ring
  simp [avg, e, sum_add_distrib]

omit [AddCommGroup Z] in
theorem line [DecidableEq Z] (a : Z) (size : Fintype.card Z = 2) (q : ℝ)
    (nonneg : 0 ≤ q) (small : q^2 ≤ 1/2) (n : ℕ) (pos : 1 ≤ n) :
    let m := avg (fun z => if z = a then 1 else q^n)
    m = (1+q^n)/2 ∧ m ≤ 7/8 := by
  have h : q^n ≤ q^1 := pow_le_pow_of_le_one nonneg (by nlinarith) pos
  rw [pow_one] at h
  dsimp only
  rw [exceptional, size]
  push_cast
  constructor
  · ring
  · nlinarith

omit [AddCommGroup Z] in
theorem plane [DecidableEq Z] (a : Z) (size : Fintype.card Z = 4) :
    let m := avg (fun z => if z = a then 0 else 1)
    m = 3/4 ∧ m ≤ (7/8)^2 := by
  dsimp only
  rw [exceptional, size]
  norm_num

theorem envelope (L : W →+ (∀ i, R i)) (onto : Function.Surjective L)
    (f : W → ℂ) (g : ∀ i, R i → ℝ) (major : ∀ w, ‖f w‖ ≤ ∏ i, g i (L w i))
    (d : I → ℕ) (nonneg : ∀ i z, 0 ≤ g i z) (rate : ∀ i, avg (g i) ≤ (7/8)^(d i))
    (κ : ℂ) (e : ℕ) (cap : ‖κ‖ * Fintype.card W ≤ 2^e) :
    ‖κ * ∑ w, f w‖ ≤ 2^e * (7/8)^(∑ i, d i) := by
  have h : ‖∑ w, f w‖ ≤ (∏ i, avg (g i)) * Fintype.card W :=
    (div_le_iff₀ (by positivity)).mp (independent L onto f g major)
  have p : (∏ i, avg (g i)) ≤ (7/8)^(∑ i, d i) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod
      (fun i _ => div_nonneg (sum_nonneg fun z _ => nonneg i z) (by positivity))
      (fun i _ => rate i)
  rw [norm_mul]
  calc
    _ ≤ ‖κ‖ * ((∏ i, avg (g i)) * Fintype.card W) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = (‖κ‖ * Fintype.card W) * ∏ i, avg (g i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left p (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right cap (by positivity))

#print axioms attenuation
#print axioms rank_drop
#print axioms envelope
end PvBQP.WQPacking
