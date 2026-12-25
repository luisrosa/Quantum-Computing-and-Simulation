import PvBQP.WQFourier
import PvBQP.WQMarginal

/-! M2. Expand just the varying coordinates of a table. The untouched
arguments are carried by the dependence of g y on y modulo the subgroup.
For a product of tables WQFourier.walsh_product separates the expansion. -/
namespace PvBQP.WQPartial
open Finset WQMarginal WQFourier

variable {W Z K : Type*} [AddCommGroup W] [AddCommGroup Z] [AddCommGroup K]
  [Fintype Z]

def embed (i : K →+ W) : K →+ W × Z := i.prod 0

noncomputable def twist (φ : W → ℂ) (χ : Z → Z → ℂ) (L : W →+ Z) (v : W × Z) :=
  φ v.1 * χ v.2 (L v.1)

noncomputable def form (B : W → W → ℂ) (χ : Z → Z → ℂ) (L : W →+ Z) (v w : W × Z) :=
  B v.1 w.1 * χ v.2 (L w.1) * χ w.2 (L v.1)

noncomputable def table (χ : Z → Z → ℂ) (g : W → Z → ℂ) (v : W × Z) :=
  walsh χ (g v.1) v.2

variable {χ : Z → Z → ℂ}

omit [Fintype Z] in
theorem chi_zero (p : Pairing χ) (z : Z) : χ 0 z = 1 := by
  have h := p.linear 0 0 z
  rwa [zero_add, p.sign] at h

omit [Fintype Z] in
theorem restricted (p : Pairing χ) (L : W →+ Z) (B : W → W → ℂ)
    (i : K →+ W) (x y : K) :
    form B χ L (embed i x) (embed i y) = B (i x) (i y) := by
  change B (i x) (i y) * χ 0 (L (i y)) * χ 0 (L (i x)) = _
  rw [chi_zero p, chi_zero p, mul_one, mul_one]

theorem table_invariant (g : W → Z → ℂ) (i : K →+ W)
    (fixed : ∀ y k, g (y + i k) = g y) (v : W × Z) (k : K) :
    table χ g (v + embed i k) = table χ g v := by
  change walsh χ (g (v.1 + i k)) (v.2 + 0) = walsh χ (g v.1) v.2
  rw [fixed,add_zero]

omit [Fintype Z] in
theorem unit_twist (p : Pairing χ) (L : W →+ Z) (φ : W → ℂ)
    (unit : ∀ x, ‖φ x‖ = 1) (v : W × Z) :
    ‖twist φ χ L v‖ = 1 := by
  have h := congrArg (fun a : ℂ => ‖a‖) (p.sign v.2 (L v.1))
  rw [norm_mul, norm_one] at h
  rw [twist, norm_mul, unit, one_mul]
  nlinarith [norm_nonneg (χ v.2 (L v.1))]

omit [Fintype Z] in
theorem polar_twist (p : Pairing χ) (right : ∀ x y z, χ x (y+z) = χ x y * χ x z)
    (L : W →+ Z) (φ : W → ℂ) (B : W → W → ℂ)
    (polar : ∀ x y, φ (x+y) = φ x * φ y * B x y) (v w : W × Z) :
    twist φ χ L (v+w) = twist φ χ L v * twist φ χ L w * form B χ L v w := by
  simp only [twist, form, Prod.fst_add, Prod.snd_add, map_add, p.linear, right, polar]
  ring

variable [Fintype W]

theorem expand (p : Pairing χ) (L : W →+ Z) (φ : W → ℂ) (g : W → Z → ℂ) :
    (∑ y, φ y * g y (L y)) = ∑ v, twist φ χ L v * table χ g v := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  simp only [twist, table, mul_assoc, ← mul_sum, inversion p]

theorem conditional [Fintype K] (p : Pairing χ) (right : ∀ x y z, χ x (y+z) = χ x y * χ x z)
    (L : W →+ Z) (φ : W → ℂ) (B : W → W → ℂ)
    (polar : ∀ x y, φ (x+y) = φ x * φ y * B x y)
    (unit : ∀ x, ‖φ x‖ = 1) (sym : ∀ x y, B x y = B y x)
    (bilin : ∀ x y z, B x (y+z) = B x y * B x z)
    (g : W → Z → ℂ) (i : K →+ W) (inj : Function.Injective i)
    (fixed : ∀ y k, g (y + i k) = g y)
    [Fintype (Classes (form B χ L) (embed i))]
    (a : W × Z) (ha : marginal (twist φ χ L) (embed i) a ≠ 0) :
    (∑ y, φ y * g y (L y)) = marginal (twist φ χ L) (embed i) a *
      ∑ q : Classes (form B χ L) (embed i),
        twist φ χ L (rep q) * form B χ L a (rep q) * table χ g (a + rep q) := by
  rw [expand p]
  refine eliminate _ _ _ ?_ (polar_twist p right L φ B polar) ?_
    (unit_twist p L φ unit) ?_ _ (table_invariant g i fixed) a ha
  · intro x y h
    exact inj (congrArg Prod.fst h)
  · intro x y z
    simp only [form, Prod.fst_add, Prod.snd_add, map_add, right, p.linear, bilin]
    ring
  · intro x y
    unfold form
    rw [sym x.1 y.1]
    ring

#print axioms conditional
end PvBQP.WQPartial
