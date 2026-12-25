import PvBQP.WQGauss

/-! M2. The surviving cosets can be identified without a separate
annihilator dimension argument. The product of two nonzero coset sums
contains a nonzero correlation at some relative displacement. -/
namespace PvBQP.WQMarginal
open Finset

variable {V K : Type*} [AddCommGroup V] [AddCommGroup K]

def Orth (B : V → V → ℂ) (i : K →+ V) (v : V) : Prop :=
  ∀ k, B v (i k) = 1

def cosets (i : K →+ V) (v : V) : Set V := Set.range (fun k => v + i k)

theorem same (i : K →+ V) (v : V) (k : K) :
    cosets i (v + i k) = cosets i v := by
  ext x
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨k+h, by simp only [map_add, add_assoc]⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h-k, by simp only [map_sub]; abel⟩

/-- The image of the orthogonal complement in V/K. This realizes the
quotient by the restricted radical without a choice of basis. -/
abbrev Classes (B : V → V → ℂ) (i : K →+ V) :=
  Set.range (fun v : {v // Orth B i v} => cosets i v.val)

noncomputable def rep {B : V → V → ℂ} {i : K →+ V} (q : Classes B i) : V :=
  q.property.choose.val

theorem rep_orth {B : V → V → ℂ} {i : K →+ V} (q : Classes B i) :
    Orth B i (rep q) := q.property.choose.property

theorem rep_coset {B : V → V → ℂ} {i : K →+ V} (q : Classes B i) :
    cosets i (rep q) = q.val := q.property.choose_spec

variable [Fintype K]

noncomputable def marginal (φ : V → ℂ) (i : K →+ V) (y : V) := ∑ k, φ (y + i k)

theorem move (φ : V → ℂ) (B : V → V → ℂ) (i : K →+ V)
    (polar : ∀ x y, φ (x+y) = φ x * φ y * B x y)
    (right : ∀ x y z, B x (y+z) = B x y * B x z)
    (sym : ∀ x y, B x y = B y x) (y v : V) (hv : Orth B i v) :
    marginal φ i (y+v) = φ v * B y v * marginal φ i y := by
  unfold marginal
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [show y + v + i k = (y + i k) + v by abel, polar (y + i k),
    sym (y + i k) v, right, hv k, sym v y]
  ring

/-- A nonzero correlation at displacement v requires v orthogonal to K. -/
theorem correlation (φ : V → ℂ) (B : V → V → ℂ) (i : K →+ V)
    (polar : ∀ x y, φ (x+y) = φ x * φ y * B x y)
    (right : ∀ x y z, B x (y+z) = B x y * B x z)
    (unit : ∀ x, ‖φ x‖ = 1) (y v : V)
    (bad : ¬ Orth B i v) :
    ∑ k, φ (v + (y + i k)) * star (φ (y + i k)) = 0 := by
  have e (k : K) : φ (v + (y + i k)) * star (φ (y + i k)) =
      φ v * B v y * B v (i k) := by
    have u : φ (y + i k) * star (φ (y + i k)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]
      norm_num
    rw [polar, right]
    calc
      _ = φ v * B v y * B v (i k) * (φ (y + i k) * star (φ (y + i k))) := by ring
      _ = _ := by rw [u,mul_one]
  obtain ⟨t,ht⟩ := not_forall.mp bad
  have zero := WQGauss.character_sum (fun k => B v (i k)) t (B v (i t))
    (fun k => by rw [map_add, right]) ht
  simp only [e, ← mul_sum, zero, mul_zero]

theorem support (φ : V → ℂ) (B : V → V → ℂ) (i : K →+ V)
    (polar : ∀ x y, φ (x+y) = φ x * φ y * B x y)
    (right : ∀ x y z, B x (y+z) = B x y * B x z)
    (unit : ∀ x, ‖φ x‖ = 1) (y z : V)
    (hy : marginal φ i y ≠ 0) (hz : marginal φ i z ≠ 0) :
    ∃ h : K, Orth B i (z - y + i h) := by
  by_contra bad
  apply mul_ne_zero hz (show star (marginal φ i y) ≠ 0 by simpa using hy)
  have e (k : K) : ∑ h, φ ((z-y+i h) + (y + i k)) = marginal φ i z := by
    have step (h : K) : (z-y+i h) + (y + i k) = z + i (h+k) := by rw [map_add]; abel
    simp only [step]
    exact Equiv.sum_comp (Equiv.addRight k) (fun h => φ (z + i h))
  calc
    _ = ∑ k, ∑ h, φ ((z-y+i h) + (y + i k)) * star (φ (y + i k)) := by
      simp only [← sum_mul, e]
      rw [← mul_sum]
      unfold marginal
      rw [star_sum]
    _ = _ := by
      rw [sum_comm]
      exact sum_eq_zero fun h _ => correlation φ B i polar right unit y _ (fun p => bad ⟨h,p⟩)

variable [Fintype V]

theorem average (φ : V → ℂ) (i : K →+ V) (g : V → ℂ)
    (invariant : ∀ y k, g (y + i k) = g y) :
    (∑ z, marginal φ i z * g z) = (Fintype.card K : ℂ) * ∑ z, φ z * g z := by
  unfold marginal
  simp only [sum_mul]
  rw [sum_comm]
  have e (k : K) : ∑ z, φ (z + i k) * g z = ∑ z, φ z * g z := by
    calc
      _ = ∑ z, φ (z + i k) * g (z + i k) := by simp only [invariant]
      _ = _ := Equiv.sum_comp (Equiv.addRight (i k)) (fun z => φ z * g z)
  simp only [e, sum_const, card_univ, nsmul_eq_mul]

theorem inconsistent (φ : V → ℂ) (i : K →+ V) (g : V → ℂ)
    (invariant : ∀ y k, g (y + i k) = g y)
    (bad : ∀ z, marginal φ i z = 0) : ∑ z, φ z * g z = 0 := by
  have h := (average φ i g invariant).symm
  simp only [bad, zero_mul, sum_const_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem eliminate (φ : V → ℂ) (B : V → V → ℂ) (i : K →+ V)
    [Fintype (Classes B i)] (inj : Function.Injective i)
    (polar : ∀ x y, φ (x+y) = φ x * φ y * B x y)
    (right : ∀ x y z, B x (y+z) = B x y * B x z)
    (unit : ∀ x, ‖φ x‖ = 1) (sym : ∀ x y, B x y = B y x)
    (g : V → ℂ) (invariant : ∀ y k, g (y + i k) = g y)
    (y : V) (hy : marginal φ i y ≠ 0) :
    (∑ z, φ z * g z) = marginal φ i y *
      ∑ q : Classes B i, φ (rep q) * B y (rep q) * g (y + rep q) := by
  let e := fun p : Classes B i × K => y + rep p.1 + i p.2
  let F := fun z => marginal φ i z * g z
  have unique : Function.Injective e := by
    rintro ⟨q,k⟩ ⟨s,h⟩ eq
    change y + rep q + i k = y + rep s + i h at eq
    rw [add_assoc, add_assoc] at eq
    have v := add_left_cancel eq
    have qs : q = s := by
      apply Subtype.ext
      rw [← rep_coset q, ← rep_coset s, ← same i (rep q) k, v, same]
    subst s
    exact Prod.ext rfl (inj (add_left_cancel v))
  have off (z : V) (hz : z ∉ Set.range e) : F z = 0 := by
    have van : marginal φ i z = 0 := by
      by_contra nonzero
      obtain ⟨h,hh⟩ := support φ B i polar right unit y z hy nonzero
      let v := z - y + i h
      let q : Classes B i := ⟨cosets i v, ⟨⟨v,hh⟩,rfl⟩⟩
      have mem : z - y ∈ cosets i (rep q) := by
        rw [rep_coset]
        change z - y ∈ cosets i (z-y+i h)
        rw [same]
        exact ⟨0, by simp only [map_zero,add_zero]⟩
      obtain ⟨k,hk⟩ := mem
      change rep q + i k = z - y at hk
      apply hz
      refine ⟨(q,k), ?_⟩
      change y + rep q + i k = z
      rw [add_assoc, hk]
      abel
    exact mul_eq_zero_of_left van _
  have term (q : Classes B i) (k : K) : F (e (q,k)) =
      marginal φ i y * (φ (rep q) * B y (rep q) * g (y + rep q)) := by
    change marginal φ i (y + rep q + i k) * g (y + rep q + i k) = _
    have const : marginal φ i (y + rep q + i k) = marginal φ i (y + rep q) :=
      WQGauss.coset φ i _ k
    rw [const, invariant, move φ B i polar right sym y _ (rep_orth q)]
    ring
  apply mul_left_cancel₀ (show (Fintype.card K : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  rw [← average φ i g invariant]
  change (∑ z, F z) = _
  rw [← Fintype.sum_of_injective e unique (fun p => F (e p)) F off (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [term, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]

#print axioms eliminate
end PvBQP.WQMarginal
