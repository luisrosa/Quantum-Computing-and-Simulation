import PvBQP.QuadLaw

/-! M4. Affine restrictions, detection of affine dependencies,
and the termination measure for closed preprocessing. -/
namespace PvBQP.QuadPreprocess
open Finset PvBQP.AffRank PvBQP.QuadLaw

variable {V I : Type} [AddCommGroup V] [Fintype I]

def combination (q : I → V → Bit) (c : I → Bit) (x : V) :=
  ∑ i, c i * q i x

theorem top (q : I → V → Bit) (c : I → Bit) (x y : V) :
    pol (combination q c) x y = ∑ i, c i * pol (q i) x y := by
  simp only [pol,combination,mul_add,sum_add_distrib]

theorem affine_iff (q : I → V → Bit) (c : I → Bit) :
    affine (combination q c) ↔ ∀ x y, (∑ i, c i * pol (q i) x y) = 0 := by
  have e : ∀ a b c d : Bit, a+d = b+c ↔ a+b+c+d = 0 := by decide
  unfold affine
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [← top,pol]
  exact e _ _ _ _

/-- At a stable chart the tops are independent. -/
theorem stable (q : I → V → Bit)
    (saturated : ∀ c, c ≠ 0 → ¬ affine (combination q c))
    (c : I → Bit) (dep : ∀ x y, (∑ i, c i * pol (q i) x y) = 0) : c = 0 := by
  by_contra h
  exact saturated c h ((affine_iff q c).mpr dep)

omit [AddCommGroup V] in
theorem inconsistent (q : I → V → Bit) (c : I → Bit)
    (one : ∀ x, combination q c x = 1) : ¬ ∃ x, ∀ i, q i x = 0 := by
  rintro ⟨x,h⟩
  have e := one x
  simp [combination,h] at e

/-- An injective chart for the solutions of a necessary affine
equation changes neither the signed count nor its scalar. -/
theorem restrict_chart {X Y : Type} [Fintype X] [Fintype Y]
    (e : Y ↪ X) (F : X → ℤ) (vanish : ∀ x, (∀ y, e y ≠ x) → F x = 0) :
    (∑ x, F x) = ∑ y, F (e y) := by
  classical
  have h : (∑ x ∈ univ.image e, F x) = ∑ x, F x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    exact vanish x (fun y eq => hx (mem_image.mpr ⟨y,mem_univ _,eq⟩))
  rw [← h,sum_image e.injective.injOn]

/-- d removed coordinates and a scalar gain of 2^(d-b). An affine
restriction is the case b=d. A radical quotient allows b<d. -/
theorem envelope (a : ℝ) (n d b : ℕ) (drop : d ≤ n) (rank : b ≤ d) :
    2^b * (|a * 2^(d-b)| * (2:ℝ)^(n-d)) = |a| * 2^n ∧
    |a * 2^(d-b)| * (2:ℝ)^(n-d) ≤ |a| * 2^n := by
  have eq : 2^b * (|a * 2^(d-b)| * (2:ℝ)^(n-d)) = |a| * 2^n := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(d-b))]
    calc
      _ = |a| * ((2:ℝ)^b * 2^(d-b) * 2^(n-d)) := by ring
      _ = _ := by rw [← pow_add,← pow_add,show b+(d-b)+(n-d) = n by omega]
  refine ⟨eq,?_⟩
  rw [← eq]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

/-- Any list of substantive steps, with no assumption on the order
in which restrictions and quotients were selected. -/
theorem length_bound (n : ℕ → ℕ) (k : ℕ) (drop : ∀ i < k, n (i+1) < n i) :
    n k + k ≤ n 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := ih (fun i h => drop i (by omega))
    have last := drop k (by omega)
    omega

#print axioms stable
#print axioms restrict_chart
#print axioms envelope
end PvBQP.QuadPreprocess
