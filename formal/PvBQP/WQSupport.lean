import PvBQP.WQLinear
import PvBQP.WQRank

/-! M2. Affine support restriction and dimension control through
successive elimination steps. -/
namespace PvBQP.WQSupport
open Finset Module

variable {I V K X : Type} [Fintype I]

/-- Any enclosure of the nonzero entries works, in particular the affine
hull. An empty filter gives zero, without requiring a consistent origin. -/
theorem support [Fintype V] (φ : V → ℂ) (L : I → V → X) (g : I → X → ℂ)
    (H : I → Set X) (inside : ∀ i x, g i x ≠ 0 → x ∈ H i)
    [DecidablePred (fun v => ∀ i, L i v ∈ H i)] :
    (∑ v, φ v * ∏ i, g i (L i v)) =
      ∑ v ∈ univ.filter (fun v => ∀ i, L i v ∈ H i), φ v * ∏ i, g i (L i v) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro v hv bad
  have miss : ¬ ∀ i, L i v ∈ H i := fun h => bad (mem_filter.mpr ⟨hv,h⟩)
  obtain ⟨i,hi⟩ := not_forall.mp miss
  have zero : g i (L i v) = 0 := Classical.byContradiction fun nz => hi (inside i _ nz)
  rw [prod_eq_zero (mem_univ i) zero, mul_zero]

variable [Field K] [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]

omit [Fintype I] in
theorem preserves (L : I → V →ₗ[K] X) (H : I → Set X) (v k : V)
    (invisible : ∀ i, L i k = 0) :
    (∀ i, L i (v+k) ∈ H i) ↔ ∀ i, L i v ∈ H i := by
  simp only [map_add, invisible, add_zero]

/-- Removing h coordinates cannot lower the compatibility rank by more
than h. The two expressions give the surviving dimension and twice the
signed log prefactor, respectively. -/
theorem no_increase [FiniteDimensional K V] (A : V →ₗ[K] X) (S : Submodule K V)
    (k r : ℕ) (δ : ℤ) :
    let d := finrank K V
    let h := d - finrank K S
    let a := finrank K (LinearMap.range A)
    let b := finrank K (LinearMap.range (A.comp S.subtype))
    b ≤ a ∧ a-b ≤ h ∧ d-h-k-b ≤ d-k-a ∧
      δ - 2*h - 2*b - r ≤ δ - 2*a - r := by
  have loss := WQRank.loss A S
  dsimp only
  omega

/-- A rank comparison from a concrete pre- and post-composition. -/
theorem factor_rank {V' X' : Type} [AddCommGroup V'] [Module K V']
    [AddCommGroup X'] [Module K X'] [FiniteDimensional K V]
    (L : V →ₗ[K] X) (a : V' →ₗ[K] V) (b : X →ₗ[K] X') :
    finrank K (LinearMap.range (b.comp (L.comp a))) ≤ finrank K (LinearMap.range L) := by
  have sub : LinearMap.range (b.comp (L.comp a)) ≤ LinearMap.range (b.comp (LinearMap.range L).subtype) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨L (a x), a x, rfl⟩,rfl⟩
  apply (Submodule.finrank_mono sub).trans
  have h := (b.comp (LinearMap.range L).subtype).finrank_range_add_finrank_ker
  omega

/-- Each step may have its own source and target spaces. The linear
factorizations are witnesses that a report is an image of a restriction.
u counts the new coordinates used by each partial expansion. -/
theorem iterated {D : ℕ → Type} {Y : ℕ → I → Type}
    [∀ t, AddCommGroup (D t)] [∀ t, Module K (D t)] [∀ t, FiniteDimensional K (D t)]
    [∀ t i, AddCommGroup (Y t i)] [∀ t i, Module K (Y t i)]
    (L : ∀ t i, D t →ₗ[K] Y t i) (S : ∀ t, Submodule K (D t)) (u : ℕ → I → ℕ)
    (steps : ∀ t i, ∃ (a : D (t+1) →ₗ[K] D t) (b : Y t i →ₗ[K] Y (t+1) i),
      L (t+1) i = b.comp ((L t i).comp a))
    (added : ∀ t i, u t i ≤ finrank K (LinearMap.range (L t i))) (n : ℕ) :
    let width := ∑ i, finrank K (LinearMap.range (L 0 i))
    let reduced := finrank K (S n ⧸ LinearMap.ker (WQLinear.joint (L n) (S n)))
    reduced ≤ width ∧ reduced + (∑ i, u n i) ≤ 2*width ∧
      ∀ i, (2 : ℕ)^finrank K (LinearMap.range (L n i)) ≤ 2^finrank K (LinearMap.range (L 0 i)) := by
  have mono (t : ℕ) (i : I) :
      finrank K (LinearMap.range (L t i)) ≤ finrank K (LinearMap.range (L 0 i)) := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      obtain ⟨a,b,h⟩ := steps t i
      rw [h]
      exact (factor_rank _ _ _).trans ih
  have reduced := (WQLinear.joint_bound (L n) (S n)).trans
    (sum_le_sum fun i _ => mono n i)
  have extra : (∑ i, u n i) ≤ ∑ i, finrank K (LinearMap.range (L 0 i)) :=
    sum_le_sum fun i _ => (added n i).trans (mono n i)
  exact ⟨reduced, by omega,
    fun i => pow_le_pow_right₀ (by decide) (mono n i)⟩

#print axioms no_increase
#print axioms iterated
end PvBQP.WQSupport
