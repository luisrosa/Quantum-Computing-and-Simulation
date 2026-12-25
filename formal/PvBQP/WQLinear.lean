import Mathlib

/-! M2. Radical, quotient and packing calculations. -/
namespace PvBQP.WQLinear
open Module LinearMap
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X]

/-- The witness r has been rescaled to evaluate to one. -/
theorem rank_one_radical (B : V →ₗ[K] V →ₗ[K] K) (l : V →ₗ[K] K)
    (sym : ∀ x y, B x y = B y x) (r : V) (hr : B r = 0) (one : l r = 1) :
    ker (B + l.smulRight l) = ker B ⊓ ker l := by
  ext x
  change (B x + l x • l = 0) ↔ B x = 0 ∧ l x = 0
  constructor
  · intro eq
    have h : B x r + l x * l r = 0 := DFunLike.congr_fun eq r
    rw [sym, hr, LinearMap.zero_apply, zero_add, one, mul_one] at h
    rw [h, zero_smul, add_zero] at eq
    exact ⟨eq,h⟩
  · rintro ⟨a,b⟩
    rw [a,b,zero_smul,add_zero]

theorem rank_one_gain [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K)
    (l : V →ₗ[K] K) (sym : ∀ x y, B x y = B y x)
    (r : V) (hr : B r = 0) (one : l r = 1) :
    finrank K (range (B + l.smulRight l)) = finrank K (range B) + 1 := by
  have onto : range l = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    exact ⟨a • r, by rw [map_smul, one, smul_eq_mul, mul_one]⟩
  have sup : ker B ⊔ ker l = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    apply Submodule.mem_sup.mpr
    refine ⟨l x • r, ?_, x - l x • r, ?_, by abel⟩
    · rw [mem_ker, map_smul, hr, smul_zero]
    · rw [mem_ker, map_sub, map_smul, one, smul_eq_mul, mul_one, sub_self]
  have g := (B + l.smulRight l).finrank_range_add_finrank_ker
  rw [rank_one_radical B l sym r hr one] at g
  have t := l.finrank_range_add_finrank_ker
  rw [onto, finrank_top, Module.finrank_self] at t
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ker B) (ker l)
  rw [sup, finrank_top] at h
  have d := B.finrank_range_add_finrank_ker
  omega

/-- D is the orthogonal complement of the common kernel. -/
noncomputable def joint {I : Type*} {W : I → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module K (W i)] (L : ∀ i, V →ₗ[K] W i) (D : Submodule K V) :
    D →ₗ[K] ∀ i, range (L i) :=
  LinearMap.pi fun i => (L i).rangeRestrict.comp D.subtype

theorem joint_kernel {I : Type*} {W : I → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module K (W i)] (L : ∀ i, V →ₗ[K] W i) (D : Submodule K V) (x : D) :
    x ∈ ker (joint L D) ↔ ∀ i, L i x = 0 := by
  rw [mem_ker]
  constructor
  · intro h i
    exact congrArg Subtype.val (congrFun h i)
  · intro h
    funext i
    exact Subtype.ext (h i)

/-- The quotient equivalence realizes the induced injection. -/
theorem joint_bound [FiniteDimensional K V] {I : Type*} [Fintype I]
    {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (L : ∀ i, V →ₗ[K] W i) (D : Submodule K V) :
    finrank K (D ⧸ ker (joint L D)) ≤ ∑ i, finrank K (range (L i)) := by
  classical
  rw [(joint L D).quotKerEquivRange.finrank_eq]
  apply (Submodule.finrank_le (range (joint L D))).trans
  rw [Module.finrank_pi_fintype]

/-- Pull back the inverse polarization along J. -/
noncomputable def dual (P : V →ₗ[K] V →ₗ[K] K) (J : X →ₗ[K] V) : X →ₗ[K] X →ₗ[K] K :=
  J.dualMap.comp (P.comp J)

theorem dual_kernel (P : V →ₗ[K] V →ₗ[K] K) (J : X →ₗ[K] V) (x : X) :
    x ∈ ker (dual P J) ↔ J x ∈ range J ∧ ∀ y ∈ range J, P (J x) y = 0 := by
  rw [mem_ker]
  constructor
  · intro h
    refine ⟨⟨x,rfl⟩, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact DFunLike.congr_fun h t
  · intro h
    apply LinearMap.ext
    intro y
    exact h.2 _ ⟨y,rfl⟩

theorem dual_nondegenerate (P : V →ₗ[K] V →ₗ[K] K) (inj : Function.Injective P)
    (J : X →ₗ[K] V) (onto : Function.Surjective J) :
    ker (dual P J) = ker J := by
  ext x
  rw [dual_kernel, mem_ker]
  constructor
  · intro h
    apply inj
    rw [map_zero]
    apply LinearMap.ext
    intro y
    exact h.2 y (onto y)
  · intro h
    exact ⟨⟨x,rfl⟩, by intro y _; rw [h,map_zero,LinearMap.zero_apply]⟩

theorem dual_rank [FiniteDimensional K X] [FiniteDimensional K V]
    (P : V →ₗ[K] V →ₗ[K] K) (inj : Function.Injective P)
    (J : X →ₗ[K] V) (onto : Function.Surjective J) :
    finrank K (range (dual P J)) = finrank K V := by
  have d := (dual P J).finrank_range_add_finrank_ker
  rw [dual_nondegenerate P inj J onto] at d
  have j := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at j
  omega

/-- If no factor can extend a direct sum S, then S resolves them all.
Nonzero factors already included also meet S nontrivially. -/
theorem resolves {I J : Type*} (lines : I → V) (planes : J → Submodule K V)
    (S : Submodule K V)
    (maxLine : ∀ i, ¬ Disjoint S (Submodule.span K {lines i}))
    (maxPlane : ∀ j, ¬ Disjoint S (planes j)) :
    Submodule.span K (Set.range lines) ≤ S ∧ ∀ j, S ⊓ planes j ≠ ⊥ := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_contra bad
    apply maxLine i
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    by_cases zero : a = 0
    · rw [zero, zero_smul]
    · have z := S.smul_mem a⁻¹ hx
      rw [smul_smul, inv_mul_cancel₀ zero, one_smul] at z
      exact (bad z).elim
  · exact fun j h => maxPlane j (disjoint_iff.mpr h)

#print axioms rank_one_gain
#print axioms dual_rank
#print axioms joint_bound
#print axioms resolves
end PvBQP.WQLinear
