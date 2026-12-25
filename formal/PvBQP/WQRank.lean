import Mathlib

/-! M2. Rank accounting by kernels and quotients. The first identity is
also the rank loss formula for a compatibility map restricted to a slice. -/
namespace PvBQP.WQRank
open Module LinearMap

variable {K V X Y Z : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

theorem restrict_rank [FiniteDimensional K V] (A : V →ₗ[K] Y) (S : Submodule K V) :
    finrank K (range (A.comp S.subtype)) + finrank K (S ⊓ ker A : Submodule K V) =
      finrank K S := by
  let T := ker (A.comp S.subtype)
  let i := S.subtype.comp T.subtype
  have inj : Function.Injective i := by
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  have ran : range i = S ⊓ ker A := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.val.property,v.property⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨⟨x,h⟩,k⟩,rfl⟩
  rw [← ran, LinearMap.finrank_range_of_inj inj]
  exact (A.comp S.subtype).finrank_range_add_finrank_ker

theorem loss [FiniteDimensional K V] (A : V →ₗ[K] Y) (S : Submodule K V) :
    finrank K (range (A.comp S.subtype)) ≤ finrank K (range A) ∧
    finrank K (range A) - finrank K (range (A.comp S.subtype)) ≤
      finrank K V - finrank K S := by
  have h := restrict_rank A S
  have g := A.finrank_range_add_finrank_ker
  have a := Submodule.finrank_mono (show (S ⊓ ker A : Submodule K V) ≤ ker A from inf_le_right)
  have b := Submodule.finrank_le S
  have c : range (A.comp S.subtype) ≤ range A := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  exact ⟨Submodule.finrank_mono c, by omega⟩

theorem stacked [FiniteDimensional K V] (A : V →ₗ[K] Y) (B : V →ₗ[K] Z) :
    finrank K (range (A.prod B)) =
      finrank K (range A) + finrank K (range (B.comp (ker A).subtype)) := by
  have k : ker (A.prod B) = ker A ⊓ ker B := by
    ext x
    change (A x,B x) = (0,0) ↔ A x = 0 ∧ B x = 0
    exact ⟨Prod.mk.inj, fun h => Prod.ext h.1 h.2⟩
  have h := (A.prod B).finrank_range_add_finrank_ker
  rw [k] at h
  have r := restrict_rank B (ker A)
  have s := A.finrank_range_add_finrank_ker
  omega

theorem modulo_rank [FiniteDimensional K Y] (D : Y →ₗ[K] Z) (A : V →ₗ[K] Y) :
    finrank K (ker D ⊔ range A : Submodule K Y) =
      finrank K (ker D) + finrank K (range (D.comp A)) := by
  have h := restrict_rank D (range A)
  have e : range (D.comp (range A).subtype) = range (D.comp A) := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨x,hx⟩ := v.property
      exact ⟨x, congrArg D hx⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨A x, x, rfl⟩,rfl⟩
  rw [e, inf_comm] at h
  have r := Submodule.finrank_sup_add_finrank_inf_eq (ker D) (range A)
  omega

noncomputable def upperBlock (B : V →ₗ[K] Y) (J : X →ₗ[K] Y) : (V × X) →ₗ[K] Y :=
  B.comp (LinearMap.fst K V X) + J.comp (LinearMap.snd K V X)

noncomputable def lowerBlock (D : V →ₗ[K] Z) (X : Type) [AddCommGroup X] [Module K X] :
    (V × X) →ₗ[K] Z := D.comp (LinearMap.fst K V X)

theorem first_range (B : V →ₗ[K] Y) (J : X →ₗ[K] Y) :
    range (upperBlock B J) = range B ⊔ range J := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact Submodule.mem_sup.mpr ⟨B x,⟨x,rfl⟩,J y,⟨y,rfl⟩,rfl⟩
  · intro h
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨(x,y),rfl⟩

variable {U T : Type} [AddCommGroup U] [Module K U] [AddCommGroup T] [Module K T]

/-- R measures compatibility modulo the image of B. L is a solution
operator on the compatible part of the new coordinates. -/
theorem residual (B : V →ₗ[K] Y) (J : X →ₗ[K] Y) (D : V →ₗ[K] Z)
    (R : Y →ₗ[K] U) (compat : ker R = range B)
    (L : ker (R.comp J) →ₗ[K] V) (solve : ∀ x, B (L x) = J x.val) :
    range ((lowerBlock D X).comp (ker (upperBlock B J)).subtype) =
      range (D.comp (ker B).subtype) ⊔ range (D.comp L) := by
  ext z
  constructor
  · rintro ⟨⟨⟨v,x⟩,hx⟩,rfl⟩
    change B v + J x = 0 at hx
    have h : x ∈ ker (R.comp J) := by
      change J x ∈ ker R
      rw [compat]
      refine ⟨-v, ?_⟩
      rw [map_neg]
      calc
        _ = J x - (B v + J x) := by abel
        _ = _ := by rw [hx,sub_zero]
    let y : ker (R.comp J) := ⟨x,h⟩
    have kv : v + L y ∈ ker B := by rw [mem_ker, map_add, solve]; exact hx
    apply Submodule.mem_sup.mpr
    refine ⟨D (v + L y), ⟨⟨_,kv⟩,rfl⟩, D (L (-y)), ⟨-y,rfl⟩, ?_⟩
    change D (v + L y) + D (L (-y)) = D v
    rw [map_add, map_neg, map_neg]
    abel
  · intro h
    obtain ⟨_,⟨w,rfl⟩,_,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    have hz : (w.val + L x, -x.val) ∈ ker (upperBlock B J) := by
      change B (w.val + L x) + J (-x.val) = 0
      rw [map_add, show B w.val = 0 from w.property, zero_add, solve, map_neg, add_neg_cancel]
    exact ⟨⟨_,hz⟩,map_add D w.val (L x)⟩

theorem block_rank [FiniteDimensional K V] [FiniteDimensional K X]
    [FiniteDimensional K Y] [FiniteDimensional K Z]
    (B : V →ₗ[K] Y) (J : X →ₗ[K] Y) (D : V →ₗ[K] Z)
    (R : Y →ₗ[K] U) (compat : ker R = range B)
    (L : ker (R.comp J) →ₗ[K] V) (solve : ∀ x, B (L x) = J x.val)
    (P : Z →ₗ[K] T) (reduce : ker P = range (D.comp (ker B).subtype)) :
    finrank K (range ((upperBlock B J).prod (lowerBlock D X))) =
      finrank K (range B) + finrank K (range (R.comp J)) +
        finrank K (range (D.comp (ker B).subtype)) + finrank K (range (P.comp (D.comp L))) := by
  have h := modulo_rank R J
  rw [compat] at h
  have g := modulo_rank P (D.comp L)
  rw [reduce] at g
  rw [stacked, first_range, residual B J D R compat L solve, h, g]
  omega

/-- Restricting a functional to the kernel is exactly the projection
modulo the image of the transposed form. -/
theorem annihilator [FiniteDimensional K X] (B : V →ₗ[K] X →ₗ[K] K) :
    ker (ker B).subtype.dualMap = range B.flip := by
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, Submodule.range_subtype,
    LinearMap.dualAnnihilator_ker_eq_range_flip]

noncomputable def compatMap (B : V →ₗ[K] V →ₗ[K] K) (J : X →ₗ[K] V →ₗ[K] K) :=
  (ker B).subtype.dualMap.comp J

/-- The augmented polarization has rank r+2a+b, where b is the rank
of the form on compatible coordinates obtained from any linear lift. -/
theorem augmented [FiniteDimensional K V] [FiniteDimensional K X]
    (B : V →ₗ[K] V →ₗ[K] K) (sym : B.flip = B) (J : X →ₗ[K] V →ₗ[K] K)
    (L : ker (compatMap B J) →ₗ[K] V) (solve : ∀ x, B (L x) = J x.val) :
    finrank K (range ((upperBlock B J).prod (lowerBlock J.flip X))) =
      finrank K (range B) + 2 * finrank K (range (compatMap B J)) +
        finrank K (range ((ker (compatMap B J)).subtype.dualMap.comp (J.flip.comp L))) := by
  have h : ker (ker B).subtype.dualMap = range B := (annihilator B).trans (by rw [sym])
  have e : ker (ker (compatMap B J)).subtype.dualMap =
      range (J.flip.comp (ker B).subtype) := annihilator (compatMap B J)
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (ker (compatMap B J))
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at a
  have d := (compatMap B J).finrank_range_add_finrank_ker
  have eq : finrank K (range (J.flip.comp (ker B).subtype)) =
      finrank K (range (compatMap B J)) := by
    change finrank K (range (compatMap B J).flip) = _
    exact Nat.add_left_cancel ((a.trans d.symm).trans (Nat.add_comm _ _))
  rw [block_rank B J J.flip _ h L solve _ e,eq]
  unfold compatMap
  omega

theorem corrected (t a b r r' : ℕ) (rank : r' = r+2*a+b) (le : b+a ≤ t) :
    (t : ℤ) * 2 - r' + r = 2 * (t - (a : ℤ)) - b ∧
      (t : ℤ) - a ≤ 2 * (t : ℤ) - r' + r ∧ 2 * (t : ℤ) - r' + r ≤ 2 * (t - (a : ℤ)) := by
  omega

#print axioms augmented
#print axioms loss
end PvBQP.WQRank
