import PvBQP.QuadLaw

/-! M1. A balanced quadratic has a radical direction outside every
zero subspace. Adding that direction gives the strict dimension bound. -/
namespace PvBQP.ZeroSpace
open Finset Module PvBQP.QuadLaw PvBQP.AffRank

variable {V : Type} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]

theorem isotropic (L : V →ₗ[Bit] Module.Dual Bit V) (k : ℕ)
    (rank : finrank Bit (LinearMap.range L) = 2*k)
    (H : Submodule Bit V) (iso : ∀ x ∈ H, ∀ y ∈ H, L x y = 0) :
    finrank Bit H + k ≤ finrank Bit V := by
  let T := L.comp H.subtype
  have ann : LinearMap.range T ≤ H.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    exact fun y hy => iso x x.property y hy
  have le := Submodule.finrank_mono ann
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq H
  let j : LinearMap.ker T →ₗ[Bit] LinearMap.ker L :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun t : LinearMap.ker L => t.val) h))
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have d := L.finrank_range_add_finrank_ker
  have t := T.finrank_range_add_finrank_ker
  omega

theorem extend_zero (L : V →ₗ[Bit] Module.Dual Bit V) (k : ℕ)
    (rank : finrank Bit (LinearMap.range L) = 2*k)
    (sym : ∀ x y, L x y = L y x)
    (B : Submodule Bit V) (iso : ∀ x ∈ B, ∀ y ∈ B, L x y = 0)
    (outside : ∃ x, L x = 0 ∧ x ∉ B) :
    finrank Bit B + k + 1 ≤ finrank Bit V := by
  let H := B ⊔ LinearMap.ker L
  have lt : B < H := by
    refine lt_of_le_of_ne le_sup_left ?_
    obtain ⟨x,hx,hb⟩ := outside
    intro e
    apply hb
    rw [e]
    exact (show LinearMap.ker L ≤ H from le_sup_right) (show x ∈ LinearMap.ker L from hx)
  have isoh : ∀ x ∈ H, ∀ y ∈ H, L x y = 0 := by
    intro x hx y hy
    obtain ⟨u,hu,r,hr,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v,hv,s,hs,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add L u r,LinearMap.mem_ker.mp hr,add_zero,map_add,iso u hu v hv,
       sym u s,LinearMap.mem_ker.mp hs,LinearMap.zero_apply,zero_add]
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  have nonstrict := isotropic L k rank H isoh
  omega

theorem balanced [Fintype V] (f : V → Bit) (zero : f 0 = 0)
    (bal : ∑ x, sign (f x) = 0)
    (L : V →ₗ[Bit] Module.Dual Bit V) (polar : ∀ x y, pol f x y = L x y)
    (k : ℕ) (rank : finrank Bit (LinearMap.range L) = 2*k)
    (B : Submodule Bit V) (kill : ∀ x ∈ B, f x = 0) :
    finrank Bit B + k + 1 ≤ finrank Bit V := by
  classical
  have sym (x y : V) : L x y = L y x := by
    rw [← polar,← polar,pol,pol,add_comm x y]
    abel
  have quad : quadratic f := by
    intro x y z
    rw [polar,polar,polar,map_add,LinearMap.add_apply]
  have bad : ¬ good f := by
    intro ok
    have h := gauss_square f quad
    rw [bal,if_pos ok] at h
    have z : rad f 0 := by intro x; rw [polar,map_zero]
    have pos : 0 < ∑ x, if rad f x then (1:ℤ) else 0 := by
      apply sum_pos' (fun _ _ => by split <;> norm_num)
      exact ⟨0,mem_univ 0,by rw [if_pos z]; norm_num⟩
    have cp : 0 < (Fintype.card V : ℤ) := by positivity
    have m := mul_pos cp pos
    linarith
  unfold good at bad
  push Not at bad
  obtain ⟨x,hx,hf⟩ := bad
  refine extend_zero L k rank sym B ?_ ⟨x,?_,fun h => hf ((kill x h).trans zero.symm)⟩
  · intro u hu v hv
    rw [← polar,pol,kill _ (B.add_mem hu hv),kill _ hu,kill _ hv,zero]
    simp
  · ext y
    rw [sym,← polar]
    exact hx y

#print axioms balanced
end PvBQP.ZeroSpace
