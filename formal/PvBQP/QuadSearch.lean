import PvBQP.QuadSlice

/-! M4. Completeness of the row search in the common-factor branch.
E is the vector space of coefficients in an independent family. -/
namespace PvBQP.QuadSearch
open Module Submodule PvBQP.AffRank PvBQP.QuadSlice

variable {V E : Type} [AddCommGroup V] [AddCommGroup E] [Module Bit E]

def killed (B : E →ₗ[Bit] (V → V → Bit)) (a : V →+ Bit) : Submodule Bit E where
  carrier := {u | ∀ x y, a x = 0 → a y = 0 → B u x y = 0}
  zero_mem' := by intro x y _ _; simp
  add_mem' := by
    intro r s hr hs x y hx hy
    rw [map_add, Pi.add_apply, Pi.add_apply, hr x y hx hy, hs x y hx hy,zero_add]
  smul_mem' := by
    intro c r hr x y hx hy
    rcases dichotomy c with h|h
    · simp [h]
    · rw [h,one_smul]
      exact hr x y hx hy

theorem appears (a b : V →+ Bit) (x y : V) (unit : wedge a b x y = 1) :
    ∃ v, ∀ t, wedge a b v t = a t := by
  have truth : ∀ i j k l : Bit, i*l-j*k = 1 →
      (i=0 ∧ k=1) ∨ (j=0 ∧ l=1) ∨ (i+j=0 ∧ k+l=1) := by decide
  have point : ∃ v, a v = 0 ∧ b v = 1 := by
    rcases truth (a x) (a y) (b x) (b y) unit with u|u|u
    · exact ⟨x,u⟩
    · exact ⟨y,u⟩
    · exact ⟨x+y,by rw [map_add,u.1],by rw [map_add,u.2]⟩
  obtain ⟨v,hv,kv⟩ := point
  refine ⟨v,?_⟩
  intro t
  rw [wedge,hv,kv,zero_mul,mul_one]
  exact (by decide : ∀ i : Bit, 0-i=i) _

variable [FiniteDimensional Bit E]

theorem hit (A T : Submodule Bit E) (c : ℕ)
    (large : finrank Bit E ≤ finrank Bit A + c) (probe : finrank Bit T = c+1) :
    ∃ u, u ∈ A ∧ u ∈ T ∧ u ≠ 0 := by
  by_contra! none
  have eq : A ⊓ T = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    simp [none u hu.1 hu.2]
  have e := Submodule.finrank_sup_add_finrank_inf_eq A T
  have bound := Submodule.finrank_le (A ⊔ T)
  rw [eq] at e
  simp only [finrank_bot,add_zero] at e
  omega

/-- Some nonzero member of the probe has the true common factor as
a row. The restriction kernel computed for that row is large enough. -/
theorem discover (B : E →ₗ[Bit] (V → V → Bit)) (inj : Function.Injective B)
    (A T : Submodule Bit E) (c : ℕ)
    (large : finrank Bit E ≤ finrank Bit A + c) (probe : finrank Bit T = c+1)
    (a : V →+ Bit) (common : ∀ u ∈ A, ∃ b, ∀ x y, B u x y = wedge a b x y) :
    ∃ u ∈ T, u ≠ 0 ∧ (∃ v, ∀ t, B u v t = a t) ∧
      finrank Bit E ≤ finrank Bit (killed B a) + c := by
  obtain ⟨u,hu,ht,ne⟩ := hit A T c large probe
  obtain ⟨b,hb⟩ := common u hu
  have some : ∃ x y, B u x y = 1 := by
    by_contra! zero
    apply ne
    apply inj
    rw [map_zero]
    funext x y
    exact (dichotomy _).resolve_right (zero x y)
  obtain ⟨x,y,hxy⟩ := some
  obtain ⟨v,hv⟩ := appears a b x y ((hb x y).symm.trans hxy)
  have sub : A ≤ killed B a := by
    intro w hw
    obtain ⟨d,hd⟩ := common w hw
    intro i j hi hj
    simp [hd,wedge,hi,hj]
  exact ⟨u,ht,ne,⟨v,fun t => (hb v t).trans (hv t)⟩,
    large.trans (Nat.add_le_add_right (Submodule.finrank_mono sub) _)⟩

#print axioms discover
end PvBQP.QuadSearch
