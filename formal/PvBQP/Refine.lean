import Mathlib

/-! M2. Simultaneous affine-hull propagation. A group is represented in
one common observation space, repeating its map for its individual tests. -/
namespace PvBQP.Refine
open AffineSubspace Module
abbrev K := ZMod 2
variable {V Y I : Type} [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  (L : I → V →ᵃ[K] Y) (D : I → Set Y)

noncomputable def refineOnce (F : AffineSubspace K V) : AffineSubspace K V :=
  F ⊓ ⨅ i, (affineSpan K ((L i '' (F : Set V)) ∩ D i)).comap (L i)

theorem contract (F : AffineSubspace K V) : refineOnce L D F ≤ F := inf_le_left

theorem retain (F : AffineSubspace K V) (x : V) (h : x ∈ F) (ok : ∀ i, L i x ∈ D i) :
    x ∈ refineOnce L D F := by
  rw [refineOnce,mem_inf_iff,mem_iInf_iff]
  refine ⟨h,fun i => mem_comap.mpr ?_⟩
  exact subset_affineSpan K _ ⟨⟨x,h,rfl⟩,ok i⟩

theorem compare (E : I → Set Y) (stronger : ∀ i, D i ⊆ E i)
    {F G : AffineSubspace K V} (sub : F ≤ G) : refineOnce L D F ≤ refineOnce L E G := by
  intro x hx
  rw [refineOnce,mem_inf_iff,mem_iInf_iff] at hx ⊢
  refine ⟨sub hx.1,fun i => mem_comap.mpr ?_⟩
  have le : (L i '' (F : Set V)) ∩ D i ⊆ (L i '' (G : Set V)) ∩ E i := by
    rintro _ ⟨⟨y,hy,rfl⟩,hd⟩
    exact ⟨⟨y,sub hy,rfl⟩,stronger i hd⟩
  exact (affineSpan_mono K le) (mem_comap.mp (hx.2 i))

noncomputable def run (F : AffineSubspace K V) : ℕ → AffineSubspace K V
  | 0 => F
  | n+1 => refineOnce L D (run F n)

theorem nested (F : AffineSubspace K V) (n : ℕ) : run L D F n ≤ F := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (contract L D _).trans ih

theorem valid (F : AffineSubspace K V) (x : V) (ok : ∀ i, L i x ∈ D i) (n : ℕ) :
    x ∈ run L D F n ↔ x ∈ F := by
  refine ⟨fun h => nested L D F n h, fun h => ?_⟩
  induction n with
  | zero => exact h
  | succ n ih => exact retain L D _ x ih ok

theorem grouped (E : I → Set Y) (stronger : ∀ i, D i ⊆ E i)
    (F : AffineSubspace K V) (n : ℕ) : run L D F n ≤ run L E F n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact compare L D E stronger ih

variable [FiniteDimensional K V]

theorem decreases (F : AffineSubspace K V) (n : ℕ)
    (changed : run L D F (n+1) ≠ run L D F n) :
    n + finrank K (run L D F n).direction ≤ finrank K F.direction := by
  induction n with
  | zero => simp only [run,zero_add]; exact le_rfl
  | succ n ih =>
    have prev : run L D F (n+1) ≠ run L D F n := by
      intro eq
      exact changed (congrArg (refineOnce L D) eq)
    have ne : run L D F (n+1) ≠ ⊥ := by
      intro eq
      apply changed
      exact le_antisymm (contract L D _) (by rw [eq]; exact bot_le)
    have lt : run L D F (n+1) < run L D F n := lt_of_le_of_ne (contract L D _) prev
    have drop := Submodule.finrank_lt_finrank_of_lt
      (direction_lt_of_nonempty lt ((nonempty_iff_ne_bot _).mpr ne))
    have h := ih prev
    omega

theorem stable (F : AffineSubspace K V) (n : ℕ) (steps : finrank K F.direction < n) :
    run L D F (n+1) = run L D F n := by
  by_contra h
  have bound := decreases L D F n h
  omega

theorem rank_bound (F : AffineSubspace K V) (n : ℕ) (C : V →ₗ[K] Y) :
    finrank K ((run L D F n).direction.map C) ≤ finrank K (F.direction.map C) :=
  Submodule.finrank_mono (Submodule.map_mono (direction_le (nested L D F n)))

#print axioms valid
#print axioms grouped
#print axioms stable
end PvBQP.Refine
