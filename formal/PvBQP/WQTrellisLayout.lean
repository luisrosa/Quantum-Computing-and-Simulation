import Mathlib

/-! M2. The fixed-table layout reduction. Zero columns preserve every
cut rank while the two auxiliary bits enforce t = 0 in the signed sum. -/
namespace PvBQP.TrellisLayout
open Finset
noncomputable section

def weight (t : Bool) (p : Bool × Bool) : ℝ :=
  if t = false ∧ p = (false,false) then 3/4
  else if (t.toNat + p.1.toNat + p.2.toNat) % 2 = 1 then 1/4 else -1/4

theorem auxiliary (t : Bool) :
    (∑ p, weight t p) = if t = false then 1 else 0 := by
  cases t <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, weight]

theorem collapse {m : ℕ} (t : Fin m → Bool) :
    (∑ z : Fin m → Bool × Bool, ∏ j, weight (t j) (z j)) =
      if t = (fun _ => false) then 1 else 0 := by
  calc
    _ = ∏ j, ∑ p, weight (t j) p := by
      simp only [prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by
      simp only [auxiliary]
      by_cases e : t = (fun _ => false)
      · subst t
        simp
      · rw [if_neg e]
        obtain ⟨i,h⟩ := not_forall.mp (mt funext e)
        exact prod_eq_zero (mem_univ i) (if_neg h)

/-- Homogeneity is the only property needed, so this applies to every
kernel of a binary matrix. -/
theorem constant_target {m : ℕ} (admissible : Finset (Fin m → Bool))
    (zero : (fun _ => false) ∈ admissible) :
    (∑ t ∈ admissible, ∑ z : Fin m → Bool × Bool, ∏ j, weight (t j) (z j)) = 1 := by
  simp only [collapse]
  simp [zero]

variable {I V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable (a : I → V)

def column (p : I × Fin 3) : V := if p.2 = 0 then a p.1 else 0

theorem span_equal (s : Set I) :
    Submodule.span (ZMod 2) (column a '' {p | p.1 ∈ s}) =
      Submodule.span (ZMod 2) (a '' s) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,hi,rfl⟩
    by_cases e : j = 0
    · subst j
      exact Submodule.subset_span ⟨i,hi,by simp [column]⟩
    · simp [column,e]
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Submodule.subset_span ⟨(i,0),hi,by simp [column]⟩

def rankOn (s : Set I) :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (a '' s))

def connectivity (s : Set I) := rankOn a s + rankOn a sᶜ - rankOn a Set.univ

theorem cut (s : Set I) :
    connectivity (column a) {p | p.1 ∈ s} = connectivity a s := by
  have comp : ({p : I × Fin 3 | p.1 ∈ s} : Set (I × Fin 3))ᶜ = {p | p.1 ∈ sᶜ} := rfl
  have all : (Set.univ : Set (I × Fin 3)) = {p | p.1 ∈ (Set.univ : Set I)} := rfl
  unfold connectivity
  rw [comp,all]
  unfold rankOn
  rw [span_equal,span_equal,span_equal]

/-- A complete-block ordering has exactly the old maximum, for every
family of prefix sets. Thus the feasible width thresholds coincide. -/
theorem layout {J : Type*} [Fintype J] (prefixes : J → Set I) :
    (univ.sup fun j => connectivity (column a) {p | p.1 ∈ prefixes j}) =
      univ.sup fun j => connectivity a (prefixes j) := by
  simp only [cut]

end
end PvBQP.TrellisLayout
