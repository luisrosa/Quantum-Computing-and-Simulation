import PvBQP.AffExample

/-! M1. Products of the six-coordinate examples. The direct sum of
the cubic forms is tested against directions supported on one block. -/
namespace PvBQP.AffBlocks
open Finset PvBQP.AffExample

variable {I : Type} [Fintype I] [DecidableEq I]

def phase (a b : I → B) : ℤ := ∏ i, s (a i) (b i)

theorem amplitude (b : I → B) :
    (∑ a, phase a b) = if (∀ i, b i = o) then (8:ℤ)^Fintype.card I else 0 := by
  unfold phase
  rw [← Fintype.prod_sum (fun i t => s t (b i))]
  by_cases h : ∀ i, b i = o
  · simp [AffExample.amplitude,h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by rw [AffExample.amplitude, if_neg hi])

theorem balanced (v : I → B) (i : I) (nz : v i ≠ o) :
    (∑ a, ∑ b, phase a b * phase (fun j => plus (a j) (v j)) b) = 0 := by
  let g := fun j x y => s x y * s (plus x (v j)) y
  calc
    _ = ∑ a : I → B, ∏ j, ∑ y, g j (a j) y := by
      apply sum_congr rfl
      intro a _
      rw [Fintype.prod_sum (fun j y => g j (a j) y)]
      simp only [g,phase,prod_mul_distrib]
    _ = ∏ j, ∑ x, ∑ y, g j x y := (Fintype.prod_sum (fun j x => ∑ y, g j x y)).symm
    _ = 0 := prod_eq_zero (mem_univ i) (AffExample.balanced (v i) nz)

/-- One reduction can be applied even when other blocks are active. -/
theorem shear_one (a b : I → B) (i : I) (nz : b i ≠ o) :
    phase (Function.update a i (plus (a i) (b i))) b = -phase a b := by
  unfold phase
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => s (a j) (b j)) (mem_univ i)]
  rw [Function.update_self, cancellation _ _ nz, neg_mul]
  congr 2
  exact prod_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])

theorem no_radical (u : I → V)
    (vanish : ∀ v w : I → V,
      (∑ i, if polar (u i) (v i) (w i) then (1:ZMod 2) else 0) = 0) :
    ∀ i, u i = (o,o) := by
  intro i
  apply AffExample.no_radical
  intro a b
  have zero (r : V) : polar r (o,o) (o,o) = false := by
    simp [polar,AffExample.deriv,shift,plus,o]
  have h := vanish (fun j => if j = i then a else (o,o))
    (fun j => if j = i then b else (o,o))
  rw [sum_eq_single_of_mem i (mem_univ i)] at h
  · cases e : polar (u i) a b
    · rfl
    · simp [e] at h
  · intro j _ hj
    simp [hj,zero]

#print axioms balanced
#print axioms amplitude
#print axioms no_radical
end PvBQP.AffBlocks
