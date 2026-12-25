import Mathlib

/-! M5. Disjoint gate supports. Each component may have a different
address space, kernel, output string length and ticket count. -/
namespace PvBQP.Components
open Finset
noncomputable section
variable {I G : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
section Gates
variable [∀ i, Fintype (X i)]

def tensor (s : ∀ i, X i → ℝ) (x : ∀ i, X i) := ∏ i, s i (x i)

variable (owner : G → I) (K : ∀ i, G → X i → X i → ℝ)

/-- The actual amplitude update sums over the previous value of the
component on which the gate acts. -/
def applyGlobal (v : (∀ i, X i) → ℝ) (g : G) (x : ∀ i, X i) :=
  ∑ y, K (owner g) g (x (owner g)) y * v (Function.update x (owner g) y)

def applyLocal (i : I) (u : X i → ℝ) (g : G) (x : X i) :=
  ∑ y, K i g x y * u y

def advance (s : ∀ i, X i → ℝ) (g : G) (i : I) :=
  if i = owner g then applyLocal K i (s i) g else s i

theorem gate (s : ∀ i, X i → ℝ) (g : G) :
    applyGlobal owner K (tensor s) g = tensor (advance owner K s g) := by
  funext x
  have changeOne (y : X (owner g)) :
      tensor s (Function.update x (owner g) y) =
        s (owner g) y * ∏ i ∈ univ.erase (owner g), s i (x i) := by
    rw [tensor, ← mul_prod_erase _ _ (mem_univ (owner g)), Function.update_self]
    congr 1
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  simp only [applyGlobal, changeOne, ← mul_assoc, ← sum_mul]
  rw [tensor, ← mul_prod_erase _ _ (mem_univ (owner g))]
  have same : (∏ i ∈ univ.erase (owner g), advance owner K s g i (x i)) =
      ∏ i ∈ univ.erase (owner g), s i (x i) := by
    exact prod_congr rfl fun i hi => by rw [advance,if_neg (mem_erase.mp hi).1]
  rw [same,advance,if_pos rfl,applyLocal]

/-- This holds for every list, in particular every prefix of a fixed
circuit. Filtering the gates preserves their chronological order. -/
theorem inherited (gs : List G) (s : ∀ i, X i → ℝ) (x : ∀ i, X i) :
    gs.foldl (applyGlobal owner K) (tensor s) x =
      ∏ i, (gs.filter (fun g => decide (i = owner g))).foldl (applyLocal K i) (s i) (x i) := by
  induction gs generalizing s with
  | nil => simp [tensor]
  | cons g gs ih =>
    rw [List.foldl_cons,gate,ih]
    apply prod_congr rfl
    intro i _
    by_cases h : i = owner g
    · subst i
      simp [advance]
    · simp [advance,h]

theorem parity (s mask : ∀ i, X i → ℝ) :
    (∑ x : (∀ i, X i), tensor mask x * tensor s x ^ 2) =
      ∏ i, ∑ y, mask i y * s i y ^ 2 := by
  simp only [tensor, pow_two, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]

end Gates

/-- Rectangular events include every singleton and all marginals.
T i is the entire local ticket space of component i. -/
theorem ticket_law {T : I → Type*} [∀ i, Fintype (T i)]
    (draw : ∀ i, T i → X i) (event : ∀ i, X i → Prop)
    [∀ i, DecidablePred (event i)] (prob : I → ℝ)
    (localLaw : ∀ i, (∑ z, if event i (draw i z) then (1:ℝ) else 0) =
      Fintype.card (T i) * prob i) :
    (∑ z : (∀ i, T i), if ∀ i, event i (draw i (z i)) then (1:ℝ) else 0) =
      (∏ i, (Fintype.card (T i):ℝ)) * ∏ i, prob i := by
  have point (z : ∀ i, T i) :
      (if ∀ i, event i (draw i (z i)) then (1:ℝ) else 0) =
        ∏ i, if event i (draw i (z i)) then (1:ℝ) else 0 := by
    by_cases h : ∀ i, event i (draw i (z i))
    · simp [h]
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
  calc
    _ = ∏ i, ∑ z, if event i (draw i z) then (1:ℝ) else 0 := by
      simp only [point, prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by simp only [localLaw, prod_mul_distrib]

end
end PvBQP.Components
