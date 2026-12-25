import Mathlib

namespace BlockCheck
open Finset
variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype I] [Fintype J]
variable (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K)
variable (E : I → Module.End K V) (D : J → Module.End K V)
variable (Q : Module.End K V)

def Derives : Prop := ∀ x y z, T (Q x) y z + T x (Q y) z + T x y (Q z) = 0

theorem derive_of_support (q : J → K)
    (split : ∀ x y z, T x y z = ∑ i, T (E i x) (E i y) (E i z))
    (total : ∀ x, ∑ j, D j x = x)
    (eig : ∀ j x, Q (D j x) = q j • D j x)
    (active : ∀ i j k l x y z,
      T (E i (D j x)) (E i (D k y)) (E i (D l z)) ≠ 0 → q j + q k + q l = 0) :
    Derives T Q := by
  intro x y z
  have step (j k l : J) :
      T (Q (D j x)) (D k y) (D l z) + T (D j x) (Q (D k y)) (D l z) +
      T (D j x) (D k y) (Q (D l z)) = 0 := by
    simp only [eig, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← add_mul, ← add_mul, split, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : T (E i (D j x)) (E i (D k y)) (E i (D l z)) = 0
    · rw [h, mul_zero]
    · rw [active i j k l x y z h, zero_mul]
  rw [← total x, ← total y, ← total z]
  simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib, step,
    Finset.sum_const_zero]

theorem commute_of_derive (der : Derives T Q)
    (move₂ : ∀ i x y z, T (E i x) y z = T x (E i y) z)
    (move₃ : ∀ i x y z, T (E i x) y z = T x y (E i z))
    (sumE : ∀ x, ∑ i, E i x = x)
    (orth : ∀ i j x, i ≠ j → E i (E j x) = 0)
    (idem : ∀ i x, E i (E i x) = E i x)
    (faithful : ∀ x w, (∀ y z, T x y z = T w y z) → x = w)
    (i : I) (x : V) : Q (E i x) = E i (Q x) := by
  classical
  have off (j k : I) (h : j ≠ k) : E j (Q (E k x)) = 0 := by
    apply faithful
    intro y z
    have a := der (E k x) (E j y) (E j z)
    rw [← move₃ j (E k x), ← move₂ j (E k x), orth j k x h] at a
    rw [← move₂ j, ← move₃ j, idem j] at a
    simpa using a
  have left : Q (E i x) = E i (Q (E i x)) := by
    conv => lhs; rw [← sumE (Q (E i x))]
    exact Finset.sum_eq_single_of_mem i (mem_univ _) (fun j _ h => off j i h)
  rw [left]
  conv => rhs; rw [← sumE x, map_sum, map_sum]
  symm
  exact Finset.sum_eq_single_of_mem i (mem_univ _) (fun j _ h => off i j h.symm)

theorem eig_of_sum (q : J → K)
    (formula : ∀ x, Q x = ∑ j, q j • D j x)
    (orth : ∀ i j x, i ≠ j → D i (D j x) = 0)
    (idem : ∀ i x, D i (D i x) = D i x)
    (j : J) (x : V) : Q (D j x) = q j • D j x := by
  classical
  rw [formula, Finset.sum_eq_single_of_mem j (mem_univ _), idem]
  intro k _ h
  rw [orth k j x h, smul_zero]

theorem even_of_row (p a b c : ℕ) (h : 2*p + a + b + c = 2) :
    (a : ZMod 2) + b + c = 0 := by
  have eq := congrArg (fun t : ℕ => (t : ZMod 2)) h
  have two : (2 : ZMod 2) = 0 := by decide
  simpa [Nat.cast_add, Nat.cast_mul, two] using eq

omit [Fintype I] [Fintype J] in
theorem product_eig (q : J → K)
    (comm : ∀ i x, Q (E i x) = E i (Q x))
    (eig : ∀ j x, Q (D j x) = q j • D j x)
    (i : I) (j : J) (x : V) : Q (E i (D j x)) = q j • E i (D j x) := by
  rw [comm, eig, map_smul]

variable {U : Type} [AddCommGroup U] [Module (ZMod 2) U]

theorem row_commutes
    (F : U →ₗ[ZMod 2] U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2)
    (A : I → Module.End (ZMod 2) U) (B : J → Module.End (ZMod 2) U)
    (R : Module.End (ZMod 2) U) (p : I → ℕ) (q : J → ℕ)
    (sa : ∀ x, ∑ i, A i x = x) (sb : ∀ x, ∑ j, B j x = x)
    (oa : ∀ i j x, i ≠ j → A i (A j x) = 0)
    (ob : ∀ i j x, i ≠ j → B i (B j x) = 0)
    (ia : ∀ i x, A i (A i x) = A i x) (ib : ∀ j x, B j (B j x) = B j x)
    (move₂ : ∀ i x y z, F (A i x) y z = F x (A i y) z)
    (move₃ : ∀ i x y z, F (A i x) y z = F x y (A i z))
    (faithful : ∀ x w, (∀ y z, F x y z = F w y z) → x = w)
    (formula : ∀ x, R x = ∑ j, (q j : ZMod 2) • B j x)
    (row : ∀ i j k l x y z,
      F (A i (B j x)) (A i (B k y)) (A i (B l z)) ≠ 0 →
      2*p i + q j + q k + q l = 2) :
    ∀ i x, R (A i x) = A i (R x) := by
  have split (x y z : U) : F x y z = ∑ i, F (A i x) (A i y) (A i z) := by
    conv => lhs; rw [← sa x, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← move₂ i (A i x), ia, ← move₃ i (A i x), ia]
  apply commute_of_derive F A R _ move₂ move₃ sa oa ia faithful
  apply derive_of_support F A B R (fun j => (q j : ZMod 2)) split sb
    (eig_of_sum B R _ formula ob ib)
  intro i j k l x y z h
  exact even_of_row _ _ _ _ (row i j k l x y z h)

#print axioms row_commutes
#print axioms eig_of_sum
#print axioms even_of_row
#print axioms product_eig
#print axioms derive_of_support
#print axioms commute_of_derive
end BlockCheck
