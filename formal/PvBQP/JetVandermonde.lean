import Mathlib

/-! M3. A lower bound for a single alias class. Eliminate one node at a
time by taking a difference of consecutive moments. This is Lagrange
interpolation applied without constructing a matrix inverse. -/
namespace PvBQP.JetVandermonde
open Finset

variable {K : Type} [DecidableEq K]

noncomputable def moment (x c : K → ℂ) (S : Finset K) (q : ℕ) : ℂ :=
  ∑ k ∈ S, x k ^ q * c k

theorem difference (x c : K → ℂ) (S : Finset K) (j : K) (hj : j ∉ S) (q : ℕ) :
    moment x (fun k => (x k - x j) * c k) S q =
      moment x c (insert j S) (q+1) - x j * moment x c (insert j S) q := by
  unfold moment
  rw [sum_insert hj, sum_insert hj, mul_add, show x j ^ (q+1) * c j =
    x j * (x j ^ q * c j) by rw [pow_succ]; ring, add_sub_add_left_eq_sub,
    mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

/-- C can be taken to be r+1 for the normalized Fourier frequencies. -/
theorem recover (x : K → ℂ) (i : K) (C : ℝ) (pos : 0 ≤ C)
    (unit : ∀ k, ‖x k‖ ≤ 1) (sep : ∀ j, j ≠ i → 2 ≤ C * ‖x i - x j‖)
    (S : Finset K) (hi : i ∉ S) (c : K → ℂ) (E : ℝ) (hn : 0 ≤ E)
    (bound : ∀ q ≤ S.card, ‖moment x c (insert i S) q‖ ≤ E) :
    ‖c i‖ ≤ C ^ S.card * E := by
  induction S using Finset.induction_on generalizing c E with
  | empty => simpa [moment] using bound 0 (Nat.zero_le _)
  | @insert j S hj ih =>
    have ne : j ≠ i := by intro eq; subst j; exact hi (mem_insert_self _ _)
    have h : i ∉ S := fun e => hi (by simp [e])
    have jnot : j ∉ insert i S := by simp [ne,hj]
    let d := fun k => (x k - x j) * c k
    rw [card_insert_of_notMem hj] at bound ⊢
    have b (q : ℕ) (hq : q ≤ S.card) : ‖moment x d (insert i S) q‖ ≤ 2 * E := by
      unfold d
      rw [difference _ _ _ _ jnot, insert_comm j i]
      apply (norm_sub_le _ _).trans
      rw [norm_mul, two_mul]
      exact add_le_add (bound _ (by omega))
        ((mul_le_of_le_one_left (norm_nonneg _) (unit j)).trans (bound _ (by omega)))
    have aux := ih h d (2*E) (by positivity) b
    unfold d at aux
    rw [norm_mul] at aux
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
    calc
      _ ≤ C * ‖x i - x j‖ * ‖c i‖ :=
        mul_le_mul_of_nonneg_right (sep j ne) (norm_nonneg _)
      _ = C * (‖x i - x j‖ * ‖c i‖) := mul_assoc _ _ _
      _ ≤ C * (C ^ S.card * (2 * E)) := mul_le_mul_of_nonneg_left aux pos
      _ = _ := by rw [pow_succ]; ring

theorem lower [Fintype K] (x c : K → ℂ) (r : ℕ)
    (card : Fintype.card K ≤ r+1) (unit : ∀ k, ‖x k‖ ≤ 1)
    (sep : ∀ i j, j ≠ i → 2 ≤ ((r : ℝ) + 1) * ‖x i - x j‖) :
    (∑ i, ‖c i‖^2) ≤ ((r : ℝ)+1) * (((r : ℝ)+1)^r)^2 *
      ∑ q ∈ range (r+1), ‖moment x c univ q‖^2 := by
  let C := (r : ℝ) + 1
  let E := ∑ q ∈ range (r+1), ‖moment x c univ q‖^2
  have nonneg : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have single (i : K) : ‖c i‖^2 ≤ (C^r)^2 * E := by
    let S := univ.erase i
    have h : S.card ≤ r := by
      unfold S
      rw [card_erase_of_mem (mem_univ i), card_univ]
      omega
    have b (q : ℕ) (hq : q ≤ S.card) :
        ‖moment x c (insert i S) q‖ ≤ Real.sqrt E := by
      rw [show insert i S = univ from insert_erase (mem_univ i)]
      apply Real.le_sqrt_of_sq_le
      exact single_le_sum (fun j _ => sq_nonneg ‖moment x c univ j‖) (mem_range.mpr (by omega : q < r+1))
    have hci := recover x i C (by unfold C; positivity) unit (sep i) S
      (notMem_erase _ _) c (Real.sqrt E) (Real.sqrt_nonneg _) b
    have bound := hci.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show 1 ≤ C by unfold C; simp) h) (Real.sqrt_nonneg _))
    have sq := pow_le_pow_left₀ (norm_nonneg _) bound 2
    rwa [mul_pow, Real.sq_sqrt nonneg] at sq
  calc
    _ ≤ ∑ _i : K, (C^r)^2 * E := sum_le_sum fun i _ => single i
    _ = (Fintype.card K : ℝ) * ((C^r)^2 * E) := by simp
    _ ≤ C * ((C^r)^2 * E) := mul_le_mul_of_nonneg_right
      (by unfold C; exact_mod_cast card) (mul_nonneg (sq_nonneg _) nonneg)
    _ = _ := (mul_assoc _ _ _).symm

#print axioms lower
end PvBQP.JetVandermonde
