import PvBQP.JetBand
import PvBQP.M3

/-! M3. Angle pairs exchanged by transport. -/
namespace PvBQP.Perturbed
open JetBand
variable {J A G : Type} [AddCommGroup A] [Group G]

theorem exchange (R : (J → A × A) → G) (add : ∀ a b, R (a+b) = R a * R b)
    (O : G) (u e : J → A)
    (transport : O * R (fun j => (u j,u j + e j)) * O⁻¹ =
      R (fun j => (u j + e j,u j))) :
    (R (fun j => (u j,u j + e j)))⁻¹ * O * R (fun j => (u j,u j + e j)) =
      R (fun j => (e j,-e j)) * O := by
  rw [M3.relative_fold R add O _ _ transport]
  congr 2
  funext j
  exact Prod.ext (add_sub_cancel_left _ _) (by
    change u j - (u j + e j) = -e j
    abel)

theorem count [Fintype J] [DecidableEq A] (e : J → A) (T : Finset J)
    (outside : ∀ j, j ∉ T → e j = 0) (t : ℕ) (limit : T.card ≤ t) :
    (∑ j, ((if e j = 0 then 0 else 1) + (if -e j = 0 then 0 else 1))) + 1 ≤
      2*t+1 := by
  classical
  have each (j : J) :
      (if e j = 0 then (0:ℕ) else 1) + (if -e j = 0 then 0 else 1) ≤
        if j ∈ T then 2 else 0 := by
    by_cases h : j ∈ T
    · rw [if_pos h]; split_ifs <;> omega
    · simp [outside j h,h]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul] at h
  omega

variable {B : Type} [Ring B] [Algebra ℂ B]

theorem degree_two (O : B) (rs : List (Rotor B)) (earlier : Rotor B)
    (constant_freq : ∀ r ∈ rs, r.freq = 0) (freq : earlier.freq.natAbs = 1)
    (L : B →ₗ[ℂ] ℂ) :
    Band 2 (fun t => L (conjugate (folded O rs) [earlier] t)) := by
  have zero : cost rs = 0 := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp [cost,constant_freq r (by simp),ih (fun a ha => constant_freq a (by simp [ha]))]
  have b := effective O rs [earlier] L
  rw [zero,cost,cost,freq] at b
  exact b

#print axioms exchange
#print axioms degree_two
end PvBQP.Perturbed
