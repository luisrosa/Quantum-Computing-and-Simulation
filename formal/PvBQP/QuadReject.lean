import PvBQP.QuadTickets

/-! M4. Conditional ticket sampling. Rejection takes place before the
prefix walk and uses the least enclosing power of two. -/
namespace PvBQP.QuadReject
open Finset PvBQP.Tickets
noncomputable section

theorem enclosing (n b : ℕ) (pos : 0 < n) (bound : n ≤ 2^b) :
    ∃ k ≤ b, n ≤ 2^k ∧ 2^k < 2*n := by
  induction b with
  | zero => exact ⟨0,le_rfl,bound,by simp; omega⟩
  | succ b ih =>
    by_cases h : n ≤ 2^b
    · obtain ⟨k,le,p⟩ := ih h
      exact ⟨k,by omega,p⟩
    · refine ⟨b+1,le_rfl,bound,?_⟩
      rw [pow_succ]
      omega

/-- m is the number of equally likely proposals in one attempt, n the
number accepted and w the number accepted with a specified output. -/
def probability (m n w : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => w / m + (1-n/m) * probability m n w t

def attempts (m n : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => 1 + (1-n/m) * attempts m n t

theorem truncate (m n w : ℝ) (pos : 0 < n) (hi : n ≤ m)
    (lo : m < 2*n) (wlo : 0 ≤ w) (whi : w ≤ n) (t : ℕ) :
    probability m n w t * n = w * (1-(1-n/m)^t) ∧
      |probability m n w t - w/n| ≤ (1/2:ℝ)^t ∧ attempts m n t ≤ 2 := by
  have mp : 0 < m := pos.trans_le hi
  have ok : 0 ≤ 1-n/m := sub_nonneg.mpr ((div_le_iff₀ mp).mpr (by linarith))
  have small : 1-n/m ≤ 1/2 := by
    have h : 1/2 ≤ n/m := (le_div_iff₀ mp).mpr (by linarith)
    linarith
  have eq : probability m n w t * n = w * (1-(1-n/m)^t) := by
    induction t with
    | zero => simp [probability]
    | succ t ih =>
      rw [probability,add_mul,mul_assoc (1-n/m),ih,pow_succ]
      field_simp
      ring
  refine ⟨eq, ?_, ?_⟩
  · have diff : probability m n w t - w/n = -(w/n * (1-n/m)^t) := by
      apply mul_right_cancel₀ pos.ne'
      rw [sub_mul, eq, div_mul_cancel₀ _ pos.ne', neg_mul, mul_right_comm (w/n),
        div_mul_cancel₀ _ pos.ne']
      ring
    rw [diff,abs_neg,abs_of_nonneg (by positivity : 0 ≤ w/n * (1-n/m)^t)]
    calc
      _ ≤ 1 * (1-n/m)^t := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ pos).mpr (by linarith)) (by positivity)
      _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ ok small _
  · clear eq
    induction t with
    | zero => simp [attempts]
    | succ t ih =>
      rw [attempts]
      have h := mul_le_mul_of_nonneg_left ih ok
      linarith

/-- For an event of positive mass, each attempt consumes at most b
fair bits. The expected attempt count is bounded by two independently
of the probability of the event. The decoder is called once upon success. -/
theorem conditional_law {Z : Type} [Fintype Z] [DecidableEq Z]
    (t : PvBQP.Tickets.Tree Z) (b : ℕ) (mass : size t = 2^b) (depth : height t = b)
    (E : Z → Prop) [DecidablePred E] (pos : 0 < size (restrict E t)) :
    let u := restrict E t
    ∃ k ≤ b, size u ≤ 2^k ∧ 2^k < 2*size u ∧
      (∀ i, queries u i ≤ b) ∧
      (∀ y, (∑ i ∈ range (size u), if select u i = y then 1 else 0) =
        if E y then weight t y else 0) ∧
      ∀ y j, |probability (2^k) (size u) (weight u y) j -
        (weight u y : ℝ)/size u| ≤ (1/2:ℝ)^j ∧ attempts (2^k) (size u) j ≤ 2 := by
  let u := restrict E t
  have bound : size u ≤ 2^b := by
    rw [← mass, ← total, ← total t]
    apply sum_le_sum
    intro y _
    change weight (restrict E t) y ≤ weight t y
    rw [(conditional E t y).1]
    split <;> omega
  obtain ⟨k,le,hi,lo⟩ := enclosing (size u) b pos bound
  refine ⟨k,le,hi,lo,?_,?_,?_⟩
  · intro i
    let y := select u i
    exact (query_bound u i).trans ((conditional E t y).2.trans depth).le
  · intro y
    rw [exact_count]
    exact (conditional E t y).1
  · intro y j
    have ybound : weight u y ≤ size u := by
      rw [← total]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)
    exact (truncate (2^k) (size u) (weight u y) (by exact_mod_cast pos) (by exact_mod_cast hi)
      (by exact_mod_cast lo) (by positivity) (by exact_mod_cast ybound) j).2

#print axioms conditional_law
end
end PvBQP.QuadReject
