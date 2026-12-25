import Mathlib

/-! M5. Exact sampling by threshold comparison. At an interior threshold
one branch of the fair split is decided and at most one branch continues.
A budget of n steps yields a lower bound on the probability of zero,
the unresolved probability and the expected number of bits consumed. -/
namespace PvBQP.FairChoice
noncomputable section

structure Outcome where
  yes : ℝ
  pending : ℝ
  work : ℝ

def compareBits (q : ℝ) : ℕ → Outcome
  | 0 => ⟨0,1,0⟩
  | n+1 =>
    if q ≤ 0 then ⟨0,0,0⟩
    else if 1 ≤ q then ⟨1,0,0⟩
    else if q ≤ 1/2 then
      let x := compareBits (2*q) n
      ⟨x.yes/2, x.pending/2, 1 + x.work/2⟩
    else
      let x := compareBits (2*q-1) n
      ⟨(1+x.yes)/2, x.pending/2, 1 + x.work/2⟩

theorem truncate (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (n : ℕ) :
    let x := compareBits q n
    0 ≤ x.yes ∧ x.yes ≤ q ∧ q ≤ x.yes + x.pending ∧
      x.pending ≤ (1/2:ℝ)^n ∧ 0 ≤ x.work ∧ x.work ≤ 2 := by
  induction n generalizing q with
  | zero => simp [compareBits, lo, hi]
  | succ n ih =>
    have h : 0 ≤ (1/2:ℝ)^n := by positivity
    rw [compareBits, pow_succ]
    split
    · dsimp
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
    · split
      · dsimp
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
      · split
        · obtain ⟨a,b,c,d,e,f⟩ := ih (2*q) (by linarith) (by linarith)
          dsimp
          refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
        · obtain ⟨a,b,c,d,e,f⟩ := ih (2*q-1) (by linarith) (by linarith)
          dsimp
          refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Uniform in the threshold. The bounds on the two errors tend to zero
and all finite truncations cost at most two bits in expectation. -/
theorem exact_coin (ε : ℝ) (h : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      let x := compareBits q n
      x.pending < ε ∧ |x.yes - q| < ε ∧ x.work ≤ 2 := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1/2:ℝ) < 1)
  refine ⟨N, ?_⟩
  intro n hn q lo hi
  obtain ⟨_,a,b,c,_,e⟩ := truncate q lo hi n
  have s := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hn
  refine ⟨c.trans_lt (s.trans_lt hN), ?_, e⟩
  rw [abs_lt]
  constructor <;> linarith

end
end PvBQP.FairChoice
