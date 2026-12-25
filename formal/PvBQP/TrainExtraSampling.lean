import Mathlib

/-! M5. Fair tickets for a prefix tree. A branch exposes the two child
masses. The routing rule queries only the left child at each step. -/
namespace PvBQP.TrainTickets
open Finset
variable {α : Type*}

inductive Tree (α : Type*) where
  | leaf (x : α) (n : ℕ)
  | fork (l r : Tree α)

def mass : Tree α → ℕ
  | .leaf _ n => n
  | .fork l r => mass l + mass r

def depth : Tree α → ℕ
  | .leaf _ _ => 0
  | .fork l r => max (depth l) (depth r) + 1

def route : Tree α → ℕ → α × ℕ
  | .leaf x _, _ => (x,0)
  | .fork l r, k =>
    let ans := if k < mass l then route l k else route r (k - mass l)
    (ans.1, ans.2 + 1)

def weight (f : α → ℕ) : Tree α → ℕ
  | .leaf x n => n * f x
  | .fork l r => weight f l + weight f r

theorem query_bound (T : Tree α) (k : ℕ) :
    (route T k).2 + 1 ≤ depth T + 1 := by
  induction T generalizing k with
  | leaf x n => simp [route, depth]
  | fork l r il ir =>
    have h := il k
    have h' := ir (k - mass l)
    simp only [route, depth]
    split <;> omega

/-- Any output event gets exactly its full leaf mass, even if multiple
leaves carry the same label, or one subtree has no tickets. -/
theorem all_tickets (T : Tree α) (f : α → ℕ) :
    (∑ k ∈ range (mass T), f (route T k).1) = weight f T := by
  induction T with
  | leaf x n => simp [route, mass, weight]
  | fork l r il ir =>
    rw [mass, sum_range_add, weight, ← il, ← ir]
    congr 1
    · apply sum_congr rfl
      intro k hk
      simp [route, mem_range.mp hk]
    · apply sum_congr rfl
      intro k _
      simp [route]

theorem dyadic (T : Tree α) (B : ℕ) (total : mass T = 2^B)
    (event : α → Prop) [DecidablePred event] :
    (∑ k ∈ range (2^B), if event (route T k).1 then 1 else 0) =
      weight (fun x => if event x then 1 else 0) T := by
  rw [← total]
  exact all_tickets T (fun x => if event x then 1 else 0)

/-- The fair-coin thresholds are determined by integer comparisons.
The physical probabilities are marginal sums of squared amplitudes. -/
theorem circuit_tickets {X : Type*} [Fintype X] (h : ℕ)
    (S : X → ℤ) (v : X → ℝ) (scaled : ∀ x, v x ^ 2 * 2^h = (S x:ℝ)^2)
    (event : X → Prop) [DecidablePred event] :
    ∃ n : ℕ, (∑ x, if event x then v x ^ 2 else 0) = n / (2:ℝ)^h := by
  refine ⟨∑ x, if event x then (S x).natAbs^2 else 0, ?_⟩
  rw [eq_div_iff (by positivity : (2:ℝ)^h ≠ 0), sum_mul, Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  by_cases h' : event x
  · rw [if_pos h', if_pos h', scaled, Nat.cast_pow]
    simp
  · simp [h']

/-- A bounded sampler cannot realize the law assigning 1/5 to zero. -/
theorem fifth_impossible (B n : ℕ) : 5*n ≠ 2^B := by
  intro eq
  have h : 5 ∣ 2^B := ⟨n, eq.symm⟩
  have prime : Nat.Prime 5 := by norm_num
  have : 5 ∣ 2 := prime.dvd_of_dvd_pow h
  omega

end PvBQP.TrainTickets
