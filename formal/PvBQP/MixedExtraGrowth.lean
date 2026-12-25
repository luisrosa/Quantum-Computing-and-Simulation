import Mathlib

/-! M6. An integer-scale consequence of the finite cut inequality.
The integer k is a requested number of bits in the lower bound. -/
namespace PvBQP.M6

theorem matching_decay (k p : ℕ) (size : 6*k ≤ p) :
    (3/4:ℝ)^p ≤ (1/4:ℝ)^k := by
  calc
    _ ≤ (3/4:ℝ)^(6*k) := pow_le_pow_of_le_one (by norm_num) (by norm_num) size
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem dictionary_decay (k : ℕ) (x : ℝ) (size : 3*(k:ℝ) ≤ x) :
    (2:ℝ)^(-x) ≤ (1/8:ℝ)^k := by
  calc
    _ ≤ (2:ℝ)^(-3 * (k:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
      norm_num

/-- Quantitative contrapositive. For either state, if both resource
counts are at most 2^k, squared error is at least 1 - 3/2^k. -/
theorem cut_contrapositive (k : ℕ) (J D u v err : ℝ)
    (jpos : 0 ≤ J) (dpos : 0 ≤ D) (ju : J ≤ 2^k) (du : D ≤ 2^k)
    (a : u ≤ (1/8:ℝ)^k) (b : v ≤ (1/4:ℝ)^k)
    (cut : max (1-J*(D+1)*u) 0 * max (1-D*v) 0 ≤ err) :
    1 - 3 * (1/2:ℝ)^k ≤ err := by
  have one : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have ja : J*(D+1)*u ≤ 2 * (1/2:ℝ)^k := by
    calc
      _ ≤ J*(D+1)*(1/8:ℝ)^k :=
        mul_le_mul_of_nonneg_left a (by positivity)
      _ ≤ (2:ℝ)^k * (2 * 2^k) * (1/8:ℝ)^k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul ju (by linarith) (by positivity) (by positivity)
      _ = _ := by
        rw [show (2:ℝ)^k * (2 * 2^k) = 2 * (2^k * 2^k) by ring,
          mul_assoc, ← mul_pow, ← mul_pow]
        norm_num
  have db : D*v ≤ (1/2:ℝ)^k := by
    calc
      _ ≤ D*(1/4:ℝ)^k := mul_le_mul_of_nonneg_left b dpos
      _ ≤ (2:ℝ)^k*(1/4:ℝ)^k := mul_le_mul_of_nonneg_right du (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have a' : 1 - 2*(1/2:ℝ)^k ≤ max (1-J*(D+1)*u) 0 :=
    le_max_of_le_left (by linarith)
  have b' : 1 - (1/2:ℝ)^k ≤ max (1-D*v) 0 :=
    le_max_of_le_left (by linarith)
  have pos : 0 ≤ 1 - (1/2:ℝ)^k := sub_nonneg.mpr
    (pow_le_one₀ (by norm_num) (by norm_num))
  have h := (mul_le_mul a' b' pos (le_max_right _ _)).trans cut
  nlinarith only [h, sq_nonneg ((1/2:ℝ)^k)]

/-- Every fixed error below one admits a common threshold independent
of the shift, the order of the train, and the choice of tree. -/
theorem exponential_cost (δ : ℝ) (pos : 0 ≤ δ) (small : δ < 1) :
    ∃ K : ℕ, ∀ k p : ℕ, K ≤ k → 6*k ≤ p →
      ∀ x J D err : ℝ, 3*(k:ℝ) ≤ x → 0 ≤ J → 0 ≤ D → err ≤ δ^2 →
      max (1-J*(D+1)*((2:ℝ)^(-x))) 0 * max (1-D*(3/4)^p) 0 ≤ err →
      (2:ℝ)^k < max J D := by
  have h : 0 < (1-δ^2)/3 := by nlinarith
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1/2:ℝ) < 1)
  refine ⟨K, ?_⟩
  intro k p hk hp x J D err hx hj hd hε cut
  by_contra! hbad
  obtain ⟨j,d⟩ := max_le_iff.mp hbad
  have lower := cut_contrapositive k J D _ _ err hj hd j d
    (dictionary_decay k x hx) (matching_decay k p hp) cut
  have hi := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk
  linarith

/-- Convert to the physical input size. C bounds the number of qubits
per vertex, A the number of vertices per induced matching edge.
The denominator is chosen for the quoted value γ = 0.013612. -/
theorem input_size_cost (δ : ℝ) (pos : 0 ≤ δ) (small : δ < 1)
    (A C : ℕ) (ha : 0 < A) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n m p b : ℕ, N ≤ n → n ≤ C*m → m ≤ A*p → m ≤ 2*b →
      ∀ J D err : ℝ, 0 ≤ J → 0 ≤ D → err ≤ δ^2 →
      max (1-J*(D+1)*((2:ℝ)^(-(0.013612*(b:ℝ))))) 0 * max (1-D*(3/4)^p) 0 ≤ err →
      (2:ℝ)^(n / (C*(450+6*A))) < max J D := by
  obtain ⟨K,hK⟩ := exponential_cost δ pos small
  let L := C*(450+6*A)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨K*L, ?_⟩
  intro n m p b big length graph groups J D err hj hd he cut
  let k := n/L
  have enough : K ≤ k := (Nat.le_div_iff_mul_le hl).mpr big
  have bound : (450+6*A)*k ≤ m := by
    apply le_of_mul_le_mul_left _ hc
    calc
      _ = n/L * L := by unfold k L; ring
      _ ≤ n := Nat.div_mul_le_self n L
      _ ≤ _ := length
  have matching : 6*k ≤ p := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [bound, graph, Nat.zero_le k]
  have copies : 450*k ≤ 2*b := by
    nlinarith only [bound, groups, Nat.zero_le (A*k)]
  have realCopies : 450*(k:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast copies
  exact hK k p enough matching _ J D err (by linarith [Nat.cast_nonneg (α := ℝ) b])
    hj hd he cut

end PvBQP.M6
