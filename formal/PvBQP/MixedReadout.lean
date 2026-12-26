import PvBQP.MixedExtraWalsh

/-! M6, one-sided hidden sign. In witness coordinates S = R × B, where R
is the space of unused bits of the long cubic. The mask M keeps the active
bits. We prove the switch threshold from the block bounds, identify the
second radical of S, and verify the probe equations and the signed margin.
The graph-specific rank bounds, recovery of the witness spaces by elimination
and bit complexity are argued in the manuscript. -/
namespace PvBQP.OneSided
open PvBQP.WalshPair Finset
noncomputable section

/-- Each of m five-bit blocks loses at least one rank. -/
theorem switch_test (m r ρ : ℕ) (h : Bool) (hm : 3 ≤ m)
    (low : h = false → ρ + m ≤ r + 2)
    (high : h = true → r ≤ ρ) : r ≤ ρ ↔ h = true := by
  refine ⟨fun hr => ?_, high⟩
  cases h
  · have hlow := low rfl
    omega
  · rfl

variable {k : ℕ}

def zeroBits : Bits k := fun _ => (false, false)

def keep (M x : Bits k) : Bits k :=
  fun j => ((M j).1 && (x j).1, (M j).2 && (x j).2)

theorem shift_zero (x : Bits k) : shift x zeroBits = x := by
  funext i
  simp [shift, plus, zeroBits]

theorem shifted_zero (x y : Bits k) : shift x y = zeroBits ↔ x = y := by
  have pair (a b : Bool × Bool) : plus a b = (false,false) ↔ a = b := by
    obtain ⟨u,v⟩ := a
    obtain ⟨w,z⟩ := b
    cases u <;> cases v <;> cases w <;> cases z <;> decide
  exact ⟨fun h => funext fun i => (pair (x i) (y i)).mp (congrFun h i),
    fun h => funext fun i => (pair (x i) (y i)).mpr (congrFun h i)⟩

theorem keep_shift (M x y : Bits k) :
    keep M (shift x y) = shift (keep M x) (keep M y) := by
  funext i
  have bit (a b c : Bool) : (a && (b != c)) = ((a && b) != (a && c)) := by
    cases a <;> cases b <;> cases c <;> rfl
  simp only [keep, shift, plus, bit]

theorem dot_zero (x : Bits k) : dot x zeroBits = 1 := by
  simp [dot, character, sign, zeroBits]

theorem keep_dot (M x y : Bits k) : dot (keep M x) y = dot x (keep M y) := by
  apply prod_congr rfl
  intro j _
  have bit (a b c : Bool) : ((a && b) && c) = (b && (a && c)) := by
    cases a <;> cases b <;> cases c <;> rfl
  simp only [character, keep, bit (M j).1 (x j).1 (y j).1,
    bit (M j).2 (x j).2 (y j).2]

/-- Orthogonality of binary characters gives separation of every address. -/
theorem separating (x : Bits k) (all : ∀ b, dot x b = 1) : x = zeroBits := by
  have h : L false x zeroBits = (Fintype.card (Bits k) : ℝ) := by
    simp [L, shift_zero, all, quadratic, block, sign]
  by_contra ne
  rw [delta, if_neg ne, width] at h
  exact (pow_ne_zero k (by norm_num : (4 : ℝ) ≠ 0)) h.symm

/-- The second radical uses the polar on S, including the mixed term
between unused bits and the whole b register. -/
def Silent (M z t : Bits k) : Prop :=
  ∀ u s, keep M u = zeroBits → dot z s * dot u t = 1

theorem silent_iff (M z t : Bits k) :
    Silent M z t ↔ z = zeroBits ∧ keep M t = t := by
  have zero_left (x : Bits k) : dot zeroBits x = 1 := by
    rw [dot_swap, dot_zero]
  constructor
  · intro h
    have hz : z = zeroBits := by
      apply separating
      intro s
      have eq := h zeroBits s (by simp [zeroBits, keep])
      rwa [zero_left, mul_one] at eq
    refine ⟨hz, ?_⟩
    apply (shifted_zero _ _).mp
    apply separating
    intro s
    have hk : keep M (shift (keep M s) s) = zeroBits := by
      rw [keep_shift, shifted_zero]
      funext i
      have bit (u v : Bool) : (u && (u && v)) = (u && v) := by
        cases u <;> cases v <;> rfl
      simp only [keep, bit]
    have eq := h (shift (keep M s) s) zeroBits hk
    rw [dot_zero, one_mul, dot_shift, keep_dot] at eq
    rw [dot_shift, dot_swap (keep M t), dot_swap t]
    exact eq
  · rintro ⟨rfl, ht⟩ u s hu
    have eq : dot u t = 1 := by
      calc
        dot u t = dot u (keep M t) := by rw [ht]
        _ = dot (keep M u) t := (keep_dot M u t).symm
        _ = 1 := by rw [hu, zero_left]
    rw [zero_left, eq, one_mul]

/-- Signed left phase at h=0, allowing an additive constant. -/
def cell (P : Bits k → Bool) (v : Bits k) (c : Bool) (a b : Bits k) : ℝ :=
  sign c * first (fun x => sign (P x)) v a b false

theorem cell_value (P : Bits k → Bool) (v : Bits k) (c : Bool) (a b : Bits k) :
    cell P v c a b = sign c * sign (P a) * dot (shift a v) b := by
  have zero : quadratic false b = 1 := by simp [quadratic, block, sign]
  rw [cell, first, zero, mul_one, mul_assoc]

/-- Probe the second radical while standing in the recovered a space.
Equality of the two observed signs determines precisely the active shift. -/
theorem probe_iff (M : Bits k) (P : Bits k → Bool) (v : Bits k)
    (c : Bool) (a : Bits k) :
    (∀ t, cell P v c a (keep M t) = cell P v c a zeroBits) ↔
      keep M a = keep M v := by
  have nz (x : Bool) : sign x ≠ 0 := by cases x <;> norm_num [sign]
  have left := mul_ne_zero (nz c) (nz (P a))
  constructor
  · intro h
    apply (shifted_zero _ _).mp
    rw [← keep_shift]
    apply separating
    intro t
    have eq := h t
    rw [cell_value, cell_value, dot_zero] at eq
    rw [keep_dot]
    exact mul_left_cancel₀ left eq
  · intro h t
    have hzero : keep M (shift a v) = zeroBits := by rw [keep_shift, shifted_zero, h]
    rw [cell_value, cell_value, ← keep_dot, hzero, dot_swap zeroBits, dot_zero, dot_zero]

/-- This is a sign test for the actual six-register sum from MixedExtraWalsh.
Only the right-hand constant is used by the readout. -/
theorem readout_margin (M : Bits k) (P : Bits k → Bool) (v a : Bits k)
    (c d : Bool) (unused : ∀ x y, keep M x = keep M y → P x = P y)
    (eq : ∀ t, cell P v c a (keep M t) = cell P v c a zeroBits) :
    1 / 3 < (cell P v c a zeroBits * sign d) *
      (sign c * sign d * overlap P v) := by
  have same := unused a v ((probe_iff M P v c a).mp eq)
  rw [cell_value, dot_zero, mul_one, same]
  apply PvBQP.M6.scalar_margin _ ((∑ x, sign (P x)) / (Fintype.card (Bits k) : ℝ))
  · rw [mul_pow, mul_pow, sign_sq, sign_sq, sign_sq, one_mul, one_mul]
  · rw [scalar]
    ring

end
end PvBQP.OneSided
