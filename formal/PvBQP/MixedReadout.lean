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

theorem keep_zero (M : Bits k) : keep M zeroBits = zeroBits := by
  funext j
  simp [keep, zeroBits]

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
      have eq := h zeroBits s (keep_zero M)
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

/-- Consecutive-coordinate swap identifies the polar of q with the dot pairing. -/
def swapPairs (x : Bits k) : Bits k := fun j => ((x j).2, (x j).1)

theorem swap_twice (x : Bits k) : swapPairs (swapPairs x) = x := rfl

/-- For each first direction (a,b,0), test against S and arbitrary
third directions. Q is the sign of the third difference of P, whose
radical contains the unused coordinates. The only surviving switch
term is h times the polar pairing of b with t. -/
theorem long_space (M a b : Bits k) (Q : Bits k → Bits k → Bits k → ℝ)
    (rad : ∀ x y z, keep M y = zeroBits → Q x y z = 1) :
    (∀ z t w (h : Bool), keep M z = zeroBits →
        Q a z w * (if h then dot (swapPairs b) t else 1) = 1) ↔
      b = zeroBits := by
  constructor
  · intro tests
    have eq : swapPairs b = zeroBits := by
      apply separating
      intro t
      have hzero := keep_zero M
      have test := tests zeroBits t zeroBits true hzero
      simpa [rad a zeroBits zeroBits hzero] using test
    exact (swap_twice b).symm.trans (congrArg swapPairs eq)
  · rintro rfl z t w h hz
    have sw : swapPairs (zeroBits : Bits k) = zeroBits := rfl
    simp only [rad a z w hz, sw, dot_swap zeroBits t, dot_zero, ite_self, one_mul]

/-- The actual polar identity on S = R × B. It contains a cross term even
though P ignores both directions z,u. -/
theorem polar_on_restricted (M : Bits k) (P : Bits k → Bool) (v : Bits k) (c : Bool)
    (unused : ∀ x y, keep M x = keep M y → P x = P y)
    (z t u s : Bits k) (hz : keep M z = zeroBits) (hu : keep M u = zeroBits) :
    cell P v c (shift z u) (shift t s) * cell P v c zeroBits zeroBits =
      (dot z s * dot u t) * (cell P v c z t * cell P v c u s) := by
  have ha : keep M (shift z u) = keep M z := by rw [keep_shift, hu, shift_zero]
  have hb : keep M zeroBits = keep M u := (keep_zero M).trans hu.symm
  have add (x y w : Bits k) : dot x (shift y w) = dot x y * dot x w := by
    rw [dot_swap x, dot_shift, dot_swap y x, dot_swap w x]
  simp only [cell_value, unused (shift z u) z ha, unused zeroBits u hb, dot_zero, dot_shift, add]
  ring

/-- Any joint reindexing into the six registers preserves the overlap.
The term equality records the dual pairing and the two constant flips. -/
abbrev Addresses (k : ℕ) := Bits k × Bits k × Bool × Bool × Bits k × Bits k

def summand (P : Bits k → Bool) (v : Bits k) (p : Addresses k) : ℝ :=
  term (fun x => sign (P x)) v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

theorem transport {X : Type} [Fintype X] (P : Bits k → Bool) (v : Bits k)
    (c d : Bool) (e : X ≃ Addresses k) (w : X → ℝ)
    (terms : ∀ x, w x = sign c * sign d * summand P v (e x)) :
    (∑ x, w x) / ((Fintype.card (Bits k) : ℝ)^3 * (2 * Real.sqrt 2)) =
      sign c * sign d * overlap P v := by
  have reindex : (∑ x, w x) = sign c * sign d * ∑ p, summand P v p := by
    rw [← Equiv.sum_comp e (summand P v), mul_sum]
    exact sum_congr rfl fun x _ => terms x
  rw [reindex, overlap, ← mul_div_assoc]
  simp only [Addresses, Fintype.sum_prod_type, summand, contribution]

/-- With a reindexing witness, the recovered sign agrees with the original
sum, for any ordering of its entries. -/
theorem transported_readout {X : Type} [Fintype X] (M : Bits k)
    (P : Bits k → Bool) (v a : Bits k) (c d : Bool)
    (e : X ≃ Addresses k) (w : X → ℝ)
    (terms : ∀ x, w x = sign c * sign d * summand P v (e x))
    (unused : ∀ x y, keep M x = keep M y → P x = P y)
    (eq : ∀ t, cell P v c a (keep M t) = cell P v c a zeroBits) :
    1 / 3 < (cell P v c a zeroBits * sign d) *
      ((∑ x, w x) / ((Fintype.card (Bits k) : ℝ)^3 * (2 * Real.sqrt 2))) := by
  rw [transport P v c d e w terms]
  exact readout_margin M P v a c d unused eq

abbrev Register (k : ℕ) := Bits k × Bits k × Bool

/-- Group a pair of addresses ((a,b,h),(c,d,i)) in the order of the
six sums in the evaluation of the overlap. -/
def reorder (k : ℕ) : (Register k × Register k) ≃ Addresses k where
  toFun p := (p.1.1, p.2.2.1, p.1.2.2, p.2.2.2, p.1.2.1, p.2.1)
  invFun p := ((p.1, p.2.2.2.2.1, p.2.2.1), (p.2.2.2.2.2, p.2.1, p.2.2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

theorem right_origin (P : Bits k → Bool) (v : Bits k) :
    second (fun z => sign (P z)) v zeroBits zeroBits false = 1 := by
  have sh : shift zeroBits v = v := by
    funext j
    simp [shift, plus, zeroBits]
  have zero : quadratic false (zeroBits : Bits k) = 1 := by simp [quadratic, block, sign]
  rw [second, sh, ← pow_two, sign_sq, dot_zero, zero, show sign false = 1 from rfl]
  simp

/-- Apply the certificate in the original two address spaces. The hypotheses
are only the phase formulas in the two hidden bases, preservation of the
pairing, invariance on unused bits and the probe observations on F. The
algorithm uses G only at its zero address. Here F and G are signs. -/
theorem dual_readout {X Y : Type} [Fintype X] [Fintype Y]
    (M : Bits k) (P : Bits k → Bool) (v a : Bits k) (c d : Bool)
    (U : X ≃ Register k) (V : Y ≃ Register k)
    (F : X → ℝ) (G : Y → ℝ) (K : X → Y → ℝ)
    (left : ∀ x, F x = sign c *
      first (fun z => sign (P z)) v (U x).1 (U x).2.1 (U x).2.2)
    (right : ∀ y, G y = sign d *
      second (fun z => sign (P z)) v (V y).1 (V y).2.1 (V y).2.2)
    (dual : ∀ x y, K x y =
      pairing (U x).1 (U x).2.1 (U x).2.2 (V y).1 (V y).2.1 (V y).2.2)
    (unused : ∀ x y, keep M x = keep M y → P x = P y)
    (eq : ∀ t, F (U.symm (a, keep M t, false)) = F (U.symm (a, zeroBits, false))) :
    1 / 3 < (F (U.symm (a, zeroBits, false)) * G (V.symm (zeroBits, zeroBits, false))) *
      ((∑ x, ∑ y, F x * K x y * G y) /
        ((Fintype.card (Bits k) : ℝ)^3 * (2 * Real.sqrt 2))) := by
  have cf (b : Bits k) : F (U.symm (a, b, false)) = cell P v c a b := by
    simp only [left, Equiv.apply_symm_apply, cell]
  have cg : G (V.symm (zeroBits, zeroBits, false)) = sign d := by
    rw [right, Equiv.apply_symm_apply]
    exact (congrArg (sign d * ·) (right_origin P v)).trans (mul_one _)
  let e := (Equiv.prodCongr U V).trans (reorder k)
  let w (p : X × Y) := F p.1 * K p.1 p.2 * G p.2
  have terms (p : X × Y) : w p = sign c * sign d * summand P v (e p) := by
    obtain ⟨x,y⟩ := p
    have order : summand P v (e (x,y)) = term (fun z => sign (P z)) v
        (U x).1 (V y).2.1 (U x).2.2 (V y).2.2 (U x).2.1 (V y).1 := rfl
    dsimp only [w]
    rw [left, dual, right, order, term]
    ring
  simp only [cf] at eq
  rw [cf, cg]
  simpa only [Fintype.sum_prod_type, w] using
    transported_readout M P v a c d e w terms unused eq

end
end PvBQP.OneSided
