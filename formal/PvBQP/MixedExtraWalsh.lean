import PvBQP.Scalar

/-! M6. Evaluate the signed Walsh overlap of the two explicit phase
functions, for an arbitrary Boolean P and shift v. Each coordinate of
Bits k holds two consecutive bits of a register of width r = 2k. -/
namespace PvBQP.WalshPair
open Finset
noncomputable section

abbrev Bits (k : ℕ) := Fin k → Bool × Bool
variable {k : ℕ}

def sign (x : Bool) : ℝ := if x then -1 else 1

def plus (x y : Bool × Bool) : Bool × Bool :=
  (x.1 != y.1, x.2 != y.2)

def shift (a v : Bits k) : Bits k := fun j => plus (a j) (v j)

def character (x y : Bool × Bool) :=
  sign (x.1 && y.1) * sign (x.2 && y.2)

def block (h : Bool) (y : Bool × Bool) := sign (h && y.1 && y.2)

def dot (a b : Bits k) := ∏ j, character (a j) (b j)

def quadratic (h : Bool) (b : Bits k) := ∏ j, block h (b j)

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

theorem plus_cancel (x y : Bool × Bool) : plus (plus x y) y = x := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem unshift (a v : Bits k) : shift (shift a v) v = a := by
  funext i
  exact plus_cancel _ _

theorem character_swap (x y : Bool × Bool) : character x y = character y x := by
  simp only [character, Bool.and_comm]

theorem character_shift (x y z : Bool × Bool) :
    character (plus x y) z = character x z * character y z := by
  have h (a b c : Bool) : sign ((a != b) && c) = sign (a && c) * sign (b && c) := by
    cases a <;> cases b <;> cases c <;> norm_num [sign]
  simp only [character, plus, h]
  ring

theorem dot_swap (a b : Bits k) : dot a b = dot b a :=
  prod_congr rfl fun _ _ => character_swap _ _

theorem product_sq (f : Fin k → ℝ) (h : ∀ j, f j ^ 2 = 1) :
    (∏ j, f j)^2 = 1 := by
  rw [pow_two, ← prod_mul_distrib]
  simp only [← pow_two, h, prod_const_one]

theorem dot_sq (a b : Bits k) : dot a b ^ 2 = 1 := by
  unfold dot
  apply product_sq (fun j => character (a j) (b j))
  intro j
  rw [character, mul_pow, sign_sq, sign_sq, mul_one]

theorem dot_shift (a v b : Bits k) :
    dot (shift a v) b = dot a b * dot v b := by
  simp only [dot, shift, character_shift, prod_mul_distrib]

theorem dot_cancel (a b d v : Bits k) :
    dot (shift a v) b * dot b (shift d v) = dot (shift a d) b := by
  rw [dot_swap b, dot_shift, dot_shift, dot_shift]
  calc
    _ = dot a b * dot d b * dot v b ^ 2 := by ring
    _ = _ := by rw [dot_sq,mul_one]

/-- One two-bit transform. The first value is a delta. The second is
twice a quadratic sign, including at the zero frequency. -/
theorem one_zero (x : Bool × Bool) :
    (∑ y, character x y * block false y) =
      if x = (false,false) then 4 else 0 := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, character, block, sign]

theorem one_flat (x : Bool × Bool) :
    (∑ y, character x y * block true y) = 2 * sign (x.1 && x.2) := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, character, block, sign]

def L (h : Bool) (a d : Bits k) :=
  ∑ b, dot (shift a d) b * quadratic h b

theorem factor (h : Bool) (a d : Bits k) :
    L h a d = ∏ j, ∑ y, character (shift a d j) y * block h y := by
  simp only [L, dot, quadratic, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]

theorem width (k : ℕ) : (Fintype.card (Bits k) : ℝ) = 4^k := by
  unfold Bits
  rw [Fintype.card_fun, Fintype.card_fin]
  norm_num

theorem delta (a d : Bits k) :
    L false a d = if a = d then (Fintype.card (Bits k) : ℝ) else 0 := by
  have zero (x y : Bool × Bool) : plus x y = (false,false) ↔ x = y := by
    obtain ⟨b,c⟩ := x
    obtain ⟨e,f⟩ := y
    cases b <;> cases c <;> cases e <;> cases f <;> decide
  rw [factor]
  simp only [one_zero, shift, zero, width]
  by_cases e : a = d
  · subst d
    simp
  · rw [if_neg e]
    obtain ⟨i,h⟩ := not_forall.mp (mt funext e)
    exact prod_eq_zero (mem_univ i) (if_neg h)

theorem dual (a d : Bits k) :
    L true a d = 2^k * ∏ j, sign ((shift a d j).1 && (shift a d j).2) := by
  rw [factor]
  simp only [one_flat, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem flat (a d : Bits k) : L true a d ^ 2 = (Fintype.card (Bits k) : ℝ) := by
  have unit := product_sq (fun j => sign ((shift a d j).1 && (shift a d j).2))
    (fun _ => sign_sq _)
  rw [dual, width, mul_pow, unit, mul_one]
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- The signs of f, the Walsh pairing, and g as written in the paper.
The supplied function s represents the sign of P. -/
def first (s : Bits k → ℝ) (v a b : Bits k) (h : Bool) :=
  s a * dot (shift a v) b * quadratic h b

def pairing (a b : Bits k) (h : Bool) (c d : Bits k) (i : Bool) :=
  dot a c * dot b d * sign (h && i)

def second (s : Bits k → ℝ) (v c d : Bits k) (i : Bool) :=
  s (shift d v) * s v * dot (shift d v) c * quadratic i c * sign i

def term (s : Bits k → ℝ) (v a d : Bits k) (h i : Bool) (b c : Bits k) :=
  first s v a b h * pairing a b h c d i * second s v c d i

theorem shifted_term (s : Bits k → ℝ) (v a d : Bits k) (h i : Bool) (b c : Bits k) :
    term s v a (shift d v) h i b c =
      (s v * s a * s d * (sign (h && i) * sign i)) *
      (dot (shift a d) b * quadratic h b) *
      (dot (shift a d) c * quadratic i c) := by
  simp only [term, first, pairing, second, unshift]
  rw [← dot_cancel a b d v, dot_shift a d c]
  ring

theorem summed_term (s : Bits k → ℝ) (v a d : Bits k) (h i : Bool) :
    (∑ b, ∑ c, term s v a (shift d v) h i b c) =
      s v * s a * s d * (sign (h && i) * sign i) * L h a d * L i a d := by
  simp only [shifted_term, ← mul_sum, ← sum_mul, L]

def contribution (s : Bits k → ℝ) (v a d : Bits k) :=
  ∑ h, ∑ i, ∑ b, ∑ c, term s v a d h i b c

theorem four_cases (s : Bits k → ℝ) (v a d : Bits k) :
    contribution s v a (shift d v) =
    s v * (s a * s d * (L false a d ^ 2 - L false a d * L true a d +
      L true a d * L false a d + L true a d ^ 2)) := by
  unfold contribution
  simp only [summed_term, Fintype.sum_bool]
  norm_num [sign]
  ring

theorem translate (s : Bits k → ℝ) (v : Bits k) :
    (∑ a, ∑ d, contribution s v a d) = s v * ∑ a, ∑ d, s a * s d *
      (L false a d ^ 2 - L false a d * L true a d +
       L true a d * L false a d + L true a d ^ 2) := by
  let e : Bits k ≃ Bits k := ⟨fun d => shift d v, fun d => shift d v,
    fun d => unshift d v, fun d => unshift d v⟩
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp e (contribution s v a), mul_sum]
  exact sum_congr rfl fun d _ => four_cases s v a d

def overlap (P : Bits k → Bool) (v : Bits k) :=
  (∑ a, ∑ d, contribution (fun z => sign (P z)) v a d) /
    ((Fintype.card (Bits k) : ℝ)^3 * (2 * Real.sqrt 2))

/-- The normalized signed overlap, including the original shift. -/
theorem scalar (P : Bits k → Bool) (v : Bits k) :
    overlap P v = sign (P v) * (1 + ((∑ a, sign (P a)) /
      (Fintype.card (Bits k) : ℝ))^2) / (2 * Real.sqrt 2) := by
  rw [overlap, translate]
  exact PvBQP.M6.scalar_identity (fun a => sign (P a)) v (L false) (L true)
    (fun _ => sign_sq _) delta flat

theorem margin (P : Bits k → Bool) (v : Bits k) :
    1 / (2 * Real.sqrt 2) ≤ |overlap P v| := by
  rw [scalar, abs_div, abs_mul]
  have a : |sign (P v)| = 1 := by cases P v <;> norm_num [sign]
  have b : 0 < 2 * Real.sqrt 2 := by positivity
  rw [a, one_mul, abs_of_pos b, abs_of_pos (by positivity : 0 < 1 + ((∑ x, sign (P x)) /
    (Fintype.card (Bits k) : ℝ))^2)]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) b.le

end
end PvBQP.WalshPair
