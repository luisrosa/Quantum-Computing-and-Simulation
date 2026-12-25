import Mathlib

/-! M5. Approximate sampling by rounding a full binary decision tree.
A leaf is the indicator of an arbitrary event on the output. -/
namespace PvBQP.Rounding
noncomputable section

inductive Choice where
  | leaf (event : Bool)
  | branch (q : ℝ) (l r : Choice)

def valid : Choice → ℕ → Prop
  | .leaf _, n => n = 0
  | .branch q l r, n =>
      0 ≤ q ∧ q ≤ 1 ∧ ∃ m, n = m+1 ∧ valid l m ∧ valid r m

def law (f : ℝ → ℝ) : Choice → ℝ
  | .leaf b => if b then 1 else 0
  | .branch q l r => f q * law f l + (1 - f q) * law f r

def coins (L : ℕ) : Choice → ℕ
  | .leaf _ => 0
  | .branch _ l r => L + max (coins L l) (coins L r)

theorem coin_count (L b : ℕ) (t : Choice) (good : valid t b) :
    coins L t = b * L := by
  induction t generalizing b with
  | leaf a =>
    change b = 0 at good
    simp [coins, good]
  | branch q l r il ir =>
    rw [valid] at good
    obtain ⟨_,_,n,rfl,hl,hr⟩ := good
    rw [coins, il n hl, ir n hr, max_self, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem convex (q x y : ℝ) (hq : 0 ≤ q) (q1 : q ≤ 1)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    0 ≤ q*x + (1-q)*y ∧ q*x + (1-q)*y ≤ 1 := by
  have q' := sub_nonneg.mpr q1
  constructor
  · exact add_nonneg (mul_nonneg hq x0) (mul_nonneg q' y0)
  · linarith [mul_le_of_le_one_right hq x1, mul_le_of_le_one_right q' y1]

theorem propagation (f : ℝ → ℝ) (η : ℝ)
    (rounding : ∀ q, 0 ≤ q → q ≤ 1 → 0 ≤ f q ∧ f q ≤ 1 ∧ |q - f q| ≤ η)
    (t : Choice) (b : ℕ) (good : valid t b) :
    0 ≤ law f t ∧ law f t ≤ 1 ∧ |law id t - law f t| ≤ b * η := by
  induction t generalizing b with
  | leaf a =>
    change b = 0 at good
    cases a <;> simp [law, good]
  | branch q l r il ir =>
    rw [valid] at good
    obtain ⟨hq,hq',n,rfl,hl,hr⟩ := good
    obtain ⟨l0,l1,el⟩ := il n hl
    obtain ⟨r0,r1,er⟩ := ir n hr
    obtain ⟨f0,f1,ef⟩ := rounding q hq hq'
    have c := convex _ _ _ f0 f1 l0 l1 r0 r1
    simp only [law, id_eq]
    refine ⟨c.1,c.2,?_⟩
    have diff : |law f l - law f r| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [show q * law id l + (1-q) * law id r - (f q * law f l + (1-f q) * law f r) =
        q * (law id l - law f l) + (1-q) * (law id r - law f r) +
        (q - f q) * (law f l - law f r) by ring]
    have a := mul_le_mul_of_nonneg_left el hq
    have d := mul_le_mul_of_nonneg_left er (sub_nonneg.mpr hq')
    have e := (mul_le_of_le_one_right (abs_nonneg (q-f q)) diff).trans ef
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg (sub_nonneg.mpr hq'),
      Nat.cast_add, Nat.cast_one]
    linarith only [a,d,e]

def dyad (L : ℕ) (q : ℝ) : ℝ := (⌊(2:ℝ)^L * q⌋₊ : ℝ) / (2:ℝ)^L

theorem dyad_bound (L : ℕ) (q : ℝ) (h : 0 ≤ q) (hu : q ≤ 1) :
    0 ≤ dyad L q ∧ dyad L q ≤ 1 ∧ |q - dyad L q| ≤ 1 / (2:ℝ)^L := by
  have hp : 0 < (2:ℝ)^L := by positivity
  have down : dyad L q ≤ q := by
    rw [dyad, div_le_iff₀ hp, mul_comm q]
    exact Nat.floor_le (mul_nonneg hp.le h)
  refine ⟨by unfold dyad; positivity, down.trans hu, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr down), dyad, sub_le_iff_le_add, ← add_div,
    le_div_iff₀ hp]
  linarith [Nat.lt_floor_add_one ((2:ℝ)^L * q)]

theorem bounded_sampling (L b : ℕ) (ζ : ℝ) (t : Choice) (good : valid t b)
    (precision : (b:ℝ) ≤ ζ * (2:ℝ)^L) :
    coins L t = b * L ∧ |law id t - law (dyad L) t| ≤ ζ := by
  refine ⟨coin_count L b t good, (propagation _ _ (dyad_bound L) t b good).2.2.trans ?_⟩
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < (2:ℝ)^L)]
  exact precision

end
end PvBQP.Rounding
