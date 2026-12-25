import PvBQP.TrainExtraCross
import PvBQP.TrainBound

/-! M5. The conditional search acts on the actual columns of a real
matrix. A good r-dimensional right projection certifies the purity
bound directly without computing singular values. -/
namespace PvBQP.Column
open Finset PvBQP.Cross
noncomputable section

variable {X E : Type*} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {r : ℕ}

def kernel (a : Fin r → X → ℝ) (x y : X) : ℝ := ∑ i, a i x * a i y

theorem projector_mass (a : Fin r → X → ℝ)
    (orth : ∀ i j, (∑ x, a i x * a j x) = if i = j then 1 else 0) :
    (∑ x, ∑ y, kernel a x y ^ 2) = r := by
  have column (x : X) (i : Fin r) : (∑ y, a i y * kernel a x y) = a i x := by
    simp only [kernel, mul_sum]
    rw [sum_comm]
    simp only [show ∀ j y, a i y * (a j x * a j y) = a j x * (a i y * a j y) by
      intros; ring, ← mul_sum, orth]
    simp
  have entry (x : X) : (∑ y, kernel a x y ^ 2) = ∑ i, a i x * a i x := by
    calc
      _ = ∑ y, (∑ i, a i x * a i y) * kernel a x y := by simp only [pow_two, kernel]
      _ = _ := by
        simp only [sum_mul, mul_assoc]
        rw [sum_comm]
        simp only [← mul_sum,column]
  simp only [entry]
  rw [sum_comm]
  simp only [orth]
  simp

def energy (W : X → E) := ∑ x, ‖W x‖^2
def numerator (W : X → E) (x : X) := ∑ y, inner ℝ (W x) (W y) ^ 2
def purity (W : X → E) := ∑ x, numerator W x

def capture (W : X → E) (a : Fin r → X → ℝ) :=
  ∑ i, ‖∑ x, a i x • W x‖^2

theorem capture_entry (W : X → E) (a : Fin r → X → ℝ) :
    capture W a = ∑ x, ∑ y, kernel a x y * inner ℝ (W x) (W y) := by
  unfold capture
  simp only [← real_inner_self_eq_norm_sq, sum_inner, real_inner_smul_left]
  simp only [inner_sum, real_inner_smul_right, mul_sum, kernel, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem purity_bound (W : X → E) (a : Fin r → X → ℝ) (hr : 1 ≤ r)
    (orth : ∀ i j, (∑ x, a i x * a j x) = if i = j then 1 else 0) :
    capture W a ^ 2 ≤ (r:ℝ)*purity W := by
  let c := capture W a
  let d := (r:ℝ)
  let G := fun x y => inner ℝ (W x) (W y)
  have pos : 0 < d := by unfold d; exact_mod_cast (show 0 < r from hr)
  have h : 0 ≤ ∑ x, ∑ y, (c * kernel a x y - d * G x y)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have sq (x y : X) : (c * kernel a x y - d * G x y)^2 =
      c^2 * kernel a x y ^ 2 - 2*c*d * (kernel a x y * G x y) + d^2 * G x y ^ 2 := by ring
  simp only [sq, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  rw [projector_mass a orth] at h
  have cap : (∑ x, ∑ y, kernel a x y * G x y) = c := (capture_entry W a).symm
  rw [cap] at h
  change 0 ≤ c^2 * d - 2*c*d*c + d^2 * purity W at h
  change c^2 ≤ d * purity W
  apply le_of_mul_le_mul_left _ pos
  linarith only [h]

def remove (v w : E) := w - (inner ℝ v w / ‖v‖^2) • v

def deflate (W : X → E) (x y : X) := remove (W x) (W y)

theorem single_drop (v w : E) (pos : 0 < ‖v‖^2) :
    ‖w‖^2 - ‖remove v w‖^2 = (inner ℝ v w)^2 / ‖v‖^2 := by
  rw [remove, norm_sub_sq_real, real_inner_smul_right, real_inner_comm w v,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hx : ‖v‖ ≠ 0 := by intro h; rw [h] at pos; norm_num at pos
  field_simp
  ring

theorem removed (W : X → E) (x : X) (pos : 0 < ‖W x‖^2) :
    energy W - energy (deflate W x) = numerator W x / ‖W x‖^2 := by
  unfold energy numerator
  rw [← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun _ _ => single_drop _ _ pos

def pick (t : Search X) (W : X → E) :=
  PvBQP.Cross.choose (fun x => ‖W x‖^2) (numerator W) (purity W / energy W) t

/-- The chosen column is nonzero and realizes at least the promised
purity fraction as a decrease in squared Frobenius norm. -/
theorem search_gain (t : Search X) (leaves : ∀ f : X → ℝ, total f t = ∑ x, f x)
    (W : X → E) (h : 0 < energy W) :
    W (pick t W) ≠ 0 ∧
      purity W ≤ (energy W - energy (deflate W (pick t W))) * energy W := by
  have zero (x : X) (hx : ‖W x‖^2 = 0) : numerator W x = 0 := by
    have ne := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    simp [numerator,ne]
  have pos : 0 < total (fun x => ‖W x‖^2) t := by rw [leaves]; exact h
  have s := purity_search _ _ (fun _ => sq_nonneg _) zero t pos
  simp only [leaves] at s
  change 0 < ‖W (pick t W)‖^2 ∧ purity W / energy W ≤
    numerator W (pick t W) / ‖W (pick t W)‖^2 at s
  constructor
  · intro hz
    have a := s.1
    rw [hz,norm_zero] at a
    norm_num at a
  · rw [removed W _ s.1]
    exact (div_le_iff₀ h).mp s.2

/-- A concrete proof of the active-step hypothesis in integer_stop. -/
theorem active (t : Search X) (leaves : ∀ f : X → ℝ, total f t = ∑ x, f x)
    (W : X → E) (e : ℝ) (ep : 0 < e) (on : e < energy W)
    (a : Fin r → X → ℝ) (hr : 1 ≤ r)
    (orth : ∀ i j, (∑ x, a i x * a j x) = if i = j then 1 else 0)
    (good : energy W - capture W a ≤ e/2) :
    ∃ P, (energy W - e/2)^2 ≤ (r:ℝ) * P ∧
      P ≤ (energy W - energy (deflate W (pick t W))) * energy W := by
  refine ⟨purity W, ?_, (search_gain t leaves W (ep.trans on)).2⟩
  exact (pow_le_pow_left₀ (by linarith : 0 ≤ energy W - e/2)
    (by linarith : energy W - e/2 ≤ capture W a) 2).trans (purity_bound W a hr orth)

theorem bessel (a : Fin r → X → ℝ)
    (orth : ∀ i j, (∑ x, a i x * a j x) = if i = j then 1 else 0) (s : X → ℝ) :
    (∑ i, (∑ x, a i x * s x)^2) ≤ ∑ x, s x^2 := by
  let b := fun i => ∑ x, a i x * s x
  let p := fun x => ∑ i, b i * a i x
  have coeff (i : Fin r) : (∑ x, a i x * p x) = b i := by
    simp only [p, mul_sum]
    rw [sum_comm]
    have e (x : X) (j : Fin r) : a i x * (b j * a j x) = b j * (a i x * a j x) := by ring
    simp only [e, ← mul_sum, orth]
    simp
  have dot (y : X → ℝ) : (∑ x, p x * y x) = ∑ i, b i * ∑ x, a i x * y x := by
    simp only [p,sum_mul,mul_assoc,mul_sum]
    exact sum_comm
  have h : 0 ≤ ∑ x, (p x - s x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have eq (x : X) : (p x - s x)^2 = p x * p x - 2 * (p x * s x) + s x^2 := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  rw [dot p, dot s] at h
  simp only [coeff] at h
  change 0 ≤ (∑ i, b i * b i) - 2 * (∑ i, b i * b i) + (∑ x, s x^2) at h
  change (∑ i, b i^2) ≤ _
  simp only [pow_two] at h ⊢
  linarith only [h]

theorem commute (W : X → E) (v : E) (a : X → ℝ) :
    (∑ y, a y • remove v (W y)) = remove v (∑ y, a y • W y) := by
  simp only [remove, smul_sub, sum_sub_distrib, inner_sum, real_inner_smul_right,
    smul_smul, ← sum_smul, mul_div_assoc, sum_div]

/-- The original right subspace continues to witness small error after
any number of left column removals. No new rank witness is needed. -/
theorem tail_monotone (W : X → E) (x : X) (pos : 0 < ‖W x‖^2)
    (a : Fin r → X → ℝ)
    (orth : ∀ i j, (∑ y, a i y * a j y) = if i = j then 1 else 0) :
    energy (deflate W x) - capture (deflate W x) a ≤ energy W - capture W a := by
  have drop : capture W a - capture (deflate W x) a ≤ energy W - energy (deflate W x) := by
    rw [removed W x pos]
    unfold capture numerator
    rw [← sum_sub_distrib]
    refine le_trans ?_ (div_le_div_of_nonneg_right (bessel a orth
      (fun y => inner ℝ (W x) (W y))) pos.le)
    rw [sum_div]
    apply sum_le_sum
    intro i _
    simp only [deflate, commute, single_drop _ _ pos, inner_sum, real_inner_smul_right, le_refl]
  linarith only [drop]

def iterate (t : Search X) (W : X → E) (e : ℝ) : ℕ → X → E
  | 0 => W
  | n+1 =>
    let U := iterate t W e n
    if energy U ≤ e then U else deflate U (pick t U)

theorem ranked_stop (t : Search X) (leaves : ∀ f : X → ℝ, total f t = ∑ x, f x)
    (W : X → E) (e : ℝ) (ep : 0 < e) (k : ℕ) (size : energy W ≤ 2^k * e)
    (a : Fin r → X → ℝ) (hr : 1 ≤ r)
    (orth : ∀ i j, (∑ x, a i x * a j x) = if i = j then 1 else 0)
    (good : energy W - capture W a ≤ e/2) :
    energy (iterate t W e (4*r*k)) ≤ e := by
  let U := iterate t W e
  have step (n : ℕ) : U (n+1) =
      if energy (U n) ≤ e then U n else deflate (U n) (pick t (U n)) := by
    unfold U
    rw [iterate]
  have remain (n : ℕ) : energy (U n) - capture (U n) a ≤ e/2 := by
    induction n with
    | zero => exact good
    | succ n ih =>
      rw [step]
      split
      · exact ih
      · rename_i h
        have nz := (search_gain t leaves (U n) (ep.trans (lt_of_not_ge h))).1
        exact (tail_monotone _ _ (pow_pos (norm_pos_iff.mpr nz) 2) a orth).trans ih
  refine (PvBQP.M5.integer_stop (fun n => energy (U n)) r k e hr ep size ?_ ?_).1
  · intro n h
    rw [step,if_pos h]
    exact h
  · intro n h
    rw [step,if_neg (not_le.mpr h)]
    exact active t leaves _ _ ep h a hr orth (remain n)

end
end PvBQP.Column
