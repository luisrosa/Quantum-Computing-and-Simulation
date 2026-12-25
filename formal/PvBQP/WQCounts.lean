import PvBQP.M2

/-! M2. Complementary affine forms. A bit b is represented by χ = (-1)^b.
A pair of opposite translates contributes a constant one. -/
namespace PvBQP.WQCounts
open Finset
variable {I V : Type} [Fintype I]

def remaining (a b : ℕ) (positive : Prop) [Decidable positive] : ℕ :=
  if a ≤ b then (if positive then b-a else 0)
  else (if positive then 0 else a-b)

theorem remove_pairs (a b : I → ℕ) (H : ℕ) (positive : I → Prop)
    [DecidablePred positive] :
    H + (∑ i, if positive i then b i else a i) =
      H + (∑ i, min (a i) (b i)) + ∑ i, remaining (a i) (b i) (positive i) := by
  rw [add_assoc, ← sum_add_distrib]
  apply congrArg (H + ·)
  apply sum_congr rfl
  intro i _
  unfold remaining
  split_ifs <;> omega

variable [AddCommGroup V] [Fintype V]

/-- Extract a single real coefficient of a linear combination of distinct
binary characters. The diagonal inner product is the group order. -/
theorem recover (χ : I → V → ℝ)
    (add : ∀ i x y, χ i (x+y) = χ i x * χ i y)
    (sign : ∀ i x, χ i x = 1 ∨ χ i x = -1)
    (distinct : Function.Injective χ) (w : I → ℝ)
    (van : ∀ x, ∑ i, w i * χ i x = 0) (j : I) : w j = 0 := by
  classical
  have inner (i : I) (ne : i ≠ j) : ∑ x, χ i x * χ j x = 0 := by
    apply PvBQP.M2.orthogonal _ _ (add i) (add j)
    have neq : ¬ ∀ x, χ i x = χ j x := fun h => ne (distinct (funext h))
    obtain ⟨x,hx⟩ := not_forall.mp neq
    use x
    rcases sign i x with e | e
    · rcases sign j x with f | f
      · exact (hx (e.trans f.symm)).elim
      · rw [e,f,one_mul]
    · rcases sign j x with f | f
      · rw [e,f,mul_one]
      · exact (hx (e.trans f.symm)).elim
  have h : (∑ x, (∑ i, w i * χ i x) * χ j x) = 0 := by simp [van]
  simp only [sum_mul, mul_assoc] at h
  rw [sum_comm, sum_eq_single_of_mem j (mem_univ _)] at h
  · have sq (x : V) : χ j x * χ j x = 1 := by
      rcases sign j x with e | e <;> norm_num [e]
    simp only [sq, mul_one, sum_const, card_univ, nsmul_eq_mul] at h
    have pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    exact (mul_eq_zero.mp h).resolve_left pos.ne'
  · intro i _ ne
    rw [← mul_sum, inner i ne, mul_zero]

noncomputable def count (χ : I → V → ℝ) (a b : I → ℕ) (H : ℕ) (x : V) : ℝ :=
  H + ∑ i, if χ i x = 1 then (b i : ℝ) else a i

/-- The only periods are precisely those annihilated by every unbalanced
character. The signs remain distinct even on a proper affine fiber once
identical restricted linear forms are grouped. -/
theorem periods (χ : I → V → ℝ)
    (add : ∀ i x y, χ i (x+y) = χ i x * χ i y)
    (sign : ∀ i x, χ i x = 1 ∨ χ i x = -1)
    (distinct : Function.Injective χ) (a b : I → ℕ) (H : ℕ) (v : V) :
    (∀ x, count χ a b H (x+v) = count χ a b H x) ↔
    ∀ i, a i ≠ b i → χ i v = 1 := by
  let w := fun i => ((b i : ℝ) - a i) * (χ i v - 1) / 2
  have diff (x : V) : count χ a b H (x+v) - count χ a b H x =
      ∑ i, w i * χ i x := by
    unfold count
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    dsimp [w]
    rw [add]
    rcases sign i x with e | e <;> rcases sign i v with f | f <;>
      norm_num [e, f] <;> ring
  constructor
  · intro h i unbalanced
    have van (x : V) : ∑ i, w i * χ i x = 0 := by rw [← diff, h, sub_self]
    have z := recover χ add sign distinct w van i
    have nz : (b i : ℝ) - a i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm unbalanced)
    unfold w at z
    have prod : ((b i : ℝ) - a i) * (χ i v - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left nz)
  · intro h x
    apply sub_eq_zero.mp
    rw [diff]
    apply sum_eq_zero
    intro i _
    by_cases e : a i = b i
    · simp [w, e]
    · simp [w, h i e]

theorem constant_iff (χ : I → V → ℝ)
    (add : ∀ i x y, χ i (x+y) = χ i x * χ i y)
    (sign : ∀ i x, χ i x = 1 ∨ χ i x = -1)
    (distinct : Function.Injective χ) (nonzero : ∀ i, ∃ x, χ i x ≠ 1)
    (a b : I → ℕ) (H : ℕ) :
    (∀ x y, count χ a b H x = count χ a b H y) ↔ ∀ i, a i = b i := by
  constructor
  · intro h i
    obtain ⟨x,hx⟩ := nonzero i
    by_contra ne
    exact hx ((periods χ add sign distinct a b H x).mp (fun _ => h _ _) i ne)
  · intro h x y
    have z := (periods χ add sign distinct a b H (x-y)).mpr
      (fun i ne => (ne (h i)).elim) y
    rw [show y + (x-y) = x by abel] at z
    exact z

omit [Fintype V] in
theorem change_coords {W : Type} [AddCommGroup W] (f : V → ℝ) (e : W ≃+ V)
    (t : V) (v : W) :
    (∀ y, f (t + e (y+v)) = f (t + e y)) ↔ ∀ x, f (x + e v) = f x := by
  simp only [map_add, ← add_assoc]
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := e.surjective (x-t)
    have l := h y
    rw [hy, show t + (x - t) = x by abel] at l
    exact l
  · exact fun h y => h _

#print axioms periods
#print axioms constant_iff
end PvBQP.WQCounts
