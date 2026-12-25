import Mathlib

/-! Exact row transfer and the prefix/suffix estimate. Real sums include
    the rational Boolean-sign chart. No precision or runtime oracle is assumed. -/
namespace PvBQP.M2

/-- Restrict a covector to a syndrome fiber. The discarded component
    contributes a constant evaluated on the section, including its sign. -/
theorem gauge {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (D : V →+ W) (ell lift : V →+ ZMod 2)
    (agree : ∀ v, D v = 0 → ell v = lift v)
    (x sectionPt : V) (same : D x = D sectionPt) (zero : lift sectionPt = 0) :
    ell x = lift x + ell sectionPt := by
  have h := agree (x - sectionPt) (by rw [map_sub, same, sub_self])
  rw [map_sub, map_sub, zero, sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

/-- The common quadratic phase disappears in a row inner product.
    Distinct sign characters on the future kernel are orthogonal. -/
theorem orthogonal {V : Type} [AddCommGroup V] [Fintype V]
    (x y : V → ℝ) (hx : ∀ u v, x (u + v) = x u * x v)
    (hy : ∀ u v, y (u + v) = y u * y v)
    (sep : ∃ t, x t * y t = -1) : ∑ u, x u * y u = 0 := by
  obtain ⟨t, ht⟩ := sep
  have e : (∑ u, x u * y u) = (-1 : ℝ) * ∑ u, x u * y u := by
    calc
      _ = ∑ u, x (t + u) * y (t + u) :=
        (Equiv.sum_comp (Equiv.addLeft t) (fun u => x u * y u)).symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [hx, hy, ← ht]
        ring
  linarith

variable {S U T : Type} [Fintype S] [Fintype U] [Fintype T]

noncomputable def mass (a : S → ℝ) : ℝ := ∑ s, |a s|
noncomputable def readout (a t : S → ℝ) : ℝ := ∑ s, a s * t s

/-- A row step has one signed destination per legal letter, none if
    incompatible. Allow any split of absolute mass at most one. -/
noncomputable def step (a : S → ℝ) (w : U → ℝ) (r : S → U → T → ℝ) (t : T) : ℝ :=
  ∑ s, ∑ u, a s * w u * r s u t

noncomputable def pull (w : U → ℝ) (r : S → U → T → ℝ) (v : T → ℝ) (s : S) : ℝ :=
  ∑ u, w u * readout (r s u) v

/-- Exact invariant for a complete block, including signed merging. -/
theorem transfer (a : S → ℝ) (w : U → ℝ) (r : S → U → T → ℝ) (v : T → ℝ) :
    readout (step a w r) v = readout a (pull w r v) := by
  unfold readout
  simp only [step, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  simp only [pull, readout, Finset.mul_sum, mul_assoc]

private theorem triangle (f : S → ℝ) : |∑ s, f s| ≤ ∑ s, |f s| :=
  Finset.abs_sum_le_sum_abs _ _

theorem step_mass (a : S → ℝ) (w : U → ℝ) (r : S → U → T → ℝ)
    (legal : ∀ s u, mass (r s u) ≤ 1) :
    mass (step a w r) ≤ mass a * mass w := by
  unfold mass step
  calc
    _ ≤ ∑ t, ∑ s, ∑ u, |a s * w u * r s u t| := by
      apply Finset.sum_le_sum
      intro t _
      exact (triangle _).trans (Finset.sum_le_sum (fun s _ => triangle _))
    _ = ∑ s, ∑ u, |a s * w u| * mass (r s u) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      simp only [abs_mul, mass, Finset.mul_sum]
    _ ≤ ∑ s, ∑ u, |a s| * |w u| := by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro u _
      rw [← abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (legal s u)
    _ = _ := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]

theorem frontier_mono (a : S → ℝ) (w : U → ℝ) (r : S → U → T → ℝ)
    (legal : ∀ s u, mass (r s u) ≤ 1) (k : ℝ) :
    |k| * mass (step a w r) ≤ |k| * mass a * mass w := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (step_mass a w r legal) (abs_nonneg _)

/-- The independent table distributions keep total mass one. -/
theorem normalize (w : U → ℝ) (h : 0 < mass w) :
    mass (fun u => w u / mass w) = 1 := by
  change (∑ u, |w u / mass w|) = 1
  simp only [abs_div, abs_of_pos h, ← Finset.sum_div]
  exact div_self h.ne'

theorem readout_bound (a t : S → ℝ) (δ : ℝ) (h : ∀ s, |t s| ≤ δ) :
    |readout a t| ≤ mass a * δ := by
  unfold readout mass
  rw [Finset.sum_mul]
  apply (triangle _).trans
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h s) (abs_nonneg _)

/-- k includes the original scalar and all unprocessed local masses. -/
theorem zero_certificate (a t : S → ℝ) (k ε : ℝ)
    (unit : ∀ s, |t s| ≤ 1) (small : |k| * mass a ≤ ε) :
    |k * readout a t| ≤ ε := by
  rw [abs_mul]
  apply le_trans _ small
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [mul_one] using readout_bound a t 1 unit

/-- Additive suffix approximation after coherent prefix contraction.
    The local tolerance is charged against the surviving frontier mass. -/
theorem prefix_suffix (a t approx : S → ℝ) (k δ ε : ℝ)
    (localErr : ∀ s, |t s - approx s| ≤ δ)
    (budget : |k| * mass a * δ ≤ ε) :
    |k * readout a t - k * readout a approx| ≤ ε := by
  have h : readout a t - readout a approx = readout a (fun s => t s - approx s) := by
    simp only [readout, mul_sub, Finset.sum_sub_distrib]
  rw [← mul_sub, h, abs_mul]
  apply le_trans _ budget
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (readout_bound a _ δ localErr) (abs_nonneg _)

#print axioms gauge
#print axioms orthogonal
#print axioms transfer
#print axioms frontier_mono
#print axioms normalize
#print axioms zero_certificate
#print axioms prefix_suffix
end PvBQP.M2
