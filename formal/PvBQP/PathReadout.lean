import PvBQP.MixedReadout

/-! M7, path family. We work after the mixed pairing and the control
subspace have been identified. On each control coset all paired selectors
are disjoint. A quadratic sum thus recovers the missing character.
The coordinate extraction and bit complexity are proved on paper. -/
namespace PvBQP.PathReadout
open PvBQP.WalshPair PvBQP.OneSided Finset
noncomputable section

/-- The two edge outputs cannot simultaneously be one. -/
def edges (a i b : Bool) : Bool × Bool := (i && a, (!i) && b)

theorem exclusive (a i b : Bool) :
    ((edges a i b).1 && (edges a i b).2) = false := by
  cases i <;> simp [edges]

/-- Local transfer count. Each entry counts the four choices of the
two odd bits between fixed incoming and outgoing pairs of even bits. -/
theorem transition (x y u v : Bool) :
    (∑ i : Bool, ∑ j : Bool, if edges x i u = edges y j v then 1 else 0 : ℕ) =
    (if x = y then 1 else 0) + (if u = v then 1 else 0) +
    (if x = false ∧ v = false then 1 else 0) +
    (if y = false ∧ u = false then 1 else 0) := by
  cases x <;> cases y <;> cases u <;> cases v <;>
    norm_num [Fintype.sum_bool, edges]

variable {m : ℕ}

/-- Reindexing the controls over a coset leaves a quadratic transform
of the selector vector q. Its Walsh sign is positive on disjoint pairs. -/
theorem probe (q : Bits m) (s : ℝ)
    (hq : ∀ j, ((q j).1 && (q j).2) = false) :
    (∑ h, s * (dot q h * quadratic true h)) = 2^m * s := by
  have eq := dual q zeroBits
  rw [L, shift_zero] at eq
  simp [hq, sign] at eq
  rw [← mul_sum, eq, mul_comm]

/-- The recovered data-register vector is unique when the mixed
characters separate it. Q, χ and the probes are in recovered coordinates. -/
theorem recover {A U : Type} (χ : A → U → ℝ) (Q : U → Bits m)
    (sep : ∀ a v, (∀ u, χ a u = χ v u) → a = v)
    (hq : ∀ u j, (((Q u) j).1 && ((Q u) j).2) = false)
    (a v : A) (observed : ∀ u,
      2^m * χ a u = ∑ h, χ v u * (dot (Q u) h * quadratic true h)) :
    a = v := by
  apply sep
  intro u
  have h := observed u
  rw [probe (Q u) (χ v u) (hq u)] at h
  exact mul_left_cancel₀ (by positivity : (2 : ℝ)^m ≠ 0) h

/-- Split the squared Walsh weights into the uniform background and
the two exceptional frequencies. The input C is the collision probability
at a fixed shift. The scale t is 2^(-m). -/
theorem magnitude {X : Type} [Fintype X] [DecidableEq X]
    (C : X → ℝ) (z e : X) (t : ℝ) (hz : C z = 1) (he : C e = 1/2) :
    (∑ x, (t^2/4 + (if x = z then 1/4 + t/2 else 0) +
      (if x = e then 1/4 - t/2 else 0)) * C x) =
    3/8 + t/4 + (t^2/4) * ∑ x, C x := by
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, if_true, hz, he, ← mul_sum]
  ring

end
end PvBQP.PathReadout

