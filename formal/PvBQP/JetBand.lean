import Mathlib

/-! M3. A bandwidth certificate for matrix-valued trigonometric polynomials.
The coefficients lie in a possibly noncommutative algebra. -/
namespace PvBQP.JetBand

variable {A : Type*} [Ring A] [Algebra ℂ A]

noncomputable def wave (n : ℤ) (a : A) (t : ℝ) : A :=
  Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) • a

/-- Finite sums of waves whose frequencies lie between -D and D. -/
inductive Band (D : ℕ) : (ℝ → A) → Prop
  | single (n : ℤ) (a : A) (h : n.natAbs ≤ D) : Band D (wave n a)
  | add {f g : ℝ → A} (hf : Band D f) (hg : Band D g) :
      Band D (fun t => f t + g t)

theorem constant (a : A) : Band 0 (fun _ => a) := by
  have h : (fun _ : ℝ => a) = wave 0 a := by
    funext t
    simp [wave]
  rw [h]
  exact Band.single 0 a (by decide)

theorem wave_mul (n m : ℤ) (a b : A) :
    (fun t => wave n a t * wave m b t) = wave (n+m) (a*b) := by
  funext t
  unfold wave
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add, Int.cast_add,
    add_mul, add_mul]

theorem product {D E : ℕ} {f g : ℝ → A} (hf : Band D f) (hg : Band E g) :
    Band (D+E) (fun t => f t * g t) := by
  induction hf with
  | single n a hn =>
    induction hg with
    | single m b hm =>
      rw [wave_mul]
      exact Band.single _ _ ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hn hm))
    | add _ _ ih jh =>
      simp only [mul_add]
      exact Band.add ih jh
  | add _ _ ih jh =>
    simp only [add_mul]
    exact Band.add ih jh

/-- A fixed linear readout, for example a state expectation, adds no degree. -/
theorem readout {D : ℕ} {f : ℝ → A} (hf : Band D f) (L : A →ₗ[ℂ] ℂ) :
    Band D (fun t => L (f t)) := by
  induction hf with
  | single n a hn =>
    have h : (fun t => L (wave n a t)) = wave n (L a) := by
      funext t
      unfold wave
      rw [map_smul]
    rw [h]
    exact Band.single n (L a) hn
  | add _ _ ih jh =>
    simp only [map_add]
    exact Band.add ih jh

/-- The coefficients absorb the fixed angle and the spectral projections.
The pair of signs for the inverse rotation is recorded separately. -/
structure Rotor (A : Type*) where
  freq : ℤ
  plus : A
  minus : A
  invPlus : A
  invMinus : A

noncomputable def rotate (n : ℤ) (a b : A) (t : ℝ) :=
  wave n a t + wave (-n) b t

theorem rotation (n : ℤ) (a b : A) : Band n.natAbs (rotate n a b) :=
  Band.add (Band.single n a le_rfl) (Band.single (-n) b (by simp))

def cost : List (Rotor A) → ℕ
  | [] => 0
  | r :: rs => r.freq.natAbs + cost rs

noncomputable def folded (O : A) : List (Rotor A) → ℝ → A
  | [] => fun _ => O
  | r :: rs => fun t => rotate r.freq r.plus r.minus t * folded O rs t

noncomputable def conjugate (f : ℝ → A) : List (Rotor A) → ℝ → A
  | [] => f
  | r :: rs => fun t => rotate r.freq r.invPlus r.invMinus t * conjugate f rs t *
      rotate r.freq r.plus r.minus t

theorem folded_band (O : A) (rs : List (Rotor A)) : Band (cost rs) (folded O rs) := by
  induction rs with
  | nil => exact constant O
  | cons r rs ih => exact product (rotation _ _ _) ih

theorem raw_band {d : ℕ} {f : ℝ → A} (hf : Band d f) (rs : List (Rotor A)) :
    Band (d + 2 * cost rs) (conjugate f rs) := by
  induction rs with
  | nil => simpa [cost, conjugate] using hf
  | cons r rs ih =>
    rw [cost, show d + 2 * (r.freq.natAbs + cost rs) =
      r.freq.natAbs + (d + 2 * cost rs) + r.freq.natAbs by omega]
    exact product (product (rotation _ _ _) ih) (rotation _ _ _)

/-- Take the residual list empty for the raw 2 sum |ν| certificate. -/
theorem effective (O : A) (residual earlier : List (Rotor A)) (L : A →ₗ[ℂ] ℂ) :
    Band (cost residual + 2 * cost earlier)
      (fun t => L (conjugate (folded O residual) earlier t)) :=
  readout (raw_band (folded_band O residual) earlier) L

#print axioms effective
end PvBQP.JetBand
