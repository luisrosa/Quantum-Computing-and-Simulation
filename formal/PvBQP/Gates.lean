import Mathlib

/-! M5. Gates on individual signed atoms. The Hadamard normalization is
kept outside the sum. Projecting onto a control bit is an affine restriction. -/
namespace PvBQP.Gates
open scoped Classical

noncomputable def sign (x : Bool) : ℝ := if x then -1 else 1

theorem phases (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign]

variable {X : Type}
noncomputable def atom (c : ℝ) (S : Set X) (q : X → Bool) (x : X) : ℝ :=
  if x ∈ S then c * sign (q x) else 0

theorem diagonal (c : ℝ) (S : Set X) (q p : X → Bool) (x : X) :
    sign (p x) * atom c S q x = atom c S (fun y => p y ^^ q y) x := by
  by_cases h : x ∈ S
  · simp [h,atom,phases,mul_left_comm]
  · simp [h,atom]

theorem substitute {Y : Type} (c : ℝ) (S : Set X) (q : X → Bool)
    (e : Y → X) (y : Y) :
    atom c S q (e y) = atom c (e ⁻¹' S) (q ∘ e) y := by
  by_cases h : e y ∈ S <;> simp [h,atom]

theorem ccz (c : ℝ) (S : Set X) (q a b d : X → Bool) (x : X) :
    sign (a x && b x && d x) * atom c S q x =
      atom c (S ∩ {y | a y = false}) q x +
      atom c (S ∩ {y | a y = true}) (fun y => (b y && d y) ^^ q y) x := by
  by_cases h : x ∈ S
  · cases e : a x <;> simp [atom,h,e,phases,mul_left_comm,show sign false = 1 by simp [sign]]
  · simp [atom,h]

theorem hadamard_full (c : ℝ) (s t y : Bool) :
    (∑ x : Bool, sign (x && y) * (c * sign (s ^^ (x && t)))) =
      if t = y then 2*c*sign s else 0 := by
  cases s <;> cases t <;> cases y <;> simp [sign] <;> ring

theorem hadamard_fixed (c : ℝ) (s t y : Bool) :
    (∑ x : Bool, sign (x && y) * (if x = t then c * sign s else 0)) =
      c * sign (s ^^ (t && y)) := by
  cases t <;> simp [phases,show sign false = 1 by simp [sign]]
  ring

#print axioms ccz
#print axioms hadamard_full
end PvBQP.Gates
