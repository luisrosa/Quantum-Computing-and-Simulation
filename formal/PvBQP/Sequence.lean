import PvBQP.M1
import PvBQP.AffDegree
import PvBQP.AffEndpoint
import PvBQP.QuadLaw

/-! M1. A sequence can change its history space at every step. The
observable index O stays fixed. -/
namespace PvBQP.Sequence
open Finset AffRank AffDegree

inductive Reductions (O : Type) : ℕ → ℕ → (O → ℝ) → (O → ℝ) → Prop
  | done (n : ℕ) (u : O → ℝ) : Reductions O n 0 u u
  | step {B Z : Type} [Fintype B] [AddCommGroup B] [Fintype Z]
      {m r s : ℕ} {endpts : O → ℝ}
      (zsize : Fintype.card Z = 2^m) (bsize : Fintype.card B = 2^r) (pos : 0 < r)
      (f : Z → B → B → ℝ) (sgn : ∀ z b a, f z b a = 1 ∨ f z b a = -1)
      (rev : M1.Reverses f) (bal : M1.Balanced f) (w : O → Z → B → ℝ) (c : ℝ)
      (tail : Reductions O m s (fun o => (∑ z, w o z 0 * f z 0 0) / c) endpts) :
      Reductions O (m + 2*r) (s+1)
        (fun o => (∑ z, ∑ b, w o z b * ∑ a, f z b a) / ((Fintype.card B : ℝ)*c)) endpts

theorem length_and_amplitudes {O : Type} {n s : ℕ} {u v : O → ℝ}
    (h : Reductions O n s u v) : s ≤ n / 2 ∧ u = v := by
  induction h with
  | done => exact ⟨Nat.zero_le _,rfl⟩
  | step _ _ pos f sgn rev bal w c _ ih =>
    refine ⟨by omega, Eq.trans ?_ ih.2⟩
    funext o
    exact M1.quotient_amplitude sgn rev bal (w o) c

variable {V Y : Type} [AddCommGroup V] [AddCommGroup Y]

def term (f : V → Bit) (a : V →+ Bit) (b : Bit) (h x : V) : Bit :=
  delta h f x + (a x + b)

theorem quadratic_term (f : V → Bit) (cubic : degree 3 f) (a : V →+ Bit) (b : Bit)
    (h : V) : degree 2 (term f a b h) := by
  have affine : Expr 2 (fun x => a x + b) := by
    simpa only [mul_one] using
      (Expr.mul (d := 1) a b (Expr.const 1 1) :
        Expr 2 (fun x => (a x + b) * 1))
  rw [degree] at cubic
  exact addition _ _ _ (cubic h) (expr_degree affine)

variable [Fintype V] [DecidableEq Y]
theorem terminal (f : V → Bit) (cubic : degree 3 f) (A : V →+ Y)
    (a : V →+ Bit) (b : Bit) (d : ℕ) (dir : Cube d → V)
    (ind : Function.Injective dir) (span : ∀ h, A h = 0 ↔ ∃ i, dir i = h) :
    (Fintype.card (Cube d) = 2^d) ∧
    (∀ i, degree 2 (term f a b (dir i))) ∧
    (∑ x, ∑ y, if A x = A y then sign (a x + b) * (sign (f x) * sign (f y)) else 0) =
      ∑ i, ∑ x, sign (term f a b (dir i) x) := by
  classical
  refine ⟨?_,fun i => quadratic_term f cubic a b (dir i),?_⟩
  · change Fintype.card (Fin d → Bit) = 2^d
    rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Bit = 2 from ZMod.card 2]
  rw [AffEndpoint.paired A (fun x => sign (f x)) (fun x => sign (a x + b))]
  rw [← sum_filter]
  have img : univ.filter (fun h => A h = 0) = univ.image dir := by
    ext h
    simp only [mem_filter, mem_univ, true_and,mem_image,span]
  rw [img,sum_image ind.injOn]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  simp only [term,delta,QuadLaw.sign_add]
  ring

#print axioms terminal
#print axioms length_and_amplitudes
end PvBQP.Sequence
