import PvBQP.AffDegree

/-! M1. Degree obstruction for a polynomial displacement. The hidden
input is fixed at zero, so the argument permits arbitrary dependence
of the displacement on hidden variables before restriction. -/
namespace PvBQP.AffCleanup
open Finset PvBQP.AffDegree PvBQP.AffRank

variable {V : Type} [AddCommGroup V]

theorem weaken (d e : ℕ) (g : V → Bit) (h : degree e g) : degree (d+e) g := by
  induction d with
  | zero => simpa only [zero_add] using h
  | succ d ih =>
    rw [Nat.succ_add]
    simpa using multiply (d+e) g ih 0 1

theorem product {d : ℕ} {f : V → Bit} (h : Expr d f)
    (e : ℕ) (g : V → Bit) (hg : degree e g) :
    degree (d+e) (fun x => f x * g x) := by
  induction h with
  | const d c =>
    rcases dichotomy c with h|h
    · simp only [h,zero_mul]
      exact constant _ _
    · simp only [h,one_mul]
      exact weaken _ _ _ hg
  | add _ _ left right =>
    simp only [add_mul]
    exact addition _ _ _ left right
  | mul a c _ ih =>
    rw [Nat.succ_add]
    simp only [mul_assoc]
    exact multiply _ _ ih a c

variable {I : Type}

theorem contraction (d e : ℕ) (f g : I → V → Bit)
    (hf : ∀ i, Expr d (f i)) (hg : ∀ i, degree e (g i)) (s : Finset I) :
    degree (d+e) (fun x => ∑ i ∈ s, f i x * g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact constant _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact addition _ _ _ (product (hf i) e _ (hg i)) ih

/-- A displacement which reverses the sign on every nonzero visible
fiber has degree at least m-e for any degree-e coefficient family. -/
theorem cleanup [Fintype I] (m d e : ℕ) (h q : I → Cube m → Bit)
    (small : ∀ i, Expr d (h i)) (coeff : ∀ i, degree e (q i))
    (zero : ∀ i, q i 0 = 0)
    (flip : ∀ x, x ≠ 0 → (∑ i, h i x * q i x) = 1) :
    m ≤ d+e := by
  let M := AddMonoidHom.id (Cube m)
  have eq : indicator M = fun x => (∑ i, h i x * q i x) + 1 := by
    funext x
    by_cases hx : x = 0
    · subst x
      simp [indicator,M,zero]
    · have ne : M x ≠ 0 := hx
      rw [indicator,if_neg ne,flip x hx,twice]
  apply indicator_bound m (d+e) M (fun x => ⟨x,rfl⟩)
  rw [eq]
  exact addition _ _ _ (contraction d e h q small coeff univ) (constant _ _)

#print axioms cleanup
end PvBQP.AffCleanup
