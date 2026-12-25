import PvBQP.AffRank

/-! M1. The affine fixed-locus degree theorem. The phase degree is
presented constructively by sums of products of at most d affine forms.
Finite differences certify the lower bound. -/
namespace PvBQP.AffDegree
open PvBQP.AffRank
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

def degree : ℕ → (V → Bit) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ u, degree d (delta u f)

inductive Expr : ℕ → (V → Bit) → Prop
  | const (d : ℕ) (c : Bit) : Expr d (fun _ => c)
  | add {d : ℕ} {f g : V → Bit} : Expr d f → Expr d g → Expr d (fun x => f x + g x)
  | mul {d : ℕ} {f : V → Bit} (a : V →+ Bit) (c : Bit) :
      Expr d f → Expr (d+1) (fun x => (a x + c) * f x)

theorem constant (d : ℕ) (b : Bit) : degree (V := V) d (fun _ => b) := by
  induction d generalizing b with
  | zero => rw [degree]; intro x y; rfl
  | succ d ih =>
    rw [degree]
    exact fun _ => ih (b+b)

theorem addition (d : ℕ) (f g : V → Bit) (hf : degree d f) (hg : degree d g) :
    degree d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero =>
    rw [degree] at hf hg ⊢
    exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ d ih =>
    rw [degree] at hf hg ⊢
    intro v
    have eq : delta v (fun x => f x + g x) = fun x => delta v f x + delta v g x := by
      funext x
      simp only [delta]
      abel
    rw [eq]
    exact ih _ _ (hf v) (hg v)

theorem substitution (d : ℕ) (f : V → Bit) (h : degree d f)
    (A : W →+ V) (b : V) : degree d (fun x => f (A x + b)) := by
  induction d generalizing f with
  | zero =>
    rw [degree] at h ⊢
    exact fun _ _ => h _ _
  | succ d ih =>
    rw [degree] at h ⊢
    intro v
    have eq : delta v (fun x => f (A x + b)) = fun x => delta (A v) f (A x + b) := by
      funext x
      simp only [delta, map_add, add_right_comm (A x) (A v) b]
    rw [eq]
    exact ih _ (h _)

theorem multiply (d : ℕ) (f : V → Bit) (h : degree d f) (a : V →+ Bit) (c : Bit) :
    degree (d+1) (fun x => (a x + c)*f x) := by
  induction d generalizing f with
  | zero =>
    rw [degree] at h
    rw [degree]
    intro v
    rw [degree]
    intro x y
    simp only [delta, map_add, h (x+v) y, h (y+v) y, h x y]
    have e (t : Bit) :
        (t + a v + c)*f y + (t + c)*f y = (a v)*f y := by
      rw [← add_mul, show t + a v + c + (t + c) = t+t+(c+c)+a v by abel,
        twice, twice, zero_add, zero_add]
    rw [e, e]
  | succ d ih =>
    rw [degree]
    intro v
    have e : delta v (fun x => (a x + c)*f x) =
        fun x => (a x + c)*delta v f x + a v * f (x+v) := by
      funext x
      simp only [delta, map_add]
      ring
    rw [e]
    have der := h
    rw [degree] at der
    refine addition _ _ _ (ih _ (der v)) ?_
    rcases dichotomy (a v) with hv | hv
    · simp only [hv, zero_mul]
      exact constant _ _
    · simp only [hv, one_mul]
      exact substitution _ _ h (AddMonoidHom.id V) v

theorem expr_degree {d : ℕ} {f : V → Bit} (h : Expr d f) : degree d f := by
  induction h with
  | const => exact constant _ _
  | add _ _ ih ik => exact addition _ _ _ ih ik
  | mul a c _ ih => exact multiply _ _ ih a c

abbrev Cube (r : ℕ) := Fin r → Bit

def indicator {r : ℕ} (M : V →+ Cube r) (x : V) : Bit :=
  if M x = 0 then 1 else 0

/-- Translate in a direction affecting only the first independent
coordinate. The derivative of the indicator drops that equation. -/
theorem indicator_bound (r d : ℕ) (M : V →+ Cube r)
    (onto : Function.Surjective M) (h : degree d (indicator M)) : r ≤ d := by
  induction r generalizing d with
  | zero => omega
  | succ r ih =>
    obtain ⟨v,hv⟩ := onto (Fin.cons 1 (fun _ : Fin r => (0 : Bit)))
    have head : M v 0 = 1 := by simp [hv]
    have rest (i : Fin r) : M v i.succ = 0 := by simp [hv]
    cases d with
    | zero =>
      rw [degree] at h
      have ne : M v ≠ 0 := by
        intro x
        rw [x] at head
        exact zero_ne_one head
      have bad := h 0 v
      simp [indicator, ne] at bad
    | succ d =>
      let T : V →+ Cube r := {
        toFun := fun x i => M x i.succ
        map_zero' := by funext i; simp
        map_add' := by intro x y; funext i; simp }
      have sur : Function.Surjective T := by
        intro y
        obtain ⟨x,hx⟩ := onto (Fin.cons 0 y)
        refine ⟨x, ?_⟩
        funext i
        change M x i.succ = y i
        simp [hx]
      have check (x : V) : M x = 0 ↔ M x 0 = 0 ∧ T x = 0 := by
        constructor
        · intro hx
          exact ⟨by simp [hx], by funext i; change M x i.succ = 0; simp [hx]⟩
        · rintro ⟨hz,ht⟩
          funext i
          cases i using Fin.cases with
          | zero => exact hz
          | succ k => exact congrFun ht k
      have tv : T v = 0 := by
        funext i
        exact rest i
      have deriv : delta v (indicator M) = indicator T := by
        funext x
        unfold delta indicator
        simp only [check]
        simp only [map_add, Pi.add_apply, head, tv, add_zero]
        by_cases t : T x = 0
        · rcases dichotomy (M x 0) with ht | ht
          · simp [t, ht]
          · simp [t, ht, twice]
        · simp [t]
      rw [degree] at h
      have low := h v
      rw [deriv] at low
      exact Nat.succ_le_succ (ih d T sur low)

/-- Center the variables at any fixed point. The r independent fixed
equations are represented by the surjection M. -/
theorem fixed_locus (r d : ℕ) (f : V → Bit) (small : Expr d f)
    (A : V →+ V) (b : V) (M : V →+ Cube r) (onto : Function.Surjective M)
    (fixed : ∀ x, A x + b = x ↔ M x = 0)
    (flip : ∀ x, A x + b ≠ x → f (A x + b) + f x = 1) : r ≤ d := by
  have e : indicator M = fun x => (f (A x + b) + f x) + 1 := by
    funext x
    by_cases hx : M x = 0
    · rw [indicator, if_pos hx, (fixed x).mpr hx, twice, zero_add]
    · rw [indicator, if_neg hx, flip x (mt (fixed x).mp hx), twice]
  have h := expr_degree small
  apply indicator_bound r d M onto
  rw [e]
  exact addition _ _ _ (addition _ _ _ (substitution _ _ h A b) h) (constant _ _)

/-- Move a fixed point to the origin, allowing a translated locus. -/
theorem shifted_bound (r d : ℕ) (f : V → Bit) (small : Expr d f)
    (A : V →+ V) (b : V) (M : V →+ Cube r) (onto : Function.Surjective M)
    (offset : Cube r) (fixed : ∀ x, A x + b = x ↔ M x = offset)
    (flip : ∀ x, A x + b ≠ x → f (A x + b) + f x = 1) : r ≤ d := by
  obtain ⟨v,hv⟩ := onto offset
  have e : indicator M = fun x => (f (A (x+v) + b) + f (x+v)) + 1 := by
    funext x
    have hyp : A (x+v) + b = x+v ↔ M x = 0 := by
      rw [fixed, map_add M, hv, add_eq_right]
    by_cases hx : M x = 0
    · rw [indicator, if_pos hx, hyp.mpr hx, twice, zero_add]
    · rw [indicator, if_neg hx, flip _ (mt hyp.mp hx), twice]
  have h := expr_degree small
  apply indicator_bound r d M onto
  rw [e]
  have original := addition _ _ _ (addition _ _ _ (substitution _ _ h A b) h)
    (constant d (V := V) 1)
  exact substitution d _ original (AddMonoidHom.id V) v

/-- Pointwise scheme equations over F₂. -/
theorem parameter_test {n : ℕ} (f : Cube n → Bit) (h : Cube n → Cube n) :
    (∀ x, h x ≠ 0 → f (x+h x) + f x = 1) ↔
      ∀ x i, h x i * (f (x+h x) + f x + 1) = 0 := by
  constructor
  · intro flip x i
    by_cases hx : h x = 0
    · simp [hx]
    · rw [flip x hx, twice, mul_zero]
  · intro test x hx
    by_contra ne
    apply hx
    funext i
    have b := test x i
    have z : f (x+h x) + f x = 0 := (dichotomy _).resolve_right ne
    rw [z, zero_add, mul_one] at b
    exact b

#print axioms expr_degree
#print axioms fixed_locus
#print axioms shifted_bound
#print axioms parameter_test
end PvBQP.AffDegree

