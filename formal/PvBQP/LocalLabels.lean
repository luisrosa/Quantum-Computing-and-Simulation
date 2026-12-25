import Init

namespace LocalLabels
variable {V : Type} (a b c : V → V)

def Near (x y : V) : Prop := a x = y ∨ b x = y ∨ c x = y

def Rule (p q : V → Nat) : Prop :=
  ∀ x, 2 * p x + q (a x) + q (b x) + q (c x) = 2

def Link (p q : V → Nat) : Prop :=
  ∀ x y, Near a b c x y → p x = 1 → p y = 1 ∨ q x = 1

theorem sync (sym : ∀ x y, Near a b c x y → Near a b c y x)
    {p q : V → Nat} (h : Rule a b c p q) (k : Rule a b c q p)
    (l : Link a b c p q) : p = q := by
  have le : ∀ x, p x ≤ q x := by
    intro x
    have hx := h x
    have kx := k x
    have la := l x (a x) (Or.inl rfl)
    have lb := l x (b x) (Or.inr (Or.inl rfl))
    have lc := l x (c x) (Or.inr (Or.inr rfl))
    omega
  have spread : ∀ x y, Near a b c x y → p x = q x → p y = q y := by
    intro x y adj same
    have hx := h x
    have kx := k x
    have ha := le (a x)
    have hb := le (b x)
    have hc := le (c x)
    rcases adj with rfl | rfl | rfl <;> omega
  funext x
  have hx := h x
  have kx := k x
  have lx := le x
  have ha := spread (a x) x (sym x (a x) (Or.inl rfl))
  have hb := spread (b x) x (sym x (b x) (Or.inr (Or.inl rfl)))
  have hc := spread (c x) x (sym x (c x) (Or.inr (Or.inr rfl)))
  have la := le (a x)
  have lb := le (b x)
  have lc := le (c x)
  omega

def Pattern (z : V → Nat) : Prop := ∀ x,
  (z x = 1 ∧ z (a x) = 0 ∧ z (b x) = 0 ∧ z (c x) = 0) ∨
  (z x = 0 ∧ ((z (a x) = 0 ∧ z (b x) = 1 ∧ z (c x) = 1) ∨
              (z (a x) = 1 ∧ z (b x) = 0 ∧ z (c x) = 1) ∨
              (z (a x) = 1 ∧ z (b x) = 1 ∧ z (c x) = 0)))

theorem characterize (sym : ∀ x y, Near a b c x y → Near a b c y x)
    (p q : V → Nat) :
    (Rule a b c p q ∧ Rule a b c q p ∧ Link a b c p q) ↔
    (p = q ∧ Pattern a b c p) := by
  constructor
  · rintro ⟨h,k,l⟩
    have same := sync a b c sym h k l
    subst q
    refine ⟨rfl, ?_⟩
    intro x
    have hx := h x
    have ha := h (a x)
    have hb := h (b x)
    have hc := h (c x)
    omega
  · rintro ⟨rfl,h⟩
    have r : Rule a b c p p := by
      intro x
      have hx := h x
      omega
    exact ⟨r,r,fun _ _ _ hp => Or.inr hp⟩

#print axioms sync
#print axioms characterize
end LocalLabels
