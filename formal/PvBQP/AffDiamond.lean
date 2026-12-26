import PvBQP.AffWitness

/-! M1. The two branches of the local diamond are phrased in terms of
representatives in the original history space. The paper identifies these
representatives with the affine quotients and proves selector independence. -/
namespace PvBQP.AffDiamond

open PvBQP.AffRank PvBQP.AffWitness

variable {V Y : Type} [AddCommGroup V]

def pair (v x y : V) : Prop := y = x ∨ y = x + v

/-- When the cross derivative vanishes, each selector descends through
the other pair and takes both values on that fixed locus. -/
def Commute (f : V → Bit) (v w : V) : Prop :=
  (∀ x, delta v f (x+w) = delta v f x) ∧
  (∀ b, ∃ x, delta w f x = 0 ∧ delta v f x = b)

/-- In the other case, intersection gives exactly one representative of
each surviving pair, with the same phase and endpoint. -/
def SectionRep (f : V → Bit) (p : V → Y) (v w : V) : Prop :=
  ∀ x, delta v f x = 0 →
    ∃! y, pair v x y ∧ delta v f y = 0 ∧ delta w f y = 0 ∧ f y = f x ∧ p y = p x

private theorem sectionRep (f : V → Bit) (p : V → Y) (v w : V)
    (vv : v+v = 0) (hidden : ∀ x, p (x+v) = p x)
    (toggle : ∀ x, delta v (delta w f) x = 1) : SectionRep f p v w := by
  intro x hx
  have stays : delta v f (x+v) = 0 := by
    rw [delta, add_assoc, vv, add_zero, add_comm]
    exact hx
  have same : f (x+v) = f x := add_right_cancel (hx.trans (twice _).symm)
  have t := toggle x
  rw [delta] at t
  rcases dichotomy (delta w f x) with hz | ho
  · rw [hz, add_zero] at t
    refine ⟨x,⟨Or.inl rfl,hx,hz,rfl,rfl⟩,?_⟩
    rintro y ⟨eq,_,hy,_,_⟩
    rcases eq with rfl | rfl
    · rfl
    · exact (zero_ne_one (hy.symm.trans t)).elim
  · rw [ho] at t
    have tz : delta w f (x+v) = 0 := add_right_cancel (t.trans (zero_add _).symm)
    refine ⟨x+v,⟨Or.inr rfl,stays,tz,same,hidden x⟩,?_⟩
    rintro y ⟨eq,_,hy,_,_⟩
    rcases eq with rfl | rfl
    · exact (zero_ne_one (hy.symm.trans ho)).elim
    · rfl

private theorem constant_cross (a : V → Bit) (lin : affine a) (w x : V) :
    delta w a x = delta w a 0 := by
  have eq := lin x w
  rw [delta,delta,zero_add]
  calc
    _ = a (x+w) + a 0 + (a x + a 0) := by
      rw [add_add_add_comm, twice, add_zero]
    _ = a w + a 0 := by
      rw [eq, add_add_add_comm, twice, zero_add]

/-- Both outcomes under the joint surjectivity of the two selectors.
The selectors are the actual phase derivatives. -/
theorem diamond (two : ∀ x : V, x+x = 0) (f : V → Bit) (p : V → Y) (v w : V)
    (hv : ∀ x, p (x+v) = p x) (hw : ∀ x, p (x+w) = p x)
    (av : affine (delta v f))
    (indep : ∀ a b : Bit, ∃ x, delta v f x = a ∧ delta w f x = b) :
    (Commute f v w ∧ Commute f w v) ∨
      (SectionRep f p v w ∧ SectionRep f p w v) := by
  have swap (x : V) : delta v (delta w f) x = delta w (delta v f) x := by
    simp only [delta, add_assoc, add_comm v w]
    abel
  have same (x : V) := constant_cross _ av w x
  rcases dichotomy (delta w (delta v f) 0) with h | h
  · left
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro x
      exact add_right_cancel (((same x).trans h).trans (twice _).symm)
    · intro b
      obtain ⟨x,hx,hy⟩ := indep b 0
      exact ⟨x,hy,hx⟩
    · intro x
      exact add_right_cancel (((swap x).trans ((same x).trans h)).trans (twice _).symm)
    · exact indep 0
  · exact Or.inr ⟨sectionRep f p v w (two v) hv (fun x => (swap x).trans ((same x).trans h)),
      sectionRep f p w v (two w) hw (fun x => (same x).trans h)⟩

/-- A single checkable hypothesis on the presentation yields the flag for
every valid hidden displacement, including the no-move consequence. -/
theorem all_moves [Fintype V] (two : ∀ x : V, x+x = 0) (f : V → Bit) (K : V → Prop)
    (sep : Separates f K) (h : V → V) (ok : PvBQP.AffFactor.Valid f h)
    (hid : ∀ x, K (h x)) : PvBQP.AffFactor.Chain f h :=
  PvBQP.AffFactor.factor two f h ok (as_witness f K sep h hid)

#print axioms diamond
#print axioms all_moves
end PvBQP.AffDiamond
