import PvBQP.AffWitness

/-! M1. The two branches of the local diamond are phrased in terms of
representatives in the original history space. The paper identifies these
representatives with the affine quotients. -/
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

private theorem separating_bit (f : V → Bit) (K : V → Prop) (sep : Separates f K)
    (v : V) (hid : K v) (nz : v ≠ 0) :
    ∃ e, ∀ x, delta e (delta v f) x = 1 := by
  obtain ⟨e,_,⟨i,hi⟩,mix⟩ := sep (fun _ : Unit => v) (fun _ => hid) ⟨(),nz⟩
  exact ⟨e,fun x => (mix x i).trans hi⟩

private theorem either_value (a : V → Bit) (e : V) (flip : ∀ x, delta e a x = 1)
    (x : V) (b : Bit) : a x = b ∨ a (x+e) = b := by
  have truth : ∀ i j k : Bit, j+i = 1 → i = k ∨ j = k := by decide
  exact truth (a x) (a (x+e)) b (flip x)

private theorem hit_value (f : V → Bit) (K : V → Prop) (sep : Separates f K)
    (v : V) (hid : K v) (nz : v ≠ 0) (b : Bit) : ∃ x, delta v f x = b := by
  obtain ⟨e,flip⟩ := separating_bit f K sep v hid nz
  rcases either_value _ e flip 0 b with h | h
  · exact ⟨0,h⟩
  · exact ⟨0+e,h⟩

/-- The witness for v+w toggles precisely one selector. Use a single
direction witness to first set the other selector to its requested value. -/
theorem independent (f : V → Bit) (K : V → Prop) (sep : Separates f K)
    (v w : V) (hv : K v) (hw : K w) (hs : K (v+w))
    (nv : v ≠ 0) (nw : w ≠ 0) (ns : v+w ≠ 0) (av : affine (delta v f)) :
    ∀ a b : Bit, ∃ x, delta v f x = a ∧ delta w f x = b := by
  intro a b
  obtain ⟨e,flip⟩ := separating_bit f K sep (v+w) hs ns
  have link (z : V) : delta v f (z+w) + delta w f z = delta (v+w) f z := by
    simp only [delta, add_assoc, add_comm w v]
    rw [← add_assoc (f (z+w)), twice, zero_add]
  have one (x : V) : delta e (delta v f) 0 + delta e (delta w f) x = 1 := by
    rw [← constant_cross _ av e (x+w)]
    -- Expand just the outer differences, then group the two evaluations
    -- at x+e and the two at x using the addition identity for directions.
    change delta v f (x+w+e) + delta v f (x+w) +
      (delta w f (x+e) + delta w f x) = 1
    rw [add_right_comm x w e, add_add_add_comm, link, link]
    exact flip x
  rcases dichotomy (delta e (delta v f) 0) with h | h
  · have stable (x : V) : delta v f (x+e) = delta v f x :=
      add_right_cancel (((constant_cross _ av e x).trans h).trans (twice _).symm)
    have changes (x : V) : delta e (delta w f) x = 1 := by
      simpa only [h,zero_add] using one x
    obtain ⟨x,hx⟩ := hit_value f K sep v hv nv a
    rcases either_value _ e changes x b with hy | hy
    · exact ⟨x,hx,hy⟩
    · exact ⟨x+e,(stable x).trans hx,hy⟩
  · have stable (x : V) : delta w f (x+e) = delta w f x := by
      have z : delta e (delta w f) x = 0 := by
        have t := one x
        rw [h] at t
        exact add_left_cancel (t.trans (add_zero _).symm)
      exact add_right_cancel (z.trans (twice _).symm)
    have changes (x : V) : delta e (delta v f) x = 1 := (constant_cross _ av e x).trans h
    obtain ⟨x,hx⟩ := hit_value f K sep w hw nw b
    rcases either_value _ e changes x a with hy | hy
    · exact ⟨x,hy,hx⟩
    · exact ⟨x+e,hy,(stable x).trans hx⟩

/-- Local joining for distinct nonzero hidden rank-one directions under
the simultaneous condition. No independence hypothesis is needed. -/
theorem separated_diamond (two : ∀ x : V, x+x = 0) (f : V → Bit) (p : V → Y)
    (sep : Separates f (fun v => ∀ x, p (x+v) = p x)) (v w : V)
    (hv : ∀ x, p (x+v) = p x) (hw : ∀ x, p (x+w) = p x)
    (nv : v ≠ 0) (nw : w ≠ 0) (ne : v ≠ w) (av : affine (delta v f)) :
    (Commute f v w ∧ Commute f w v) ∨
      (SectionRep f p v w ∧ SectionRep f p w v) := by
  have hs (x : V) : p (x+(v+w)) = p x := by rw [← add_assoc, hw, hv]
  have ns : v+w ≠ 0 := fun h => ne (add_right_cancel (h.trans (two w).symm))
  exact diamond two f p v w hv hw av
    (independent f (fun z : V => ∀ x : V, p (x + z) = p x) sep v w hv hw hs nv nw ns av)

/-- A single checkable hypothesis on the presentation yields the flag for
every valid hidden displacement, including the no-move consequence. -/
theorem all_moves [Fintype V] (two : ∀ x : V, x+x = 0) (f : V → Bit) (K : V → Prop)
    (sep : Separates f K) (h : V → V) (ok : PvBQP.AffFactor.Valid f h)
    (hid : ∀ x, K (h x)) : PvBQP.AffFactor.Chain f h :=
  PvBQP.AffFactor.factor two f h ok (as_witness f K sep h hid)

#print axioms diamond
#print axioms independent
#print axioms separated_diamond
#print axioms all_moves
end PvBQP.AffDiamond
