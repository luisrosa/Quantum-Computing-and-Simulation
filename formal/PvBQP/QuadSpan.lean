import PvBQP.QuadSlice

/-! M4. The rank test on generators and their pair sums recognizes
the whole binary span. Linear combinations are finite subset sums. -/
namespace PvBQP.QuadSpan
open Finset PvBQP.AffRank PvBQP.QuadSlice

variable {V I : Type}

def Relation (B : V → V → Bit) : Prop :=
  ∀ x y u v, B x y * B u v = B x u * B y v - B x v * B y u

theorem zero_relation : Relation (0 : V → V → Bit) := by
  intro x y u v
  simp

/-- A single nonzero entry encodes each row by just two bits. -/
theorem at_most_four (B : V → V → Bit) (r : Relation B) : Low B := by
  classical
  by_cases h : ∃ x y, B x y = 1
  · obtain ⟨x,y,hxy⟩ := h
    let decode : Bit × Bit → V → Bit :=
      fun p v => p.1 * B y v - B x v * p.2
    refine ⟨univ.image decode,card_image_le.trans ?_,?_⟩
    · apply le_of_eq
      rw [card_univ,Fintype.card_prod,show Fintype.card Bit = 2 from ZMod.card 2]
    · intro u
      refine mem_image.mpr ⟨(B x u,B y u),mem_univ _,?_⟩
      funext v
      have eq := r x y u v
      rw [hxy,one_mul] at eq
      exact eq.symm
  · refine ⟨{0},by simp,?_⟩
    intro u
    apply mem_singleton.mpr
    funext v
    exact (dichotomy _).resolve_right (fun e => h ⟨u,v,e⟩)

/-- The determinant relation is quadratic in the form. Single and
pair terms therefore suffice to verify any larger sum. -/
theorem combine {A B C : V → V → Bit} (a : Relation A) (b : Relation B)
    (c : Relation C) (ab : Relation (A+B)) (ac : Relation (A+C)) (bc : Relation (B+C)) :
    Relation (A+B+C) := by
  intro x y u v
  have p := ab x y u v
  have q := ac x y u v
  have r := bc x y u v
  simp only [Pi.add_apply] at p q r ⊢
  have e := a x y u v
  have f := b x y u v
  have g := c x y u v
  linear_combination p + q + r - e - f - g

theorem span_relation (B : I → V → V → Bit)
    (one : ∀ i, Relation (B i)) (pair : ∀ i j, Relation (B i + B j))
    (s : Finset I) :
    Relation (∑ i ∈ s, B i) ∧ ∀ j, Relation ((∑ i ∈ s, B i) + B j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨zero_relation,fun j => by rw [zero_add]; exact one j⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,add_comm (B i)]
    exact ⟨ih.2 i, fun j => combine ih.1 (one i) (one j) (ih.2 i) (ih.2 j) (pair i j)⟩

variable [AddCommGroup V]

/-- Rank at most two throughout a binary span iff the tests on its
generators and pair sums pass. No independence hypothesis is needed. -/
theorem recognition (B : I → V → V → Bit) (alt : ∀ i, Alternating (B i)) :
    (∀ s : Finset I, Low (∑ i ∈ s, B i)) ↔
      (∀ i, Low (B i)) ∧ (∀ i j, Low (B i + B j)) := by
  classical
  constructor
  · intro all
    constructor
    · intro i
      simpa using all {i}
    · intro i j
      by_cases h : i = j
      · subst j
        have z : B i + B i = 0 := by
          funext x y
          exact twice _
        rw [z]
        exact at_most_four _ zero_relation
      · simpa [h] using all {i,j}
  · rintro ⟨low,pair⟩ s
    have one (i : I) : Relation (B i) := relation (alt i) (low i)
    have both (i j : I) : Relation (B i + B j) :=
      relation (plus (alt i) (alt j)) (pair i j)
    exact at_most_four _ (span_relation B one both s).1

#print axioms recognition
end PvBQP.QuadSpan
