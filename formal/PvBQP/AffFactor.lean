import PvBQP.AffRank

/-! M1. Factor an affine displacement on the original ambient space.
A chain records the fixed loci and the displacement images before taking
quotients. Each extension adds exactly one binary direction on the preceding
fixed locus. No choice of vector-space coordinates is needed in this file. -/

namespace PvBQP.AffFactor

open PvBQP.AffRank

variable {V : Type} [AddCommGroup V]

/-- The affine identity uses ternary addition over a binary vector space.
The last clause is the fixed-coset consequence of balanced cancellation. -/
structure Valid (f : V → Bit) (h : V → V) : Prop where
  affine : ∀ x y z, h (x + y + z) = h x + h y + h z
  stable : ∀ x y, h (x + h y) = h x
  fixed : ∃ x, h x = 0
  flip : ∀ x, h x ≠ 0 → delta (h x) f x = 1
  coherent : ∀ x y, h x = 0 → delta (h y) f x = 0

/-- Every nontrivial subfamily of the displacement image has a common
mixed-difference witness. In the paper apply the condition to its span,
then extend the functional to the ambient binary space. -/
def Witness (f : V → Bit) (h : V → V) : Prop :=
  ∀ j : V → V, (∀ x, ∃ y, h y = j x) → (∃ x, j x ≠ 0) →
    ∃ (e : V) (a : V →+ Bit), (∃ y, a (j y) = 1) ∧
      ∀ x y, delta e (delta (j y) f) x = a (j y)

/-- One step from the smaller displacement j to h. On Fix j the values
of h are precisely 0,u. Both maps are constant along the other's image.
The two translates of the smaller image cover the larger one. -/
structure Extension (j h : V → V) (u : V) : Prop where
  included : ∀ x, ∃ y, h y = j x
  missing : ∀ x, j x ≠ u
  attained : ∃ x, h x = u
  cover : ∀ x, h x = j x ∨ h x = j x + u
  locus : ∀ x, j x = 0 ↔ h x = 0 ∨ h x = u
  descends : ∀ x y, h (x + j y) = h x
  tangent : ∀ x y, j (x + h y) = j x

inductive Chain (f : V → Bit) : (V → V) → Prop where
  | base : Chain f (fun _ => 0)
  | step {j h : V → V} {u : V} :
      Chain f j → Valid f h → Extension j h u → Chain f h

def proj (a : V →+ Bit) (u v : V) : V := if a v = 0 then v else v + u

private theorem proj_add (two : ∀ x : V, x + x = 0) (a : V →+ Bit)
    (u x y : V) : proj a u (x+y) = proj a u x + proj a u y := by
  rcases dichotomy (a x) with hx | hx <;> rcases dichotomy (a y) with hy | hy <;>
    simp only [proj, map_add, hx, hy, zero_add, add_zero, twice, one_ne_zero,
      if_true, if_false]
  all_goals first | exact add_assoc _ _ _ | exact add_right_comm _ _ _ | exact (show x + u + (y + u) = x + y from by
    calc
      _ = x + y + (u + u) := by abel
      _ = x + y := by rw [two, add_zero]).symm

theorem pivot (f : V → Bit) (h : V → V) (ok : Valid f h)
    (a : V →+ Bit) (e u : V)
    (translate : ∀ x, h (x+e) = h x + u) (hit : ∃ y, a (h y) = 1)
    (mixed : ∀ x y, delta e (delta (h y) f) x = a (h y)) :
    a u = 1 := by
  obtain ⟨b, hb⟩ := ok.fixed
  have ne : u ≠ 0 := by
    intro hu
    obtain ⟨y, hy⟩ := hit
    have ny : h y ≠ 0 := by
      intro bad
      rw [bad, map_zero] at hy
      exact zero_ne_one hy
    have he : h (y + e) = h y := by rw [translate, hu, add_zero]
    have nxt := ok.flip (y+e) (by rw [he]; exact ny)
    rw [he] at nxt
    have m := mixed y y
    rw [delta, nxt, ok.flip y ny, twice, hy] at m
    exact zero_ne_one m
  have he : h (b+e) = u := by rw [translate, hb, zero_add]
  have m := mixed b (b+e)
  rw [delta, ok.flip (b+e) (by rw [he]; exact ne), ok.coherent b (b+e) hb,
    add_zero, he] at m
  exact m.symm

/-- The projected displacement inherits the original sign and fixed-coset
conditions directly. Thus one can iterate without reproving saturation. -/
theorem lower (two : ∀ x : V, x+x = 0) (f : V → Bit) (h : V → V)
    (ok : Valid f h) (a : V →+ Bit) (e : V) (hit : ∃ y, a (h y) = 1)
    (mixed : ∀ x y, delta e (delta (h y) f) x = a (h y)) :
    ∃ (j : V → V) (u : V), Valid f j ∧ Extension j h u := by
  obtain ⟨b,hb⟩ := ok.fixed
  let u := h (b+e)
  have trans (x : V) : h (x+e) = h x + u := by
    have t := ok.affine x b (b+e)
    rw [show x+b+(b+e) = x+e by rw [← add_assoc, add_assoc x b b, two, add_zero],
      hb, add_zero] at t
    exact t
  have au := pivot f h ok a e u trans hit mixed
  let j := fun x => proj a u (h x)
  have aj (x : V) : a (j x) = 0 := by
    rcases dichotomy (a (h x)) with e0 | e1
    · simp [j, proj, e0]
    · simp [j, proj, e1, au, twice]
  have inc (x : V) : ∃ y, h y = j x := by
    by_cases hx : a (h x) = 0
    · exact ⟨x, by simp [j, proj, hx]⟩
    · exact ⟨x+e, by simp [j, proj, hx, trans]⟩
  have cover (x : V) : h x = j x ∨ h x = j x + u := by
    by_cases hx : a (h x) = 0
    · left; simp [j, proj, hx]
    · right; simp [j, proj, hx, add_assoc, two]
  have locus (x : V) : j x = 0 ↔ h x = 0 ∨ h x = u := by
    constructor
    · intro hz
      simpa only [hz, zero_add] using cover x
    · rintro (hz | hu)
      · simp [j, proj, hz]
      · simp [j, proj, hu, au, two]
  have same (x y : V) : delta (j y) f (x+e) = delta (j y) f x := by
    obtain ⟨z,hz⟩ := inc y
    have eq := mixed x z
    rw [delta, hz, aj] at eq
    exact add_right_cancel (eq.trans (twice _).symm)
  refine ⟨j,u,⟨?_,?_,⟨b,(locus b).mpr (Or.inl hb)⟩,?_,?_⟩,
    ⟨inc,?_,⟨b+e,rfl⟩,cover,locus,?_,?_⟩⟩
  · intro x y z
    simp only [j, ok.affine, proj_add two]
  · intro x y
    obtain ⟨z,hz⟩ := inc y
    rw [← hz]
    change proj a u (h (x+h z)) = proj a u (h x)
    rw [ok.stable]
  · intro x hx
    by_cases h0 : a (h x) = 0
    · have eq : h x = j x := by simp [j, proj, h0]
      rw [← eq]
      exact ok.flip x (by rw [eq]; exact hx)
    · have eq : h (x+e) = j x := by simp [j, proj, h0, trans]
      rw [← same x x, ← eq]
      exact ok.flip (x+e) (by rw [eq]; exact hx)
  · intro x y hx
    obtain ⟨z,hz⟩ := inc y
    rcases (locus x).mp hx with h0 | hu
    · rw [← hz]; exact ok.coherent x z h0
    · rw [← same x y, ← hz]
      exact ok.coherent (x+e) z (by rw [trans, hu, two])
  · intro x eq
    have t := aj x
    rw [eq, au] at t
    exact one_ne_zero t
  · intro x y
    obtain ⟨z,hz⟩ := inc y
    rw [← hz, ok.stable]
  · intro x y
    change proj a u (h (x+h y)) = proj a u (h x)
    rw [ok.stable]

/-- Complete flag, with every intermediate reversal and nested image.
Finiteness is used only for termination. -/
theorem factor [Fintype V] (two : ∀ x : V, x+x = 0) (f : V → Bit)
    (h : V → V) (ok : Valid f h) (wit : Witness f h) : Chain f h := by
  classical
  suffices ∀ n : ℕ, ∀ g : V → V, Valid f g → Witness f g →
      (Finset.univ.image g).card ≤ n → Chain f g by
    exact this _ h ok wit le_rfl
  intro n
  induction n with
  | zero =>
    intro g _ _ small
    have pos : 0 < (Finset.univ.image g).card :=
      Finset.card_pos.mpr ⟨g 0, Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
    omega
  | succ n ih =>
    intro g v w small
    by_cases nz : ∃ x, g x ≠ 0
    · obtain ⟨e,a,hit,mix⟩ := w g (fun x => ⟨x,rfl⟩) nz
      obtain ⟨j,u,vj,ext⟩ := lower two f g v a e hit mix
      refine Chain.step (u := u) (j := j) ?_ v ext
      have sub : Finset.univ.image j ⊆ Finset.univ.image g := by
        intro l hl
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨y,hy⟩ := ext.included x
        exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,hy⟩
      have strict : (Finset.univ.image j).card < (Finset.univ.image g).card := by
        apply Finset.card_lt_card
        refine ⟨sub,?_⟩
        intro back
        obtain ⟨x,hx⟩ := ext.attained
        obtain ⟨y,_,hy⟩ := Finset.mem_image.mp
          (back (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩))
        exact ext.missing y hy
      refine ih j vj ?_ (by omega)
      intro k inc
      apply w k
      intro x
      obtain ⟨y,hy⟩ := inc x
      obtain ⟨z,hz⟩ := ext.included y
      exact ⟨z,hz.trans hy⟩
    · have z : ∀ x, g x = 0 := fun x => by
        by_contra nx
        exact nz ⟨x,nx⟩
      rw [show g = fun _ => 0 from funext z]
      exact Chain.base

#print axioms factor
end PvBQP.AffFactor
