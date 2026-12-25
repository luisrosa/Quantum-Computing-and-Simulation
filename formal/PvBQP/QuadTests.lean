import PvBQP.AffDegree
import PvBQP.QuadLaw

/-! M4. Degree and sufficiency of the endpoint tests. There is no
hypothesis on the degree of the endpoint-only part after differencing. -/
namespace PvBQP.QuadTests
open Finset PvBQP.AffRank PvBQP.AffDegree PvBQP.QuadLaw

variable {V Z : Type} [AddCommGroup V] [AddCommGroup Z]

theorem first (g : V → Bit) (small : degree 1 g) : affine g := by
  intro x y
  rw [degree] at small
  have c := small y
  rw [degree] at c
  have e := c x 0
  simp only [delta, zero_add] at e
  have t : ∀ a b c d : Bit, a+b = c+d → a+d = b+c := by decide
  exact t _ _ _ _ e

theorem second (f : V → Bit) (small : degree 2 f) : quadratic f := by
  intro x y h
  have p (u : V) : pol f u h = delta h f u + delta h f 0 := by
    simp only [pol,delta,zero_add]
    abel
  rw [degree] at small
  rw [p,p,p,first _ (small h) x y]
  have t : ∀ a b c : Bit, a+b = (a+c) + (b+c) := by decide
  exact t _ _ _

def embed (V Z : Type) [AddCommGroup V] [AddCommGroup Z] : Z →+ V × Z where
  toFun z := (0,z)
  map_zero' := rfl
  map_add' := by intro x y; simp

/-- Fixed hidden directions give tests of endpoint degree at most two. -/
theorem test (F : V × Z → Bit) (small : Expr 3 F) (h : V) :
    degree 2 (fun z => F (h,z) + F (0,z)) := by
  have d := expr_degree small
  rw [degree] at d
  have s := substitution 2 _ (d (h,0)) (embed V Z) 0
  simpa [embed,delta] using s

/-- The alternating pencil entries are affine in the endpoint. -/
theorem pencil (F : V × Z → Bit) (small : Expr 3 F) (x y : V) :
    affine (fun z => pol (fun k => F (k,z)) x y) := by
  have d := expr_degree small
  rw [degree] at d
  have e := d (y,0)
  rw [degree] at e
  have s := substitution 1 _ (e (x,0)) (embed V Z) 0
  have eq : (fun z => pol (fun k => F (k,z)) x y) =
      fun z => delta (x,0) (delta (y,0) F) (embed V Z z + 0) := by
    funext z
    simp [pol,delta,embed]
    abel
  rw [eq]
  exact first _ s

/-- Any spanning family of radical vectors suffices. On a slice with
fixed pencil, the same family works throughout the slice. -/
theorem basis_test {I : Type} (f : V → Bit) (v : I → V)
    (in_rad : ∀ i, rad f (v i))
    (spans : ∀ h, rad f h → ∃ s : Finset I, h = ∑ i ∈ s, v i) :
    good f ↔ ∀ i, f (v i) + f 0 = 0 := by
  classical
  constructor
  · intro ok i
    rw [ok _ (in_rad i), twice]
  · intro testval h hh
    obtain ⟨s,rfl⟩ := spans h hh
    clear hh
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, add_comm (v i)]
      have e := centered_add f (∑ j ∈ s, v j) (v i) (in_rad i)
      rw [testval, add_zero, ih] at e
      exact add_right_cancel e

#print axioms second
#print axioms test
#print axioms pencil
#print axioms basis_test
end PvBQP.QuadTests
