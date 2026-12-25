import Mathlib

/-! M2. Conditioning by an observation subspace and by the full
pattern image. A slice is indexed by an actual observation, so no
ambient-coordinate multiplicity is charged. -/
namespace PvBQP.Conditioning
open Finset
noncomputable section

/-- A binary plane has three nonzero linear forms. -/
inductive Direction where
  | fst
  | snd
  | both

def form (d : Direction) (x : Bool × Bool) : Bool :=
  match d with
  | .fst => x.1
  | .snd => x.2
  | .both => x.1 != x.2

def triple (x y z : Bool × Bool) : Bool × Bool :=
  ((x.1 != y.1) != z.1, (x.2 != y.2) != z.2)

/-- On one level set of a nonzero form, the affine combination of
three observations must equal one of them. This is special to F₂. -/
theorem binary_line (d : Direction) (x y z : Bool × Bool)
    (xy : form d x = form d y) (xz : form d x = form d z) :
    triple x y z = x ∨ triple x y z = y ∨ triple x y z = z := by
  have all : ∀ a b c e f g : Bool,
      form d (a,b) = form d (c,e) → form d (a,b) = form d (f,g) →
      triple (a,b) (c,e) (f,g) = (a,b) ∨ triple (a,b) (c,e) (f,g) = (c,e) ∨
      triple (a,b) (c,e) (f,g) = (f,g) := by
    cases d <;> decide
  exact all x.1 x.2 y.1 y.2 z.1 z.2 xy xz

/-- Every slice is closed under x−y+z, allowing the empty slice.
This applies to any allowed subset of a plane, including three points. -/
theorem slice_closed {X T J : Type*} [AddCommGroup X] [AddCommGroup T]
    (label : X →+ T) (obs : J → X → Bool × Bool) (dir : J → Direction)
    (allowed : J → Bool × Bool → Prop)
    (affine : ∀ j x y z, obs j (x-y+z) = triple (obs j x) (obs j y) (obs j z))
    (fixed : ∀ j x y, label x = label y → form (dir j) (obs j x) = form (dir j) (obs j y))
    (t : T) (x y z : X)
    (hx : label x = t ∧ ∀ j, allowed j (obs j x))
    (hy : label y = t ∧ ∀ j, allowed j (obs j y))
    (hz : label z = t ∧ ∀ j, allowed j (obs j z)) :
    label (x-y+z) = t ∧ ∀ j, allowed j (obs j (x-y+z)) := by
  constructor
  · rw [map_add,map_sub,hx.1,hy.1,hz.1,sub_self,zero_add]
  · intro j
    rw [affine]
    rcases binary_line _ _ _ _ (fixed j x y (hx.1.trans hy.1.symm))
        (fixed j x z (hx.1.trans hz.1.symm)) with a | a | a
    · rw [a]
      exact hx.2 j
    · rw [a]
      exact hy.2 j
    · rw [a]
      exact hz.2 j

abbrev Bit := ZMod 2

/-- Choose one pattern direction in each obstructing plane and adjoin
all of them to the unbalanced directions. The rank cannot exceed that
of the pattern row space H. -/
theorem resolving {J V : Type*} [AddCommGroup V] [Module Bit V]
    [FiniteDimensional Bit V] (U H : Submodule Bit V) (plane : J → Submodule Bit V)
    (base : U ≤ H) (hits : ∀ j, ∃ x, x ∈ H ∧ x ∈ plane j ∧ x ≠ 0) :
    ∃ S : Submodule Bit V, U ≤ S ∧ S ≤ H ∧
      (∀ j, ∃ x, x ∈ S ∧ x ∈ plane j ∧ x ≠ 0) ∧
      Module.finrank Bit S ≤ Module.finrank Bit H := by
  choose f hf using hits
  let A := Submodule.span Bit (Set.range f)
  let S := U ⊔ A
  have sub : S ≤ H := by
    refine sup_le base (Submodule.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    exact (hf j).1
  refine ⟨S,le_sup_left,sub,?_,Submodule.finrank_mono sub⟩
  intro j
  have mem : f j ∈ A := Submodule.subset_span ⟨j,rfl⟩
  exact ⟨f j,(show A ≤ S from le_sup_right) mem,(hf j).2⟩

theorem label_count (T : Type*) [AddCommGroup T] [Module Bit T]
    [FiniteDimensional Bit T] [Fintype T] :
    Fintype.card T = 2 ^ Module.finrank Bit T := by
  let e := (Module.finBasis Bit T).equivFun.toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, show Fintype.card Bit = 2 from ZMod.card 2]

/-- One inner sum per label. The weight may include any unbalanced
normalization that is fixed by the label. -/
theorem enumerate {X T : Type*} [Fintype X] [Fintype T] [DecidableEq T]
    (label : X → T) (valid : X → Prop) [DecidablePred valid] (w : T → ℂ) (phase : X → ℂ) :
    (∑ x, if valid x then w (label x) * phase x else 0) =
      ∑ t, w t * ∑ x ∈ univ.filter (fun x => label x = t ∧ valid x), phase x := by
  simp only [sum_filter,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : valid x
  · simp [h, mul_ite]
  · simp [h]

variable {X J : Type*} [AddCommGroup X] [Module Bit X]
variable (C : X →ₗ[Bit] (J → Bit)) (s : J → Bit) (α : J → X → Bit)

def admissible (x : X) := ∀ j, (s + C x) j = 0 → α j x = 0

/-- At fixed commutation pattern the admissibility tests are affine
zero tests on the inactive coordinates. -/
theorem pattern_closed (a : J → Bit)
    (affine : ∀ j x y z, α j (x-y+z) = α j x - α j y + α j z)
    (x y z : X)
    (hx : C x = a ∧ admissible C s α x)
    (hy : C y = a ∧ admissible C s α y)
    (hz : C z = a ∧ admissible C s α z) :
    C (x-y+z) = a ∧ admissible C s α (x-y+z) := by
  have eq : C (x-y+z) = a := by
    rw [map_add,map_sub,hx.1,hy.1,hz.1,sub_self,zero_add]
  refine ⟨eq,?_⟩
  intro j h
  rw [eq] at h
  rw [affine,hx.2 j (by rw [hx.1]; exact h),hy.2 j (by rw [hy.1]; exact h),
    hz.2 j (by rw [hz.1]; exact h),sub_self,zero_add]

def index (x : X) : C.range := ⟨C x,x,rfl⟩

theorem attained (p : C.range) : ∃ x, index C x = p := by
  obtain ⟨x,hx⟩ := p.property
  exact ⟨x,Subtype.ext hx⟩

/-- Enumeration over the restricted image, including empty admissible
fibers. The affine offset translates the labels without changing their
number. For the Pauli application take w(p) = 2^(-|p|/2). -/
theorem patterns [Fintype X] [Fintype C.range] [DecidableEq C.range]
    [FiniteDimensional Bit C.range] [DecidablePred (admissible C s α)]
    (w : (J → Bit) → ℂ) (phase : X → ℂ) :
    Fintype.card C.range = 2 ^ Module.finrank Bit C.range ∧
    (∑ x, if admissible C s α x then w (s + C x) * phase x else 0) =
      ∑ p : C.range, w (s + p.val) *
        ∑ x ∈ univ.filter (fun x => index C x = p ∧ admissible C s α x), phase x :=
  ⟨label_count C.range,
    enumerate (index C) (admissible C s α) (fun p => w (s + p.val)) phase⟩

end
end PvBQP.Conditioning
