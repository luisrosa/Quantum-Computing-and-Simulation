import PvBQP.QuadLaw

/-! M4. A four-cell decomposition from the basis and pair tests.
Rank at most two over F₂ means at most four distinct rows. Choose one
nonzero form and kill two of its rows. The determinant relation forces
all the other forms to vanish on this same kernel. -/
namespace PvBQP.QuadSlice
open Finset PvBQP.AffRank PvBQP.QuadLaw

variable {V : Type} [AddCommGroup V]

structure Alternating (B : V → V → Bit) : Prop where
  add : ∀ x y z, B (x+y) z = B x z + B y z
  symm : ∀ x y, B x y = B y x
  diag : ∀ x, B x x = 0

def Low (B : V → V → Bit) : Prop :=
  ∃ S : Finset (V → Bit), S.card ≤ 4 ∧ ∀ x, B x ∈ S

def wedge (a b : V →+ Bit) (x y : V) := a x * b y - a y * b x

theorem zero_row {B : V → V → Bit} (alt : Alternating B) (x : V) : B 0 x = 0 := by
  have e := alt.add 0 0 x
  rw [zero_add, twice] at e
  exact e

theorem plus {B C : V → V → Bit} (alt : Alternating B) (other : Alternating C) :
    Alternating (fun x y => B x y + C x y) := by
  constructor
  · intro x y z
    rw [alt.add,other.add]
    abel
  · intro x y
    rw [alt.symm x y,other.symm x y]
  · intro x
    rw [alt.diag,other.diag,zero_add]

def row {B : V → V → Bit} (alt : Alternating B) (x : V) : V →+ Bit where
  toFun t := B t x
  map_zero' := zero_row alt _
  map_add' := fun u v => alt.add u v x

/-- Construct the two factors by evaluating at an off-diagonal one. -/
theorem decompose {B : V → V → Bit} (alt : Alternating B) (low : Low B)
    {x y : V} (unit : B x y = 1) :
    ∀ u v, B u v = wedge (row alt x) (row alt y) u v := by
  classical
  obtain ⟨S,bound,all⟩ := low
  have rev : B y x = 1 := (alt.symm _ _).trans unit
  have xy : B (x+y) x = 1 := by rw [alt.add,alt.diag,rev,zero_add]
  have yx : B (x+y) y = 1 := by rw [alt.add,alt.diag,unit,add_zero]
  have diff (s t z : V) (hs : B s z = 0) (ht : B t z = 1) : B s ≠ B t := by
    intro h
    exact zero_ne_one (hs.symm.trans ((congrFun h z).trans ht))
  have z₁ := diff 0 x y (zero_row alt _) unit
  have z₂ := diff 0 y x (zero_row alt _) rev
  have z₃ := diff 0 (x+y) x (zero_row alt _) xy
  have d₁ := diff x y x (alt.diag x) rev
  have d₂ := diff x (x+y) x (alt.diag x) xy
  have d₃ := diff y (x+y) y (alt.diag y) yx
  let R : Finset (V → Bit) := {B 0, B x, B y, B (x+y)}
  have size : R.card = 4 := by simp [R,z₁,z₂,z₃,d₁,d₂,d₃]
  have sub : R ⊆ S := by
    intro r hr
    simp only [R,mem_insert,mem_singleton] at hr
    rcases hr with h|h|h|h <;> rw [h] <;> exact all _
  have eq := eq_of_subset_of_card_le sub (bound.trans size.ge)
  intro u v
  have mem : B u ∈ R := by rw [eq]; exact all u
  simp only [R,mem_insert,mem_singleton] at mem
  change B u v = B u x * B v y - B v x * B u y
  rw [alt.symm v y, alt.symm v x]
  have minus : ∀ a b : Bit, a-b = a+b := by decide
  rw [minus]
  rcases mem with h|h|h|h
  · rw [h]
    simp [zero_row alt]
  · rw [h]
    simp [alt.diag,unit]
  · rw [h]
    simp [alt.diag,rev]
  · rw [h,xy,yx,alt.add]
    simp [add_comm]

/-- Plücker's four-point relation, including the zero form. -/
theorem relation {B : V → V → Bit} (alt : Alternating B) (low : Low B)
    (x y u v : V) :
    B x y * B u v = B x u * B y v - B x v * B y u := by
  by_cases h : ∃ s t, B s t = 1
  · obtain ⟨s,t,e⟩ := h
    rw [decompose alt low e x y, decompose alt low e u v, decompose alt low e x u,
      decompose alt low e y v, decompose alt low e x v, decompose alt low e y u]
    unfold wedge
    ring
  · have z (s t : V) : B s t = 0 :=
      (dichotomy _).resolve_right (fun e => h ⟨s,t,e⟩)
    simp [z]

theorem kill {B C : V → V → Bit} (a : Alternating B) (b : Alternating C)
    (lb : Low B) (lc : Low C) (pair : Low (fun x y => B x y + C x y))
    {x y : V} (unit : B x y = 1) (u v : V)
    (ux : B u x = 0) (uy : B u y = 0) (vx : B v x = 0) (vy : B v y = 0) :
    C u v = 0 := by
  have z : B u v = 0 := by
    rw [decompose a lb unit]
    change B u x * B v y - B v x * B u y = 0
    simp [ux,uy]
  have e := relation (plus a b) pair u v x y
  simp only [ux,uy,vx,vy,z,zero_add,unit,← relation b lc u v x y] at e
  rw [mul_add,mul_one] at e
  exact add_right_cancel (e.trans (zero_add _).symm)

/-- The kernel of restriction to ker a is exactly the space a ∧ V*.
The proof constructs a second factor from any point w with a w = 1. -/
theorem common_factor {B : V → V → Bit} (alt : Alternating B)
    (a : V →+ Bit) (w : V) (unit : a w = 1) :
    (∀ x y, a x = 0 → a y = 0 → B x y = 0) ↔
    ∃ b : V →+ Bit, ∀ x y, B x y = wedge a b x y := by
  constructor
  · intro zero
    refine ⟨row alt w, ?_⟩
    intro x y
    change B x y = a x * B y w - a y * B x w
    have right (u v z : V) : B u (v+z) = B u v + B u z := by
      rw [alt.symm u, alt.add, alt.symm u v, alt.symm u z]
    have minus : ∀ c d : Bit, c-d = c+d := by decide
    rw [minus]
    rcases dichotomy (a x) with hx|hx <;> rcases dichotomy (a y) with hy|hy
    · simp [hx,hy,zero x y hx hy]
    · have e := zero x (y+w) hx (by rw [map_add,hy,unit,twice])
      rw [right] at e
      simp only [hx,hy,zero_mul,one_mul,zero_add]
      exact add_right_cancel (e.trans (twice _).symm)
    · have e := zero (x+w) y (by rw [map_add,hx,unit,twice]) hy
      rw [alt.add,alt.symm w y] at e
      simp only [hx,hy,zero_mul,one_mul,add_zero]
      exact add_right_cancel (e.trans (twice _).symm)
    · have e := zero (x+w) (y+w) (by rw [map_add,hx,unit,twice])
        (by rw [map_add,hy,unit,twice])
      rw [alt.add,right,right,alt.diag,add_zero,alt.symm w y,add_assoc,
        add_comm (B x w) (B y w)] at e
      simp only [hx,hy,one_mul]
      exact add_right_cancel (e.trans (twice _).symm)
  · rintro ⟨b,h⟩ x y hx hy
    simp [h,wedge,hx,hy]

variable {I : Type}

/-- A single nonzero test determines a selector killing every test,
even when the other tests have no common factor. -/
theorem selector (B : I → V → V → Bit) (alt : ∀ i, Alternating (B i))
    (low : ∀ i, Low (B i)) (pairs : ∀ i j, Low (fun x y => B i x y + B j x y)) :
    ∃ P : V →+ Bit × Bit, ∀ i u v, P u = 0 → P v = 0 → B i u v = 0 := by
  by_cases h : ∃ i x y, B i x y = 1
  · obtain ⟨i,x,y,e⟩ := h
    let P := (row (alt i) x).prod (row (alt i) y)
    refine ⟨P, ?_⟩
    intro j u v hu hv
    exact kill (alt i) (alt j) (low i) (low j) (pairs i j) e u v
      (congrArg Prod.fst hu) (congrArg Prod.snd hu)
      (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  · exact ⟨0, fun i u v _ _ => (dichotomy _).resolve_right (fun e => h ⟨i,u,v,e⟩)⟩

theorem polarization (binary : ∀ x : V, x+x = 0) (q : V → Bit) (quad : quadratic q) :
    Alternating (pol q) := by
  refine ⟨quad, ?_, ?_⟩
  · intro x y
    unfold pol
    rw [add_comm x y]
    abel
  · intro x
    rw [pol,binary,add_assoc (q 0) (q x) (q x),twice,add_zero,twice]

variable {W : Type} [AddCommGroup W]

/-- An affine cell is allowed to be empty. The closure condition uses
the affine combination x - y + z, which equals x + y + z over F₂. -/
def AffineCell (C : V → Prop) : Prop :=
  ∀ x y z, C x → C y → C z → C (x+y+z)

def cell (P : V →+ W) (q : I → V → Bit) (c : W) (x : V) : Prop :=
  P x = c ∧ ∀ i, q i x = 0

theorem affine_cell (binary : ∀ x : V, x+x = 0) (P : V →+ W)
    (q : I → V → Bit) (quad : ∀ i, quadratic (q i))
    (kills : ∀ i u v, P u = 0 → P v = 0 → pol (q i) u v = 0) (c : W) :
    AffineCell (cell P q c) := by
  rintro x y z ⟨px,hx⟩ ⟨py,hy⟩ ⟨pz,hz⟩
  have cc : c+c = 0 := by rw [← px, ← map_add, binary, map_zero]
  have a : P (x+y) = 0 := by rw [map_add,px,py,cc]
  have b : P (x+z) = 0 := by rw [map_add,px,pz,cc]
  refine ⟨by rw [map_add,a,zero_add,pz], ?_⟩
  intro i
  have alt := polarization binary (q i) (quad i)
  have e := kills i (x+y) (x+z) a b
  rw [alt.symm,alt.add,alt.symm x (x+y),alt.symm z (x+y)] at e
  have same : pol (q i) (x+y) z = pol (q i) (x+y) x :=
    (add_right_cancel (e.trans (twice _).symm)).symm
  have back : x+y+x = y := by rw [add_right_comm,binary,zero_add]
  rw [pol,pol,back,hx,hy,hz] at same
  exact add_right_cancel (add_right_cancel (add_right_cancel same))

theorem disjoint (P : V →+ W) (q : I → V → Bit) (c d : W)
    (ne : c ≠ d) (x : V) (hc : cell P q c x) (hd : cell P q d x) : False :=
  ne (hc.1.symm.trans hd.1)

variable [Fintype V] [Fintype I]

theorem cell_sum [Fintype W] [DecidableEq W]
    (P : V →+ W) (q : I → V → Bit) (F : V → ℤ) :
    (∑ x, if ∀ i, q i x = 0 then F x else 0) =
      ∑ c, ∑ x, if P x = c ∧ ∀ i, q i x = 0 then F x else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : ∀ i, q i x = 0 <;> simp [h]

/-- Four cells suffice. Taking F to be a quadratic sign gives the
Gauss-sum decomposition. The selector need not have full rank. -/
theorem four (binary : ∀ x : V, x+x = 0)
    (q : I → V → Bit) (quad : ∀ i, quadratic (q i))
    (low : ∀ i, Low (pol (q i)))
    (pairs : ∀ i j, Low (fun x y => pol (q i) x y + pol (q j) x y)) :
    ∃ P : V →+ Bit × Bit, Fintype.card (Bit × Bit) = 4 ∧
      (∀ c, AffineCell (cell P q c)) ∧
      ∀ F : V → ℤ, (∑ x, if ∀ i, q i x = 0 then F x else 0) =
        ∑ c, ∑ x, if P x = c ∧ ∀ i, q i x = 0 then F x else 0 := by
  obtain ⟨P,h⟩ := selector (fun i => pol (q i))
    (fun i => polarization binary _ (quad i)) low pairs
  refine ⟨P, ?_, affine_cell binary P q quad h, cell_sum P q⟩
  rw [Fintype.card_prod, show Fintype.card Bit = 2 from ZMod.card 2]

/-- A common-factor certificate needs just one selector bit. -/
theorem two (binary : ∀ x : V, x+x = 0)
    (q : I → V → Bit) (quad : ∀ i, quadratic (q i))
    (a : V →+ Bit) (factor : ∀ i, ∃ b, ∀ x y, pol (q i) x y = wedge a b x y) :
    (∀ c, AffineCell (cell a q c)) ∧
    ∀ F : V → ℤ, (∑ x, if ∀ i, q i x = 0 then F x else 0) =
      ∑ c, ∑ x, if a x = c ∧ ∀ i, q i x = 0 then F x else 0 := by
  refine ⟨affine_cell binary a q quad ?_,cell_sum a q⟩
  intro i x y hx hy
  obtain ⟨b,h⟩ := factor i
  simp [h,wedge,hx,hy]

#print axioms common_factor
#print axioms four
#print axioms two
end PvBQP.QuadSlice
