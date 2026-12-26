import PvBQP.AffFactor

/-! M1. A simultaneous witness for an arbitrary indexed family of hidden
directions. Taking the span gives the subspace version in the paper. -/
namespace PvBQP.AffWitness

open PvBQP.AffRank

variable {V : Type} [AddCommGroup V]

def Separates (f : V → Bit) (K : V → Prop) : Prop :=
  ∀ {I : Type} (j : I → V), (∀ i, K (j i)) → (∃ i, j i ≠ 0) →
    ∃ (e : V) (a : V →+ Bit), (∃ i, a (j i) = 1) ∧
      ∀ x i, delta e (delta (j i) f) x = a (j i)

theorem initial (f : V → Bit) (K : V → Prop) (trivial : ∀ v, K v → v = 0) :
    Separates f K := by
  intro I j hid nz
  obtain ⟨i,hi⟩ := nz
  exact (hi (trivial _ (hid i))).elim

theorem as_witness (f : V → Bit) (K : V → Prop) (sep : Separates f K)
    (h : V → V) (hid : ∀ x, K (h x)) : PvBQP.AffFactor.Witness f h := by
  intro j inc nz
  refine sep j ?_ nz
  intro x
  obtain ⟨y,hy⟩ := inc x
  rw [← hy]
  exact hid _

theorem diagonal (f g : V → Bit) (K : V → Prop) (sep : Separates f K)
    (inv : ∀ v, K v → ∀ x, g (x+v) = g x) :
    Separates (fun x => f x + g x) K := by
  intro I j hid nz
  obtain ⟨e,a,hit,mix⟩ := sep j hid nz
  refine ⟨e,a,hit,?_⟩
  intro x i
  have hd : delta (j i) (fun z => f z + g z) = delta (j i) f := by
    funext z
    simp only [delta, inv _ (hid i)]
    rw [add_add_add_comm, twice, add_zero]
  rw [hd, mix]

def gate (f : V → Bit) (p : V →+ Bit) (c : Bit) (x : Bit × V) :=
  f x.2 + x.1 * (p x.2 + c)

private theorem gate_delta (f : V → Bit) (p : V →+ Bit) (c : Bit)
    (l x : Bit × V) (h0 : l.1 = 0) :
    delta l (gate f p c) x = delta l.2 f x.2 + x.1 * p l.2 := by
  simp only [delta, gate, Prod.fst_add, Prod.snd_add, h0, add_zero, map_add]
  rw [add_add_add_comm]
  congr 1
  rw [← mul_add, add_add_add_comm, twice, add_zero, add_comm (p x.2),
    add_assoc, twice, add_zero]

/-- A Hadamard adds the fresh coordinate first. For new hidden directions
whose old wire value varies, this very coordinate is the witness. -/
theorem hadamard (f : V → Bit) (p : V →+ Bit) (c : Bit) (K : V → Prop)
    (J : Bit × V → Prop) (sep : Separates f K)
    (ker : ∀ v, J v → v.1 = 0 ∧ (p v.2 = 0 → K v.2)) :
    Separates (gate f p c) J := by
  intro I j hid nz
  have fst (i : I) := (ker _ (hid i)).1
  by_cases some : ∃ i, p (j i).2 = 1
  · let a : Bit × V →+ Bit :=
      { toFun := fun x => p x.2
        map_zero' := map_zero p
        map_add' := fun x y => map_add p x.2 y.2 }
    refine ⟨(1,0),a,some,?_⟩
    intro x i
    rw [delta, gate_delta _ _ _ _ _ (fst i), gate_delta _ _ _ _ _ (fst i)]
    change delta (j i).2 f (x.2+0) + (x.1+1)*p (j i).2 +
      (delta (j i).2 f x.2 + x.1*p (j i).2) = p (j i).2
    rw [add_zero, add_add_add_comm, twice, zero_add, ← add_mul,
      add_comm x.1 1, add_assoc, twice, add_zero, one_mul]
  · have old (i : I) : p (j i).2 = 0 :=
      (dichotomy _).resolve_right (fun h => some ⟨i,h⟩)
    have nonzero : ∃ i, (j i).2 ≠ 0 := by
      obtain ⟨i,hi⟩ := nz
      exact ⟨i,fun h => hi (Prod.ext (fst i) h)⟩
    obtain ⟨e,b,hit,mix⟩ :=
      sep (fun i => (j i).2) (fun i => (ker _ (hid i)).2 (old i)) nonzero
    let a : Bit × V →+ Bit :=
      { toFun := fun x => b x.2
        map_zero' := map_zero b
        map_add' := fun x y => map_add b x.2 y.2 }
    refine ⟨(0,e),a,hit,?_⟩
    intro x i
    rw [delta, gate_delta _ _ _ _ _ (fst i), gate_delta _ _ _ _ _ (fst i)]
    simp only [old, mul_zero, add_zero]
    exact mix x.2 i

abbrev Chart (W : Type) := Bit × Bit × W

def pairPhase (g : Bit × V → Bit) (x : Chart V) :=
  x.1 * x.2.1 + g x.2

private theorem lift_mix (g : Bit × V → Bit) (e x : Chart V) (d : Bit) (v : V) :
    delta e (delta (d,0,v) (pairPhase g)) x =
      delta e (delta (0,0,v) (pairPhase g)) x + d * e.2.1 := by
  have shift (y : Chart V) : delta (d,0,v) (pairPhase g) y =
      delta (0,0,v) (pairPhase g) y + d * y.2.1 := by
    simp only [delta, pairPhase, Prod.fst_add, Prod.snd_add, add_zero, add_mul]
    abel
  rw [delta, shift, shift, add_add_add_comm, ← mul_add, Prod.snd_add, Prod.fst_add,
    add_comm x.2.1 e.2.1, add_assoc e.2.1, twice, add_zero] <;> rfl

private theorem mkplus {A B : Type} [Add A] [Add B] (x z : A) (y w : B) :
    (x,y) + (z,w) = (x+z,y+w) := rfl

private theorem on_slice (g : Bit × V → Bit) (e : Chart V) (he : e.2.1 = 0)
    (d : Bit) (v x : V) :
    delta e (delta (d,0,v) (pairPhase g)) (0,0,x) =
      delta e.2.2 (delta v (fun y => g (0,y))) x := by
  rcases e with ⟨a,b,w⟩
  change b = 0 at he
  subst b
  simp [delta, pairPhase, mkplus]

private theorem translated (F : Chart V → Bit) (e y : Chart V)
    (hz : ∀ x, delta e F x = 0) (x : Chart V) :
    delta (y+e) F x = delta y F x := by
  have h : F (x+y+e) = F (x+y) :=
    add_right_cancel ((hz (x+y)).trans (twice _).symm)
  rw [delta, ← add_assoc, h] <;> rfl

/-- Adapted rank-one coordinates have phase ab+g(b,z). In the second
case lift z to (a(z),0,z), then correct a second witness to be tangent. -/
theorem descend (g : Bit × V → Bit) (K : Chart V → Prop) (J : V → Prop)
    (sep : Separates (pairPhase g) K) (ker : ∀ z, J z → ∀ d, K (d,0,z)) :
    Separates (fun z => g (0,z)) J := by
  intro I j hid nz
  have nonzero (c : V → Bit) : ∃ i, (c (j i), (0 : Bit), j i) ≠ (0 : Chart V) := by
    obtain ⟨i,hi⟩ := nz
    exact ⟨i,fun h => hi (congrArg (fun x : Chart V => x.2.2) h)⟩
  obtain ⟨e,a,hit,mix⟩ := sep (fun i => (0,0,j i)) (fun i => ker _ (hid i) 0)
    (nonzero (fun _ => 0))
  let c : V →+ Bit :=
    { toFun := fun z => a (0,0,z)
      map_zero' := map_zero a
      map_add' := fun x y => by
        simpa only [mkplus, add_zero] using map_add a (0,0,x) (0,0,y) }
  rcases dichotomy e.2.1 with he | he
  · refine ⟨e.2.2,c,hit,?_⟩
    intro x i
    rw [← on_slice g e he 0]
    exact mix (0,0,x) i
  · let t : V →+ Chart V :=
      { toFun := fun v => (c v,0,v)
        map_zero' := by rw [map_zero] <;> rfl
        map_add' := fun x y => by simp [mkplus] }
    have zero (i : I) (x : Chart V) :
        delta e (delta (c (j i),0,j i) (pairPhase g)) x = 0 := by
      rw [lift_mix, mix x i, he, mul_one]
      exact twice _
    obtain ⟨b,d,found,good⟩ := sep (fun i => t (j i))
      (fun i => ker _ (hid i) _) (nonzero c)
    rcases dichotomy b.2.1 with hb | hb
    · refine ⟨b.2.2,d.comp t,found,?_⟩
      intro x i
      rw [← on_slice g b hb (c (j i))]
      exact good (0,0,x) i
    · have tangent : (b+e).2.1 = 0 := by
        rw [Prod.snd_add, Prod.fst_add, hb, he, twice]
      refine ⟨(b+e).2.2,d.comp t,found,?_⟩
      intro x i
      rw [← on_slice g (b+e) tangent (c (j i)), translated _ e b (zero i)]
      exact good (0,0,x) i

#print axioms hadamard
#print axioms descend
end PvBQP.AffWitness
