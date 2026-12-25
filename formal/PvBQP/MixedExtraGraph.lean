import Mathlib

/-! M6. A balanced cut of the vertex register and an induced matching
in the crossing graph. The two vertex types label the opposite sides. -/
namespace PvBQP.CutGraph
open Finset

def marks (xs : List Bool) : ℕ := (xs.filter id).length

/-- Every requested number of vertex bits occurs in a prefix, regardless
of where the nonvertex bits are interleaved. -/
theorem train_prefix (xs : List Bool) (k : ℕ) (h : k ≤ marks xs) :
    ∃ ys zs : List Bool, xs = ys ++ zs ∧ marks ys = k := by
  induction xs generalizing k with
  | nil =>
    simp [marks] at h
    exact ⟨[], [], rfl, h.symm⟩
  | cons b xs ih =>
    cases b with
    | false =>
      obtain ⟨ys,zs,eq,m⟩ := ih k (by simpa [marks] using h)
      exact ⟨false :: ys,zs,by simp [eq],by simpa [marks] using m⟩
    | true =>
      cases k with
      | zero => exact ⟨[],_,rfl,rfl⟩
      | succ k =>
        obtain ⟨ys,zs,eq,m⟩ := ih k (by simpa [marks] using h)
        exact ⟨true :: ys,zs,by simp [eq],by simpa [marks] using m⟩

inductive Binary where
  | leaf (mark : Bool)
  | fork (l r : Binary)

def size : Binary → ℕ
  | .leaf b => if b then 1 else 0
  | .fork l r => size l + size r

def cut : Binary → ℕ → Prop
  | .leaf _, _ => False
  | .fork l r, k => size l = k ∨ size r = k ∨ cut l k ∨ cut r k

theorem heavy (T : Binary) (m : ℕ) (h : 2 ≤ m) (large : 2*m < 3*size T) :
    ∃ k, cut T k ∧ m ≤ 3*k ∧ 3*k ≤ 2*m := by
  induction T with
  | leaf b =>
    cases b <;> simp [size] at large
    omega
  | fork l r il ir =>
    rw [size] at large
    by_cases a : 2*m < 3*size l
    · obtain ⟨k,ck,left,right⟩ := il a
      exact ⟨k,Or.inr (Or.inr (Or.inl ck)),left,right⟩
    by_cases b : 2*m < 3*size r
    · obtain ⟨k,ck,left,right⟩ := ir b
      exact ⟨k,Or.inr (Or.inr (Or.inr ck)),left,right⟩
    by_cases c : m ≤ 3*size l
    · exact ⟨size l,Or.inl rfl,c,by omega⟩
    · exact ⟨size r,Or.inr (Or.inl rfl),by omega,by omega⟩

theorem balanced (T : Binary) (h : 2 ≤ size T) :
    ∃ k, cut T k ∧ size T ≤ 3*k ∧ 3*k ≤ 2*size T :=
  heavy T _ h (by omega)

variable {X : Type*} [DecidableEq X]

theorem union_size (S : Finset X) (N : X → Finset X) (Δ : ℕ)
    (cap : ∀ x ∈ S, (N x).card ≤ Δ) : (S.biUnion N).card ≤ S.card * Δ := by
  calc
    _ ≤ ∑ x ∈ S, (N x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, Δ := sum_le_sum cap
    _ = _ := by simp

/-- A maximal family of pairwise nonconflicting edges covers every
edge by its conflict neighborhoods. -/
theorem maximal (E : Finset X) (N : X → Finset X)
    (refl : ∀ e ∈ E, e ∈ N e)
    (symm : ∀ e ∈ E, ∀ f ∈ E, e ∈ N f → f ∈ N e) :
    ∃ M ⊆ E, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → e ∉ N f) ∧ E ⊆ M.biUnion N := by
  classical
  let clean := fun M : Finset X => ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e ∉ N f
  let good := E.powerset.filter clean
  have empty : (∅ : Finset X) ∈ good := by simp [good,clean]
  obtain ⟨M,hM,best⟩ := exists_max_image good Finset.card ⟨∅,empty⟩
  obtain ⟨sub,ok⟩ := mem_filter.mp hM
  have sub' := mem_powerset.mp sub
  refine ⟨M,sub',ok,?_⟩
  intro e he
  by_contra bad
  have avoid : ∀ f ∈ M, e ∉ N f := fun f hf h => bad (mem_biUnion.mpr ⟨f,hf,h⟩)
  have ne : e ∉ M := fun h => avoid e h (refl e he)
  have add : insert e M ∈ good := by
    have within : insert e M ⊆ E := by
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact he
      · exact sub' h
    refine mem_filter.mpr ⟨mem_powerset.mpr within,?_⟩
    intro a ha b hb diff
    rcases mem_insert.mp ha with hae | am
    · subst a
      rcases mem_insert.mp hb with hbe | bm
      · exact (diff hbe.symm).elim
      · exact avoid b bm
    · rcases mem_insert.mp hb with hbe | bm
      · subst b
        exact fun h => avoid a am (symm a (sub' am) e he h)
      · exact ok a am b bm diff
  have better := best _ add
  rw [card_insert_of_notMem ne] at better
  omega

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

def left (E : Finset (U × V)) (u : U) := E.filter fun e => e.1 = u
def right (E : Finset (U × V)) (v : V) := E.filter fun e => e.2 = v

def conflicts (E : Finset (U × V)) (e : U × V) :=
  ((left E e.1).biUnion fun g => right E g.2) ∪
  ((right E e.2).biUnion fun g => left E g.1)

theorem conflict_iff (E : Finset (U × V)) (e f : U × V) (hf : f ∈ E) :
    f ∈ conflicts E e ↔ (e.1,f.2) ∈ E ∨ (f.1,e.2) ∈ E := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨⟨u,v⟩,a,b⟩ := mem_biUnion.mp h
      have c : u = e.1 := (mem_filter.mp a).2
      have d : f.2 = v := (mem_filter.mp b).2
      left
      rw [← c,d]
      exact (mem_filter.mp a).1
    · obtain ⟨⟨u,v⟩,a,b⟩ := mem_biUnion.mp h
      have c : v = e.2 := (mem_filter.mp a).2
      have d : f.1 = u := (mem_filter.mp b).2
      right
      rw [← c,d]
      exact (mem_filter.mp a).1
  · rintro (h | h)
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr
        ⟨(e.1,f.2),mem_filter.mpr ⟨h,rfl⟩,mem_filter.mpr ⟨hf,rfl⟩⟩))
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨(f.1,e.2),mem_filter.mpr ⟨h,rfl⟩,mem_filter.mpr ⟨hf,rfl⟩⟩))

/-- The selected edges have no additional crossing edges among their
endpoints. This condition also precludes sharing a vertex. -/
theorem induced_matching (E : Finset (U × V)) (Δ : ℕ)
    (dl : ∀ u, (left E u).card ≤ Δ) (dr : ∀ v, (right E v).card ≤ Δ) :
    ∃ M ⊆ E, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → (e.1,f.2) ∉ E) ∧
      E.card ≤ M.card * (2 * Δ^2) := by
  have refl (e) (he : e ∈ E) : e ∈ conflicts E e :=
    (conflict_iff E e e he).mpr (Or.inl he)
  have symm (e) (he : e ∈ E) (f) (hf : f ∈ E) (h : e ∈ conflicts E f) :
      f ∈ conflicts E e := (conflict_iff E e f hf).mpr ((conflict_iff E f e he).mp h).symm
  obtain ⟨M,sub,ok,cover⟩ := maximal E (conflicts E) refl symm
  refine ⟨M,sub,?_,(card_le_card cover).trans (union_size _ _ _ ?_)⟩
  · intro e he f hf ne h
    exact ok f hf e he ne.symm ((conflict_iff E e f (sub hf)).mpr (Or.inl h))
  · intro e _
    unfold conflicts
    apply (card_union_le _ _).trans
    have a := (union_size (left E e.1) (fun g => right E g.2) Δ (fun _ _ => dr _)).trans
      (Nat.mul_le_mul_right Δ (dl _))
    have b := (union_size (right E e.2) (fun g => left E g.1) Δ (fun _ _ => dl _)).trans
      (Nat.mul_le_mul_right Δ (dr _))
    exact (add_le_add a b).trans_eq (by ring)

end PvBQP.CutGraph
