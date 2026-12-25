import Mathlib

/-! M2. Follow a particular branch of the backward Pauli expansion.
An event contains a binary decision, its axis label, its commutation
functional and the actual signed operator. -/
namespace PvBQP.Pauli
open Finset
abbrev Bit := ZMod 2
variable {V R : Type} [AddCommGroup V] [Monoid R]

structure Event (V R : Type) [AddCommGroup V] where
  axis : V
  ask : V →+ Bit
  op : R
  take : Bit

def wt (x : Bit) : ℕ := if x = 1 then 1 else 0

def shift (e : Event V R) : V := if e.take = 1 then e.axis else 0

def label (l : List (Event V R)) (a : V) : V :=
  (l.map shift).sum + a

omit [Monoid R] in
theorem affine (e : Event V R) (l : List (Event V R)) (a : V) :
    e.ask (label l a) = e.ask a + (l.map fun j => j.take * e.ask j.axis).sum := by
  have point (j : Event V R) : e.ask (shift j) = j.take * e.ask j.axis := by
    rcases (show j.take = 0 ∨ j.take = 1 from
      (by decide : ∀ x : Bit, x = 0 ∨ x = 1) j.take) with h|h <;> simp [shift,h]
  rw [label, map_add, add_comm]
  simp [map_list_sum,Function.comp_def,point]

def legal (a : V) : List (Event V R) → Prop
  | [] => True
  | e :: l => e.take * (1 + e.ask (label l a)) = 0 ∧ legal a l

def anti (a : V) : List (Event V R) → ℕ
  | [] => 0
  | e :: l => wt (e.ask (label l a)) + anti a l

def selected (l : List (Event V R)) : ℕ := (l.map fun e => wt e.take).sum

def ordered (g : R) : List (Event V R) → R
  | [] => g
  | e :: l => e.op ^ wt e.take * ordered g l

/-- An absent branch is represented by none, including when the input
expectation of a present branch would itself be zero. -/
noncomputable def walk (a : V) (g : R) (u : ℂ) :
    List (Event V R) → Option (V × ℂ × R)
  | [] => some (a,1,g)
  | e :: l => do
    let (x,c,r) ← walk a g u l
    if e.ask x = 0 then
      if e.take = 0 then some (x,c,r) else none
    else if e.take = 0 then some (x,u*c,r)
    else some (e.axis+x,u*Complex.I*c,e.op*r)

open scoped Classical in
theorem branch (a : V) (g : R) (u : ℂ) (l : List (Event V R)) :
    walk a g u l = if legal a l then
      some (label l a, u ^ anti a l * Complex.I ^ selected l, ordered g l) else none := by
  classical
  induction l with
  | nil => simp [walk,legal,label,anti,selected,ordered]
  | cons e l ih =>
    have ls : label (e :: l) a = shift e + label l a := by simp [label,add_assoc]
    have ss : selected (e :: l) = wt e.take + selected l := by simp [selected]
    have recStep := ih
    have bits : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    by_cases ok : legal a l
    · rw [if_pos ok] at recStep
      rcases bits e.take with h|h <;> rcases bits (e.ask (label l a)) with c|c <;>
        simp [walk,recStep,ls,ss,legal,anti,ordered,shift,wt,h,c,ok,
          show (1:Bit)+1 = 0 by decide, pow_add] <;> ring
    · rw [if_neg ok] at recStep
      simp [walk,recStep,legal,ok]

/-- Partition the endpoint sum by attainable patterns. Each inner sum
retains the original admissibility test. -/
theorem fibers {W C : Type} [DecidableEq C] (E : Finset W) (pattern : W → C)
    (valid : W → Prop) [DecidablePred valid] (weight : C → ℂ) (phase : W → ℂ) :
    (∑ b ∈ E, if valid b then weight (pattern b) * phase b else 0) =
      ∑ c ∈ E.image pattern, weight c *
        ∑ b ∈ E.filter (fun b => pattern b = c ∧ valid b), phase b := by
  simp only [sum_filter, mul_sum]
  rw [sum_comm (s := E.image pattern)]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_eq_single_of_mem (pattern b) (mem_image_of_mem _ hb)]
  · by_cases h : valid b <;> simp [h]
  · intro c _ h
    simp [Ne.symm h]

#print axioms branch
#print axioms fibers
end PvBQP.Pauli
