import Mathlib

/-! M2. Transport each incoming rotation through the accumulated
Clifford. The normalized word stores axes in reverse chronological order. -/
namespace PvBQP.Rotation
variable {G P : Type} [Group G]
variable (R : P → G) (pull : G → P → P)

def eval : List (G ⊕ P) → G → G
  | [], u => u
  | Sum.inl k :: l, u => eval l (k*u)
  | Sum.inr p :: l, u => eval l (R p*u)

def collect : List (G ⊕ P) → G → List P → G × List P
  | [], d, ps => (d,ps)
  | Sum.inl k :: l, d, ps => collect l (k*d) ps
  | Sum.inr p :: l, d, ps => collect l d (pull d p :: ps)

def count : List (G ⊕ P) → ℕ
  | [] => 0
  | Sum.inl _ :: l => count l
  | Sum.inr _ :: l => count l + 1

theorem normal (move : ∀ d p, R (pull d p) = d⁻¹ * R p * d)
    (l : List (G ⊕ P)) (d : G) (ps : List P) :
    let out := collect pull l d ps
    eval R l (d * (ps.map R).prod) = out.1 * (out.2.map R).prod ∧
      out.2.length = ps.length + count l := by
  induction l generalizing d ps with
  | nil => simp [eval,collect,count]
  | cons g l ih =>
    cases g with
    | inl k => simpa only [eval,collect,count,mul_assoc] using ih (k*d) ps
    | inr p =>
      have e := ih d (pull d p :: ps)
      have eq : d * ((pull d p :: ps).map R).prod = R p * (d * (ps.map R).prod) := by
        rw [List.map_cons,List.prod_cons,move]
        group
      rw [eq] at e
      simpa only [eval,collect,count,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using e

#print axioms normal
end PvBQP.Rotation
