import Laughlin.TracerJoint

/-! # Tensor interpolation for the free monopole ground space -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset MeasureTheory Filter Tracer
open Transport.Orbital
open scoped ComplexConjugate Topology
variable {n m k q : ℕ}

abbrev Nodes (n m : ℕ) := Fin m → Fin (n+1)

def node (j : Nodes n m) : Config m := Interpolation.node n ∘ j

def table (j : Nodes n m) (p : Config m) :=
  ∏ i, (Interpolation.basis n (j i)).eval (p i)

theorem table_degree (j : Nodes n m) : degree n (table j) := by
  intro p i
  let c := ∏ l ∈ univ.erase i, (Interpolation.basis n (j l)).eval (p l)
  refine ⟨Polynomial.C c * Interpolation.basis n (j i),
    (Polynomial.natDegree_C_mul_le ..).trans (Interpolation.degree _).le,fun t ↦ ?_⟩
  rw [table,← mul_prod_erase _ _ (mem_univ i),Function.update_self,
    Polynomial.eval_mul,Polynomial.eval_C,mul_comm]
  exact congrArg (· * _) (prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (mem_erase.mp hl).1])

theorem first (f : Config (m+1) → ℂ) (hf : degree n f) (x : Config m) (z : ℂ) :
    (∑ j, (Interpolation.basis n j).eval z * f (Fin.cons (Interpolation.node n j) x)) =
      f (Fin.cons z x) := by
  obtain ⟨P,hP,he⟩ := hf (Fin.cons z x) 0
  simp_rw [Fin.update_cons_zero] at he
  rw [he z]
  conv_rhs => rw [Interpolation.interpolate hP,Polynomial.eval_finset_sum]
  exact sum_congr rfl fun j _ ↦ by rw [Polynomial.eval_mul,Polynomial.eval_C,he,mul_comm]

theorem node_cons (j : Fin (n+1)) (u : Nodes n m) :
    node (Fin.cons j u) = Fin.cons (Interpolation.node n j) (node u) := by
  funext i
  cases i using Fin.cases <;> simp [node]

theorem table_cons (j : Fin (n+1)) (u : Nodes n m) (p : Config (m+1)) :
    table (Fin.cons j u) p = (Interpolation.basis n j).eval (p 0) * table u (Fin.tail p) := by
  rw [table,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

end Laughlin.Occupied.Mobile
