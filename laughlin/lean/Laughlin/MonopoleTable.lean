import Laughlin.MonopoleNodes

/-! # Finite grids and the tracer polynomial -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset MeasureTheory Filter Tracer
open Transport.Orbital
open scoped ComplexConjugate Topology
variable {n m k q : ℕ}
variable {f g : Config m → ℂ}

theorem reconstruct (h : degree n f) (p : Config m) :
    (∑ j : Nodes n m, table j p * f (node j)) = f p := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique,Subsingleton.elim (node _) p]
    simp [table]
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) ↦ Fin (n+1))
    rw [← e.sum_comp,Fintype.sum_prod_type]
    have h0 := first f h (Fin.tail p) (p 0)
    rw [Fin.cons_self_tail] at h0
    refine Eq.trans ?_ h0
    refine sum_congr rfl fun j _ ↦ ?_
    change ∑ u : Nodes n m, table (Fin.cons j u) p *
      f (node (Fin.cons j u)) = _
    simp_rw [table_cons,node_cons,mul_assoc]
    rw [← mul_sum]
    exact congrArg (_ * ·) (ih (h.fixed (Interpolation.node n j)) _)

theorem degree.add (hf : degree n f) (hg : degree n g) : degree n (f + g) := by
  intro p i
  obtain ⟨P,hP,he⟩ := hf p i
  obtain ⟨Q,hQ,hr⟩ := hg p i
  exact ⟨P+Q,Polynomial.natDegree_add_le_of_degree_le hP hQ,fun t ↦ by
    rw [Pi.add_apply,he,hr,Polynomial.eval_add]⟩

theorem degree.mul (hf : degree n f) (c : ℂ) : degree n (fun p ↦ f p * c) := by
  intro p i
  obtain ⟨P,hP,he⟩ := hf p i
  refine ⟨Polynomial.C c * P,(Polynomial.natDegree_C_mul_le ..).trans hP,?_⟩
  exact fun t ↦ by simp only [he,Polynomial.eval_mul,Polynomial.eval_C,mul_comm]

theorem degree.sum {ι : Type} (s : Finset ι) (F : ι → Config m → ℂ)
    (h : ∀ i, degree n (F i)) : degree n (fun p ↦ ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ _ ↦ ⟨0,by simp,fun _ ↦ by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end Laughlin.Occupied.Mobile
