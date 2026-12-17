import Laughlin.ControlLimit

/-! # Expansion of the unnormalized polynomial at an arbitrary configuration -/
noncomputable section
namespace Laughlin.Coordinates
open Rim Chart Finset MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
variable {n q m k : ℕ}

def Box (b : Index n) (V : Config n → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (e : ι → Index n),
    (∀ i, e i ≤ b) ∧ ∀ z, V z = ∑ i, a i * power (e i) z

namespace Box
variable {b c : Index n} {f g : Config n → ℂ}

theorem homogeneous (h : Form b k f) : Box b f := by
  obtain ⟨ι,u,a,e,H,_,he⟩ := h
  exact ⟨ι,u,a,e,H,he⟩

theorem mul (h : Box b f) (h' : Box c g) :
    Box (b+c) (fun z ↦ f z * g z) := by
  obtain ⟨ι,u,a,e,H,he⟩ := h
  obtain ⟨κ,v,p,l,K,hl⟩ := h'
  refine ⟨ι × κ,inferInstance,fun x ↦ a x.1 * p x.2,fun x ↦ e x.1 + l x.2,
    fun x ↦ add_le_add (H _) (K _),?_⟩
  intro z
  dsimp only
  rw [Fintype.sum_prod_type,he,hl,sum_mul]
  simp_rw [mul_sum,power,Pi.add_apply,pow_add,prod_mul_distrib]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem product {ι : Type} (s : Finset ι) (b : ι → Index n)
    (f : ι → Config n → ℂ) (h : ∀ i, Box (b i) (f i)) :
    Box (∑ i ∈ s, b i) (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty,prod_empty] using homogeneous (Form.const (n := n) 1)
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i).mul ih

theorem linear (i : Fin n) (a : ℂ) : Box (row i 1) (fun z ↦ z i - a) := by
  refine ⟨Fin 2,inferInstance,![1,-a],![row i 1,0],?_,?_⟩
  · intro j
    fin_cases j
    · exact le_rfl
    exact fun _ ↦ Nat.zero_le _
  intro z; simp [Fin.sum_univ_two,power,sub_eq_add_neg,row]

theorem pins (a : Config m) (i : Fin n) :
    Box (row i m) (fun z ↦ (holes a).eval (z i)) := by
  have he := product univ (fun _ : Fin m ↦ row i 1)
    (fun j z ↦ z i-a j) (fun j ↦ linear i (a j))
  have hi : (∑ _ : Fin m, row i 1) = row i m := by
    funext j
    by_cases h : j = i <;> simp [Finset.sum_apply,row,h]
  rw [hi] at he
  simpa [holes,Polynomial.eval_prod] using he

theorem all (n) (a : Config m) : Box (fun _ ↦ flux n m) (wave (n := n) a) := by
  have he := (homogeneous (expansion 0 n)).mul
    (product univ (fun i : Fin n ↦ row i m) (fun i z ↦ (holes a).eval (z i)) (pins a))
  have hb : (fun _ : Fin n ↦ flux n 0) + ∑ i : Fin n, row i m = (fun _ ↦ flux n m) := by
    funext j; simp [row,Finset.sum_apply,flux]
  rw [hb] at he
  simpa [wave,polar_eq] using he

end Box
end Laughlin.Coordinates
