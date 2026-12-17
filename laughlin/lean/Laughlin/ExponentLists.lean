import Laughlin.MinimalSector

/-!
# The finite list of monomials in a polar droplet

We retain separate bounds in every variable as well as the exact
total degree. Intermediate expressions may contain repeated exponents.
-/
noncomputable section
namespace Laughlin.Rim
open Chart Finset
variable {n m q : ℕ}

abbrev Index (n : ℕ) := Fin n → ℕ
def power (e : Index n) (z : Config n) := ∏ i, (z i)^(e i)
def total (e : Index n) := ∑ i, e i

def Form (b : Index n) (d : ℕ) (V : Config n → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (e : ι → Index n),
    (∀ i, e i ≤ b) ∧ (∀ i, total (e i) = d) ∧
    ∀ z, V z = ∑ i, a i * power (e i) z

namespace Form
variable {f g : Config n → ℂ} {b c : Index n} {d k : ℕ}
theorem pure (e : Index n) (a : ℂ) : Form e (total e) (fun z ↦ a * power e z) := by
  refine ⟨Unit,inferInstance,fun _ ↦ a,fun _ ↦ e,fun _ ↦ le_rfl,fun _ ↦ rfl,?_⟩
  intro z; simp

theorem const (a : ℂ) : Form (0 : Index n) 0 (fun _ ↦ a) := by
  simpa [total,power] using pure (0 : Index n) a

theorem weaken (h : Form b d f) (hb : b ≤ c) : Form c d f := by
  obtain ⟨ι,u,a,e,H,H',he⟩ := h
  exact ⟨ι,u,a,e,fun i ↦ (H i).trans hb,H',he⟩

theorem add (h : Form b d f) (h' : Form b d g) : Form b d (fun z ↦ f z + g z) := by
  obtain ⟨ι,u,a,e,H,H',he⟩ := h
  obtain ⟨κ,v,p,l,K,K',hl⟩ := h'
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim a p,Sum.elim e l,?_,?_,?_⟩
  · rintro (i|j); exact H _; exact K _
  · rintro (i|j); exact H' _; exact K' _
  intro z; dsimp only; rw [Fintype.sum_sum_type,he,hl]; rfl

theorem mul (h : Form b d f) (h' : Form c k g) :
    Form (b+c) (d+k) (fun z ↦ f z * g z) := by
  obtain ⟨ι,u,a,e,H,H',he⟩ := h
  obtain ⟨κ,v,p,l,K,K',hl⟩ := h'
  refine ⟨ι × κ,inferInstance,fun x ↦ a x.1 * p x.2,fun x ↦ e x.1 + l x.2,
    fun x ↦ add_le_add (H _) (K _),?_,?_⟩
  · intro x
    simp only [total,Pi.add_apply,sum_add_distrib]
    exact congrArg₂ (·+·) (H' _) (K' _)
  intro z
  dsimp only
  rw [Fintype.sum_prod_type,he,hl,sum_mul]
  simp_rw [mul_sum,power,Pi.add_apply,pow_add,prod_mul_distrib]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem cube (h : Form b d f) : Form (b+b+b) (d+d+d) (fun z ↦ (f z)^3) := by
  simpa only [pow_succ,pow_zero,one_mul] using (h.mul h).mul h

theorem product {ι : Type} (s : Finset ι) (b : ι → Index n) (d : ι → ℕ)
    (f : ι → Config n → ℂ) (h : ∀ i, Form (b i) (d i) (f i)) :
    Form (∑ i ∈ s, b i) (∑ i ∈ s, d i) (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty,prod_empty] using (const (n := n) 1)
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i).mul ih

end Form
end Laughlin.Rim
