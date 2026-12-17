import Laughlin.SplitWave

/-! # Sharp support in the angular momentum basis -/
noncomputable section
namespace Laughlin.Split
open Finset Real Chart
variable {n k i j q N : ℕ} {s t R u : ℝ}
open Rim

theorem form_sum {ι : Type} {f : ι → Config n → ℂ} {d : ℕ} {b : Index n}
    (s : Finset ι) (h : ∀ i ∈ s, Form b d (f i)) : Form b d (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,?_,?_,?_⟩ <;> simp
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

def kept (I : Finset (Fin n)) : Index n := fun i ↦ if i ∈ I then 0 else 2

theorem kept_sum (I : Finset (Fin n)) : total (kept I) = 2*(n-I.card) := by
  have he i : kept I i = if i ∉ I then 2 else 0 := by simp [kept]
  have hf : univ.filter (fun i ↦ i ∉ I) = univ \ I := by ext; simp
  simp_rw [total,he]
  rw [← sum_filter,hf,sum_const,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]

theorem kept_power (I : Finset (Fin n)) (z : Config n) :
    power (kept I) z = ∏ i ∈ univ \ I, (z i)^2 := by
  have he i : (z i)^kept I i = if i ∉ I then (z i)^2 else 1 := by
    by_cases hi : i ∈ I <;> simp [kept,hi]
  have hf : univ.filter (fun i ↦ i ∉ I) = univ \ I := by ext; simp
  simp_rw [power,he]
  rw [← prod_filter,hf]

theorem form_part (n k : ℕ) : Form (fun _ ↦ flux n 2) (level 2 n - 2*k) (part (n := n) k) := by
  unfold part
  apply form_sum
  intro I hI
  have hd := (mem_powersetCard.mp hI).2
  have hi := card_le_univ I
  rw [Fintype.card_fin] at hi
  have h := (expansion 0 n).mul (Form.pure (kept I) ((-1:ℂ)^k))
  have he : level 0 n + total (kept I) = level 2 n - 2*k := by
    rw [level_two,kept_sum]; omega
  simp_rw [he,kept_power] at h
  exact h.weaken fun i ↦ by simp [flux,kept]; split <;> omega

end Laughlin.Split
