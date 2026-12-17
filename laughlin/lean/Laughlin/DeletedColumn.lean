import Laughlin.ExteriorToll

/-! # The column of pair annihilators, with its Hilbert sum norm -/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

open Jets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Target (q : ℕ) (E : Type*) := PiLp 2 (fun _ : ↥(rows q) ↦ E)
abbrev Weights := ℕ → ℕ → ℝ

namespace Fock
variable (F : Fock q E) (w v : Weights)

def row (b : ℕ) : E →ₗ[ℝ] E :=
  ∑ i ∈ cells q b, w b i • F.pair i (b-i)

theorem row_apply (b x) :
    F.row w b x = ∑ i ∈ cells q b, w b i • F.pair i (b-i) x := by
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply]

def col : E →ₗ[ℝ] Target q E where
  toFun x := WithLp.toLp 2 fun b ↦ F.row w b x
  map_add' x y := PiLp.ext fun b ↦ map_add (F.row w b) x y
  map_smul' r x := PiLp.ext fun b ↦ map_smul (F.row w b) r x

theorem energy (x) : ‖F.col w x‖^2 = ∑ b ∈ rows q, ‖F.row w b x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_coe_sort (rows q) (fun b ↦ ‖F.row w b x‖^2)

theorem disturbance (x) :
    ‖F.col w x - F.col v x‖^2 = ∑ b ∈ rows q, ‖F.row w b x - F.row v b x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_coe_sort (rows q) (fun b ↦ ‖F.row w b x - F.row v b x‖^2)

theorem zero (x) : F.col w x = 0 ↔ ∀ b ∈ rows q, F.row w b x = 0 := by
  constructor
  · intro h b hb
    exact congrArg (fun y : Target q E ↦ y ⟨b,hb⟩) h
  intro h
  exact PiLp.ext fun b ↦ h b b.2

theorem row_diff (b x) : ‖F.row w b x - F.row v b x‖ ≤
    (∑ i ∈ cells q b, |w b i - v b i|) * ‖x‖ := by
  rw [row_apply,row_apply,← sum_sub_distrib,sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i hi
  obtain ⟨h₁,h₂,h₃,_⟩ := read hi
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (F.contract h₁ h₂ h₃ x) (abs_nonneg _)

theorem change_of_weight (t : ℕ → ℝ) (c : ℝ)
    (h : ∀ i ∈ cells q b, w b i * (t i * t (b-i)) = c * v b i) (x) :
    F.row w b (F.gamma t x) = c • F.gamma t (F.row v b x) := by
  rw [row_apply,row_apply,map_sum,smul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨h₁,h₂,h₃,_⟩ := read hi
  rw [F.commute h₁ h₂ h₃,map_smul,smul_smul,h i hi,smul_smul]

end Fock
end Laughlin.Deletion
