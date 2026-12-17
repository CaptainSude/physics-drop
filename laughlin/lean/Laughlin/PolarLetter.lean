import Laughlin.PolarBand

/-! # Phase-labelled polar creation and annihilation operators -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Cut
variable {u v : Fin (q+1) → ℂ} {s t : Fin (q+1)}

def mix (b : Bool) : (Fin n → ℂ) →ₗ[ℝ] Op (Space n) where
  toFun v := (field b v).restrictScalars ℝ
  map_add' u v := by rw [field_add,ContinuousLinearMap.restrictScalars_add]
  map_smul' c v := by
    rw [RingHom.id_apply,← Complex.coe_smul,field_real,ContinuousLinearMap.restrictScalars_smul]

def letter (q : ℕ) (b : Bool) (j : ℕ) : ℂ →ₗ[ℝ] Op (Space (q+1)) :=
  if h : j < q+1 then (mix b).comp ((LinearMap.id : ℂ →ₗ[ℝ] ℂ).smulRight (unit ⟨j,h⟩)) else 0

theorem letter_at (b : Bool) (i : Fin (q+1)) (c : ℂ) :
    letter q b i.val c = mix b (c • unit i) := by
  rw [letter,dif_pos i.isLt]
  rfl

theorem down (i : Fin (q+1)) :
    letter q false i.val 1 = (erase i).restrictScalars ℝ := by
  rw [letter_at,one_smul]
  change (lower (unit i)).restrictScalars ℝ = _
  rw [unit_lower]

theorem up (i : Fin (q+1)) :
    letter q true i.val 1 = (put i).restrictScalars ℝ := by
  rw [letter_at,one_smul]
  change (raise (unit i)).restrictScalars ℝ = _
  rw [unit_raise]

theorem erase_bound (i : Fin n) (x : Space n) : ‖erase i x‖ ≤ ‖x‖ := by
  have h := mass (unit i) x
  rw [unit_lower,unit_raise] at h
  have ht : ∑ j, ‖unit i j‖^2 = 1 := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [unit]
    intro j _ hj; simp [unit,hj.symm]
  rw [ht,one_mul] at h
  exact le_of_sq_le_sq (by linarith only [h,sq_nonneg ‖put i x‖]) (norm_nonneg _)

theorem weak (i : Fin (q+1)) : ‖letter q false i.val 1‖ ≤ 1 := by
  rw [down]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact erase_bound _ _

end Laughlin.Occupied.Polar
