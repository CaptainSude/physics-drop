import Laughlin.FockGrid

/-! # Pure spin powers span all polynomials up to the flux -/
noncomputable section
namespace Laughlin.Transport.Orbital.Interpolation
open Chart Polynomial Finset Function
variable {n m q k i : ℕ} {P : Polynomial ℂ} {z x : ℂ} {y : Config n} {a : Config m}

variable (M : Submodule ℂ (ℂ → ℂ)) (hp : ∀ s, (fun t ↦ (1 + s*t)^q) ∈ M)
include hp

theorem powers (hi : i ≤ q) : (fun t : ℂ ↦ t^i) ∈ M := by
  have hh : (q.choose i:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne'
  let f (j : Fin (q+1)) : ℂ → ℂ := fun t ↦ (1 + node q j*t)^q
  have hm : (∑ j : Fin (q+1), (basis q j).coeff i • f j) ∈ M :=
    M.sum_mem fun j _ ↦ M.smul_mem _ (hp (node q j))
  have he : (∑ j : Fin (q+1), (basis q j).coeff i • f j) =
      (q.choose i:ℂ) • (fun t : ℂ ↦ t^i) := by
    funext t
    have hd := congrArg (fun g : Polynomial ℂ ↦ g.coeff i) (interpolate (degree_power q t))
    simp only [coeff_power t hi,finset_sum_coeff,coeff_C_mul,eval_power] at hd
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,f]
    exact (sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hd.symm
  rw [he] at hm
  simpa only [inv_smul_smul₀ hh] using M.smul_mem (q.choose i:ℂ)⁻¹ hm

theorem all (h : P.natDegree ≤ q) : (fun t ↦ P.eval t) ∈ M := by
  have he : (fun t ↦ P.eval t) =
      ∑ i ∈ range (q+1), P.coeff i • (fun t : ℂ ↦ t^i) := by
    funext t
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le h)]
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact M.sum_mem fun i hi ↦ M.smul_mem _ (powers M hp (Nat.le_of_lt_succ (mem_range.mp hi)))

end Laughlin.Transport.Orbital.Interpolation
