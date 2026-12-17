import Laughlin.PolarTable
import Laughlin.Roots
import Mathlib.MeasureTheory.Integral.Pi

/-! # Angular orthogonality from radial symmetry -/
noncomputable section
namespace Laughlin.Rim
open Chart Finset MeasureTheory
open scoped ComplexConjugate

variable {μ : Measure ℂ} {q i j n m : ℕ}

def Radial (μ : Measure ℂ) := ∀ t : ℂ, ‖t‖ = 1 → Measure.map (fun z ↦ t*z) μ = μ

def cross (i j : ℕ) (z : ℂ) := z^i * conj (z^j)

theorem cross_self (z : ℂ) (i) : cross i i z = (‖z‖^(2*i) : ℝ) := by
  rw [cross,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,← pow_mul,Nat.mul_comm]

theorem cross_mul (i j) (t z : ℂ) : cross i j (t*z) = cross i j t * cross i j z := by
  rw [cross,cross,cross,mul_pow,mul_pow,map_mul]; ring

theorem cross_ne (hi : i ≤ q) (hj : j ≤ q) (hn : i ≠ j) : cross i j (Tracer.root q) ≠ 1 := by
  let z := Tracer.root q
  have hu : ‖z‖ = 1 := Tracer.root_norm _
  have hz : z ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  intro h
  have hm : z^i = z^j := by
    have ht : z^j * conj (z^j) = 1 := by simpa only [cross,hu,one_pow,Complex.ofReal_one] using cross_self z j
    rw [cross] at h
    calc
      _ = z^i * (z^j * conj (z^j)) := by rw [ht,mul_one]
      _ = z^i * conj (z^j) * z^j := by ring
      _ = z^j := by rw [show z^i * conj (z^j) = 1 from h,one_mul]
  rcases lt_or_gt_of_ne hn with h|h
  · apply Tracer.root_period (N := q) (k := j-i) (by omega) (by omega)
    change z^(j-i) = 1
    rw [pow_sub₀ _ hz h.le,← hm,mul_inv_cancel₀ (pow_ne_zero _ hz)]
  apply Tracer.root_period (N := q) (k := i-j) (by omega) (by omega)
  change z^(i-j) = 1
  rw [pow_sub₀ _ hz h.le,hm,mul_inv_cancel₀ (pow_ne_zero _ hz)]

theorem Radial.off (h : Radial μ) (hi : i ≤ q) (hj : j ≤ q) (hn : i ≠ j) :
    ∫ z, cross i j z ∂μ = 0 := by
  let t := Tracer.root q
  have hm : Continuous (cross i j) := by unfold cross; fun_prop
  have he := integral_map (μ := μ) (φ := fun z : ℂ ↦ t*z) (by fun_prop) hm.aestronglyMeasurable
  rw [h t (Tracer.root_norm q)] at he
  simp_rw [cross_mul] at he
  rw [integral_const_mul] at he
  apply (mul_eq_zero.mp (show (cross i j t - 1) * (∫ z, cross i j z ∂μ) = 0 by
    rw [sub_mul,one_mul,← he,sub_self])).resolve_left (sub_ne_zero.mpr (cross_ne hi hj hn))

theorem Moments.cross_int (M : Moments μ q) (hi : i ≤ q) (hj : j ≤ q) :
    Integrable (cross i j) μ := by
  have hm : Continuous (cross i j) := by unfold cross; fun_prop
  refine ((M.finite i hi).add (M.finite j hj)).mono' hm.aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  simp only [cross,norm_mul,norm_pow,RCLike.norm_conj,
    Pi.add_apply,Nat.mul_comm 2 i,Nat.mul_comm 2 j,pow_mul]
  nlinarith only [sq_nonneg (‖z‖^i-‖z‖^j),sq_nonneg (‖z‖^i),sq_nonneg (‖z‖^j)]

end Laughlin.Rim
