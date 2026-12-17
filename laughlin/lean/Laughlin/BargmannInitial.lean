import Laughlin.BargmannCovariant

/-! # The initial state is the Laughlin polynomial in the ordinary planar Gaussian norm -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Braid
open Split
attribute [local instance] InnerProductSpace.complexToReal

def prepare (n : ℕ) (s : ℝ) : exterior n :=
  ∑ k ∈ range (n+1), (↑(s^k * sheetPlane.factor n k):ℂ) •
    repr (slot n k) ((core n).slots k)

def state (n : ℕ) (s : ℝ) := insert n (prepare n s)
def start (n : ℕ) (s : ℝ) := ‖state n s‖⁻¹ • state n s

theorem prepare_value (n : ℕ) (hs : 0 < s) (z : Config n) :
    poly n (prepare n s).val z =
      (√(denominator n flat):ℂ)⁻¹ * wave (pair (flatRadius s)) z := by
  have he : (flatRadius s:ℂ)^2 = ↑(s*(3/4)) := by
    rw [← Complex.ofReal_pow,flatRadius,sq_sqrt (by positivity)]
  rw [pair,physical,he,split_sum,mul_sum,prepare,Submodule.coe_sum,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Submodule.coe_smul_of_tower,map_smul,Pi.smul_apply,smul_eq_mul]
  change _ * poly n (raw (slot n k)) z = _
  rw [eval,Sheet.slot_eval,Scale.factor]
  change (↑(s^k * ((3/4)^k / √(denominator n flat))):ℂ) * _ = _
  push_cast
  rw [mul_pow]
  ring

theorem root (n : ℕ) (hs : 0 < s) : (model n hs).root = state (n+1) s := by
  rw [ChartSpace.root,Split.state,Bargmann.state,prepare,map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  change s^k • (sheetPlane.factor (n+1) k • ket (slot (n+1) k)) = _
  rw [ket_eq ((core _).slots k),smul_smul,map_smul,Complex.coe_smul]

theorem start_eq (n : ℕ) (hs : 0 < s) : (model n hs).point 0 = start (n+1) s := by
  rw [ChartSpace.point,ChartSpace.at_zero,root,start]

theorem at_contact (n : ℕ) : Split.gaussian n 0 = 1 := by
  have hp : 0 < denominator n flat := (table 2 n).denominator
  have h := gaussian_ratio (s := 0) (w := 0) (by simp) n
  rw [pair_zero,plane_initial,div_self hp.ne',curves,radial,sum_eq_single_of_mem 0
    (mem_range.mpr (Nat.succ_pos _))] at h
  · simpa using h.symm
  intro i _ hi
  rw [zero_pow (mul_ne_zero (by decide) hi),mul_zero]

theorem large (n) (hs : 0 < s) : 1 ≤ ‖state (n+1) s‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← root n hs,ChartSpace.norm_root,one_pow,← at_contact (n+1)]
  exact radial_lower _ (gaussian_nn _) _

theorem normalized (n) (hs : 0 < s) : ‖start (n+1) s‖ = 1 := by
  rw [start,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (zero_lt_one.trans_le (large n hs)).ne']

end Laughlin.Bargmann
