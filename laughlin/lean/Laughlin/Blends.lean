import Laughlin.PolarCluster

/-! # Coherent averages as local probes

A Hermitian sum need not have Hermitian summands. We first pass the
norm bounds through the sums and only then apply the spectral filter.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real Resolution Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C d g : ℝ} {U : Flow S} {O : Orbitals U I X C} [MeasurableSpace Y] {ν : Measure Y}
  {A B : Op E} {w v : E}

def average (n : ℕ) (f : ℕ → Op E) :=
  ∑ j ∈ range (n+1), ((n:ℝ)+1)⁻¹ • f j

omit [FiniteDimensional ℝ E] in
theorem average_norm {f : ℕ → Op E} {M : ℝ} {n : ℕ}
    (h : ∀ j ∈ range (n+1), ‖f j‖ ≤ M) : ‖average n f‖ ≤ M := by
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b := ∑ _j ∈ range (n+1), ((n:ℝ)+1)⁻¹ * M)
  · refine sum_le_sum fun j hj ↦ ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (h j hj) (by positivity)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]

omit [FiniteDimensional ℝ E] in
theorem average_right (n : ℕ) (f : ℕ → Op E) (B : Op E) :
    average n f * B = average n fun j ↦ f j * B := by
  ext x
  simp only [average,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply]

omit [FiniteDimensional ℝ E] in
theorem average_left (n : ℕ) (f : ℕ → Op E) (B : Op E) :
    B * average n f = average n fun j ↦ B * f j := by
  ext x
  simp only [average,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,map_sum,map_smul]

inductive Blend (O : Orbitals U I X C) (p : I → Prop) : Op E → Prop
  | single {A : Op E} : Word O.f p A → Blend O p A
  | mean (n : ℕ) (f : ℕ → Op E) :
    (∀ j ∈ range (n+1), Blend O p (f j)) → Blend O p (average n f)

namespace Blend
variable {p : I → Prop}

theorem norm (h : Blend O p A) : ‖A‖ ≤ 1 := by
  induction h with
  | single h => exact h.norm fun i _ ↦ O.norm i
  | mean _ _ _ ih => exact average_norm ih

theorem linear {M : ℝ} (h : Blend O p A)
    (bound : ∀ Z, Word O.f p Z → ‖minus Z B‖ ≤ M) : ‖minus A B‖ ≤ M := by
  induction h with
  | single h => exact bound _ h
  | mean n f _ ih =>
    have he : minus (average n f) B = average n (fun j ↦ minus (f j) B) := by
      rw [minus,average_right,average_left]
      simp only [minus,average,smul_sub,sum_sub_distrib]
    rw [he]
    exact average_norm ih

theorem complex (h : Blend O p A) : U.J * A = A * U.J := by
  induction h with
  | single h => exact word_complex h
  | mean n f _ ih =>
    rw [average_left,average_right]
    exact sum_congr rfl fun j hj ↦ congrArg (_ • ·) (ih _ hj)

theorem odd (h : Blend O p A) (T : Interaction O ν) (hb : Annulus O p d 1 B) :
    ‖minus A B‖ ≤ 8*C*exp (-d) := by
  apply h.linear
  intro Z hz
  simpa only [one_mul] using hb.comm hz T

end Blend
end Laughlin.Transport
