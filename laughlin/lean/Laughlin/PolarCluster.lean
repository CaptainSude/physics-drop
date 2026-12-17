import Laughlin.Measurement
import Laughlin.RealTime

/-! # Clustering in a definite angular momentum sector

It is enough that the second probe returns to the ground line after projection.
We need no uniqueness of the ground state in the ambient space.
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

theorem Measurement.covariance (h : Measurement O d 1 A B) (T : Interaction O ν)
    (hd : 0 ≤ d) (hg : 0 < g) (gap : S.band g) (hw : w ∈ F) (hu : ‖w‖ = 1)
    (hl : F.starProjection (B w) = ⟪w,B w⟫ • w) :
    |⟪w,A (B w)⟫ - ⟪w,A w⟫ * ⟪w,B w⟫| ≤
      Pole.attenuation (speed C) g 1 d * (envelope O.large).C := by
  let b := envelope O.large
  have hn := Pole.exponential_clustering b.velocity hg b.decay hd
    (mul_nonneg b.pos.le zero_le_one) ((S.mass_off _ _).trans (h.mass hu zero_le_one))
    (S.excited_gap gap) (h.signal T hu hw zero_le_one) ((S.first_moment _ _).trans (h.first T hu hw))
  erw [← S.connected_matrix hw A B (h.left w) hg gap hl,
    S.connected gap hw A B hl (fun t ht ↦ up_pos (hg.trans_le ht))
      (fun t ht ↦ up_neg (hg.trans_le ht)),mul_one] at hn
  exact hn

/-- Finite sums of fields in the outer annulus. Spinor phases are included in the
choice of labels, so all coefficients can be real. -/
inductive Annulus (O : Orbitals U I X C) (p : I → Prop) (d : ℝ) : ℝ → Op E → Prop
  | one (j : I) (a : ℝ) : remote O p d j → Annulus O p d |a| (a • O.f j)
  | add {r s : ℝ} {B D : Op E} : Annulus O p d r B → Annulus O p d s D →
      Annulus O p d (r+s) (B+D)

namespace Annulus
variable {p : I → Prop} {r s : ℝ}
theorem norm (h : Annulus O p d r B) : ‖B‖ ≤ r := by
  induction h with
  | one j a _ =>
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (O.norm _)
  | add _ _ hb hc => exact (norm_add_le ..).trans (add_le_add hb hc)

theorem product (ha : Annulus O p d r A) (hb : Annulus O p d s B) :
    Packet O p d (r*s) (A*B) := by
  induction ha with
  | one i a hi =>
    induction hb with
    | one j b hj =>
      have he : (a • O.f i) * (b • O.f j) = (a*b) • (O.f i * O.f j) := by
        ext x
        simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,mul_smul]
        exact smul_comm b a _
      rw [← abs_mul,he]
      exact Packet.one i j (a*b) hi hj
    | add _ _ h₁ h₂ => rw [mul_add,mul_add]; exact Packet.add h₁ h₂
  | add _ _ h₁ h₂ => rw [add_mul,add_mul]; exact Packet.add h₁ h₂

theorem comm (h : Annulus O p d r B) (ha : Word O.f p A) (T : Interaction O ν) :
    ‖minus A B‖ ≤ r*(8*C*exp (-d)) := by
  induction h with
  | one j a hj =>
    rw [smul_right,norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h₀ := T.even_odd ha j hj 0
    simp only [U.start,cone,abs_zero,mul_zero,exp_zero,mul_one] at h₀
    linarith only [h₀]
  | add _ _ h₁ h₂ =>
    rw [add_right,add_mul]
    exact (norm_add_le ..).trans (add_le_add h₁ h₂)

end Annulus
end Laughlin.Transport
