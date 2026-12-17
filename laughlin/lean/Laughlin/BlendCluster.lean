import Laughlin.Blends

/-! # Exponential clustering for coherent averages -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real Resolution Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C d g : ℝ} {U : Flow S} {O : Orbitals U I X C} [MeasurableSpace Y] {ν : Measure Y}
  {A B : Op E} {w v : E}

namespace Blend
variable {p : I → Prop}
  (h : Blend O p A) (T : Interaction O ν) (hb : Packet O p d 1 B) (hw : w ∈ F) (hu : ‖w‖ = 1)
  (ha : Herm A) (hs : Herm B)
include h T hb

theorem propagate (t : ℝ) : ‖minus A (U.τ t B)‖ ≤
    (envelope O.large).C*exp (-(envelope O.large).κ*d)*exp ((envelope O.large).v*|t|) := by
  have hx := signal_cost O.large zero_le_one d t
  rw [mul_one,mul_one] at hx
  apply h.linear
  intro Z hz
  have he := hb.comm T hz t
  rw [one_mul] at he
  have hc := le_mul_of_one_le_left ((norm_nonneg _).trans he) O.large
  exact he.trans (hc.trans ((le_mul_of_one_le_left ((norm_nonneg _).trans (he.trans hc)) O.large).trans hx))

include hu hw ha hs in
theorem covariance (hd : 0 ≤ d) (hg : 0 < g) (gap : S.band g)
    (hl : F.starProjection (B w) = ⟪w,B w⟫ • w) :
    |⟪w,A (B w)⟫ - ⟪w,A w⟫ * ⟪w,B w⟫| ≤
      Pole.attenuation (speed C) g 1 d * (envelope O.large).C := by
  let b := envelope O.large
  have h₁ := (A.le_opNorm w).trans (by rw [hu,mul_one]; exact h.norm : _ ≤ (1:ℝ))
  have h₂ := (B.le_opNorm w).trans (by rw [hu,mul_one]; exact hb.norm : _ ≤ (1:ℝ))
  have hm : ‖A w‖ * ‖B w‖ ≤ b.C :=
    (mul_le_one₀ h₁ (norm_nonneg _) h₂).trans (le_trans (by norm_num) b.amplitude)
  have hf : ‖A w‖ * ‖S.generator (B w)‖ ≤ b.C := by
    apply (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
    simpa only [one_mul] using (hb.moment T hw hu).trans
      (by rw [one_mul]; exact envelope_bound O.large (by norm_num) (by decide) : _ ≤ b.C)
  have hpa (z) : ⟪U.J w,A z⟫ = ⟪U.J (A w),z⟫ := by
    rw [ha]; exact congrArg (⟪·,z⟫) (DFunLike.congr_fun h.complex.symm w)
  have hpb (z) : ⟪U.J w,B z⟫ = ⟪U.J (B w),z⟫ := by
    rw [hs]; exact congrArg (⟪·,z⟫) (DFunLike.congr_fun hb.complex.symm w)
  have H : Pole.LR b.v b.κ d b.C (Pole.sine (excited α) S.ω (S.atom (A w) (B w))) := by
    intro t ht
    have ht' := h.propagate T hb (-t)
    rw [abs_neg] at ht'
    simpa only [abs_of_nonneg ht] using U.sine_bound t hw hu hpa hpb
      (h.propagate T hb t) ht'
  have hn := Pole.exponential_clustering b.velocity hg b.decay hd b.pos.le
    ((S.mass_off _ _).trans hm) (S.excited_gap gap) H ((S.first_moment _ _).trans hf)
  erw [← S.connected_matrix hw A B (ha w) hg gap hl,
    S.connected gap hw A B hl (fun t ht ↦ up_pos (hg.trans_le ht))
      (fun t ht ↦ up_neg (hg.trans_le ht))] at hn
  exact hn

end Blend
end Laughlin.Transport
