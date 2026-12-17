import Laughlin.SquareSpread

/-! # Clustering for the squared norm of a filtered probe -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}
variable {I X Y : Type*} {C d b : ℝ} {O : Orbitals U I X C} {p : I → Prop}
  [MeasurableSpace Y] {ν : MeasureTheory.Measure Y}
open Resolution

theorem Tame.covariance (h : Tame O p a A) (hf₀ : ‖S.generator (B w)‖ ≤ 1 * (8*C^2))
    (hb : Packet O p d 1 B)
    (hw : w ∈ F) (hu : ‖w‖ = 1) (hs : Herm B)
    (hd : 0 ≤ d) (hg : 0 < g) (gap : S.band g)
    (hl : F.starProjection (B w) = ⟪w,B w⟫ • w) :
    |⟪w,gram A (B w)⟫ - ⟪w,gram A w⟫ * ⟪w,B w⟫| ≤
      Pole.attenuation (speed C) g 1 d * ((envelope O.large).C * (2*a*a)) := by
  let b := envelope O.large
  have hn : 0 ≤ 2*a*a := by linarith only [sq_nonneg a]
  have h₁ : ‖gram A w‖ ≤ 2*a*a := by
    apply ((gram A).le_opNorm w).trans
    rw [hu,mul_one]; exact h.norm_gram.trans (by linarith only [sq_nonneg a])
  have h₂ : ‖B w‖ ≤ b.C := by
    apply (B.le_opNorm w).trans
    rw [hu,mul_one]; exact hb.norm.trans (le_trans (by norm_num) b.amplitude)
  have hm : ‖gram A w‖ * ‖B w‖ ≤ b.C * (2*a*a) := by
    rw [mul_comm]; exact mul_le_mul h₂ h₁ (norm_nonneg _) b.pos.le
  have hf : ‖gram A w‖ * ‖S.generator (B w)‖ ≤ b.C * (2*a*a) := by
    rw [mul_comm]
    apply mul_le_mul _ h₁ (norm_nonneg _) b.pos.le
    apply hf₀.trans
    rw [one_mul]; exact envelope_bound O.large (by norm_num) (by decide)
  have hpb (x) : ⟪U.J w,B x⟫ = ⟪U.J (B w),x⟫ := by
    rw [hs]; exact congrArg (⟪·,x⟫) (DFunLike.congr_fun hb.complex.symm w)
  have H : Pole.LR b.v b.κ d (b.C*(2*a*a))
      (Pole.sine (excited α) S.ω (S.atom (gram A w) (B w))) := by
    intro t ht
    have ht' := h.propagate hb hs (-t)
    rw [abs_neg] at ht'
    simpa only [abs_of_nonneg ht] using U.sine_bound t hw hu (h.gram_i w) hpb
      (h.propagate hb hs t) ht'
  have he := Pole.exponential_clustering b.velocity hg b.decay hd (mul_nonneg b.pos.le hn)
    ((S.mass_off _ _).trans hm) (S.excited_gap gap) H ((S.first_moment _ _).trans hf)
  erw [← S.connected_matrix hw (gram A) B (gram_herm A w) hg gap hl,
    S.connected gap hw (gram A) B hl (fun t ht ↦ up_pos (hg.trans_le ht))
      (fun t ht ↦ up_neg (hg.trans_le ht))] at he
  exact he

end Laughlin.Split
