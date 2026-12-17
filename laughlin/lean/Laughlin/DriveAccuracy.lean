import Laughlin.MeanEnergy

/-! # A dimension-independent adiabatic estimate -/
noncomputable section
namespace Laughlin.Droplet.Drive
open MeasureTheory Filter Real Set
open scoped Topology RealInnerProductSpace ComplexConjugate
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : ℝ → E →L[ℂ] E} {w v u : ℝ → E} {T L M b ε a t z : ℝ}
variable {m : ℕ}

theorem repeat_step {f : ℝ → ℝ} {R : ℝ} (hm : 0 < m)
    (h : ∀ a z, 0 ≤ a → z ≤ 1 → z-a = (m:ℝ)⁻¹ → |f z - f a| ≤ R*(m:ℝ)⁻¹) :
    |f 1 - f 0| ≤ R := by
  let x (j : ℕ) := (j:ℝ)*(m:ℝ)⁻¹
  have hp : 0 < (m:ℝ) := by positivity
  have he : x m = 1 := mul_inv_cancel₀ hp.ne'
  have hi (j : ℕ) (hj : j ≤ m) : |f (x j)-f 0| ≤ R*x j := by
    induction j with
    | zero => simp [x]
    | succ j ih =>
      have hd : x (j+1) = x j + (m:ℝ)⁻¹ := by simp [x,add_mul]
      have hh := h (x j) (x (j+1)) (by unfold x; positivity)
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (inv_pos.mpr hp).le).trans_eq he)
        (by rw [hd,add_sub_cancel_left])
      apply (abs_sub_le _ (f (x j)) _).trans
      exact (add_le_add hh (ih (by omega))).trans_eq (by rw [hd]; ring)
  simpa [he] using hi m le_rfl

theorem accuracy [CompleteSpace E] (A : Track H w v L M b ε) (S : Solution H w u T)
    (hm : 0 < m) :
    ‖u 1 - w 1‖^2 ≤ 2 * cost L M b ε T (m:ℝ)⁻¹ := by
  have h : |⟪w 1,u 1⟫ - ⟪w 0,u 0⟫| ≤ cost L M b ε T (m:ℝ)⁻¹ := by
    apply repeat_step (f := fun t ↦ ⟪w t,u t⟫) hm
    intro a z ha hz he
    have hh := sub_pos.mp (show 0 < z-a by rw [he]; positivity)
    simpa only [he] using increment A S ha hz hh
  rw [S.init,real_inner_self_eq_norm_sq,A.unit] at h
  rw [norm_sub_sq_real,norm A S (right_mem_Icc.mpr zero_le_one),A.unit,real_inner_comm (w 1)]
  linarith only [(abs_le.mp h).1]

def limitCost (L M b ε h : ℝ) := ε + b * √(L*h) + M*h

theorem cost_limit {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (L M b ε h : ℝ) (hh : 0 < h) :
    Tendsto (fun n ↦ cost L M b ε (T n) h) atTop (𝓝 (limitCost L M b ε h)) := by
  have hz := (hT.atTop_mul_const hh).const_div_atTop 2
  simpa only [zero_add] using (((hz.add_const (L*h)).sqrt.const_mul b).const_add ε).add_const (M*h)

theorem windows (L M b ε) : Tendsto (fun m : ℕ ↦ limitCost L M b ε (m:ℝ)⁻¹)
    atTop (𝓝 ε) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  simpa only [mul_zero,sqrt_zero,add_zero] using
    ((((ht.const_mul L).sqrt.const_mul b).const_add ε).add (ht.const_mul M))

theorem choose_window {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (L M b)
    (he : 0 < ε) : ∃ δ > (0:ℝ), ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop,
    2*cost L M b δ (T n) (m:ℝ)⁻¹ < ε^2 := by
  let δ := ε^2/4
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨m,hm,hle⟩ := ((eventually_gt_atTop 0).and
    (((windows L M b δ).const_mul 2).eventually_lt_const
      (show 2*δ < ε^2 by unfold δ; nlinarith))).exists
  exact ⟨δ,hp,m,hm,((cost_limit hT L M b δ _ (by positivity)).const_mul 2).eventually_lt_const hle⟩

end Laughlin.Droplet.Drive
