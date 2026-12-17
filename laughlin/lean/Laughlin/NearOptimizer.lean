import Laughlin.Variational

/-! # Near optimizers of the resolvent variational problem -/
noncomputable section
namespace Laughlin.Forms
open Filter
open scoped Topology RealInnerProductSpace

variable {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : Form H α) {x : H} {E : ℝ}

/-- A direct stability inequality. We use it also when the form core
does not contain the exact optimizer. -/
theorem Form.stability (h : H) (ht : ∀ k, score k x E ≤ ⟪k,P.R k⟫) :
    ‖x - P.R h‖^2 ≤ ⟪h,P.R h⟫ - score h x E := by
  let z := x - P.R h
  have hk := ht (h+z)
  have he := P.sym h z
  have hs : ⟪z,x⟫ - ⟪z,P.R h⟫ = ‖z‖^2 := by
    rw [← inner_sub_right]
    exact real_inner_self_eq_norm_sq z
  rw [score,inner_add_left,map_add,inner_add_left,inner_add_right,inner_add_right,
    he,real_inner_comm z (P.R h)] at hk
  change ‖z‖^2 ≤ _
  unfold score
  linarith only [hk,hs,P.variational_bound z]

theorem Form.near (h : H) {ε : ℝ} (he : 0 < ε) :
    ∃ a, P.good a ∧ ⟪h,P.R h⟫ - score h (P.state a) (P.energy a) ≤ ε ∧
      ‖P.state a‖^2 + P.energy a ≤ 4*‖h‖^2 + 2*ε := by
  have ha : ∃ a, P.good a ∧ ⟪h,P.R h⟫ - ε < score h (P.state a) (P.energy a) := by
    by_contra! hc
    exact (not_le_of_gt (sub_lt_self _ he)) (P.supremum h _ hc)
  obtain ⟨a,ha,hb⟩ := ha
  refine ⟨a,ha,by linarith only [hb],?_⟩
  unfold score at hb
  linarith only [hb,P.positive h,P.nonnegative a ha,real_inner_le_norm h (P.state a),
    sq_nonneg (‖P.state a‖ - 2*‖h‖)]

/-- Norm approximation of the resolvent image by a bounded graph ball
inside the given core. -/
theorem Form.approximate (h : H) :
    ∃ a : ℕ → α, (∀ k, P.good (a k)) ∧
      (∀ k, ‖P.state (a k)‖^2 + P.energy (a k) ≤ 4*‖h‖^2+2) ∧
      Tendsto (fun k ↦ P.state (a k)) atTop (𝓝 (P.R h)) := by
  choose a ha he hb using fun k : ℕ ↦ P.near h (by positivity : (0:ℝ) < 1 / (k+1))
  refine ⟨a,ha,fun k ↦ ?_,?_⟩
  · have hk : (1:ℝ) / (k+1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    linarith only [hb k,hk]
  have ht := squeeze_zero (fun k ↦ sq_nonneg ‖P.state (a k) - P.R h‖)
    (fun k ↦ (P.stability h (fun x ↦ P.test x _ (ha k))).trans (he k))
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

end Laughlin.Forms
