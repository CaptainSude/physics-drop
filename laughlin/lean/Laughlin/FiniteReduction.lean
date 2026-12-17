import Laughlin.Restriction
import Laughlin.Variational

/-!
# Finite-size norm-resolvent reduction

Only smooth core states are projected. The proof uses the variational
formula twice and does not require differentiability of a resolvent vector.
-/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Forms
open scoped RealInnerProductSpace

variable {H L α β : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  {m N : ℕ} {ℓ K R D g ε : ℝ} {W : Config X m → ℝ}
  {P : Form H α} {Q : Form L β} {J : Identification L H}
  {df : β → Config X m → Fin m → ℂ}

/-- A pointwise splitting of smooth states. The derivative data df are
those of the scalar coefficient in the weighted line chart. -/
structure Split (μ : Measure X) (d : X → X → ℝ) (N : ℕ)
    (ℓ K R g : ℝ) (W : Config X m → ℝ) (P : Form H α) (Q : Form L β)
    (J : Identification L H) (df : β → Config X m → Fin m → ℂ) : Prop where
  restrict : ∀ b, Q.good b → ∃ a, P.good a ∧ P.state a = J.up (Q.state b) ∧
    ∃ U, ∃ T : Trial μ d N ℓ K R g W 0 U (P.energy a), T.Aligned (df b) ∧ T.Pure
  split : ∀ a, P.good a → ∃ b, Q.good b ∧ J.down (P.state a) = Q.state b ∧
    ∃ U, ∃ T : Trial μ d N ℓ K R g W (‖P.state a - J.up (Q.state b)‖^2) U (P.energy a),
      T.Aligned (df b)

def reductionCost (m : ℕ) (K R D : ℝ) :=
  2 * Real.sqrt (massCost m K R) + trialCost m K R D

theorem reduction_nn (m K R D) : 0 ≤ reductionCost m K R D :=
  add_nonneg (by positivity) (trialCost_nn ..)

private theorem score_loss {h x y : H} {e u c k : ℝ}
    (he : 0 ≤ e) (hs : 0 ≤ score h x e) (hε : 0 < ε)
    (hc : 0 ≤ c) (hk : 0 ≤ k) (hy : ‖y‖ ≤ ‖x‖)
    (ha : ‖x-y‖^2 ≤ c * ε^2 * e) (hb : u ≤ (1+k*ε)*e) :
    score h x e ≤ score h y u + (2*Real.sqrt c+k)*ε*‖h‖^2 := by
  have h₀ := (useful he hs).1
  have h₁ : ‖x-y‖ ≤ Real.sqrt c * ε * ‖h‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hc]
    exact ha.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
  have h₂ := (real_inner_le_norm h (x-y)).trans
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
  rw [inner_sub_right] at h₂
  unfold score
  linarith only [h₂,hb,pow_le_pow_left₀ (norm_nonneg _) hy 2,
    mul_le_mul_of_nonneg_left h₀ (mul_nonneg hk hε.le)]

namespace Split
variable (F : Split μ d N ℓ K R g W P Q J df) (hW : Weight d m N ℓ D W)
  (hQ : ∀ b, Q.good b → Q.energy b = lineForm μ W (df b))
include F hW hQ

theorem lower [IsProbabilityMeasure μ] (G : Tracer.SphereArea μ d) (hm : 1 ≤ m) (h) :
    ⟪h,J.push Q.R h⟫ ≤ ⟪h,P.R h⟫ := by
  rw [J.push_apply,J.adj]
  apply Q.supremum
  intro b hb
  obtain ⟨a,ha,he,U,T,ht,hp⟩ := F.restrict b hb
  have h₀ := P.test h _ ha
  rw [he,J.transfer,T.exact_restriction G hm hW.positive hp,
    T.aligned hW.electrons hW.positive ht,← hQ b hb] at h₀
  exact h₀

theorem upper (hg : 0 < g) (hr : Regime m D N g ε) (h) :
    ⟪h,P.R h⟫ ≤ ⟪h,J.push Q.R h⟫ + reductionCost m K R D * ε * ‖h‖^2 := by
  rw [J.push_apply,J.adj]
  apply P.supremum
  intro a ha
  rcases le_total (score h (P.state a) (P.energy a)) 0 with hn|hn
  · exact hn.trans (add_nonneg (Q.positive _)
      (mul_nonneg (mul_nonneg (reduction_nn ..) hr.positive.le) (sq_nonneg _)))
  obtain ⟨b,hb,he,U,T,ht⟩ := F.split a ha
  obtain ⟨hoff,hproj⟩ := T.reduce hW hg hr
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hW.electrons
  have h₁ := (le_mul_of_one_le_left (sq_nonneg _) hn').trans hoff
  have h₂ : ‖J.up (Q.state b)‖ ≤ ‖P.state a‖ := by
    rw [J.up.norm_map,← he]; exact J.bound _
  apply (score_loss (P.nonnegative a ha) hn hr.positive (massCost_nn ..) (trialCost_nn ..)
    h₂ h₁ hproj).trans
  rw [J.transfer,T.aligned hW.electrons hW.positive ht,← hQ b hb]
  exact add_le_add (Q.test _ b hb) le_rfl

theorem norm [IsProbabilityMeasure μ] (G : Tracer.SphereArea μ d) (hm : 1 ≤ m)
    (hg : 0 < g) (hr : Regime m D N g ε) :
    ‖P.R - J.push Q.R‖ ≤ reductionCost m K R D * ε := by
  apply norm_by_quadratic (sym_sub P.sym (J.push_sym Q.sym))
    (mul_nonneg (reduction_nn ..) hr.positive.le)
  intro h
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,
    abs_of_nonneg (sub_nonneg.mpr (F.lower hW hQ G hm h))]
  linarith only [F.upper hW hQ hg hr h]

end Split
end Laughlin.Motion

