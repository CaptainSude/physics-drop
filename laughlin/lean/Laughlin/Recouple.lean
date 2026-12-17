import Laughlin.FiniteWindow

/-!
# An arbitrary positive electronic coupling at fixed size

An upper bound for any one coupling controls all smaller couplings
after multiplication by a fixed number. This removes the large-coupling
hypothesis when the only question is whether energy tends to zero.
-/
noncomputable section
namespace Laughlin
open MeasureTheory Filter Forms
open scoped Topology RealInnerProductSpace

theorem Forms.Form.approximate_fixed {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Form H α) {x} (hx : P.R x = x) :
    ∃ a : ℕ → α, (∀ j, P.good (a j)) ∧
      Tendsto (fun j ↦ P.state (a j)) atTop (𝓝 x) ∧
      Tendsto (fun j ↦ P.energy (a j)) atTop (𝓝 0) := by
  choose a ha he _ using fun j : ℕ ↦ P.near x (by positivity : (0:ℝ) < 1 / (j+1))
  have h (j) : ‖P.state (a j)-x‖^2 + P.energy (a j) ≤ 1/(j+1:ℝ) := by
    have hj := he j
    rw [hx,score,real_inner_self_eq_norm_sq] at hj
    rw [norm_sub_sq_real,real_inner_comm]
    linarith only [hj]
  refine ⟨a,ha,?_,?_⟩
  · have ht := squeeze_zero (fun j ↦ sq_nonneg ‖P.state (a j)-x‖)
      (fun j ↦ (le_add_of_nonneg_right (P.nonnegative _ (ha j))).trans (h j))
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt
  exact squeeze_zero (fun j ↦ P.nonnegative _ (ha j))
    (fun j ↦ (le_add_of_nonneg_left (sq_nonneg _)).trans (h j)) tendsto_one_div_add_atTop_nhds_zero_nat

namespace Motion
open Tracer
attribute [local instance] Trial.normed Trial.inner Trial.real Trial.tower
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  {m N : ℕ} {ℓ K R g D : ℝ} {W : Config X m → ℝ}

theorem available (m D) (hN : 1 ≤ N) :
    ∃ b ε : ℝ, 0 < b ∧ Regime m D N b ε := by
  let q (j : ℕ) : ℝ := (j+1:ℝ) * N
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hq (j) : 0 < q j := by unfold q; positivity
  have he (j) : q j / N = j + 1 := mul_div_cancel_right₀ _ hp.ne'
  have hh : Tendsto (fun j ↦ q j / N) atTop atTop := by
    simp_rw [he]
    exact tendsto_atTop_mono (fun j ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨j,hj⟩ := (eventual_regime (N := fun _ ↦ N) (fun _ ↦ hN) hq hh m D).exists
  exact ⟨_,_,hq j,hj⟩

/-- Simultaneous control of the squared perpendicular mass and the
projected derivative by the energy, with system-dependent constants. -/
theorem fixed_control (K R) (hw : Weight d m N ℓ D W) (hg : 0 < g) :
    ∃ c C : ℝ, ∀ S U E, Trial μ d N ℓ K R g W S U E → S ≤ c * E ∧ U ≤ C * E := by
  obtain ⟨b,ε,hb,hr⟩ := available m D hw.electrons
  let r := 1+b/g
  refine ⟨massCost m K R * ε^2 * r,(1+trialCost m K R D*ε)*r,?_⟩
  intro S U E T
  let p := ∫ x, T.p x ∂configMeasure μ m
  let E' := T.F.total + b*p
  have hp : 0 ≤ p := integral_nonneg T.nn
  have h : E' ≤ r*E := by
    rw [T.total]
    change T.F.total + b*p ≤ (1+b/g)*(T.F.total + g*p)
    rw [add_mul,one_mul,mul_add,← mul_assoc (b/g) g,div_mul_cancel₀ _ hg.ne']
    linarith only [mul_nonneg (div_pos hb hg).le T.F.total_nn,mul_nonneg hg.le hp]
  let T' : Trial μ d N ℓ K R b W S U E' := { T with total := rfl }
  obtain ⟨h₁,h₂⟩ := T'.reduce hw hb hr
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hw.electrons
  have hs : 0 ≤ S := T.mass.symm ▸ T.F.mass_nn
  rw [mul_assoc _ r E,mul_assoc _ r E]
  exact ⟨((le_mul_of_one_le_left hs hn).trans h₁).trans (mul_le_mul_of_nonneg_left h
    (mul_nonneg (massCost_nn ..) (sq_nonneg _))),h₂.trans (mul_le_mul_of_nonneg_left h
      (add_nonneg zero_le_one (mul_nonneg (trialCost_nn ..) hr.positive.le)))⟩

end Motion
end Laughlin
