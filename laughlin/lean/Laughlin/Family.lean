import Laughlin.Comparison

/-!
# Uniform comparison and relative convergence for the Laughlin integral

L is log(√N). The parameters permit deleting any fixed finite initial
segment of electron numbers, or taking any diverging subsequence.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Laughlin.Tracer.Plasma

variable {X : Type*} {d : X → X → ℝ} {m : ℕ} {L : ℕ → ℝ} {N : ℕ → ℕ}

theorem eventual_apart {A : ℕ → Fin m → X} (h : Separated L (matrix d) A) (u : ℝ) :
    ∀ᶠ k in atTop, Apart d (2*(u*exp (-L k))) (A k) := by
  unfold Apart
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h' ↦ (h' hij).elim
  filter_upwards [(h i j hij).eventually (eventually_ge_atTop (2*u))] with k hk _
  rw [matrix,if_neg hij] at hk
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (d _ _)]
  exact hk

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The same parameters work for the whole sequence. The main hypothesis
is a family of electronic systems on the separated part of configuration
space, with their bare spherical coordinates and filtered commutators. -/
structure Family (μ : Measure X) (d : X → X → ℝ) (N : ℕ → ℕ) (m : ℕ) where
  ref : Fin m → X
  L : ℕ → ℝ
  start : ∀ k, 2 ≤ L k
  grows : Tendsto L atTop atTop
  b : ℝ
  R : ℝ
  scales : Scales d ref b R
  Q : DecayBudget R
  system : ∀ k, Input μ d (N k) m (exp (-(L k))) b Q

namespace Family
variable (H : Family μ d N m)

def W (k : ℕ) := anchoredZ μ d (N k) H.ref
def constant := exp (logCost m H.b H.Q)

theorem measurable (k : ℕ) : Measurable (H.W k) :=
  anchoredZ_meas (H.system k).geo _ _

theorem positive (k : ℕ) (x) : 0 < H.W k x :=
  anchoredZ_pos (H.system k).geo _ _ _

omit [IsProbabilityMeasure μ] in
theorem log_length (k : ℕ) : H.L k = log (N k) / 2 := by
  have h := congrArg log (H.system k).magnetic
  have hn := (H.system k).electrons
  rw [log_mul (by exact_mod_cast hn) (pow_pos (exp_pos _) _).ne',
    log_pow,log_exp,log_one] at h
  push_cast at h; linarith

theorem away_log {A : ℕ → Fin m → X} (hs : Separated H.L (matrix d) A) :
    Tendsto (fun k ↦ discrepancy μ d (N k) H.ref (A k)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim := (tendsto_const_nhds (x := 2*stepCost m H.b H.Q.coeff)).div_atTop
    (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop)
  obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop H.R).and (hlim.eventually_lt_const hε)).exists
  have hb : Tendsto (fun k ↦ u*exp (-(H.L k))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp H.grows).const_mul u
  filter_upwards [eventual_apart hs u,hb.eventually_le_const H.scales.macro_pos] with k ha hk
  rw [Real.dist_eq,sub_zero]
  exact ((H.system k).magnetic_distance H.scales ha hu hk).trans_lt hu'

theorem magnetic : Magnetic H.L (matrix d) H.W H.constant := by
  refine ⟨H.start,H.grows,one_le_exp_iff.mpr (logCost_nn _ H.scales.macro_pos _),
    fun k x ↦ ((H.system k).comparison H.scales x).1,
    fun k x ↦ ((H.system k).comparison H.scales x).2,?_⟩
  intro A hs
  have h := (H.away_log hs).rexp
  rw [exp_zero] at h
  refine h.congr' (Eventually.of_forall fun k ↦ ?_)
  simp only [discrepancy,exp_sub,exp_log (weight_pos _), W]
  rw [exp_log (anchoredZ_pos (H.system k).geo _ _ _)]

end Family

/-- Equal spherical distance matrices are related by an area-preserving
orthogonal transformation, possibly reversing orientation. -/
def RigidSphere (μ : Measure X) (d : X → X → ℝ) :=
  ∀ A B : Fin 6 → X, matrix d A = matrix d B →
    ∃ e : X → X, MeasurePreserving e μ μ ∧ (∀ x y, d (e x) (e y) = d x y) ∧
      ∀ i, e (A i) = B i

theorem anchoredZ_rigid (G : SphereArea μ d) (h : RigidSphere μ d)
    (N : ℕ) (ref : Fin 6 → X) : Six.Rigid d (anchoredZ μ d N ref) := by
  intro A B he
  obtain ⟨e,hμ,hd,hB⟩ := h A B he
  have hp : MeasurePreserving (fun x ↦ e ∘ x) (configMeasure μ N) (configMeasure μ N) :=
    measurePreserving_pi _ _ (fun _ ↦ hμ)
  have hke (x : Fin N → X) : kernel d B (e ∘ x) = kernel d A x := by
    simp only [kernel,reservoir,insertion,Function.comp_apply,← hB,hd]
  have h' := (kernel_int G N B).aestronglyMeasurable
  rw [← hp.map_eq] at h'
  have he' := integral_map hp.measurable.aemeasurable h'
  rw [hp.map_eq] at he'
  simp_rw [hke] at he'
  unfold anchoredZ Z; rw [he']

end Laughlin.Tracer.Plasma

