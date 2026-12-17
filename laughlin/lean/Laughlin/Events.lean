import Laughlin.Diameter

/-!
# Event probabilities on the critical chart

Events may vary with particle number. On the open scale interval it
suffices to identify their eventual truth value for almost every shape
and time. Outside it the whole integrand vanishes in the limit.
-/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace Laughlin.Tracer.Six

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {d : X → X → ℝ} {a b : X} {C : ℝ}
  {L : ℕ → ℝ} {W : ℕ → Chart X → ℝ} {A : ℝ}

variable (G : Geometry μ d C)
include G

theorem meas_anchor (a b : X) (i j : Fin 6) :
    Measurable (fun x ↦ anchored d a b x i j) := by
  have h (v : X) (k : Fin 4) : Measurable (fun x : Disc X ↦ d v (x k)) :=
    (G.area v).meas.comp (measurable_pi_apply k)
  have h' (k l : Fin 4) : Measurable (fun x : Disc X ↦ matrix d x k l) := by
    by_cases hk : k = l
    · simp [hk, matrix]
    · simp only [matrix, if_neg hk]
      have e : Measurable (fun x : Disc X ↦ (x k, x l)) :=
        (measurable_pi_apply k).prodMk (measurable_pi_apply l)
      exact G.meas.comp e
  have attach {m : ℕ} {D : Disc X → Distances m} {u : Disc X → Fin m → ℝ}
      (hh : ∀ k l, Measurable (fun x ↦ D x k l))
      (hu : ∀ k, Measurable (fun x ↦ u x k)) (k l : Fin (m+1)) :
      Measurable (fun x ↦ attachVertex (D x) (u x) k l) := by
    cases k using Fin.cases <;> cases l using Fin.cases
    · exact measurable_const
    · exact hu _
    · exact hu _
    · exact hh _ _
  apply attach (D := fun x ↦ attachVertex (matrix d x) (d a ∘ x))
    (u := fun x ↦ Fin.cons 1 (d b ∘ x)) (attach (u := fun x ↦ d a ∘ x) h' (h a))
  intro k
  cases k using Fin.cases
  · exact measurable_const
  · exact h b _

theorem meas_theta (a b : X) (s : ℝ) : Measurable (theta d a b s) := by
  apply measurable_diameter
  intro i j
  have hr : Measurable (fun x : Chart X ↦ exp (point s x).1) :=
    (measurable_fst.comp (point_meas s)).exp
  have hf (k : Fin 6) : Measurable (fun x : Chart X ↦
      √(metricFactor (exp (point s x).1) (radii d a x.2 k))) :=
    (measurable_const.add ((hr.pow_const 2).mul
      (((radii_meas G a k).comp measurable_snd).pow_const 2))).sqrt
  by_cases hij : i = j
  · simp [hij, distances, chord]
  · simp only [distances, chord, if_neg hij]
    exact (hr.mul ((meas_anchor G a b i j).comp measurable_snd)).div ((hf i).mul (hf j))

theorem meas_log (a b : X) (s : ℝ) : Measurable (logSize d a b s) :=
  (meas_theta G a b s).log.neg.div measurable_const

variable [IsProbabilityMeasure μ] (H : Magnetic L (distances d a b) W A)
include H

theorem event_limit (hab : d a b = 1) (hm : ∀ n, Measurable (W n))
    {E : ℕ → Set (Chart X)} (he : ∀ n, MeasurableSet (E n))
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (test : ∀ᵐ p ∂base μ, p.1 ∈ Ioo (0:ℝ) 1 →
      ∀ᶠ n in atTop, (p ∈ E n ↔ p.1 < z)) :
    Tendsto (fun n ↦ probability (base μ) (density d a L W n) (E n)) atTop (𝓝 z) := by
  let f := fun n ↦ (E n).indicator (density d a L W n)
  have hmeas : ∀ n, AEStronglyMeasurable (f n) (base μ) :=
    fun n ↦ ((density_meas G hm n).indicator (he n)).aestronglyMeasurable
  have hdom : ∀ n, ∀ᵐ p ∂base μ, ‖f n p‖ ≤ bound d a b A p :=
    fun n ↦ (ae_bound G H n).mono fun p hp ↦
      (norm_indicator_le_norm_self (s := E n) _ _).trans hp
  have hlim : ∀ᵐ p ∂base μ, Tendsto (fun n ↦ f n p) atTop (𝓝 (window d a b z p)) := by
    filter_upwards [test, ae_limit G H] with p ht hp
    by_cases hi : p.1 ∈ Ioo (0:ℝ) 1
    · rw [window, indicator_of_mem hi, one_mul] at hp
      by_cases hu : p.1 < z
      · rw [window, indicator_of_mem (show p.1 ∈ Ioo (0:ℝ) z from ⟨hi.1,hu⟩), one_mul]
        refine hp.congr' ?_
        filter_upwards [ht hi] with n hn
        exact (indicator_of_mem (hn.mpr hu) _).symm
      · have hx : p.1 ∉ Ioo (0:ℝ) z := fun h ↦ hu h.2
        rw [window, indicator_of_notMem hx, zero_mul]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ht hi] with n hn
        exact (indicator_of_notMem (mt hn.mp hu) _).symm
    · have hx : p.1 ∉ Ioo (0:ℝ) z := fun h ↦ hi ⟨h.1,h.2.trans_le hz'⟩
      rw [window, indicator_of_notMem hx, zero_mul]
      rw [window, indicator_of_notMem hi, zero_mul] at hp
      refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hp
      · exact indicator_nonneg (fun q _ ↦ (density_pos H n q).le) _
      · by_cases h : p ∈ E n
        · exact (indicator_of_mem h _).le
        · exact (indicator_of_notMem h _).le.trans (density_pos H n p).le
  have h := tendsto_integral_of_dominated_convergence _ hmeas
    (bound_integrable G hab _) hdom hlim
  have j := joint G H hab hm
  have u := h.div j.mass j.mass_pos.ne'
  rw [window_mass hz, window_mass zero_le_one, one_mul,
    mul_div_cancel_right₀ _ (G.shape_mass_pos hab).ne'] at u
  simpa only [f, probability, integral_indicator (he _)] using u

end Laughlin.Tracer.Six

