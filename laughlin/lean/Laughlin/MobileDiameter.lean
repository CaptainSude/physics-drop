import Laughlin.LinkGap
import Laughlin.MobileStatistics

/-! # The three diameter regimes for the untruncated bosonic ground state -/
noncomputable section
namespace Laughlin.Statistics
open Chart MeasureTheory Filter Tracer Real Occupied Occupied.Mobile Occupied.Globe
open scoped Topology
variable {m n : ℕ} {t : ℕ → ℝ}
local notation "μ" => configMeasure law
local notation "d" => Globe.chord
variable (ht : ∀ᶠ n in atTop, 0 < t n)
include ht

theorem diffuse (hm : m+1 < 6) {x : ∀ n, SectionSpace n (m+1)}
    (hx : ∀ᶠ n in atTop, Mobile.ground (t n) (x n)) :
    Integrable (fun a ↦ weight (matrix d a)) (μ (m+1)) ∧
    0 < (∫ a, weight (matrix d a) ∂μ (m+1)) ∧
    Tendsto (fun n ↦ ∫ a, |density (x n) a -
      Tracer.normalized (μ (m+1)) (fun y ↦ weight (matrix d y)) a| ∂μ (m+1)) atTop (𝓝 0) := by
  obtain ⟨Θ,mΘ,ν,hν,R,-⟩ := Globe.realize
  obtain ⟨hi,hp,h₀⟩ := (systems (round.regular R) Source.bulk (m+1)).diffuse hm
  refine ⟨hi,hp,h₀.congr' ?_⟩
  filter_upwards [mobile_density ht hx] with n he
  apply integral_congr_ae
  filter_upwards [he] with a ha
  rw [ha]

theorem six {x : ∀ n, SectionSpace n 6} (hx : ∀ᶠ n in atTop, Mobile.ground (t n) (x n)) :
    CriticalLaw law d (fun n : ℕ ↦ log (n:ℝ)/2) (fun n ↦ density (x n)) := by
  obtain ⟨Θ,mΘ,ν,hν,R,-⟩ := Globe.realize
  have h₀ := (systems (round.regular R) Source.bulk 6).six (round.regular R)
  have he := mobile_events ht hx
  exact ⟨fun z ↦ (h₀.uniform z).congr' (he.mono fun _ e ↦ (e _).symm),
    fun ε hε ↦ (h₀.collapse ε hε).congr' (he.mono fun _ e ↦ (e _).symm),
    fun M ↦ (h₀.escape M).congr' (he.mono fun _ e ↦ (e _).symm)⟩

theorem concentration (hm : 6 < m+1) {x : ∀ n, SectionSpace n (m+1)}
    (hx : ∀ᶠ n in atTop, Mobile.ground (t n) (x n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (∀ M : ℝ, 1 ≤ M →
        probability (μ (m+1)) (density (x n)) {a | M/√n < Tracer.size d a} ≤
          C * M^((2:ℝ)-↑(m+1)/3)) ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 →
        probability (μ (m+1)) (density (x n)) {a | Tracer.size d a < b/√n} ≤
          C * b^(2*m)) := by
  obtain ⟨Θ,mΘ,ν,hν,R,-⟩ := Globe.realize
  obtain ⟨C,hC,h₀⟩ := (systems (round.regular R) Source.bulk (m+1)).concentrated hm
  refine ⟨C,hC,?_⟩
  filter_upwards [mobile_events ht hx,h₀] with n he hn
  simp only [he]
  exact hn

end Laughlin.Statistics
