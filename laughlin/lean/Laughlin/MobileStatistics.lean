import Laughlin.MobileGround

/-! # Mobile tracers at any positive coupling -/
noncomputable section
namespace Laughlin.Statistics
open Chart MeasureTheory Filter Tracer Real Occupied Occupied.Mobile Occupied.Globe
open scoped Topology
variable {m n : ℕ} {t : ℕ → ℝ}
local notation "μ" => configMeasure law
local notation "d" => Globe.chord

theorem mobile (h : 2 ≤ flux n m) (t : ℝ) (ht : 0 < t) :
    Mobile.Result n m t := by
  obtain ⟨Θ,mΘ,ν,hν,R,-⟩ := Globe.realize
  exact Mobile.result R h ht

theorem mobile_later (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t → Mobile.Result n m t := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact mobile (by unfold flux; omega)

theorem mobile_exists (m : ℕ)
    (ht : ∀ᶠ n in atTop, 0 < t n) :
    ∃ x : ∀ n, SectionSpace n m, ∀ᶠ n in atTop, Mobile.ground (t n) (x n) := by
  classical
  have he (n) : ∃ x : SectionSpace n m,
      (Mobile.Result n m (t n) → Mobile.ground (t n) x) := by
    by_cases hh : Mobile.Result n m (t n)
    · obtain ⟨x,_,hx,_⟩ := hh.2.1
      exact ⟨x,fun _ ↦ hx⟩
    exact ⟨0,fun h' ↦ (hh h').elim⟩
  choose x hx using he
  exact ⟨x,(ht.and (mobile_later m)).mono fun n hn ↦ hx n (hn.2 (t n) hn.1)⟩

variable (ht : ∀ᶠ n in atTop, 0 < t n)
  {x : ∀ n, SectionSpace n m} (hx : ∀ᶠ n in atTop, Mobile.ground (t n) (x n))
include ht hx

theorem mobile_density : ∀ᶠ n in atTop, density (x n) =ᵐ[μ m]
    Tracer.normalized (μ m) (Plasma.Z law d n) := by
  filter_upwards [mobile_later m,ht,hx] with n h₀ h₁ h₂
  exact ((h₀ _ h₁).2.2 _ h₂).2

theorem mobile_events : ∀ᶠ n in atTop, ∀ E,
    probability (μ m) (density (x n)) E = probability (μ m) (Plasma.Z law d n) E := by
  filter_upwards [mobile_density ht hx,hx] with n he hh
  intro E
  rw [probability,Mobile.total,hh.2,one_pow,div_one]
  refine (integral_congr_ae (ae_restrict_of_ae he)).trans ?_
  exact integral_div _ _

end Laughlin.Statistics
