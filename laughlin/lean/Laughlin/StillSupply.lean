import Laughlin.StillBody
import Laughlin.StandardSystem
import Laughlin.SphereFamily

/-! # Uniform spherical systems at all sufficiently large fluxes -/
noncomputable section
namespace Laughlin.Occupied
open Transport Transport.Orbital Chart MeasureTheory Sphere Filter Real
open scoped Topology
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {N m q : ℕ} {n : ℕ} (D : Regular B) (g : BulkGap)
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
open Transport.Assembly

include D in
theorem supply (hn : g.threshold + 2 ≤ n) (hm : m ≤ n) : Supply B n m Vacancy.constant := by
  intro A hd
  have hg : ∀ᵐ o ∂μ, ∀ i, d (A i) o < 1 := ae_all_iff.mpr fun i ↦ off_pole B (A i)
  obtain ⟨o,hp⟩ := hg.exists
  let x := (Orbital.chart D o).coord ∘ A
  have he : (Orbital.chart D o).point ∘ x = A :=
    funext fun i ↦ projective D o (A i) (by rw [B.area.symm]; exact hp i)
  have hx : Function.Injective x := by
    intro i j hij
    by_contra hne
    have ha := hd i j hne
    rw [← he,Function.comp_apply,Function.comp_apply,hij,B.area.self] at ha
    exact (lt_irrefl _ ha)
  have h : g.threshold + 2 ≤ n+2 := by omega
  let S := sample D o (n+2) m (g.high h m) (g.present h m)
  have H := S.single (adapted D o _ _ (g.high h m) (g.present h m) (g.preceding h m))
  rw [← he]
  exact ⟨S.medium.specimen S.occupied H x (by omega) (by omega) hx⟩

include D g in
theorem systems (m : ℕ) : Systems B m := by
  refine ⟨B.full,Vacancy.constant,Vacancy.positive,?_⟩
  filter_upwards [eventually_ge_atTop (g.threshold + 2),eventually_ge_atTop m] with n hn hm
  exact supply D g hn hm

end Laughlin.Occupied
