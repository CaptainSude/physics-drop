import Laughlin.CutReference

/-! # The reference apparatus at every distinct configuration -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Chart Transport
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {N : ℕ} {K : ℝ} {A : Fin m → X}
open Transport.Assembly
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
variable {B} (D₀ : Regular B) (g : BulkGap)

include D₀ in
theorem reference (hn : g.threshold + 2 ≤ n) (hm : m ≤ n) (hd : Different d A) :
    Nonempty (Reference μ d (n+2) Orbital.Vacancy.constant A
      (compression B o (flux (n+2) m) (by unfold flux; omega) A)) := by
  have hg : ∀ᵐ c ∂μ, ∀ i, d (A i) c < 1 := ae_all_iff.mpr fun i ↦ off_pole B (A i)
  obtain ⟨c,hp⟩ := hg.exists
  let x := (Orbital.chart D₀ c).coord ∘ A
  have he : (Orbital.chart D₀ c).point ∘ x = A :=
    funext fun i ↦ Orbital.projective D₀ c (A i) (by rw [B.area.symm]; exact hp i)
  have hx : Function.Injective x := by
    intro i j hij
    by_contra hne
    have ha := hd i j hne
    rw [← he,Function.comp_apply,Function.comp_apply,hij,B.area.self] at ha
    exact lt_irrefl _ ha
  have h : g.threshold + 2 ≤ n+2 := by omega
  let S := sample D₀ c (n+2) m (g.high h m) (g.present h m)
  have H := S.single (Occupied.adapted D₀ c _ _ (g.high h m) (g.present h m) (g.preceding h m))
  let F := (S.medium.fixed_stage S.occupied H x (by omega) (by omega) hx).data.apparatus
  have hf := flux_value (g.high h m)
  suffices ∀ q, flux (n+2) m = q → ∀ hq : m ≤ q,
      Nonempty (Reference μ d (n+2) Orbital.Vacancy.constant A (compression B o q hq A)) from
    this _ rfl _
  intro q hq hs
  have h₂ : 2*m ≤ q := by rw [← hq]; unfold flux; omega
  rw [← he] at hd ⊢
  have ht := hf.trans hq
  clear hq
  subst q
  refine from_apparatus B o (by omega) (by omega) hd c F ?_ ?_
  · exact Occupied.energy B c _
  exact fun i w ↦ down_apply B c _ _ w

end Laughlin.Occupied.Cut
