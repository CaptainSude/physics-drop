import Laughlin.Trial

/-!
# Exact form on the electronic line

A scalar multiplier times the holomorphic electron section is represented
in unit spinors. Its derivative at the chart center sees no contribution
from the metric denominator. We prove equality of the kinetic energies,
and vanishing of the pin term almost everywhere for a line state.
-/
noncomputable section
namespace Laughlin.Motion
open Tracer MeasureTheory Finset Complex

def metric (N : ℕ) (ℓ t : ℝ) := (Real.sqrt (1+(ℓ*t)^2))⁻¹ ^ N

theorem metric_unit (N ℓ) : metric N ℓ 0 = 1 := by simp [metric]

theorem metric_flat (N ℓ) : HasDerivAt (metric N ℓ) 0 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ 1+(ℓ*t)^2) 0 0 := by
    simpa using ((((hasDerivAt_id (0:ℝ)).const_mul ℓ).fun_pow 2).const_add 1)
  have h' := (h.sqrt (by simp)).inv (by simp)
  unfold metric
  simpa [Pi.inv_def] using h'.fun_pow N

variable {N m : ℕ} {ℓ : ℝ} {f : ℂ → ℂ} {z : ℂ}

/-- Values of the scalar multiplier in two coordinate directions,
including the spinor denominator in the holomorphic frame. -/
structure ScalarJet (N : ℕ) (ℓ : ℝ) (f : ℂ → ℂ) (z : ℂ) where
  r : ℝ → ℂ
  s : ℝ → ℂ
  a : ℂ
  b : ℂ
  dr : HasDerivAt r a 0
  ds : HasDerivAt s b 0
  x : ∀ t : ℝ, f t = metric N ℓ t * r t
  y : ∀ t : ℝ, f ((t:ℂ)*I) = metric N ℓ t * s t
  norm : ‖z‖ = ‖(a+I*b)/(2*ℓ)‖

theorem ScalarJet.derivatives (S : ScalarJet N ℓ f z) :
    HasDerivAt (fun t : ℝ ↦ f t) S.a 0 ∧ HasDerivAt (fun t : ℝ ↦ f ((t:ℂ)*I)) S.b 0 := by
  have h := (metric_flat N ℓ).ofReal_comp
  constructor
  · simp_rw [S.x]
    simpa [metric_unit,Pi.mul_def] using h.mul S.dr
  simp_rw [S.y]
  simpa [metric_unit,Pi.mul_def] using h.mul S.ds

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {A : Config X m} {W : Config X m → ℝ}
  {u w x : V} {K R g M U E : ℝ}

omit [MeasurableSpace X] in
theorem point_identity (hN : 1 ≤ N) (hl : 0 < ℓ) (F : Decomposition d A N ℓ W x u w)
    (S : ScalarJet N ℓ F.f z) : ‖u‖^2 = W A * ‖z‖^2 := by
  rw [line_derivative hN hl F.projected S.derivatives.1 S.derivatives.2,
    norm_smul,mul_pow,F.chart.center,S.norm,mul_comm]

omit [MeasurableSpace X] [IsScalarTower ℝ ℂ V] in
theorem zero_normal (F : Decomposition d A N ℓ W x u w) (hz : ∀ z, F.χ z = 0)
    (hl : 0 < ℓ) : w = 0 := by
  have hx : F.remainder.a = 0 := F.remainder.x.unique
    (by simp_rw [hz]; exact hasDerivAt_const _ _)
  have hy : F.remainder.b = 0 := F.remainder.y.unique
    (by simp_rw [hz]; exact hasDerivAt_const _ _)
  have h := F.remainder.metric
  rw [hx,hy,smul_zero,zero_add,eq_comm,smul_eq_zero] at h
  exact h.resolve_left (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hl.ne'))

def lineForm (μ : Measure X) (W : Config X m → ℝ) (df : Config X m → Fin m → ℂ) :=
  ∫ A, W A * norms (df A) ∂configMeasure μ m

attribute [local instance] Trial.normed Trial.inner Trial.real Trial.tower
attribute [local instance] Jets.Electrons.normed Jets.Electrons.inner Jets.Electrons.finite Jets.Electrons.out Jets.Electrons.outSpace

namespace Trial
variable (T : Trial μ d N ℓ K R g W M U E)

def Aligned (df : Config X m → Fin m → ℂ) :=
  ∀ A i, ∃ F : Decomposition d A N ℓ W (T.F.χ A) (T.F.u A i) (T.F.w A i),
    Nonempty (ScalarJet N ℓ F.f (df A i))

def Pure :=
  (∀ A, T.F.χ A = 0) ∧ ∀ A i, ∃ F : Decomposition d A N ℓ W (T.F.χ A) (T.F.u A i) (T.F.w A i),
    ∀ z, F.χ z = 0

theorem aligned {df} (hN : 1 ≤ N) (hl : 0 < ℓ) (h : T.Aligned df) : U = lineForm μ W df := by
  apply T.projected.trans
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro A
  dsimp only [norms]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  obtain ⟨F,⟨S⟩⟩ := h A i
  exact point_identity hN hl F S

theorem exact_restriction [IsProbabilityMeasure μ] (G : SphereArea μ d) (hm : 1 ≤ m)
    (hl : 0 < ℓ) (h : T.Pure) : E = U := by
  have hz (A i) : T.F.w A i = 0 := by
    obtain ⟨F,hF⟩ := h.2 A i
    exact zero_normal F hF hl
  have hp : ∫ x, T.p x ∂configMeasure μ m = 0 := by
    have ha : ∀ᵐ x ∂configMeasure μ m, Positive (matrix d x) := by
      cases m with
      | zero => omega
      | succ n => exact G.toGeometry.ae_regular n
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with x hx
    have H := (T.electrons.readout x hx).some.zero
    exact H.mpr (by simp [h.1])
  have he : T.F.total = T.F.projected := by
    have hw : T.F.w = 0 := funext fun A ↦ funext fun i ↦ hz A i
    simp [Field.total,Field.projected,hw]
  exact T.total.trans (by rw [hp,mul_zero,add_zero,he,T.projected.symm])

end Trial
end Laughlin.Motion

