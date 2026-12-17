import Laughlin.HolomorphicForce
import Laughlin.RoundScreening

/-!
# A many-body Berry connection estimate

The error is proportional to the sum of the chart speeds and to √N.
One electron number and one set of constants work for all the paths,
hole positions and velocities permitted by the separation hypothesis.
-/
noncomputable section
namespace Laughlin.Chart
open MeasureTheory Complex Finset Tracer Tracer.Plasma Dynamics Sphere Transport
open scoped RealInnerProductSpace
variable {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {J : E →L[ℝ] E}
  {z v : Config m} {a b : ℝ → Config m} {t : ℝ} (S : Section V J n m)
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {C : Affine μ d} {r ε : ℝ}
  (U : Isometry C S) (G : SphereArea μ d)
  (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)

namespace Section

include U skew in
theorem connection_estimate (O : Pointed B C) (H : Observed B n (C.point ∘ z) r ε)
    (hz : Function.Injective z) (v : Config m) :
    |S.connection z v - modelConnection n z v| ≤
      3/2 * (∑ i, ‖v i‖) * (Real.sqrt n * ε) := by
  rw [S.connection_sum,model_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun i _ ↦ by
    have he := S.direction_force U skew O H hz i v
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
    linarith only [he]

variable {M : Dynamics.Motion E} {S : Section M.V M.J n m} (F : Dynamics.Frame M)

theorem connection_frame (hv : velocity a v t)
    (h : Aligned F (fun u ↦ S.vector (a u)) t) (hx : 0 < ‖S.vector (a t)‖^2) :
    S.connection (a t) v = F.berry t := by
  have he := imaginary_derivative F (S.differentiate hv) h hx
  rw [overlap,← mk_eq_add_mul_I] at he
  rw [connection,S.rate_eq hv]
  exact he

end Section
end Laughlin.Chart

namespace Laughlin.Transport
open Chart Tracer Sphere MeasureTheory Filter
open scoped Real RealInnerProductSpace

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m N : ℕ} {A : Fin m → X} {K u : ℝ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NeZero m]

theorem Systems.berry (H : Systems B m) {C : Affine μ d} (O : Pointed B C) :
    ∃ U c K : ℝ, 0 < U ∧ 0 < c ∧ 0 < K ∧
    ∀ᶠ N : ℕ in atTop, ∀ r, U ≤ r → 100*r ≤ √N →
    ∀ z : Chart.Config m, Apart (distance d N) (100*r) (C.point ∘ z) →
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {V : Submodule ℝ E} {J : E →L[ℝ] E} (S : Section V J N m),
      Chart.Isometry C S → (∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) →
      ∀ v : Chart.Config m, |S.connection z v - modelConnection N z v| ≤
        K * (∑ i, ‖v i‖) * √N * Real.exp (-c*r) := by
  obtain ⟨U,c,D,hu,hc,hd,h⟩ := H.screening
  refine ⟨U,c,3/2*D,hu,hc,by positivity,?_⟩
  filter_upwards [h] with N hN
  intro r hr hu' z hz E _ _ _ V J S W sk v
  have hi : Function.Injective z := by
    intro i j he
    by_contra hne
    have he' := hz i j hne
    simp [distance,he,B.area.self] at he'
    linarith
  exact (S.connection_estimate W sk O (hN r hr hu' _ hz) hi v).trans_eq (by ring)

end Laughlin.Transport
