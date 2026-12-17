import Laughlin.SpinFactor

/-! # A polynomial section valued in the electronic space -/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Tracer Sphere Finset Polynomial

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {m N : ℕ} {ℓ : ℝ} {o : X}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {Ω : Config X m → V}
variable {D : Panel d A i ℓ}

theorem Homogeneous.polynomial (U : Homogeneous B o N Ω) (F : Centered B o N D) :
    Nonempty (PolynomialFrame D N Ω) := by
  obtain ⟨T,hT⟩ := LinearMap.exists_leftInverse_of_injective U.value
    (LinearMap.ker_eq_bot.mpr U.faithful)
  let f := fun j (x : Config X N) ↦ (F.block x).coeff j
  have he (z) : U.value (D.read Ω z) = (metric N ℓ ‖z‖ : ℂ) •
      (∑ j ∈ range (N+1), z^j • f j) := by
    funext x
    simp only [Panel.read,map_smul,Pi.smul_apply,smul_eq_mul,U.formula,sum_apply]
    rw [F.evaluate,eval_eq_sum_range' (Nat.lt_succ_of_le (F.block_degree x))]
    exact congrArg (fun w ↦ (metric N ℓ ‖z‖ : ℂ) * w)
      (sum_congr rfl fun j _ ↦ mul_comm _ _)
  refine ⟨⟨fun j ↦ T (f j),fun z ↦ ?_⟩⟩
  have h := congrArg T (he z)
  rw [← LinearMap.comp_apply,hT,LinearMap.id_apply,map_smul,map_sum] at h
  simpa only [map_smul,poly] using h

def scaled (r : ℝ) (Ω : Config X m → V) (x) := (r:ℂ) • Ω x

omit [MeasurableSpace X] in
theorem PolynomialFrame.scale (F : PolynomialFrame D N Ω) (r : ℝ) :
    Nonempty (PolynomialFrame D N (scaled r Ω)) := by
  refine ⟨⟨fun j ↦ (r:ℂ) • F.v j,fun z ↦ ?_⟩⟩
  have he : D.read (scaled r Ω) z = (r:ℂ) • D.read Ω z := by
    rw [Panel.read,Panel.read,scaled,smul_comm]
  rw [he,F.expression,smul_comm (r:ℂ)]
  congr 1
  unfold poly
  rw [smul_sum]
  exact sum_congr rfl fun j _ ↦ smul_comm _ _ _

omit [MeasurableSpace X] in
theorem scaled_norm {r : ℝ} (hr : 0 < r) (Ω : Config X m → V) (x) :
    ‖scaled r Ω x‖ = r * ‖Ω x‖ := by
  rw [scaled,norm_smul,Complex.norm_of_nonneg hr.le]

end Laughlin.Motion
