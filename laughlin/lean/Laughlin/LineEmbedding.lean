import Laughlin.SmoothField
import Laughlin.GroundState

/-!
# The isometry defined by the unit electronic vector

We supply the pointwise formula for multiplication and compute its
adjoint on smooth states. Both scalar and vector spaces are allowed
to be fixed permutation sectors.
-/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Tracer Calculus Weighted Forms
open scoped InnerProductSpace

variable {X L H : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {n k : ℕ} {N : ℕ → ℕ} {K R g : ℝ}
  {A : Calculus μ d (n+1) L} {F : Plasma.Family μ d N (n+1)}
  {P : Form H (Config X (n+1) → V)} {J : Identification L H}
  {Ψ Ω : Config X (n+1) → V} {f : Config X (n+1) → ℂ}

def unitVector (Ω : Config X (n+1) → V) (x) := ((‖Ω x‖:ℂ)⁻¹) • Ω x

structure Coordinates (A : Calculus μ d (n+1) L) (Ω : Config X (n+1) → V)
    (P : Form H (Config X (n+1) → V)) (J : Identification L H) where
  read : H → Config X (n+1) → V
  inner : ∀ u v, ⟪u,v⟫_ℝ =
    ∫ x, (⟪read u x,read v x⟫_ℂ).re ∂configMeasure μ (n+1)
  sub : ∀ u v, read (u-v) =ᵐ[configMeasure μ (n+1)] read u - read v
  test : ∀ {a}, P.good a → read (P.state a) =ᵐ[configMeasure μ (n+1)] a
  up : ∀ f, ∀ᵐ x ∂configMeasure μ (n+1), read (J.up f) x = A.ι f x • unitVector Ω x

namespace Coordinates
variable (C : Coordinates A Ω P J)
local notation "σ" => configMeasure μ (n+1)

omit [IsProbabilityMeasure μ] [IsScalarTower ℝ ℂ V] [NormedSpace ℝ V] in
theorem length (x : H) : ‖x‖^2 = ∫ y, ‖C.read x y‖^2 ∂σ := by
  rw [← real_inner_self_eq_norm_sq,C.inner]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have h : ⟪C.read x y,C.read x y⟫_ℂ = ((‖C.read x y‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _
  dsimp only
  rw [h,Complex.ofReal_re]

omit [IsProbabilityMeasure μ] [IsScalarTower ℝ ℂ V] [NormedSpace ℝ V] in
theorem ext {u v : H} (he : C.read u =ᵐ[σ] C.read v) : u = v := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [C.length]
  apply integral_eq_zero_of_ae
  filter_upwards [C.sub u v,he] with x h h'
  simp [h,Pi.sub_apply,h']

variable (scale : ∀ x, ‖Ω x‖^2 = F.W k x)
include scale

omit [IsScalarTower ℝ ℂ V] [NormedSpace ℝ V] [InnerProductSpace ℂ V] in
theorem ne (x) : Ω x ≠ 0 :=
  norm_ne_zero_iff.mp (fun h ↦ (F.positive k x).ne' (by rw [← scale x,h]; norm_num))

omit [IsScalarTower ℝ ℂ V] [NormedSpace ℝ V] in
theorem image (hf : A.smooth.test f) :
    C.read (J.up (A.embed F k f)) =ᵐ[σ] line Ω f := by
  filter_upwards [C.up (A.embed F k f),finite_embedded hf F k] with x hx hf'
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ne scale x))
  rw [hx,hf',liftFn,← scale,Real.sqrt_sq (norm_nonneg _),unitVector,line,← mul_smul,
    mul_comm _ (f x),mul_assoc,mul_inv_cancel₀ hn,mul_one]

omit [IsScalarTower ℝ ℂ V] [NormedSpace ℝ V] in
theorem residual_value (hu : P.good Ψ) (hf : A.smooth.test (ratio Ω Ψ)) :
    C.read (P.state Ψ - J.up (A.embed F k (ratio Ω Ψ))) =ᵐ[σ] residual Ω Ψ := by
  filter_upwards [C.sub _ _,C.test hu,C.image scale hf] with x h h' h''
  rw [h,Pi.sub_apply,h',h'']
  rfl

include C
omit [IsScalarTower ℝ ℂ V] [NormedSpace ℝ V] in
theorem adjoint (hu : P.good Ψ) (hf : A.smooth.test (ratio Ω Ψ)) :
    J.down (P.state Ψ) = A.embed F k (ratio Ω Ψ) := by
  apply ext_inner_left ℝ
  intro v
  rw [real_inner_comm,← J.adj,real_inner_comm _ v,← J.up.inner_map_map (A.embed F k _) v,
    ← sub_eq_zero,← inner_sub_left,real_inner_comm,C.inner]
  apply integral_eq_zero_of_ae
  filter_upwards [C.residual_value scale hu hf,C.up v] with x hx hv
  rw [hx,hv,unitVector,inner_smul_left,inner_smul_left,orthogonal_ratio (ne scale x)]
  simp

omit [IsScalarTower ℝ ℂ V] [NormedSpace ℝ V] in
theorem mass (hu : P.good Ψ) (hf : A.smooth.test (ratio Ω Ψ)) :
    ‖P.state Ψ - J.up (A.embed F k (ratio Ω Ψ))‖^2 =
      ∫ x, density (residual Ω Ψ) x ∂σ := by
  rw [C.length]
  exact integral_congr_ae ((C.residual_value scale hu hf).mono fun _ h ↦ by dsimp only; rw [h]; rfl)

end Coordinates
end Laughlin.Motion
