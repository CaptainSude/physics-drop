import Laughlin.LineEmbedding

/-!
# Smooth representatives of the full microscopic quadratic form

P is the resolvent form on the full space of magnetic sections.
Its test vectors are represented by smooth sections. J is the pointwise
isometry from scalar amplitudes. The electronic model and the smooth
calculus are common to all tests and are specified separately.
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

/-- Closure properties of smooth sections in a fixed exchange sector.
A symmetric section can multiply a scalar of either parity. -/
structure SmoothOperations (A : Calculus μ d (n+1) L)
    (test : (Config X (n+1) → V) → Prop) where
  symmetric : (Config X (n+1) → V) → Prop
  multiply : ∀ {u}, symmetric u → ∀ {f}, A.smooth.test f → test (line u f)
  contract : ∀ {u}, symmetric u → ∀ {v}, test v → A.smooth.test (fun x ↦ ⟪u x,v x⟫_ℂ)
  divide : ∀ {u}, symmetric u → (∀ x, u x ≠ 0) → ∀ {f}, A.smooth.test f →
    A.smooth.test (fun x ↦ f x / (‖u x‖^2:ℝ))

structure Microscopic (A : Calculus μ d (n+1) L) (b : ℕ) (ℓ K R g : ℝ)
    (W : Config X (n+1) → ℝ) (P : Form H (Config X (n+1) → V))
    (J : Identification L H) where
  M : Monopole μ d b ℓ P.good
  smooth : SmoothOperations A P.good
  scalar : ∀ {f}, A.smooth.test f → ∀ x i, Simple (M.C x i) f (A.S.d f x i)
  Ω : Config X (n+1) → V
  wave : smooth.symmetric Ω
  holomorphic : ∀ x i, PolynomialFrame (M.C x i) b Ω
  scale : ∀ x, ‖Ω x‖^2 = W x
  coordinates : Coordinates A Ω P J
  p : Config X (n+1) → V → ℝ
  interaction : Interaction μ d b K R ℓ Ω p
  integrable : ∀ {u}, P.good u → Integrable (fun x ↦ p x (u x)) (configMeasure μ (n+1))
  energy : ∀ {u}, P.good u → P.energy u =
    M.cost u + g * ∫ x, p x (u x) ∂configMeasure μ (n+1)

namespace Microscopic
variable (D : Microscopic A (N k) (Real.exp (-F.L k)) K R g (F.W k) P J)

omit [IsScalarTower ℝ ℂ V] in
theorem smooth_ratio (hu : P.good Ψ) : A.smooth.test (ratio D.Ω Ψ) :=
  D.smooth.divide D.wave (Coordinates.ne D.scale) (D.smooth.contract D.wave hu)

def adapted (hu : P.good Ψ) :
    Adapted D.M D.Ω (F.W k) Ψ (A.S.d (ratio D.Ω Ψ)) where
  hl := Real.exp_pos _
  scale := D.scale
  nonzero := Coordinates.ne D.scale
  polyAt := D.holomorphic
  good := hu
  product := D.smooth.multiply D.wave (D.smooth_ratio hu)
  smooth := D.scalar (D.smooth_ratio hu)

include D

theorem splitAt : A.AtSize (H := fun _ ↦ H) (α := fun _ ↦ Config X (n+1) → V)
    F k K R g P J := by
  constructor
  · intro f hf
    have hu := D.smooth.multiply D.wave hf
    have he := ratio_line (Coordinates.ne D.scale) f
    have hz : residual D.Ω (line D.Ω f) = 0 := by rw [residual,he,sub_self]
    have hm : 0 = ∫ x, density (residual D.Ω (line D.Ω f)) x ∂configMeasure μ (n+1) := by
      simp [hz,density]
    let Z := D.adapted hu
    refine ⟨_,hu,D.coordinates.ext ((D.coordinates.test hu).trans
      (D.coordinates.image D.scale hf).symm),_,Z.trial D.interaction (D.integrable hu) hm (D.energy hu),
      ?_,Z.pure _ _ _ _ hz⟩
    conv => arg 2; rw [← he]
    exact Z.aligned _ _ _ _
  intro u hu
  have hf := D.smooth_ratio hu
  let Z := D.adapted hu
  have hm := D.coordinates.mass D.scale hu hf
  exact ⟨_,hf,D.coordinates.adjoint D.scale hu hf,_,
    Z.trial D.interaction (D.integrable hu) hm (D.energy hu),Z.aligned _ _ _ _⟩

end Microscopic
end Laughlin.Motion
