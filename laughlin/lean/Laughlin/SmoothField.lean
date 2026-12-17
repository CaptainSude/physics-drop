import Laughlin.Monopole
import Laughlin.Insertion

/-!
# Deriving the smooth splitting used in the form estimate

Start with one smooth section and its pointwise inner product with
the polynomial section. The square gradient, kinetic energy and
perpendicular mass are computed in the same frame.
-/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Tracer
variable {X : Type*} {d : X → X → ℝ} {m N : ℕ} {ℓ : ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {W : Config X m → ℝ}
  {Ω Ψ : Config X m → V} {f : Config X m → ℂ}
variable [MeasurableSpace X] {μ : Measure X} [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {test : (Config X m → V) → Prop}

structure Adapted (M : Monopole μ d N ℓ test) (Ω : Config X m → V)
    (W : Config X m → ℝ) (Ψ : Config X m → V) (df : Config X m → Fin m → ℂ) where
  hl : 0 < ℓ
  scale : ∀ x, ‖Ω x‖^2 = W x
  nonzero : ∀ x, Ω x ≠ 0
  polyAt : ∀ x i, PolynomialFrame (M.C x i) N Ω
  good : test Ψ
  product : test (line Ω (ratio Ω Ψ))
  smooth : ∀ x i, Simple (M.C x i) (ratio Ω Ψ) (df x i)

namespace Adapted
variable {M : Monopole μ d N ℓ test} {df : Config X m → Fin m → ℂ}
  (D : Adapted M Ω W Ψ df)
include D

omit [IsScalarTower ℝ ℂ V] in
theorem off : test (residual Ω Ψ) := M.sub D.good D.product

def scalar (x i) := (scalar_coefficient N (D.smooth x i)).some

def split (x i) := (D.polyAt x i).split D.hl D.scale D.nonzero
  ((M.G (line Ω (ratio Ω Ψ)) x).jet (M.read D.product x i))
  ((M.G (residual Ω Ψ) x).jet (M.read D.off x i)) (D.scalar x i)

omit [IsScalarTower ℝ ℂ V] in
theorem dirs (x) : M.dir (line Ω (ratio Ω Ψ)) x + M.dir (residual Ω Ψ) x = M.dir Ψ x :=
  (M.plus_sub D.hl D.good D.product x).symm

def field : Field μ d m N ℓ W V where
  χ := residual Ω Ψ
  u := M.dir (line Ω (ratio Ω Ψ))
  w := M.dir (residual Ω Ψ)
  g := M.sqgrad (residual Ω Ψ)
  split x i := ⟨D.split x i⟩
  nn x := (M.G (residual Ω Ψ) x).length_nn
  mass_int := M.mass D.off
  grad_int := M.kinetic D.off
  line_int := M.plus D.product
  chi_int := M.plus D.off
  total_int := by
    simp only [D.dirs]
    exact M.plus D.good
  magnetic := M.identity D.off

theorem cost : D.field.total = M.cost Ψ := by
  change (∫ x, norms (M.dir (line Ω (ratio Ω Ψ)) x + M.dir (residual Ω Ψ) x) ∂configMeasure μ m) = _
  simp only [D.dirs,M.shifted D.good]

variable {K R g : ℝ} {p : Config X m → V → ℝ}
  (B : Interaction μ d N K R ℓ Ω p)
  (hi : Integrable (fun x ↦ p x (Ψ x)) (configMeasure μ m))
  {S E : ℝ} (mass : S = ∫ x, density (residual Ω Ψ) x ∂configMeasure μ m)
  (total : E = M.cost Ψ + g * ∫ x, p x (Ψ x) ∂configMeasure μ m)

def trial : Trial μ d N ℓ K R g W S D.field.projected E where
  V := V
  F := D.field
  p x := p x (Ψ x)
  nn x := B.nn x _
  int := hi
  electrons := B.observe D.nonzero Ψ
  v := current (residual Ω Ψ) (M.G (residual Ω Ψ)) M.a M.b
  divergence := M.tubes D.off
  mass := mass
  projected := rfl
  total := total.trans (by rw [D.cost])

theorem aligned : (D.trial B hi mass total).Aligned df :=
  fun x i ↦ ⟨D.split x i,⟨D.scalar x i⟩⟩

theorem pure (h : residual Ω Ψ = 0) : (D.trial B hi mass total).Pure := by
  constructor
  · intro x
    exact congrFun h x
  intro x i
  refine ⟨D.split x i,fun z ↦ ?_⟩
  change (M.C x i).read (residual Ω Ψ) z = 0
  simp [Panel.read,h]

end Adapted
end Laughlin.Motion
