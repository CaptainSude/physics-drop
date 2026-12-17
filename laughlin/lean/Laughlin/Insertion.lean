import Laughlin.SectorCoordinates

/-!
# One electronic model for all smooth tracer states at a given size

The wavefunction coordinate U is fixed at each configuration before
the tracer state is selected. Both the energy and the off-line mass
are computed in this coordinate.
-/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Jets Tracer

variable {X : Type*} {d : X → X → ℝ} {m N : ℕ} {ℓ : ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {W : Config X m → ℝ}
  {Ω Ψ : Config X m → V} {f : Config X m → ℂ}
variable [MeasurableSpace X] {μ : Measure X} [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : E →ₗ[ℝ] Y}
  {K R : ℝ} {p : Config X m → V → ℝ}

structure Insertion (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (A : Config X m)
    (T : E →ₗ[ℝ] Y) (ω : V) (p : V → ℝ) where
  H : Type
  Z : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  [finite : FiniteDimensional ℝ H]
  [out : NormedAddCommGroup Z]
  [outSpace : NormedSpace ℝ Z]
  L : Lift μ m T H Z
  ordinary : Ordinary d N A L
  sector : NumberSector L.zeroSpace N m
  map : NumberMap sector ω
  energy : ∀ v, p v = ordinary.energy (map.U v)

attribute [local instance] Insertion.normed Insertion.inner Insertion.finite
  Insertion.out Insertion.outSpace

def Insertion.slice (B : Insertion μ d N A T (Ω A) (p A))
    (hΩ : Ω A ≠ 0) (Ψ : Config X m → V) :
    Slice μ d N A T (‖residual Ω Ψ A‖^2) (p A (Ψ A)) where
  H := B.H
  Z := B.Z
  L := B.L
  ordinary := B.ordinary
  sector := B.sector
  u := B.map.U (Ψ A)
  number := B.map.sector _
  off := B.map.off hΩ Ψ
  potential := B.energy _

structure Interaction (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (K R ℓ : ℝ)
    (Ω : Config X m → V) (p : Config X m → V → ℝ) where
  E : Type
  Y : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [out : NormedAddCommGroup Y]
  [outSpace : NormedSpace ℝ Y]
  D : Config X m → E →ₗ[ℝ] Y
  bundle : Bundle μ d N K R ℓ D
  large : 2 ≤ N
  flux : 2*m ≤ Chart.flux N m
  nn : ∀ A v, 0 ≤ p A v
  point : ∀ A, Positive (matrix d A) → Nonempty (Insertion μ d N A (D A) (Ω A) (p A))

attribute [local instance] Interaction.normed Interaction.inner Interaction.finite
  Interaction.out Interaction.outSpace

def Interaction.observe (B : Interaction μ d N K R ℓ Ω p)
    (hΩ : ∀ x, Ω x ≠ 0) (Ψ : Config X m → V) :
    Electrons μ d N K R ℓ m (fun A ↦ ‖residual Ω Ψ A‖^2) (fun A ↦ p A (Ψ A)) where
  E := B.E
  Y := B.Y
  D := B.D
  bundle := B.bundle
  large := B.large
  flux := B.flux
  readout A h := ⟨(B.point A h).some.slice (p := p) (hΩ A) Ψ⟩

end Laughlin.Motion
