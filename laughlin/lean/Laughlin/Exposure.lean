import Laughlin.Fiber
import Laughlin.SphereFamily

/-! # Obtaining a snapshot, including the Berry derivative -/
noncomputable section
namespace Laughlin.Transport.Fiber
open Chart MeasureTheory Sphere Tracer.Plasma Dynamics Braid
open scoped RealInnerProductSpace Real
attribute [local instance] Snapshot.measX Snapshot.measΘ Snapshot.finA Snapshot.finB Snapshot.zeroA Snapshot.zeroB
attribute [local instance] Fiber.finA Fiber.finB Fiber.zeroA Fiber.zeroB
variable {E X Θ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {C : Affine μ d}
  {K t ℓ r D : ℝ} {n : ℕ} {z v : ℝ → Config 2} {A : Motion E} {S : Section A.V A.J (n+2) 2}
  {H : Op E} {O : ℂ → Op E}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b : ℝ}
  (Y : Fiber B C A S H O (z t) K t) (F : Frame A) (U : Chart.Isometry C S)
  (hC : Pointed B C) (track : Track r b z v) (Q : Design 2)
  (hq : 12*Q.β ≤ clearance r b) (hc : 24*r ≤ Q.C)
  (hk : 1 ≤ K) (h : active K Q.a 2 √(n+2:ℕ))

def stage : Setup Y.P B (Real.exp (-logRadius (n+2)))
    (Q.radius √(n+2:ℕ) (Real.exp (-logRadius (n+2)))) (Q.a*√(n+2:ℕ))
    (scale hk Q.a Q.C 2 √(n+2:ℕ)) :=
  Y.body.setup Q hk (units_at n) (units_at n).scale.le
    (track.separated C B.area t Q hq (units_at n)) h

def probes : Components C (Y.stage track Q hq hk h).marked.surface ν (z t) (v t) :=
  Classical.choice (hC.components _ (track.tilt_speed t Q hc (units_at n) hk))

def snapshot : Snapshot E (n+2) 2 (scale hk Q.a Q.C 2 √(n+2:ℕ)) (z t) (v t) where
  α := Y.α
  β := Y.β
  K := K
  L := Y.P.lab (Q.a*√(n+2:ℕ))
  loc := (Y.stage track Q hq hk h).locality
  positions := Y.positions
  X := X
  Θ := Θ
  V := volumeN μ (n+2)
  ν := ν
  G := (Y.stage track Q hq hk h).marked.surface
  volume := rfl
  P := (Y.stage track Q hq hk h).gas
  C := (Y.stage track Q hq hk h).circles
  tangent := (Y.probes hC track Q hq hc hk h).tangent U B.area (by omega)
    (marginal_rho B.area _ (n+1)) F (track.derivative t) (track.distinct t) rfl

theorem connection (e : Aligned F (fun t ↦ S.vector (z t)) t) :
    F.berry t = (Y.snapshot F U hC track Q hq hc hk h).tangent.berry :=
  (Y.probes hC track Q hq hc hk h).connection (P := (Y.stage track Q hq hk h).gas)
    U B.area (by omega) (marginal_rho B.area _ (n+1)) F
    (track.derivative _) (track.distinct _) rfl e

end Laughlin.Transport.Fiber
