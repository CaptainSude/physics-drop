import Laughlin.PluralSector

/-! # The explicit wave and the orthogonal projection on its complex span -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Chart
variable {p : Config m} {P : Columns (q+1)}
variable {B} (D₀ : Regular B)
  {w : Space (k+2+1)} {v : Space (k+2+1)}
open Transport
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def Line (N q : ℕ) (p : Config m) : Prop :=
  ∃ (w : Space (q+1)) (a : ℝ), 0 < a ∧ ‖w‖ = 1 ∧ w ∈ sector _ N ∧
    (∀ y, (a:ℂ) * chart q N w y = wave p y) ∧ energyAt (sites p) q w = 0 ∧
    ∀ v ∈ sector _ N, (zero (sites p) q).starProjection v = inner ℂ w v • w

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem complex_projection (x y : Space n) :
    inner ℝ x y • x + inner ℝ (Complex.I • x) y • (Complex.I • x) =
      inner ℂ x y • x := by
  rw [scalar (inner ℂ x y),J_apply,real_inner,real_inner,inner_smul_left,Complex.conj_I]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  simp

include o D₀ in
theorem ground (he : k+2 = flux n m) (p : Config m) :
    Line n (k+2) p := by
  obtain ⟨S,hm,ha,hi,a,hp,hs⟩ := charge_sector o D₀ he p
  refine ⟨S.w,a,hp,S.unit,hm ▸ S.mem,?_,(zero_iff _).mpr S.ground,?_⟩
  · intro y
    have ha' := congrFun S.at_w y
    rw [ha,hs,LinearMap.smul_apply,Pi.smul_apply,Complex.real_smul] at ha'
    exact ha'
  intro v hv
  rw [S.projection (hm.symm ▸ hv),Jets.NumberSector.project,hi,complex_projection]

end Laughlin.Occupied.Cut
