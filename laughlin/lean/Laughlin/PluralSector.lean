import Laughlin.PluralNumber
import Laughlin.PluralCharacter
import Laughlin.JetLine

/-! # The normalized section and the two real directions of the complex line -/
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

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem perp (x : Space q) : inner ℝ x (Complex.I • x) = 0 := by
  rw [real_inner,inner_smul_right,inner_self_eq_norm_sq_to_K]
  change (Complex.I * (‖x‖:ℂ)^2).re = 0
  rw [← Complex.ofReal_pow]
  rw [Complex.mul_re,Complex.I_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]

include o D₀ in
theorem charge_sector (he : k+2 = flux n m) (p : Config m) :
    ∃ S : Jets.NumberSector (zero (sites p) (k+2)) n m,
      S.space = sector _ n ∧ S.a = p ∧ S.iw = Complex.I • S.w ∧
      ∃ a : ℝ, 0 < a ∧ S.chart = a • chart _ n := by
  obtain ⟨u,hu,hp⟩ := wave_exists o D₀ he p
  have hn := norm_pos_iff.mpr (nonvanishing hp)
  let x := ‖u‖⁻¹ • u
  have hm : x ∈ sector _ n := (sector _ _).smul_mem _ hu
  have hx : ‖x‖ = 1 := by
    unfold x
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne']
  have ha : (‖u‖ • chart _ n) x = wave p := by
    change ‖u‖ • chart _ n (‖u‖⁻¹ • u) = _
    rw [map_smul,smul_inv_smul₀ hn.ne',hp]
  refine ⟨{
    space := sector _ n
    chart := ‖u‖ • chart _ n
    injective := fun _ hi _ hj hh ↦ injective o D₀ hi hj (smul_right_injective _ hn.ne' hh)
    a := p
    constraints := fun _ h ↦ scaled_iff o D₀ he h hn.ne'
    number := fun _ ↦ number_projection _
    w := x
    iw := Complex.I • x
    mem := hm
    imem := charge hm _
    at_w := ha
    at_iw := fun y ↦ ?_
    unit := hx
    iunit := by rw [norm_smul,hx,Complex.norm_I,one_mul]
    ortho := perp _
    complex := fun h ↦ neutral h _
  },rfl,rfl,rfl,_,hn,rfl⟩
  rw [← ha,LinearMap.smul_apply,LinearMap.smul_apply,Pi.smul_apply,Pi.smul_apply,
    chart_scale,Complex.real_smul,Complex.real_smul,mul_left_comm]

end Laughlin.Occupied.Cut
