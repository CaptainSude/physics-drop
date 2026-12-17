import Laughlin.Covariance

/-! # Spinor speed about a polar axis -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Complex Filter
open scoped Topology

def phase (u : ℝ) := Complex.exp ((u:ℂ)*I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_norm (u) : ‖phase u‖ = 1 := norm_exp_ofReal_mul_I u

theorem phase_arg {z : ℂ} (hz : ‖z‖ = 1) : phase z.arg = z := by
  simpa only [hz,ofReal_one,one_mul] using norm_mul_exp_arg_mul_I z

theorem phase_diff (w t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ phase (w*(u-t))) ((w:ℂ)*I) t := by
  have hd := ((((hasDerivAt_id' t).sub_const t).const_mul w).ofReal_comp.mul_const I).cexp
  simpa only [phase,sub_self,mul_zero,ofReal_zero,zero_mul,Complex.exp_zero,
    one_mul,mul_one] using hd

def axial (w t : ℝ) : Rotor t where
  c₁ _ := 1
  c₂ _ := 0
  c₃ _ := 0
  c₄ u := phase (w*(u-t))
  id₁ := rfl
  id₂ := rfl
  id₃ := rfl
  id₄ := by simp
  d₁ := differentiableAt_const _
  d₂ := differentiableAt_const _
  d₃ := differentiableAt_const _
  d₄ := (phase_diff w t).differentiableAt
  unitary u z s := by simp [phase_norm]

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

theorem axial_speed (B : Axes μ d R) (a x : X) (w t : ℝ) :
    (axial w t).speed B a x = |w| * d a x * height (d a x) := by
  have hd := (((phase_diff w t).mul_const (B.v a x)).mul_const (h d a x)).sub_const
    (h d a x * B.v a x)
  simp only [Rotor.speed,Rotor.last,Rotor.first,axial,one_mul,zero_mul,
    zero_add,add_zero,hd.deriv]
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,B.norm,Axes.h_norm,
    Complex.norm_real,Real.norm_eq_abs]

theorem axial_stationary (B : Axes μ d R) (a : X) (w t u : ℝ) :
    (axial w t).carries B a u a a := by
  simp [Rotor.carries,Rotor.last,axial]

theorem axial_motion {a : X} {x : ℝ → X} {w r : ℝ} {v : ℂ}
    (hd : ∀ u, d a (x u) = r) (hv : ∀ u, B.v a (x u) = phase (w*u)*v)
    (t u : ℝ) : (axial w t).carries B a u (x t) (x u) := by
  have he : phase (w*(u-t)) * phase (w*t) = phase (w*u) := by
    rw [phase,phase,phase,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    ring_nf
  simp only [Rotor.carries,Rotor.first,Rotor.last,axial,h,hd,hv,one_mul,zero_mul,
    zero_add,add_zero,← mul_assoc _ (phase (w*t)) v,he]
  ring

end Laughlin.Sphere
