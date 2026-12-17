import Laughlin.CapResponse

/-! # Unitary rotation along a great circle -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter
open scoped ComplexConjugate Topology

theorem meridian_unit {p : ℂ} (hp : ‖p‖ = 1) (u : ℝ) (z w : ℂ) :
    ‖(cos u:ℂ)*z + (-(sin u:ℂ) * conj p)*w‖^2 +
      ‖((sin u:ℂ) * p)*z + (cos u:ℂ)*w‖^2 = ‖z‖^2+‖w‖^2 := by
  have he : (cos u:ℂ)*z*conj (-(sin u:ℂ)*conj p*w) =
      -(((sin u:ℂ)*p)*z*conj ((cos u:ℂ)*w)) := by
    simp only [map_mul,map_neg,Complex.conj_ofReal,starRingEnd_self_apply]; ring
  simp only [Complex.sq_norm,Complex.normSq_add,he,Complex.neg_re,
    Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_conj,
    Complex.normSq_ofReal,show Complex.normSq p = 1 by rw [← Complex.sq_norm,hp,one_pow]]
  linear_combination (Complex.normSq z+Complex.normSq w)*Real.sin_sq_add_cos_sq u

variable {θ : ℝ → ℝ} {p : ℂ} (hp : ‖p‖ = 1) {t v : ℝ} (hd : HasDerivAt θ v t)

def meridian (hp : ‖p‖ = 1) (hd : HasDerivAt θ v t) : Rotor t where
  c₁ u := cos (θ u - θ t)
  c₂ u := -(sin (θ u - θ t):ℂ) * conj p
  c₃ u := (sin (θ u - θ t):ℂ) * p
  c₄ u := cos (θ u - θ t)
  id₁ := by simp
  id₂ := by simp
  id₃ := by simp
  id₄ := by simp
  d₁ := (hd.sub_const (θ t)).cos.ofReal_comp.differentiableAt
  d₂ := ((hd.sub_const (θ t)).sin.ofReal_comp.neg.mul_const _).differentiableAt
  d₃ := ((hd.sub_const (θ t)).sin.ofReal_comp.mul_const _).differentiableAt
  d₄ := (hd.sub_const (θ t)).cos.ofReal_comp.differentiableAt
  unitary u := meridian_unit hp _

theorem meridian_top (u : ℝ) :
    (meridian hp hd).first u (cos (θ t)) ((sin (θ t):ℂ)*p) = cos (θ u) := by
  have he : p*conj p = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,hp]; simp
  conv => rhs; rw [← sub_add_cancel (θ u) (θ t),cos_add]
  simp only [Rotor.first,meridian,Complex.ofReal_sub,Complex.ofReal_mul]
  linear_combination -(sin (θ u - θ t):ℂ)*sin (θ t)*he

theorem meridian_bottom (u : ℝ) :
    (meridian hp hd).last u (cos (θ t)) ((sin (θ t):ℂ)*p) = (sin (θ u):ℂ)*p := by
  conv => rhs; rw [← sub_add_cancel (θ u) (θ t),sin_add]
  simp only [Rotor.last,meridian,Complex.ofReal_add,Complex.ofReal_mul]
  ring

end Laughlin.Sphere
