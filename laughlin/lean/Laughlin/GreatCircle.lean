import Laughlin.Meridian

/-! # Uniform speed and the parametric description of geodesics -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter
open scoped ComplexConjugate Topology
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

def ray (B : Axes μ d R) (a : X) (p : ℂ) (θ : ℝ) (x : X) :=
  represents B a x (cos θ) ((sin θ:ℂ)*p)

variable {p : ℂ} (hp : ‖p‖ = 1) {a : X} {θ : ℝ → ℝ} {t v : ℝ} (hd : HasDerivAt θ v t)

theorem meridian_speed (B : Axes μ d R) (a x : X) :
    (meridian hp hd).speed B a x ≤ |v| := by
  let z := h d a x
  let w := B.v a x
  have he : (fun u ↦ (meridian hp hd).last u z w * z - (meridian hp hd).first u z w * w) =
      fun u ↦ (sin (θ u - θ t):ℂ) * (p*z^2+conj p*w^2) := by
    funext u; simp only [Rotor.last,Rotor.first,meridian]; ring
  have hs : HasDerivAt (fun u ↦ (sin (θ u - θ t):ℂ)) (v:ℂ) t := by
    simpa using (hd.sub_const (θ t)).sin.ofReal_comp
  change ‖deriv (fun u ↦ (meridian hp hd).last u z w * z -
    (meridian hp hd).first u z w * w) t‖ ≤ _
  rw [he,(hs.mul_const _).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_of_le_one_right (abs_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,RCLike.norm_conj,hp,one_mul,one_mul]
  exact (B.unitSpin _ _).le

theorem meridian_motion {f : ℝ → X} (hf : ∀ u, ray B a p (θ u) (f u)) (u : ℝ) :
    (meridian hp hd).carries B a u (f t) (f u) :=
  (meridian hp hd).move (hf t) (hf u) (meridian_top hp hd u) (meridian_bottom hp hd u)

theorem ray.home (B : Axes μ d R) (a : X) (p : ℂ) : ray B a p 0 a := by
  simpa only [ray,cos_zero,sin_zero,Complex.ofReal_one,Complex.ofReal_zero,
    zero_mul,B.center_h,B.center] using represents.atPoint B a a

theorem Full.point (H : Full B) (a : X) (u : ℝ) (h : ‖p‖ = 1) :
    ∃ x, ray B a p u x := by
  apply H
  rw [norm_mul,h,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,add_comm,sin_sq_add_cos_sq]

theorem Full.path (H : Full B) {b : X} (h : ‖p‖ = 1)
    (h₀ : θ 0 = 0) (h₁ : ray B a p (θ 1) b) :
    ∃ f : ℝ → X, f 0 = a ∧ f 1 = b ∧ ∀ u, ray B a p (θ u) (f u) := by
  have he (u : ℝ) : ∃ x, (u = 0 → x = a) ∧ (u = 1 → x = b) ∧ ray B a p (θ u) x := by
    by_cases h0 : u = 0
    · exact ⟨a,by simp [h0,h₀,ray.home]⟩
    by_cases h1 : u = 1
    · exact ⟨b,by simp [h1,h₁]⟩
    obtain ⟨x,hx⟩ := H.point a (θ u) h
    exact ⟨x,fun he ↦ (h0 he).elim,fun he ↦ (h1 he).elim,hx⟩
  choose f hf hg ht using he
  exact ⟨f,hf 0 rfl,hg 1 rfl,ht⟩

end Laughlin.Sphere
