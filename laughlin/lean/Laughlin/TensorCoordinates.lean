import Laughlin.TensorBasis

/-! # Coordinates in a spinor basis and its orthogonal mate -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
variable {u v : Pair} {p : ℂ} {j : ℕ}

theorem orthogonal (B : Axes μ d R) (a x y : X) :
    ray B a y = dot d B.v a x y • ray B a x + wedge d B.v a y x • mate (ray B a x) := by
  have hd : dot d B.v a x x = 1 := by
    obtain ⟨f,hf,_,he⟩ := B.transition a x
    rw [he,mul_comm (conj _),Complex.mul_conj,← Complex.sq_norm,hf]
    simp [dot,B.center_h]
  unfold dot at hd
  funext b
  cases b <;> simp only [ray,mate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Bool.false_eq_true,↓reduceIte,dot,wedge]
  · linear_combination -(h d a y)*hd
  rw [show conj (h d a x) = h d a x from Complex.conj_ofReal _]
  linear_combination -(B.v a y)*hd

theorem point (hy : B.v x y = z * h d x y) :
    h d x y = (Chart.first z:ℂ) := by
  have he := B.unitSpin x y
  rw [hy,norm_mul,mul_pow,Axes.h_norm,← one_add_mul,Complex.sq_norm] at he
  unfold h
  congr 1
  apply (sq_eq_sq₀ (height_nn _) (inv_nonneg.mpr (Chart.liftRadius_pos z).le)).mp
  rw [inv_pow,Chart.liftRadius_sq]
  exact (eq_inv_of_mul_eq_one_right he)

theorem at_change (B : Axes μ d R) (a x : X) :
    ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ (y : X) (z : ℂ), B.v x y = z * h d x y →
      ∃ u : ℂ, ‖u‖ = 1 ∧ ray B a y =
        (u * Chart.first z) • change (ray B a x) (p • mate (ray B a x)) z := by
  obtain ⟨f,hf,hw,hd⟩ := B.transition a x
  have hp : conj (f x) ≠ 0 := norm_pos_iff.mp (by rw [RCLike.norm_conj,hf]; norm_num)
  refine ⟨f x/conj (f x),by rw [norm_div,RCLike.norm_conj,hf,div_one],?_⟩
  intro y z he
  refine ⟨conj (f x)*f y,by rw [norm_mul,RCLike.norm_conj,hf,hf,one_mul],?_⟩
  have hg := hw y x
  have ht := hd x y
  simp only [wedge,dot,B.center_h,B.center,mul_one,one_mul,mul_zero,sub_zero,
    map_zero,zero_mul,add_zero] at hg ht
  rw [orthogonal B a x y,show dot d B.v a x y = _ from ht,show wedge d B.v a y x = _ from hg,he,
    point he]
  funext b
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,change]
  field_simp
  ring

end Laughlin.Transport.Orbital
