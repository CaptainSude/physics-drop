import Laughlin.VacantBill

/-! # The two orthogonal mode amplitudes combine in quadrature -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {m n : ℕ} {p : Fin m → X} {K : ℝ} {T : Fields E B a k}
open Tracer
namespace Vacancy

theorem length (k : ℕ) (u v : Block k) (r s : ℂ)
    (hu : read u u = 1) (hv : read v v = 1) (hh : read u v = 0) :
    Laughlin.Spin.lengthSq k (r • u - s • v) = ‖r‖^2 + ‖s‖^2 := by
  have hi : read v u = 0 := by rw [hermitian,hh,map_zero]
  have hs (p : Block k) : (↑(Laughlin.Spin.lengthSq k p):ℂ) = read p p := by
    simp only [Laughlin.Spin.lengthSq,Complex.ofReal_sum,read,
      mul_comm (conj _) _,Complex.mul_conj,← Complex.sq_norm]
  have he (p : Block k) :
      read p (r • u - s • v) = r*read p u - s*read p v := by
    simp only [read,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
      sum_sub_distrib,mul_sum,mul_left_comm (conj _)]
  apply Complex.ofReal_injective
  rw [hs]
  have hf (p : Block k) :
      read (r • u - s • v) p = conj r*read u p - conj s*read v p := by
    rw [hermitian,he,map_sub,map_mul,map_mul,← hermitian,← hermitian]
  rw [hf,he,he,hu,hv,hh,hi]
  rw [mul_one,mul_zero,sub_zero,mul_zero,mul_one,zero_sub,mul_neg,sub_neg_eq_add,
    mul_comm (conj r),mul_comm (conj s),Complex.mul_conj,Complex.mul_conj,
    ← Complex.sq_norm,← Complex.sq_norm,Complex.ofReal_add]

theorem combine (B : Axes μ d R) (a y : X) (k : ℕ) (r s : ℂ) :
    Laughlin.Spin.lengthSq (k+2) (r • excited (k+2) (ray B a y) -
      s • ground (k+2) (ray B a y)) = ‖r‖^2 + ‖s‖^2 := by
  have hd : dot d B.v a y y = 1 := by
    obtain ⟨f,hf,_,he⟩ := B.transition a y
    rw [he,mul_comm (conj _),Complex.mul_conj,← Complex.sq_norm,hf]
    simp [dot,B.center_h]
  apply length
  · rw [exact_read,B.area.self,hd]
    simp
  · rw [ground_read,same,hd,one_pow]
  rw [hermitian,← norm_eq_zero,RCLike.norm_conj,one,B.area.self,mul_zero,zero_mul]

end Vacancy
end Laughlin.Transport.Orbital
