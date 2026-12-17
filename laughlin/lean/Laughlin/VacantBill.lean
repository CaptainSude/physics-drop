import Laughlin.VacantMean

/-! # Exact contribution of the two highest modes -/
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

def value (B : Axes μ d R) (a : X) (k : ℕ) (x y : X) (j : Bool) :=
  Label.car B a k (atPoint false j y) (atPoint true false x)

theorem diagonal (B : Axes μ d R) (a x : X) (k : ℕ) : value B a k x x false = 1 := by
  have he : inner (ray B a x) (ray B a x) = 1 := by
    simp only [inner,mul_comm (conj _) _,Complex.mul_conj,← Complex.sq_norm,
      ← Complex.ofReal_add]
    exact_mod_cast B.unitSpin a x
  simp [value,Label.car,Label.overlap,atPoint,mode,ground_read,he]

theorem sum (B : Axes μ d R) (a x y : X) (k : ℕ) :
    ‖value B a k x y false‖^2 + ‖value B a k x y true‖^2 = bill B k x y := by
  have ht (j : Bool) : ‖value B a k x y j‖ =
      ‖read (ground (k+2) (ray B a x)) (mode (k+2) (ray B a y) j)‖ := by
    simp only [value,Label.car,Label.overlap,atPoint,Bool.false_eq_true,↓reduceIte,
      map_one,one_mul,RCLike.norm_conj]
    rw [hermitian,RCLike.norm_conj]
    rfl
  rw [ht,ht]
  simp only [mode,Bool.false_eq_true,↓reduceIte,top,one,bill,Split.field,norm_mul,
    norm_pow,B.norm,Axes.h_norm,pow_zero,one_mul,pow_one,Nat.sub_zero,show k+2-1=k+1 by omega]
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  ring

end Vacancy
end Laughlin.Transport.Orbital
