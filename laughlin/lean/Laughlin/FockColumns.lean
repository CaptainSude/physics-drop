import Laughlin.FockTangent

/-! # Tensor evaluation and its derivative in the exterior representation -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {m n : ℕ} {p : Fin m → X} {K : ℝ} {T : Fields E B a k}
open Chart
variable {C : Affine μ d} {u v : Pair} {g : Columns B a C} {L : Encoding T q}
  {s p' : ℂ} {w₀ w₁ : E}

/-- The remaining representation identities used on general columns are
complex linearity in the state and the exclusion principle. -/
structure Exterior (L : Encoding T q) : Prop where
  complex : ∀ u, T.J * L.c u = L.c u * T.J
  nil : ∀ u, L.c u * L.c u = 0

namespace Encoding
variable (L : Encoding T q) (g : Columns B a C)

def col (z : ℂ) := L.c (ground q (change g.u g.v z))
def slope (z : ℂ) := L.c (coefficient q (change g.u g.v z) g.v 1)

omit [FiniteDimensional ℝ E] in
theorem lower (x : X) : L.c (excited q (ray B a x)) = T.lower x := by
  simpa only [atPoint,mode,one_smul,Fields.lower] using
    L.act (atPoint false true x) rfl

omit [FiniteDimensional ℝ E] in
theorem shifted (x : X) (s : ℂ) (w : E) :
    L.c (s • ground q (ray B a x)) w = s.re • T.down x w + s.im • T.J (T.down x w) := by
  rw [L.scale,L.down]

omit [FiniteDimensional ℝ E] in
theorem killed {w : E} (h : T.down (C.point z) w = 0) : L.col g z w = 0 := by
  obtain ⟨s,_,hs⟩ := g.lift z
  rw [col,hs,rescale,L.shifted,h,map_zero,smul_zero,smul_zero,add_zero]

omit [FiniteDimensional ℝ E] in
theorem slope_killed (x : X) (s : ℂ) (v : Pair) (w : E)
    (hh : T.down x w = 0) (hl : T.lower x w = 0) :
    L.c (coefficient q (s • ray B a x) v 1) w = 0 := by
  have hq : 0 < q := by have := L.degree; omega
  obtain ⟨p,t,ht⟩ := decompose B a x v
  have he : (∑ i : Fin q, word (slot (ray B a x) i)) =
      (↑(√q):ℂ) • excited q (ray B a x) := by
    funext σ
    rw [Pi.smul_apply,smul_eq_mul,excited,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity))]
    rw [sum_apply]
  have hz : L.c ((p*q) • ground q (ray B a x) +
      coefficient q (ray B a x) (t • mate (ray B a x)) 1) w = 0 := by
    rw [map_add,ContinuousLinearMap.add_apply,L.shifted,singleton,he,smul_smul,
      L.scale,L.lower,hl,hh]
    simp
  rw [ht,tangent_decomp,L.scale,hz]
  simp

end Encoding
end Laughlin.Transport.Orbital
