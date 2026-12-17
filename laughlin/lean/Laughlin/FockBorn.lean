import Laughlin.FockCover

/-! # The three measured densities have one common normalization -/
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
open Chart
variable {C : Affine μ d} {u v : Pair} {g : Columns B a C} {L : Encoding T q}
  {s p' : ℂ} {w₀ w₁ : E}
open Tracer
variable {V : Submodule ℝ E} {D₀ : Grading T V n} {r : ℕ}
variable [IsProbabilityMeasure μ] {b : Config m}
namespace Vacuum
variable (W : Vacuum D₀ q) (Z : Exterior L) (G : Bulk T α)
include W Z G

theorem born (g : Columns B a C) (hq : q = flux (r+2) m)
    {w : E} (hw : w ∈ T.null) (hn : D₀.Q w = (↑(r+2:ℕ):ℝ) • w)
    (hu : ‖w‖ = 1) (hb : Function.Injective b)
    (hc : ∀ i, T.down (C.point (b i)) w = 0) (z t : ℂ) :
    ∃ c : ℝ,
    c * (∫ y, density b (C.coord ∘ y) ∂configMeasure μ (r+2)) = 1 ∧
    multiplicityOne (r+2) m * ‖T.down (C.point z) w‖^2 =
      (r+2:ℕ) * c * (∫ y, density b (Fin.cons z (C.coord ∘ y)) ∂configMeasure μ (r+1)) ∧
    multiplicityOne (r+2) m ^ 2 * ‖T.down (C.point t) (T.down (C.point z) w)‖^2 =
      (r+2:ℕ) * ((r+1:ℕ):ℝ) * c *
        (∫ y, density b (Fin.cons z (Fin.cons t (C.coord ∘ y))) ∂configMeasure μ r) := by
  have h := Z.constraints g G.forget hq hw hc W.phase
  obtain ⟨s,hs,_⟩ := point_line hb h.1 h.2
  have he (x : Config (r+2)) :
      weight L g W.f w x = Complex.normSq s * density b x := by
    rw [weight,density,hs,map_mul,mul_div_assoc,hq]
  have h₀ := W.norm_sq Z g G.forget hn
  have h₁ := W.one Z g G.forget hn z
  have h₂ := W.two Z g G.forget hn z t
  simp_rw [he,integral_const_mul] at h₀ h₁ h₂
  rw [hu,one_pow,← mul_assoc] at h₀
  have hm : multiplicityOne (r+2) m = (q:ℝ)+1 := by rw [multiplicityOne,hq]
  refine ⟨_,h₀,?_,?_⟩
  · rw [← h₁,hm,← mul_assoc,← step]
    ring
  rw [← h₂,hm,pow_two,mul_assoc,mul_assoc,← mul_assoc ((q:ℝ)+1) (units q r),← step]
  have ha := step q (r+1)
  linear_combination - (↑(r+1:ℕ):ℝ) * Complex.normSq s *
    (∫ y, density b (Fin.cons z (Fin.cons t (C.coord ∘ y))) ∂configMeasure μ r) * ha

end Vacuum
end Laughlin.Transport.Orbital
