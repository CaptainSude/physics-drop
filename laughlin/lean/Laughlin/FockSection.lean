import Laughlin.FockCreation

/-! # Realizing the Laughlin vector in the common exterior power -/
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
variable [IsProbabilityMeasure μ] (D : Regular B)
namespace Vacuum
variable (W : Vacuum D₀ q) (G : FreeFlow T α) (Z : Exterior L)
open Interpolation

theorem raise (r : ℕ) (f : Config r → ℂ) (hf : f ∈ W.readings G Z (north D a) r)
    (s : ℂ) :
    insertElectron f (fun t ↦ (1 + s*t)^q) ∈ W.readings G Z (north D a) (r+1) := by
  obtain ⟨w,hw,hj,he⟩ := hf
  let t := conj s
  let x := project B a t
  let c := ((normFactor t:ℂ)⁻¹)^q
  have hn : c ≠ 0 := pow_ne_zero _ (inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (Stereo.positive _).ne'))
  have heq : Encoding.reproducer q t = c • (fun b ↦ (1 + s*b)^q) := by
    funext b
    rw [Encoding.reproducer,Pi.smul_apply,smul_eq_mul,show conj t = s from starRingEnd_self_apply _]
  have hi : T.J (T.up x w) = T.up x (T.J w) :=
    congrArg (fun A : Op E ↦ A w) (T.complex (atPoint true false x))
  have hu : insertElectron f (Encoding.reproducer q t) ∈ W.readings G Z (north D a) (r+1) := by
    refine ⟨T.up x w,?_,?_,fun y ↦ ?_⟩
    · rw [Nat.cast_succ]
      exact D₀.inc hw false x
    · rw [hi,Nat.cast_succ]
      exact D₀.inc hj false x
    rw [← show evaluate L (north D a) W.f w = f from funext he]
    exact W.expansion D Z hw t y
  rw [heq,map_smul] at hu
  simpa only [inv_smul_smul₀ hn] using
    (W.readings G Z (north D a) (r+1)).smul_mem c⁻¹ hu

include G Z in
theorem section_exists (h : W.initial) (hq : flux n m ≤ q) (p : Config m) :
    ∃ w : V, ∀ y : Config n, evaluate L (north D a) W.f w y = wave p y := by
  have he := complete (W.readings G Z (north D a)) (W.start G Z _ h)
    (W.raise D G Z) p (fun _ ↦ hq)
  obtain ⟨w,hw,_,hh⟩ := he
  exact ⟨⟨w,(D₀.sector _).mpr hw⟩,hh⟩

end Vacuum
end Laughlin.Transport.Orbital
