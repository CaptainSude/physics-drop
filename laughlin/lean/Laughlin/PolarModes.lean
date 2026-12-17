import Laughlin.PolarOrbit

/-! # The angular fields occur in the actual local algebra -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Transport.Orbital Sphere MeasureTheory
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {o : X} {s : ℝ} {c z : ℂ}
variable {α : Type} [Fintype α] [Zero α]
  {H : Space (q+1) → ℝ} {F : Submodule ℝ (Space (q+1))}
  {S : Resolution α H F} {U : Flow S} {σ : Measure ℂ}
  {K : ℝ} {N : ℕ} {O : Orbitals U (Label X) X K}

structure Fields (O : Orbitals U (Label X) X K) (B : Axes μ d R) (o : X) (N : ℕ) : Prop where
  basis : O.f = operator B o q
  center : O.center = Label.point
  metric : ∀ x y, O.d x y = √N*d x y

namespace Fields
variable [IsProbabilityMeasure ν] (G : Fields O B o N)
include G

theorem polar (b : Bool) : Rim.Polar O o N q (letter q b) := by
  intro s hs z c hz hc
  have hunit : ‖(√(1-s):ℂ)‖^2 + ‖z*(√s:ℂ)‖^2 = 1 := by
    rw [norm_mul,hz,one_mul,Complex.norm_of_nonneg (sqrt_nonneg _),
      Complex.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hs.1,sq_sqrt (sub_nonneg.mpr hs.2),
      sub_add_cancel]
  obtain ⟨p,hp⟩ := B.full o _ _ hunit
  have hl := hp.level
  obtain ⟨u,hu,hw,hv⟩ := hp
  have he : orbit s z = u • Transport.Orbital.ray B o p := by
    funext a
    cases a
    · exact hw
    exact hv
  have h : ‖c*u^q‖ = 1 := by rw [norm_mul,norm_pow,hc,hu,one_pow,one_mul]
  refine ⟨⟨p,false,b,_,h⟩,?_,?_⟩
  · rw [G.basis,value,sample _ _ hs z c,he,curve_smul,smul_smul]
  rw [G.center,G.metric]
  rw [norm_mul,hz,one_mul,Complex.norm_of_nonneg (sqrt_nonneg _)] at hl
  exact congrArg (√N * ·) hl

def modes (hj : U.J = Occupied.J _) : Rim.Modes O o N q where
  b := letter q true
  c := letter q false
  up := G.polar true
  down := G.polar false
  adj j h x y := by
    let i := (⟨j,Nat.lt_succ_of_le h⟩ : Fin (q+1))
    rw [up i,down i]
    change inner ℝ x (put i y) = inner ℝ (erase i x) y
    rw [real_inner,real_inner,adj]
  comm j h x := by
    let i := (⟨j,Nat.lt_succ_of_le h⟩ : Fin (q+1))
    rw [down i,hj]
    exact (erase i).map_smul Complex.I x
  unit j h := weak (⟨j,Nat.lt_succ_of_le h⟩ : Fin (q+1))

end Fields
end Laughlin.Occupied.Polar
