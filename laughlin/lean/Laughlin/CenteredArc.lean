import Laughlin.FlatRotation

/-! # The arc with the limiting mean angular momentum subtracted -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}
attribute [local instance] InnerProductSpace.complexToReal
variable {P : Pool} {D : Core n} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open Braid
variable {C : ChartSpace D s E} {a : ℝ}

def omega (s k) := frequency (correction G s) k * π
def offset (s t : ℝ) := phase (-correction G s * π * t)
def speedCoeff (s : ℝ) (k : ℕ) (t : ℝ) :=
  phase (omega s k*t) * ((omega s k:ℂ)*Complex.I)

theorem phase_derivative (s k t) : HasDerivAt (fun u ↦ phase (omega s k*u))
    (speedCoeff s k t) t := Sphere.phase_path _ _

theorem phase_split (s k t) : phase (omega s k*t) =
    offset s t * phase ((2*(k:ℝ))*π*t) := by
  rw [offset,← phase_add,omega,frequency]
  congr 1; ring

theorem halfturn (k : ℕ) : phase ((2*(k:ℝ))*π) = 1 := by
  rw [phase]
  convert Complex.exp_nat_mul_two_pi_mul_I k using 2
  push_cast; ring

namespace ChartSpace
variable (C : ChartSpace D s E)

def piece (k : ℕ) := s^k • C.column k
def arc (t : ℝ) := ∑ k ∈ range (n+1), phase (omega s k*t) • C.piece k
def speed (t : ℝ) := ∑ k ∈ range (n+1), speedCoeff s k t • C.piece k
def point (t) := ‖C.root‖⁻¹ • C.arc t
def tangent (t) := ‖C.root‖⁻¹ • C.speed t

theorem at_zero : C.arc 0 = C.root := by
  simp only [arc,mul_zero,phase_zero,one_smul,piece,root,state]

theorem at_one : C.arc 1 = offset s 1 • C.root := by
  rw [arc,root,state,smul_sum]
  apply sum_congr rfl
  intro k _
  rw [phase_split,mul_one,halfturn,mul_one,piece]

theorem arrive : C.point 1 = offset s 1 • C.point 0 := by
  rw [point,point,C.at_zero,C.at_one,smul_comm]

theorem derivative (t) : HasDerivAt C.point (C.tangent t) t := by
  have he : HasDerivAt C.arc (C.speed t) t :=
    HasDerivAt.fun_sum (fun k _ ↦ (phase_derivative s k t).smul_const (C.piece k))
  exact he.const_smul _

end ChartSpace

namespace Rotation
variable (R : Rotation C)
include R

theorem rotate (t) : C.arc t = offset s t • R.U t C.root := by
  rw [ChartSpace.arc,ChartSpace.root,state,map_sum,smul_sum]
  apply sum_congr rfl
  intro k hk
  rw [ChartSpace.piece,← Complex.coe_smul,map_smul,R.character (Nat.le_of_lt_succ (mem_range.mp hk)),
    phase_split,smul_smul,smul_smul,smul_smul]
  congr 1; ring

theorem transport (t) :
    C.speed t = π • ((Complex.I * offset s t) • R.U t C.velocity) := by
  rw [ChartSpace.speed,ChartSpace.velocity,angular,map_sum,smul_sum,smul_sum]
  apply sum_congr rfl
  intro k hk
  rw [ChartSpace.piece,← Complex.coe_smul,← Complex.coe_smul,← Complex.coe_smul,map_smul,
    R.character (Nat.le_of_lt_succ (mem_range.mp hk)),speedCoeff,phase_split,omega,
    smul_smul,smul_smul,smul_smul,smul_smul]
  congr 1; push_cast; ring

end Rotation
end Laughlin.Droplet
