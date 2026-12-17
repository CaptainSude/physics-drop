import Laughlin.ProbeLimits

/-!
# Identification of the angular modes in rescaled coordinates

The matrix data below specify ordinary monomial coordinates of a
number sector, with the kinetic term read by the relative-degree-one
projector and the potential term by coherent evaluation.
-/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob
variable {P : Pool} {x y f g : Vector P} {a b s t δ ε : ℝ} {i : Site P} {n N k j : ℕ}

structure Core (n : ℕ) where
  sheets : Set (Sheet n)
  slots : ∀ k, slot n k ∈ sheets

namespace Site
variable (i : Site P)

def rescaled (A : Sheet i.n) (z : Config i.n) :=
  A.eval ((√(flux i.N 2:ℝ) : ℂ) • z)

structure Print (D : Core i.n) where
  ket : Sheet i.n → i.lab.E
  chart : ∀ A ∈ D.sheets, A.fits (flux i.N 2) →
    ket A ∈ i.lower.space ∧ i.lower.eval (ket A) = i.rescaled A
  metric : ∀ A ∈ D.sheets, A.fits (flux i.N 2) → ∀ B ∈ D.sheets, B.fits (flux i.N 2) →
    ⟪ket A,ket B⟫ = (globe i.N).mass A B
  hamiltonian : ∀ s : ℝ, 0 < s → ∀ A ∈ D.sheets, A.fits (flux i.N 2) →
    ∀ B ∈ D.sheets, B.fits (flux i.N 2) →
    ⟪ket A,i.K s (ket B)⟫ = (globe i.N).energy s A B

theorem spherical_mass :
    √(denominator i.n (globe i.N).w) = √(flux i.N 2:ℝ) ^ (Rim.level 2 i.n) * i.lower.R := by
  have he := (table 2 i.n).square i.lower i.lab.layers.moments i.lab.radial (cap_le i.below)
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (by positivity) i.lower.pos.le)).mp
  apply Eq.symm
  rw [mul_pow,← pow_mul,Nat.mul_comm _ 2,pow_mul,sq_sqrt (by positivity),he,
    show (globe i.N).w = Jets.wt (flux i.N 2) (flux i.N 2) from rfl,denominator]
  rw [(table 2 i.n).sum_eq (Subset.refl _) (cap_le i.below)]
  symm
  apply sq_sqrt
  rw [← he]
  positivity

theorem spherical_scale (hk : k ≤ i.n) :
    i.lower.R * (globe i.N).factor i.n k * √(flux i.N 2:ℝ)^(Rim.level 2 i.n - 2*k)
      = length i.N ^ k := by
  have hq : 0 < (flux i.N 2:ℝ) := Nat.cast_pos.mpr (show 0 < flux i.N 2 from i.flux_pos)
  have he : 2*k + (Rim.level 2 i.n - 2*k) = Rim.level 2 i.n := by rw [level_two]; omega
  have hh : ((flux i.N 2:ℝ)^k)*√(flux i.N 2:ℝ)^(Rim.level 2 i.n - 2*k) =
      √(flux i.N 2:ℝ)^(Rim.level 2 i.n) := by
    conv_rhs => rw [← he,pow_add,pow_mul,sq_sqrt hq.le]
  rw [Scale.factor,i.spherical_mass,show (globe i.N).t = (flux i.N 2:ℝ)*length i.N from rfl,
    mul_pow]
  have hp := i.lower.pos
  field_simp
  linear_combination (length i.N)^k * hh

end Site
end Laughlin.Droplet
