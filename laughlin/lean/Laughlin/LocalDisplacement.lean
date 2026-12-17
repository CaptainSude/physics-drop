import Laughlin.DisplacedHamiltonian

/-! # Displacement of both pins in a common Fock space -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob
variable {P : Pool} {x y f g : Vector P} {a b s t δ ε : ℝ} {i : Site P} {n N k j : ℕ}

namespace Site
variable (i : Site P)

def c := input i.lab.layers.modes
def V (s) := move (flux i.N 2) (length i.N) i.c s
def K (s) := hamiltonian i.lab.S + i.V s
def Z (s) := kernel i.lab.B (flux i.N 2) (length i.N) i.c s
def down (s e) := ray (flux i.N 2) (length i.N) i.c s e

theorem flux_pos : 1 ≤ flux i.N 2 := by unfold flux; omega

theorem shift (s) : Perturb i.lab.U (i.V s) :=
  move_perturb i.lab.U i.flux_pos _ _ i.lab.layers.modes.comm

theorem formula (s) :
    i.K s = i.lab.B + gram (i.down s 1) + gram (i.down s (-1)) :=
  point_id i.lab.layers.modes i.lab.sectors.generator _

theorem form (s) (x : i.lab.E) :
    ⟪x,i.K s x⟫ = ⟪x,i.lab.B x⟫ + (‖i.down s 1 x‖^2 + ‖i.down s (-1) x‖^2) := by
  rw [i.formula,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_right,
    inner_add_right,gram_square,gram_square,add_assoc]

theorem bulk (x : i.lab.E) : 0 ≤ ⟪x,i.lab.B x⟫ := by
  obtain ⟨m⟩ := i.lab.matchJet 0
  rw [← m.bulk]; positivity

theorem nn (s) (x : i.lab.E) : 0 ≤ ⟪x,i.K s x⟫ := by
  rw [i.form]; exact add_nonneg (i.bulk _) (by positivity)

theorem null (hs : 0 ≤ s) (x : i.lab.E) (hx : x ∈ i.Z s) : i.K s x = 0 := by
  obtain ⟨hb,h₀,h₁⟩ := membership.mp hx
  have hd {e : ℝ} (he : e^2 = 1) : i.down s e x = 0 := by
    rw [down,ray_parity i.c i.flux_pos (length_pos i.pos).le hs he,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,h₀,h₁,smul_zero,smul_zero,add_zero]
  rw [i.formula,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,hb,gram,gram,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    hd (by norm_num : (1:ℝ)^2 = 1),hd (by norm_num : (-1:ℝ)^2 = 1)]
  simp

theorem coercive (hs : 0 < s) (x : i.lab.E) :
    defect (i.Z s) x ^ 2 ≤ P.L^2/radiusCost s * ⟪x,i.K s x⟫ := by
  apply (i.lab.gap s x).trans
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [le_div_iff₀' (radius_pos hs),Split.form,i.form,mul_add]
  exact add_le_add (mul_le_of_le_one_left (i.bulk _) (min_le_left ..)) (penalty i.pos hs i.c x)

end Site

end Laughlin.Droplet
