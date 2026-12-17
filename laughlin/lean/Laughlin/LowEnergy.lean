import Laughlin.FilledResponse
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Testing against arbitrary low energy vectors

The smaller droplet can have many zero modes. There is no need
to estimate the derivative of its full spectral projection.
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

theorem Schwarz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Op E} (hA : Herm A) (nn : ∀ x, 0 ≤ ⟪x,A x⟫) (x y) :
    |⟪A x,y⟫| ≤ √⟪x,A x⟫*√⟪y,A y⟫ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (nn x),sq_sqrt (nn y)]
  have hp : ∀ t : ℝ, 0 ≤ ⟪x,A x⟫*(t*t) + (2*⟪A x,y⟫)*t + ⟪y,A y⟫ := by
    intro t
    have he := nn (t • x + y)
    rw [map_add,map_smul,inner_add_left,real_inner_smul_left,inner_add_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,hA x y,real_inner_comm (A x) y] at he
    linarith only [he]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

def charge (L s : ℝ) := √(price L s * budget L s)

theorem low_energy (P : Pool) (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ i in large P, ∀ y : i.lab.E,
      |⟪companion i s,y⟫| ≤ price P.L s * δ * ‖y‖ + charge P.L s * √⟪y,i.K s y⟫ := by
  filter_upwards [companion_filter P hs hδ] with i hi
  intro y
  let u := (i.shift s).filter hδ (companion i s)
  have he : δ • u - i.lab.U.J (i.K s u) = δ • companion i s :=
    (i.shift s).equation hδ _
  have hj : i.lab.U.J (i.K s u) = i.K s (i.lab.U.J u) :=
    DFunLike.congr_fun (i.shift s).commutes u
  have h0 : ‖u‖ ≤ price P.L s * δ := hi.1
  have h₁ : ‖i.K s u‖ ≤ δ*budget P.L s :=
    ((i.shift s).sizes hδ _).2.trans (mul_le_mul_of_nonneg_left hi.2 hδ.le)
  have h₂ : √⟪i.lab.U.J u,i.K s (i.lab.U.J u)⟫ ≤ δ*charge P.L s := by
    rw [← hj,i.lab.U.unitary,charge]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    apply (real_inner_le_norm ..).trans
    rw [mul_pow,sq_sqrt (mul_nonneg (price_pos _ hs).le (budget_nn ..))]
    exact (mul_le_mul h0 h₁ (norm_nonneg _) ((norm_nonneg _).trans h0)).trans_eq (by ring)
  apply le_of_mul_le_mul_left _ hδ
  rw [(show δ * |⟪companion i s,y⟫| =
    |⟪δ • companion i s,y⟫| by rw [real_inner_smul_left,abs_mul,abs_of_pos hδ])]
  rw [← he,hj,inner_sub_left,real_inner_smul_left]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos hδ,mul_add δ,← mul_assoc δ (charge ..)]
  exact add_le_add (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right h0 (norm_nonneg _))) hδ.le)
    ((Schwarz (A := i.K s) (i.shift s).hermitian (i.nn s) _ _).trans
      (mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _)))

end Laughlin.Droplet
