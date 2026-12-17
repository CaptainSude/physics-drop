import Laughlin.PrintedColumns

/-! # Exact matrix elements of the lower sector -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob
variable {P : Pool} {x y f g : Vector P} {a b s t δ ε : ℝ} {i : Site P} {n N k j : ℕ}

namespace Site.Print
variable {D : Core i.n} (T : i.Print D) {A : Sheet i.n}
include T

theorem mode (hk : k ≤ i.n) : i.base k =
    (globe i.N).factor i.n k • T.ket (slot i.n k) := by
  obtain ⟨hv,he⟩ := T.chart _ (D.slots k) (Sheet.slot_fits i.below _)
  apply i.lower.faithful (i.low.mem k) (i.lower.space.smul_mem _ hv)
  funext z
  apply smul_right_injective ℂ i.lower.pos.ne'
  dsimp only
  rw [i.low.read,map_smul,Pi.smul_apply,he,rescaled,Sheet.slot_eval,pure_part,smul_smul,
    Complex.real_smul,Complex.real_smul,← mul_assoc,← Complex.ofReal_pow,← Complex.ofReal_mul,
    i.spherical_scale hk]

theorem norm (hA : A ∈ D.sheets) (ha : A.fits (flux i.N 2)) :
    ‖T.ket A‖ = √((globe i.N).mass A A) := by
  rw [← T.metric _ hA ha _ hA ha,real_inner_self_eq_norm_sq,sqrt_sq (norm_nonneg _)]

theorem tangent (hA : A ∈ D.sheets) (ha : A.fits (flux i.N 2)) (s) :
    ⟪companion i s,T.ket A⟫ = (globe i.N).tangentTest A s (center i.N s) := by
  rw [companion,angular,sum_inner,Scale.tangentTest]
  apply sum_congr rfl
  intro k hk
  rw [real_inner_smul_left,T.mode (Nat.le_of_lt_succ (mem_range.mp hk)),
    real_inner_smul_left,T.metric _ (D.slots _) (Sheet.slot_fits i.below _) _ hA ha,Scale.probe]

theorem ground (hA : A ∈ D.sheets) (ha : A.fits (flux i.N 2)) (hs : 0 < s) :
    (globe i.N).groundTest A s = 0 := by
  have he : ⟪state i.n i.base s,i.K s (T.ket A)⟫ = 0 := by
    have hr : Herm (i.K s) := (i.shift s).hermitian
    rw [hr,i.null hs.le _ (i.low.in_kernel (contractions i.lab.layers i.below i.nonempty) s),
      inner_zero_left]
  apply Eq.trans _ he
  rw [state,sum_inner,Scale.groundTest]
  apply sum_congr rfl
  intro k hk
  rw [real_inner_smul_left,T.mode (Nat.le_of_lt_succ (mem_range.mp hk)),real_inner_smul_left,
    T.hamiltonian s hs _ (D.slots _) (Sheet.slot_fits i.below _) _ hA ha,Scale.kinetic]

end Site.Print

def satisfies (L s δ : ℝ) (D : Scale) (a : ℝ) (A : Sheet n) :=
  |D.tangentTest A s a| ≤ price L s * δ * √(D.mass A A) + charge L s * √(D.energy s A A)

theorem printed_bound (P : Pool) (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ i in large P, ∀ D : Core i.n, ∀ _ : i.Print D,
      ∀ A ∈ D.sheets, A.fits (flux i.N 2) →
      satisfies P.L s δ (globe i.N) (center i.N s) A := by
  filter_upwards [low_energy P hs hδ] with i hi
  intro D T A hA ha
  have h := hi (T.ket A)
  rw [T.tangent hA ha,T.norm hA ha,T.hamiltonian s hs _ hA ha _ hA ha] at h
  exact h

end Laughlin.Droplet
