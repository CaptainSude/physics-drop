import Laughlin.LocalDisplacement
import Laughlin.SharpExchange

/-! # The regularized angular responses agree at the two fillings -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob
variable {P : Pool} {x y f g : Vector P} {a b s t δ ε : ℝ} {i : Site P} {n N k j : ℕ}

def fee := 1+1+|(-1:ℝ)| * (ringCost 1 + ringCost 1)

theorem tame_move (P : Pool) (hs : 0 ≤ s) :
    ∀ᶠ i in large P, Tame i.lab.O i.zone fee (i.V s) := by
  have ht : Tendsto (fun i : Site P ↦ √i.n/4) (large P) atTop :=
    (growing_radius.comp (growing P)).atTop_div_const (by norm_num)
  filter_upwards [(growing P).eventually (eventually_ge_atTop 32),
    ht.eventually (eventually_ge_atTop (√s/2))] with i hn hr
  have hg (j) (hj : j ≤ 1) : Tame i.lab.O i.zone (ringCost 1) (gram (i.c j)) := by
    rw [Site.c,gram,dual i.lab.layers.modes (hj.trans i.flux_pos)]
    exact channel i.lab.layers.modes i.lab.interaction hn i.below hj hj
  have hh {e : ℝ} := ray_tame i.lab.layers.modes i.lab.interaction i.pos hs hr (e := e)
  rw [Site.V,move,sub_eq_add_neg,← neg_one_smul ℝ (gram (i.c 0) + gram (i.c 1))]
  exact ((hh (by norm_num : |(1:ℝ)| = 1)).add (hh (by norm_num : |(-1:ℝ)| = 1))).add
    (((hg 0 (by decide)).add (hg 1 le_rfl)).scale _)

theorem angular_agreement (P : Pool) (hs : 0 ≤ s) (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ i in large P,
    |‖(i.shift s).filter hδ (tangent i s)‖ - ‖(i.shift s).filter hδ (companion i s)‖| ≤ ε :=
  ((local_tangent P hs).filter (V := fun i ↦ i.V s) (fun i ↦ i.shift s)
    (tame_move P hs) hδ).difference he

end Laughlin.Droplet
