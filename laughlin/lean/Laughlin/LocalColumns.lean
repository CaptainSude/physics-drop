import Laughlin.LocalResponse

/-! # The Taylor columns in the two number sectors -/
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

def top := (i.lab.sectors.full le_rfl i.pos).choose
def base := (i.lab.sectors.full i.below i.nonempty).choose

theorem high : Components i.upper i.lab.B (length i.N) i.top :=
  (i.lab.sectors.full le_rfl i.pos).choose_spec.1

theorem low : Components i.lower i.lab.B (length i.N) i.base :=
  (i.lab.sectors.full i.below i.nonempty).choose_spec.1

theorem high_chain : Chain i.lab.S (matrix i.lab.layers.modes) i.top :=
  (i.lab.sectors.full le_rfl i.pos).choose_spec.2

theorem low_chain : Chain i.lab.S (matrix i.lab.layers.modes) i.base :=
  (i.lab.sectors.full i.below i.nonempty).choose_spec.2

theorem top_sq (k) : ‖i.top k‖^2 = spin i.N i.N k :=
  i.high.weight k i.lab.layers.moments i.lab.radial le_rfl

theorem base_sq (k) : ‖i.base k‖^2 = spin i.n i.N k :=
  i.low.weight k i.lab.layers.moments i.lab.radial (cap_le i.below)

theorem top_control : controlled P.L (spin i.N i.N) :=
  spin_control (fun _ hs ↦ i.lab.sectors.upper i.lab.radial P.cost i.lab.gap le_rfl i.pos hs)

theorem base_control : controlled P.L (spin i.n i.N) :=
  spin_control (fun _ hs ↦ i.lab.sectors.upper i.lab.radial P.cost i.lab.gap i.below i.nonempty hs)

end Site

theorem columns (P : Pool) (k) :
    Local (P := P) (fun i ↦ i.top k) (fun i ↦ i.base k) := by
  intro ε he
  obtain ⟨a,_,h⟩ := design P.large P.positive (ceiling_nn k) k he
  refine ⟨a,?_⟩
  filter_upwards [(growing P).eventually (eventually_ge_atTop (16*(2*k+2)))] with i hi
  obtain ⟨A,hA,hu,hv⟩ := h.apply P.positive i.gap (ceiling_nn k)
    (fun _ _ hj ↦ driver_tame i.lab.layers.modes i.lab.interaction hi i.below hj)
    i.high_chain i.low_chain k le_rfl
  rw [i.high.at_zero] at hu
  rw [i.low.at_zero] at hv
  exact ⟨A,hA,hu,hv⟩

end Laughlin.Droplet
