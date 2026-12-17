import Laughlin.LocalPairs

/-!
# Transporting a displaced filter between different particle numbers

The iteration length is chosen before the Fock space. The local
operator for the approximation may depend on the common flux.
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

namespace Local

theorem difference (h : Local x y) (he : 0 < ε) :
    ∀ᶠ i in large P, |‖x i‖ - ‖y i‖| ≤ ε := by
  obtain ⟨a,ha⟩ := h _ (show 0 < ε/3 by positivity)
  have ht := (((remainder_zero P.large P.positive).mul_const (2*a*a)).sqrt).comp (growing P)
  rw [zero_mul,sqrt_zero] at ht
  filter_upwards [ha,ht.eventually_le_const (show 0 < ε/3 by positivity)] with i hi hn
  obtain ⟨A,hA,hx,hy⟩ := hi
  have hh := sqrt_le_sqrt (squares i.lab.layers i.lab.sym i.lab.interaction P.positive i.gap
    i.nonempty i.below le_rfl hA)
  apply (pair_error _ _ (A i.upper.w) (A i.lower.w)).trans
  exact (add_le_add (add_le_add hx (hh.trans hn)) hy).trans_eq (by ring)

theorem filter (h : Local x y) {V : Field P}
    (M : ∀ i, Perturb i.lab.U (V i)) (hv : ∀ᶠ i in large P, Tame i.lab.O i.zone b (V i))
    (hδ : 0 < δ) :
    Local (fun i ↦ (M i).filter hδ (x i)) (fun i ↦ (M i).filter hδ (y i)) := by
  intro ε he
  obtain ⟨a,ha⟩ := h _ (half_pos he)
  obtain ⟨v,hp,hw,hr⟩ := narrow hδ (speed P.C) b
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by unfold ratio; positivity : 0 ≤ ratio v δ b) hr).mul_const a
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := (ht.eventually_le_const (half_pos he)).exists
  refine ⟨cost v δ b a k,?_⟩
  filter_upwards [ha,hv] with i hi hV
  obtain ⟨A,hA,hx,hy⟩ := hi
  refine ⟨_,local_iterate hV hA hp hw δ k,?_,?_⟩
  · exact ((M i).close hδ i.full i.upper.norm hV.norm hA.norm hp k _).trans
      ((add_le_add hk hx).trans_eq (add_halves ε))
  exact ((M i).close hδ i.dilute i.lower.norm hV.norm hA.norm hp k _).trans
    ((add_le_add hk hy).trans_eq (add_halves ε))

end Local
end Laughlin.Droplet
