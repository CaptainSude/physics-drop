import Laughlin.ProjectionRank

/-! # A single complex line in the filled droplet -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob
variable {P : Pool} {x y f g : Vector P} {a b s t δ ε : ℝ} {i : Site P} {n N k j : ℕ}
open Module

namespace Site
variable (i : Site P)

theorem polar_line : i.upper.space ⊓ i.lab.F ≤
    Submodule.span ℝ ({i.upper.w,i.lab.U.J i.upper.w} : Set i.lab.E) := by
  intro x hx
  obtain ⟨hv,hg⟩ := (Submodule.mem_inf ..).mp hx
  have ha : Admissible (0 : Config 2) (i.upper.eval x) := by
    intro z j
    obtain ⟨p,hq,hp,hh,he⟩ := (i.upper.constraints x hv).mp hg z j
    exact ⟨p,⟨hq,hp,hh⟩,he⟩
  obtain ⟨c,hc,_⟩ := ground_line ha
  have h (z) : i.upper.eval x z = c * polarWave 2 z := hc z
  have hi := i.upper.imaginary i.upper.w i.upper.mem
  apply Submodule.mem_span_pair.mpr
  refine ⟨(c*i.upper.R).re,(c*i.upper.R).im,Eq.symm (i.upper.faithful hv
    (i.upper.space.add_mem (i.upper.space.smul_mem _ i.upper.mem)
      (i.upper.space.smul_mem _ hi.1)) ?_)⟩
  funext z
  rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hi.2,
    Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im,
    h,← i.upper.value,mul_assoc]

theorem rank (hs : 0 ≤ s) : finrank ℝ ↥(i.upper.space ⊓ i.Z s) ≤ 2 := by
  obtain ⟨M,_,st,W,hw⟩ := i.lab.sectors.stability le_rfl i.pos i.lab.cost i.lab.gap
  have hd : 0 ≤ motionCost P.L s := by
    have h := zero_le_one.trans P.cost
    unfold motionCost
    positivity
  apply le_trans (along (G := i.Z) (D := i.upper.space) hs hd
    (fun u _ hx ↦ hw.number _ u hx) (fun _ hz _ hu _ hx ↦ st.slide hz hu hx))
  rw [show i.Z 0 = i.lab.F from i.lab.sectors.generator.atZero.symm]
  exact (Submodule.finrank_mono i.polar_line).trans_eq
    (plane_dimension i.lab.U (norm_pos_iff.mp (i.upper.norm.symm ▸ zero_lt_one)))

def fullState (s) := Split.state i.N i.top s

theorem full_ne (s) : i.fullState s ≠ 0 := by
  obtain ⟨M,hM,_⟩ := i.lab.sectors.polar _ le_rfl i.pos
  have h : ⟪i.fullState s,i.top 0⟫ = s^0*‖i.top 0‖^2 :=
    i.high.extract hM s _ (Nat.zero_le _)
  intro he
  rw [he,inner_zero_left,i.high.at_zero,i.upper.norm] at h
  norm_num at h

theorem full_mem (s) : i.fullState s ∈ i.Z s :=
  i.high.in_kernel (contractions i.lab.layers le_rfl i.pos) s

theorem full_ker (hs : 0 < s) {x} (hx : x ∈ i.Z s) : i.lab.U.J x ∈ i.Z s := by
  have hh : i.K s (i.lab.U.J x) = i.lab.U.J (i.K s x) :=
    DFunLike.congr_fun (i.shift s).commutes.symm x
  have h := i.coercive hs (i.lab.U.J x)
  rw [hh,i.null hs.le _ hx,map_zero,inner_zero_right,mul_zero] at h
  have he : defect (i.Z s) (i.lab.U.J x) = 0 := by nlinarith
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp he)).symm

theorem line (hs : 0 < s) : i.upper.space ⊓ i.Z s =
    Submodule.span ℝ ({i.fullState s,i.lab.U.J (i.fullState s)} : Set i.lab.E) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro x (rfl|hx)
    · exact ⟨i.high.belongs _,i.full_mem s⟩
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨(i.upper.imaginary _ (i.high.belongs _)).1,i.full_ker hs (i.full_mem s)⟩
  rw [plane_dimension i.lab.U (i.full_ne s)]
  exact i.rank hs.le

end Site
end Laughlin.Droplet
