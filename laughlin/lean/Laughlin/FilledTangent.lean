import Laughlin.FilledLine

/-! # Orthogonality of the centered tangent at filling -/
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
variable (i : Site P) {M : Op i.lab.E}

theorem centered (hM : Angular i.upper M) (s) :
    tangent i s = M (i.fullState s) - center i.N s • i.fullState s := by
  rw [tangent,angular,fullState,state,map_sum,smul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [map_smul,i.high.degree hM,smul_smul,smul_smul,← sub_smul,frequency,sub_mul,
    mul_comm (s^k)]

theorem horizontal (hM : Angular i.upper M) (s) : ⟪i.fullState s,tangent i s⟫ = 0 := by
  rw [i.centered hM,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hn : ‖i.fullState s‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (i.full_ne s))
  have hr : ‖i.fullState s‖^2 = curves round i.N s := by
    rw [fullState,i.high.radial hM]
    simp only [curves,radial,Split.round,i.top_sq]
  have hd : ⟪i.fullState s,M (i.fullState s)⟫ = euler (curves round i.N) s := by
    rw [fullState,i.high.moment hM,curves,euler_radial]
    simp only [radial,raised,Split.round,i.top_sq]
  rw [hr] at hn
  rw [hr,hd,center,Split.correction,div_mul_cancel₀ _ hn,sub_self]

theorem rotate (hM : Angular i.upper M) {x} (hx : x ∈ i.upper.space) :
    M (i.lab.U.J x) = i.lab.U.J (M x) := by
  obtain ⟨r,y,hy,hj⟩ := hM.spectrum x hx
  rw [hy,map_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro j hj'
  obtain ⟨hv,hp⟩ := hj j (mem_range.mp hj')
  obtain ⟨hi,he⟩ := i.upper.imaginary _ hv
  have hh : Pure j (i.upper.eval (i.lab.U.J (y j))) := by
    intro u z
    rw [he,hp,he,mul_left_comm]
  rw [hM.diagonal _ hi _ hh,hM.diagonal _ hv _ hp,map_smul]

theorem normal (hM : Angular i.upper M) (s) :
    ⟪i.lab.U.J (i.fullState s),tangent i s⟫ = 0 := by
  let x := i.fullState s
  have h : ⟪i.lab.U.J x,M x⟫ = 0 := by
    have he := hM.self (i.lab.U.J x) x
    rw [i.rotate hM (x:=x) (i.high.belongs s),i.lab.U.skew,real_inner_comm x (i.lab.U.J (M x))] at he
    linarith only [he,i.lab.U.skew x (M x)]
  have hn : ⟪i.lab.U.J x,x⟫ = 0 := by
    linarith only [i.lab.U.skew x x,real_inner_comm x (i.lab.U.J x)]
  rw [i.centered hM,inner_sub_right,h,real_inner_smul_right,hn,mul_zero,sub_zero]

theorem perpendicular (hs : 0 < s) :
    (i.Z s).starProjection (tangent i s) = 0 := by
  obtain ⟨M,hM,_,W,hw⟩ := i.lab.sectors.stability le_rfl i.pos i.lab.cost i.lab.gap
  have hm : tangent i s ∈ i.upper.space := by
    unfold tangent angular
    exact i.upper.space.sum_mem fun k _ ↦ i.upper.space.smul_mem _ (i.high.mem k)
  let y := (i.Z s).starProjection (tangent i s)
  have hy : y ∈ i.Z s := (i.Z s).starProjection_apply_mem _
  have hn : y ∈ i.upper.space ⊓ i.Z s := ⟨hw.number _ _ hm,hy⟩
  rw [i.line hs] at hn
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp hn
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪y,(i.Z s).starProjection (tangent i s)⟫ = 0
  rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hy,
    ← he,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    i.horizontal hM,i.normal hM,mul_zero,mul_zero,zero_add]

end Site
end Laughlin.Droplet
