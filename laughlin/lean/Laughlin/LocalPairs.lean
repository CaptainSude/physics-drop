import Laughlin.CommonFlux

/-! # Closure of pairs approximable by a common local operator -/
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

theorem zero (P : Pool) : Local (0 : Vector P) 0 := by
  intro ε he
  refine ⟨0,Eventually.of_forall fun i ↦ ⟨0,Tame.zero ..,?_,?_⟩⟩ <;> simpa using he.le

theorem add (h : Local x y) (j : Local f g) : Local (x+f) (y+g) := by
  intro ε he
  obtain ⟨a,ha⟩ := h (ε/2) (half_pos he)
  obtain ⟨b,hb⟩ := j (ε/2) (half_pos he)
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with i hi hj
  obtain ⟨A,hA,ux,uy⟩ := hi
  obtain ⟨B,hB,uf,ug⟩ := hj
  refine ⟨_,hA.add hB,?_,?_⟩
  · rw [ContinuousLinearMap.add_apply,Pi.add_apply,add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ux uf).trans_eq (add_halves ε))
  rw [ContinuousLinearMap.add_apply,Pi.add_apply,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add uy ug).trans_eq (add_halves ε))

theorem scale (h : Local x y) {u : Site P → ℝ} (hu : ∀ᶠ i in large P, |u i| ≤ b) :
    Local (fun i ↦ u i • x i) (fun i ↦ u i • y i) := by
  intro ε he
  have hp : 0 < |b|+1 := by positivity
  obtain ⟨a,ha⟩ := h _ (div_pos he hp)
  refine ⟨(|b|+1)*a,?_⟩
  filter_upwards [ha,hu] with i hi hum
  obtain ⟨A,hA,hx,hy⟩ := hi
  have hl : |u i| ≤ |b|+1 := by linarith only [hum,le_abs_self b]
  refine ⟨_,(hA.scale (u i)).enlarge (mul_le_mul_of_nonneg_right hl hA.nn),?_,?_⟩
  · rw [ContinuousLinearMap.smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hl hx (norm_nonneg _) hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')
  rw [ContinuousLinearMap.smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul hl hy (norm_nonneg _) hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')

theorem sum {ι : Type*} (I : Finset ι) {u v : ι → Vector P} (h : ∀ j ∈ I, Local (u j) (v j)) :
    Local (fun i ↦ ∑ j ∈ I, u j i) (fun i ↦ ∑ j ∈ I, v j i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero P
  | @insert j I hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih (fun l hl ↦ h _ (mem_insert_of_mem hl)))

theorem approx (h : ∀ ε > (0:ℝ), ∃ f g : Vector P, Local f g ∧
    ∀ᶠ i in large P, ‖f i - x i‖ ≤ ε ∧ ‖g i - y i‖ ≤ ε) : Local x y := by
  intro ε he
  obtain ⟨f,g,H,hh⟩ := h _ (half_pos he)
  obtain ⟨a,ha⟩ := H _ (half_pos he)
  refine ⟨a,?_⟩
  filter_upwards [ha,hh] with i hi hj
  obtain ⟨A,hA,hx,hy⟩ := hi
  exact ⟨A,hA,(norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add hx hj.1).trans_eq
    (add_halves ε)),(norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add hy hj.2).trans_eq
    (add_halves ε))⟩

end Local
end Laughlin.Droplet
