import Laughlin.DisplacedResponse

/-!
# Rank control by projecting backwards to coincidence

No basis of the moving nullspace is assumed. A short backwards step
injects its number sector into the preceding one, also at the last
step to the double zero.
-/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
variable {q i j k n N : ℕ} {s t u b : ℝ}
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {x y : E} {B A V : Op E}
  {I X Y : Type*} {C : ℝ} {O : Orbitals U I X C} {p : X}
  [MeasurableSpace Y] {ν : Measure Y} {c : ℕ → Op E}
open Module
variable {R d : ℝ} {G : ℝ → Submodule ℝ E} {D : Submodule ℝ E}

theorem step_rank (number : ∀ x ∈ D, (G u).starProjection x ∈ D)
    (hs : ∀ x ∈ G s, defect (G u) x ≤ d*‖x‖) (hd : d < 1) :
    finrank ℝ ↥(D ⊓ G s) ≤ finrank ℝ ↥(D ⊓ G u) := by
  let f : ↥(D ⊓ G s) →ₗ[ℝ] ↥(D ⊓ G u) := (G u).starProjection.toLinearMap.restrict
    (fun x hx ↦ ⟨number x hx.1,(G u).starProjection_apply_mem _⟩)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have he : (G u).starProjection x = 0 := congrArg Subtype.val hx
  have hn := hs _ x.property.2
  rw [defect,he,sub_zero] at hn
  by_contra hg
  exact not_le.mpr (mul_lt_of_lt_one_left (norm_pos_iff.mpr (show (x:E) ≠ 0 from
    fun h ↦ hg (Subtype.ext h))) hd) hn

theorem along (hs : 0 ≤ s) (hd : 0 ≤ d)
    (number : ∀ u, ∀ x ∈ D, (G u).starProjection x ∈ D)
    (slide : ∀ z ∈ Set.Icc (0:ℝ) s, ∀ u ∈ Set.Icc (0:ℝ) z,
      ∀ x ∈ G z, defect (G u) x ≤ d*(z-u)*‖x‖) :
    finrank ℝ ↥(D ⊓ G s) ≤ finrank ℝ ↥(D ⊓ G 0) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (d*s)
  have hp : 0 < (k:ℝ) := (mul_nonneg hd hs).trans_lt hk
  let f (j : ℕ) := (j:ℝ)*(s/k)
  have hf : f k = s := mul_div_cancel₀ _ hp.ne'
  have hh (j) (hj : j ≤ k) :
      finrank ℝ ↥(D ⊓ G (f j)) ≤ finrank ℝ ↥(D ⊓ G 0) := by
    induction j with
    | zero => rw [show f 0 = 0 by simp [f]]
    | succ j ih =>
      have ha : 0 ≤ f j := by unfold f; positivity
      have he : f (j+1) = f j + s/k := by simp [f,add_mul]
      have hm : f j ≤ f (j+1) := he.symm ▸ le_add_of_nonneg_right (by positivity)
      have hl : f (j+1) ≤ s := le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hj) (by positivity : 0 ≤ s/k)) hf.le
      apply le_trans _ (ih (by omega))
      apply step_rank (number (f j)) (slide _ ⟨ha.trans hm,hl⟩ _ ⟨ha,hm⟩)
      rw [he,add_sub_cancel_left,← mul_div_assoc,div_lt_one hp]
      exact hk
  exact hf ▸ hh k le_rfl

theorem plane_dimension (U : Flow S) (hx : x ≠ 0) :
    finrank ℝ ↥(Submodule.span ℝ ({x,U.J x} : Set E)) = 2 := by
  have hi : LinearIndependent ℝ ![x,U.J x] := by
    apply LinearIndependent.pair_iff.mpr
    intro a b h
    have ho : ⟪x,U.J x⟫ = 0 := by linarith only [U.skew x x,real_inner_comm x (U.J x)]
    have he := congrArg (fun y ↦ ⟪x,y⟫) h
    dsimp only at he
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,ho,mul_zero,
      add_zero,inner_zero_right] at he
    have ha := (mul_eq_zero.mp he).resolve_right (mt inner_self_eq_zero.mp hx)
    rw [ha,zero_smul,zero_add] at h
    exact ⟨ha,(smul_eq_zero.mp h).resolve_right
      (norm_pos_iff.mp (by rw [U.norm_J]; exact norm_pos_iff.mpr hx))⟩
  have he := finrank_span_eq_card hi
  have hs : Set.range ![x,U.J x] = {x,U.J x} := by
    ext y; simp [Matrix.range_cons,Matrix.range_empty,or_comm]
  rw [hs,Fintype.card_fin] at he
  exact he

end Laughlin.Droplet
