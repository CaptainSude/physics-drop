import Laughlin.BareMean

/-! # The distinguished sector at full filling

The measurement can leave the lowest Landau level. Only its zero-energy
projection is required to lie in the original particle number sector.
-/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

open Rim Split Chart
variable {μ : Measure ℂ} {n m q j k N : ℕ} {η : ℝ} {p : X}
  {L : Reach O} (D : FieldEquation O ν) (P : Stack O p μ 0 N)
  (sym : ∀ x y, O.d x y = O.d y x) (hg : 0 < g) (gap : S.band g)
  (hn : 1 ≤ n) (hk : n ≤ N) (hs : 0 < η) (hr : r + η*√n ≤ √n)

theorem top_line (T : Band U μ (flux N 0) 0 N) {x : E}
    (h : F.starProjection x ∈ T.space) (hi : ⟪U.J T.w,x⟫ = 0) :
    F.starProjection x = ⟪T.w,x⟫ • T.w := by
  have he := (T.constraints _ h).mp (F.starProjection_apply_mem _)
  have hd : degree 0 (T.eval (F.starProjection x)) := by
    have hp : Admissible (0 : Config 0) (T.eval (F.starProjection x)) := by
      intro z i
      obtain ⟨P,ha,hb,hc,hf⟩ := he z i
      exact ⟨P,⟨ha,hb,hc⟩,hf⟩
    obtain ⟨c,hc,_⟩ := ground_line hp
    intro t z
    rw [hc,hc,show wave (0 : Config 0) (t • z) = _ from wave_degree 0 N t z]
    exact mul_left_comm ..
  have hg := Submodule.starProjection_eq_self_iff.mpr (T.ground le_rfl)
  have hj : F.starProjection (U.J T.w) = U.J T.w := by
    rw [← S.ground,← U.complex,S.ground,hg]
  have hl := T.line le_rfl h hd (by rwa [← F.inner_starProjection_left_eq_right,hj])
  rwa [Submodule.starProjection_eq_self_iff.mpr (F.starProjection_apply_mem x),
    ← F.inner_starProjection_left_eq_right,hg] at hl

def centered (A : Op E) (b : ℝ) := A + (-b) • (1 : Op E)

omit [FiniteDimensional ℝ E] in
theorem centered_apply (A : Op E) (b : ℝ) (x) :
    centered A b x = A x - b • x := by simp [centered,sub_eq_add_neg]

theorem centered_tame {f : I → Prop} (h : Tame O f 1 A) (he : |b| ≤ 1) :
    Tame O f 2 (centered A b) :=
  (h.add ((Tame.unit O _).scale (-b))).enlarge (by rw [abs_neg]; linarith only [he])

theorem centered_zero (ha : U.J * A = A * U.J) (hh : Herm A)
    (hn : F.starProjection (A (P.band N le_rfl).w) ∈ (P.band N le_rfl).space) :
    S.P 0 (centered A (P.mean A N) (P.band N le_rfl).w) = 0 := by
  let T := P.band N le_rfl
  have hi : ⟪U.J T.w,A T.w⟫ = 0 := by
    have he : U.J (A T.w) = A (U.J T.w) := DFunLike.congr_fun ha T.w
    have hh' := U.skew T.w (A T.w)
    rw [he,hh T.w (U.J T.w),real_inner_comm (U.J T.w)] at hh'
    linarith only [hh']
  rw [S.ground,centered_apply,map_sub,map_smul,P.mean_eq _ le_rfl,top_line T hn hi,
    Submodule.starProjection_eq_self_iff.mpr (T.ground le_rfl),sub_self]

end Laughlin.Bulk

