import Laughlin.BelowMinimum

/-!
# The sign of compressed angular momentum

M is the reference angular momentum minus the actual one.
The input is the usual homogeneous decomposition together with
invariance of the number and angular sectors under the zero projection.
-/
noncomputable section
namespace Laughlin.Split
open Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {k i l : ℕ} {s t : ℝ} {D : Band U μ q 2 n} {B M : Op E}
  {b c : ℕ → Op E} {x : ℕ → E}

def excess (n j : ℕ) : ℝ := level 2 n - (j:ℝ)

structure Angular (D : Band U μ q 2 n) (M : Op E) : Prop where
  self : Herm M
  number : ∀ u ∈ D.space, M u ∈ D.space
  spectrum : ∀ u ∈ D.space, ∃ (r : ℕ) (y : ℕ → E),
    u = ∑ j ∈ range r, y j ∧ ∀ j < r, y j ∈ D.space ∧ Pure j (D.eval (y j))
  diagonal : ∀ u ∈ D.space, ∀ j, Pure j (D.eval u) → M u = excess n j • u
  symmetry : ∀ u ∈ D.space, ∀ j, Pure j (D.eval u) →
    S.P 0 u ∈ D.space ∧ Pure j (D.eval (S.P 0 u))

omit [FiniteDimensional ℝ E] in
theorem distinct (hm : Herm M) {u v : E} {a b : ℝ}
    (hu : M u = a • u) (hv : M v = b • v) (hne : a ≠ b) : ⟪u,v⟫ = 0 := by
  have he := hm u v
  rw [hu,hv,real_inner_smul_left,real_inner_smul_right] at he
  exact (mul_eq_zero.mp (show (a-b)*⟪u,v⟫ = 0 by rw [sub_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

namespace Angular
variable (A : Angular D M)
include A

theorem admissible {z : E} (hz : z ∈ D.space) (hw : z ∈ F) :
    ∃ (r : ℕ) (y : ℕ → E), z = ∑ j ∈ range r, y j ∧
      ∀ j < r, M (y j) = excess n j • y j ∧ (j < level 2 n → y j = 0) := by
  obtain ⟨r,x,hx,he⟩ := A.spectrum z hz
  refine ⟨r,fun j ↦ S.P 0 (x j),?_,?_⟩
  · rw [← map_sum,← hx,S.ground,Submodule.starProjection_eq_self_iff.mpr hw]
  intro j hj
  obtain ⟨hm,hp⟩ := A.symmetry _ (he j hj).1 j (he j hj).2
  exact ⟨A.diagonal _ hm j hp,low hp hm (by dsimp only; rw [S.ground]; exact F.starProjection_apply_mem _)⟩

theorem nonpos {z : E} (hz : z ∈ D.space) (hw : z ∈ F) : ⟪z,M z⟫ ≤ 0 := by
  obtain ⟨r,y,rfl,he⟩ := A.admissible hz hw
  rw [map_sum,inner_sum]
  apply sum_nonpos
  intro j hj
  obtain ⟨hd,hz⟩ := he j (mem_range.mp hj)
  rw [hd,real_inner_smul_right,sum_inner,sum_eq_single_of_mem j hj]
  · by_cases ht : j < level 2 n
    · simp [hz ht]
    rw [real_inner_self_eq_norm_sq]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (Nat.cast_le.mpr (le_of_not_gt ht))) (sq_nonneg _)
  intro i hi hne
  exact distinct A.self (he i (mem_range.mp hi)).1 hd
    (fun h ↦ hne (Nat.cast_injective (sub_right_injective h)))

theorem off (P : Components D B t x) (k) : S.P 0 (x (k+1)) = 0 := by
  by_cases hk : n < k+1
  · rw [P.tail hk,map_zero]
  obtain ⟨hm,hp⟩ := A.symmetry _ (P.mem _) _ (P.pure (k+1))
  apply low hp hm (by rw [S.ground]; exact F.starProjection_apply_mem _)
  rw [level_two]; omega

end Angular
end Laughlin.Split
