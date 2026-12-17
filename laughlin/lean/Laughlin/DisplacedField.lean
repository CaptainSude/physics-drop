import Laughlin.ParitySum

/-! # The difference between point pinning and contact pinning is local -/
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

def move (q : ℕ) (t : ℝ) (c : ℕ → Op E) (s : ℝ) :=
  gram (ray q t c s 1) + gram (ray q t c s (-1)) - (gram (c 0) + gram (c 1))

theorem gram_complex (U : Flow S) (h : ∀ x, A (U.J x) = U.J (A x)) :
    U.J * gram A = gram A * U.J := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,U.skew,
    ← gram_herm,← gram_herm,gram_apply,gram_apply,h,h,U.skew]

theorem move_perturb (U : Flow S) (hq : 1 ≤ q) (t s)
    (h : ∀ j ≤ q, ∀ x, c j (U.J x) = U.J (c j x)) :
    Perturb U (move q t c s) := by
  have hv (e) : U.J * gram (ray q t c s e) = gram (ray q t c s e) * U.J := by
    apply gram_complex
    intro x
    simp only [ray,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,map_smul]
    exact sum_congr rfl fun j hj ↦ congrArg (_ • ·) (h _ (Nat.le_of_lt_succ (mem_range.mp hj)) x)
  constructor
  · intro x y
    simp only [move,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      inner_add_left,inner_sub_left,inner_add_right,inner_sub_right]
    rw [gram_herm,gram_herm,gram_herm,gram_herm]
  rw [move,mul_sub,sub_mul,mul_add,mul_add,add_mul,add_mul,
    gram_complex U (h 0 (Nat.zero_le _)),gram_complex U (h 1 hq),hv,hv]

theorem dual (L : Modes O p N q) (hj : j ≤ q) :
    ContinuousLinearMap.adjoint (input L j) = output L j := by
  apply conjugate
  intro x y
  rw [input,output,real_inner_comm (L.c j 1 y) x,real_inner_comm y (L.b j 1 x),L.adj j hj]

theorem ray_gram (L : Modes O p N q) (s t e) :
    gram (ray q t (input L) s e) = ray q t (output L) s e * ray q t (input L) s e := by
  rw [gram,ray,map_sum]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [map_smul,dual L (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem ray_tame (M : Modes O p N (flux N 2)) (T : Interaction O ν)
    (hN : 1 ≤ N) (hs : 0 ≤ s) (h : √s/2 ≤ √n/4) {e : ℝ} (he : |e| = 1) :
    Tame O (near O p (√n/4)) 1 (gram (ray (flux N 2) (length N) (input M) s e)) := by
  have hx := latitude_range (mul_nonneg hs (length_pos hN).le)
  have he' : ‖(e:ℂ)‖ = 1 := by rw [Complex.norm_real,Real.norm_eq_abs,he]
  obtain ⟨i,hi,hr⟩ := M.up _ hx e 1 he' norm_one
  obtain ⟨j,hj,hu⟩ := M.down _ hx e 1 he' norm_one
  rw [ray_gram,show ray (flux N 2) _ (output M) s e = _ from ray_eq _ _ _ _ M.b,
    show ray (flux N 2) _ (input M) s e = _ from ray_eq _ _ _ _ M.c,hi,hj]
  exact Tame.blend T (.single (.two (hr.trans_le ((scaled_location hN hs).trans h))
    (hu.trans_le ((scaled_location hN hs).trans h))))

end Laughlin.Droplet
