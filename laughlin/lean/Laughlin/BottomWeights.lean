import Laughlin.OriginMode
import Laughlin.OrbitalComparison

/-! # Uniform polynomial cost for one and two orbital removals -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {I X : Type*} {C : ℝ} {O : Orbitals U I X C} {p : X} {N : ℕ}
  [IsProbabilityMeasure μ]


def Bottom (n r : ℕ) (x : ℕ → ℝ) := (∀ j, j < r → x j = 0) ∧
    1 ≤ (↑(n+2:ℕ):ℝ)^10*x r

namespace Stack

variable (L : Stack O p μ m N) (A : Stack O p μ 0 N)

theorem bottom_single (hn : n+2 ≤ N) :
    Bottom n m (L.occ false (n+2)) := by
  have hq : 3*(n+1)+m ≤ flux N m := by unfold flux; omega
  have hm : m ≤ flux N m := by omega
  have hx := (L.band _ hn).shape
  constructor
  · intro j hj
    have hs := hj.le.trans hm
    rw [L.occ_eq _ hn hs]
    change ‖L.modes.c j 1 (L.band _ hn).w‖^2 = _
    rw [hx.vanish (L.lower _ hn _ hs) hj,norm_zero]; norm_num
  have h := hx.bound (L.lower _ hn _ hm) L.moments hq
  rw [(L.band _ hn).norm,one_pow] at h
  rw [L.occ_eq _ hn hm]
  apply h.trans
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp; linarith : 1 ≤ (↑(n+2:ℕ):ℝ)) (by decide : 5 ≤ 10))
    (sq_nonneg _)

theorem bottom_pair (hn : n+2 ≤ N) :
    Bottom n 3 (A.occ true (n+2)) := by
  have hq : 3*(n+1)+0 ≤ flux N 0 := by unfold flux; omega
  have hm : 3 ≤ flux N 0 := by omega
  have hx := (A.band _ hn).shape
  have h₀ := A.lower _ hn 0 (Nat.zero_le _)
  have hy := hx.lower h₀
  have hn' : n+1 ≤ N := by omega
  constructor
  · intro j hj
    have hs := hj.le.trans hm
    rw [A.occ_eq _ hn hs]
    simp only [Modes.pre,↓reduceIte,hy.vanish (A.lower _ hn' _ hs) hj,norm_zero]
    norm_num
  have h := hx.bound h₀ A.moments hq
  rw [(A.band _ hn).norm,one_pow] at h
  have h' := hy.bound (A.lower _ hn' _ hm) A.moments (by omega)
  have hu := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg (n+1))
      (Nat.cast_le.mpr (by omega : n+1 ≤ n+2) : (↑(n+1:ℕ):ℝ) ≤ ↑(n+2:ℕ)) 5)
    (sq_nonneg ‖A.modes.c 3 1 (A.modes.c 0 1 (A.band _ hn).w)‖)
  rw [A.occ_eq _ hn hm,show 10 = 5+5 from rfl,pow_add,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (h'.trans hu) (by positivity))

end Stack
end Laughlin.Rim
