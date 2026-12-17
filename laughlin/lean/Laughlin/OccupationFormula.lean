import Laughlin.OrbitalWeight

/-! # Occupations as ratios of universal polynomial sums -/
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

theorem one_row {V : Band U μ q m (n+2)} {D : Band U μ q m (n+1)}
    (T : Table m (n+2)) (M : Moments μ q) (h : Radial μ) (hq : flux (n+2) m ≤ q)
    {B : Op E} (hb : Action V D B j) :
    V.R^2 * ‖B V.w‖^2 = factor false n * T.sumWeight (T.selected false j) (sphere q) := by
  have he := (Rows.ofTable T V hq).angular M h hb
  rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Nat.cast_succ,
    show (n:ℝ)+1+1 = n+2 by ring] at he
  exact he

namespace Stack
variable (L : Stack O p μ m N)

theorem formula (T : Table m (n+2)) (h : Radial μ) (hn : n+2 ≤ N)
    (hj : j ≤ flux N m) (pair : Bool) :
    L.occ pair (n+2) j = T.fraction pair j (sphere (flux N m)) := by
  have hq : flux (n+2) m ≤ flux N m := by unfold flux; omega
  rw [L.occ_eq pair hn hj,Table.fraction,← T.square (L.band _ hn) L.moments h hq,
    eq_div_iff (pow_ne_zero _ (L.band _ hn).pos.ne'),mul_comm]
  cases pair with
  | false => exact one_row T L.moments h hq (L.lower (n+1) hn _ hj)
  | true =>
    exact two_rows T L.moments h hq (L.lower (n+1) hn 0 (Nat.zero_le _))
      (L.lower n (by omega) _ hj)

def read (pair : Bool) (f : ℕ → ℝ) (w : E) :=
  ∑ j ∈ range (flux N m+1), f j • L.modes.c j 1 (L.modes.pre pair w)

theorem read_square (T : Table m (n+2)) (h : Radial μ) (hn : n+2 ≤ N)
    (f : ℕ → ℝ) (pair : Bool) :
    ‖L.read pair f (L.band (n+2) hn).w‖^2 =
      ∑ j ∈ range (flux N m+1), f j^2 * L.occ pair (n+2) j := by
  let W := L.band (n+2) hn
  have hq : flux (n+2) m ≤ flux N m := by unfold flux; omega
  have R := Rows.ofTable T W hq
  have hh : ‖L.read pair f (W.R • W.w)‖^2 =
      ∑ j ∈ range (flux N m+1), f j^2 * ‖L.modes.c j 1 (L.modes.pre pair (W.R • W.w))‖^2 := by
    cases pair with
    | false =>
      exact R.orthogonal L.moments h (c := fun j ↦ L.modes.c j 1) (L.lower (n+1) hn) f
    | true =>
      exact (R.lower (L.lower (n+1) hn 0 (Nat.zero_le _))).orthogonal L.moments h
        (c := fun j ↦ L.modes.c j 1) (L.lower n (by omega)) f
  have he : L.modes.pre pair (W.R • W.w) = W.R • L.modes.pre pair W.w := by
    cases pair <;> simp [Modes.pre]
  have hs : L.read pair f (W.R • W.w) = W.R • L.read pair f W.w := by
    simp only [read,he,map_smul,smul_sum]
    exact sum_congr rfl fun j _ ↦ smul_comm _ _ _
  rw [hs,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 W.pos.ne')
  refine hh.trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [he,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    L.occ_eq pair hn (Nat.le_of_lt_succ (mem_range.mp hj)),mul_left_comm]

end Stack
end Laughlin.Rim
