import Laughlin.SpinColumns
import Laughlin.ContactWeights

/-! # Nonzero response to splitting the double pin -/
noncomputable section
namespace Laughlin.Split
open Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {I X : Type*} {C : ℝ} {O : Orbitals U I X C} {p : X} {N : ℕ}
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {B : Op E} {L K r s : ℝ} {k : ℕ}
open Filter
open scoped Topology

theorem two_modes (hn : 1 ≤ N) : 1/4 ≤ mult (flux N 2) (length N) 0 1 := by
  let q := flux N 2
  have hq : 2*N ≤ q := by unfold q flux; omega
  have hc : N^2 ≤ q.choose 2 := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide),sq]
    have hd := Nat.mul_le_mul hq (show N ≤ q-1 by omega)
    apply le_trans _ hd
    exact le_of_eq (by ring)
  simp only [mult,factor,Nat.zero_add,Nat.mul_one,Nat.choose_zero_right,Nat.cast_one,
    div_one,pow_one,length]
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [show 1/4*(4*N:ℝ) = N by ring]
  exact_mod_cast hc

theorem Components.first {D : Band U μ (flux N 2) 2 n} {x : ℕ → E} {c : ℕ → Op E}
    (V : Components D B (length N) x) (h : Tests D c)
    (h₀ : ‖c 0‖ ≤ 1) (hn : 1 ≤ N) :
    ‖c 2 D.w‖^2 ≤ 16*‖x 1‖^2 := by
  have he := V.recurrence h (by decide : 0 ≤ 1) 1
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    entry_zero _ _ (Nat.zero_le (flux N 2)),V.at_zero] at he
  have hv : mult (flux N 2) (length N) 0 1 • c 2 D.w = -c 0 (x 1) :=
    add_eq_zero_iff_eq_neg.mp he
  have hm := two_modes hn
  have hu : 1/4*‖c 2 D.w‖ ≤ ‖x 1‖ := by
    apply (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
    rw [← Real.norm_of_nonneg (show 0 ≤ mult (flux N 2) (length N) 0 1 by linarith),
      ← norm_smul,hv,norm_neg]
    exact ((c 0).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h₀)
  linarith only [pow_le_pow_left₀ (by positivity) hu 2]

variable [IsProbabilityMeasure μ] {P : Stack O p μ 2 N}

theorem Sectors.first (D : Sectors P B) (h : Radial μ) (hN : 1 ≤ N) :
    P.occ false N 2 ≤ 16*spin N N 1 := by
  obtain ⟨x,hx,_⟩ := D.full le_rfl hN
  rw [P.occ_eq _ le_rfl (by unfold flux; omega),spin,
    ← hx.weight _ P.moments h le_rfl]
  exact hx.first (contractions P le_rfl hN) (P.modes.unit 0 (Nat.zero_le _)) hN

end Laughlin.Split
