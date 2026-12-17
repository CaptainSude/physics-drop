import Laughlin.InnerRing

/-!
# Local indistinguishability of fixed angular occupations

Both the one-orbital occupation and the normally ordered occupation
with an additional electron fixed at the pole are included.
-/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {I X Y : Type*} {C g : ℝ} {O : Orbitals U I X C} {a : X}
  [MeasurableSpace Y] {ν : Measure Y} {N : ℕ}

theorem inside (hj : 16*(j+1) ≤ n) (hk : n ≤ N) (m : ℕ) :
    j ≤ flux N m ∧ ∃ x ∈ Set.Icc (0:ℝ) 1, (flux N m : ℝ)*x = j ∧ √N*√x ≤ √n/4 := by
  have hq : N ≤ flux N m := by unfold flux; omega
  have hp : 0 < (flux N m:ℝ) := by exact_mod_cast (show 0 < flux N m by omega)
  have hb : j ≤ flux N m := by omega
  let x := (j:ℝ)/flux N m
  have hh : 0 ≤ x := by unfold x; positivity
  have he : (flux N m:ℝ)*x = j := mul_div_cancel₀ _ hp.ne'
  refine ⟨hb,x,⟨hh,(div_le_one hp).mpr (by exact_mod_cast hb)⟩,he,?_⟩
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,div_pow,sq_sqrt (Nat.cast_nonneg _),
    sq_sqrt hh,sq_sqrt (Nat.cast_nonneg _)]
  have hx : (N:ℝ)*x ≤ j := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hh).trans_eq he
  linarith only [hx,show 16*(j:ℝ) ≤ n by exact_mod_cast (show 16*j ≤ n by omega)]

namespace Stack
variable (L : Stack O a μ m N)
def occ (pair : Bool) (k j : ℕ) := L.mean (L.modes.signal pair j) k

theorem occ_eq (pair : Bool) (hn : n ≤ N) (hj : j ≤ flux N m) :
    L.occ pair n j = ‖L.modes.c j 1 (L.modes.pre pair (L.band n hn).w)‖^2 := by
  rw [occ,mean_eq _ _ hn,Modes.read _ _ hj,real_inner_self_eq_norm_sq]

theorem occ_range (pair : Bool) (hn : n ≤ N) (hj : j ≤ flux N m) :
    L.occ pair n j ∈ Set.Icc (0:ℝ) 1 := by
  rw [L.occ_eq pair hn hj]
  have he (i) (hi : i ≤ flux N m) (x : E) (hx : ‖x‖ ≤ 1) :
      ‖L.modes.c i 1 x‖ ≤ 1 :=
    ((L.modes.c i 1).le_opNorm x).trans (mul_le_one₀ (L.modes.unit _ hi) (norm_nonneg _) hx)
  refine ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (he _ hj _ ?_)⟩
  cases pair
  · exact (L.band n hn).norm.le
  exact he _ (Nat.zero_le _) _ (L.band n hn).norm.le

theorem occupations [IsProbabilityMeasure μ] (sym : ∀ x y, O.d x y = O.d y x)
    (T : Interaction O ν) (hg : 0 < g) (gap : S.band g) (hm : m ≤ 3)
    (pair : Bool) (hj : 16*(j+1) ≤ n) (hk : n ≤ N) :
    |L.occ pair N j - L.occ pair n j| ≤ 4*((j:ℝ)+1)*remainder C g n := by
  obtain ⟨hb,x,hx,he,hr⟩ := inside hj hk m
  have ht := L.compare sym T hg gap hm (by omega) hk hr (L.modes.localize pair hx hb le_rfl)
    (L.modes.selfAdjoint pair hb _)
  have he' k (h : k ≤ N) : L.mean (bin (flux N m) x j • L.modes.signal pair j) k =
      bin (flux N m) x j * L.occ pair k j := by
    rw [occ,L.mean_eq _ h,L.mean_eq _ h,ContinuousLinearMap.smul_apply,real_inner_smul_right]
  rw [he' N le_rfl,he' n hk,← mul_sub,abs_mul,abs_of_nonneg (bin_nn hx _ _)] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*((j:ℝ)+1)))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (bin_lower hx hb he)

end Stack
end Laughlin.Rim
