import Laughlin.Simulation

/-! # Comparing a fixed coefficient without a bound on the ambient flux -/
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
  [IsProbabilityMeasure μ]

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {A : Op E} {a b g r : ℝ} {k : ℕ}
open Filter
open scoped Topology

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem norm_from_square (x y : E) :
    |‖x‖-‖y‖| ≤ √|‖x‖^2-‖y‖^2| := by
  apply le_sqrt_of_sq_le
  rw [sq_sub_sq,abs_mul,sq]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (abs_sub ..).trans_eq (by simp)
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in

theorem pair_error (x y z t : E) :
    |‖x‖-‖y‖| ≤ ‖z-x‖ + √|‖z‖^2-‖t‖^2| + ‖t-y‖ := by
  have h : |‖x‖-‖z‖| ≤ ‖z-x‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le ..
  linarith only [h,abs_norm_sub_norm_le t y,norm_from_square z t,
    abs_sub_le ‖x‖ ‖z‖ ‖t‖,abs_sub_le ‖x‖ ‖t‖ ‖y‖]

theorem agreement (L : Stack O p μ 2 N) (sym : ∀ x y, O.d x y = O.d y x)
    (T : Interaction O ν) (hg : 0 < g) (gap : S.band g) (hn : 1 ≤ n) (hk : n ≤ N)
    {G : ℕ → Op E} {x y : ℕ → E} {M ε : ℝ}
    (h : Budget C g M k ε a) (hM : 0 ≤ M)
    (hm : ∀ d, 1 ≤ d → d ≤ k → Tame O (near O p (√n/4)) M (G d))
    (hx : Chain S G x) (hy : Chain S G y)
    (h₁ : x 0 = (L.band N le_rfl).w) (h₂ : y 0 = (L.band n hk).w) :
    |‖x k‖-‖y k‖| ≤ ε + √(remainder C g n * (2*a*a)) + ε := by
  obtain ⟨A,ha,he,hf⟩ := h.apply hg gap hM hm hx hy k le_rfl
  apply (pair_error _ _ (A (x 0)) (A (y 0))).trans
  apply add_le_add (add_le_add he (sqrt_le_sqrt _)) hf
  rw [h₁,h₂]
  exact squares L sym T hg gap hn hk le_rfl ha

theorem agree_eventually (hC : 1 ≤ C) (hg : 0 < g) {M ε : ℝ} (hm : 0 ≤ M) (k : ℕ)
    (he : 0 < ε) :
    ∃ δ a, Budget C g M k δ a ∧ ∀ᶠ n : ℕ in atTop,
      δ + √(remainder C g n * (2*a*a)) + δ ≤ ε := by
  obtain ⟨a,_,ha⟩ := design hC hg hm k (show 0 < ε/3 by positivity)
  refine ⟨ε/3,a,ha,?_⟩
  have ht := ((remainder_zero hC hg).mul_const (2*a*a)).sqrt
  rw [zero_mul,sqrt_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n h
  linarith

end Laughlin.Split
