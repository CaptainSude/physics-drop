import Laughlin.BareLeakage

/-! # Passing from time-dependent commutators to the excited mass -/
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

open Resolution
open scoped Classical
variable {w : E} {M κ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem unit_apply (ha : ‖A‖ ≤ 1) (hu : ‖w‖ = 1) : ‖A w‖ ≤ 1 :=
  (A.le_opNorm _).trans (by rwa [hu,mul_one])

theorem symmetric (ha : U.J * A = A * U.J) (hs : Herm A) (w x : E) :
    ⟪U.J w,A x⟫ = ⟪U.J (A w),x⟫ := by
  rw [hs]; exact congrArg (⟪·,x⟫) (DFunLike.congr_fun ha.symm w)

theorem excited_mass (hw : w ∈ F) (hu : ‖w‖ = 1)
    (ha : ‖A‖ ≤ 1) (he : U.J * A = A * U.J) (hs : Herm A)
    (hb : ‖B‖ ≤ 1) (hi : U.J * B = B * U.J) (hf : Herm B)
    (hv : 0 < v) (hg : 0 < g) (gap : S.band g) (hk : 0 < κ) (hd : 0 ≤ d)
    (hm : 1 ≤ M) (ht : ‖S.generator (A w)‖ ≤ M)
    (hl : ∀ t, ‖minus B (U.τ t A)‖ ≤ M*exp (-κ*d)*exp (v*|t|)) :
    |⟪A w,B w⟫ - ⟪B w,F.starProjection (A w)⟫| ≤ Pole.attenuation v g κ d*M := by
  have h : Pole.LR v κ d M (Pole.sine (excited α) S.ω (S.atom (B w) (A w))) := by
    intro t ht'
    have he' := hl (-t)
    rw [abs_neg] at he'
    simpa only [abs_of_nonneg ht'] using
      U.sine_bound t hw hu (symmetric hi hf w) (symmetric he hs w) (hl t) he'
  have h₁ := (S.mass_off (B w) (A w)).trans
    ((mul_le_one₀ (unit_apply hb hu) (norm_nonneg _) (unit_apply ha hu)).trans hm)
  have h₂ := (S.first_moment (B w) (A w)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (unit_apply hb hu)).trans ht)
  have hc := Pole.exponential_clustering hv hg hk hd (zero_le_one.trans hm)
    h₁ (S.excited_gap gap) h h₂
  rw [excited,sum_erase_eq_sub (mem_univ (0:α))] at hc
  simp only [atom,S.ground,← inner_sum,S.complete] at hc
  rwa [real_inner_comm (A w)] at hc

theorem comparison {a b c : ℝ} (hw : w ∈ F) (hu : ‖w‖ = 1) (hb : ‖B‖ ≤ 1)
    (h₁ : |⟪A w,B w⟫ - ⟪B w,F.starProjection (A w)⟫| ≤ a)
    (h₂ : ‖F.starProjection (A w) - b • w‖ ≤ c) :
    |⟪A w,B w⟫ - ⟪w,A w⟫ * ⟪w,B w⟫| ≤ a + (c+c) := by
  have aux (z) (hz : ‖z‖ ≤ 1) : |⟪z,F.starProjection (A w)⟫ - b * ⟪z,w⟫| ≤ c := by
    rw [← real_inner_smul_right,← inner_sub_right]
    exact (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hz).trans h₂)
  have he := aux w hu.le
  rw [← F.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hw,
    real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at he
  have hi := aux (B w) (unit_apply hb hu)
  rw [real_inner_comm w] at hi
  have hf : |(⟪w,A w⟫-b)*⟪w,B w⟫| ≤ c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((Flow.matrix_bound w w B).trans (by rwa [hu,mul_one,mul_one]))).trans he
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp hi).1,(abs_le.mp hi).2,(abs_le.mp hf).1,(abs_le.mp hf).2]

end Laughlin.Bulk

