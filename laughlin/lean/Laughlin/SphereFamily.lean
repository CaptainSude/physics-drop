import Laughlin.Cells
import Laughlin.TracerLaw

/-! # Removing the initial segment of small systems -/
noncomputable section
namespace Laughlin.Transport
open Sphere MeasureTheory Tracer Tracer.Plasma Filter Real Finset
open scoped Topology
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {m n : ℕ}

def logRadius (n : ℕ) := log (n:ℝ) / 2

theorem radius_grows : Tendsto logRadius atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)

theorem units_at (n : ℕ) : Units (n+2) (exp (-logRadius (n+2))) := by
  refine ⟨exp_pos _,?_⟩
  have hp : 0 < ((n+2:ℕ):ℝ) := by positivity
  rw [← exp_nat_mul,logRadius,show (↑(2:ℕ):ℝ)*-(log (n+2:ℕ)/2) = -log (n+2:ℕ)
    by push_cast; ring,exp_neg,exp_log hp,mul_inv_cancel₀ hp.ne']

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem separated_reference (B : Axes μ d R) (m : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ∃ (A : Fin (m+1) → X) (b : ℝ), Scales d A b u := by
  obtain ⟨A,hA⟩ := (B.area.toGeometry.ae_regular m).exists
  let f (ij : Fin (m+1) × Fin (m+1)) := matrix d A ij.1 ij.2
  have hp (ij) : 0 < f ij := by
    by_cases he : ij.1 = ij.2
    · simp [f,matrix,he]
    exact hA _ _ he
  obtain ⟨a,_,ha⟩ := exists_min_image univ f univ_nonempty
  have hf := zero_lt_one.trans_le (factor_ge (m+1))
  let b := min (f a / 2) ((1/2)/Tracer.factor (m+1))
  refine ⟨A,b,lt_min (half_pos (hp _)) (by positivity),?_,hu,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hf).mp (min_le_right ..)
  intro i j hij
  have ht := ha (i,j) (mem_univ _)
  rw [show f (i,j) = d (A i) (A j) by simp [f,matrix,hij]] at ht
  have hb : b ≤ f a / 2 := min_le_left _ _
  linarith only [ht,hb]

/-- The same bulk and one-orbital input K works for every sufficiently
large size, with arbitrary distinct pin positions. The index n denotes
N−2 in Supply and Specimen. -/
structure Systems (B : Axes μ d R) (m : ℕ) : Prop where
  full : Full B
  uniform : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, Supply B n m K

theorem Systems.family (S : Systems B (m+1)) :
    ∃ j : ℕ, Nonempty (Family μ d (fun k ↦ k+j) (m+1)) := by
  obtain ⟨K,hk,h⟩ := S.uniform
  obtain ⟨Q,_⟩ := Design.exists_for (m+1) zero_lt_one 8
  obtain ⟨W⟩ := exists_cutoff hk Q.positive Q.C (m+1)
  obtain ⟨A,b,hs⟩ := separated_reference B m W.onset
  have hg := radius_grows.comp (tendsto_add_atTop_nat 2)
  have hl : Tendsto (fun k : ℕ ↦ W.R*exp (-logRadius (k+2))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul W.R
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((h.and (hg.eventually (eventually_ge_atTop 2))).and
    (hl.eventually_le_const hs.macro_pos))
  have he k := hj (k+j) (Nat.le_add_left _ _)
  refine ⟨j+2,⟨{ ref := A
                 L := fun k ↦ logRadius (k+j+2)
                 start := fun k ↦ (he k).1.2
                 grows := hg.comp (tendsto_add_atTop_nat j)
                 b := b
                 R := W.R
                 scales := hs
                 Q := W.budget hk Q.positive Q.large
                 system := fun k ↦ (he k).1.1.input Q hk W S.full (units_at _) (he k).2
                   (hs.half.trans (by norm_num)) }⟩⟩

end Laughlin.Transport
