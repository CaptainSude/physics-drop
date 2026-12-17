import Laughlin.GroundLine

/-! # The scalar graph at a fixed positive magnetic length

There is no restriction on the number of tracers. The bounds here
are deliberately allowed to depend on the system size.
-/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Motion Tracer Real
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ρ : Y → Y → ℝ}
  {p m : ℕ} {W : Y → ℝ} {c C K : ℝ}

theorem bounded_window [IsFiniteMeasure ν] (G : Space ν ρ p)
    (hw : ∀ x, 0 < W x) (hm : Measurable W) (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ᵐ x ∂ν, c ≤ W x) (hu : ∀ x, W x ≤ C) :
    Window ν ρ p W c 1 (C/c) W := by
  have hi := Integrable.of_bound (μ := ν) hm.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs,abs_of_pos (hw x)]; exact hu x)
  refine ⟨hc,le_rfl,by positivity,hw,hm,hi,hl,by simp,?_⟩
  filter_upwards [hl] with y hy
  intro r hr
  let B := {x | ρ y x ≤ r}
  have h : C ≤ C / c * W y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left hy hC.le
  apply (integral_mono (hi.integrableOn (s := B)) (integrable_const C) hu).trans
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul h (G.volume y r hr) measureReal_nonneg (hC.le.trans h)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} {n : ℕ} {N : ℕ → ℕ}

theorem finite_window (F : Plasma.Family μ d N (n+1)) (k) :
    ∃ c K, Window (configMeasure μ (n+1)) (Weighted.ρ d (n+1)) (2*(n+1)) (F.W k) c 1 K (F.W k) := by
  have H := F.magnetic
  have G := (F.system k).geo
  have hp := zero_lt_one.trans_le H.constant
  have hd : exp (-F.L k) ≤ 1 := exp_le_one_iff.mpr (by linarith [F.start k])
  let c := floor (n+1) F.constant
  let C := F.constant * singular (degree (n+1)) (exp (-F.L k))
  refine ⟨c,C/c,bounded_window (sphere G n) (F.positive k) (F.measurable k)
    (div_pos (singular_pos ..) hp) (mul_pos hp (singular_pos ..)) ?_ ?_⟩
  · filter_upwards [G.toGeometry.ae_regular n] with x hx
    unfold c floor
    rw [div_le_iff₀ hp,← flat_weight,mul_comm]
    apply le_trans _ (H.lower k x)
    apply weight_anti
    intro i j
    refine ⟨soft_pos hx (exp_pos _).le i j,?_⟩
    by_cases h : i = j
    · simp [h,soften,flat]
    simp only [soften,flat,matrix,if_neg h]
    linarith only [hd,G.unit (x i) (x j)]
  intro x
  exact H.ceiling k (fun i j hij ↦ by rw [matrix,if_neg hij]; exact (G.area _).nn _)

theorem zero_limit [IsFiniteMeasure ν] {S : Sobolev ν m} (G : Space ν ρ p)
    (H : Window ν ρ p W c 1 K W) (A : S.Green ρ p) (R : S.Rellich)
    {a : ℕ → Y → ℂ} {x : Lp ℂ 2 ν} (ha : ∀ j, S.Domain W (a j))
    (ht : Tendsto (fun j ↦ vector ν W (a j)) atTop (𝓝 x))
    (he : Tendsto (fun j ↦ S.energy W (a j)) atTop (𝓝 0)) :
    ∃ z : ℂ, ∀ᵐ y ∂ν, x y = (√(W y) : ℂ)*z := by
  have h := (ht.norm.pow 2).add he
  obtain ⟨D,hD⟩ := h.bddAbove_range
  have hb (j) : S.total W (a j) ≤ D := by
    rw [(ha j).split,← vector_sq H (ha j)]
    exact hD (Set.mem_range_self _)
  have F : Chain ν ρ p W c 1 K (fun _ ↦ W) :=
    ⟨G,H,fun _ ↦ H,Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩
  obtain ⟨j,hj,v,hv,hv',E,hE,hE'⟩ := compact A R F ha hb
  have hz : S.energy W v = 0 :=
    le_antisymm (hE.trans_eq (tendsto_nhds_unique hE' (he.comp hj.tendsto_atTop))) (H.energy_nn _ _)
  have hx := tendsto_nhds_unique (ht.comp hj.tendsto_atTop) hv'
  rw [hx]
  refine ⟨∫ y, v y ∂ν,?_⟩
  filter_upwards [as_function H hv,A.rigidity H.positive hv hz] with y hy h
  rw [hy,liftFn,h]

end Laughlin.Weighted
