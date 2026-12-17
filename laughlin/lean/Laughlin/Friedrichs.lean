import Laughlin.ContactCharts

/-! # The antisymmetric limit is the Friedrichs realization -/
noncomputable section
namespace Laughlin.Contact
open MeasureTheory Filter Set Motion Weighted Tracer
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m n : ℕ}
  {S : Sobolev ν m} {w : Y → ℝ} {a b : (Y → ℂ) → Prop}

theorem core_of_closure (h : S.Core w a) (ht : ∀ u, b u → a u)
    (hc : ∀ u, a u → S.pack w u ∈ closure (S.pack w '' {u | b u})) :
    S.Core w b := by
  refine ⟨fun _ hu ↦ h.1 _ (ht _ hu),?_⟩
  intro u hu
  obtain ⟨c,he,hl⟩ := h.2 u hu
  have hm := isClosed_closure.mem_of_tendsto hl (Eventually.of_forall fun j ↦ hc _ (he j))
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff_seq_limit.mp hm
  choose q hq hq' using hx
  exact ⟨q,hq,hx'.congr fun j ↦ (hq' j).symm⟩

def radius (j : ℕ) : ℝ := 1/(j+1)
theorem radius_pos (j) : 0 < radius j := by unfold radius; positivity

variable {X L : Type*} {d : X → X → ℝ} {A : Config X m}

theorem eventually_far (ha : Positive (matrix d A)) :
    ∀ᶠ j in atTop, Far d (radius j) A := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
  rw [mul_zero] at ht
  apply (pairs m).eventually_all.mpr
  intro e he
  have h := ha e.1 e.2 (Finset.mem_filter.mp he).2
  rw [Tracer.matrix,if_neg (Finset.mem_filter.mp he).2] at h
  exact ht.eventually_le_const h

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {M : Calculus μ d (n+1) L} {u : Config X (n+1) → ℂ}

namespace Charts
variable (P : Charts M) (hn : n+1 < 6) (hu : M.smooth.test u)
include hn hu

theorem cutoff_limit (ha : Alternating u) :
    Tendsto (fun j ↦ M.S.pack (Weighted.limit d (n+1)) (P.T.trim d (radius j) u))
      atTop (𝓝 (M.S.pack (Weighted.limit d (n+1)) u)) := by
  let W := Weighted.limit d (n+1)
  let v := fun j ↦ P.T.trim d (radius j) u
  let σ := configMeasure μ (n+1)
  have H := limit_window M.geometry hn
  have had := (M.core hn).1 u hu
  have hd (j) : M.S.Domain W (v j) := (M.core hn).1 _ (P.multiply _ (radius_pos j) _ hu)
  have hz j := M.rules.record_sub (Sobolev.pack_record H.meas H.positive (hd j))
    (Sobolev.pack_record H.meas H.positive had)
  have hi j := (hz j).domain H.positive
  obtain ⟨C,hC,hLip⟩ := P.lipschitz u hu
  have hv := vanishes M.geometry ha hC hLip
  let B : ℝ := ((n+1 : ℕ) : ℝ) * (2 * (2*P.T.cost (n+1) C)^2)
  have hg : Integrable (fun x ↦ 6 * (W x * M.S.density u x) + W x*(2*B)) σ :=
    (had.int.const_mul 6).add (H.int.mul_const _)
  have hb j : ∀ᵐ x ∂σ, ‖W x * M.S.density (v j-u) x‖ ≤
      6 * (W x * M.S.density u x) + W x*(2*B) := by
    filter_upwards [P.bounded (radius_pos j) hu hv hC,
      M.rules.density_sub (hd j).regular had.regular] with x hx hy
    have hp : 0 < W x := H.positive _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.le (show 0 ≤ M.S.density (v j-u) x from full_nn ..))]
    change M.S.density (v j) x ≤ 2*M.S.density u x + B at hx
    linarith only [mul_le_mul_of_nonneg_left hx hp.le,mul_le_mul_of_nonneg_left hy hp.le]
  have hs j : M.S.d (v j - u) =ᵐ[σ] M.S.d (v j) - M.S.d u := by
    have h := M.rules.d_add (hd j).regular (M.rules.smul (-1) had.regular)
    have h' := M.rules.d_smul (-1) had.regular
    simp only [neg_one_smul,← sub_eq_add_neg] at h h'
    filter_upwards [h,h'] with x hx hy
    rw [hx,Pi.add_apply,hy,Pi.neg_apply,Pi.sub_apply,sub_eq_add_neg]
  have ht : ∀ᵐ x ∂σ, Tendsto (fun j ↦ W x * M.S.density (v j-u) x) atTop (𝓝 0) := by
    filter_upwards [M.geometry.toGeometry.ae_regular n,ae_all_iff.mpr hs,
      ae_all_iff.mpr (fun j ↦ P.outside (radius_pos j) hu)] with x hx hdx hxx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_far hx] with j hj
    obtain ⟨h₁,h₂⟩ := hxx j hj
    change v j x = u x at h₁
    change M.S.d (v j) x = M.S.d u x at h₂
    simp [Sobolev.density,full,hdx j,Pi.sub_apply,h₁,h₂,norms]
  have ht' := tendsto_integral_of_dominated_convergence _ (fun j ↦ (hi j).int.aestronglyMeasurable)
    hg hb (f := fun _ ↦ 0) ht
  rw [integral_zero] at ht'
  change Tendsto (fun j ↦ M.S.total W (v j-u)) _ _ at ht'
  have he (j) : ‖M.S.pack W (v j) - M.S.pack W u‖^2 = M.S.total W (v j-u) := (hz j).norm H.positive
  simp_rw [← he] at ht'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht'.sqrt

omit hu in
include P in
theorem friedrichs (ha : ∀ u, M.smooth.test u → Alternating u) :
    M.S.Core (Weighted.limit d (n+1)) (Off d M.smooth.test) := by
  apply core_of_closure (M.core hn) (fun _ hu ↦ hu.1)
  intro f hf
  apply mem_closure_of_tendsto (P.cutoff_limit hn hf (ha _ hf))
  exact Eventually.of_forall fun j ↦ ⟨_,P.off (radius_pos j) hf,rfl⟩

end Charts
end Laughlin.Contact
