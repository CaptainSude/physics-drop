import Laughlin.AOne

/-!
# Uniform hypotheses for the changing scalar Hilbert spaces

The reference W is integrable and independent of k. Only a one-sided
pointwise bound by W is needed in addition to the lower floor and A₁.
-/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Function Real
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ρ : Y → Y → ℝ}
  {p : ℕ} {w W : Y → ℝ} {c D K : ℝ}

/-- The exponent p is the real dimension. -/
structure Space (ν : Measure Y) (ρ : Y → Y → ℝ) (p : ℕ) : Prop where
  dim : 1 ≤ p
  meas : Measurable (uncurry ρ)
  symm : ∀ x y, ρ x y = ρ y x
  nn : ∀ x y, 0 ≤ ρ x y
  unit : ∀ x y, ρ x y ≤ 1
  volume : ∀ y r, 0 < r → ν.real {x | ρ y x ≤ r} ≤ r^p

theorem Space.at_point (G : Space ν ρ p) (y) : Measurable (ρ y) :=
  G.meas.comp (measurable_const.prodMk measurable_id)

structure Window (ν : Measure Y) (ρ : Y → Y → ℝ) (p : ℕ)
    (W : Y → ℝ) (c D K : ℝ) (w : Y → ℝ) : Prop where
  cpos : 0 < c
  factor : 1 ≤ D
  k_nn : 0 ≤ K
  positive : ∀ x, 0 < w x
  meas : Measurable w
  int : Integrable w ν
  low : ∀ᵐ x ∂ν, c ≤ w x
  high : ∀ᵐ x ∂ν, w x ≤ D * W x
  box : AOne ν ρ p w K

structure Chain (ν : Measure Y) (ρ : Y → Y → ℝ) (p : ℕ)
    (W : Y → ℝ) (c D K : ℝ) (w : ℕ → Y → ℝ) : Prop where
  space : Space ν ρ p
  reference : Window ν ρ p W c D K W
  terms : ∀ k, Window ν ρ p W c D K (w k)
  conv : ∀ᵐ x ∂ν, Tendsto (fun k ↦ w k x) atTop (𝓝 (W x))

theorem Chain.fixed {F} (H : Chain ν ρ p W c D K F) :
    Chain ν ρ p W c D K (fun _ ↦ W) :=
  ⟨H.space,H.reference,fun _ ↦ H.reference,Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩

theorem Chain.subseq {F} (H : Chain ν ρ p W c D K F) {l : ℕ → ℕ} (hl : StrictMono l) :
    Chain ν ρ p W c D K (F ∘ l) :=
  ⟨H.space,H.reference,fun k ↦ H.terms (l k),
    H.conv.mono fun _ ht ↦ ht.comp hl.tendsto_atTop⟩

open Motion Tracer
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {n : ℕ} {d : X → X → ℝ} {δ : ℝ} {L : ℕ → ℝ} {F : ℕ → Config X (n+1) → ℝ}

def limit (d : X → X → ℝ) (m : ℕ) (x : Config X m) := weight (matrix d x)
def floor (m : ℕ) (D : ℝ) := singular (degree m) 2 / D

theorem sphere (G : SphereArea μ d) (n : ℕ) :
    Space (configMeasure μ (n+1)) (Weighted.ρ d (n+1)) (2*(n+1)) :=
  ⟨by omega,rho_meas G _,rho_sym G,rho_nn G,rho_unit G,fun y _ ↦ rho_volume G y⟩

theorem all_windows (G : SphereArea μ d) (hn : n+1 < 6) (hD : 1 ≤ D)
    {w : Config X (n+1) → ℝ} (hm : Measurable w)
    (hi : Integrable w (configMeasure μ (n+1))) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (upper : ∀ x, w x ≤ D*regularized d δ x) (lower : ∀ x, regularized d δ x ≤ D*w x) :
    Window (configMeasure μ (n+1)) (Weighted.ρ d (n+1)) (2*(n+1)) (limit d (n+1))
      (floor (n+1) D) D (boxCost n D) w := by
  have hp := zero_lt_one.trans_le hD
  have hw (x) : 0 < w x := pos_of_mul_pos_right ((weight_pos _).trans_le (lower x)) hp.le
  refine ⟨div_pos (singular_pos ..) hp,hD,box_nn ..,hw,hm,hi,?_,?_,
    local_average G hn hd hD hi (fun x ↦ (hw x).le) upper lower⟩
  · filter_upwards [G.toGeometry.ae_regular n] with x hx
    rw [floor,div_le_iff₀ hp,← flat_weight,mul_comm]
    apply le_trans _ (lower x)
    apply weight_anti
    intro i j
    refine ⟨soft_pos hx hd i j,?_⟩
    by_cases h : i = j
    · simp [h,soften,flat]
    simp only [soften,flat,matrix,if_neg h]
    linarith [G.unit (x i) (x j)]
  filter_upwards [G.toGeometry.ae_regular n] with x hx
  exact (upper x).trans (mul_le_mul_of_nonneg_left (weight_soft hx (matrix_diag d x) hd) hp.le)

theorem from_magnetic (G : SphereArea μ d) (hn : n+1 < 6)
    (H : Magnetic L (matrix d) F D) (hm : ∀ k, Measurable (F k)) :
    Chain (configMeasure μ (n+1)) (Weighted.ρ d (n+1)) (2*(n+1)) (limit d (n+1))
      (floor (n+1) D) D (boxCost n D) F := by
  have h := diffuse G.toGeometry hn H hm
  refine ⟨sphere G n,?_,?_,(G.toGeometry.ae_regular n).mono fun _ hx ↦ H.fixed_limit hx⟩
  · apply all_windows G hn H.constant (measurable_weight G.meas _) h.limit_integrable
      (le_refl 0) zero_le_one
    all_goals
      intro x
      rw [regularized_zero]
      exact le_mul_of_one_le_left (weight_pos _).le H.constant
  intro k
  exact all_windows G hn H.constant (hm k) (h.integrable k) (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith [H.start k])) (H.upper k) (H.lower k)

end Laughlin.Weighted

