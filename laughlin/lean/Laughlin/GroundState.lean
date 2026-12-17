import Laughlin.Recouple

/-!
# The fixed space of the full resolvent and the tracer probability law

For any positive coupling a zero mode is a constant complex multiple
of the distinguished line section. The proof uses approximating form
core sequences, including when the eigenvector is not a core test.
-/
noncomputable section
namespace Laughlin.Motion.Calculus.AtSize
open MeasureTheory Filter Weighted Tracer Forms Real
open scoped Topology

variable {X L : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {H : ℕ → Type*} {α : ℕ → Type*} {n k : ℕ} {N : ℕ → ℕ} {g K R : ℝ}
  [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
  {P : Form (H k) (α k)} {J : Identification L (H k)} {x : H k}
  {A : Calculus μ d (n+1) L} {F : Plasma.Family μ d N (n+1)}
  (D : A.AtSize (H := H) (α := α) F k K R g P J)
local notation "σ" => configMeasure μ (n+1)

include D

theorem kernel (hg : 0 < g) (hx : P.R x = x) :
    x = J.up (J.down x) ∧ ∃ c : ℂ, ∀ᵐ y ∂σ, A.ι (J.down x) y = (√(F.W k y) : ℂ)*c := by
  obtain ⟨a,ha,ht,he⟩ := P.approximate_fixed hx
  choose u hu hu' U T hT using fun j ↦ D.decompose _ (ha j)
  have HW := from_family F k
  obtain ⟨c,C,hb⟩ := fixed_control (μ := μ) K R HW hg
  obtain ⟨c',K',B⟩ := finite_window F k
  have h (j) :
      ‖P.state (a j) - J.up (J.down (P.state (a j)))‖^2 ≤ c * P.energy (a j) ∧
      A.S.energy (F.W k) (u j) ≤ C * P.energy (a j) := by
    have hh := hb _ _ _ (T j)
    rw [(T j).aligned HW.electrons HW.positive (hT j)] at hh
    rw [hu' j]
    exact hh
  have hj := (J.down.continuous.tendsto _).comp ht
  constructor
  · have hm := (ht.sub ((J.up.continuous.tendsto _).comp hj)).norm.pow 2
    have hz := le_of_tendsto_of_tendsto' hm (he.const_mul c) (fun j ↦ (h j).1)
    rw [mul_zero] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp ((sq_nonpos_iff _).mp hz))
  have hd j := finite_domain (hu j) F k
  refine zero_limit (sphere A.geometry n) B A.green A.rellich hd ?_ ?_
  · apply ((A.ι.continuous.tendsto _).comp hj).congr
    intro j
    change A.ι (J.down (P.state (a j))) = _
    rw [hu' j,embed,Sobolev.Sector.image _ (hd j)]
  apply squeeze_zero (fun j ↦ B.energy_nn _ _) (fun j ↦ (h j).2)
  simpa only [mul_zero] using he.const_mul C

theorem ground (B : Contact.Charts A) (h : A.smooth.test 1) :
    ∃ x, P.R x = x ∧ x ≠ 0 ∧ x = J.up (A.embed F k 1) := by
  obtain ⟨a,ha,hx,he⟩ := D.lift h
  rw [B.one_energy h] at he
  refine ⟨_,P.fixed ha he,?_,hx⟩
  intro hz
  have hh := congrArg (fun z ↦ ‖z‖) (hx.symm.trans hz)
  simp only [J.up.norm_map,norm_zero] at hh
  have hzero := norm_eq_zero.mp hh
  obtain ⟨y,hy,hy'⟩ := ((finite_embedded h F k).and
    (Lp.coeFn_zero ℂ 2 σ)).exists
  rw [hzero,map_zero,hy'] at hy
  have hp := F.positive k y
  simp [liftFn] at hy
  exact Complex.ofReal_ne_zero.mpr (sqrt_pos_of_pos hp).ne' hy.symm

theorem distribution (hg : 0 < g) (hx : P.R x = x) (hu : ‖x‖ = 1) :
    ∀ᵐ y ∂σ, ‖A.ι (J.down x) y‖^2 = normalized σ (Plasma.Z μ d (N k)) y := by
  obtain ⟨he,c,hc⟩ := D.kernel hg hx
  have he' : ‖A.ι (J.down x)‖ = 1 := by
    rw [A.ι.norm_map,← J.up.norm_map,← he,hu]
  have hm : ∀ᵐ y ∂σ, ‖A.ι (J.down x) y‖^2 = F.W k y * ‖c‖^2 := by
    filter_upwards [hc] with y hy
    rw [hy,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
      mul_pow,sq_sqrt (F.positive k y).le]
  have hn : (∫ y, F.W k y ∂σ)*‖c‖^2 = 1 := by
    rw [← integral_mul_const,← integral_congr_ae hm,← l2_sq,he',one_pow]
  have hne := left_ne_zero_of_mul_eq_one hn
  filter_upwards [hm] with y hy
  rw [hy,← F.norm_eq,normalized,eq_div_iff hne]
  linear_combination (F.W k y)*hn


theorem unit_ground (B : Contact.Charts A) (h : A.smooth.test 1) :
    ∃ x, P.R x = x ∧ ‖x‖ = 1 := by
  obtain ⟨v,hv,hv',_⟩ := D.ground B h
  exact ⟨‖v‖⁻¹ • v,by rw [map_smul,hv],by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv')),
      inv_mul_cancel₀ (norm_pos_iff.mpr hv').ne']⟩

/-- A single odd transposition already excludes zero energy. -/
theorem odd (hg : 0 < g) (hx : P.R x = x)
    (e : Equiv.Perm (Fin (n+1))) (hs : ∀ z : L, ∀ᵐ y ∂σ, A.ι z (y ∘ e) = - A.ι z y) :
    x = 0 := by
  obtain ⟨he,c,hc⟩ := D.kernel hg hx
  have ht := (Six.equiv_reindex (ν := μ) e).quasiMeasurePreserving.ae hc
  have hz : A.ι (J.down x) = 0 := by
    apply Lp.ext
    filter_upwards [hc,ht,hs (J.down x),Lp.coeFn_zero ℂ 2 σ] with y hy h' hy' hy0
    change A.ι (J.down x) (y ∘ e) = (√(F.W k (y ∘ e)) : ℂ)*c at h'
    have hw : F.W k (y ∘ e) = F.W k y := Plasma.symmetry _ _ _ y e
    rw [hy',hw,← hy] at h'
    rw [hy0]
    change A.ι (J.down x) y = 0
    linear_combination -h' / 2
  have hxz : J.down x = 0 := A.ι.injective (hz.trans (map_zero A.ι).symm)
  rw [he,hxz,map_zero]

end Laughlin.Motion.Calculus.AtSize
