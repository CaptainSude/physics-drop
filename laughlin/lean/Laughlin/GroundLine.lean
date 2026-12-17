import Laughlin.ZeroMode
import Laughlin.Mobile
import Laughlin.TracerLaw

/-! # Exact ground line for positive coupling

Positivity and polynomial divisibility suffice. No estimate on the
density of near-collisions or lower bound on the coupling is used.
-/
noncomputable section
namespace Laughlin
open MeasureTheory Filter Motion Tracer Weighted Forms

variable {X L : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] {n : ℕ} {N : ℕ → ℕ}
  {W : Config X (n+1) → ℝ} {ℓ K R g U E V : ℝ}

attribute [local instance] Trial.normed Trial.inner Trial.real Trial.tower
attribute [local instance] Jets.Electrons.normed Jets.Electrons.inner Jets.Electrons.finite
  Jets.Electrons.out Jets.Electrons.outSpace

theorem Motion.Trial.zero_off [IsProbabilityMeasure μ] {b : ℕ}
    (T : Trial μ d b ℓ K R g W V U E) (G : SphereArea μ d)
    (hg : 0 < g) (he : E = 0) : V = 0 := by
  have hp : (∫ x, T.p x ∂configMeasure μ (n+1)) = 0 := by
    have h := add_eq_zero_iff_of_nonneg T.F.total_nn (mul_nonneg hg.le (integral_nonneg (μ := configMeasure μ (n+1)) T.nn))
    exact (mul_eq_zero.mp (h.mp (T.total.symm.trans he)).2).resolve_left hg.ne'
  have ha := (integral_eq_zero_iff_of_nonneg T.nn T.int).mp hp
  rw [T.mass,Field.mass]
  apply integral_eq_zero_of_ae
  filter_upwards [ha,G.toGeometry.ae_regular n] with A h₁ h₂
  exact (T.electrons.readout A h₂).some.zero.mp h₁

theorem Weighted.Sobolev.Smooth.integrable_weight {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {m p : ℕ} {ρ : Y → Y → ℝ} {S : Sobolev ν m} (T : S.Smooth ρ p) {w : Y → ℝ}
    (hw : ∀ x, 0 < w x) (hm : Measurable w) (hi : Integrable w ν)
    {f} (hf : T.test f) : S.Domain w f := by
  have hu := T.regular hf
  obtain ⟨B,hB⟩ := T.bounded hf
  have h := hi.mul_const B
  refine ⟨hu,h.mono' (hm.mul ((S.meas hu).norm.pow_const 2)).aestronglyMeasurable ?_,
    h.mono' (hm.mul (S.dmeas' hu)).aestronglyMeasurable ?_⟩
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (norms_nn _)).trans (hB x)) (hw _).le
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw _).le (norms_nn _))]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (hB x)) (hw _).le

variable [IsProbabilityMeasure μ]
  {H : ℕ → Type*} {α : ℕ → Type*} {k : ℕ}
  [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
  {P : Form (H k) (α k)} {J : Identification L (H k)}

namespace Motion.Calculus
variable {A : Calculus μ d (n+1) L} {F : Plasma.Family μ d N (n+1)}
local notation "σ" => configMeasure μ (n+1)

theorem finite_domain {u} (hu : A.smooth.test u) (F : Plasma.Family μ d N (n+1)) (k) :
    A.S.Domain (F.W k) u := by
  apply A.smooth.integrable_weight (F.positive k) (F.measurable k) _ hu
  exact (F.finite_mass k).1.const_mul _

theorem finite_embedded {u} (hu : A.smooth.test u) (F : Plasma.Family μ d N (n+1)) (k) :
    ∀ᵐ x ∂σ, A.ι (A.embed F k u) x = liftFn (F.W k) u x := by
  have hd := finite_domain hu F k
  rw [embed,Sobolev.Sector.image _ hd]
  exact (Sobolev.pack_record (F.measurable k) (F.positive k) hd).2 0

namespace AtSize
variable (D : A.AtSize (H := H) (α := α) F k K R g P J)
include D

theorem lift {f} (hf : A.smooth.test f) :
    ∃ a, P.good a ∧ P.state a = J.up (A.embed F k f) ∧ P.energy a = A.S.energy (F.W k) f := by
  obtain ⟨a,ha,he,U,T,ht,hp⟩ := D.pure _ hf
  have hn : 1 ≤ N k := Nat.one_le_iff_ne_zero.mpr (F.system k).electrons
  exact ⟨a,ha,he,(T.exact_restriction A.geometry (by omega) (Real.exp_pos _) hp).trans
    (T.aligned hn (Real.exp_pos _) ht)⟩

/-- Single-valuedness is automatic if the core is indexed by its vectors. -/
theorem project_zero (hg : 0 < g)
    (single : ∀ a b, P.good a → P.good b → P.state a = P.state b → P.energy a = P.energy b)
    {a} (ha : P.good a) (hz : P.energy a = 0) :
    ∃ f : Config X (n+1) → ℂ, A.smooth.test f ∧ J.down (P.state a) = A.embed F k f ∧
      P.state a = J.up (J.down (P.state a)) ∧ (f =ᵐ[σ] fun _ ↦ ∫ x, f x ∂σ) := by
  obtain ⟨f,hf,hj,U,T,_⟩ := D.decompose _ ha
  have he := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (T.zero_off A.geometry hg hz)))
  refine ⟨f,hf,hj,by rw [hj,← he],?_⟩
  obtain ⟨b,hb,hs,ht⟩ := D.lift hf
  have hE := (single b a hb ha (hs.trans he.symm)).trans hz
  exact A.green.rigidity (F.positive k) (finite_domain hf F k) (ht.symm.trans hE)

end AtSize
end Motion.Calculus
end Laughlin
