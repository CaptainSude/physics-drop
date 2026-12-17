import Laughlin.CutoffDerivative

/-! # Estimates for both components of the oriented derivative -/
noncomputable section
namespace Laughlin.Contact
open Complex MeasureTheory Filter Motion Weighted Tracer Finset
open scoped Topology

variable {X L : Type*} {m : ℕ} {d : X → X → ℝ} {A : Config X m}
  {u : Config X m → ℂ} {ε C : ℝ}

structure Axes (d : X → X → ℝ) (A : Config X m) where
  x : Axis d A
  y : Axis d A

namespace Axes
variable (P : Axes d A) {a b : ℂ} (T : Step)

def Reads (u : Config X m → ℂ) (z : ℂ) := ∃ v w : ℂ,
  HasDerivAt (fun t ↦ u (P.x.path t)) v 0 ∧
  HasDerivAt (fun t ↦ u (P.y.path t)) w 0 ∧ z = v+I*w

theorem product (ha : P.Reads u a) (hb : P.Reads (T.trim d ε u) b) :
    b = T.cutoff d ε A * a + ((T.change P.x ε : ℂ) + I*T.change P.y ε)*u A := by
  obtain ⟨r,s,hr,hs,rfl⟩ := ha
  obtain ⟨v,w,hv,hw,rfl⟩ := hb
  rw [hv.unique (T.derivative P.x _ hr),hw.unique (T.derivative P.y _ hs)]
  ring

theorem estimate (ha : P.Reads u a) (hb : P.Reads (T.trim d ε u) b)
    (hu : Vanish d u C) (hc : 0 ≤ C) :
    ‖b‖ ≤ ‖a‖ + 2*T.cost m C := by
  rw [P.product T ha hb]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (T.prod_unit ..)
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans
  rw [norm_mul,norm_I,one_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    add_mul,two_mul]
  exact add_le_add (T.derivative_cost _ _ hu hc) (T.derivative_cost _ _ hu hc)

end Axes

variable [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NeZero m] {M : Calculus μ d m L}

/-- Smooth calculus in a permutation sector. The two coordinate directions
use the standard frame. The final field is closure of the smooth test
class under multiplication by this smooth symmetric cutoff. -/
structure Charts (M : Calculus μ d m L) where
  T : Step
  axes : ∀ A : Config X m, Fin m → Axes d A
  reads : ∀ u, M.smooth.test u → ∀ᵐ A ∂configMeasure μ m,
    ∀ i, (axes A i).Reads u (M.S.d u A i)
  lipschitz : ∀ u, M.smooth.test u → ∃ C : ℝ, 0 ≤ C ∧
    ∀ A B, ‖u A - u B‖ ≤ C * Weighted.ρ d m A B
  multiply : ∀ ε, 0 < ε → ∀ u, M.smooth.test u → M.smooth.test (T.trim d ε u)

namespace Charts
variable (P : Charts M) (he : 0 < ε) (hu : M.smooth.test u)

include he hu

theorem off : Off d M.smooth.test (P.T.trim d ε u) :=
  ⟨P.multiply _ he _ hu,ε,he,fun _ i hi ↦ P.T.blank i hi ((M.geometry.area _).nn _)⟩

theorem outside :
    ∀ᵐ A ∂configMeasure μ m, Far d ε A →
      P.T.trim d ε u A = u A ∧ M.S.d (P.T.trim d ε u) A = M.S.d u A := by
  filter_upwards [P.reads _ hu,P.reads _ (P.multiply _ he _ hu)] with A h₁ h₂ hf
  constructor
  · rw [Step.trim,P.T.far he hf,ofReal_one,one_mul]
  funext i
  rw [(P.axes A i).product P.T (h₁ i) (h₂ i),P.T.far he hf,
    P.T.vanishing_change _ he hf,P.T.vanishing_change _ he hf]
  simp

theorem bounded (hv : Vanish d u C) (hc : 0 ≤ C) :
    ∀ᵐ A ∂configMeasure μ m, M.S.density (P.T.trim d ε u) A ≤
      2*M.S.density u A + m * (2 * (2*P.T.cost m C)^2) := by
  filter_upwards [P.reads _ hu,P.reads _ (P.multiply _ he _ hu)] with A h₁ h₂
  let z := 2*P.T.cost m C
  have hx (i) : ‖M.S.d (P.T.trim d ε u) A i‖^2 ≤ 2*‖M.S.d u A i‖^2 + 2*z^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) ((P.axes A i).estimate P.T (h₁ i) (h₂ i) hv hc) 2
    change _ ≤ (‖M.S.d u A i‖ + z)^2 at h
    linarith only [h,sq_nonneg (‖M.S.d u A i‖ - z)]
  have hk := sum_le_sum (s := univ) fun i _ ↦ hx i
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hk
  change ‖_‖^2 + norms _ ≤ 2*(‖_‖^2 + norms _) + m * (2*z^2)
  unfold norms
  linarith only [hk,pow_le_pow_left₀ (norm_nonneg _) (P.T.trim_bound d ε u A) 2,
    sq_nonneg ‖u A‖]

end Charts
end Laughlin.Contact
