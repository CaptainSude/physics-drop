import Laughlin.DriveAccuracy

/-! # Variation of a coherent pin on the plane -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}
attribute [local instance] InnerProductSpace.complexToReal
variable {P : Pool} {D : Core n} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem phase_isometry {c : ℂ} (hc : ‖c‖ = 1) (x y : E) :
    ⟪c • x,c • y⟫ = ⟪x,y⟫ := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_left,inner_smul_right,
    ← mul_assoc,← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,hc,one_pow,
    Complex.ofReal_one,one_mul]

theorem choose_phase {x y : E} {r : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hr : 0 ≤ r)
    (h : ‖inner ℂ x y‖ = exp (-(r^2)/2)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖c • x - y‖ ≤ r := by
  let z := inner ℂ x y
  let c := z / (‖z‖:ℂ)
  have hp : 0 < ‖z‖ := (exp_pos _).trans_eq h.symm
  have hc : ‖c‖ = 1 := by
    rw [show c = _ from rfl,norm_div,Complex.norm_of_nonneg hp.le,div_self hp.ne']
  have he : ⟪c • x,y⟫ = ‖z‖ := by
    have ht : conj c * z = (‖z‖:ℂ) := by
      unfold c
      rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,← Complex.normSq_eq_conj_mul_self,
        ← Complex.sq_norm,Complex.ofReal_pow,sq,mul_div_cancel_right₀ _
          (Complex.ofReal_ne_zero.mpr hp.ne')]
    rw [real_inner_eq_re_inner ℂ,inner_smul_left]
    exact congrArg Complex.re ht
  refine ⟨c,hc,le_of_sq_le_sq ?_ hr⟩
  rw [norm_sub_sq_real,norm_smul,hc,hx,hy,he,show ‖z‖ = _ from h]
  linarith only [Real.add_one_le_exp (-(r^2)/2)]

/-- The argument of the annihilation map is in the conjugate
one-particle space, so the map is complex linear. -/
structure Sensors (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  V : Type
  Z : Type
  [normV : NormedAddCommGroup V]
  [innerV : InnerProductSpace ℂ V]
  [normZ : NormedAddCommGroup Z]
  [innerZ : InnerProductSpace ℂ Z]
  c : V →ₗ[ℂ] (E →L[ℂ] Z)
  contraction : ∀ p x, ‖c p x‖ ≤ ‖p‖ * ‖x‖
  orbital : ℂ → V
  unit : ∀ a, ‖orbital a‖ = 1
  Gaussian : ∀ a b, ‖inner ℂ (orbital a) (orbital b)‖ = exp (-(‖a-b‖^2)/2)

attribute [local instance] Sensors.normV Sensors.innerV Sensors.normZ Sensors.innerZ
namespace Sensors
variable (S : Sensors E)

def form (v : S.V) (x y : E) := ⟪S.c v x,S.c v y⟫
def pin (z : ℂ) := S.form (S.orbital z)

theorem align {c : ℂ} (hc : ‖c‖ = 1) (v : S.V) (x y) :
    S.form (c • v) x y = S.form v x y := by
  rw [form,form,map_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    phase_isometry hc]

theorem estimate {u v : S.V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (x y) :
    |S.form u x y - S.form v x y| ≤ 2*‖u-v‖*‖x‖*‖y‖ := by
  have he (p q : S.V) : |⟪S.c p x,S.c q y⟫| ≤ ‖p‖*‖x‖*(‖q‖*‖y‖) :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul (S.contraction ..) (S.contraction ..)
      (norm_nonneg _) (by positivity))
  have hh : S.form u x y - S.form v x y = ⟪S.c (u-v) x,S.c u y⟫ +
      ⟪S.c v x,S.c (u-v) y⟫ := by
    rw [form,form,map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
      inner_sub_left,inner_sub_right]
    abel
  rw [hh]
  exact ((abs_add_le ..).trans (add_le_add (he _ _) (he _ _))).trans_eq (by rw [hu,hv]; ring)

theorem lipschitz (a b : ℂ) (x y) :
    |S.pin a x y - S.pin b x y| ≤ 2*‖a-b‖*‖x‖*‖y‖ := by
  obtain ⟨c,hc,hd⟩ := choose_phase (S.unit a) (S.unit b) (norm_nonneg _) (S.Gaussian a b)
  rw [pin,pin,← S.align hc (S.orbital a)]
  apply (S.estimate (by rw [norm_smul,hc,S.unit,one_mul]) (S.unit b) _ _).trans
  gcongr

end Sensors
end Laughlin.Droplet
