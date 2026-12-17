import Laughlin.TurnPath

/-! # Tracking gauge phases when moving between chart poles -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X) (k : ℕ)
namespace Turn
variable (A : Turn)
local notation "br" => Transport.Orbital.inner
variable {t : ℝ} (Q : Rotor t)
variable (C : Turn) (a : X)
  (hc : ∀ x, ∃ c : ℂ, ‖c‖ = 1 ∧ C.f (ray B a x) = c • ray B o x)

include hc in
theorem pull (u : ℝ) (x y : X) (h : Q.carries B o u x y) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (move Q C u).back.f (ray B a y) = c • ray B a x := by
  obtain ⟨f,hf,he⟩ := motion B o Q u x y h
  obtain ⟨p,hp,h₁⟩ := hc x
  obtain ⟨l,hl,h₂⟩ := hc y
  have hm : (move Q C u).f (ray B a x) = (p*f*conj l) • ray B a y := by
    have h₃ : ray B o y = conj l • C.f (ray B a y) := by
      rw [h₂,smul_smul,unit_conj hl,one_smul]
    rw [move_apply,h₁,map_smul,he,h₃,smul_smul,smul_smul,map_smul,C.back_apply,mul_assoc]
  have hn : ‖p*f*conj l‖ = 1 := by rw [norm_mul,norm_mul,RCLike.norm_conj,hp,hf,hl,one_mul,one_mul]
  refine ⟨conj (p*f*conj l),by rw [RCLike.norm_conj,hn],?_⟩
  conv_rhs => arg 2; rw [← (move Q C u).back_apply (ray B a x)]
  rw [hm,map_smul,smul_smul,unit_conj hn,one_smul]

theorem lower_scale (v : Fin n → ℂ) (c : ℂ) (w : Space n) :
    lower (c • v) w = c • lower v w := by
  simp only [lower_apply,smul_sum,Pi.smul_apply,smul_eq_mul,smul_smul]

theorem carries (x y : X) (c : ℂ) (hn : ‖c‖ = 1) (he : A.f (ray B o y) = c • ray B o x) :
    ∃ r : ℝ, ∀ w,
      (A.power (k+2)).real ((system B o k).down y w) =
        cos r • (system B o k).down x ((A.power (k+2)).real w) +
        sin r • (system B o k).J ((system B o k).down x ((A.power (k+2)).real w)) := by
  let l := c^(k+2)
  have hu : ‖l‖ = 1 := by rw [show l = _ from rfl,norm_pow,hn,one_pow]
  refine ⟨l.arg,fun w ↦ ?_⟩
  have hx := Complex.norm_mul_cos_arg l
  have hy := Complex.norm_mul_sin_arg l
  rw [hu,one_mul] at hx hy
  rw [hx,hy,down_apply,down_apply]
  change A.Γ _ (lower (curve _ _) w) = _ • lower (curve _ _) (A.Γ _ w) +
    _ • J _ (lower (curve _ _) (A.Γ _ w))
  rw [orbit,he,curve_smul,lower_scale,scalar]

end Turn
end Laughlin.Occupied
