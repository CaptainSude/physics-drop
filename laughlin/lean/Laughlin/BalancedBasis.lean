import Laughlin.OrbitalMap

/-! # A singular frame for the balanced two-zero replacement -/
noncomputable section
open Finset Polynomial Real Module
namespace Laughlin.Jets

variable {q n r k : ℕ} {S : ℝ} {P : ℂ[X]} {a b : ℂ}

namespace Axis

theorem norm_mix (a : ℂ) (hS : 0 ≤ S) (v : Fin n → Fin (r+1) → ℂ)
    (P : ℂ[X]) (q : ℕ) (J : Fin k → Fin n) (x : Fin k → ℂ) :
    sq q S (quad a * mix (fun i ↦ P * small r (v i)) J x) =
      ‖∑ i, x i • embed P a q r S (v (J i))‖^2 := by
  rw [← encode_norm q hS]
  congr 2
  simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,mul_sum,map_sum,embed_apply]
  apply sum_congr rfl
  intro i _
  rw [← map_smul,Polynomial.smul_eq_C_mul]
  congr 1
  ring

theorem frame (hS : ((2*q-2:ℕ):ℝ) ≤ S) (hq : 3 ≤ q)
    (hp : P.natDegree + r + 2 ≤ q) (h : P ≠ 0) (a b : ℂ) :
    ∃ F : Frame (r+1) q S a b, ∀ i, ∃ z : ℂ[X], z.natDegree ≤ r ∧ F.p i = P*z := by
  have hs : 0 < S := lt_of_lt_of_le (by exact_mod_cast (show 0 < 2*q-2 by omega)) hS
  obtain ⟨v,s,hp',ho,hb,ha⟩ :=
    Jets.normalize (embed_injective hs hp h b) (embed_injective hs hp h a)
      (show finrank ℂ (Fin (r+1) → ℂ) = r+1 by simp)
  let p := fun i ↦ P * small r (v i)
  have hd (i) : (p i).natDegree + 2 ≤ q := by
    dsimp [p]
    have := natDegree_mul_le (p := P) (q := small r (v i))
    have := small_degree (v i)
    omega
  refine ⟨⟨hq,hS,p,hd,s,hp',ho,?_,?_⟩,fun i ↦ ⟨_,small_degree (v i),rfl⟩⟩
  · intro k J hj x
    rw [norm_mix b hs.le]
    have h₁ := diagonal_norm (a := fun _ ↦ 1) (w := fun i ↦ embed P b q r S (v i))
      (by simpa only [Complex.ofReal_one]) J hj x
    simpa only [one_mul] using h₁
  intro k J hj x
  rw [norm_mix a hs.le,diagonal_norm (w := fun i ↦ embed P a q r S (v i))
    (a := fun j ↦ (s j)^2) ha J hj x]
  simp only [mul_pow]

/-- Orthonormality in the scaled degree q monomial basis. -/
def Ortho (q : ℕ) (S : ℝ) (p : Fin n → ℂ[X]) :=
  ∀ x, sq q S (mix p id x) = ∑ i, ‖x i‖^2

end Axis

open Axis
namespace Frame
variable (F : Frame n q S a b)

def source (i) := quad b * F.p i
def target (i) := C ((F.s i : ℂ)⁻¹) * (quad a * F.p i)

theorem scaled : amplify F.s F.target = fun i ↦ quad a * F.p i := by
  funext i
  have hi := Complex.ofReal_ne_zero.mpr (F.pos i).ne'
  rw [amplify,target,← mul_assoc,← map_mul,mul_inv_cancel₀ hi,map_one,one_mul]

theorem source_ortho : Ortho q S F.source := by
  intro x
  rw [← F.base id Function.injective_id x]
  congr 1
  simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,source,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem target_ortho : Ortho q S F.target := by
  intro x
  let y (i) := x i*(F.s i:ℂ)⁻¹
  have h : mix F.target id x = quad a * mix F.p id y := by
    simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,target,Finset.mul_sum,id_eq,y,map_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [h,F.image id Function.injective_id]
  apply sum_congr rfl
  intro i _
  rw [show y i = _ from rfl,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (F.pos i),id_eq,mul_left_comm,mul_inv_cancel₀ (F.pos i).ne',mul_one]

theorem degree (z : ℂ) (i) : (quad z * F.p i).natDegree ≤ q := by
  apply natDegree_mul_le.trans
  rw [quad_degree,add_comm]
  exact F.deg i

end Frame
end Laughlin.Jets
