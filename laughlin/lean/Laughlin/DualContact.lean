import Laughlin.DualOperator

/-! # The exact energy, kernel and spectral flow at double contact -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open MeasureTheory
variable {a t s : ℝ} {l : ℕ}

theorem lengths_at_zero (t : ℝ) (hl : l ≤ q) : Split.lengthSq q t l 0 = 1 := by
  rw [Split.lengthSq,sum_eq_single_of_mem 0 (by simp),pow_zero,Split.mult_zero hl,
    one_mul,one_pow]
  exact fun i _ hi ↦ by rw [zero_pow hi,zero_mul,zero_pow (by decide)]

def doubleEnergy (q : ℕ) (x : Space (q+1)) := inner ℝ x (double q x)

theorem double_form (hq : 1 ≤ q) (t : ℝ) (w : Space (q+1)) :
    doubleEnergy q w = Split.form (interaction q) q t (ann q) 0 w := by
  simp only [doubleEnergy,double,ContinuousLinearMap.add_apply,inner_add_right,
    pairing hq,pairing (Nat.zero_le q),real_inner_self_eq_norm_sq,Split.form,
    Split.testEnergy,Split.pin_zero _ _ hq,Split.pin_zero _ _ (Nat.zero_le q),
    lengths_at_zero t hq,lengths_at_zero t (Nat.zero_le q),div_one,add_assoc]

theorem double_null (hq : 1 ≤ q) (w : Space (q+1)) : double q w = 0 ↔ w ∈ kernelAt q 2 := by
  constructor
  · intro h
    have hx : doubleEnergy q w = 0 := by rw [doubleEnergy,h,inner_zero_right]
    rw [kernel_two hq 0]
    rw [double_form hq 0,Split.form_kernel (B := interaction q) hq (fun x ↦ Source.nonneg x) zero_iff] at hx
    exact hx
  intro h
  rw [kernel_two hq 0,Split.membership,Split.pin_zero _ _ hq,
    Split.pin_zero _ _ (Nat.zero_le q)] at h
  rw [double,pinMode,pinMode,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,h.1,h.2.1,h.2.2,
    map_zero,map_zero,add_zero,add_zero]

def spectralData (hq : 1 ≤ q) :
    Resolution (Diagonal.labels (double q)) (doubleEnergy q) (kernelAt q 2) :=
  Diagonal.source (symmetric hq) (double_null hq) (fun _ ↦ rfl)

def motion (hq : 1 ≤ q) : Flow (spectralData hq) :=
  Diagonal.flow _ _ _ (J _) J_sq iso (double_complex hq)

theorem contact (hq : 1 ≤ q) (t : ℝ) :
    Split.Contact (spectralData hq) (interaction q) q t (cre q) (ann q) :=
  ⟨Diagonal.operator _ _ _,kernel_two hq t,double_form hq t⟩

end Laughlin.Occupied.Polar
