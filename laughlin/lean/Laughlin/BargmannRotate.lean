import Laughlin.BargmannUnitary

/-! # Rotation of a group of equal pair degree and a single coherent pin -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Braid

theorem degree_succ (e : Rim.Index (n+1)) : total e = e 0 + total (Rim.tail e) :=
  Fin.sum_univ_succ _

namespace Pair

theorem degree (e : Rim.Index (n+2)) : total e = grade e + total (Rim.tail (Rim.tail e)) := by
  rw [degree_succ,degree_succ,grade]
  exact (Nat.add_assoc ..).symm

theorem transformed (t : ℝ) (e f : Rim.Index (n+2)) :
    inner ℂ (twist t e • basisRow e) (twist t f • basisRow f) =
      inner ℂ (basisRow e) (basisRow f) := by
  by_cases h : tag e = tag f
  · have he : total e = total f := by
      rw [degree e,degree f,show grade e = grade f from congrArg Prod.fst h,
        show Rim.tail (Rim.tail e) = Rim.tail (Rim.tail f) from congrArg Prod.snd h]
    rw [twist,twist,he]
    exact cancel (phase_norm _) _ _
  have he : inner ℂ (basisRow e) (basisRow f) = 0 := by
    rw [basisRow,basisRow,inner_smul_left,inner_smul_right,basis_inner,if_neg h,mul_zero,mul_zero]
  rw [inner_smul_left,inner_smul_right,he,mul_zero,mul_zero]

theorem fixed (t : ℝ) (x y : exterior (n+1)) :
    inner ℂ (insert _ (turn _ t x)) (interaction n (insert _ (turn _ t y))) =
      inner ℂ (insert _ x) (interaction n (insert _ y)) := by
  cases n with
  | zero => simp [interaction]
  | succ n =>
    simp only [interaction,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
      detector_insert]
    exact transfer t _ _ (transformed t) x y

end Pair

theorem turn_left (e : Rim.Index (n+1)) (t : ℝ) :
    twist t e * phase (π*t)^(e 0) = character (n+1) t (total (Rim.tail e)) := by
  rw [twist,degree_succ,character,power_phase,← phase_add,character]
  congr 1
  push_cast
  ring

theorem turned (e : Rim.Index (n+1)) (t : ℝ) (z : ℂ) :
    twist t e • row (orbital (z * phase (π*t))) e =
      character (n+1) t (total (Rim.tail e)) • row (orbital z) e := by
  have hw : weight (z * phase (π*t)) = weight z := by
    rw [weight,norm_mul,phase_norm,mul_one]; rfl
  rw [row,row,coefficient,coefficient,hw,mul_pow,smul_smul,smul_smul,← turn_left]
  congr 1
  ring

theorem pin_gram (z : ℂ) (t : ℝ) (e f : Rim.Index (n+1)) :
    inner ℂ (twist t e • row (orbital (z * phase (π*t))) e)
      (twist t f • row (orbital (z * phase (π*t))) f) =
    inner ℂ (row (orbital z) e) (row (orbital z) f) := by
  rw [turned,turned]
  by_cases h : Rim.tail e = Rim.tail f
  · rw [h]
    exact cancel (phase_norm _) _ _
  simp only [inner_smul_left,inner_smul_right,row,atom_inner,Droplet.metric,if_neg h,
    Complex.ofReal_zero,mul_zero]

end Laughlin.Bargmann
