import Laughlin.PowerChart

/-! # Recovering vector-valued coefficients from coherent evaluations -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
variable {i₁ i₂ : Fin (q+1)}
variable {G : Type*} [AddCommGroup G] [Module ℂ G]

def evaluate (v : Fin (q+1) → G) (r : Pair) : G := ∑ i, curve q r i • v i

theorem extraction (v : Fin (q+1) → G) (i : Fin (q+1)) :
    (∑ j, dual i j • evaluate v (seed j)) = v i := by
  simp_rw [evaluate,smul_sum,smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul,recover]
  simp

theorem unique_coefficients (v w : Fin (q+1) → G) (he : ∀ r, evaluate v r = evaluate w r) :
    v = w := by
  funext i
  rw [← extraction v i]
  simp_rw [he,extraction]

theorem dot_right {ι : Type*} (a : Fin n → ℂ) (s : Finset ι)
    (z : ι → ℂ) (b : ι → Fin n → ℂ) :
    dot a (∑ i ∈ s, z i • b i) = ∑ i ∈ s, z i * dot a (b i) := by
  simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

theorem dot_left {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) (b : ι → Fin (q+1) → ℂ) (a : Fin (q+1) → ℂ) :
    dot (∑ i ∈ s, z i • b i) a = ∑ i ∈ s, conj (z i) * dot (b i) a := by
  rw [commute,dot_right,map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [map_mul,← commute]

theorem delta_dot (i : Fin (q+1)) (v : Fin (q+1) → ℂ) :
    dot (∑ j, dual i j • curve q (seed j)) v = v i := by
  simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,recover]
  simp

end Laughlin.Occupied
