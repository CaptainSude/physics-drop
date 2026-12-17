import Laughlin.DualGram

/-! # Exact energy of a basis of mutually orthogonal excluded rows -/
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
open Cut Transport.Orbital
variable {A : Fin m → Pair} {P : Columns (q+1)}
  {U : Fin m → Fin (q+1) → ℂ} {D : Fin m → ℝ}

namespace Rows
variable (C : Rows A U D)
include C

theorem cost (v : OneBody (q+1)) : ‖component U D v‖^2 =
    ∑ i, ‖probeAt v (U i)‖^2 / D i := by
  apply Complex.ofReal_injective
  have he : inner ℂ (component U D v) (component U D v) = (‖component U D v‖:ℂ)^2 :=
    inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow,← he,Complex.ofReal_sum]
  conv_lhs => lhs; rw [component]
  rw [sum_inner]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left,inner_probe,C.reads,map_div₀,Complex.conj_ofReal,
    div_mul_eq_mul_div,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_div]

theorem penalty (hm : m ≤ q) (ha : Adapted A P) (w : Space (q+1)) :
    Cut.penalty A q w = ∑ i, ‖lower (U i) w‖^2 / D i := by
  simp_rw [Cut.penalty,C.projected hm ha,C.cost,row_probe,norm_sq,Finset.sum_div]
  exact sum_comm

end Rows
end Laughlin.Occupied.Polar
