import Laughlin.PluralChart

/-! # An arbitrary complex readout after one annihilation -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Chart Polynomial
variable {p : Config m} {P : ℂ[X]}
variable {w : Space (q+1)} {f : Space (q+1) →L[ℝ] ℂ}

def slice (f : Space (q+1) →L[ℝ] ℂ) (w : Space (q+1)) (i : Fin (q+1)) :=
  conj (f (erase i w))

theorem complex_read {f : Space n →L[ℝ] ℂ} (hf : linearPhase (Occupied.J n) f)
    (c : ℂ) (y : Space n) : f (c • y) = c * f y := by
  rw [scalar,map_add,map_smul,map_smul,hf,Complex.real_smul,Complex.real_smul,
    ← mul_assoc,← add_mul,Complex.re_add_im]

theorem read_dot (hf : linearPhase (Occupied.J _) f) (w : Space (q+1)) (v) :
    dot (slice f w) v = f (lower v w) := by
  rw [dot,lower_apply,map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [slice,starRingEnd_self_apply,complex_read hf,mul_comm]

theorem divisible_slice {U : Occupied.Columns (q+1)} (hu : Adapted (sites p) U)
    (hw : w ∈ retained (sites p) q) (hf : linearPhase (Occupied.J _) f)
    (he : ∀ t, P.eval t = f (lower (curve q (site t)) w)) :
    holes p ∣ P := by
  have ha : Allowed (sites p) (slice f w) := duality hu (fun v hv ↦ by
    rw [read_dot hf,hw _ hv,map_zero])
  exact divisible ha fun z ↦ (he z).trans (read_dot hf w _).symm

theorem read_zero (hm : m ≤ q) (hp : P.natDegree ≤ q) (hd : holes p ∣ P)
    (hf : linearPhase (Occupied.J _) f)
    (he : ∀ t, P.eval t = f (lower (curve q (site t)) w))
    (hv : Excluded (sites p) v) : f (lower v w) = 0 := by
  have ha : Allowed (sites p) (slice f w) :=
    product_allowed hm hp hd fun z ↦ (he z).trans (read_dot hf w _).symm
  exact (read_dot hf w v).symm.trans (hv _ ha)

end Laughlin.Occupied.Cut
