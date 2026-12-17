import Laughlin.ChargeArea

/-!
# The finite-area excess identity

The two powers in the Gibbs density are 2k and 2q.
There is no gap or correlation hypothesis.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Set
open scoped Topology

variable {k q u v b c M : ℝ} {N n : ℕ} {f : ℝ → ℝ}

def surplus (k q : ℝ) (N : ℕ) :=
  (N:ℝ)^2*q*(k-2)/(2*(k*N+q)*(k*N+q+2-k))

namespace Laws
variable (L : Laws k q N f)
include L

theorem denominator : 0 < k*N+q+2-k := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast L.size
  nlinarith only [hn,L.charge,L.large]

theorem triangle : (q/k)^2/(2*background k q N) = (q^2*(N:ℝ))/(2*k*(k*N+q)) := by
  have hm := L.N_pos
  have hq := L.charge
  have hk := L.large
  rw [show background k q N = (k*N+q)/(k*N) by
    rw [background,add_div,div_self (mul_pos hk hm).ne']]
  field_simp

theorem identity :
    (∫ u in 0..↑N, excess (background k q N) (q/k) f u) = surplus k q N := by
  have hn := L.N_pos
  have hk := L.large
  have hq := L.charge
  have hp := L.denominator
  rw [integrated L.regular L.bg L.cut,L.mass,L.moment,L.triangle,
    show power k q N = k*N+q+2-k by unfold power; ring,degree,surplus,background]
  field_simp
  ring

theorem nonnegative : 0 ≤ ∫ u in 0..↑N, excess (background k q N) (q/k) f u := by
  rw [L.identity,surplus]
  have := L.charge
  have := L.large
  have := L.denominator
  have := sub_nonneg.mpr L.coupling
  positivity

theorem physical (h : k = 3) :
    (∫ u in 0..↑N, excess (background k q N) (q/k) f u) =
    (N:ℝ)^2*q/(2*(3*N+q)*(3*N+q-1)) := by
  rw [L.identity,h,surplus,show (3:ℝ)-2 = 1 by norm_num,mul_one]
  ring

end Laws
end Laughlin.Guest
