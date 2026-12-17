import Laughlin.NormAgreement
import Laughlin.BinomialSeries

/-!
# Even and odd evaluation orbitals

At the symmetric pair ±√(ts), the two unnormalised testing orbitals
have disjoint supports, including at contact. The coefficient of the
j-th term is at most 1/j! in magnetic coordinates.
-/
noncomputable section
namespace Laughlin.Split
open Finset Real Chart
variable {n k i j q N : ℕ} {s t R u : ℝ}

def length (N : ℕ) : ℝ := (4*N)⁻¹
def factor (q i j : ℕ) : ℝ := √((q.choose (i+2*j) : ℝ)/q.choose i)
def mult (q : ℕ) (t : ℝ) (i j : ℕ) := factor q i j * t^j

theorem length_pos (hN : 1 ≤ N) : 0 < length N := by unfold length; positivity

theorem flux_two (hN : 1 ≤ N) : flux N 2 + 1 = 3*N := by unfold flux; omega

theorem magnetic (hN : 1 ≤ N) : (flux N 2:ℝ)*length N ≤ 1 := by
  rw [length,← div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast (by unfold flux; omega : flux N 2 ≤ 4*N)

theorem mult_nn (ht : 0 ≤ t) (q i j) : 0 ≤ mult q t i j := by
  unfold mult factor; positivity

theorem mult_zero (hi : i ≤ q) (t) : mult q t i 0 = 1 := by
  have hp : 0 < (q.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  simp [mult,factor,hp.ne']

theorem double_fac (i j : ℕ) :
    (j.factorial:ℝ)^2 ≤ (i+2*j).factorial := by
  have h := Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.factorial_mul_factorial_dvd_factorial_add j j)
  rw [sq]
  exact_mod_cast h.trans (Nat.factorial_le (by omega : j+j ≤ i+2*j))

theorem factor_le (hi : i ≤ 1) (hq : 1 ≤ q) (j : ℕ) :
    factor q i j ≤ (q:ℝ)^j / j.factorial := by
  have hp : 0 < (q:ℝ) := by positivity
  have hh : (q.choose i : ℝ) = (q:ℝ)^i := by interval_cases i <;> simp
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [hh,div_le_iff₀ (by positivity)]
  apply (Nat.choose_le_pow_div (α := ℝ) (i+2*j) q).trans
  rw [div_pow,← pow_mul,div_mul_eq_mul_div,mul_comm _ ((q:ℝ)^i),← pow_add,mul_comm j 2]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (double_fac ..)

theorem mult_le (hi : i ≤ 1) (hq : 1 ≤ q) (ht : 0 ≤ t) (hm : (q:ℝ)*t ≤ 1) (j : ℕ) :
    mult q t i j ≤ 1 / (j.factorial:ℝ) := by
  apply (mul_le_mul_of_nonneg_right (factor_le hi hq j) (pow_nonneg ht j)).trans
  rw [div_mul_eq_mul_div,← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (by positivity) hm) (by positivity)

theorem mult_one (hi : i ≤ 1) (hq : 1 ≤ q) (ht : 0 ≤ t) (hm : (q:ℝ)*t ≤ 1) (j : ℕ) :
    mult q t i j ≤ 1 :=
  (mult_le hi hq ht hm j).trans (div_le_one (by positivity) |>.mpr
    (by exact_mod_cast j.factorial_pos))

end Laughlin.Split
