import Laughlin.BottomWeights
import Laughlin.FixedRadius

/-! # Positivity in the first permitted angular momentum survives the limit -/
noncomputable section
namespace Laughlin.Rim
open Chart Finset
variable {n m q : ℕ}
open Filter Real
open scoped Topology

variable {j : ℕ} {pair : Bool}

variable {C g : ℝ} {p : Bool} {k r : ℕ} {x y : ℕ → ℝ}

theorem Bottom.congr (hx : Bottom k r x) (h : ∀ i ≤ r, x i = y i) : Bottom k r y :=
  ⟨fun i hi ↦ (h _ hi.le).symm.trans (hx.1 _ hi),by rw [← h _ le_rfl]; exact hx.2⟩

theorem Bottom.planar (h : ∀ᶠ n in atTop, Bottom k r (occupation m p k (flux (n+2) m))) :
    Bottom k r (Rim.planar m p k) := by
  constructor
  · intro i hi
    apply tendsto_nhds_unique (fixed m p k i) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h] with n hn
    exact (hn.1 _ hi).symm
  apply ge_of_tendsto ((fixed m p k r).const_mul _)
  filter_upwards [h] with n hn
  exact hn.2

theorem cost_small (hC : 1 ≤ C) (hg : 0 < g) (j : ℕ) :
    ∀ᶠ k in atTop, (↑(k+2:ℕ):ℝ)^10 * losses C g j k < 1 := by
  let d := exponent C g/2
  let A := 4*((j:ℝ)+1)*fee C g
  have hd : 0 < d := half_pos (positive hC hg)
  have hA : 0 < A := mul_pos (by positivity) (fee_pos hC hg)
  have ht := (Guest.radial_limit (half_pos hd) (A*powerCost d 18)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
  filter_upwards [ht.eventually_lt_const zero_lt_one] with k hk
  let u : ℝ := ↑(k+2:ℕ)
  have hu : 0 < u := by unfold u; positivity
  apply lt_of_le_of_lt _ hk
  have hh := reserve hd (sqrt_nonneg u) le_rfl 18
  rw [show 18 = 2*9 by decide,pow_mul,sq_sqrt hu.le] at hh
  change _ ≤ A*powerCost d 18*exp (-(d/2)*√u)
  rw [mul_assoc A]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hA.le)
  change u^10*(4*((j:ℝ)+1)*(fee C g * exp (-d*√u) / u)) ≤ _
  unfold A
  exact le_of_eq (by field_simp)

def Contact (r : ℕ) (x : ℕ → ℝ) := (∀ i, i < r → x i = 0) ∧ 0 < x r

theorem Uniform.contact (H : Uniform m C g) (h : ∀ k, Bottom k r (planar m p k)) :
    Contact r (limit m p) := by
  refine ⟨fun i hi ↦ tendsto_nhds_unique (H.both p i).2.1
    (tendsto_const_nhds.congr (fun n ↦ ((h n).1 _ hi).symm)),?_⟩
  obtain ⟨k,hk,hk'⟩ := ((cost_small H.large H.gap r).and
    (eventually_ge_atTop (16*(r+1)))).exists
  have hh := (abs_le.mp ((H.both p r).2.2 k (by omega))).1
  have hl := (h k).2
  by_contra! ht
  have he : planar m p k r ≤ losses C g r k := by linarith only [hh,ht]
  exact hk.not_ge (hl.trans (mul_le_mul_of_nonneg_left he (by positivity)))

end Laughlin.Rim
