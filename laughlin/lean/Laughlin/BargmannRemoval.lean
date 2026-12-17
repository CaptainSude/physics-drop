import Laughlin.BargmannBound

/-! # Annihilation by an arbitrary square-summable column -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Occupied.Print

def row (p : L2 ℕ) (e : Rim.Index (n+1)) := gain flat p e • atom (Rim.tail e)

def finite (n : ℕ) (p : L2 ℕ) : exterior (n+1) →ₗ[ℂ] L2 (Rim.Index n) :=
  (Finsupp.linearCombination ℂ (row p)).domRestrict _

theorem finite_square (p : L2 ℕ) (A : Sheet (n+1)) :
    ‖Finsupp.linearCombination ℂ (row p) (raw A)‖^2 = tailMass flat p A := by
  refine Eq.trans (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm ?_
  change (inner ℂ _ _).re = _
  rw [form]
  simp only [tailMass,bilinear,Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [row,row,inner_smul_left,inner_smul_right,atom_inner,map_mul]
  rw [show conj (A.coeff i) * A.coeff j * (conj (gain flat p i) *
        (gain flat p j * (Droplet.metric flat (Rim.tail i) (Rim.tail j):ℂ))) =
      conj (A.coeff i) * conj (gain flat p i) * (A.coeff j * gain flat p j) *
        (Droplet.metric flat (Rim.tail i) (Rim.tail j):ℂ) by ring]
  simp

theorem finite_bound (p : L2 ℕ) (x : exterior (n+1)) :
    ‖finite n p x‖ ≤ ‖p‖ * ‖insert (n+1) x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have he := finite_square p (page x)
  rw [page_raw] at he
  rw [mul_pow,square]
  exact he.trans_le (test_bound p (page_mem x))

def remove (n : ℕ) (p : L2 ℕ) : H (n+1) →L[ℂ] L2 (Rim.Index n) :=
  (extend _ _ (finite_bound (n := n) p)).choose

theorem remove_insert (p : L2 ℕ) (x : exterior (n+1)) :
    remove n p (insert _ x) = finite n p x :=
  (extend _ _ (finite_bound p)).choose_spec x

theorem remove_ket (p : L2 ℕ) {A : Sheet (n+1)} (h : A ∈ (core (n+1)).sheets) :
    remove n p (ket A) = Finsupp.linearCombination ℂ (row p) (raw A) := by
  rw [ket_eq h,remove_insert]
  rfl

theorem contraction (p : L2 ℕ) (x : H (n+1)) :
    ‖remove n p x‖ ≤ ‖p‖*‖x‖ := by
  refine (dense _).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun y ↦ ?_
  rw [remove_insert]
  exact finite_bound p y

end Laughlin.Bargmann
