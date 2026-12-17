import Laughlin.TiltProbes
import Laughlin.StatisticalPotential

/-! # The connection as a linear function of the chart velocities -/
noncomputable section
namespace Laughlin.Chart
open MeasureTheory Complex Finset Tracer Tracer.Plasma Dynamics Sphere Transport
open scoped RealInnerProductSpace
variable {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {J : E →L[ℝ] E}
  {z v : Config m} {a b : ℝ → Config m} {t : ℝ} (S : Section V J n m)

def straight (z v : Config m) (t : ℝ) : Config m := fun i ↦ z i + t*v i

@[simp] theorem straight_zero (z v : Config m) : straight z v 0 = z := by
  ext; simp [straight]

theorem straight_velocity (z v : Config m) (t) : velocity (straight z v) v t := by
  intro i
  simpa only [Complex.ofReal_one,one_mul] using
    (((hasDerivAt_id' t).ofReal_comp.mul_const (v i)).const_add (z i))

def single (v : Config m) (i : Fin m) : Config m := fun j ↦ if j = i then v j else 0

theorem dwave_sum (z v : Config m) (x : Config n) :
    dwave z v x = ∑ i, dwave z (single v i) x := by
  unfold dwave
  rw [← mul_sum]
  congr 1
  rw [sum_comm (s := univ) (t := univ) (f := fun i j ↦
    (∏ k ∈ univ.erase j, (holes z).eval (x k)) * dhole z (single v i) (x j))]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  congr 1
  unfold dhole
  have hh (i) : (∑ b, (∏ k ∈ univ.erase b, (x j - z k)) * (-single v i b)) =
      (∏ k ∈ univ.erase i, (x j - z k)) * (-v i) := by
    rw [sum_eq_single i]
    · simp [single]
    · intro b _ hb; simp [single,hb]
    · simp
  simp_rw [hh]

theorem model_sum (N : ℝ) (z v : Config m) :
    modelConnection N z v = ∑ i, modelConnection N z (single v i) := by
  have hh (i : Fin m) : area z (single v i) = eta (z i) (v i) := by
    rw [area,sum_eq_single i]
    · simp [single]
    · intro j _ hj; simp [single,hj,eta]
    · simp
  have hw (i : Fin m) : winding z (single v i) = ∑ j, (v i / (z i-z j)).im := by
    rw [winding,sum_eq_single i]
    · simp [single]
    · intro j _ hj; simp [single,hj]
    · simp
  simp_rw [modelConnection,hh,hw,sum_add_distrib,← mul_sum,← sum_div]
  rfl

namespace Section

def rate (z v : Config m) := deriv (S.f ∘ straight z v) (0:ℝ)

def connection (z v : Config m) :=
  -⟪J (S.vector z), (S.rate z v:E)⟫ / ‖S.vector z‖^2

theorem rate_eq (h : velocity a v t) :
    S.rate (a t) v = deriv (S.f ∘ a) t := by
  apply S.faithful
  intro x
  rw [rate,S.evaluate (straight_velocity (a t) v 0),S.evaluate h,straight_zero]

theorem rate_sum (z v : Config m) : S.rate z v = ∑ i, S.rate z (single v i) := by
  apply S.faithful
  intro x
  simp only [rate,map_sum,fun w ↦ S.evaluate (straight_velocity z w 0) x,straight_zero,dwave_sum z v x]

theorem connection_sum (z v : Config m) :
    S.connection z v = ∑ i, S.connection z (single v i) := by
  rw [connection,S.rate_sum]
  simp only [Submodule.coe_sum,inner_sum,← Finset.sum_div,connection,Finset.sum_neg_distrib]

end Section
end Laughlin.Chart
