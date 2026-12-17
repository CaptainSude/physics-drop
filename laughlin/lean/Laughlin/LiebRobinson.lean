import Laughlin.Growth
import Laughlin.InteractionBound

/-!
# Graded Lieb–Robinson estimate without a lattice approximation

Evolve one fermion operator at a time. Coherent overlap of input
orbitals at equal time supplies the factor that makes the differential
inequality independent of volume. Even observable bounds follow by
the graded product rule.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real

variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C : ℝ} {U : Flow S} {O : Orbitals U I X C} [MeasurableSpace Y] {ν : Measure Y}

def speed (C : ℝ) := 2*(12*C^2)
def cone (C d t : ℝ) := 2*C * exp (speed C * |t|) * exp (-d)

theorem cone_nn (hc : 0 ≤ C) (d t) : 0 ≤ cone C d t := by
  unfold cone; positivity

namespace Interaction
variable (B : Interaction O ν)
include B

theorem growing (j : I) {a : ℝ} (ha : |a| = 1) :
    Growth (fun i t ↦ O.pair j i (a*t)) (fun i t ↦ a • O.velocity j i (a*t))
      (O.weight j) (12*C^2) C := by
  have hc := O.pos
  refine ⟨fun _ ↦ exp_pos _,by positivity,hc.le,?_,?_,?_,?_⟩
  · intro i; rw [mul_zero]; exact O.start j i
  · obtain ⟨R,hR⟩ := O.bounded
    refine ⟨2*exp R,by positivity,fun i t _ ↦ (O.crude j i _).trans ?_⟩
    rw [Orbitals.weight,mul_assoc,← exp_add]
    apply le_mul_of_one_le_right (by norm_num)
    exact one_le_exp (by linarith only [hR (O.center i) (O.center j)])
  · intro i t
    have h : HasDerivAt (fun x ↦ a*x) a t := by simpa using (hasDerivAt_id' t).const_mul a
    exact (O.diff j i (a*t)).scomp t h
  intro t _ A hA h i
  rw [norm_smul,Real.norm_eq_abs,ha,one_mul]
  exact B.slope _ j A hA h i

theorem elementary (i j : I) (t : ℝ) :
    ‖plus (U.τ t (O.f i)) (O.f j)‖ ≤ cone C (O.d (O.center i) (O.center j)) t := by
  unfold cone speed
  rcases le_total 0 t with ht|ht
  · simpa only [one_mul,abs_of_nonneg ht] using
      (B.growing j (a := 1) (by norm_num)).propagate i t ht
  simpa only [neg_one_mul,neg_neg,show |t| = -t from abs_of_nonpos ht] using
    (B.growing j (a := -1) (by norm_num)).propagate i (-t) (neg_nonneg.mpr ht)

theorem graded (i j : I) {d : ℝ} (h : d ≤ O.d (O.center i) (O.center j)) (t : ℝ) :
    ‖plus (O.f j) (U.τ t (O.f i))‖ ≤ cone C d t := by
  rw [plus_comm]
  apply (B.elementary i j t).trans
  have hc := O.pos
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h)) (by positivity)

theorem even_odd {p : I → Prop} {A : Op E} (ha : Word O.f p A) (j : I)
    {d : ℝ} (hd : ∀ i, p i → d ≤ O.d (O.center j) (O.center i)) (t : ℝ) :
    ‖minus A (U.τ t (O.f j))‖ ≤ 4 * cone C d t :=
  ha.comm (cone_nn O.pos.le d t) (fun i _ ↦ O.norm i) (fun i hi ↦ B.graded j i (hd i hi) t)

/-- A local probe and a moving occupation. Two factors in the moving
operator, at most four in the probe, with no assumption on the distance
between the factors of the probe. -/
theorem even_pair {p : I → Prop} {A : Op E} (ha : Word O.f p A)
    {d : ℝ} (j k : I)
    (hj : ∀ i, p i → d ≤ O.d (O.center j) (O.center i))
    (hk : ∀ i, p i → d ≤ O.d (O.center k) (O.center i)) (t : ℝ) :
    ‖minus A (U.τ t (O.f j * O.f k))‖ ≤ 8 * cone C d t := by
  rw [U.multiply,swap]
  have h (l : I) : ‖U.τ t (O.f l)‖ ≤ 1 := (U.contraction ..).trans (O.norm l)
  apply (comm_bound (h j) (h k) ((swap ..).trans_le (B.even_odd ha j hj t))
    ((swap ..).trans_le (B.even_odd ha k hk t))).trans_eq
  ring

theorem first_moment (j k : I) :
    ‖minus (hamiltonian S) (O.f j * O.f k)‖ ≤ 8*C^2 := by
  rw [swap]
  apply (comm_bound (O.norm j) (O.norm k)
    ((swap ..).trans_le (B.derivative j)) ((swap ..).trans_le (B.derivative k))).trans_eq
  ring

end Interaction
end Laughlin.Transport
