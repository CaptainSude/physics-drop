import Laughlin.RotatingPair

/-!
# Angular connection of clusters of sizes m and 3

The factor in front of each chart area is the smooth contribution
from the electronic flux and the two-cluster interaction. The triple
is in the second slot.
-/
noncomputable section
namespace Laughlin.Chart.Group
open MeasureTheory Real Filter Tracer Tracer.Plasma Sphere Finset
open scoped RealInnerProductSpace ComplexConjugate Topology

variable {n m : ℕ} {z w : ℂ} {u t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ}
  {ν : Measure Θ} [IsProbabilityMeasure ν] {P : Angle ν} {B : Axes μ d P}
  {C : Affine μ d} (S : Section V J n (m+3)) (U : Isometry C S)
  (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)

def clusters (m : ℕ) (z w : ℂ) : Config (m+3) := poles m 3 z w

def movingIn (m : ℕ) (z w : ℂ) (s : ℝ) := clusters m (shrink z s) (shrink w s)

@[simp] theorem origin (m : ℕ) (z w : ℂ) : movingIn m z w 0 = clusters m z w := by
  simp [movingIn]

theorem inward (m : ℕ) (z w : ℂ) :
    velocity (movingIn m z w) (rotate (rotate (clusters m z w))) 0 := by
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa only [movingIn,clusters,poles,Fin.append_left,rotate,← mul_assoc,Complex.I_mul_I,neg_one_mul]
      using velocity_in z
  simpa only [movingIn,clusters,poles,Fin.append_right,rotate,← mul_assoc,Complex.I_mul_I,neg_one_mul]
    using velocity_in w

omit [IsProbabilityMeasure μ] in
theorem image (C : Affine μ d) (m : ℕ) (z w : ℂ) :
    C.point ∘ clusters m z w = poles m 3 (C.point z) (C.point w) := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp [clusters,poles]

include U in
theorem logarithm (B : Axes μ d P) (a : X) (hn : z ≠ w) :
    log (‖S.vector (clusters m z w)‖^2) =
    log U.c + log (Z μ d (n+1) (fun _ : Fin m ↦ a)) +
    n*(m*log (metric z) + 3*log (metric w)) +
    log (Guest.profile B 3 m a n (↑(n+1:ℕ)*chord z w)) - m*log (chord z w) := by
  have hd : 0 < d (C.point z) (C.point w)^2 := by rw [C.dist]; exact chord_pos hn
  have hl := Guest.insertion_log B a n m hd
  rw [C.dist] at hl
  rw [U.log_eq B.area,image,Fin.sum_univ_add,hl]
  simp only [clusters,poles,Fin.append_left,Fin.append_right,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

def smooth (n m : ℕ) (z w : ℂ) : ℝ :=
  -(((m:ℝ)*n+m)*R z + (3*(n:ℝ)+m)*R w)

variable [FiniteDimensional ℝ E]

def raw (z w : ℂ) :=
  S.connection (clusters m z w) (rotate (clusters m z w))
def statistical (z w : ℂ) := raw S z w - smooth n m z w

include U skew in
theorem angular_deriv (G : SphereArea μ d) (z w : ℂ) :
    HasDerivAt (fun s ↦ log (‖S.vector (movingIn m z w s)‖^2))
      (2 * raw S z w) 0 :=
  S.derivative_identity skew (inward m z w) (origin ..) (U.nonzero G _)

end Laughlin.Chart.Group
