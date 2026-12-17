import Laughlin.ShrinkingSpeed
import Laughlin.ControlError

/-! # Clearance in magnetic units and tightness of the two paths -/
noncomputable section
namespace Laughlin.Microscopic
open Real Chart Transport Filter MeasureTheory Sphere Dynamics Spin Braid Set
open scoped Topology RealInnerProductSpace
variable {n : ℕ} {s K R T t ε ℓ : ℝ} {p v : ℝ → Config 2}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {r : Angle ν}
  {B : Axes μ d r} {C : Affine μ d} {z : Config 2}
open Split

def room (s : ℝ) := min 1 (√s/2)

theorem room_pos (hs : 0 < s) : 0 < room s := lt_min one_pos (by positivity)

theorem clearance_bound (hn : 1 ≤ n) (hs : 0 ≤ s) (h : radius n s ≤ 1/3)
    (hl : 0 < ℓ) (hm : (n:ℝ)*ℓ^2 = 1) : room s * ℓ ≤ clearance (radius n s) 1 := by
  have he : √n * ℓ = 1 := by
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,sq_sqrt (by positivity),hm,one_pow]
  rw [clearance,min_eq_left (by linarith : 2*radius n s ≤ 1 - radius n s)]
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hl.le).trans
  rw [← magnetic_speed hn hs,mul_assoc,he]
  exact le_of_eq (by ring)

theorem exchange_tight (hn : 1 ≤ n) (hs : 0 < s) :
    TensorFields.Small (flux n 2) s (exchange (radius n s)) := by
  have hw : |π| ≤ 8 := by rw [abs_of_pos pi_pos]; linarith only [pi_le_four]
  have hr := radius_pos hn hs
  intro i
  left
  fin_cases i
  · exact ⟨radius n s,π,hw,tight hn hs.le (Complex.norm_of_nonneg hr.le),fun _ ↦ rfl⟩
  exact ⟨-(radius n s:ℂ),π,hw,tight hn hs.le (by rw [norm_neg,Complex.norm_of_nonneg hr.le]),
    fun _ ↦ by simp [exchange,circle,orbit]⟩

theorem control_tight (hn : 1 ≤ n) (hs : 0 < s) :
    TensorFields.Small (flux n 2) s (Braid.control (radius n s) 1) := by
  have hw : |2*π| ≤ 8 := by rw [abs_of_pos (by positivity)]; linarith only [pi_le_four]
  intro i
  fin_cases i
  · exact Or.inl ⟨radius n s,2*π,hw,tight hn hs.le
      (Complex.norm_of_nonneg (radius_pos hn hs).le),fun _ ↦ rfl⟩
  exact Or.inr ⟨((1:ℝ):ℂ),fun _ ↦ rfl⟩

end Laughlin.Microscopic
