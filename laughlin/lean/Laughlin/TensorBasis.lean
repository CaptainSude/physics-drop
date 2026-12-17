import Laughlin.TensorExpand

/-! # Normalized spin coefficients and their action on a field -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
variable {u v : Pair} {p : ℂ} {j : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def component (q : ℕ) (u v : Pair) (j : ℕ) : ℂ →L[ℝ] Block q :=
  (√(q.choose j))⁻¹ • (ContinuousLinearMap.id ℝ ℂ).smulRight (coefficient q u v j)

theorem component_apply (q : ℕ) (u v : Pair) (j : ℕ) (z : ℂ) :
    component q u v j z = (√(q.choose j))⁻¹ • (z • coefficient q u v j) := rfl

theorem component_zero (q : ℕ) (u v : Pair) :
    component q u v 0 1 = ground q u := by
  rw [component_apply,Nat.choose_zero_right,Nat.cast_one,sqrt_one,inv_one,one_smul,one_smul,base]

theorem component_one (q : ℕ) (u : Pair) (p z : ℂ) :
    component q u (p • mate u) 1 z = (z*p) • excited q u := by
  rw [component_apply,Nat.choose_one_right,singleton]
  funext σ
  simp only [Pi.smul_apply,Complex.real_smul,smul_eq_mul,sum_apply,excited,Complex.ofReal_inv]
  ring

def adapted (M : Block q →L[ℝ] V) (u v : Pair) (j : ℕ) : ℂ →L[ℝ] V :=
  M.comp (component q u v j)

theorem row (M : Block q →L[ℝ] V) (u v : Pair) (z : ℂ) :
    Column.row q (adapted M u v) z = M (ground q (change u v z)) := by
  rw [Column.row,expansion,map_sum]
  apply sum_congr rfl
  intro j hj
  have hh := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))
  have hn : √(q.choose j) ≠ 0 := by positivity
  rw [adapted,ContinuousLinearMap.comp_apply,← map_smul,component_apply,
    smul_inv_smul₀ hn]

def normalized (q : ℕ) (u v : Pair) (z : ℂ) :=
  (Chart.first z:ℂ)^q • ground q (change u v z)

theorem column (M : Block q →L[ℝ] V) (u v : Pair) (z : ℂ) :
    Column.value q (adapted M u v) z = M (normalized q u v z) := by
  rw [Column.value,row,← map_smul]
  congr 1
  ext σ
  simp [normalized,Complex.real_smul]

end Laughlin.Transport.Orbital
