import Laughlin.PrintSuperposition
import Laughlin.DualField

/-! # The coherent annihilator at arbitrary radius and phase sign -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index (n+1)} {f : κ → Rim.Index (n+1)} {a : ι → ℂ} {c : κ → ℂ}

def decay (q : ℕ) (b : ℝ) := ((1+b)^q)⁻¹

def tilt (q n : ℕ) (b : ℝ) := √((((n:ℝ)+1)*decay q b))

def rayFactor (q : ℕ) (b r : ℝ) (i : ℕ) :=
  √(Rim.bin q (Droplet.latitude b) i)*r^i

theorem tilt_sq (hb : 0 ≤ s) : tilt q n s ^ 2 = ((n:ℝ)+1)*decay q s := by
  unfold tilt decay
  rw [sq_sqrt (by positivity)]

theorem ray_coeff (hi : i ≤ q) (hb : 0 ≤ s) (n : ℕ) (r : ℝ) :
    rayFactor q s r i * factor q n i = tilt q n s * (r*√(s*q))^i := by
  have hn := Rim.bin_nn (Droplet.latitude_range hb) q i
  have hp : 0 < (q.choose i:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have he : √(Rim.bin q (Droplet.latitude s) i) * factor q n i =
      tilt q n s * √(s*q)^i := by
    apply (sq_eq_sq₀ (by unfold factor Rim.scale; positivity) (by unfold tilt; positivity)).mp
    rw [mul_pow,Print.square,sq_sqrt hn,Droplet.binomial _ _ _ hb,weight hi,mul_pow,
      tilt_sq hb,← pow_mul,mul_comm i 2,pow_mul,sq_sqrt (by positivity),mul_pow s]
    unfold decay
    field_simp
  rw [rayFactor,mul_pow,mul_right_comm,he]
  ring

theorem collect (p : Rim.Index (n+1)) (hp : p 0 ≤ q) (hb : 0 ≤ s) (r : ℝ) :
    (∑ j ∈ range (q+1), rayFactor q s r j * take q j p) =
      tilt q n s * (r*√(s*q))^(p 0) := by
  rw [sum_eq_single_of_mem (p 0) (mem_range.mpr (Nat.lt_succ_of_le hp)),take,if_pos rfl]
  · exact ray_coeff hp hb n r
  exact fun j _ hj ↦ by rw [take,if_neg hj,mul_zero]

theorem Reads.ray (H : Reads q x u e a) (h : 0 ≤ s*t) (r : ℝ) :
    Reads q (Droplet.ray q t (Polar.ann q) s r x) u (tails e)
      (act (fun i ↦ tilt q n (s*t) * (r*√(s*t*q))^(e i 0)) a) := by
  have hh := superpose (range (q+1)) (rayFactor q (s*t) r)
    (fun j ↦ Occupied.cut _ j x) (fun j ↦ take q j ∘ e) H.cap.tail
    (fun j hj ↦ H.cut (Nat.le_of_lt_succ (mem_range.mp hj)))
  have ht (j : ℕ) (hj : j ∈ range (q+1)) : Polar.ann q j x = Occupied.cut _ j x := by
    let i : Fin (q+1) := ⟨j,mem_range.mp hj⟩
    rw [show Polar.ann q j = _ from Polar.remove i,show Occupied.cut (q+1) j = _ from cut_val i]
    rfl
  rw [Droplet.ray,ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply]
  have hu : (∑ j ∈ range (q+1), rayFactor q (s*t) r j • (Polar.ann q j x)) =
      ∑ j ∈ range (q+1), rayFactor q (s*t) r j • (Occupied.cut _ j x) :=
    sum_congr rfl fun j hj ↦ congrArg (rayFactor q (s*t) r j • ·) (ht j hj)
  rw [← hu] at hh
  exact hh.replace fun i hi ↦ congrArg (fun z : ℝ ↦ (z:ℂ)*a i) (collect (e i) (H.cap i hi _) h r)

end Laughlin.Occupied.Print
