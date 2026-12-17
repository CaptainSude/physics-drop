import Laughlin.PrintRay

/-! # The matrix element of a displaced coherent orbital -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}

theorem single (e f : Rim.Index (n+1)) (h : 0 ≤ s*t) (r : ℝ) :
    tilt q n (s*t) * (r*√(s*t*q))^(e 0) * (tilt q n (s*t) * (r*√(s*t*q))^(f 0)) *
      Droplet.metric (wt q) (Rim.tail e) (Rim.tail f) =
      decay q (s*t) * Droplet.contact (wt q) (r*√(s*(q*t))) e f := by
  rw [Droplet.metric,Droplet.contact]
  split
  · rw [mul_mul_mul_comm,← sq,tilt_sq h,pow_add,mul_comm (q:ℝ) t,mul_assoc s]
    ring
  rw [mul_zero,mul_zero]

theorem pin (H : Reads q x u e a) (G : Reads q y v f c) (h : 0 ≤ s*t) (r : ℝ) :
    inner ℝ (Droplet.ray q t (Polar.ann q) s r x) (Droplet.ray q t (Polar.ann q) s r y) =
      bilinear u v a c (fun i j ↦ decay q (s*t) *
        Droplet.contact (wt q) (r*√(s*(q*t))) (e i) (f j)) := by
  cases n with
  | zero =>
    have he : Droplet.ray q t (Polar.ann q) s r x = 0 := by
      rw [Droplet.ray,ContinuousLinearMap.sum_apply]
      refine sum_eq_zero fun i hi ↦ ?_
      let j : Fin (q+1) := ⟨i,mem_range.mp hi⟩
      rw [ContinuousLinearMap.smul_apply,show Polar.ann q i = _ from Polar.remove j]
      exact smul_eq_zero_of_right _ (Polar.empty H.sector j)
    simp [he,bilinear,Droplet.contact]
  | succ n =>
    rw [metric (H.ray h r) (G.ray h r),bilinear.acted]
    exact bilinear.congr fun i _ j _ ↦ single (e i) (f j) h r

end Laughlin.Occupied.Print
