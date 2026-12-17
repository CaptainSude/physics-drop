import Laughlin.PolarAssembly
import Laughlin.PrintedColumns

/-! # Polynomial coordinates in the chart scaled by the square root of the flux -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}

def wt (q : ℕ) := Jets.wt q q

theorem weight (hi : i ≤ q) : wt q i = (q:ℝ)^i / (q.choose i:ℝ) :=
  (eq_div_iff (Nat.cast_pos.mpr (Nat.choose_pos hi) : 0 < (q.choose i:ℝ)).ne').mpr
    (Jets.Axis.wt_choose hi)

theorem wt_zero (hi : q < i) : wt q i = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · subst i; simp [wt,Jets.wt,Jets.ratio]
    exact (show wt q (i+1) = wt q i * Jets.ratio q q (i+1) from rfl).trans
      (by rw [ih h,zero_mul])

theorem weight_all (q i : ℕ) : wt q i = (q:ℝ)^i / (q.choose i:ℝ) := by
  rcases le_or_gt i q with hi|hi
  · exact weight hi
  simp [wt_zero hi,Nat.choose_eq_zero_of_lt hi]

def factor (q n i : ℕ) := Rim.scale q n i * √q^i

theorem square (q n i : ℕ) : factor q n i ^ 2 = ((n:ℝ)+1)*wt q i := by
  rw [factor,mul_pow,Rim.scale,sq_sqrt (by positivity),← pow_mul,mul_comm i 2,
    pow_mul,sq_sqrt (Nat.cast_nonneg _),weight_all]
  ring

def power (q : ℕ) (e : Rim.Index n) (z : Config n) := Rim.power e ((√q:ℂ) • z)

def Fits (q : ℕ) (u : Finset ι) (e : ι → Rim.Index n) :=
  ∀ i ∈ u, ∀ l, e i l ≤ q

structure Reads (q : ℕ) (x : Space (q+1)) (u : Finset ι) (e : ι → Rim.Index n)
    (a : ι → ℂ) : Prop where
  sector : x ∈ Occupied.sector _ n
  cap : Fits q u e
  eval : ∀ z, Polar.evaluation q n x z = ∑ i ∈ u, a i * power q (e i) z

theorem first (e : Rim.Index (n+1)) (z : Config n) (t : ℂ) :
    power q e (Fin.cons t z) = (√q:ℂ)^(e 0) * t^(e 0) * power q (Rim.tail e) z := by
  have he : (√q:ℂ) • (Fin.cons t z : Config (n+1)) = Fin.cons ((√q:ℂ)*t) ((√q:ℂ) • z) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [power,he,Rim.head_power,mul_pow]
  rfl

end Laughlin.Occupied.Print
