import Laughlin.PrintTerms

/-! # Exact annihilation coefficients with repeated exponent rows -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index (n+1)} {f : κ → Rim.Index (n+1)} {a : ι → ℂ} {c : κ → ℂ}

def tails (e : ι → Rim.Index (n+1)) (i : ι) := Rim.tail (e i)

theorem Fits.tail (H : Fits q u e) : Fits q u (tails e) :=
  fun i hi l ↦ H i hi l.succ

def take (q j : ℕ) (e : Rim.Index (n+1)) : ℝ := if j = e 0 then factor q n j else 0

def act (d : ι → ℝ) (a : ι → ℂ) (i : ι) := (d i:ℂ) * a i

open Polynomial

def slice (q : ℕ) (u : Finset ι) (e : ι → Rim.Index (n+1)) (a : ι → ℂ) (z : Config n) :=
  ∑ i ∈ u, C (a i * (√q:ℂ)^(e i 0) * power q (tails e i) z) * X^(e i 0)

theorem slice_eval (H : Reads q x u e a) (z : Config n) (t : ℂ) :
    Polar.evaluation q (n+1) x (Fin.cons t z) = (slice q u e a z).eval t := by
  rw [H.eval,slice,eval_finset_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [first,eval_mul,eval_C,eval_pow,eval_X,tails]
  ring

theorem Reads.erase (H : Reads q x u e a) (i : Fin (q+1)) :
    Reads q (Occupied.erase i x) u (tails e) (act (take q i.val ∘ e) a) := by
  refine ⟨Polar.erase_sector H.sector i,H.cap.tail,fun z ↦ ?_⟩
  rw [Polar.removal i (slice_eval H z),slice,finset_sum_coeff,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coeff_C_mul_X_pow,act,Function.comp_apply,take]
  split
  · rename_i h
    rw [factor,Complex.ofReal_mul,Complex.ofReal_pow,h]
    ring
  simp

theorem Reads.cut (H : Reads q x u e a) (hj : j ≤ q) :
    Reads q (Occupied.cut _ j x) u (tails e) (act (take q j ∘ e) a) := by
  rw [Occupied.cut,dif_pos (Nat.lt_succ_of_le hj)]
  exact H.erase _

end Laughlin.Occupied.Print
