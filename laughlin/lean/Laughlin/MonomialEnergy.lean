import Laughlin.LowEnergy

/-!
# Finite polynomial probes

Use the rescaled coordinate √q z. Monomials are unnormalized.
The pair projector at total degree d has one row, proportional
to the difference of the two degrees. Its squared normalization
uses ordered rather than exterior tensor indices.
-/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}

structure Sheet (n : ℕ) where
  rows : Finset (Index n)
  coeff : Index n → ℂ

def slot (n k : ℕ) : Sheet n := ⟨(column n k).rows,(column n k).coeff⟩

namespace Sheet
variable (A D : Sheet n)

def eval (z : Config n) := ∑ e ∈ A.rows, A.coeff e * power e z
def fits (q : ℕ) := ∀ e ∈ A.rows, ∀ i, e i ≤ q

def matrix (F : Index n → Index n → ℝ) :=
  ∑ e ∈ A.rows, ∑ f ∈ D.rows, (conj (A.coeff e) * D.coeff f).re * F e f

theorem large : ∀ᶠ q in atTop, A.fits q := by
  unfold fits
  exact (eventually_all_finset A.rows).mpr fun e _ ↦ eventually_all.mpr fun i ↦
    eventually_ge_atTop _

theorem slot_eval (n k) (z : Config n) : (slot n k).eval z = part k z :=
  ((column n k).value z).symm

theorem slot_fits (hn : n ≤ N) (k) : (slot n k).fits (flux N 2) :=
  fun _ he j ↦ ((column n k).cap _ he j).trans (cap_le hn)

end Sheet

def metric (w : ℕ → ℝ) (e f : Index n) := if e = f then Rim.volume w e else 0

def contact (w : ℕ → ℝ) (a : ℝ) : {n : ℕ} → Index n → Index n → ℝ
  | 0, _, _ => 0
  | n+1, e, f => if Rim.tail e = Rim.tail f then
      ((n:ℝ)+1)*a^(e 0+f 0)*Rim.volume w (Rim.tail e) else 0

def rowNorm (w : ℕ → ℝ) (d : ℕ) :=
  ∑ i ∈ range (d+1), ((↑(d-i:ℕ):ℝ) - i)^2 / (w i * w (d-i))

def grade (e : Index (n+2)) := e 0 + Rim.tail e 0
def slope (e : Index (n+2)) := (Rim.tail e 0:ℝ) - (e 0:ℝ)

def pairEntry (w : ℕ → ℝ) : {n : ℕ} → Index n → Index n → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | n+2, e, f => if Rim.tail (Rim.tail e) = Rim.tail (Rim.tail f) ∧ grade e = grade f ∧ 0 < grade e then
     ((n:ℝ)+2)*((n:ℝ)+1)/2 * (slope e * slope f) / rowNorm w (grade e) *
       Rim.volume w (Rim.tail (Rim.tail e)) else 0

structure Scale where
  w : ℕ → ℝ
  t : ℝ
  decay : ℝ → ℝ

def globe (N : ℕ) : Scale where
  w := Jets.wt (flux N 2) (flux N 2)
  t := (flux N 2:ℝ)*length N
  decay s := ((1+s*length N)^(flux N 2))⁻¹

def sheetPlane : Scale where
  w := flat
  t := 3/4
  decay s := exp (-(s*(3/4)))

namespace Scale
variable (D : Scale)

def mass (A B : Sheet n) := A.matrix B (metric D.w)
def energy (s : ℝ) (A B : Sheet n) :=
  A.matrix B (fun e f ↦ pairEntry D.w e f + D.decay s *
    (contact D.w (√(s*D.t)) e f + contact D.w (-√(s*D.t)) e f))

def factor (n k : ℕ) := D.t^k / √(denominator n D.w)

theorem diagonal (A : Sheet n) :
    D.mass A A = ∑ e ∈ A.rows, ‖A.coeff e‖^2 * Rim.volume D.w e := by
  unfold mass Sheet.matrix
  refine sum_congr rfl fun e he ↦ ?_
  rw [sum_eq_single_of_mem e he]
  · rw [metric,if_pos rfl,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
  intro f _ hf
  simp [metric,Ne.symm hf]

end Scale

end Laughlin.Droplet
