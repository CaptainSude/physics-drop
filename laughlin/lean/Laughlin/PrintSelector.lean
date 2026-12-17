import Laughlin.PrintTwo

/-! # Exact coefficient of the angular projector row -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index (n+2)} {f : κ → Rim.Index (n+2)} {a : ι → ℂ} {c : κ → ℂ}

def entry (q b : ℕ) (p : Rim.Index (n+2)) := (2:ℝ)⁻¹ * selector q b p

theorem Reads.doubled (H : Reads q x u e a) (b : ℕ) :
    Reads q ((2:ℝ) • row q b x) u (tails (tails e)) (act (selector q b ∘ e) a) := by
  rw [ordered]
  have hh := superpose (range (b+1)) (Deletion.cg q b)
    (fun i ↦ Occupied.cut _ (b-i) (Occupied.cut _ i x)) (fun i ↦ takePair q b i ∘ e)
    H.cap.tail.tail (fun i _ ↦ H.two b i)
  exact hh.replace fun i hi ↦ congrArg (fun z : ℝ ↦ (z:ℂ)*a i) (picked (e i) (H.cap i hi) b)

theorem Reads.row (H : Reads q x u e a) (b : ℕ) :
    Reads q (Occupied.row q b x) u (tails (tails e)) (act (entry q b ∘ e) a) := by
  have he := (H.doubled b).translate (2:ℝ)⁻¹
  rw [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0),act_twice] at he
  exact he

theorem strength_conversion (hq : 1 ≤ q) (n : ℕ) (hb : b ∈ Ico 1 (2*q)) :
    √(strength q n b)^2 = (2:ℝ) * (((n:ℝ)+2)*((n:ℝ)+1)) / Droplet.rowNorm (wt q) b := by
  have h := Deletion.flux_pos hq (mem_Ico.mp hb).1 (mem_Ico.mp hb).2
  rw [row_norm hq (mem_Ico.mp hb).1,strength,sq_sqrt (by positivity)]
  field_simp

end Laughlin.Occupied.Print
