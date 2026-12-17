import Laughlin.PrintBare
import Laughlin.MagneticStatistics

/-! # Realization at every flux of at least two, with no gap hypothesis -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}
open Occupied.Globe Sphere

theorem bare {A : Droplet.Sheet n} (h : Alternating A.eval) (hc : A.fits q) (hq : 2 ≤ q) :
    ∃ x : Space (q+1), Reads q x A.rows id A.coeff := by
  obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,by omega⟩
  obtain ⟨Θ,m,ν,hν,⟨R⟩⟩ := Sphere.turn
  let p (z : Config n) := A.eval ((√(k+2:ℕ):ℂ) • z)
  have hp : Alternating p := fun z i j hij ↦ h ((√(k+2:ℕ):ℂ) • z) i j hij
  have hf : Fits (k+2) A.rows id := fun _ hi j ↦ hc _ hi j
  have hx := generate (images (k+2)) (one (k+2))
    (create Globe.pole (round.regular R) k) (a := A.coeff) hp hf (fun z ↦ rfl)
  obtain ⟨w,hw,he⟩ := hx
  refine ⟨Polar.count n • w,(sector _ _).smul_mem _ hw,hf,fun z ↦ ?_⟩
  rw [Polar.evaluation,LinearMap.smul_apply,map_smul,inv_smul_smul₀ (Polar.count_pos n).ne',he]
  rfl

theorem Reads.norm {A : Droplet.Sheet n} (H : Reads q x A.rows id A.coeff)
    {N : ℕ} (he : q = flux N 2) : ‖x‖^2 = (Droplet.globe N).mass A A := by
  subst q
  rw [← real_inner_self_eq_norm_sq]
  exact metric H H

end Laughlin.Occupied.Print
