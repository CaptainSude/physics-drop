import Laughlin.PrintAngular
import Laughlin.PrintPin

/-! # Matrix elements of the unpinned interaction in every particle sector -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}

theorem bulk (H : Reads q x u e a) (G : Reads q y v f c) (hq : 1 ≤ q) :
    inner ℝ x (Polar.interaction q y) =
      bilinear u v a c (fun i j ↦ Droplet.pairEntry (wt q) (e i) (f j)) := by
  match n with
  | 0 =>
    rw [(Polar.vanishes y).mpr (Polar.no_pair (by omega) G.sector)]
    simp [bilinear,Droplet.pairEntry]
  | 1 =>
    rw [(Polar.vanishes y).mpr (Polar.no_pair (by omega) G.sector)]
    simp [bilinear,Droplet.pairEntry]
  | n+2 =>
    change inner ℝ x (Source.operator q y) = _
    rw [Source.formula]
    simp_rw [fun b ↦ metric (H.row b) (G.row b),bilinear.acted]
    rw [bilinear.sum]
    exact bilinear.congr fun i hi j _ ↦ normalized (e i) (f j) hq (H.cap i hi)

open Split
variable {N : ℕ} {A B : Droplet.Sheet n}

theorem energy (H : Reads q x A.rows id A.coeff) (G : Reads q y B.rows id B.coeff)
    (he : q = flux N 2) (hs : 0 < s) (hn : 1 ≤ N) :
    inner ℝ x (Polar.interaction q y) +
      inner ℝ (Droplet.ray q (length N) (Polar.ann q) s 1 x)
        (Droplet.ray q (length N) (Polar.ann q) s 1 y) +
      inner ℝ (Droplet.ray q (length N) (Polar.ann q) s (-1) x)
        (Droplet.ray q (length N) (Polar.ann q) s (-1) y) =
      (Droplet.globe N).energy s A B := by
  have h := (mul_pos hs (length_pos hn)).le
  rw [bulk H G (by unfold flux at he; omega),pin H G h,pin H G h,
    bilinear.add,bilinear.add]
  subst q
  change _ = bilinear A.rows B.rows A.coeff B.coeff _
  refine bilinear.congr fun i _ j _ ↦ ?_
  simp only [id_eq,Droplet.globe,one_mul,neg_one_mul,wt,decay,mul_add,add_assoc]

end Laughlin.Occupied.Print
