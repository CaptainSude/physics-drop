import Laughlin.PrintExact

/-! # Testing arbitrary complex columns, including noncoherent orbitals -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index (n+1)} {f : κ → Rim.Index (n+1)} {a : ι → ℂ} {c : κ → ℂ}

def gain (w : ℕ → ℝ) (p : ℕ → ℂ) (e : Rim.Index (n+1)) :=
  p (e 0) * (√(((n:ℝ)+1)*w (e 0)):ℂ)

theorem gain_formula (p : ℕ → ℂ) (e : Rim.Index (n+1)) (h : e 0 ≤ q) :
    gain (wt q) p e = ∑ i : Fin (q+1), p i.val * (take q i.val e:ℂ) := by
  let i : Fin (q+1) := ⟨e 0,Nat.lt_succ_of_le h⟩
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp only [gain,take,i,↓reduceIte,← square,sqrt_sq
      (show 0 ≤ factor q n (e 0) by unfold factor Rim.scale; positivity)]
  intro j _ hj
  rw [take,if_neg (fun he ↦ hj (Fin.ext he)),Complex.ofReal_zero,mul_zero]

theorem Reads.lower (H : Reads q x u e a) (p : ℕ → ℂ) :
    Reads q (Occupied.lower (fun i ↦ p i.val) x) u (tails e)
      (fun i ↦ a i * gain (wt q) p (e i)) := by
  refine ⟨Cut.number_lower H.sector _,H.cap.tail,fun z ↦ ?_⟩
  rw [lower_apply,map_sum,Finset.sum_apply]
  simp only [Polar.evaluated_scale,fun i ↦ (H.erase i).eval z,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [gain_formula p _ (H.cap _ hi _),mul_sum,sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [act,Function.comp_apply]
  ring

def tailMass (w : ℕ → ℝ) (p : ℕ → ℂ) (A : Droplet.Sheet (n+1)) :=
  bilinear A.rows A.rows (fun i ↦ A.coeff i * gain w p i)
    (fun i ↦ A.coeff i * gain w p i)
    (fun i j ↦ Droplet.metric w (Rim.tail i) (Rim.tail j))

theorem Reads.contraction {A : Droplet.Sheet (n+1)} (H : Reads q x A.rows id A.coeff)
    {N : ℕ} (he : q = flux N 2) (p : ℕ → ℂ) :
    tailMass (wt q) p A ≤ (∑ i : Fin (q+1), ‖p i.val‖^2) * (Droplet.globe N).mass A A := by
  rw [← H.norm he]
  apply le_trans (b := ‖Occupied.lower (fun i : Fin (q+1) ↦ p i.val) x‖^2) _
    (Cut.contraction _ _)
  rw [← real_inner_self_eq_norm_sq,metric (H.lower p) (H.lower p)]
  exact le_rfl

end Laughlin.Occupied.Print
