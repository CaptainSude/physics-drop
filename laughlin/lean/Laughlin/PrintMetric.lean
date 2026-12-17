import Laughlin.PrintBilinear

/-! # Exact metric of all finite polynomial probes -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}

theorem counted (e f : Rim.Index (n+1)) (he : e 0 ≤ q) :
    (∑ i : Fin (q+1), take q i.val e * take q i.val f *
      Droplet.metric (wt q) (Rim.tail e) (Rim.tail f)) =
      ((n:ℝ)+1) * Droplet.metric (wt q) e f := by
  let i : Fin (q+1) := ⟨e 0,Nat.lt_succ_of_le he⟩
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · by_cases h : e = f
    · subst f
      simp only [take,i,↓reduceIte,Droplet.metric,← sq,square]
      have hv : Rim.volume (wt q) e = wt q (e 0) * Rim.volume (wt q) (Rim.tail e) :=
        Fin.prod_univ_succ _
      rw [hv,mul_assoc]
    conv_rhs => rw [Droplet.metric,if_neg h,mul_zero]
    by_cases hi : e 0 = f 0
    · have hh : Rim.tail e ≠ Rim.tail f := by
        intro ht
        apply h
        funext k
        cases k using Fin.cases with
        | zero => exact hi
        | succ k => exact congrFun ht k
      simp [Droplet.metric,hh]
    simp [take,i,hi]
  intro j _ hj
  rw [take,if_neg (fun he ↦ hj (Fin.ext he)),zero_mul,zero_mul]

theorem metric (H : Reads q x u e a) (G : Reads q y v f c) :
    inner ℝ x y = bilinear u v a c (fun i j ↦ Droplet.metric (wt q) (e i) (f j)) := by
  induction n generalizing x y a c with
  | zero => exact origin H G
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : (↑(n+1:ℕ):ℝ) ≠ 0)
    rw [trace G.sector,bilinear.scale,Nat.cast_succ]
    simp_rw [fun k ↦ ih (H.erase k) (G.erase k),bilinear.acted]
    rw [bilinear.sum]
    exact bilinear.congr fun i hi j _ ↦ counted (e i) (f j) (H.cap i hi _)

end Laughlin.Occupied.Print
