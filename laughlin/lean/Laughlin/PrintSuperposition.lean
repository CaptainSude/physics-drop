import Laughlin.PrintMetric

/-! # Expansion after superposition of several contractions -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}

theorem Reads.translate (H : Reads q x u e a) (r : ℝ) :
    Reads q (r • x) u e (act (fun _ ↦ r) a) := by
  refine ⟨(Occupied.sector _ _).smul_mem _ H.sector,H.cap,fun z ↦ ?_⟩
  simp only [map_smul,Pi.smul_apply,Complex.real_smul,H.eval,mul_sum,act,mul_assoc]

theorem act_twice (d g : ι → ℝ) :
    act d (act g a) = act (fun i ↦ d i * g i) a := by
  funext i
  simp [act,mul_assoc]

theorem superpose {η : Type*} (l : Finset η) (d : η → ℝ) (w : η → Space (q+1))
    (g : η → ι → ℝ) (hf : Fits q u e)
    (H : ∀ r ∈ l, Reads q (w r) u e (act (g r) a)) :
    Reads q (∑ r ∈ l, d r • w r) u e (act (fun i ↦ ∑ r ∈ l, d r * g r i) a) := by
  refine ⟨(Occupied.sector _ _).sum_mem (fun r hr ↦ (Occupied.sector _ _).smul_mem _ (H r hr).sector),hf,?_⟩
  intro z
  rw [map_sum,Finset.sum_apply]
  simp only [act,Complex.ofReal_sum,sum_mul]
  rw [sum_comm (s := u) (t := l)]
  refine sum_congr rfl fun r hr ↦ ?_
  simp only [map_smul,Pi.smul_apply,Complex.real_smul,(H r hr).eval,mul_sum,
    Complex.ofReal_mul,act,mul_assoc]

theorem Reads.replace (H : Reads q x u e a) {d : ι → ℂ} (hd : ∀ i ∈ u, a i = d i) :
    Reads q x u e d := by
  refine ⟨H.sector,H.cap,fun z ↦ (H.eval z).trans ?_⟩
  exact sum_congr rfl fun i hi ↦ congrArg (· * _) (hd i hi)

end Laughlin.Occupied.Print
