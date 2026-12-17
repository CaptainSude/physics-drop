import Laughlin.PrintVacuum

/-! # Manipulating the real parts of complex matrix elements -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}

namespace bilinear
variable {M L : ι → κ → ℝ}

theorem congr (h : ∀ i ∈ u, ∀ j ∈ v, M i j = L i j) :
    bilinear u v a c M = bilinear u v a c L :=
  sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ congrArg (_ * ·) (h i hi j hj)

theorem scale (b : ℝ) :
    b * bilinear u v a c M = bilinear u v a c (fun i j ↦ b * M i j) := by
  simp only [bilinear,mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem sum {η : Type*} (s : Finset η) (L : η → ι → κ → ℝ) :
    (∑ k ∈ s, bilinear u v a c (L k)) =
      bilinear u v a c (fun i j ↦ ∑ k ∈ s, L k i j) := by
  simp only [bilinear,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_comm

theorem add :
    bilinear u v a c M + bilinear u v a c L = bilinear u v a c (fun i j ↦ M i j + L i j) := by
  simp only [bilinear,mul_add,sum_add_distrib]

theorem acted (g : ι → ℝ) (h : κ → ℝ) :
    bilinear u v (act g a) (act h c) M =
      bilinear u v a c (fun i j ↦ g i * h j * M i j) := by
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp [act]
  ring

end bilinear
end Laughlin.Occupied.Print
