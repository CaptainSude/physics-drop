import Laughlin.PlaneDisplacement

/-! # One step in the reduction of volume -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {A J K : Fin m → ℂ} {o : ℂ}


variable {F : Probe m} {k' n' : ℕ}

/-- b is the allowed radius in physical coordinates and r is a smaller
radius in coordinates relative to the test. At the second volume the
origin of the chart is the centre of the new droplet. -/
structure Shrink (P : Precision) (F : Probe m) (n n' : ℕ) (b r : ℝ) : Prop where
  radius : 0 < r
  along : ∀ o v A J, Fits (b+r) o v A → Fits (b+r) o v J →
    ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (Direction P F n o v A J t r)
  shift : ∀ o v A, Fits (b+r) o v A → (∀ i, ‖A i‖ ≤ r) →
    Nonempty (Match P (F n o v A) (F n' 0 1 A))

namespace Shrink
variable (H : Shrink P F n n' b r) (hA : Fits b o v A)
include H hA

theorem transfer : |F n o v A - F n' 0 1 (cropped r A)| ≤ P.e 3 := by
  have hr := H.radius.le
  have hA₁ := hA.enlarge (le_add_of_nonneg_right hr)
  have hA₂ : Fits (b+r) o v (bridge r A) := hA.cap hr (fun i ↦ norm_via hr _)
  have he (i) : ‖cropped r A i‖ ≤ r := norm_clamp hr _
  have hA₃ := hA.cap hr he
  have hm := traverse (first hr A) (H.along o v _ _ hA₁ hA₂)
  have hn := traverse (last hr A) (H.along o v _ _ hA₂ hA₃)
  have ho := (H.shift o v _ hA₃ he).some.close.trans (P.weaker (by decide : 4 ≤ 61))
  have hi := (abs_sub_le _ _ _).trans ((add_le_add hm hn).trans (P.two 4))
  exact (abs_sub_le _ _ _).trans ((add_le_add hi ho).trans (P.two 3))

end Shrink
end Laughlin.Plane

