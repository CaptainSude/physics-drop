import Laughlin.PoleRoute

/-! # Simultaneously transporting a list of poles -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {A J K : Fin m → ℂ} {o : ℂ}

def place (o v z : ℂ) := o+v*z
def marks (o v : ℂ) (A : Fin m → ℂ) (i) := place o v (A i)
def cropped (r : ℝ) (A : Fin m → ℂ) (i) := clamp r (A i)
def bridge (r : ℝ) (A : Fin m → ℂ) (i) := via r (A i)
def segment (A J : Fin m → ℂ) (t : ℝ) (i) := line (A i) (J i) t

def Fits (b : ℝ) (o v : ℂ) (A : Fin m → ℂ) :=
  ‖o‖ ≤ b ∧ ‖v‖ = 1 ∧ ∀ i, ‖marks o v A i‖ ≤ b

theorem Fits.enlarge (h : Fits b o v A) (he : b ≤ a) : Fits a o v A :=
  ⟨h.1.trans he,h.2.1,fun i ↦ (h.2.2 i).trans he⟩

theorem Fits.cap (h : Fits b o v A) (hr : 0 ≤ r) (he : ∀ i, ‖J i‖ ≤ r) :
    Fits (b+r) o v J := by
  refine ⟨h.1.trans (le_add_of_nonneg_right hr),h.2.1,fun i ↦ ?_⟩
  apply (norm_add_le ..).trans
  rw [norm_mul,h.2.1,one_mul]; exact add_le_add h.1 (he i)

theorem Fits.linear (ha : Fits b o v A) (hj : Fits b o v J)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : Fits b o v (segment A J t) := by
  refine ⟨ha.1,ha.2.1,fun i ↦ ?_⟩
  have he : marks o v (segment A J t) i =
      (1-t) • marks o v A i + t • marks o v J i := by
    simp only [marks,place,segment,line,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [he]
  apply (norm_add_le ..).trans
  have hc := sub_nonneg.mpr ht.2
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (ha.2.2 i) hc)
    (mul_le_mul_of_nonneg_left (hj.2.2 i) ht.1)).trans_eq (by ring)

structure Safe (r : ℝ) (A J : Fin m → ℂ) : Prop where
  clear : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, A i = J i ∨ r/2 ≤ ‖segment A J t i‖

theorem first (hr : 0 ≤ r) (A : Fin m → ℂ) : Safe r A (bridge r A) := by
  constructor
  intro t ht i
  rcases lt_or_ge ‖A i‖ r with h|h
  · left; simp [bridge,via,h]
  have hh := route hr h
  exact Or.inr (avoid hr h hh.1 hh.2.1 ht)

theorem last (hr : 0 ≤ r) (A : Fin m → ℂ) : Safe r (bridge r A) (cropped r A) := by
  constructor
  intro t ht i
  rcases lt_or_ge ‖A i‖ r with h|h
  · left; simp [bridge,via,clamp,cropped,h]
  have hh := route hr h
  exact Or.inr (avoid hr hh.1 hh.2.2.1 hh.2.2.2 ht)

theorem project (hr : r ≤ s) (hs : 0 ≤ s) (A : Fin m → ℂ) :
    cropped r (cropped s A) = cropped r A :=
  funext fun _ ↦ clamp_twice hs hr _

end Laughlin.Plane

