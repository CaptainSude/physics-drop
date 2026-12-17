import Laughlin.PluralProbe

/-! # The degree-q polynomial represented by a number-sector vector -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Chart Polynomial
variable {p : Config m} {P : ℂ[X]}
variable {w : Space (q+1)} {f : Space (q+1) →L[ℝ] ℂ}

def annihilate (q : ℕ) (z : ℂ) := (lower (curve q (site z))).restrictScalars ℝ

def reader (q : ℕ) (x : Config n) := (vacuum _).comp (contract (annihilate q) x)

def chart (q n : ℕ) : Space (q+1) →ₗ[ℝ] (Config n → ℂ) :=
  LinearMap.pi (fun x ↦ (reader q x).toLinearMap)

theorem chart_apply (w : Space (q+1)) (x : Config n) :
    chart q n w x = vacuum _ (contract (annihilate q) x w) := rfl

theorem imaginary (q : ℕ) (x : Config n) :
    linearPhase (Occupied.J _) (reader q x) := by
  apply linearPhase.after (J := Occupied.J _) (show linearPhase (Occupied.J _) (vacuum _) from
    fun _ ↦ rfl)
  apply complex_product
  intro z
  apply ContinuousLinearMap.ext
  intro w
  change Complex.I • lower (curve q (site z)) w = lower (curve q (site z)) (Complex.I • w)
  rw [map_smul]

theorem chart_scale (w : Space (q+1)) (c : ℂ) (x : Config n) :
    chart q n (c • w) x = c * chart q n w x := complex_read (imaginary q x) c _

theorem at_front (w : Space (q+1)) (z : ℂ) (x : Config n) :
    chart q (n+1) w (Fin.cons z x) = reader q x (lower (curve q (site z)) w) := by
  rw [chart_apply,front]
  rfl

theorem number_lower (hw : w ∈ sector _ (n+1)) (v : Fin (q+1) → ℂ) :
    lower v w ∈ sector _ n := by
  rw [mem_sector] at hw ⊢
  rw [dec,hw,Nat.cast_succ,add_smul,one_smul,map_add,add_sub_cancel_right]
  exact (lower v).map_smul_of_tower _ _

end Laughlin.Occupied.Cut
