import Laughlin.MonopoleLP

/-! # Spectral subspaces of the shifted free monopole energy

In one variable the product of forms of degrees n+l and l (the latter
conjugated) spans the levels from zero through l. Their tensor products
give the spectral subspace below a prescribed total energy.
-/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset MeasureTheory Filter Tracer
open Transport.Orbital
open scoped ComplexConjugate Topology
variable {n m k q : ℕ}
open Globe
variable {A : Fin m → Point}
variable (l : Fin m → ℕ) (j : ∀ i, Fin (n+l i+1)) (r : ∀ i, Fin (l i+1))

def level (n : ℕ) (l : Fin m → ℕ) := ∑ i, l i * (n+l i+1)

theorem level_zero (n m : ℕ) : level n (0 : Fin m → ℕ) = 0 := by simp [level]

theorem level_pos (hn : level n l ≤ 0) : l = 0 := by
  funext i
  have h : l i * (n+l i+1) ≤ 0 := (single_le_sum (s := univ)
    (f := fun i ↦ l i * (n+l i+1)) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hn
  exact (mul_eq_zero.mp (Nat.eq_zero_of_le_zero h)).resolve_right (by omega)

def part (n : ℕ) (l : Fin m → ℕ) (j : ∀ i, Fin (n+l i+1)) (r : ∀ i, Fin (l i+1))
    (v : Bath n m) : C(Coordinates m,Bath n m) where
  toFun z := (∏ i, base (j i) (z i) * conj (base (r i) (z i))) • v
  continuous_toFun := by
    refine Continuous.smul (continuous_finset_prod _ fun i _ ↦ ?_) continuous_const
    exact ((base_continuous _).comp (continuous_apply i)).mul
      (continuous_star.comp ((base_continuous _).comp (continuous_apply i)))

def pool (n m k : ℕ) : Set (SectionSpace n m) :=
  {x | ∃ l : Fin m → ℕ, level n l ≤ k ∧
    ∃ j r v, x = embed (part n l j r v)}

def band (n m k : ℕ) := Submodule.span ℂ (pool n m k)

theorem increasing (h : k ≤ q) : band n m k ≤ band n m q := by
  apply Submodule.span_mono
  rintro _ ⟨l,hl,j,r,v,rfl⟩
  exact ⟨_,hl.trans h,j,r,v,rfl⟩

def residual (x : SectionSpace n m) (k : ℕ) :=
  Metric.infDist x (band n m k : Set (SectionSpace n m)) ^ 2

def kinetic (x : SectionSpace n m) := ∑' k, residual x k

theorem kinetic_nn (x : SectionSpace n m) : 0 ≤ kinetic x :=
  tsum_nonneg fun _ ↦ sq_nonneg _

end Laughlin.Occupied.Mobile
