import Laughlin.Response
import Laughlin.Wave

/-!
# The particle-number sector in the full Fock space

The complex ground line is a real two-plane. The distinction matters for
clustering. The second component vanishes for a self-adjoint observation.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Laughlin
namespace Chart
open Polynomial Function
variable {n m : ℕ} {a : Config m} {V : Config n → ℂ}

/-- Standard affine-chart description of the pair and point constraints.
No condition on the number of solutions is imposed. -/
def Ordinary (a : Config m) (V : Config n → ℂ) :=
  (∀ (x : Config n) (i : Fin n), ∃ P : ℂ[X], P.natDegree ≤ flux n m ∧
    (∀ j, j ≠ i → (X - C (x j))^3 ∣ P) ∧ ∀ t, V (update x i t) = P.eval t) ∧
  ∀ x i b, V (update x i (a b)) = 0

theorem ordinary_wave (a : Config m) : Ordinary a (wave a : Config n → ℂ) := by
  constructor
  · intro x i
    obtain ⟨P, H, he⟩ := wave_admissible a x i
    exact ⟨P, H.1, H.2.1, he⟩
  · intro x i b
    obtain ⟨P, H, he⟩ := wave_admissible a x i
    have hd : X - C (a b) ∣ P :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ b)).trans H.2.2
    exact (he _).trans (Polynomial.dvd_iff_isRoot.mp hd)

end Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n m : ℕ}

/-- A chart for a number sector. Evaluation is scaled by one common nonzero
constant so that the unit vector w is represented by the displayed polynomial.
F is the full zero space. Its projection preserves particle number. -/
structure Sector (F : Submodule ℝ E) (n m : ℕ) where
  space : Submodule ℝ E
  eval : E →ₗ[ℝ] (Chart.Config n → ℂ)
  faithful : Set.InjOn eval space
  a : Chart.Config m
  distinct : Function.Injective a
  constraints : ∀ u ∈ space, u ∈ F ↔ Chart.Ordinary a (eval u)
  number : ∀ u ∈ space, F.starProjection u ∈ space
  w : E
  iw : E
  mem : w ∈ space
  imem : iw ∈ space
  eval_w : eval w = Chart.wave a
  eval_iw : ∀ x, eval iw x = Complex.I * Chart.wave a x
  unit : ‖w‖ = 1
  iunit : ‖iw‖ = 1
  ortho : ⟪w, iw⟫ = 0
  complex_closed : w ∈ F → iw ∈ F

namespace Sector
variable {F : Submodule ℝ E} (L : Sector F n m)

theorem ground : L.w ∈ F := by
  rw [L.constraints _ L.mem, L.eval_w]
  exact Chart.ordinary_wave _

theorem unique {x : E} (hx : x ∈ L.space) (h0 : x ∈ F) :
    ∃ r t : ℝ, x = r • L.w + t • L.iw := by
  have h := (L.constraints x hx).mp h0
  obtain ⟨c, hc, _⟩ := Chart.point_line L.distinct h.1 h.2
  refine ⟨c.re, c.im, L.faithful hx
    (L.space.add_mem (L.space.smul_mem _ L.mem) (L.space.smul_mem _ L.imem)) ?_⟩
  funext x'
  rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hc, L.eval_w,
    L.eval_iw, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im]

/-- The ground projection of the density observable acting on the ground
state. The full Fock kernel can be large. -/
theorem line {x : E} (hx : x ∈ L.space) (hreal : ⟪L.iw, x⟫ = 0) :
    F.starProjection x = ⟪L.w, x⟫ • L.w := by
  obtain ⟨r, t, h⟩ := L.unique (L.number _ hx) (F.starProjection_apply_mem _)
  have ht : t = 0 := by
    have hi : ⟪L.iw, F.starProjection x⟫ = 0 := by
      rw [← F.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (L.complex_closed L.ground), hreal]
    rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm L.w L.iw,
      L.ortho, real_inner_self_eq_norm_sq, L.iunit] at hi
    linarith
  rw [ht, zero_smul, add_zero] at h
  have hr : ⟪L.w, x⟫ = r := by
    calc
      _ = ⟪L.w, F.starProjection x⟫ := by
        rw [← F.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr L.ground]
      _ = r := by rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, L.unit]; ring
  rw [hr, h]

end Sector
end Laughlin
