import Laughlin.FockMeasurements
import Laughlin.DriveConservation

/-!
# Conservation of particle number for the pinned Fock dynamics

The upstream matrix has no entries between sectors of different particle
number. Each pin is the product of the adjoint of a field with the field
itself. The field lowers particle number by one. A normalized N-electron
solution therefore stays in that sector with unit norm throughout the
experiment. This argument uses no gap.
-/
noncomputable section
namespace Laughlin.Fock
open Occupied
open OAI.LaughlinFock (FockSpace)
open scoped Matrix ComplexOrder ComplexConjugate
variable {q m N : ℕ}

theorem field_entry_zero (z : ℂ) (A B : OAI.LaughlinFock.Occupation q)
    (h : A.card + 1 ≠ B.card) : field q z A B = 0 := by
  simp only [field, Matrix.sum_apply, Matrix.smul_apply,
    OAI.LaughlinFock.annihilator_entry_eq_zero _ A B h, smul_zero, Finset.sum_const_zero]

theorem pinned_off_sector (p : Fin m → ℂ) (A B : OAI.LaughlinFock.Occupation q)
    (h : A.card ≠ B.card) : pinned q p A B = 0 := by
  rw [pinned, Matrix.add_apply, OAI.LaughlinFock.hamiltonian_entry_eq_zero A B h,
    zero_add, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun C _ ↦ ?_
  by_cases he : C.card + 1 = A.card
  · rw [field_entry_zero _ C B (he ▸ h : C.card + 1 ≠ B.card), mul_zero]
  · rw [Matrix.conjTranspose_apply, field_entry_zero _ C A he, star_zero, zero_mul]

theorem number_commutes (p : Fin m → ℂ) (x : FockSpace q) :
    Q _ (Lab.hamiltonian q p x) = Lab.hamiltonian q p (Q _ x) := by
  rw [← action, ← action]
  apply PiLp.ext
  intro A
  rw [Q_apply]
  change (A.card : ℂ) * (∑ B, pinned q p A B * x B) =
    ∑ B, pinned q p A B * (Q _ x) B
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Q_apply]
  by_cases h : A.card = B.card
  · rw [h, mul_left_comm]
  · rw [pinned_off_sector _ _ _ h, zero_mul, zero_mul, mul_zero]

theorem symmetric (p : Fin m → ℂ) (x y : FockSpace q) :
    inner ℂ x (Lab.hamiltonian q p y) = inner ℂ (Lab.hamiltonian q p x) y := by
  have hh : (pinned q p).IsHermitian :=
    ((OAI.LaughlinFock.hamiltonian_posSemidef q).add (Matrix.posSemidef_sum Finset.univ
      fun i _ ↦ Matrix.posSemidef_conjTranspose_mul_self (field q (p i)))).isHermitian
  rw [← pinned_eq, ← ContinuousLinearMap.adjoint_inner_right,
    ← Link.adjoint, hh.eq]

variable {p : ℝ → Fin m → ℂ} {T : ℝ} {u : ℝ → FockSpace q}

theorem norm_preserved (hd : ∀ s ∈ Set.Icc (0:ℝ) 1,
    HasDerivAt u ((-Complex.I * T) • Lab.hamiltonian q (p s) (u s)) s)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖u t‖ = ‖u 0‖ := by
  refine Dynamics.Unitary.conserve hd (fun s _ ↦ ?_) ht
  have h : conj (inner ℂ (u s) (Lab.hamiltonian q (p s) (u s))) =
      inner ℂ (u s) (Lab.hamiltonian q (p s) (u s)) :=
    (inner_conj_symm ..).trans (symmetric _ _ _).symm
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  have hz : (inner ℂ (u s) (Lab.hamiltonian q (p s) (u s))).im = 0 := by linarith only [hi]
  simp [real_inner, inner_smul_right, Complex.mul_re, hz]

/-- Conservation holds for every solution of the matrix equation, at any
flux and for any pin positions. -/
theorem conservation (hn : ‖u 0‖ = 1) (hs : ∀ A, A.card ≠ N → u 0 A = 0)
    (hd : ∀ s ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt u ((-Complex.I * T) • act (pinned q (p s)) (u s)) s) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ‖u t‖ = 1 ∧ ∀ A, A.card ≠ N → u t A = 0 := by
  simp only [action] at hd
  let P : End (q+1) := Q _ - (N:ℂ) • 1
  have hz (x : FockSpace q) : P x = 0 ↔ ∀ A, A.card ≠ N → x A = 0 := by
    rw [← support, mem_sector, ← Complex.coe_smul, Complex.ofReal_natCast]
    exact sub_eq_zero
  have hv (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (P ∘ u) ((-Complex.I * T) • Lab.hamiltonian q (p s) (P (u s))) s := by
    refine ((P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hd s h)).congr_deriv ?_
    change P ((-Complex.I * T) • Lab.hamiltonian q (p s) (u s)) =
      (-Complex.I * T) • Lab.hamiltonian q (p s) (P (u s))
    rw [map_smul]
    simp only [P, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, number_commutes, map_sub, map_smul]
  intro t ht
  refine ⟨(norm_preserved hd t ht).trans hn, (hz _).mp ?_⟩
  have h := norm_preserved (u := P ∘ u) hv t ht
  simpa only [Function.comp_apply, (hz _).mpr hs, norm_zero, norm_eq_zero] using h

end Laughlin.Fock
