import Laughlin.LinkOperator
import Laughlin.LabEquation

/-!
# The same Schrödinger measurement in OpenAI's Fock coordinates

The matrix formula below starts with OAI.LaughlinFock.hamiltonian. Everything
up to the statement of records uses finite occupation matrices, an ODE and
the complex Hilbert space norm and inner product.
-/
noncomputable section
namespace Laughlin.Fock
open Occupied
open OAI.LaughlinFock (FockSpace FockMatrix)
open scoped Matrix InnerProductSpace Real

/-- Evaluation at a point of the stereographic chart, in annihilation coordinates. -/
def field (q : ℕ) (z : ℂ) : FockMatrix q :=
  ∑ i : Fin (q+1), ((√(q.choose i.val : ℝ) : ℂ) * z^i.val *
    (((√(1 + Complex.normSq z))⁻¹ : ℝ) : ℂ)^q) • OAI.LaughlinFock.annihilator q i

/-- The upstream Hamiltonian with one unit pin at each listed point. -/
def pinned {m : ℕ} (q : ℕ) (p : Fin m → ℂ) : FockMatrix q :=
  OAI.LaughlinFock.hamiltonian q + ∑ i, (field q (p i))ᴴ * field q (p i)

def act {q : ℕ} (A : FockMatrix q) (x : FockSpace q) : FockSpace q :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

/-- A wave function has support on N-element sets at time zero. It starts in
the normalized zero line and solves the rescaled Schrödinger equation.
The readout is its overlap with the initial vector. -/
def records (N : ℕ) (p : ℝ → Fin 2 → ℂ) (T : ℝ) (a : ℂ) : Prop :=
  let q := 3 * (N - 1) + 2
  ∃ u : ℝ → FockSpace q,
    ‖u 0‖ = 1 ∧ (∀ A, A.card ≠ N → u 0 A = 0) ∧
    act (pinned q (p 0)) (u 0) = 0 ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt u ((-Complex.I * T) • act (pinned q (p s)) (u s)) s) ∧
    a = inner ℂ (u 0) (u 1)

theorem field_eq (q : ℕ) (z : ℂ) :
    Link.realize q (field q z) = Lab.annihilator q z := by
  change Link.realize q (∑ i, Lab.column q z i • OAI.LaughlinFock.annihilator q i) =
    lower (Lab.column q z)
  simp only [map_sum, map_smul, Link.removal, lower]

theorem pinned_eq {m : ℕ} (q : ℕ) (p : Fin m → ℂ) :
    Link.realize q (pinned q p) = Lab.hamiltonian q p := by
  simp only [pinned, map_add, Link.hamiltonian_eq, map_sum, Link.product, Link.adjoint,
    field_eq, Lab.hamiltonian, Lab.pin]

theorem action {m : ℕ} (q : ℕ) (p : Fin m → ℂ) (x : FockSpace q) :
    act (pinned q p) x = Lab.hamiltonian q p x := by
  rw [← pinned_eq, Link.realize_apply]
  rfl

theorem support {q : ℕ} (x : FockSpace q) (N : ℕ) :
    x ∈ sector (q+1) N ↔ ∀ A, A.card ≠ N → x A = 0 := by
  rw [mem_sector]
  constructor
  · intro he A hA
    have h := congrArg (fun y : Space (q+1) ↦ y A) he
    dsimp only at h
    rw [Q_apply, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_natCast] at h
    have hne : (A.card : ℂ) ≠ (N : ℂ) := by exact_mod_cast hA
    exact (mul_eq_zero.mp (show ((A.card : ℂ) - N) * x A = 0 by
      rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hne)
  · intro h
    apply PiLp.ext
    intro A
    rw [Q_apply, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_natCast]
    by_cases hA : A.card = N
    · rw [hA]
    · rw [h A hA, mul_zero, mul_zero]

/-- Equivalence holds at every size and duration, before taking limits. -/
theorem records_iff (N : ℕ) (p : ℝ → Fin 2 → ℂ) (T : ℝ) (a : ℂ) :
    records N p T a ↔ Lab.records N p T a := by
  unfold records Lab.records
  simp only [action, support, Chart.flux]
  rfl

end Laughlin.Fock
