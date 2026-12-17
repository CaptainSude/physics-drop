import Laughlin.InsertionDerivative

/-!
# Conditioning the Laughlin gas at one electron

Removing an electron at z leaves a cubic insertion in the remaining
variables. The formula also holds on the collision set.
-/
noncomputable section
open MeasureTheory Finset
namespace Laughlin.Tracer.Plasma

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  {m n : ℕ} (G : SphereArea μ d)

omit [MeasurableSpace X] in
theorem reservoir_cons (z : X) (x : Fin n → X) :
    reservoir d (Fin.cons z x) = insertion d z x ^ 3 * reservoir d x := by
  unfold reservoir insertion
  simp only [Fin.prod_univ_succ,↓reduceIte,Fin.cons_zero,
    Fin.cons_succ,Fin.succ_pos,Fin.succ_lt_succ_iff,Fin.not_lt_zero,one_mul]
  rw [← Finset.prod_pow]
  simp only [← pow_mul]

include G

theorem kernel_cons (A : Fin m → X) (z : X) (x : Fin n → X) :
    kernel d A (Fin.cons z x) =
      insertion d z A * (kernel d A x * insertion d z x ^ 3) := by
  have h (i) : insertion d (A i) (Fin.cons z x) = d z (A i)^2 * insertion d (A i) x := by
    rw [insertion,Fin.prod_univ_succ,Fin.cons_zero,G.symm (A i) z]
    simp only [Fin.cons_succ,insertion]
  rw [kernel,reservoir_cons]
  simp_rw [h]
  rw [Finset.prod_mul_distrib,kernel]
  unfold insertion
  ring

theorem reservoir_full (x : Fin n → X) :
    reservoir d x = ∏ i, ∏ j, if i = j then 1 else d (x i) (x j)^3 := by
  let f := fun i j ↦ if i < j then d (x i) (x j)^3 else 1
  have he (i j) : (if i = j then 1 else d (x i) (x j)^3) = f i j * f j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,not_lt.mpr h.le,h.ne]
    · simp [f,h]
    simp [f,h,not_lt.mpr h.le,h.ne',G.symm (x j) (x i)]
  simp_rw [he,Finset.prod_mul_distrib]
  rw [prod_comm (f := fun i j ↦ f j i),← sq,← Finset.prod_pow,reservoir]
  apply prod_congr rfl
  intro i _
  rw [← Finset.prod_pow]
  apply prod_congr rfl
  intro j _
  by_cases h : i < j <;> simp [f,h,← pow_mul]

theorem reservoir_symm (n : ℕ) : Six.Symmetric (reservoir d (N := n)) := by
  intro x e
  rw [reservoir_full G,reservoir_full G]
  let f := fun i j ↦ if i = j then 1 else d (x i) (x j)^3
  have he (i j) : (if i = j then 1 else d ((x ∘ e) i) ((x ∘ e) j)^3) = f (e i) (e j) := by
    simp [f]
  simp_rw [he]
  simp_rw [fun i ↦ Equiv.prod_comp e (f (e i))]
  exact Equiv.prod_comp e (fun i ↦ ∏ j, f i j)

theorem kernel_symm (n : ℕ) (A : Fin m → X) : Six.Symmetric (kernel d A (N := n)) := by
  intro x e
  rw [kernel,kernel,reservoir_symm G n x e]
  congr 1
  exact prod_congr rfl fun i _ ↦ Equiv.prod_comp e (fun j ↦ d (A i) (x j)^2)

theorem conditional_symm (n : ℕ) (A : Fin m → X) (z : X) :
    Six.Symmetric (fun x : Fin n → X ↦ kernel d A (Fin.cons z x)) := by
  intro x e
  have he : insertion d z (x ∘ e) = insertion d z x :=
    Equiv.prod_comp e (fun i ↦ d z (x i)^2)
  dsimp only
  rw [kernel_cons G,kernel_cons G,kernel_symm G n A x e,he]

theorem measurable_kernel (N : ℕ) (A : Fin m → X) :
    Measurable (kernel d A : (Fin N → X) → ℝ) :=
  by
    let g := fun x : Fin N → X ↦ (A,x)
    have hg : Measurable g := measurable_const.prodMk measurable_id
    have he := (kernel_meas G m N).comp hg
    simp only [Function.comp_def,g] at he
    exact he

end Laughlin.Tracer.Plasma
