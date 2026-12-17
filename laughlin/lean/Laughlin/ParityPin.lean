import Laughlin.AngularComponents

/-! # The normalized orbital factors cancel in the evaluation equations -/
noncomputable section
namespace Laughlin.Split
open Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {k i l : ℕ} {s t : ℝ} {D : Band U μ q 2 n} {B M : Op E}
  {b c : ℕ → Op E} {x : ℕ → E}
open Polynomial

def pin (q : ℕ) (t : ℝ) (c : ℕ → Op E) (i : ℕ) (s : ℝ) :=
  ∑ j ∈ range (q+1), s^j • entry q t c i j

omit [FiniteDimensional ℝ E] in
theorem pin_apply (q t c i s) (u : E) : pin q t c i s u =
    ∑ j ∈ range (q+1), s^j • (entry q t c i j u) := by
  simp only [pin,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]

omit [FiniteDimensional ℝ E] in
theorem entry_zero (c : ℕ → Op E) (t) (hi : i ≤ q) : entry q t c i 0 = c i := by
  simp [entry,mult_zero hi]

omit [FiniteDimensional ℝ E] in
theorem entry_past (c : ℕ → Op E) (t) (h : q < i+2*j) : entry q t c i j = 0 := by
  simp [entry,mult,factor,Nat.choose_eq_zero_of_lt h]

theorem cancel (h : i+2*j ≤ q) (t : ℝ) (n) :
    mult q t i j * Rim.scale q n (i+2*j) = t^j * Rim.scale q n i := by
  have hp : 0 < (q.choose (i+2*j):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  have he : 0 < (q.choose i:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [mult,factor,Rim.scale,Rim.scale,mul_comm _ (t^j),mul_assoc,
    ← sqrt_mul (by positivity)]
  congr 2
  field_simp

variable {L : Band U μ q 2 n} {V : Band U μ q 2 (n+1)}

def Contraction (V : Band U μ q 2 (n+1)) (L : Band U μ q 2 n) (c : ℕ → Op E) :=
  ∀ j ≤ q, Action V L (c j) j

theorem Contraction.row (h : Contraction V L c) {y : E} (hy : y ∈ V.space)
    (z : Config n) (P : ℂ[X]) (hh : P.natDegree ≤ q)
    (he : ∀ u, V.eval y (Fin.cons u z) = P.eval u) (s t i j) :
    s^j • entry q t c i j y ∈ L.space ∧
    L.eval (s^j • entry q t c i j y) z =
      (Rim.scale q n i : ℂ) * (((s*t:ℝ):ℂ)^j * P.coeff (i+2*j)) := by
  by_cases hj : i+2*j ≤ q
  · refine ⟨L.space.smul_mem _ (L.space.smul_mem _ ((h _ hj).maps _ hy)),?_⟩
    rw [entry,ContinuousLinearMap.smul_apply,map_smul,map_smul,Pi.smul_apply,
      Pi.smul_apply,(h _ hj).formula _ hy z P he,Complex.real_smul,Complex.real_smul,
      ← mul_assoc (mult q t i j : ℂ),← Complex.ofReal_mul,cancel hj]
    push_cast; ring
  rw [entry_past c t (lt_of_not_ge hj),coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

theorem Contraction.pin (h : Contraction V L c) {y : E} (hy : y ∈ V.space)
    (s t : ℝ) (he : ∀ z, V.eval y z = splitWave (s*t:ℝ) z)
    (hq : flux (n+1) 2 ≤ q) (hi : i ≤ 1) : Split.pin q t c i s y = 0 := by
  have hv z j := h.row hy z _ ((slice_degree _ _).trans hq)
    (fun u ↦ (he _).trans (slice _ u z)) s t i j
  rw [pin_apply]
  apply L.faithful (L.space.sum_mem fun j _ ↦ (hv 0 j).1) L.space.zero_mem
  funext z
  rw [map_sum,Finset.sum_apply,map_zero,Pi.zero_apply,
    sum_congr rfl (fun j _ ↦ (hv z j).2),← mul_sum,root_sum hi
      (by unfold flux at hq; omega) _ _
      ((quotient_degree _ _).trans (by unfold flux at hq; omega)),mul_zero]

end Laughlin.Split
