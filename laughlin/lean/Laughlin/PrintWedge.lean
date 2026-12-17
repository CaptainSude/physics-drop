import Laughlin.PrintBulk

/-! # Bringing one coordinate of an alternating polynomial to the front -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}
open Transport.Orbital.Interpolation

def Alternating (g : Config n → ℂ) :=
  ∀ (z : Config n) (i j : Fin n), i ≠ j → g (z ∘ Equiv.swap i j) = -g z

theorem Alternating.restrict {g : Config (n+1) → ℂ} (h : Alternating g) (t : ℂ) :
    Alternating (fun z : Config n ↦ g (Fin.cons t z)) := by
  intro z i j hij
  have he : (Fin.cons t z : Config (n+1)) ∘ Equiv.swap i.succ j.succ =
      Fin.cons t (z ∘ Equiv.swap i j) := by
    funext l
    cases l using Fin.cases with
    | zero => simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm,Fin.cons_zero]
    | succ l =>
      by_cases hi : l = i
      · subst l; simp
      by_cases hj : l = j
      · subst l; simp
      simp [Equiv.swap_apply_of_ne_of_ne hi hj,Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_injective _ |>.ne hi) (Fin.succ_injective _ |>.ne hj)]
  simpa only [he] using h (Fin.cons t z) i.succ j.succ (Fin.succ_injective _ |>.ne hij)

theorem Alternating.flip {g : Config (n+2) → ℂ} (h : Alternating g) (t u : ℂ) (z : Config n) :
    g (Fin.cons t (Fin.cons u z)) = -g (Fin.cons u (Fin.cons t z)) := by
  have he : (Fin.cons u (Fin.cons t z) : Config (n+2)) ∘
      Equiv.swap 0 (Fin.succ (0 : Fin (n+1))) = Fin.cons t (Fin.cons u z) := by
    funext l
    cases l using Fin.cases with
    | zero => simp
    | succ l =>
      cases l using Fin.cases with
      | zero => simp
      | succ l => simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero l.succ) ((Fin.succ_injective _).ne (Fin.succ_ne_zero l)),
          Fin.cons_succ]
  rw [← he,h _ _ _ (by simp)]

theorem Alternating.move {g : Config (n+1) → ℂ} (h : Alternating g)
    (y : Config (n+1)) (i : Fin (n+1)) :
    (-1:ℂ)^i.val * g (Fin.cons (y i) (i.removeNth y)) = g y := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    simp only [this,Fin.val_zero,pow_zero,one_mul,Fin.removeNth_zero,Fin.cons_self_tail]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [Fin.val_zero,pow_zero,one_mul,Fin.removeNth_zero,Fin.cons_self_tail]
    | succ i =>
      rw [reduce,h.flip,Fin.val_succ,pow_succ,mul_neg_one,neg_mul_neg]
      simpa only [Fin.cons_self_tail] using ih (h.restrict (y 0)) (Fin.tail y) i

end Laughlin.Occupied.Print
