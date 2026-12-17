import Laughlin.FockRebuild

/-! # Existence of the Laughlin section by coherent creation -/
noncomputable section
namespace Laughlin.Transport.Orbital.Interpolation
open Chart Polynomial Finset Function
variable {n m q k i : ℕ} {P : Polynomial ℂ} {z x : ℂ} {y : Config n} {a : Config m}

variable (M : ∀ r, Submodule ℂ (Config r → ℂ))
  (base : (fun _ ↦ (1:ℂ)) ∈ M 0)
  (raise : ∀ r f, f ∈ M r → ∀ s, insertElectron f (fun t ↦ (1 + s*t)^q) ∈ M (r+1))
include base raise

theorem complete (a : Config m) (h : n ≠ 0 → flux n m ≤ q) :
    (wave a : Config n → ℂ) ∈ M n := by
  induction n generalizing m with
  | zero =>
    have he : (wave a : Config 0 → ℂ) = fun _ ↦ 1 := by funext; simp [wave]
    rwa [he]
  | succ n ih =>
    have hq := h (Nat.succ_ne_zero n)
    have he (z : ℂ) : (restriction a z : Config n → ℂ) ∈ M n := by
      have hd := ih (holes3 a z) (by unfold flux at hq ⊢; omega)
      have heq : (restriction a z : Config n → ℂ) = (holes a).eval z •
          (wave (holes3 a z) : Config n → ℂ) := funext (prepend a z)
      rw [heq]
      exact (M n).smul_mem _ hd
    have hu : (∑ j : Fin (q+1), insertElectron (restriction a (n:=n) (node q j))
        (fun t ↦ (basis q j).eval t)) ∈ M (n+1) := by
      refine (M (n+1)).sum_mem (fun j _ ↦ ?_)
      exact Interpolation.all
        ((M (n+1)).comap (insertElectron (restriction a (node q j))))
        (raise n _ (he _)) (degree j).le
    rw [reconstruct a hq] at hu
    have hn : (↑(n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simpa only [inv_smul_smul₀ hn] using (M (n+1)).smul_mem (↑(n+1:ℕ):ℂ)⁻¹ hu

end Laughlin.Transport.Orbital.Interpolation
