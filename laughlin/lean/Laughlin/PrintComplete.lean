import Laughlin.PrintGrid

/-! # Generation of the whole alternating polynomial space by coherent creation -/
noncomputable section
namespace Laughlin.Occupied.Print
open Finset Real Chart
open scoped ComplexConjugate InnerProductSpace
variable {n q k b i j : ℕ} {x y : Space (q+1)} {s t : ℝ}
  {ι κ : Type} {u : Finset ι} {v : Finset κ}
  {e : ι → Rim.Index n} {f : κ → Rim.Index n} {a : ι → ℂ} {c : κ → ℂ}
open Transport.Orbital.Interpolation

theorem generate (M : ∀ r, Submodule ℂ (Config r → ℂ))
    (base : (fun _ ↦ (1:ℂ)) ∈ M 0)
    (raise : ∀ r f, f ∈ M r → ∀ s, insertElectron f (fun t ↦ (1 + s*t)^q) ∈ M (r+1))
    {g : Config n → ℂ} (h : Alternating g) (hc : Fits q u e)
    (hg : ∀ z, g z = ∑ i ∈ u, a i * power q (e i) z) : g ∈ M n := by
  induction n generalizing a with
  | zero =>
    have he : g = g 0 • (fun _ : Config 0 ↦ (1:ℂ)) := by
      funext z
      rw [Subsingleton.elim z 0,Pi.smul_apply,smul_eq_mul,mul_one]
    exact he.symm ▸ (M 0).smul_mem _ base
  | succ n ih =>
    have he (t : ℂ) : restrict g t ∈ M n := by
      refine ih (a := fun i ↦ a i * (√q:ℂ)^(e i 0) * t^(e i 0)) (h.restrict t)
        hc.tail (fun z ↦ ?_)
      rw [restrict,hg]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [first,tails]
      ring
    have hu : (∑ j : Fin (q+1), insertElectron (restrict g (node q j))
        (fun t ↦ (basis q j).eval t)) ∈ M (n+1) := by
      refine (M (n+1)).sum_mem (fun j _ ↦ ?_)
      exact Transport.Orbital.Interpolation.all
        ((M (n+1)).comap (insertElectron (restrict g (node q j))))
        (raise n _ (he _)) (degree j).le
    rw [reconstruct h hc hg] at hu
    have hn : (↑(n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simpa only [inv_smul_smul₀ hn] using (M (n+1)).smul_mem (↑(n+1:ℕ):ℂ)⁻¹ hu

end Laughlin.Occupied.Print
