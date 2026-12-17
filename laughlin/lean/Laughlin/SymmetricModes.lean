import Laughlin.SymmetricJet

/-! # The two spin orbitals have no projection loss -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}

theorem excited_value (r : Pair) (σ : Spin.Bits q) :
    excited q r σ = (↑(√q):ℂ)⁻¹ * tangent r (mate r) (label σ) := by
  have he := Transport.Orbital.singleton q r (1:ℂ)
  rw [one_smul,one_smul] at he
  rw [excited,← Finset.sum_apply,← he,component]

theorem top (r : Pair) (p : Fin (q+1)) :
    pack (ground q r) p = (scale p:ℂ) * mono r p :=
  pack_value _ (mono r) (pure r) p

theorem first_mode (r : Pair) (p : Fin (q+1)) :
    pack (excited q r) p = (scale p:ℂ) * ((↑(√q):ℂ)⁻¹ * tangent r (mate r) p) :=
  pack_value _ (fun p ↦ (↑(√q):ℂ)⁻¹ * tangent r (mate r) p) (excited_value r) p

theorem fixed (q : ℕ) (r : Pair) (j : Bool) :
    project (mode q r j) = mode q r j := by
  cases j
  · exact symmetric _ (mono r) (pure r)
  exact symmetric _ (fun p ↦ (↑(√q):ℂ)⁻¹ * tangent r (mate r) p) (excited_value r)

theorem overlap (q : ℕ) (r s : Pair) (i j : Bool) (u v : ℂ) :
    dot (pack (u • mode q r i)) (pack (v • mode q s j)) =
      conj u * v * read (mode q r i) (mode q s j) := by
  rw [pack_scale,pack_scale,← pairing (fixed ..),dot,dot,mul_sum]
  exact sum_congr rfl fun p _ ↦ by simp only [Pi.smul_apply,smul_eq_mul,map_mul]; ring

theorem commute (a b : Fin (q+1) → ℂ) : dot b a = conj (dot a b) := by
  simp only [dot,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

end Laughlin.Occupied
