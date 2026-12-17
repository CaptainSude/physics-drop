import Laughlin.OccupationGrade
import Laughlin.FockTangent

/-! # Orbits of bit strings for the symmetric spin tensor -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}

def ones (σ : Spin.Bits q) := univ.filter fun j ↦ σ j = true

theorem mem_ones (σ : Spin.Bits q) (j) : j ∈ ones σ ↔ σ j = true := by simp [ones]

theorem ones_inj : Function.Injective (ones (q:=q)) := by
  intro σ τ h
  funext j
  exact Bool.eq_iff_iff.mpr (by rw [← mem_ones,h,mem_ones])

def label (σ : Spin.Bits q) : Fin (q+1) :=
  ⟨(ones σ).card,Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin q))⟩

def group (p : Fin (q+1)) := univ.filter fun σ ↦ label σ = p

theorem group_card (p : Fin (q+1)) : (group p).card = q.choose p.val := by
  have h : (group p).card = (powersetCard p.val (univ : Finset (Fin q))).card := by
    apply card_bij (fun σ _ ↦ ones σ)
    · intro σ hσ
      exact mem_powersetCard.mpr ⟨subset_univ _,congrArg Fin.val (mem_filter.mp hσ).2⟩
    · exact fun _ _ _ _ e ↦ ones_inj e
    intro L hL
    let σ : Spin.Bits q := fun j ↦ decide (j ∈ L)
    have hs : ones σ = L := by ext j; simp [ones,σ]
    exact ⟨σ,mem_filter.mpr ⟨mem_univ _,Fin.ext (by
      change (ones σ).card = p.val
      exact hs ▸ (mem_powersetCard.mp hL).2)⟩,hs⟩
  rw [h,card_powersetCard,card_univ,Fintype.card_fin]

def scale (p : Fin (q+1)) : ℝ := √(q.choose p.val)

theorem scale_pos (p : Fin (q+1)) : 0 < scale p :=
  sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ p.isLt)))

theorem scale_sq (p : Fin (q+1)) : (scale p:ℂ)^2 = q.choose p.val := by
  rw [scale,← Complex.ofReal_pow,sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

end Laughlin.Occupied
