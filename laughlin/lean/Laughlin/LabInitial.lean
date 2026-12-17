import Laughlin.LabIdentification

/-! # Independence of the initial phase -/
noncomputable section
namespace Laughlin.Occupied.Lab
open Chart MeasureTheory Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
variable {N n m q k : ℕ} {z v : ℝ → Config 2} {r b T : ℝ} {a c : ℂ}

def specified (N : ℕ) (z : ℝ → Config 2) (w : States N) (T : ℝ) (a : ℂ) :=
  ∃ u : ℝ → States N, u 0 = w ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt u ((-Complex.I * T) • hamiltonian (flux N 2) (z s) (u s)) s) ∧
    a = inner ℂ w (u 1)

theorem scale (w : States N) (h : specified N z w T a) (hc : ‖c‖ = 1) :
    specified N z (c • w) T a := by
  obtain ⟨u,hu,hd,ha⟩ := h
  refine ⟨fun s ↦ c • u s,congrArg (c • ·) hu,fun s hs ↦ ?_,?_⟩
  · rw [map_smul,smul_comm _ c]
    exact (hd s hs).const_smul c
  rw [ha,inner_smul_left,inner_smul_right,← mul_assoc,Turn.unit_conj hc,one_mul]

structure Initial (N : ℕ) (p : Config 2) (w : States N) : Prop where
  norm : ‖w‖ = 1
  count : w ∈ sector _ N
  zero : hamiltonian (flux N 2) p w = 0
  line : ∀ v ∈ sector _ N, hamiltonian (flux N 2) p v = 0 → ∃ c : ℂ, v = c • w

theorem independence {w : States N} (hw : Initial N (z 0) w) :
    records N z T a ↔ specified N z w T a := by
  constructor
  · rintro ⟨u,hn,hq,hz,hd,ha⟩
    obtain ⟨c,hc⟩ := hw.line _ hq hz
    rw [hc,norm_smul,hw.norm,mul_one] at hn
    have he := scale (u 0) (z := z) (T := T) (a := a) ⟨u,rfl,hd,ha⟩
      (c := conj c) (by rw [RCLike.norm_conj,hn])
    rwa [hc,smul_smul,Turn.unit_conj hn,one_smul] at he
  rintro ⟨u,hu,hd,ha⟩
  exact ⟨u,by rw [hu,hw.norm],by rw [hu]; exact hw.count,by rw [hu,hw.zero],hd,by rw [hu]; exact ha⟩

end Laughlin.Occupied.Lab
