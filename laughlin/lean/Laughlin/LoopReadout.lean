import Laughlin.StaticLine

/-!
# A physical observation with any number of holes

At m = 2 and q = 3(N−1)+2 this agrees definitionally with Lab.records.
-/
noncomputable section
namespace Laughlin.Occupied.Lab
open Chart MeasureTheory Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
variable {N n m q k : ℕ} {z v : ℝ → Config m} {r b T : ℝ} {a c : ℂ}
variable {w : Space (q+1)} {x : Config m}

def recordAt (N q : ℕ) (z : ℝ → Config m) (T : ℝ) (a : ℂ) : Prop :=
  ∃ u : ℝ → Space (q+1),
    ‖u 0‖ = 1 ∧ u 0 ∈ sector _ N ∧ hamiltonian q (z 0) (u 0) = 0 ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt u ((-Complex.I * T) • hamiltonian q (z s) (u s)) s) ∧
    a = inner ℂ (u 0) (u 1)

def braid (N : ℕ) (z : ℝ → Config m) := recordAt N (flux N m) z

theorem braid_two (N : ℕ) (z : ℝ → Config 2) : braid N z = records N z := rfl

open Classical in
def result (N : ℕ) (z : ℝ → Config m) (T : ℝ) :=
  if h : ∃! a, braid N z T a then h.exists.choose else 0

theorem result_two (N : ℕ) (z : ℝ → Config 2) : result N z = amplitude N z := rfl

def atVector (z : ℝ → Config m) (w : Space (q+1)) (T : ℝ) (a : ℂ) :=
  ∃ u : ℝ → Space (q+1), u 0 = w ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt u ((-Complex.I * T) • hamiltonian q (z s) (u s)) s) ∧
    a = inner ℂ w (u 1)

theorem rescale (h : atVector z w T a) (hc : ‖c‖ = 1) : atVector z (c • w) T a := by
  obtain ⟨u,hu,hd,ha⟩ := h
  refine ⟨fun s ↦ c • u s,congrArg (c • ·) hu,fun s hs ↦ ?_,?_⟩
  · rw [map_smul,smul_comm _ c]
    exact (hd s hs).const_smul c
  rw [ha,inner_smul_left,inner_smul_right,← mul_assoc,Turn.unit_conj hc,one_mul]

theorem exact_record (hn : ‖w‖ = 1) (hc : w ∈ sector _ N) (hz : hamiltonian q (z 0) w = 0)
    (hl : ∀ v ∈ sector _ N, hamiltonian q (z 0) v = 0 → ∃ c : ℂ, v = c • w) :
    recordAt N q z T a ↔ atVector z w T a := by
  constructor
  · rintro ⟨u,hn',hq,hz',hd,ha⟩
    obtain ⟨c,hc'⟩ := hl _ hq hz'
    rw [hc',norm_smul,hn,mul_one] at hn'
    have he := rescale (w := u 0) (z := z) (T := T) (a := a) ⟨u,rfl,hd,ha⟩
      (c := conj c) (by rw [RCLike.norm_conj,hn'])
    rwa [hc',smul_smul,Turn.unit_conj hn',one_smul] at he
  rintro ⟨u,hu,hd,ha⟩
  exact ⟨u,by rw [hu,hn],by rw [hu]; exact hc,by rw [hu]; exact hz,hd,by rw [hu]; exact ha⟩

end Laughlin.Occupied.Lab
