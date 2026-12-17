import Laughlin.LinkGap
import Laughlin.StaticGap
import Laughlin.FractionalStatistics

/-!
# A uniform gap on the whole occupation space and a unique zero line at filling 1/3

Distance is √N times the half chord. The inequality is the squared
distance to the kernel bounded by C times the energy, without imposing
a particle number on the test vector. Only the line uses the N sector.
-/
noncomputable section
namespace Laughlin.Statistics
open Chart Occupied MeasureTheory Filter Real
open Transport (activation)

theorem pinned (m : ℕ) :
    ∃ u C : ℝ, 0 < u ∧ 0 < C ∧ ∀ᶠ N in atTop, ∀ p : Config m,
      Lab.separated N u p →
      Lab.lowerBound (flux N m) p C ∧ Lab.line N (flux N m) p := by
  obtain ⟨Θ,mΘ,ν,hν,R,B,D⟩ := Globe.realize
  let g := Source.bulk
  obtain ⟨u,hu,ha⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (activation Transport.Orbital.Vacancy.positive zero_lt_one m)).exists
  let K := Transport.Orbital.Vacancy.constant
  have hk : 1 ≤ K := Transport.Orbital.Vacancy.positive
  have hc : 0 < Dynamics.cost K m := by
    have he := zero_lt_one.trans_le (Electronic.cost_one (m := m) hk)
    unfold Dynamics.cost
    positivity
  refine ⟨u,_,hu,hc,?_⟩
  filter_upwards [eventually_ge_atTop (g.threshold+2),eventually_ge_atTop (m+3)] with N hN hn
  intro p hp
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  let o := Globe.pole
  have H := (g.standard D o m).stock.single (n+2) hN
  exact ⟨Lab.static_gap D o (g.high hN _) (g.present hN _) H p (by omega) (by omega) ha hp,
    Lab.ground_line D o (g.high hN _) (g.present hN _) H p (Lab.distinct p hp hu)⟩

end Laughlin.Statistics
