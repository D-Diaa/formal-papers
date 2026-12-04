module

public import PaperLib.Analysis.PDE.ParabolicChemotaxis.Defs
public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain

import Mathlib.Analysis.Convex.Topology
import PaperLib.Analysis.PDE.ParabolicChemotaxis.Witnesses

/-!
# Homogeneous Base Case and Second-Moment Sharpness for Planar Chemotaxis

Proves two unconditional results under standard Lean axioms for the parabolic--elliptic
attraction--repulsion chemotaxis system on bounded planar Gauss--Green domains:

1. For every constant nonnegative initial datum $u_0 \equiv c_0 \ge 0$, the stationary triple
   $(c_0, \frac{\alpha}{\beta} c_0, \frac{\gamma}{\delta} c_0)$ is the unique global uniformly
   bounded classical solution on $\overline{\Omega} \times [0, \infty)$ and admits no finite-time
   blowing-up classical solution.
2. On the smooth bounded connected planar unit disk $B(0, 1) \subset \mathbb{R}^2$ in the
   attraction-dominated regime $(\alpha, \beta, \gamma, \delta, \chi, \xi) = (1, 1, 1, 1, 2, 1)$,
   the supercritical constant datum $u_0 \equiv 5$ satisfies
   $\int_{B(0, 1)} u_0 = 5\pi > 4\pi = \frac{4\pi}{\chi\alpha - \xi\gamma}$ yet admits no
   finite-time blowing-up classical solution, showing that supercritical mass alone without
   boundary second-moment concentration does not force finite-time blow-up.

## Main results

- `PaperLib.Analysis.PDE.ParabolicChemotaxis.maximal_classical_alternative_baseCase_homogeneous`:
  global boundedness, uniqueness, and non-blow-up of spatially homogeneous equilibria on any
  bounded open planar Gauss--Green domain.
- `PaperLib.Analysis.PDE.ParabolicChemotaxis.supercritical_blowUp_sharpness_without_secondMoment`:
  second-moment sharpness counterexample on `unitBallNeumannDomain 2` with supercritical mass
  $5\pi > 4\pi$.

## References

- E. F. Keller and L. A. Segel, *Initiation of slime mold aggregation viewed as an instability*,
  J. Theor. Biol. **26** (1970), no. 3, 399--415, DOI `10.1016/0022-5193(70)90092-5`.
- D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations **215** (2005), no. 1, 52--107, DOI `10.1016/j.jde.2004.10.022`.
- Y. Tao and Z.-A. Wang, *Competing effects of attraction vs. repulsion in chemotaxis*, Math. Models
  Methods Appl. Sci. **23** (2013), no. 1, 1--36, DOI `10.1142/S0218202512500443`.
- H. Yu, Q. Guo, and S. Zheng, *Finite time blow-up of nonradial solutions in an
  attraction--repulsion chemotaxis system*, Nonlinear Anal. Real World Appl. **34** (2017),
  335--342, DOI `10.1016/j.nonrwa.2016.09.007`.
- Q. Guo, Z. Jiang, and S. Zheng, *Critical mass for an attraction--repulsion chemotaxis system*,
  Applicable Analysis **97** (2018), no. 13, 2349--2354, DOI `10.1080/00036811.2017.1366989`.

## Tags

chemotaxis, attraction-repulsion, Keller-Segel, critical mass, homogeneous equilibrium
-/

public section
noncomputable section

open MeasureTheory Metric

namespace PaperLib.Analysis.PDE.ParabolicChemotaxis

open TauCeti.PDE

/-! ### Homogeneous Base Case and Second-Moment Sharpness (under standard Lean axioms) -/

section StandardLeanAxiomsBaseAndSharpness

/-- **Base Case (under standard Lean axioms) of Global Boundedness and Non-Blow-Up**: for every
bounded open Gauss--Green domain $D$ in $\mathbb{R}^2$ and every constant nonnegative initial datum
$u_0 \equiv c_0 \ge 0$ ($\alpha \ge 0$, $\beta > 0$, $\gamma \ge 0$, $\delta > 0$), the stationary
classical equilibrium $(c_0, \frac{\alpha}{\beta} c_0, \frac{\gamma}{\delta} c_0)$ is global and
uniformly bounded, uniquely determined on $\overline{\Omega} \times [0, \infty)$ among all global
classical solutions, and no finite-time blowing-up classical solution exists for $u_0$. -/
theorem maximal_classical_alternative_baseCase_homogeneous {D : GaussGreenBundle 2}
    (hGG : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hopen : IsOpen D.interiorSet) (hbdd : Bornology.IsBounded D.interiorSet)
    {α β γ δ χ ξ c₀ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hc₀ : 0 ≤ c₀) :
    IsGlobalBoundedChemotaxisSolution D α β γ δ χ ξ (fun _ ↦ c₀)
      (fun _ _ ↦ c₀) (fun _ _ ↦ (α / β) * c₀) (fun _ _ ↦ (γ / δ) * c₀) ∧
    (∀ u' v' w' : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      (∀ T > 0, IsClassicalChemotaxisSolution D α β γ δ χ ξ (fun _ ↦ c₀) u' v' w' T) →
      ∀ x ∈ closure D.interiorSet, ∀ t : ℝ, 0 ≤ t →
        u' x t = c₀ ∧ v' x t = (α / β) * c₀ ∧ w' x t = (γ / δ) * c₀) ∧
    ¬ ∃ tStar u' v' w',
      IsLocalBlowUpChemotaxisSolution D α β γ δ χ ξ (fun _ ↦ c₀) u' v' w' tStar := by
  have hgb := isGlobalBoundedChemotaxisSolution_homogeneous D hα hβ hγ hδ hc₀ (χ := χ) (ξ := ξ)
  refine ⟨hgb, fun u' v' w' hglob' x hx t ht ↦ ?_, ?_⟩
  · have hT : 0 < t + 1 := by linarith
    exact eqOn_of_isClassicalChemotaxisSolution hGG hopen hbdd hβ hδ (hglob' (t + 1) hT)
      ((isGlobalBoundedChemotaxisSolution_iff.mp hgb).1 (t + 1) hT) x hx t ⟨ht, lt_add_one t⟩
  · rintro ⟨tStar, u', v', w', hblow'⟩
    have htStar : 0 < tStar := (isLocalBlowUpChemotaxisSolution_iff.mp hblow').1.horizon_pos
    have hT : 0 < tStar + 1 := by linarith
    exact not_lt_horizon_of_isLocalBlowUpChemotaxisSolution hGG hopen hbdd hβ hδ hblow'
      ((isGlobalBoundedChemotaxisSolution_iff.mp hgb).1 (tStar + 1) hT) (lt_add_one tStar)

/-- **Hypothesis-Sharpness Counterexample (under standard Lean axioms) for Supercritical Blow-Up**:
on the smooth bounded connected planar domain `unitBallNeumannDomain 2` with attraction-dominated
parameters $(\alpha, \beta, \gamma, \delta, \chi, \xi) = (1, 1, 1, 1, 2, 1)$ and supercritical mass
$M = 5\pi > 4\pi = M_{\mathrm{crit}}(1, 1, 2, 1)$, supercritical mass alone without a boundary
second-moment concentration condition $\int_\Omega u_0(x)\lVert x - x_B\rVert^2\,dx < \rho$ does
not force finite-time blow-up: the smooth nonnegative constant initial datum $u_0 \equiv 5$
satisfies $\int_\Omega u_0 = M$ yet admits no finite-time blowing-up classical solution. -/
theorem supercritical_blowUp_sharpness_without_secondMoment :
    IsSmoothNeumannDomain (1 / 2) (unitBallNeumannDomain 2) ∧
      IsConnected (unitBallNeumannDomain 2).interiorSet ∧
      IsAttractionDominated 1 1 2 1 ∧
      criticalChemotacticMass 1 1 2 1 < 5 * Real.pi ∧
      ∃ u₀ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContinuousOn u₀ (closure (unitBallNeumannDomain 2).interiorSet) ∧
        (∀ x ∈ closure (unitBallNeumannDomain 2).interiorSet, 0 ≤ u₀ x) ∧
        ∫ x in (unitBallNeumannDomain 2).interiorSet, u₀ x = 5 * Real.pi ∧
        ¬ ∃ tStar u v w,
          IsLocalBlowUpChemotaxisSolution (unitBallNeumannDomain 2) 1 1 1 1 2 1 u₀ u v w tStar := by
  have hD : IsSmoothNeumannDomain (1 / 2) (unitBallNeumannDomain 2) :=
    isSmoothNeumannDomain_unitBallNeumannDomain (n := 2) (θ := 1 / 2)
      le_rfl (by norm_num) (by norm_num)
  have hconn : IsConnected (unitBallNeumannDomain 2).interiorSet := by
    rw [unitBallNeumannDomain_interiorSet]
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩
  obtain ⟨had, _, _, hno_blow⟩ := supercritical_homogeneous_equilibrium_globalBounded_no_blowUp
  have hmass_eq : ∫ _ in (unitBallNeumannDomain 2).interiorSet, (5 : ℝ) = 5 * Real.pi := by
    rw [unitBallNeumannDomain_interiorSet, setIntegral_const, smul_eq_mul,
      volume_real_unitDisk_eq_pi, mul_comm]
  have hcrit_lt : criticalChemotacticMass 1 1 2 1 < 5 * Real.pi := by
    rw [criticalChemotacticMass_apply]
    have h4 : 4 * Real.pi / (2 * 1 - 1 * 1 : ℝ) = 4 * Real.pi := by ring
    linarith [Real.pi_pos, h4]
  exact ⟨hD, hconn, had, hcrit_lt, fun _ ↦ 5, continuousOn_const, fun _ _ ↦ by norm_num,
    hmass_eq, hno_blow⟩

end StandardLeanAxiomsBaseAndSharpness

end PaperLib.Analysis.PDE.ParabolicChemotaxis
end
