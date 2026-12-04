module

public import PaperLib.Analysis.PDE.ParabolicChemotaxis.Defs
public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Parabolic--Elliptic Chemotaxis: Equilibria, Concentration Sharpness, and Boundary Bumps

Formalizes spatially homogeneous equilibrium solutions and negative witnesses for the classical
parabolic--elliptic attraction--repulsion chemotaxis system, the planar supercritical uniform
equilibrium counterexample demonstrating the indispensability of boundary second-moment smallness
for finite-time blow-up, and the construction of smooth compactly supported boundary-concentrated
initial data of prescribed mass $M > 0$ and arbitrarily small boundary-anchored second moment
$\rho > 0$ on any open set $\Omega \subset \mathbb{R}^n$.

## Main declarations

- `PaperLib.Analysis.PDE.ParabolicChemotaxis.isClassicalChemotaxisSolution_homogeneous`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.isGlobalBoundedChemotaxisSolution_homogeneous`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.not_isLocalBlowUpChemotaxisSolution_homogeneous`:
  stationary equilibrium triples
  $(c_0, \frac{\alpha}{\beta} c_0, \frac{\gamma}{\delta} c_0)$ are global uniformly bounded
  classical solutions and cannot blow up in finite time.
- `PaperLib.Analysis.PDE.ParabolicChemotaxis.not_isClassicalChemotaxisSolution_neg_u`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.hasLInftyBlowUp_inv_sub_unitBall`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.not_hasLInftyBlowUp_const_one_unitBall`,
  `PaperLib.Analysis.PDE.ParabolicChemotaxis.not_isGlobalBoundedChemotaxisSolution_time_linear`:
  positive and negative witnesses for classical chemotaxis solutions, $L^\infty$ blow-up, and
  global uniform boundedness on the planar unit disk.
- `PaperLib.Analysis.PDE.ParabolicChemotaxis.volume_real_unitDisk_eq_pi`: Lebesgue area
  $|B(0, 1)| = \pi$ of the planar unit disk.
- `supercritical_homogeneous_equilibrium_globalBounded_no_blowUp` (in
  `PaperLib.Analysis.PDE.ParabolicChemotaxis`): supercritical mass $5\pi > 4\pi =
  M_{\mathrm{crit}}(1, 1, 2, 1)$ on $B(0, 1) \subset \mathbb{R}^2$ admits a unique global bounded
  stationary classical solution $(5, 5, 5)$ and no finite-time blow-up solution.
- `PaperLib.Analysis.PDE.ParabolicChemotaxis.exists_smooth_boundaryConcentrated_datum`: existence of
  nonnegative $u_0 \in C_c^\infty(\mathbb{R}^n)$ supported inside $\Omega$ with
  $\int_\Omega u_0 = M$ and $\int_\Omega u_0(x) \lVert x - x_B \rVert^2\,dx < \rho$ near any
  $x_B \in \partial\Omega$.

## References

- E. F. Keller and L. A. Segel, *Initiation of slime mold aggregation viewed as an instability*,
  J. Theor. Biol. **26** (1970), no. 3, 399--415, DOI `10.1016/0022-5193(70)90092-5`.
- T. Nagai, *Blowup of nonradial solutions to parabolic--elliptic systems modeling chemotaxis in
  two-dimensional domains*, J. Inequal. Appl. **6** (2001), no. 1, 37--55,
  DOI `10.1155/S1025583401000042`.
- H. Yu, Q. Guo, and S. Zheng, *Finite time blow-up of nonradial solutions in an
  attraction--repulsion chemotaxis system*, Nonlinear Anal. Real World Appl. **34** (2017),
  335--342, DOI `10.1016/j.nonrwa.2016.09.007`.
- Q. Guo, Z. Jiang, and S. Zheng, *Critical mass for an attraction--repulsion chemotaxis system*,
  Applicable Analysis **97** (2018), no. 13, 2349--2354, DOI `10.1080/00036811.2017.1366989`.

## Tags

chemotaxis, attraction-repulsion, Keller-Segel, homogeneous equilibrium, counterexample,
boundary-concentrated bump
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Topology

namespace PaperLib.Analysis.PDE.ParabolicChemotaxis

open TauCeti.PDE

/-! ### Section 1: Spatially Homogeneous Equilibria and Classical Witnesses -/

section HomogeneousEquilibria

private lemma gradient_const_eq_zero {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  ext i
  rw [gradient_apply_eq_fderiv, (hasFDerivAt_const c x).fderiv]
  simp

private lemma laplacian_const_eq_zero {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = fun _ ↦ 0 :=
    funext (gradient_const_eq_zero c)
  rw [← fderivDivergence_gradient_eq_laplacian (contDiff_const (c := c)) x, hg0,
    fderivDivergence_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x) _ = 0
  rw [(hasFDerivAt_const (0 : ℝ) x).fderiv]
  simp

private lemma screenedNeumann_const {n : ℕ} (D : GaussGreenBundle n) {lam c : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ x ∈ D.interiorSet, lam * c = g x) :
    IsClassicalScreenedNeumannSolution D lam g (fun _ ↦ c) :=
  isClassicalScreenedNeumannSolution_iff.mpr
    ⟨contDiff_const, fun x hx ↦ by rw [laplacian_const_eq_zero, neg_zero, zero_add, hg x hx],
      fun _ _ ↦ by rw [gradient_const_eq_zero, inner_zero_left]⟩

/-- For $\alpha \ge 0$, $\beta > 0$, $\gamma \ge 0$, $\delta > 0$, $c_0 \ge 0$, and $T > 0$, the
spatially homogeneous equilibrium $(c_0, \frac{\alpha}{\beta} c_0, \frac{\gamma}{\delta} c_0)$ is a
classical attraction--repulsion chemotaxis solution on any `GaussGreenBundle` over $[0, T)$. -/
theorem isClassicalChemotaxisSolution_homogeneous {n : ℕ} (D : GaussGreenBundle n)
    {α β γ δ χ ξ c₀ T : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hc₀ : 0 ≤ c₀) (hT : 0 < T) :
    IsClassicalChemotaxisSolution D α β γ δ χ ξ (fun _ ↦ c₀)
      (fun _ _ ↦ c₀) (fun _ _ ↦ (α / β) * c₀) (fun _ _ ↦ (γ / δ) * c₀) T := by
  have hrhs0 : ∀ x : EuclideanSpace ℝ (Fin n), chemotaxisParabolicRHS χ ξ (fun _ ↦ c₀)
      (fun _ ↦ (α / β) * c₀) (fun _ ↦ (γ / δ) * c₀) x = 0 := fun x ↦ by
    rw [chemotaxisParabolicRHS_eq_expanded χ ξ contDiff_const contDiff_const contDiff_const x,
      laplacian_const_eq_zero, laplacian_const_eq_zero, laplacian_const_eq_zero,
      gradient_const_eq_zero, inner_zero_left, inner_zero_left]
    ring
  exact isClassicalChemotaxisSolution_iff.mpr
    ⟨hT, fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨hc₀, by positivity, by positivity⟩,
      continuousOn_const, continuousOn_const, continuousOn_const,
      fun _ _ ↦ ⟨contDiff_const,
        screenedNeumann_const D fun _ _ ↦ by field_simp [hβ.ne'],
        screenedNeumann_const D fun _ _ ↦ by field_simp [hδ.ne']⟩,
      (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ hrhs0 p.1,
      fun x _ t _ ↦ by rw [hrhs0 x]; exact hasDerivAt_const t c₀,
      fun _ _ _ _ ↦ by rw [gradient_const_eq_zero, inner_zero_left]⟩

/-- Negative witness: the negative constant profile $u \equiv -1$ violates nonnegativity and hence
fails `IsClassicalChemotaxisSolution` on the planar unit disk `unitBallNeumannDomain 2`. -/
theorem not_isClassicalChemotaxisSolution_neg_u (α β γ δ χ ξ T : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (v w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    ¬ IsClassicalChemotaxisSolution (unitBallNeumannDomain 2) α β γ δ χ ξ u₀
      (fun _ _ ↦ -1) v w T := fun h ↦ by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (unitBallNeumannDomain 2).interiorSet := by
    rw [unitBallNeumannDomain_interiorSet]
    exact subset_closure (mem_ball_self zero_lt_one)
  have hnn := h.u_nonneg h0 ⟨le_rfl, h.horizon_pos⟩
  norm_num at hnn

private lemma tendsto_inv_sub_atTop {tStar : ℝ} :
    Tendsto (fun t : ℝ ↦ (tStar - t)⁻¹) (𝓝[<] tStar) atTop := by
  have hsub : Tendsto (fun t : ℝ ↦ tStar - t) (𝓝[<] tStar) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Continuous (fun t : ℝ ↦ tStar - t) := continuous_const.sub continuous_id
      simpa only [sub_self] using (hc.tendsto tStar).mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ sub_pos.mpr ht⟩
  exact tendsto_inv_nhdsGT_zero.comp hsub

private lemma measure_restrict_unitDisk_ne_zero :
    (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≠ 0 := by
  intro h0
  have h1 : (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) univ = 0 := by simp [h0]
  rw [Measure.restrict_apply_univ] at h1
  exact (measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 zero_lt_one).ne' h1

/-- Positive witness for `HasLInftyBlowUp`: the spatially constant singular profile
$(x, t) \mapsto (t^* - t)^{-1}$ blows up in $L^\infty(B(0, 1))$ at $t^* > 0$. -/
theorem hasLInftyBlowUp_inv_sub_unitBall {tStar : ℝ} (htStar : 0 < tStar) :
    HasLInftyBlowUp (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ t ↦ (tStar - t)⁻¹) tStar := by
  refine hasLInftyBlowUp_iff.mpr ⟨htStar, ?_⟩
  have hcongr : (fun t ↦ eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (tStar - t)⁻¹) ⊤
      (volume.restrict (ball 0 1))) =ᶠ[𝓝[<] tStar] fun t ↦ ENNReal.ofReal (tStar - t)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < tStar)
    rw [eLpNorm_const _ ENNReal.top_ne_zero measure_restrict_unitDisk_ne_zero]
    simp [Real.eNorm_eq_ofReal (inv_nonneg.mpr (sub_pos.mpr ht).le)]
  rw [Filter.limsup_congr hcongr]
  exact (ENNReal.tendsto_ofReal_atTop.comp tendsto_inv_sub_atTop).limsup_eq

/-- Negative witness for `HasLInftyBlowUp`: the constant profile $u \equiv 1$ does not blow up in
$L^\infty(B(0, 1))$ at any time $t^* \in \mathbb{R}$. -/
theorem not_hasLInftyBlowUp_const_one_unitBall (tStar : ℝ) :
    ¬ HasLInftyBlowUp (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ _ ↦ 1) tStar := by
  intro h
  obtain ⟨_, hlim⟩ := hasLInftyBlowUp_iff.mp h
  have hconst : (fun _ : ℝ ↦ eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ⊤
      (volume.restrict (ball 0 1))) = fun _ ↦ (1 : ℝ≥0∞) := funext fun _ ↦ by
    rw [eLpNorm_const _ ENNReal.top_ne_zero measure_restrict_unitDisk_ne_zero]
    simp
  rw [hconst, Filter.limsup_const] at hlim
  exact ENNReal.one_ne_top hlim

/-- For $\alpha \ge 0$, $\beta > 0$, $\gamma \ge 0$, $\delta > 0$, and $c_0 \ge 0$, the stationary
equilibrium triple $(c_0, \frac{\alpha}{\beta} c_0, \frac{\gamma}{\delta} c_0)$ is a global
uniformly bounded classical chemotaxis solution on any `GaussGreenBundle`. -/
theorem isGlobalBoundedChemotaxisSolution_homogeneous {n : ℕ} (D : GaussGreenBundle n)
    {α β γ δ χ ξ c₀ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) :
    IsGlobalBoundedChemotaxisSolution D α β γ δ χ ξ (fun _ ↦ c₀)
      (fun _ _ ↦ c₀) (fun _ _ ↦ (α / β) * c₀) (fun _ _ ↦ (γ / δ) * c₀) := by
  refine isGlobalBoundedChemotaxisSolution_iff.mpr
    ⟨fun _ hT ↦ isClassicalChemotaxisSolution_homogeneous D hα hβ hγ hδ hc₀ hT, ?_⟩
  let M : ℝ≥0∞ := max (ENNReal.ofReal c₀)
    (max (ENNReal.ofReal ((α / β) * c₀)) (ENNReal.ofReal ((γ / δ) * c₀)))
  refine ⟨M, max_lt ENNReal.ofReal_lt_top (max_lt ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),
    fun _ _ ↦ ?_⟩
  have hle : ∀ c : ℝ, 0 ≤ c →
      eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) ⊤ (volume.restrict D.interiorSet) ≤
        ENNReal.ofReal c :=
    fun c hc ↦ by
      by_cases hμ : volume.restrict D.interiorSet = 0
      · simp [hμ]
      · rw [eLpNorm_const _ ENNReal.top_ne_zero hμ]
        simp [Real.eNorm_eq_ofReal hc]
  exact ⟨(hle c₀ hc₀).trans (le_max_left _ _),
    (hle ((α / β) * c₀) (by positivity)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hle ((γ / δ) * c₀) (by positivity)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Negative witness for `IsGlobalBoundedChemotaxisSolution`: the linearly growing profile
$(x, t) \mapsto t$ is unbounded as $t \to \infty$ on `unitBallNeumannDomain 2`. -/
theorem not_isGlobalBoundedChemotaxisSolution_time_linear (α β γ δ χ ξ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (v w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    ¬ IsGlobalBoundedChemotaxisSolution (unitBallNeumannDomain 2) α β γ δ χ ξ u₀
      (fun _ t ↦ t) v w := by
  intro h
  obtain ⟨_, M, hM_lt, hM⟩ := isGlobalBoundedChemotaxisSolution_iff.mp h
  have ht₀ : 0 ≤ M.toReal + 1 := by positivity
  have hle := (hM (M.toReal + 1) ht₀).1
  rw [unitBallNeumannDomain_interiorSet,
    eLpNorm_const _ ENNReal.top_ne_zero measure_restrict_unitDisk_ne_zero] at hle
  simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one,
    Real.eNorm_eq_ofReal ht₀] at hle
  linarith [(ENNReal.ofReal_le_iff_le_toReal hM_lt.ne).mp hle]

/-- Negative witness for `IsLocalBlowUpChemotaxisSolution`: for $\alpha \ge 0$, $\beta > 0$,
$\gamma \ge 0$, $\delta > 0$, and $c_0 \ge 0$, the homogeneous equilibrium on
`unitBallNeumannDomain 2` cannot blow up in finite time at any $t^* \in \mathbb{R}$. -/
theorem not_isLocalBlowUpChemotaxisSolution_homogeneous {α β γ δ χ ξ c₀ tStar : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) :
    ¬ IsLocalBlowUpChemotaxisSolution (unitBallNeumannDomain 2) α β γ δ χ ξ (fun _ ↦ c₀)
      (fun _ _ ↦ c₀) (fun _ _ ↦ (α / β) * c₀) (fun _ _ ↦ (γ / δ) * c₀) tStar :=
  not_isLocalBlowUpChemotaxisSolution_of_isGlobalBounded
    (isGlobalBoundedChemotaxisSolution_homogeneous (unitBallNeumannDomain 2) hα hβ hγ hδ hc₀)

end HomogeneousEquilibria

/-! ### Section 2: Supercritical Concentration-Sharpness Counterexample on the Unit Disk -/

section ConcentrationSharpness

/-- The two-dimensional Lebesgue area `volume.real (ball 0 1)` of the open Euclidean unit disk in
$\mathbb{R}^2$ equals $\pi$. -/
theorem volume_real_unitDisk_eq_pi :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball]
  have hG : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by norm_num [Real.Gamma_add_one one_ne_zero]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat,
    Real.sq_sqrt Real.pi_pos.le, hG, div_one]
  exact ENNReal.toReal_ofReal Real.pi_pos.le

/-- **Supercritical mass without concentration does not blow up**: on the planar unit disk
`unitBallNeumannDomain 2` with $(\alpha, \beta, \gamma, \delta, \chi, \xi) = (1, 1, 1, 1, 2, 1)$,
the constant initial datum $u_0 \equiv 5$ lies in the attraction-dominated regime with supercritical
mass $\int_{B(0, 1)} u_0 = 5\pi > 4\pi = M_{\mathrm{crit}}(1, 1, 2, 1)$, yet $(5, 5, 5)$ is a
global uniformly bounded classical solution and no classical solution for $u_0 \equiv 5$ can blow up
in finite time. -/
theorem supercritical_homogeneous_equilibrium_globalBounded_no_blowUp :
    IsAttractionDominated 1 1 2 1 ∧
      criticalChemotacticMass 1 1 2 1 <
        ∫ _ in (unitBallNeumannDomain 2).interiorSet, (5 : ℝ) ∧
      IsGlobalBoundedChemotaxisSolution (unitBallNeumannDomain 2) 1 1 1 1 2 1
        (fun _ ↦ 5) (fun _ _ ↦ 5) (fun _ _ ↦ 5) (fun _ _ ↦ 5) ∧
      ¬ ∃ tStar u v w, IsLocalBlowUpChemotaxisSolution (unitBallNeumannDomain 2) 1 1 1 1 2 1
        (fun _ ↦ 5) u v w tStar := by
  have hglob : IsGlobalBoundedChemotaxisSolution (unitBallNeumannDomain 2) 1 1 1 1 2 1
      (fun _ ↦ 5) (fun _ _ ↦ 5) (fun _ _ ↦ 5) (fun _ _ ↦ 5) := by
    simpa only [div_one, one_mul] using
      isGlobalBoundedChemotaxisSolution_homogeneous (unitBallNeumannDomain 2)
        (χ := 2) (ξ := 1) zero_le_one zero_lt_one zero_le_one zero_lt_one (c₀ := 5) (by norm_num)
  refine ⟨isAttractionDominated_iff.mpr (by norm_num), ?_, hglob, ?_⟩
  · rw [criticalChemotacticMass_apply, unitBallNeumannDomain_interiorSet, setIntegral_const,
      smul_eq_mul, volume_real_unitDisk_eq_pi]
    have h4 : 4 * Real.pi / (2 * 1 - 1 * 1 : ℝ) = 4 * Real.pi := by ring
    linarith [Real.pi_pos, h4]
  · rintro ⟨tStar, u, v, w, hblow⟩
    have htStar : 0 < tStar := (isLocalBlowUpChemotaxisSolution_iff.mp hblow).1.horizon_pos
    have hT₂ : 0 < tStar + 1 := by linarith
    have h5 := (isGlobalBoundedChemotaxisSolution_iff.mp hglob).1 (tStar + 1) hT₂
    have hGG : IsGaussGreenBoundaryDomain (unitBallNeumannDomain 2).interiorSet
        (unitBallNeumannDomain 2) :=
      (isSmoothNeumannDomain_unitBallNeumannDomain (n := 2) (θ := 1 / 2)
        le_rfl (by norm_num) (by norm_num)).isGaussGreen
    have hopen : IsOpen (unitBallNeumannDomain 2).interiorSet := by
      rw [unitBallNeumannDomain_interiorSet]; exact isOpen_ball
    have hbdd : Bornology.IsBounded (unitBallNeumannDomain 2).interiorSet := by
      rw [unitBallNeumannDomain_interiorSet]; exact isBounded_ball
    exact not_lt_horizon_of_isLocalBlowUpChemotaxisSolution hGG hopen hbdd
      zero_lt_one zero_lt_one hblow h5 (lt_add_one tStar)

end ConcentrationSharpness

/-! ### Section 3: Smooth Compactly Supported Boundary-Concentrated Initial Data -/

section BoundaryConcentratedBump

/-- For any open set $\Omega \subset \mathbb{R}^n$, any boundary point $x_B \in \partial\Omega$, and
any $M > 0$ and $\rho > 0$, there exists a smooth compactly supported nonnegative datum
$u_0 \in C_c^\infty(\mathbb{R}^n)$ with $\mathrm{tsupport}\,u_0 \subseteq \Omega$, strict interior
positivity at some $y_0 \in \Omega$, total mass $\int_\Omega u_0 = M$, and boundary-anchored second
moment $\int_\Omega u_0(x) \lVert x - x_B \rVert^2\,dx < \rho$. -/
theorem exists_smooth_boundaryConcentrated_datum {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    {xB : EuclideanSpace ℝ (Fin n)} (hxB : xB ∈ frontier Ω)
    {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) :
    ∃ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u₀ ∧ HasCompactSupport u₀ ∧ tsupport u₀ ⊆ Ω ∧
        (∀ x, 0 ≤ u₀ x) ∧ (∃ y₀ ∈ Ω, 0 < u₀ y₀) ∧
        IntegrableOn u₀ Ω volume ∧
        IntegrableOn (fun x ↦ u₀ x * ‖x - xB‖ ^ 2) Ω volume ∧
        ∫ x in Ω, u₀ x = M ∧
        ∫ x in Ω, u₀ x * ‖x - xB‖ ^ 2 < ρ := by
  let η : ℝ := (1 / 2) * Real.sqrt (ρ / M)
  have hη : 0 < η := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hρ hM))
  have hη_sq : η ^ 2 = ρ / (4 * M) := by
    dsimp only [η]
    rw [mul_pow, Real.sq_sqrt (div_pos hρ hM).le]
    field_simp [hM.ne']
    ring
  obtain ⟨y₀, hy₀_ball, hy₀_Ω⟩ :=
    mem_closure_iff.mp hxB.1 (ball xB η) isOpen_ball (mem_ball_self hη)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp (hopen.inter isOpen_ball) y₀ ⟨hy₀_Ω, hy₀_ball⟩
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ_pos
  have hcb_sub : closedBall y₀ r ⊆ Ω ∩ ball xB η :=
    (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  have hcb_Ω : closedBall y₀ r ⊆ Ω := fun z hz ↦ (hcb_sub hz).1
  have hcb_η : closedBall y₀ r ⊆ ball xB η := fun z hz ↦ (hcb_sub hz).2
  let ψ : ContDiffBump y₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ M * ψ.normed volume x
  have hu₀_smooth : ContDiff ℝ (⊤ : ℕ∞) u₀ := contDiff_const.mul ψ.contDiff_normed
  have hu₀_cs : HasCompactSupport u₀ := ψ.hasCompactSupport_normed.mul_left
  have hu₀_tsupp : tsupport u₀ ⊆ Ω :=
    tsupport_mul_subset_right.trans (ψ.tsupport_normed_eq.trans_subset hcb_Ω)
  have hu₀_nonneg : ∀ x, 0 ≤ u₀ x := fun x ↦ mul_nonneg hM.le (ψ.nonneg_normed x)
  have hy₀_pos : 0 < u₀ y₀ := by
    dsimp only [u₀]
    rw [ψ.normed_def, ψ.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le)]
    exact mul_pos hM (div_pos zero_lt_one ψ.integral_pos)
  have hu₀_int : Integrable u₀ volume := ψ.integrable_normed.const_mul M
  have hmom_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ u₀ x * ‖x - xB‖ ^ 2) :=
    (continuous_const.mul ψ.continuous_normed).mul ((continuous_id.sub continuous_const).norm.pow 2)
  have hmom_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ u₀ x * ‖x - xB‖ ^ 2) volume :=
    hmom_cont.integrable_of_hasCompactSupport hu₀_cs.mul_right
  have hu₀_mass : ∫ x in Ω, u₀ x = M := by
    have hcompl : ∀ x ∉ Ω, u₀ x = 0 := fun x hxΩ ↦
      image_eq_zero_of_notMem_tsupport fun hxt ↦ hxΩ (hu₀_tsupp hxt)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    dsimp only [u₀]
    rw [integral_const_mul, ψ.integral_normed, mul_one]
  have hu₀_mom : ∫ x in Ω, u₀ x * ‖x - xB‖ ^ 2 < ρ := by
    have hpt : ∀ x ∈ Ω, u₀ x * ‖x - xB‖ ^ 2 ≤ (ρ / (4 * M)) * u₀ x := fun x _ ↦ by
      by_cases hx_cb : x ∈ closedBall y₀ r
      · have hx_η : ‖x - xB‖ < η := by simpa only [mem_ball, dist_eq_norm] using hcb_η hx_cb
        have hsq : ‖x - xB‖ ^ 2 ≤ ρ / (4 * M) := by
          rw [← hη_sq]
          exact sq_le_sq₀ (norm_nonneg _) hη.le |>.mpr hx_η.le
        have hm := mul_le_mul_of_nonneg_left hsq (hu₀_nonneg x)
        linarith
      · have hx_dist : ψ.rOut ≤ dist x y₀ := not_lt.mp fun hlt ↦
          hx_cb (ball_subset_closedBall (mem_ball.mpr hlt))
        have hu0 : u₀ x = 0 := by
          dsimp only [u₀]
          rw [ψ.normed_def, ψ.zero_of_le_dist hx_dist, zero_div, mul_zero]
        rw [hu0, zero_mul, mul_zero]
    have hle : ∫ x in Ω, u₀ x * ‖x - xB‖ ^ 2 ≤ ∫ x in Ω, (ρ / (4 * M)) * u₀ x :=
      setIntegral_mono_on hmom_int.integrableOn (hu₀_int.const_mul _).integrableOn
        hopen.measurableSet hpt
    rw [integral_const_mul, hu₀_mass] at hle
    have hqtr : (ρ / (4 * M)) * M = ρ / 4 := by
      field_simp [hM.ne']
    linarith
  exact ⟨u₀, hu₀_smooth, hu₀_cs, hu₀_tsupp, hu₀_nonneg, ⟨y₀, hy₀_Ω, hy₀_pos⟩,
    hu₀_int.integrableOn, hmom_int.integrableOn, hu₀_mass, hu₀_mom⟩

end BoundaryConcentratedBump

end PaperLib.Analysis.PDE.ParabolicChemotaxis
end
