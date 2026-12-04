module

public import PaperLib.Probability.Distributions.PowerSeries.Basic

import TauCeti.Analysis.Analytic.Inverse

/-!
# Mean Parameterization, Covariance Characteristics, and Generating-Function Equation

For a nondegenerate formal power series $\omega \in \mathbb{R}[\![X]\!]$
(`IsNondegeneratePSDSeries`), the identity $y\,m'_\omega(y) = v_\omega(y) > 0$ implies that the
expectation map $x = m_\omega(y) = y\,\omega'(y)/\omega(y)$ (`psdMean ω`) is strictly increasing and
real-analytic on `psdPosRadiusSet ω`, mapping it bijectively onto a nonempty open convex interval
`psdMeanRange ω` with real-analytic inverse $y = f_\omega(x)$ (`psdInvMean ω`).

Expressing the variance as a function of the mean defines the **covariance characteristic** (or
**variance function**) `psdCovariance ω x = psdVariance ω (psdInvMean ω x)`, satisfying
$V_\omega(x) = f_\omega(x)/f'_\omega(x)$, while the mean-parameterized probability generating
function `psdMeanPGF ω z x` satisfies
\[
  V_\omega(x)\,\frac{\partial P_\omega}{\partial x}(z, x)
    - z\,\frac{\partial P_\omega}{\partial z}(z, x)
    + x\,P_\omega(z, x) = 0.
\]
This module also proves positive scalar invariance (`PowerSeries.C c * ω` for `0 < c`) and derives
the explicit mean ranges, inverse maps, mean-parameterized generating functions, and covariance
characteristics for the Bernoulli (`x * (1 - x)` on `(0, 1)`), geometric (`x * (1 + x)` on
`(0, ∞)`), and Poisson (`x` on `(0, ∞)`) families.

## Main declarations

* Mean range and inverse: `convex_psdPosRadiusSet`, `isOpen_psdPosRadiusSet`,
  `strictMonoOn_psdMean`, `psdMeanRange`, `psdInvMean`, `psdMeanRange_nonempty`,
  `isOpen_psdMeanRange`, `convex_psdMeanRange`, `psdInvMean_mem_psdPosRadiusSet`,
  `psdMean_psdInvMean`, `psdInvMean_psdMean`, `analyticAt_psdInvMean`, `deriv_psdInvMean`,
  `deriv_psdInvMean_pos`.
* Covariance characteristic: `psdCovariance`, `IsPSDCovariance`, `IsPSDCovarianceOn`,
  `psdCovariance_eq_variance`, `psdCovariance_eq_div_deriv_psdInvMean`,
  `psdCovariance_mul_deriv_psdInvMean`, `psdCovariance_pos`, `analyticOnNhd_psdCovariance`.
* Mean-parameterized generating function and PDE: `psdMeanPGF`, `psdMeanPGF_one`,
  `psdMeanPGF_eq_div`, `differentiableAt_psdMeanPGF_right`, `differentiableAt_psdMeanPGF_left`,
  `psdCovariance_mul_deriv_psdMeanPGF_sub_mul_deriv_add_mul_eq_zero`.
* Scale invariance and classical benchmarks: `powerSeriesMeasure_C_mul`, `psdCovariance_C_mul`,
  `isPSDCovariance_bernoulli`, `isPSDCovariance_geometric`, `isPSDCovariance_poisson`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal PowerSeries Topology

namespace PaperLib.ProbabilityTheory

/-! ### Strict Monotonicity and Real-Analytic Inverse of the Mean Map -/

private lemma psdPosRadiusSet_cases (ω : ℝ⟦X⟧) :
    psdPosRadiusSet ω = ∅ ∨ psdPosRadiusSet ω = Set.Ioi 0 ∨
      ∃ R : ℝ, psdPosRadiusSet ω = Set.Ioo 0 R := by
  rcases eq_or_ne ω.radius 0 with h0 | hpos
  · left
    ext y
    simp [h0]
  · rcases eq_or_ne ω.radius ⊤ with htop | hfin
    · right; left
      ext y
      simp [htop, ENNReal.ofReal_lt_top]
    · right; right
      refine ⟨ω.radius.toReal, ?_⟩
      ext y
      simp only [mem_psdPosRadiusSet_iff, Set.mem_Ioo]
      exact and_congr_right fun hy ↦ ENNReal.ofReal_lt_iff_lt_toReal hy.le hfin

private lemma pos_of_mem_psdPosRadiusSet {ω : ℝ⟦X⟧} {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    0 < y :=
  (mem_psdPosRadiusSet_iff.mp hy).1

private lemma ofReal_lt_radius_of_mem_psdPosRadiusSet {ω : ℝ⟦X⟧} {y : ℝ}
    (hy : y ∈ psdPosRadiusSet ω) : ENNReal.ofReal y < ω.radius :=
  (mem_psdPosRadiusSet_iff.mp hy).2

/-- The positive convergence interval `psdPosRadiusSet ω` is convex in `ℝ` for every `ω : ℝ⟦X⟧`. -/
theorem convex_psdPosRadiusSet (ω : ℝ⟦X⟧) : Convex ℝ (psdPosRadiusSet ω) := by
  rcases psdPosRadiusSet_cases ω with h | h | ⟨R, h⟩
  · rw [h]; exact convex_empty
  · rw [h]; exact convex_Ioi 0
  · rw [h]; exact convex_Ioo 0 R

/-- The positive convergence interval `psdPosRadiusSet ω` is open in `ℝ` for every `ω : ℝ⟦X⟧`. -/
theorem isOpen_psdPosRadiusSet (ω : ℝ⟦X⟧) : IsOpen (psdPosRadiusSet ω) := by
  rcases psdPosRadiusSet_cases ω with h | h | ⟨R, h⟩
  · rw [h]; exact isOpen_empty
  · rw [h]; exact isOpen_Ioi
  · rw [h]; exact isOpen_Ioo

/-- Whenever `0 < ω.radius`, `psdPosRadiusSet ω` is nonempty. -/
theorem psdPosRadiusSet_nonempty {ω : ℝ⟦X⟧} (hR : 0 < ω.radius) :
    (psdPosRadiusSet ω).Nonempty := by
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR
  refine ⟨(r : ℝ), ?_⟩
  rw [mem_psdPosRadiusSet_iff]
  exact ⟨by exact_mod_cast hr0, by simpa using hrR⟩

/-- For a nondegenerate PSD series `ω`, the mean function `psdMean ω` is strictly increasing on
`psdPosRadiusSet ω`. -/
theorem strictMonoOn_psdMean {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) :
    StrictMonoOn (psdMean ω) (psdPosRadiusSet ω) := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  have hne : ω ≠ 0 := hω.ne_zero
  have hdiff : DifferentiableOn ℝ (psdMean ω) (psdPosRadiusSet ω) := fun y hy ↦
    (hasDerivAt_psdMean hne hy).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_psdPosRadiusSet ω) hdiff.continuousOn fun y hy ↦ ?_
  rw [(isOpen_psdPosRadiusSet ω).interior_eq] at hy
  rw [deriv_psdMean hne hy]
  exact div_pos (psdVariance_pos_of_isNondegeneratePSDSeries hω hy)
    (pos_of_mem_psdPosRadiusSet hy)

/-- The range `psdMean ω '' psdPosRadiusSet ω` of attainable expectations of the power series
distribution family generated by `ω`. -/
noncomputable def psdMeanRange (ω : ℝ⟦X⟧) : Set ℝ :=
  psdMean ω '' psdPosRadiusSet ω

/-- Unfolding definition of `psdMeanRange`. -/
theorem psdMeanRange_def (ω : ℝ⟦X⟧) :
    psdMeanRange ω = psdMean ω '' psdPosRadiusSet ω :=
  (rfl)

/-- Membership characterization of `psdMeanRange ω`. -/
@[grind =]
theorem mem_psdMeanRange_iff {ω : ℝ⟦X⟧} {x : ℝ} :
    x ∈ psdMeanRange ω ↔ ∃ y ∈ psdPosRadiusSet ω, psdMean ω y = x :=
  Iff.rfl

/-- The inverse mean parameterization `f_ω : ℝ → ℝ` sending a target mean `x ∈ psdMeanRange ω` to
the unique parameter `y ∈ psdPosRadiusSet ω` with `psdMean ω y = x`. -/
noncomputable def psdInvMean (ω : ℝ⟦X⟧) : ℝ → ℝ :=
  Function.invFunOn (psdMean ω) (psdPosRadiusSet ω)

/-- Unfolding definition of `psdInvMean`. -/
theorem psdInvMean_def (ω : ℝ⟦X⟧) :
    psdInvMean ω = Function.invFunOn (psdMean ω) (psdPosRadiusSet ω) :=
  (rfl)

/-- For every `y ∈ psdPosRadiusSet ω`, `psdMean ω y ∈ psdMeanRange ω`. -/
theorem psdMean_mem_psdMeanRange {ω : ℝ⟦X⟧} {y : ℝ} (hy : y ∈ psdPosRadiusSet ω) :
    psdMean ω y ∈ psdMeanRange ω :=
  ⟨y, hy, rfl⟩

/-- For every `x ∈ psdMeanRange ω`, `psdInvMean ω x ∈ psdPosRadiusSet ω`. -/
theorem psdInvMean_mem_psdPosRadiusSet {ω : ℝ⟦X⟧} {x : ℝ} (hx : x ∈ psdMeanRange ω) :
    psdInvMean ω x ∈ psdPosRadiusSet ω := by
  rw [psdInvMean_def]
  exact Function.invFunOn_mem hx

/-- Right-inverse identity on `psdMeanRange ω`: `psdMean ω (psdInvMean ω x) = x`. -/
@[simp, grind =]
theorem psdMean_psdInvMean {ω : ℝ⟦X⟧} {x : ℝ} (hx : x ∈ psdMeanRange ω) :
    psdMean ω (psdInvMean ω x) = x := by
  rw [psdInvMean_def]
  exact Function.invFunOn_eq hx

/-- Left-inverse identity on `psdPosRadiusSet ω` under `IsNondegeneratePSDSeries ω`:
`psdInvMean ω (psdMean ω y) = y`. -/
@[grind =]
theorem psdInvMean_psdMean {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) {y : ℝ}
    (hy : y ∈ psdPosRadiusSet ω) :
    psdInvMean ω (psdMean ω y) = y := by
  have hm : psdMean ω y ∈ psdMeanRange ω := psdMean_mem_psdMeanRange hy
  exact (strictMonoOn_psdMean hω).injOn (psdInvMean_mem_psdPosRadiusSet hm) hy
    (psdMean_psdInvMean hm)

/-- Under `IsNondegeneratePSDSeries ω`, the mean range `psdMeanRange ω` is nonempty. -/
theorem psdMeanRange_nonempty {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) :
    (psdMeanRange ω).Nonempty :=
  (psdPosRadiusSet_nonempty hω.radius_pos).image (psdMean ω)

/-- Under `IsNondegeneratePSDSeries ω`, the mean range `psdMeanRange ω` is convex in `ℝ`. -/
theorem convex_psdMeanRange {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) :
    Convex ℝ (psdMeanRange ω) := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  have hcont : ContinuousOn (psdMean ω) (psdPosRadiusSet ω) := fun y hy ↦
    (hasDerivAt_psdMean hω.ne_zero hy).continuousAt.continuousWithinAt
  exact ((convex_psdPosRadiusSet ω).isPreconnected.image (psdMean ω) hcont).convex

private lemma exists_localHomeomorph_psdMean {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω)
    {x : ℝ} (hx : x ∈ psdMeanRange ω) :
    ∃ W : Set ℝ, IsOpen W ∧ x ∈ W ∧ W ⊆ psdMeanRange ω ∧
      ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g W ∧ Set.EqOn (psdInvMean ω) g W := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  have hne : ω ≠ 0 := hω.ne_zero
  set a : ℝ := psdInvMean ω x
  have ha : a ∈ psdPosRadiusSet ω := psdInvMean_mem_psdPosRadiusSet hx
  have hma : psdMean ω a = x := psdMean_psdInvMean hx
  have han : AnalyticAt ℝ (psdMean ω) a := analyticAt_psdMean hne ha
  have hd_pos : 0 < deriv (psdMean ω) a := by
    rw [deriv_psdMean hne ha]
    exact div_pos (psdVariance_pos_of_isNondegeneratePSDSeries hω ha)
      (pos_of_mem_psdPosRadiusSet ha)
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd_pos.ne')
  have hL : fderiv ℝ (psdMean ω) a = (L : ℝ →L[ℝ] ℝ) := by
    ext
    simp [L, ContinuousLinearEquiv.unitsEquivAut_apply]
  obtain ⟨Θ, hΘ_fun, ha_src, hsrc_sub, -, hΘ_symm_an⟩ :=
    han.exists_openPartialHomeomorph hL ((isOpen_psdPosRadiusSet ω).mem_nhds ha)
  have hx_tgt : x ∈ Θ.target := by
    have : Θ a ∈ Θ.target := Θ.map_source ha_src
    rwa [hΘ_fun, hma] at this
  have htgt_sub : Θ.target ⊆ psdMeanRange ω := by
    intro z hz
    refine ⟨Θ.symm z, hsrc_sub (Θ.map_target hz), ?_⟩
    rw [← hΘ_fun, Θ.right_inv hz]
  refine ⟨Θ.target, Θ.open_target, hx_tgt, htgt_sub, Θ.symm, hΘ_symm_an, fun z hz ↦ ?_⟩
  have hz_mem : z ∈ psdMeanRange ω := htgt_sub hz
  have hsymm_mem : Θ.symm z ∈ psdPosRadiusSet ω := hsrc_sub (Θ.map_target hz)
  refine (strictMonoOn_psdMean hω).injOn (psdInvMean_mem_psdPosRadiusSet hz_mem) hsymm_mem ?_
  rw [psdMean_psdInvMean hz_mem, ← hΘ_fun, Θ.right_inv hz]

/-- Under `IsNondegeneratePSDSeries ω`, the mean range `psdMeanRange ω` is open in `ℝ`. -/
theorem isOpen_psdMeanRange {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) :
    IsOpen (psdMeanRange ω) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨W, hW_open, hxW, hW_sub, -⟩ := exists_localHomeomorph_psdMean hω hx
  exact mem_nhds_iff.mpr ⟨W, hW_sub, hW_open, hxW⟩

/-- Under `IsNondegeneratePSDSeries ω`, the inverse mean `psdInvMean ω` is real-analytic at every
`x ∈ psdMeanRange ω`. -/
theorem analyticAt_psdInvMean {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) {x : ℝ}
    (hx : x ∈ psdMeanRange ω) :
    AnalyticAt ℝ (psdInvMean ω) x := by
  obtain ⟨W, hW_open, hxW, -, g, hg_an, heq⟩ := exists_localHomeomorph_psdMean hω hx
  refine (hg_an x hxW).congr ?_
  filter_upwards [hW_open.mem_nhds hxW] with z hz
  exact (heq hz).symm

/-- Under `IsNondegeneratePSDSeries ω`, `psdInvMean ω` is real-analytic on `psdMeanRange ω`. -/
theorem analyticOnNhd_psdInvMean {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) :
    AnalyticOnNhd ℝ (psdInvMean ω) (psdMeanRange ω) := fun _ hx ↦
  analyticAt_psdInvMean hω hx

/-- At every `x ∈ psdMeanRange ω`, `psdInvMean ω` has derivative
`(deriv (psdMean ω) (psdInvMean ω x))⁻¹`. -/
theorem hasDerivAt_psdInvMean {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) {x : ℝ}
    (hx : x ∈ psdMeanRange ω) :
    HasDerivAt (psdInvMean ω) (deriv (psdMean ω) (psdInvMean ω x))⁻¹ x := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  have hne : ω ≠ 0 := hω.ne_zero
  set y : ℝ := psdInvMean ω x
  have hy : y ∈ psdPosRadiusSet ω := psdInvMean_mem_psdPosRadiusSet hx
  have hdf : HasDerivAt (psdInvMean ω) (deriv (psdInvMean ω) x) x :=
    (analyticAt_psdInvMean hω hx).differentiableAt.hasDerivAt
  have hdm : HasDerivAt (psdMean ω) (deriv (psdMean ω) y) y :=
    (hasDerivAt_psdMean hne hy).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun z : ℝ ↦ psdMean ω (psdInvMean ω z))
      (deriv (psdMean ω) y * deriv (psdInvMean ω) x) x :=
    hdm.comp x hdf
  have hid_eq : (fun z : ℝ ↦ psdMean ω (psdInvMean ω z)) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_psdMeanRange hω).mem_nhds hx] with z hz
    exact psdMean_psdInvMean hz
  have hprod : deriv (psdMean ω) y * deriv (psdInvMean ω) x = 1 :=
    (hcomp.congr_of_eventuallyEq hid_eq.symm).unique (hasDerivAt_id x)
  have hderiv_eq : deriv (psdInvMean ω) x = (deriv (psdMean ω) y)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  exact hderiv_eq ▸ hdf

/-- Derivative of `psdInvMean ω` on `psdMeanRange ω`. -/
theorem deriv_psdInvMean {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) {x : ℝ}
    (hx : x ∈ psdMeanRange ω) :
    deriv (psdInvMean ω) x = (deriv (psdMean ω) (psdInvMean ω x))⁻¹ :=
  (hasDerivAt_psdInvMean hω hx).deriv

/-- Strict positivity of `deriv (psdInvMean ω) x` on `psdMeanRange ω`. -/
theorem deriv_psdInvMean_pos {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) {x : ℝ}
    (hx : x ∈ psdMeanRange ω) :
    0 < deriv (psdInvMean ω) x := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  have hy : psdInvMean ω x ∈ psdPosRadiusSet ω := psdInvMean_mem_psdPosRadiusSet hx
  rw [deriv_psdInvMean hω hx, deriv_psdMean hω.ne_zero hy, inv_pos]
  exact div_pos (psdVariance_pos_of_isNondegeneratePSDSeries hω hy)
    (pos_of_mem_psdPosRadiusSet hy)

/-! ### Covariance Characteristic and Realization Predicates -/

/-- The **covariance characteristic** (variance function) `V_ω(x) = v_ω(f_ω(x))` of a power series
distribution parameterized by its mean `x`. -/
noncomputable def psdCovariance (ω : ℝ⟦X⟧) (x : ℝ) : ℝ :=
  psdVariance ω (psdInvMean ω x)

/-- Unfolding definition of `psdCovariance`. -/
theorem psdCovariance_def (ω : ℝ⟦X⟧) (x : ℝ) :
    psdCovariance ω x = psdVariance ω (psdInvMean ω x) :=
  (rfl)

/-- Evaluating `psdCovariance ω` at `psdMean ω y` recovers `psdVariance ω y` for
`y ∈ psdPosRadiusSet ω`. -/
@[grind =]
theorem psdCovariance_psdMean {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) {y : ℝ}
    (hy : y ∈ psdPosRadiusSet ω) :
    psdCovariance ω (psdMean ω y) = psdVariance ω y := by
  rw [psdCovariance_def, psdInvMean_psdMean hω hy]

/-- On `psdMeanRange ω`, `psdCovariance ω x` equals the variance of the count variable under
`powerSeriesMeasure ω (psdInvMean ω x)`. -/
theorem psdCovariance_eq_variance {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) {x : ℝ}
    (hx : x ∈ psdMeanRange ω) :
    psdCovariance ω x =
      variance (fun k : ℕ ↦ (k : ℝ)) (powerSeriesMeasure ω (psdInvMean ω x)) := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  rw [psdCovariance_def,
    variance_natCast_powerSeriesMeasure hω.ne_zero (psdInvMean_mem_psdPosRadiusSet hx)]

/-- **Fundamental differential identity `V(x) = f(x) / f'(x)`**: on `psdMeanRange ω`,
`psdCovariance ω x = psdInvMean ω x / deriv (psdInvMean ω) x`. -/
theorem psdCovariance_eq_div_deriv_psdInvMean {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω)
    {x : ℝ} (hx : x ∈ psdMeanRange ω) :
    psdCovariance ω x = psdInvMean ω x / deriv (psdInvMean ω) x := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  set y : ℝ := psdInvMean ω x with hy_def
  have hy : y ∈ psdPosRadiusSet ω := psdInvMean_mem_psdPosRadiusSet hx
  have hv_pos : 0 < psdVariance ω y := psdVariance_pos_of_isNondegeneratePSDSeries hω hy
  rw [psdCovariance_def, deriv_psdInvMean hω hx, ← hy_def, deriv_psdMean hω.ne_zero hy, inv_div]
  have hy0 : y ≠ 0 := (pos_of_mem_psdPosRadiusSet hy).ne'
  have hv0 : psdVariance ω y ≠ 0 := hv_pos.ne'
  field_simp

/-- Differential equation `V(x) f'(x) = f(x)` on `psdMeanRange ω`. -/
theorem psdCovariance_mul_deriv_psdInvMean {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω)
    {x : ℝ} (hx : x ∈ psdMeanRange ω) :
    psdCovariance ω x * deriv (psdInvMean ω) x = psdInvMean ω x := by
  rw [psdCovariance_eq_div_deriv_psdInvMean hω hx,
    div_mul_cancel₀ _ (deriv_psdInvMean_pos hω hx).ne']

/-- Strict positivity of `psdCovariance ω x` on `psdMeanRange ω`. -/
theorem psdCovariance_pos {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) {x : ℝ}
    (hx : x ∈ psdMeanRange ω) :
    0 < psdCovariance ω x := by
  rw [psdCovariance_def]
  exact psdVariance_pos_of_isNondegeneratePSDSeries hω (psdInvMean_mem_psdPosRadiusSet hx)

/-- Real analyticity of `psdCovariance ω` on `psdMeanRange ω`. -/
theorem analyticOnNhd_psdCovariance {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) :
    AnalyticOnNhd ℝ (psdCovariance ω) (psdMeanRange ω) := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  intro x hx
  exact (analyticAt_psdVariance hω.ne_zero (psdInvMean_mem_psdPosRadiusSet hx)).comp
    (analyticAt_psdInvMean hω hx)

/-- Predicate asserting that `V : ℝ → ℝ` is the covariance characteristic of the nondegenerate
power series distribution generated by `ω` across its full mean range `psdMeanRange ω`. -/
def IsPSDCovariance (V : ℝ → ℝ) (ω : ℝ⟦X⟧) : Prop :=
  IsNondegeneratePSDSeries ω ∧ Set.EqOn V (psdCovariance ω) (psdMeanRange ω)

/-- Unfolding definition of `IsPSDCovariance`. -/
theorem isPSDCovariance_def (V : ℝ → ℝ) (ω : ℝ⟦X⟧) :
    IsPSDCovariance V ω ↔
      IsNondegeneratePSDSeries ω ∧ Set.EqOn V (psdCovariance ω) (psdMeanRange ω) :=
  Iff.rfl

/-- Pointwise characterization of `IsPSDCovariance V ω`. -/
@[grind =]
theorem isPSDCovariance_iff {V : ℝ → ℝ} {ω : ℝ⟦X⟧} :
    IsPSDCovariance V ω ↔
      IsNondegeneratePSDSeries ω ∧ ∀ x ∈ psdMeanRange ω, V x = psdCovariance ω x :=
  Iff.rfl

/-- Localized predicate asserting that `V : ℝ → ℝ` agrees on a nonempty domain `S ⊆ psdMeanRange ω`
with the covariance characteristic of a nondegenerate PSD series `ω`. -/
def IsPSDCovarianceOn (V : ℝ → ℝ) (S : Set ℝ) (ω : ℝ⟦X⟧) : Prop :=
  IsNondegeneratePSDSeries ω ∧ S.Nonempty ∧ S ⊆ psdMeanRange ω ∧ Set.EqOn V (psdCovariance ω) S

/-- Unfolding definition of `IsPSDCovarianceOn`. -/
theorem isPSDCovarianceOn_def (V : ℝ → ℝ) (S : Set ℝ) (ω : ℝ⟦X⟧) :
    IsPSDCovarianceOn V S ω ↔
      IsNondegeneratePSDSeries ω ∧ S.Nonempty ∧ S ⊆ psdMeanRange ω ∧
        Set.EqOn V (psdCovariance ω) S :=
  Iff.rfl

/-- Pointwise characterization of `IsPSDCovarianceOn V S ω`. -/
@[grind =]
theorem isPSDCovarianceOn_iff {V : ℝ → ℝ} {S : Set ℝ} {ω : ℝ⟦X⟧} :
    IsPSDCovarianceOn V S ω ↔
      IsNondegeneratePSDSeries ω ∧ S.Nonempty ∧ S ⊆ psdMeanRange ω ∧
        ∀ x ∈ S, V x = psdCovariance ω x :=
  Iff.rfl

/-- Global `IsPSDCovariance V ω` implies `IsPSDCovarianceOn V (psdMeanRange ω) ω`. -/
theorem IsPSDCovariance.isPSDCovarianceOn {V : ℝ → ℝ} {ω : ℝ⟦X⟧}
    (h : IsPSDCovariance V ω) :
    IsPSDCovarianceOn V (psdMeanRange ω) ω :=
  ⟨h.1, psdMeanRange_nonempty h.1, Subset.rfl, h.2⟩

/-- Global `IsPSDCovariance V ω` restricts to `IsPSDCovarianceOn V S ω` on any nonempty subset
`S ⊆ psdMeanRange ω`. -/
theorem IsPSDCovariance.isPSDCovarianceOn_of_subset {V : ℝ → ℝ} {S : Set ℝ} {ω : ℝ⟦X⟧}
    (h : IsPSDCovariance V ω) (hS : S.Nonempty) (hsub : S ⊆ psdMeanRange ω) :
    IsPSDCovarianceOn V S ω :=
  ⟨h.1, hS, hsub, h.2.mono hsub⟩

/-! ### Mean-Parameterized Generating Function and First-Order PDE -/

/-- The **mean-parameterized probability generating function**
`P_ω(z, x) = pgf id (powerSeriesMeasure ω (psdInvMean ω x)) z`. -/
noncomputable def psdMeanPGF (ω : ℝ⟦X⟧) (z x : ℝ) : ℝ :=
  TauCeti.Probability.pgf id (powerSeriesMeasure ω (psdInvMean ω x)) z

/-- Unfolding definition of `psdMeanPGF`. -/
theorem psdMeanPGF_def (ω : ℝ⟦X⟧) (z x : ℝ) :
    psdMeanPGF ω z x = TauCeti.Probability.pgf id (powerSeriesMeasure ω (psdInvMean ω x)) z :=
  (rfl)

/-- Normalization `psdMeanPGF ω 1 x = 1` for every `x ∈ psdMeanRange ω`. -/
@[grind =]
theorem psdMeanPGF_one {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) {x : ℝ}
    (hx : x ∈ psdMeanRange ω) :
    psdMeanPGF ω 1 x = 1 := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  have hprob : IsProbabilityMeasure (powerSeriesMeasure ω (psdInvMean ω x)) :=
    isProbabilityMeasure_powerSeriesMeasure hω.ne_zero (psdInvMean_mem_psdPosRadiusSet hx)
  rw [psdMeanPGF_def, TauCeti.Probability.pgf_one]
  simp

/-- Quotient formula `psdMeanPGF ω z x = ω.evalAt (psdInvMean ω x * z) / ω.evalAt (psdInvMean ω x)`
whenever `x ∈ psdMeanRange ω` and `ENNReal.ofReal (|z| * psdInvMean ω x) < ω.radius`. -/
theorem psdMeanPGF_eq_div {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω) {z x : ℝ}
    (hx : x ∈ psdMeanRange ω) (hz : ENNReal.ofReal (|z| * psdInvMean ω x) < ω.radius) :
    psdMeanPGF ω z x =
      ω.evalAt (psdInvMean ω x * z) / ω.evalAt (psdInvMean ω x) := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  rw [psdMeanPGF_def]
  exact pgf_powerSeriesMeasure hω.ne_zero (psdInvMean_mem_psdPosRadiusSet hx) hz

private lemma hasDerivAt_psdMeanPGF_right_aux {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω)
    {z x : ℝ} (hx : x ∈ psdMeanRange ω)
    (hz : ENNReal.ofReal (|z| * psdInvMean ω x) < ω.radius) :
    HasDerivAt (fun x' : ℝ ↦ psdMeanPGF ω z x')
      ((deriv ω.evalAt (psdInvMean ω x * z) * (deriv (psdInvMean ω) x * z) *
          ω.evalAt (psdInvMean ω x) -
        ω.evalAt (psdInvMean ω x * z) *
          (deriv ω.evalAt (psdInvMean ω x) * deriv (psdInvMean ω) x)) /
        (ω.evalAt (psdInvMean ω x)) ^ 2) x := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  set y : ℝ := psdInvMean ω x
  have hy : y ∈ psdPosRadiusSet ω := psdInvMean_mem_psdPosRadiusSet hx
  have hf_cont : ContinuousAt (psdInvMean ω) x := (analyticAt_psdInvMean hω hx).continuousAt
  have hrad_cont : ContinuousAt (fun x' : ℝ ↦ ENNReal.ofReal (|z| * psdInvMean ω x')) x :=
    ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hf_cont)
  have hnhds_rad : {x' : ℝ | ENNReal.ofReal (|z| * psdInvMean ω x') < ω.radius} ∈ 𝓝 x :=
    hrad_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hz)
  have hev : (fun x' : ℝ ↦ psdMeanPGF ω z x') =ᶠ[𝓝 x]
      fun x' : ℝ ↦ ω.evalAt (psdInvMean ω x' * z) / ω.evalAt (psdInvMean ω x') := by
    filter_upwards [(isOpen_psdMeanRange hω).mem_nhds hx, hnhds_rad] with x' hx' hz'
    exact psdMeanPGF_eq_div hω hx' hz'
  have hdf : HasDerivAt (psdInvMean ω) (deriv (psdInvMean ω) x) x :=
    (analyticAt_psdInvMean hω hx).differentiableAt.hasDerivAt
  have hyz_lt : ENNReal.ofReal |y * z| < ω.radius := by
    rwa [abs_mul, abs_of_pos (pos_of_mem_psdPosRadiusSet hy), mul_comm]
  have hd_num : HasDerivAt (fun x' : ℝ ↦ ω.evalAt (psdInvMean ω x' * z))
      (deriv ω.evalAt (y * z) * (deriv (psdInvMean ω) x * z)) x :=
    (analyticAt_evalAt hyz_lt).differentiableAt.hasDerivAt.comp x (hdf.mul_const z)
  have hy_lt : ENNReal.ofReal |y| < ω.radius := by
    rw [abs_of_pos (pos_of_mem_psdPosRadiusSet hy)]
    exact ofReal_lt_radius_of_mem_psdPosRadiusSet hy
  have hd_den : HasDerivAt (fun x' : ℝ ↦ ω.evalAt (psdInvMean ω x'))
      (deriv ω.evalAt y * deriv (psdInvMean ω) x) x :=
    (analyticAt_evalAt hy_lt).differentiableAt.hasDerivAt.comp x hdf
  have hpos : ω.evalAt y ≠ 0 := (evalAt_pos_of_mem_psdPosRadiusSet hω.ne_zero hy).ne'
  exact (hd_num.div hd_den hpos).congr_of_eventuallyEq hev

private lemma hasDerivAt_psdMeanPGF_left_aux {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω)
    {z x : ℝ} (hx : x ∈ psdMeanRange ω)
    (hz : ENNReal.ofReal (|z| * psdInvMean ω x) < ω.radius) :
    HasDerivAt (fun z' : ℝ ↦ psdMeanPGF ω z' x)
      (psdInvMean ω x * deriv ω.evalAt (psdInvMean ω x * z) / ω.evalAt (psdInvMean ω x)) z := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  set y : ℝ := psdInvMean ω x
  have hy : y ∈ psdPosRadiusSet ω := psdInvMean_mem_psdPosRadiusSet hx
  have hrad_cont : ContinuousAt (fun z' : ℝ ↦ ENNReal.ofReal (|z'| * y)) z :=
    ENNReal.continuous_ofReal.continuousAt.comp (continuous_abs.continuousAt.mul continuousAt_const)
  have hnhds_rad : {z' : ℝ | ENNReal.ofReal (|z'| * y) < ω.radius} ∈ 𝓝 z :=
    hrad_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hz)
  have hev : (fun z' : ℝ ↦ psdMeanPGF ω z' x) =ᶠ[𝓝 z]
      fun z' : ℝ ↦ ω.evalAt (y * z') / ω.evalAt y := by
    filter_upwards [hnhds_rad] with z' hz'
    exact psdMeanPGF_eq_div hω hx hz'
  have hyz_lt : ENNReal.ofReal |y * z| < ω.radius := by
    rwa [abs_mul, abs_of_pos (pos_of_mem_psdPosRadiusSet hy), mul_comm]
  have hmul : HasDerivAt (fun z' : ℝ ↦ y * z') y z := by
    simpa using (hasDerivAt_id z).const_mul y
  have hcomp : HasDerivAt (fun z' : ℝ ↦ ω.evalAt (y * z') / ω.evalAt y)
      (deriv ω.evalAt (y * z) * y / ω.evalAt y) z :=
    ((analyticAt_evalAt hyz_lt).differentiableAt.hasDerivAt.comp z hmul).div_const (ω.evalAt y)
  rw [mul_comm y (deriv ω.evalAt (y * z))]
  exact hcomp.congr_of_eventuallyEq hev

/-- Partial differentiability of `psdMeanPGF ω z x` in the mean parameter `x`. -/
theorem differentiableAt_psdMeanPGF_right {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω)
    {z x : ℝ} (hx : x ∈ psdMeanRange ω)
    (hz : ENNReal.ofReal (|z| * psdInvMean ω x) < ω.radius) :
    DifferentiableAt ℝ (fun x' ↦ psdMeanPGF ω z x') x :=
  (hasDerivAt_psdMeanPGF_right_aux hω hx hz).differentiableAt

/-- Partial differentiability of `psdMeanPGF ω z x` in the generating-function argument `z`. -/
theorem differentiableAt_psdMeanPGF_left {ω : ℝ⟦X⟧} (hω : IsNondegeneratePSDSeries ω)
    {z x : ℝ} (hx : x ∈ psdMeanRange ω)
    (hz : ENNReal.ofReal (|z| * psdInvMean ω x) < ω.radius) :
    DifferentiableAt ℝ (fun z' ↦ psdMeanPGF ω z' x) z :=
  (hasDerivAt_psdMeanPGF_left_aux hω hx hz).differentiableAt

/-- **First-order partial differential equation for the mean-parameterized PGF**:
`V_ω(x) * ∂_x P_ω(z, x) - z * ∂_z P_ω(z, x) + x * P_ω(z, x) = 0`. -/
theorem psdCovariance_mul_deriv_psdMeanPGF_sub_mul_deriv_add_mul_eq_zero {ω : ℝ⟦X⟧}
    (hω : IsNondegeneratePSDSeries ω) {z x : ℝ} (hx : x ∈ psdMeanRange ω)
    (hz : ENNReal.ofReal (|z| * psdInvMean ω x) < ω.radius) :
    psdCovariance ω x * deriv (fun x' ↦ psdMeanPGF ω z x') x -
        z * deriv (fun z' ↦ psdMeanPGF ω z' x) z + x * psdMeanPGF ω z x = 0 := by
  have _ : PowerSeries.HasNonnegCoeffs ω := hω.hasNonnegCoeffs
  set y : ℝ := psdInvMean ω x with hy_def
  have hy : y ∈ psdPosRadiusSet ω := psdInvMean_mem_psdPosRadiusSet hx
  have hpos : ω.evalAt y ≠ 0 := (evalAt_pos_of_mem_psdPosRadiusSet hω.ne_zero hy).ne'
  have hdx := (hasDerivAt_psdMeanPGF_right_aux hω hx hz).deriv
  have hdz := (hasDerivAt_psdMeanPGF_left_aux hω hx hz).deriv
  have hV : psdCovariance ω x * deriv (psdInvMean ω) x = y :=
    psdCovariance_mul_deriv_psdInvMean hω hx
  have hx_eq : x = y * deriv ω.evalAt y / ω.evalAt y := by
    have := (psdMean_psdInvMean hx).symm
    rwa [← hy_def, psdMean_def] at this
  rw [hdx, hdz, psdMeanPGF_eq_div hω hx hz, ← hy_def]
  have hV_mul :
      psdCovariance ω x *
          ((deriv ω.evalAt (y * z) * (deriv (psdInvMean ω) x * z) * ω.evalAt y -
              ω.evalAt (y * z) * (deriv ω.evalAt y * deriv (psdInvMean ω) x)) /
            (ω.evalAt y) ^ 2) =
        y * (z * deriv ω.evalAt (y * z) * ω.evalAt y -
          ω.evalAt (y * z) * deriv ω.evalAt y) / (ω.evalAt y) ^ 2 := by
    calc
      psdCovariance ω x *
          ((deriv ω.evalAt (y * z) * (deriv (psdInvMean ω) x * z) * ω.evalAt y -
              ω.evalAt (y * z) * (deriv ω.evalAt y * deriv (psdInvMean ω) x)) /
            (ω.evalAt y) ^ 2)
        = (psdCovariance ω x * deriv (psdInvMean ω) x) *
            (z * deriv ω.evalAt (y * z) * ω.evalAt y -
              ω.evalAt (y * z) * deriv ω.evalAt y) / (ω.evalAt y) ^ 2 := by ring
      _ = y * (z * deriv ω.evalAt (y * z) * ω.evalAt y -
            ω.evalAt (y * z) * deriv ω.evalAt y) / (ω.evalAt y) ^ 2 := by rw [hV]
  rw [hV_mul, hx_eq]
  field_simp
  ring

/-! ### Positive Scalar Multiplication Invariance (`PowerSeries.C c * ω`) -/

/-- Multiplying `ω : ℝ⟦X⟧` by a nonzero constant `PowerSeries.C c` preserves its radius of
convergence. -/
@[simp]
theorem radius_C_mul {c : ℝ} (hc : c ≠ 0) (ω : ℝ⟦X⟧) :
    (PowerSeries.C c * ω).radius = ω.radius := by
  have hle : ∀ {a : ℝ} (f : ℝ⟦X⟧), f.radius ≤ (PowerSeries.C a * f).radius := fun {a} f ↦ by
    have h := PowerSeries.min_radius_le_radius_mul (PowerSeries.C a) f
    have hradC : (PowerSeries.C a : ℝ⟦X⟧).radius = ⊤ := by
      rw [show (PowerSeries.C a : ℝ⟦X⟧) = ((Polynomial.C a : Polynomial ℝ) : ℝ⟦X⟧) by simp,
        PowerSeries.radius_coe]
    simpa [hradC] using h
  refine le_antisymm ?_ (hle ω)
  have hinv : PowerSeries.C c⁻¹ * (PowerSeries.C c * ω) = ω := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  simpa [hinv] using hle (a := c⁻¹) (PowerSeries.C c * ω)

/-- Multiplying `ω` by `PowerSeries.C c` (`c ≠ 0`) preserves `psdPosRadiusSet`. -/
@[simp]
theorem psdPosRadiusSet_C_mul {c : ℝ} (hc : c ≠ 0) (ω : ℝ⟦X⟧) :
    psdPosRadiusSet (PowerSeries.C c * ω) = psdPosRadiusSet ω := by
  ext y
  simp [radius_C_mul hc]

/-- Evaluating `PowerSeries.C c * ω` multiplies `ω.evalAt z` by `c`. -/
@[simp]
theorem evalAt_C_mul (c : ℝ) (ω : ℝ⟦X⟧) (z : ℝ) :
    (PowerSeries.C c * ω).evalAt z = c * ω.evalAt z := by
  rw [PowerSeries.evalAt_def, PowerSeries.evalAt_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp [mul_assoc]

/-- For `0 < c`, `PowerSeries.C c * ω` has nonnegative coefficients iff `ω` does. -/
theorem hasNonnegCoeffs_C_mul_iff {c : ℝ} (hc : 0 < c) {ω : ℝ⟦X⟧} :
    PowerSeries.HasNonnegCoeffs (PowerSeries.C c * ω) ↔ PowerSeries.HasNonnegCoeffs ω := by
  simp [PowerSeries.hasNonnegCoeffs_iff, mul_nonneg_iff_of_pos_left hc]

/-- For `0 < c`, `PowerSeries.C c * ω` is nondegenerate iff `ω` is nondegenerate. -/
theorem isNondegeneratePSDSeries_C_mul_iff {c : ℝ} (hc : 0 < c) {ω : ℝ⟦X⟧} :
    IsNondegeneratePSDSeries (PowerSeries.C c * ω) ↔ IsNondegeneratePSDSeries ω := by
  simp [isNondegeneratePSDSeries_iff, radius_C_mul hc.ne', mul_nonneg_iff_of_pos_left hc,
    mul_pos_iff_of_pos_left hc]

/-- **Scale invariance of `powerSeriesMeasure`**: for `0 < c`, scaling `ω` by `PowerSeries.C c`
leaves `powerSeriesMeasure` unchanged at every `y : ℝ`. -/
@[simp]
theorem powerSeriesMeasure_C_mul {c : ℝ} (hc : 0 < c) (ω : ℝ⟦X⟧) (y : ℝ) :
    powerSeriesMeasure (PowerSeries.C c * ω) y = powerSeriesMeasure ω y := by
  rw [powerSeriesMeasure_def, powerSeriesMeasure_def]
  have hcoeff : (∀ k : ℕ, 0 ≤ PowerSeries.coeff k (PowerSeries.C c * ω)) ↔
      ∀ k : ℕ, 0 ≤ PowerSeries.coeff k ω := by
    simp [mul_nonneg_iff_of_pos_left hc]
  have hsum : Summable (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.C c * ω) * y ^ k) ↔
      Summable (fun k : ℕ ↦ PowerSeries.coeff k ω * y ^ k) := by
    have heq : (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.C c * ω) * y ^ k) =
        fun k : ℕ ↦ c * (PowerSeries.coeff k ω * y ^ k) := by
      funext k
      simp [mul_assoc]
    rw [heq, summable_mul_left_iff hc.ne']
  have hpos : 0 < (PowerSeries.C c * ω).evalAt y ↔ 0 < ω.evalAt y := by
    rw [evalAt_C_mul, mul_pos_iff_of_pos_left hc]
  rw [hcoeff, hsum, hpos]
  split_ifs with hval
  · congr 1
    funext k
    rw [PowerSeries.coeff_C_mul, evalAt_C_mul, mul_assoc, mul_div_mul_left _ _ hc.ne']
  · rfl

/-- Scale invariance of `psdMean` under `PowerSeries.C c` (`0 < c`). -/
@[simp]
theorem psdMean_C_mul {c : ℝ} (hc : 0 < c) (ω : ℝ⟦X⟧) (y : ℝ) :
    psdMean (PowerSeries.C c * ω) y = psdMean ω y := by
  have heval : (PowerSeries.C c * ω).evalAt = fun z : ℝ ↦ c * ω.evalAt z :=
    funext (evalAt_C_mul c ω)
  rw [psdMean_def, psdMean_def, heval, deriv_const_mul_field c, mul_left_comm y c,
    mul_div_mul_left _ _ hc.ne']

/-- Scale invariance of `psdVariance` under `PowerSeries.C c` (`0 < c`). -/
@[simp]
theorem psdVariance_C_mul {c : ℝ} (hc : 0 < c) (ω : ℝ⟦X⟧) (y : ℝ) :
    psdVariance (PowerSeries.C c * ω) y = psdVariance ω y := by
  have heval : (PowerSeries.C c * ω).evalAt = fun z : ℝ ↦ c * ω.evalAt z :=
    funext (evalAt_C_mul c ω)
  have hd1 : deriv (fun z : ℝ ↦ c * ω.evalAt z) = fun z : ℝ ↦ c * deriv ω.evalAt z :=
    funext fun _ ↦ deriv_const_mul_field c
  have hd2 : iteratedDeriv 2 (fun z : ℝ ↦ c * ω.evalAt z) y = c * iteratedDeriv 2 ω.evalAt y := by
    have heq : iteratedDeriv 2 ω.evalAt = deriv (𝕜 := ℝ) (deriv (𝕜 := ℝ) ω.evalAt) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const_mul_field c, heq]
  rw [psdVariance_def, psdVariance_def, heval, hd2, hd1, mul_left_comm (y ^ 2) c,
    mul_left_comm y c, mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne']

/-- Scale invariance of `psdMeanRange` under `PowerSeries.C c` (`0 < c`). -/
@[simp]
theorem psdMeanRange_C_mul {c : ℝ} (hc : 0 < c) (ω : ℝ⟦X⟧) :
    psdMeanRange (PowerSeries.C c * ω) = psdMeanRange ω := by
  have hm : psdMean (PowerSeries.C c * ω) = psdMean ω := funext (psdMean_C_mul hc ω)
  rw [psdMeanRange_def, psdMeanRange_def, hm, psdPosRadiusSet_C_mul hc.ne']

/-- Scale invariance of `psdInvMean` under `PowerSeries.C c` (`0 < c`). -/
@[simp]
theorem psdInvMean_C_mul {c : ℝ} (hc : 0 < c) (ω : ℝ⟦X⟧) :
    psdInvMean (PowerSeries.C c * ω) = psdInvMean ω := by
  have hm : psdMean (PowerSeries.C c * ω) = psdMean ω := funext (psdMean_C_mul hc ω)
  rw [psdInvMean_def, psdInvMean_def, hm, psdPosRadiusSet_C_mul hc.ne']

/-- Scale invariance of `psdCovariance` under `PowerSeries.C c` (`0 < c`). -/
@[simp]
theorem psdCovariance_C_mul {c : ℝ} (hc : 0 < c) (ω : ℝ⟦X⟧) :
    psdCovariance (PowerSeries.C c * ω) = psdCovariance ω := by
  funext x
  rw [psdCovariance_def, psdCovariance_def, psdInvMean_C_mul hc, psdVariance_C_mul hc]

/-- Scale invariance of `psdMeanPGF` under `PowerSeries.C c` (`0 < c`). -/
@[simp]
theorem psdMeanPGF_C_mul {c : ℝ} (hc : 0 < c) (ω : ℝ⟦X⟧) :
    psdMeanPGF (PowerSeries.C c * ω) = psdMeanPGF ω := by
  funext z x
  rw [psdMeanPGF_def, psdMeanPGF_def, psdInvMean_C_mul hc, powerSeriesMeasure_C_mul hc]

/-- Scale invariance of `IsPSDCovariance` under `PowerSeries.C c` (`0 < c`). -/
theorem isPSDCovariance_C_mul_iff {V : ℝ → ℝ} {c : ℝ} (hc : 0 < c) {ω : ℝ⟦X⟧} :
    IsPSDCovariance V (PowerSeries.C c * ω) ↔ IsPSDCovariance V ω := by
  rw [isPSDCovariance_def, isPSDCovariance_def, isNondegeneratePSDSeries_C_mul_iff hc,
    psdCovariance_C_mul hc, psdMeanRange_C_mul hc]

/-- Scale invariance of `IsPSDCovarianceOn` under `PowerSeries.C c` (`0 < c`). -/
theorem isPSDCovarianceOn_C_mul_iff {V : ℝ → ℝ} {S : Set ℝ} {c : ℝ} (hc : 0 < c) {ω : ℝ⟦X⟧} :
    IsPSDCovarianceOn V S (PowerSeries.C c * ω) ↔ IsPSDCovarianceOn V S ω := by
  rw [isPSDCovarianceOn_def, isPSDCovarianceOn_def, isNondegeneratePSDSeries_C_mul_iff hc,
    psdCovariance_C_mul hc, psdMeanRange_C_mul hc]

/-! ### Explicit Benchmark Parameterizations and Covariance Characteristics -/

/-- The Bernoulli generating polynomial `1 + X : ℝ⟦X⟧` is nondegenerate. -/
theorem isNondegeneratePSDSeries_one_add_X :
    IsNondegeneratePSDSeries (1 + PowerSeries.X) :=
  isNondegeneratePSDSeries_of_constantCoeff_pos_of_coeff_one_pos
    (by simp) (by simp) (by simp [PowerSeries.coeff_one])

/-- Mean of the Bernoulli PSD `1 + X : ℝ⟦X⟧`: `psdMean (1 + X) y = y / (1 + y)`. -/
@[simp]
theorem psdMean_one_add_X (y : ℝ) :
    psdMean (1 + PowerSeries.X) y = y / (1 + y) := by
  have heval : (1 + PowerSeries.X : ℝ⟦X⟧).evalAt = fun z : ℝ ↦ 1 + z := funext evalAt_one_add_X
  have hd : deriv (fun z : ℝ ↦ 1 + z) y = 1 := by simp
  rw [psdMean_def, heval, hd, mul_one]

/-- Variance of the Bernoulli PSD `1 + X : ℝ⟦X⟧` for `1 + y ≠ 0`:
`psdVariance (1 + X) y = y / (1 + y) ^ 2`. -/
theorem psdVariance_one_add_X {y : ℝ} (hy : 1 + y ≠ 0) :
    psdVariance (1 + PowerSeries.X) y = y / (1 + y) ^ 2 := by
  have heval : (1 + PowerSeries.X : ℝ⟦X⟧).evalAt = fun z : ℝ ↦ 1 + z := funext evalAt_one_add_X
  have hd1 : deriv (fun z : ℝ ↦ 1 + z) = fun _ : ℝ ↦ 1 := funext fun _ ↦ by simp
  have hd2 : iteratedDeriv 2 (fun z : ℝ ↦ 1 + z) y = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
  rw [psdVariance_def, heval, hd2, hd1]
  field_simp
  ring

/-- Mean range of the Bernoulli PSD `1 + X : ℝ⟦X⟧`: `psdMeanRange (1 + X) = Set.Ioo 0 1`. -/
@[simp]
theorem psdMeanRange_one_add_X :
    psdMeanRange (1 + PowerSeries.X) = Set.Ioo 0 1 := by
  ext x
  simp only [mem_psdMeanRange_iff, psdPosRadiusSet_one_add_X, Set.mem_Ioi, psdMean_one_add_X,
    Set.mem_Ioo]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨div_pos hy (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨x / (1 - x), div_pos hx0 (sub_pos.mpr hx1), ?_⟩
    have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    field_simp
    ring

/-- Inverse mean of the Bernoulli PSD `1 + X : ℝ⟦X⟧` on `Set.Ioo 0 1`:
`psdInvMean (1 + X) x = x / (1 - x)`. -/
theorem psdInvMean_one_add_X {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    psdInvMean (1 + PowerSeries.X) x = x / (1 - x) := by
  have hy_pos : 0 < x / (1 - x) := div_pos hx.1 (sub_pos.mpr hx.2)
  have hy_mem : x / (1 - x) ∈ psdPosRadiusSet (1 + PowerSeries.X) := by simp [hy_pos]
  have hmean : psdMean (1 + PowerSeries.X) (x / (1 - x)) = x := by
    rw [psdMean_one_add_X]
    have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    field_simp
    ring
  simpa [hmean] using psdInvMean_psdMean isNondegeneratePSDSeries_one_add_X hy_mem

/-- Mean-parameterized PGF of the Bernoulli PSD `1 + X : ℝ⟦X⟧` on `Set.Ioo 0 1`:
`psdMeanPGF (1 + X) z x = 1 + x * (z - 1)`. -/
theorem psdMeanPGF_one_add_X (z : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    psdMeanPGF (1 + PowerSeries.X) z x = 1 + x * (z - 1) := by
  have hx_mem : x ∈ psdMeanRange (1 + PowerSeries.X) := by simpa using hx
  rw [psdMeanPGF_eq_div isNondegeneratePSDSeries_one_add_X hx_mem
      (by rw [radius_one_add_X]; exact ENNReal.ofReal_lt_top),
    psdInvMean_one_add_X hx, evalAt_one_add_X, evalAt_one_add_X]
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  field_simp
  ring

/-- Covariance characteristic of the Bernoulli PSD `1 + X : ℝ⟦X⟧` on `Set.Ioo 0 1`:
`psdCovariance (1 + X) x = x * (1 - x)`. -/
theorem psdCovariance_one_add_X {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    psdCovariance (1 + PowerSeries.X) x = x * (1 - x) := by
  have hy_pos : 0 < x / (1 - x) := div_pos hx.1 (sub_pos.mpr hx.2)
  rw [psdCovariance_def, psdInvMean_one_add_X hx, psdVariance_one_add_X (by linarith)]
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  field_simp
  ring

/-- The quadratic function `x ↦ x * (1 - x)` is the PSD covariance of `1 + X : ℝ⟦X⟧`. -/
theorem isPSDCovariance_bernoulli :
    IsPSDCovariance (fun x ↦ x * (1 - x)) (1 + PowerSeries.X) := by
  refine ⟨isNondegeneratePSDSeries_one_add_X, fun x hx ↦ ?_⟩
  rw [psdMeanRange_one_add_X] at hx
  exact (psdCovariance_one_add_X hx).symm

/-- The geometric generating series `PowerSeries.mk 1 : ℝ⟦X⟧` is nondegenerate. -/
theorem isNondegeneratePSDSeries_mk_one :
    IsNondegeneratePSDSeries (PowerSeries.mk 1) := by
  have _ : PowerSeries.HasNonnegCoeffs (PowerSeries.mk 1 : ℝ⟦X⟧) := hasNonnegCoeffs_mk_one
  exact isNondegeneratePSDSeries_of_constantCoeff_pos_of_coeff_one_pos
    (by simp) (by simp) (by simp)

private lemma hasDerivAt_evalAt_mk_one {z : ℝ} (hz : z ∈ Set.Ioo (-1) 1) :
    HasDerivAt (PowerSeries.mk 1 : ℝ⟦X⟧).evalAt ((1 - z) ^ 2)⁻¹ z := by
  have hev : (PowerSeries.mk 1 : ℝ⟦X⟧).evalAt =ᶠ[𝓝 z] fun w : ℝ ↦ (1 - w)⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    exact evalAt_mk_one (abs_lt.mpr hw)
  have h1z : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
  have hsub : HasDerivAt (fun w : ℝ ↦ 1 - w) (0 - 1) z :=
    (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)
  have hinv : HasDerivAt (fun w : ℝ ↦ (1 - w)⁻¹) (((1 - z) ^ 2)⁻¹) z :=
    (hsub.fun_inv h1z).congr_deriv (by ring)
  exact hinv.congr_of_eventuallyEq hev

/-- Mean of the geometric PSD `PowerSeries.mk 1 : ℝ⟦X⟧` on `Set.Ioo 0 1`:
`psdMean (PowerSeries.mk 1) y = y / (1 - y)`. -/
theorem psdMean_mk_one {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    psdMean (PowerSeries.mk 1) y = y / (1 - y) := by
  have hy' : y ∈ Set.Ioo (-1) 1 := ⟨by linarith [hy.1], hy.2⟩
  have habs : |y| < 1 := abs_lt.mpr hy'
  rw [psdMean_def, (hasDerivAt_evalAt_mk_one hy').deriv, evalAt_mk_one habs]
  have h1y : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  field_simp

/-- Variance of the geometric PSD `PowerSeries.mk 1 : ℝ⟦X⟧` on `Set.Ioo 0 1`:
`psdVariance (PowerSeries.mk 1) y = y / (1 - y) ^ 2`. -/
theorem psdVariance_mk_one {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    psdVariance (PowerSeries.mk 1) y = y / (1 - y) ^ 2 := by
  have _ : PowerSeries.HasNonnegCoeffs (PowerSeries.mk 1 : ℝ⟦X⟧) := hasNonnegCoeffs_mk_one
  have hmem : y ∈ psdPosRadiusSet (PowerSeries.mk 1) := by simpa using hy
  have hmean_ev : psdMean (PowerSeries.mk 1) =ᶠ[𝓝 y] fun z : ℝ ↦ z / (1 - z) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact psdMean_mk_one hz
  have h1y : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (0 - 1) y :=
    (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
  have hquot : HasDerivAt (fun z : ℝ ↦ z / (1 - z)) (1 / (1 - y) ^ 2) y :=
    ((hasDerivAt_id y).fun_div hsub h1y).congr_deriv (by dsimp only [id]; ring)
  rw [← mul_deriv_psdMean isNondegeneratePSDSeries_mk_one.ne_zero hmem,
    hmean_ev.deriv_eq, hquot.deriv]
  ring

/-- Mean range of the geometric PSD `PowerSeries.mk 1 : ℝ⟦X⟧`:
`psdMeanRange (PowerSeries.mk 1) = Set.Ioi 0`. -/
@[simp]
theorem psdMeanRange_mk_one :
    psdMeanRange (PowerSeries.mk 1) = Set.Ioi 0 := by
  ext x
  simp only [mem_psdMeanRange_iff, psdPosRadiusSet_mk_one, Set.mem_Ioi]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [psdMean_mk_one hy]
    exact div_pos hy.1 (sub_pos.mpr hy.2)
  · intro hx
    have hy : x / (1 + x) ∈ Set.Ioo 0 1 :=
      ⟨div_pos hx (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    refine ⟨x / (1 + x), hy, ?_⟩
    rw [psdMean_mk_one hy]
    have h1x : 1 + x ≠ 0 := by linarith
    field_simp
    ring

/-- Inverse mean of the geometric PSD `PowerSeries.mk 1 : ℝ⟦X⟧` on `Set.Ioi 0`:
`psdInvMean (PowerSeries.mk 1) x = x / (1 + x)`. -/
theorem psdInvMean_mk_one {x : ℝ} (hx : 0 < x) :
    psdInvMean (PowerSeries.mk 1) x = x / (1 + x) := by
  have hy : x / (1 + x) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hx (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hy_mem : x / (1 + x) ∈ psdPosRadiusSet (PowerSeries.mk 1) := by simpa using hy
  have hmean : psdMean (PowerSeries.mk 1) (x / (1 + x)) = x := by
    rw [psdMean_mk_one hy]
    have h1x : 1 + x ≠ 0 := by linarith
    field_simp
    ring
  simpa [hmean] using psdInvMean_psdMean isNondegeneratePSDSeries_mk_one hy_mem

/-- Mean-parameterized PGF of the geometric PSD `PowerSeries.mk 1 : ℝ⟦X⟧` for `0 < x` and
`|z| * (x / (1 + x)) < 1`: `psdMeanPGF (PowerSeries.mk 1) z x = 1 / (1 + x * (1 - z))`. -/
theorem psdMeanPGF_mk_one {z x : ℝ} (hx : 0 < x) (hz : |z| * (x / (1 + x)) < 1) :
    psdMeanPGF (PowerSeries.mk 1) z x = 1 / (1 + x * (1 - z)) := by
  have hx_mem : x ∈ psdMeanRange (PowerSeries.mk 1) := by simpa using hx
  have hz_rad : ENNReal.ofReal (|z| * psdInvMean (PowerSeries.mk 1) x) <
      (PowerSeries.mk 1 : ℝ⟦X⟧).radius := by
    rw [psdInvMean_mk_one hx, radius_mk_one, ENNReal.ofReal_lt_one]
    exact hz
  rw [psdMeanPGF_eq_div isNondegeneratePSDSeries_mk_one hx_mem hz_rad, psdInvMean_mk_one hx]
  have hy_abs : |x / (1 + x)| < 1 := by
    rw [abs_of_pos (div_pos hx (by linarith))]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hyz_abs : |x / (1 + x) * z| < 1 := by
    rwa [abs_mul, abs_of_pos (div_pos hx (by linarith)), mul_comm]
  rw [evalAt_mk_one hyz_abs, evalAt_mk_one hy_abs]
  have h1x : 1 + x ≠ 0 := by linarith
  have hden : 1 - x / (1 + x) * z ≠ 0 := by
    have hlt : x / (1 + x) * z < 1 := (le_abs_self _).trans_lt hyz_abs
    linarith
  have hden2 : 1 + x * (1 - z) ≠ 0 := by
    have : 1 + x * (1 - z) = (1 + x) * (1 - x / (1 + x) * z) := by field_simp; ring
    exact this ▸ mul_ne_zero h1x hden
  have hnum : 1 - x / (1 + x) * z = (1 + x * (1 - z)) / (1 + x) := by field_simp; ring
  have hden0 : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp; ring
  rw [hnum, hden0]
  field_simp

/-- Covariance characteristic of the geometric PSD `PowerSeries.mk 1 : ℝ⟦X⟧` for `0 < x`:
`psdCovariance (PowerSeries.mk 1) x = x * (1 + x)`. -/
theorem psdCovariance_mk_one {x : ℝ} (hx : 0 < x) :
    psdCovariance (PowerSeries.mk 1) x = x * (1 + x) := by
  have hy : x / (1 + x) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hx (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  rw [psdCovariance_def, psdInvMean_mk_one hx, psdVariance_mk_one hy]
  have h1x : 1 + x ≠ 0 := by linarith
  field_simp
  ring

/-- The quadratic function `x ↦ x * (1 + x)` is the PSD covariance of `PowerSeries.mk 1 : ℝ⟦X⟧`. -/
theorem isPSDCovariance_geometric :
    IsPSDCovariance (fun x ↦ x * (1 + x)) (PowerSeries.mk 1) := by
  refine ⟨isNondegeneratePSDSeries_mk_one, fun x hx ↦ ?_⟩
  rw [psdMeanRange_mk_one] at hx
  exact (psdCovariance_mk_one hx).symm

/-- The Poisson generating series `PowerSeries.exp ℝ` is nondegenerate. -/
theorem isNondegeneratePSDSeries_exp_real :
    IsNondegeneratePSDSeries (PowerSeries.exp ℝ) :=
  isNondegeneratePSDSeries_of_constantCoeff_pos_of_coeff_one_pos
    (by simp) (by simp) (by simp [PowerSeries.coeff_exp])

/-- Mean of the Poisson PSD `PowerSeries.exp ℝ`: `psdMean (PowerSeries.exp ℝ) y = y`. -/
@[simp]
theorem psdMean_exp_real (y : ℝ) :
    psdMean (PowerSeries.exp ℝ) y = y := by
  have heval : (PowerSeries.exp ℝ).evalAt = Real.exp := funext evalAt_exp_real
  rw [psdMean_def, heval, Real.deriv_exp, mul_div_cancel_right₀ _ (Real.exp_ne_zero y)]

/-- Variance of the Poisson PSD `PowerSeries.exp ℝ`: `psdVariance (PowerSeries.exp ℝ) y = y`. -/
@[simp]
theorem psdVariance_exp_real (y : ℝ) :
    psdVariance (PowerSeries.exp ℝ) y = y := by
  have heval : (PowerSeries.exp ℝ).evalAt = Real.exp := funext evalAt_exp_real
  have hd2 : iteratedDeriv 2 Real.exp y = Real.exp y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  rw [psdVariance_def, heval, hd2, Real.deriv_exp]
  have hexp : Real.exp y ≠ 0 := Real.exp_ne_zero y
  field_simp
  ring

/-- Mean range of the Poisson PSD `PowerSeries.exp ℝ`:
`psdMeanRange (PowerSeries.exp ℝ) = Set.Ioi 0`. -/
@[simp]
theorem psdMeanRange_exp_real :
    psdMeanRange (PowerSeries.exp ℝ) = Set.Ioi 0 := by
  ext x
  simp [mem_psdMeanRange_iff]

/-- Inverse mean of the Poisson PSD `PowerSeries.exp ℝ` for `0 < x`:
`psdInvMean (PowerSeries.exp ℝ) x = x`. -/
theorem psdInvMean_exp_real {x : ℝ} (hx : 0 < x) :
    psdInvMean (PowerSeries.exp ℝ) x = x := by
  have hx_mem : x ∈ psdPosRadiusSet (PowerSeries.exp ℝ) := by simp [hx]
  simpa using psdInvMean_psdMean isNondegeneratePSDSeries_exp_real hx_mem

/-- Mean-parameterized PGF of the Poisson PSD `PowerSeries.exp ℝ` for `0 < x`:
`psdMeanPGF (PowerSeries.exp ℝ) z x = Real.exp (x * (z - 1))`. -/
theorem psdMeanPGF_exp_real (z : ℝ) {x : ℝ} (hx : 0 < x) :
    psdMeanPGF (PowerSeries.exp ℝ) z x = Real.exp (x * (z - 1)) := by
  have hx_mem : x ∈ psdMeanRange (PowerSeries.exp ℝ) := by simpa using hx
  rw [psdMeanPGF_eq_div isNondegeneratePSDSeries_exp_real hx_mem
      (by rw [radius_exp_real]; exact ENNReal.ofReal_lt_top),
    psdInvMean_exp_real hx, evalAt_exp_real, evalAt_exp_real, ← Real.exp_sub]
  congr 1
  ring

/-- Covariance characteristic of the Poisson PSD `PowerSeries.exp ℝ` for `0 < x`:
`psdCovariance (PowerSeries.exp ℝ) x = x`. -/
theorem psdCovariance_exp_real {x : ℝ} (hx : 0 < x) :
    psdCovariance (PowerSeries.exp ℝ) x = x := by
  rw [psdCovariance_def, psdInvMean_exp_real hx, psdVariance_exp_real]

/-- The linear identity function `x ↦ x` is the PSD covariance of `PowerSeries.exp ℝ`. -/
theorem isPSDCovariance_poisson :
    IsPSDCovariance (fun x ↦ x) (PowerSeries.exp ℝ) := by
  refine ⟨isNondegeneratePSDSeries_exp_real, fun x hx ↦ ?_⟩
  rw [psdMeanRange_exp_real] at hx
  exact (psdCovariance_exp_real hx).symm

end PaperLib.ProbabilityTheory
