module

public import PaperLib.Analysis.PDE.Green.ClosedExact
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import PaperLib.Analysis.PDE.Green.FluxDivergence
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Calculus.ContDiff.Approximation
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import TauCeti.Analysis.Green.AbsolutelyContinuous

/-!
# Planar Poincaré Lemma on Simply Connected Domains and Euclidean Gradient Potentials

This module extends `PaperLib.Analysis.PDE.Green.ClosedExact` from star-convex domains to
arbitrary simply connected open domains in `ℂ` and `EuclideanSpace ℝ (Fin 2)`, together with
higher-order regularity upgrades for scalar potentials (covering `C^k`, `C^∞`, and real-analytic
`C^ω`).

## Main declarations

- `PaperLib.PlanarGreen.integral_circulationFun_eq_of_forall_closed_integral_eq_zero`: path
  independence for `circulationFun P Q` along piecewise-`C¹` curves when all closed piecewise-`C¹`
  integrals vanish.
- `PaperLib.PlanarGreen.hasPlanarPotentialOn_of_forall_closed_integral_eq_zero`: converse of the
  fundamental theorem of line integrals on arbitrary open sets `U ⊆ ℂ` via component basepoints
  and smooth curve approximation (`JoinedIn.exists_contDiff_mapsTo`).
- `PaperLib.PlanarGreen.isExactOneFormOn_of_isSimplyConnected`: planar Poincaré lemma showing
  every differentiably closed `C¹` 1-form on a simply connected open set `U ⊆ ℂ` is exact.
- `PaperLib.PlanarGreen.contDiffOn_of_hasPlanarPotentialOn`: regularity upgrade showing any
  potential of a `Cⁿ` planar 1-form on an open set is `C^{n+1}` for every `n : WithTop ℕ∞`
  (including `∞` and `ω`).
- `PaperLib.PlanarGreen.exists_contDiffOn_hasPlanarPotentialOn_of_isSimplyConnected`: `C^{n+1}`
  potential existence on simply connected open domains in `ℂ`.
- `PaperLib.PlanarGreen.euclideanTwoComplexLIE`, `PaperLib.PlanarGreen.planarVectorCurl`,
  `PaperLib.PlanarGreen.IsClosedPlanarFieldOn`,
  `PaperLib.PlanarGreen.exists_contDiffOn_gradient_eq_of_isSimplyConnected`: transport to
  `EuclideanSpace ℝ (Fin 2)` yielding `C^{n+1}` scalar potentials `φ` with
  `HasGradientAt φ (A x) x` (and hence `gradient φ x = A x`) on simply connected open domains.
- Positive and negative non-vacuity witnesses on a non-star-convex simply connected horseshoe
  domain in `ℂ`, `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 2)`, and the punctured plane `{0}ᶜ`.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric TauCeti TauCeti.Green PaperLib.Green
open scoped ContDiff Interval Topology InnerProductSpace Gradient

namespace PaperLib.PlanarGreen

/-! ### Part 1: Path-independent planar potential on open sets -/

section PathIndependentPotential

private lemma intervalIntegral_circulationFun_comp_const_sub
    (P Q : ℂ → ℝ) (γ : ℝ → ℂ) (a b c : ℝ) :
    (∫ t in a..b, circulationFun P Q (fun t ↦ γ (c - t)) t) =
      ∫ t in c - a..c - b, circulationFun P Q γ t := by
  simp only [circulationFun_eq_oneForm, deriv_comp_const_sub, map_neg,
    intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun t ↦ oneForm P Q (γ t) (deriv γ t)) c,
    intervalIntegral.integral_symm (c - b) (c - a)]

private lemma intervalIntegral_circulationFun_congr_uIoo
    {P Q : ℂ → ℝ} {γ δ : ℝ → ℂ} {a b : ℝ} (h : EqOn γ δ (uIoo a b)) :
    (∫ t in a..b, circulationFun P Q γ t) = ∫ t in a..b, circulationFun P Q δ t := by
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  rw [circulationFun_eq_oneForm, circulationFun_eq_oneForm, h ht, (h.deriv isOpen_Ioo) ht]

private lemma intervalIntegral_circulationFun_eq_add_of_eqOn
    {P Q : ℂ → ℝ} {U : Set ℂ} (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    {γ δ η : ℝ → ℂ} {a b c : ℝ}
    (hγ : IsPiecewiseC1On γ a b) (hδ : IsPiecewiseC1On δ b c)
    (hγU : MapsTo γ (uIcc a b) U) (hδU : MapsTo δ (uIcc b c) U)
    (hηγ : EqOn η γ (uIoo a b)) (hηδ : EqOn η δ (uIoo b c)) :
    (∫ t in a..c, circulationFun P Q η t) =
      (∫ t in a..b, circulationFun P Q γ t) + ∫ t in b..c, circulationFun P Q δ t := by
  have hγi : IntervalIntegrable (circulationFun P Q γ) volume a b :=
    hγ.absolutelyContinuousOnInterval.intervalIntegrable_circulationFun
      (hP.mono (image_subset_iff.mpr hγU)) (hQ.mono (image_subset_iff.mpr hγU))
  have hδi : IntervalIntegrable (circulationFun P Q δ) volume b c :=
    hδ.absolutelyContinuousOnInterval.intervalIntegrable_circulationFun
      (hP.mono (image_subset_iff.mpr hδU)) (hQ.mono (image_subset_iff.mpr hδU))
  have hηγi : IntervalIntegrable (circulationFun P Q η) volume a b := by
    refine hγi.congr_uIoo fun t ht ↦ ?_
    rw [circulationFun_eq_oneForm, circulationFun_eq_oneForm, hηγ ht, (hηγ.deriv isOpen_Ioo) ht]
  have hηδi : IntervalIntegrable (circulationFun P Q η) volume b c := by
    refine hδi.congr_uIoo fun t ht ↦ ?_
    rw [circulationFun_eq_oneForm, circulationFun_eq_oneForm, hηδ ht, (hηδ.deriv isOpen_Ioo) ht]
  rw [← intervalIntegral.integral_add_adjacent_intervals hηγi hηδi,
    intervalIntegral_circulationFun_congr_uIoo hηγ,
    intervalIntegral_circulationFun_congr_uIoo hηδ]

/-- **Path independence of planar circulation.** If `P` and `Q` are continuous on `U` and the
circulation integral of `P dx + Q dy` vanishes along every closed piecewise-`C¹` curve in `U`
on intervals `[a, b]` with `a ≤ b`, then the circulation integral between any two points of `U`
depends only on the endpoints. -/
theorem integral_circulationFun_eq_of_forall_closed_integral_eq_zero
    {U : Set ℂ} {P Q : ℂ → ℝ} (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    (hzero : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b →
      IsPiecewiseC1On γ a b → MapsTo γ (uIcc a b) U → γ a = γ b →
      (∫ t in a..b, circulationFun P Q γ t) = 0)
    {γ δ : ℝ → ℂ} {a b c d : ℝ} (hγ : IsPiecewiseC1On γ a b) (hδ : IsPiecewiseC1On δ c d)
    (hab : a ≤ b) (hcd : c ≤ d) (hγU : MapsTo γ (uIcc a b) U) (hδU : MapsTo δ (uIcc c d) U)
    (hstart : γ a = δ c) (hend : γ b = δ d) :
    (∫ t in a..b, circulationFun P Q γ t) = ∫ t in c..d, circulationFun P Q δ t := by
  have hbe : b ≤ b + d - c := by linarith
  have hρ : IsPiecewiseC1On (fun t ↦ δ (b + d - t)) b (b + d - c) := by
    simpa using (hδ.comp_const_sub (b + d)).symm
  have hρU : MapsTo (fun t ↦ δ (b + d - t)) (uIcc b (b + d - c)) U := fun t ht ↦ hδU <| by
    rw [uIcc_of_le hbe] at ht
    rw [uIcc_of_le hcd]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let σ : ℝ → ℂ := fun t ↦ if t ≤ b then γ t else δ (b + d - t)
  have hσγ : EqOn σ γ (Icc a b) := fun t ht ↦ ite_eq_left ht.2
  have hσρ : EqOn σ (fun t ↦ δ (b + d - t)) (Icc b (b + d - c)) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [σ, hend]
    · exact ite_eq_right (not_le.2 hlt)
  have hσpc : IsPiecewiseC1On σ a (b + d - c) := hγ.if_le hρ hab hbe (by simpa using hend)
  have hσU : MapsTo σ (uIcc a (b + d - c)) U := by
    intro t ht
    rw [uIcc_of_le (hab.trans hbe)] at ht
    rcases le_total t b with htb | hbt
    · rw [hσγ ⟨ht.1, htb⟩]
      exact hγU (by rw [uIcc_of_le hab]; exact ⟨ht.1, htb⟩)
    · rw [hσρ ⟨hbt, ht.2⟩]
      exact hρU (by rw [uIcc_of_le hbe]; exact ⟨hbt, ht.2⟩)
  have hσclosed : σ a = σ (b + d - c) := by
    rw [hσγ ⟨le_rfl, hab⟩, hσρ ⟨hbe, le_rfl⟩]
    simpa using hstart
  have hres := hzero σ a (b + d - c) (hab.trans hbe) hσpc hσU hσclosed
  rw [intervalIntegral_circulationFun_eq_add_of_eqOn hP hQ hγ hρ hγU hρU
      (fun t ht ↦ hσγ (Ioo_subset_Icc_self (by rwa [uIoo_of_le hab] at ht)))
      (fun t ht ↦ hσρ (Ioo_subset_Icc_self (by rwa [uIoo_of_le hbe] at ht))),
    intervalIntegral_circulationFun_comp_const_sub, add_sub_cancel_left, sub_sub_cancel,
    intervalIntegral.integral_symm c d, ← sub_eq_add_neg, sub_eq_zero] at hres
  exact hres

private lemma intervalIntegral_circulationFun_segment_eq_curveIntegral
    (P Q : ℂ → ℝ) (z w : ℂ) (s : ℝ) :
    (∫ t in s..s + 1, circulationFun P Q (fun t : ℝ ↦ (t - s) • (w - z) + z) t) =
      curveIntegral (oneForm P Q) (Path.segment z w) := by
  have hderiv : ∀ t : ℝ, deriv (fun t : ℝ ↦ (t - s) • (w - z) + z) t = w - z := fun t ↦ by
    simpa using ((((hasDerivAt_id t).sub_const s).smul_const (w - z)).add_const z).deriv
  simp only [circulationFun_eq_oneForm, hderiv, curveIntegral_segment,
    AffineMap.lineMap_apply_module']
  rw [intervalIntegral.integral_comp_sub_right
    (fun t : ℝ ↦ oneForm P Q (t • (w - z) + z) (w - z))]
  norm_num

private lemma exists_intervalIntegral_circulationFun_eq_add_curveIntegral_segment
    {U : Set ℂ} {P Q : ℂ → ℝ} (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    {γ : ℝ → ℂ} (hγ : IsPiecewiseC1On γ 0 1) (hγU : MapsTo γ (uIcc 0 1) U)
    {z w : ℂ} (hz : γ 1 = z) (hseg : segment ℝ z w ⊆ U) :
    ∃ η : ℝ → ℂ, IsPiecewiseC1On η 0 2 ∧ MapsTo η (uIcc 0 2) U ∧ η 0 = γ 0 ∧ η 2 = w ∧
      (∫ t in (0 : ℝ)..2, circulationFun P Q η t) =
        (∫ t in (0 : ℝ)..1, circulationFun P Q γ t) +
          curveIntegral (oneForm P Q) (Path.segment z w) := by
  let σ : ℝ → ℂ := fun t ↦ (t - 1) • (w - z) + z
  have hσU : MapsTo σ (uIcc 1 2) U := fun t ht ↦ hseg <| by
    rw [uIcc_of_le one_le_two] at ht
    rw [segment_eq_image_lineMap]
    exact ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, AffineMap.lineMap_apply_module' _ _ _⟩
  let η : ℝ → ℂ := fun t ↦ if t ≤ 1 then γ t else σ t
  have hηγ : EqOn η γ (Icc 0 1) := fun t ht ↦ ite_eq_left ht.2
  have hησ : EqOn η σ (Icc 1 2) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [η, σ, hz]
    · exact ite_eq_right (not_le.2 hlt)
  have hσpc : IsPiecewiseC1On σ 1 2 := .of_contDiffOn (by fun_prop)
  have hηpc : IsPiecewiseC1On η 0 2 := hγ.if_le hσpc zero_le_one one_le_two (by simp [σ, hz])
  have hηU : MapsTo η (uIcc 0 2) U := by
    intro t ht
    rw [uIcc_of_le zero_le_two] at ht
    rcases le_total t 1 with ht1 | ht1
    · rw [hηγ ⟨ht.1, ht1⟩]
      exact hγU (by rw [uIcc_of_le zero_le_one]; exact ⟨ht.1, ht1⟩)
    · rw [hησ ⟨ht1, ht.2⟩]
      exact hσU (by rw [uIcc_of_le one_le_two]; exact ⟨ht1, ht.2⟩)
  refine ⟨η, hηpc, hηU, hηγ ⟨le_rfl, zero_le_one⟩,
    by rw [hησ ⟨one_le_two, le_rfl⟩]; norm_num [σ], ?_⟩
  have hseg' := intervalIntegral_circulationFun_segment_eq_curveIntegral P Q z w 1
  rw [one_add_one_eq_two] at hseg'
  rw [intervalIntegral_circulationFun_eq_add_of_eqOn hP hQ hγ hσpc hγU hσU
      (fun t ht ↦ hηγ (Ioo_subset_Icc_self (by rwa [uIoo_of_le zero_le_one] at ht)))
      (fun t ht ↦ hησ (Ioo_subset_Icc_self (by rwa [uIoo_of_le one_le_two] at ht))),
    hseg']

/-- **Exactness from vanishing closed piecewise-`C¹` circulation integrals.**
On any open set `U ⊆ ℂ`, if `P, Q : ℂ → ℝ` are continuous on `U` and the circulation integral
of `P dx + Q dy` vanishes around every closed piecewise-`C¹` curve in `U` on `[a, b]` (`a ≤ b`),
then `P dx + Q dy` admits a planar potential on `U`. -/
theorem hasPlanarPotentialOn_of_forall_closed_integral_eq_zero
    {U : Set ℂ} {P Q : ℂ → ℝ} (hU : IsOpen U) (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    (hzero : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b →
      IsPiecewiseC1On γ a b → MapsTo γ (uIcc a b) U → γ a = γ b →
      (∫ t in a..b, circulationFun P Q γ t) = 0) :
    IsExactOneFormOn P Q U := by
  classical
  let base : ℂ → ℂ := fun z ↦ Classical.epsilon fun x ↦ JoinedIn U x z
  have hbase : ∀ z ∈ U, JoinedIn U (base z) z := fun z hz ↦
    Classical.epsilon_spec (p := fun x ↦ JoinedIn U x z) ⟨z, JoinedIn.refl hz⟩
  have hbase_eq : ∀ {z w : ℂ}, JoinedIn U z w → base w = base z := fun hzw ↦ by
    simp only [base]
    congr 1
    ext x
    exact ⟨fun hx ↦ hx.trans hzw.symm, fun hx ↦ hx.trans hzw⟩
  let IsCurveTo : ℂ → (ℝ → ℂ) → Prop := fun z γ ↦
    IsPiecewiseC1On γ 0 1 ∧ MapsTo γ (uIcc 0 1) U ∧ γ 0 = base z ∧ γ 1 = z
  let curve : ℂ → ℝ → ℂ := fun z ↦ Classical.epsilon (IsCurveTo z)
  have hcurve : ∀ z ∈ U, IsCurveTo z (curve z) := fun z hz ↦ by
    obtain ⟨γ, hγ, hγ0, hγ1, hγU⟩ := (hbase z hz).exists_contDiff_mapsTo hU
    refine Classical.epsilon_spec (p := IsCurveTo z) ⟨γ, ?_, ?_, hγ0, hγ1⟩
    · exact .of_contDiffOn (hγ.of_le le_top).contDiffOn
    · rwa [uIcc_of_le zero_le_one]
  refine isExactOneFormOn_iff.mpr
    ⟨fun z ↦ ∫ t in (0 : ℝ)..1, circulationFun P Q (curve z) t, ?_⟩
  rw [hasPlanarPotentialOn_iff]
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hz
  have hloc : ∀ w ∈ Metric.ball z r,
      (∫ t in (0 : ℝ)..1, circulationFun P Q (curve w) t) =
        (∫ t in (0 : ℝ)..1, circulationFun P Q (curve z) t) +
          curveIntegral (oneForm P Q) (Path.segment z w) := by
    intro w hw
    obtain ⟨hzpc, hzU, hz0, hz1⟩ := hcurve z hz
    obtain ⟨hwpc, hwU, hw0, hw1⟩ := hcurve w (hball hw)
    have hzw : JoinedIn U z w :=
      (((convex_ball z r).isPathConnected ⟨z, Metric.mem_ball_self hr⟩).joinedIn z
        (Metric.mem_ball_self hr) w hw).mono hball
    obtain ⟨η, hηpc, hηU, hη0, hη2, hηint⟩ :=
      exists_intervalIntegral_circulationFun_eq_add_curveIntegral_segment hP hQ hzpc hzU hz1
        (((convex_ball z r).segment_subset (Metric.mem_ball_self hr) hw).trans hball)
    rw [← hηint]
    exact integral_circulationFun_eq_of_forall_closed_integral_eq_zero hP hQ hzero hwpc hηpc
      zero_le_one zero_le_two hwU hηU (by rw [hw0, hη0, hz0, hbase_eq hzw]) (by rw [hw1, hη2])
  have hbz : Metric.ball z r ∈ 𝓝 z := Metric.ball_mem_nhds z hr
  have hω : ∀ᶠ x in 𝓝 z, ContinuousAt (oneForm P Q) x := by
    refine eventually_of_mem hbz fun x hx ↦ ?_
    rw [oneForm_eq_clm]
    exact ((hP.continuousAt (hU.mem_nhds (hball hx))).smul continuousAt_const).add
      ((hQ.continuousAt (hU.mem_nhds (hball hx))).smul continuousAt_const)
  have hder := HasFDerivAt.curveIntegral_segment_source' hω
  exact (hder.const_add _).congr_of_eventuallyEq (eventually_of_mem hbz hloc)

end PathIndependentPotential

/-! ### Part 2: Simply connected planar Poincaré lemma on `ℂ` -/

section SimplyConnectedPoincare

/-- **Planar Poincaré lemma on simply connected open domains.**
Every differentiably closed `C¹` planar `1`-form `P dx + Q dy` on a simply connected open set
`U ⊆ ℂ` is exact on `U`. -/
theorem isExactOneFormOn_of_isSimplyConnected
    {U : Set ℂ} {P Q : ℂ → ℝ} (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hclosed : IsClosedOneFormOn P Q U) :
    IsExactOneFormOn P Q U := by
  have hUf : filledHull U ⊆ U := hsc.filledHull_subset hU
  refine hasPlanarPotentialOn_of_forall_closed_integral_eq_zero hU hP.continuousOn
    hQ.continuousOn fun γ a b _ hγ hγU hγcl ↦ ?_
  have hnull : Contour.IsNullHomologous γ a b U :=
    hγ.isNullHomologous_of_filledHull_subset hγcl hγU hUf
  rw [Contour.isNullHomologous_iff] at hnull
  exact (integral_circulationFun_eq_zero_of_isClosedOneFormOn hU hP hQ hclosed
    hγ.absolutelyContinuousOnInterval hγcl (image_subset_iff.mpr hγU) hnull).2

end SimplyConnectedPoincare

/-! ### Part 3: Regularity upgrade for planar potentials -/

section PotentialRegularity

private lemma hasPlanarPotentialOn_analyticOn_of_omega
    {U : Set ℂ} {P Q f : ℂ → ℝ} (hpot : HasPlanarPotentialOn P Q f U) (hU : IsOpen U)
    (hP : ContDiffOn ℝ ω P U) (hQ : ContDiffOn ℝ ω Q U) :
    AnalyticOn ℝ f U := by
  have hPa : AnalyticOn ℝ P U := (contDiffOn_omega_iff_analyticOn hU.uniqueDiffOn).mp hP
  have hQa : AnalyticOn ℝ Q U := (contDiffOn_omega_iff_analyticOn hU.uniqueDiffOn).mp hQ
  intro z₀ hz₀
  have hUz₀ : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  have hω : AnalyticAt ℝ (oneForm P Q) z₀ := by
    rw [oneForm_eq_clm]
    exact ((hPa.analyticAt hUz₀).smul analyticAt_const).add
      ((hQa.analyticAt hUz₀).smul analyticAt_const)
  let L : ℝ → ℂ →L[ℝ] ℂ := fun t ↦ t • ContinuousLinearMap.id ℝ ℂ
  have hL : AEStronglyMeasurable L (volume.restrict (Ι (0 : ℝ) 1)) :=
    (continuous_id.smul continuous_const).aestronglyMeasurable
  have hL1 : ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → ‖L t‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    calc ‖L t‖ = ‖t‖ * ‖ContinuousLinearMap.id ℝ ℂ‖ := norm_smul t _
      _ ≤ 1 * 1 := mul_le_mul (by rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2)
          ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let g : ℂ → (ℂ →L[ℝ] ℝ) := fun z ↦ ∫ t in (0 : ℝ)..1, oneForm P Q (z₀ + t • (z - z₀))
  have hg : AnalyticAt ℝ g z₀ := hω.intervalIntegral_comp hL hL1
  have hφ : AnalyticAt ℝ (fun z ↦ f z₀ + g z (z - z₀)) z₀ := by
    have hsub : AnalyticAt ℝ (fun z ↦ z - z₀) z₀ := analyticAt_id.sub analyticAt_const
    have heval : AnalyticAt ℝ (fun z ↦ g z (z - z₀)) z₀ := by
      have hbil : AnalyticAt ℝ (fun p : (ℂ →L[ℝ] ℝ) × ℂ ↦
          ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℝ) p.1 p.2) (g z₀, z₀ - z₀) :=
        (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℝ)).analyticAt_bilinear (g z₀, z₀ - z₀)
      have hcomp := AnalyticAt.comp (f := fun z ↦ (g z, z - z₀)) (x := z₀) hbil (hg.prod hsub)
      simpa only [Function.comp_def, ContinuousLinearMap.id_apply] using hcomp
    exact analyticAt_const.add heval
  rw [hasPlanarPotentialOn_iff] at hpot
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  have heq : f =ᶠ[𝓝 z₀] fun z ↦ f z₀ + g z (z - z₀) := by
    refine eventually_of_mem (Metric.ball_mem_nhds z₀ hr) fun z hz ↦ ?_
    let γ : ℝ → ℂ := fun t ↦ z₀ + t • (z - z₀)
    have hγmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ hball <| by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hsub : γ t - z₀ = t • (z - z₀) := by simp [γ]
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (f ∘ γ) (oneForm P Q (γ t) (z - z₀)) t := fun t ht ↦ by
      have hγt : HasDerivAt γ (z - z₀) t := by
        simpa [γ] using (((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀)
      exact (hpot (γ t) (hγmem t ht)).comp_hasDerivAt t hγt
    have hcont : ContinuousOn (fun t ↦ oneForm P Q (γ t) (z - z₀)) (Icc 0 1) := by
      have h1 : ContinuousOn (oneForm P Q) U := by
        rw [oneForm_eq_clm]
        exact (hP.continuousOn.smul continuousOn_const).add
          (hQ.continuousOn.smul continuousOn_const)
      exact ((ContinuousLinearMap.apply ℝ ℝ (z - z₀)).continuous.comp_continuousOn
        (h1.comp (by fun_prop) hγmem))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (by rwa [uIcc_of_le zero_le_one] at ht))
      (hcont.intervalIntegrable_of_Icc zero_le_one)
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hγ1 : γ 1 = z := by simp [γ]
    rw [Function.comp_apply, Function.comp_apply, hγ1, hγ0] at hint
    have hcomm : (∫ t in (0 : ℝ)..1, oneForm P Q (γ t)) (z - z₀) =
        ∫ t in (0 : ℝ)..1, oneForm P Q (γ t) (z - z₀) := by
      have h1 : ContinuousOn (oneForm P Q) U := by
        rw [oneForm_eq_clm]
        exact (hP.continuousOn.smul continuousOn_const).add
          (hQ.continuousOn.smul continuousOn_const)
      have hint1 : IntervalIntegrable (fun t ↦ oneForm P Q (γ t)) volume 0 1 :=
        (h1.comp (by fun_prop) hγmem).intervalIntegrable_of_Icc zero_le_one
      exact ((ContinuousLinearMap.apply ℝ ℝ (z - z₀)).intervalIntegral_comp_comm hint1).symm
    linarith [hint, hcomm]
  exact (hφ.congr heq.symm).analyticWithinAt

/-- **Regularity upgrade for planar potentials.**
If `f` is a planar potential of `P dx + Q dy` on an open set `U ⊆ ℂ` and `P, Q` are `Cⁿ` on `U`
for any `n : WithTop ℕ∞` (finite `m`, `∞`, or real-analytic `ω`), then `f` is `C^{n+1}` on `U`
(in particular `C^∞` when `n = ∞`, and `C^ω` when `n = ω`). -/
theorem contDiffOn_of_hasPlanarPotentialOn
    {U : Set ℂ} {P Q f : ℂ → ℝ} {n : WithTop ℕ∞}
    (hpot : HasPlanarPotentialOn P Q f U) (hU : IsOpen U)
    (hP : ContDiffOn ℝ n P U) (hQ : ContDiffOn ℝ n Q U) :
    ContDiffOn ℝ (n + 1) f U := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  have hpot' := hasPlanarPotentialOn_iff.mp hpot
  refine ⟨fun z hz ↦ (hpot' z hz).differentiableAt.differentiableWithinAt,
    fun hn ↦ ?_, ?_⟩
  · subst hn
    exact hasPlanarPotentialOn_analyticOn_of_omega hpot hU hP hQ
  · have hform : ContDiffOn ℝ n (oneForm P Q) U := by
      rw [oneForm_eq_clm]
      exact (hP.smul contDiffOn_const).add (hQ.smul contDiffOn_const)
    exact hform.congr fun z hz ↦ (hpot' z hz).fderiv

/-- **`C^{n+1}` planar potential on simply connected open domains.**
If `U ⊆ ℂ` is open and simply connected, `1 ≤ n` (`n : WithTop ℕ∞`), `P` and `Q` are `Cⁿ` on `U`,
and `P dx + Q dy` is differentiably closed on `U`, then there exists a `C^{n+1}` planar potential
`f : ℂ → ℝ` for `P dx + Q dy` on `U`. -/
theorem exists_contDiffOn_hasPlanarPotentialOn_of_isSimplyConnected
    {U : Set ℂ} {P Q : ℂ → ℝ} {n : WithTop ℕ∞}
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hn : 1 ≤ n)
    (hP : ContDiffOn ℝ n P U) (hQ : ContDiffOn ℝ n Q U)
    (hclosed : IsClosedOneFormOn P Q U) :
    ∃ f : ℂ → ℝ, ContDiffOn ℝ (n + 1) f U ∧ HasPlanarPotentialOn P Q f U := by
  obtain ⟨f, hpot⟩ := isExactOneFormOn_iff.mp
    (isExactOneFormOn_of_isSimplyConnected hU hsc (hP.of_le hn) (hQ.of_le hn) hclosed)
  exact ⟨f, contDiffOn_of_hasPlanarPotentialOn hpot hU hP hQ, hpot⟩

end PotentialRegularity

/-! ### Part 4: Transfer to `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanTransfer

/-- The canonical real linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 2)` with
`ℂ`, mapping `x` to `⟨x 0, x 1⟩`. -/
def euclideanTwoComplexLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Defining formula for `euclideanTwoComplexLIE`. -/
theorem euclideanTwoComplexLIE_def :
    euclideanTwoComplexLIE = Complex.orthonormalBasisOneI.repr.symm := by rfl

/-- Evaluation formula for `euclideanTwoComplexLIE`. -/
@[grind =]
theorem euclideanTwoComplexLIE_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanTwoComplexLIE x = ⟨x 0, x 1⟩ := by
  apply Complex.ext <;>
    simp [euclideanTwoComplexLIE, Complex.orthonormalBasisOneI_repr_symm_apply]

/-- Real part of `euclideanTwoComplexLIE x`. -/
@[simp, grind =]
theorem euclideanTwoComplexLIE_re (x : EuclideanSpace ℝ (Fin 2)) :
    (euclideanTwoComplexLIE x).re = x 0 := by
  rw [euclideanTwoComplexLIE_apply]

/-- Imaginary part of `euclideanTwoComplexLIE x`. -/
@[simp, grind =]
theorem euclideanTwoComplexLIE_im (x : EuclideanSpace ℝ (Fin 2)) :
    (euclideanTwoComplexLIE x).im = x 1 := by
  rw [euclideanTwoComplexLIE_apply]

/-- Zeroth coordinate of `euclideanTwoComplexLIE.symm z`. -/
@[simp, grind =]
theorem euclideanTwoComplexLIE_symm_apply_zero (z : ℂ) :
    euclideanTwoComplexLIE.symm z 0 = z.re := by
  simp [euclideanTwoComplexLIE]

/-- First coordinate of `euclideanTwoComplexLIE.symm z`. -/
@[simp, grind =]
theorem euclideanTwoComplexLIE_symm_apply_one (z : ℂ) :
    euclideanTwoComplexLIE.symm z 1 = z.im := by
  simp [euclideanTwoComplexLIE]

/-- Image of the first standard basis vector under `euclideanTwoComplexLIE`. -/
@[simp]
theorem euclideanTwoComplexLIE_single_zero :
    euclideanTwoComplexLIE (EuclideanSpace.single 0 1) = 1 := by
  rw [euclideanTwoComplexLIE_apply]
  apply Complex.ext <;> simp

/-- Image of the second standard basis vector under `euclideanTwoComplexLIE`. -/
@[simp]
theorem euclideanTwoComplexLIE_single_one :
    euclideanTwoComplexLIE (EuclideanSpace.single 1 1) = Complex.I := by
  rw [euclideanTwoComplexLIE_apply]
  apply Complex.ext <;> simp

/-- Inverse image of `1 : ℂ` under `euclideanTwoComplexLIE`. -/
@[simp]
theorem euclideanTwoComplexLIE_symm_one :
    euclideanTwoComplexLIE.symm 1 = EuclideanSpace.single 0 1 := by
  rw [← euclideanTwoComplexLIE_single_zero, LinearIsometryEquiv.symm_apply_apply]

/-- Inverse image of `Complex.I` under `euclideanTwoComplexLIE`. -/
@[simp]
theorem euclideanTwoComplexLIE_symm_I :
    euclideanTwoComplexLIE.symm Complex.I = EuclideanSpace.single 1 1 := by
  rw [← euclideanTwoComplexLIE_single_one, LinearIsometryEquiv.symm_apply_apply]

/-- The scalar planar curl `∂₀(A₁) - ∂₁(A₀)` of a vector field
`A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` at `x`, matching `TauCeti.Green.curl`
under `euclideanTwoComplexLIE`. -/
def planarVectorCurl (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ A y 1) x (EuclideanSpace.single 0 1) -
    fderiv ℝ (fun y ↦ A y 0) x (EuclideanSpace.single 1 1)

/-- Defining formula for `planarVectorCurl`. -/
theorem planarVectorCurl_def (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarVectorCurl A x =
      fderiv ℝ (fun y ↦ A y 1) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun y ↦ A y 0) x (EuclideanSpace.single 1 1) := by rfl

/-- Evaluation formula for `planarVectorCurl`. -/
@[simp, grind =]
theorem planarVectorCurl_apply (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarVectorCurl A x =
      fderiv ℝ (fun y ↦ A y 1) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun y ↦ A y 0) x (EuclideanSpace.single 1 1) := by rfl

/-- The planar vector curl of the zero vector field vanishes identically. -/
@[simp]
theorem planarVectorCurl_zero : planarVectorCurl 0 = 0 := by
  ext x
  simp

/-- A vector field `A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` is
**differentiably closed** on `Ω` if `A` is real Fréchet differentiable at every point of `Ω` and
its scalar curl `planarVectorCurl A` vanishes everywhere on `Ω`. -/
def IsClosedPlanarFieldOn (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ A x ∧ planarVectorCurl A x = 0

/-- Defining equivalence for `IsClosedPlanarFieldOn`. -/
theorem isClosedPlanarFieldOn_def (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClosedPlanarFieldOn A Ω ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ A x ∧ planarVectorCurl A x = 0 := Iff.rfl

/-- Characterization of `IsClosedPlanarFieldOn`. -/
@[grind =]
theorem isClosedPlanarFieldOn_iff {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} :
    IsClosedPlanarFieldOn A Ω ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ A x ∧ planarVectorCurl A x = 0 := Iff.rfl

/-- Real Fréchet differentiability of a closed planar vector field at any point of `Ω`. -/
theorem IsClosedPlanarFieldOn.differentiableAt
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (h : IsClosedPlanarFieldOn A Ω)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) : DifferentiableAt ℝ A x :=
  (h x hx).1

/-- Vanishing of `planarVectorCurl` for a closed planar vector field at any point of `Ω`. -/
theorem IsClosedPlanarFieldOn.planarVectorCurl_eq_zero
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (h : IsClosedPlanarFieldOn A Ω)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) : planarVectorCurl A x = 0 :=
  (h x hx).2

/-- Monotonicity of `IsClosedPlanarFieldOn` under set inclusion. -/
theorem IsClosedPlanarFieldOn.mono
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))} (h : IsClosedPlanarFieldOn A Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsClosedPlanarFieldOn A Ω₁ := fun x hx ↦ h x (hsub hx)

/-- Every constant planar vector field is closed on any set `Ω`. -/
theorem isClosedPlanarFieldOn_const (v : EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClosedPlanarFieldOn (fun _ ↦ v) Ω := fun _ _ ↦ ⟨differentiableAt_const v, by simp⟩

/-- The zero planar vector field is closed on any set `Ω`. -/
theorem isClosedPlanarFieldOn_zero (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClosedPlanarFieldOn 0 Ω := isClosedPlanarFieldOn_const 0 Ω

/-- Scalar equivalence between `planarVectorCurl` of a field on `EuclideanSpace ℝ (Fin 2)` and
`TauCeti.Green.curl` of the pulled-back components on `ℂ`. -/
theorem planarVectorCurl_eq_curl_pullback
    (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarVectorCurl A x =
      curl (fun z ↦ A (euclideanTwoComplexLIE.symm z) 0)
        (fun z ↦ A (euclideanTwoComplexLIE.symm z) 1) (euclideanTwoComplexLIE x) := by
  let e := euclideanTwoComplexLIE
  let P : ℂ → ℝ := fun z ↦ A (e.symm z) 0
  let Q : ℂ → ℝ := fun z ↦ A (e.symm z) 1
  have hQ : fderiv ℝ Q (e x) 1 = fderiv ℝ (fun y ↦ A y 1) x (EuclideanSpace.single 0 1) := by
    by_cases hd : DifferentiableAt ℝ (fun y ↦ A y 1) x
    · have hd' : DifferentiableAt ℝ (fun y ↦ A y 1) (e.symm (e x)) := by
        rwa [e.symm_apply_apply]
      have hcomp : HasFDerivAt (fun z ↦ A (e.symm z) 1)
          ((fderiv ℝ (fun y ↦ A y 1) (e.symm (e x))).comp
            (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) (e x) :=
        hd'.hasFDerivAt.comp (e x) e.symm.toContinuousLinearMap.hasFDerivAt
      simpa [Q, e] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) hcomp.fderiv
    · have hnd : ¬ DifferentiableAt ℝ Q (e x) := by
        intro hQ'
        apply hd
        have hcomp : Q ∘ e = fun y ↦ A y 1 := by
          ext y
          simp [Q]
        rw [← hcomp]
        exact hQ'.comp x e.toContinuousLinearMap.differentiableAt
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
      simp
  have hP : fderiv ℝ P (e x) Complex.I =
      fderiv ℝ (fun y ↦ A y 0) x (EuclideanSpace.single 1 1) := by
    by_cases hd : DifferentiableAt ℝ (fun y ↦ A y 0) x
    · have hd' : DifferentiableAt ℝ (fun y ↦ A y 0) (e.symm (e x)) := by
        rwa [e.symm_apply_apply]
      have hcomp : HasFDerivAt (fun z ↦ A (e.symm z) 0)
          ((fderiv ℝ (fun y ↦ A y 0) (e.symm (e x))).comp
            (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) (e x) :=
        hd'.hasFDerivAt.comp (e x) e.symm.toContinuousLinearMap.hasFDerivAt
      simpa [P, e] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L Complex.I) hcomp.fderiv
    · have hnd : ¬ DifferentiableAt ℝ P (e x) := by
        intro hP'
        apply hd
        have hcomp : P ∘ e = fun y ↦ A y 0 := by
          ext y
          simp [P]
        rw [← hcomp]
        exact hP'.comp x e.toContinuousLinearMap.differentiableAt
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
      simp
  rw [planarVectorCurl_apply, curl_apply]
  change fderiv ℝ (fun y ↦ A y 1) x (EuclideanSpace.single 0 1) -
      fderiv ℝ (fun y ↦ A y 0) x (EuclideanSpace.single 1 1) =
    fderiv ℝ Q (e x) 1 - fderiv ℝ P (e x) Complex.I
  rw [hQ, hP]

/-- Closedness of a planar vector field `A` on `Ω` is equivalent to closedness of the pulled-back
`1`-form `P dx + Q dy` on `euclideanTwoComplexLIE '' Ω`. -/
theorem isClosedPlanarFieldOn_iff_isClosedOneFormOn
    (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClosedPlanarFieldOn A Ω ↔
      IsClosedOneFormOn (fun z ↦ A (euclideanTwoComplexLIE.symm z) 0)
        (fun z ↦ A (euclideanTwoComplexLIE.symm z) 1) (euclideanTwoComplexLIE '' Ω) := by
  let e := euclideanTwoComplexLIE
  let P : ℂ → ℝ := fun z ↦ A (e.symm z) 0
  let Q : ℂ → ℝ := fun z ↦ A (e.symm z) 1
  have hdiff_iff : ∀ x, DifferentiableAt ℝ A x ↔
      DifferentiableAt ℝ P (e x) ∧ DifferentiableAt ℝ Q (e x) := by
    intro x
    constructor
    · intro hAx
      have h0 : DifferentiableAt ℝ (fun y ↦ A y 0) (e.symm (e x)) := by
        rw [e.symm_apply_apply]
        exact (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp x hAx
      have h1 : DifferentiableAt ℝ (fun y ↦ A y 1) (e.symm (e x)) := by
        rw [e.symm_apply_apply]
        exact (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp x hAx
      exact ⟨h0.comp (e x) e.symm.toContinuousLinearMap.differentiableAt,
        h1.comp (e x) e.symm.toContinuousLinearMap.differentiableAt⟩
    · rintro ⟨hP, hQ⟩
      have h0 : DifferentiableAt ℝ (fun y ↦ A y 0) x := by
        have hcomp : P ∘ e = fun y ↦ A y 0 := by ext y; simp [P]
        rw [← hcomp]
        exact hP.comp x e.toContinuousLinearMap.differentiableAt
      have h1 : DifferentiableAt ℝ (fun y ↦ A y 1) x := by
        have hcomp : Q ∘ e = fun y ↦ A y 1 := by ext y; simp [Q]
        rw [← hcomp]
        exact hQ.comp x e.toContinuousLinearMap.differentiableAt
      have hAe : A = fun y ↦ e.symm ((A y 0 : ℂ) + (A y 1 : ℂ) * Complex.I) := by
        funext y
        apply e.injective
        rw [e.apply_symm_apply, euclideanTwoComplexLIE_apply]
        exact Complex.mk_eq_add_mul_I _ _
      rw [hAe]
      refine e.symm.toContinuousLinearMap.differentiableAt.comp x ?_
      exact (Complex.ofRealCLM.differentiableAt.comp x h0).add
        ((Complex.ofRealCLM.differentiableAt.comp x h1).mul_const Complex.I)
  constructor
  · intro hA
    refine isClosedOneFormOn_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hdiff_iff x).mp (hA.differentiableAt hx)
    · rintro _ ⟨x, hx, rfl⟩
      rw [← planarVectorCurl_eq_curl_pullback A x]
      exact hA.planarVectorCurl_eq_zero hx
  · intro hcl x hx
    rw [isClosedOneFormOn_iff] at hcl
    refine ⟨(hdiff_iff x).mpr (hcl.1 (e x) ⟨x, hx, rfl⟩), ?_⟩
    rw [planarVectorCurl_eq_curl_pullback A x]
    exact hcl.2 (e x) ⟨x, hx, rfl⟩

/-- A gradient vector field whose vector field is differentiable on an open set `Ω` is closed on
`Ω` (by pointwise Schwarz symmetry). -/
theorem IsClosedPlanarFieldOn.of_hasGradientAt
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    (hgrad : ∀ x ∈ Ω, HasGradientAt φ (A x) x)
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ A x) :
    IsClosedPlanarFieldOn A Ω := by
  let e := euclideanTwoComplexLIE
  let P : ℂ → ℝ := fun z ↦ A (e.symm z) 0
  let Q : ℂ → ℝ := fun z ↦ A (e.symm z) 1
  let f : ℂ → ℝ := φ ∘ e.symm
  have hpot : HasPlanarPotentialOn P Q f (e '' Ω) := by
    rw [hasPlanarPotentialOn_iff]
    rintro _ ⟨x, hx, rfl⟩
    have hfx : HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (A x))
        (e.symm (e x)) := by
      rw [e.symm_apply_apply]
      exact (hgrad x hx).hasFDerivAt
    have hcomp : HasFDerivAt f
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (A x)).comp
          (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) (e x) :=
      hfx.comp (e x) e.symm.toContinuousLinearMap.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two, oneForm_apply]
    simp [P, Q, e, mul_comm]
  have hU : IsOpen (e '' Ω) := by
    change IsOpen (e.toHomeomorph '' Ω)
    rw [e.toHomeomorph.image_eq_preimage_symm]
    exact hΩ.preimage e.symm.continuous
  have hPQ : ∀ z ∈ e '' Ω, DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ Q z := by
    rintro _ ⟨x, hx, rfl⟩
    have h0 : DifferentiableAt ℝ (fun y ↦ A y 0) (e.symm (e x)) := by
      rw [e.symm_apply_apply]
      exact (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp x (hdiff x hx)
    have h1 : DifferentiableAt ℝ (fun y ↦ A y 1) (e.symm (e x)) := by
      rw [e.symm_apply_apply]
      exact (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp x (hdiff x hx)
    exact ⟨h0.comp (e x) e.symm.toContinuousLinearMap.differentiableAt,
      h1.comp (e x) e.symm.toContinuousLinearMap.differentiableAt⟩
  exact (isClosedPlanarFieldOn_iff_isClosedOneFormOn A Ω).mpr
    (hpot.isClosedOneFormOn hU hPQ)

/-- **Planar Poincaré lemma for vector fields on simply connected open domains in `ℝ²`.**
For any open, simply connected domain `Ω ⊆ EuclideanSpace ℝ (Fin 2)`, regularity order
`1 ≤ n` (`n : WithTop ℕ∞`), and `Cⁿ` closed vector field `A : Ω → EuclideanSpace ℝ (Fin 2)`
(`IsClosedPlanarFieldOn A Ω`), there exists a `C^{n+1}` scalar potential `φ` on `Ω` satisfying
`HasGradientAt φ (A x) x` (and hence `gradient φ x = A x`) at every `x ∈ Ω`. -/
theorem exists_contDiffOn_gradient_eq_of_isSimplyConnected
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {n : WithTop ℕ∞}
    (hΩ : IsOpen Ω) (hsc : IsSimplyConnected Ω) (hn : 1 ≤ n)
    (hA : ContDiffOn ℝ n A Ω) (hclosed : IsClosedPlanarFieldOn A Ω) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ (n + 1) φ Ω ∧ ∀ x ∈ Ω, HasGradientAt φ (A x) x := by
  let e := euclideanTwoComplexLIE
  let U : Set ℂ := e '' Ω
  let P : ℂ → ℝ := fun z ↦ A (e.symm z) 0
  let Q : ℂ → ℝ := fun z ↦ A (e.symm z) 1
  have hU : IsOpen U := by
    change IsOpen (e.toHomeomorph '' Ω)
    rw [e.toHomeomorph.image_eq_preimage_symm]
    exact hΩ.preimage e.symm.continuous
  have hUsc : IsSimplyConnected U := by
    change IsSimplyConnected (e.toHomeomorph '' Ω)
    exact e.toHomeomorph.isSimplyConnected_image.mpr hsc
  have hA_comp : ContDiffOn ℝ n (A ∘ e.symm) U :=
    hA.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := hz
      simpa using hx
  have hP : ContDiffOn ℝ n P U :=
    (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn hA_comp
  have hQ : ContDiffOn ℝ n Q U :=
    (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn hA_comp
  have hUcl : IsClosedOneFormOn P Q U :=
    (isClosedPlanarFieldOn_iff_isClosedOneFormOn A Ω).mp hclosed
  obtain ⟨f, hf_cd, hf_pot⟩ :=
    exists_contDiffOn_hasPlanarPotentialOn_of_isSimplyConnected hU hUsc hn hP hQ hUcl
  rw [hasPlanarPotentialOn_iff] at hf_pot
  refine ⟨f ∘ e, hf_cd.comp e.toContinuousLinearMap.contDiff.contDiffOn
      (mapsTo_image e Ω), fun x hx ↦ ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf_fderiv : HasFDerivAt f (oneForm P Q (e x)) (e x) := hf_pot (e x) ⟨x, hx, rfl⟩
  have hcomp : HasFDerivAt (f ∘ e) ((oneForm P Q (e x)).comp
      (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) x :=
    hf_fderiv.comp x e.toContinuousLinearMap.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, oneForm_apply]
  simp [P, Q, e, mul_comm]

end EuclideanTransfer

/-! ### Part 5: Positive and negative non-vacuity witnesses -/

section NonVacuityWitnesses

/-- A non-star-convex open simply connected horseshoe domain in `ℂ` obtained as the exponential
image of the open strip `(0, 1) × (-3, 3)`. -/
def horseshoeDomain : Set ℂ :=
  Complex.exp '' {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ -3 < z.im ∧ z.im < 3}

/-- Defining formula for `horseshoeDomain`. -/
theorem horseshoeDomain_def :
    horseshoeDomain = Complex.exp '' {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ -3 < z.im ∧ z.im < 3} := by
  rfl

private lemma isOpen_horseshoeStrip :
    IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ -3 < z.im ∧ z.im < 3} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

private lemma injOn_exp_horseshoeStrip :
    InjOn Complex.exp {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ -3 < z.im ∧ z.im < 3} := by
  intro z₁ hz₁ z₂ hz₂ hexp
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : z₁.im - z₂.im = (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im (sub_eq_iff_eq_add'.mpr hk)
    simpa [mul_comm, mul_assoc] using h
  have hlt : |(k : ℝ)| * (2 * Real.pi) < 6 := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← him, abs_lt]
    constructor <;> linarith [hz₁.2.2.1, hz₁.2.2.2, hz₂.2.2.1, hz₂.2.2.2]
  have hk0 : k = 0 := by
    by_contra hne
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2pi : 6 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  subst hk0
  simpa using hk

/-- `horseshoeDomain` is open in `ℂ`. -/
theorem isOpen_horseshoeDomain : IsOpen horseshoeDomain :=
  TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_horseshoeStrip
    Complex.differentiable_exp.differentiableOn injOn_exp_horseshoeStrip

/-- `horseshoeDomain` is simply connected in `ℂ`. -/
theorem isSimplyConnected_horseshoeDomain : IsSimplyConnected horseshoeDomain := by
  have hconv : Convex ℝ {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ -3 < z.im ∧ z.im < 3} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hlin : ∀ {u v l r : ℝ}, l < u → u < r → l < v → v < r →
        l < a * u + b * v ∧ a * u + b * v < r := by
      intro u v l r hlu hur hlv hvr
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using ⟨hlv, hvr⟩
      · constructor
        · calc l = a * l + b * l := by rw [← add_mul, hab, one_mul]
            _ < a * u + b * l := by gcongr
            _ ≤ a * u + b * v := by gcongr
        · calc a * u + b * v < a * r + b * v := by gcongr
            _ ≤ a * r + b * r := by gcongr
            _ = r := by rw [← add_mul, hab, one_mul]
    have hre := hlin hz₁.1 hz₁.2.1 hz₂.1 hz₂.2.1
    have him := hlin hz₁.2.2.1 hz₁.2.2.2 hz₂.2.2.1 hz₂.2.2.2
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
      add_zero]
    exact ⟨hre.1, hre.2, him.1, him.2⟩
  have hne : ({z : ℂ | 0 < z.re ∧ z.re < 1 ∧ -3 < z.im ∧ z.im < 3} : Set ℂ).Nonempty :=
    ⟨((1 / 2 : ℝ) : ℂ), by norm_num⟩
  have hsc : IsSimplyConnected {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ -3 < z.im ∧ z.im < 3} :=
    have : ContractibleSpace {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ -3 < z.im ∧ z.im < 3} :=
      hconv.contractibleSpace hne
    SimplyConnectedSpace.ofContractible _
  exact TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_horseshoeStrip hsc
    Complex.differentiable_exp.differentiableOn injOn_exp_horseshoeStrip

/-- `horseshoeDomain` is not star-convex with respect to any center `z₀ : ℂ`. -/
theorem not_starConvex_horseshoeDomain (z₀ : ℂ) : ¬ StarConvex ℝ z₀ horseshoeDomain := by
  intro hs
  have hne : horseshoeDomain.Nonempty :=
    ⟨Complex.exp ((1 / 2 : ℝ) : ℂ), ⟨((1 / 2 : ℝ) : ℂ), by norm_num, rfl⟩⟩
  obtain ⟨⟨x₀, y₀⟩, hx₀, hz₀⟩ := hs.mem hne
  have hnorm_gt_one : ∀ u ∈ horseshoeDomain, 1 < ‖u‖ := by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    have hexp : Complex.exp ⟨x, y⟩ = Complex.exp (x + y * Complex.I) := by
      congr 1; apply Complex.ext <;> simp
    rw [hexp, Complex.norm_exp]
    simpa using Real.one_lt_exp_iff.mpr hxy.1
  have hz₀' : z₀ = Complex.exp (x₀ + y₀ * Complex.I) := by
    rw [← hz₀]; congr 1; apply Complex.ext <;> simp
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  by_cases hy_hi : (1 / 4 : ℝ) ≤ y₀
  · let w : ℂ := Complex.exp ((1 / 2 : ℝ) + (y₀ - Real.pi) * Complex.I)
    have hw : w ∈ horseshoeDomain := by
      refine ⟨⟨1 / 2, y₀ - Real.pi⟩, ⟨by norm_num, by norm_num, by linarith [hx₀.2.2.1],
        by linarith [hx₀.2.2.2]⟩, ?_⟩
      congr 1; apply Complex.ext <;> simp
    let c : ℝ := Real.exp (1 / 2 - x₀)
    have hc : 0 < c := Real.exp_pos _
    have hwc : w = -(c • z₀) := by
      dsimp only [w, c]
      rw [hz₀', Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
      have harg : (((1 / 2 : ℝ) : ℂ) + ((y₀ : ℂ) - (Real.pi : ℂ)) * Complex.I) =
          (((1 / 2 - x₀ : ℝ) : ℂ) + ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)) -
            (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    have hzero_mem : (0 : ℂ) ∈ horseshoeDomain := by
      have h1c : (1 + c) ≠ 0 := by positivity
      have ha : 0 ≤ c / (1 + c) := by positivity
      have hb : 0 ≤ 1 / (1 + c) := by positivity
      have hab : c / (1 + c) + 1 / (1 + c) = 1 := by field_simp [h1c]; ring
      have h0 : c / (1 + c) + -(1 / (1 + c)) * c = 0 := by field_simp [h1c]; ring
      have hcomb : (c / (1 + c)) • z₀ + (1 / (1 + c)) • w = 0 := by
        rw [hwc, smul_neg, ← neg_smul, smul_smul, ← add_smul, h0, zero_smul]
      rw [← hcomb]
      exact hs hw ha hb hab
    obtain ⟨z, -, hz0⟩ := hzero_mem
    exact Complex.exp_ne_zero z hz0
  · by_cases hy_lo : y₀ ≤ -(1 / 4 : ℝ)
    · let w : ℂ := Complex.exp ((1 / 2 : ℝ) + (y₀ + Real.pi) * Complex.I)
      have hw : w ∈ horseshoeDomain := by
        refine ⟨⟨1 / 2, y₀ + Real.pi⟩, ⟨by norm_num, by norm_num, by linarith [hx₀.2.2.1],
          by linarith [hx₀.2.2.2]⟩, ?_⟩
        congr 1; apply Complex.ext <;> simp
      let c : ℝ := Real.exp (1 / 2 - x₀)
      have hc : 0 < c := Real.exp_pos _
      have hwc : w = -(c • z₀) := by
        dsimp only [w, c]
        rw [hz₀', Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
        have harg : (((1 / 2 : ℝ) : ℂ) + ((y₀ : ℂ) + (Real.pi : ℂ)) * Complex.I) =
            (((1 / 2 - x₀ : ℝ) : ℂ) + ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)) +
              (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      have hzero_mem : (0 : ℂ) ∈ horseshoeDomain := by
        have h1c : (1 + c) ≠ 0 := by positivity
        have ha : 0 ≤ c / (1 + c) := by positivity
        have hb : 0 ≤ 1 / (1 + c) := by positivity
        have hab : c / (1 + c) + 1 / (1 + c) = 1 := by field_simp [h1c]; ring
        have h0 : c / (1 + c) + -(1 / (1 + c)) * c = 0 := by field_simp [h1c]; ring
        have hcomb : (c / (1 + c)) • z₀ + (1 / (1 + c)) • w = 0 := by
          rw [hwc, smul_neg, ← neg_smul, smul_smul, ← add_smul, h0, zero_smul]
        rw [← hcomb]
        exact hs hw ha hb hab
      obtain ⟨z, -, hz0⟩ := hzero_mem
      exact Complex.exp_ne_zero z hz0
    · push Not at hy_hi hy_lo
      let w : ℂ := Complex.exp ((1 / 10 : ℝ) + (14 / 5 : ℝ) * Complex.I)
      have hw : w ∈ horseshoeDomain := by
        refine ⟨⟨1 / 10, 14 / 5⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
        congr 1; apply Complex.ext <;> simp
      have hexp_re : ∀ a b : ℝ,
          (Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I)).re = Real.exp a * Real.cos b := by
        intro a b
        rw [Complex.exp_add_mul_I]
        simp [Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.cos_ofReal_re,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      have hexp_im : ∀ a b : ℝ,
          (Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I)).im = Real.exp a * Real.sin b := by
        intro a b
        rw [Complex.exp_add_mul_I]
        simp [Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.cos_ofReal_re,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      have hz₀_re : 0 < z₀.re := by
        rw [hz₀', hexp_re]
        have hcos : 0 < Real.cos y₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        exact mul_pos (Real.exp_pos _) hcos
      have hw_re : w.re < 0 := by
        dsimp [w]
        rw [hexp_re]
        have hcos : Real.cos (14 / 5 : ℝ) < 0 := by
          rw [← neg_pos, ← Real.sin_sub_pi_div_two]
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) hcos
      have hz₀_im : |z₀.im| < 1 := by
        rw [hz₀', hexp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp1 : Real.exp x₀ < 3 := (Real.exp_lt_exp.mpr hx₀.2.1).trans Real.exp_one_lt_d9
          |>.trans (by norm_num)
        have hsin : |Real.sin y₀| ≤ |y₀| := Real.abs_sin_le_abs
        have hy_abs : |y₀| < 1 / 4 := abs_lt.mpr ⟨hy_lo, hy_hi⟩
        calc Real.exp x₀ * |Real.sin y₀| ≤ Real.exp x₀ * |y₀| := by gcongr
          _ < 3 * (1 / 4) := mul_lt_mul' hexp1.le hy_abs (abs_nonneg _) (by norm_num)
          _ < 1 := by norm_num
      have hw_im : |w.im| < 1 := by
        dsimp [w]
        rw [hexp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
          have h1 : (9 / 10 : ℝ) ≤ (Real.exp (1 / 10 : ℝ))⁻¹ := by
            rw [← Real.exp_neg]
            linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
          have h2 : Real.exp (1 / 10 : ℝ) ≤ (9 / 10 : ℝ)⁻¹ := by
            simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 10) h1
          linarith
        have hsin : |Real.sin (14 / 5 : ℝ)| ≤ Real.pi - 14 / 5 := by
          rw [← Real.sin_pi_sub]
          calc |Real.sin (Real.pi - 14 / 5)| ≤ |Real.pi - 14 / 5| := Real.abs_sin_le_abs
            _ = Real.pi - 14 / 5 := abs_of_nonneg (by linarith)
        calc Real.exp (1 / 10 : ℝ) * |Real.sin (14 / 5 : ℝ)|
            ≤ (10 / 9) * (Real.pi - 14 / 5) :=
              mul_le_mul hexp hsin (abs_nonneg _) (by positivity)
          _ < (10 / 9) * (315 / 100 - 14 / 5) := by gcongr
          _ < 1 := by norm_num
      let d : ℝ := z₀.re - w.re
      have hd : 0 < d := by linarith
      let a : ℝ := (-w.re) / d
      let b : ℝ := z₀.re / d
      have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
      have hb : 0 ≤ b := div_nonneg hz₀_re.le hd.le
      have hab : a + b = 1 := by
        dsimp [a, b, d]
        rw [← add_div, neg_add_eq_sub, div_self hd.ne']
      let u : ℂ := a • z₀ + b • w
      have hu : u ∈ horseshoeDomain := hs hw ha hb hab
      have hure : u.re = 0 := by
        dsimp [u, a, b, d]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      have huim : |u.im| < 1 := by
        dsimp [u]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        calc |a * z₀.im + b * w.im| ≤ |a * z₀.im| + |b * w.im| := abs_add_le _ _
          _ = a * |z₀.im| + b * |w.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha,
              abs_of_nonneg hb]
          _ ≤ a * max |z₀.im| |w.im| + b * max |z₀.im| |w.im| := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
          _ = (a + b) * max |z₀.im| |w.im| := by ring
          _ = max |z₀.im| |w.im| := by rw [hab, one_mul]
          _ < 1 := max_lt hz₀_im hw_im
      have hunorm : ‖u‖ < 1 := by
        rw [← Complex.re_add_im u, hure]
        simpa using huim
      exact absurd (hnorm_gt_one u hu) (not_lt.mpr hunorm.le)

/-- Positive non-star-convex witness: the angular `1`-form `angularP dx + angularQ dy` is smooth
and closed on the non-star-convex simply connected domain `horseshoeDomain`, and therefore exact
on `horseshoeDomain` by `isExactOneFormOn_of_isSimplyConnected`. -/
theorem isExactOneFormOn_angular_horseshoeDomain :
    IsExactOneFormOn angularP angularQ horseshoeDomain := by
  have hsub : horseshoeDomain ⊆ ({0}ᶜ : Set ℂ) := by
    rintro _ ⟨z, -, rfl⟩
    exact mem_compl_singleton_iff.mpr (Complex.exp_ne_zero z)
  exact isExactOneFormOn_of_isSimplyConnected isOpen_horseshoeDomain
    isSimplyConnected_horseshoeDomain
    (contDiffOn_angularP.mono hsub) (contDiffOn_angularQ.mono hsub)
    (isClosedOneFormOn_angular.mono hsub)

/-- The shifted angular vector field centered at `(2, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def shiftedAngularField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  euclideanTwoComplexLIE.symm
    ⟨angularP (euclideanTwoComplexLIE x - 2), angularQ (euclideanTwoComplexLIE x - 2)⟩

private lemma shiftedAngularField_eq (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedAngularField x = euclideanTwoComplexLIE.symm
      ((angularP (euclideanTwoComplexLIE x - 2) : ℂ) +
        (angularQ (euclideanTwoComplexLIE x - 2) : ℂ) * Complex.I) :=
  congrArg euclideanTwoComplexLIE.symm (Complex.mk_eq_add_mul_I _ _)

private lemma shiftedAngularField_symm_zero (z : ℂ) :
    shiftedAngularField (euclideanTwoComplexLIE.symm z) 0 = angularP (z - 2) := by
  simp [shiftedAngularField]

private lemma shiftedAngularField_symm_one (z : ℂ) :
    shiftedAngularField (euclideanTwoComplexLIE.symm z) 1 = angularQ (z - 2) := by
  simp [shiftedAngularField]

/-- `shiftedAngularField` is `C^ω` and closed on
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem isClosedPlanarFieldOn_shiftedAngularField_ball :
    ContDiffOn ℝ ω shiftedAngularField (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      IsClosedPlanarFieldOn shiftedAngularField
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let e := euclideanTwoComplexLIE
  have hmaps : MapsTo (fun z : ℂ ↦ z - 2) (e '' Metric.ball 0 1) ({0}ᶜ : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_compl_singleton_iff]
    dsimp only
    rw [sub_ne_zero]
    intro heq
    have hnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h2 : ‖e x‖ = 2 := by rw [heq]; norm_num
    rw [e.norm_map] at h2
    linarith
  have hmaps_e : MapsTo (fun x : EuclideanSpace ℝ (Fin 2) ↦ e x - 2) (Metric.ball 0 1)
      ({0}ᶜ : Set ℂ) := fun x hx ↦ hmaps ⟨x, hx, rfl⟩
  have ht_cd : ContDiff ℝ ω (fun x : EuclideanSpace ℝ (Fin 2) ↦ e x - 2) :=
    e.toContinuousLinearMap.contDiff.sub contDiff_const
  have hcompP : ContDiffOn ℝ ω (fun x ↦ angularP (e x - 2)) (Metric.ball 0 1) :=
    contDiffOn_angularP.comp ht_cd.contDiffOn hmaps_e
  have hcompQ : ContDiffOn ℝ ω (fun x ↦ angularQ (e x - 2)) (Metric.ball 0 1) :=
    contDiffOn_angularQ.comp ht_cd.contDiffOn hmaps_e
  have hfield_cd : ContDiffOn ℝ ω shiftedAngularField (Metric.ball 0 1) := by
    have hAe : shiftedAngularField = fun x ↦ e.symm
        ((angularP (e x - 2) : ℂ) + (angularQ (e x - 2) : ℂ) * Complex.I) :=
      funext shiftedAngularField_eq
    rw [hAe]
    exact e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hcompP).add
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn hcompQ).mul contDiffOn_const))
  refine ⟨hfield_cd, (isClosedPlanarFieldOn_iff_isClosedOneFormOn _ _).mpr ?_⟩
  have hP_eq : (fun z ↦ shiftedAngularField (e.symm z) 0) = fun z ↦ angularP (z - 2) :=
    funext shiftedAngularField_symm_zero
  have hQ_eq : (fun z ↦ shiftedAngularField (e.symm z) 1) = fun z ↦ angularQ (z - 2) :=
    funext shiftedAngularField_symm_one
  rw [hP_eq, hQ_eq, isClosedOneFormOn_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hP' : DifferentiableAt ℝ angularP (z - 2) :=
      isClosedOneFormOn_angular.differentiableAt_left (hmaps hz)
    have hQ' : DifferentiableAt ℝ angularQ (z - 2) :=
      isClosedOneFormOn_angular.differentiableAt_right (hmaps hz)
    exact ⟨hP'.comp z (differentiableAt_id.sub_const 2),
      hQ'.comp z (differentiableAt_id.sub_const 2)⟩
  · have hP' : DifferentiableAt ℝ angularP (z - 2) :=
      isClosedOneFormOn_angular.differentiableAt_left (hmaps hz)
    have hQ' : DifferentiableAt ℝ angularQ (z - 2) :=
      isClosedOneFormOn_angular.differentiableAt_right (hmaps hz)
    have hQd : HasFDerivAt (fun w ↦ angularQ (w - 2)) (fderiv ℝ angularQ (z - 2)) z := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        hQ'.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const 2)
    have hPd : HasFDerivAt (fun w ↦ angularP (w - 2)) (fderiv ℝ angularP (z - 2)) z := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        hP'.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const 2)
    rw [curl_apply, hQd.fderiv, hPd.fderiv]
    exact isClosedOneFormOn_angular.curl_eq_zero (hmaps hz)

/-- Positive non-vacuity witness on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`:
`shiftedAngularField` admits a real-analytic scalar potential `φ` on `Metric.ball 0 1` with
`HasGradientAt φ (shiftedAngularField x) x` and `gradient φ x = shiftedAngularField x`. -/
theorem exists_contDiffOn_gradient_eq_shiftedAngularField_ball :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ ω φ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        HasGradientAt φ (shiftedAngularField x) x) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        gradient φ x = shiftedAngularField x) := by
  have hsc : IsSimplyConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    have : ContractibleSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
        ⟨0, Metric.mem_ball_self zero_lt_one⟩
    SimplyConnectedSpace.ofContractible _
  obtain ⟨hcd, hcl⟩ := isClosedPlanarFieldOn_shiftedAngularField_ball
  obtain ⟨φ, hφ_cd, hφ_grad⟩ := exists_contDiffOn_gradient_eq_of_isSimplyConnected
    Metric.isOpen_ball hsc (by simp) hcd hcl
  exact ⟨φ, by simpa using hφ_cd, hφ_grad, fun x hx ↦ (hφ_grad x hx).gradient⟩

/-- The punctured-plane angular vector field `(-y / (x² + y²), x / (x² + y²))` on
`EuclideanSpace ℝ (Fin 2)`. -/
def angularField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  euclideanTwoComplexLIE.symm
    ⟨angularP (euclideanTwoComplexLIE x), angularQ (euclideanTwoComplexLIE x)⟩

private lemma angularField_eq (x : EuclideanSpace ℝ (Fin 2)) :
    angularField x = euclideanTwoComplexLIE.symm
      ((angularP (euclideanTwoComplexLIE x) : ℂ) +
        (angularQ (euclideanTwoComplexLIE x) : ℂ) * Complex.I) :=
  congrArg euclideanTwoComplexLIE.symm (Complex.mk_eq_add_mul_I _ _)

/-- `angularField` is `C^n` (for every `n : WithTop ℕ∞`) on `{0}ᶜ`. -/
theorem contDiffOn_angularField {n : WithTop ℕ∞} :
    ContDiffOn ℝ n angularField ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
  let e := euclideanTwoComplexLIE
  have hmaps : MapsTo e ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ({0}ᶜ : Set ℂ) := by
    intro x hx
    rw [mem_compl_singleton_iff] at hx ⊢
    intro heq
    exact hx (e.injective (by simpa using heq))
  have hP : ContDiffOn ℝ n (angularP ∘ e) ({0}ᶜ) :=
    contDiffOn_angularP.comp e.toContinuousLinearMap.contDiff.contDiffOn hmaps
  have hQ : ContDiffOn ℝ n (angularQ ∘ e) ({0}ᶜ) :=
    contDiffOn_angularQ.comp e.toContinuousLinearMap.contDiff.contDiffOn hmaps
  rw [show angularField = fun x ↦ e.symm ((angularP (e x) : ℂ) +
      (angularQ (e x) : ℂ) * Complex.I) from funext angularField_eq]
  exact e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hP).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hQ).mul contDiffOn_const))

/-- `angularField` is differentiably closed on `{0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))`. -/
theorem isClosedPlanarFieldOn_angularField :
    IsClosedPlanarFieldOn angularField ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
  let e := euclideanTwoComplexLIE
  rw [isClosedPlanarFieldOn_iff_isClosedOneFormOn]
  have him : e '' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) = ({0}ᶜ : Set ℂ) := by
    ext z
    simp only [mem_image, mem_compl_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ heq
      exact hx (e.injective (by simpa using heq))
    · intro hz
      refine ⟨e.symm z, fun h0 ↦ hz ?_, by simp⟩
      simpa using congrArg e h0
  have hP : (fun z ↦ angularField (e.symm z) 0) = angularP := by
    ext z; simp [angularField, e]
  have hQ : (fun z ↦ angularField (e.symm z) 1) = angularQ := by
    ext z; simp [angularField, e]
  rw [him, hP, hQ]
  exact isClosedOneFormOn_angular

/-- Negative non-vacuity witness on the punctured plane `{0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))`:
although `angularField` is smooth and closed on `{0}ᶜ`, it admits no gradient potential there,
showing simple connectivity cannot be dropped in
`exists_contDiffOn_gradient_eq_of_isSimplyConnected`. -/
theorem not_exists_hasGradientAt_angularField :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ∀ x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))), HasGradientAt φ (angularField x) x := by
  rintro ⟨φ, hφ⟩
  apply not_isExactOneFormOn_angular
  let e := euclideanTwoComplexLIE
  rw [isExactOneFormOn_iff]
  refine ⟨φ ∘ e.symm, ?_⟩
  rw [hasPlanarPotentialOn_iff]
  intro z hz
  have hx : e.symm z ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_compl_singleton_iff] at hz ⊢
    intro h0
    exact hz (by simpa using congrArg e h0)
  have hgrad := (hφ (e.symm z) hx).hasFDerivAt
  have hcomp : HasFDerivAt (φ ∘ e.symm)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (angularField (e.symm z))).comp
        (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) z :=
    hgrad.comp z e.symm.toContinuousLinearMap.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, oneForm_apply]
  simp [angularField, e, mul_comm]

/-- Negative closedness witness on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`:
the rotational field `(-x₁, x₀)` has constant curl `2 ≠ 0` and admits no gradient potential on
`Metric.ball 0 1`. -/
theorem not_exists_hasGradientAt_rotationalField_ball :
    let rot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ euclideanTwoComplexLIE.symm ⟨-x 1, x 0⟩
    (∀ x, planarVectorCurl rot x = 2) ∧
      ¬ IsClosedPlanarFieldOn rot (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ¬ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, HasGradientAt φ (rot x) x := by
  intro rot
  have hcurl : ∀ x, planarVectorCurl rot x = 2 := by
    intro x
    have h1 : (fun y ↦ rot y 1) = (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      ext y; simp [rot]
    have h0 : (fun y ↦ rot y 0) = -(EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      ext y; simp [rot]
    have hd1 : fderiv ℝ (fun y ↦ rot y 1) x =
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      rw [h1]
      exact (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.fderiv
    have hd0 : fderiv ℝ (fun y ↦ rot y 0) x =
        -(EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      rw [h0]
      exact (-(EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).hasFDerivAt.fderiv
    rw [planarVectorCurl_apply, hd1, hd0]
    simp only [neg_apply, EuclideanSpace.coe_proj, PiLp.single_apply, Fin.isValue]
    norm_num
  refine ⟨hcurl, fun hcl ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · have h0 := hcl.planarVectorCurl_eq_zero (Metric.mem_ball_self zero_lt_one)
    rw [hcurl 0] at h0
    norm_num at h0
  · have hdiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, DifferentiableAt ℝ rot x := by
      intro x _
      have hrot : rot = fun y : EuclideanSpace ℝ (Fin 2) ↦ euclideanTwoComplexLIE.symm
          (-(((EuclideanSpace.proj (1 : Fin 2) :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y : ℝ) : ℂ) +
            (((EuclideanSpace.proj (0 : Fin 2) :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y : ℝ) : ℂ) * Complex.I) := by
        funext y
        dsimp [rot]
        congr 1
        apply Complex.ext <;> simp
      rw [hrot]
      exact euclideanTwoComplexLIE.symm.toContinuousLinearMap.differentiableAt.comp x
        ((Complex.ofRealCLM.differentiableAt.comp x
            (EuclideanSpace.proj (1 : Fin 2) :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt).neg.add
          ((Complex.ofRealCLM.differentiableAt.comp x
            (EuclideanSpace.proj (0 : Fin 2) :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt).mul_const Complex.I))
    have hcl := IsClosedPlanarFieldOn.of_hasGradientAt Metric.isOpen_ball hφ hdiff
    have h0 := hcl.planarVectorCurl_eq_zero (Metric.mem_ball_self zero_lt_one)
    rw [hcurl 0] at h0
    norm_num at h0

end NonVacuityWitnesses

end PaperLib.PlanarGreen

end
