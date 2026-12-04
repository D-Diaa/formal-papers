module

public import PaperLib.Analysis.PDE.BenjaminOno.Evolution
public import PaperLib.Analysis.PDE.BenjaminOno.SolitonSobolev
public import TauCeti.Analysis.Sobolev.W1p.Multiplication

import PaperLib.Analysis.PDE.BenjaminOno.Profile
import PaperLib.Analysis.PDE.BenjaminOno.SolitonTransforms
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.Wkp.Translation
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Regularity, Flux Integration by Parts, Energy Solutions, and Soliton Solutions

This module establishes integration-by-parts identities for the Benjamin--Ono `L²(ℝ)` spatial flux
`pboFluxL2 V` on `H¹(ℝ)`, computes time derivatives of global and smoothly weighted `L²(ℝ)`
quadratic functionals along weak `H¹(ℝ)` solutions (`IsPBOH1Solution`), introduces the
energy-conserving weak `H¹(ℝ)` solution predicate `IsPBOH1EnergySolution`, and proves that the
explicit translating Benjamin--Ono soliton `Q_{a₀ + c t, c}` (`c > 0`) is both a strong `H³(ℝ)`
solution and an energy-conserving weak `H¹(ℝ)` solution for `V = 0`.

## Main declarations

* `BenjaminOno.integral_h1ValueL_sq_h1DerivL_eq_zero`,
  `BenjaminOno.inner_lpInftyMulL2_h1DerivL_eq`, `BenjaminOno.inner_pboFluxL2_h1DerivL_eq`:
  `H¹(ℝ)` cubic cancellation `∫ u² u' = 0`, potential integration by parts, and flux pairing
  `⟨F_V(u), u'⟩_{L²} = -(1 / 2) ∫ V' u²`.
* `BenjaminOno.IsPBOH1Solution.hasDerivAt_pboMass`,
  `BenjaminOno.IsPBOH1Solution.hasDerivAt_inner_contDiffSMulL`,
  `BenjaminOno.IsPBOH1Solution.hasDerivAt_half_integral_contDiffSMulL`: time derivatives of the
  global mass and weighted `L²(ℝ)` functionals `(1 / 2) ∫ ρ u²` along weak `H¹(ℝ)` solutions.
* `BenjaminOno.IsPBOH1EnergySolution`, `BenjaminOno.IsPBOStrongH3Solution.isPBOH1EnergySolution`,
  `BenjaminOno.isPBOH1EnergySolution_zero`: energy-conserving weak `H¹(ℝ)` solutions and strong
  `H³(ℝ)` inheritance.
* `BenjaminOno.solitonTravelWkp`, `BenjaminOno.solitonTravelH1`,
  `BenjaminOno.hasDerivAt_solitonTravelH1`, `BenjaminOno.isPBOStrongH3Solution_soliton`,
  `BenjaminOno.isPBOH1EnergySolution_soliton`: explicit nonzero traveling soliton solution in
  `H³(ℝ)` and `H¹(ℝ)` for `V = 0` and `c > 0`.
-/

public section
noncomputable section

namespace BenjaminOno

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real Topology

local instance instFactOneLeTwoReg : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Flux and Integration-by-Parts Identities on `H¹(ℝ)` -/

section FluxIBP

private lemma restrict_top_vol_reg :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma tendsto_atTop_atBot_of_hasCompactSupport {F : ℝ → ℝ}
    (hF : HasCompactSupport F) :
    Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0) := by
  obtain ⟨R, hR⟩ := hF.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hev_top : ∀ᶠ x : ℝ in atTop, F x = 0 := by
    refine eventually_atTop.mpr ⟨max R 0 + 1, fun x hx ↦ ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hball := hR hmem
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [le_max_right R 0])] at hball
    linarith [le_max_left R 0]
  have hev_bot : ∀ᶠ x : ℝ in atBot, F x = 0 := by
    refine eventually_atBot.mpr ⟨-(max R 0 + 1), fun x hx ↦ ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hball := hR hmem
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [le_max_right R 0])] at hball
    linarith [le_max_left R 0]
  exact ⟨tendsto_const_nhds.congr' (hev_top.mono fun _ h ↦ h.symm),
    tendsto_const_nhds.congr' (hev_bot.mono fun _ h ↦ h.symm)⟩

private lemma h1ValueL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (h1ValueL (W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ) : ℝ → ℝ) =ᵐ[volume]
      (φ : ℝ → ℝ) :=
  (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ).mono
    fun x hx ↦ by rw [coeFn_h1ValueL, hx]

private lemma h1DerivL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (h1DerivL (W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ) : ℝ → ℝ) =ᵐ[volume]
      deriv (φ : ℝ → ℝ) :=
  (W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ).mono
    fun x hx ↦ by rw [coeFn_h1DerivL, hx, gradient_eq_deriv']

/-- Cubic integration-by-parts cancellation `∫ x, u(x)² u'(x) = 0` for all `w ∈ H¹(ℝ)`. -/
theorem integral_h1ValueL_sq_h1DerivL_eq_zero (w : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, (h1ValueL w x) ^ 2 * h1DerivL w x = 0 := by
  have heq : (fun u : W1p (volume : Measure ℝ) ⊤ 2 ↦
      ∫ x : ℝ, (h1ValueL u x) ^ 2 * h1DerivL u x) =
      fun u ↦ inner ℝ (lpInftyMulL2 (h1ToLInftyL u) (h1ValueL u)) (h1DerivL u) := by
    ext u
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (h1ToLInftyL u) (h1ValueL u), h1ToLInftyL_ae_eq u]
      with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  change (fun u : W1p (volume : Measure ℝ) ⊤ 2 ↦
    ∫ x : ℝ, (h1ValueL u x) ^ 2 * h1DerivL u x) w = 0
  rw [heq]
  have hcont : Continuous (fun u : W1p (volume : Measure ℝ) ⊤ 2 ↦
      inner ℝ (lpInftyMulL2 (h1ToLInftyL u) (h1ValueL u)) (h1DerivL u)) :=
    (lpInftyMulL2.isBoundedBilinearMap.continuous.comp
      (h1ToLInftyL.continuous.prodMk h1ValueL.continuous)).inner h1DerivL.continuous
  have hd := W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℝ))
    (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
  refine congrFun (hcont.ext_on hd continuous_const ?_) w
  rintro _ ⟨φ, rfl⟩
  dsimp only
  set wφ := W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ
  have hlhs : inner ℝ (lpInftyMulL2 (h1ToLInftyL wφ) (h1ValueL wφ)) (h1DerivL wφ) =
      ∫ x : ℝ, (φ x) ^ 2 * deriv (φ : ℝ → ℝ) x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (h1ToLInftyL wφ) (h1ValueL wφ), h1ToLInftyL_ae_eq wφ,
      h1ValueL_ofTestFunction_ae φ, h1DerivL_ofTestFunction_ae φ] with x h1 h2 h3 h4
    rw [RCLike.inner_apply, conj_trivial, h1, h2, h3, h4]; ring
  rw [hlhs]
  let F : ℝ → ℝ := fun x ↦ (1 / 3 : ℝ) * (φ x) ^ 3
  have hF_diff : ∀ x : ℝ, HasDerivAt F ((φ x) ^ 2 * deriv (φ : ℝ → ℝ) x) x := fun x ↦ by
    have hφ := (φ.contDiff.differentiable (by simp) x).hasDerivAt
    refine ((hφ.fun_pow 3).const_mul (1 / 3 : ℝ)).congr_deriv ?_
    ring
  have hF_supp : HasCompactSupport F :=
    (φ.hasCompactSupport.comp_left (zero_pow (by decide : 3 ≠ 0))).comp_left
      (mul_zero (1 / 3 : ℝ))
  have hF_lim := tendsto_atTop_atBot_of_hasCompactSupport hF_supp
  have hInt : Integrable (fun x : ℝ ↦ (φ x) ^ 2 * deriv (φ : ℝ → ℝ) x) volume := by
    have hcont_g : Continuous (fun x : ℝ ↦ (φ x) ^ 2 * deriv (φ : ℝ → ℝ) x) :=
      (φ.contDiff.continuous.pow 2).mul (φ.contDiff.continuous_deriv (by simp))
    have hsupp_g : HasCompactSupport (fun x : ℝ ↦ (φ x) ^ 2 * deriv (φ : ℝ → ℝ) x) :=
      (φ.hasCompactSupport.comp_left (zero_pow (by decide : 2 ≠ 0))).mul_right
    exact hcont_g.integrable_of_hasCompactSupport hsupp_g
  exact (integral_of_hasDerivAt_of_tendsto hF_diff hInt hF_lim.2 hF_lim.1).trans (sub_zero 0)

/-- Integration by parts with a bounded `C¹` potential `V`:
`⟨V u, u'⟩_{L²} = -(1 / 2) ⟨V' u, u⟩_{L²}` for all `u ∈ H¹(ℝ)`. -/
theorem inner_lpInftyMulL2_h1DerivL_eq {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_lp : MemLp V ∞ (volume : Measure ℝ))
    (hdV_lp : MemLp (deriv V) ∞ (volume : Measure ℝ))
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (lpInftyMulL2 (hV_lp.toLp V) (h1ValueL u)) (h1DerivL u) =
      -(1 / 2 : ℝ) *
        inner ℝ (lpInftyMulL2 (hdV_lp.toLp (deriv V)) (h1ValueL u)) (h1ValueL u) := by
  have hlhs_cont : Continuous (fun w : W1p (volume : Measure ℝ) ⊤ 2 ↦
      inner ℝ (lpInftyMulL2 (hV_lp.toLp V) (h1ValueL w)) (h1DerivL w)) :=
    ((lpInftyMulL2 (hV_lp.toLp V)).continuous.comp h1ValueL.continuous).inner h1DerivL.continuous
  have hrhs_cont : Continuous (fun w : W1p (volume : Measure ℝ) ⊤ 2 ↦
      -(1 / 2 : ℝ) *
        inner ℝ (lpInftyMulL2 (hdV_lp.toLp (deriv V)) (h1ValueL w)) (h1ValueL w)) :=
    continuous_const.mul
      (((lpInftyMulL2 (hdV_lp.toLp (deriv V))).continuous.comp h1ValueL.continuous).inner
        h1ValueL.continuous)
  have hd := W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℝ))
    (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
  refine congrFun (hlhs_cont.ext_on hd hrhs_cont ?_) u
  rintro _ ⟨φ, rfl⟩
  dsimp only
  set wφ := W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ
  have hlhs : inner ℝ (lpInftyMulL2 (hV_lp.toLp V) (h1ValueL wφ)) (h1DerivL wφ) =
      ∫ x : ℝ, V x * φ x * deriv (φ : ℝ → ℝ) x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (hV_lp.toLp V) (h1ValueL wφ), hV_lp.coeFn_toLp,
      h1ValueL_ofTestFunction_ae φ, h1DerivL_ofTestFunction_ae φ] with x h1 h2 h3 h4
    rw [RCLike.inner_apply, conj_trivial, h1, h2, h3, h4]; ring
  have hrhs : inner ℝ (lpInftyMulL2 (hdV_lp.toLp (deriv V)) (h1ValueL wφ)) (h1ValueL wφ) =
      ∫ x : ℝ, deriv V x * (φ x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (hdV_lp.toLp (deriv V)) (h1ValueL wφ), hdV_lp.coeFn_toLp,
      h1ValueL_ofTestFunction_ae φ] with x h1 h2 h3
    rw [RCLike.inner_apply, conj_trivial, h1, h2, h3]; ring
  rw [hlhs, hrhs]
  let G : ℝ → ℝ := fun x ↦ V x * (φ x) ^ 2
  let g1 : ℝ → ℝ := fun x ↦ deriv V x * (φ x) ^ 2
  let g2 : ℝ → ℝ := fun x ↦ 2 * (V x * φ x * deriv (φ : ℝ → ℝ) x)
  have hG_diff : ∀ x : ℝ, HasDerivAt G (g1 x + g2 x) x := fun x ↦ by
    have hVx := (hV.differentiable one_ne_zero x).hasDerivAt
    have hφx := (φ.contDiff.differentiable (by simp) x).hasDerivAt
    refine (hVx.fun_mul (hφx.fun_pow 2)).congr_deriv ?_
    dsimp only [g1, g2]
    ring
  have hφ2_supp : HasCompactSupport (fun x : ℝ ↦ (φ x) ^ 2) :=
    φ.hasCompactSupport.comp_left (zero_pow (by decide : 2 ≠ 0))
  have hG_lim := tendsto_atTop_atBot_of_hasCompactSupport (hφ2_supp.mul_left (f := V))
  have hg1_int : Integrable g1 volume :=
    ((hV.continuous_deriv le_rfl).mul
      (φ.contDiff.continuous.pow 2)).integrable_of_hasCompactSupport
      (hφ2_supp.mul_left (f := deriv V))
  have hg2_int : Integrable g2 volume :=
    (((hV.continuous.mul φ.contDiff.continuous).mul
      (φ.contDiff.continuous_deriv (by simp))).const_mul 2).integrable_of_hasCompactSupport
      (((φ.hasCompactSupport.mul_left (f := V)).mul_right).comp_left (mul_zero 2))
  have hzero := integral_of_hasDerivAt_of_tendsto hG_diff (hg1_int.add hg2_int) hG_lim.2 hG_lim.1
  rw [integral_add hg1_int hg2_int, sub_self] at hzero
  have hg2_eq : ∫ x : ℝ, g2 x = 2 * ∫ x : ℝ, V x * φ x * deriv (φ : ℝ → ℝ) x := by
    dsimp only [g2]; rw [integral_const_mul]
  rw [hg2_eq] at hzero
  dsimp only [g1] at hzero
  linarith

/-- Spatial flux pairing identity `⟨pboFluxL2 V u, u'⟩_{L²} = -(1 / 2) ∫ V' u²` for all
`u ∈ H¹(ℝ)` and bounded `C¹` potential `V` with `V' ∈ L^∞(ℝ)`. -/
theorem inner_pboFluxL2_h1DerivL_eq {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hV_lp : MemLp V ∞ (volume : Measure ℝ))
    (hdV_lp : MemLp (deriv V) ∞ (volume : Measure ℝ))
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (pboFluxL2 V u) (h1DerivL u) =
      -(1 / 2 : ℝ) * ∫ x : ℝ, deriv V x * (h1ValueL u x) ^ 2 := by
  rw [pboFluxL2_of_memLp hV_lp u, inner_sub_left, inner_add_left, inner_smul_left,
    inner_fracDerivOne1D_h1DerivL_self u, zero_add,
    inner_lpInftyMulL2_h1DerivL_eq hV hV_lp hdV_lp u]
  have hcub : inner ℝ (lpInftyMulL2 (h1ToLInftyL u) (h1ValueL u)) (h1DerivL u) = 0 := by
    rw [L2.inner_def, ← integral_h1ValueL_sq_h1DerivL_eq_zero u]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (h1ToLInftyL u) (h1ValueL u), h1ToLInftyL_ae_eq u]
      with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  have hpot : inner ℝ (lpInftyMulL2 (hdV_lp.toLp (deriv V)) (h1ValueL u)) (h1ValueL u) =
      ∫ x : ℝ, deriv V x * (h1ValueL u x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (hdV_lp.toLp (deriv V)) (h1ValueL u), hdV_lp.coeFn_toLp]
      with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  rw [hcub, hpot]
  ring

end FluxIBP

/-! ### 2. Time Derivatives of Quadratic Functionals Along `IsPBOH1Solution` -/

section WeightedMass

private lemma hasDerivAt_of_sub_eq_integral {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {t D : ℝ}
    (hg_cont : ContinuousAt (fun p : ℝ × ℝ ↦ g p.1 p.2) (t, t))
    (hg_int : ∀ s : ℝ, IntervalIntegrable (fun r ↦ g r s) volume t s)
    (hsub : ∀ s : ℝ, f s - f t = ∫ r in t..s, g r s)
    (hD : g t t = D) :
    HasDerivAt f D t := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hmet : ContinuousAt (fun p : ℝ × ℝ ↦ g p.1 p.2) (t, t) := hg_cont
  rw [Metric.continuousAt_iff] at hmet
  obtain ⟨δ, hδ, hδ_le⟩ := hmet ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {s} hs ↦ ?_⟩
  have hst_dist : |s - t| < δ := by simpa [Real.dist_eq] using hs
  have hint_const : (s - t) * D = ∫ _ in t..s, D := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have h_int_D : IntervalIntegrable (fun _ : ℝ ↦ D) volume t s := intervalIntegrable_const
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hsub s, hint_const,
    ← intervalIntegral.integral_sub (hg_int s) h_int_D]
  have hle : ‖∫ r in t..s, (g r s - D)‖ ≤ ε * |s - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
    have hr' := Set.uIoc_subset_uIcc hr
    have hr_dist : |r - t| ≤ |s - t| := by
      rcases le_total t s with hts | hst
      · rw [Set.uIcc_of_le hts] at hr'
        rw [abs_of_nonneg (sub_nonneg.mpr hr'.1), abs_of_nonneg (sub_nonneg.mpr hts)]
        linarith [hr'.2]
      · rw [Set.uIcc_of_ge hst] at hr'
        rw [abs_of_nonpos (sub_nonpos.mpr hr'.2), abs_of_nonpos (sub_nonpos.mpr hst)]
        linarith [hr'.1]
    have hp_dist : dist (r, s) (t, t) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hr_dist.trans_lt hst_dist, hst_dist⟩
    have hlt := hδ_le hp_dist
    rw [Real.dist_eq, hD] at hlt
    exact hlt.le
  simpa [Real.norm_eq_abs] using hle

/-- Time derivative of the global `L²(ℝ)` mass `s ↦ pboMass (h1ValueL (u s))` along a weak
`H¹(ℝ)` solution `u` with `V ∈ C¹(ℝ) ∩ L^∞(ℝ)` and `V' ∈ L^∞(ℝ)`. -/
theorem IsPBOH1Solution.hasDerivAt_pboMass {V : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsPBOH1Solution V u₀ u) (hV : ContDiff ℝ 1 V)
    (hV_lp : MemLp V ∞ (volume : Measure ℝ))
    (hdV_lp : MemLp (deriv V) ∞ (volume : Measure ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ pboMass (h1ValueL (u s)))
      ((1 / 2 : ℝ) * ∫ x : ℝ, deriv V x * (h1ValueL (u t) x) ^ 2) t := by
  let g : ℝ → ℝ → ℝ := fun r s ↦ -(1 / 2 : ℝ) * inner ℝ (pboFluxL2 V (u r)) (h1DerivL (u s + u t))
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) := by
    refine continuous_const.mul ?_
    have h1 : Continuous (fun p : ℝ × ℝ ↦ pboFluxL2 V (u p.1)) :=
      ((continuous_pboFluxL2 V).comp hu.continuous).comp continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ ↦ h1DerivL (u p.2 + u t)) :=
      (h1DerivL.continuous.comp (hu.continuous.add continuous_const)).comp continuous_snd
    exact Continuous.inner (𝕜 := ℝ) h1 h2
  have hg_int : ∀ s : ℝ, IntervalIntegrable (fun r ↦ g r s) volume t s := fun s ↦
    (hg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable t s
  have hsub : ∀ s : ℝ, pboMass (h1ValueL (u s)) - pboMass (h1ValueL (u t)) =
      ∫ r in t..s, g r s := fun s ↦ by
    let ψ := u s + u t
    have hpol : pboMass (h1ValueL (u s)) - pboMass (h1ValueL (u t)) =
        (1 / 2 : ℝ) * (inner ℝ (h1ValueL (u s)) (h1ValueL ψ) -
          inner ℝ (h1ValueL (u t)) (h1ValueL ψ)) := by
      simp only [pboMass_apply, ψ, map_add, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_comm (h1ValueL (u t)) (h1ValueL (u s))]
      ring
    have hderiv_ψ : ∀ r : ℝ, HasDerivAt (fun τ ↦ inner ℝ (h1ValueL (u τ)) (h1ValueL ψ))
        (-inner ℝ (pboFluxL2 V (u r)) (h1DerivL ψ)) r := fun r ↦
      hu.hasDerivAt_inner_h1ValueL hV_lp ψ r
    have hint_ψ : IntervalIntegrable (fun r : ℝ ↦ -inner ℝ (pboFluxL2 V (u r)) (h1DerivL ψ))
        volume t s :=
      ((((continuous_pboFluxL2 V).comp hu.continuous).inner
        continuous_const).neg).intervalIntegrable t s
    rw [hpol, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv_ψ r) hint_ψ,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [g, ψ]; ring
  have hD : g t t = (1 / 2 : ℝ) * ∫ x : ℝ, deriv V x * (h1ValueL (u t) x) ^ 2 := by
    dsimp only [g]
    rw [map_add, inner_add_right, inner_pboFluxL2_h1DerivL_eq hV hV_lp hdV_lp (u t)]
    ring
  exact hasDerivAt_of_sub_eq_integral hg_cont.continuousAt hg_int hsub hD

/-- Time derivative of the smoothly weighted `L²(ℝ)` inner product
`s ↦ ⟨u(s), ρ u(s)⟩_{L²}` along a weak `H¹(ℝ)` solution `u` with `V ∈ L^∞(ℝ)`. -/
theorem IsPBOH1Solution.hasDerivAt_inner_contDiffSMulL {V : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsPBOH1Solution V u₀ u) (hV_lp : MemLp V ∞ (volume : Measure ℝ))
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) {M : ℝ} (hM : 0 ≤ M)
    (hρM : ∀ x : ℝ, |ρ x| ≤ M) (hgradM : ∀ x : ℝ, ‖_root_.gradient ρ x‖ ≤ M) (t : ℝ) :
    HasDerivAt
      (fun s ↦ inner ℝ (h1ValueL (u s))
        (h1ValueL (W1p.contDiffSMulL ρ hρ hM (fun x _ ↦ hρM x) (fun x _ ↦ hgradM x) (u s))))
      (-2 * inner ℝ (pboFluxL2 V (u t))
        (h1DerivL (W1p.contDiffSMulL ρ hρ hM (fun x _ ↦ hρM x) (fun x _ ↦ hgradM x) (u t))))
      t := by
  let T : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2 :=
    W1p.contDiffSMulL ρ hρ hM (fun x _ ↦ hρM x) (fun x _ ↦ hgradM x)
  have hT_symm : ∀ w₁ w₂ : W1p (volume : Measure ℝ) ⊤ 2,
      inner ℝ (h1ValueL w₁) (h1ValueL (T w₂)) = inner ℝ (h1ValueL w₂) (h1ValueL (T w₁)) := by
    intro w₁ w₂
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    have hae1 := (W1p.value_contDiffSMul_ae (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ))
      (p := (2 : ℝ≥0∞)) hρ hM (fun x _ ↦ hρM x) (fun x _ ↦ hgradM x) w₂).filter_mono
      (ae_mono restrict_top_vol_reg.ge)
    have hae2 := (W1p.value_contDiffSMul_ae (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ))
      (p := (2 : ℝ≥0∞)) hρ hM (fun x _ ↦ hρM x) (fun x _ ↦ hgradM x) w₁).filter_mono
      (ae_mono restrict_top_vol_reg.ge)
    filter_upwards [hae1, hae2] with x hx2 hx1
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, coeFn_h1ValueL (T w₂),
      coeFn_h1ValueL (T w₁), W1p.contDiffSMulL_apply, W1p.contDiffSMulL_apply, hx2, hx1,
      coeFn_h1ValueL w₁, coeFn_h1ValueL w₂, smul_eq_mul, smul_eq_mul]
    ring
  let g : ℝ → ℝ → ℝ := fun r s ↦ -inner ℝ (pboFluxL2 V (u r)) (h1DerivL (T (u s + u t)))
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) :=
    ((((continuous_pboFluxL2 V).comp hu.continuous).comp continuous_fst).inner
      (((h1DerivL.comp T).continuous.comp
        (hu.continuous.add continuous_const)).comp continuous_snd)).neg
  have hg_int : ∀ s : ℝ, IntervalIntegrable (fun r ↦ g r s) volume t s := fun s ↦
    (hg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable t s
  have hsub : ∀ s : ℝ,
      inner ℝ (h1ValueL (u s)) (h1ValueL (T (u s))) -
        inner ℝ (h1ValueL (u t)) (h1ValueL (T (u t))) =
      ∫ r in t..s, g r s := fun s ↦ by
    let ψ := T (u s + u t)
    have hpol : inner ℝ (h1ValueL (u s)) (h1ValueL (T (u s))) -
          inner ℝ (h1ValueL (u t)) (h1ValueL (T (u t))) =
        inner ℝ (h1ValueL (u s)) (h1ValueL ψ) - inner ℝ (h1ValueL (u t)) (h1ValueL ψ) := by
      simp only [ψ, map_add, inner_add_right]
      linarith [hT_symm (u s) (u t)]
    have hderiv_ψ : ∀ r : ℝ, HasDerivAt (fun τ ↦ inner ℝ (h1ValueL (u τ)) (h1ValueL ψ))
        (-inner ℝ (pboFluxL2 V (u r)) (h1DerivL ψ)) r := fun r ↦
      hu.hasDerivAt_inner_h1ValueL hV_lp ψ r
    have hint_ψ : IntervalIntegrable (fun r : ℝ ↦ -inner ℝ (pboFluxL2 V (u r)) (h1DerivL ψ))
        volume t s :=
      ((((continuous_pboFluxL2 V).comp hu.continuous).inner
        continuous_const).neg).intervalIntegrable t s
    rw [hpol, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv_ψ r) hint_ψ]
  have hD : g t t = -2 * inner ℝ (pboFluxL2 V (u t)) (h1DerivL (T (u t))) := by
    dsimp only [g]
    rw [map_add, map_add, inner_add_right]
    ring
  exact hasDerivAt_of_sub_eq_integral hg_cont.continuousAt hg_int hsub hD

/-- Time derivative of the smoothly weighted half-mass integral
`s ↦ (1 / 2) ∫ x, ρ(x) u(s, x)²` along a weak `H¹(ℝ)` solution `u` with `V ∈ L^∞(ℝ)`. -/
theorem IsPBOH1Solution.hasDerivAt_half_integral_contDiffSMulL {V : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsPBOH1Solution V u₀ u) (hV_lp : MemLp V ∞ (volume : Measure ℝ))
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) {M : ℝ} (hM : 0 ≤ M)
    (hρM : ∀ x : ℝ, |ρ x| ≤ M) (hgradM : ∀ x : ℝ, ‖_root_.gradient ρ x‖ ≤ M) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ x : ℝ, ρ x * (h1ValueL (u s) x) ^ 2)
      (-inner ℝ (pboFluxL2 V (u t))
        (h1DerivL (W1p.contDiffSMulL ρ hρ hM (fun x _ ↦ hρM x) (fun x _ ↦ hgradM x) (u t))))
      t := by
  let T : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2 :=
    W1p.contDiffSMulL ρ hρ hM (fun x _ ↦ hρM x) (fun x _ ↦ hgradM x)
  have heq : (fun s ↦ (1 / 2 : ℝ) * ∫ x : ℝ, ρ x * (h1ValueL (u s) x) ^ 2) =
      fun s ↦ (1 / 2 : ℝ) * inner ℝ (h1ValueL (u s)) (h1ValueL (T (u s))) := by
    ext s
    congr 1
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hae := (W1p.value_contDiffSMul_ae (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ))
      (p := (2 : ℝ≥0∞)) hρ hM (fun x _ ↦ hρM x) (fun x _ ↦ hgradM x) (u s)).filter_mono
      (ae_mono restrict_top_vol_reg.ge)
    filter_upwards [hae] with x hx
    rw [RCLike.inner_apply, conj_trivial, coeFn_h1ValueL (T (u s)), W1p.contDiffSMulL_apply, hx,
      coeFn_h1ValueL (u s), smul_eq_mul]
    ring
  rw [heq]
  exact ((hu.hasDerivAt_inner_contDiffSMulL hV_lp ρ hρ hM hρM hgradM t).const_mul
    (1 / 2 : ℝ)).congr_deriv (by ring)

end WeightedMass

/-! ### 3. Energy-Conserving Weak `H¹(ℝ)` Solutions -/

section EnergySolution

/-- Energy-conserving weak `H¹(ℝ)` solution of the perturbed Benjamin--Ono equation: a
distributional `H¹(ℝ)` solution `u` whose `H^{1/2}(ℝ)` energy `pboEnergy V` stays equal to its
initial value at all times `t ∈ ℝ`. -/
def IsPBOH1EnergySolution (V : ℝ → ℝ) (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) : Prop :=
  IsPBOH1Solution V u₀ u ∧
    ∀ t : ℝ,
      pboEnergy V (W1p.toRealFracSobolev (by norm_num) (by norm_num) (u t)) =
        pboEnergy V (W1p.toRealFracSobolev (by norm_num) (by norm_num) u₀)

/-- Definitional unfolding of `BenjaminOno.IsPBOH1EnergySolution`. -/
theorem isPBOH1EnergySolution_def (V : ℝ → ℝ) (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) :
    IsPBOH1EnergySolution V u₀ u =
      (IsPBOH1Solution V u₀ u ∧
        ∀ t : ℝ,
          pboEnergy V (W1p.toRealFracSobolev (by norm_num) (by norm_num) (u t)) =
            pboEnergy V (W1p.toRealFracSobolev (by norm_num) (by norm_num) u₀)) := by rfl

@[simp, grind =]
theorem isPBOH1EnergySolution_iff {V : ℝ → ℝ} {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} :
    IsPBOH1EnergySolution V u₀ u ↔
      IsPBOH1Solution V u₀ u ∧
        ∀ t : ℝ,
          pboEnergy V (W1p.toRealFracSobolev (by norm_num) (by norm_num) (u t)) =
            pboEnergy V (W1p.toRealFracSobolev (by norm_num) (by norm_num) u₀) := by rfl

/-- Underlying weak `H¹(ℝ)` solution of an energy-conserving weak `H¹(ℝ)` solution. -/
theorem IsPBOH1EnergySolution.isPBOH1Solution {V : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsPBOH1EnergySolution V u₀ u) : IsPBOH1Solution V u₀ u := hu.1

/-- Energy conservation `pboEnergy V (u t) = pboEnergy V u₀` for an energy-conserving weak
`H¹(ℝ)` solution. -/
theorem IsPBOH1EnergySolution.pboEnergy_eq_init {V : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsPBOH1EnergySolution V u₀ u) (t : ℝ) :
    pboEnergy V (W1p.toRealFracSobolev (by norm_num) (by norm_num) (u t)) =
      pboEnergy V (W1p.toRealFracSobolev (by norm_num) (by norm_num) u₀) := hu.2 t

/-- Zero function witness for `IsPBOH1EnergySolution`. -/
theorem isPBOH1EnergySolution_zero (V : ℝ → ℝ) :
    IsPBOH1EnergySolution V 0 (fun _ ↦ 0) :=
  ⟨isPBOH1Solution_zero V, fun _ ↦ rfl⟩

/-- Every strong `H³(ℝ)` solution of the perturbed Benjamin--Ono equation projects via
`Wkp.firstOrder 2` to an energy-conserving weak `H¹(ℝ)` solution. -/
theorem IsPBOStrongH3Solution.isPBOH1EnergySolution {V : ℝ → ℝ}
    {v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} (hv : IsPBOStrongH3Solution V v)
    (hV : ContDiff ℝ 1 V) (hV_bdd : ∃ M : ℝ, ∀ x : ℝ, |V x| ≤ M)
    (hdV_bdd : ∃ M' : ℝ, ∀ x : ℝ, |deriv V x| ≤ M') :
    IsPBOH1EnergySolution V (Wkp.firstOrder 2 (v 0)) (fun t ↦ Wkp.firstOrder 2 (v t)) :=
  ⟨hv.isPBOH1Solution hV hV_bdd hdV_bdd, hv.pboEnergy_eq_init hV hV_bdd hdV_bdd⟩

end EnergySolution

/-! ### 4. Explicit Nonzero Traveling Soliton Solution (`V = 0`, `c > 0`) -/

section SolitonSolution

/-- Traveling Benjamin--Ono soliton curve `t ↦ Q_{a₀ + c t, c}` in `W^{k,2}(ℝ)`. -/
def solitonTravelWkp (k : ℕ) (a₀ c t : ℝ) : Wkp (volume : Measure ℝ) ⊤ 2 k :=
  solitonWkp k (a₀ + c * t) c

/-- Definitional formula for `BenjaminOno.solitonTravelWkp`. -/
theorem solitonTravelWkp_def (k : ℕ) (a₀ c : ℝ) :
    solitonTravelWkp k a₀ c = fun t : ℝ ↦ solitonWkp k (a₀ + c * t) c := by rfl

@[simp, grind =]
theorem solitonTravelWkp_apply (k : ℕ) (a₀ c t : ℝ) :
    solitonTravelWkp k a₀ c t = solitonWkp k (a₀ + c * t) c := by rfl

/-- Traveling Benjamin--Ono soliton curve `t ↦ Q_{a₀ + c t, c}` in `H¹(ℝ)`. -/
def solitonTravelH1 (a₀ c t : ℝ) : W1p (volume : Measure ℝ) ⊤ 2 :=
  solitonH1 (a₀ + c * t) c

/-- Definitional formula for `BenjaminOno.solitonTravelH1`. -/
theorem solitonTravelH1_def (a₀ c : ℝ) :
    solitonTravelH1 a₀ c = fun t : ℝ ↦ solitonH1 (a₀ + c * t) c := by rfl

@[simp, grind =]
theorem solitonTravelH1_apply (a₀ c t : ℝ) :
    solitonTravelH1 a₀ c t = solitonH1 (a₀ + c * t) c := by rfl

/-- Nonvanishing of the traveling soliton `solitonTravelH1 a₀ c t ≠ 0` for `c > 0`. -/
theorem solitonTravelH1_ne_zero {c : ℝ} (hc : 0 < c) (a₀ t : ℝ) :
    solitonTravelH1 a₀ c t ≠ 0 := by
  intro h0
  have hae : (scaledSoliton (a₀ + c * t) c : ℝ → ℝ) =ᵐ[volume] 0 :=
    (h1ValueL_solitonH1_ae hc (a₀ + c * t)).symm.trans <| by
      rw [solitonTravelH1_apply] at h0
      rw [h0, map_zero]
      exact Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)
  have hI := integral_scaledSoliton_sq hc (a₀ + c * t)
  have hzero : ∫ x : ℝ, (scaledSoliton (a₀ + c * t) c x) ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, Pi.zero_apply, zero_pow two_ne_zero]
  have hpos : 0 < 8 * Real.pi * c := by positivity
  linarith

private lemma hasDerivAt_deriv_solitonProfile (x : ℝ) :
    HasDerivAt (deriv solitonProfile) (8 * (3 * x ^ 2 - 1) / (1 + x ^ 2) ^ 3) x := by
  have heq : deriv solitonProfile = fun y : ℝ ↦ -8 * y / (1 + y ^ 2) ^ 2 :=
    funext deriv_solitonProfile
  rw [heq]
  have hnum : HasDerivAt (fun y : ℝ ↦ -8 * y) (-8) x := by
    simpa using (hasDerivAt_id' x).const_mul (-8 : ℝ)
  have hden1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).fun_pow 2)
  have hden := hden1.fun_pow 2
  have hden_pos : (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  have hdiv := hnum.fun_div hden hden_pos
  refine hdiv.congr_deriv ?_
  have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp [hpos]
  ring

private lemma hasDerivAt_deriv_deriv_solitonProfile (x : ℝ) :
    HasDerivAt (deriv (deriv solitonProfile)) (96 * x * (1 - x ^ 2) / (1 + x ^ 2) ^ 4) x := by
  have heq : deriv (deriv solitonProfile) = fun y : ℝ ↦ 8 * (3 * y ^ 2 - 1) / (1 + y ^ 2) ^ 3 :=
    funext fun y ↦ (hasDerivAt_deriv_solitonProfile y).deriv
  rw [heq]
  have hnum : HasDerivAt (fun y : ℝ ↦ 8 * (3 * y ^ 2 - 1)) (48 * x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2 - 1) (6 * x) x := by
      convert (((hasDerivAt_id' x).fun_pow 2).const_mul (3 : ℝ)).sub_const (1 : ℝ) using 1
      ring
    convert h1.const_mul (8 : ℝ) using 1; ring
  have hden1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).fun_pow 2)
  have hden := hden1.fun_pow 3
  have hden_pos : (1 + x ^ 2) ^ 3 ≠ 0 := by positivity
  have hdiv := hnum.fun_div hden hden_pos
  refine hdiv.congr_deriv ?_
  have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp [hpos]
  ring

private lemma abs_deriv_deriv_solitonProfile_le (x : ℝ) :
    |deriv (deriv solitonProfile) x| ≤ 24 * (1 + x ^ 2)⁻¹ := by
  rw [(hasDerivAt_deriv_solitonProfile x).deriv, abs_div, abs_mul,
    show |(8 : ℝ)| = 8 by norm_num, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 3)]
  have hnum : |3 * x ^ 2 - 1| ≤ 3 * (1 + x ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  calc 8 * |3 * x ^ 2 - 1| / (1 + x ^ 2) ^ 3
      ≤ 8 * (3 * (1 + x ^ 2)) / (1 + x ^ 2) ^ 3 := by gcongr
    _ = 24 / (1 + x ^ 2) ^ 2 := by field_simp [hpos.ne']; ring
    _ ≤ 24 * (1 + x ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, mul_le_mul_iff_right₀ (by positivity)]
        rw [inv_le_inv₀ (by positivity) hpos]
        nlinarith [sq_nonneg x]

private lemma abs_deriv_deriv_deriv_solitonProfile_le (x : ℝ) :
    |deriv (deriv (deriv solitonProfile)) x| ≤ 48 * (1 + x ^ 2)⁻¹ := by
  rw [(hasDerivAt_deriv_deriv_solitonProfile x).deriv, abs_div, abs_mul, abs_mul,
    show |(96 : ℝ)| = 96 by norm_num, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 4)]
  have hx1 : 2 * |x| ≤ 1 + x ^ 2 := by
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hx2 : |1 - x ^ 2| ≤ 1 + x ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x]
  have hnum : 96 * |x| * |1 - x ^ 2| ≤ 48 * (1 + x ^ 2) ^ 2 := by
    nlinarith [mul_le_mul hx1 hx2 (abs_nonneg _) (by positivity : 0 ≤ 1 + x ^ 2)]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  calc 96 * |x| * |1 - x ^ 2| / (1 + x ^ 2) ^ 4
      ≤ 48 * (1 + x ^ 2) ^ 2 / (1 + x ^ 2) ^ 4 := by gcongr
    _ = 48 / (1 + x ^ 2) ^ 2 := by field_simp [hpos.ne']
    _ ≤ 48 * (1 + x ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, mul_le_mul_iff_right₀ (by positivity)]
        rw [inv_le_inv₀ (by positivity) hpos]
        nlinarith [sq_nonneg x]

private lemma deriv_deriv_scaledSoliton (a c x : ℝ) :
    deriv (deriv (scaledSoliton a c)) x = c ^ 3 * deriv (deriv solitonProfile) (c * (x - a)) := by
  have heq : deriv (scaledSoliton a c) = fun y ↦ c ^ 2 * deriv solitonProfile (c * (y - a)) :=
    funext fun y ↦ (hasDerivAt_scaledSoliton a c y).deriv
  rw [heq]
  have hin : HasDerivAt (fun y : ℝ ↦ c * (y - a)) c x := by
    simpa using ((hasDerivAt_id' x).sub_const a).const_mul c
  have hcomp := ((hasDerivAt_deriv_solitonProfile (c * (x - a))).comp x hin).const_mul (c ^ 2)
  change HasDerivAt (fun y : ℝ ↦ c ^ 2 * deriv solitonProfile (c * (y - a))) _ x at hcomp
  rw [hcomp.deriv, (hasDerivAt_deriv_solitonProfile (c * (x - a))).deriv]
  ring

private lemma deriv_deriv_deriv_scaledSoliton (a c x : ℝ) :
    deriv (deriv (deriv (scaledSoliton a c))) x =
      c ^ 4 * deriv (deriv (deriv solitonProfile)) (c * (x - a)) := by
  have heq : deriv (deriv (scaledSoliton a c)) =
      fun y ↦ c ^ 3 * deriv (deriv solitonProfile) (c * (y - a)) :=
    funext (deriv_deriv_scaledSoliton a c)
  rw [heq]
  have hin : HasDerivAt (fun y : ℝ ↦ c * (y - a)) c x := by
    simpa using ((hasDerivAt_id' x).sub_const a).const_mul c
  have hcomp := ((hasDerivAt_deriv_deriv_solitonProfile (c * (x - a))).comp x hin).const_mul
    (c ^ 3)
  change HasDerivAt (fun y : ℝ ↦ c ^ 3 * deriv (deriv solitonProfile) (c * (y - a))) _ x at hcomp
  rw [hcomp.deriv, (hasDerivAt_deriv_deriv_solitonProfile (c * (x - a))).deriv]
  ring

private lemma memLp_deriv_deriv_scaledSoliton_two {c : ℝ} (hc : 0 < c) (a : ℝ) :
    MemLp (deriv (deriv (scaledSoliton a c))) 2 (volume : Measure ℝ) := by
  have heq : deriv (deriv (scaledSoliton a c)) =
      fun x ↦ c ^ 3 * (8 * (3 * (c * (x - a)) ^ 2 - 1) / (1 + (c * (x - a)) ^ 2) ^ 3) := by
    ext x
    rw [deriv_deriv_scaledSoliton, (hasDerivAt_deriv_solitonProfile _).deriv]
  have hcont : Continuous (deriv (deriv (scaledSoliton a c))) := by
    rw [heq]
    refine continuous_const.mul (Continuous.div ?_ ?_ fun x ↦ by positivity)
    · exact continuous_const.mul
        ((continuous_const.mul ((continuous_const.mul (continuous_id.sub continuous_const)).pow
          2)).sub continuous_const)
    · exact (continuous_const.add
        ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2)).pow 3
  refine ((memLp_scaledSoliton_two hc a).const_mul (6 * c ^ 2)).mono hcont.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (by positivity)
    (scaledSoliton_pos hc a x).le), deriv_deriv_scaledSoliton, abs_mul,
    abs_of_pos (pow_pos hc 3)]
  have hle := abs_deriv_deriv_solitonProfile_le (c * (x - a))
  calc c ^ 3 * |deriv (deriv solitonProfile) (c * (x - a))|
      ≤ c ^ 3 * (24 * (1 + (c * (x - a)) ^ 2)⁻¹) := by gcongr
    _ = 6 * c ^ 2 * scaledSoliton a c x := by
        rw [scaledSoliton_apply, solitonProfile_apply]; ring

private lemma taylor_second_sub_eq_integral {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x τ : ℝ) :
    g (x - τ) - g x + τ * deriv g x =
      ∫ r in (0 : ℝ)..τ, (τ - r) * deriv (deriv g) (x - r) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdg : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  let H : ℝ → ℝ := fun r ↦ g (x - r) + (r - τ) * deriv g (x - r)
  have hH_deriv : ∀ r : ℝ, HasDerivAt H ((τ - r) * deriv (deriv g) (x - r)) r := fun r ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) r := by
      simpa using (hasDerivAt_const r x).fun_sub (hasDerivAt_id' r)
    have h1 : HasDerivAt (fun s : ℝ ↦ g (x - s)) (deriv g (x - r) * (-1)) r :=
      ((hg1.differentiable one_ne_zero (x - r)).hasDerivAt).comp r hsub
    have h2 : HasDerivAt (fun s : ℝ ↦ deriv g (x - s))
        (deriv (deriv g) (x - r) * (-1)) r :=
      ((hdg.differentiable one_ne_zero (x - r)).hasDerivAt).comp r hsub
    have h3 : HasDerivAt (fun s : ℝ ↦ s - τ) 1 r := (hasDerivAt_id' r).sub_const τ
    refine (h1.fun_add (h3.fun_mul h2)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun r : ℝ ↦ (τ - r) * deriv (deriv g) (x - r)) volume 0 τ :=
    ((continuous_const.sub continuous_id).mul
      ((hdg.continuous_deriv le_rfl).comp
        (continuous_const.sub continuous_id))).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hH_deriv r) hint
  rw [hftc]
  dsimp only [H]
  ring_nf

private lemma norm_sq_shift_sub_taylor_le {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {a c K τ : ℝ} (hc : 0 < c) (hτ : |c * τ| ≤ 1)
    (hg2 : ∀ z : ℝ, |deriv (deriv g) z| ≤ K * (1 + (c * (z - a)) ^ 2)⁻¹)
    (hK : 0 ≤ K) {w : Lp ℝ 2 (volume : Measure ℝ)}
    (hw : (w : ℝ → ℝ) =ᵐ[volume] fun x ↦ g (x - τ) - g x + τ * deriv g x) :
    ‖w‖ ^ 2 ≤ (3 * K * τ ^ 2 / (4 * c)) ^ 2 * (8 * Real.pi * c) := by
  let C : ℝ := 3 * K * τ ^ 2 / (4 * c)
  have hC : 0 ≤ C := by positivity
  have hpt : ∀ x : ℝ, |g (x - τ) - g x + τ * deriv g x| ≤ C * scaledSoliton a c x := fun x ↦ by
    rw [taylor_second_sub_eq_integral hg x τ]
    have hbound : ∀ r ∈ Set.uIoc (0 : ℝ) τ,
        ‖(τ - r) * deriv (deriv g) (x - r)‖ ≤
          3 * K * |τ| * (1 + (c * (x - a)) ^ 2)⁻¹ := fun r hr ↦ by
      have hr' := Set.uIoc_subset_uIcc hr
      have hr_le : |r| ≤ |τ| := by
        rcases le_total 0 τ with h0τ | hτ0
        · rw [Set.uIcc_of_le h0τ] at hr'
          rw [abs_of_nonneg hr'.1, abs_of_nonneg h0τ]
          exact hr'.2
        · rw [Set.uIcc_of_ge hτ0] at hr'
          rw [abs_of_nonpos hr'.2, abs_of_nonpos hτ0]
          linarith [hr'.1]
      have hτr_le : |τ - r| ≤ |τ| := by
        rcases le_total 0 τ with h0τ | hτ0
        · rw [Set.uIcc_of_le h0τ] at hr'
          rw [abs_of_nonneg (sub_nonneg.mpr hr'.2), abs_of_nonneg h0τ]
          linarith [hr'.1]
        · rw [Set.uIcc_of_ge hτ0] at hr'
          rw [abs_of_nonpos (sub_nonpos.mpr hr'.1), abs_of_nonpos hτ0]
          linarith [hr'.2]
      have hcr : |c * r| ≤ 1 := by
        rw [abs_mul, abs_of_pos hc]
        calc c * |r| ≤ c * |τ| := mul_le_mul_of_nonneg_left hr_le hc.le
          _ = |c * τ| := by rw [abs_mul, abs_of_pos hc]
          _ ≤ 1 := hτ
      have hquad : 1 + (c * (x - a)) ^ 2 ≤ 3 * (1 + (c * ((x - r) - a)) ^ 2) := by
        set y : ℝ := c * (x - a)
        set s : ℝ := c * r
        have hys : c * ((x - r) - a) = y - s := by dsimp only [y, s]; ring
        rw [hys]
        have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hcr]
        nlinarith [sq_nonneg (2 * y - 3 * s)]
      have hinv : (1 + (c * ((x - r) - a)) ^ 2)⁻¹ ≤ 3 * (1 + (c * (x - a)) ^ 2)⁻¹ := by
        have h1 : 0 < 1 + (c * (x - a)) ^ 2 := by positivity
        have h2 : 0 < 1 + (c * ((x - r) - a)) ^ 2 := by positivity
        rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ h2 h1]
        linarith
      rw [Real.norm_eq_abs, abs_mul]
      calc |τ - r| * |deriv (deriv g) (x - r)|
          ≤ |τ| * (K * (1 + (c * ((x - r) - a)) ^ 2)⁻¹) :=
            mul_le_mul hτr_le (hg2 (x - r)) (abs_nonneg _) (abs_nonneg _)
        _ ≤ |τ| * (K * (3 * (1 + (c * (x - a)) ^ 2)⁻¹)) := by gcongr
        _ = 3 * K * |τ| * (1 + (c * (x - a)) ^ 2)⁻¹ := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero] at hint_le
    refine hint_le.trans_eq ?_
    rw [scaledSoliton_apply, solitonProfile_apply]
    have hsq : |τ| * |τ| = τ ^ 2 := by rw [← sq, sq_abs]
    calc 3 * K * |τ| * (1 + (c * (x - a)) ^ 2)⁻¹ * |τ|
        = 3 * K * (|τ| * |τ|) * (1 + (c * (x - a)) ^ 2)⁻¹ := by ring
      _ = 3 * K * τ ^ 2 * (1 + (c * (x - a)) ^ 2)⁻¹ := by rw [hsq]
      _ = C * (c * (4 / (1 + (c * (x - a)) ^ 2))) := by
          dsimp only [C]; field_simp [hc.ne']
  have hnorm_le : ‖w‖ ≤ ‖C • solitonL2 a c‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hw, Lp.coeFn_smul C (solitonL2 a c), solitonL2_ae hc a] with x hwx hsmul hsol
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hsol, Real.norm_eq_abs, Real.norm_eq_abs, hwx,
      abs_of_nonneg (mul_nonneg hC (scaledSoliton_pos hc a x).le)]
    exact hpt x
  have hsol_norm_sq : ‖solitonL2 a c‖ ^ 2 = 8 * Real.pi * c := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_scaledSoliton_sq hc a]
    refine integral_congr_ae ?_
    filter_upwards [solitonL2_ae hc a] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  calc ‖w‖ ^ 2 ≤ ‖C • solitonL2 a c‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg w) hnorm_le 2
    _ = C ^ 2 * ‖solitonL2 a c‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, mul_pow]
    _ = C ^ 2 * (8 * Real.pi * c) := by rw [hsol_norm_sq]

/-- Explicit `H¹(ℝ)` time derivative of the traveling Benjamin--Ono soliton:
`(d/dt) solitonTravelH1 a₀ c t = -c • wkpDeriv1D 1 (solitonTravelWkp 2 a₀ c t)` for `c > 0`. -/
theorem hasDerivAt_solitonTravelH1 {c : ℝ} (hc : 0 < c) (a₀ t : ℝ) :
    HasDerivAt (solitonTravelH1 a₀ c) (-c • wkpDeriv1D 1 (solitonTravelWkp 2 a₀ c t)) t := by
  let v' : W1p (volume : Measure ℝ) ⊤ 2 := -c • wkpDeriv1D 1 (solitonTravelWkp 2 a₀ c t)
  change HasDerivAt (solitonTravelH1 a₀ c) v' t
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  let a : ℝ := a₀ + c * t
  let K₁ : ℝ := 24 * c ^ 3
  let K₂ : ℝ := 48 * c ^ 4
  let C₁ : ℝ := 3 * K₁ * c ^ 2 / (4 * c)
  let C₂ : ℝ := 3 * K₂ * c ^ 2 / (4 * c)
  let A : ℝ := Real.sqrt ((C₁ ^ 2 + C₂ ^ 2) * (8 * Real.pi * c))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  let δ : ℝ := min ((c ^ 2)⁻¹) (ε / (A + 1))
  have hδ : 0 < δ := lt_min (inv_pos.mpr (sq_pos_of_pos hc)) (div_pos hε (by linarith))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {s} hs ↦ ?_⟩
  have hst : |s - t| < δ := by simpa [Real.dist_eq] using hs
  have hst_inv : |s - t| ≤ (c ^ 2)⁻¹ := hst.le.trans (min_le_left _ _)
  have hst_eps : |s - t| ≤ ε / (A + 1) := hst.le.trans (min_le_right _ _)
  let τ : ℝ := c * (s - t)
  have hτ : |c * τ| ≤ 1 := by
    calc |c * τ| = c ^ 2 * |s - t| := by
          dsimp only [τ]
          rw [show c * (c * (s - t)) = c ^ 2 * (s - t) by ring, abs_mul,
            abs_of_pos (sq_pos_of_pos hc)]
      _ ≤ c ^ 2 * (c ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hst_inv (sq_nonneg c)
      _ = 1 := mul_inv_cancel₀ (sq_pos_of_pos hc).ne'
  let u₁ : W1p (volume : Measure ℝ) ⊤ 2 := wkpDeriv1D 1 (solitonWkp 2 a c)
  let w : W1p (volume : Measure ℝ) ⊤ 2 :=
    solitonTravelH1 a₀ c s - solitonTravelH1 a₀ c t - (s - t) • v'
  have hw_eq : w = solitonH1 (a + τ) c - solitonH1 a c + τ • u₁ := by
    have hv' : v' = -c • u₁ := by
      apply h1ValueL_injective
      apply Lp.ext
      refine .of_forall fun x ↦ ?_
      dsimp only [v', u₁, a]
      rw [solitonTravelWkp_apply]
      rfl
    simp only [w, solitonTravelH1_apply, hv']
    have ha_add : a₀ + c * s = a + τ := by dsimp only [a, τ]; ring
    have hsmul : -((s - t) • (-c • u₁)) = τ • u₁ := by
      dsimp only [τ]
      module
    rw [ha_add, sub_eq_add_neg _ ((s - t) • _), hsmul, add_assoc]
  have hshift_eq : ∀ y : ℝ, scaledSoliton (a + τ) c y = scaledSoliton a c (y - τ) := fun y ↦ by
    simp only [scaledSoliton_apply]; congr 2; ring
  have hshift_deriv : ∀ y : ℝ, deriv (scaledSoliton (a + τ) c) y =
      deriv (scaledSoliton a c) (y - τ) := fun y ↦ by
    rw [(hasDerivAt_scaledSoliton (a + τ) c y).deriv, (hasDerivAt_scaledSoliton a c (y - τ)).deriv]
    congr 2; ring
  have hu₁_ae : (h1ValueL u₁ : ℝ → ℝ) =ᵐ[volume] deriv (scaledSoliton a c) :=
    h1ValueL_wkpDeriv1D_solitonWkp_ae hc a
  have hval_ae : (h1ValueL w : ℝ → ℝ) =ᵐ[volume] fun x ↦
      scaledSoliton a c (x - τ) - scaledSoliton a c x + τ * deriv (scaledSoliton a c) x := by
    rw [hw_eq, map_add, map_sub, map_smul]
    filter_upwards [Lp.coeFn_add (h1ValueL (solitonH1 (a + τ) c) - h1ValueL (solitonH1 a c))
        (τ • h1ValueL u₁),
      Lp.coeFn_sub (h1ValueL (solitonH1 (a + τ) c)) (h1ValueL (solitonH1 a c)),
      Lp.coeFn_smul τ (h1ValueL u₁),
      h1ValueL_solitonH1_ae hc (a + τ), h1ValueL_solitonH1_ae hc a, hu₁_ae]
      with x hadd hsub hsmul h1 h2 h3
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, h2, h3,
      hshift_eq]
  have hcd3 : ContDiff ℝ ((2 : ℕ) + 1) (scaledSoliton a c) :=
    (contDiff_scaledSoliton a c).of_le (by simp)
  have hcd2_deriv : ContDiff ℝ 2 (deriv (scaledSoliton a c)) :=
    (contDiff_succ_iff_deriv.mp hcd3).2.2
  have hderiv_sol_ae : (h1DerivL u₁ : ℝ → ℝ) =ᵐ[volume]
      deriv (deriv (scaledSoliton a c)) :=
    h1DerivL_ae_of_contDiff (hcd2_deriv.of_le (by norm_num))
      (memLp_deriv_scaledSoliton_two hc a) (memLp_deriv_deriv_scaledSoliton_two hc a) hu₁_ae
  have hder_ae : (h1DerivL w : ℝ → ℝ) =ᵐ[volume] fun x ↦
      deriv (scaledSoliton a c) (x - τ) - deriv (scaledSoliton a c) x +
        τ * deriv (deriv (scaledSoliton a c)) x := by
    rw [hw_eq, map_add, map_sub, map_smul]
    filter_upwards [Lp.coeFn_add (h1DerivL (solitonH1 (a + τ) c) - h1DerivL (solitonH1 a c))
        (τ • h1DerivL u₁),
      Lp.coeFn_sub (h1DerivL (solitonH1 (a + τ) c)) (h1DerivL (solitonH1 a c)),
      Lp.coeFn_smul τ (h1DerivL u₁),
      h1DerivL_solitonH1_ae hc (a + τ), h1DerivL_solitonH1_ae hc a, hderiv_sol_ae]
      with x hadd hsub hsmul h1 h2 h3
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, h2, h3,
      hshift_deriv]
  have hbd1 : ∀ z : ℝ, |deriv (deriv (scaledSoliton a c)) z| ≤
      K₁ * (1 + (c * (z - a)) ^ 2)⁻¹ := fun z ↦ by
    rw [deriv_deriv_scaledSoliton, abs_mul, abs_of_pos (pow_pos hc 3)]
    calc c ^ 3 * |deriv (deriv solitonProfile) (c * (z - a))|
        ≤ c ^ 3 * (24 * (1 + (c * (z - a)) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (abs_deriv_deriv_solitonProfile_le _) (by positivity)
      _ = K₁ * (1 + (c * (z - a)) ^ 2)⁻¹ := by dsimp only [K₁]; ring
  have hbd2 : ∀ z : ℝ, |deriv (deriv (deriv (scaledSoliton a c))) z| ≤
      K₂ * (1 + (c * (z - a)) ^ 2)⁻¹ := fun z ↦ by
    rw [deriv_deriv_deriv_scaledSoliton, abs_mul, abs_of_pos (pow_pos hc 4)]
    calc c ^ 4 * |deriv (deriv (deriv solitonProfile)) (c * (z - a))|
        ≤ c ^ 4 * (48 * (1 + (c * (z - a)) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (abs_deriv_deriv_deriv_solitonProfile_le _) (by positivity)
      _ = K₂ * (1 + (c * (z - a)) ^ 2)⁻¹ := by dsimp only [K₂]; ring
  have hnorm1 := norm_sq_shift_sub_taylor_le ((contDiff_scaledSoliton a c).of_le (by simp))
    hc hτ hbd1 (by positivity) hval_ae
  have hnorm2 := norm_sq_shift_sub_taylor_le hcd2_deriv hc hτ hbd2 (by positivity) hder_ae
  have hτ_sq : τ ^ 2 = c ^ 2 * (s - t) ^ 2 := by dsimp only [τ]; ring
  have hw_sq : ‖w‖ ^ 2 ≤ (A * (s - t) ^ 2) ^ 2 := by
    rw [norm_sq_h1_eq w]
    have h1' : ‖h1ValueL w‖ ^ 2 ≤ (C₁ * (s - t) ^ 2) ^ 2 * (8 * Real.pi * c) := by
      refine hnorm1.trans_eq ?_
      dsimp only [C₁]; rw [hτ_sq]; ring
    have h2' : ‖h1DerivL w‖ ^ 2 ≤ (C₂ * (s - t) ^ 2) ^ 2 * (8 * Real.pi * c) := by
      refine hnorm2.trans_eq ?_
      dsimp only [C₂]; rw [hτ_sq]; ring
    have hsum : ‖h1ValueL w‖ ^ 2 + ‖h1DerivL w‖ ^ 2 ≤
        ((C₁ ^ 2 + C₂ ^ 2) * (8 * Real.pi * c)) * ((s - t) ^ 2) ^ 2 := by
      linarith [show (C₁ * (s - t) ^ 2) ^ 2 * (8 * Real.pi * c) +
          (C₂ * (s - t) ^ 2) ^ 2 * (8 * Real.pi * c) =
          ((C₁ ^ 2 + C₂ ^ 2) * (8 * Real.pi * c)) * ((s - t) ^ 2) ^ 2 by ring]
    refine hsum.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hw_le : ‖w‖ ≤ A * (s - t) ^ 2 := by
    have hsq := Real.sqrt_le_sqrt hw_sq
    rwa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (mul_nonneg hA (sq_nonneg _))] at hsq
  change ‖w‖ ≤ ε * ‖s - t‖
  rw [Real.norm_eq_abs]
  calc ‖w‖ ≤ A * (s - t) ^ 2 := hw_le
    _ = (A * |s - t|) * |s - t| := by rw [← sq_abs (s - t)]; ring
    _ ≤ (A + 1) * (ε / (A + 1)) * |s - t| := by
        have hA1 : A * |s - t| ≤ (A + 1) * (ε / (A + 1)) := by
          calc A * |s - t| ≤ (A + 1) * |s - t| := by gcongr; linarith
            _ ≤ (A + 1) * (ε / (A + 1)) := by gcongr
        exact mul_le_mul_of_nonneg_right hA1 (abs_nonneg _)
    _ = ε * |s - t| := by
        have hpos : A + 1 ≠ 0 := by linarith
        field_simp [hpos]

private lemma h1DerivL_eq_wkpValue_wkpDeriv_reg (u : W1p (volume : Measure ℝ) ⊤ 2) :
    let w : Wkp (volume : Measure ℝ) ⊤ 2 1 := u
    h1DerivL u = wkpValue1D 0 (wkpDeriv1D 0 w) := by
  intro w
  exact Lp.ext (.of_forall fun x ↦ by
    rw [coeFn_h1DerivL, coeFn_wkpValue1D 0 (wkpDeriv1D 0 w), value_wkpDeriv1D 0 w,
      Wkp.firstOrder_zero])

/-- The traveling Benjamin--Ono soliton `t ↦ solitonTravelWkp 3 a₀ c t` is a strong `H³(ℝ)`
solution of the free (`V = 0`) Benjamin--Ono equation for every `c > 0` and `a₀ ∈ ℝ`. -/
theorem isPBOStrongH3Solution_soliton {c : ℝ} (hc : 0 < c) (a₀ : ℝ) :
    IsPBOStrongH3Solution 0 (solitonTravelWkp 3 a₀ c) := by
  rw [isPBOStrongH3Solution_iff]
  have hcont_wkp : ∀ k : ℕ, Continuous (solitonTravelWkp k a₀ c) := fun k ↦ by
    have heq : solitonTravelWkp k a₀ c =
        fun t : ℝ ↦ Wkp.translate (-(a₀ + c * t)) k (solitonWkp k 0 c) := by
      ext t; rw [solitonTravelWkp_apply, solitonWkp_eq_translate]
    rw [heq]
    exact (Wkp.continuous_translate ENNReal.ofNat_ne_top k (solitonWkp k 0 c)).comp
      (continuous_const.add (continuous_const.mul continuous_id)).neg
  let v_t : ℝ → W1p (volume : Measure ℝ) ⊤ 2 :=
    fun t ↦ -c • (wkpDeriv1D 1 (solitonTravelWkp 2 a₀ c t) : W1p (volume : Measure ℝ) ⊤ 2)
  refine ⟨hcont_wkp 3, v_t, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact ((wkpDeriv1D 1).continuous.comp (hcont_wkp 2)).const_smul (-c)
  · have hfo : (fun s ↦ Wkp.firstOrder 2 (solitonTravelWkp 3 a₀ c s)) =
        solitonTravelH1 a₀ c := by
      ext s; rw [solitonTravelWkp_apply, firstOrder_solitonWkp 2, solitonTravelH1_apply]
    rw [hfo]
    exact hasDerivAt_solitonTravelH1 hc a₀ t
  · set a : ℝ := a₀ + c * t
    let u₁ : Wkp (volume : Measure ℝ) ⊤ 2 1 := wkpDeriv1D 1 (solitonWkp 2 a c)
    let u₁' : W1p (volume : Measure ℝ) ⊤ 2 := u₁
    let u₂ : Wkp (volume : Measure ℝ) ⊤ 2 2 := wkpDeriv1D 2 (solitonWkp 3 a c)
    have hlow : Wkp.lowerOrder 1 u₂ = u₁' := by
      dsimp only [u₁', u₁, u₂]
      rw [lowerOrder_wkpDeriv1D 1, lowerOrder_solitonWkp 2]
    have hlow1 : Wkp.lowerOrder 1 u₂ = u₁ := by
      dsimp only [u₁, u₂]
      rw [lowerOrder_wkpDeriv1D 1, lowerOrder_solitonWkp 2]
    have hder_eq : wkpValue1D 1 (wkpDeriv1D 1 u₂) = h1DerivL u₁' := by
      rw [h1DerivL_eq_wkpValue_wkpDeriv_reg u₁']
      change wkpValue1D 1 (wkpDeriv1D 1 u₂) = wkpValue1D 0 (wkpDeriv1D 0 u₁)
      rw [← hlow1, ← lowerOrder_wkpDeriv1D 0 u₂, wkpValue1D_lowerOrder 0]
    have hdisp_eq : wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 u₂)) =
        h1DerivL ((1 / 2 : ℝ) • solitonSqH1 a c - c • solitonH1 a c) := by
      rw [wkpValue1D_wkpHilbertTransform 1, hder_eq, ← fracDerivOne1D_apply u₁',
        ← h1DerivL_wkpHilbertTransform u₁',
        show wkpHilbertTransform 1 u₁' = wkpHilbertTransform 1 (wkpDeriv1D 1 (solitonWkp 2 a c))
          from rfl,
        wkpHilbert_wkpDeriv_solitonWkp_eq hc a]
    have hiter_eq : wkpIterDeriv1D 1 3 (by omega) (solitonWkp 3 a c) = h1ValueL u₁' := by
      rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, ← wkpValue1D_lowerOrder 1 u₂, hlow,
        ← h1ValueL_eq_wkpValue1D_one u₁']
    have hval_eq : wkpValue1D 3 (solitonWkp 3 a c) = solitonL2 a c :=
      wkpValue1D_solitonWkp 3 a c
    have hsq_deriv : ∀ x : ℝ, deriv (fun y ↦ (scaledSoliton a c y) ^ 2) x =
        2 * scaledSoliton a c x * deriv (scaledSoliton a c) x := fun x ↦ by
      have h1 := ((hasDerivAt_scaledSoliton a c x).fun_pow 2).deriv
      refine h1.trans ?_
      rw [← (hasDerivAt_scaledSoliton a c x).deriv]
      ring
    have hdisp_ae : (wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 u₂)) : ℝ → ℝ) =ᵐ[volume]
        fun x : ℝ ↦
          scaledSoliton a c x * deriv (scaledSoliton a c) x - c * deriv (scaledSoliton a c) x := by
      rw [hdisp_eq, map_sub, map_smul, map_smul]
      filter_upwards [Lp.coeFn_sub ((1 / 2 : ℝ) • h1DerivL (solitonSqH1 a c))
          (c • h1DerivL (solitonH1 a c)),
        Lp.coeFn_smul (1 / 2 : ℝ) (h1DerivL (solitonSqH1 a c)),
        Lp.coeFn_smul c (h1DerivL (solitonH1 a c)),
        h1DerivL_solitonSqH1_ae hc a, h1DerivL_solitonH1_ae hc a] with x hsub h1 h2 hsq hsol
      rw [hsub, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hsq, hsol, hsq_deriv x]
      ring
    have hvt_eq : h1ValueL (v_t t) = -c • h1ValueL u₁' := by
      have hv : v_t t = -c • u₁' := by
        apply h1ValueL_injective
        apply Lp.ext
        refine .of_forall fun x ↦ ?_
        dsimp only [v_t, u₁', u₁, a]
        rw [solitonTravelWkp_apply]
        rfl
      rw [hv, map_smul]
    rw [solitonTravelWkp_apply, hvt_eq]
    filter_upwards [Lp.coeFn_smul (-c) (h1ValueL u₁'),
      h1ValueL_wkpDeriv1D_solitonWkp_ae hc a, hdisp_ae, solitonL2_ae hc a]
      with x hsmul hu1 hdisp hsol
    have hu1' : h1ValueL u₁' x = deriv (scaledSoliton a c) x := hu1
    have hval_x : wkpValue1D 3 (solitonWkp 3 a c) x = scaledSoliton a c x := by
      rw [hval_eq]; exact hsol
    have hiter_x : wkpIterDeriv1D 1 3 (by omega) (solitonWkp 3 a c) x =
        deriv (scaledSoliton a c) x := by
      rw [hiter_eq]; exact hu1'
    have hdisp_x : wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 u₂)) x =
        scaledSoliton a c x * deriv (scaledSoliton a c) x - c * deriv (scaledSoliton a c) x :=
      hdisp
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hu1']
    change _ = wkpValue1D 1 (wkpHilbertTransform 1 (wkpDeriv1D 1 u₂)) x +
        deriv (0 : ℝ → ℝ) x * wkpValue1D 3 (solitonWkp 3 a c) x +
        (0 : ℝ → ℝ) x * wkpIterDeriv1D 1 3 (by omega) (solitonWkp 3 a c) x -
        wkpValue1D 3 (solitonWkp 3 a c) x *
          wkpIterDeriv1D 1 3 (by omega) (solitonWkp 3 a c) x
    rw [hdisp_x, hval_x, hiter_x]
    have hd0 : deriv (0 : ℝ → ℝ) x = 0 := congrFun (deriv_const' (0 : ℝ)) x
    simp only [hd0, Pi.zero_apply, zero_mul, add_zero]
    ring

/-- The traveling Benjamin--Ono soliton `t ↦ solitonTravelH1 a₀ c t` is an energy-conserving
weak `H¹(ℝ)` solution of the free (`V = 0`) Benjamin--Ono equation for every `c > 0` and
`a₀ ∈ ℝ`. -/
theorem isPBOH1EnergySolution_soliton {c : ℝ} (hc : 0 < c) (a₀ : ℝ) :
    IsPBOH1EnergySolution 0 (solitonH1 a₀ c) (solitonTravelH1 a₀ c) := by
  have hstrong := (isPBOStrongH3Solution_soliton hc a₀).isPBOH1EnergySolution
    (contDiff_const : ContDiff ℝ 1 (0 : ℝ → ℝ)) ⟨0, fun _ ↦ by simp⟩
    ⟨0, fun x ↦ by
      simp [show deriv (0 : ℝ → ℝ) x = 0 from congrFun (deriv_const' (0 : ℝ)) x]⟩
  have hinit : Wkp.firstOrder 2 (solitonTravelWkp 3 a₀ c 0) = solitonH1 a₀ c := by
    rw [solitonTravelWkp_apply, firstOrder_solitonWkp 2, mul_zero, add_zero]
  have hcurve : (fun t : ℝ ↦ Wkp.firstOrder 2 (solitonTravelWkp 3 a₀ c t)) =
      solitonTravelH1 a₀ c := by
    ext t; rw [solitonTravelWkp_apply, firstOrder_solitonWkp 2, solitonTravelH1_apply]
  rwa [hinit, hcurve] at hstrong

end SolitonSolution

end BenjaminOno


