module

public import PaperLib.Analysis.PDE.CamassaHolm.Solution
public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaMollifier

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Complex.Coordinates
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.SpecialFunctions.Exp.Oscillation

/-!
# Real–Complex Bessel Bridge, Helmholtz-Derivative Multiplier, and Camassa–Holm Operators

Real–complex Sobolev bridge between `RealFracSobolev ℝ r` and `H^{r}(ℝ, ℂ)` (`r ≥ 0`),
complex-conjugation calculus, `C₀`-`L²` multiplication and real-valued scalar IBP, `H¹` lifts of
mollified Bessel potentials, weak-to-strong convergence on `H^{r}(ℝ, ℂ)`, the order-`(-1)`
Helmholtz-derivative Fourier multiplier `helmholtzDerivCLM`, and the generalized Camassa–Holm
Bessel operators.

## Main definitions
* Real–complex bridge and conjugation calculus: `PaperLib.CamassaHolm.besselToRealFrac`,
  `PaperLib.CamassaHolm.c0MulLp1D`, `PaperLib.CamassaHolm.chMollLiftToH1`.
* Helmholtz-derivative multiplier: `PaperLib.CamassaHolm.helmholtzDerivSymbol`,
  `PaperLib.CamassaHolm.helmholtzDerivCLM`.
* Generalized Camassa–Holm Bessel operators: `PaperLib.CamassaHolm.chPow`,
  `PaperLib.CamassaHolm.chSource`, `PaperLib.CamassaHolm.chNonlocal`,
  `PaperLib.CamassaHolm.chMollFlux`, `PaperLib.CamassaHolm.chMollRhs`,
  `PaperLib.CamassaHolm.chMollFluxSub1`, `PaperLib.CamassaHolm.chRhsSub1`.

## Main results
* `PaperLib.CamassaHolm.besselToRealFrac_toBessel`,
  `PaperLib.CamassaHolm.toBessel_besselToRealFrac_of_conj_eq`,
  `PaperLib.CamassaHolm.toZeroAtInftyCLM_toBessel_apply`, `PaperLib.CamassaHolm.toBessel_derivCLM`.
* `PaperLib.CamassaHolm.abs_re_inner_c0MulLp1D_lineDeriv_le`,
  `PaperLib.CamassaHolm.tendsto_inner_toLp_of_tendsto_l2_norm_le`,
  `PaperLib.CamassaHolm.tendsto_hs_of_tendsto_l2_and_norm_sq`.
* `PaperLib.CamassaHolm.fourier_helmholtzDerivKernel`,
  `PaperLib.CamassaHolm.toZeroAtInftyCLM_helmholtzDerivCLM_apply`.

## References

* S. Hakkaev and K. Kirchev, *Commun. Partial Differential Equations* 30 (2005), 761–781.
* S. Lai and Y. Wu, *J. Differential Equations* 248 (2010), 2038–2063.
-/

public section
noncomputable section

open BesselPotentialSpace CamassaHolm Filter MeasureTheory Metric Set TauCeti
  TemperedDistribution
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped BesselPotentialSpace ContDiff Convolution ENNReal FourierTransform InnerProductSpace
  LineDeriv Real SchwartzMap Topology ZeroAtInfty

namespace PaperLib.CamassaHolm

/-! ### 1. Real–Complex Bessel Bridge, Conjugation Calculus, and `C₀`-`L²` Operators -/

private lemma eq_of_inclusion_toLp_eq {r : ℝ} (hr : 0 ≤ r) {u v : H^{r}(ℝ, ℂ)}
    (h : (BesselPotentialSpace.inclusion hr u).toLp = (BesselPotentialSpace.inclusion hr v).toLp) :
    u = v :=
  BesselPotentialSpace.ext <| by
    rw [← toTemperedDistribution_inclusion_toLp hr u, ← toTemperedDistribution_inclusion_toLp hr v,
      h]
private lemma inclusion_inclusion_bessel {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃)
    (u : H^{r₃}(ℝ, ℂ)) :
    BesselPotentialSpace.inclusion h₁₂ (BesselPotentialSpace.inclusion h₂₃ u) =
      BesselPotentialSpace.inclusion (h₁₂.trans h₂₃) u :=
  BesselPotentialSpace.ext <| by simp
private lemma lp_eq_of_toDistr_eq_real {g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (g₁ : 𝓢'(ℝ, ℂ)) = (g₂ : 𝓢'(ℝ, ℂ))) : g₁ = g₂ :=
  LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure ℝ)) (p := 2))
    (by simpa [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h)
private lemma inclusion_toBessel_toLp {r : ℝ} (hr : 0 ≤ r) (u : RealFracSobolev ℝ r) :
    (BesselPotentialSpace.inclusion hr u.toBessel).toLp = Complex.ofRealCLM.compLp u.toLp :=
  lp_eq_of_toDistr_eq_real <| by rw [toTemperedDistribution_inclusion_toLp hr, toDistr_toBessel]
private lemma norm_zeroAtInfty_apply_le_1d (f : C₀(ℝ, ℂ)) (x : ℝ) : ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x
private def evalZeroAtInfty1D (x : ℝ) : C₀(ℝ, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous { toFun := (· x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using
      norm_zeroAtInfty_apply_le_1d f x
private lemma toZeroAtInftyCLM_inclusion_apply {r₁ r₂ : ℝ}
    (hr₁ : (Module.finrank ℝ ℝ : ℝ) < 2 * r₁) (h : r₁ ≤ r₂) (u : H^{r₂}(ℝ, ℂ)) (x : ℝ) :
    toZeroAtInftyCLM hr₁ (BesselPotentialSpace.inclusion h u) x =
      toZeroAtInftyCLM (by linarith) u x := by
  have hr₁0 : 0 ≤ r₁ := by rw [Module.finrank_self] at hr₁; push_cast at hr₁; linarith
  have heq : (toZeroAtInftyCLM hr₁ (BesselPotentialSpace.inclusion h u) : ℝ → ℂ) =
      (toZeroAtInftyCLM (by linarith) u : ℝ → ℂ) := by
    refine (Continuous.ae_eq_iff_eq (volume : Measure ℝ) (toZeroAtInftyCLM hr₁ _).continuous
      (toZeroAtInftyCLM (by linarith) u).continuous).mp ?_
    have hlp : (BesselPotentialSpace.inclusion hr₁0 (BesselPotentialSpace.inclusion h u)).toLp =
        (BesselPotentialSpace.inclusion (hr₁0.trans h) u).toLp := by
      rw [inclusion_inclusion_bessel hr₁0 h u]
    filter_upwards [ae_eq_toZeroAtInftyCLM hr₁ (BesselPotentialSpace.inclusion h u),
      ae_eq_toZeroAtInftyCLM (by linarith) u] with y h1 h2
    rw [hlp] at h1; exact h1.symm.trans h2
  exact congrFun heq x
private lemma inclusion_besselMul {r₁ r₂ : ℝ} (hr₁ : (Module.finrank ℝ ℝ : ℝ) < 2 * r₁)
    (h : r₁ ≤ r₂) (u v : H^{r₂}(ℝ, ℂ)) :
    BesselPotentialSpace.inclusion h (besselMul (by linarith) u v) =
      besselMul hr₁ (BesselPotentialSpace.inclusion h u) (BesselPotentialSpace.inclusion h v) :=
  toZeroAtInftyCLM_injective hr₁ <| ZeroAtInftyContinuousMap.ext fun x ↦ by
    simp only [toZeroAtInftyCLM_inclusion_apply hr₁ h, toZeroAtInftyCLM_besselMul_apply]

/-- Pointwise evaluation of `toZeroAtInftyCLM` on `besselConj`. -/
theorem toZeroAtInftyCLM_besselConj_apply {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r)
    (u : H^{r}(ℝ, ℂ)) (x : ℝ) : toZeroAtInftyCLM hr
      (besselConj (by rw [Module.finrank_self] at hr; push_cast at hr; linarith) u) x =
      star (toZeroAtInftyCLM hr u x) := by
  have hr0 : 0 ≤ r := by rw [Module.finrank_self] at hr; push_cast at hr; linarith
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure ℝ)
    (toZeroAtInftyCLM hr (besselConj hr0 u)).continuous
    (continuous_star.comp (toZeroAtInftyCLM hr u).continuous)).mp <| by
      filter_upwards [ae_eq_toZeroAtInftyCLM hr (besselConj hr0 u),
        ae_eq_toLp_inclusion_besselConj hr0 u, ae_eq_toZeroAtInftyCLM hr u] with y h1 h2 h3
      change toZeroAtInftyCLM hr (besselConj hr0 u) y = star (toZeroAtInftyCLM hr u y)
      rw [← h1, h2, h3]) x
/-- `besselConj` maps `0` to `0`. -/
theorem besselConj_zero {r : ℝ} (hr : 0 ≤ r) : besselConj hr (0 : H^{r}(ℝ, ℂ)) = 0 := by
  refine eq_of_inclusion_toLp_eq hr (Lp.ext ?_)
  filter_upwards [ae_eq_toLp_inclusion_besselConj hr (0 : H^{r}(ℝ, ℂ)),
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h0
  rw [map_zero, BesselPotentialSpace.toLp_zero] at h1 ⊢; rw [h1, h0, Pi.zero_apply, star_zero]
/-- `besselConj` is additive. -/
theorem besselConj_add {r : ℝ} (hr : 0 ≤ r) (u v : H^{r}(ℝ, ℂ)) :
    besselConj hr (u + v) = besselConj hr u + besselConj hr v := by
  refine eq_of_inclusion_toLp_eq hr (Lp.ext ?_)
  filter_upwards [ae_eq_toLp_inclusion_besselConj hr (u + v), ae_eq_toLp_inclusion_besselConj hr u,
    ae_eq_toLp_inclusion_besselConj hr v, Lp.coeFn_add (BesselPotentialSpace.inclusion hr u).toLp
      (BesselPotentialSpace.inclusion hr v).toLp,
    Lp.coeFn_add (BesselPotentialSpace.inclusion hr (besselConj hr u)).toLp
      (BesselPotentialSpace.inclusion hr (besselConj hr v)).toLp] with x h1 h2 h3 h4 h5
  rw [map_add, BesselPotentialSpace.toLp_add] at h1 ⊢
  rw [h1, h4, Pi.add_apply, star_add, ← h2, ← h3, ← Pi.add_apply, ← h5]
/-- `besselConj` commutes with negation. -/
theorem besselConj_neg {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(ℝ, ℂ)) :
    besselConj hr (-u) = -besselConj hr u := by
  refine eq_of_inclusion_toLp_eq hr (Lp.ext ?_)
  filter_upwards [ae_eq_toLp_inclusion_besselConj hr (-u), ae_eq_toLp_inclusion_besselConj hr u,
    Lp.coeFn_neg (BesselPotentialSpace.inclusion hr u).toLp,
    Lp.coeFn_neg (BesselPotentialSpace.inclusion hr (besselConj hr u)).toLp] with x h1 h2 h3 h4
  rw [map_neg, BesselPotentialSpace.toLp_neg] at h1 ⊢
  rw [h1, h3, Pi.neg_apply, star_neg, ← h2, ← Pi.neg_apply, ← h4]
/-- `besselConj` respects subtraction. -/
theorem besselConj_sub {r : ℝ} (hr : 0 ≤ r) (u v : H^{r}(ℝ, ℂ)) :
    besselConj hr (u - v) = besselConj hr u - besselConj hr v := by
  rw [sub_eq_add_neg, besselConj_add, besselConj_neg, ← sub_eq_add_neg]
/-- `besselConj` commutes with real scalar multiplication `(c : ℂ) • ·`. -/
theorem besselConj_real_smul {r : ℝ} (hr : 0 ≤ r) (c : ℝ) (u : H^{r}(ℝ, ℂ)) :
    besselConj hr ((c : ℂ) • u) = (c : ℂ) • besselConj hr u := by
  refine eq_of_inclusion_toLp_eq hr (Lp.ext ?_)
  filter_upwards [ae_eq_toLp_inclusion_besselConj hr ((c : ℂ) • u),
    ae_eq_toLp_inclusion_besselConj hr u,
    Lp.coeFn_smul (c : ℂ) (BesselPotentialSpace.inclusion hr u).toLp,
    Lp.coeFn_smul (c : ℂ) (BesselPotentialSpace.inclusion hr (besselConj hr u)).toLp] with
    x h1 h2 h3 h4
  rw [map_smul, BesselPotentialSpace.toLp_smul] at h1 ⊢
  rw [h1, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← h2, mul_comm]
/-- `besselConj` is an involution on `H^{r}(ℝ, ℂ)`. -/
theorem besselConj_involutive {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(ℝ, ℂ)) :
    besselConj hr (besselConj hr u) = u := by
  refine eq_of_inclusion_toLp_eq hr (Lp.ext ?_)
  filter_upwards [ae_eq_toLp_inclusion_besselConj hr (besselConj hr u),
    ae_eq_toLp_inclusion_besselConj hr u] with x h1 h2; rw [h1, h2, star_star]
/-- `besselConj` commutes with Sobolev inclusions. -/
theorem besselConj_inclusion {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (u : H^{s}(ℝ, ℂ)) :
    besselConj hr (BesselPotentialSpace.inclusion hrs u) =
      BesselPotentialSpace.inclusion hrs (besselConj (hr.trans hrs) u) := by
  refine eq_of_inclusion_toLp_eq hr (Lp.ext ?_)
  have h1 := ae_eq_toLp_inclusion_besselConj hr (BesselPotentialSpace.inclusion hrs u)
  rw [inclusion_inclusion_bessel hr hrs u] at h1
  rw [inclusion_inclusion_bessel hr hrs (besselConj (hr.trans hrs) u)]
  exact h1.trans (ae_eq_toLp_inclusion_besselConj (hr.trans hrs) u).symm

private lemma continuous_besselConj {r : ℝ} (hr : 0 ≤ r) :
    Continuous (besselConj (E := ℝ) hr) :=
  Isometry.continuous fun u v ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← besselConj_sub hr u v,
      norm_besselConj]
private lemma besselConj_toBesselPotentialSpaceCLM {r : ℝ} (hr : 0 ≤ r) (φ : 𝓢(ℝ, ℂ)) :
    besselConj hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM r 2
        (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap φ) := by
  refine eq_of_inclusion_toLp_eq hr (Lp.ext ?_)
  have h1 := ae_eq_toLp_inclusion_besselConj hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ)
  rw [inclusion_toBesselPotentialSpaceCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero] at h1 ⊢
  filter_upwards [h1, φ.coeFn_toLp 2 volume,
    (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap φ).coeFn_toLp 2 volume]
    with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]; rfl
private lemma besselConj_of_schwartz_fourierMult {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (T : H^{s}(ℝ, ℂ) →L[ℂ] H^{r}(ℝ, ℂ)) (m : ℝ → ℂ) (hm : m.HasTemperateGrowth)
    (hT : ∀ φ : 𝓢(ℝ, ℂ), T (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (SchwartzMap.fourierMultiplierCLM ℂ m φ))
    (hsym : ∀ ξ : ℝ, m (-ξ) = star (m ξ)) (u : H^{s}(ℝ, ℂ)) :
    besselConj hr (T u) = T (besselConj hs u) := by
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) (p := 2) s
    ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer
    ((continuous_besselConj hr).comp T.continuous)
    (T.continuous.comp (continuous_besselConj hs))
    (funext fun φ ↦ ?_)) u
  simp only [Function.comp_apply, hT, besselConj_toBesselPotentialSpaceCLM]
  congr 1; apply (FourierTransform.fourierEquiv ℂ 𝓢(ℝ, ℂ)).injective; ext ξ
  have hconj_fourier (ψ : 𝓢(ℝ, ℂ)) (η : ℝ) :
      𝓕 (fun x : ℝ ↦ star (ψ x)) η = star (𝓕 (ψ : ℝ → ℂ) (-η)) := by
    rw [Real.fourier_eq', Real.fourier_eq', Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      inner_neg_right]
    congr 2; push_cast; ring
  change 𝓕 (fun x : ℝ ↦ star (SchwartzMap.fourierMultiplierCLM ℂ m φ x)) ξ =
    (𝓕 (SchwartzMap.fourierMultiplierCLM ℂ m
      (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap φ)) : 𝓢(ℝ, ℂ)) ξ
  rw [hconj_fourier, ← SchwartzMap.fourier_coe, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hm,
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, smul_eq_mul, star_mul', hsym ξ, star_star]
  congr 1; rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]; exact (hconj_fourier φ ξ).symm

/-- `besselConj` commutes with pointwise multiplication `besselMul`. -/
theorem besselConj_besselMul {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r)
    (u v : H^{r}(ℝ, ℂ)) :
    besselConj (by rw [Module.finrank_self] at hr; push_cast at hr; linarith)
        (besselMul hr u v) =
      besselMul hr
        (besselConj (by rw [Module.finrank_self] at hr; push_cast at hr; linarith) u)
        (besselConj (by rw [Module.finrank_self] at hr; push_cast at hr; linarith) v) :=
  toZeroAtInftyCLM_injective hr <| ZeroAtInftyContinuousMap.ext fun x ↦ by
    simp only [toZeroAtInftyCLM_besselConj_apply, toZeroAtInftyCLM_besselMul_apply, star_mul']
/-- `besselConj` commutes with spatial differentiation `besselLineDerivCLM s (1 : ℝ)`. -/
theorem besselConj_besselLineDerivCLM {s : ℝ} (hs : 1 ≤ s) (u : H^{s}(ℝ, ℂ)) :
    besselConj (by linarith) (besselLineDerivCLM s (1 : ℝ) u) =
      besselLineDerivCLM s (1 : ℝ) (besselConj (by linarith) u) := by
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) (p := 2) s
    ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer
    ((continuous_besselConj (by linarith)).comp (besselLineDerivCLM s (1 : ℝ)).continuous)
    ((besselLineDerivCLM s (1 : ℝ)).continuous.comp (continuous_besselConj (by linarith)))
    (funext fun φ ↦ ?_)) u
  simp only [Function.comp_apply, besselLineDerivCLM_toBesselPotentialSpaceCLM,
    besselConj_toBesselPotentialSpaceCLM]
  congr 1; ext x
  rw [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfd : HasFDerivAt (fun y : ℝ ↦ Complex.conjCLE.toContinuousLinearMap (φ y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (φ : ℝ → ℂ) x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x φ.differentiableAt.hasFDerivAt
  have hfun : (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap φ : ℝ → ℂ) =
      fun y : ℝ ↦ Complex.conjCLE.toContinuousLinearMap (φ y) := rfl
  rw [hfun, hfd.fderiv]; rfl
private lemma kmMollSymbol_neg (ε ξ : ℝ) : kmMollSymbol ε (-ξ) = star (kmMollSymbol ε ξ) := by
  rw [kmMollSymbol_apply, kmMollSymbol_apply, Complex.star_def, Complex.conj_ofReal]
  congr 1; simpa [smul_neg] using (kmBump ℝ).neg (ε • ξ)
/-- `besselConj` commutes with the frequency mollifier `kmMollCLM r ε`. -/
theorem besselConj_kmMollCLM {r : ℝ} (hr : 0 ≤ r) (ε : ℝ) (u : H^{r}(ℝ, ℂ)) :
    besselConj hr (kmMollCLM r ε u) = kmMollCLM r ε (besselConj hr u) :=
  besselConj_of_schwartz_fourierMult hr hr (kmMollCLM r ε) (kmMollSymbol ε)
    (hasTemperateGrowth_kmMollSymbol ε) (kmMollCLM_toBesselPotentialSpaceCLM r ε)
    (kmMollSymbol_neg ε) u
/-- `besselConj` commutes with the regularizing mollifier lift `kmMollLiftCLM s ε hε`. -/
theorem besselConj_kmMollLiftCLM {s : ℝ} (hs : 1 ≤ s) (ε : ℝ) (hε : 0 < ε)
    (u : H^{s - 1}(ℝ, ℂ)) :
    besselConj (by linarith) (kmMollLiftCLM s ε hε u) =
      kmMollLiftCLM s ε hε (besselConj (by linarith) u) :=
  besselConj_of_schwartz_fourierMult (by linarith) (by linarith) (kmMollLiftCLM s ε hε)
    (kmMollSymbol ε) (hasTemperateGrowth_kmMollSymbol ε)
    (kmMollLiftCLM_toBesselPotentialSpaceCLM s ε hε) (kmMollSymbol_neg ε) u
/-- A conjugation-invariant `H^r(ℝ, ℂ)` element (`dim ℝ < 2 r`) has real-valued `C₀`
representative. -/
theorem im_toZeroAtInftyCLM_eq_zero_of_besselConj_eq {r : ℝ}
    (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r) {u : H^{r}(ℝ, ℂ)}
    (h : besselConj (by rw [Module.finrank_self] at hr; push_cast at hr; linarith) u = u) (x : ℝ) :
    (toZeroAtInftyCLM hr u x).im = 0 := by
  have hstar : star (toZeroAtInftyCLM hr u x) = toZeroAtInftyCLM hr u x := by
    rw [← toZeroAtInftyCLM_besselConj_apply hr u x, h]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him; linarith
/-- Conjugation invariance is closed under `L²` convergence. -/
theorem besselConj_eq_of_tendsto_l2 {r : ℝ} (hr : 0 ≤ r) {u : ℕ → H^{r}(ℝ, ℂ)} {U : H^{r}(ℝ, ℂ)}
    (hreal : ∀ k, besselConj hr (u k) = u k)
    (hl2 : Tendsto (fun k ↦ (BesselPotentialSpace.inclusion hr (u k)).toLp) atTop
      (𝓝 (BesselPotentialSpace.inclusion hr U).toLp)) :
    besselConj hr U = U := by
  let C : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).compLpL 2 (volume : Measure ℝ)
  have hC_eq (v : H^{r}(ℝ, ℂ)) :
      C (BesselPotentialSpace.inclusion hr v).toLp =
        (BesselPotentialSpace.inclusion hr (besselConj hr v)).toLp := Lp.ext <| by
    filter_upwards [(Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).coeFn_compLp
        (BesselPotentialSpace.inclusion hr v).toLp,
      ae_eq_toLp_inclusion_besselConj hr v] with x h1 h2
    exact h1.trans h2.symm
  exact eq_of_inclusion_toLp_eq hr <| (hC_eq U).symm.trans <|
    tendsto_nhds_unique ((C.continuous.tendsto _).comp hl2)
      (hl2.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [hC_eq, hreal k])

private lemma ofReal_compLp_re_eq {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(ℝ, ℂ)) :
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp (BesselPotentialSpace.inclusion hr u).toLp) =
      (BesselPotentialSpace.inclusion hr (((2 : ℂ)⁻¹) • (u + besselConj hr u))).toLp := by
  refine Lp.ext ?_
  rw [map_smul, map_add, BesselPotentialSpace.toLp_smul, BesselPotentialSpace.toLp_add]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp
      (Complex.reCLM.compLp (BesselPotentialSpace.inclusion hr u).toLp),
    Complex.reCLM.coeFn_compLp (BesselPotentialSpace.inclusion hr u).toLp,
    Lp.coeFn_smul ((2 : ℂ)⁻¹)
      ((BesselPotentialSpace.inclusion hr u).toLp +
        (BesselPotentialSpace.inclusion hr (besselConj hr u)).toLp),
    Lp.coeFn_add (BesselPotentialSpace.inclusion hr u).toLp
      (BesselPotentialSpace.inclusion hr (besselConj hr u)).toLp,
    ae_eq_toLp_inclusion_besselConj hr u] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, h4, Pi.add_apply, h5]
  change (((((BesselPotentialSpace.inclusion hr u).toLp : ℝ → ℂ) x).re : ℝ) : ℂ) =
    (2 : ℂ)⁻¹ * (((BesselPotentialSpace.inclusion hr u).toLp : ℝ → ℂ) x +
      star (((BesselPotentialSpace.inclusion hr u).toLp : ℝ → ℂ) x))
  apply Complex.ext <;> simp; ring
private def besselToRealFracFun {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(ℝ, ℂ)) :
    RealFracSobolev ℝ r where
  toLp := Complex.reCLM.compLp (BesselPotentialSpace.inclusion hr u).toLp
  mem_sobolev := by
    rw [ofReal_compLp_re_eq hr u, toTemperedDistribution_inclusion_toLp hr]
    exact (((2 : ℂ)⁻¹) • (u + besselConj hr u)).memSobolev_toDistr
private lemma toBessel_besselToRealFracFun {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(ℝ, ℂ)) :
    (besselToRealFracFun hr u).toBessel = ((2 : ℂ)⁻¹) • (u + besselConj hr u) :=
  BesselPotentialSpace.ext <| by
    rw [toDistr_toBessel]
    change Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
      (Complex.reCLM.compLp (BesselPotentialSpace.inclusion hr u).toLp)) = _
    rw [ofReal_compLp_re_eq hr u, toTemperedDistribution_inclusion_toLp hr]

/-- Continuous real-linear projection `H^{r}(ℝ, ℂ) →L[ℝ] RealFracSobolev ℝ r` (`0 ≤ r`),
taking the real part of the underlying `L²` representative. -/
def besselToRealFrac {r : ℝ} (hr : 0 ≤ r) : H^{r}(ℝ, ℂ) →L[ℝ] RealFracSobolev ℝ r :=
  LinearMap.mkContinuous
    { toFun := besselToRealFracFun hr
      map_add' u v := RealFracSobolev.toLp_injective <| by
        change Complex.reCLM.compLp (BesselPotentialSpace.inclusion hr (u + v)).toLp =
          Complex.reCLM.compLp (BesselPotentialSpace.inclusion hr u).toLp +
            Complex.reCLM.compLp (BesselPotentialSpace.inclusion hr v).toLp
        rw [map_add, BesselPotentialSpace.toLp_add]
        exact map_add (Complex.reCLM.compLpL 2 (volume : Measure ℝ)) _ _
      map_smul' c u := RealFracSobolev.toLp_injective <| by
        rw [← Complex.coe_smul c u]
        change Complex.reCLM.compLp (BesselPotentialSpace.inclusion hr ((c : ℂ) • u)).toLp =
          c • Complex.reCLM.compLp (BesselPotentialSpace.inclusion hr u).toLp
        rw [map_smul, BesselPotentialSpace.toLp_smul, Complex.coe_smul]
        exact map_smul (Complex.reCLM.compLpL 2 (volume : Measure ℝ)) c _ }
    (Real.sqrt (1 + (2 * π) ^ (2 * r)))
    (fun u ↦ by
      refine (RealFracSobolev.norm_le_norm_toBessel hr (besselToRealFracFun hr u)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [toBessel_besselToRealFracFun hr u, norm_smul, norm_inv, Complex.norm_ofNat]
      calc (2 : ℝ)⁻¹ * ‖u + besselConj hr u‖
          ≤ (2 : ℝ)⁻¹ * (‖u‖ + ‖besselConj hr u‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = ‖u‖ := by rw [norm_besselConj hr u]; ring)
/-- `toLp` formula for `besselToRealFrac`. -/
@[simp]
theorem toLp_besselToRealFrac {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(ℝ, ℂ)) :
    (besselToRealFrac hr u).toLp =
      Complex.reCLM.compLp (BesselPotentialSpace.inclusion hr u).toLp := by rfl
/-- Complexification formula for `besselToRealFrac`. -/
theorem toBessel_besselToRealFrac {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(ℝ, ℂ)) :
    (besselToRealFrac hr u).toBessel = ((2 : ℂ)⁻¹) • (u + besselConj hr u) :=
  toBessel_besselToRealFracFun hr u
/-- `besselToRealFrac` is a left inverse to `RealFracSobolev.toBessel`. -/
@[simp]
theorem besselToRealFrac_toBessel {r : ℝ} (hr : 0 ≤ r) (u : RealFracSobolev ℝ r) :
    besselToRealFrac hr u.toBessel = u := by
  refine RealFracSobolev.toLp_injective (Lp.ext ?_)
  rw [toLp_besselToRealFrac, inclusion_toBessel_toLp hr u]
  filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp u.toLp),
    Complex.ofRealCLM.coeFn_compLp u.toLp] with x h1 h2
  rw [h1, h2]; simp
/-- Complexification of a real Sobolev function is invariant under `besselConj`. -/
theorem besselConj_toBessel {r : ℝ} (hr : 0 ≤ r) (u : RealFracSobolev ℝ r) :
    besselConj hr u.toBessel = u.toBessel := by
  refine eq_of_inclusion_toLp_eq hr (Lp.ext ?_)
  filter_upwards [ae_eq_toLp_inclusion_besselConj hr u.toBessel,
    (inclusion_toBessel_toLp hr u).symm ▸ Complex.ofRealCLM.coeFn_compLp u.toLp] with x h1 h2
  rw [h1, h2]; simp
/-- `toBessel ∘ besselToRealFrac` is the identity on conjugation-invariant `H^{r}(ℝ, ℂ)`
elements. -/
theorem toBessel_besselToRealFrac_of_conj_eq {r : ℝ} (hr : 0 ≤ r) {u : H^{r}(ℝ, ℂ)}
    (h : besselConj hr u = u) : (besselToRealFrac hr u).toBessel = u := by
  rw [toBessel_besselToRealFrac hr u, h, ← two_smul ℂ u, smul_smul]; norm_num
/-- `besselToRealFrac` commutes with Sobolev scale inclusions. -/
theorem inclusion_besselToRealFrac {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (u : H^{s}(ℝ, ℂ)) :
    FractionalSobolev.inclusion hrs (besselToRealFrac (hr.trans hrs) u) =
      besselToRealFrac hr (BesselPotentialSpace.inclusion hrs u) :=
  RealFracSobolev.toLp_injective <| by
    rw [FractionalSobolev.toLp_inclusion, toLp_besselToRealFrac, toLp_besselToRealFrac,
      inclusion_inclusion_bessel hr hrs u]
/-- Pointwise `C₀` compatibility of `RealFracSobolev.toBessel`. -/
theorem toZeroAtInftyCLM_toBessel_apply {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r)
    (u : RealFracSobolev ℝ r) (x : ℝ) :
    toZeroAtInftyCLM hr u.toBessel x = (FractionalSobolev.toZeroAtInfty hr u x : ℂ) := by
  have hr0 : 0 ≤ r := by rw [Module.finrank_self] at hr; push_cast at hr; linarith
  have heq : (toZeroAtInftyCLM hr u.toBessel : ℝ → ℂ) =
      fun y ↦ (FractionalSobolev.toZeroAtInfty hr u y : ℂ) := by
    refine (Continuous.ae_eq_iff_eq (volume : Measure ℝ) (toZeroAtInftyCLM hr u.toBessel).continuous
      (Complex.continuous_ofReal.comp (FractionalSobolev.toZeroAtInfty hr u).continuous)).mp ?_
    filter_upwards [ae_eq_toZeroAtInftyCLM hr u.toBessel,
      (inclusion_toBessel_toLp hr0 u).symm ▸ Complex.ofRealCLM.coeFn_compLp u.toLp,
      FractionalSobolev.coe_ae_eq_toZeroAtInfty hr u] with y h1 h2 h3
    change toZeroAtInftyCLM hr u.toBessel y = (FractionalSobolev.toZeroAtInfty hr u y : ℂ)
    rw [← h1, h2]; exact congrArg (Complex.ofReal : ℝ → ℂ) h3
  exact congrFun heq x
/-- Pointwise `C₀` evaluation of `besselToRealFrac`. -/
theorem toZeroAtInfty_besselToRealFrac_apply {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r)
    (u : H^{r}(ℝ, ℂ)) (x : ℝ) :
    FractionalSobolev.toZeroAtInfty hr
        (besselToRealFrac (by rw [Module.finrank_self] at hr; push_cast at hr; linarith) u) x =
      (toZeroAtInftyCLM hr u x).re := by
  apply Complex.ofReal_injective
  rw [← toZeroAtInftyCLM_toBessel_apply hr, toBessel_besselToRealFrac]
  simp only [map_smul, map_add, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, toZeroAtInftyCLM_besselConj_apply]
  apply Complex.ext <;> simp; ring
/-- Compatibility of `RealFracSobolev.toBessel` with spatial differentiation `derivCLM`. -/
theorem toBessel_derivCLM {s : ℝ} (hs : 1 ≤ s) (u : RealFracSobolev ℝ s) :
    (FractionalSobolev.derivCLM hs u).toBessel = besselLineDerivCLM s (1 : ℝ) u.toBessel :=
  BesselPotentialSpace.ext <| by
    rw [toDistr_toBessel, toDistr_besselLineDerivCLM, toDistr_toBessel,
      FractionalSobolev.toTemperedDistribution_derivCLM hs u]

private lemma memLp_c0MulLp1D (a : C₀(ℝ, ℂ)) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ a x * (h : ℝ → ℂ) x) 2 volume :=
  (Lp.memLp h).of_le_mul (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
    (.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_zeroAtInfty_apply_le_1d a x) (norm_nonneg _))
private lemma norm_c0MulLp1DFun_le (a : C₀(ℝ, ℂ)) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖(memLp_c0MulLp1D a h).toLp‖ ≤ ‖a‖ * ‖h‖ := by
  have h1 : eLpNorm ((memLp_c0MulLp1D a h).toLp : ℝ → ℂ) 2 volume ≤
      ENNReal.ofReal ‖a‖ * eLpNorm (h : ℝ → ℂ) 2 volume := by
    calc eLpNorm ((memLp_c0MulLp1D a h).toLp : ℝ → ℂ) 2 volume
        ≤ eLpNorm (‖a‖ • (h : ℝ → ℂ)) 2 volume :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ((memLp_c0MulLp1D a h).coeFn_toLp.mono
            fun x hx ↦ by
              rw [hx, norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg a)]
              exact mul_le_mul_of_nonneg_right (norm_zeroAtInfty_apply_le_1d a x) (norm_nonneg _))
      _ = ‖‖a‖‖ₑ * eLpNorm (h : ℝ → ℂ) 2 volume := eLpNorm_const_smul ‖a‖ (h : ℝ → ℂ) 2 volume
      _ = ENNReal.ofReal ‖a‖ * eLpNorm (h : ℝ → ℂ) 2 volume := by
          rw [Real.eNorm_eq_ofReal (norm_nonneg a)]
  rw [Lp.norm_def, Lp.norm_def]
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp h).eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg a)] at h2
/-- Continuous bilinear pointwise multiplication `C₀(ℝ, ℂ) →L[ℂ] L²(ℝ, ℂ) →L[ℂ] L²(ℝ, ℂ)`. -/
def c0MulLp1D :
    C₀(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous₂
    { toFun a :=
        { toFun h := (memLp_c0MulLp1D a h).toLp
          map_add' h₁ h₂ := Lp.ext <| by
            filter_upwards [(memLp_c0MulLp1D a (h₁ + h₂)).coeFn_toLp,
              Lp.coeFn_add (memLp_c0MulLp1D a h₁).toLp (memLp_c0MulLp1D a h₂).toLp,
              (memLp_c0MulLp1D a h₁).coeFn_toLp, (memLp_c0MulLp1D a h₂).coeFn_toLp,
              Lp.coeFn_add h₁ h₂] with x h1 h2 h3 h4 h5
            rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
          map_smul' c h := Lp.ext <| by
            filter_upwards [(memLp_c0MulLp1D a (c • h)).coeFn_toLp,
              Lp.coeFn_smul c (memLp_c0MulLp1D a h).toLp, (memLp_c0MulLp1D a h).coeFn_toLp,
              Lp.coeFn_smul c h] with x h1 h2 h3 h4
            simp only [RingHom.id_apply]
            rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
      map_add' a₁ a₂ := LinearMap.ext fun h ↦ Lp.ext <| by
        change ((memLp_c0MulLp1D (a₁ + a₂) h).toLp : ℝ → ℂ) =ᵐ[volume]
          (((memLp_c0MulLp1D a₁ h).toLp + (memLp_c0MulLp1D a₂ h).toLp : Lp ℂ 2 volume) : ℝ → ℂ)
        filter_upwards [(memLp_c0MulLp1D (a₁ + a₂) h).coeFn_toLp,
          Lp.coeFn_add (memLp_c0MulLp1D a₁ h).toLp (memLp_c0MulLp1D a₂ h).toLp,
          (memLp_c0MulLp1D a₁ h).coeFn_toLp, (memLp_c0MulLp1D a₂ h).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, FunLike.coe_add, Pi.add_apply, add_mul]
      map_smul' c a := LinearMap.ext fun h ↦ Lp.ext <| by
        change ((memLp_c0MulLp1D (c • a) h).toLp : ℝ → ℂ) =ᵐ[volume]
          ((c • (memLp_c0MulLp1D a h).toLp : Lp ℂ 2 volume) : ℝ → ℂ)
        filter_upwards [(memLp_c0MulLp1D (c • a) h).coeFn_toLp,
          Lp.coeFn_smul c (memLp_c0MulLp1D a h).toLp, (memLp_c0MulLp1D a h).coeFn_toLp]
          with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_assoc] }
    1 fun a h ↦ by
      change ‖(memLp_c0MulLp1D a h).toLp‖ ≤ 1 * ‖a‖ * ‖h‖
      simpa only [one_mul] using norm_c0MulLp1DFun_le a h
/-- Almost-everywhere evaluation of `c0MulLp1D`. -/
theorem coeFn_c0MulLp1D (a : C₀(ℝ, ℂ)) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (c0MulLp1D a h : ℝ → ℂ) =ᵐ[volume] fun x ↦ a x * (h : ℝ → ℂ) x :=
  (memLp_c0MulLp1D a h).coeFn_toLp
/-- Norm bound `‖c0MulLp1D a h‖ ≤ ‖a‖ * ‖h‖`. -/
theorem norm_c0MulLp1D_le (a : C₀(ℝ, ℂ)) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖c0MulLp1D a h‖ ≤ ‖a‖ * ‖h‖ :=
  norm_c0MulLp1DFun_le a h

private lemma scalar_ibp_diag_1d {s : ℝ} (hs : 3 / 2 < s) (b : H^{s}(ℝ, ℂ)) (v : H^{1}(ℝ, ℂ)) :
    ⟪(BesselPotentialSpace.inclusion zero_le_one v).toLp,
        c0MulLp1D (toZeroAtInftyCLM (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) b)
          (BesselPotentialSpace.inclusion (sub_nonneg.mpr le_rfl)
            (besselLineDerivCLM 1 (1 : ℝ) v)).toLp⟫_ℂ +
      ⟪(BesselPotentialSpace.inclusion (sub_nonneg.mpr le_rfl)
            (besselLineDerivCLM 1 (1 : ℝ) v)).toLp,
        c0MulLp1D (toZeroAtInftyCLM (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) b)
          (BesselPotentialSpace.inclusion zero_le_one v).toLp⟫_ℂ =
    -⟪(BesselPotentialSpace.inclusion zero_le_one v).toLp,
        c0MulLp1D (toZeroAtInftyCLM
            (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1))
            (besselLineDerivCLM s (1 : ℝ) b))
          (BesselPotentialSpace.inclusion zero_le_one v).toLp⟫_ℂ := by
  have hs0 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s)
  have hs1 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1)
  have hschwartz (φ χ : 𝓢(ℝ, ℂ)) :
      ⟪(BesselPotentialSpace.inclusion zero_le_one
            (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ)).toLp,
          c0MulLp1D (toZeroAtInftyCLM hs0 (SchwartzMap.toBesselPotentialSpaceCLM s 2 χ))
            (BesselPotentialSpace.inclusion (sub_nonneg.mpr le_rfl)
              (besselLineDerivCLM 1 (1 : ℝ)
                (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ))).toLp⟫_ℂ +
        ⟪(BesselPotentialSpace.inclusion (sub_nonneg.mpr le_rfl)
              (besselLineDerivCLM 1 (1 : ℝ)
                (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ))).toLp,
          c0MulLp1D (toZeroAtInftyCLM hs0 (SchwartzMap.toBesselPotentialSpaceCLM s 2 χ))
            (BesselPotentialSpace.inclusion zero_le_one
              (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ)).toLp⟫_ℂ =
      -⟪(BesselPotentialSpace.inclusion zero_le_one
            (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ)).toLp,
          c0MulLp1D (toZeroAtInftyCLM hs1
              (besselLineDerivCLM s (1 : ℝ) (SchwartzMap.toBesselPotentialSpaceCLM s 2 χ)))
            (BesselPotentialSpace.inclusion zero_le_one
              (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ)).toLp⟫_ℂ := by
    let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)
    let prodS : 𝓢(ℝ, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ φ
    have hibp := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
      (μ := (volume : Measure ℝ)) φ prodS L (1 : ℝ)
    have hleib (x : ℝ) : (∂_{(1 : ℝ)} prodS : 𝓢(ℝ, ℂ)) x =
        (∂_{(1 : ℝ)} χ : 𝓢(ℝ, ℂ)) x * φ x + χ x * (∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) x := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hfun : (prodS : ℝ → ℂ) = ⇑χ * ⇑φ := funext fun y ↦ by
        simp [prodS, SchwartzMap.pairing_apply_apply]
      rw [hfun, (χ.differentiableAt.hasFDerivAt.mul φ.differentiableAt.hasFDerivAt).fderiv]
      simp [smul_eq_mul]; ring
    have hpair (r : ℝ) (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r) (a c d : 𝓢(ℝ, ℂ)) :
        ⟪a.toLp 2 (volume : Measure ℝ),
          c0MulLp1D (toZeroAtInftyCLM hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 c))
            (d.toLp 2 (volume : Measure ℝ))⟫_ℂ = ∫ x : ℝ, star (a x) * (c x * d x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [a.coeFn_toLp 2 volume, coeFn_c0MulLp1D _ (d.toLp 2 volume),
        d.coeFn_toLp 2 volume] with x ha hc hd
      rw [ha, hc, hd, toZeroAtInftyCLM_toBesselPotentialSpaceCLM]
      change (c x * d x) * (starRingEnd ℂ) (a x) = _; rw [← Complex.star_def]; ring
    have htoLp (r : ℝ) (hr : 0 ≤ r) (f : 𝓢(ℝ, ℂ)) :
        (BesselPotentialSpace.inclusion hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 f)).toLp =
          f.toLp 2 (volume : Measure ℝ) := by
      rw [inclusion_toBesselPotentialSpaceCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    rw [besselLineDerivCLM_toBesselPotentialSpaceCLM, besselLineDerivCLM_toBesselPotentialSpaceCLM,
      htoLp, htoLp, hpair s hs0, hpair s hs0, hpair (s - 1) hs1]
    have hint_mul (f g : 𝓢(ℝ, ℂ)) : Integrable (fun x : ℝ ↦ star (φ x) * (f x * g x)) volume := by
      refine ((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g).integrable.norm.const_mul
        (SchwartzMap.seminorm ℝ 0 0 φ)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
      rw [norm_mul, norm_star]
      simpa [SchwartzMap.pairing_apply_apply] using mul_le_mul_of_nonneg_right
        (by simpa using SchwartzMap.le_seminorm ℝ 0 0 φ x) (norm_nonneg (f x * g x))
    have hlhs : ∫ x : ℝ, star (φ x) * (∂_{(1 : ℝ)} prodS : 𝓢(ℝ, ℂ)) x =
        (∫ x : ℝ, star (φ x) * ((∂_{(1 : ℝ)} χ : 𝓢(ℝ, ℂ)) x * φ x)) +
          ∫ x : ℝ, star (φ x) * (χ x * (∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) x) := by
      rw [← integral_add (hint_mul (∂_{(1 : ℝ)} χ) φ) (hint_mul χ (∂_{(1 : ℝ)} φ))]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hleib x, mul_add])
    have hrhs : (∫ x : ℝ, star ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) x) * prodS x) =
        ∫ x : ℝ, star ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) x) * (χ x * φ x) :=
      integral_congr_ae (.of_forall fun x ↦ by simp [prodS, SchwartzMap.pairing_apply_apply])
    change ∫ x : ℝ, star (φ x) * (∂_{(1 : ℝ)} prodS : 𝓢(ℝ, ℂ)) x =
      -∫ x : ℝ, star ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) x) * prodS x at hibp
    rw [hlhs, hrhs] at hibp
    exact eq_neg_of_add_eq_zero_left (by linear_combination eq_neg_iff_add_eq_zero.mp hibp)
  have hdense1 := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) (p := 2) 1
    ENNReal.ofNat_ne_top
  have hdenses := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) (p := 2) s
    ENNReal.ofNat_ne_top
  obtain ⟨vn, hvn_mem, hvn_lim⟩ :=
    mem_closure_iff_seq_limit.mp (hdense1.closure_eq ▸ Set.mem_univ v)
  obtain ⟨bn, hbn_mem, hbn_lim⟩ :=
    mem_closure_iff_seq_limit.mp (hdenses.closure_eq ▸ Set.mem_univ b)
  choose φn hφn using hvn_mem; choose χn hχn using hbn_mem
  have hφ_lim : Tendsto (fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φn k)) atTop (𝓝 v) :=
    by simpa only [hφn] using hvn_lim
  have hχ_lim : Tendsto (fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (χn k)) atTop (𝓝 b) :=
    by simpa only [hχn] using hbn_lim
  have htoLp_cont : Continuous (fun z : H^{0}(ℝ, ℂ) ↦ z.toLp) := by
    rw [show (fun z : H^{0}(ℝ, ℂ) ↦ z.toLp) = ⇑(toLpₗᵢ ℝ ℂ 0 2) from
      funext fun z ↦ (toLpₗᵢ_apply z).symm]
    exact (toLpₗᵢ ℝ ℂ 0 2).continuous
  have hv0 :=
    ((htoLp_cont.comp (BesselPotentialSpace.inclusion zero_le_one).continuous).tendsto v).comp
      hφ_lim
  have hdv := ((htoLp_cont.comp ((BesselPotentialSpace.inclusion
    (sub_nonneg.mpr le_rfl)).continuous.comp (besselLineDerivCLM 1 (1 : ℝ)).continuous)).tendsto
      v).comp hφ_lim
  have hb0 := ((toZeroAtInftyCLM hs0).continuous.tendsto b).comp hχ_lim
  have hdb := (((toZeroAtInftyCLM hs1).continuous.comp
    (besselLineDerivCLM s (1 : ℝ)).continuous).tendsto b).comp hχ_lim
  have hL1 := Filter.Tendsto.inner (𝕜 :=
    ℂ) hv0 ((c0MulLp1D.continuous₂.tendsto _).comp (hb0.prodMk_nhds hdv))
  have hL2 := Filter.Tendsto.inner (𝕜 :=
    ℂ) hdv ((c0MulLp1D.continuous₂.tendsto _).comp (hb0.prodMk_nhds hv0))
  have hR := (Filter.Tendsto.inner (𝕜 :=
    ℂ) hv0 ((c0MulLp1D.continuous₂.tendsto _).comp (hdb.prodMk_nhds hv0))).neg
  exact tendsto_nhds_unique (hL1.add hL2) (hR.congr fun k ↦ (hschwartz (φn k) (χn k)).symm)

/-- Real-valued scalar integration-by-parts bound on `H^s(ℝ, ℂ) × H^1(ℝ, ℂ)` (`3 / 2 < s`):
`|Re ⟨v, b ∂_x v⟩_{L²}| ≤ (1 / 2) ‖∂_x b‖_{C₀} ‖v‖_{L²}²` for conjugation-invariant `b`. -/
theorem abs_re_inner_c0MulLp1D_lineDeriv_le {s : ℝ} (hs : 3 / 2 < s) {b : H^{s}(ℝ, ℂ)}
    (hbreal : besselConj (by linarith) b = b) (v : H^{1}(ℝ, ℂ)) :
    |(⟪(BesselPotentialSpace.inclusion zero_le_one v).toLp,
        c0MulLp1D (toZeroAtInftyCLM (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) b)
          (BesselPotentialSpace.inclusion (sub_nonneg.mpr le_rfl)
            (besselLineDerivCLM 1 (1 : ℝ) v)).toLp⟫_ℂ).re| ≤
      (1 / 2) * ‖toZeroAtInftyCLM
        (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1))
        (besselLineDerivCLM s (1 : ℝ) b)‖ *
        ‖(BesselPotentialSpace.inclusion zero_le_one v).toLp‖ ^ 2 := by
  set hs0 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s)
  set hs1 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1)
  set b₀ := toZeroAtInftyCLM hs0 b
  set db₀ := toZeroAtInftyCLM hs1 (besselLineDerivCLM s (1 : ℝ) b)
  set v₀ := (BesselPotentialSpace.inclusion zero_le_one v).toLp
  set dv := (BesselPotentialSpace.inclusion (sub_nonneg.mpr le_rfl)
    (besselLineDerivCLM 1 (1 : ℝ) v)).toLp
  have hstar_b (x : ℝ) : star (b₀ x) = b₀ x := by
    rw [← toZeroAtInftyCLM_besselConj_apply hs0 b x, hbreal]
  have hsymm : (⟪dv, c0MulLp1D b₀ v₀⟫_ℂ).re = (⟪v₀, c0MulLp1D b₀ dv⟫_ℂ).re := by
    have hconj : ⟪dv, c0MulLp1D b₀ v₀⟫_ℂ = (starRingEnd ℂ) ⟪v₀, c0MulLp1D b₀ dv⟫_ℂ := by
      rw [inner_conj_symm, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_c0MulLp1D b₀ v₀, coeFn_c0MulLp1D b₀ dv] with x h1 h2
      rw [h1, h2]
      change (b₀ x * (v₀ : ℝ → ℂ) x) * (starRingEnd ℂ) ((dv : ℝ → ℂ) x) =
        ((v₀ : ℝ → ℂ) x) * (starRingEnd ℂ) (b₀ x * (dv : ℝ → ℂ) x)
      rw [map_mul, ← Complex.star_def, hstar_b x]; ring
    rw [hconj, Complex.conj_re]
  have hibp := congrArg Complex.re (scalar_ibp_diag_1d hs b v)
  simp only [Complex.add_re, Complex.neg_re] at hibp
  have heq : (⟪v₀, c0MulLp1D b₀ dv⟫_ℂ).re = -((1 / 2) * (⟪v₀, c0MulLp1D db₀ v₀⟫_ℂ).re) := by
    change (⟪v₀, c0MulLp1D b₀ dv⟫_ℂ).re + (⟪dv, c0MulLp1D b₀ v₀⟫_ℂ).re =
      -(⟪v₀, c0MulLp1D db₀ v₀⟫_ℂ).re at hibp
    linarith
  rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |(⟪v₀, c0MulLp1D db₀ v₀⟫_ℂ).re|
      ≤ ‖⟪v₀, c0MulLp1D db₀ v₀⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v₀‖ * ‖c0MulLp1D db₀ v₀‖ := norm_inner_le_norm _ _
    _ ≤ ‖v₀‖ * (‖db₀‖ * ‖v₀‖) :=
      mul_le_mul_of_nonneg_left (norm_c0MulLp1D_le db₀ v₀) (norm_nonneg _)
    _ = ‖db₀‖ * ‖v₀‖ ^ 2 := by ring

private lemma chMollLiftToH1_memLp (s ε : ℝ) (hε : 0 < ε) (u : H^{s}(ℝ, ℂ)) :
    MemLp (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      ((𝓕 (kmMollCLM s ε u).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      ((𝓕 (kmMollCLM s ε u).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) volume :=
    (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  refine ((Lp.memLp (𝓕 (kmMollCLM s ε u).toLp : Lp ℂ 2 volume)).norm.const_mul
    (Real.sqrt (1 + (2 / ε) ^ 2))).mono' hmeas ?_
  filter_upwards [fourier_toLp_kmMollCLM_ae_eq s ε u] with ξ hξ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  by_cases hξ_le : ‖ξ‖ ≤ 2 / ε
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ξ])
  · push Not at hξ_le
    have h0 : kmBump ℝ (ε • ξ) = 0 := (kmBump ℝ).zero_of_le_dist <| by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le, kmBump_rOut]
      exact ((div_lt_iff₀' hε).mp hξ_le).le
    rw [hξ, kmMollSymbol_apply, h0, Complex.ofReal_zero, zero_mul, norm_zero, mul_zero, mul_zero]
/-- `H¹` lift of a mollified Bessel potential `kmMollCLM s ε u` (`ε > 0`) on `ℝ`. -/
def chMollLiftToH1 (s ε : ℝ) (hε : 0 < ε) (u : H^{s}(ℝ, ℂ)) : H^{1}(ℝ, ℂ) :=
  (exists_bessel_of_memLp_weight_fourier (r := 1) zero_le_one (kmMollCLM s ε u).toLp
    (chMollLiftToH1_memLp s ε hε u)).choose
/-- `L²` identification of `chMollLiftToH1`. -/
theorem inclusion_chMollLiftToH1_toLp (s ε : ℝ) (hε : 0 < ε) (u : H^{s}(ℝ, ℂ)) :
    (BesselPotentialSpace.inclusion zero_le_one (chMollLiftToH1 s ε hε u)).toLp =
      (kmMollCLM s ε u).toLp :=
  (exists_bessel_of_memLp_weight_fourier (r := 1) zero_le_one (kmMollCLM s ε u).toLp
    (chMollLiftToH1_memLp s ε hε u)).choose_spec.1
/-- Spatial derivative identification of `chMollLiftToH1`:
`∂_x (chMollLiftToH1 s ε hε u) = kmMollLiftCLM s ε hε (∂_x u)` in `L²`. -/
theorem lineDeriv_chMollLiftToH1_toLp (s ε : ℝ) (hε : 0 < ε) (u : H^{s}(ℝ, ℂ)) :
    (BesselPotentialSpace.inclusion (sub_nonneg.mpr le_rfl)
        (besselLineDerivCLM 1 (1 : ℝ) (chMollLiftToH1 s ε hε u))).toLp =
      (kmMollLiftCLM s ε hε (besselLineDerivCLM s (1 : ℝ) u)).toLp := by
  let g : ℝ → ℂ := fun ξ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) * kmMollSymbol ε ξ
  have hg_tg : g.HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const (2 * Real.pi * Complex.I)).mul
      Complex.ofRealCLM.hasTemperateGrowth).mul (hasTemperateGrowth_kmMollSymbol ε)
  have hC_nn : 0 ≤ 2 * Real.pi * (2 / ε) := by positivity
  have hg_bd (ξ : ℝ) : ‖g ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((s - s) / 2) ≤ 2 * Real.pi * (2 / ε) := by
    simp only [sub_self, zero_div, Real.rpow_zero, mul_one, g]; rw [norm_mul]
    by_cases hξ : ‖ξ‖ ≤ 2 / ε
    · have hnorm : ‖2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ ≤ 2 * Real.pi * (2 / ε) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left hξ (by positivity)
      exact (mul_le_mul hnorm (norm_kmMollSymbol_le_one ε ξ) (norm_nonneg _)
        (by positivity)).trans_eq
        (mul_one _)
    · push Not at hξ
      have h0 : kmBump ℝ (ε • ξ) = 0 := (kmBump ℝ).zero_of_le_dist <| by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le, kmBump_rOut]
        exact ((div_lt_iff₀' hε).mp hξ).le
      rw [kmMollSymbol_apply, h0, Complex.ofReal_zero, norm_zero, mul_zero]; exact hC_nn
  let T : H^{s}(ℝ, ℂ) →L[ℂ] H^{s}(ℝ, ℂ) := fourierMultBesselCLM s s g hg_tg hC_nn hg_bd
  have hclm : kmMollLiftCLM (E := ℝ) s ε hε ∘L besselLineDerivCLM s (1 : ℝ) = T := by
    refine BesselPotentialSpace.continuousLinearMap_ext (E := ℝ) (F := ℂ)
      ENNReal.ofNat_ne_top fun φ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, besselLineDerivCLM_toBesselPotentialSpaceCLM,
      kmMollLiftCLM_toBesselPotentialSpaceCLM, T, fourierMultBesselCLM_toBesselPotentialSpaceCLM]
    congr 1; rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierMultiplierCLM_apply]
    congr 1; ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_kmMollSymbol ε),
      SchwartzMap.smulLeftCLM_apply_apply hg_tg, SchwartzMap.fourier_lineDerivOp_eq]
    have hlin : (fun x : ℝ ↦ x).HasTemperateGrowth := by fun_prop
    simp only [smul_apply, smul_eq_mul, g, RCLike.inner_apply, conj_trivial, one_mul]
    rw [SchwartzMap.smulLeftCLM_apply_apply hlin, Complex.real_smul]
    ring
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change (𝓕 (BesselPotentialSpace.inclusion (sub_nonneg.mpr le_rfl)
      (besselLineDerivCLM 1 (1 : ℝ) (chMollLiftToH1 s ε hε u))).toLp : Lp ℂ 2 volume) =
    (𝓕 (kmMollLiftCLM s ε hε (besselLineDerivCLM s (1 : ℝ) u)).toLp : Lp ℂ 2 volume)
  rw [show kmMollLiftCLM s ε hε (besselLineDerivCLM s (1 : ℝ) u) = T u from
    DFunLike.congr_fun hclm u]
  apply Lp.ext
  have h1 := fourier_inclusion_besselLineDerivCLM_ae_eq (s := 1) le_rfl (1 : ℝ)
    (chMollLiftToH1 s ε hε u)
  rw [inclusion_chMollLiftToH1_toLp] at h1
  filter_upwards [h1, fourier_toLp_kmMollCLM_ae_eq s ε u,
    fourier_toLp_fourierMultBesselCLM_ae_eq s s g hg_tg hC_nn hg_bd u] with ξ hξ1 hξ2 hξ3
  rw [hξ1, hξ2, hξ3]
  simp only [sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one, mul_one, smul_eq_mul, g,
    RCLike.inner_apply, conj_trivial, one_mul]
  ring

/-- Weak `H^s(ℝ, ℂ)` convergence along any filter from `L²` convergence and a uniform `H^s`
norm bound. -/
theorem tendsto_inner_toLp_of_tendsto_l2_norm_le {ι : Type*} {l : Filter ι} {s R : ℝ}
    (hs0 : 0 ≤ s) (hR : 0 ≤ R) {u : ι → H^{s}(ℝ, ℂ)} {u₀ : H^{s}(ℝ, ℂ)}
    (hbd : ∀ᶠ i in l, ‖u i‖ ≤ R) (hu₀_bd : ‖u₀‖ ≤ R)
    (hl2 : Tendsto (fun i ↦ (BesselPotentialSpace.inclusion hs0 (u i)).toLp) l
      (𝓝 (BesselPotentialSpace.inclusion hs0 u₀).toLp))
    (w : H^{s}(ℝ, ℂ)) :
    Tendsto (fun i ↦ ⟪(u i).toLp, w.toLp⟫_ℂ) l (𝓝 ⟪u₀.toLp, w.toLp⟫_ℂ) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.eventually_nhds_iff.mp <|
    Metric.tendsto_nhds.mp (tendsto_kmMollCLM s w) (δ / (4 * R + 1)) (div_pos hδ (by positivity))
  set ε : ℝ := ρ / 2; have hε : 0 < ε := half_pos hρ
  have hw_tail : ‖kmMollCLM s ε w - w‖ < δ / (4 * R + 1) := by
    simpa [dist_eq_norm] using hρ_sub (show dist ε 0 < ρ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]; dsimp only [ε]; linarith)
  set wε : H^{s}(ℝ, ℂ) := kmMollCLM s ε w
  have hmem_g : MemLp (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      ((𝓕 wε.toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((𝓕 wε.toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) volume :=
      (Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_norm.pow 2)).rpow_const
          fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    refine ((Lp.memLp (𝓕 wε.toLp : Lp ℂ 2 (volume : Measure ℝ))).norm.const_mul
      ((1 + (2 / ε) ^ 2) ^ (s / 2))).mono' hmeas ?_
    filter_upwards [fourier_toLp_kmMollCLM_ae_eq s ε w] with ξ hξ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    by_cases hξ_le : ‖ξ‖ ≤ 2 / ε
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ξ]) (by linarith))
        (norm_nonneg _)
    · push Not at hξ_le
      have h0 : kmBump ℝ (ε • ξ) = 0 := (kmBump ℝ).zero_of_le_dist <| by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le, kmBump_rOut]
        exact ((div_lt_iff₀' hε).mp hξ_le).le
      dsimp only [wε]
      rw [hξ, kmMollSymbol_apply, h0, Complex.ofReal_zero, zero_mul, norm_zero, mul_zero, mul_zero]
  let gε : Lp ℂ 2 (volume : Measure ℝ) := hmem_g.toLp _
  have hpair (v : H^{s}(ℝ, ℂ)) :
      ⟪v.toLp, wε.toLp⟫_ℂ = ⟪𝓕 (BesselPotentialSpace.inclusion hs0 v).toLp, gε⟫_ℂ := by
    rw [← Lp.inner_fourier_eq v.toLp wε.toLp, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [fourier_toLp_ae_eq_weight_mul_fourier_inclusion hs0 v,
      hmem_g.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  have hlow : Tendsto (fun i ↦ ⟪𝓕 (BesselPotentialSpace.inclusion hs0 (u i)).toLp, gε⟫_ℂ) l
      (𝓝 ⟪𝓕 (BesselPotentialSpace.inclusion hs0 u₀).toLp, gε⟫_ℂ) :=
    ((continuous_id.inner continuous_const).tendsto _).comp
      (((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto _).comp hl2)
  filter_upwards [hbd, Metric.tendsto_nhds.mp hlow (δ / 2) (half_pos hδ)] with i hi_bd hi_low
  rw [Complex.dist_eq] at hi_low ⊢
  have hsplit : ⟪(u i).toLp, w.toLp⟫_ℂ - ⟪u₀.toLp, w.toLp⟫_ℂ =
      ⟪(u i).toLp - u₀.toLp, w.toLp - wε.toLp⟫_ℂ +
        (⟪𝓕 (BesselPotentialSpace.inclusion hs0 (u i)).toLp, gε⟫_ℂ -
          ⟪𝓕 (BesselPotentialSpace.inclusion hs0 u₀).toLp, gε⟫_ℂ) := by
    rw [← hpair (u i), ← hpair u₀, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  rw [hsplit]
  have hdiff_u : ‖(u i).toLp - u₀.toLp‖ ≤ 2 * R := by
    calc ‖(u i).toLp - u₀.toLp‖ ≤ ‖(u i).toLp‖ + ‖u₀.toLp‖ := norm_sub_le _ _
      _ = ‖u i‖ + ‖u₀‖ := by rw [norm_toLp_eq, norm_toLp_eq]
      _ ≤ 2 * R := by linarith
  have hdiff_w : ‖w.toLp - wε.toLp‖ ≤ δ / (4 * R + 1) := by
    rw [norm_sub_rev, ← BesselPotentialSpace.toLp_sub, norm_toLp_eq]; exact hw_tail.le
  have htail : ‖⟪(u i).toLp - u₀.toLp, w.toLp - wε.toLp⟫_ℂ‖ < δ / 2 := by
    calc ‖⟪(u i).toLp - u₀.toLp, w.toLp - wε.toLp⟫_ℂ‖
        ≤ ‖(u i).toLp - u₀.toLp‖ * ‖w.toLp - wε.toLp‖ := norm_inner_le_norm _ _
      _ ≤ (2 * R) * (δ / (4 * R + 1)) :=
          mul_le_mul hdiff_u hdiff_w (norm_nonneg _) (by positivity)
      _ < δ / 2 := by rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Strong `H^s(ℝ, ℂ)` convergence from `L²` convergence, a uniform `H^s` bound, and the upper
norm-squared bound `limsup ‖u i‖² ≤ ‖u₀‖²`. -/
theorem tendsto_hs_of_tendsto_l2_and_norm_sq {ι : Type*} {l : Filter ι} {s R : ℝ}
    (hs0 : 0 ≤ s) (hR : 0 ≤ R) {u : ι → H^{s}(ℝ, ℂ)} {u₀ : H^{s}(ℝ, ℂ)}
    (hbd : ∀ᶠ i in l, ‖u i‖ ≤ R) (hu₀_bd : ‖u₀‖ ≤ R)
    (hl2 : Tendsto (fun i ↦ (BesselPotentialSpace.inclusion hs0 (u i)).toLp) l
      (𝓝 (BesselPotentialSpace.inclusion hs0 u₀).toLp))
    (hlimsup : ∀ η > 0, ∀ᶠ i in l, ‖u i‖ ^ 2 ≤ ‖u₀‖ ^ 2 + η) :
    Tendsto u l (𝓝 u₀) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have h0 : (⟪u₀.toLp, u₀.toLp⟫_ℂ).re = ‖u₀‖ ^ 2 := by
    simpa only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re, norm_toLp_eq] using
      congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u₀.toLp)
  have hre : Tendsto (fun i ↦ (⟪(u i).toLp, u₀.toLp⟫_ℂ).re) l (𝓝 (‖u₀‖ ^ 2)) :=
    h0 ▸ (Complex.continuous_re.tendsto _).comp
      (tendsto_inner_toLp_of_tendsto_l2_norm_le hs0 hR hbd hu₀_bd hl2 u₀)
  filter_upwards [hlimsup (ε ^ 2 / 2) (by positivity),
    Metric.tendsto_nhds.mp hre (ε ^ 2 / 4) (by positivity)] with i hhi hre_i
  rw [dist_eq_norm]; rw [Real.dist_eq, abs_lt] at hre_i
  have hexp : ‖u i - u₀‖ ^ 2 = ‖u i‖ ^ 2 - 2 * (⟪(u i).toLp, u₀.toLp⟫_ℂ).re + ‖u₀‖ ^ 2 := by
    rw [← norm_toLp_eq (u i - u₀), BesselPotentialSpace.toLp_sub, norm_sub_sq (𝕜 := ℂ),
      norm_toLp_eq, norm_toLp_eq]; rfl
  have hsq : ‖u i - u₀‖ ^ 2 < ε ^ 2 := by linarith
  nlinarith [norm_nonneg (u i - u₀)]

/-! ### 2. Helmholtz-Derivative Fourier Multiplier `helmholtzDerivCLM` -/

/-- Fourier symbol `2 π i ξ / (1 + (2 π ξ)²)` of `∂_x (1 - ∂_x²)⁻¹`. -/
def helmholtzDerivSymbol (ξ : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I * (ξ : ℂ)) / (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2)
/-- Definitional formula for `helmholtzDerivSymbol`. -/
theorem helmholtzDerivSymbol_def :
    helmholtzDerivSymbol = fun ξ : ℝ ↦
      (2 * Real.pi * Complex.I * (ξ : ℂ)) / (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) := by rfl
/-- Evaluation formula for `helmholtzDerivSymbol`. -/
@[simp]
theorem helmholtzDerivSymbol_apply (ξ : ℝ) :
    helmholtzDerivSymbol ξ =
      (2 * Real.pi * Complex.I * (ξ : ℂ)) / (1 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) := by rfl
/-- `helmholtzDerivSymbol` has temperate growth on `ℝ`. -/
theorem hasTemperateGrowth_helmholtzDerivSymbol : helmholtzDerivSymbol.HasTemperateGrowth := by
  have hbr : (fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ ((-1 : ℝ))).HasTemperateGrowth := by
    simpa only [show (-2 : ℝ) / 2 = -1 by norm_num] using
      (by fun_prop : (fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2)).HasTemperateGrowth)
  have hinv : (fun ξ : ℝ ↦ (1 + (2 * Real.pi * ξ) ^ 2)⁻¹).HasTemperateGrowth := by
    have heq : (fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ ((-1 : ℝ))) ∘
        ⇑((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) =
        fun ξ : ℝ ↦ (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := funext fun ξ ↦ by
      simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, Real.norm_eq_abs, sq_abs, Real.rpow_neg_one]
    exact heq ▸ hbr.comp ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  have hprod : ((fun _ : ℝ ↦ 2 * Real.pi * Complex.I) * ⇑Complex.ofRealCLM) *
      (⇑Complex.ofRealCLM ∘ fun ξ : ℝ ↦ (1 + (2 * Real.pi * ξ) ^ 2)⁻¹) = helmholtzDerivSymbol :=
    funext fun ξ ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, Complex.ofRealCLM_apply,
        helmholtzDerivSymbol_apply, div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_pow]
  exact hprod ▸ (((Function.HasTemperateGrowth.const (2 * Real.pi * Complex.I)).mul
    Complex.ofRealCLM.hasTemperateGrowth).mul (Complex.ofRealCLM.hasTemperateGrowth.comp hinv))

private lemma norm_helmholtzDerivSymbol_mul_bracket_le (r ξ : ℝ) :
    ‖helmholtzDerivSymbol ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((r - (r - 1)) / 2) ≤ 1 := by
  have hden_pos : (0 : ℝ) < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
  have hnorm : ‖helmholtzDerivSymbol ξ‖ = (2 * Real.pi * |ξ|) / (1 + (2 * Real.pi * ξ) ^ 2) := by
    rw [helmholtzDerivSymbol_apply, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  rw [hnorm, show (r - (r - 1)) / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
    div_mul_eq_mul_div, div_le_one hden_pos]
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  have hsq : (2 * Real.pi * |ξ| * Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ 2 ≤
      (1 + (2 * Real.pi * ξ) ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs, mul_pow, sq_abs]
    have h1 : (2 * Real.pi) ^ 2 * ξ ^ 2 * ξ ^ 2 ≤ ((2 * Real.pi) ^ 2 * ξ ^ 2) ^ 2 := by
      have : (2 * Real.pi) ^ 2 ≤ (2 * Real.pi) ^ 2 * (2 * Real.pi) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (ξ ^ 2)]
    nlinarith [sq_nonneg ξ, sq_nonneg (2 * Real.pi * ξ)]
  nlinarith [Real.sqrt_nonneg (1 + ‖ξ‖ ^ 2), abs_nonneg ξ, Real.pi_pos]
/-- Bounded order-`(-1)` Helmholtz-derivative Fourier multiplier
`∂_x (1 - ∂_x²)⁻¹ : H^{r - 1}(ℝ, ℂ) →L[ℂ] H^{r}(ℝ, ℂ)`. -/
def helmholtzDerivCLM (r : ℝ) : H^{r - 1}(ℝ, ℂ) →L[ℂ] H^{r}(ℝ, ℂ) :=
  fourierMultBesselCLM (r - 1) r helmholtzDerivSymbol hasTemperateGrowth_helmholtzDerivSymbol
    zero_le_one (norm_helmholtzDerivSymbol_mul_bracket_le r)
/-- Operator norm bound `‖helmholtzDerivCLM r‖ ≤ 1`. -/
theorem norm_helmholtzDerivCLM_le (r : ℝ) : ‖helmholtzDerivCLM r‖ ≤ 1 :=
  norm_fourierMultBesselCLM_le (r - 1) r helmholtzDerivSymbol
    hasTemperateGrowth_helmholtzDerivSymbol zero_le_one
    (norm_helmholtzDerivSymbol_mul_bracket_le r)
/-- `helmholtzDerivCLM` commutes with Sobolev scale inclusions. -/
theorem inclusion_helmholtzDerivCLM {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (v : H^{r₂ - 1}(ℝ, ℂ)) :
    BesselPotentialSpace.inclusion h (helmholtzDerivCLM r₂ v) =
      helmholtzDerivCLM r₁ (BesselPotentialSpace.inclusion (by linarith) v) := by
  have hclm : BesselPotentialSpace.inclusion h ∘L helmholtzDerivCLM r₂ =
      helmholtzDerivCLM r₁ ∘L BesselPotentialSpace.inclusion (by linarith) :=
    BesselPotentialSpace.continuousLinearMap_ext (E := ℝ) (F := ℂ) ENNReal.ofNat_ne_top fun φ ↦ by
      simp [helmholtzDerivCLM, fourierMultBesselCLM_toBesselPotentialSpaceCLM]
  exact DFunLike.congr_fun hclm v
private lemma helmholtzDerivSymbol_neg (ξ : ℝ) :
    helmholtzDerivSymbol (-ξ) = star (helmholtzDerivSymbol ξ) := by
  rw [helmholtzDerivSymbol_apply, helmholtzDerivSymbol_apply, Complex.star_def, map_div₀, map_add,
    map_one, map_pow, Complex.conj_ofReal, map_mul, map_mul, map_mul, map_ofNat,
      Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring
/-- `helmholtzDerivCLM` commutes with complex conjugation `besselConj`. -/
theorem besselConj_helmholtzDerivCLM {r : ℝ} (hr : 1 ≤ r) (v : H^{r - 1}(ℝ, ℂ)) :
    besselConj (by linarith) (helmholtzDerivCLM r v) =
      helmholtzDerivCLM r (besselConj (by linarith) v) :=
  besselConj_of_schwartz_fourierMult (by linarith) (by linarith) (helmholtzDerivCLM r)
    helmholtzDerivSymbol hasTemperateGrowth_helmholtzDerivSymbol
    (fun φ ↦ fourierMultBesselCLM_toBesselPotentialSpaceCLM _ _ _ _ _ _ φ)
    helmholtzDerivSymbol_neg v

/-- Explicit Fourier transform of the Helmholtz-derivative kernel:
`𝓕 (helmholtzDerivKernel) ξ = 2 π i ξ / (1 + (2 π ξ)²)`. -/
theorem fourier_helmholtzDerivKernel (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (helmholtzDerivKernel x : ℂ)) ξ = helmholtzDerivSymbol ξ := by
  set b : ℝ := -(2 * Real.pi * ξ)
  have hrew : 𝓕 (fun x : ℝ ↦ (helmholtzDerivKernel x : ℂ)) ξ =
      ∫ x : ℝ, Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I) * (helmholtzDerivKernel x : ℂ) := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change Complex.exp ((↑(-2 * Real.pi * (inner ℝ x ξ : ℝ)) * Complex.I)) •
      (helmholtzDerivKernel x : ℂ) = _
    rw [smul_eq_mul]; congr 2
    simp only [b, RCLike.inner_apply, starRingEnd_apply, star_trivial]; push_cast; ring
  rw [hrew]
  have hint : Integrable (fun x : ℝ ↦
      Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I) * (helmholtzDerivKernel x : ℂ)) volume := by
    refine integrable_helmholtzDerivKernel.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          integrable_helmholtzDerivKernel.aestronglyMeasurable)) (.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real,
      show (b : ℂ) * (x : ℂ) * Complex.I = (((b * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint.integrableOn hint.integrableOn]
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hm : ∀ᵐ x : ℝ ∂volume, x ∈ Iic (0 : ℝ) →
      Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I) * (helmholtzDerivKernel x : ℂ) =
        (2 : ℂ)⁻¹ * Complex.exp (((1 : ℂ) + (b : ℂ) * Complex.I) * (x : ℂ)) := by
    filter_upwards [hne0] with x hx0 hxle
    rw [helmholtzDerivKernel_of_neg (lt_of_le_of_ne hxle hx0), Complex.ofReal_div,
      Complex.ofReal_ofNat]
    have hexp := exp_mul_I_mul_ofReal_exp_mul b 1 x
    simp only [one_mul, Complex.ofReal_one] at hexp
    rw [div_eq_mul_inv, mul_comm _ (2 : ℂ)⁻¹, ← mul_assoc, mul_comm _ (2 : ℂ)⁻¹, mul_assoc, hexp]
  have hp : EqOn (fun x : ℝ ↦
        Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I) * (helmholtzDerivKernel x : ℂ))
      (fun x : ℝ ↦ -((2 : ℂ)⁻¹) * Complex.exp ((-(1 : ℂ) + (b : ℂ) * Complex.I) * (x : ℂ)))
      (Ioi 0) := fun x hx ↦ by
    dsimp only
    rw [helmholtzDerivKernel_of_pos (mem_Ioi.mp hx), Complex.ofReal_div, Complex.ofReal_ofNat]
    have hexp := exp_mul_I_mul_ofReal_exp_mul b (-1) x
    simp only [neg_one_mul, Complex.ofReal_neg, Complex.ofReal_one] at hexp
    rw [show ((-Real.exp (-x) : ℝ) : ℂ) = -(Real.exp (-x) : ℂ) from Complex.ofReal_neg _]
    calc Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I) * (-(Real.exp (-x) : ℂ) / 2)
        = -((2 : ℂ)⁻¹) *
            (Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I) * (Real.exp (-x) : ℂ)) := by ring
      _ = -((2 : ℂ)⁻¹) * Complex.exp ((-(1 : ℂ) + (b : ℂ) * Complex.I) * (x : ℂ)) := by rw [hexp]
  rw [setIntegral_congr_ae measurableSet_Iic hm, setIntegral_congr_fun measurableSet_Ioi hp,
    integral_const_mul, integral_const_mul,
    integral_exp_mul_complex_Iic (by simp : 0 < ((1 : ℂ) + (b : ℂ) * Complex.I).re),
    integral_exp_mul_complex_Ioi (by simp : (-(1 : ℂ) + (b : ℂ) * Complex.I).re < 0)]
  have hne₁ : (1 : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
    simpa using Complex.ofReal_add_mul_I_ne_zero one_ne_zero b
  have hne₂ : -(1 : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
    simpa using Complex.ofReal_add_mul_I_ne_zero (neg_ne_zero.mpr one_ne_zero) b
  have hden : (1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
    simpa using Complex.ofReal_ne_zero.mpr hpos.ne'
  have hb : (b : ℂ) = -((2 * Real.pi * ξ : ℝ) : ℂ) := by dsimp only [b]; push_cast; ring
  have hprod : ((1 : ℂ) + (b : ℂ) * Complex.I) * (-(1 : ℂ) + (b : ℂ) * Complex.I) =
      -((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) := by
    rw [hb]; linear_combination (((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) * Complex.I_sq
  rw [helmholtzDerivSymbol_apply]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hsum : (2 : ℂ)⁻¹ * (1 / (1 + (b : ℂ) * Complex.I)) +
      -((2 : ℂ)⁻¹) * (-(1 : ℂ) / (-(1 : ℂ) + (b : ℂ) * Complex.I)) =
      ((b : ℂ) * Complex.I) / (((1 : ℂ) + (b : ℂ) * Complex.I) *
        (-(1 : ℂ) + (b : ℂ) * Complex.I)) := by
    field_simp [hne₁, hne₂]; ring
  rw [hsum, hprod, hb, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hden]

private lemma memLp_helmholtzDerivKernel_two : MemLp helmholtzDerivKernel 2 volume := by
  have h2 : MemLp (fun x : ℝ ↦ Real.exp (-|x|)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (Real.continuous_exp.comp continuous_abs.neg).aestronglyMeasurable).mpr <|
      (integrable_exp_neg_mul_abs two_pos).congr (.of_forall fun x ↦ by
        dsimp only [Function.comp_apply, Pi.neg_apply]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]; ring_nf)
  refine (h2.norm.const_mul (1 / 2 : ℝ)).mono'
    integrable_helmholtzDerivKernel.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle := abs_helmholtzDerivKernel_le_helmholtzGreen x
  rw [helmholtzGreen_def] at hle; linarith

private lemma toZeroAtInftyCLM_helmholtzDerivCLM_schwartz {r : ℝ} (hr : 1 < r)
    (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    toZeroAtInftyCLM (FractionalSobolev.finrank_real_lt_two_mul (by linarith))
        (helmholtzDerivCLM r (SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 φ)) x =
      ∫ y : ℝ, (helmholtzDerivKernel (x - y) : ℂ) * φ y := by
  rw [helmholtzDerivCLM, fourierMultBesselCLM_toBesselPotentialSpaceCLM,
    toZeroAtInftyCLM_toBesselPotentialSpaceCLM]
  change SchwartzMap.fourierMultiplierCLM ℂ helmholtzDerivSymbol φ x = _
  have hconv_cont : Continuous (helmholtzDerivKernel ⋆ (φ : ℝ → ℂ)) := by
    rw [continuous_iff_continuousAt]; intro x₀
    refine continuousAt_of_dominated
      (bound := fun y : ℝ ↦ |helmholtzDerivKernel y| * SchwartzMap.seminorm ℝ 0 0 φ)
      (Eventually.of_forall fun x ↦ integrable_helmholtzDerivKernel.aestronglyMeasurable.smul
        (φ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ .of_forall fun y ↦ by
        simp only [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (by simpa using SchwartzMap.le_seminorm ℝ 0 0 φ (x - y))
          (abs_nonneg _))
      (integrable_helmholtzDerivKernel.abs.mul_const _)
      (.of_forall fun y ↦ continuousAt_const.smul
        (φ.continuous.comp (continuous_id.sub continuous_const)).continuousAt)
  have hconv_int : Integrable (helmholtzDerivKernel ⋆ (φ : ℝ → ℂ)) volume :=
    integrable_helmholtzDerivKernel.integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) φ.integrable
  have hconv_fourier : 𝓕 (helmholtzDerivKernel ⋆ (φ : ℝ → ℂ)) =
      fun ξ ↦ helmholtzDerivSymbol ξ * 𝓕 (φ : ℝ → ℂ) ξ := funext fun ξ ↦ by
    rw [Real.fourier_convolution_eq integrable_helmholtzDerivKernel φ.integrable ξ,
      fourier_helmholtzDerivKernel ξ, smul_eq_mul]
  have hconv_fourier_int : Integrable (𝓕 (helmholtzDerivKernel ⋆ (φ : ℝ → ℂ))) volume := by
    rw [hconv_fourier]
    refine (𝓕 φ).integrable.norm.mono'
      (hasTemperateGrowth_helmholtzDerivSymbol.1.continuous.aestronglyMeasurable.mul
        (𝓕 φ).continuous.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
    rw [norm_mul]
    have hsym_le : ‖helmholtzDerivSymbol ξ‖ ≤ 1 := by
      have h := norm_helmholtzDerivSymbol_mul_bracket_le r ξ
      rw [show (r - (r - 1)) / 2 = 1 / 2 by ring] at h
      have h1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) (by positivity)
      nlinarith [norm_nonneg (helmholtzDerivSymbol ξ)]
    simpa only [one_mul, SchwartzMap.fourier_coe] using
      mul_le_mul_of_nonneg_right hsym_le (norm_nonneg (𝓕 (φ : ℝ → ℂ) ξ))
  have hlhs : SchwartzMap.fourierMultiplierCLM ℂ helmholtzDerivSymbol φ x =
      𝓕⁻ (𝓕 (helmholtzDerivKernel ⋆ (φ : ℝ → ℂ))) x := by
    rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe]
    refine congrFun (congrArg 𝓕⁻ (funext fun ξ ↦ ?_)) x
    rw [hconv_fourier, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_helmholtzDerivSymbol,
      smul_eq_mul, SchwartzMap.fourier_coe]
  rw [hlhs, congrFun (hconv_cont.fourierInv_fourier_eq hconv_int hconv_fourier_int) x]
  change ∫ y : ℝ, helmholtzDerivKernel y • φ (x - y) = _
  rw [← MeasureTheory.integral_sub_left_eq_self (fun y : ℝ ↦ helmholtzDerivKernel y • φ (x - y))
    volume x]
  exact integral_congr_ae (.of_forall fun y ↦ by simp [Complex.real_smul])

/-- Pointwise `C₀` identification of `helmholtzDerivCLM` with the kernel convolution
`helmholtzDerivInv` on real `L²` representatives (`1 < r`). -/
theorem toZeroAtInftyCLM_helmholtzDerivCLM_apply {r : ℝ} (hr : 1 < r)
    {v : H^{r - 1}(ℝ, ℂ)} {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hae : ((BesselPotentialSpace.inclusion (by linarith : 0 ≤ r - 1) v).toLp : ℝ → ℂ)
      =ᵐ[volume] fun x ↦ (f x : ℂ)) (x : ℝ) :
    toZeroAtInftyCLM (FractionalSobolev.finrank_real_lt_two_mul (by linarith))
        (helmholtzDerivCLM r v) x = (helmholtzDerivInv f x : ℂ) := by
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) (p := 2)
    (r - 1) ENNReal.ofNat_ne_top
  obtain ⟨vn, hvn_mem, hvn_lim⟩ :=
    mem_closure_iff_seq_limit.mp (hdense.closure_eq ▸ Set.mem_univ v)
  choose φn hφn using hvn_mem
  have hφ_lim : Tendsto (fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 (φn k))
      atTop (𝓝 v) := by simpa only [hφn] using hvn_lim
  have hs0 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < r)
  have hlhs : Tendsto (fun k ↦ toZeroAtInftyCLM hs0
        (helmholtzDerivCLM r (SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 (φn k))) x)
      atTop (𝓝 (toZeroAtInftyCLM hs0 (helmholtzDerivCLM r v) x)) :=
    (((evalZeroAtInfty1D x).comp ((toZeroAtInftyCLM hs0).comp
      (helmholtzDerivCLM r))).continuous.tendsto v).comp hφ_lim
  have hreal_kx : MemLp (fun y : ℝ ↦ helmholtzDerivKernel (x - y)) 2 volume :=
    memLp_helmholtzDerivKernel_two.comp_measurePreserving (Measure.measurePreserving_sub_left _ x)
  have hmem_kx : MemLp (fun y : ℝ ↦ (helmholtzDerivKernel (x - y) : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hreal_kx
  let kx : Lp ℂ 2 (volume : Measure ℝ) := hmem_kx.toLp _
  have htoLp_lim : Tendsto (fun k ↦ (φn k).toLp 2 (volume : Measure ℝ)) atTop
      (𝓝 (BesselPotentialSpace.inclusion (by linarith : 0 ≤ r - 1) v).toLp) := by
    have hcont : Continuous (fun z : H^{0}(ℝ, ℂ) ↦ z.toLp) := by
      rw [show (fun z : H^{0}(ℝ, ℂ) ↦ z.toLp) = ⇑(toLpₗᵢ ℝ ℂ 0 2) from
        funext fun z ↦ (toLpₗᵢ_apply z).symm]
      exact (toLpₗᵢ ℝ ℂ 0 2).continuous
    exact (((hcont.comp (BesselPotentialSpace.inclusion
      (by linarith : 0 ≤ r - 1)).continuous).tendsto v).comp hφ_lim).congr fun k ↦ by
        simp [inclusion_toBesselPotentialSpaceCLM]
  have hinner_lim : Tendsto (fun k ↦ ⟪kx, (φn k).toLp 2 (volume : Measure ℝ)⟫_ℂ) atTop
      (𝓝 ⟪kx, (BesselPotentialSpace.inclusion (by linarith : 0 ≤ r - 1) v).toLp⟫_ℂ) :=
    ((continuous_const.inner (𝕜 := ℂ) continuous_id).tendsto _).comp htoLp_lim
  have hterm (k : ℕ) : ⟪kx, (φn k).toLp 2 (volume : Measure ℝ)⟫_ℂ =
      ∫ y : ℝ, (helmholtzDerivKernel (x - y) : ℂ) * (φn k) y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem_kx.coeFn_toLp, (φn k).coeFn_toLp 2 volume] with y hy1 hy2
    rw [hy1, hy2]
    change ((φn k) y) * (starRingEnd ℂ) (helmholtzDerivKernel (x - y) : ℂ) = _
    rw [Complex.conj_ofReal, mul_comm]
  have hlim_val : ⟪kx, (BesselPotentialSpace.inclusion (by linarith : 0 ≤ r - 1) v).toLp⟫_ℂ =
      (helmholtzDerivInv f x : ℂ) := by
    rw [L2.inner_def, helmholtzDerivInv_def, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm
        (show Integrable (fun y : ℝ ↦ helmholtzDerivKernel (x - y) * f y) volume from
          hreal_kx.integrable_mul hf)]
    refine integral_congr_ae ?_
    filter_upwards [hmem_kx.coeFn_toLp, hae] with y hy1 hy2
    rw [hy1, hy2]
    change (f y : ℂ) * (starRingEnd ℂ) (helmholtzDerivKernel (x - y) : ℂ) =
      ((helmholtzDerivKernel (x - y) * f y : ℝ) : ℂ)
    rw [Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  exact tendsto_nhds_unique hlhs (hlim_val ▸ hinner_lim.congr fun k ↦ by
    rw [hterm k, toZeroAtInftyCLM_helmholtzDerivCLM_schwartz hr (φn k) x])

/-! ### 3. Camassa–Holm Bessel Operators -/

private def chPowAux {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r) (u : H^{r}(ℝ, ℂ)) :
    ℕ → H^{r}(ℝ, ℂ)
  | 0 => u
  | k + 1 => besselMul hr u (chPowAux hr u k)
private lemma toZeroAtInftyCLM_chPowAux_apply {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r)
    (u : H^{r}(ℝ, ℂ)) (k : ℕ) (x : ℝ) :
    toZeroAtInftyCLM hr (chPowAux hr u k) x = (toZeroAtInftyCLM hr u x) ^ (k + 1) := by
  induction k with
  | zero => simp [chPowAux]
  | succ k ih => rw [chPowAux, toZeroAtInftyCLM_besselMul_apply, ih, ← pow_succ']
private lemma besselConj_chPowAux {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r)
    (u : H^{r}(ℝ, ℂ)) (k : ℕ) :
    besselConj (by rw [Module.finrank_self] at hr; push_cast at hr; linarith)
        (chPowAux hr u k) =
      chPowAux hr
        (besselConj (by rw [Module.finrank_self] at hr; push_cast at hr; linarith) u) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [chPowAux, besselConj_besselMul hr, ih, chPowAux]

/-- Positive integer power `u ↦ u^n` (`1 ≤ n`) in the Sobolev algebra `H^r(ℝ, ℂ)` (`1 / 2 < r`). -/
def chPow (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 1 / 2 < r) (u : H^{r}(ℝ, ℂ)) : H^{r}(ℝ, ℂ) :=
  match n, hn with | k + 1, _ => chPowAux (FractionalSobolev.finrank_real_lt_two_mul hr) u k
/-- Pointwise `C₀` evaluation of `chPow`. -/
@[simp] theorem toZeroAtInftyCLM_chPow_apply (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 1 / 2 < r)
    (u : H^{r}(ℝ, ℂ)) (x : ℝ) :
    toZeroAtInftyCLM (FractionalSobolev.finrank_real_lt_two_mul hr) (chPow n hn hr u) x =
      (toZeroAtInftyCLM (FractionalSobolev.finrank_real_lt_two_mul hr) u x) ^ n :=
  match n, hn with | k + 1, _ => toZeroAtInftyCLM_chPowAux_apply _ u k x
/-- `chPow` commutes with Sobolev inclusions. -/
theorem inclusion_chPow (n : ℕ) (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 1 / 2 < r₁) (h : r₁ ≤ r₂)
    (u : H^{r₂}(ℝ, ℂ)) :
    BesselPotentialSpace.inclusion h (chPow n hn (hr₁.trans_le h) u) =
      chPow n hn hr₁ (BesselPotentialSpace.inclusion h u) :=
  toZeroAtInftyCLM_injective (FractionalSobolev.finrank_real_lt_two_mul hr₁) <|
    ZeroAtInftyContinuousMap.ext fun x ↦ by
      simp only [toZeroAtInftyCLM_inclusion_apply (FractionalSobolev.finrank_real_lt_two_mul hr₁) h,
        toZeroAtInftyCLM_chPow_apply]
/-- `chPow` commutes with `besselConj`. -/
theorem besselConj_chPow (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 1 / 2 < r) (u : H^{r}(ℝ, ℂ)) :
    besselConj (by linarith) (chPow n hn hr u) = chPow n hn hr (besselConj (by linarith) u) :=
  match n, hn with | k + 1, _ => besselConj_chPowAux _ u k
/-- Continuity of `chPow n hn hr` on `H^{r}(ℝ, ℂ)`. -/
theorem continuous_chPow (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 1 / 2 < r) :
    Continuous (chPow n hn hr) := by
  have hcont (k : ℕ) : Continuous (fun u : H^{r}(ℝ, ℂ) ↦
      chPowAux (FractionalSobolev.finrank_real_lt_two_mul hr) u k) := by
    induction k with
    | zero => exact continuous_id
    | succ k ih => exact (besselMul _).continuous₂.comp (continuous_id.prodMk ih)
  match n, hn with | k + 1, _ => exact hcont k
private lemma exists_norm_chPowAux_poly {r : ℝ} (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{r}(ℝ, ℂ), ‖chPowAux hr u k‖ ≤ C * ‖u‖ ^ (k + 1) := by
  set M := ‖besselMul (E := ℝ) hr‖
  refine ⟨M ^ k, by positivity, fun u ↦ ?_⟩
  induction k with
  | zero => simp [chPowAux]
  | succ k ih =>
    rw [chPowAux]
    calc ‖besselMul hr u (chPowAux hr u k)‖
        ≤ M * ‖u‖ * ‖chPowAux hr u k‖ := ContinuousLinearMap.le_opNorm₂ (besselMul hr) u _
      _ ≤ M * ‖u‖ * (M ^ k * ‖u‖ ^ (k + 1)) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = M ^ (k + 1) * ‖u‖ ^ (k + 2) := by rw [pow_succ', pow_succ']; ring
/-- Polynomial `H^r` norm bound `‖chPow n hn hr u‖ ≤ C * ‖u‖ ^ n`. -/
theorem exists_norm_chPow_le (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 1 / 2 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{r}(ℝ, ℂ), ‖chPow n hn hr u‖ ≤ C * ‖u‖ ^ n :=
  match n, hn with | k + 1, _ => exists_norm_chPowAux_poly _ k
private lemma exists_norm_chPowAux_sub_poly {r : ℝ}
    (hr : (Module.finrank ℝ ℝ : ℝ) < 2 * r) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H^{r}(ℝ, ℂ),
      ‖chPowAux hr u k - chPowAux hr v k‖ ≤ C * (max ‖u‖ ‖v‖) ^ k * ‖u - v‖ := by
  set M := ‖besselMul (E := ℝ) hr‖
  have hM0 : 0 ≤ M := norm_nonneg _
  induction k with
  | zero => exact ⟨1, zero_le_one, fun u v ↦ by simp [chPowAux]⟩
  | succ k ih =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih
    obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_chPowAux_poly hr k
    refine ⟨M * C₂ + M * C₁, by positivity, fun u v ↦ ?_⟩
    set R := max ‖u‖ ‖v‖
    have hsplit : chPowAux hr u (k + 1) - chPowAux hr v (k + 1) =
        besselMul hr (u - v) (chPowAux hr u k) +
          besselMul hr v (chPowAux hr u k - chPowAux hr v k) := by
      simp only [chPowAux, map_sub, sub_apply]; abel
    rw [hsplit]
    have h1 : ‖besselMul hr (u - v) (chPowAux hr u k)‖ ≤ M * C₂ * R ^ (k + 1) * ‖u - v‖ := by
      calc ‖besselMul hr (u - v) (chPowAux hr u k)‖
          ≤ M * ‖u - v‖ * ‖chPowAux hr u k‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ M * ‖u - v‖ * (C₂ * R ^ (k + 1)) := mul_le_mul_of_nonneg_left ((hC₂ u).trans <|
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (le_max_left _ _) _) hC₂0)
            (by positivity)
        _ = M * C₂ * R ^ (k + 1) * ‖u - v‖ := by ring
    have h2 : ‖besselMul hr v (chPowAux hr u k - chPowAux hr v k)‖ ≤
        M * C₁ * R ^ (k + 1) * ‖u - v‖ := by
      calc ‖besselMul hr v (chPowAux hr u k - chPowAux hr v k)‖
          ≤ M * ‖v‖ * ‖chPowAux hr u k - chPowAux hr v k‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ M * R * (C₁ * R ^ k * ‖u - v‖) := mul_le_mul
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hM0) (hC₁ u v)
            (norm_nonneg _) (by positivity)
        _ = M * C₁ * R ^ (k + 1) * ‖u - v‖ := by rw [pow_succ']; ring
    exact (norm_add_le _ _).trans (by linarith)
/-- Local polynomial Lipschitz bound for `chPow`:
`‖chPow n hn hr u - chPow n hn hr v‖ ≤ C * (max ‖u‖ ‖v‖) ^ (n - 1) * ‖u - v‖`. -/
theorem exists_norm_chPow_sub_le (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 1 / 2 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H^{r}(ℝ, ℂ),
      ‖chPow n hn hr u - chPow n hn hr v‖ ≤ C * (max ‖u‖ ‖v‖) ^ (n - 1) * ‖u - v‖ :=
  match n, hn with | k + 1, _ => exists_norm_chPowAux_sub_poly _ k

/-- Nonlinear Camassa–Holm source operator `u ↦ f_n[u]` in `H^{s - 1}(ℝ, ℂ)` (`3 / 2 < s`). -/
@[expose] def chSource (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (u : H^{s}(ℝ, ℂ)) :
    H^{s - 1}(ℝ, ℂ) :=
  let hs1 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1)
  let u1 := BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u
  let ux := besselLineDerivCLM s (1 : ℝ) u
  let ux2 := besselMul hs1 ux ux
  (if h2 : 2 ≤ n then (((n : ℝ) / 2 : ℝ) : ℂ) • besselMul hs1
      (chPow (n - 1) (by omega) (by linarith) u1) ux2 else (((1 : ℝ) / 2 : ℝ) : ℂ) • ux2) +
    (((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) •
      chPow (n + 1) (by omega) (by linarith) u1
/-- Definitional formula for `chSource`. -/
theorem chSource_def (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (u : H^{s}(ℝ, ℂ)) :
    chSource n hn hs u =
      (if h2 : 2 ≤ n then (((n : ℝ) / 2 : ℝ) : ℂ) •
          besselMul (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1))
            (chPow (n - 1) (by omega) (by linarith)
              (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u))
            (besselMul (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1))
              (besselLineDerivCLM s (1 : ℝ) u) (besselLineDerivCLM s (1 : ℝ) u))
        else (((1 : ℝ) / 2 : ℝ) : ℂ) •
          besselMul (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1))
            (besselLineDerivCLM s (1 : ℝ) u) (besselLineDerivCLM s (1 : ℝ) u)) +
      (((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) • chPow (n + 1) (by omega)
        (by linarith) (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u) := by rfl
/-- `chSource` commutes with `besselConj`. -/
theorem besselConj_chSource (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (u : H^{s}(ℝ, ℂ)) :
    besselConj (by linarith) (chSource n hn hs u) =
      chSource n hn hs (besselConj (by linarith) u) := by
  rw [chSource_def, chSource_def, besselConj_add, besselConj_real_smul, besselConj_chPow,
    besselConj_inclusion]
  congr 1; split_ifs with h2
  · rw [besselConj_real_smul, besselConj_besselMul, besselConj_chPow, besselConj_inclusion,
      besselConj_besselMul, besselConj_besselLineDerivCLM (by linarith)]
  · rw [besselConj_real_smul, besselConj_besselMul, besselConj_besselLineDerivCLM (by linarith)]
/-- Continuity of `chSource n hn hs : H^{s}(ℝ, ℂ) → H^{s - 1}(ℝ, ℂ)`. -/
theorem continuous_chSource (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) :
    Continuous (chSource n hn hs) := by
  unfold chSource; dsimp only
  have hu1 : Continuous (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) :
      H^{s}(ℝ, ℂ) →L[ℂ] H^{s - 1}(ℝ, ℂ)) := (BesselPotentialSpace.inclusion _).continuous
  have hux := (besselLineDerivCLM (E := ℝ) (F := ℂ) s (1 : ℝ)).continuous
  have hux2 : Continuous (fun u : H^{s}(ℝ, ℂ) ↦
      besselMul (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1))
        (besselLineDerivCLM s (1 : ℝ) u) (besselLineDerivCLM s (1 : ℝ) u)) :=
    (besselMul _).continuous₂.comp (hux.prodMk hux)
  have ht2 := (continuous_const (y :=
    (((n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ))).smul
    ((continuous_chPow (n + 1) (by omega) (by linarith)).comp hu1)
  split_ifs with h2
  · exact ((continuous_const (y := (((n : ℝ) / 2 : ℝ) : ℂ))).smul ((besselMul _).continuous₂.comp
      (((continuous_chPow (n - 1) (by omega) (by linarith)).comp hu1).prodMk hux2))).add ht2
  · exact ((continuous_const (y := (((1 : ℝ) / 2 : ℝ) : ℂ))).smul hux2).add ht2
/-- Pointwise `C₀` identification of `chSource` on real Sobolev functions with `nonlinearSource`. -/
theorem toZeroAtInftyCLM_chSource_toBessel_apply (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev ℝ s) (x : ℝ) :
    toZeroAtInftyCLM (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1))
        (chSource n hn hs u.toBessel) x =
      (nonlinearSource n (FractionalSobolev.toZeroAtInfty
          (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) u)
        (deriv (FractionalSobolev.toZeroAtInfty
          (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) u)) x : ℂ) := by
  have hs0 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s)
  have hs1 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1)
  have hu1_eval : toZeroAtInftyCLM hs1
        (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) u.toBessel) x =
      (FractionalSobolev.toZeroAtInfty hs0 u x : ℂ) := by
    rw [toZeroAtInftyCLM_inclusion_apply hs1 (sub_le_self s zero_le_one),
      toZeroAtInftyCLM_toBessel_apply hs0 u x]
  have hux_eval : toZeroAtInftyCLM hs1 (besselLineDerivCLM s (1 : ℝ) u.toBessel) x =
      ((deriv (⇑(FractionalSobolev.toZeroAtInfty hs0 u)) x : ℝ) : ℂ) := by
    rw [← toBessel_derivCLM (by linarith) u, toZeroAtInftyCLM_toBessel_apply hs1,
      FractionalSobolev.toZeroAtInfty_derivCLM_apply hs u x]
  rw [chSource_def, map_add, FunLike.coe_add, Pi.add_apply, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, toZeroAtInftyCLM_chPow_apply, hu1_eval, nonlinearSource_def]
  split_ifs with h2
  · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      toZeroAtInftyCLM_besselMul_apply, toZeroAtInftyCLM_chPow_apply, hu1_eval, hux_eval]
    push_cast; ring
  · obtain rfl : n = 1 := by omega
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      toZeroAtInftyCLM_besselMul_apply, hux_eval]; push_cast; ring
/-- Nonlocal Camassa–Holm operator `u ↦ -∂_x (1 - ∂_x²)⁻¹ f_n[u]` on `H^{s}(ℝ, ℂ)` (`3 / 2 < s`). -/
@[expose] def chNonlocal (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (u : H^{s}(ℝ, ℂ)) :
    H^{s}(ℝ, ℂ) := -(helmholtzDerivCLM s (chSource n hn hs u))
/-- Definitional formula for `chNonlocal`. -/
theorem chNonlocal_def (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (u : H^{s}(ℝ, ℂ)) :
    chNonlocal n hn hs u = -(helmholtzDerivCLM s (chSource n hn hs u)) := by rfl
/-- `chNonlocal` commutes with `besselConj`. -/
theorem besselConj_chNonlocal (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (u : H^{s}(ℝ, ℂ)) :
    besselConj (by linarith) (chNonlocal n hn hs u) =
      chNonlocal n hn hs (besselConj (by linarith) u) := by
  rw [chNonlocal_def, chNonlocal_def, besselConj_neg, besselConj_helmholtzDerivCLM (by linarith),
    besselConj_chSource]
/-- Continuity of `chNonlocal n hn hs : H^{s}(ℝ, ℂ) → H^{s}(ℝ, ℂ)`. -/
theorem continuous_chNonlocal (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) :
    Continuous (chNonlocal n hn hs) :=
  ((helmholtzDerivCLM s).continuous.comp (continuous_chSource n hn hs)).neg
/-- Pointwise `C₀` identification of `chNonlocal` on real Sobolev functions with
`-nonlocalForcing`. -/
theorem toZeroAtInftyCLM_chNonlocal_toBessel_apply (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev ℝ s) (x : ℝ) :
    toZeroAtInftyCLM (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s))
        (chNonlocal n hn hs u.toBessel) x =
      -(nonlocalForcing n (FractionalSobolev.toZeroAtInfty
          (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) u)
        (deriv (FractionalSobolev.toZeroAtInfty
          (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) u)) x : ℂ) := by
  set f : ℝ → ℝ := nonlinearSource n
    (FractionalSobolev.toZeroAtInfty (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) u)
    (deriv (FractionalSobolev.toZeroAtInfty
      (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) u))
  have hae : ((BesselPotentialSpace.inclusion (by linarith : 0 ≤ s - 1)
        (chSource n hn hs u.toBessel)).toLp : ℝ → ℂ) =ᵐ[volume] fun y ↦ (f y : ℂ) := by
    filter_upwards [ae_eq_toZeroAtInftyCLM
        (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1))
        (chSource n hn hs u.toBessel)] with y hy
    rw [hy]; exact toZeroAtInftyCLM_chSource_toBessel_apply n hn hs u y
  have hf : MemLp f 2 volume :=
    (Complex.reCLM.comp_memLp' ((Lp.memLp _).ae_eq hae)).ae_eq (.of_forall fun y ↦ by simp)
  rw [chNonlocal_def, map_neg, FunLike.coe_neg, Pi.neg_apply,
    toZeroAtInftyCLM_helmholtzDerivCLM_apply (by linarith) hf hae x, nonlocalForcing_def]
/-- Regularized transport flux `J_ε (u^n · J_ε ∂_x u)` on `H^{s}(ℝ, ℂ)` (`3 / 2 < s`, `ε > 0`). -/
@[expose] def chMollFlux (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (ε : ℝ) (hε : 0 < ε)
    (u : H^{s}(ℝ, ℂ)) : H^{s}(ℝ, ℂ) :=
  kmMollCLM s ε (besselMul (FractionalSobolev.finrank_real_lt_two_mul (by linarith))
    (chPow n hn (by linarith) u) (kmMollLiftCLM s ε hε (besselLineDerivCLM s (1 : ℝ) u)))
/-- Definitional formula for `chMollFlux`. -/
theorem chMollFlux_def (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (ε : ℝ) (hε : 0 < ε)
    (u : H^{s}(ℝ, ℂ)) : chMollFlux n hn hs ε hε u = kmMollCLM s ε (besselMul
      (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) (chPow n hn (by linarith) u)
      (kmMollLiftCLM s ε hε (besselLineDerivCLM s (1 : ℝ) u))) := by rfl
/-- Regularized Camassa–Holm right-hand side `dir • (-chMollFlux + chNonlocal)` on `H^{s}(ℝ, ℂ)`. -/
@[expose] def chMollRhs (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (dir ε : ℝ) (hε : 0 < ε)
    (u : H^{s}(ℝ, ℂ)) : H^{s}(ℝ, ℂ) :=
      (dir : ℂ) • (-chMollFlux n hn hs ε hε u + chNonlocal n hn hs u)
/-- Definitional formula for `chMollRhs`. -/
theorem chMollRhs_def (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (dir ε : ℝ) (hε : 0 < ε)
    (u : H^{s}(ℝ, ℂ)) : chMollRhs n hn hs dir ε hε u =
      (dir : ℂ) • (-chMollFlux n hn hs ε hε u + chNonlocal n hn hs u) := by rfl
/-- Lower-regularity mollified transport flux in `H^{s - 1}(ℝ, ℂ)` defined for all `ε : ℝ`. -/
@[expose] def chMollFluxSub1 (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (ε : ℝ)
    (u : H^{s}(ℝ, ℂ)) : H^{s - 1}(ℝ, ℂ) :=
  kmMollCLM (s - 1) ε (besselMul (FractionalSobolev.finrank_real_lt_two_mul (by linarith))
    (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (chPow n hn (by linarith) u))
    (kmMollCLM (s - 1) ε (besselLineDerivCLM s (1 : ℝ) u)))
/-- Definitional formula for `chMollFluxSub1`. -/
theorem chMollFluxSub1_def (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (ε : ℝ)
    (u : H^{s}(ℝ, ℂ)) : chMollFluxSub1 n hn hs ε u = kmMollCLM (s - 1) ε (besselMul
      (FractionalSobolev.finrank_real_lt_two_mul (by linarith))
      (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (chPow n hn (by linarith) u))
      (kmMollCLM (s - 1) ε (besselLineDerivCLM s (1 : ℝ) u))) := by rfl
/-- Lower-regularity Camassa–Holm right-hand side in `H^{s - 1}(ℝ, ℂ)` for all `ε : ℝ`. -/
@[expose] def chRhsSub1 (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (dir ε : ℝ)
    (u : H^{s}(ℝ, ℂ)) : H^{s - 1}(ℝ, ℂ) := (dir : ℂ) • (-chMollFluxSub1 n hn hs ε u +
      BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (chNonlocal n hn hs u))
/-- Definitional formula for `chRhsSub1`. -/
theorem chRhsSub1_def (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (dir ε : ℝ)
    (u : H^{s}(ℝ, ℂ)) : chRhsSub1 n hn hs dir ε u = (dir : ℂ) • (-chMollFluxSub1 n hn hs ε u +
      BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (chNonlocal n hn hs u)) := by rfl
/-- Inclusion compatibility between `chMollRhs` and `chRhsSub1`. -/
theorem inclusion_chMollRhs (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (dir ε : ℝ)
    (hε : 0 < ε) (u : H^{s}(ℝ, ℂ)) :
    BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (chMollRhs n hn hs dir ε hε u) =
      chRhsSub1 n hn hs dir ε u := by
  unfold chMollRhs chRhsSub1 chMollFlux chMollFluxSub1
  rw [map_smul, map_add, map_neg, inclusion_kmMollCLM (sub_le_self s zero_le_one),
    inclusion_besselMul (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1))
      (sub_le_self s zero_le_one),
    inclusion_kmMollLiftCLM s ε hε]
/-- `chMollRhs` commutes with `besselConj`. -/
theorem besselConj_chMollRhs (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (dir ε : ℝ)
    (hε : 0 < ε) (u : H^{s}(ℝ, ℂ)) :
    besselConj (by linarith) (chMollRhs n hn hs dir ε hε u) =
      chMollRhs n hn hs dir ε hε (besselConj (by linarith) u) := by
  unfold chMollRhs chMollFlux
  rw [besselConj_real_smul, besselConj_add, besselConj_neg, besselConj_kmMollCLM,
    besselConj_besselMul, besselConj_chPow, besselConj_kmMollLiftCLM (by linarith),
    besselConj_besselLineDerivCLM (by linarith), besselConj_chNonlocal]
/-- `chRhsSub1` commutes with `besselConj`. -/
theorem besselConj_chRhsSub1 (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (dir ε : ℝ)
    (u : H^{s}(ℝ, ℂ)) :
    besselConj (by linarith) (chRhsSub1 n hn hs dir ε u) =
      chRhsSub1 n hn hs dir ε (besselConj (by linarith) u) := by
  unfold chRhsSub1 chMollFluxSub1
  rw [besselConj_real_smul, besselConj_add, besselConj_neg, besselConj_kmMollCLM,
    besselConj_besselMul, besselConj_inclusion, besselConj_chPow, besselConj_kmMollCLM,
    besselConj_besselLineDerivCLM (by linarith), besselConj_inclusion, besselConj_chNonlocal]
/-- Continuity of `chRhsSub1 n hn hs dir ε : H^{s}(ℝ, ℂ) → H^{s - 1}(ℝ, ℂ)`. -/
theorem continuous_chRhsSub1 (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (dir ε : ℝ) :
    Continuous (chRhsSub1 n hn hs dir ε) := by
  unfold chRhsSub1 chMollFluxSub1
  have hflux := (kmMollCLM (E := ℝ) (s - 1) ε).continuous.comp
    ((besselMul (FractionalSobolev.finrank_real_lt_two_mul
        (by linarith : 1 / 2 < s - 1))).continuous₂.comp
      (((BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)).continuous.comp
          (continuous_chPow n hn (by linarith))).prodMk
        ((kmMollCLM (s - 1) ε).continuous.comp (besselLineDerivCLM s (1 : ℝ)).continuous)))
  have hnl := (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)).continuous.comp
    (continuous_chNonlocal n hn hs)
  exact (continuous_const (y := (dir : ℂ))).smul (hflux.neg.add hnl)
/-- At `ε = 0`, `chMollFluxSub1` reduces to the unmollified transport product `u^n ∂_x u`. -/
@[simp]
theorem chMollFluxSub1_zero (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (u : H^{s}(ℝ, ℂ)) :
    chMollFluxSub1 n hn hs 0 u =
      besselMul (FractionalSobolev.finrank_real_lt_two_mul (by linarith))
        (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (chPow n hn (by linarith) u))
        (besselLineDerivCLM s (1 : ℝ) u) := by
  simp [chMollFluxSub1, kmMollCLM_zero]
/-- Pointwise `C₀` identification of `chRhsSub1` at `ε = 0` on real Sobolev functions with the
scaled generalized Camassa–Holm PDE right-hand side. -/
theorem toZeroAtInftyCLM_chRhsSub1_zero_toBessel_apply (n : ℕ) (hn : 1 ≤ n) {s : ℝ}
    (hs : 3 / 2 < s) (dir : ℝ) (u : RealFracSobolev ℝ s) (x : ℝ) :
    toZeroAtInftyCLM (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1))
        (chRhsSub1 n hn hs dir 0 u.toBessel) x =
      ((dir * -((FractionalSobolev.toZeroAtInfty
          (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) u x) ^ n *
          deriv (FractionalSobolev.toZeroAtInfty
            (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) u) x +
          nonlocalForcing n
            (FractionalSobolev.toZeroAtInfty
              (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) u)
            (deriv (FractionalSobolev.toZeroAtInfty
              (FractionalSobolev.finrank_real_lt_two_mul (by linarith)) u)) x) : ℝ) : ℂ) := by
  have hs0 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s)
  have hs1 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1)
  unfold chRhsSub1
  rw [chMollFluxSub1_zero, map_smul, map_add, map_neg, FunLike.coe_smul, FunLike.coe_add,
    FunLike.coe_neg, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
    toZeroAtInftyCLM_besselMul_apply,
    toZeroAtInftyCLM_inclusion_apply hs1 (sub_le_self s zero_le_one),
    toZeroAtInftyCLM_inclusion_apply hs1 (sub_le_self s zero_le_one),
    toZeroAtInftyCLM_chPow_apply, toZeroAtInftyCLM_toBessel_apply hs0 u x,
    ← toBessel_derivCLM (by linarith) u, toZeroAtInftyCLM_toBessel_apply hs1,
    FractionalSobolev.toZeroAtInfty_derivCLM_apply hs u x,
    toZeroAtInftyCLM_chNonlocal_toBessel_apply n hn hs u x]
  push_cast; ring

end PaperLib.CamassaHolm
