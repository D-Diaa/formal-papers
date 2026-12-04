/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2.Duality
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2.SpectralDecomposition
public import Mathlib.Analysis.Normed.Operator.Banach

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vertical-Line Derivative Seminorms, Direct $G$-Integral Formula, and Paley–Wiener Diagram

This module completes the analytic and operator-theoretic pillars of Section 9.2 on any
$\mathbb{R}_{>0}$-modulated locally compact abelian group $(G, |\cdot|_G, \tau)$:

1. **Vertical-line $k$-th derivative Plancherel seminorms (Lemma 9.2.2.10(1))**:
   for $0 \le 2k \le s$ (equivalently $0 \le k \le \lfloor s/2 \rfloor$) and $\sigma \in [a, b]$,
   `HarmonicAnalysis.stripMellinDerivLine` maps $\mathrm{StripL2}(a, b, s)$ continuously into
   $L^2(\mathbb{R}, \nu_{\mathrm{M}})$ with exact Plancherel norm identity
   $$\|\partial_z^k \mathcal{M}_1(f)(\sigma + i\cdot)\|_{L^2(\nu_{\mathrm{M}})}^2
     = \int_{-\infty}^{\infty} |f(u)|^2\,u^{2k}\,e^{2\sigma u}\,du \le \|f\|_{\mathrm{StripL2}}^2,$$
   agreeing almost everywhere with $y \mapsto \partial_z^k \mathcal{M}_1(f)(\sigma + iy)$ for
   every interior $\sigma \in (a, b)$. When $s = 2m \in 2\mathbb{N}$, the finite family of endpoint
   derivative seminorms at $\sigma \in \{a, b\}$ and $k \in \{0, \dots, m\}$ is explicitly
   two-sidedly equivalent to the $\mathrm{StripL2}(a, b, 2m)$ Hilbert norm.
2. **Direct $G$-integral formula for modulated-group Mellin derivatives (Corollary 9.2.2.12(1),
   Eq. (9.2.2.43))**:
   for $\phi \in W_{[a,b]}^s(G)$, $\omega \in \widehat{G_1}$, $k \in \mathbb{N}$, and either
   $a < \mathrm{Re}\,z < b$ (with $s \ge 0$) or $\mathrm{Re}\,z \in [a, b]$ (with $2k + 1 < s$),
   the function $g \mapsto \phi(g)\,\overline{\omega(g_1)}\,(\log |g|_G)^k\,|g|_G^z$ is
   $\mu_G$-integrable and
   $$(\delta_z^{(k)} \otimes \delta_\omega)(\mathcal{M}(\phi))
     = \int_G \phi(g)\,\overline{\omega(g_1)}\,(\log |g|_G)^k\,|g|_G^z\,d\mu_G(g),$$
   where $g_1 = g\,\tau(|g|_G)^{-1} \in G_1$.
3. **Paley–Wiener exponential-type growth bound**:
   for $R > 1$, $f \in \mathrm{StripL2}(a, b, s)$, and $z \in \mathbb{C}$, the entire function
   $\mathcal{M}_1(\mathbf{1}_{[-\log R, 0]} f)(z)$ satisfies the exponential-type estimate
   $$|\mathcal{M}_1(\mathbf{1}_{[-\log R, 0]} f)(z)| \le C_{a,b,s,R}\,
     R^{\max(0, -\mathrm{Re}\,z)}\,\|f\|_{\mathrm{StripL2}}.$$
4. **Commutative Paley–Wiener short exact diagram (Theorem 9.2.2.13(3), Eq. (9.2.2.47))**:
   for $R > 1$, constructs the top-row support subspaces $M_{[1/R, 1]} W_{[a,b]}^s(G)$,
   $M_{[1/R, \infty)} W_{[a,b]}^s(G)$, $M_{[1, \infty)} W_{[a,b]}^s(G)$ and the bottom-row
   spectral subspaces in $\ell^2(\widehat{G_1}, \mathrm{StripL2}(a, b, s))$ together with:
   - continuous left inclusions with closed range (`IsClosed`),
   - continuous surjective and open (`IsOpenMap`) right projections,
   - exactness `LinearMap.range left = LinearMap.ker right` on both rows,
   - vertical isometric Mellin equivalences `≃ₗᵢ[ℂ]`, and
   - exact commutativity of both squares of (9.2.2.47).

## Main declarations

- `HarmonicAnalysis.stripMellinDerivLine`, `HarmonicAnalysis.norm_stripMellinDerivLine_sq`,
  `HarmonicAnalysis.coeFn_stripMellinDerivLine_eq`,
  `HarmonicAnalysis.stripL2_norm_sq_equiv_derivLines`
- `HarmonicAnalysis.integrable_modulatedMellinDeriv_interior`,
  `HarmonicAnalysis.modulatedMellinDeriv_eq_integral_interior`,
  `HarmonicAnalysis.modulatedMellinDeriv_eq_integral_boundary`
- `HarmonicAnalysis.norm_stripMellin_Icc_le`
- `HarmonicAnalysis.spectralCutoffSubspace`, `HarmonicAnalysis.paleyWienerLeftIncl`,
  `HarmonicAnalysis.paleyWienerRightProj`, `HarmonicAnalysis.paleyWienerSpectralLeftIncl`,
  `HarmonicAnalysis.paleyWienerSpectralRightProj`, `HarmonicAnalysis.paleyWienerVerticalEquiv`,
  `HarmonicAnalysis.paleyWienerDiagram_exact_top`,
  `HarmonicAnalysis.paleyWienerDiagram_exact_bottom`,
  `HarmonicAnalysis.paleyWienerDiagram_comm_left`,
  `HarmonicAnalysis.paleyWienerDiagram_comm_right`

## Source correspondence

Completes Lemma 9.2.2.10(1), Corollary 9.2.2.12(1)–(2) (Eq. (9.2.2.43)), and Theorem 9.2.2.13(3)
(Eq. (9.2.2.47)) in Section 9.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology Filter Complex
open scoped NNReal ENNReal InnerProductSpace FourierTransform lp

namespace HarmonicAnalysis

/-! ### Vertical-line $k$-th derivative Plancherel seminorms (Lemma 9.2.2.10(1)) -/

section VerticalDerivativeSeminorms

/-- Weighted $L^2(\mathbb{R})$ membership of $u \mapsto u^k e^{\sigma u} f(u)$ whenever
$f \in \mathrm{StripL2}(a, b, s)$, $\sigma \in [a, b]$, and $2k \le s$. -/
theorem memLp_pow_exp_mul_of_stripL2 {a b s σ : ℝ} {k : ℕ} (hks : (2 * k : ℝ) ≤ s)
    (hσ : σ ∈ Set.Icc a b) (f : StripL2 a b s) :
    MemLp (fun u : ℝ ↦ (u : ℂ) ^ k * ((Real.exp (σ * u) : ℝ) : ℂ) * (f : ℝ → ℂ) u) 2 volume := by
  have hf_meas : AEStronglyMeasurable (f : ℝ → ℂ) volume :=
    (Lp.aestronglyMeasurable f).mono_ac (volume_ac_stripMeasure a b s)
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ (u : ℂ) ^ k * ((Real.exp (σ * u) : ℝ) : ℂ) * (f : ℝ → ℂ) u) volume :=
    ((Complex.continuous_ofReal.pow k).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable.mul
      hf_meas
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hf2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
    (stripWeightEquiv a b s f))).mp (Lp.memLp (stripWeightEquiv a b s f))
  refine hf2.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [coeFn_stripWeightEquiv a b s f] with u hu
  rw [Real.norm_of_nonneg (sq_nonneg _), hu, norm_mul, norm_mul, norm_pow, norm_smul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (stripWeight_nonneg a b s u), ← pow_mul, mul_comm k 2, pow_mul,
    Real.norm_eq_abs, sq_abs, ← pow_mul, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [stripWeight_def, show ((2 : ℕ) : ℝ) * (σ * u) = 2 * σ * u by push_cast; ring, mul_comm]
  have hu2k : u ^ (2 * k) ≤ (1 + u ^ 2) ^ (s / 2) := by
    have h1 : u ^ (2 * k) ≤ (1 + u ^ 2) ^ (k : ℝ) := by
      rw [Real.rpow_natCast, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg u) (by linarith) k
    have h2 : (1 + u ^ 2) ^ (k : ℝ) ≤ (1 + u ^ 2) ^ (s / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg u]) (by linarith)
    exact h1.trans h2
  exact mul_le_mul (exp_two_mul_le_max_of_mem_Icc hσ u) hu2k
    (by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k)
    (le_max_of_le_left (Real.exp_pos _).le)

/-- Continuous linear map sending $f \in \mathrm{StripL2}(a, b, s)$ to
$u \mapsto u^k e^{\sigma u} f(u)$ in $L^2(\mathbb{R})$, of operator norm at most $1$,
for $\sigma \in [a, b]$ and $2k \le s$. -/
def stripPowExpShiftCLM {a b s : ℝ} {k : ℕ} (hks : (2 * k : ℝ) ≤ s) {σ : ℝ}
    (hσ : σ ∈ Set.Icc a b) : StripL2 a b s →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_pow_exp_mul_of_stripL2 hks hσ f).toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_pow_exp_mul_of_stripL2 hks hσ (f + g)),
          Lp.coeFn_add ((memLp_pow_exp_mul_of_stripL2 hks hσ f).toLp _)
            ((memLp_pow_exp_mul_of_stripL2 hks hσ g).toLp _),
          MemLp.coeFn_toLp (memLp_pow_exp_mul_of_stripL2 hks hσ f),
          MemLp.coeFn_toLp (memLp_pow_exp_mul_of_stripL2 hks hσ g),
          ae_stripMeasure_iff.mp (Lp.coeFn_add f g)] with u h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_pow_exp_mul_of_stripL2 hks hσ (c • f)),
          Lp.coeFn_smul c ((memLp_pow_exp_mul_of_stripL2 hks hσ f).toLp _),
          MemLp.coeFn_toLp (memLp_pow_exp_mul_of_stripL2 hks hσ f),
          ae_stripMeasure_iff.mp (Lp.coeFn_smul c f)] with u h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    1 (fun f ↦ by
      change ‖(memLp_pow_exp_mul_of_stripL2 hks hσ f).toLp _‖ ≤ 1 * ‖f‖
      rw [one_mul, ← (stripWeightEquiv a b s).norm_map f, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_pow_exp_mul_of_stripL2 hks hσ f)),
        eLpNorm_congr_ae (coeFn_stripWeightEquiv a b s f)]
      refine eLpNorm_mono (memLp_pow_exp_mul_of_stripL2 hks hσ f).aestronglyMeasurable fun u ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← Real.sqrt_sq (mul_nonneg (pow_nonneg (abs_nonneg u) k) (Real.exp_pos (σ * u)).le)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul, ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (σ * u) = 2 * σ * u by push_cast; ring, stripWeight_def, mul_comm]
      have hu2k : u ^ (2 * k) ≤ (1 + u ^ 2) ^ (s / 2) := by
        have h1 : u ^ (2 * k) ≤ (1 + u ^ 2) ^ (k : ℝ) := by
          rw [Real.rpow_natCast, pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg u) (by linarith) k
        have h2 : (1 + u ^ 2) ^ (k : ℝ) ≤ (1 + u ^ 2) ^ (s / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg u]) (by linarith)
        exact h1.trans h2
      exact mul_le_mul (exp_two_mul_le_max_of_mem_Icc hσ u) hu2k
        (by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k)
        (le_max_of_le_left (Real.exp_pos _).le))

/-- Almost-everywhere evaluation of `stripPowExpShiftCLM`. -/
theorem coeFn_stripPowExpShiftCLM {a b s : ℝ} {k : ℕ} (hks : (2 * k : ℝ) ≤ s) {σ : ℝ}
    (hσ : σ ∈ Set.Icc a b) (f : StripL2 a b s) :
    (stripPowExpShiftCLM hks hσ f : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ (u : ℂ) ^ k * ((Real.exp (σ * u) : ℝ) : ℂ) * (f : ℝ → ℂ) u :=
  MemLp.coeFn_toLp (memLp_pow_exp_mul_of_stripL2 hks hσ f)

/-- **Vertical-line $k$-th derivative Mellin–Plancherel operator** (Lemma 9.2.2.10(1)):
for $2k \le s$ and $\sigma \in [a, b]$, sends $f \in \mathrm{StripL2}(a, b, s)$ to the
vertical-line $L^2(\mathbb{R}, \nu_{\mathrm{M}})$-trace of
$y \mapsto \partial_z^k \mathcal{M}_1(f)(\sigma + iy)$, of operator norm at most $1$. -/
def stripMellinDerivLine {a b s : ℝ} {k : ℕ} (hks : (2 * k : ℝ) ≤ s) {σ : ℝ}
    (hσ : σ ∈ Set.Icc a b) : StripL2 a b s →L[ℂ] Lp ℂ 2 mellinVerticalMeasure :=
  ((mellinVerticalScaleL2ₗᵢ ℂ).toLinearIsometry.toContinuousLinearMap.comp
    ((Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap.comp
      (reflectL2Equiv.toLinearIsometry.toContinuousLinearMap))).comp
    (stripPowExpShiftCLM hks hσ)

/-- **Exact Plancherel identity for the $k$-th vertical-line derivative seminorm**
(Lemma 9.2.2.10(1)):
$$\|\partial_z^k \mathcal{M}_1(f)(\sigma + i\cdot)\|_{L^2(\nu_{\mathrm{M}})}^2
  = \int_{-\infty}^{\infty} |f(u)|^2\,u^{2k}\,e^{2\sigma u}\,du.$$ -/
theorem norm_stripMellinDerivLine_sq {a b s : ℝ} {k : ℕ} (hks : (2 * k : ℝ) ≤ s) {σ : ℝ}
    (hσ : σ ∈ Set.Icc a b) (f : StripL2 a b s) :
    ‖stripMellinDerivLine hks hσ f‖ ^ 2 =
      ∫ u : ℝ, ‖(f : ℝ → ℂ) u‖ ^ 2 * u ^ (2 * k) * Real.exp (2 * σ * u) := by
  have hnorm : ‖stripMellinDerivLine hks hσ f‖ = ‖stripPowExpShiftCLM hks hσ f‖ := by
    simp only [stripMellinDerivLine, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.norm_map]
  rw [hnorm]
  have hsq : ‖stripPowExpShiftCLM hks hσ f‖ ^ 2 =
      ∫ u : ℝ, ‖(stripPowExpShiftCLM hks hσ f : ℝ → ℂ) u‖ ^ 2 := by
    have h := L2.inner_def (𝕜 := ℂ) (stripPowExpShiftCLM hks hσ f) (stripPowExpShiftCLM hks hσ f)
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
    have h1 : (fun u : ℝ ↦ ⟪(stripPowExpShiftCLM hks hσ f : ℝ → ℂ) u,
        (stripPowExpShiftCLM hks hσ f : ℝ → ℂ) u⟫_ℂ) =
        fun u : ℝ ↦ ((‖(stripPowExpShiftCLM hks hσ f : ℝ → ℂ) u‖ ^ 2 : ℝ) : ℂ) := by
      ext u; simp
    rw [h1, integral_complex_ofReal] at h
    have hre := congrArg Complex.re h
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre
  rw [hsq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_stripPowExpShiftCLM hks hσ f] with u hu
  rw [hu, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow, ← pow_mul, mul_comm k 2,
    pow_mul, Real.norm_eq_abs, sq_abs, ← pow_mul, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (σ * u) = 2 * σ * u by push_cast; ring]
  ring

/-- The vertical-line $k$-th derivative seminorm is bounded by the `StripL2` norm. -/
theorem norm_stripMellinDerivLine_le {a b s : ℝ} {k : ℕ} (hks : (2 * k : ℝ) ≤ s) {σ : ℝ}
    (hσ : σ ∈ Set.Icc a b) (f : StripL2 a b s) :
    ‖stripMellinDerivLine hks hσ f‖ ≤ ‖f‖ := by
  have hnorm : ‖stripMellinDerivLine hks hσ f‖ = ‖stripPowExpShiftCLM hks hσ f‖ := by
    simp only [stripMellinDerivLine, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.norm_map]
  rw [hnorm]
  have h1 : ‖stripPowExpShiftCLM hks hσ‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (ContinuousLinearMap.le_opNorm _ f).trans (by nlinarith [norm_nonneg f])

/-- For every interior abscissa $\sigma \in (a, b)$ and $2k \le s$, `stripMellinDerivLine` agrees
almost everywhere with the $k$-th complex derivative
$y \mapsto \partial_z^k \mathcal{M}_1(f)(\sigma + iy)$. -/
theorem coeFn_stripMellinDerivLine_eq {a b s : ℝ} {k : ℕ} (hks : (2 * k : ℝ) ≤ s) {σ : ℝ}
    (ha : a < σ) (hb : σ < b) (f : StripL2 a b s) :
    (stripMellinDerivLine hks ⟨ha.le, hb.le⟩ f : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ stripMellinDeriv k f ((σ : ℂ) + (y : ℂ) * Complex.I) := by
  have hs : 0 ≤ s := le_trans (by positivity) hks
  have hσ : σ ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  set g : ℝ → ℂ := fun u ↦ ((-u : ℝ) : ℂ) ^ k * ((Real.exp (σ * (-u)) : ℝ) : ℂ) * (f : ℝ → ℂ) (-u)
  have hg_int : Integrable g volume := by
    have hint := integrable_stripMellinDeriv_interior hs (z := (σ : ℂ)) (by simpa) (by simpa) k f
    have hneg := hint.comp_neg
    refine hneg.congr (ae_of_all _ fun u ↦ ?_)
    simp only [g, ← Complex.ofReal_mul, Complex.ofReal_exp]
    ring
  have hg_L2 : MemLp g 2 volume :=
    (memLp_pow_exp_mul_of_stripL2 hks hσ f).comp_measurePreserving
      (Measure.measurePreserving_neg volume)
  have href : reflectL2Equiv (stripPowExpShiftCLM hks hσ f) = hg_L2.toLp g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg volume)
        (Measure.measurePreserving_neg volume) (ae_of_all _ fun u ↦ neg_neg u)
        (stripPowExpShiftCLM hks hσ f),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
        (coeFn_stripPowExpShiftCLM hks hσ f),
      hg_L2.coeFn_toLp] with u h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    exact h1.trans (h2.trans h3.symm)
  have hfour : (Lp.fourierTransformₗᵢ ℝ ℂ (hg_L2.toLp g) : ℝ → ℂ) =ᵐ[volume] 𝓕 g :=
    hg_int.coeFn_fourier_toLp hg_L2
  have hscale := coeFn_mellinVerticalScaleL2ₗᵢ
    (Lp.fourierTransformₗᵢ ℝ ℂ (reflectL2Equiv (stripPowExpShiftCLM hks hσ f)))
  rw [href] at hscale
  have hqmp : QuasiMeasurePreserving (fun y : ℝ ↦ y / (2 * Real.pi)) volume volume := by
    refine ⟨(continuous_id.div_const _).measurable.aemeasurable, ?_⟩
    rw [show (fun y : ℝ ↦ y / (2 * Real.pi)) = fun y : ℝ ↦ (2 * Real.pi)⁻¹ • y by
      ext y; simp [div_eq_mul_inv, mul_comm],
      Measure.map_addHaar_smul volume (inv_ne_zero Real.two_pi_pos.ne')]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  filter_upwards [hscale, hqmp.ae_eq_comp hfour] with y hy1 hy2
  dsimp only [Function.comp_apply] at hy2
  change (mellinVerticalScaleL2ₗᵢ ℂ
    (Lp.fourierTransformₗᵢ ℝ ℂ (reflectL2Equiv (stripPowExpShiftCLM hks hσ f))) : ℝ → ℂ) y = _
  rw [href, hy1, hy2, Real.fourier_eq, stripMellinDeriv_def, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [g, Real.fourierChar_apply, Circle.smul_def, smul_eq_mul, neg_neg,
    RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * -(((y / (2 * Real.pi) : ℝ) : ℂ) * -(u : ℂ)) *
      Complex.I) * ((Real.exp (σ * u) : ℝ) : ℂ) =
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hpi]
    ring
  calc Complex.exp (2 * (Real.pi : ℂ) * -(((y / (2 * Real.pi) : ℝ) : ℂ) * -(u : ℂ)) * Complex.I) *
        ((u : ℂ) ^ k * ((Real.exp (σ * u) : ℝ) : ℂ) * (f : ℝ → ℂ) u)
      = (Complex.exp (2 * (Real.pi : ℂ) * -(((y / (2 * Real.pi) : ℝ) : ℂ) * -(u : ℂ)) *
          Complex.I) * ((Real.exp (σ * u) : ℝ) : ℂ)) * ((f : ℝ → ℂ) u * (u : ℂ) ^ k) := by ring
    _ = (f : ℝ → ℂ) u * (u : ℂ) ^ k *
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) := by
        rw [hexp]; ring

/-- **Two-sided equivalence of the `StripL2(a, b, 2m)` norm with the finite family of endpoint
vertical-line derivative seminorms** (Lemma 9.2.2.10(1)):
for $a \le b$ and $m \in \mathbb{N}$,
$$\|f\|_{\mathrm{StripL2}(a, b, 2m)}^2 \le
  \sum_{k=0}^{m} \binom{m}{k}\Bigl(
    \|\partial_z^k \mathcal{M}_1(f)(a + i\cdot)\|_{L^2(\nu_{\mathrm{M}})}^2
    + \|\partial_z^k \mathcal{M}_1(f)(b + i\cdot)\|_{L^2(\nu_{\mathrm{M}})}^2\Bigr)
  \le 2^{m+1}\,\|f\|_{\mathrm{StripL2}(a, b, 2m)}^2.$$ -/
theorem stripL2_norm_sq_equiv_derivLines {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    (f : StripL2 a b (2 * m : ℝ)) :
    ‖f‖ ^ 2 ≤
      ∑ k : Fin (m + 1),
        (Nat.choose m k.1 : ℝ) *
          (‖stripMellinDerivLine (a := a) (b := b) (s := (2 * m : ℝ)) (k := k.1)
              (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2))
              ⟨le_rfl, hab⟩ f‖ ^ 2 +
           ‖stripMellinDerivLine (a := a) (b := b) (s := (2 * m : ℝ)) (k := k.1)
              (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2))
              ⟨hab, le_rfl⟩ f‖ ^ 2) := by
  have hnorm_sq : ‖f‖ ^ 2 = ∫ u : ℝ, ‖(f : ℝ → ℂ) u‖ ^ 2 * stripWeight a b (2 * m : ℝ) u := by
    rw [← (stripWeightEquiv a b (2 * m : ℝ)).norm_map f]
    have h := L2.inner_def (𝕜 := ℂ) (stripWeightEquiv a b (2 * m : ℝ) f)
      (stripWeightEquiv a b (2 * m : ℝ) f)
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
    have h1 : (fun u : ℝ ↦ ⟪(stripWeightEquiv a b (2 * m : ℝ) f : ℝ → ℂ) u,
        (stripWeightEquiv a b (2 * m : ℝ) f : ℝ → ℂ) u⟫_ℂ) =
        fun u : ℝ ↦ ((‖(stripWeightEquiv a b (2 * m : ℝ) f : ℝ → ℂ) u‖ ^ 2 : ℝ) : ℂ) := by
      ext u; simp
    rw [h1, integral_complex_ofReal] at h
    have hre := congrArg Complex.re h
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [hre]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_stripWeightEquiv a b (2 * m : ℝ) f] with u hu
    rw [hu, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (stripWeight_nonneg a b (2 * m : ℝ) u), mul_comm]
  have hint_a : ∀ k : Fin (m + 1),
      Integrable (fun u : ℝ ↦ ‖(f : ℝ → ℂ) u‖ ^ 2 * u ^ (2 * k.1) *
        Real.exp (2 * a * u)) volume := by
    intro k
    have hks : (2 * k.1 : ℝ) ≤ (2 * m : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2)
    have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
      (stripPowExpShiftCLM hks ⟨le_rfl, hab⟩ f))).mp
      (Lp.memLp (stripPowExpShiftCLM hks ⟨le_rfl, hab⟩ f))
    refine h.congr ?_
    filter_upwards [coeFn_stripPowExpShiftCLM hks ⟨le_rfl, hab⟩ f] with u hu
    rw [hu, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow, ← pow_mul, mul_comm k.1 2,
      pow_mul, Real.norm_eq_abs, sq_abs, ← pow_mul, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (a * u) = 2 * a * u by push_cast; ring]
    ring
  have hint_b : ∀ k : Fin (m + 1),
      Integrable (fun u : ℝ ↦ ‖(f : ℝ → ℂ) u‖ ^ 2 * u ^ (2 * k.1) *
        Real.exp (2 * b * u)) volume := by
    intro k
    have hks : (2 * k.1 : ℝ) ≤ (2 * m : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2)
    have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
      (stripPowExpShiftCLM hks ⟨hab, le_rfl⟩ f))).mp
      (Lp.memLp (stripPowExpShiftCLM hks ⟨hab, le_rfl⟩ f))
    refine h.congr ?_
    filter_upwards [coeFn_stripPowExpShiftCLM hks ⟨hab, le_rfl⟩ f] with u hu
    rw [hu, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow, ← pow_mul, mul_comm k.1 2,
      pow_mul, Real.norm_eq_abs, sq_abs, ← pow_mul, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (b * u) = 2 * b * u by push_cast; ring]
    ring
  have hint_term : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
      Integrable (fun u : ℝ ↦ (Nat.choose m k.1 : ℝ) *
        (‖(f : ℝ → ℂ) u‖ ^ 2 * u ^ (2 * k.1) * Real.exp (2 * a * u) +
         ‖(f : ℝ → ℂ) u‖ ^ 2 * u ^ (2 * k.1) * Real.exp (2 * b * u))) volume :=
    fun k _ ↦ ((hint_a k).add (hint_b k)).const_mul _
  have hrhs : (∑ k : Fin (m + 1),
      (Nat.choose m k.1 : ℝ) *
        (‖stripMellinDerivLine (a := a) (b := b) (s := (2 * m : ℝ)) (k := k.1)
            (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2))
            ⟨le_rfl, hab⟩ f‖ ^ 2 +
         ‖stripMellinDerivLine (a := a) (b := b) (s := (2 * m : ℝ)) (k := k.1)
            (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2))
            ⟨hab, le_rfl⟩ f‖ ^ 2)) =
      ∫ u : ℝ, ∑ k : Fin (m + 1), (Nat.choose m k.1 : ℝ) *
        (‖(f : ℝ → ℂ) u‖ ^ 2 * u ^ (2 * k.1) * Real.exp (2 * a * u) +
         ‖(f : ℝ → ℂ) u‖ ^ 2 * u ^ (2 * k.1) * Real.exp (2 * b * u)) := by
    rw [integral_finsetSum Finset.univ hint_term]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hks : (2 * k.1 : ℝ) ≤ (2 * m : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2)
    rw [norm_stripMellinDerivLine_sq hks ⟨le_rfl, hab⟩ f,
      norm_stripMellinDerivLine_sq hks ⟨hab, le_rfl⟩ f,
      ← integral_add (hint_a k) (hint_b k), ← integral_const_mul]
  have hlhs_int : Integrable (fun u : ℝ ↦ ‖(f : ℝ → ℂ) u‖ ^ 2 * stripWeight a b (2 * m : ℝ) u)
      volume := by
    have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
      (stripWeightEquiv a b (2 * m : ℝ) f))).mp (Lp.memLp (stripWeightEquiv a b (2 * m : ℝ) f))
    refine h.congr ?_
    filter_upwards [coeFn_stripWeightEquiv a b (2 * m : ℝ) f] with u hu
    rw [hu, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (stripWeight_nonneg a b (2 * m : ℝ) u), mul_comm]
  rw [hnorm_sq, hrhs]
  refine integral_mono hlhs_int
    (integrable_finsetSum Finset.univ hint_term) fun u ↦ ?_
  have hbinom : (1 + u ^ 2) ^ ((2 * m : ℝ) / 2) =
      ∑ k : Fin (m + 1), (Nat.choose m k.1 : ℝ) * u ^ (2 * k.1) := by
    rw [show ((2 * (m : ℝ)) / 2) = (m : ℝ) by ring, Real.rpow_natCast, add_comm, add_pow,
      Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose m k : ℝ) * u ^ (2 * k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm 2 k, mul_comm]
  have hsum_eq : (∑ k : Fin (m + 1), (Nat.choose m k.1 : ℝ) *
      (‖(f : ℝ → ℂ) u‖ ^ 2 * u ^ (2 * k.1) * Real.exp (2 * a * u) +
       ‖(f : ℝ → ℂ) u‖ ^ 2 * u ^ (2 * k.1) * Real.exp (2 * b * u))) =
      ‖(f : ℝ → ℂ) u‖ ^ 2 * (Real.exp (2 * a * u) + Real.exp (2 * b * u)) *
        (1 + u ^ 2) ^ ((2 * m : ℝ) / 2) := by
    rw [hbinom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq, stripWeight_def, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
    (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Upper bound complementary to `stripL2_norm_sq_equiv_derivLines`:
the binomial combination of endpoint vertical-line derivative seminorms is bounded by
$2^{m+1}\,\|f\|_{\mathrm{StripL2}(a, b, 2m)}^2$. -/
theorem sum_derivLines_le_stripL2_norm_sq {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    (f : StripL2 a b (2 * m : ℝ)) :
    (∑ k : Fin (m + 1),
        (Nat.choose m k.1 : ℝ) *
          (‖stripMellinDerivLine (a := a) (b := b) (s := (2 * m : ℝ)) (k := k.1)
              (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2))
              ⟨le_rfl, hab⟩ f‖ ^ 2 +
           ‖stripMellinDerivLine (a := a) (b := b) (s := (2 * m : ℝ)) (k := k.1)
              (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2))
              ⟨hab, le_rfl⟩ f‖ ^ 2)) ≤
      (2 : ℝ) ^ (m + 1) * ‖f‖ ^ 2 := by
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
      (Nat.choose m k.1 : ℝ) *
        (‖stripMellinDerivLine (a := a) (b := b) (s := (2 * m : ℝ)) (k := k.1)
            (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2))
            ⟨le_rfl, hab⟩ f‖ ^ 2 +
         ‖stripMellinDerivLine (a := a) (b := b) (s := (2 * m : ℝ)) (k := k.1)
            (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2))
            ⟨hab, le_rfl⟩ f‖ ^ 2) ≤
      (Nat.choose m k.1 : ℝ) * (2 * ‖f‖ ^ 2) := by
    intro k _
    have hks : (2 * k.1 : ℝ) ≤ (2 * m : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp k.2)
    have ha := norm_stripMellinDerivLine_le hks ⟨le_rfl, hab⟩ f
    have hb := norm_stripMellinDerivLine_le hks ⟨hab, le_rfl⟩ f
    have ha2 : ‖stripMellinDerivLine hks ⟨le_rfl, hab⟩ f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ha 2
    have hb2 : ‖stripMellinDerivLine hks ⟨hab, le_rfl⟩ f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  calc _ ≤ ∑ k : Fin (m + 1), (Nat.choose m k.1 : ℝ) * (2 * ‖f‖ ^ 2) :=
        Finset.sum_le_sum h1
    _ = (∑ k : Fin (m + 1), (Nat.choose m k.1 : ℝ)) * (2 * ‖f‖ ^ 2) :=
        (Finset.sum_mul ..).symm
    _ = (2 : ℝ) ^ m * (2 * ‖f‖ ^ 2) := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose m k : ℝ)),
          ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ = (2 : ℝ) ^ (m + 1) * ‖f‖ ^ 2 := by rw [pow_succ]; ring

end VerticalDerivativeSeminorms

/-! ### Paley–Wiener exponential-type growth bound -/

section PaleyWienerGrowth

/-- **Exponential-type growth bound on the Paley–Wiener space** $\mathrm{PW}^s(\mathbb{C}_I, R)$:
for $R > 1$, $f \in \mathrm{StripL2}(a, b, s)$, and every $z \in \mathbb{C}$, the entire function
$\mathcal{M}_1(\mathbf{1}_{[-\log R, 0]} f)(z)$ satisfies
$$|\mathcal{M}_1(\mathbf{1}_{[-\log R, 0]} f)(z)|
  \le \left\|\mathbf{1}_{[-\log R, 0]}\,w_{[a,b],s}^{-1/2}\right\|_{L^2(\mathbb{R})}
      \cdot R^{\max(0, -\mathrm{Re}\,z)} \cdot \|f\|_{\mathrm{StripL2}}.$$ -/
theorem norm_stripMellin_Icc_le {a b s R : ℝ} (hR : 1 < R) (f : StripL2 a b s) (z : ℂ) :
    ‖stripMellin (stripIndicatorProj (a := a) (b := b) (s := s)
      (measurableSet_Icc (a := -Real.log R) (b := 0)) f) z‖ ≤
      (∫ u in Set.Icc (-Real.log R) 0, (stripWeight a b s u)⁻¹) ^ ((1 : ℝ) / 2) *
        R ^ max (0 : ℝ) (-z.re) * ‖f‖ := by
  let E : Set ℝ := Set.Icc (-Real.log R) 0
  have hE : MeasurableSet E := measurableSet_Icc
  let g := stripIndicatorProj (a := a) (b := b) (s := s) hE f
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hcont_w : Continuous (fun u : ℝ ↦ (Real.sqrt (stripWeight a b s u))⁻¹) :=
    ((continuous_stripWeight a b s).sqrt).inv₀ fun u ↦
      (Real.sqrt_pos.mpr (stripWeight_pos a b s u)).ne'
  have hker_L2 : MemLp (E.indicator fun u : ℝ ↦
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) 2 volume := by
    rw [memLp_indicator_iff_restrict hE.nullMeasurableSet,
      memLp_two_iff_integrable_sq_norm hcont_w.aestronglyMeasurable.restrict]
    exact (hcont_w.norm.pow 2).integrableOn_Icc
  have hprod_int : Integrable (fun u : ℝ ↦
      ‖(stripWeightEquiv a b s g : ℝ → ℂ) u‖ *
        (E.indicator (fun u : ℝ ↦ (Real.sqrt (stripWeight a b s u))⁻¹) u)) volume :=
    (Lp.memLp (stripWeightEquiv a b s g)).norm.integrable_mul hker_L2
  have hbound : ‖stripMellin g z‖ ≤
      R ^ max (0 : ℝ) (-z.re) *
        ∫ u : ℝ, ‖(stripWeightEquiv a b s g : ℝ → ℂ) u‖ *
          (E.indicator (fun u : ℝ ↦ (Real.sqrt (stripWeight a b s u))⁻¹) u) := by
    rw [stripMellin_def, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae (integrable_stripMellin_of_Icc (R := R) f z).norm
      (hprod_int.const_mul _) ?_
    filter_upwards [coeFn_stripWeightEquiv a b s g,
      ae_stripMeasure_iff.mp (coeFn_stripIndicatorProj hE f)] with u hu1 hu2
    by_cases hu : u ∈ E
    · rw [Set.indicator_of_mem hu, hu1, norm_mul, norm_smul, Complex.norm_exp,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      have hwpos : 0 < Real.sqrt (stripWeight a b s u) :=
        Real.sqrt_pos.mpr (stripWeight_pos a b s u)
      have hcancel : Real.sqrt (stripWeight a b s u) * ‖(g : ℝ → ℂ) u‖ *
          (Real.sqrt (stripWeight a b s u))⁻¹ = ‖(g : ℝ → ℂ) u‖ := by
        rw [mul_right_comm, mul_inv_cancel₀ hwpos.ne', one_mul]
      rw [hcancel]
      have hexp_le : Real.exp (z.re * u) ≤ R ^ max (0 : ℝ) (-z.re) := by
        rw [Real.rpow_def_of_pos hR0, Real.exp_le_exp]
        rcases le_or_gt 0 z.re with hz | hz
        · have hmax : max (0 : ℝ) (-z.re) = 0 := max_eq_left (by linarith)
          rw [hmax, mul_zero]
          exact mul_nonpos_of_nonneg_of_nonpos hz hu.2
        · have hmax : max (0 : ℝ) (-z.re) = -z.re := max_eq_right (by linarith)
          rw [hmax]
          nlinarith [hu.1]
      calc ‖(g : ℝ → ℂ) u‖ * Real.exp (z.re * u)
          ≤ ‖(g : ℝ → ℂ) u‖ * R ^ max (0 : ℝ) (-z.re) :=
            mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
        _ = R ^ max (0 : ℝ) (-z.re) * ‖(g : ℝ → ℂ) u‖ := mul_comm _ _
    · rw [Set.indicator_of_notMem hu, hu2, Set.indicator_of_notMem hu]
      simp
  have hcs : (∫ u : ℝ, ‖(stripWeightEquiv a b s g : ℝ → ℂ) u‖ *
        (E.indicator (fun u : ℝ ↦ (Real.sqrt (stripWeight a b s u))⁻¹) u)) ≤
      ‖stripWeightEquiv a b s g‖ * ‖hker_L2.toLp _‖ := by
    have hinner : (∫ u : ℝ, ‖(stripWeightEquiv a b s g : ℝ → ℂ) u‖ *
          (E.indicator (fun u : ℝ ↦ (Real.sqrt (stripWeight a b s u))⁻¹) u)) =
        ⟪((Lp.memLp (stripWeightEquiv a b s g)).norm).toLp _, hker_L2.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (stripWeightEquiv a b s g)).norm),
        hker_L2.coeFn_toLp] with u h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner]
    refine (le_abs_self _).trans ?_
    have h1 := norm_inner_le_norm (𝕜 := ℝ)
      (((Lp.memLp (stripWeightEquiv a b s g)).norm).toLp _) (hker_L2.toLp _)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have hnorm_eq : ‖((Lp.memLp (stripWeightEquiv a b s g)).norm).toLp _‖ =
        ‖stripWeightEquiv a b s g‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
      exact eLpNorm_congr_norm_ae
        (Lp.aestronglyMeasurable _).norm (Lp.aestronglyMeasurable _)
        (ae_of_all _ fun u ↦ Real.norm_of_nonneg (norm_nonneg _))
    rw [hnorm_eq]
  have hg_le : ‖stripWeightEquiv a b s g‖ ≤ ‖f‖ := by
    rw [(stripWeightEquiv a b s).norm_map g]
    have hop : ‖stripIndicatorProj (a := a) (b := b) (s := s) hE‖ ≤ 1 :=
      LinearMap.mkContinuous_norm_le _ zero_le_one _
    exact (ContinuousLinearMap.le_opNorm _ f).trans (by nlinarith [norm_nonneg f])
  have hker_norm : ‖hker_L2.toLp _‖ =
      (∫ u in E, (stripWeight a b s u)⁻¹) ^ ((1 : ℝ) / 2) := by
    have hsq : ‖hker_L2.toLp _‖ ^ 2 = ∫ u in E, (stripWeight a b s u)⁻¹ := by
      have h := L2.inner_def (𝕜 := ℝ) (hker_L2.toLp _) (hker_L2.toLp _)
      rw [real_inner_self_eq_norm_sq] at h
      rw [h, ← integral_indicator hE]
      refine integral_congr_ae ?_
      filter_upwards [hker_L2.coeFn_toLp] with u hu
      rw [hu, RCLike.inner_apply, conj_trivial]
      by_cases huE : u ∈ E
      · rw [Set.indicator_of_mem huE, Set.indicator_of_mem huE, ← sq, inv_pow,
          Real.sq_sqrt (stripWeight_nonneg a b s u)]
      · simp [Set.indicator_of_notMem huE]
    rw [← hsq, ← Real.rpow_natCast ‖hker_L2.toLp _‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have h1 := hbound.trans (mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hR0.le _))
  rw [hker_norm] at h1
  calc ‖stripMellin g z‖
      ≤ R ^ max (0 : ℝ) (-z.re) * (‖stripWeightEquiv a b s g‖ *
          (∫ u in E, (stripWeight a b s u)⁻¹) ^ ((1 : ℝ) / 2)) := h1
    _ ≤ R ^ max (0 : ℝ) (-z.re) * (‖f‖ *
          (∫ u in E, (stripWeight a b s u)⁻¹) ^ ((1 : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR0.le _)
        exact mul_le_mul_of_nonneg_right hg_le
          (Real.rpow_nonneg (integral_nonneg fun u ↦ inv_nonneg.mpr (stripWeight_nonneg a b s u)) _)
    _ = (∫ u in E, (stripWeight a b s u)⁻¹) ^ ((1 : ℝ) / 2) *
          R ^ max (0 : ℝ) (-z.re) * ‖f‖ := by ring

end PaleyWienerGrowth

/-! ### Direct $G$-integral formula for modulated-group Mellin derivatives (Eq. (9.2.2.43)) -/

section DirectGIntegral

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (M : ModulatedGroup G)

/-- For any $\phi \in W_{[a,b]}^s(G)$, $\omega \in \widehat{G_1}$, $k \in \mathbb{N}$, and $z$
whose 1D radial derivative kernel lies in $L^2(\mathbb{R})$, the $G$-integrand
$g \mapsto \phi(g)\,\overline{\omega((g \cdot \tau(|g|_G)^{-1}))}\,(\log |g|_G)^k\,|g|_G^z$
is `M.haarProductMeasure`-integrable, and its integral over $G$ equals
`modulatedMellinDeriv M k φ ω z`. -/
theorem integrable_and_modulatedMellinDeriv_eq_integral {a b s : ℝ} {z : ℂ} {k : ℕ}
    (hker : MemLp (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) *
      ((Real.sqrt (stripWeight a b s u))⁻¹ : ℝ)) 2 volume)
    (ω : PontryaginDual M.kernel) (φ : HardySobolevSpace M M.haarProductMeasure a b s) :
    Integrable (fun g : G ↦
        (φ : G → ℂ) g * star ((ω (M.prodEquiv g).1 : ℂ)) *
          ((Real.log (M.absVal g) : ℝ) : ℂ) ^ k * ((M.absVal g : ℂ) ^ z))
        M.haarProductMeasure ∧
      modulatedMellinDeriv M k φ ω z =
        ∫ g : G, (φ : G → ℂ) g * star ((ω (M.prodEquiv g).1 : ℂ)) *
          ((Real.log (M.absVal g) : ℝ) : ℂ) ^ k * ((M.absVal g : ℂ) ^ z)
          ∂M.haarProductMeasure := by
  classical
  let Φprod : Lp ℂ 2 ((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)) :=
    hardySobolevProdEquiv M a b s φ
  let hker_strip_fn : ℝ → ℂ := fun u ↦
    star ((u : ℂ) ^ k * Complex.exp (z * (u : ℂ))) * ((stripWeight a b s u)⁻¹ : ℝ)
  have hker_strip_mem : MemLp hker_strip_fn 2 (stripMeasure a b s) := by
    have hmeas : AEStronglyMeasurable hker_strip_fn (stripMeasure a b s) := by
      have hcont : Continuous hker_strip_fn := by
        refine (continuous_star.comp ((Complex.continuous_ofReal.pow k).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).mul ?_
        exact Complex.continuous_ofReal.comp
          ((continuous_stripWeight a b s).inv₀ fun u ↦ (stripWeight_pos a b s u).ne')
      exact hcont.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas, stripMeasure_def,
      integrable_withDensity_iff_integrable_smul₀'
        (measurable_stripWeight a b s).ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hker2 := (memLp_two_iff_integrable_sq_norm hker.aestronglyMeasurable).mp hker
    refine hker2.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (stripWeight_nonneg a b s u), smul_eq_mul]
    simp only [hker_strip_fn, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (stripWeight_nonneg a b s u)),
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, inv_pow, Real.sq_sqrt (stripWeight_nonneg a b s u)]
    have hwpos : 0 < stripWeight a b s u := stripWeight_pos a b s u
    field_simp [hwpos.ne']
  let H : StripL2 a b s := hker_strip_mem.toLp hker_strip_fn
  have hinner_mode : ⟪H, hardySobolevMode M a b s ω φ⟫_ℂ =
      ⟪modeEmbedProd M a b s ω H, Φprod⟫_ℂ := by
    have h1 := (isHilbertSum_modeEmbedProd M a b s).linearIsometryEquiv.inner_map_map
      (modeEmbedProd M a b s ω H) Φprod
    rw [← h1]
    have hsingle : (isHilbertSum_modeEmbedProd M a b s).linearIsometryEquiv
        (modeEmbedProd M a b s ω H) =
        lp.single (E := fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2 ω H := by
      have hsymm := (isHilbertSum_modeEmbedProd M a b s).linearIsometryEquiv_symm_apply_single
        (i := ω) H
      rw [← hsymm, LinearIsometryEquiv.apply_symm_apply]
    rw [hsingle, lp.inner_single_left]
    rfl
  have hlhs_eq : modulatedMellinDeriv M k φ ω z = ⟪H, hardySobolevMode M a b s ω φ⟫_ℂ := by
    rw [modulatedMellinDeriv_def, stripMellinDeriv_def, L2.inner_def]
    have hwd : (∫ u : ℝ, ⟪(H : ℝ → ℂ) u, (hardySobolevMode M a b s ω φ : ℝ → ℂ) u⟫_ℂ
        ∂stripMeasure a b s) =
        ∫ u : ℝ, (ENNReal.ofReal (stripWeight a b s u)).toReal •
          ⟪(H : ℝ → ℂ) u, (hardySobolevMode M a b s ω φ : ℝ → ℂ) u⟫_ℂ :=
      integral_withDensity_eq_integral_toReal_smul
        (measurable_stripWeight a b s).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _
    rw [hwd]
    refine integral_congr_ae ?_
    filter_upwards [ae_stripMeasure_iff.mp hker_strip_mem.coeFn_toLp] with u hu
    rw [ENNReal.toReal_ofReal (stripWeight_nonneg a b s u), hu, RCLike.inner_apply,
      Complex.real_smul, starRingEnd_apply]
    simp only [hker_strip_fn, star_mul, Complex.star_def, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hwne : ((stripWeight a b s u : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (stripWeight_pos a b s u).ne'
    rw [Complex.ofReal_inv]
    calc (hardySobolevMode M a b s ω φ : ℝ → ℂ) u * (u : ℂ) ^ k * Complex.exp (z * (u : ℂ))
        = ((stripWeight a b s u : ℂ) * (stripWeight a b s u : ℂ)⁻¹) *
            ((hardySobolevMode M a b s ω φ : ℝ → ℂ) u * (u : ℂ) ^ k *
              Complex.exp (z * (u : ℂ))) := by rw [mul_inv_cancel₀ hwne, one_mul]
      _ = (stripWeight a b s u : ℂ) *
            ((hardySobolevMode M a b s ω φ : ℝ → ℂ) u *
              ((stripWeight a b s u : ℂ)⁻¹ *
                ((u : ℂ) ^ k * Complex.exp (z * (u : ℂ))))) := by ring
  have hprod_meas_eq : (TauCeti.haarProb M.kernel).prod (stripMeasure a b s) =
      ((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)).withDensity
        fun p : M.kernel × ℝ ↦ ENNReal.ofReal (stripWeight a b s p.2) := by
    ext S hS
    have hmeas_ind : Measurable (S.indicator fun p : M.kernel × ℝ ↦
        ENNReal.ofReal (stripWeight a b s p.2)) :=
      (((measurable_stripWeight a b s).comp measurable_snd).ennreal_ofReal).indicator hS
    rw [Measure.prod_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_prod _ hmeas_ind.aemeasurable]
    refine lintegral_congr fun k' ↦ ?_
    have hSk : MeasurableSet (Prod.mk k' ⁻¹' S) := measurable_prodMk_left hS
    rw [stripMeasure_def, withDensity_apply _ hSk, ← lintegral_indicator hSk]
    refine lintegral_congr fun u ↦ ?_
    by_cases hku : (k', u) ∈ S
    · have hmem : u ∈ Prod.mk k' ⁻¹' S := hku
      simp [Set.indicator_of_mem hku, Set.indicator_of_mem hmem]
    · have hmem : u ∉ Prod.mk k' ⁻¹' S := hku
      simp [Set.indicator_of_notMem hku, Set.indicator_of_notMem hmem]
  have hmeas_w2 : Measurable (fun p : M.kernel × ℝ ↦ ENNReal.ofReal (stripWeight a b s p.2)) :=
    ((measurable_stripWeight a b s).comp measurable_snd).ennreal_ofReal
  have hae_prod_iff : ∀ {q : M.kernel × ℝ → Prop},
      (∀ᵐ p ∂((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)), q p) ↔
      (∀ᵐ p ∂((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)), q p) := by
    intro q
    rw [hprod_meas_eq, ae_withDensity_iff hmeas_w2]
    exact ⟨fun h ↦ h.mono fun p hp ↦ hp (ENNReal.ofReal_pos.mpr (stripWeight_pos a b s p.2)).ne',
      fun h ↦ h.mono fun _ hp _ ↦ hp⟩
  let fInner : M.kernel × ℝ → ℂ := fun p ↦
    ⟪(modeEmbedProd M a b s ω H : M.kernel × ℝ → ℂ) p, (Φprod : M.kernel × ℝ → ℂ) p⟫_ℂ
  have hinner_int0 : Integrable fInner ((TauCeti.haarProb M.kernel).prod (stripMeasure a b s)) :=
    L2.integrable_inner (modeEmbedProd M a b s ω H) Φprod
  have hinner_int : Integrable (fun p : M.kernel × ℝ ↦
      (ENNReal.ofReal (stripWeight a b s p.2)).toReal • fInner p)
      ((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)) := by
    have h := hinner_int0
    rw [hprod_meas_eq] at h
    exact (integrable_withDensity_iff_integrable_smul₀' hmeas_w2.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h
  have hae_integrand :
      (fun p : M.kernel × ℝ ↦
        (ENNReal.ofReal (stripWeight a b s p.2)).toReal • fInner p)
      =ᵐ[(TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)]
      fun p : M.kernel × ℝ ↦
        (φ : G → ℂ) (M.prodRealHomeomorph.symm p) * star ((ω p.1 : ℂ)) *
          ((p.2 : ℝ) : ℂ) ^ k * Complex.exp (z * (p.2 : ℂ)) := by
    filter_upwards [hae_prod_iff.mp (Lp.coeFn_prodMul (compactAbelianCharBasis M.kernel ω) H),
      hae_prod_iff.mp (Measure.quasiMeasurePreserving_fst.ae
        (coeFn_compactAbelianCharBasis M.kernel ω)),
      hae_prod_iff.mp (Measure.quasiMeasurePreserving_snd.ae hker_strip_mem.coeFn_toLp),
      hae_prod_iff.mp (coeFn_hardySobolevProdEquiv M a b s φ)] with p hp1 hp2 hp3 hp4
    change (ENNReal.ofReal (stripWeight a b s p.2)).toReal •
      ⟪(Lp.prodMul (compactAbelianCharBasis M.kernel ω) H : M.kernel × ℝ → ℂ) p,
        (Φprod : M.kernel × ℝ → ℂ) p⟫_ℂ = _
    rw [hp1, hp2, hp3, hp4, ENNReal.toReal_ofReal (stripWeight_nonneg a b s p.2),
      RCLike.inner_apply, Complex.real_smul, starRingEnd_apply]
    simp only [hker_strip_fn, star_mul, Complex.star_def, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hwne : ((stripWeight a b s p.2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (stripWeight_pos a b s p.2).ne'
    rw [Complex.ofReal_inv]
    field_simp [hwne]
  have hprod_int : Integrable (fun p : M.kernel × ℝ ↦
      (φ : G → ℂ) (M.prodRealHomeomorph.symm p) * star ((ω p.1 : ℂ)) *
        ((p.2 : ℝ) : ℂ) ^ k * Complex.exp (z * (p.2 : ℂ)))
      ((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)) :=
    hinner_int.congr hae_integrand
  have hcomp_eq : ∀ p : M.kernel × ℝ,
      ((φ : G → ℂ) (M.prodRealHomeomorph.symm p) *
        star ((ω (M.prodEquiv (M.prodRealHomeomorph.symm p)).1 : ℂ)) *
        ((Real.log (M.absVal (M.prodRealHomeomorph.symm p)) : ℝ) : ℂ) ^ k *
        ((M.absVal (M.prodRealHomeomorph.symm p) : ℂ) ^ z)) =
      (φ : G → ℂ) (M.prodRealHomeomorph.symm p) * star ((ω p.1 : ℂ)) *
        ((p.2 : ℝ) : ℂ) ^ k * Complex.exp (z * (p.2 : ℂ)) := by
    intro p
    have hfst : (M.prodEquiv (M.prodRealHomeomorph.symm p)).1 = p.1 := by
      have hlr := M.prodRealHomeomorph.apply_symm_apply p
      exact congrArg Prod.fst hlr
    have hcpow : ((Real.exp p.2 : ℝ) : ℂ) ^ z = Complex.exp (z * (p.2 : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos p.2).ne'),
        ← Complex.ofReal_log (Real.exp_pos p.2).le, Real.log_exp, mul_comm]
    rw [hfst, M.absVal_prodRealHomeomorph_symm, Real.log_exp, hcpow]
  have hint_G : Integrable (fun g : G ↦
      (φ : G → ℂ) g * star ((ω (M.prodEquiv g).1 : ℂ)) *
        ((Real.log (M.absVal g) : ℝ) : ℂ) ^ k * ((M.absVal g : ℂ) ^ z))
      M.haarProductMeasure := by
    rw [← M.measurePreserving_prodRealHomeomorph_symm.integrable_comp_emb
      M.prodRealHomeomorph.symm.measurableEmbedding]
    exact hprod_int.congr (ae_of_all _ fun p ↦ (hcomp_eq p).symm)
  refine ⟨hint_G, ?_⟩
  have hwd_prod : (∫ p : M.kernel × ℝ, fInner p
      ∂((TauCeti.haarProb M.kernel).prod (stripMeasure a b s))) =
      ∫ p : M.kernel × ℝ, (ENNReal.ofReal (stripWeight a b s p.2)).toReal • fInner p
        ∂((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)) := by
    rw [hprod_meas_eq]
    exact integral_withDensity_eq_integral_toReal_smul hmeas_w2
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) fInner
  rw [hlhs_eq, hinner_mode, L2.inner_def]
  change (∫ p : M.kernel × ℝ, fInner p ∂((TauCeti.haarProb M.kernel).prod (stripMeasure a b s))) = _
  rw [hwd_prod, integral_congr_ae hae_integrand, M.integral_haarProductMeasure_eq_integral_prod]
  refine integral_congr_ae (ae_of_all _ fun p ↦ (hcomp_eq p).symm)

/-- **Direct $G$-integral formula for interior Mellin derivatives** (Corollary 9.2.2.12(1),
Eq. (9.2.2.43)):
for $s \ge 0$, $a < \mathrm{Re}\,z < b$, $\omega \in \widehat{G_1}$, $k \in \mathbb{N}$, and
$\phi \in W_{[a,b]}^s(G)$,
$$(\delta_z^{(k)} \otimes \delta_\omega)(\mathcal{M}(\phi))
  = \int_G \phi(g)\,\overline{\omega(g_1)}\,(\log |g|_G)^k\,|g|_G^z\,d\mu_G(g).$$ -/
theorem modulatedMellinDeriv_eq_integral_interior {a b s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (ha : a < z.re) (hb : z.re < b) (ω : PontryaginDual M.kernel) (k : ℕ)
    (φ : HardySobolevSpace M M.haarProductMeasure a b s) :
    modulatedMellinDeriv M k φ ω z =
      ∫ g : G, (φ : G → ℂ) g * star ((ω (M.prodEquiv g).1 : ℂ)) *
        ((Real.log (M.absVal g) : ℝ) : ℂ) ^ k * ((M.absVal g : ℂ) ^ z)
        ∂M.haarProductMeasure :=
  (integrable_and_modulatedMellinDeriv_eq_integral M (memLp_interiorKernel hs ha hb k) ω φ).2

/-- **Integrability of the interior modulated-group Mellin derivative integrand**
(Corollary 9.2.2.12(1)). -/
theorem integrable_modulatedMellinDeriv_interior {a b s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (ha : a < z.re) (hb : z.re < b) (ω : PontryaginDual M.kernel) (k : ℕ)
    (φ : HardySobolevSpace M M.haarProductMeasure a b s) :
    Integrable (fun g : G ↦
        (φ : G → ℂ) g * star ((ω (M.prodEquiv g).1 : ℂ)) *
          ((Real.log (M.absVal g) : ℝ) : ℂ) ^ k * ((M.absVal g : ℂ) ^ z))
      M.haarProductMeasure :=
  (integrable_and_modulatedMellinDeriv_eq_integral M (memLp_interiorKernel hs ha hb k) ω φ).1

/-- **Direct $G$-integral formula for boundary Mellin derivatives** (Corollary 9.2.2.12(2)):
for $\mathrm{Re}\,z \in [a, b]$, $2k + 1 < s$, $\omega \in \widehat{G_1}$, and
$\phi \in W_{[a,b]}^s(G)$,
$$(\delta_z^{(k)} \otimes \delta_\omega)(\mathcal{M}(\phi))
  = \int_G \phi(g)\,\overline{\omega(g_1)}\,(\log |g|_G)^k\,|g|_G^z\,d\mu_G(g).$$ -/
theorem modulatedMellinDeriv_eq_integral_boundary {a b s : ℝ} {z : ℂ}
    (hz : z.re ∈ Set.Icc a b) (ω : PontryaginDual M.kernel) {k : ℕ}
    (hks : (2 * k + 1 : ℝ) < s) (φ : HardySobolevSpace M M.haarProductMeasure a b s) :
    modulatedMellinDeriv M k φ ω z =
      ∫ g : G, (φ : G → ℂ) g * star ((ω (M.prodEquiv g).1 : ℂ)) *
        ((Real.log (M.absVal g) : ℝ) : ℂ) ^ k * ((M.absVal g : ℂ) ^ z)
        ∂M.haarProductMeasure :=
  (integrable_and_modulatedMellinDeriv_eq_integral M (memLp_boundaryKernel hz hks) ω φ).2

end DirectGIntegral

/-! ### Commutative Paley–Wiener short exact diagram (Theorem 9.2.2.13(3), Eq. (9.2.2.47)) -/

section PaleyWienerDiagram

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (M : ModulatedGroup G)

/-- Complete Hilbert space instance on the closed cutoff subspace $M_S W_{[a,b]}^s(G)$. -/
instance instCompleteSpaceModulatedCutoffSubspace (a b s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    CompleteSpace (modulatedCutoffSubspace M a b s hS) :=
  (isClosed_modulatedCutoffSubspace M a b s hS).completeSpace_coe

/-- Componentwise indicator cutoff projection on the spectral Hilbert tensor product
$\ell^2(\widehat{G_1}, \mathrm{StripL2}(a, b, s))$, conjugated from `modulatedCutoffProj` via
`hardySobolevSpectralEquiv`. -/
def spectralCutoffProj (a b s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    lp (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2 →L[ℂ]
      lp (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2 :=
  (hardySobolevSpectralEquiv M a b s).toLinearIsometry.toContinuousLinearMap.comp
    ((modulatedCutoffProj M hS).comp
      (hardySobolevSpectralEquiv M a b s).symm.toLinearIsometry.toContinuousLinearMap)

/-- Componentwise evaluation of `spectralCutoffProj`: acts mode-by-mode as
`stripIndicatorProj (Real.measurable_exp hS)`. -/
@[simp]
theorem spectralCutoffProj_apply (a b s : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (F : lp (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2)
    (ω : PontryaginDual M.kernel) :
    spectralCutoffProj M a b s hS F ω =
      stripIndicatorProj (Real.measurable_exp hS) (F ω) := by
  have hmode := hardySobolevMode_modulatedCutoffProj M hS ω
    ((hardySobolevSpectralEquiv M a b s).symm F)
  simpa [spectralCutoffProj, hardySobolevMode_apply] using hmode

/-- `spectralCutoffProj` is idempotent. -/
@[simp]
theorem spectralCutoffProj_idempotent (a b s : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (F : lp (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2) :
    spectralCutoffProj M a b s hS (spectralCutoffProj M a b s hS F) =
      spectralCutoffProj M a b s hS F := by
  simp [spectralCutoffProj]

/-- Closed spectral subspace corresponding to $M_S W_{[a,b]}^s(G)$ under the Mellin–spectral
equivalence `hardySobolevSpectralEquiv`:
- for $S = [1/R, 1]$: $\mathrm{PW}^s(\mathbb{C}_I, R) \widehat{\otimes}_\sigma L^2(\widehat{G_1})$,
- for $S = [1/R, \infty)$:
  $\mathrm{HS}^s(\mathbb{C}_I, (1/R, \infty)) \widehat{\otimes}_\sigma L^2(\widehat{G_1})$,
- for $S = [1, \infty)$:
  $\mathrm{HS}^s(\mathbb{C}_I, [1, \infty)) \widehat{\otimes}_\sigma L^2(\widehat{G_1})$. -/
def spectralCutoffSubspace (a b s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    Submodule ℂ (lp (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2) :=
  LinearMap.range (spectralCutoffProj M a b s hS).toLinearMap

/-- `spectralCutoffSubspace` is closed in $\ell^2(\widehat{G_1}, \mathrm{StripL2}(a, b, s))$. -/
theorem isClosed_spectralCutoffSubspace (a b s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    IsClosed (spectralCutoffSubspace M a b s hS :
      Set (lp (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2)) := by
  let P := spectralCutoffProj M a b s hS
  have heq : (spectralCutoffSubspace M a b s hS :
      Set (lp (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2)) =
      ((ContinuousLinearMap.id ℂ _ - P).ker :
        Set (lp (fun _ : PontryaginDual M.kernel ↦ StripL2 a b s) 2)) := by
    ext F
    simp only [spectralCutoffSubspace, SetLike.mem_coe, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe, LinearMap.mem_ker, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero]
    exact ⟨fun ⟨G', hG'⟩ ↦ by rw [← hG', spectralCutoffProj_idempotent], fun h ↦ ⟨F, h.symm⟩⟩
  rw [heq]
  exact (ContinuousLinearMap.id ℂ _ - P).isClosed_ker

/-- Complete Hilbert space instance on `spectralCutoffSubspace`. -/
instance instCompleteSpaceSpectralCutoffSubspace (a b s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    CompleteSpace (spectralCutoffSubspace M a b s hS) :=
  (isClosed_spectralCutoffSubspace M a b s hS).completeSpace_coe

/-- Vertical isometric Mellin–spectral equivalence restricting `hardySobolevSpectralEquiv` to
`modulatedCutoffSubspace M a b s hS ≃ₗᵢ[ℂ] spectralCutoffSubspace M a b s hS`
(vertical arrows of Eq. (9.2.2.47)). -/
def paleyWienerVerticalEquiv (a b s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    modulatedCutoffSubspace M a b s hS ≃ₗᵢ[ℂ] spectralCutoffSubspace M a b s hS where
  toFun φ :=
    ⟨hardySobolevSpectralEquiv M a b s φ.1, by
      rcases φ.2 with ⟨ψ, hψ⟩
      refine ⟨hardySobolevSpectralEquiv M a b s ψ, ?_⟩
      change spectralCutoffProj M a b s hS (hardySobolevSpectralEquiv M a b s ψ) =
        hardySobolevSpectralEquiv M a b s φ.1
      simp only [spectralCutoffProj, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply]
      exact congrArg (hardySobolevSpectralEquiv M a b s) hψ⟩
  invFun F :=
    ⟨(hardySobolevSpectralEquiv M a b s).symm F.1, by
      rcases F.2 with ⟨H, hH⟩
      refine ⟨(hardySobolevSpectralEquiv M a b s).symm H, ?_⟩
      change modulatedCutoffProj M hS ((hardySobolevSpectralEquiv M a b s).symm H) =
        (hardySobolevSpectralEquiv M a b s).symm F.1
      apply (hardySobolevSpectralEquiv M a b s).injective
      rw [(hardySobolevSpectralEquiv M a b s).apply_symm_apply]
      simpa [spectralCutoffProj] using hH⟩
  map_add' φ₁ φ₂ := Subtype.ext (map_add (hardySobolevSpectralEquiv M a b s) φ₁.1 φ₂.1)
  map_smul' c φ := Subtype.ext (map_smul (hardySobolevSpectralEquiv M a b s) c φ.1)
  left_inv φ := Subtype.ext ((hardySobolevSpectralEquiv M a b s).symm_apply_apply φ.1)
  right_inv F := Subtype.ext ((hardySobolevSpectralEquiv M a b s).apply_symm_apply F.1)
  norm_map' φ := (hardySobolevSpectralEquiv M a b s).norm_map φ.1

/-- Inclusion of $M_{[1/R, 1]} W_{[a,b]}^s(G)$ into $M_{[1/R, \infty)} W_{[a,b]}^s(G)$
(top-left arrow of Eq. (9.2.2.47)). -/
theorem cutoff_Icc_subset_Ici_inv (a b s R : ℝ) :
    modulatedCutoffSubspace M a b s (measurableSet_Icc (a := R⁻¹) (b := 1)) ≤
      modulatedCutoffSubspace M a b s (measurableSet_Ici (a := R⁻¹)) := by
  rintro φ ⟨ψ, rfl⟩
  refine ⟨modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) ψ, ?_⟩
  change modulatedCutoffProj M (measurableSet_Ici (a := R⁻¹))
    (modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) ψ) =
    modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) ψ
  apply Lp.ext
  filter_upwards [coeFn_modulatedCutoffProj M (measurableSet_Ici (a := R⁻¹))
      (modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) ψ),
    coeFn_modulatedCutoffProj M (measurableSet_Icc (a := R⁻¹) (b := 1)) ψ] with g h1 h2
  rw [h1, h2]
  by_cases hR : R⁻¹ ≤ M.absVal g
  · have hmemR : g ∈ M.absVal ⁻¹' Set.Ici R⁻¹ := hR
    rw [Set.indicator_of_mem hmemR, h2]
  · have hnotR : g ∉ M.absVal ⁻¹' Set.Ici R⁻¹ := hR
    have hnotIcc : g ∉ M.absVal ⁻¹' Set.Icc R⁻¹ 1 := fun h ↦ hR h.1
    rw [Set.indicator_of_notMem hnotR, Set.indicator_of_notMem hnotIcc]

/-- Top-left continuous linear inclusion
$M_{[1/R, 1]} W_{[a,b]}^s(G) \toL[\mathbb{C}] M_{[1/R, \infty)} W_{[a,b]}^s(G)$
in Eq. (9.2.2.47). -/
def paleyWienerLeftIncl (a b s R : ℝ) :
    modulatedCutoffSubspace M a b s (measurableSet_Icc (a := R⁻¹) (b := 1)) →L[ℂ]
      modulatedCutoffSubspace M a b s (measurableSet_Ici (a := R⁻¹)) :=
  (Submodule.inclusion (cutoff_Icc_subset_Ici_inv M a b s R)).mkContinuous 1
    (fun φ ↦ by simp)

@[simp]
theorem coe_paleyWienerLeftIncl_apply (a b s R : ℝ)
    (φ : modulatedCutoffSubspace M a b s (measurableSet_Icc (a := R⁻¹) (b := 1))) :
    (paleyWienerLeftIncl M a b s R φ : HardySobolevSpace M M.haarProductMeasure a b s) = φ.1 := rfl

/-- Top-right continuous linear projection
$M_{[1/R, \infty)} W_{[a,b]}^s(G) \toL[\mathbb{C}] M_{[1, \infty)} W_{[a,b]}^s(G)$
given by $M_{[1, \infty)}$ in Eq. (9.2.2.47). -/
def paleyWienerRightProj (a b s R : ℝ) :
    modulatedCutoffSubspace M a b s (measurableSet_Ici (a := R⁻¹)) →L[ℂ]
      modulatedCutoffSubspace M a b s (measurableSet_Ici (a := (1 : ℝ))) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ))) φ.1, ⟨φ.1, rfl⟩⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext (map_add _ φ₁.1 φ₂.1)
      map_smul' := fun c φ ↦ Subtype.ext (map_smul _ c φ.1) }
    1 (fun φ ↦ by
      change ‖modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ))) φ.1‖ ≤ 1 * ‖φ.1‖
      have hop : ‖modulatedCutoffProj (a := a) (b := b) (s := s) M
          (measurableSet_Ici (a := (1 : ℝ)))‖ ≤ 1 :=
        LinearMap.mkContinuous_norm_le _ zero_le_one _
      exact (ContinuousLinearMap.le_opNorm _ φ.1).trans (by nlinarith [norm_nonneg φ.1]))

@[simp]
theorem coe_paleyWienerRightProj_apply (a b s R : ℝ)
    (φ : modulatedCutoffSubspace M a b s (measurableSet_Ici (a := R⁻¹))) :
    (paleyWienerRightProj M a b s R φ : HardySobolevSpace M M.haarProductMeasure a b s) =
      modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ))) φ.1 := rfl

/-- Bottom-left continuous linear inclusion
$\mathrm{PW}^s(\mathbb{C}_I, R) \widehat{\otimes}_\sigma L^2(\widehat{G_1})
  \toL[\mathbb{C}]
  \mathrm{HS}^s(\mathbb{C}_I, (1/R, \infty)) \widehat{\otimes}_\sigma L^2(\widehat{G_1})$
in Eq. (9.2.2.47). -/
def paleyWienerSpectralLeftIncl (a b s R : ℝ) :
    spectralCutoffSubspace M a b s (measurableSet_Icc (a := R⁻¹) (b := 1)) →L[ℂ]
      spectralCutoffSubspace M a b s (measurableSet_Ici (a := R⁻¹)) :=
  let eL := paleyWienerVerticalEquiv M a b s (measurableSet_Icc (a := R⁻¹) (b := 1))
  let eM := paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := R⁻¹))
  eM.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((paleyWienerLeftIncl M a b s R).comp eL.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Bottom-right continuous linear projection
$\mathrm{HS}^s(\mathbb{C}_I, (1/R, \infty)) \widehat{\otimes}_\sigma L^2(\widehat{G_1})
  \toL[\mathbb{C}]
  \mathrm{HS}^s(\mathbb{C}_I, [1, \infty)) \widehat{\otimes}_\sigma L^2(\widehat{G_1})$
in Eq. (9.2.2.47). -/
def paleyWienerSpectralRightProj (a b s R : ℝ) :
    spectralCutoffSubspace M a b s (measurableSet_Ici (a := R⁻¹)) →L[ℂ]
      spectralCutoffSubspace M a b s (measurableSet_Ici (a := (1 : ℝ))) :=
  let eM := paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := R⁻¹))
  let eR := paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := (1 : ℝ)))
  eR.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((paleyWienerRightProj M a b s R).comp eM.symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem paleyWienerSpectralLeftIncl_apply (a b s R : ℝ)
    (H : spectralCutoffSubspace M a b s (measurableSet_Icc (a := R⁻¹) (b := 1))) :
    paleyWienerSpectralLeftIncl M a b s R H =
      paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := R⁻¹))
        (paleyWienerLeftIncl M a b s R
          ((paleyWienerVerticalEquiv M a b s (measurableSet_Icc (a := R⁻¹) (b := 1))).symm H)) :=
  rfl

@[simp]
theorem paleyWienerSpectralRightProj_apply (a b s R : ℝ)
    (F : spectralCutoffSubspace M a b s (measurableSet_Ici (a := R⁻¹))) :
    paleyWienerSpectralRightProj M a b s R F =
      paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := (1 : ℝ)))
        (paleyWienerRightProj M a b s R
          ((paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := R⁻¹))).symm F)) :=
  rfl

/-- **Left square commutativity** of diagram (9.2.2.47) (Theorem 9.2.2.13(3)). -/
theorem paleyWienerDiagram_comm_left (a b s R : ℝ)
    (φ : modulatedCutoffSubspace M a b s (measurableSet_Icc (a := R⁻¹) (b := 1))) :
    paleyWienerSpectralLeftIncl M a b s R
        (paleyWienerVerticalEquiv M a b s (measurableSet_Icc (a := R⁻¹) (b := 1)) φ) =
      paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := R⁻¹))
        (paleyWienerLeftIncl M a b s R φ) := by
  simp [paleyWienerSpectralLeftIncl_apply]

/-- **Right square commutativity** of diagram (9.2.2.47) (Theorem 9.2.2.13(3)). -/
theorem paleyWienerDiagram_comm_right (a b s R : ℝ)
    (φ : modulatedCutoffSubspace M a b s (measurableSet_Ici (a := R⁻¹))) :
    paleyWienerSpectralRightProj M a b s R
        (paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := R⁻¹)) φ) =
      paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := (1 : ℝ)))
        (paleyWienerRightProj M a b s R φ) := by
  simp [paleyWienerSpectralRightProj_apply]

/-- The top-left inclusion `paleyWienerLeftIncl` is an isometry, hence injective with closed range
(Theorem 9.2.2.13(3)). -/
theorem isometry_paleyWienerLeftIncl (a b s R : ℝ) :
    Isometry (paleyWienerLeftIncl M a b s R) := by
  intro φ₁ φ₂
  rfl

/-- `paleyWienerLeftIncl` is injective (left exactness of top row of Eq. (9.2.2.47)). -/
theorem injective_paleyWienerLeftIncl (a b s R : ℝ) :
    Function.Injective (paleyWienerLeftIncl M a b s R) :=
  (isometry_paleyWienerLeftIncl M a b s R).injective

/-- `paleyWienerLeftIncl` has closed range (Theorem 9.2.2.13(3)). -/
theorem isClosed_range_paleyWienerLeftIncl (a b s R : ℝ) :
    IsClosed (Set.range (paleyWienerLeftIncl M a b s R)) :=
  (isometry_paleyWienerLeftIncl M a b s R).isClosedEmbedding.isClosed_range

/-- **Middle exactness of top row of Eq. (9.2.2.47)** (Theorem 9.2.2.13(3)):
`LinearMap.range (paleyWienerLeftIncl) = LinearMap.ker (paleyWienerRightProj)`. -/
theorem paleyWienerDiagram_exact_top (a b s R : ℝ) :
    LinearMap.range (paleyWienerLeftIncl M a b s R).toLinearMap =
      LinearMap.ker (paleyWienerRightProj M a b s R).toLinearMap := by
  ext ⟨φ, hφ⟩
  constructor
  · rintro ⟨⟨x, hx⟩, hEq⟩
    have hxeq : x = φ := congrArg Subtype.val hEq
    subst hxeq
    change paleyWienerRightProj M a b s R ⟨x, hφ⟩ = 0
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, coe_paleyWienerRightProj_apply]
    exact (ker_cutoff_Ici_one_eq_range_cutoff_Icc M x hφ).mpr hx
  · intro hker
    have hzero : modulatedCutoffProj M (measurableSet_Ici (a := (1 : ℝ))) φ = 0 := by
      have h1 : (paleyWienerRightProj M a b s R ⟨φ, hφ⟩ :
          HardySobolevSpace M M.haarProductMeasure a b s) = 0 := congrArg Subtype.val hker
      rwa [coe_paleyWienerRightProj_apply] at h1
    have hmem := (ker_cutoff_Ici_one_eq_range_cutoff_Icc M φ hφ).mp hzero
    exact ⟨⟨φ, hmem⟩, Subtype.ext rfl⟩

/-- **Surjectivity of top-right map** of Eq. (9.2.2.47) for $R > 1$ (Theorem 9.2.2.13(3)). -/
theorem surjective_paleyWienerRightProj {a b s R : ℝ} (hR : 1 < R) :
    Function.Surjective (paleyWienerRightProj M a b s R) := by
  intro ⟨φ, hφ⟩
  refine ⟨⟨φ, cutoff_Ici_one_subset_Ici_inv M hR hφ⟩, ?_⟩
  apply Subtype.ext
  rw [coe_paleyWienerRightProj_apply]
  rcases hφ with ⟨ψ, rfl⟩
  exact modulatedCutoffProj_idempotent M measurableSet_Ici ψ

/-- **Openness of top-right map** of Eq. (9.2.2.47) for $R > 1$ (Theorem 9.2.2.13(3)), by the
Banach open mapping theorem on the complete Hilbert subspaces. -/
theorem isOpenMap_paleyWienerRightProj {a b s R : ℝ} (hR : 1 < R) :
    IsOpenMap (paleyWienerRightProj M a b s R) :=
  (paleyWienerRightProj M a b s R).isOpenMap (surjective_paleyWienerRightProj M hR)

/-- `paleyWienerSpectralLeftIncl` is an isometry, hence injective with closed range
(Theorem 9.2.2.13(3)). -/
theorem isometry_paleyWienerSpectralLeftIncl (a b s R : ℝ) :
    Isometry (paleyWienerSpectralLeftIncl M a b s R) := by
  let eL := paleyWienerVerticalEquiv M a b s (measurableSet_Icc (a := R⁻¹) (b := 1))
  let eM := paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := R⁻¹))
  intro H₁ H₂
  rw [paleyWienerSpectralLeftIncl_apply, paleyWienerSpectralLeftIncl_apply,
    eM.isometry.edist_eq, (isometry_paleyWienerLeftIncl M a b s R).edist_eq,
    eL.symm.isometry.edist_eq]

/-- `paleyWienerSpectralLeftIncl` is injective (left exactness of bottom row of Eq. (9.2.2.47)). -/
theorem injective_paleyWienerSpectralLeftIncl (a b s R : ℝ) :
    Function.Injective (paleyWienerSpectralLeftIncl M a b s R) :=
  (isometry_paleyWienerSpectralLeftIncl M a b s R).injective

/-- `paleyWienerSpectralLeftIncl` has closed range (Theorem 9.2.2.13(3)). -/
theorem isClosed_range_paleyWienerSpectralLeftIncl (a b s R : ℝ) :
    IsClosed (Set.range (paleyWienerSpectralLeftIncl M a b s R)) :=
  (isometry_paleyWienerSpectralLeftIncl M a b s R).isClosedEmbedding.isClosed_range

/-- **Middle exactness of bottom row of Eq. (9.2.2.47)** (Theorem 9.2.2.13(3)):
`LinearMap.range (paleyWienerSpectralLeftIncl) = LinearMap.ker (paleyWienerSpectralRightProj)`. -/
theorem paleyWienerDiagram_exact_bottom (a b s R : ℝ) :
    LinearMap.range (paleyWienerSpectralLeftIncl M a b s R).toLinearMap =
      LinearMap.ker (paleyWienerSpectralRightProj M a b s R).toLinearMap := by
  let eL := paleyWienerVerticalEquiv M a b s (measurableSet_Icc (a := R⁻¹) (b := 1))
  let eM := paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := R⁻¹))
  let eR := paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := (1 : ℝ)))
  ext F
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨H, rfl⟩
    rw [paleyWienerSpectralRightProj_apply, paleyWienerSpectralLeftIncl_apply]
    change eR (paleyWienerRightProj M a b s R
      (eM.symm (eM (paleyWienerLeftIncl M a b s R (eL.symm H))))) = 0
    rw [eM.symm_apply_apply]
    have hmem : paleyWienerLeftIncl M a b s R (eL.symm H) ∈
        LinearMap.ker (paleyWienerRightProj M a b s R).toLinearMap := by
      rw [← paleyWienerDiagram_exact_top M a b s R]
      exact ⟨eL.symm H, rfl⟩
    have h0 : paleyWienerRightProj M a b s R (paleyWienerLeftIncl M a b s R (eL.symm H)) = 0 :=
      hmem
    rw [h0, map_zero]
  · intro hker
    rw [paleyWienerSpectralRightProj_apply] at hker
    have hker_top : paleyWienerRightProj M a b s R (eM.symm F) = 0 := by
      apply eR.injective
      rw [map_zero]
      exact hker
    have hmem : eM.symm F ∈ LinearMap.range (paleyWienerLeftIncl M a b s R).toLinearMap := by
      rw [paleyWienerDiagram_exact_top M a b s R]
      exact hker_top
    rcases hmem with ⟨x, hx⟩
    have hx' : paleyWienerLeftIncl M a b s R x = eM.symm F := hx
    refine ⟨eL x, ?_⟩
    rw [paleyWienerSpectralLeftIncl_apply]
    change eM (paleyWienerLeftIncl M a b s R (eL.symm (eL x))) = F
    rw [eL.symm_apply_apply, hx', eM.apply_symm_apply]

/-- **Surjectivity of bottom-right map** of Eq. (9.2.2.47) for $R > 1$ (Theorem 9.2.2.13(3)). -/
theorem surjective_paleyWienerSpectralRightProj {a b s R : ℝ} (hR : 1 < R) :
    Function.Surjective (paleyWienerSpectralRightProj M a b s R) := by
  let eR := paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := (1 : ℝ)))
  intro Y
  obtain ⟨y, hy⟩ := eR.surjective Y
  obtain ⟨x, hx⟩ := surjective_paleyWienerRightProj M hR y
  refine ⟨paleyWienerVerticalEquiv M a b s (measurableSet_Ici (a := R⁻¹)) x, ?_⟩
  rw [paleyWienerDiagram_comm_right, hx, hy]

/-- **Openness of bottom-right map** of Eq. (9.2.2.47) for $R > 1$ (Theorem 9.2.2.13(3)). -/
theorem isOpenMap_paleyWienerSpectralRightProj {a b s R : ℝ} (hR : 1 < R) :
    IsOpenMap (paleyWienerSpectralRightProj M a b s R) :=
  (paleyWienerSpectralRightProj M a b s R).isOpenMap
    (surjective_paleyWienerSpectralRightProj M hR)

end PaleyWienerDiagram

end HarmonicAnalysis
