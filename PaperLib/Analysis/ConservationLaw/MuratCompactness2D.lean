/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ConservationLaw.BesselMultiplier2D
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Two-Dimensional Murat Compactness in `H⁻¹(ℝ²)`

This module establishes the two-dimensional Murat compactness theorem: if a uniformly $L^\infty$-
bounded sequence of planar vector fields $(p_r, q_r)$ supported in a common compact set
$K \subset \mathbb{R}^2$ converges weak-$*$ to $(p_0, q_0)$ and has distributional divergences
uniformly bounded of order zero on $K$, then $T_1 p_r + T_2 q_r \to T_1 p_0 + T_2 q_0$ strongly
in $L^2(\mathbb{R}^2, \mathbb{C})$, where $T_1, T_2$ are the Bessel-potential multipliers of order
$-1$ with symbols $\xi_0 (1 + \|\xi\|^2)^{-1/2}$ and $\xi_1 (1 + \|\xi\|^2)^{-1/2}$.

The proof avoids abstract Radon-measure duality by solving $w_r = J^{-2}(\partial_0 \delta p_r +
\partial_1 \delta q_r)$ in $W^{1,4}(\mathbb{R}^2)$ via the Mikhlin–Hörmander multiplier theorem,
obtaining uniform precompactness of $w_r$ on compacts via Morrey's embedding $W^{1,4}(\mathbb{R}^2)
\hookrightarrow C^{0, 1/2}(\mathbb{R}^2)$ and Arzelà–Ascoli, identifying the uniform limit as $0$
via distributional weak-$*$ convergence, and estimating
$\|\partial_0 \delta p_r + \partial_1 \delta q_r\|_{H^{-1}}^2 \le C \|w_r\|_{L^\infty(K)}$ via
simultaneous $W^{1,4} \cap H^1$ mollification.

## Main declarations

* `ConservationLaw.tendsto_div_besselNegOne_strong`: two-dimensional Murat compactness in
  $H^{-1}(\mathbb{R}^2)$ expressed via `besselMultiplier1` and `besselMultiplier2`.
-/

public section

noncomputable section

namespace ConservationLaw

open Filter MeasureTheory Metric Set Topology
open scoped BesselPotentialSpace BoundedContinuousFunction ComplexConjugate ContDiff
  Distributions ENNReal FourierTransform InnerProductSpace LineDeriv NNReal Real SchwartzMap
open TauCeti TemperedDistribution TopologicalSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : E2 := EuclideanSpace.single 0 1

private abbrev e1 : E2 := EuclideanSpace.single 1 1

private abbrev p4 : ℝ≥0 := 4

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma opNorm_ofRealCLM_le : ‖Complex.ofRealCLM‖ ≤ 1 :=
  Complex.ofRealCLM.opNorm_le_bound zero_le_one fun x ↦ by simp

private lemma opNorm_reCLM_le : ‖Complex.reCLM‖ ≤ 1 :=
  Complex.reCLM.opNorm_le_bound zero_le_one fun z ↦ by simpa using Complex.abs_re_le_norm z

private lemma norm_ofRealCLM_compLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure E2)) :
    ‖Complex.ofRealCLM.compLp f‖ ≤ ‖f‖ :=
  (Complex.ofRealCLM.norm_compLp_le f).trans <|
    (mul_le_mul_of_nonneg_right opNorm_ofRealCLM_le (norm_nonneg f)).trans (by rw [one_mul])

private lemma norm_reCLM_compLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure E2)) :
    ‖Complex.reCLM.compLp f‖ ≤ ‖f‖ :=
  (Complex.reCLM.norm_compLp_le f).trans <|
    (mul_le_mul_of_nonneg_right opNorm_reCLM_le (norm_nonneg f)).trans (by rw [one_mul])

/-! ### `H¹` Norm Comparison and Real-Valued Tempered Distributions -/

/-- Comparing the `H¹` Bessel-potential norm with the `L²` norms of a function and its two partial
derivatives on `ℝ²`. -/
private lemma norm_sq_besselPotentialSpace_one_le {v : H^{1}(E2, ℂ)}
    {f g0 g1 : Lp ℂ 2 (volume : Measure E2)}
    (hf : v.toDistr = (f : 𝓢'(E2, ℂ)))
    (hg0 : ∂_{e0} v.toDistr = (g0 : 𝓢'(E2, ℂ)))
    (hg1 : ∂_{e1} v.toDistr = (g1 : 𝓢'(E2, ℂ))) :
    ‖v‖ ^ 2 ≤ ‖f‖ ^ 2 + ‖g0‖ ^ 2 + ‖g1‖ ^ 2 := by
  have hinj := LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure E2)) (p := 2))
  have hT0 : besselMultiplier0 v.toLp = f := hinj <| by
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      toTemperedDistribution_besselMultiplier0, BesselPotentialSpace.besselPotential_neg_toLp_eq,
      hf]
  have hT1 : (2 * π * Complex.I) • besselMultiplier1 v.toLp = g0 := hinj <| by
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, map_smul,
      toTemperedDistribution_besselMultiplier1, besselPotential_neg_one_comm_lineDerivOp,
      BesselPotentialSpace.besselPotential_neg_toLp_eq, hg0]
  have hT2 : (2 * π * Complex.I) • besselMultiplier2 v.toLp = g1 := hinj <| by
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, map_smul,
      toTemperedDistribution_besselMultiplier2, besselPotential_neg_one_comm_lineDerivOp,
      BesselPotentialSpace.besselPotential_neg_toLp_eq, hg1]
  have hnorm_sq : ‖v.toLp‖ ^ 2 =
      ‖besselMultiplier0 v.toLp‖ ^ 2 + ‖besselMultiplier1 v.toLp‖ ^ 2 +
        ‖besselMultiplier2 v.toLp‖ ^ 2 := by
    have hid : inner ℂ v.toLp v.toLp =
        inner ℂ (besselMultiplier0 v.toLp) (besselMultiplier0 v.toLp) +
          inner ℂ (besselMultiplier1 v.toLp) (besselMultiplier1 v.toLp) +
          inner ℂ (besselMultiplier2 v.toLp) (besselMultiplier2 v.toLp) := by
      nth_rw 1 [← besselMultiplier0_sq_add_besselMultiplier1_sq_add_besselMultiplier2_sq v.toLp]
      rw [inner_add_left, inner_add_left, inner_besselMultiplier0_left,
        inner_besselMultiplier1_left, inner_besselMultiplier2_left]
    have hre := congrArg Complex.re hid
    simp only [inner_self_eq_norm_sq_to_K, Complex.add_re, Complex.coe_algebraMap,
      ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre
  have h2pi : (1 : ℝ) ≤ ‖(2 * π * Complex.I : ℂ)‖ := by
    have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] using hpi
  have h1_le : ‖besselMultiplier1 v.toLp‖ ≤ ‖g0‖ := by
    rw [← hT1, norm_smul]; exact le_mul_of_one_le_left (norm_nonneg _) h2pi
  have h2_le : ‖besselMultiplier2 v.toLp‖ ≤ ‖g1‖ := by
    rw [← hT2, norm_smul]; exact le_mul_of_one_le_left (norm_nonneg _) h2pi
  rw [← BesselPotentialSpace.norm_toLp_eq, hnorm_sq, hT0]
  nlinarith [norm_nonneg (besselMultiplier1 v.toLp), norm_nonneg (besselMultiplier2 v.toLp)]

private def IsRealDistr (T : 𝓢'(E2, ℂ)) : Prop :=
  ∀ φ : 𝓢(E2, ℂ), (∀ x, (φ x).im = 0) → (T φ).im = 0

private lemma integrable_schwartz_smul_lp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (φ : 𝓢(E2, ℂ)) (f : Lp ℂ p (volume : Measure E2)) :
    Integrable (fun x : E2 ↦ φ x • f x) (volume : Measure E2) := by
  have : p.HolderConjugate (1 - p⁻¹)⁻¹ := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  have : Fact (1 ≤ (1 - p⁻¹)⁻¹) := by simp [fact_iff]
  have hint := L1.integrable_coeFn
    ((ContinuousLinearMap.lsmul ℂ ℂ).flip.holder (r := 1) f (φ.toLp (1 - p⁻¹)⁻¹ volume))
  refine hint.congr ?_
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).flip.coeFn_holder (r := 1) f
    (φ.toLp (1 - p⁻¹)⁻¹ volume), φ.coeFn_toLp (1 - p⁻¹)⁻¹ volume] with x hx hφ
  simp [hx, hφ]

private lemma isRealDistr_ofRealLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℝ p (volume : Measure E2)) :
    IsRealDistr ((Complex.ofRealCLM.compLp f : Lp ℂ p (volume : Measure E2)) : 𝓢'(E2, ℂ)) := by
  intro φ hφ
  rw [Lp.toTemperedDistribution_apply]
  change Complex.imCLM (∫ x : E2, φ x • (Complex.ofRealCLM.compLp f : Lp ℂ p volume) x) = 0
  rw [← Complex.imCLM.integral_comp_comm
    (integrable_schwartz_smul_lp φ (Complex.ofRealCLM.compLp f))]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
  simp [hx, hφ x]

private lemma isRealDistr_add {T₁ T₂ : 𝓢'(E2, ℂ)} (h₁ : IsRealDistr T₁) (h₂ : IsRealDistr T₂) :
    IsRealDistr (T₁ + T₂) := fun φ hφ ↦ by simp [h₁ φ hφ, h₂ φ hφ]

private lemma isRealDistr_lineDerivOp (v : E2) {T : 𝓢'(E2, ℂ)} (hT : IsRealDistr T) :
    IsRealDistr (∂_{v} T) := by
  intro φ hφ
  rw [TemperedDistribution.lineDerivOp_apply_apply]
  have hderiv : ∀ x, ((∂_{v} φ : 𝓢(E2, ℂ)) x).im = 0 := fun x ↦ by
    have hcomp := Complex.imCLM.hasFDerivAt.comp x (φ.differentiableAt (x := x)).hasFDerivAt
    have hf0 : fderiv ℝ (fun y : E2 ↦ (φ y).im) x = 0 := by
      rw [show (fun y : E2 ↦ (φ y).im) = 0 from funext hφ]; simp
    have hval := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L v) (hcomp.fderiv.symm.trans hf0)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; simpa using hval
  exact hT (-∂_{v} φ) fun x ↦ by simp [hderiv x]

private lemma isReal_schwartz_besselPotential (s : ℝ) (φ : 𝓢(E2, ℂ)) (hφ : ∀ x, (φ x).im = 0) :
    ∀ x, (SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : E2 ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ x).im = 0 := by
  intro x
  set m : E2 → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hm : m.HasTemperateGrowth := by fun_prop
  have hφ_conj : ∀ y, star (φ y) = φ y := fun y ↦ Complex.conj_eq_iff_im.mpr (hφ y)
  have hF_conj : ∀ ξ, star (𝓕 φ ξ) = 𝓕 φ (-ξ) := fun ξ ↦ by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, Complex.star_def,
      ← integral_conj]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply, ← Complex.exp_conj,
      map_neg, Complex.conj_ofReal, Complex.conj_I, inner_neg_right, mul_neg, neg_mul, neg_neg,
      Complex.ofReal_neg]
    rw [show (starRingEnd ℂ) (φ y) = φ y from hφ_conj y]
  have hψ_conj : ∀ ξ, star (SchwartzMap.smulLeftCLM ℂ m (𝓕 φ) ξ) =
      SchwartzMap.smulLeftCLM ℂ m (𝓕 φ) (-ξ) := fun ξ ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply hm, SchwartzMap.smulLeftCLM_apply_apply hm]
    simp only [smul_eq_mul, star_mul', m, norm_neg, Complex.star_def, Complex.conj_ofReal,
      hF_conj ξ]
  have hval_conj : star (SchwartzMap.fourierMultiplierCLM ℂ m φ x) =
      SchwartzMap.fourierMultiplierCLM ℂ m φ x := by
    rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_apply_eq_fourier_neg,
      SchwartzMap.fourier_coe, Real.fourier_eq, Complex.star_def, ← integral_conj,
      ← integral_neg_eq_self (fun ξ : E2 ↦
        Real.fourierChar (-inner ℝ ξ (-x)) • SchwartzMap.smulLeftCLM ℂ m (𝓕 φ) ξ) volume]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I, inner_neg_left, inner_neg_right, mul_neg,
      neg_mul, neg_neg, Complex.ofReal_neg]
    rw [show (starRingEnd ℂ) (SchwartzMap.smulLeftCLM ℂ m (𝓕 φ) ξ) =
      SchwartzMap.smulLeftCLM ℂ m (𝓕 φ) (-ξ) from hψ_conj ξ]
  exact Complex.conj_eq_iff_im.mp hval_conj

private lemma isRealDistr_besselPotential (s : ℝ) {T : 𝓢'(E2, ℂ)} (hT : IsRealDistr T) :
    IsRealDistr (besselPotential E2 ℂ s T) := by
  intro φ hφ
  rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply,
    SchwartzMap.fourier_smulLeftCLM_fourierInv_eq (by fun_prop)]
  simp only [norm_neg]
  exact hT _ (isReal_schwartz_besselPotential s φ hφ)

private lemma ae_im_eq_zero_of_isRealDistr {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : Lp ℂ p (volume : Measure E2)} (hg : IsRealDistr (g : 𝓢'(E2, ℂ))) :
    ∀ᵐ x ∂(volume : Measure E2), (g x).im = 0 := by
  let gIm : Lp ℂ p (volume : Measure E2) := (Complex.ofRealCLM.comp Complex.imCLM).compLp g
  have him0 : gIm = 0 := by
    refine LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure E2)) (p := p)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, map_zero]
    ext φ
    simp only [zero_apply, Lp.toTemperedDistribution_apply]
    set φre : 𝓢(E2, ℂ) := φ.postcompCLM (Complex.ofRealCLM.comp Complex.reCLM)
    set φim : 𝓢(E2, ℂ) := φ.postcompCLM (Complex.ofRealCLM.comp Complex.imCLM)
    have hclm : ∀ ψ : 𝓢(E2, ℂ), ((∫ x : E2, ψ x • g x).im : ℂ) =
        ∫ x : E2, ((ψ x • g x).im : ℂ) := fun ψ ↦ by
      change (Complex.ofRealCLM.comp Complex.imCLM) (∫ x : E2, ψ x • g x) = _
      rw [← (Complex.ofRealCLM.comp Complex.imCLM).integral_comp_comm
        (integrable_schwartz_smul_lp ψ g)]
      rfl
    have hi1 : Integrable (fun x : E2 ↦ ((φre x • g x).im : ℂ)) volume :=
      (Complex.ofRealCLM.comp Complex.imCLM).integrable_comp (integrable_schwartz_smul_lp φre g)
    have hi2 : Integrable (fun x : E2 ↦ Complex.I * ((φim x • g x).im : ℂ)) volume :=
      ((Complex.ofRealCLM.comp Complex.imCLM).integrable_comp
        (integrable_schwartz_smul_lp φim g)).const_mul Complex.I
    have hsplit : ∫ x : E2, φ x • gIm x =
        (((g : 𝓢'(E2, ℂ)) φre).im : ℂ) + Complex.I * (((g : 𝓢'(E2, ℂ)) φim).im : ℂ) := by
      rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, hclm, hclm,
        ← integral_const_mul, ← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [(Complex.ofRealCLM.comp Complex.imCLM).coeFn_compLp g] with x hx
      simp only [gIm, hx, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        Complex.imCLM_apply, φre, φim, SchwartzMap.postcompCLM_apply,
        Complex.reCLM_apply, smul_eq_mul]
      apply Complex.ext <;> simp
    rw [hsplit, hg φre fun x ↦ by simp [φre], hg φim fun x ↦ by simp [φim]]; simp
  filter_upwards [(Complex.ofRealCLM.comp Complex.imCLM).coeFn_compLp g,
    Lp.coeFn_zero ℂ p (volume : Measure E2)] with x hx hz
  have h0 : gIm x = 0 := by rw [him0]; exact hz
  have h1 : (((g x).im : ℝ) : ℂ) = 0 := by simpa [gIm] using hx.symm.trans h0
  exact_mod_cast h1

/-! ### `W^{1,4}` Bessel-Potential Regularity and the 2D Murat Estimate -/

/-- Reinterpret the value of a whole-space Sobolev function as an `Lp` element on `volume`. -/
private def w1pValueLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : W1p (volume : Measure E2) ⊤ p) :
    Lp ℝ p (volume : Measure E2) :=
  (show MemLp (W1p.value w) p (volume : Measure E2) by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value w)).toLp _

private lemma w1pValueLp_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : W1p (volume : Measure E2) ⊤ p) :
    (w1pValueLp w : E2 → ℝ) =ᵐ[volume] W1p.value w :=
  MemLp.coeFn_toLp _

private lemma exists_lp4_fourierMultiplier_of_symbol {m : E2 → ℝ} (hm : m.HasTemperateGrowth)
    (hder : ∀ k ≤ 2, ∃ C : ℝ, ∀ ξ : E2,
      ‖iteratedFDeriv ℝ k m ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2),
      ∃ g : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2),
        TemperedDistribution.fourierMultiplierCLM ℂ (fun ξ ↦ (m ξ : ℂ)) (f : 𝓢'(E2, ℂ)) =
          (g : 𝓢'(E2, ℂ)) ∧ ‖g‖ ≤ C * ‖f‖ := by
  have hN : Module.finrank ℝ E2 < 2 * 2 := by simp [E2]
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le
      (V := E2) (F := ℂ) (N := 2) (p := (p4 : ℝ≥0∞)) hN (by norm_num [p4]) (by norm_num [p4])
  have hder' : ∀ k : ℕ, ∃ C : ℝ, k ≤ 2 → ∀ ξ : E2,
      ‖iteratedFDeriv ℝ k m ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := fun k ↦ by
    by_cases hk : k ≤ 2
    · obtain ⟨C, hC⟩ := hder k hk; exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose Ck hCk using hder'
  set A : ℝ≥0 := ∑ k ∈ Finset.range 3, ‖Ck k‖₊
  have hmℂ : (fun ξ : E2 ↦ (m ξ : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hm
  have hbound : ∀ k ≤ 2, ∀ ξ : E2, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun x ↦ (m x : ℂ)) ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k := fun k hk ξ hξ ↦ by
    have hreal : ‖iteratedFDeriv ℝ k (fun x ↦ (m x : ℂ)) ξ‖ = ‖iteratedFDeriv ℝ k m ξ‖ :=
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hm.1.contDiffAt (mod_cast le_top)
    have hCk_le : ‖Ck k‖ ≤ (A : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun j ↦ ‖Ck j‖₊) (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hpow : (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) ≤ (‖ξ‖ ^ k)⁻¹ := by
      calc (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)
          ≤ (‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpos) (by linarith)
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) zero_le_two)
        _ = ‖ξ‖ ^ (-(k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; ring
        _ = (‖ξ‖ ^ k)⁻¹ := by rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
    rw [hreal, div_eq_mul_inv]
    exact (hCk k hk ξ).trans <|
      (mul_le_mul_of_nonneg_right (Real.le_norm_self (Ck k)) (by positivity)).trans <|
        mul_le_mul hCk_le hpow (by positivity) (NNReal.coe_nonneg A)
  refine ⟨(C₀ * A : ℝ≥0), NNReal.coe_nonneg _, fun f ↦ ?_⟩
  obtain ⟨g, hgeq, hgnorm⟩ := hC₀ hmℂ (A := A) hbound f
  exact ⟨g, hgeq, by simpa only [NNReal.coe_mul] using hgnorm⟩

private lemma exists_lp4_besselNegOne :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2),
      ∃ g : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2),
        besselPotential E2 ℂ (-1) (f : 𝓢'(E2, ℂ)) = (g : 𝓢'(E2, ℂ)) ∧ ‖g‖ ≤ C * ‖f‖ := by
  have hm : (fun ξ : E2 ↦ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)).HasTemperateGrowth := by fun_prop
  refine exists_lp4_fourierMultiplier_of_symbol hm fun k _ ↦ ?_
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E2)
    (-1 / 2 : ℝ) k
  refine ⟨|C|, fun ξ ↦ (hC ξ).trans ?_⟩
  gcongr
  · exact le_abs_self C
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · linarith

private lemma exists_lp4_besselNegOne_lineDeriv (v : E2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2),
      ∃ g : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2),
        besselPotential E2 ℂ (-1) (∂_{v} (f : 𝓢'(E2, ℂ))) = (g : 𝓢'(E2, ℂ)) ∧
          ‖g‖ ≤ C * ‖f‖ := by
  have hm : (fun ξ : E2 ↦ inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)).HasTemperateGrowth := by
    fun_prop
  obtain ⟨C, hC, hmul⟩ := exists_lp4_fourierMultiplier_of_symbol hm fun k _ ↦ by
    obtain ⟨Ck, hCk⟩ :=
      TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le v (-1 / 2 : ℝ) k
    exact ⟨Ck, fun ξ ↦ (hCk ξ).trans_eq (by ring_nf)⟩
  refine ⟨(2 * π) * C, by positivity, fun f ↦ ?_⟩
  obtain ⟨g₀, hg₀, hgnorm⟩ := hmul f
  refine ⟨(2 * π * Complex.I) • g₀, ?_, ?_⟩
  · rw [besselPotential_neg_one_lineDerivOp_eq, hg₀, ← Lp.toTemperedDistributionCLM_apply,
      ← map_smul, Lp.toTemperedDistributionCLM_apply]
  · rw [norm_smul, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc (2 * π) * ‖g₀‖ ≤ (2 * π) * (C * ‖f‖) := by gcongr
      _ = (2 * π * C) * ‖f‖ := by ring

/-- Assemble a real `W^{1,4}(ℝ²)` function from real-valued `L⁴` tempered distributions representing
a function and its two directional weak derivatives. -/
private lemma exists_w14_of_real_lp4_derivs {wℂ g0ℂ g1ℂ : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)}
    (hw_real : IsRealDistr (wℂ : 𝓢'(E2, ℂ))) (hg0_real : IsRealDistr (g0ℂ : 𝓢'(E2, ℂ)))
    (hg1_real : IsRealDistr (g1ℂ : 𝓢'(E2, ℂ)))
    (hd0 : ∂_{e0} (wℂ : 𝓢'(E2, ℂ)) = (g0ℂ : 𝓢'(E2, ℂ)))
    (hd1 : ∂_{e1} (wℂ : 𝓢'(E2, ℂ)) = (g1ℂ : 𝓢'(E2, ℂ))) :
    ∃ w : W1p (volume : Measure E2) ⊤ (p4 : ℝ≥0∞),
      ‖w‖ ≤ ‖wℂ‖ + ‖g0ℂ‖ + ‖g1ℂ‖ ∧
      ((Complex.ofRealCLM.compLp (w1pValueLp w) :
          Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ)) = (wℂ : 𝓢'(E2, ℂ)) := by
  have hre_back : ∀ (z : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)), IsRealDistr (z : 𝓢'(E2, ℂ)) →
      Complex.ofRealCLM.compLp (Complex.reCLM.compLp z) = z := fun z hz ↦ Lp.ext <| by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp z),
      Complex.reCLM.coeFn_compLp z, ae_im_eq_zero_of_isRealDistr hz] with x h1 h2 h3
    rw [h1, h2]; exact Complex.ext rfl (by simpa using h3.symm)
  set wℝ : Lp ℝ (p4 : ℝ≥0∞) (volume : Measure E2) := Complex.reCLM.compLp wℂ
  set g0ℝ : Lp ℝ (p4 : ℝ≥0∞) (volume : Measure E2) := Complex.reCLM.compLp g0ℂ
  set g1ℝ : Lp ℝ (p4 : ℝ≥0∞) (volume : Measure E2) := Complex.reCLM.compLp g1ℂ
  have hw_back : Complex.ofRealCLM.compLp wℝ = wℂ := hre_back wℂ hw_real
  have hg0_back : Complex.ofRealCLM.compLp g0ℝ = g0ℂ := hre_back g0ℂ hg0_real
  have hg1_back : Complex.ofRealCLM.compLp g1ℝ = g1ℂ := hre_back g1ℂ hg1_real
  set L0 : ℝ →L[ℝ] E2 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e0
  set L1 : ℝ →L[ℝ] E2 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e1
  set gradℝ : Lp E2 (p4 : ℝ≥0∞) (volume : Measure E2) := L0.compLp g0ℝ + L1.compLp g1ℝ
  have hgrad_ae : ∀ᵐ x ∂(volume : Measure E2), gradℝ x = g0ℝ x • e0 + g1ℝ x • e1 := by
    filter_upwards [Lp.coeFn_add (L0.compLp g0ℝ) (L1.compLp g1ℝ), L0.coeFn_compLp g0ℝ,
      L1.coeFn_compLp g1ℝ] with x hadd h0' h1'
    change (L0.compLp g0ℝ + L1.compLp g1ℝ) x = _
    rw [hadd, Pi.add_apply, h0', h1']; simp [L0, L1]
  have hweakF : HasWeakFDerivOn (volume : Measure E2) ⊤ wℝ (fun x ↦ innerSL ℝ (gradℝ x)) := by
    refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (((Lp.memLp wℝ).locallyIntegrable (by norm_num [p4])).locallyIntegrableOn _) fun i ↦ ?_
    fin_cases i
    · dsimp only
      rw [show (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis ⟨0, by decide⟩ = e0 by
        simp [e0, EuclideanSpace.basisFun_apply]]
      refine ((hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq wℝ g0ℝ e0).mpr <|
        by rw [hw_back, hg0_back, hd0]).congr_ae_deriv ?_
      rw [Opens.coe_top, Measure.restrict_univ]
      filter_upwards [hgrad_ae] with x hx
      simp [hx, e0, e1, EuclideanSpace.inner_single_right]
    · dsimp only
      rw [show (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis ⟨1, by decide⟩ = e1 by
        simp [e1, EuclideanSpace.basisFun_apply]]
      refine ((hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq wℝ g1ℝ e1).mpr <|
        by rw [hw_back, hg1_back, hd1]).congr_ae_deriv ?_
      rw [Opens.coe_top, Measure.restrict_univ]
      filter_upwards [hgrad_ae] with x hx
      simp [hx, e0, e1, EuclideanSpace.inner_single_right]
  have hwℝ_top :
      MemLp wℝ (p4 : ℝ≥0∞) ((volume : Measure E2).restrict ((⊤ : Opens E2) : Set E2)) := by
    rw [Opens.coe_top, Measure.restrict_univ]; exact Lp.memLp wℝ
  have hgradℝ_top :
      MemLp gradℝ (p4 : ℝ≥0∞) ((volume : Measure E2).restrict ((⊤ : Opens E2) : Set E2)) := by
    rw [Opens.coe_top, Measure.restrict_univ]; exact Lp.memLp gradℝ
  let w : W1p (volume : Measure E2) ⊤ (p4 : ℝ≥0∞) :=
    W1p.mk (hwℝ_top.toLp wℝ) (hgradℝ_top.toLp gradℝ)
      ((hweakF.congr_ae hwℝ_top.coeFn_toLp.symm).congr_ae_deriv
        (hgradℝ_top.coeFn_toLp.symm.mono fun x hx ↦ congrArg (innerSL ℝ) hx))
  have hgrad_norm : ‖gradℝ‖ ≤ ‖g0ℝ‖ + ‖g1ℝ‖ := by
    have hL0 : ‖L0‖ ≤ 1 := L0.opNorm_le_bound zero_le_one fun t ↦ by simp [L0, e0, norm_smul]
    have hL1 : ‖L1‖ ≤ 1 := L1.opNorm_le_bound zero_le_one fun t ↦ by simp [L1, e1, norm_smul]
    exact (norm_add_le _ _).trans <| add_le_add
      ((L0.norm_compLp_le g0ℝ).trans <|
        (mul_le_mul_of_nonneg_right hL0 (norm_nonneg _)).trans (by rw [one_mul]))
      ((L1.norm_compLp_le g1ℝ).trans <|
        (mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)).trans (by rw [one_mul]))
  have hw_val_norm : ‖W1p.value w‖ = ‖wℝ‖ := by
    rw [W1p.value_mk, Lp.norm_def, Lp.norm_def]; congr 1
    rw [eLpNorm_congr_ae hwℝ_top.coeFn_toLp, Opens.coe_top, Measure.restrict_univ]
  have hw_grad_norm : ‖W1p.gradient w‖ = ‖gradℝ‖ := by
    rw [W1p.gradient_mk, Lp.norm_def, Lp.norm_def]; congr 1
    rw [eLpNorm_congr_ae hgradℝ_top.coeFn_toLp, Opens.coe_top, Measure.restrict_univ]
  have hw_val_eq : w1pValueLp w = wℝ := Lp.ext <| by
    have htop : (hwℝ_top.toLp wℝ : E2 → ℝ) =ᵐ[volume] wℝ := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hwℝ_top.coeFn_toLp
    exact (w1pValueLp_ae w).trans (by simpa only [w, W1p.value_mk] using htop)
  refine ⟨w, ?_, by rw [hw_val_eq, hw_back]⟩
  calc ‖w‖ ≤ ‖W1p.value w‖ + ‖W1p.gradient w‖ := W1p.norm_le_norm_value_add_norm_gradient w
    _ = ‖wℝ‖ + ‖gradℝ‖ := by rw [hw_val_norm, hw_grad_norm]
    _ ≤ ‖wℂ‖ + (‖g0ℂ‖ + ‖g1ℂ‖) :=
        add_le_add (norm_reCLM_compLp_le wℂ)
          (hgrad_norm.trans (add_le_add (norm_reCLM_compLp_le g0ℂ) (norm_reCLM_compLp_le g1ℂ)))
    _ = ‖wℂ‖ + ‖g0ℂ‖ + ‖g1ℂ‖ := by ring

/-- For `p, q ∈ L⁴(ℝ²)`, `J⁻² (∂₀ p + ∂₁ q)` lies in `W^{1,4}(ℝ²)` with uniform norm bound. -/
private lemma exists_w14_besselNegTwo_div :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : Lp ℝ (p4 : ℝ≥0∞) (volume : Measure E2)),
      ∃ w : W1p (volume : Measure E2) ⊤ (p4 : ℝ≥0∞),
        ‖w‖ ≤ C * (‖p‖ + ‖q‖) ∧
        ((Complex.ofRealCLM.compLp (w1pValueLp w) :
            Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ)) =
          besselPotential E2 ℂ (-2)
            (∂_{e0} ((Complex.ofRealCLM.compLp p :
                Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ)) +
             ∂_{e1} ((Complex.ofRealCLM.compLp q :
                Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ))) := by
  obtain ⟨C₀, hC₀, hJ⟩ := exists_lp4_besselNegOne
  obtain ⟨C₁, hC₁, hD0⟩ := exists_lp4_besselNegOne_lineDeriv e0
  obtain ⟨C₂, hC₂, hD1⟩ := exists_lp4_besselNegOne_lineDeriv e1
  set C := (C₀ + C₁ + C₂) * max C₁ C₂
  refine ⟨C, by positivity, fun p q ↦ ?_⟩
  set pℂ : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2) := Complex.ofRealCLM.compLp p
  set qℂ : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2) := Complex.ofRealCLM.compLp q
  obtain ⟨h0, hh0, hn0⟩ := hD0 pℂ
  obtain ⟨h1, hh1, hn1⟩ := hD1 qℂ
  set h : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2) := h0 + h1
  have hh_eq : (h : 𝓢'(E2, ℂ)) = besselPotential E2 ℂ (-1)
      (∂_{e0} (pℂ : 𝓢'(E2, ℂ)) + ∂_{e1} (qℂ : 𝓢'(E2, ℂ))) := by
    rw [← Lp.toTemperedDistributionCLM_apply, map_add, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, map_add, hh0, hh1]
  obtain ⟨wℂ, hwℂ, hwn⟩ := hJ h
  obtain ⟨g0ℂ, hg0ℂ, hg0n⟩ := hD0 h
  obtain ⟨g1ℂ, hg1ℂ, hg1n⟩ := hD1 h
  have hwℂ_eq : (wℂ : 𝓢'(E2, ℂ)) =
      besselPotential E2 ℂ (-2) (∂_{e0} (pℂ : 𝓢'(E2, ℂ)) + ∂_{e1} (qℂ : 𝓢'(E2, ℂ))) := by
    rw [← hwℂ, hh_eq, besselPotential_besselPotential_apply, show (-1 : ℝ) + (-1) = -2 by norm_num]
  have hdiv_real : IsRealDistr (∂_{e0} (pℂ : 𝓢'(E2, ℂ)) + ∂_{e1} (qℂ : 𝓢'(E2, ℂ))) :=
    isRealDistr_add (isRealDistr_lineDerivOp e0 (isRealDistr_ofRealLp p))
      (isRealDistr_lineDerivOp e1 (isRealDistr_ofRealLp q))
  have hh_real : IsRealDistr (h : 𝓢'(E2, ℂ)) := by
    rw [hh_eq]; exact isRealDistr_besselPotential (-1) hdiv_real
  obtain ⟨w, hwn', hwd⟩ := exists_w14_of_real_lp4_derivs
    (by rw [hwℂ_eq]; exact isRealDistr_besselPotential (-2) hdiv_real)
    (by rw [← hg0ℂ]; exact isRealDistr_besselPotential (-1) (isRealDistr_lineDerivOp e0 hh_real))
    (by rw [← hg1ℂ]; exact isRealDistr_besselPotential (-1) (isRealDistr_lineDerivOp e1 hh_real))
    (by rw [← hwℂ, ← hg0ℂ, besselPotential_neg_one_comm_lineDerivOp])
    (by rw [← hwℂ, ← hg1ℂ, besselPotential_neg_one_comm_lineDerivOp])
  have hh_norm : ‖h‖ ≤ max C₁ C₂ * (‖p‖ + ‖q‖) := by
    have hp_n : ‖pℂ‖ ≤ ‖p‖ := norm_ofRealCLM_compLp_le p
    have hq_n : ‖qℂ‖ ≤ ‖q‖ := norm_ofRealCLM_compLp_le q
    calc ‖h‖ ≤ ‖h0‖ + ‖h1‖ := norm_add_le _ _
      _ ≤ C₁ * ‖pℂ‖ + C₂ * ‖qℂ‖ := add_le_add hn0 hn1
      _ ≤ max C₁ C₂ * ‖p‖ + max C₁ C₂ * ‖q‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max C₁ C₂ * (‖p‖ + ‖q‖) := by ring
  refine ⟨w, ?_, hwd.trans hwℂ_eq⟩
  calc ‖w‖ ≤ ‖wℂ‖ + ‖g0ℂ‖ + ‖g1ℂ‖ := hwn'
    _ ≤ C₀ * ‖h‖ + C₁ * ‖h‖ + C₂ * ‖h‖ := add_le_add (add_le_add hwn hg0n) hg1n
    _ = (C₀ + C₁ + C₂) * ‖h‖ := by ring
    _ ≤ (C₀ + C₁ + C₂) * (max C₁ C₂ * (‖p‖ + ‖q‖)) := by gcongr
    _ = C * (‖p‖ + ‖q‖) := by ring

/-- If `f ∈ L⁴(ℝ²)` vanishes a.e. outside a compact set `K`, then `f ∈ L²(ℝ²)`. -/
private lemma memLp_two_of_memLp_four_of_ae_zero_outside {F : Type*} [NormedAddCommGroup F]
    {K : Set E2} (hK : IsCompact K) {f : E2 → F} (hf : MemLp f (p4 : ℝ≥0∞) (volume : Measure E2))
    (hsupp : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → f x = 0) :
    MemLp f 2 (volume : Measure E2) := by
  have : IsFiniteMeasure ((volume : Measure E2).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  refine ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
    ((hf.restrict K).mono_exponent (by norm_num [p4]))).ae_eq ?_
  filter_upwards [hsupp] with x hx
  by_cases hmem : x ∈ K <;> simp [hmem, hx]

/-- The `H¹ × H⁻¹` pairing evaluates `u.toDistr` on Schwartz test functions. -/
private lemma besselPotentialPairing_one_toBesselPotentialSpaceCLM (ψ : 𝓢(E2, ℂ))
    (u : H^{-1}(E2, ℂ)) :
    (ContinuousLinearMap.lsmul ℂ ℂ).besselPotentialPairing 1 2 2
      (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ) u = u.toDistr ψ := by
  rw [ContinuousLinearMap.besselPotentialPairing_apply,
    ← BesselPotentialSpace.besselPotential_neg_toLp_eq (f := u),
    TemperedDistribution.besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply,
    SchwartzMap.fourier_smulLeftCLM_fourierInv_eq (by fun_prop)]
  simp only [norm_neg, neg_neg]
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp_toBesselPotentialSpaceCLM (s := 1) (p := 2) ψ] with x hx
  rw [hx]; simp

/-- For a real-valued distribution `u ∈ H⁻¹(ℝ², ℂ)`, pairing `J⁻¹ u.toLp ∈ H¹(ℝ², ℂ)` with `u`
recovers `‖u‖²`. -/
private lemma besselPotentialPairing_self_re_eq_norm_sq {u : H^{-1}(E2, ℂ)}
    (hu_real : IsRealDistr u.toDistr) :
    ((ContinuousLinearMap.lsmul ℂ ℂ).besselPotentialPairing 1 2 2
      (BesselPotentialSpace.ofLp 1 u.toLp) u).re = ‖u‖ ^ 2 := by
  have huLp_distr : ((u.toLp : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) =
      besselPotential E2 ℂ (-1) u.toDistr := by
    rw [← BesselPotentialSpace.besselPotential_neg_toLp_eq (f := u),
      besselPotential_besselPotential_apply, neg_neg, add_neg_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply]
  have huLp_im : ∀ᵐ x ∂(volume : Measure E2), (u.toLp x).im = 0 := by
    refine ae_im_eq_zero_of_isRealDistr ?_
    rw [huLp_distr]; exact isRealDistr_besselPotential (-1) hu_real
  rw [ContinuousLinearMap.besselPotentialPairing_apply]
  set h1 := (ContinuousLinearMap.lsmul ℂ ℂ).holder 1 u.toLp u.toLp
  have hmul_int : Integrable (fun x : E2 ↦ u.toLp x * u.toLp x) volume :=
    (L1.integrable_coeFn h1).congr
      (((ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 1) u.toLp u.toLp).mono fun x hx ↦ by
        simpa [h1] using hx)
  have hEq : (∫ x : E2, (ContinuousLinearMap.lsmul ℂ ℂ)
      ((BesselPotentialSpace.ofLp 1 u.toLp).toLp x) (u.toLp x)).re =
      ∫ x : E2, ‖u.toLp x‖ ^ 2 := by
    simp only [BesselPotentialSpace.toLp_ofLp (s := 1) u.toLp, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    change Complex.reCLM (∫ x : E2, u.toLp x * u.toLp x) = _
    rw [← Complex.reCLM.integral_comp_comm hmul_int]
    refine integral_congr_ae (huLp_im.mono fun x hx ↦ ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, hx, mul_zero, sub_zero,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_zero]
  rw [hEq, ← BesselPotentialSpace.norm_toLp_eq u, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  change _ = Complex.reCLM (∫ x : E2, inner ℂ (u.toLp x) (u.toLp x))
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u.toLp u.toLp)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [← Complex.ofReal_pow]

/-- Multiplying the `H¹` argument by a smooth cutoff equal to `1` on a neighborhood of `K` leaves
the `H¹ × H⁻¹` pairing with `∂₀ p + ∂₁ q` unchanged when `p, q` vanish outside `K`. -/
private lemma besselPotentialPairing_smul_cutoff_eq {K : Set E2}
    {p q : Lp ℝ 2 (volume : Measure E2)} {u : H^{-1}(E2, ℂ)} {χfun : E2 → ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χfun) (hχ_cs : HasCompactSupport χfun)
    (hχ_one : K ⊆ interior (χfun ⁻¹' {1}))
    (hp_supp : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → p x = 0)
    (hq_supp : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → q x = 0)
    (hu : u.toDistr =
      ∂_{e0} ((Complex.ofRealCLM.compLp p : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) +
      ∂_{e1} ((Complex.ofRealCLM.compLp q : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)))
    (v : H^{1}(E2, ℂ)) :
    (ContinuousLinearMap.lsmul ℂ ℂ).besselPotentialPairing 1 2 2
      (BesselPotentialSpace.smulLeftCLM 1
        ((hχ_cs.toSchwartzMap hχ_smooth).postcompCLM Complex.ofRealCLM) v) u =
    (ContinuousLinearMap.lsmul ℂ ℂ).besselPotentialPairing 1 2 2 v u := by
  set χS : 𝓢(E2, ℂ) := (hχ_cs.toSchwartzMap hχ_smooth).postcompCLM Complex.ofRealCLM
  have hclm :
      (((ContinuousLinearMap.lsmul ℂ ℂ).besselPotentialPairing 1 2 2).flip u).comp
        (BesselPotentialSpace.smulLeftCLM 1 χS) =
      ((ContinuousLinearMap.lsmul ℂ ℂ).besselPotentialPairing 1 2 2).flip u := by
    refine BesselPotentialSpace.continuousLinearMap_ext (by norm_num) fun φ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    have hsmul_S : BesselPotentialSpace.smulLeftCLM 1 χS
        (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ) =
        SchwartzMap.toBesselPotentialSpaceCLM 1 2 (SchwartzMap.smulLeftCLM ℂ (χS : E2 → ℂ) φ) := by
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    rw [hsmul_S, besselPotentialPairing_one_toBesselPotentialSpaceCLM,
      besselPotentialPairing_one_toBesselPotentialSpaceCLM, hu, add_apply, add_apply,
      TemperedDistribution.lineDerivOp_apply_apply, TemperedDistribution.lineDerivOp_apply_apply,
      TemperedDistribution.lineDerivOp_apply_apply, TemperedDistribution.lineDerivOp_apply_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    have hderiv_eq : ∀ (dir x : E2), x ∈ K →
        (∂_{dir} (SchwartzMap.smulLeftCLM ℂ (χS : E2 → ℂ) φ)) x = (∂_{dir} φ) x := fun dir x hx ↦ by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hev : (fun y : E2 ↦ (SchwartzMap.smulLeftCLM ℂ (χS : E2 → ℂ) φ) y) =ᶠ[𝓝 x]
          (fun y : E2 ↦ φ y) := by
        filter_upwards [mem_interior_iff_mem_nhds.mp (hχ_one hx)] with y hy
        have h1 : χfun y = 1 := hy
        rw [SchwartzMap.smulLeftCLM_apply_apply χS.hasTemperateGrowth]
        simp [χS, hχ_cs.toSchwartzMap_toFun, h1]
      rw [hev.fderiv_eq]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp p, hp_supp] with x hpx hsupp
      by_cases hx : x ∈ K <;> simp [hpx, hderiv_eq e0 x, hx, hsupp]
    · refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp q, hq_supp] with x hqx hsupp
      by_cases hx : x ∈ K <;> simp [hqx, hderiv_eq e1 x, hx, hsupp]
  exact congrArg (fun L : H^{1}(E2, ℂ) →L[ℂ] ℂ ↦ L v) hclm

/-- Comparing the `H¹` distance between a test function and a `W^{1,2}` element against the
`W^{1,2}` value and gradient differences. -/
private lemma norm_sq_testFunction_sub_le_of_w12 {wχ2 : W1p (volume : Measure E2) ⊤ 2}
    {v : H^{1}(E2, ℂ)}
    (hv_distr2 : v.toDistr =
      ((Complex.ofRealCLM.compLp (w1pValueLp wχ2) : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)))
    (φ : 𝓓((⊤ : Opens E2), ℝ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2
        ((φ.hasCompactSupport.toSchwartzMap φ.contDiff).postcompCLM Complex.ofRealCLM) - v‖ ^ 2 ≤
      ‖W1p.value (W1p.ofTestFunctionₗ (volume : Measure E2) ⊤ 2 φ) - W1p.value wχ2‖ ^ 2 +
      2 * ‖W1p.gradient (W1p.ofTestFunctionₗ (volume : Measure E2) ⊤ 2 φ) -
        W1p.gradient wχ2‖ ^ 2 := by
  set φw2 : W1p (volume : Measure E2) ⊤ 2 := W1p.ofTestFunctionₗ (volume : Measure E2) ⊤ 2 φ
  set ΦS : 𝓢(E2, ℂ) := (φ.hasCompactSupport.toSchwartzMap φ.contDiff).postcompCLM Complex.ofRealCLM
  set udiff : H^{1}(E2, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM 1 2 ΦS - v
  set dVal : Lp ℝ 2 (volume : Measure E2) := w1pValueLp φw2 - w1pValueLp wχ2
  have hdGrad_sub : (W1p.gradient φw2 - W1p.gradient wχ2 : Lp E2 2 _) =ᵐ[volume]
      (W1p.gradient φw2 : E2 → E2) - W1p.gradient wχ2 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_sub (W1p.gradient φw2) (W1p.gradient wχ2)
  have hdGrad_mem : MemLp ((W1p.gradient φw2 : E2 → E2) - (W1p.gradient wχ2 : E2 → E2)) 2
      (volume : Measure E2) :=
    (show MemLp (W1p.gradient φw2 - W1p.gradient wχ2 : Lp E2 2 _) 2 (volume : Measure E2) by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.memLp (W1p.gradient φw2 - W1p.gradient wχ2)).ae_eq hdGrad_sub
  set dGrad : Lp E2 2 (volume : Measure E2) := hdGrad_mem.toLp _
  have hd_distr : udiff.toDistr =
      ((Complex.ofRealCLM.compLp dVal : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) := by
    have hcomp_sub : Complex.ofRealCLM.compLp (w1pValueLp φw2 - w1pValueLp wχ2) =
        Complex.ofRealCLM.compLp (w1pValueLp φw2) - Complex.ofRealCLM.compLp (w1pValueLp wχ2) := by
      refine Lp.ext ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (w1pValueLp φw2 - w1pValueLp wχ2),
        Lp.coeFn_sub (w1pValueLp φw2) (w1pValueLp wχ2),
        Lp.coeFn_sub (Complex.ofRealCLM.compLp (w1pValueLp φw2))
          (Complex.ofRealCLM.compLp (w1pValueLp wχ2)),
        Complex.ofRealCLM.coeFn_compLp (w1pValueLp φw2),
        Complex.ofRealCLM.coeFn_compLp (w1pValueLp wχ2)] with x h1 h2 h3 h4 h5
      rw [h1, h2, h3, Pi.sub_apply, Pi.sub_apply, h4, h5, map_sub]
    dsimp only [udiff, dVal]
    rw [BesselPotentialSpace.toDistr_sub, SchwartzMap.toDistr_toBesselPotentialSpaceCLM, hv_distr2,
      hcomp_sub]
    conv_rhs =>
      rw [← Lp.toTemperedDistributionCLM_apply, map_sub, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply]
    congr 1; ext ψ; rw [Lp.toTemperedDistribution_apply]
    change ∫ x : E2, ψ x • ΦS x = _
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (w1pValueLp φw2), w1pValueLp_ae φw2,
      W1p.value_ofTestFunctionₗ_top_ae (p := 2) φ] with x h1 h2 h3
    rw [h1, h2, h3]; simp [ΦS, φ.hasCompactSupport.toSchwartzMap_toFun]
  have hd_weak : ∀ dir : E2, ∂_{dir} udiff.toDistr =
      ((Complex.ofRealCLM.compLp ((innerSL ℝ dir).compLp dGrad) :
        Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) := fun dir ↦ by
    rw [hd_distr, ← hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq]
    refine ((((W1p.hasWeakFDerivOn φw2).sub
      (W1p.hasWeakFDerivOn wχ2)).hasWeakLineDerivOn dir).congr_ae ?_).congr_ae_deriv ?_
    · have h : (W1p.value φw2 : E2 → ℝ) - W1p.value wχ2 =ᵐ[volume] dVal := by
        filter_upwards [Lp.coeFn_sub (w1pValueLp φw2) (w1pValueLp wχ2), w1pValueLp_ae φw2,
          w1pValueLp_ae wχ2] with x hx h2 h3
        change (W1p.value φw2 : E2 → ℝ) x - W1p.value wχ2 x = (w1pValueLp φw2 - w1pValueLp wχ2) x
        rw [hx, Pi.sub_apply, h2, h3]
      simpa only [Opens.coe_top, Measure.restrict_univ] using h
    · have h : (fun x : E2 ↦ (((fun x ↦ innerSL ℝ (W1p.gradient φw2 x)) -
          fun x ↦ innerSL ℝ (W1p.gradient wχ2 x)) x) dir) =ᵐ[volume]
          ((innerSL ℝ dir).compLp dGrad : E2 → ℝ) := by
        filter_upwards [(innerSL ℝ dir).coeFn_compLp dGrad, hdGrad_mem.coeFn_toLp] with x h1 h2
        rw [h1]; dsimp only [dGrad]; rw [h2]
        simp [inner_sub_right, real_inner_comm]
      simpa only [Opens.coe_top, Measure.restrict_univ] using h
  have hsq := norm_sq_besselPotentialSpace_one_le hd_distr (hd_weak e0) (hd_weak e1)
  have hdVal_sub : (W1p.value φw2 - W1p.value wχ2 : Lp ℝ 2 _) =ᵐ[volume]
      (W1p.value φw2 : E2 → ℝ) - W1p.value wχ2 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_sub (W1p.value φw2) (W1p.value wχ2)
  have hdVal_norm : ‖dVal‖ = ‖W1p.value φw2 - W1p.value wχ2‖ := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    conv_rhs => arg 3; rw [Opens.coe_top, Measure.restrict_univ]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (w1pValueLp φw2) (w1pValueLp wχ2), w1pValueLp_ae φw2,
      w1pValueLp_ae wχ2, hdVal_sub] with x h1 h2 h3 h4
    change (w1pValueLp φw2 - w1pValueLp wχ2) x = (W1p.value φw2 - W1p.value wχ2) x
    rw [h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]
  have hdGrad_norm : ‖dGrad‖ = ‖W1p.gradient φw2 - W1p.gradient wχ2‖ := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    conv_rhs => arg 3; rw [Opens.coe_top, Measure.restrict_univ]
    rw [eLpNorm_congr_ae hdGrad_mem.coeFn_toLp]
    exact eLpNorm_congr_ae hdGrad_sub.symm
  have hng : ∀ dir : E2, ‖dir‖ = 1 →
      ‖Complex.ofRealCLM.compLp ((innerSL ℝ dir).compLp dGrad)‖ ≤ ‖dGrad‖ := fun dir hdir ↦
    (norm_ofRealCLM_compLp_le _).trans <| by
      simpa [innerSL_apply_norm, hdir] using (innerSL ℝ dir).norm_compLp_le dGrad
  have hnv : ‖Complex.ofRealCLM.compLp dVal‖ ≤ ‖dVal‖ := norm_ofRealCLM_compLp_le dVal
  have h0 := hng e0 (by simp [e0])
  have h1 := hng e1 (by simp [e1])
  calc ‖udiff‖ ^ 2 ≤ ‖dVal‖ ^ 2 + ‖dGrad‖ ^ 2 + ‖dGrad‖ ^ 2 := hsq.trans (by gcongr)
    _ = ‖dVal‖ ^ 2 + 2 * ‖dGrad‖ ^ 2 := by ring
    _ = _ := by rw [hdVal_norm, hdGrad_norm]

/-- Compactly supported `W^{1,4}(ℝ²)` functions can be approximated simultaneously in `W^{1,4}`
(hence uniformly via Morrey) and in `H¹(ℝ², ℂ)` by real test functions `Φ n : 𝓓(⊤, ℝ)`. -/
private lemma exists_testFunction_approx_w14_H1 {K_χ : Set E2} (hK_χ : IsCompact K_χ)
    {wχ : W1p (volume : Measure E2) ⊤ (p4 : ℝ≥0∞)} {v : H^{1}(E2, ℂ)}
    (hw_val : ∀ᵐ x ∂(volume : Measure E2), x ∉ K_χ → W1p.value wχ x = 0)
    (hw_grad : ∀ᵐ x ∂(volume : Measure E2), x ∉ K_χ → W1p.gradient wχ x = 0)
    (hv : v.toDistr =
      ((Complex.ofRealCLM.compLp (w1pValueLp wχ) :
        Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ))) :
    ∃ Φ : ℕ → 𝓓((⊤ : Opens E2), ℝ),
      Tendsto (fun n ↦ W1p.ofTestFunctionₗ (volume : Measure E2) ⊤ (p4 : ℝ≥0∞) (Φ n))
        atTop (𝓝 wχ) ∧
      Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM 1 2
        (((Φ n).hasCompactSupport.toSchwartzMap (Φ n).contDiff).postcompCLM Complex.ofRealCLM))
        atTop (𝓝 v) := by
  have hw_m4 : MemLp (W1p.value wχ) (p4 : ℝ≥0∞) (volume : Measure E2) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value wχ)
  have hg_m4 : MemLp (W1p.gradient wχ) (p4 : ℝ≥0∞) (volume : Measure E2) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient wχ)
  have hw2_top :
      MemLp (W1p.value wχ) 2 ((volume : Measure E2).restrict ((⊤ : Opens E2) : Set E2)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      memLp_two_of_memLp_four_of_ae_zero_outside hK_χ hw_m4 hw_val
  have hg2_top :
      MemLp (W1p.gradient wχ) 2 ((volume : Measure E2).restrict ((⊤ : Opens E2) : Set E2)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      memLp_two_of_memLp_four_of_ae_zero_outside hK_χ hg_m4 hw_grad
  set wχ2 : W1p (volume : Measure E2) ⊤ 2 := W1p.mk (hw2_top.toLp _) (hg2_top.toLp _)
    (((W1p.hasWeakFDerivOn wχ).congr_ae hw2_top.coeFn_toLp.symm).congr_ae_deriv
      (hg2_top.coeFn_toLp.symm.mono fun x hx ↦ congrArg (innerSL ℝ) hx))
  let bump : ℕ → ContDiffBump (0 : E2) := fun n ↦
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩
  have hbump : Tendsto (fun n ↦ (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hjet_supp : ∀ᵐ x ∂((volume : Measure E2).restrict ((⊤ : Opens E2) : Set E2)),
      x ∉ K_χ → (wχ : Sobolev1JetLp (volume : Measure E2) ⊤ (p4 : ℝ≥0∞)) x = 0 := by
    have hv' : ∀ᵐ x ∂(volume : Measure E2),
        W1p.value wχ x =
          WithLp.fst ((wχ : Sobolev1JetLp (volume : Measure E2) ⊤ (p4 : ℝ≥0∞)) x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using W1p.value_apply_ae wχ
    have hg' : ∀ᵐ x ∂(volume : Measure E2),
        W1p.gradient wχ x =
          WithLp.snd ((wχ : Sobolev1JetLp (volume : Measure E2) ⊤ (p4 : ℝ≥0∞)) x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using W1p.gradient_apply_ae wχ
    have hvol : ∀ᵐ x ∂(volume : Measure E2),
        x ∉ K_χ → (wχ : Sobolev1JetLp (volume : Measure E2) ⊤ (p4 : ℝ≥0∞)) x = 0 := by
      filter_upwards [hv', hg', hw_val, hw_grad] with x hv'' hg'' hvs hgs hnot
      exact (WithLp.ext_iff 2).2
        (Prod.ext (hv''.symm.trans (hvs hnot)) (hg''.symm.trans (hgs hnot)))
    simpa only [Opens.coe_top, Measure.restrict_univ] using hvol
  choose Φ hΦ using fun n ↦
    W1p.normedBumpL_mem_range_of_ae_eq_zero ENNReal.coe_ne_top (bump n) hK_χ hjet_supp
  refine ⟨Φ, by simpa only [hΦ] using W1p.tendsto_normedBumpL ENNReal.coe_ne_top hbump wχ, ?_⟩
  have hΦ2_eq : ∀ n, W1p.ofTestFunctionₗ (volume : Measure E2) ⊤ 2 (Φ n) =
      W1p.normedBumpL (by norm_num) (bump n) wχ2 := fun n ↦ by
    apply W1p.ext_value; apply Lp.ext
    rw [W1p.value_ofTestFunctionₗ, W1p.value_normedBumpL,
      show W1p.value wχ2 = hw2_top.toLp _ from W1p.value_mk _ _ _]
    have h4eq := congrArg W1p.value (hΦ n)
    rw [W1p.value_ofTestFunctionₗ, W1p.value_normedBumpL] at h4eq
    have hc4 := normedBumpLp_ae_eq_convolution (ENNReal.coe_ne_top : (p4 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
      (bump n) (Lp.memLp (W1p.value wχ))
    rw [Lp.toLp_coeFn, ← h4eq] at hc4
    have hc2 := normedBumpLp_ae_eq_convolution (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
      (bump n) hw2_top
    filter_upwards [testFunctionLp_apply_ae 2 (Φ n), testFunctionLp_apply_ae (p4 : ℝ≥0∞) (Φ n),
      hc4, hc2] with x h2 h4 h4c h2c
    rw [h2, ← h4, h4c, h2c]
  have hΦ2 : Tendsto (fun n ↦ W1p.ofTestFunctionₗ (volume : Measure E2) ⊤ 2 (Φ n))
      atTop (𝓝 wχ2) := by
    simpa only [hΦ2_eq] using W1p.tendsto_normedBumpL (by norm_num) hbump wχ2
  have hv_distr2 : v.toDistr =
      ((Complex.ofRealCLM.compLp (w1pValueLp wχ2) : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) := by
    rw [hv]; ext ψ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    have ht2 : (W1p.value wχ2 : E2 → ℝ) =ᵐ[volume] W1p.value wχ := by
      rw [show W1p.value wχ2 = hw2_top.toLp _ from W1p.value_mk _ _ _]
      simpa only [Opens.coe_top, Measure.restrict_univ] using hw2_top.coeFn_toLp
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (w1pValueLp wχ),
      Complex.ofRealCLM.coeFn_compLp (w1pValueLp wχ2), w1pValueLp_ae wχ, w1pValueLp_ae wχ2, ht2]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
  rw [Metric.tendsto_nhds]; intro ε hε
  have hval_lim : Tendsto (fun n ↦ ‖W1p.value (W1p.ofTestFunctionₗ (volume : Measure E2) ⊤ 2
      (Φ n)) - W1p.value wχ2‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, dist_eq_norm, W1p.valueL_apply] using
      tendsto_iff_dist_tendsto_zero.mp
        (((W1p.valueL (mu := volume) (Omega := ⊤) (p := 2)).continuous.tendsto wχ2).comp hΦ2)
  have hgrad_lim : Tendsto (fun n ↦ ‖W1p.gradient (W1p.ofTestFunctionₗ (volume : Measure E2) ⊤ 2
      (Φ n)) - W1p.gradient wχ2‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, dist_eq_norm, W1p.gradientL_apply] using
      tendsto_iff_dist_tendsto_zero.mp
        (((W1p.gradientL (mu := volume) (Omega := ⊤) (p := 2)).continuous.tendsto wχ2).comp hΦ2)
  have hsum_lim : Tendsto (fun n ↦
      ‖W1p.value (W1p.ofTestFunctionₗ (volume : Measure E2) ⊤ 2 (Φ n)) - W1p.value wχ2‖ ^ 2 +
      2 * ‖W1p.gradient (W1p.ofTestFunctionₗ (volume : Measure E2) ⊤ 2 (Φ n)) -
        W1p.gradient wχ2‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hval_lim.pow 2).add ((hgrad_lim.pow 2).const_mul 2)
  filter_upwards [hsum_lim.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
  rw [dist_eq_norm]
  have hsq := (norm_sq_testFunction_sub_le_of_w12 hv_distr2 (Φ n)).trans_lt hn
  nlinarith [norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM 1 2
    (((Φ n).hasCompactSupport.toSchwartzMap (Φ n).contDiff).postcompCLM Complex.ofRealCLM) - v)]

/-- Evaluating `|(∂₀ p + ∂₁ q)(φ)|` on a real test function `φ : 𝓓(⊤, ℝ)`. -/
private lemma abs_re_div_testFunction {p q : Lp ℝ 2 (volume : Measure E2)} {u : H^{-1}(E2, ℂ)}
    (hu : u.toDistr =
      ∂_{e0} ((Complex.ofRealCLM.compLp p : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) +
      ∂_{e1} ((Complex.ofRealCLM.compLp q : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)))
    (φ : 𝓓((⊤ : Opens E2), ℝ)) :
    |(u.toDistr ((φ.hasCompactSupport.toSchwartzMap φ.contDiff).postcompCLM
        Complex.ofRealCLM)).re| =
      |∫ x : E2, (p x * fderiv ℝ (φ : E2 → ℝ) x e0 + q x * fderiv ℝ (φ : E2 → ℝ) x e1)| := by
  set φS : 𝓢(E2, ℂ) := (φ.hasCompactSupport.toSchwartzMap φ.contDiff).postcompCLM Complex.ofRealCLM
  have hd_re : ∀ (dir x : E2), (∂_{dir} φS) x = ((fderiv ℝ (φ : E2 → ℝ) x dir : ℝ) : ℂ) := by
    intro dir x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hfn : (φS : E2 → ℂ) = Complex.ofRealCLM ∘ (φ : E2 → ℝ) := by
      ext y; simp [φS, φ.hasCompactSupport.toSchwartzMap_toFun]
    rw [hfn, fderiv_comp x Complex.ofRealCLM.differentiableAt
      (φ.contDiff.differentiable (by simp) x)]; simp
  rw [hu, add_apply, TemperedDistribution.lineDerivOp_apply_apply,
    TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  have hi0 := integrable_schwartz_smul_lp (-∂_{e0} φS) (Complex.ofRealCLM.compLp p)
  have hi1 := integrable_schwartz_smul_lp (-∂_{e1} φS) (Complex.ofRealCLM.compLp q)
  have hsum : Integrable (fun x : E2 ↦
      (-∂_{e0} φS) x • (Complex.ofRealCLM.compLp p : Lp ℂ 2 volume) x +
      (-∂_{e1} φS) x • (Complex.ofRealCLM.compLp q : Lp ℂ 2 volume) x) volume := hi0.add hi1
  rw [← integral_add hi0 hi1]
  change |Complex.reCLM _| = _
  rw [← Complex.reCLM.integral_comp_comm hsum]
  have hcongr : ∫ x : E2, Complex.reCLM
      ((-∂_{e0} φS) x • (Complex.ofRealCLM.compLp p : Lp ℂ 2 volume) x +
       (-∂_{e1} φS) x • (Complex.ofRealCLM.compLp q : Lp ℂ 2 volume) x) =
      -(∫ x : E2, (p x * fderiv ℝ (φ : E2 → ℝ) x e0 + q x * fderiv ℝ (φ : E2 → ℝ) x e1)) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp p, Complex.ofRealCLM.coeFn_compLp q]
      with x hp hq
    simp only [neg_apply, hd_re, hp, hq, Complex.ofRealCLM_apply, smul_eq_mul, neg_mul,
      Complex.reCLM_apply, Complex.add_re, Complex.neg_re, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  rw [hcongr, abs_neg]

/-- Key 2D Murat estimate: `‖∂₀ p + ∂₁ q‖_{H⁻¹}² ≤ C * B` whenever `|w| ≤ B` on `K`. -/
private lemma norm_div_besselNegOne_sq_le {K : Set E2} (hK : IsCompact K)
    {p q : Lp ℝ 2 (volume : Measure E2)} {u : H^{-1}(E2, ℂ)}
    {w : W1p (volume : Measure E2) ⊤ (p4 : ℝ≥0∞)}
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hp_supp : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → p x = 0)
    (hq_supp : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → q x = 0)
    (hu : u.toDistr =
      ∂_{e0} ((Complex.ofRealCLM.compLp p : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) +
      ∂_{e1} ((Complex.ofRealCLM.compLp q : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)))
    (hw : ((Complex.ofRealCLM.compLp (w1pValueLp w) :
        Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ)) =
      besselPotential E2 ℂ (-2) u.toDistr)
    (hord0 : ∀ (B' : ℝ) (Φ : 𝓓((⊤ : Opens E2), ℝ)), 0 ≤ B' → (∀ x ∈ K, |Φ x| ≤ B') →
      |∫ x : E2, (p x * fderiv ℝ (Φ : E2 → ℝ) x e0 + q x * fderiv ℝ (Φ : E2 → ℝ) x e1)| ≤ C * B')
    (h4 : (Module.finrank ℝ E2 : ℝ≥0) < p4)
    (hwB : ∀ x ∈ K, |W1p.morreyEmbedding h4 w x| ≤ B) :
    ‖u‖ ^ 2 ≤ C * B := by
  set w_H : H^{1}(E2, ℂ) := BesselPotentialSpace.ofLp 1 u.toLp
  have hu_real : IsRealDistr u.toDistr := by
    rw [hu]
    exact isRealDistr_add (isRealDistr_lineDerivOp e0 (isRealDistr_ofRealLp p))
      (isRealDistr_lineDerivOp e1 (isRealDistr_ofRealLp q))
  have hpair_sq := besselPotentialPairing_self_re_eq_norm_sq hu_real
  obtain ⟨χfun, Mχ, hχ_smooth, -, hχ_one, hχ_cs, -, -, hχ_bdd, hχ_grad_bdd⟩ :=
    hK.exists_contDiff_cutoff_with_bounds isOpen_univ (subset_univ K)
  set χS : 𝓢(E2, ℂ) := (hχ_cs.toSchwartzMap hχ_smooth).postcompCLM Complex.ofRealCLM
  have hpair_smul := besselPotentialPairing_smul_cutoff_eq hχ_smooth hχ_cs hχ_one
    hp_supp hq_supp hu w_H
  have hMχ' : 0 ≤ max Mχ 1 := le_trans zero_le_one (le_max_right _ _)
  have hχ_bdd' : ∀ x ∈ (⊤ : Opens E2), |χfun x| ≤ max Mχ 1 := fun x _ ↦
    (hχ_bdd x).trans (le_max_left _ _)
  have hχ_grad' : ∀ x ∈ (⊤ : Opens E2), ‖gradient χfun x‖ ≤ max Mχ 1 := fun x _ ↦
    (hχ_grad_bdd x).trans (le_max_left _ _)
  set wχ : W1p (volume : Measure E2) ⊤ (p4 : ℝ≥0∞) :=
    W1p.contDiffSMul χfun hχ_smooth hMχ' hχ_bdd' hχ_grad' w
  have hv_ae : ∀ᵐ x ∂(volume : Measure E2), W1p.value wχ x = χfun x • W1p.value w x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      W1p.value_contDiffSMul_ae hχ_smooth hMχ' hχ_bdd' hχ_grad' w
  have hg_ae : ∀ᵐ x ∂(volume : Measure E2),
      W1p.gradient wχ x = χfun x • W1p.gradient w x + W1p.value w x • gradient χfun x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      W1p.gradient_contDiffSMul_ae hχ_smooth hMχ' hχ_bdd' hχ_grad' w
  have hwχ_val_supp : ∀ᵐ x ∂(volume : Measure E2), x ∉ tsupport χfun → W1p.value wχ x = 0 :=
    hv_ae.mono fun x hx hnot ↦ by rw [hx, image_eq_zero_of_notMem_tsupport hnot, zero_smul]
  have hwχ_grad_supp : ∀ᵐ x ∂(volume : Measure E2), x ∉ tsupport χfun → W1p.gradient wχ x = 0 :=
    hg_ae.mono fun x hx hnot ↦ by
      have hg0 : gradient χfun x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).gradient_eq.trans (by simp [Pi.zero_def])
      rw [hx, image_eq_zero_of_notMem_tsupport hnot, hg0, zero_smul, smul_zero, add_zero]
  have hχwH_distr : (BesselPotentialSpace.smulLeftCLM 1 χS w_H).toDistr =
      ((Complex.ofRealCLM.compLp (w1pValueLp wχ) :
        Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ)) := by
    have hwH_distr : w_H.toDistr =
        ((Complex.ofRealCLM.compLp (w1pValueLp w) :
          Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ)) := by
      rw [hw, ← BesselPotentialSpace.besselPotential_neg_toLp_eq (f := u),
        BesselPotentialSpace.toDistr_ofLp, besselPotential_besselPotential_apply,
        show (-(-1 : ℝ) + (-2 : ℝ)) = -1 by norm_num]
    rw [BesselPotentialSpace.toDistr_smulLeftCLM, hwH_distr]; ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (w1pValueLp w),
      Complex.ofRealCLM.coeFn_compLp (w1pValueLp wχ), w1pValueLp_ae w, w1pValueLp_ae wχ, hv_ae]
      with x hw1 hw2 h3 h4 hveq
    rw [SchwartzMap.smulLeftCLM_apply_apply χS.hasTemperateGrowth]
    simp only [hw1, hw2, h3, h4, hveq, χS, SchwartzMap.postcompCLM_apply, hχ_cs.toSchwartzMap_toFun,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]; ring
  obtain ⟨Φ, hΦ_w14, hΦ_H1⟩ :=
    exists_testFunction_approx_w14_H1 hχ_cs.isCompact hwχ_val_supp hwχ_grad_supp hχwH_distr
  let ΦS : ℕ → 𝓢(E2, ℂ) := fun n ↦
    ((Φ n).hasCompactSupport.toSchwartzMap (Φ n).contDiff).postcompCLM Complex.ofRealCLM
  have hΦ_unif : Tendsto (fun n ↦ ‖W1p.morreyEmbedding h4 (W1p.ofTestFunctionₗ volume ⊤ (p4 : ℝ≥0∞)
      (Φ n)) - W1p.morreyEmbedding h4 wχ‖) atTop (𝓝 0) := by
    have h := tendsto_iff_dist_tendsto_zero.mp
      (((W1p.morreyEmbedding (mu := volume) h4).continuous.tendsto wχ).comp hΦ_w14)
    simpa only [Function.comp_def, dist_eq_norm] using h
  have hmorrey_Φ : ∀ n x,
      W1p.morreyEmbedding h4 (W1p.ofTestFunctionₗ volume ⊤ (p4 : ℝ≥0∞) (Φ n)) x = Φ n x :=
    fun n x ↦ congrFun (Measure.eq_of_ae_eq
      ((W1p.value_ae_eq_morreyEmbedding h4 _).symm.trans (W1p.value_ofTestFunctionₗ_top_ae (Φ n)))
      (W1p.morreyEmbedding h4 _).continuous (Φ n).continuous) x
  have hmorrey_wχ : ∀ x ∈ K, W1p.morreyEmbedding h4 wχ x = W1p.morreyEmbedding h4 w x := by
    have hae : (fun y ↦ W1p.morreyEmbedding h4 wχ y) =ᵐ[volume]
        (fun y ↦ χfun y * W1p.morreyEmbedding h4 w y) := by
      filter_upwards [W1p.value_ae_eq_morreyEmbedding h4 wχ, hv_ae,
        W1p.value_ae_eq_morreyEmbedding h4 w] with y h1 h2 h3
      rw [← h1, h2, smul_eq_mul, h3]
    have heq := Measure.eq_of_ae_eq hae (W1p.morreyEmbedding h4 wχ).continuous
      (hχ_smooth.continuous.mul (W1p.morreyEmbedding h4 w).continuous)
    intro x hx
    have hχx : χfun x = 1 := interior_subset (hχ_one hx)
    simpa [hχx] using congrFun heq x
  have hpair_lim : Tendsto (fun n ↦ (u.toDistr (ΦS n)).re) atTop (𝓝 (‖u‖ ^ 2)) := by
    have h1 := ((((ContinuousLinearMap.lsmul ℂ ℂ).besselPotentialPairing 1 2 2).flip
      u).continuous.tendsto (BesselPotentialSpace.smulLeftCLM 1 χS w_H)).comp hΦ_H1
    have h2 := (Complex.reCLM.continuous.tendsto _).comp h1
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply, Complex.reCLM_apply,
      besselPotentialPairing_one_toBesselPotentialSpaceCLM, hpair_smul, hpair_sq, ΦS, χS, w_H]
      using h2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith only [hC])
  have hbound_ev : ∀ᶠ n in atTop, (u.toDistr (ΦS n)).re ≤ C * (B + ε / (C + 1)) := by
    filter_upwards [hΦ_unif.eventually (gt_mem_nhds hδ)] with n hn
    have hΦ_bdd : ∀ x ∈ K, |Φ n x| ≤ B + ε / (C + 1) := fun x hx ↦ by
      have hdiff : |Φ n x - W1p.morreyEmbedding h4 w x| ≤
          ‖W1p.morreyEmbedding h4 (W1p.ofTestFunctionₗ volume ⊤ (p4 : ℝ≥0∞) (Φ n)) -
            W1p.morreyEmbedding h4 wχ‖ := by
        rw [← hmorrey_Φ n x, ← hmorrey_wχ x hx]
        change |(W1p.morreyEmbedding h4 (W1p.ofTestFunctionₗ volume ⊤ (p4 : ℝ≥0∞) (Φ n)) -
          W1p.morreyEmbedding h4 wχ) x| ≤ _
        simpa only [Real.norm_eq_abs] using HolderSpace.norm_apply_le
          (W1p.morreyEmbedding h4 (W1p.ofTestFunctionₗ volume ⊤ (p4 : ℝ≥0∞) (Φ n)) -
            W1p.morreyEmbedding h4 wχ) x
      calc |Φ n x| ≤ |Φ n x - W1p.morreyEmbedding h4 w x| + |W1p.morreyEmbedding h4 w x| := by
            simpa using abs_add_le (Φ n x - W1p.morreyEmbedding h4 w x) (W1p.morreyEmbedding h4 w x)
        _ ≤ ε / (C + 1) + B := add_le_add (hdiff.trans hn.le) (hwB x hx)
        _ = B + ε / (C + 1) := add_comm _ _
    exact (le_abs_self _).trans <| by
      rw [abs_re_div_testFunction hu (Φ n)]
      exact hord0 (B + ε / (C + 1)) (Φ n) (by linarith only [hB, hδ]) hΦ_bdd
  have hle := le_of_tendsto hpair_lim hbound_ev
  have hC_frac : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith only [hC])]; nlinarith only [hC, hε]
  calc ‖u‖ ^ 2 ≤ C * (B + ε / (C + 1)) := hle
    _ = C * B + C * (ε / (C + 1)) := by ring
    _ ≤ C * B + ε := by gcongr

/-! ### Two-Dimensional Murat Compactness -/

/-- If a continuous function on an open ball integrates to zero against every test function
supported in that ball, then it vanishes identically on the ball. -/
private lemma eq_zero_on_ball_of_integral_test_eq_zero {R : ℝ} {g : E2 → ℝ}
    (hg : ContinuousOn g (ball 0 R))
    (hint : ∀ φ : 𝓓((⟨ball (0 : E2) R, isOpen_ball⟩ : Opens E2), ℝ),
      ∫ x in ball (0 : E2) R, φ x * g x = 0) :
    ∀ x ∈ ball (0 : E2) R, g x = 0 := by
  intro x hx; by_contra hne
  wlog hpos : 0 < g x generalizing g
  · refine this hg.neg (fun φ ↦ by simpa [mul_neg, integral_neg] using congrArg Neg.neg (hint φ))
      (neg_ne_zero.mpr hne) (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hne))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp <| Filter.Eventually.and
    (isOpen_ball.mem_nhds hx) ((hg.continuousAt (isOpen_ball.mem_nhds hx)).preimage_mem_nhds
      (Ioi_mem_nhds (half_lt_self hpos)))
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hb_supp : tsupport (b : E2 → ℝ) ⊆ ball (0 : E2) R := by
    rw [b.tsupport_eq]; intro y hy
    exact (hr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (half_lt_self hr_pos))).1
  let φ : 𝓓((⟨ball (0 : E2) R, isOpen_ball⟩ : Opens E2), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, hb_supp⟩
  have h0 := hint φ
  have hnonneg : ∀ y ∈ ball (0 : E2) R, 0 ≤ φ y * g y := fun y _ ↦ by
    by_cases hy : y ∈ closedBall x (r / 2)
    · have hgy : g x / 2 < g y :=
        (hr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (half_lt_self hr_pos))).2
      exact mul_nonneg (b.nonneg' y) (by linarith)
    · have hφ0 : φ y = 0 :=
        image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (b : E2 → ℝ) by rwa [b.tsupport_eq])
      simp [hφ0]
  have hint_ball : IntegrableOn (fun y ↦ φ y * g y) (ball (0 : E2) R) volume := by
    have hi : IntegrableOn (fun y ↦ φ y * g y) (closedBall x (r / 2)) volume :=
      (φ.continuous.continuousOn.mul (hg.mono (by rwa [← b.tsupport_eq]))).integrableOn_compact
        (isCompact_closedBall x (r / 2))
    refine ((integrable_indicator_iff
      isClosed_closedBall.measurableSet).mpr hi).integrableOn.congr_fun
      (fun y _ ↦ ?_) isOpen_ball.measurableSet
    by_cases hy : y ∈ closedBall x (r / 2)
    · simp [hy]
    · have hφ0 : φ y = 0 :=
        image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (b : E2 → ℝ) by rwa [b.tsupport_eq])
      simp [hy, hφ0]
  have hsub : ball x (r / 4) ⊆ ball (0 : E2) R :=
    ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (show r / 4 ≤ r / 2 by linarith)).trans
        (by rwa [← b.tsupport_eq]))
  have hge1 : ∫ y in ball x (r / 4), φ y * g y ≤ ∫ y in ball (0 : E2) R, φ y * g y :=
    setIntegral_mono_set hint_ball
      ((ae_restrict_mem isOpen_ball.measurableSet).mono hnonneg) hsub.eventuallySubset
  have hge2 : (g x / 2) * volume.real (ball x (r / 4)) ≤ ∫ y in ball x (r / 4), φ y * g y := by
    calc (g x / 2) * volume.real (ball x (r / 4))
        = ∫ _ in ball x (r / 4), (g x / 2) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in ball x (r / 4), φ y * g y := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
              (hint_ball.mono_set hsub) isOpen_ball.measurableSet fun y hy ↦ ?_
            have h1 : φ y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
            have hgy : g x / 2 < g y :=
              (hr (lt_of_lt_of_le (Metric.mem_ball.mp hy) (by linarith))).2
            rw [h1, one_mul]; exact hgy.le
  have hvol_pos : 0 < volume.real (ball x (r / 4)) :=
    ENNReal.toReal_pos (measure_ball_pos volume x (by positivity)).ne' measure_ball_lt_top.ne
  have hpos_int : 0 < (g x / 2) * volume.real (ball x (r / 4)) := by positivity
  linarith

/-- For `w r ∈ W^{1,4}` solving `w r = J⁻² (∂₀ δp r + ∂₁ δq r)` with `δp r, δq r ⇀* 0`,
`∫_{ball 0 R} ψ * w r → 0` for every test function `ψ ∈ 𝓓(ball 0 R, ℝ)`. -/
private lemma tendsto_integral_w14_besselNegTwo_div_zero {R : ℝ}
    {δp δq : ℕ → Lp ℝ 2 (volume : Measure E2)} {w : ℕ → W1p (volume : Measure E2) ⊤ (p4 : ℝ≥0∞)}
    (h4 : (Module.finrank ℝ E2 : ℝ≥0) < p4)
    (hw : ∀ r, ((Complex.ofRealCLM.compLp (w1pValueLp (w r)) :
        Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ)) =
      besselPotential E2 ℂ (-2)
        (∂_{e0} ((Complex.ofRealCLM.compLp (δp r) : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) +
         ∂_{e1} ((Complex.ofRealCLM.compLp (δq r) : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ))))
    (hδp_weak : ∀ h : E2 → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x : E2, δp r x * h x) atTop (𝓝 0))
    (hδq_weak : ∀ h : E2 → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x : E2, δq r x * h x) atTop (𝓝 0))
    (ψ : 𝓓((⟨ball (0 : E2) R, isOpen_ball⟩ : Opens E2), ℝ)) :
    Tendsto (fun r ↦ ∫ x in ball (0 : E2) R, ψ x * W1p.morreyEmbedding h4 (w r) x)
      atTop (𝓝 0) := by
  set ψS : 𝓢(E2, ℂ) := (ψ.hasCompactSupport.toSchwartzMap ψ.contDiff).postcompCLM Complex.ofRealCLM
  set ηS : 𝓢(E2, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : E2 ↦ (((1 + ‖ξ‖ ^ 2) ^ (-2 / 2 : ℝ) : ℝ) : ℂ)) ψS
  have hre_lp : ∀ (φ : 𝓢(E2, ℂ)) (f : Lp ℝ 2 (volume : Measure E2)),
      (∫ x : E2, φ x • (Complex.ofRealCLM.compLp f : Lp ℂ 2 volume) x).re =
        ∫ x : E2, f x * (φ x).re := fun φ f ↦ by
    change Complex.reCLM _ = _
    rw [← Complex.reCLM.integral_comp_comm (integrable_schwartz_smul_lp φ _)]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx; simp [hx, mul_comm]
  have heval : ∀ r, ∫ x in ball (0 : E2) R, ψ x * W1p.morreyEmbedding h4 (w r) x =
      (∫ x : E2, δp r x * ((-∂_{e0} ηS : 𝓢(E2, ℂ)) x).re) +
      (∫ x : E2, δq r x * ((-∂_{e1} ηS : 𝓢(E2, ℂ)) x).re) := fun r ↦ by
    have hball : ∫ x in ball (0 : E2) R, ψ x * W1p.morreyEmbedding h4 (w r) x =
        ∫ x : E2, ψ x * W1p.value (w r) x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : E2) R)
        (μ := (volume : Measure E2)) fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm)]]
      refine setIntegral_congr_ae isOpen_ball.measurableSet ?_
      filter_upwards [W1p.value_ae_eq_morreyEmbedding h4 (w r)] with x hx _; rw [hx]
    have hre_lhs : ∫ x : E2, ψ x * W1p.value (w r) x =
        (((Complex.ofRealCLM.compLp (w1pValueLp (w r)) :
            Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ)) ψS).re := by
      rw [Lp.toTemperedDistribution_apply]
      change _ = Complex.reCLM _
      rw [← Complex.reCLM.integral_comp_comm
        (integrable_schwartz_smul_lp ψS (Complex.ofRealCLM.compLp (w1pValueLp (w r))))]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (w1pValueLp (w r)), w1pValueLp_ae (w r)]
        with x hx h2
      rw [hx, h2]
      simp [ψS, ψ.hasCompactSupport.toSchwartzMap_toFun]
    rw [hball, hre_lhs, hw r, besselPotential,
      TemperedDistribution.fourierMultiplierCLM_apply_apply,
      SchwartzMap.fourier_smulLeftCLM_fourierInv_eq (by fun_prop)]
    have hη : SchwartzMap.fourierMultiplierCLM ℂ
        (fun x : E2 ↦ (((1 + ‖-x‖ ^ 2) ^ (-2 / 2 : ℝ) : ℝ) : ℂ)) ψS = ηS := by
      simp only [norm_neg, ηS]
    rw [hη, add_apply, TemperedDistribution.lineDerivOp_apply_apply,
      TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply, Complex.add_re, hre_lp, hre_lp]
  simp_rw [heval]
  have hi0 : Integrable (fun x : E2 ↦ ((-∂_{e0} ηS : 𝓢(E2, ℂ)) x).re) volume :=
    Complex.reCLM.integrable_comp (-∂_{e0} ηS).integrable
  have hi1 : Integrable (fun x : E2 ↦ ((-∂_{e1} ηS : 𝓢(E2, ℂ)) x).re) volume :=
    Complex.reCLM.integrable_comp (-∂_{e1} ηS).integrable
  simpa only [add_zero] using (hδp_weak _ hi0).add (hδq_weak _ hi1)

/-- Compactly supported uniformly bounded `L²` functions lie in `L⁴` with an explicit norm bound. -/
private lemma exists_lp4_of_bdd_supp {K : Set E2} (hK : IsCompact K) {M : ℝ} (hM : 0 ≤ M)
    (f : Lp ℝ 2 (volume : Measure E2)) (hfb : ∀ᵐ x ∂(volume : Measure E2), |f x| ≤ M)
    (hfs : ∀ᵐ x ∂(volume : Measure E2), x ∉ K → f x = 0) :
    ∃ g : Lp ℝ (p4 : ℝ≥0∞) (volume : Measure E2),
      g =ᵐ[volume] f ∧ ‖g‖ ≤ M * (volume K).toReal ^ (1 / 4 : ℝ) := by
  have : IsFiniteMeasure ((volume : Measure E2).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hfK : MemLp f (p4 : ℝ≥0∞) ((volume : Measure E2).restrict K) :=
    (memLp_top_of_bound (Lp.aestronglyMeasurable f).restrict M
      (ae_restrict_of_ae (hfb.mono fun x hx ↦ by rwa [Real.norm_eq_abs]))).mono_exponent le_top
  have hf4 : MemLp f (p4 : ℝ≥0∞) (volume : Measure E2) :=
    ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hfK).ae_eq <|
      hfs.mono fun x hx ↦ by by_cases hmem : x ∈ K <;> simp [hmem, hx]
  refine ⟨hf4.toLp f, hf4.coeFn_toLp, ?_⟩
  rw [Lp.norm_def, eLpNorm_congr_ae hf4.coeFn_toLp]
  have hle : eLpNorm f (p4 : ℝ≥0∞) (volume : Measure E2) ≤
      ENNReal.ofReal M * volume K ^ (1 / 4 : ℝ) := by
    have h1 : eLpNorm f (p4 : ℝ≥0∞) (volume : Measure E2) =
        eLpNorm f (p4 : ℝ≥0∞) ((volume : Measure E2).restrict K) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
      exact eLpNorm_congr_ae (hfs.mono fun x hx ↦ by by_cases hmem : x ∈ K <;> simp [hmem, hx])
    rw [h1, mul_comm]
    simpa [Measure.restrict_apply_univ, p4, ENNReal.toReal_ofNat] using
      eLpNorm_le_of_ae_bound (p := (p4 : ℝ≥0∞)) (μ := (volume : Measure E2).restrict K) (C := M)
        (Lp.aestronglyMeasurable f).restrict
        (ae_restrict_of_ae (hfb.mono fun x hx ↦ by rwa [Real.norm_eq_abs]))
  calc (eLpNorm f (p4 : ℝ≥0∞) (volume : Measure E2)).toReal
      ≤ (ENNReal.ofReal M * volume K ^ (1 / 4 : ℝ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne)) hle
    _ = M * (volume K).toReal ^ (1 / 4 : ℝ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ENNReal.toReal_rpow]

/-- Uniformly bounded sequences in `W^{1,4}(ℝ²)` restrict to precompact families in
`C(closedBall 0 R)` via Morrey's embedding and Arzelà–Ascoli. -/
private lemma isCompact_closure_range_morrey_restrict {R Cw : ℝ} (hCw : 0 ≤ Cw)
    (h4 : (Module.finrank ℝ E2 : ℝ≥0) < p4) {w : ℕ → W1p (volume : Measure E2) ⊤ (p4 : ℝ≥0∞)}
    (hw : ∀ r, ‖w r‖ ≤ Cw) :
    IsCompact (closure (range (fun r ↦
      (W1p.morreyEmbedding h4 (w r)).toBoundedContinuousFunction.compContinuous
        ⟨Subtype.val, continuous_subtype_val⟩ :
        ℕ → ((closedBall (0 : E2) R : Set E2) →ᵇ ℝ)))) := by
  have : CompactSpace (closedBall (0 : E2) R : Set E2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E2) R)
  set MH : ℝ := ‖W1p.morreyEmbedding (E := E2) (mu := volume) h4‖ * Cw
  have hMH_nn : 0 ≤ MH := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hCw
  have hmorrey : ∀ r, ‖W1p.morreyEmbedding h4 (w r)‖ ≤ MH := fun r ↦
    ((W1p.morreyEmbedding h4).le_opNorm (w r)).trans
      (mul_le_mul_of_nonneg_left (hw r) (ContinuousLinearMap.opNorm_nonneg _))
  refine BoundedContinuousFunction.arzela_ascoli (Icc (-MH) MH) isCompact_Icc _
    (fun f x ⟨r, hr⟩ ↦ ?_) ?_
  · rw [← hr]; refine abs_le.mp ?_
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      HolderSpace.toBoundedContinuousFunction_apply]
    exact (Real.norm_eq_abs _ ▸ HolderSpace.norm_apply_le _ x.1).trans (hmorrey r)
  · intro x; rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨(ε / (MH + 1)) ^ 2, by positivity, fun y hy ⟨_, ⟨r, rfl⟩⟩ ↦ ?_⟩
    have hα_val : ((1 - (Module.finrank ℝ E2 : ℝ≥0) / p4 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by
      norm_num [E2, p4]
    have hd := (HolderSpace.holderWith_nnnorm (W1p.morreyEmbedding h4 (w r))).dist_le y.1 x.1
    have hpow : (dist y x) ^ (1 / 2 : ℝ) < ε / (MH + 1) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt (dist y x) < Real.sqrt ((ε / (MH + 1)) ^ 2) :=
        Real.sqrt_lt_sqrt dist_nonneg hy
      rwa [Real.sqrt_sq (by positivity)] at hsq
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      HolderSpace.toBoundedContinuousFunction_apply]
    calc dist (W1p.morreyEmbedding h4 (w r) x.1) (W1p.morreyEmbedding h4 (w r) y.1)
        = dist (W1p.morreyEmbedding h4 (w r) y.1) (W1p.morreyEmbedding h4 (w r) x.1) :=
            dist_comm _ _
      _ ≤ ‖W1p.morreyEmbedding h4 (w r)‖ *
          (dist y x) ^ ((1 - (Module.finrank ℝ E2 : ℝ≥0) / p4 : ℝ≥0) : ℝ) := by
            simpa [Subtype.dist_eq] using hd
      _ = ‖W1p.morreyEmbedding h4 (w r)‖ * (dist y x) ^ (1 / 2 : ℝ) := by rw [hα_val]
      _ ≤ MH * (dist y x) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (hmorrey r) (by positivity)
      _ ≤ MH * (ε / (MH + 1)) := mul_le_mul_of_nonneg_left hpow.le hMH_nn
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

/-- Core zero-limit case of 2D Murat compactness. -/
private lemma tendsto_div_besselNegOne_zero_of_weak_zero {K : Set E2} (hK : IsCompact K)
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) {δp δq : ℕ → Lp ℝ 2 (volume : Measure E2)}
    (hδp_bdd : ∀ r, ∀ᵐ x ∂(volume : Measure E2), |δp r x| ≤ M)
    (hδq_bdd : ∀ r, ∀ᵐ x ∂(volume : Measure E2), |δq r x| ≤ M)
    (hδp_supp : ∀ r, ∀ᵐ x ∂(volume : Measure E2), x ∉ K → δp r x = 0)
    (hδq_supp : ∀ r, ∀ᵐ x ∂(volume : Measure E2), x ∉ K → δq r x = 0)
    (hδp_weak : ∀ h : E2 → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x, δp r x * h x) atTop (𝓝 0))
    (hδq_weak : ∀ h : E2 → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x, δq r x * h x) atTop (𝓝 0))
    (hord0 : ∀ (r : ℕ) (B : ℝ) (Φ : 𝓓((⊤ : Opens E2), ℝ)), 0 ≤ B → (∀ x ∈ K, |Φ x| ≤ B) →
      |∫ x, (δp r x * fderiv ℝ (Φ : E2 → ℝ) x e0 + δq r x * fderiv ℝ (Φ : E2 → ℝ) x e1)| ≤
        C * B) :
    Tendsto (fun r ↦
        besselMultiplier1 (Complex.ofRealCLM.compLp (δp r)) +
          besselMultiplier2 (Complex.ofRealCLM.compLp (δq r)))
      atTop (𝓝 0) := by
  let uLp : ℕ → Lp ℂ 2 (volume : Measure E2) := fun r ↦
    (2 * π * Complex.I) • (besselMultiplier1 (Complex.ofRealCLM.compLp (δp r)) +
      besselMultiplier2 (Complex.ofRealCLM.compLp (δq r)))
  let u : ℕ → H^{-1}(E2, ℂ) := fun r ↦ BesselPotentialSpace.ofLp (-1) (uLp r)
  have hu_distr : ∀ r, (u r).toDistr =
      ∂_{e0} ((Complex.ofRealCLM.compLp (δp r) : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) +
      ∂_{e1} ((Complex.ofRealCLM.compLp (δq r) : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) := by
    intro r
    rw [BesselPotentialSpace.toDistr_ofLp, show -(-1 : ℝ) = 1 by norm_num]
    have heq : ((uLp r : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) =
        besselPotential E2 ℂ (-1)
          (∂_{e0} ((Complex.ofRealCLM.compLp (δp r) : Lp ℂ 2 volume) : 𝓢'(E2, ℂ)) +
           ∂_{e1} ((Complex.ofRealCLM.compLp (δq r) : Lp ℂ 2 volume) : 𝓢'(E2, ℂ))) := by
      dsimp only [uLp]
      rw [← Lp.toTemperedDistributionCLM_apply, map_smul, map_add, smul_add,
        Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistributionCLM_apply, map_add,
        toTemperedDistribution_besselMultiplier1, toTemperedDistribution_besselMultiplier2]
    rw [heq, besselPotential_besselPotential_apply, neg_add_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply]
  choose δp4 hδp4_ae hδp4_norm using fun r ↦
    exists_lp4_of_bdd_supp hK hM (δp r) (hδp_bdd r) (hδp_supp r)
  choose δq4 hδq4_ae hδq4_norm using fun r ↦
    exists_lp4_of_bdd_supp hK hM (δq r) (hδq_bdd r) (hδq_supp r)
  obtain ⟨Cw, hCw, hw_ex⟩ := exists_w14_besselNegTwo_div
  choose w hw_norm hw_distr using fun r ↦ hw_ex (δp4 r) (δq4 r)
  have hw_distr' : ∀ r, ((Complex.ofRealCLM.compLp (w1pValueLp (w r)) :
      Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ)) =
      besselPotential E2 ℂ (-2) (u r).toDistr := by
    intro r; rw [hw_distr r, hu_distr r]
    have heq24 : ∀ (f2 : Lp ℝ 2 (volume : Measure E2))
        (f4 : Lp ℝ (p4 : ℝ≥0∞) (volume : Measure E2)), f4 =ᵐ[volume] f2 →
        ((Complex.ofRealCLM.compLp f4 : Lp ℂ (p4 : ℝ≥0∞) (volume : Measure E2)) : 𝓢'(E2, ℂ)) =
          ((Complex.ofRealCLM.compLp f2 : Lp ℂ 2 (volume : Measure E2)) : 𝓢'(E2, ℂ)) := by
      intro f2 f4 hae; ext φ
      rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp f4, Complex.ofRealCLM.coeFn_compLp f2, hae]
        with x h1 h2 h3; rw [h1, h2, h3]
    rw [heq24 (δp r) (δp4 r) (hδp4_ae r), heq24 (δq r) (δq4 r) (hδq4_ae r)]
  have h4 : (Module.finrank ℝ E2 : ℝ≥0) < p4 := by norm_num [E2, p4]
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball 0
  set R : ℝ := max R₀ 1
  have hKR : K ⊆ ball (0 : E2) R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  set Bset : Set E2 := closedBall (0 : E2) R
  let g : ℕ → (Bset →ᵇ ℝ) := fun r ↦
    (W1p.morreyEmbedding h4 (w r)).toBoundedContinuousFunction.compContinuous
      ⟨Subtype.val, continuous_subtype_val⟩
  have hg_compact : IsCompact (closure (range g)) :=
    isCompact_closure_range_morrey_restrict (Cw := Cw * (2 * (M * (volume K).toReal ^ (1 / 4 : ℝ))))
      (by positivity) h4 fun r ↦
        (hw_norm r).trans (mul_le_mul_of_nonneg_left (by linarith [hδp4_norm r, hδq4_norm r]) hCw)
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨g_lim, -, φ, hφ_mono, hφ_lim⟩ :=
      hg_compact.tendsto_subseq (fun k ↦ subset_closure (mem_range_self (ns k)))
    have hdist_lim : Tendsto (fun k ↦ ‖g (ns (φ k)) - g_lim‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hφ_lim
    let g_ext : E2 → ℝ := Function.extend (Subtype.val : Bset → E2) g_lim 0
    have hg_ext_eq : ∀ (x : E2) (hx : x ∈ Bset), g_ext x = g_lim ⟨x, hx⟩ := fun x hx ↦
      Subtype.val_injective.extend_apply g_lim 0 ⟨x, hx⟩
    have hg_cont : ContinuousOn g_ext (ball (0 : E2) R) :=
      (continuousOn_iff_continuous_domRestrict.mpr <| by
        convert g_lim.continuous using 1
        ext ⟨x, hx⟩; exact hg_ext_eq x hx).mono ball_subset_closedBall
    have hg_zero : ∀ x ∈ ball (0 : E2) R, g_ext x = 0 := by
      refine eq_zero_on_ball_of_integral_test_eq_zero hg_cont fun ψ ↦ ?_
      have h1 : Tendsto (fun k ↦ ∫ x in ball (0 : E2) R,
          ψ x * W1p.morreyEmbedding h4 (w (ns (φ k))) x) atTop (𝓝 0) :=
        (tendsto_integral_w14_besselNegTwo_div_zero h4 (fun r ↦ by rw [hw_distr' r, hu_distr r])
          hδp_weak hδq_weak ψ).comp (hns.comp hφ_mono.tendsto_atTop)
      have h2 : Tendsto (fun k ↦ ∫ x in ball (0 : E2) R,
          ψ x * W1p.morreyEmbedding h4 (w (ns (φ k))) x) atTop
          (𝓝 (∫ x in ball (0 : E2) R, ψ x * g_ext x)) := by
        have hψ_int : IntegrableOn (fun x : E2 ↦ |ψ x|) (ball (0 : E2) R) volume :=
          (ψ.continuous.abs.integrable_of_hasCompactSupport
            (ψ.hasCompactSupport.comp_left abs_zero)).integrableOn
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa using hdist_lim.const_mul (∫ x in ball (0 : E2) R, |ψ x|))
        have hi_k : IntegrableOn (fun x : E2 ↦ ψ x * W1p.morreyEmbedding h4 (w (ns (φ k))) x)
            (ball (0 : E2) R) volume :=
          ((ψ.continuous.mul
            (W1p.morreyEmbedding h4 (w (ns (φ k)))).continuous).integrable_of_hasCompactSupport
            ψ.hasCompactSupport.mul_right).integrableOn
        have hi_lim : IntegrableOn (fun x : E2 ↦ ψ x * g_ext x) (ball (0 : E2) R) volume :=
          (hψ_int.const_mul ‖g_lim‖).mono' (ψ.continuous.aestronglyMeasurable.mul
            (hg_cont.aestronglyMeasurable isOpen_ball.measurableSet)) <|
            (ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx ↦ by
              have hB : x ∈ Bset := ball_subset_closedBall hx
              rw [Real.norm_eq_abs, abs_mul, mul_comm ‖g_lim‖]
              exact mul_le_mul_of_nonneg_left
                (by simpa [hg_ext_eq x hB] using g_lim.norm_coe_le_norm ⟨x, hB⟩) (abs_nonneg _)
        rw [← integral_sub hi_k hi_lim, ← integral_mul_const]
        refine (norm_integral_le_integral_norm _).trans <|
          setIntegral_mono_on (hi_k.sub hi_lim).norm (hψ_int.mul_const _)
            isOpen_ball.measurableSet fun x hx ↦ ?_
        have hB : x ∈ Bset := ball_subset_closedBall hx
        have hdiff : |W1p.morreyEmbedding h4 (w (ns (φ k))) x - g_ext x| ≤
            ‖g (ns (φ k)) - g_lim‖ := by
          simpa only [g, sub_apply, BoundedContinuousFunction.compContinuous_apply,
            ContinuousMap.coe_mk, HolderSpace.toBoundedContinuousFunction_apply, hg_ext_eq x hB,
            Real.norm_eq_abs] using (g (ns (φ k)) - g_lim).norm_coe_le_norm ⟨x, hB⟩
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      exact tendsto_nhds_unique h2 h1
    refine ⟨φ, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_lim : Tendsto (fun k ↦ ‖u (ns (φ k))‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using hdist_lim.const_mul C)
      refine norm_div_besselNegOne_sq_le hK hC (norm_nonneg _)
        (hδp_supp (ns (φ k))) (hδq_supp (ns (φ k))) (hu_distr (ns (φ k))) (hw_distr' (ns (φ k)))
        (hord0 (ns (φ k))) h4 fun x hx ↦ ?_
      have hB : x ∈ Bset := ball_subset_closedBall (hKR hx)
      have hg0 : g_lim ⟨x, hB⟩ = 0 := by rw [← hg_ext_eq x hB]; exact hg_zero x (hKR hx)
      simpa only [g, sub_apply, BoundedContinuousFunction.compContinuous_apply,
        ContinuousMap.coe_mk, HolderSpace.toBoundedContinuousFunction_apply, hg0, sub_zero,
        Real.norm_eq_abs] using (g (ns (φ k)) - g_lim).norm_coe_le_norm ⟨x, hB⟩
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  have huLp_tendsto : Tendsto uLp atTop (𝓝 0) := by
    simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply, u,
      BesselPotentialSpace.toLp_ofLp, map_zero] using
      ((BesselPotentialSpace.toLpₗᵢ E2 ℂ (-1) 2).continuous.tendsto 0).comp hu_tendsto
  have hc : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  simpa only [Function.comp_def, uLp, inv_smul_smul₀ hc, smul_zero] using
    ((continuous_const_smul (2 * π * Complex.I : ℂ)⁻¹).tendsto 0).comp huLp_tendsto

/-- **Two-dimensional Murat compactness**: if `(p r, q r)` is a uniformly bounded sequence supported
in a compact set `K ⊆ ℝ²` converging weak-$*$ to `(p₀, q₀)` with uniformly order-zero bounded
divergences on `K`, then `T₁ (p r) + T₂ (q r) → T₁ p₀ + T₂ q₀` strongly in `L²(ℝ², ℂ)`. -/
theorem tendsto_div_besselNegOne_strong {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    {p q : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    {p₀ q₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    (hp_bdd : ∀ r, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), |p r x| ≤ M)
    (hq_bdd : ∀ r, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), |q r x| ≤ M)
    (hp₀_bdd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), |p₀ x| ≤ M)
    (hq₀_bdd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), |q₀ x| ≤ M)
    (hp_supp : ∀ r, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ∉ K → p r x = 0)
    (hq_supp : ∀ r, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ∉ K → q r x = 0)
    (hp₀_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ∉ K → p₀ x = 0)
    (hq₀_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ∉ K → q₀ x = 0)
    (hp_weak : ∀ h : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x, p r x * h x) atTop (𝓝 (∫ x, p₀ x * h x)))
    (hq_weak : ∀ h : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable h volume →
      Tendsto (fun r ↦ ∫ x, q r x * h x) atTop (𝓝 (∫ x, q₀ x * h x)))
    (hord0 : ∀ (r : ℕ) (B : ℝ) (Φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)), 0 ≤ B →
      (∀ x ∈ K, |Φ x| ≤ B) →
      |∫ x, (p r x * fderiv ℝ (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 0 1) +
        q r x * fderiv ℝ (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 1 1))| ≤
        C * B) :
    Tendsto (fun r ↦
        besselMultiplier1 (Complex.ofRealCLM.compLp (p r)) +
          besselMultiplier2 (Complex.ofRealCLM.compLp (q r)))
      atTop (𝓝 (besselMultiplier1 (Complex.ofRealCLM.compLp p₀) +
        besselMultiplier2 (Complex.ofRealCLM.compLp q₀))) := by
  set δp : ℕ → Lp ℝ 2 (volume : Measure E2) := fun r ↦ p r - p₀
  set δq : ℕ → Lp ℝ 2 (volume : Measure E2) := fun r ↦ q r - q₀
  have hint_mul : ∀ (f : Lp ℝ 2 (volume : Measure E2)) (h : E2 → ℝ),
      (∀ᵐ x ∂(volume : Measure E2), |f x| ≤ M) → Integrable h volume →
      Integrable (fun x ↦ f x * h x) volume := fun f h hfb hh ↦
    (hh.norm.const_mul M).mono' ((Lp.aestronglyMeasurable f).mul hh.aestronglyMeasurable) <|
      hfb.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hsub_weak : ∀ (f : ℕ → Lp ℝ 2 (volume : Measure E2)) (f₀ : Lp ℝ 2 (volume : Measure E2)),
      (∀ r, ∀ᵐ x ∂(volume : Measure E2), |f r x| ≤ M) →
      (∀ᵐ x ∂(volume : Measure E2), |f₀ x| ≤ M) →
      (∀ h : E2 → ℝ, Integrable h volume →
        Tendsto (fun r ↦ ∫ x, f r x * h x) atTop (𝓝 (∫ x, f₀ x * h x))) →
      ∀ h : E2 → ℝ, Integrable h volume →
        Tendsto (fun r ↦ ∫ x, (f r - f₀) x * h x) atTop (𝓝 0) := by
    intro f f₀ hfb hf₀b hfw h hh
    have hEq : ∀ r, ∫ x, (f r - f₀) x * h x = (∫ x, f r x * h x) - ∫ x, f₀ x * h x := fun r ↦ by
      rw [← integral_sub (hint_mul (f r) h (hfb r) hh) (hint_mul f₀ h hf₀b hh)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (f r) f₀] with x hx; rw [hx, Pi.sub_apply, sub_mul]
    simp_rw [hEq]
    simpa only [sub_self] using (hfw h hh).sub_const (∫ x, f₀ x * h x)
  have hδ_tendsto : Tendsto (fun r ↦ besselMultiplier1 (Complex.ofRealCLM.compLp (δp r)) +
      besselMultiplier2 (Complex.ofRealCLM.compLp (δq r))) atTop (𝓝 0) := by
    refine tendsto_div_besselNegOne_zero_of_weak_zero hK (by positivity : 0 ≤ 2 * M)
      (by positivity : 0 ≤ 2 * C)
      (fun r ↦ by
        filter_upwards [Lp.coeFn_sub (p r) p₀, hp_bdd r, hp₀_bdd] with x hx h1 h2
        rw [hx, Pi.sub_apply]; exact (abs_sub _ _).trans (by linarith))
      (fun r ↦ by
        filter_upwards [Lp.coeFn_sub (q r) q₀, hq_bdd r, hq₀_bdd] with x hx h1 h2
        rw [hx, Pi.sub_apply]; exact (abs_sub _ _).trans (by linarith))
      (fun r ↦ by
        filter_upwards [Lp.coeFn_sub (p r) p₀, hp_supp r, hp₀_supp] with x hx h1 h2 hnot
        rw [hx, Pi.sub_apply, h1 hnot, h2 hnot, sub_self])
      (fun r ↦ by
        filter_upwards [Lp.coeFn_sub (q r) q₀, hq_supp r, hq₀_supp] with x hx h1 h2 hnot
        rw [hx, Pi.sub_apply, h1 hnot, h2 hnot, sub_self])
      (hsub_weak p p₀ hp_bdd hp₀_bdd hp_weak) (hsub_weak q q₀ hq_bdd hq₀_bdd hq_weak)
      fun r B Φ hB hΦB ↦ ?_
    have hd : ∀ v : E2, Integrable (fun x : E2 ↦ fderiv ℝ (Φ : E2 → ℝ) x v) volume := fun v ↦
      ((Φ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).integrable_of_hasCompactSupport
        ((Φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℝ ↦ L v) (by simp))
    have hi_r : Integrable (fun x : E2 ↦ p r x * fderiv ℝ (Φ : E2 → ℝ) x e0 +
        q r x * fderiv ℝ (Φ : E2 → ℝ) x e1) volume :=
      (hint_mul (p r) _ (hp_bdd r) (hd e0)).add (hint_mul (q r) _ (hq_bdd r) (hd e1))
    have hi0 : Integrable (fun x : E2 ↦ p₀ x * fderiv ℝ (Φ : E2 → ℝ) x e0 +
        q₀ x * fderiv ℝ (Φ : E2 → ℝ) x e1) volume :=
      (hint_mul p₀ _ hp₀_bdd (hd e0)).add (hint_mul q₀ _ hq₀_bdd (hd e1))
    have hlim : Tendsto (fun k ↦ |∫ x : E2, (p k x * fderiv ℝ (Φ : E2 → ℝ) x e0 +
        q k x * fderiv ℝ (Φ : E2 → ℝ) x e1)|) atTop
        (𝓝 |∫ x : E2, (p₀ x * fderiv ℝ (Φ : E2 → ℝ) x e0 +
          q₀ x * fderiv ℝ (Φ : E2 → ℝ) x e1)|) :=
      continuous_abs.continuousAt.tendsto.comp <| by
        simpa only [integral_add (hint_mul (p _) _ (hp_bdd _) (hd e0))
          (hint_mul (q _) _ (hq_bdd _) (hd e1)),
          integral_add (hint_mul p₀ _ hp₀_bdd (hd e0)) (hint_mul q₀ _ hq₀_bdd (hd e1))] using
          (hp_weak _ (hd e0)).add (hq_weak _ (hd e1))
    have h0_le := le_of_tendsto hlim (.of_forall fun k ↦ hord0 k B Φ hB hΦB)
    have hsplit : ∫ x : E2, (δp r x * fderiv ℝ (Φ : E2 → ℝ) x e0 +
        δq r x * fderiv ℝ (Φ : E2 → ℝ) x e1) =
        (∫ x : E2, (p r x * fderiv ℝ (Φ : E2 → ℝ) x e0 + q r x * fderiv ℝ (Φ : E2 → ℝ) x e1)) -
        (∫ x : E2, (p₀ x * fderiv ℝ (Φ : E2 → ℝ) x e0 + q₀ x * fderiv ℝ (Φ : E2 → ℝ) x e1)) := by
      rw [← integral_sub hi_r hi0]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (p r) p₀, Lp.coeFn_sub (q r) q₀] with x hpx hqx
      simp only [δp, δq, hpx, hqx, Pi.sub_apply]; ring
    rw [hsplit]
    calc _ ≤ |∫ x : E2, (p r x * fderiv ℝ (Φ : E2 → ℝ) x e0 + q r x * fderiv ℝ (Φ : E2 → ℝ) x e1)| +
            |∫ x : E2, (p₀ x * fderiv ℝ (Φ : E2 → ℝ) x e0 + q₀ x * fderiv ℝ (Φ : E2 → ℝ) x e1)| :=
          abs_sub _ _
      _ ≤ C * B + C * B := add_le_add (hord0 r B Φ hB hΦB) h0_le
      _ = 2 * C * B := by ring
  have hcomp_sub : ∀ f g : Lp ℝ 2 (volume : Measure E2),
      Complex.ofRealCLM.compLp (f - g) = Complex.ofRealCLM.compLp f - Complex.ofRealCLM.compLp g :=
    fun f g ↦ Lp.ext <| by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (f - g), Lp.coeFn_sub f g,
        Lp.coeFn_sub (Complex.ofRealCLM.compLp f) (Complex.ofRealCLM.compLp g),
        Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g] with x h1 h2 h3 h4 h5
      rw [h1, h2, h3, Pi.sub_apply, Pi.sub_apply, h4, h5, map_sub]
  have hshift : (fun r ↦ besselMultiplier1 (Complex.ofRealCLM.compLp (p r)) +
        besselMultiplier2 (Complex.ofRealCLM.compLp (q r))) =
      fun r ↦ (besselMultiplier1 (Complex.ofRealCLM.compLp (δp r)) +
        besselMultiplier2 (Complex.ofRealCLM.compLp (δq r))) +
        (besselMultiplier1 (Complex.ofRealCLM.compLp p₀) +
          besselMultiplier2 (Complex.ofRealCLM.compLp q₀)) := by
    funext r; simp only [δp, δq, hcomp_sub, map_sub]; abel
  rw [hshift]
  simpa only [zero_add] using hδ_tendsto.add_const _

end ConservationLaw
