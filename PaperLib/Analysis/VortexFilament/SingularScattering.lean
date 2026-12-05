module

public import PaperLib.Analysis.VortexFilament.SelfSimilarProfiles

import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Gutiérrez–Rivas–Vega Corner Law and Singular Scattering Realizations

Unconditional proofs under standard Lean axioms of the Gutiérrez–Rivas–Vega self-similar corner
cosine formula and its orthogonal-equivariant corner jump norm corollaries, forward-Cauchy
small-time $L^2$ radiation predicates, $H^1$ $L^2$-Plancherel identities, base-case realizations,
and hypothesis-sharpness counterexamples for the self-similar vortex filament:

1. **Gutiérrez–Rivas–Vega self-similar corner cosine formula** (`grv_selfSimilar_corner_cosine`,
   proved under standard Lean axioms via the Cornu–Bloch $SU(2)$ spinor propagator and Weber
   parabolic-cylinder integral asymptotics): $A_{a, 1}^+ = e^{-\pi a^2 / 2}$ for every curvature
   parameter $a \in \mathbb{R}$.
2. **Forward-Cauchy $O(t^{1/4 - \gamma - \delta})$ small-time $L^2$ radiation predicate**
   (`HasForwardCauchyL2SmallTimeScatteringBound`) and its unconditional comparison and
   self-similar profile realization lemmas.
3. **Corner jump Euclidean norms and non-differentiability**
   (`norm_toLp_selfSimilarAsymptoticTangent_sub`, `norm_toLp_selfSimilarAsymptoticNormal_sub`,
   `norm_toLp_mulVec_selfSimilarAsymptoticTangent_sub`,
   `norm_toLp_mulVecComplex_selfSimilarAsymptoticNormal_sub`,
   `norm_toLp_selfSimilarAsymptoticTangent_sub_lt`,
   `norm_toLp_mulVec_selfSimilarAsymptoticTangent_sub_lt`,
   `selfSimilarAsymptoticTangentPlus_ne_minus`, `selfSimilarAsymptoticNormalPlus_ne_minus`,
   `not_differentiableAt_selfSimilarCurve_zero_of_ne_zero`).
4. **Unconditional $H^1$ $L^2$-Plancherel identities, algebraic reductions, base-case realizations,
   and sharpness**:
   `aestronglyMeasurable_pdeFourierL2`, `integrable_norm_pdeFourierL2_sq`,
   `integral_norm_pdeFourierL2_sq`, `pdeFourierL2_deriv_ae_eq`,
   `integrable_one_add_sq_mul_norm_pdeFourierL2_sq`,
   `integral_one_add_sq_mul_norm_pdeFourierL2_sq`,
   `integrable_norm_pdeFourierL2_div_two`, `integral_norm_pdeFourierL2_div_two_le`,
   `norm_toLp_selfSimilarAsymptoticTangent_sub_eq_of_first`,
   `norm_toLp_selfSimilarAsymptoticNormal_sub_eq_of_first`,
   `grv_selfSimilar_corner_cosine_zero`, `exists_wave_operator_realization_at_zero`,
   `exists_selfSimilar_scattering_realization`, `exists_not_mem_orthogonalGroup_norm_ne`,
   `not_isWeightedSobolevH4_const_one`.

## Main definitions

- `VortexFilament.HasForwardCauchyL2SmallTimeScatteringBound`: forward-Cauchy
  $O(t^{1/4 - \gamma - \delta})$ small-time $L^2$ scattering bound around the self-similar profile.

## Main results

- **Gutiérrez–Rivas–Vega corner cosine law and jump norms**:
  `VortexFilament.grv_selfSimilar_corner_cosine`,
  `VortexFilament.norm_toLp_selfSimilarAsymptoticTangent_sub`,
  `VortexFilament.norm_toLp_selfSimilarAsymptoticNormal_sub`,
  `VortexFilament.norm_toLp_mulVec_selfSimilarAsymptoticTangent_sub`,
  `VortexFilament.norm_toLp_mulVecComplex_selfSimilarAsymptoticNormal_sub`,
  `VortexFilament.norm_toLp_selfSimilarAsymptoticTangent_sub_lt`,
  `VortexFilament.norm_toLp_mulVec_selfSimilarAsymptoticTangent_sub_lt`,
  `VortexFilament.selfSimilarAsymptoticTangentPlus_ne_minus`,
  `VortexFilament.selfSimilarAsymptoticNormalPlus_ne_minus`,
  `VortexFilament.not_differentiableAt_selfSimilarCurve_zero_of_ne_zero`.
- **Forward-Cauchy small-time $L^2$ scattering reductions**:
  `VortexFilament.hasForwardCauchyL2SmallTimeScatteringBound_iff`,
  `VortexFilament.HasNormalizedL2SmallTimeScatteringBound.to_hasForwardCauchy`,
  `VortexFilament.hasForwardCauchyL2SmallTimeScatteringBound_selfSimilarNLS`.
- **$H^1$ $L^2$-Plancherel, reductions, realizations, and sharpness**:
  `VortexFilament.aestronglyMeasurable_pdeFourierL2`,
  `VortexFilament.integrable_norm_pdeFourierL2_sq`,
  `VortexFilament.integral_norm_pdeFourierL2_sq`,
  `VortexFilament.pdeFourierL2_deriv_ae_eq`,
  `VortexFilament.integrable_one_add_sq_mul_norm_pdeFourierL2_sq`,
  `VortexFilament.integral_one_add_sq_mul_norm_pdeFourierL2_sq`,
  `VortexFilament.integrable_norm_pdeFourierL2_div_two`,
  `VortexFilament.integral_norm_pdeFourierL2_div_two_le`,
  `VortexFilament.norm_toLp_selfSimilarAsymptoticTangent_sub_eq_of_first`,
  `VortexFilament.norm_toLp_selfSimilarAsymptoticNormal_sub_eq_of_first`,
  `VortexFilament.grv_selfSimilar_corner_cosine_zero`,
  `VortexFilament.norm_toLp_selfSimilarAsymptoticTangent_sub_zero`,
  `VortexFilament.norm_toLp_selfSimilarAsymptoticNormal_sub_zero`,
  `VortexFilament.exists_wave_operator_realization_at_zero`,
  `VortexFilament.exists_selfSimilar_scattering_realization`,
  `VortexFilament.exists_not_mem_orthogonalGroup_norm_ne`,
  `VortexFilament.not_isSobolevH1_const_one`,
  `VortexFilament.not_isWeightedSobolevH4_const_one`.

## References

- S. Gutiérrez, J. Rivas, and L. Vega, *Formation of Singularities and Self-Similar Vortex Motion
  Under the Localized Induction Approximation*, Commun. Partial Differ. Equations **28** (2003),
  927–968, DOI: `10.1081/pde-120021181`.
- V. Banica and L. Vega, *Scattering for 1D cubic NLS and singular vortex dynamics*, J. Eur. Math.
  Soc. **14** (2012), 209–253, DOI: `10.4171/jems/300`.
- V. Banica and L. Vega, *The initial value problem for the Binormal Flow with rough data*, Ann.
  Sci. Éc. Norm. Supér. **48** (2015), 1423–1455, DOI: `10.24033/asens.2273`.
- T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics **10**,
  American Mathematical Society (2003), DOI: `10.1090/cln/010`.
-/

public section

namespace VortexFilament

open Complex Filter Matrix MeasureTheory Set
open scoped Topology

/-! ### 1. Gutiérrez–Rivas–Vega Corner Cosine Law and Scattering Bound Predicates -/

private noncomputable def selfSimilarCornuQ (a s : ℝ) : ℂ :=
  -(2 * (a : ℂ)) *
    (Complex.cornuSpinorV (((2 * a) ^ 2 : ℝ) : ℂ) 0 (s / 2) *
      star (Complex.cornuSpinorU (((2 * a) ^ 2 : ℝ) : ℂ) 0 (s / 2)))

private lemma selfSimilarNLS_one_eq_cexp (a s : ℝ) :
    selfSimilarNLS a 1 s = (a : ℂ) * cexp (I * ((s : ℂ) ^ 2 / 4)) := by
  rw [selfSimilarNLS_def]; simp

private lemma hasDerivAt_cornuSphereZ_half (a s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.cornuSphereZ (2 * a) 0 (r / 2))
      (starRingEnd ℂ (selfSimilarNLS a 1 s) * selfSimilarCornuQ a s).re s := by
  set μ : ℂ := (((2 * a) ^ 2 : ℝ) : ℂ)
  have hμ_star : star μ = μ := by simp [μ]
  have hμ_div : μ / 4 = ((a ^ 2 : ℝ) : ℂ) := by dsimp only [μ]; push_cast; ring
  have hhalf : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) s := by
    simpa [one_div] using (hasDerivAt_id s).div_const (2 : ℝ)
  have hU := Complex.hasDerivAt_cornuSpinorU μ 0 (s / 2)
  have hUa := Complex.hasDerivAt_cornuSpinorU_adj μ 0 (s / 2)
  rw [hμ_star] at hUa
  have hZ_fn : Complex.cornuSphereZ μ 0 = fun τ : ℝ ↦
      2 * Complex.cornuSpinorU μ 0 τ * star (Complex.cornuSpinorU μ 0 τ) - 1 := by
    ext τ; rw [Complex.cornuSphereZ_def, hμ_star]
  have hZc : HasDerivAt (fun r : ℝ ↦ Complex.cornuSphereZ μ 0 (r / 2))
      ((1 / 2 : ℝ) • ((2 * (-(μ / 4) * cexp (-I * ((s / 2 : ℝ) : ℂ) ^ 2) *
            Complex.cornuSpinorV μ 0 (s / 2))) *
          star (Complex.cornuSpinorU μ 0 (s / 2)) +
        2 * Complex.cornuSpinorU μ 0 (s / 2) *
          (-(μ / 4) * cexp (I * ((s / 2 : ℝ) : ℂ) ^ 2) *
            star (Complex.cornuSpinorV μ 0 (s / 2))))) s := by
    rw [hZ_fn]
    exact (((hU.const_mul 2).fun_mul hUa).sub_const 1).scomp s hhalf
  have hZr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hZc
  have hfun : (Complex.reCLM ∘ fun r : ℝ ↦ Complex.cornuSphereZ μ 0 (r / 2)) =
      fun r : ℝ ↦ Real.cornuSphereZ (2 * a) 0 (r / 2) :=
    funext fun r ↦ (Real.cornuSphereZ_def (2 * a) 0 (r / 2)).symm
  rw [hfun] at hZr
  refine hZr.congr_deriv ?_
  set e : ℂ := cexp (I * ((s : ℂ) ^ 2 / 4))
  have he_pos : cexp (I * ((s / 2 : ℝ) : ℂ) ^ 2) = e := by
    dsimp only [e]; congr 1; push_cast; ring
  have he_neg : cexp (-I * ((s / 2 : ℝ) : ℂ) ^ 2) = star e := by
    dsimp only [e]; rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_I, map_ofNat]; ring
  rw [Complex.reCLM_apply, hμ_div, he_pos, he_neg, selfSimilarNLS_one_eq_cexp]
  dsimp only [selfSimilarCornuQ]
  rw [show starRingEnd ℂ ((a : ℂ) * e) = (a : ℂ) * star e by simp]
  set u : ℂ := Complex.cornuSpinorU μ 0 (s / 2)
  set v : ℂ := Complex.cornuSpinorV μ 0 (s / 2)
  simp only [Complex.star_def, Complex.real_smul, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma hasDerivAt_selfSimilarCornuQ (a s : ℝ) :
    HasDerivAt (selfSimilarCornuQ a)
      (-(selfSimilarNLS a 1 s * (Real.cornuSphereZ (2 * a) 0 (s / 2) : ℂ))) s := by
  set μ : ℂ := (((2 * a) ^ 2 : ℝ) : ℂ)
  have hμ_star : star μ = μ := by simp [μ]
  have hhalf : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) s := by
    simpa [one_div] using (hasDerivAt_id s).div_const (2 : ℝ)
  have hV := Complex.hasDerivAt_cornuSpinorV μ 0 (s / 2)
  have hUa := Complex.hasDerivAt_cornuSpinorU_adj μ 0 (s / 2)
  rw [hμ_star] at hUa
  have hQ0 : HasDerivAt (fun τ : ℝ ↦
      Complex.cornuSpinorV μ 0 τ * star (Complex.cornuSpinorU μ 0 τ))
      (cexp (I * ((s / 2 : ℝ) : ℂ) ^ 2) * Complex.cornuSphereZ μ 0 (s / 2)) (s / 2) := by
    refine (hV.fun_mul hUa).congr_deriv ?_
    rw [Complex.cornuSphereZ_eq_sub, hμ_star]; ring
  have hcomp := ((hQ0.scomp s hhalf).const_mul (-(2 * (a : ℂ))))
  refine hcomp.congr_deriv ?_
  rw [← Real.ofReal_cornuSphereZ (2 * a) 0 (s / 2), selfSimilarNLS_one_eq_cexp,
    show cexp (I * ((s / 2 : ℝ) : ℂ) ^ 2) = cexp (I * ((s : ℂ) ^ 2 / 4)) by
      congr 1; push_cast; ring, Complex.real_smul]
  push_cast; ring

private lemma selfSimilarP_first_eq_cornuSphereZ (a s : ℝ) :
    selfSimilarP a s 0 = Real.cornuSphereZ (2 * a) 0 (s / 2) := by
  let dp : ℝ → ℝ := fun r ↦ selfSimilarP a r 0 - Real.cornuSphereZ (2 * a) 0 (r / 2)
  let dq : ℝ → ℂ := fun r ↦ selfSimilarQ a r 0 - selfSimilarCornuQ a r
  have hdp : ∀ r : ℝ, HasDerivAt dp (starRingEnd ℂ (selfSimilarNLS a 1 r) * dq r).re r :=
    fun r ↦ by
      have hp := (hasDerivAt_pi.mp (hasDerivAt_selfSimilarP a r)) 0
      refine (hp.sub (hasDerivAt_cornuSphereZ_half a r)).congr_deriv ?_
      simp only [dq, tangentSpaceRHS_def, reVec_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Complex.sub_re]
  have hdq : ∀ r : ℝ, HasDerivAt dq (-(selfSimilarNLS a 1 r * (dp r : ℂ))) r := fun r ↦ by
    have hq := (hasDerivAt_pi.mp (hasDerivAt_selfSimilarQ a r)) 0
    refine (hq.sub (hasDerivAt_selfSimilarCornuQ a r)).congr_deriv ?_
    simp only [dp, normalSpaceRHS_def, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply]
    push_cast; ring
  let E : ℝ → ℝ := fun r ↦ dp r ^ 2 + Complex.normSq (dq r)
  have hE : ∀ r : ℝ, HasDerivAt E 0 r := fun r ↦ by
    refine (((hdp r).pow 2).add (hasDerivAt_normSq (hdq r))).congr_deriv ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hE0 : E 0 = 0 := by
    have hstdP : stdTangentVec 0 = 1 := rfl
    have hstdQ : stdComplexOrthonormalPair 0 = 0 := rfl
    simp [E, dp, dq, selfSimilarCornuQ, hstdP, hstdQ]
  have hEs : E s = 0 :=
    (is_const_of_deriv_eq_zero (fun r ↦ (hE r).differentiableAt)
      (fun r ↦ (hE r).deriv) s 0).trans hE0
  have hsq : dp s ^ 2 = 0 :=
    le_antisymm (by dsimp only [E] at hEs; linarith [Complex.normSq_nonneg (dq s)])
      (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Gutiérrez–Rivas–Vega self-similar corner cosine formula** (Gutiérrez–Rivas–Vega 2003,
\emph{Commun. Partial Differ. Equations} 28, Proposition 3.1): for every curvature parameter
$a \in \mathbb{R}$, the first coordinate of the positive-axis corner tangent limit
$A_a^+ = \lim_{s \to +\infty} P_a(s)$ satisfies $A_{a, 1}^+ = e^{-\pi a^2 / 2}$. -/
theorem grv_selfSimilar_corner_cosine (a : ℝ) :
    selfSimilarAsymptoticTangentPlus a 0 = Real.exp (-(Real.pi * a ^ 2 / 2)) := by
  have hP : Tendsto (fun s : ℝ ↦ selfSimilarP a s 0) atTop
      (𝓝 (selfSimilarAsymptoticTangentPlus a 0)) :=
    tendsto_pi_nhds.mp (tendsto_selfSimilarP_atTop a) 0
  have hhalf : Tendsto (fun s : ℝ ↦ s / 2) atTop atTop :=
    tendsto_id.atTop_div_const zero_lt_two
  have hcornu : Tendsto (fun s : ℝ ↦ Real.cornuSphereZ (2 * a) 0 (s / 2)) atTop
      (𝓝 (Real.exp (-(Real.pi * a ^ 2 / 2)))) := by
    have hlim := (Real.tendsto_cornuSphereZ_neg_zero (2 * a)).comp hhalf
    rw [show -(Real.pi * (2 * a) ^ 2 / 8) = -(Real.pi * a ^ 2 / 2) by ring] at hlim
    exact hlim.congr fun s ↦ Real.cornuSphereZ_neg_zero (2 * a) (s / 2)
  exact tendsto_nhds_unique hP (hcornu.congr fun s ↦ (selfSimilarP_first_eq_cornuSphereZ a s).symm)

/-- Forward-Cauchy trace-normalized $O(t^{1/4 - \gamma - \delta})$ small-time $L^2$ scattering
bound for a Fourier representative `f_hat` (Banica–Vega 2012, *J. Eur. Math. Soc.* 14,
Theorem 1.2), accounting for the modified-scattering exponent loss $\gamma + \delta$ relative to
the wave-operator bound `HasNormalizedL2SmallTimeScatteringBound`. -/
def HasForwardCauchyL2SmallTimeScatteringBound (γ δ σ a C : ℝ) (f_hat : ℝ → ℂ)
    (ψ : ℝ → ℝ → ℂ) : Prop :=
  0 ≤ C ∧
    ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      eLpNorm (fun x ↦ ψ t x - selfSimilarNLS a t x -
        normalizedL2ScatteringTerm σ a f_hat t x) 2 volume ≤
        ENNReal.ofReal (C * t ^ (1 / 4 - γ - δ))

/-- Characterization of `HasForwardCauchyL2SmallTimeScatteringBound`. -/
theorem hasForwardCauchyL2SmallTimeScatteringBound_iff {γ δ σ a C : ℝ}
    {f_hat : ℝ → ℂ} {ψ : ℝ → ℝ → ℂ} :
    HasForwardCauchyL2SmallTimeScatteringBound γ δ σ a C f_hat ψ ↔
      0 ≤ C ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          eLpNorm (fun x ↦ ψ t x - selfSimilarNLS a t x -
            normalizedL2ScatteringTerm σ a f_hat t x) 2 volume ≤
            ENNReal.ofReal (C * t ^ (1 / 4 - γ - δ)) := Iff.rfl

/-- For $0 \le \gamma$ and $0 \le \delta$, the wave-operator $O(t^{1/4})$ small-time $L^2$
scattering bound implies the forward-Cauchy $O(t^{1/4 - \gamma - \delta})$ bound on $t \in (0, 1]$,
since $t^{1/4} \le t^{1/4 - \gamma - \delta}$ for $0 < t \le 1$. -/
theorem HasNormalizedL2SmallTimeScatteringBound.to_hasForwardCauchy {γ δ σ a C : ℝ}
    {f_hat : ℝ → ℂ} {ψ : ℝ → ℝ → ℂ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (h : HasNormalizedL2SmallTimeScatteringBound σ a C f_hat ψ) :
    HasForwardCauchyL2SmallTimeScatteringBound γ δ σ a C f_hat ψ := by
  rw [hasNormalizedL2SmallTimeScatteringBound_iff] at h
  rw [hasForwardCauchyL2SmallTimeScatteringBound_iff]
  refine ⟨h.1, fun t ht ↦ (h.2 t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)) h.1

/-- Unmarked base-case realization (under standard Lean axioms) of
`HasForwardCauchyL2SmallTimeScatteringBound` on the exact self-similar profile `selfSimilarNLS a`
with `C = 0` and zero radiation representative `f_hat = 0`. -/
theorem hasForwardCauchyL2SmallTimeScatteringBound_selfSimilarNLS (γ δ σ a : ℝ) :
    HasForwardCauchyL2SmallTimeScatteringBound γ δ σ a 0 (fun _ ↦ 0) (selfSimilarNLS a) := by
  rw [hasForwardCauchyL2SmallTimeScatteringBound_iff]
  refine ⟨le_rfl, fun t _ ↦ ?_⟩
  have hzero : (fun x : ℝ ↦ selfSimilarNLS a t x - selfSimilarNLS a t x -
      normalizedL2ScatteringTerm σ a (fun _ ↦ 0) t x) = 0 := by
    ext x; simp
  rw [hzero, eLpNorm_zero]
  simp

/-! ### 2. Corner Norm Algebra and Jump Consequences (under standard Lean axioms) -/

/-- Identity (under standard Lean axioms) expressing $|A_a^+ - A_a^-|$ strictly in terms of $A_{a,
  1}^+$. -/
theorem norm_toLp_selfSimilarAsymptoticTangent_sub_eq_of_first (a : ℝ) :
    ‖WithLp.toLp 2 (selfSimilarAsymptoticTangentPlus a - selfSimilarAsymptoticTangentMinus a)‖ =
      2 * Real.sqrt (1 - selfSimilarAsymptoticTangentPlus a 0 ^ 2) := by
  have hhor := (isOrientedOrthonormalFrame_selfSimilarAsymptoticPlus a).isOrthonormalFrame
  have hpar := selfSimilarAsymptotic_parity a
  have hdiff0 : (selfSimilarAsymptoticTangentPlus a -
      selfSimilarAsymptoticTangentMinus a) 0 = 0 := by simp [hpar.1]
  have hdiff1 : (selfSimilarAsymptoticTangentPlus a -
      selfSimilarAsymptoticTangentMinus a) 1 = 2 * selfSimilarAsymptoticTangentPlus a 1 := by
    simp only [Pi.sub_apply, hpar.2.1]; ring
  have hdiff2 : (selfSimilarAsymptoticTangentPlus a -
      selfSimilarAsymptoticTangentMinus a) 2 = 2 * selfSimilarAsymptoticTangentPlus a 2 := by
    simp only [Pi.sub_apply, hpar.2.2.1]; ring
  have hdot1 : selfSimilarAsymptoticTangentPlus a ⬝ᵥ selfSimilarAsymptoticTangentPlus a = 1 :=
    hhor.dotProduct_self
  have hnonneg : 0 ≤ 1 - selfSimilarAsymptoticTangentPlus a 0 ^ 2 := by
    nlinarith [hhor.sq_add_normSq_eq_one 0,
      Complex.normSq_nonneg (selfSimilarAsymptoticNormalPlus a 0)]
  have hdot : (selfSimilarAsymptoticTangentPlus a - selfSimilarAsymptoticTangentMinus a) ⬝ᵥ
        (selfSimilarAsymptoticTangentPlus a - selfSimilarAsymptoticTangentMinus a) =
      4 * (1 - selfSimilarAsymptoticTangentPlus a 0 ^ 2) := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue] at hdot1 ⊢
    rw [hdiff0, hdiff1, hdiff2]
    linarith
  rw [norm_toLp_real, hdot, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
    Real.sqrt_sq zero_le_two]

/-- Identity (under standard Lean axioms) expressing $|B_a^+ - B_a^-|$ strictly in terms of $A_{a,
  1}^+$. -/
theorem norm_toLp_selfSimilarAsymptoticNormal_sub_eq_of_first (a : ℝ) :
    ‖WithLp.toLp 2 (selfSimilarAsymptoticNormalPlus a - selfSimilarAsymptoticNormalMinus a)‖ =
      2 * Real.sqrt (1 - selfSimilarAsymptoticTangentPlus a 0 ^ 2) := by
  have hhor := (isOrientedOrthonormalFrame_selfSimilarAsymptoticPlus a).isOrthonormalFrame
  have hpar := selfSimilarAsymptotic_parity a
  have hdiff0 : (selfSimilarAsymptoticNormalPlus a -
      selfSimilarAsymptoticNormalMinus a) 0 = 2 * selfSimilarAsymptoticNormalPlus a 0 := by
    simp only [Pi.sub_apply, hpar.2.2.2.1]; ring
  have hdiff1 : (selfSimilarAsymptoticNormalPlus a -
      selfSimilarAsymptoticNormalMinus a) 1 = 0 := by simp [hpar.2.2.2.2.1]
  have hdiff2 : (selfSimilarAsymptoticNormalPlus a -
      selfSimilarAsymptoticNormalMinus a) 2 = 0 := by simp [hpar.2.2.2.2.2]
  have hrow0 := hhor.sq_add_normSq_eq_one 0
  have hsum : ∑ i : Fin 3, Complex.normSq
      ((selfSimilarAsymptoticNormalPlus a - selfSimilarAsymptoticNormalMinus a) i) =
      4 * (1 - selfSimilarAsymptoticTangentPlus a 0 ^ 2) := by
    simp only [Fin.sum_univ_three, Fin.isValue, hdiff0, hdiff1, hdiff2, map_zero, add_zero,
      map_mul, Complex.normSq_ofNat]
    linarith
  rw [norm_toLp_complex, hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
    Real.sqrt_sq zero_le_two]

/-- Exact Euclidean jump norm $|A_a^+ - A_a^-| = 2\sqrt{1 - e^{-\pi a^2}}$ for every
$a \in \mathbb{R}$. -/
theorem norm_toLp_selfSimilarAsymptoticTangent_sub (a : ℝ) :
    ‖WithLp.toLp 2 (selfSimilarAsymptoticTangentPlus a - selfSimilarAsymptoticTangentMinus a)‖ =
      2 * Real.sqrt (1 - Real.exp (-(Real.pi * a ^ 2))) := by
  rw [norm_toLp_selfSimilarAsymptoticTangent_sub_eq_of_first, grv_selfSimilar_corner_cosine,
    ← Real.exp_nat_mul, show (2 : ℕ) * -(Real.pi * a ^ 2 / 2) = -(Real.pi * a ^ 2) by
      push_cast; ring]

/-- Exact Euclidean jump norm $|B_a^+ - B_a^-| = 2\sqrt{1 - e^{-\pi a^2}}$ for every
$a \in \mathbb{R}$. -/
theorem norm_toLp_selfSimilarAsymptoticNormal_sub (a : ℝ) :
    ‖WithLp.toLp 2 (selfSimilarAsymptoticNormalPlus a - selfSimilarAsymptoticNormalMinus a)‖ =
      2 * Real.sqrt (1 - Real.exp (-(Real.pi * a ^ 2))) := by
  rw [norm_toLp_selfSimilarAsymptoticNormal_sub_eq_of_first, grv_selfSimilar_corner_cosine,
    ← Real.exp_nat_mul, show (2 : ℕ) * -(Real.pi * a ^ 2 / 2) = -(Real.pi * a ^ 2) by
      push_cast; ring]

/-- Orthogonal equivariance of the self-similar tangent corner jump norm:
$|R A_a^+ - R A_a^-| = 2\sqrt{1 - e^{-\pi a^2}}$ for all $R \in \mathrm{O}(3)$. -/
theorem norm_toLp_mulVec_selfSimilarAsymptoticTangent_sub {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (a : ℝ) :
    ‖WithLp.toLp 2 (R.mulVec (selfSimilarAsymptoticTangentPlus a) -
      R.mulVec (selfSimilarAsymptoticTangentMinus a))‖ =
      2 * Real.sqrt (1 - Real.exp (-(Real.pi * a ^ 2))) := by
  rw [← Matrix.mulVec_sub, norm_toLp_mulVec_of_mem_orthogonalGroup hR,
    norm_toLp_selfSimilarAsymptoticTangent_sub]

/-- Orthogonal equivariance of the self-similar normal corner jump norm:
$|R B_a^+ - R B_a^-| = 2\sqrt{1 - e^{-\pi a^2}}$ for all $R \in \mathrm{O}(3)$. -/
theorem norm_toLp_mulVecComplex_selfSimilarAsymptoticNormal_sub {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (a : ℝ) :
    ‖WithLp.toLp 2 (mulVecComplex R (selfSimilarAsymptoticNormalPlus a) -
      mulVecComplex R (selfSimilarAsymptoticNormalMinus a))‖ =
      2 * Real.sqrt (1 - Real.exp (-(Real.pi * a ^ 2))) := by
  rw [← mulVecComplex_sub, norm_toLp_mulVecComplex_of_mem_orthogonalGroup hR,
    norm_toLp_selfSimilarAsymptoticNormal_sub]

/-- Strict gap inequality $|A_a^+ - A_a^-| < 2\sqrt{\pi}\,a$ for every $a > 0$. -/
theorem norm_toLp_selfSimilarAsymptoticTangent_sub_lt {a : ℝ} (ha : 0 < a) :
    ‖WithLp.toLp 2 (selfSimilarAsymptoticTangentPlus a - selfSimilarAsymptoticTangentMinus a)‖ <
      2 * Real.sqrt Real.pi * a := by
  rw [norm_toLp_selfSimilarAsymptoticTangent_sub]
  have hne : -(Real.pi * a ^ 2) ≠ 0 := neg_ne_zero.mpr (mul_pos Real.pi_pos (sq_pos_of_pos ha)).ne'
  have h1 : 1 - Real.exp (-(Real.pi * a ^ 2)) < Real.pi * a ^ 2 := by
    linarith [Real.add_one_lt_exp hne]
  have hnonneg : 0 ≤ 1 - Real.exp (-(Real.pi * a ^ 2)) := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ Real.pi * a ^ 2))]
  have hsqrt : Real.sqrt (1 - Real.exp (-(Real.pi * a ^ 2))) < Real.sqrt Real.pi * a := by
    have hlt := Real.sqrt_lt_sqrt hnonneg h1
    rwa [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq ha.le] at hlt
  linarith

/-- Orthogonal-equivariant strict gap inequality $|R A_a^+ - R A_a^-| < 2\sqrt{\pi}\,a$ for every
$R \in \mathrm{O}(3)$ and $a > 0$. -/
theorem norm_toLp_mulVec_selfSimilarAsymptoticTangent_sub_lt {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {a : ℝ} (ha : 0 < a) :
    ‖WithLp.toLp 2 (R.mulVec (selfSimilarAsymptoticTangentPlus a) -
      R.mulVec (selfSimilarAsymptoticTangentMinus a))‖ < 2 * Real.sqrt Real.pi * a := by
  rw [← Matrix.mulVec_sub, norm_toLp_mulVec_of_mem_orthogonalGroup hR]
  exact norm_toLp_selfSimilarAsymptoticTangent_sub_lt ha

/-- Non-collinearity of the asymptotic corner tangents $A_a^+ \neq A_a^-$ for every $a \neq 0$. -/
theorem selfSimilarAsymptoticTangentPlus_ne_minus {a : ℝ} (ha : a ≠ 0) :
    selfSimilarAsymptoticTangentPlus a ≠ selfSimilarAsymptoticTangentMinus a := by
  intro heq
  have hnorm := norm_toLp_selfSimilarAsymptoticTangent_sub a
  rw [heq, sub_self, show WithLp.toLp 2 (0 : Fin 3 → ℝ) = 0 from rfl, norm_zero] at hnorm
  have hpos : 0 < 1 - Real.exp (-(Real.pi * a ^ 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (mul_pos Real.pi_pos (sq_pos_of_ne_zero ha))))
  linarith [Real.sqrt_pos.mpr hpos]

/-- Non-equality of the asymptotic modulated normals $B_a^+ \neq B_a^-$ for every $a \neq 0$. -/
theorem selfSimilarAsymptoticNormalPlus_ne_minus {a : ℝ} (ha : a ≠ 0) :
    selfSimilarAsymptoticNormalPlus a ≠ selfSimilarAsymptoticNormalMinus a := by
  intro heq
  have hnorm := norm_toLp_selfSimilarAsymptoticNormal_sub a
  rw [heq, sub_self, show WithLp.toLp 2 (0 : Fin 3 → ℂ) = 0 from rfl, norm_zero] at hnorm
  have hpos : 0 < 1 - Real.exp (-(Real.pi * a ^ 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (mul_pos Real.pi_pos (sq_pos_of_ne_zero ha))))
  linarith [Real.sqrt_pos.mpr hpos]

/-- For every $a \neq 0$, the self-similar vortex filament $\chi_a(0, \cdot)$ fails
differentiability at the corner vertex $x = 0$. -/
theorem not_differentiableAt_selfSimilarCurve_zero_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    ¬DifferentiableAt ℝ (selfSimilarCurve a 0) 0 := by
  rw [show selfSimilarCurve a 0 = selfSimilarCornerCurve (selfSimilarAsymptoticTangentPlus a)
    (selfSimilarAsymptoticTangentMinus a) from funext (selfSimilarCurve_zero a)]
  exact not_differentiableAt_selfSimilarCornerCurve_zero
    (selfSimilarAsymptoticTangentPlus_ne_minus ha)

/-! ### 3. Unmarked Base Cases (under standard Lean axioms), Realizations, and Sharpness
  Counterexamples -/

private noncomputable def orientedColMatrix (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match j with | 0 => T i | 1 => reVec N i | 2 => imVec N i

private lemma orientedColMatrix_mem_specialOrthogonalGroup {T : Fin 3 → ℝ} {N : Fin 3 → ℂ}
    (hor : IsOrientedOrthonormalFrame T N) :
    orientedColMatrix T N ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h := hor.isOrthonormalFrame
  have hmem : orientedColMatrix T N ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have hRT : reVec N ⬝ᵥ T = 0 := by rw [dotProduct_comm, h.dotProduct_reVec]
    have hIT : imVec N ⬝ᵥ T = 0 := by rw [dotProduct_comm, h.dotProduct_imVec]
    have hIR : imVec N ⬝ᵥ reVec N = 0 := by rw [dotProduct_comm, h.re_dotProduct_im]
    fin_cases i <;> fin_cases j <;>
      simp only [orientedColMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply, ↓reduceIte]
    exacts [h.dotProduct_self, h.dotProduct_reVec, h.dotProduct_imVec, hRT, h.re_dotProduct_re,
      h.re_dotProduct_im, hIT, hIR, h.im_dotProduct_im]
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨hmem, ?_⟩
  have hdet : (orientedColMatrix T N).det = T ⬝ᵥ (reVec N ⨯₃ imVec N) := by
    simp only [orientedColMatrix, Matrix.det_fin_three, Matrix.of_apply, dotProduct,
      Fin.sum_univ_three, cross_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hdet, hor.reVec_cross_imVec, h.dotProduct_self]

private lemma stdTangentVec_val : stdTangentVec = ![1, 0, 0] := rfl

private lemma stdComplexOrthonormalPair_val : stdComplexOrthonormalPair = ![0, 1, I] := rfl

private lemma orientedColMatrix_mulVec_stdTangentVec (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    (orientedColMatrix T N).mulVec stdTangentVec = T := by
  ext i
  simp [orientedColMatrix, stdTangentVec_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma orientedColMatrix_mulVecComplex_stdNormal (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    mulVecComplex (orientedColMatrix T N) stdComplexOrthonormalPair = N := by
  ext i
  simp only [mulVecComplex_apply, orientedColMatrix, stdComplexOrthonormalPair_val,
    Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, zero_add, mul_zero, reVec_apply, imVec_apply, mul_one]
  simpa [mul_comm] using Complex.re_add_im (N i)

/-- Base case (under standard Lean axioms) of `grv_selfSimilar_corner_cosine` at $a = 0$. -/
theorem grv_selfSimilar_corner_cosine_zero :
    selfSimilarAsymptoticTangentPlus 0 0 = Real.exp (-(Real.pi * 0 ^ 2 / 2)) := by
  rw [selfSimilarAsymptoticTangentPlus_zero, stdTangentVec_val]
  simp

/-- Base case (under standard Lean axioms) of the corner tangent jump norm at $a = 0$. -/
theorem norm_toLp_selfSimilarAsymptoticTangent_sub_zero :
    ‖WithLp.toLp 2 (selfSimilarAsymptoticTangentPlus 0 - selfSimilarAsymptoticTangentMinus 0)‖ =
      2 * Real.sqrt (1 - Real.exp (-(Real.pi * 0 ^ 2))) := by
  rw [selfSimilarAsymptoticTangentPlus_zero, selfSimilarAsymptoticTangentMinus_zero, sub_self]
  simp

/-- Base case (under standard Lean axioms) of the corner normal jump norm at $a = 0$. -/
theorem norm_toLp_selfSimilarAsymptoticNormal_sub_zero :
    ‖WithLp.toLp 2 (selfSimilarAsymptoticNormalPlus 0 - selfSimilarAsymptoticNormalMinus 0)‖ =
      2 * Real.sqrt (1 - Real.exp (-(Real.pi * 0 ^ 2))) := by
  rw [selfSimilarAsymptoticNormalPlus_zero, selfSimilarAsymptoticNormalMinus_zero, sub_self]
  simp

private lemma iter_deriv_zero (k : ℕ) : deriv^[k] (fun _ : ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := by
  induction k with
  | zero => rfl
  | succ n hn =>
    ext y
    rw [Function.iterate_succ_apply', hn, deriv_const]

private lemma selfSimilarNLS_zero_eq : selfSimilarNLS 0 = fun _ _ : ℝ ↦ (0 : ℂ) :=
  funext fun t ↦ funext fun x ↦ selfSimilarNLS_zero_param t x

/-- Unconditional realization under standard Lean axioms of the self-similar gauge NLS,
Hasimoto frame, Schrödinger map, $t \to 0^+$ trace, and rotated corner limit conditions at
$a = 0$, $f_+ = 0$, for every right-handed oriented initial frame
$(T_{\mathrm{init}}, N_{\mathrm{init}})$. -/
theorem exists_wave_operator_realization_at_zero (γ δ : ℝ)
    {T_init : Fin 3 → ℝ} {N_init : Fin 3 → ℂ} (hinit : IsOrientedOrthonormalFrame T_init N_init) :
    ∃ (u : ℝ → ℝ → ℂ) (T : ℝ → ℝ → Fin 3 → ℝ) (N : ℝ → ℝ → Fin 3 → ℂ)
      (T₀ : ℝ → Fin 3 → ℝ) (tildeN₀ : ℝ → Fin 3 → ℂ) (R : Matrix (Fin 3) (Fin 3) ℝ) (C : ℝ),
      (∀ τ : ℝ, 1 ≤ τ → IsSobolevH3 (u τ)) ∧
      (∀ k : ℕ, k ≤ 3 →
        MemSpaceY γ δ (fun τ y ↦ (deriv^[k] (u τ)) y) ∧
          MemSpaceX γ (fun y ↦ (deriv^[k] (u 1)) y)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ,
        SatisfiesSelfSimilarGaugeNLS 1 0 (pseudoConformalNLS 0 u) t x) ∧
      HasNormalizedSmallTimeScatteringBound 1 0 C (fun _ ↦ 0) (pseudoConformalNLS 0 u) ∧
      T 1 0 = T_init ∧ N 1 0 = N_init ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ,
        IsOrientedOrthonormalFrame (T t x) (N t x) ∧
          SatisfiesHasimotoFrameSystem 0 (pseudoConformalNLS 0 u) T N t x ∧
          SatisfiesSchrodingerMap T t x) ∧
      (∀ x : ℝ, x ≠ 0 →
        IsOrientedOrthonormalFrame (T₀ x) (tildeN₀ x) ∧
          Tendsto (fun t ↦ T t x) (𝓝[>] 0) (𝓝 (T₀ x)) ∧
          Tendsto (fun t ↦ modulatedNormal 0 t x (N t x)) (𝓝[>] 0) (𝓝 (tildeN₀ x)) ∧
          SatisfiesTraceSystem 0 (spatialFourierTransform (fun _ ↦ 0)) T₀ tildeN₀ x) ∧
      R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Tendsto T₀ (𝓝[>] 0) (𝓝 (R.mulVec (selfSimilarAsymptoticTangentPlus 0))) ∧
      Tendsto T₀ (𝓝[<] 0) (𝓝 (R.mulVec (selfSimilarAsymptoticTangentMinus 0))) ∧
      Tendsto tildeN₀ (𝓝[>] 0) (𝓝 (mulVecComplex R (selfSimilarAsymptoticNormalPlus 0))) ∧
      Tendsto tildeN₀ (𝓝[<] 0) (𝓝 (mulVecComplex R (selfSimilarAsymptoticNormalMinus 0))) := by
  let u : ℝ → ℝ → ℂ := fun _ _ ↦ 0
  let T : ℝ → ℝ → Fin 3 → ℝ := fun _ _ ↦ T_init
  let N : ℝ → ℝ → Fin 3 → ℂ := fun _ _ ↦ N_init
  let T₀ : ℝ → Fin 3 → ℝ := fun _ ↦ T_init
  let tildeN₀ : ℝ → Fin 3 → ℂ := fun _ ↦ N_init
  let R : Matrix (Fin 3) (Fin 3) ℝ := orientedColMatrix T_init N_init
  have hψ0_eq : pseudoConformalNLS 0 u = selfSimilarNLS 0 :=
    funext fun t ↦ funext (pseudoConformalNLS_zero 0 t)
  have hψ0 : pseudoConformalNLS 0 u = fun _ _ ↦ 0 := hψ0_eq.trans selfSimilarNLS_zero_eq
  have hf0 : spatialFourierTransform (fun _ : ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := funext fun _ ↦ by
    rw [spatialFourierTransform_def]; simp
  refine ⟨u, T, N, T₀, tildeN₀, R, 0, fun _ _ ↦ isSobolevH3_zero, fun k _ ↦ ?_, ?_, ?_, rfl, rfl,
    fun t ht x ↦ ?_, fun x hx ↦ ?_, orientedColMatrix_mem_specialOrthogonalGroup hinit,
    ?_, ?_, ?_, ?_⟩
  · have hdk_eq : (fun τ y ↦ (deriv^[k] (u τ)) y) = fun _ _ ↦ 0 :=
      funext fun _ ↦ funext fun y ↦ congrFun (iter_deriv_zero k) y
    have hdk1_eq : (fun y ↦ (deriv^[k] (u 1)) y) = fun _ ↦ 0 :=
      funext fun y ↦ congrFun (iter_deriv_zero k) y
    rw [hdk_eq, hdk1_eq]
    exact ⟨memSpaceY_zero γ δ, memSpaceX_zero γ⟩
  · intro t ht x
    rw [hψ0_eq]
    exact satisfiesSelfSimilarGaugeNLS_selfSimilarNLS 1 0 ht.1 x
  · rw [hasNormalizedSmallTimeScatteringBound_iff]
    refine ⟨le_rfl, fun t _ ↦ ?_⟩
    have hzero : (fun x : ℝ ↦ pseudoConformalNLS 0 u t x - selfSimilarNLS 0 t x -
        normalizedScatteringTerm 1 0 (fun _ ↦ 0) t x) = 0 := funext fun x ↦ by
      rw [pseudoConformalNLS_zero, selfSimilarNLS_zero_param, normalizedScatteringTerm_def, hf0]
      simp
    rw [hzero, eLpNorm_zero]
    simp
  · refine ⟨hinit, ?_, ?_⟩
    · rw [hψ0, satisfiesHasimotoFrameSystem_iff, satisfiesHasimotoSpaceSystem_iff,
        satisfiesHasimotoTimeSystem_iff]
      refine ⟨⟨by simpa using hasDerivAt_const x T_init,
          by simpa using hasDerivAt_const x N_init⟩, ht.1.ne', ?_, ?_⟩
      · rw [deriv_const]; simpa using hasDerivAt_const t T_init
      · have hnr : normalTimeRHS 0 t 0 (deriv (fun _ : ℝ ↦ (0 : ℂ)) x) T_init N_init = 0 := by
          ext i; simp [normalTimeRHS_def, deriv_const]
        rw [hnr]
        exact hasDerivAt_const t N_init
    · rw [satisfiesSchrodingerMap_iff]
      have hdT : deriv (fun _ : ℝ ↦ T_init) = fun _ ↦ 0 := funext fun y ↦ deriv_const y T_init
      refine ⟨differentiableAt_const T_init, differentiableAt_const T_init, ?_, ?_⟩
      · rw [hdT]; exact differentiableAt_const (0 : Fin 3 → ℝ)
      · rw [hdT]; simp [deriv_const]
  · have hmod : (fun t ↦ modulatedNormal 0 t x (N t x)) = fun _ ↦ N_init := funext fun t ↦ by
      ext i; simp [N, modulatedNormal_apply, modulationPhase_def]
    refine ⟨hinit, tendsto_const_nhds, ?_, ?_⟩
    · rw [hmod]; exact tendsto_const_nhds
    rw [satisfiesTraceSystem_iff, hf0]
    refine ⟨hx, ?_, ?_⟩
    · rw [show traceTangentRHS 0 (fun _ ↦ 0) x N_init = 0 by ext i; simp [traceTangentRHS_def]]
      exact hasDerivAt_const x T_init
    · rw [show traceNormalRHS 0 (fun _ ↦ 0) x T_init = 0 by ext i; simp [traceNormalRHS_def]]
      exact hasDerivAt_const x N_init
  · rw [selfSimilarAsymptoticTangentPlus_zero, orientedColMatrix_mulVec_stdTangentVec]
    exact tendsto_const_nhds
  · rw [selfSimilarAsymptoticTangentMinus_zero, orientedColMatrix_mulVec_stdTangentVec]
    exact tendsto_const_nhds
  · rw [selfSimilarAsymptoticNormalPlus_zero, orientedColMatrix_mulVecComplex_stdNormal]
    exact tendsto_const_nhds
  · rw [selfSimilarAsymptoticNormalMinus_zero, orientedColMatrix_mulVecComplex_stdNormal]
    exact tendsto_const_nhds

/-- Unconditional realization under standard Lean axioms of the self-similar gauge NLS,
Hasimoto frame, Schrödinger map, $t \to 0^+$ trace, and rotated corner limit conditions for
**every** $a \in \mathbb{R}$ with $f_+ = 0$ and initial frame $(e_1, e_2 + i e_3)$. -/
theorem exists_selfSimilar_scattering_realization (γ δ a : ℝ) :
    ∃ (u : ℝ → ℝ → ℂ) (T : ℝ → ℝ → Fin 3 → ℝ) (N : ℝ → ℝ → Fin 3 → ℂ)
      (T₀ : ℝ → Fin 3 → ℝ) (tildeN₀ : ℝ → Fin 3 → ℂ) (R : Matrix (Fin 3) (Fin 3) ℝ) (C : ℝ),
      (∀ τ : ℝ, 1 ≤ τ → IsSobolevH3 (u τ)) ∧
      (∀ k : ℕ, k ≤ 3 →
        MemSpaceY γ δ (fun τ y ↦ (deriv^[k] (u τ)) y) ∧
          MemSpaceX γ (fun y ↦ (deriv^[k] (u 1)) y)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ,
        SatisfiesSelfSimilarGaugeNLS 1 a (pseudoConformalNLS a u) t x) ∧
      HasNormalizedSmallTimeScatteringBound 1 a C (fun _ ↦ 0) (pseudoConformalNLS a u) ∧
      T 1 0 = stdTangentVec ∧ N 1 0 = stdComplexOrthonormalPair ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ,
        IsOrientedOrthonormalFrame (T t x) (N t x) ∧
          SatisfiesHasimotoFrameSystem a (pseudoConformalNLS a u) T N t x ∧
          SatisfiesSchrodingerMap T t x) ∧
      (∀ x : ℝ, x ≠ 0 →
        IsOrientedOrthonormalFrame (T₀ x) (tildeN₀ x) ∧
          Tendsto (fun t ↦ T t x) (𝓝[>] 0) (𝓝 (T₀ x)) ∧
          Tendsto (fun t ↦ modulatedNormal a t x (N t x)) (𝓝[>] 0) (𝓝 (tildeN₀ x)) ∧
          SatisfiesTraceSystem a (spatialFourierTransform (fun _ ↦ 0)) T₀ tildeN₀ x) ∧
      R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Tendsto T₀ (𝓝[>] 0) (𝓝 (R.mulVec (selfSimilarAsymptoticTangentPlus a))) ∧
      Tendsto T₀ (𝓝[<] 0) (𝓝 (R.mulVec (selfSimilarAsymptoticTangentMinus a))) ∧
      Tendsto tildeN₀ (𝓝[>] 0) (𝓝 (mulVecComplex R (selfSimilarAsymptoticNormalPlus a))) ∧
      Tendsto tildeN₀ (𝓝[<] 0) (𝓝 (mulVecComplex R (selfSimilarAsymptoticNormalMinus a))) := by
  let u : ℝ → ℝ → ℂ := fun _ _ ↦ 0
  have hψ : pseudoConformalNLS a u = selfSimilarNLS a :=
    funext fun t ↦ funext (pseudoConformalNLS_zero a t)
  have hf0 : spatialFourierTransform (fun _ : ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := funext fun _ ↦ by
    rw [spatialFourierTransform_def]; simp
  refine ⟨u, selfSimilarFrameT a, selfSimilarFrameN a, selfSimilarFrameT a 0,
    selfSimilarModulatedTrace a, 1, 0, fun _ _ ↦ isSobolevH3_zero, fun k _ ↦ ?_, ?_, ?_,
    by rw [selfSimilarFrameT_of_pos a zero_lt_one 0]; simp [selfSimilarP_zero],
    by rw [selfSimilarFrameN_of_pos a zero_lt_one 0]; simp [selfSimilarQ_zero],
    fun t ht x ↦ ?_, fun x hx ↦ ?_, Submonoid.one_mem _, ?_, ?_, ?_, ?_⟩
  · have hdk_eq : (fun τ y ↦ (deriv^[k] (u τ)) y) = fun _ _ ↦ 0 :=
      funext fun _ ↦ funext fun y ↦ congrFun (iter_deriv_zero k) y
    have hdk1_eq : (fun y ↦ (deriv^[k] (u 1)) y) = fun _ ↦ 0 :=
      funext fun y ↦ congrFun (iter_deriv_zero k) y
    rw [hdk_eq, hdk1_eq]
    exact ⟨memSpaceY_zero γ δ, memSpaceX_zero γ⟩
  · intro t ht x
    rw [hψ]
    exact satisfiesSelfSimilarGaugeNLS_selfSimilarNLS 1 a ht.1 x
  · rw [hasNormalizedSmallTimeScatteringBound_iff]
    refine ⟨le_rfl, fun t _ ↦ ?_⟩
    have hzero : (fun x : ℝ ↦ pseudoConformalNLS a u t x - selfSimilarNLS a t x -
        normalizedScatteringTerm 1 a (fun _ ↦ 0) t x) = 0 := funext fun x ↦ by
      rw [pseudoConformalNLS_zero, sub_self, zero_sub, normalizedScatteringTerm_def, hf0]
      simp
    rw [hzero, eLpNorm_zero]
    simp
  · rw [hψ]
    exact ⟨isOrientedOrthonormalFrame_selfSimilarFrame a ht.1 x,
      satisfiesHasimotoFrameSystem_selfSimilarFrame a ht.1 x,
      satisfiesSchrodingerMap_selfSimilarFrame a ht.1 x⟩
  · refine ⟨?_, tendsto_selfSimilarFrameT_zero_right a hx,
      tendsto_modulatedNormal_selfSimilarFrameN_zero_right a hx, ?_⟩
    · rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
      · rw [selfSimilarFrameT_zero_of_neg a hx_neg, selfSimilarModulatedTrace_of_neg a hx_neg]
        exact isOrientedOrthonormalFrame_selfSimilarAsymptoticMinus a
      · rw [selfSimilarFrameT_zero_of_pos a hx_pos.le,
          selfSimilarModulatedTrace_of_nonneg a hx_pos.le]
        exact isOrientedOrthonormalFrame_selfSimilarAsymptoticPlus a
    · rw [hf0]
      exact satisfiesTraceSystem_selfSimilar a hx
  · rw [Matrix.one_mulVec]
    exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦ (selfSimilarFrameT_zero_of_pos a hx.le).symm)
  · rw [Matrix.one_mulVec]
    exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦ (selfSimilarFrameT_zero_of_neg a hx).symm)
  · rw [mulVecComplex_one]
    exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦
        (selfSimilarModulatedTrace_of_nonneg a hx.le).symm)
  · rw [mulVecComplex_one]
    exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦ (selfSimilarModulatedTrace_of_neg a hx).symm)

/-- Sharpness counterexample (under standard Lean axioms) for orthogonal invariance of Euclidean
corner jump norms: there exists an invertible matrix
$R \in \mathrm{GL}_3(\mathbb{R}) \setminus \mathrm{O}(3)$ failing to preserve Euclidean jump norms
on every distinct pair of vectors. -/
theorem exists_not_mem_orthogonalGroup_norm_ne :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      R.det ≠ 0 ∧ R ∉ Matrix.orthogonalGroup (Fin 3) ℝ ∧
        ∀ u v : Fin 3 → ℝ, u ≠ v →
          ‖WithLp.toLp 2 (R.mulVec u - R.mulVec v)‖ ≠ ‖WithLp.toLp 2 (u - v)‖ := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
  refine ⟨R, ?_, ?_, fun u v huv ↦ ?_⟩
  · simp [R]
  · intro hR
    have h00 := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR) 0) 0
    simp [R, Matrix.mul_apply, Matrix.one_apply] at h00
    norm_num at h00
  · rw [← Matrix.mulVec_sub]
    have hmul : R.mulVec (u - v) = (2 : ℝ) • (u - v) := by
      ext i; simp [R, Matrix.smul_mulVec]
    rw [hmul]
    change ‖(2 : ℝ) • WithLp.toLp 2 (u - v)‖ ≠ ‖WithLp.toLp 2 (u - v)‖
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    have hpos : 0 < ‖WithLp.toLp 2 (u - v)‖ :=
      norm_pos_iff.mpr fun h0 ↦ huv (sub_eq_zero.mp (congrArg WithLp.ofLp h0))
    linarith

/-- Sharpness counterexample (under standard Lean axioms): the nonzero constant function
$x \mapsto 1$ fails `IsSobolevH1` (having infinite $L^2(\mathbb{R})$ energy). -/
theorem not_isSobolevH1_const_one : ¬IsSobolevH1 (fun _ : ℝ ↦ (1 : ℂ)) := by
  intro h
  have hmem := (memLp_const_iff (p := (2 : ENNReal)) (μ := (volume : Measure ℝ))
    (c := (1 : ℂ)) (by norm_num) (by norm_num)).mp h.memLp
  rcases hmem with hzero | htop
  · exact one_ne_zero hzero
  · rw [Real.volume_univ] at htop; exact lt_irrefl ⊤ htop

/-- Sharpness counterexample (under standard Lean axioms): the nonzero constant function
$x \mapsto 1$ lies outside the Banica–Vega weighted Sobolev space $H^{4,2}(\mathbb{R})$. -/
theorem not_isWeightedSobolevH4_const_one : ¬IsWeightedSobolevH4 (fun _ : ℝ ↦ (1 : ℂ)) := by
  intro h
  rw [isWeightedSobolevH4_iff] at h
  exact not_isSobolevH1_const_one h.1.isSobolevH1

/-! ### 4. Unconditional Standard Lean axioms $H^1(\mathbb{R})$ $L^2$-Plancherel Identities -/

section UnconditionalPlancherelH1

open SchwartzMap
open scoped ContDiff ComplexInnerProductSpace FourierTransform Real

/-- Almost-everywhere strong measurability of `pdeFourierL2 F` for any `F : Lp ℂ 2 volume`. -/
theorem aestronglyMeasurable_pdeFourierL2 (F : Lp ℂ 2 (volume : Measure ℝ)) :
    AEStronglyMeasurable (pdeFourierL2 F) volume :=
  (Lp.aestronglyMeasurable (𝓕 F)).comp_quasiMeasurePreserving quasiMeasurePreserving_div_two_pi

/-- Unconditional $L^2(\mathbb{R})$ integrability of
$\xi \mapsto \|\widehat{f}^{\mathrm{PDE}}(\xi)\|^2$ for any $f \in L^2(\mathbb{R})$. -/
theorem integrable_norm_pdeFourierL2_sq {f : ℝ → ℂ} (hf_lp : MemLp f 2 volume) :
    Integrable (fun ξ : ℝ ↦ ‖pdeFourierL2 (hf_lp.toLp f) ξ‖ ^ 2) := by
  let G₂ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hf_lp.toLp f)
  have hG₂_sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G₂)).mp (Lp.memLp G₂)
  exact hG₂_sq.comp_div Real.two_pi_pos.ne'

/-- Unconditional Plancherel $L^2(\mathbb{R})$ identity
$\int \|\widehat{f}^{\mathrm{PDE}}(\xi)\|^2\,d\xi = 2\pi \int \|f(x)\|^2\,dx$ for any
$f \in L^2(\mathbb{R})$ (without assuming $f \in L^1(\mathbb{R})$). -/
theorem integral_norm_pdeFourierL2_sq {f : ℝ → ℂ} (hf_lp : MemLp f 2 volume) :
    ∫ ξ : ℝ, ‖pdeFourierL2 (hf_lp.toLp f) ξ‖ ^ 2 = 2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let F₂ : Lp ℂ 2 (volume : Measure ℝ) := hf_lp.toLp f
  let G₂ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 F₂
  have hplanch_inner : Complex.re ⟪G₂, G₂⟫ = Complex.re ⟪F₂, F₂⟫ :=
    congrArg Complex.re (Lp.inner_fourier_eq F₂ F₂)
  have hinner_eq : ∀ H : Lp ℂ 2 (volume : Measure ℝ),
      Complex.re ⟪H, H⟫ = ∫ x : ℝ, ‖(H : ℝ → ℂ) x‖ ^ 2 := fun H ↦ by
    rw [L2.inner_def]
    have hH_int : Integrable (fun a : ℝ ↦ ‖(H : ℝ → ℂ) a‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable H)).mp (Lp.memLp H)
    have hfun : (fun a : ℝ ↦ (⟪(H : ℝ → ℂ) a, (H : ℝ → ℂ) a⟫ : ℂ)) =
        fun a : ℝ ↦ Complex.ofRealCLM (‖(H : ℝ → ℂ) a‖ ^ 2) := by
      ext a; rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hfun, Complex.ofRealCLM.integral_comp_comm hH_int, Complex.ofRealCLM_apply,
      Complex.ofReal_re]
  rw [hinner_eq G₂, hinner_eq F₂] at hplanch_inner
  have hf_eq : ∫ x : ℝ, ‖(F₂ : ℝ → ℂ) x‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 :=
    integral_congr_ae (hf_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  simp_rw [pdeFourierL2_def]
  rw [Measure.integral_comp_div (fun η : ℝ ↦ ‖(G₂ : ℝ → ℂ) η‖ ^ 2) (2 * π), smul_eq_mul,
    abs_of_pos Real.two_pi_pos, hplanch_inner, hf_eq]

private lemma fourier_toLp_deriv_ae_eq {f : ℝ → ℂ} (hf : IsSobolevH1 f) :
    ((𝓕 (hf.memLp_deriv.toLp (deriv f)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun η : ℝ ↦ (2 * Real.pi * I * (η : ℂ)) *
        ((𝓕 (hf.memLp.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) η := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := hf.memLp.toLp f
  let F' : Lp ℂ 2 (volume : Measure ℝ) := hf.memLp_deriv.toLp (deriv f)
  let G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 F
  let G' : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 F'
  have hloc : LocallyIntegrable ((G' : ℝ → ℂ) -
      fun η : ℝ ↦ (2 * Real.pi * I * (η : ℂ)) * (G : ℝ → ℂ) η) volume := by
    refine ((Lp.memLp G').locallyIntegrable one_le_two).sub ?_
    have hcont : Continuous (fun η : ℝ ↦ (2 * Real.pi * I * (η : ℂ))) := by fun_prop
    exact ((Lp.memLp G).locallyIntegrable one_le_two).continuous_smul hcont
  suffices hzero : (G' : ℝ → ℂ) -
      (fun η : ℝ ↦ (2 * Real.pi * I * (η : ℂ)) * (G : ℝ → ℂ) η) =ᵐ[volume] 0 from
    hzero.mono fun η hη ↦ sub_eq_zero.mp hη
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg_smooth hg_cpt ↦ ?_
  let φ : 𝓢(ℝ, ℂ) := (hg_cpt.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (by fun_prop)
  let w : ℝ → ℝ := fun η ↦ inner ℝ η (1 : ℝ)
  have hw_tg : Function.HasTemperateGrowth w := by
    have : w = fun η : ℝ ↦ η := funext fun η ↦ by simp [w]
    rw [this]; exact Function.HasTemperateGrowth.id
  let ψ : 𝓢(ℝ, ℂ) := (2 * Real.pi * I) • (SchwartzMap.smulLeftCLM ℂ w φ)
  have hφ_apply : ∀ η : ℝ, φ η = (g η : ℂ) := fun _ ↦ rfl
  have hψ_apply : ∀ η : ℝ, ψ η = (2 * Real.pi * I * (η : ℂ)) * (g η : ℂ) := fun η ↦ by
    change (2 * Real.pi * I) • ((SchwartzMap.smulLeftCLM ℂ w φ) η) = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hw_tg φ η, hφ_apply]
    simp [w, Complex.real_smul]; ring
  have hG'_int : ∫ η : ℝ, φ η • (G' : ℝ → ℂ) η = ∫ x : ℝ, (𝓕 φ) x • deriv f x := by
    rw [← Lp.toTemperedDistribution_apply G' φ,
      (Lp.fourier_toTemperedDistribution_eq F').symm, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply F' (𝓕 φ)]
    exact integral_congr_ae (hf.memLp_deriv.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hG_int : ∫ η : ℝ, ψ η • (G : ℝ → ℂ) η = ∫ x : ℝ, (𝓕 ψ) x • f x := by
    rw [← Lp.toTemperedDistribution_apply G ψ,
      (Lp.fourier_toTemperedDistribution_eq F).symm, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply F (𝓕 ψ)]
    exact integral_congr_ae (hf.memLp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hFψ_eq : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (𝓕 φ) y) (-(𝓕 ψ) x) x := fun x ↦ by
    have hline := congr_fun (congrArg DFunLike.coe (SchwartzMap.lineDerivOp_fourier_eq φ (1 : ℝ))) x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv] at hline
    have hneg : 𝓕 (-(2 * Real.pi * I) • (SchwartzMap.smulLeftCLM ℂ w φ)) = -(𝓕 ψ) := by
      change (SchwartzMap.fourierTransformCLM ℂ)
        (-(2 * Real.pi * I) • (SchwartzMap.smulLeftCLM ℂ w φ)) = _
      rw [neg_smul, map_neg]; rfl
    rw [hneg] at hline
    exact ((𝓕 φ).differentiableAt (x := x)).hasFDerivAt.hasDerivAt.congr_deriv hline
  have hprod_deriv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ (𝓕 φ) y * f y) (-(𝓕 ψ) x * f x + (𝓕 φ) x * deriv f x) x :=
    fun x ↦ (hFψ_eq x).mul (hf.hasDerivAt_deriv x)
  have hprod_int : Integrable (fun x : ℝ ↦ (𝓕 φ) x * f x) volume :=
    ((𝓕 φ).memLp 2 volume).integrable_mul hf.memLp
  have hterm1_int : Integrable (fun x : ℝ ↦ -(𝓕 ψ) x * f x) volume :=
    (((𝓕 ψ).memLp 2 volume).integrable_mul hf.memLp).neg.congr (ae_of_all _ fun x ↦ by simp)
  have hterm2_int : Integrable (fun x : ℝ ↦ (𝓕 φ) x * deriv f x) volume :=
    ((𝓕 φ).memLp 2 volume).integrable_mul hf.memLp_deriv
  have hibp : ∫ x : ℝ, (-(𝓕 ψ) x * f x + (𝓕 φ) x * deriv f x) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hprod_deriv (hterm1_int.add hterm2_int) hprod_int
  have hneg_eq : ∫ a : ℝ, -(𝓕 ψ) a * f a = -(∫ a : ℝ, (𝓕 ψ) a * f a) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [integral_add hterm1_int hterm2_int, hneg_eq] at hibp
  have hint1 : Integrable (fun η : ℝ ↦ φ η • (G' : ℝ → ℂ) η) volume :=
    (((Lp.memLp G').locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      hg_smooth.continuous hg_cpt).congr
      (ae_of_all _ fun η ↦ by simp [hφ_apply, Complex.real_smul])
  have hint2 : Integrable (fun η : ℝ ↦ ψ η • (G : ℝ → ℂ) η) volume := by
    have hψ_cpt : HasCompactSupport (fun η : ℝ ↦ (2 * Real.pi * I * (η : ℂ)) * (g η : ℂ)) :=
      (hg_cpt.comp_left (g := Complex.ofRealCLM) rfl).mul_left
    have hψ_cont : Continuous (fun η : ℝ ↦ (2 * Real.pi * I * (η : ℂ)) * (g η : ℂ)) := by
      have hg_cont := hg_smooth.continuous
      fun_prop
    exact (((Lp.memLp G).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      hψ_cont hψ_cpt).congr (ae_of_all _ fun η ↦ by simp [hψ_apply])
  have hsub_int : ∫ η : ℝ, g η • ((G' : ℝ → ℂ) η - (2 * Real.pi * I * (η : ℂ)) * (G : ℝ → ℂ) η) =
      (∫ η : ℝ, φ η • (G' : ℝ → ℂ) η) - ∫ η : ℝ, ψ η • (G : ℝ → ℂ) η := by
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    simp only [hφ_apply, hψ_apply, smul_eq_mul, Complex.real_smul]; ring
  rw [Pi.sub_def, hsub_int, hG'_int, hG_int]
  simp only [smul_eq_mul] at hibp ⊢
  linear_combination hibp

/-- Unconditional $L^2$-Plancherel differentiation-to-multiplication law
$\widehat{f'}^{\mathrm{PDE}}(\xi) = i \xi \widehat{f}^{\mathrm{PDE}}(\xi)$ almost everywhere on
$\mathbb{R}$ for every $f \in H^1(\mathbb{R})$ (without assuming $f, f' \in L^1(\mathbb{R})$). -/
theorem pdeFourierL2_deriv_ae_eq {f : ℝ → ℂ} (hf : IsSobolevH1 f) :
    pdeFourierL2 (hf.memLp_deriv.toLp (deriv f)) =ᵐ[volume]
      fun ξ : ℝ ↦ Complex.I * (ξ : ℂ) * pdeFourierL2 (hf.memLp.toLp f) ξ := by
  refine (quasiMeasurePreserving_div_two_pi.ae_eq_comp (fourier_toLp_deriv_ae_eq hf)).mono ?_
  intro ξ hξ
  dsimp only [Function.comp_def] at hξ ⊢
  rw [pdeFourierL2_def, pdeFourierL2_def, hξ]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Unconditional integrability of the weighted $H^1$ Fourier energy
$(1 + \xi^2)\|\widehat{f}^{\mathrm{PDE}}(\xi)\|^2$ for every $f \in H^1(\mathbb{R})$. -/
theorem integrable_one_add_sq_mul_norm_pdeFourierL2_sq {f : ℝ → ℂ} (hf : IsSobolevH1 f) :
    Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2) * ‖pdeFourierL2 (hf.memLp.toLp f) ξ‖ ^ 2) := by
  refine ((integrable_norm_pdeFourierL2_sq hf.memLp).add
    (integrable_norm_pdeFourierL2_sq hf.memLp_deriv)).congr ?_
  filter_upwards [pdeFourierL2_deriv_ae_eq hf] with ξ hξ
  dsimp only [Pi.add_apply]
  rw [hξ, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- Unconditional Plancherel weighted $H^1$ Fourier identity
$\int_{\mathbb{R}} (1 + \xi^2)\|\widehat{f}^{\mathrm{PDE}}(\xi)\|^2\,d\xi =
2\pi (\int \|f\|^2 + \int \|f'\|^2)$ for every $f \in H^1(\mathbb{R})$. -/
theorem integral_one_add_sq_mul_norm_pdeFourierL2_sq {f : ℝ → ℂ} (hf : IsSobolevH1 f) :
    ∫ ξ : ℝ, (1 + ξ ^ 2) * ‖pdeFourierL2 (hf.memLp.toLp f) ξ‖ ^ 2 =
      2 * Real.pi * ((∫ x : ℝ, ‖f x‖ ^ 2) + ∫ x : ℝ, ‖deriv f x‖ ^ 2) := by
  have h1 := integrable_norm_pdeFourierL2_sq hf.memLp
  have h2 := integrable_norm_pdeFourierL2_sq hf.memLp_deriv
  have hae : (fun ξ : ℝ ↦ (1 + ξ ^ 2) * ‖pdeFourierL2 (hf.memLp.toLp f) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ ↦ ‖pdeFourierL2 (hf.memLp.toLp f) ξ‖ ^ 2 +
        ‖pdeFourierL2 (hf.memLp_deriv.toLp (deriv f)) ξ‖ ^ 2 := by
    filter_upwards [pdeFourierL2_deriv_ae_eq hf] with ξ hξ
    rw [hξ, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  rw [integral_congr_ae hae, integral_add h1 h2, integral_norm_pdeFourierL2_sq hf.memLp,
    integral_norm_pdeFourierL2_sq hf.memLp_deriv, mul_add]

/-- Unconditional rescaled $L^1(\mathbb{R})$ integrability of
$x \mapsto \|\widehat{f}^{\mathrm{PDE}}(x / 2)\|$ for every $f \in H^1(\mathbb{R})$. -/
theorem integrable_norm_pdeFourierL2_div_two {f : ℝ → ℂ} (hf : IsSobolevH1 f) :
    Integrable (fun x : ℝ ↦ ‖pdeFourierL2 (hf.memLp.toLp f) (x / 2)‖) :=
  (integrable_comp_div_two_of_integrable_one_add_sq_mul_norm_sq
    (aestronglyMeasurable_pdeFourierL2 (hf.memLp.toLp f))
    (integrable_one_add_sq_mul_norm_pdeFourierL2_sq hf)).norm

/-- Unconditional weighted Cauchy–Schwarz Plancherel bound
$\int_{\mathbb{R}} \|\widehat{f}^{\mathrm{PDE}}(x / 2)\|\,dx \le
2\sqrt{2}\,\pi \sqrt{\int \|f\|^2 + \int \|f'\|^2}$ for every $f \in H^1(\mathbb{R})$. -/
theorem integral_norm_pdeFourierL2_div_two_le {f : ℝ → ℂ} (hf : IsSobolevH1 f) :
    ∫ x : ℝ, ‖pdeFourierL2 (hf.memLp.toLp f) (x / 2)‖ ≤
      2 * Real.sqrt 2 * Real.pi *
        Real.sqrt ((∫ x : ℝ, ‖f x‖ ^ 2) + ∫ x : ℝ, ‖deriv f x‖ ^ 2) := by
  have hcs := integral_norm_comp_div_two_le
    (aestronglyMeasurable_pdeFourierL2 (hf.memLp.toLp f))
    (integrable_one_add_sq_mul_norm_pdeFourierL2_sq hf)
  rw [integral_one_add_sq_mul_norm_pdeFourierL2_sq hf,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_mul zero_le_two] at hcs
  refine hcs.trans_eq ?_
  linear_combination 2 * Real.sqrt 2 *
    Real.sqrt ((∫ x : ℝ, ‖f x‖ ^ 2) + ∫ x : ℝ, ‖deriv f x‖ ^ 2) *
    Real.mul_self_sqrt Real.pi_pos.le

end UnconditionalPlancherelH1

end VortexFilament

end
