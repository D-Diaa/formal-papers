/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Cdf.SublevelLimit
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Profile Likelihood, Orthogonalized Effective Scores, and Likelihood Pivots

This module develops the calculus, second-order moment geometry, and finite-sample resampling
properties of partitioned log-likelihoods $\ell(\psi, \lambda)$ for a scalar interest parameter
$\psi \in \mathbb{R}$ and nuisance parameter $\lambda$:

1. **Partitioned scores, profile likelihood, and the envelope theorem**: `profileLogLik`,
   `interestScore`, `nuisanceScore`, `scalarNuisanceScore`, `profileScore`, `profileObsInfo`, the
   normed-space and scalar envelope theorems (`hasDerivAt_profileLogLik`, `deriv_profileLogLik`),
   and a smooth quadratic sharpness counterexample (`exists_deriv_profileLogLik_ne_profileScore`).
2. **Schur-complement partial Fisher information and effective scores**: `partialFisherInfo`,
   `scalarPartialInfo`, `effectiveInterestScore`, `scalarEffectiveScore`, separable diagonal
   $q$-stratum additivity, zero mean, nuisance-score covariance orthogonality, and
   $\mathrm{Var}(U_{\psi|\lambda}) = i_{\psi\psi\cdot\lambda} \ge 0$ in scalar, independent-stratum,
   and symmetric nonsingular Euclidean settings.
3. **Likelihood pivots, Monte Carlo bootstrap $p$-values, and PIT uniformity**:
   `signedLikelihoodRoot`, `profileScoreStat`, `profileWaldStat`, `bootstrapPValue`, the deviance
   square identity, exact coincidence $R = S = T = (\hat{\psi} - \psi)\sqrt{c}$ on quadratic
   profile log-likelihoods, Monte Carlo unbiasedness (`integral_bootstrapPValue_pi`), and exact
   probability-integral-transform uniformity (`measureReal_sublevelCdf_le`).

## Main declarations

* `PaperLib.ProbabilityTheory.profileLogLik`, `PaperLib.ProbabilityTheory.interestScore`,
  `PaperLib.ProbabilityTheory.nuisanceScore`, `PaperLib.ProbabilityTheory.scalarNuisanceScore`,
  `PaperLib.ProbabilityTheory.profileScore`, `PaperLib.ProbabilityTheory.profileObsInfo`,
  `PaperLib.ProbabilityTheory.hasDerivAt_profileLogLik`,
  `PaperLib.ProbabilityTheory.deriv_profileLogLik`,
  `PaperLib.ProbabilityTheory.hasDerivAt_profileLogLik_scalar`,
  `PaperLib.ProbabilityTheory.deriv_profileLogLik_scalar`,
  `PaperLib.ProbabilityTheory.exists_deriv_profileLogLik_ne_profileScore`.
* `PaperLib.ProbabilityTheory.partialFisherInfo`, `PaperLib.ProbabilityTheory.scalarPartialInfo`,
  `PaperLib.ProbabilityTheory.effectiveInterestScore`,
  `PaperLib.ProbabilityTheory.scalarEffectiveScore`,
  `PaperLib.ProbabilityTheory.partialFisherInfo_diagonal`,
  `PaperLib.ProbabilityTheory.effectiveInterestScore_diagonal`,
  `PaperLib.ProbabilityTheory.integral_scalarEffectiveScore_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_effectiveInterestScore_eq_zero`,
  `PaperLib.ProbabilityTheory.covariance_scalarEffectiveScore_eq_zero`,
  `PaperLib.ProbabilityTheory.variance_scalarEffectiveScore`,
  `PaperLib.ProbabilityTheory.scalarPartialInfo_nonneg`,
  `PaperLib.ProbabilityTheory.variance_sum_scalarEffectiveScore_of_pairwise_indepFun`,
  `PaperLib.ProbabilityTheory.variance_sum_scalarEffectiveScore_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.covariance_effectiveInterestScore_eq_zero`,
  `PaperLib.ProbabilityTheory.variance_effectiveInterestScore`,
  `PaperLib.ProbabilityTheory.partialFisherInfo_nonneg`.
* `PaperLib.ProbabilityTheory.signedLikelihoodRoot`,
  `PaperLib.ProbabilityTheory.profileScoreStat`,
  `PaperLib.ProbabilityTheory.profileWaldStat`, `PaperLib.ProbabilityTheory.bootstrapPValue`,
  `PaperLib.ProbabilityTheory.signedLikelihoodRoot_sq`,
  `PaperLib.ProbabilityTheory.quadratic_profile_pivots_eq`,
  `PaperLib.ProbabilityTheory.quadratic_partitioned_profile_pivots_eq`,
  `PaperLib.ProbabilityTheory.integral_bootstrapPValue_pi`,
  `PaperLib.ProbabilityTheory.measureReal_sublevelCdf_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Partitioned Log-Likelihood, Partial Scores, Profile Score, and Envelope Theorem -/

section ProfileLogLik

variable {Λ : Type*}

/-- The **profile log-likelihood** $\ell_p(\psi) = \ell(\psi, \hat{\lambda}(\psi))$ obtained by
substituting a nuisance parameter map `lamHat : ℝ → Λ` into `l : ℝ → Λ → ℝ`. -/
def profileLogLik (l : ℝ → Λ → ℝ) (lamHat : ℝ → Λ) (ψ : ℝ) : ℝ := l ψ (lamHat ψ)

theorem profileLogLik_def (l : ℝ → Λ → ℝ) (lamHat : ℝ → Λ) :
    profileLogLik l lamHat = fun ψ ↦ l ψ (lamHat ψ) := by rfl

@[simp, grind =] theorem profileLogLik_apply (l : ℝ → Λ → ℝ) (lamHat : ℝ → Λ) (ψ : ℝ) :
    profileLogLik l lamHat ψ = l ψ (lamHat ψ) := by rfl

/-- The **partial interest score** $U_\psi(\psi, \lambda) = \frac{\partial}{\partial \psi}
\ell(\psi, \lambda)$ with respect to the scalar parameter of interest $\psi \in \mathbb{R}$. -/
def interestScore (l : ℝ → Λ → ℝ) (ψ : ℝ) (lam : Λ) : ℝ := deriv (fun p ↦ l p lam) ψ

theorem interestScore_def (l : ℝ → Λ → ℝ) (ψ : ℝ) :
    interestScore l ψ = fun lam ↦ deriv (fun p ↦ l p lam) ψ := by rfl

@[simp, grind =] theorem interestScore_apply (l : ℝ → Λ → ℝ) (ψ : ℝ) (lam : Λ) :
    interestScore l ψ lam = deriv (fun p ↦ l p lam) ψ := by rfl

/-- The **profile score** $U_p(\psi) = U_\psi(\psi, \hat{\lambda}(\psi))$ obtained by evaluating the
partial interest score along the nuisance curve `lamHat : ℝ → Λ`. -/
def profileScore (l : ℝ → Λ → ℝ) (lamHat : ℝ → Λ) (ψ : ℝ) : ℝ := interestScore l ψ (lamHat ψ)

theorem profileScore_def (l : ℝ → Λ → ℝ) (lamHat : ℝ → Λ) :
    profileScore l lamHat = fun ψ ↦ interestScore l ψ (lamHat ψ) := by rfl

@[simp, grind =] theorem profileScore_apply (l : ℝ → Λ → ℝ) (lamHat : ℝ → Λ) (ψ : ℝ) :
    profileScore l lamHat ψ = interestScore l ψ (lamHat ψ) := by rfl

/-- The **profile observed information** $j_p(\psi) = -\frac{d}{d\psi} U_p(\psi)$. -/
def profileObsInfo (l : ℝ → Λ → ℝ) (lamHat : ℝ → Λ) (ψ : ℝ) : ℝ := -deriv (profileScore l lamHat) ψ

theorem profileObsInfo_def (l : ℝ → Λ → ℝ) (lamHat : ℝ → Λ) :
    profileObsInfo l lamHat = fun ψ ↦ -deriv (profileScore l lamHat) ψ := by rfl

@[simp, grind =] theorem profileObsInfo_apply (l : ℝ → Λ → ℝ) (lamHat : ℝ → Λ) (ψ : ℝ) :
    profileObsInfo l lamHat ψ = -deriv (profileScore l lamHat) ψ := by rfl

end ProfileLogLik

section ScoresAndEnvelope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **nuisance score** $U_\lambda(\psi, \lambda) = D_\lambda \ell(\psi, \lambda) \in E
\to_L \mathbb{R}$, defined as the Fréchet derivative of $\lambda \mapsto \ell(\psi, \lambda)$. -/
def nuisanceScore (l : ℝ → E → ℝ) (ψ : ℝ) (lam : E) : E →L[ℝ] ℝ := fderiv ℝ (l ψ) lam

theorem nuisanceScore_def (l : ℝ → E → ℝ) (ψ : ℝ) (lam : E) :
    nuisanceScore l ψ lam = fderiv ℝ (l ψ) lam := by rfl

@[simp, grind =] theorem nuisanceScore_apply (l : ℝ → E → ℝ) (ψ : ℝ) (lam v : E) :
    nuisanceScore l ψ lam v = fderiv ℝ (l ψ) lam v := by rfl

/-- The **scalar nuisance score** $u_\lambda(\psi, \lambda) = \frac{\partial}{\partial \lambda}
\ell(\psi, \lambda)$ for a scalar nuisance parameter $\lambda \in \mathbb{R}$. -/
def scalarNuisanceScore (l : ℝ → ℝ → ℝ) (ψ lam : ℝ) : ℝ := deriv (l ψ) lam

theorem scalarNuisanceScore_def (l : ℝ → ℝ → ℝ) (ψ : ℝ) :
    scalarNuisanceScore l ψ = fun lam ↦ deriv (l ψ) lam := by rfl

@[simp, grind =] theorem scalarNuisanceScore_apply (l : ℝ → ℝ → ℝ) (ψ lam : ℝ) :
    scalarNuisanceScore l ψ lam = deriv (l ψ) lam := by rfl

/-- Evaluating `nuisanceScore l ψ lam : ℝ →L[ℝ] ℝ` at `1` recovers `scalarNuisanceScore`. -/
theorem scalarNuisanceScore_eq_nuisanceScore_one (l : ℝ → ℝ → ℝ) (ψ lam : ℝ) :
    scalarNuisanceScore l ψ lam = nuisanceScore l ψ lam 1 := by
  rw [scalarNuisanceScore_apply, nuisanceScore_apply, deriv]

/-- On a scalar nuisance parameter, `nuisanceScore l ψ lam` acts on `u : ℝ` as multiplication by
`scalarNuisanceScore l ψ lam`. -/
theorem nuisanceScore_real_apply (l : ℝ → ℝ → ℝ) (ψ lam u : ℝ) :
    nuisanceScore l ψ lam u = u * scalarNuisanceScore l ψ lam := by
  rw [scalarNuisanceScore_eq_nuisanceScore_one]
  simpa only [smul_eq_mul, mul_one] using (nuisanceScore l ψ lam).map_smul_of_tower u (1 : ℝ)

/-- On a scalar nuisance parameter, the Fréchet nuisance score vanishes if and only if the scalar
nuisance score vanishes. -/
theorem nuisanceScore_eq_zero_iff_scalarNuisanceScore_eq_zero {l : ℝ → ℝ → ℝ} {ψ lam : ℝ} :
    nuisanceScore l ψ lam = 0 ↔ scalarNuisanceScore l ψ lam = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun u ↦ ?_⟩
  · rw [scalarNuisanceScore_eq_nuisanceScore_one, h, zero_apply]
  · rw [nuisanceScore_real_apply, h, mul_zero, zero_apply]

/-- **Envelope theorem for profile log-likelihoods (`HasDerivAt` form)**: if `(ψ', lam') ↦
l ψ' lam'` is Fréchet differentiable at `(ψ, lamHat ψ)`, `lamHat` is differentiable at `ψ`, and the
nuisance score vanishes at `(ψ, lamHat ψ)`, then `profileLogLik l lamHat` has derivative
`profileScore l lamHat ψ` at `ψ`. -/
theorem hasDerivAt_profileLogLik {l : ℝ → E → ℝ} {lamHat : ℝ → E} {ψ : ℝ}
    (hDiff : DifferentiableAt ℝ (Function.uncurry l) (ψ, lamHat ψ))
    (hLam : DifferentiableAt ℝ lamHat ψ) (hOrth : nuisanceScore l ψ (lamHat ψ) = 0) :
    HasDerivAt (profileLogLik l lamHat) (profileScore l lamHat ψ) ψ := by
  let L : ℝ × E →L[ℝ] ℝ := fderiv ℝ (Function.uncurry l) (ψ, lamHat ψ)
  have hf : HasFDerivAt (Function.uncurry l) L (ψ, lamHat ψ) := hDiff.hasFDerivAt
  have h_psi : HasDerivAt (fun p ↦ l p (lamHat ψ)) (L (1, 0)) ψ :=
    hf.comp_hasDerivAt_of_eq ψ
      (HasDerivAt.prodMk (hasDerivAt_id' ψ) (hasDerivAt_const ψ (lamHat ψ))) rfl
  have h_lam : HasFDerivAt (l ψ) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) (lamHat ψ) :=
    hf.comp (lamHat ψ) ((hasFDerivAt_const ψ (lamHat ψ)).prodMk (hasFDerivAt_id (lamHat ψ)))
  have hL_inr : L.comp (ContinuousLinearMap.inr ℝ ℝ E) = 0 := by
    rw [← h_lam.fderiv, ← nuisanceScore_def, hOrth]
  have hL_zero : L (0, deriv lamHat ψ) = 0 := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, zero_apply] using
      DFunLike.congr_fun hL_inr (deriv lamHat ψ)
  have h_tot : HasDerivAt (profileLogLik l lamHat) (L (1, deriv lamHat ψ)) ψ :=
    hf.comp_hasDerivAt_of_eq ψ (HasDerivAt.prodMk (hasDerivAt_id' ψ) hLam.hasDerivAt) rfl
  have h_eq : L (1, deriv lamHat ψ) = profileScore l lamHat ψ := by
    rw [show ((1 : ℝ), deriv lamHat ψ) = (1, 0) + (0, deriv lamHat ψ) by simp,
      L.map_add, hL_zero, add_zero, profileScore_apply, interestScore_apply, h_psi.deriv]
  rwa [h_eq] at h_tot

/-- **Envelope theorem for profile log-likelihoods (`deriv` form)**: under joint differentiability
at `(ψ, lamHat ψ)`, differentiability of `lamHat` at `ψ`, and `nuisanceScore l ψ (lamHat ψ) = 0`,
`deriv (profileLogLik l lamHat) ψ = profileScore l lamHat ψ`. -/
theorem deriv_profileLogLik {l : ℝ → E → ℝ} {lamHat : ℝ → E} {ψ : ℝ}
    (hDiff : DifferentiableAt ℝ (Function.uncurry l) (ψ, lamHat ψ))
    (hLam : DifferentiableAt ℝ lamHat ψ) (hOrth : nuisanceScore l ψ (lamHat ψ) = 0) :
    deriv (profileLogLik l lamHat) ψ = profileScore l lamHat ψ :=
  (hasDerivAt_profileLogLik hDiff hLam hOrth).deriv

/-- Scalar-nuisance specialization of `PaperLib.ProbabilityTheory.hasDerivAt_profileLogLik`. -/
theorem hasDerivAt_profileLogLik_scalar {l : ℝ → ℝ → ℝ} {lamHat : ℝ → ℝ} {ψ : ℝ}
    (hDiff : DifferentiableAt ℝ (Function.uncurry l) (ψ, lamHat ψ))
    (hLam : DifferentiableAt ℝ lamHat ψ) (hOrth : scalarNuisanceScore l ψ (lamHat ψ) = 0) :
    HasDerivAt (profileLogLik l lamHat) (profileScore l lamHat ψ) ψ :=
  hasDerivAt_profileLogLik hDiff hLam
    (nuisanceScore_eq_zero_iff_scalarNuisanceScore_eq_zero.mpr hOrth)

/-- Scalar-nuisance specialization of `PaperLib.ProbabilityTheory.deriv_profileLogLik`. -/
theorem deriv_profileLogLik_scalar {l : ℝ → ℝ → ℝ} {lamHat : ℝ → ℝ} {ψ : ℝ}
    (hDiff : DifferentiableAt ℝ (Function.uncurry l) (ψ, lamHat ψ))
    (hLam : DifferentiableAt ℝ lamHat ψ) (hOrth : scalarNuisanceScore l ψ (lamHat ψ) = 0) :
    deriv (profileLogLik l lamHat) ψ = profileScore l lamHat ψ :=
  (hasDerivAt_profileLogLik_scalar hDiff hLam hOrth).deriv

/-- **Sharpness of nuisance-score stationarity in the envelope theorem**: there exist a smooth
quadratic log-likelihood `l : ℝ → ℝ → ℝ`, a smooth nuisance curve `lamHat : ℝ → ℝ`, and `ψ : ℝ`
with `scalarNuisanceScore l ψ (lamHat ψ) ≠ 0` such that
`deriv (profileLogLik l lamHat) ψ ≠ profileScore l lamHat ψ`. -/
theorem exists_deriv_profileLogLik_ne_profileScore :
    ∃ (l : ℝ → ℝ → ℝ) (lamHat : ℝ → ℝ) (ψ : ℝ),
      Differentiable ℝ (Function.uncurry l) ∧ Differentiable ℝ lamHat ∧
      scalarNuisanceScore l ψ (lamHat ψ) ≠ 0 ∧
      deriv (profileLogLik l lamHat) ψ ≠ profileScore l lamHat ψ := by
  let l : ℝ → ℝ → ℝ := fun p lam ↦ -(p ^ 2 + lam ^ 2) / 2
  let lamHat : ℝ → ℝ := fun p ↦ p
  refine ⟨l, lamHat, 1, ?_, differentiable_id, ?_, ?_⟩
  · change Differentiable ℝ (fun x : ℝ × ℝ ↦ -(x.1 ^ 2 + x.2 ^ 2) / 2); fun_prop
  · have hd : HasDerivAt (l 1) (-1 : ℝ) 1 := by
      simpa [l] using (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add
        (hasDerivAt_pow 2 (1 : ℝ))).neg.div_const 2)
    rw [scalarNuisanceScore_apply, hd.deriv]; norm_num
  · have hp : profileLogLik l lamHat = fun p : ℝ ↦ -(p ^ 2) := by
      ext p; simp [profileLogLik, l, lamHat]
    have hdp : HasDerivAt (fun p : ℝ ↦ -(p ^ 2)) (-2 : ℝ) 1 := by
      simpa [Pi.neg_def] using (hasDerivAt_pow 2 (1 : ℝ)).neg
    have hds : HasDerivAt (fun p : ℝ ↦ l p 1) (-1 : ℝ) 1 := by
      simpa [l] using (((hasDerivAt_pow 2 (1 : ℝ)).add
        (hasDerivAt_const (1 : ℝ) (1 : ℝ))).neg.div_const 2)
    rw [hp, hdp.deriv, profileScore_apply, interestScore_apply, show lamHat 1 = 1 from rfl,
      hds.deriv]; norm_num

end ScoresAndEnvelope

/-! ### 2. Schur-Complement Partial Fisher Information and Orthogonalized Effective Score -/

section PartialInfoAndEffectiveScore

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Schur-complement partial Fisher information**
$i_{\psi\psi\cdot\lambda} = i_{\psi\psi} - \langle i_{\psi\lambda}, i_{\lambda\lambda}^{-1}
i_{\psi\lambda}\rangle$ for a scalar interest parameter and Euclidean nuisance vector. -/
def partialFisherInfo (iΨΨ : ℝ) (iΨΛ : EuclideanSpace ℝ ι) (iΛΛ : Matrix ι ι ℝ) : ℝ :=
  iΨΨ - mahalanobisForm iΛΛ iΨΛ

theorem partialFisherInfo_def (iΨΨ : ℝ) (iΨΛ : EuclideanSpace ℝ ι) (iΛΛ : Matrix ι ι ℝ) :
    partialFisherInfo iΨΨ iΨΛ iΛΛ = iΨΨ - mahalanobisForm iΛΛ iΨΛ := by rfl

@[simp, grind =] theorem partialFisherInfo_zero_cross (iΨΨ : ℝ) (iΛΛ : Matrix ι ι ℝ) :
    partialFisherInfo iΨΨ 0 iΛΛ = iΨΨ := by simp [partialFisherInfo]

@[simp, grind =]
theorem partialFisherInfo_neg_cross (iΨΨ : ℝ) (iΨΛ : EuclideanSpace ℝ ι) (iΛΛ : Matrix ι ι ℝ) :
    partialFisherInfo iΨΨ (-iΨΛ) iΛΛ = partialFisherInfo iΨΨ iΨΛ iΛΛ := by simp [partialFisherInfo]

/-- The **scalar-nuisance partial Fisher information**
$i_{\psi\psi\cdot\lambda} = i_{\psi\psi} - i_{\psi\lambda}^2 / i_{\lambda\lambda}$. -/
def scalarPartialInfo (iΨΨ iΨΛ iΛΛ : ℝ) : ℝ := iΨΨ - iΨΛ ^ 2 / iΛΛ

theorem scalarPartialInfo_def (iΨΨ iΨΛ iΛΛ : ℝ) :
    scalarPartialInfo iΨΨ iΨΛ iΛΛ = iΨΨ - iΨΛ ^ 2 / iΛΛ := by rfl

@[simp, grind =] theorem scalarPartialInfo_zero_cross (iΨΨ iΛΛ : ℝ) :
    scalarPartialInfo iΨΨ 0 iΛΛ = iΨΨ := by simp [scalarPartialInfo]

@[simp, grind =] theorem scalarPartialInfo_zero_nuisance (iΨΨ iΨΛ : ℝ) :
    scalarPartialInfo iΨΨ iΨΛ 0 = iΨΨ := by simp [scalarPartialInfo]

@[simp, grind =] theorem scalarPartialInfo_neg_cross (iΨΨ iΨΛ iΛΛ : ℝ) :
    scalarPartialInfo iΨΨ (-iΨΛ) iΛΛ = scalarPartialInfo iΨΨ iΨΛ iΛΛ := by simp [scalarPartialInfo]

/-- The **orthogonalized effective interest score**
$U_{\psi|\lambda}(\omega) = U_\psi(\omega) - \langle i_{\psi\lambda},
i_{\lambda\lambda}^{-1} U_\lambda(\omega)\rangle$. -/
def effectiveInterestScore (iΨΛ : EuclideanSpace ℝ ι) (iΛΛ : Matrix ι ι ℝ)
    (UΨ : Ω → ℝ) (UΛ : Ω → EuclideanSpace ℝ ι) (ω : Ω) : ℝ :=
  UΨ ω - ⟪iΨΛ, iΛΛ⁻¹.toEuclideanLin (UΛ ω)⟫

theorem effectiveInterestScore_def (iΨΛ : EuclideanSpace ℝ ι) (iΛΛ : Matrix ι ι ℝ)
    (UΨ : Ω → ℝ) (UΛ : Ω → EuclideanSpace ℝ ι) :
    effectiveInterestScore iΨΛ iΛΛ UΨ UΛ =
      fun ω ↦ UΨ ω - ⟪iΨΛ, iΛΛ⁻¹.toEuclideanLin (UΛ ω)⟫ := by rfl

@[simp, grind =]
theorem effectiveInterestScore_apply (iΨΛ : EuclideanSpace ℝ ι) (iΛΛ : Matrix ι ι ℝ)
    (UΨ : Ω → ℝ) (UΛ : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    effectiveInterestScore iΨΛ iΛΛ UΨ UΛ ω = UΨ ω - ⟪iΨΛ, iΛΛ⁻¹.toEuclideanLin (UΛ ω)⟫ := by rfl

/-- The **scalar-nuisance orthogonalized effective score**
$U_{\psi|\lambda}(\omega) = U_\psi(\omega) - (i_{\psi\lambda} / i_{\lambda\lambda})
U_\lambda(\omega)$. -/
def scalarEffectiveScore (iΨΛ iΛΛ : ℝ) (UΨ UΛ : Ω → ℝ) (ω : Ω) : ℝ :=
  UΨ ω - (iΨΛ / iΛΛ) * UΛ ω

theorem scalarEffectiveScore_def (iΨΛ iΛΛ : ℝ) (UΨ UΛ : Ω → ℝ) :
    scalarEffectiveScore iΨΛ iΛΛ UΨ UΛ = fun ω ↦ UΨ ω - (iΨΛ / iΛΛ) * UΛ ω := by rfl

@[simp, grind =] theorem scalarEffectiveScore_apply (iΨΛ iΛΛ : ℝ) (UΨ UΛ : Ω → ℝ) (ω : Ω) :
    scalarEffectiveScore iΨΛ iΛΛ UΨ UΛ ω = UΨ ω - (iΨΛ / iΛΛ) * UΛ ω := by rfl

private lemma inv_diagonal_eq_of_forall_ne_zero {d : ι → ℝ} (hd : ∀ k, d k ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal,
    show (fun k ↦ d k * (d k)⁻¹) = fun _ ↦ (1 : ℝ) from funext fun k ↦ mul_inv_cancel₀ (hd k),
    Matrix.diagonal_one]

/-- **Separable-stratum additivity of partial Fisher information**: when $i_{\lambda\lambda} =
\mathrm{diag}(d)$ has nonzero diagonal entries and $i_{\psi\psi} = \sum_k i_{\psi\psi, k}$, the
Schur-complement partial Fisher information decomposes into the sum of stratum scalar partial
informations. -/
theorem partialFisherInfo_diagonal {d : ι → ℝ} (hd : ∀ k, d k ≠ 0) (iΨΨ : ι → ℝ)
    (iΨΛ : EuclideanSpace ℝ ι) :
    partialFisherInfo (∑ k, iΨΨ k) iΨΛ (Matrix.diagonal d) =
      ∑ k, scalarPartialInfo (iΨΨ k) (iΨΛ.ofLp k) (d k) := by
  rw [partialFisherInfo_def, mahalanobisForm_def, inv_diagonal_eq_of_forall_ne_zero hd]
  have hquad : ⟪iΨΛ, (Matrix.diagonal fun k ↦ (d k)⁻¹).toEuclideanLin iΨΛ⟫ =
      ∑ k, (iΨΛ.ofLp k) ^ 2 / d k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (scalarPartialInfo_def _ _ _).symm

/-- **Separable-stratum additivity of the effective interest score**: when $i_{\lambda\lambda} =
\mathrm{diag}(d)$ has nonzero diagonal entries and $U_\psi = \sum_k U_{\psi, k}$, the multivariate
effective interest score decomposes into the sum of stratum scalar effective scores. -/
theorem effectiveInterestScore_diagonal {d : ι → ℝ} (hd : ∀ k, d k ≠ 0)
    (iΨΛ : EuclideanSpace ℝ ι) (UΨ : ι → Ω → ℝ) (UΛ : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    effectiveInterestScore iΨΛ (Matrix.diagonal d) (fun ω' ↦ ∑ k, UΨ k ω') UΛ ω =
      ∑ k, scalarEffectiveScore (iΨΛ.ofLp k) (d k) (UΨ k) (fun ω' ↦ (UΛ ω').ofLp k) ω := by
  rw [effectiveInterestScore_apply, inv_diagonal_eq_of_forall_ne_zero hd]
  have hinner : ⟪iΨΛ, (Matrix.diagonal fun k ↦ (d k)⁻¹).toEuclideanLin (UΛ ω)⟫ =
      ∑ k, (iΨΛ.ofLp k / d k) * (UΛ ω).ofLp k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hinner, ← Finset.sum_sub_distrib]; rfl

end PartialInfoAndEffectiveScore

section EffectiveScoreMoments

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If the scalar interest and nuisance scores are integrable with mean zero, then
`scalarEffectiveScore` has mean zero. -/
theorem integral_scalarEffectiveScore_eq_zero {iΨΛ iΛΛ : ℝ} {UΨ UΛ : Ω → ℝ}
    (hIntΨ : Integrable UΨ P) (hIntΛ : Integrable UΛ P)
    (hMeanΨ : ∫ ω, UΨ ω ∂P = 0) (hMeanΛ : ∫ ω, UΛ ω ∂P = 0) :
    ∫ ω, scalarEffectiveScore iΨΛ iΛΛ UΨ UΛ ω ∂P = 0 := by
  simp only [scalarEffectiveScore_apply]
  rw [integral_sub hIntΨ (hIntΛ.const_mul _), integral_const_mul, hMeanΨ, hMeanΛ, mul_zero,
    sub_zero]

section MultivariateMean

variable [Fintype ι] [DecidableEq ι]

private lemma inner_inv_toEuclideanLin_eq_sum (iΨΛ : EuclideanSpace ℝ ι) (iΛΛ : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    ⟪iΨΛ, iΛΛ⁻¹.toEuclideanLin v⟫ = ∑ k, (∑ j, iΨΛ.ofLp j * iΛΛ⁻¹ j k) * v.ofLp k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- If the interest score and every coordinate of the nuisance score vector are integrable with
mean zero, then `effectiveInterestScore` has mean zero. -/
theorem integral_effectiveInterestScore_eq_zero {iΨΛ : EuclideanSpace ℝ ι} {iΛΛ : Matrix ι ι ℝ}
    {UΨ : Ω → ℝ} {UΛ : Ω → EuclideanSpace ℝ ι}
    (hIntΨ : Integrable UΨ P) (hIntΛ : ∀ k, Integrable (fun ω ↦ (UΛ ω).ofLp k) P)
    (hMeanΨ : ∫ ω, UΨ ω ∂P = 0) (hMeanΛ : ∀ k, ∫ ω, (UΛ ω).ofLp k ∂P = 0) :
    ∫ ω, effectiveInterestScore iΨΛ iΛΛ UΨ UΛ ω ∂P = 0 := by
  let c : ι → ℝ := fun k ↦ ∑ j, iΨΛ.ofLp j * iΛΛ⁻¹ j k
  have hlin : ∀ ω, effectiveInterestScore iΨΛ iΛΛ UΨ UΛ ω =
      UΨ ω - ∑ k, c k * (UΛ ω).ofLp k := fun ω ↦ by
    rw [effectiveInterestScore_apply, inner_inv_toEuclideanLin_eq_sum]
  simp_rw [hlin]
  have hIntSum : Integrable (fun ω ↦ ∑ k, c k * (UΛ ω).ofLp k) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hIntΛ k).const_mul (c k)
  rw [integral_sub hIntΨ hIntSum, hMeanΨ, zero_sub, neg_eq_zero,
    integral_finsetSum Finset.univ fun k _ ↦ (hIntΛ k).const_mul (c k)]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hMeanΛ k, mul_zero]

end MultivariateMean

section ScalarCovarianceAndVariance

variable [IsFiniteMeasure P]

/-- **Scalar nuisance-score orthogonality**: when $i_{\lambda\lambda} > 0$, $U_\psi, U_\lambda \in
L^2(P)$, $\mathrm{Cov}(U_\psi, U_\lambda) = i_{\psi\lambda}$, and $\mathrm{Var}(U_\lambda) =
i_{\lambda\lambda}$, the scalar effective score is uncorrelated with $U_\lambda$. -/
theorem covariance_scalarEffectiveScore_eq_zero {iΨΛ iΛΛ : ℝ} {UΨ UΛ : Ω → ℝ}
    (hiΛΛ : 0 < iΛΛ) (hΨ : MemLp UΨ 2 P) (hΛ : MemLp UΛ 2 P)
    (hCov : cov[UΨ, UΛ; P] = iΨΛ) (hVarΛ : Var[UΛ; P] = iΛΛ) :
    cov[scalarEffectiveScore iΨΛ iΛΛ UΨ UΛ, UΛ; P] = 0 := by
  rw [scalarEffectiveScore_def, covariance_fun_sub_left hΨ (hΛ.const_mul _) hΛ,
    covariance_const_mul_left, covariance_self hΛ.aemeasurable, hCov, hVarΛ,
    div_mul_cancel₀ _ hiΛΛ.ne', sub_self]

/-- **Variance of the scalar effective score**: under $\mathrm{Var}(U_\psi) = i_{\psi\psi}$,
$\mathrm{Cov}(U_\psi, U_\lambda) = i_{\psi\lambda}$, and $\mathrm{Var}(U_\lambda) =
i_{\lambda\lambda} > 0$, one has $\mathrm{Var}(U_{\psi|\lambda}) = i_{\psi\psi\cdot\lambda}$. -/
theorem variance_scalarEffectiveScore {iΨΨ iΨΛ iΛΛ : ℝ} {UΨ UΛ : Ω → ℝ}
    (hiΛΛ : 0 < iΛΛ) (hΨ : MemLp UΨ 2 P) (hΛ : MemLp UΛ 2 P)
    (hCov : cov[UΨ, UΛ; P] = iΨΛ) (hVarΛ : Var[UΛ; P] = iΛΛ) (hVarΨ : Var[UΨ; P] = iΨΨ) :
    Var[scalarEffectiveScore iΨΛ iΛΛ UΨ UΛ; P] = scalarPartialInfo iΨΨ iΨΛ iΛΛ := by
  rw [scalarEffectiveScore_def, variance_fun_sub hΨ (hΛ.const_mul _),
    covariance_const_mul_right, variance_const_mul, hVarΨ, hCov, hVarΛ, scalarPartialInfo_def]
  have hne : iΛΛ ≠ 0 := hiΛΛ.ne'
  field_simp [hne]; ring

/-- **Nonnegativity of the scalar partial Fisher information**: whenever $(i_{\psi\psi},
i_{\psi\lambda}, i_{\lambda\lambda})$ is realized as the second-moment matrix of $L^2(P)$ scores
with $i_{\lambda\lambda} > 0$, one has $0 \le i_{\psi\psi\cdot\lambda}$. -/
theorem scalarPartialInfo_nonneg {iΨΨ iΨΛ iΛΛ : ℝ} {UΨ UΛ : Ω → ℝ}
    (hiΛΛ : 0 < iΛΛ) (hΨ : MemLp UΨ 2 P) (hΛ : MemLp UΛ 2 P)
    (hCov : cov[UΨ, UΛ; P] = iΨΛ) (hVarΛ : Var[UΛ; P] = iΛΛ) (hVarΨ : Var[UΨ; P] = iΨΨ) :
    0 ≤ scalarPartialInfo iΨΨ iΨΛ iΛΛ :=
  variance_scalarEffectiveScore hiΛΛ hΨ hΛ hCov hVarΛ hVarΨ ▸ variance_nonneg _ _

end ScalarCovarianceAndVariance

section StratifiedAndMultivariateVariance

variable [Fintype ι] [IsFiniteMeasure P]

/-- **Variance of a sum of pairwise independent stratum effective scores**: across finitely many
pairwise independent strata, the variance of $\sum_k U_{\psi|\lambda_k}$ equals the sum of the
stratum scalar partial Fisher informations. -/
theorem variance_sum_scalarEffectiveScore_of_pairwise_indepFun
    {iΨΨ iΨΛ iΛΛ : ι → ℝ} {UΨ UΛ : ι → Ω → ℝ}
    (hiΛΛ : ∀ k, 0 < iΛΛ k) (hΨ : ∀ k, MemLp (UΨ k) 2 P) (hΛ : ∀ k, MemLp (UΛ k) 2 P)
    (hCov : ∀ k, cov[UΨ k, UΛ k; P] = iΨΛ k) (hVarΛ : ∀ k, Var[UΛ k; P] = iΛΛ k)
    (hVarΨ : ∀ k, Var[UΨ k; P] = iΨΨ k)
    (hIndep : Pairwise fun j k ↦
      scalarEffectiveScore (iΨΛ j) (iΛΛ j) (UΨ j) (UΛ j) ⟂ᵢ[P]
        scalarEffectiveScore (iΨΛ k) (iΛΛ k) (UΨ k) (UΛ k)) :
    Var[fun ω ↦ ∑ k, scalarEffectiveScore (iΨΛ k) (iΛΛ k) (UΨ k) (UΛ k) ω; P] =
      ∑ k, scalarPartialInfo (iΨΨ k) (iΨΛ k) (iΛΛ k) := by
  have hsum : (fun ω ↦ ∑ k, scalarEffectiveScore (iΨΛ k) (iΛΛ k) (UΨ k) (UΛ k) ω) =
      ∑ k ∈ Finset.univ, scalarEffectiveScore (iΨΛ k) (iΛΛ k) (UΨ k) (UΛ k) := by
    ext ω; simp only [Finset.sum_apply]
  have hMem : ∀ k ∈ (Finset.univ : Finset ι),
      MemLp (scalarEffectiveScore (iΨΛ k) (iΛΛ k) (UΨ k) (UΛ k)) 2 P := fun k _ ↦
    (hΨ k).sub ((hΛ k).const_mul _)
  rw [hsum, IndepFun.variance_sum hMem (fun j _ k _ hjk ↦ hIndep hjk)]
  exact Finset.sum_congr rfl fun k _ ↦
    variance_scalarEffectiveScore (hiΛΛ k) (hΨ k) (hΛ k) (hCov k) (hVarΛ k) (hVarΨ k)

/-- **Variance of a sum of stratum effective scores under mutually independent strata**: if the
stratum score pairs $(U_{\psi, k}, U_{\lambda, k})_{k \in \iota}$ are mutually independent, then
$\mathrm{Var}(\sum_k U_{\psi|\lambda_k}) = \sum_k i_{\psi\psi\cdot\lambda_k}$. -/
theorem variance_sum_scalarEffectiveScore_of_iIndepFun
    {iΨΨ iΨΛ iΛΛ : ι → ℝ} {UΨ UΛ : ι → Ω → ℝ}
    (hiΛΛ : ∀ k, 0 < iΛΛ k) (hΨ : ∀ k, MemLp (UΨ k) 2 P) (hΛ : ∀ k, MemLp (UΛ k) 2 P)
    (hCov : ∀ k, cov[UΨ k, UΛ k; P] = iΨΛ k) (hVarΛ : ∀ k, Var[UΛ k; P] = iΛΛ k)
    (hVarΨ : ∀ k, Var[UΨ k; P] = iΨΨ k)
    (hIndep : iIndepFun (fun k ω ↦ (UΨ k ω, UΛ k ω)) P) :
    Var[fun ω ↦ ∑ k, scalarEffectiveScore (iΨΛ k) (iΛΛ k) (UΨ k) (UΛ k) ω; P] =
      ∑ k, scalarPartialInfo (iΨΨ k) (iΨΛ k) (iΛΛ k) :=
  variance_sum_scalarEffectiveScore_of_pairwise_indepFun hiΛΛ hΨ hΛ hCov hVarΛ hVarΨ
    fun j k hjk ↦ (hIndep.indepFun hjk).comp
      (φ := fun p : ℝ × ℝ ↦ p.1 - (iΨΛ j / iΛΛ j) * p.2)
      (ψ := fun p : ℝ × ℝ ↦ p.1 - (iΨΛ k / iΛΛ k) * p.2) (by fun_prop) (by fun_prop)

section MultivariateMoments

variable [DecidableEq ι]

private lemma inner_inv_symm_eq_sum {iΛΛ : Matrix ι ι ℝ} (hSymm : iΛΛ.IsSymm)
    (iΨΛ v : EuclideanSpace ℝ ι) :
    ⟪iΨΛ, iΛΛ⁻¹.toEuclideanLin v⟫ = ∑ j, (iΛΛ⁻¹.mulVec iΨΛ.ofLp j) * v.ofLp j := by
  have hInvSymm : iΛΛ⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show iΛΛ⁻¹ l j = iΛΛ⁻¹ j l from congr_fun (congr_fun hInvSymm.eq j) l]; ring

/-- **Multivariate nuisance-score orthogonality**: for symmetric nonsingular $i_{\lambda\lambda}$,
the effective interest score $U_{\psi|\lambda}$ has zero covariance with every component
$U_{\lambda, k}$ of the nuisance score vector. -/
theorem covariance_effectiveInterestScore_eq_zero
    {iΨΛ : EuclideanSpace ℝ ι} {iΛΛ : Matrix ι ι ℝ} {UΨ : Ω → ℝ}
    {UΛ : Ω → EuclideanSpace ℝ ι} (hSymm : iΛΛ.IsSymm) (hDet : IsUnit iΛΛ.det)
    (hΨ : MemLp UΨ 2 P) (hΛ : ∀ j, MemLp (fun ω ↦ (UΛ ω).ofLp j) 2 P)
    (hCovΨΛ : ∀ j, cov[UΨ, fun ω ↦ (UΛ ω).ofLp j; P] = iΨΛ.ofLp j)
    (hCovΛΛ : ∀ j l, cov[fun ω ↦ (UΛ ω).ofLp j, fun ω ↦ (UΛ ω).ofLp l; P] = iΛΛ j l) (k : ι) :
    cov[effectiveInterestScore iΨΛ iΛΛ UΨ UΛ, fun ω ↦ (UΛ ω).ofLp k; P] = 0 := by
  let a : ι → ℝ := iΛΛ⁻¹.mulVec iΨΛ.ofLp
  have hlin : effectiveInterestScore iΨΛ iΛΛ UΨ UΛ = fun ω ↦ UΨ ω - ∑ j, a j * (UΛ ω).ofLp j := by
    ext ω; rw [effectiveInterestScore_apply, inner_inv_symm_eq_sum hSymm]
  have hZ : MemLp (fun ω ↦ ∑ j, a j * (UΛ ω).ofLp j) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hΛ j).const_mul (a j)
  rw [hlin, covariance_fun_sub_left hΨ hZ (hΛ k),
    covariance_fun_sum_left (fun j ↦ (hΛ j).const_mul (a j)) (hΛ k), hCovΨΛ k]
  have hsum : ∑ j, cov[fun ω ↦ a j * (UΛ ω).ofLp j, fun ω ↦ (UΛ ω).ofLp k; P] = iΨΛ.ofLp k := by
    calc ∑ j, cov[fun ω ↦ a j * (UΛ ω).ofLp j, fun ω ↦ (UΛ ω).ofLp k; P]
        = ∑ j, iΛΛ k j * a j := Finset.sum_congr rfl fun j _ ↦ by
          rw [covariance_const_mul_left, hCovΛΛ j k,
            show iΛΛ j k = iΛΛ k j from congr_fun (congr_fun hSymm.eq k) j, mul_comm]
      _ = (iΛΛ.mulVec (iΛΛ⁻¹.mulVec iΨΛ.ofLp)) k := rfl
      _ = iΨΛ.ofLp k := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
  rw [hsum, sub_self]

/-- **Multivariate variance identity for the effective interest score**: for symmetric nonsingular
$i_{\lambda\lambda}$, the variance of $U_{\psi|\lambda}$ equals the Schur-complement partial Fisher
information $i_{\psi\psi\cdot\lambda}$. -/
theorem variance_effectiveInterestScore
    {iΨΨ : ℝ} {iΨΛ : EuclideanSpace ℝ ι} {iΛΛ : Matrix ι ι ℝ} {UΨ : Ω → ℝ}
    {UΛ : Ω → EuclideanSpace ℝ ι} (hSymm : iΛΛ.IsSymm) (hDet : IsUnit iΛΛ.det)
    (hΨ : MemLp UΨ 2 P) (hΛ : ∀ j, MemLp (fun ω ↦ (UΛ ω).ofLp j) 2 P)
    (hCovΨΛ : ∀ j, cov[UΨ, fun ω ↦ (UΛ ω).ofLp j; P] = iΨΛ.ofLp j)
    (hCovΛΛ : ∀ j l, cov[fun ω ↦ (UΛ ω).ofLp j, fun ω ↦ (UΛ ω).ofLp l; P] = iΛΛ j l)
    (hVarΨ : Var[UΨ; P] = iΨΨ) :
    Var[effectiveInterestScore iΨΛ iΛΛ UΨ UΛ; P] = partialFisherInfo iΨΨ iΨΛ iΛΛ := by
  let a : ι → ℝ := iΛΛ⁻¹.mulVec iΨΛ.ofLp
  let Z : Ω → ℝ := fun ω ↦ ∑ j, a j * (UΛ ω).ofLp j
  have hZ : MemLp Z 2 P := memLp_finsetSum Finset.univ fun j _ ↦ (hΛ j).const_mul (a j)
  have hlin : effectiveInterestScore iΨΛ iΛΛ UΨ UΛ = fun ω ↦ UΨ ω - Z ω := by
    ext ω; rw [effectiveInterestScore_apply, inner_inv_symm_eq_sum hSymm]
  have hCovΨZ : cov[UΨ, Z; P] = mahalanobisForm iΛΛ iΨΛ := by
    rw [covariance_fun_sum_right (fun j ↦ (hΛ j).const_mul (a j)) hΨ]
    calc ∑ j, cov[UΨ, fun ω ↦ a j * (UΛ ω).ofLp j; P]
        = ∑ j, a j * iΨΛ.ofLp j := Finset.sum_congr rfl fun j _ ↦ by
          rw [covariance_const_mul_right, hCovΨΛ j]
      _ = mahalanobisForm iΛΛ iΨΛ := by rw [mahalanobisForm_def, inner_inv_symm_eq_sum hSymm]
  have hOrthZ : cov[fun ω ↦ UΨ ω - Z ω, Z; P] = 0 := by
    rw [← hlin, covariance_fun_sum_right (fun j ↦ (hΛ j).const_mul (a j)) (hlin ▸ hΨ.sub hZ)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [covariance_const_mul_right,
      covariance_effectiveInterestScore_eq_zero hSymm hDet hΨ hΛ hCovΨΛ hCovΛΛ j, mul_zero]
  have hVarZ : Var[Z; P] = mahalanobisForm iΛΛ iΨΛ := by
    rw [covariance_fun_sub_left hΨ hZ hZ, covariance_self hZ.aemeasurable, hCovΨZ] at hOrthZ
    linarith
  rw [hlin, variance_fun_sub hΨ hZ, hVarΨ, hCovΨZ, hVarZ, partialFisherInfo_def]; ring

/-- **Nonnegativity of the multivariate partial Fisher information**: whenever $(i_{\psi\psi},
i_{\psi\lambda}, i_{\lambda\lambda})$ is realized as the second-moment matrix of $L^2(P)$ scores
with symmetric nonsingular $i_{\lambda\lambda}$, one has $0 \le i_{\psi\psi\cdot\lambda}$. -/
theorem partialFisherInfo_nonneg
    {iΨΨ : ℝ} {iΨΛ : EuclideanSpace ℝ ι} {iΛΛ : Matrix ι ι ℝ} {UΨ : Ω → ℝ}
    {UΛ : Ω → EuclideanSpace ℝ ι} (hSymm : iΛΛ.IsSymm) (hDet : IsUnit iΛΛ.det)
    (hΨ : MemLp UΨ 2 P) (hΛ : ∀ j, MemLp (fun ω ↦ (UΛ ω).ofLp j) 2 P)
    (hCovΨΛ : ∀ j, cov[UΨ, fun ω ↦ (UΛ ω).ofLp j; P] = iΨΛ.ofLp j)
    (hCovΛΛ : ∀ j l, cov[fun ω ↦ (UΛ ω).ofLp j, fun ω ↦ (UΛ ω).ofLp l; P] = iΛΛ j l)
    (hVarΨ : Var[UΨ; P] = iΨΨ) :
    0 ≤ partialFisherInfo iΨΨ iΨΛ iΛΛ :=
  variance_effectiveInterestScore hSymm hDet hΨ hΛ hCovΨΛ hCovΛΛ hVarΨ ▸ variance_nonneg _ _

end MultivariateMoments

end StratifiedAndMultivariateVariance

end EffectiveScoreMoments

/-! ### 3. Likelihood Pivots, Monte Carlo Bootstrap $p$-Values, and PIT Uniformity -/

section LikelihoodPivotsAndBootstrap

/-- The **signed likelihood root**
$R(\psi) = \mathrm{sign}(\hat{\psi} - \psi)
  \sqrt{2\{\ell(\hat{\theta}) - \ell(\hat{\theta}_\psi)\}}$. -/
def signedLikelihoodRoot (ψHat ψ lHat lConstrained : ℝ) : ℝ :=
  Real.sign (ψHat - ψ) * √(2 * (lHat - lConstrained))

theorem signedLikelihoodRoot_def (ψHat ψ lHat lConstrained : ℝ) :
    signedLikelihoodRoot ψHat ψ lHat lConstrained =
      Real.sign (ψHat - ψ) * √(2 * (lHat - lConstrained)) := by rfl

@[simp, grind =] theorem signedLikelihoodRoot_self_left (ψ lHat lConstrained : ℝ) :
    signedLikelihoodRoot ψ ψ lHat lConstrained = 0 := by simp [signedLikelihoodRoot]

@[simp, grind =] theorem signedLikelihoodRoot_self_right (ψHat ψ l : ℝ) :
    signedLikelihoodRoot ψHat ψ l l = 0 := by simp [signedLikelihoodRoot]

/-- When $\psi < \hat{\psi}$, `signedLikelihoodRoot` equals $+\sqrt{2(\ell_{\mathrm{hat}} -
\ell_{\mathrm{constrained}})}$. -/
theorem signedLikelihoodRoot_of_gt {ψHat ψ : ℝ} (h : ψ < ψHat) (lHat lConstrained : ℝ) :
    signedLikelihoodRoot ψHat ψ lHat lConstrained = √(2 * (lHat - lConstrained)) := by
  rw [signedLikelihoodRoot_def, Real.sign_of_pos (sub_pos.mpr h), one_mul]

/-- When $\hat{\psi} < \psi$, `signedLikelihoodRoot` equals $-\sqrt{2(\ell_{\mathrm{hat}} -
\ell_{\mathrm{constrained}})}$. -/
theorem signedLikelihoodRoot_of_lt {ψHat ψ : ℝ} (h : ψHat < ψ) (lHat lConstrained : ℝ) :
    signedLikelihoodRoot ψHat ψ lHat lConstrained = -√(2 * (lHat - lConstrained)) := by
  rw [signedLikelihoodRoot_def, Real.sign_of_neg (sub_neg.mpr h), neg_one_mul]

/-- **Deviance square identity**: whenever $\hat{\psi} \neq \psi$ and $\ell_{\mathrm{constrained}}
\le \ell_{\mathrm{hat}}$, squaring `signedLikelihoodRoot` recovers the log-likelihood ratio drop
$2(\ell_{\mathrm{hat}} - \ell_{\mathrm{constrained}})$. -/
theorem signedLikelihoodRoot_sq {ψHat ψ lHat lConstrained : ℝ}
    (hNe : ψHat ≠ ψ) (hLe : lConstrained ≤ lHat) :
    signedLikelihoodRoot ψHat ψ lHat lConstrained ^ 2 = 2 * (lHat - lConstrained) := by
  rw [signedLikelihoodRoot_def, mul_pow, Real.sq_sqrt (by linarith)]
  rcases Real.sign_apply_eq_of_ne_zero (ψHat - ψ) (sub_ne_zero.mpr hNe) with hs | hs <;> simp [hs]

/-- The **profile score statistic** $S(\psi) = U_p(\psi) / \sqrt{i_{\psi\psi\cdot\lambda}}$. -/
def profileScoreStat (uProfile infoConstrained : ℝ) : ℝ := uProfile / √infoConstrained

theorem profileScoreStat_def (uProfile infoConstrained : ℝ) :
    profileScoreStat uProfile infoConstrained = uProfile / √infoConstrained := by rfl

@[simp, grind =] theorem profileScoreStat_zero_left (infoConstrained : ℝ) :
    profileScoreStat 0 infoConstrained = 0 := by simp [profileScoreStat]

@[simp, grind =] theorem profileScoreStat_zero_right (uProfile : ℝ) :
    profileScoreStat uProfile 0 = 0 := by simp [profileScoreStat]

@[simp, grind =] theorem profileScoreStat_one_right (uProfile : ℝ) :
    profileScoreStat uProfile 1 = uProfile := by simp [profileScoreStat]

@[simp, grind =]
theorem profileScoreStat_neg_left (uProfile infoConstrained : ℝ) :
    profileScoreStat (-uProfile) infoConstrained = -profileScoreStat uProfile infoConstrained := by
  rw [profileScoreStat_def, profileScoreStat_def, neg_div]

/-- The **profile Wald statistic** $T(\psi) = (\hat{\psi} - \psi)\sqrt{j_p(\hat{\psi})}$. -/
def profileWaldStat (ψHat ψ obsProfileInfo : ℝ) : ℝ := (ψHat - ψ) * √obsProfileInfo

theorem profileWaldStat_def (ψHat ψ obsProfileInfo : ℝ) :
    profileWaldStat ψHat ψ obsProfileInfo = (ψHat - ψ) * √obsProfileInfo := by rfl

@[simp, grind =] theorem profileWaldStat_self (ψ obsProfileInfo : ℝ) :
    profileWaldStat ψ ψ obsProfileInfo = 0 := by simp [profileWaldStat]

@[simp, grind =] theorem profileWaldStat_zero_right (ψHat ψ : ℝ) :
    profileWaldStat ψHat ψ 0 = 0 := by simp [profileWaldStat]

@[simp, grind =] theorem profileWaldStat_one_right (ψHat ψ : ℝ) :
    profileWaldStat ψHat ψ 1 = ψHat - ψ := by simp [profileWaldStat]

/-- Swapping $\hat{\psi}$ and $\psi$ negates `profileWaldStat`. -/
theorem profileWaldStat_swap (ψHat ψ obsProfileInfo : ℝ) :
    profileWaldStat ψ ψHat obsProfileInfo = -profileWaldStat ψHat ψ obsProfileInfo := by
  rw [profileWaldStat_def, profileWaldStat_def]; ring

private lemma sign_mul_abs_eq_self (d : ℝ) : Real.sign d * |d| = d := by
  obtain hn | rfl | hp := lt_trichotomy d 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

private lemma hasDerivAt_quad_profile (lHat ψHat c x : ℝ) :
    HasDerivAt (fun ψ' : ℝ ↦ lHat - c / 2 * (ψ' - ψHat) ^ 2) (c * (ψHat - x)) x := by
  have h1 : HasDerivAt (fun ψ' : ℝ ↦ (ψ' - ψHat) ^ 2) (2 * (x - ψHat) : ℝ) x := by
    simpa [Pi.pow_def] using ((hasDerivAt_id x).sub_const ψHat).pow 2
  convert (hasDerivAt_const x lHat).sub (h1.const_mul (c / 2)) using 1; ring

private lemma deriv_quad_profile (lHat ψHat c x : ℝ) :
    deriv (fun ψ' : ℝ ↦ lHat - c / 2 * (ψ' - ψHat) ^ 2) x = c * (ψHat - x) :=
  (hasDerivAt_quad_profile lHat ψHat c x).deriv

/-- On a quadratic profile log-likelihood $\ell_p(\psi') = \ell_{\mathrm{hat}} -
\frac{c}{2}(\psi' - \hat{\psi})^2$ with $c \ge 0$, `signedLikelihoodRoot` evaluates to
$(\hat{\psi} - \psi)\sqrt{c}$ at every $\psi \in \mathbb{R}$ (including $\psi = \hat{\psi}$). -/
theorem signedLikelihoodRoot_quadratic {c : ℝ} (hc : 0 ≤ c) (ψHat ψ lHat : ℝ) :
    signedLikelihoodRoot ψHat ψ lHat (lHat - c / 2 * (ψ - ψHat) ^ 2) = (ψHat - ψ) * √c := by
  rw [signedLikelihoodRoot_def,
    show 2 * (lHat - (lHat - c / 2 * (ψ - ψHat) ^ 2)) = c * (ψHat - ψ) ^ 2 by ring,
    Real.sqrt_mul hc, Real.sqrt_sq_eq_abs, ← mul_assoc, mul_right_comm, sign_mul_abs_eq_self]

/-- On a quadratic profile log-likelihood $\ell_p(\psi') = \ell_{\mathrm{hat}} -
\frac{c}{2}(\psi' - \hat{\psi})^2$ with $c > 0$, `profileScoreStat` evaluates to
$(\hat{\psi} - \psi)\sqrt{c}$ at every $\psi \in \mathbb{R}$ (including $\psi = \hat{\psi}$). -/
theorem profileScoreStat_quadratic {c : ℝ} (hc : 0 < c) (ψHat ψ lHat : ℝ) :
    profileScoreStat (deriv (fun ψ' : ℝ ↦ lHat - c / 2 * (ψ' - ψHat) ^ 2) ψ) c =
      (ψHat - ψ) * √c := by
  rw [deriv_quad_profile, profileScoreStat_def]
  have hsc : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  calc c * (ψHat - ψ) / √c = (√c * √c) * (ψHat - ψ) / √c := by rw [Real.mul_self_sqrt hc.le]
    _ = (ψHat - ψ) * √c := by field_simp [hsc]

/-- On a quadratic profile log-likelihood $\ell_p(\psi') = \ell_{\mathrm{hat}} -
\frac{c}{2}(\psi' - \hat{\psi})^2$, `profileWaldStat` with observed profile information
$-\ell_p''(\hat{\psi})$ evaluates to $(\hat{\psi} - \psi)\sqrt{c}$ at every $\psi \in \mathbb{R}$.
-/
theorem profileWaldStat_quadratic {c : ℝ} (ψHat ψ lHat : ℝ) :
    profileWaldStat ψHat ψ
        (-deriv (deriv (fun ψ' : ℝ ↦ lHat - c / 2 * (ψ' - ψHat) ^ 2)) ψHat) =
      (ψHat - ψ) * √c := by
  have hd : deriv (fun ψ' : ℝ ↦ lHat - c / 2 * (ψ' - ψHat) ^ 2) = fun x ↦ c * (ψHat - x) :=
    funext (deriv_quad_profile lHat ψHat c)
  have hd2 : HasDerivAt (fun x : ℝ ↦ c * (ψHat - x)) (-c) ψHat := by
    simpa using ((hasDerivAt_const ψHat ψHat).sub (hasDerivAt_id ψHat)).const_mul c
  rw [hd, hd2.deriv, neg_neg, profileWaldStat_def]

/-- **Exact coincidence of $R(\psi)$, $S(\psi)$, and $T(\psi)$ on quadratic profile
log-likelihoods**: for $\ell_p(\psi') = \ell_{\mathrm{hat}} - \frac{c}{2}(\psi' - \hat{\psi})^2$
with $c > 0$, all three pivots equal $(\hat{\psi} - \psi)\sqrt{c}$ at every $\psi \in \mathbb{R}$
(including $\psi = \hat{\psi}$). -/
theorem quadratic_profile_pivots_eq {c : ℝ} (hc : 0 < c) (ψHat ψ lHat : ℝ) :
    let lp := fun ψ' : ℝ ↦ lHat - c / 2 * (ψ' - ψHat) ^ 2
    signedLikelihoodRoot ψHat ψ lHat (lp ψ) = (ψHat - ψ) * √c ∧
      profileScoreStat (deriv lp ψ) c = (ψHat - ψ) * √c ∧
      profileWaldStat ψHat ψ (-deriv (deriv lp) ψHat) = (ψHat - ψ) * √c :=
  ⟨signedLikelihoodRoot_quadratic hc.le ψHat ψ lHat,
    profileScoreStat_quadratic hc ψHat ψ lHat,
    profileWaldStat_quadratic ψHat ψ lHat⟩

/-- **Exact coincidence of $R(\psi)$, $S(\psi)$, and $T(\psi)$ for partitioned models with
quadratic profile log-likelihood**: when `profileLogLik l lamHat` has quadratic form
$\ell_{\mathrm{hat}} - \frac{c}{2}(\psi' - \hat{\psi})^2$ ($c > 0$) and the nuisance score vanishes
along `lamHat`, the pivots built from `profileLogLik`, `profileScore`, and `profileObsInfo` all
equal $(\hat{\psi} - \psi)\sqrt{c}$ at every $\psi \in \mathbb{R}$. -/
theorem quadratic_partitioned_profile_pivots_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : ℝ → E → ℝ} {lamHat : ℝ → E} {c : ℝ} (hc : 0 < c) (ψHat ψ lHat : ℝ)
    (hDiff : ∀ ψ', DifferentiableAt ℝ (Function.uncurry l) (ψ', lamHat ψ'))
    (hLam : Differentiable ℝ lamHat) (hOrth : ∀ ψ', nuisanceScore l ψ' (lamHat ψ') = 0)
    (hQuad : ∀ ψ', profileLogLik l lamHat ψ' = lHat - c / 2 * (ψ' - ψHat) ^ 2) :
    signedLikelihoodRoot ψHat ψ lHat (profileLogLik l lamHat ψ) = (ψHat - ψ) * √c ∧
      profileScoreStat (profileScore l lamHat ψ) c = (ψHat - ψ) * √c ∧
      profileWaldStat ψHat ψ (profileObsInfo l lamHat ψHat) = (ψHat - ψ) * √c := by
  have hscore : profileScore l lamHat = deriv (fun ψ' ↦ lHat - c / 2 * (ψ' - ψHat) ^ 2) := by
    ext ψ'; rw [← deriv_profileLogLik (hDiff ψ') (hLam ψ') (hOrth ψ'), funext hQuad]
  exact ⟨hQuad ψ ▸ signedLikelihoodRoot_quadratic hc.le ψHat ψ lHat,
    congr_fun hscore ψ ▸ profileScoreStat_quadratic hc ψHat ψ lHat,
    by rw [profileObsInfo_apply, hscore]; exact profileWaldStat_quadratic ψHat ψ lHat⟩

/-- The **empirical Monte Carlo bootstrap $p$-value**
$\hat{p} = \frac{1}{K} \sum_{k=1}^{K} \mathbf{1}\{r_{\mathrm{boot}, k} \le r_{\mathrm{obs}}\}$. -/
def bootstrapPValue {K : ℕ} (rBoot : Fin K → ℝ) (rObs : ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, if rBoot k ≤ rObs then 1 else 0

theorem bootstrapPValue_def {K : ℕ} (rBoot : Fin K → ℝ) (rObs : ℝ) :
    bootstrapPValue rBoot rObs = (K : ℝ)⁻¹ * ∑ k : Fin K, if rBoot k ≤ rObs then 1 else 0 := by rfl

@[simp, grind =] theorem bootstrapPValue_zero (rBoot : Fin 0 → ℝ) (rObs : ℝ) :
    bootstrapPValue rBoot rObs = 0 := by simp [bootstrapPValue]

/-- `bootstrapPValue` is nonnegative for every bootstrap sample and observed threshold. -/
theorem bootstrapPValue_nonneg {K : ℕ} (rBoot : Fin K → ℝ) (rObs : ℝ) :
    0 ≤ bootstrapPValue rBoot rObs :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num)

/-- `bootstrapPValue` is bounded above by `1` for every bootstrap sample and observed threshold. -/
theorem bootstrapPValue_le_one {K : ℕ} (rBoot : Fin K → ℝ) (rObs : ℝ) :
    bootstrapPValue rBoot rObs ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [bootstrapPValue_def]
    have hsum : (∑ k : Fin K, if rBoot k ≤ rObs then (1 : ℝ) else 0) ≤ K :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ by split_ifs <;> norm_num).trans_eq
        (by simp)
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKpos.le)).trans_eq
      (inv_mul_cancel₀ hKpos.ne')

/-- `bootstrapPValue rBoot` is monotone nondecreasing in the observed threshold `rObs`. -/
theorem monotone_bootstrapPValue {K : ℕ} (rBoot : Fin K → ℝ) :
    Monotone (bootstrapPValue rBoot) := fun r₁ r₂ hr ↦
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
    by_cases hk : rBoot k ≤ r₁
    · simp [hk, hk.trans hr]
    · simp [hk]; split_ifs <;> norm_num) (inv_nonneg.mpr (Nat.cast_nonneg K))

/-- **Exact Monte Carlo unbiasedness of `bootstrapPValue`**: under $K \ge 1$ independent bootstrap
replicates drawn from `Measure.pi (fun _ : Fin K ↦ P)`, the expectation of `bootstrapPValue` at
threshold `rObs` equals `sublevelCdf P R rObs`. -/
theorem integral_bootstrapPValue_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K) {R : Ω → ℝ} (hR : AEMeasurable R P)
    (rObs : ℝ) :
    ∫ ω, bootstrapPValue (fun k ↦ R (ω k)) rObs ∂Measure.pi (fun _ : Fin K ↦ P) =
      sublevelCdf P R rObs := by
  let μK : Measure (Fin K → Ω) := Measure.pi (fun _ : Fin K ↦ P)
  let g : Ω → ℝ := fun x ↦ if R x ≤ rObs then 1 else 0
  have hg_aem : AEMeasurable g P := by
    rw [show g = (Iic rObs).indicator (fun _ : ℝ ↦ (1 : ℝ)) ∘ R by ext x; simp [g, indicator_apply]]
    exact (measurable_const.indicator measurableSet_Iic).comp_aemeasurable hR
  have hg_memLp : MemLp g 2 P := MemLp.of_bound hg_aem.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by simp only [g]; split_ifs <;> norm_num)
  have hg_mean : ∫ x, g x ∂P = sublevelCdf P R rObs := by
    let R' : Ω → ℝ := hR.mk R
    have hR'_meas : Measurable R' := hR.measurable_mk
    have hR_ae : R =ᵐ[P] R' := hR.ae_eq_mk
    have hg_ae : g =ᵐ[P] (R' ⁻¹' Iic rObs).indicator (1 : Ω → ℝ) := by
      filter_upwards [hR_ae] with x hx
      by_cases hle : R' x ≤ rObs
      · have hm : x ∈ R' ⁻¹' Iic rObs := hle
        rw [Set.indicator_of_mem hm, Pi.one_apply]; simp [g, hx, hle]
      · have hm : x ∉ R' ⁻¹' Iic rObs := hle
        rw [Set.indicator_of_notMem hm]; simp [g, hx, hle]
    have hset_ae : ({x : Ω | R x ≤ rObs} : Set Ω) =ᵐ[P] R' ⁻¹' Iic rObs := by
      filter_upwards [hR_ae] with x hx; simp [hx]
    rw [integral_congr_ae hg_ae, integral_indicator_one (hR'_meas measurableSet_Iic),
      sublevelCdf_apply, measureReal_congr hset_ae]
  have hk_int : ∀ k : Fin K, Integrable (fun ω : Fin K → Ω ↦ g (ω k)) μK := fun k ↦
    (hg_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin K ↦ P) k)).integrable
      one_le_two
  have hk_mean : ∀ k : Fin K, ∫ ω, g (ω k) ∂μK = sublevelCdf P R rObs := fun k ↦ by
    have mp := measurePreserving_eval (fun _ : Fin K ↦ P) k
    have hmap : ∫ x, g x ∂(μK.map (Function.eval k)) = ∫ ω, g (ω k) ∂μK :=
      integral_map mp.aemeasurable (by rw [mp.map_eq]; exact hg_aem.aestronglyMeasurable)
    rw [mp.map_eq] at hmap
    rw [← hmap, hg_mean]
  simp only [bootstrapPValue_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hk_int k]
  simp only [hk_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hK).ne', one_mul]

/-- **Exact probability-integral-transform uniformity**: if `S : Ω → ℝ` is almost everywhere
measurable on a probability space `(Ω, P)` and its pushforward law `P.map S` is atomless
(`[NullSingletonClass (P.map S)]`), then `P.real {ω | sublevelCdf P S (S ω) ≤ u} = u` for every
`u ∈ Set.Icc 0 1`. -/
theorem measureReal_sublevelCdf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : AEMeasurable S P)
    [NullSingletonClass (P.map S)] {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    P.real {ω | sublevelCdf P S (S ω) ≤ u} = u := by
  have : IsProbabilityMeasure (P.map S) := (P.isProbabilityMeasure_map_iff hS).mpr inferInstance
  have hset : {ω : Ω | sublevelCdf P S (S ω) ≤ u} = S ⁻¹' {x : ℝ | cdf (P.map S) x ≤ u} := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, sublevelCdf_eq_cdf_map hS]
  rw [hset, ← map_measureReal_apply_of_aemeasurable hS
    (measurableSet_le (monotone_cdf (P.map S)).measurable measurable_const)]
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [show {x : ℝ | cdf (P.map S) x ≤ 1} = univ from
      eq_univ_of_forall fun x ↦ cdf_le_one (P.map S) x, probReal_univ]
  · rw [measureReal_def, (P.map S).cdf_sublevel_measure u hu1, ENNReal.toReal_ofReal hu.1]

end LikelihoodPivotsAndBootstrap

end PaperLib.ProbabilityTheory

end
