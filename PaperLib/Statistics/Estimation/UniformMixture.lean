/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Component Uniform Mixture Estimation and Linear Cross-Entropy Scores

Statistical estimation theory for two-component finite mixture distributions of the form
$$q_\phi(\omega) = \phi\, p(\omega) + \frac{1 - \phi}{|\Omega|}, \qquad \phi \in [0, 1],$$
mixing a known discrete probability mass function $p$ on a nonempty finite outcome space $\Omega$
with the uniform distribution on $\Omega$, formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Statistics.uniformMixture`: the two-component mixture probability mass function
  $\phi\, p + (1 - \phi)\, u_\Omega$ on a nonempty finite type $\Omega$ for $\phi \in [0, 1]$.
- `PaperLib.Statistics.linearCrossEntropyScore`: the centered linear cross-entropy score
  $|\Omega|\, p(\omega) - 1$ at an outcome $\omega \in \Omega$.
- `PaperLib.Statistics.collisionExcess`: the scaled collision-probability excess
  $|\Omega| \sum_{\omega \in \Omega} p(\omega)^2 - 1$.
- `PaperLib.Statistics.linearCrossEntropySample`: the empirical mean of
  `linearCrossEntropyScore p` across an $S$-element sample.
- `PaperLib.Statistics.winsorizeUnit`: projection $\max(0, \min(1, z))$ clipping real estimates
  onto the unit interval $[0, 1]$.
- `PaperLib.Statistics.uniformMixtureLogLikelihood`: the shifted sample log-likelihood
  $\sum_{i=1}^S \log(1 + \phi (|\Omega|\, p(x_i) - 1))$ of the mixture weight $\phi$.
- `PaperLib.Statistics.uniformMixtureScore`: the log-likelihood score function
  $\sum_{i=1}^S \frac{|\Omega|\, p(x_i) - 1}{1 + \phi (|\Omega|\, p(x_i) - 1)}$.

## Main results

- `PaperLib.Statistics.toReal_uniformMixture_apply`,
  `PaperLib.Statistics.toReal_uniformMixture_zero`,
  `PaperLib.Statistics.uniformMixture_one`: point-mass formula and endpoint specializations at
  $\phi = 0$ and $\phi = 1$.
- `PaperLib.Statistics.sum_linearCrossEntropyScore`,
  `PaperLib.Statistics.linearCrossEntropyScore_eq_zero_iff`,
  `PaperLib.Statistics.collisionExcess_eq_sum_sq`,
  `PaperLib.Statistics.collisionExcess_nonneg`,
  `PaperLib.Statistics.expect_linearCrossEntropyScore_uniformMixture`: zero-sum property, zero-score
  characterization, sum-of-squares representation and nonnegativity of `collisionExcess`, and exact
  expectation identity
  $\mathbb{E}_{q_\phi}[|\Omega|\, p(X) - 1] = \phi \cdot \mathrm{collisionExcess}(p)$.
- `PaperLib.Statistics.linearCrossEntropySample_eq_card_mul_mean_sub_one`,
  `PaperLib.Statistics.exists_linearCrossEntropySample_neg_of_ne_uniform`,
  `PaperLib.Statistics.exists_one_lt_linearCrossEntropySample_of_peak`: empirical-mean probability
  formula and existence of samples where the linear cross-entropy estimator falls strictly below $0$
  or exceeds $1$.
- `PaperLib.Statistics.hasDerivAt_uniformMixtureLogLikelihood`,
  `PaperLib.Statistics.antitoneOn_uniformMixtureScore`,
  `PaperLib.Statistics.strictAntiOn_uniformMixtureScore`: derivative bridge from the sample
  log-likelihood to the score function and strict antitonicity of the score on $[0, 1]$.
- `PaperLib.Statistics.existsUnique_root_uniformMixtureScore_Icc`,
  `PaperLib.Statistics.no_root_uniformMixtureScore_of_sample_neg`,
  `PaperLib.Statistics.no_root_uniformMixtureScore_of_inv_sum_lt`: sharp necessary and sufficient
  conditions for existence and uniqueness of a root of the maximum-likelihood score equation in
  $[0, 1]$.

## References

- B. G. Lindsay, *Mixture Models: Theory, Geometry and Applications*, NSF-CBMS Regional Conference
  Series in Probability and Statistics **5**, Institute of Mathematical Statistics, Hayward, CA
  (1995), Ch. 1--2, ISBN 978-0-940600-32-4.
- E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer Texts in
  Statistics, Springer-Verlag, New York (1998), Ch. 6, doi:10.1007/b98854.
- Y. Rinott, T. Shoham, and G. Kalai, "Statistical aspects of the quantum supremacy
  demonstration", *Statistical Science* **37** (2022), no. 3, 322--347, doi:10.1214/21-STS839.

## Tags

mixture model, maximum likelihood estimation, score equation, cross-entropy estimator, winsorizing
-/

public section

noncomputable section

open Finset
open scoped ENNReal

namespace PaperLib.Statistics

section MixtureCarrier

variable {Ω : Type*} [Fintype Ω]

private lemma sum_toReal_pmf (p : PMF Ω) : ∑ x : Ω, (p x).toReal = 1 := by
  have htsum : ∑ x : Ω, p x = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hreal := congrArg ENNReal.toReal htsum
  rwa [ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), ENNReal.toReal_one] at hreal

private lemma card_pos_real [Nonempty Ω] : (0 : ℝ) < (Fintype.card Ω : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

/-- The two-component mixture $\phi\, p + (1 - \phi)\, u_\Omega$ of a discrete probability mass
function `p` on a nonempty finite type `Ω` with the uniform distribution on `Ω`, for mixing weight
`φ ∈ [0, 1]`. -/
def uniformMixture [Nonempty Ω] (p : PMF Ω) (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) : PMF Ω :=
  PMF.ofFinset
    (fun x ↦ ENNReal.ofReal (φ * (p x).toReal + (1 - φ) / (Fintype.card Ω : ℝ)))
    Finset.univ
    (by
      have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_pos_real
      have hnn : ∀ x ∈ (Finset.univ : Finset Ω),
          0 ≤ φ * (p x).toReal + (1 - φ) / (Fintype.card Ω : ℝ) := by
        intro x _
        have hp : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
        have h1 : 0 ≤ 1 - φ := sub_nonneg.mpr hφ1
        positivity
      rw [← ENNReal.ofReal_sum_of_nonneg hnn]
      have hsum : (∑ x : Ω, (φ * (p x).toReal + (1 - φ) / (Fintype.card Ω : ℝ))) = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_toReal_pmf, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        field_simp [hN.ne']
        ring
      rw [hsum, ENNReal.ofReal_one])
    (fun _ hx ↦ absurd (Finset.mem_univ _) hx)

/-- Point-mass formula for `uniformMixture`: at outcome `x`, its real probability equals
`φ * (p x).toReal + (1 - φ) / card Ω`. -/
theorem toReal_uniformMixture_apply [Nonempty Ω] (p : PMF Ω) (φ : ℝ) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (x : Ω) :
    (uniformMixture p φ hφ0 hφ1 x).toReal =
      φ * (p x).toReal + (1 - φ) / (Fintype.card Ω : ℝ) := by
  have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_pos_real
  have hp : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ 1 - φ := sub_nonneg.mpr hφ1
  change (ENNReal.ofReal (φ * (p x).toReal + (1 - φ) / (Fintype.card Ω : ℝ))).toReal = _
  exact ENNReal.toReal_ofReal (by positivity)

/-- At mixing weight `φ = 0`, `uniformMixture` assigns uniform probability `1 / card Ω` to every
outcome. -/
@[simp]
theorem toReal_uniformMixture_zero [Nonempty Ω] (p : PMF Ω) (x : Ω) :
    (uniformMixture p 0 le_rfl zero_le_one x).toReal = 1 / (Fintype.card Ω : ℝ) := by
  rw [toReal_uniformMixture_apply]
  ring

/-- At mixing weight `φ = 1`, `uniformMixture` recovers the target distribution `p`. -/
@[simp]
theorem uniformMixture_one [Nonempty Ω] (p : PMF Ω) :
    uniformMixture p 1 zero_le_one le_rfl = p := by
  ext x
  change ENNReal.ofReal (1 * (p x).toReal + (1 - 1) / (Fintype.card Ω : ℝ)) = p x
  have hsimp : 1 * (p x).toReal + (1 - 1) / (Fintype.card Ω : ℝ) = (p x).toReal := by ring
  rw [hsimp, ENNReal.ofReal_toReal (p.apply_ne_top x)]

/-! ### Centered Linear Cross-Entropy Score and Collision Excess -/

/-- Centered linear cross-entropy score `card Ω * (p x).toReal - 1` of an outcome `x` under a
discrete probability mass function `p` on `Ω`. -/
def linearCrossEntropyScore (p : PMF Ω) (x : Ω) : ℝ :=
  (Fintype.card Ω : ℝ) * (p x).toReal - 1

/-- The centered linear cross-entropy score sums to zero across any finite space `Ω`. -/
@[simp]
theorem sum_linearCrossEntropyScore (p : PMF Ω) :
    ∑ x : Ω, linearCrossEntropyScore p x = 0 := by
  unfold linearCrossEntropyScore
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal_pmf, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- An outcome `x` has zero centered linear cross-entropy score if and only if its probability
equals the uniform weight, `(card Ω) * (p x).toReal = 1`. -/
theorem linearCrossEntropyScore_eq_zero_iff (p : PMF Ω) (x : Ω) :
    linearCrossEntropyScore p x = 0 ↔ (Fintype.card Ω : ℝ) * (p x).toReal = 1 := by
  unfold linearCrossEntropyScore
  exact sub_eq_zero

/-- Scaled collision-probability excess `card Ω * (∑ x, (p x).toReal ^ 2) - 1` of a discrete
probability mass function `p` on `Ω`. -/
def collisionExcess (p : PMF Ω) : ℝ :=
  (Fintype.card Ω : ℝ) * (∑ x : Ω, (p x).toReal ^ 2) - 1

/-- Identity expressing `collisionExcess p` as the normalized sum of squares of
`linearCrossEntropyScore p`. -/
theorem collisionExcess_eq_sum_sq [Nonempty Ω] (p : PMF Ω) :
    collisionExcess p =
      (1 / (Fintype.card Ω : ℝ)) * ∑ x : Ω, linearCrossEntropyScore p x ^ 2 := by
  have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_pos_real
  unfold collisionExcess linearCrossEntropyScore
  have hsq : ∀ x : Ω, ((Fintype.card Ω : ℝ) * (p x).toReal - 1) ^ 2 =
      (Fintype.card Ω : ℝ) ^ 2 * (p x).toReal ^ 2 -
        2 * (Fintype.card Ω : ℝ) * (p x).toReal + 1 := fun _ ↦ by ring
  simp_rw [hsq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_toReal_pmf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN.ne']
  ring

/-- The collision excess `card Ω * ∑ x, p(x)^2 - 1` is nonnegative for every `p : PMF Ω` on a
nonempty finite space `Ω`. -/
theorem collisionExcess_nonneg [Nonempty Ω] (p : PMF Ω) : 0 ≤ collisionExcess p := by
  rw [collisionExcess_eq_sum_sq]
  have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_pos_real
  have hsum : 0 ≤ ∑ x : Ω, linearCrossEntropyScore p x ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  positivity

/-- Under the mixture `uniformMixture p φ`, the expected value of `linearCrossEntropyScore p`
equals `φ * collisionExcess p`. -/
theorem expect_linearCrossEntropyScore_uniformMixture [Nonempty Ω] (p : PMF Ω) (φ : ℝ)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    ∑ x : Ω, (uniformMixture p φ hφ0 hφ1 x).toReal * linearCrossEntropyScore p x =
      φ * collisionExcess p := by
  simp_rw [toReal_uniformMixture_apply]
  have hsplit : ∀ x : Ω,
      (φ * (p x).toReal + (1 - φ) / (Fintype.card Ω : ℝ)) * linearCrossEntropyScore p x =
        φ * ((p x).toReal * linearCrossEntropyScore p x) +
          ((1 - φ) / (Fintype.card Ω : ℝ)) * linearCrossEntropyScore p x := fun _ ↦ by ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_linearCrossEntropyScore,
    mul_zero, add_zero]
  congr 1
  unfold linearCrossEntropyScore collisionExcess
  have hterm : ∀ x : Ω,
      (p x).toReal * ((Fintype.card Ω : ℝ) * (p x).toReal - 1) =
        (Fintype.card Ω : ℝ) * (p x).toReal ^ 2 - (p x).toReal := fun _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal_pmf]

/-! ### Sample Linear Cross-Entropy Estimator and Winsorization -/

/-- Empirical sample average `(1 / S) * ∑ i, linearCrossEntropyScore p (xs i)` over an `S`-element
sample `xs : Fin S → Ω`. -/
def linearCrossEntropySample (p : PMF Ω) {S : ℕ} (xs : Fin S → Ω) : ℝ :=
  (∑ i : Fin S, linearCrossEntropyScore p (xs i)) / (S : ℝ)

/-- Expresses `linearCrossEntropySample p xs` for a nonempty sample (`0 < S`) in terms of the
empirical mean target probability `(∑ i, (p (xs i)).toReal) / S`. -/
theorem linearCrossEntropySample_eq_card_mul_mean_sub_one (p : PMF Ω) {S : ℕ}
    (hS : 0 < S) (xs : Fin S → Ω) :
    linearCrossEntropySample p xs =
      (Fintype.card Ω : ℝ) * ((∑ i : Fin S, (p (xs i)).toReal) / (S : ℝ)) - 1 := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  unfold linearCrossEntropySample linearCrossEntropyScore
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, mul_div_assoc, div_self hSpos.ne']

/-- Whenever `p` is not identical to the uniform distribution on `Ω` and `0 < S`, there exists a
sample `xs : Fin S → Ω` on which `linearCrossEntropySample p xs < 0`. -/
theorem exists_linearCrossEntropySample_neg_of_ne_uniform [Nonempty Ω] (p : PMF Ω) {S : ℕ}
    (hS : 0 < S) (hne : ∃ x : Ω, (p x).toReal ≠ 1 / (Fintype.card Ω : ℝ)) :
    ∃ xs : Fin S → Ω, linearCrossEntropySample p xs < 0 := by
  have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_pos_real
  by_contra h_all_nonneg
  push Not at h_all_nonneg
  have hscore_nonneg : ∀ x : Ω, 0 ≤ linearCrossEntropyScore p x := by
    intro x
    have hconst := h_all_nonneg (fun _ : Fin S ↦ x)
    unfold linearCrossEntropySample at hconst
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hconst
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    rw [mul_div_cancel_left₀ _ hSpos.ne'] at hconst
    exact hconst
  have hzero : ∀ x ∈ (Finset.univ : Finset Ω), linearCrossEntropyScore p x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hscore_nonneg x)).mp
      (sum_linearCrossEntropyScore p)
  rcases hne with ⟨x₀, hx₀⟩
  apply hx₀
  have hx₀_eq := hzero x₀ (Finset.mem_univ x₀)
  unfold linearCrossEntropyScore at hx₀_eq
  rw [eq_div_iff hN.ne']
  linarith

/-- Whenever `p` assigns probability strictly above `2 / card Ω` to at least one outcome and
`0 < S`, there exists a sample `xs : Fin S → Ω` on which `1 < linearCrossEntropySample p xs`. -/
theorem exists_one_lt_linearCrossEntropySample_of_peak [Nonempty Ω] (p : PMF Ω) {S : ℕ}
    (hS : 0 < S) (hpeak : ∃ x : Ω, 2 / (Fintype.card Ω : ℝ) < (p x).toReal) :
    ∃ xs : Fin S → Ω, 1 < linearCrossEntropySample p xs := by
  have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_pos_real
  rcases hpeak with ⟨x₀, hx₀⟩
  refine ⟨fun _ : Fin S ↦ x₀, ?_⟩
  unfold linearCrossEntropySample linearCrossEntropyScore
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  rw [mul_div_cancel_left₀ _ hSpos.ne']
  have h2 : 2 < (p x₀).toReal * (Fintype.card Ω : ℝ) := (div_lt_iff₀ hN).mp hx₀
  linarith

end MixtureCarrier

/-- Winsorization map clipping a real value `z` to the unit interval `[0, 1]` via
`max 0 (min 1 z)`. -/
def winsorizeUnit (z : ℝ) : ℝ :=
  max 0 (min 1 z)

/-- Every winsorized real number lies in `[0, 1]`. -/
theorem winsorizeUnit_mem_Icc (z : ℝ) : winsorizeUnit z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold winsorizeUnit
  refine ⟨le_max_left 0 (min 1 z), max_le (by norm_num) (min_le_left 1 z)⟩

/-- Winsorization fixes `z` if and only if `z ∈ [0, 1]`. -/
theorem winsorizeUnit_eq_self_iff (z : ℝ) :
    winsorizeUnit z = z ↔ z ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro hz
    rw [← hz]
    exact winsorizeUnit_mem_Icc z
  · rintro ⟨hz0, hz1⟩
    unfold winsorizeUnit
    rw [min_eq_right hz1, max_eq_right hz0]

section ScoreEquation

variable {Ω : Type*} [Fintype Ω]

private lemma one_add_mul_score_pos [Nonempty Ω] {p : PMF Ω} {x : Ω}
    (hx : 0 < (p x).toReal) {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + φ * linearCrossEntropyScore p x := by
  rcases hφ with ⟨hφ0, hφ1⟩
  have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_pos_real
  have hrew : 1 + φ * linearCrossEntropyScore p x =
      (1 - φ) + φ * ((Fintype.card Ω : ℝ) * (p x).toReal) := by
    unfold linearCrossEntropyScore
    ring
  rw [hrew]
  rcases eq_or_lt_of_le hφ0 with rfl | hφpos
  · norm_num
  · have h1 : 0 ≤ 1 - φ := sub_nonneg.mpr hφ1
    have h2 : 0 < φ * ((Fintype.card Ω : ℝ) * (p x).toReal) := by positivity
    linarith

/-- Shifted sample log-likelihood `∑ i, log (1 + φ * linearCrossEntropyScore p (xs i))` of the
mixing parameter `φ` given sample `xs : Fin S → Ω`. -/
def uniformMixtureLogLikelihood (p : PMF Ω) {S : ℕ} (xs : Fin S → Ω) (φ : ℝ) : ℝ :=
  ∑ i : Fin S, Real.log (1 + φ * linearCrossEntropyScore p (xs i))

/-- Sample score function `∑ i, a_i / (1 + φ * a_i)` where
`a_i = linearCrossEntropyScore p (xs i)`. -/
def uniformMixtureScore (p : PMF Ω) {S : ℕ} (xs : Fin S → Ω) (φ : ℝ) : ℝ :=
  ∑ i : Fin S,
    linearCrossEntropyScore p (xs i) / (1 + φ * linearCrossEntropyScore p (xs i))

/-- On `[0, 1]`, when every sampled outcome has positive probability under `p`, the derivative of
`uniformMixtureLogLikelihood p xs` is `uniformMixtureScore p xs`. -/
theorem hasDerivAt_uniformMixtureLogLikelihood [Nonempty Ω] (p : PMF Ω) {S : ℕ}
    (xs : Fin S → Ω) (hpos : ∀ i : Fin S, 0 < (p (xs i)).toReal) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (uniformMixtureLogLikelihood p xs) (uniformMixtureScore p xs φ) φ := by
  unfold uniformMixtureLogLikelihood uniformMixtureScore
  have hterm : ∀ i : Fin S,
      HasDerivAt (fun t : ℝ ↦ Real.log (1 + t * linearCrossEntropyScore p (xs i)))
        (linearCrossEntropyScore p (xs i) / (1 + φ * linearCrossEntropyScore p (xs i))) φ := by
    intro i
    have hd : 0 < 1 + φ * linearCrossEntropyScore p (xs i) :=
      one_add_mul_score_pos (hpos i) hφ
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t * linearCrossEntropyScore p (xs i))
        (linearCrossEntropyScore p (xs i)) φ := by
      simpa using ((hasDerivAt_id φ).mul_const (linearCrossEntropyScore p (xs i))).const_add 1
    exact hlin.log hd.ne'
  have hind : ∀ s : Finset (Fin S),
      HasDerivAt (fun t : ℝ ↦ ∑ i ∈ s, Real.log (1 + t * linearCrossEntropyScore p (xs i)))
        (∑ i ∈ s,
          linearCrossEntropyScore p (xs i) / (1 + φ * linearCrossEntropyScore p (xs i))) φ := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simpa only [Finset.sum_empty] using hasDerivAt_const φ (0 : ℝ)
    | cons i s hi ih =>
      have hadd := (hterm i).add ih
      simpa only [Finset.sum_cons, Pi.add_def] using hadd
  exact hind Finset.univ

/-- At `φ = 0`, the score function equals the raw sum of centered linear cross-entropy scores. -/
@[simp]
theorem uniformMixtureScore_zero (p : PMF Ω) {S : ℕ} (xs : Fin S → Ω) :
    uniformMixtureScore p xs 0 = ∑ i : Fin S, linearCrossEntropyScore p (xs i) := by
  unfold uniformMixtureScore
  simp only [zero_mul, add_zero, div_one]

/-- At `φ = 0`, the score function equals `S * linearCrossEntropySample p xs` for `0 < S`. -/
theorem uniformMixtureScore_zero_eq_mul_sample (p : PMF Ω) {S : ℕ} (hS : 0 < S)
    (xs : Fin S → Ω) :
    uniformMixtureScore p xs 0 = (S : ℝ) * linearCrossEntropySample p xs := by
  rw [uniformMixtureScore_zero]
  unfold linearCrossEntropySample
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  field_simp [hSpos.ne']

/-- At `φ = 1`, when every sampled outcome has positive probability under `p`, the score function
equals `S - ∑ i, 1 / (card Ω * p(xs i))`. -/
theorem uniformMixtureScore_one [Nonempty Ω] (p : PMF Ω) {S : ℕ} (xs : Fin S → Ω)
    (hpos : ∀ i : Fin S, 0 < (p (xs i)).toReal) :
    uniformMixtureScore p xs 1 =
      (S : ℝ) - ∑ i : Fin S, 1 / ((Fintype.card Ω : ℝ) * (p (xs i)).toReal) := by
  have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_pos_real
  unfold uniformMixtureScore linearCrossEntropyScore
  have hterm : ∀ i : Fin S,
      ((Fintype.card Ω : ℝ) * (p (xs i)).toReal - 1) /
          (1 + 1 * ((Fintype.card Ω : ℝ) * (p (xs i)).toReal - 1)) =
        1 - 1 / ((Fintype.card Ω : ℝ) * (p (xs i)).toReal) := by
    intro i
    have hpi : (0 : ℝ) < (p (xs i)).toReal := hpos i
    have hprod : (Fintype.card Ω : ℝ) * (p (xs i)).toReal ≠ 0 := (mul_pos hN hpi).ne'
    field_simp [hprod]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

private lemma score_term_sub_nonpos [Nonempty Ω] {p : PMF Ω} {x : Ω}
    (hx : 0 < (p x).toReal) {φ₁ φ₂ : ℝ} (hφ₁ : φ₁ ∈ Set.Icc (0 : ℝ) 1)
    (hφ₂ : φ₂ ∈ Set.Icc (0 : ℝ) 1) (hle : φ₁ ≤ φ₂) :
    linearCrossEntropyScore p x / (1 + φ₂ * linearCrossEntropyScore p x) ≤
      linearCrossEntropyScore p x / (1 + φ₁ * linearCrossEntropyScore p x) := by
  have hd₁ : 0 < 1 + φ₁ * linearCrossEntropyScore p x := one_add_mul_score_pos hx hφ₁
  have hd₂ : 0 < 1 + φ₂ * linearCrossEntropyScore p x := one_add_mul_score_pos hx hφ₂
  rw [div_le_div_iff₀ hd₂ hd₁]
  have hdiff :
      linearCrossEntropyScore p x * (1 + φ₁ * linearCrossEntropyScore p x) -
        linearCrossEntropyScore p x * (1 + φ₂ * linearCrossEntropyScore p x) =
      -(φ₂ - φ₁) * linearCrossEntropyScore p x ^ 2 := by ring
  have hsub : 0 ≤ (φ₂ - φ₁) * linearCrossEntropyScore p x ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
  linarith

/-- The sample score function `uniformMixtureScore p xs` is antitone on `[0, 1]` whenever all
sampled outcomes have positive probability under `p`. -/
theorem antitoneOn_uniformMixtureScore [Nonempty Ω] (p : PMF Ω) {S : ℕ} (xs : Fin S → Ω)
    (hpos : ∀ i : Fin S, 0 < (p (xs i)).toReal) :
    AntitoneOn (uniformMixtureScore p xs) (Set.Icc (0 : ℝ) 1) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hle
  unfold uniformMixtureScore
  exact Finset.sum_le_sum fun i _ ↦ score_term_sub_nonpos (hpos i) hφ₁ hφ₂ hle

/-- The sample score function `uniformMixtureScore p xs` is strictly antitone on `[0, 1]` whenever
all sampled outcomes have positive probability under `p` and at least one sampled outcome has
non-uniform probability `card Ω * p(xs i) ≠ 1`. -/
theorem strictAntiOn_uniformMixtureScore [Nonempty Ω] (p : PMF Ω) {S : ℕ} (xs : Fin S → Ω)
    (hpos : ∀ i : Fin S, 0 < (p (xs i)).toReal)
    (hne : ∃ i : Fin S, linearCrossEntropyScore p (xs i) ≠ 0) :
    StrictAntiOn (uniformMixtureScore p xs) (Set.Icc (0 : ℝ) 1) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  rcases hne with ⟨i₀, hi₀⟩
  unfold uniformMixtureScore
  refine Finset.sum_lt_sum (fun i _ ↦ score_term_sub_nonpos (hpos i) hφ₁ hφ₂ hlt.le)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  have hd₁ : 0 < 1 + φ₁ * linearCrossEntropyScore p (xs i₀) :=
    one_add_mul_score_pos (hpos i₀) hφ₁
  have hd₂ : 0 < 1 + φ₂ * linearCrossEntropyScore p (xs i₀) :=
    one_add_mul_score_pos (hpos i₀) hφ₂
  rw [div_lt_div_iff₀ hd₂ hd₁]
  have hsq : 0 < linearCrossEntropyScore p (xs i₀) ^ 2 := sq_pos_of_ne_zero hi₀
  have hprod : 0 < (φ₂ - φ₁) * linearCrossEntropyScore p (xs i₀) ^ 2 :=
    mul_pos (sub_pos.mpr hlt) hsq
  nlinarith

private lemma continuousOn_uniformMixtureScore [Nonempty Ω] (p : PMF Ω) {S : ℕ}
    (xs : Fin S → Ω) (hpos : ∀ i : Fin S, 0 < (p (xs i)).toReal) :
    ContinuousOn (uniformMixtureScore p xs) (Set.Icc (0 : ℝ) 1) := by
  unfold uniformMixtureScore
  have hterm : ∀ i : Fin S,
      ContinuousOn
        (fun φ : ℝ ↦ linearCrossEntropyScore p (xs i) /
          (1 + φ * linearCrossEntropyScore p (xs i)))
        (Set.Icc (0 : ℝ) 1) := by
    intro i
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact continuousOn_const.add (continuousOn_id.mul continuousOn_const)
    · intro φ hφ
      exact (one_add_mul_score_pos (hpos i) hφ).ne'
  have hind : ∀ s : Finset (Fin S),
      ContinuousOn
        (fun φ : ℝ ↦ ∑ i ∈ s,
          linearCrossEntropyScore p (xs i) / (1 + φ * linearCrossEntropyScore p (xs i)))
        (Set.Icc (0 : ℝ) 1) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simpa only [Finset.sum_empty] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (0 : ℝ) 1))
    | cons i s hi ih =>
      have hadd := (hterm i).add ih
      simpa only [Finset.sum_cons, Pi.add_def] using hadd
  exact hind Finset.univ

/-- Necessary and sufficient condition for existence and uniqueness of a root `φ ∈ [0, 1]` of the
maximum-likelihood score equation `uniformMixtureScore p xs φ = 0`: for `0 < S`, positive sampled
probabilities, and at least one non-uniform sampled probability, a unique root exists in `[0, 1]`
if and only if `0 ≤ linearCrossEntropySample p xs` and
`S ≤ ∑ i, 1 / (card Ω * (p (xs i)).toReal)`. -/
theorem existsUnique_root_uniformMixtureScore_Icc [Nonempty Ω] (p : PMF Ω) {S : ℕ}
    (hS : 0 < S) (xs : Fin S → Ω) (hpos : ∀ i : Fin S, 0 < (p (xs i)).toReal)
    (hne : ∃ i : Fin S, linearCrossEntropyScore p (xs i) ≠ 0) :
    (∃! φ : ℝ, φ ∈ Set.Icc (0 : ℝ) 1 ∧ uniformMixtureScore p xs φ = 0) ↔
      0 ≤ linearCrossEntropySample p xs ∧
        (S : ℝ) ≤ ∑ i : Fin S, 1 / ((Fintype.card Ω : ℝ) * (p (xs i)).toReal) := by
  have hanti := antitoneOn_uniformMixtureScore p xs hpos
  have hsanti := strictAntiOn_uniformMixtureScore p xs hpos hne
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · rintro ⟨φ₀, ⟨hφ₀, hroot⟩, _⟩
    have hle0 : uniformMixtureScore p xs φ₀ ≤ uniformMixtureScore p xs 0 :=
      hanti h0mem hφ₀ hφ₀.1
    have h1le : uniformMixtureScore p xs 1 ≤ uniformMixtureScore p xs φ₀ :=
      hanti hφ₀ h1mem hφ₀.2
    rw [hroot, uniformMixtureScore_zero_eq_mul_sample p hS xs] at hle0
    rw [hroot, uniformMixtureScore_one p xs hpos] at h1le
    refine ⟨?_, by linarith⟩
    exact nonneg_of_mul_nonneg_right hle0 hSpos
  · rintro ⟨hsample, hinv⟩
    have hscore0 : 0 ≤ uniformMixtureScore p xs 0 := by
      rw [uniformMixtureScore_zero_eq_mul_sample p hS xs]
      exact mul_nonneg hSpos.le hsample
    have hscore1 : uniformMixtureScore p xs 1 ≤ 0 := by
      rw [uniformMixtureScore_one p xs hpos]
      linarith
    have hivt : (0 : ℝ) ∈ uniformMixtureScore p xs '' Set.Icc (0 : ℝ) 1 :=
      intermediate_value_Icc' zero_le_one (continuousOn_uniformMixtureScore p xs hpos)
        ⟨hscore1, hscore0⟩
    rcases hivt with ⟨φ₀, hφ₀, hroot⟩
    refine ⟨φ₀, ⟨hφ₀, hroot⟩, ?_⟩
    rintro φ' ⟨hφ', hroot'⟩
    exact hsanti.injOn hφ' hφ₀ (hroot'.trans hroot.symm)

/-- When the empirical linear cross-entropy estimator is strictly negative (`< 0`), the score
function is strictly negative throughout `[0, 1]`, so no root of the score equation exists in
`[0, 1]`. -/
theorem no_root_uniformMixtureScore_of_sample_neg [Nonempty Ω] (p : PMF Ω) {S : ℕ}
    (hS : 0 < S) (xs : Fin S → Ω) (hpos : ∀ i : Fin S, 0 < (p (xs i)).toReal)
    (hneg : linearCrossEntropySample p xs < 0) :
    ∀ φ ∈ Set.Icc (0 : ℝ) 1, uniformMixtureScore p xs φ < 0 := by
  intro φ hφ
  have hanti := antitoneOn_uniformMixtureScore p xs hpos
  have hle : uniformMixtureScore p xs φ ≤ uniformMixtureScore p xs 0 :=
    hanti ⟨le_rfl, zero_le_one⟩ hφ hφ.1
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have h0neg : uniformMixtureScore p xs 0 < 0 := by
    rw [uniformMixtureScore_zero_eq_mul_sample p hS xs]
    exact mul_neg_of_pos_of_neg hSpos hneg
  exact lt_of_le_of_lt hle h0neg

/-- When `∑ i, 1 / (card Ω * p(xs i)) < S`, the score function is strictly positive throughout
`[0, 1]`, so no root of the score equation exists in `[0, 1]`. -/
theorem no_root_uniformMixtureScore_of_inv_sum_lt [Nonempty Ω] (p : PMF Ω) {S : ℕ}
    (xs : Fin S → Ω) (hpos : ∀ i : Fin S, 0 < (p (xs i)).toReal)
    (hlt : (∑ i : Fin S, 1 / ((Fintype.card Ω : ℝ) * (p (xs i)).toReal)) < (S : ℝ)) :
    ∀ φ ∈ Set.Icc (0 : ℝ) 1, 0 < uniformMixtureScore p xs φ := by
  intro φ hφ
  have hanti := antitoneOn_uniformMixtureScore p xs hpos
  have hle : uniformMixtureScore p xs 1 ≤ uniformMixtureScore p xs φ :=
    hanti hφ ⟨zero_le_one, le_rfl⟩ hφ.2
  have h1pos : 0 < uniformMixtureScore p xs 1 := by
    rw [uniformMixtureScore_one p xs hpos]
    linarith
  exact lt_of_lt_of_le h1pos hle

-- Non-vacuity witness on `Bool` (`card Bool = 2`, biased `PMF` with `p true = 3 / 4`,
-- `p false = 1 / 4`, and a 2-shot sample `#[true, false]`).
example : ∃ (p : PMF Bool) (xs : Fin 2 → Bool),
    (∀ i, 0 < (p (xs i)).toReal) ∧
    (∃ i, linearCrossEntropyScore p (xs i) ≠ 0) ∧
    (∃! φ : ℝ, φ ∈ Set.Icc (0 : ℝ) 1 ∧ uniformMixtureScore p xs φ = 0) := by
  let p : PMF Bool :=
    PMF.ofFinset (fun b ↦ if b then ENNReal.ofReal (3 / 4 : ℝ) else ENNReal.ofReal (1 / 4 : ℝ))
      Finset.univ
      (by
        rw [Fintype.sum_bool]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num)
      (fun _ hx ↦ absurd (Finset.mem_univ _) hx)
  let xs : Fin 2 → Bool := ![true, false]
  have hp_true : (p true).toReal = 3 / 4 := by
    change (ENNReal.ofReal (3 / 4 : ℝ)).toReal = 3 / 4
    exact ENNReal.toReal_ofReal (by norm_num)
  have hp_false : (p false).toReal = 1 / 4 := by
    change (ENNReal.ofReal (1 / 4 : ℝ)).toReal = 1 / 4
    exact ENNReal.toReal_ofReal (by norm_num)
  have hpos : ∀ i : Fin 2, 0 < (p (xs i)).toReal := by
    intro i
    fin_cases i <;> simp [xs, hp_true, hp_false]
  have hne : ∃ i : Fin 2, linearCrossEntropyScore p (xs i) ≠ 0 := by
    refine ⟨0, ?_⟩
    simp [xs, linearCrossEntropyScore, hp_true]
    norm_num
  refine ⟨p, xs, hpos, hne, ?_⟩
  rw [existsUnique_root_uniformMixtureScore_Icc p (by decide) xs hpos hne]
  constructor
  · unfold linearCrossEntropySample linearCrossEntropyScore
    rw [Fin.sum_univ_two]
    simp only [xs, Matrix.cons_val_zero, Matrix.cons_val_one, hp_true, hp_false,
      Fintype.card_bool, Nat.cast_ofNat]
    norm_num
  · rw [Fin.sum_univ_two]
    simp only [xs, Matrix.cons_val_zero, Matrix.cons_val_one, hp_true, hp_false,
      Fintype.card_bool, Nat.cast_ofNat]
    norm_num

end ScoreEquation

end PaperLib.Statistics
