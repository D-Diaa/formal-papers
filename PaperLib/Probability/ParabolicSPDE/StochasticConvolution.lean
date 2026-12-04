module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Moments.SampleMean

/-!
# Infinite-Dimensional Stochastic Convolution, Modal Trace Thresholds, and Hilbert Itô Isometry

This module develops the infinite-dimensional Da Prato–Zabczyk stochastic convolution trace
calculus, diagonal modal Ornstein–Uhlenbeck variance propagation and resolvent trace criteria, the
fractional parabolic white-noise threshold on $\mathbb{N}$, and the Hilbert-space Itô isometry for
elementary Brownian stochastic integrals:

1. **Stochastic convolution trace energy and operator-ideal calculus**
   (`ProbabilityTheory.stochasticConvEnergy`, `ProbabilityTheory.HasDaPratoZabczykTrace`):
   lower Lebesgue trace energy $\mathcal{E}_b(S, \Phi; t) = \int_{(0, t]} E_b(S(t - r)\Phi)\,dr$,
   zero/nonpositive-horizon vanishing, scalar homogeneity, lag reflection onto $(0, t)$ and
   $(0, t]$, horizon monotonicity, basis independence on complete spaces, two-sided operator-ideal
   bounds, operator-norm domination, and separating $\ell^2(\mathbb{N}, \mathbb{R})$ witnesses.
2. **Modal Ornstein–Uhlenbeck variances, resolvent trace equivalence, and fractional threshold**
   (`ProbabilityTheory.modalConvVariance`, `ProbabilityTheory.modalConvTrace`,
   `ProbabilityTheory.modalResolventSum`, `ProbabilityTheory.fractionalModalRate`):
   modal variance $V_{\lambda, \sigma}(t, k)$, closed-form evaluation, Chapman–Kolmogorov variance
   cocycle across all $s, t \in \mathbb{R}$, stationary cap and $t \to +\infty$ limit, uniform
   two-sided resolvent comparisons, sharp finite-trace equivalence, and the fractional threshold
   $\alpha > 1$ with Basel ($\alpha = 2$) and Weyl-critical harmonic ($\alpha = 1$) witnesses.
3. **Elementary Hilbert-space Brownian convolution isometry**
   (`ProbabilityTheory.elementaryHilbertBrownianSum`,
   `ProbabilityTheory.memLp_elementaryHilbertBrownianSum`,
   `ProbabilityTheory.integral_elementaryHilbertBrownianSum_eq_zero`,
   `ProbabilityTheory.integral_norm_elementaryHilbertBrownianSum_sq`):
   $L^2(\Omega, P; H)$ membership, centered expectation on complete Hilbert targets, and exact
   Hilbert-space Itô isometry against `TauCeti.Probability.IsFilteredPreBrownianReal`.

## Main declarations

* `ProbabilityTheory.stochasticConvEnergy`, `ProbabilityTheory.HasDaPratoZabczykTrace`,
  `stochasticConvEnergy_eq_lintegral_Ioo`, `stochasticConvEnergy_eq_lintegral_Ioc`,
  `stochasticConvEnergy_mono`, `HasDaPratoZabczykTrace.mono_horizon`,
  `stochasticConvEnergy_indep`, `stochasticConvEnergy_comp_left_le`,
  `stochasticConvEnergy_comp_right_le`, `stochasticConvEnergy_le_of_opNorm_le`,
  `stochasticConvEnergy_le_of_contraction`, `hasDaPratoZabczykTrace_of_opNorm_le`,
  `exists_nontrivial_hasDaPratoZabczykTrace`, `exists_nontrivial_not_hasDaPratoZabczykTrace`.
* `ProbabilityTheory.modalConvVariance`, `ProbabilityTheory.modalConvTrace`,
  `ProbabilityTheory.modalResolventSum`, `ProbabilityTheory.fractionalModalRate`,
  `modalConvVariance_add`, `tendsto_modalConvVariance_atTop`,
  `div_le_integral_exp_neg_two_mul`, `integral_exp_neg_two_mul_le_div`,
  `mul_modalResolventSum_le_modalConvTrace`, `modalConvTrace_le_mul_modalResolventSum`,
  `modalConvTrace_lt_top_iff`, `modalConvTrace_fractionalModalRate_lt_top_iff`,
  `modalConvTrace_fractionalModalRate_two_le`, `modalConvTrace_fractionalModalRate_two_lt_top`,
  `modalConvTrace_fractionalModalRate_one_eq_top`.
* `ProbabilityTheory.elementaryHilbertBrownianSum`,
  `ProbabilityTheory.memLp_elementaryHilbertBrownianSum`,
  `ProbabilityTheory.integral_elementaryHilbertBrownianSum_eq_zero`,
  `ProbabilityTheory.integrable_norm_elementaryHilbertBrownianSum_sq`,
  `ProbabilityTheory.integral_norm_elementaryHilbertBrownianSum_sq`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace lp

namespace ProbabilityTheory

/-! ### 1. Hilbert–Schmidt Convolution Energy and Operator-Ideal Calculus -/

section StochasticConvEnergy

variable {U V H K ι ι' κ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Stochastic convolution trace energy
$\mathcal{E}_b(S, \Phi; t) = \int_{(0, t]} E_b(S(t - r)\Phi)\,dr \in [0, \infty]$
of a family of bounded linear operators $S : \mathbb{R} \to \mathcal{L}(H, H)$ and a bounded
linear dispersion operator $\Phi \in \mathcal{L}(U, H)$ relative to a Hilbert basis $b$ of $U$. -/
noncomputable def stochasticConvEnergy (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioc 0 t, (S (t - r) ∘L Φ).hilbertSchmidtEnergy b

/-- Definitional unfolding of `ProbabilityTheory.stochasticConvEnergy`. -/
lemma stochasticConvEnergy_def (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) (t : ℝ) :
    stochasticConvEnergy S Φ b t = ∫⁻ r in Ioc 0 t, (S (t - r) ∘L Φ).hilbertSchmidtEnergy b := rfl

/-- Da Prato–Zabczyk trace integrability predicate asserting that the stochastic convolution trace
energy $\mathcal{E}_b(S, \Phi; t)$ at horizon $t$ relative to $b$ is finite. -/
def HasDaPratoZabczykTrace (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) (t : ℝ) : Prop :=
  stochasticConvEnergy S Φ b t < ⊤

/-- Characterization of `ProbabilityTheory.HasDaPratoZabczykTrace` as finiteness of
`ProbabilityTheory.stochasticConvEnergy`. -/
@[simp, grind =]
lemma hasDaPratoZabczykTrace_iff {S : ℝ → H →L[ℝ] H} {Φ : U →L[ℝ] H}
    {b : HilbertBasis ι ℝ U} {t : ℝ} :
    HasDaPratoZabczykTrace S Φ b t ↔ stochasticConvEnergy S Φ b t < ⊤ :=
  Iff.rfl

/-- The stochastic convolution trace energy vanishes when the dispersion operator $\Phi$ is zero. -/
@[simp, grind =]
lemma stochasticConvEnergy_zero_right (S : ℝ → H →L[ℝ] H) (b : HilbertBasis ι ℝ U) (t : ℝ) :
    stochasticConvEnergy S (0 : U →L[ℝ] H) b t = 0 := by simp [stochasticConvEnergy_def]

/-- The stochastic convolution trace energy vanishes when the propagator family $S$ is zero. -/
@[simp, grind =]
lemma stochasticConvEnergy_zero_left (Φ : U →L[ℝ] H) (b : HilbertBasis ι ℝ U) (t : ℝ) :
    stochasticConvEnergy (0 : ℝ → H →L[ℝ] H) Φ b t = 0 := by simp [stochasticConvEnergy_def]

/-- For nonpositive horizons $t \le 0$, the integration interval $(0, t]$ is empty and the
stochastic convolution trace energy vanishes. -/
lemma stochasticConvEnergy_of_nonpos (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) {t : ℝ} (ht : t ≤ 0) :
    stochasticConvEnergy S Φ b t = 0 := by
  rw [stochasticConvEnergy_def, Ioc_eq_empty_of_le ht, Measure.restrict_empty,
    lintegral_zero_measure]

/-- At horizon $t = 0$, the stochastic convolution trace energy vanishes. -/
@[simp, grind =]
lemma stochasticConvEnergy_zero_horizon (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) :
    stochasticConvEnergy S Φ b 0 = 0 :=
  stochasticConvEnergy_of_nonpos S Φ b le_rfl

/-- Every operator pair $(S, \Phi)$ satisfies `ProbabilityTheory.HasDaPratoZabczykTrace` at any
nonpositive horizon $t \le 0$. -/
lemma hasDaPratoZabczykTrace_of_nonpos (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) {t : ℝ} (ht : t ≤ 0) :
    HasDaPratoZabczykTrace S Φ b t := by simp [stochasticConvEnergy_of_nonpos S Φ b ht]

/-- Quadratic scalar homogeneity of `ProbabilityTheory.stochasticConvEnergy` in the dispersion
operator: $\mathcal{E}_b(S, c\Phi; t) = |c|^2 \mathcal{E}_b(S, \Phi; t)$. -/
@[simp, grind =]
lemma stochasticConvEnergy_smul_right (S : ℝ → H →L[ℝ] H) (c : ℝ) (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) (t : ℝ) :
    stochasticConvEnergy S (c • Φ) b t = ‖c‖ₑ ^ 2 * stochasticConvEnergy S Φ b t := by
  rw [stochasticConvEnergy_def, stochasticConvEnergy_def,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r ↦ ?_
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.hilbertSchmidtEnergy_smul]

/-- Lag-variable reflection onto the open interval $(0, t)$: changing variables via $u = t - r$
identifies $\mathcal{E}_b(S, \Phi; t)$ with $\int_{(0, t)} E_b(S(u)\Phi)\,du$ without
measurability assumptions on $S$. -/
theorem stochasticConvEnergy_eq_lintegral_Ioo (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) (t : ℝ) :
    stochasticConvEnergy S Φ b t = ∫⁻ u in Ioo 0 t, (S u ∘L Φ).hilbertSchmidtEnergy b := by
  rw [stochasticConvEnergy_def, ← restrict_Ioo_eq_restrict_Ioc]
  have hpre : (fun r : ℝ ↦ t - r) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext r
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage_emb
    (measurableEmbedding_subLeft t) (Ioo 0 t)
  rw [hpre] at hmp
  exact hmp.lintegral_comp_emb (measurableEmbedding_subLeft t)
    (fun u ↦ (S u ∘L Φ).hilbertSchmidtEnergy b)

/-- Lag-variable reflection onto $(0, t]$: $\mathcal{E}_b(S, \Phi; t)$ equals
$\int_{(0, t]} E_b(S(u)\Phi)\,du$ for every $t \in \mathbb{R}$. -/
theorem stochasticConvEnergy_eq_lintegral_Ioc (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) (t : ℝ) :
    stochasticConvEnergy S Φ b t = ∫⁻ u in Ioc 0 t, (S u ∘L Φ).hilbertSchmidtEnergy b := by
  rw [stochasticConvEnergy_eq_lintegral_Ioo, restrict_Ioo_eq_restrict_Ioc]

/-- Unconditional horizon monotonicity: $t_1 \le t_2$ implies
$\mathcal{E}_b(S, \Phi; t_1) \le \mathcal{E}_b(S, \Phi; t_2)$. -/
theorem stochasticConvEnergy_mono (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    stochasticConvEnergy S Φ b t₁ ≤ stochasticConvEnergy S Φ b t₂ := by
  rw [stochasticConvEnergy_eq_lintegral_Ioc, stochasticConvEnergy_eq_lintegral_Ioc]
  exact lintegral_mono_set (Ioc_subset_Ioc_right ht)

/-- Da Prato–Zabczyk trace integrability propagates downward from any horizon $t_2$ to every
smaller horizon $t_1 \le t_2$. -/
theorem HasDaPratoZabczykTrace.mono_horizon {S : ℝ → H →L[ℝ] H} {Φ : U →L[ℝ] H}
    {b : HilbertBasis ι ℝ U} {t₁ t₂ : ℝ} (h : HasDaPratoZabczykTrace S Φ b t₂) (ht : t₁ ≤ t₂) :
    HasDaPratoZabczykTrace S Φ b t₁ := (stochasticConvEnergy_mono S Φ b ht).trans_lt h

/-- Orthonormal-basis independence of the stochastic convolution trace energy on complete real
Hilbert spaces $U$ and $H$. -/
theorem stochasticConvEnergy_indep [CompleteSpace U] [CompleteSpace H] (S : ℝ → H →L[ℝ] H)
    (Φ : U →L[ℝ] H) (b : HilbertBasis ι ℝ U) (b' : HilbertBasis ι' ℝ U) (t : ℝ) :
    stochasticConvEnergy S Φ b t = stochasticConvEnergy S Φ b' t := by
  simp_rw [stochasticConvEnergy_def, ContinuousLinearMap.hilbertSchmidtEnergy_indep _ b b']

/-- Basis independence of the Da Prato–Zabczyk trace condition on complete real Hilbert spaces. -/
theorem hasDaPratoZabczykTrace_indep_iff [CompleteSpace U] [CompleteSpace H] (S : ℝ → H →L[ℝ] H)
    (Φ : U →L[ℝ] H) (b : HilbertBasis ι ℝ U) (b' : HilbertBasis ι' ℝ U) (t : ℝ) :
    HasDaPratoZabczykTrace S Φ b t ↔ HasDaPratoZabczykTrace S Φ b' t := by
  simp_rw [hasDaPratoZabczykTrace_iff, stochasticConvEnergy_indep S Φ b b']

/-- Heterogeneous left operator-ideal bound: post-composing $S(\cdot)$ with
$A \in \mathcal{L}(H, K)$ scales the convolution trace energy by at most $\|A\|^2$ without
completeness hypotheses. -/
theorem lintegral_hilbertSchmidtEnergy_comp_left_le (A : H →L[ℝ] K) (S : ℝ → H →L[ℝ] H)
    (Φ : U →L[ℝ] H) (b : HilbertBasis ι ℝ U) (t : ℝ) :
    ∫⁻ r in Ioc 0 t, ((A ∘L S (t - r)) ∘L Φ).hilbertSchmidtEnergy b ≤
      ‖A‖ₑ ^ 2 * stochasticConvEnergy S Φ b t := by
  rw [stochasticConvEnergy_def, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun r ↦ ?_
  rw [ContinuousLinearMap.comp_assoc]
  exact ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_left A (S (t - r) ∘L Φ) b

/-- Left operator-ideal bound:
$\mathcal{E}_b(A \circ S(\cdot), \Phi; t) \le \|A\|^2\,\mathcal{E}_b(S, \Phi; t)$
without completeness hypotheses. -/
theorem stochasticConvEnergy_comp_left_le (A : H →L[ℝ] H) (S : ℝ → H →L[ℝ] H)
    (Φ : U →L[ℝ] H) (b : HilbertBasis ι ℝ U) (t : ℝ) :
    stochasticConvEnergy (fun r ↦ A ∘L S r) Φ b t ≤
      ‖A‖ₑ ^ 2 * stochasticConvEnergy S Φ b t :=
  lintegral_hilbertSchmidtEnergy_comp_left_le A S Φ b t

/-- Right operator-ideal bound: pre-composing the dispersion $\Phi \in \mathcal{L}(U, H)$ with
$\Psi \in \mathcal{L}(V, U)$ scales the convolution trace energy by at most $\|\Psi\|^2$ when
$V, U, H$ are complete. -/
theorem stochasticConvEnergy_comp_right_le [CompleteSpace V] [CompleteSpace U] [CompleteSpace H]
    (S : ℝ → H →L[ℝ] H) (Φ : U →L[ℝ] H) (Ψ : V →L[ℝ] U)
    (bV : HilbertBasis κ ℝ V) (bU : HilbertBasis ι ℝ U) (t : ℝ) :
    stochasticConvEnergy S (Φ ∘L Ψ) bV t ≤
      ‖Ψ‖ₑ ^ 2 * stochasticConvEnergy S Φ bU t := by
  rw [stochasticConvEnergy_def, stochasticConvEnergy_def, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun r ↦ ?_
  rw [← ContinuousLinearMap.comp_assoc, mul_comm]
  exact ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_right (S (t - r) ∘L Φ) Ψ bV bU

/-- Uniformly bounded semigroup domination: if $\|S(u)\| \le M$ for all $u \in (0, t]$, then
$\mathcal{E}_b(S, \Phi; t) \le \max(M^2 t, 0)\,E_b(\Phi)$ (and for $t \le 0$ both sides vanish). -/
theorem stochasticConvEnergy_le_of_opNorm_le {S : ℝ → H →L[ℝ] H} (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) {t M : ℝ} (hS : ∀ u ∈ Ioc 0 t, ‖S u‖ ≤ M) :
    stochasticConvEnergy S Φ b t ≤
      ENNReal.ofReal (M ^ 2 * t) * Φ.hilbertSchmidtEnergy b := by
  rw [stochasticConvEnergy_eq_lintegral_Ioc]
  have hpoint : ∀ u ∈ Ioc 0 t,
      (S u ∘L Φ).hilbertSchmidtEnergy b ≤ ENNReal.ofReal (M ^ 2) * Φ.hilbertSchmidtEnergy b := by
    intro u hu
    refine (ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_left (S u) Φ b).trans ?_
    gcongr
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hS u hu) 2)
  calc
    ∫⁻ u in Ioc 0 t, (S u ∘L Φ).hilbertSchmidtEnergy b
      ≤ ∫⁻ _u in Ioc 0 t, ENNReal.ofReal (M ^ 2) * Φ.hilbertSchmidtEnergy b :=
        setLIntegral_mono' measurableSet_Ioc hpoint
    _ = (ENNReal.ofReal (M ^ 2) * Φ.hilbertSchmidtEnergy b) * volume (Ioc 0 t) :=
        setLIntegral_const _ _
    _ = ENNReal.ofReal (M ^ 2 * t) * Φ.hilbertSchmidtEnergy b := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (sq_nonneg M)]
        ring

/-- Contraction semigroup trace-noise domination: if $\|S(u)\| \le 1$ on $(0, t]$, then
$\mathcal{E}_b(S, \Phi; t) \le \max(t, 0)\,E_b(\Phi)$. -/
theorem stochasticConvEnergy_le_of_contraction {S : ℝ → H →L[ℝ] H} (Φ : U →L[ℝ] H)
    (b : HilbertBasis ι ℝ U) {t : ℝ} (hS : ∀ u ∈ Ioc 0 t, ‖S u‖ ≤ 1) :
    stochasticConvEnergy S Φ b t ≤ ENNReal.ofReal t * Φ.hilbertSchmidtEnergy b := by
  simpa using stochasticConvEnergy_le_of_opNorm_le Φ b hS

/-- Trace-noise sufficiency under a uniform operator-norm bound on $(0, t]$: when
$E_b(\Phi) < \infty$, $(S, \Phi)$ satisfies the Da Prato–Zabczyk trace condition at horizon $t$. -/
theorem hasDaPratoZabczykTrace_of_opNorm_le {S : ℝ → H →L[ℝ] H} {Φ : U →L[ℝ] H}
    {b : HilbertBasis ι ℝ U} {t M : ℝ}
    (hS : ∀ u ∈ Ioc 0 t, ‖S u‖ ≤ M) (hΦ : Φ.hilbertSchmidtEnergy b < ⊤) :
    HasDaPratoZabczykTrace S Φ b t :=
  (stochasticConvEnergy_le_of_opNorm_le Φ b hS).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΦ)

/-- Trace-noise sufficiency for contraction families: if $\|S(u)\| \le 1$ on $(0, t]$ and
$E_b(\Phi) < \infty$, then `HasDaPratoZabczykTrace S Φ b t` holds. -/
theorem hasDaPratoZabczykTrace_of_contraction {S : ℝ → H →L[ℝ] H} {Φ : U →L[ℝ] H}
    {b : HilbertBasis ι ℝ U} {t : ℝ}
    (hS : ∀ u ∈ Ioc 0 t, ‖S u‖ ≤ 1) (hΦ : Φ.hilbertSchmidtEnergy b < ⊤) :
    HasDaPratoZabczykTrace S Φ b t :=
  hasDaPratoZabczykTrace_of_opNorm_le hS hΦ

private lemma nontrivial_l2_nat_real : Nontrivial ℓ²(ℕ, ℝ) :=
  ⟨0, lp.single 2 0 (1 : ℝ), fun h ↦ by simpa using congr_arg (fun x : ℓ²(ℕ, ℝ) ↦ x 0) h⟩

/-- Non-vacuity witness on the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$:
there exist a nontrivial Hilbert basis $b$, the identity semigroup $S(r) = I$, and a nonzero
Hilbert–Schmidt operator $\Phi$ with positive finite convolution trace energy at $t = 1$. -/
theorem exists_nontrivial_hasDaPratoZabczykTrace :
    ∃ (b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) (Φ : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)),
      Nontrivial ℓ²(ℕ, ℝ) ∧ Φ ≠ 0 ∧
        0 < stochasticConvEnergy (fun _ ↦ ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ)) Φ b 1 ∧
        HasDaPratoZabczykTrace (fun _ ↦ ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ)) Φ b 1 := by
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := default
  let e0 : ℓ²(ℕ, ℝ) := lp.single 2 0 (1 : ℝ)
  let f : ℓ²(ℕ, ℓ²(ℕ, ℝ)) := lp.single 2 0 e0
  let Φ : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) := b.columnOperator f
  have hΦ0 : Φ ≠ 0 := fun h0 ↦ by
    have heval := congr_arg (fun T : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) ↦ T (b 0) 0) h0
    simp [Φ, b, f, e0, HilbertBasis.columnOperator_apply_self] at heval
  have hE : Φ.hilbertSchmidtEnergy b = 1 := by
    rw [b.hilbertSchmidtEnergy_columnOperator]
    have hf : ‖f‖ = 1 := by simp [f, e0, lp.norm_single]
    simp [← ofReal_norm, hf]
  have hconv : stochasticConvEnergy (fun _ ↦ ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ)) Φ b 1 = 1 := by
    rw [stochasticConvEnergy_def]
    simp_rw [ContinuousLinearMap.id_comp, hE, setLIntegral_const, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, mul_one]
  exact ⟨b, Φ, nontrivial_l2_nat_real, hΦ0, by simp [hconv],
    by simp [HasDaPratoZabczykTrace, hconv]⟩

/-- Non-tautology witness on $\ell^2(\mathbb{N}, \mathbb{R})$: cylindrical white noise
($\Phi = I$) under the identity semigroup $S(r) = I$ violates `HasDaPratoZabczykTrace` at every
positive horizon $t > 0$. -/
theorem exists_nontrivial_not_hasDaPratoZabczykTrace {t : ℝ} (ht : 0 < t) :
    ∃ (b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)),
      Nontrivial ℓ²(ℕ, ℝ) ∧
        ¬ HasDaPratoZabczykTrace (fun _ ↦ ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ))
          (ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ)) b t := by
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := default
  have hid : (ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ)).hilbertSchmidtEnergy b = ⊤ := by
    have hn (n : ℕ) : ‖ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ) (b n)‖ₑ ^ 2 = 1 := by
      simp only [ContinuousLinearMap.id_apply, ← ofReal_norm, b.orthonormal.1 n,
        ENNReal.ofReal_one, one_pow]
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    change ∑' n : ℕ, ‖ContinuousLinearMap.id ℝ ℓ²(ℕ, ℝ) (b n)‖ₑ ^ 2 = ⊤
    simp_rw [hn]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  refine ⟨b, nontrivial_l2_nat_real, ?_⟩
  rw [hasDaPratoZabczykTrace_iff, stochasticConvEnergy_def]
  simp_rw [ContinuousLinearMap.id_comp, hid, setLIntegral_const, Real.volume_Ioc, sub_zero]
  rw [ENNReal.top_mul (ENNReal.ofReal_pos.mpr ht).ne']
  exact lt_irrefl ⊤

end StochasticConvEnergy

/-! ### 2. Modal Ornstein–Uhlenbeck Variances and Sharp Spectral Trace Criterion -/

section ModalTrace

variable {ι : Type*}

/-- Modal parabolic convolution variance
$V_{\lambda, \sigma}(t, k) = \sigma_k^2 \int_0^t e^{-2\lambda_k r}\,dr$ of the $k$-th
Ornstein–Uhlenbeck mode with dissipation rate $\lambda_k$ and noise amplitude $\sigma_k$. -/
noncomputable def modalConvVariance (lam sigma : ι → ℝ) (t : ℝ) (k : ι) : ℝ :=
  sigma k ^ 2 * ∫ r in (0 : ℝ)..t, Real.exp (-2 * lam k * r)

/-- Definitional unfolding of `ProbabilityTheory.modalConvVariance`. -/
lemma modalConvVariance_def (lam sigma : ι → ℝ) (t : ℝ) (k : ι) :
    modalConvVariance lam sigma t k =
      sigma k ^ 2 * ∫ r in (0 : ℝ)..t, Real.exp (-2 * lam k * r) := rfl

/-- Total modal convolution trace
$\mathcal{T}_{\lambda, \sigma}(t) = \sum_{k \in \iota} \max(V_{\lambda, \sigma}(t, k), 0)$
valued in $[0, \infty]$. -/
noncomputable def modalConvTrace (lam sigma : ι → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (modalConvVariance lam sigma t k)

/-- Definitional unfolding of `ProbabilityTheory.modalConvTrace`. -/
lemma modalConvTrace_def (lam sigma : ι → ℝ) (t : ℝ) :
    modalConvTrace lam sigma t = ∑' k, ENNReal.ofReal (modalConvVariance lam sigma t k) := rfl

/-- Resolvent-weighted modal noise sum
$\mathcal{S}_{\lambda, \sigma} = \sum_{k \in \iota} \frac{\sigma_k^2}{1 + \max(\lambda_k, 0)}$
valued in $[0, \infty]$. -/
noncomputable def modalResolventSum (lam sigma : ι → ℝ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (sigma k ^ 2 / (1 + max (lam k) 0))

/-- Definitional unfolding of `ProbabilityTheory.modalResolventSum`. -/
lemma modalResolventSum_def (lam sigma : ι → ℝ) :
    modalResolventSum lam sigma = ∑' k, ENNReal.ofReal (sigma k ^ 2 / (1 + max (lam k) 0)) := rfl

/-- At horizon $t = 0$, every modal convolution variance $V_{\lambda, \sigma}(0, k)$ vanishes. -/
@[simp, grind =]
lemma modalConvVariance_zero_horizon (lam sigma : ι → ℝ) (k : ι) :
    modalConvVariance lam sigma 0 k = 0 := by simp [modalConvVariance_def]

/-- Under zero noise amplitude $\sigma = 0$, every modal convolution variance vanishes. -/
@[simp, grind =]
lemma modalConvVariance_zero_sigma (lam : ι → ℝ) (t : ℝ) (k : ι) :
    modalConvVariance lam 0 t k = 0 := by simp [modalConvVariance_def]

/-- At horizon $t = 0$, the total modal convolution trace $\mathcal{T}_{\lambda, \sigma}(0)$
vanishes. -/
@[simp, grind =]
lemma modalConvTrace_zero_horizon (lam sigma : ι → ℝ) :
    modalConvTrace lam sigma 0 = 0 := by simp [modalConvTrace_def]

/-- Under zero noise amplitude $\sigma = 0$, the total modal convolution trace vanishes. -/
@[simp, grind =]
lemma modalConvTrace_zero_sigma (lam : ι → ℝ) (t : ℝ) :
    modalConvTrace lam 0 t = 0 := by simp [modalConvTrace_def]

/-- Under zero noise amplitude $\sigma = 0$, the resolvent-weighted modal noise sum vanishes. -/
@[simp, grind =]
lemma modalResolventSum_zero_sigma (lam : ι → ℝ) :
    modalResolventSum lam 0 = 0 := by simp [modalResolventSum_def]

private lemma intervalIntegrable_exp_neg_two_mul (μ a b : ℝ) :
    IntervalIntegrable (fun r ↦ Real.exp (-2 * μ * r)) volume a b :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b

private lemma integral_exp_neg_two_mul_of_ne_zero {μ : ℝ} (hμ : μ ≠ 0) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, Real.exp (-2 * μ * r) = (1 - Real.exp (-2 * μ * t)) / (2 * μ) := by
  have hderiv (r : ℝ) :
      HasDerivAt (fun x ↦ -(Real.exp (-2 * μ * x) / (2 * μ))) (Real.exp (-2 * μ * r)) r := by
    have hd : HasDerivAt (fun x ↦ -2 * μ * x) (-2 * μ) r := by
      simpa using (hasDerivAt_id r).const_mul (-2 * μ)
    convert (hd.exp.div_const (2 * μ)).neg using 1
    field_simp [hμ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
    (intervalIntegrable_exp_neg_two_mul μ 0 t)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Undamped modal variance ($\lambda_k = 0$): $V_{\lambda, \sigma}(t, k) = \sigma_k^2 t$. -/
lemma modalConvVariance_of_eq_zero {lam sigma : ι → ℝ} {k : ι} (hk : lam k = 0) (t : ℝ) :
    modalConvVariance lam sigma t k = sigma k ^ 2 * t := by simp [modalConvVariance_def, hk]

/-- Damped modal variance ($\lambda_k \ne 0$):
$V_{\lambda, \sigma}(t, k) = \sigma_k^2 \frac{1 - e^{-2\lambda_k t}}{2\lambda_k}$. -/
lemma modalConvVariance_of_ne_zero {lam sigma : ι → ℝ} {k : ι} (hk : lam k ≠ 0) (t : ℝ) :
    modalConvVariance lam sigma t k =
      sigma k ^ 2 * ((1 - Real.exp (-2 * lam k * t)) / (2 * lam k)) := by
  rw [modalConvVariance_def, integral_exp_neg_two_mul_of_ne_zero hk]

/-- Closed-form piecewise evaluation of `modalConvVariance` for any $\lambda_k \in \mathbb{R}$. -/
theorem modalConvVariance_eq_ite (lam sigma : ι → ℝ) (t : ℝ) (k : ι) :
    modalConvVariance lam sigma t k =
      if lam k = 0 then sigma k ^ 2 * t
      else sigma k ^ 2 * ((1 - Real.exp (-2 * lam k * t)) / (2 * lam k)) := by
  split_ifs with hk
  · exact modalConvVariance_of_eq_zero hk t
  · exact modalConvVariance_of_ne_zero hk t

/-- Nonnegativity of the modal variance for nonnegative horizons $t \ge 0$. -/
theorem modalConvVariance_nonneg (lam sigma : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) (k : ι) :
    0 ≤ modalConvVariance lam sigma t k := by
  refine mul_nonneg (sq_nonneg _) ?_
  exact intervalIntegral.integral_nonneg ht fun r _ ↦ (Real.exp_pos _).le

/-- Horizon monotonicity of `modalConvVariance`: $t_1 \le t_2$ implies
$V_{\lambda, \sigma}(t_1, k) \le V_{\lambda, \sigma}(t_2, k)$ for all $t_1, t_2 \in \mathbb{R}$. -/
theorem modalConvVariance_mono (lam sigma : ι → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (k : ι) :
    modalConvVariance lam sigma t₁ k ≤ modalConvVariance lam sigma t₂ k := by
  rw [modalConvVariance_def, modalConvVariance_def]
  gcongr
  have hdiff : 0 ≤ ∫ r in t₁..t₂, Real.exp (-2 * lam k * r) :=
    intervalIntegral.integral_nonneg ht fun r _ ↦ (Real.exp_pos _).le
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_neg_two_mul (lam k) 0 t₁)
    (intervalIntegrable_exp_neg_two_mul (lam k) t₁ t₂)]

/-- Exact Chapman–Kolmogorov variance cocycle identity across all $s, t \in \mathbb{R}$:
$V_{\lambda, \sigma}(t + s, k) = e^{-2\lambda_k s} V_{\lambda, \sigma}(t, k) +
V_{\lambda, \sigma}(s, k)$. -/
theorem modalConvVariance_add (lam sigma : ι → ℝ) (t s : ℝ) (k : ι) :
    modalConvVariance lam sigma (t + s) k =
      Real.exp (-2 * lam k * s) * modalConvVariance lam sigma t k +
        modalConvVariance lam sigma s k := by
  simp only [modalConvVariance_def]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_neg_two_mul (lam k) 0 s)
    (intervalIntegrable_exp_neg_two_mul (lam k) s (t + s))]
  have hshift : ∫ r in s..(t + s), Real.exp (-2 * lam k * r) =
      Real.exp (-2 * lam k * s) * ∫ u in (0 : ℝ)..t, Real.exp (-2 * lam k * u) := by
    have hcomp :=
      intervalIntegral.integral_comp_add_right (fun r ↦ Real.exp (-2 * lam k * r)) s
        (a := 0) (b := t)
    rw [zero_add] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hshift]
  ring

/-- Stationary variance cap: when $\lambda_k > 0$, for every $t \in \mathbb{R}$,
$V_{\lambda, \sigma}(t, k) \le \frac{\sigma_k^2}{2\lambda_k}$. -/
theorem modalConvVariance_le_div {lam sigma : ι → ℝ} {k : ι} (hlam : 0 < lam k) (t : ℝ) :
    modalConvVariance lam sigma t k ≤ sigma k ^ 2 / (2 * lam k) := by
  rw [modalConvVariance_of_ne_zero hlam.ne']
  have hden : 0 ≤ (2 * lam k)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [div_eq_mul_inv (1 - _), div_eq_mul_inv (sigma k ^ 2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hden ?_) (sq_nonneg _))
  linarith [Real.exp_pos (-2 * lam k * t)]

/-- Stationary variance limit: when $\lambda_k > 0$,
$\lim_{t \to +\infty} V_{\lambda, \sigma}(t, k) = \frac{\sigma_k^2}{2\lambda_k}$. -/
theorem tendsto_modalConvVariance_atTop {lam sigma : ι → ℝ} {k : ι} (hlam : 0 < lam k) :
    Tendsto (fun t ↦ modalConvVariance lam sigma t k) atTop
      (𝓝 (sigma k ^ 2 / (2 * lam k))) := by
  simp_rw [modalConvVariance_of_ne_zero hlam.ne']
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * lam k * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  have hlim : Tendsto (fun t : ℝ ↦ sigma k ^ 2 * ((1 - Real.exp (-2 * lam k * t)) / (2 * lam k)))
      atTop (𝓝 (sigma k ^ 2 * ((1 - 0) / (2 * lam k)))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub hexp).div_const (2 * lam k))
  simpa [div_eq_mul_inv] using hlim

/-- Lower uniform scalar resolvent comparison: for $\mu \ge 0$ and $t > 0$,
$\frac{1 - e^{-2t}}{2(1 + \mu)} \le \int_0^t e^{-2\mu r}\,dr$. -/
theorem div_le_integral_exp_neg_two_mul {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t) :
    (1 - Real.exp (-2 * t)) / (2 * (1 + μ)) ≤ ∫ r in (0 : ℝ)..t, Real.exp (-2 * μ * r) := by
  have h1μ : 0 < 1 + μ := by linarith
  have h21μ : 0 < 2 * (1 + μ) := by positivity
  rw [div_le_iff₀ h21μ]
  rcases le_or_gt μ 1 with hμ1 | hμ1
  · have hint_mono : ∫ r in (0 : ℝ)..t, Real.exp (-2 * 1 * r) ≤
        ∫ r in (0 : ℝ)..t, Real.exp (-2 * μ * r) := by
      refine intervalIntegral.integral_mono_on ht.le
        (intervalIntegrable_exp_neg_two_mul 1 0 t) (intervalIntegrable_exp_neg_two_mul μ 0 t)
        fun r hr ↦ Real.exp_le_exp.mpr ?_
      nlinarith [hr.1]
    have heval : (1 - Real.exp (-2 * t)) / 2 ≤ ∫ r in (0 : ℝ)..t, Real.exp (-2 * μ * r) := by
      have h1 := integral_exp_neg_two_mul_of_ne_zero (μ := 1) one_ne_zero t
      simp only [mul_one] at h1 hint_mono
      linarith
    have hpos_int : 0 ≤ ∫ r in (0 : ℝ)..t, Real.exp (-2 * μ * r) :=
      intervalIntegral.integral_nonneg ht.le fun r _ ↦ (Real.exp_pos _).le
    nlinarith
  · rw [integral_exp_neg_two_mul_of_ne_zero (by linarith)]
    have hexp_lt : Real.exp (-2 * μ * t) < Real.exp (-2 * t) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have h1exp_pos : 0 < 1 - Real.exp (-2 * μ * t) := by
      have : Real.exp (-2 * μ * t) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
      simpa using this
    have hμ_pos : 0 < μ := by linarith
    calc
      1 - Real.exp (-2 * t) ≤ 1 - Real.exp (-2 * μ * t) := by linarith
      _ ≤ (1 - Real.exp (-2 * μ * t)) * ((1 + μ) / μ) := by
          refine le_mul_of_one_le_right h1exp_pos.le ?_
          rw [one_le_div hμ_pos]
          linarith
      _ = (1 - Real.exp (-2 * μ * t)) / (2 * μ) * (2 * (1 + μ)) := by
          field_simp [hμ_pos.ne']

/-- Upper uniform scalar resolvent comparison: for $\mu \ge 0$ and $t > 0$,
$\int_0^t e^{-2\mu r}\,dr \le \frac{2t + 1}{1 + \mu}$. -/
theorem integral_exp_neg_two_mul_le_div {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t) :
    ∫ r in (0 : ℝ)..t, Real.exp (-2 * μ * r) ≤ (2 * t + 1) / (1 + μ) := by
  have h1μ : 0 < 1 + μ := by linarith
  rw [le_div_iff₀ h1μ]
  rcases le_or_gt μ 1 with hμ1 | hμ1
  · have hint_le_t : ∫ r in (0 : ℝ)..t, Real.exp (-2 * μ * r) ≤ t := by
      calc
        ∫ r in (0 : ℝ)..t, Real.exp (-2 * μ * r) ≤ ∫ _r in (0 : ℝ)..t, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on ht.le
            (intervalIntegrable_exp_neg_two_mul μ 0 t) intervalIntegrable_const fun r hr ↦ ?_
          exact Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
        _ = t := by simp
    have hpos_int : 0 ≤ ∫ r in (0 : ℝ)..t, Real.exp (-2 * μ * r) :=
      intervalIntegral.integral_nonneg ht.le fun r _ ↦ (Real.exp_pos _).le
    nlinarith
  · rw [integral_exp_neg_two_mul_of_ne_zero (by linarith)]
    have hμ_pos : 0 < μ := by linarith
    have hexp_pos : 0 < Real.exp (-2 * μ * t) := Real.exp_pos _
    have h1exp_le : 1 - Real.exp (-2 * μ * t) ≤ 1 := by linarith
    have h1exp_nonneg : 0 ≤ 1 - Real.exp (-2 * μ * t) := by
      have : Real.exp (-2 * μ * t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
      linarith [Real.exp_zero]
    calc
      (1 - Real.exp (-2 * μ * t)) / (2 * μ) * (1 + μ)
        = (1 - Real.exp (-2 * μ * t)) * ((1 + μ) / (2 * μ)) := by ring
      _ ≤ 1 * 1 := by
          refine mul_le_mul h1exp_le ?_ (by positivity) zero_le_one
          rw [div_le_one (by positivity)]
          linarith
      _ ≤ 2 * t + 1 := by linarith

/-- Lower $\mathbb{R}_{\ge 0\infty}$ trace comparison: when $\lambda_k \ge 0$ for all $k$ and
$t > 0$, $\frac{1 - e^{-2t}}{2}\,\mathcal{S}_{\lambda, \sigma} \le
\mathcal{T}_{\lambda, \sigma}(t)$. -/
theorem mul_modalResolventSum_le_modalConvTrace {lam sigma : ι → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal ((1 - Real.exp (-2 * t)) / 2) * modalResolventSum lam sigma ≤
      modalConvTrace lam sigma t := by
  rw [modalResolventSum_def, modalConvTrace_def, ← ENNReal.tsum_mul_left]
  have hc : 0 ≤ (1 - Real.exp (-2 * t)) / 2 := by
    have : Real.exp (-2 * t) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    linarith [Real.exp_zero]
  refine tsum_le_tsum fun k ↦ ?_
  rw [← ENNReal.ofReal_mul hc, max_eq_left (hlam k)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [modalConvVariance_def]
  have h1 := div_le_integral_exp_neg_two_mul (hlam k) ht
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (sigma k))
  refine le_trans (le_of_eq ?_) hmul
  have hpos : (1 + lam k) ≠ 0 := by linarith [hlam k]
  field_simp [hpos]

/-- Upper $\mathbb{R}_{\ge 0\infty}$ trace comparison: when $\lambda_k \ge 0$ for all $k$ and
$t > 0$, $\mathcal{T}_{\lambda, \sigma}(t) \le (2t + 1)\,\mathcal{S}_{\lambda, \sigma}$. -/
theorem modalConvTrace_le_mul_modalResolventSum {lam sigma : ι → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {t : ℝ} (ht : 0 < t) :
    modalConvTrace lam sigma t ≤
      ENNReal.ofReal (2 * t + 1) * modalResolventSum lam sigma := by
  rw [modalResolventSum_def, modalConvTrace_def, ← ENNReal.tsum_mul_left]
  have hc : 0 ≤ 2 * t + 1 := by linarith
  refine tsum_le_tsum fun k ↦ ?_
  rw [← ENNReal.ofReal_mul hc, max_eq_left (hlam k)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [modalConvVariance_def]
  have h2 := integral_exp_neg_two_mul_le_div (hlam k) ht
  have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg (sigma k))
  refine le_trans hmul (le_of_eq ?_)
  have hpos : (1 + lam k) ≠ 0 := by linarith [hlam k]
  field_simp [hpos]

/-- Sharp resolvent finite-trace criterion: for nonnegative dissipation rates $\lambda_k \ge 0$ and
every horizon $t > 0$,
$\mathcal{T}_{\lambda, \sigma}(t) < \infty \iff \sum_{k \in \iota}
\frac{\sigma_k^2}{1 + \lambda_k} < \infty$. -/
theorem modalConvTrace_lt_top_iff {lam sigma : ι → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    {t : ℝ} (ht : 0 < t) :
    modalConvTrace lam sigma t < ⊤ ↔
      (∑' k, ENNReal.ofReal (sigma k ^ 2 / (1 + lam k))) < ⊤ := by
  have hS : modalResolventSum lam sigma =
      ∑' k, ENNReal.ofReal (sigma k ^ 2 / (1 + lam k)) := by
    simp_rw [modalResolventSum_def, max_eq_left (hlam _)]
  rw [← hS]
  constructor
  · intro hfin
    have hc_pos : 0 < (1 - Real.exp (-2 * t)) / 2 := by
      have : Real.exp (-2 * t) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      linarith [Real.exp_zero]
    have hle := (mul_modalResolventSum_le_modalConvTrace hlam ht).trans_lt hfin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hle
    exact lt_irrefl ⊤ hle
  · intro hfin
    exact (modalConvTrace_le_mul_modalResolventSum hlam ht).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- Fractional modal dissipation rate $\lambda_n^{(\alpha)} = (n + 1)^\alpha$ on $\mathbb{N}$
modeling the Dirichlet eigenvalues of $(-\Delta)^{\alpha / 2}$ on a bounded interval. -/
noncomputable def fractionalModalRate (α : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ α

/-- Definitional unfolding of `ProbabilityTheory.fractionalModalRate`. -/
lemma fractionalModalRate_def (α : ℝ) (n : ℕ) :
    fractionalModalRate α n = ((n : ℝ) + 1) ^ α := rfl

/-- At exponent $\alpha = 0$, every fractional modal dissipation rate equals $1$. -/
@[simp, grind =]
lemma fractionalModalRate_zero (n : ℕ) :
    fractionalModalRate 0 n = 1 := by simp [fractionalModalRate_def]

/-- At exponent $\alpha = 1$, the $n$-th fractional modal dissipation rate equals $n + 1$. -/
@[simp, grind =]
lemma fractionalModalRate_one (n : ℕ) :
    fractionalModalRate 1 n = (n : ℝ) + 1 := by simp [fractionalModalRate_def]

/-- Every fractional modal dissipation rate $\lambda_n^{(\alpha)} = (n + 1)^\alpha$ is strictly
positive. -/
lemma fractionalModalRate_pos (α : ℝ) (n : ℕ) :
    0 < fractionalModalRate α n := by
  rw [fractionalModalRate_def]
  positivity

/-- Every fractional modal dissipation rate $\lambda_n^{(\alpha)} = (n + 1)^\alpha$ is
nonnegative. -/
lemma fractionalModalRate_nonneg (α : ℝ) (n : ℕ) :
    0 ≤ fractionalModalRate α n :=
  (fractionalModalRate_pos α n).le

/-- Fractional parabolic white-noise dichotomy on $\mathbb{N}$: for every $\alpha \in \mathbb{R}$
and any horizon $t > 0$, unit cylindrical white noise damped by
$\lambda_n^{(\alpha)} = (n + 1)^\alpha$ has finite modal convolution trace if and only if
$\alpha > 1$. -/
theorem modalConvTrace_fractionalModalRate_lt_top_iff {α t : ℝ} (ht : 0 < t) :
    modalConvTrace (fractionalModalRate α) (fun _ ↦ 1) t < ⊤ ↔ 1 < α := by
  rw [modalConvTrace_lt_top_iff (fractionalModalRate_nonneg α) ht]
  simp_rw [one_pow, fractionalModalRate_def]
  constructor
  · intro hfin
    by_contra hle
    push Not at hle
    have hdiv : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n : ℝ) + 1))) := by
      intro hs
      have hs' : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
        refine (hs.mul_left 2).congr fun n ↦ ?_
        field_simp
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hs'))
    have hcomp : Summable (fun n : ℕ ↦ 1 / (1 + ((n : ℝ) + 1) ^ α)) := by
      have hnn (n : ℕ) : 0 ≤ 1 / (1 + ((n : ℝ) + 1) ^ α) := by positivity
      have htsum_ne : (∑' n : ℕ, (Real.toNNReal (1 / (1 + ((n : ℝ) + 1) ^ α)) : ℝ≥0∞)) ≠ ⊤ := by
        simpa [ENNReal.ofReal] using hfin.ne
      have hsum_nn : Summable (fun n : ℕ ↦ Real.toNNReal (1 / (1 + ((n : ℝ) + 1) ^ α))) :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_ne
      exact (NNReal.summable_coe.mpr hsum_nn).congr fun n ↦ Real.coe_toNNReal _ (hnn n)
    apply hdiv
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hcomp
    have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrpow_le : ((n : ℝ) + 1) ^ α ≤ ((n : ℝ) + 1) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hle
    rw [Real.rpow_one] at hrpow_le
    refine one_div_le_one_div_of_le (by positivity) ?_
    linarith
  · intro h1α
    have hp : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ α) := by
      have hs := (Real.summable_one_div_nat_add_rpow 1 α).mpr h1α
      refine hs.congr fun n ↦ ?_
      rw [abs_of_pos (by positivity)]
    have hdom : Summable (fun n : ℕ ↦ 1 / (1 + ((n : ℝ) + 1) ^ α)) := by
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hp
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hdom.tsum_ofReal_lt_top

/-- Explicit Basel trace bound for the one-dimensional stochastic heat equation ($\alpha = 2$):
for every $t \in \mathbb{R}$, $\mathcal{T}_{\lambda^{(2)}, 1}(t) \le \frac{\pi^2}{12}$. -/
theorem modalConvTrace_fractionalModalRate_two_le (t : ℝ) :
    modalConvTrace (fractionalModalRate 2) (fun _ ↦ 1) t ≤
      ENNReal.ofReal (Real.pi ^ 2 / 12) := by
  have hsum : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa [Finset.sum_range_one] using hz
  have hhalf : HasSum (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 12) := by
    convert hsum.mul_left (1 / 2 : ℝ) using 1
    · ext n; field_simp
    · ring
  rw [modalConvTrace_def, ← hhalf.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hhalf.summable]
  refine tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_
  have hle := modalConvVariance_le_div (sigma := fun _ : ℕ ↦ (1 : ℝ))
    (fractionalModalRate_pos 2 n) t
  simpa [fractionalModalRate_def, Real.rpow_two] using hle

/-- Positive witness ($\alpha = 2$): the one-dimensional Laplacian modal white-noise trace is
finite for every $t \in \mathbb{R}$ (on the nontrivial index type $\mathbb{N}$). -/
theorem modalConvTrace_fractionalModalRate_two_lt_top (t : ℝ) :
    Nontrivial ℕ ∧ modalConvTrace (fractionalModalRate 2) (fun _ ↦ 1) t < ⊤ :=
  ⟨inferInstance, (modalConvTrace_fractionalModalRate_two_le t).trans_lt ENNReal.ofReal_lt_top⟩

/-- Negative witness ($\alpha = 1$, two-dimensional Weyl eigenvalue growth): first-order modal
dissipation has infinite white-noise convolution trace at every positive horizon $t > 0$. -/
theorem modalConvTrace_fractionalModalRate_one_eq_top {t : ℝ} (ht : 0 < t) :
    Nontrivial ℕ ∧ modalConvTrace (fractionalModalRate 1) (fun _ ↦ 1) t = ⊤ := by
  refine ⟨inferInstance, ?_⟩
  rw [← not_lt_top_iff, modalConvTrace_fractionalModalRate_lt_top_iff ht]
  exact lt_irrefl 1

/-- Weyl dimensional barrier: for spatial dimension $d \ge 1$ with Weyl growth exponent
$\alpha = 2 / d$, the white-noise modal convolution trace is finite at $t > 0$ if and only if
$d = 1$. -/
theorem modalConvTrace_weyl_lt_top_iff_eq_one {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    modalConvTrace (fractionalModalRate ((2 : ℝ) / d)) (fun _ ↦ 1) t < ⊤ ↔ d = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  rw [modalConvTrace_fractionalModalRate_lt_top_iff ht, one_lt_div hd_pos]
  norm_cast
  omega

end ModalTrace

/-! ### 3. Elementary Hilbert-Space Brownian Convolution Isometry -/

section ElementaryHilbertIto

/-- Elementary $H$-valued Brownian stochastic integral
$I_n(\omega) = \sum_{i = 0}^{n - 1} (\xi_i(\omega)(W_{\tau_{i+1}}(\omega) - W_{\tau_i}(\omega)))
\,v_i$ on a time grid $\tau : \mathbb{N} \to \mathbb{R}_{\ge 0}$ with scalar weights $\xi_i$ and
deterministic vectors $v_i \in H$. -/
def elementaryHilbertBrownianSum {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (n : ℕ) (ξ : ℕ → Ω → ℝ) (v : ℕ → H) (ω : Ω) : H :=
  ∑ i ∈ Finset.range n, (ξ i ω * (W (τ (i + 1)) ω - W (τ i) ω)) • v i

/-- Definitional unfolding of `ProbabilityTheory.elementaryHilbertBrownianSum`. -/
lemma elementaryHilbertBrownianSum_def {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]
    (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (n : ℕ) (ξ : ℕ → Ω → ℝ) (v : ℕ → H) (ω : Ω) :
    elementaryHilbertBrownianSum W τ n ξ v ω =
      ∑ i ∈ Finset.range n, (ξ i ω * (W (τ (i + 1)) ω - W (τ i) ω)) • v i := rfl

section BasicAPI

variable {Ω H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- An elementary Hilbert-space Brownian sum with $0$ time steps vanishes identically. -/
@[simp, grind =]
lemma elementaryHilbertBrownianSum_zero (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0)
    (ξ : ℕ → Ω → ℝ) (v : ℕ → H) (ω : Ω) :
    elementaryHilbertBrownianSum W τ 0 ξ v ω = 0 := by simp [elementaryHilbertBrownianSum_def]

/-- Inductive step for `ProbabilityTheory.elementaryHilbertBrownianSum` appending the $n$-th
Brownian increment term. -/
lemma elementaryHilbertBrownianSum_succ (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (n : ℕ)
    (ξ : ℕ → Ω → ℝ) (v : ℕ → H) (ω : Ω) :
    elementaryHilbertBrownianSum W τ (n + 1) ξ v ω =
      elementaryHilbertBrownianSum W τ n ξ v ω +
        (ξ n ω * (W (τ (n + 1)) ω - W (τ n) ω)) • v n := by
  simp [elementaryHilbertBrownianSum_def, Finset.sum_range_succ]

/-- An elementary Hilbert-space Brownian sum with identically zero target vectors vanishes. -/
@[simp, grind =]
lemma elementaryHilbertBrownianSum_zero_vec (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (n : ℕ)
    (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    elementaryHilbertBrownianSum W τ n ξ (0 : ℕ → H) ω = 0 := by
  simp [elementaryHilbertBrownianSum_def]

end BasicAPI

private lemma memLp_two_smul_const {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : Ω → ℝ} (hf : MemLp f 2 P) (u : H) :
    MemLp (fun ω ↦ f ω • u) 2 P := by
  refine (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.smul_const u)).2 ?_
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact hf.integrable_sq.mul_const (‖u‖ ^ 2)

section FilteredBrownian

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {τ : ℕ → ℝ≥0} {n : ℕ} {ξ : ℕ → Ω → ℝ}

/-- Square integrability of the elementary $H$-valued Brownian stochastic integral when each left-
endpoint predictable weight $\xi_i$ lies in $L^2(\Omega, P)$. -/
theorem memLp_elementaryHilbertBrownianSum
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hτ : MonotoneOn τ (Set.Iic n))
    (hξ : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (ξ i))
    (hξ₂ : ∀ i < n, MemLp (ξ i) 2 P) (v : ℕ → H) :
    MemLp (elementaryHilbertBrownianSum W τ n ξ v) 2 P := by
  refine memLp_finsetSum _ fun i hi ↦ ?_
  exact memLp_two_smul_const
    (hW.memLp_mul_sub
      (hτ (Set.mem_Iic.mpr (Finset.mem_range.mp hi).le)
        (Set.mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) (Nat.le_succ i))
      (hξ i (Finset.mem_range.mp hi)) (hξ₂ i (Finset.mem_range.mp hi)))
    (v i)

/-- Centered expectation: on a complete real Hilbert space $H$, the elementary Brownian stochastic
integral has Bochner expectation zero. -/
theorem integral_elementaryHilbertBrownianSum_eq_zero [CompleteSpace H]
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hτ : MonotoneOn τ (Set.Iic n))
    (hξ : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (ξ i))
    (hξ₂ : ∀ i < n, MemLp (ξ i) 2 P) (v : ℕ → H) :
    ∫ ω, elementaryHilbertBrownianSum W τ n ξ v ω ∂P = 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hstep (i : ℕ) (hi : i < n) : τ i ≤ τ (i + 1) :=
    hτ (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)
  have hint (i : ℕ) (hi : i ∈ Finset.range n) :
      Integrable (fun ω ↦ (ξ i ω * (W (τ (i + 1)) ω - W (τ i) ω)) • v i) P :=
    (memLp_two_smul_const
      (hW.memLp_mul_sub (hstep i (Finset.mem_range.mp hi))
        (hξ i (Finset.mem_range.mp hi)) (hξ₂ i (Finset.mem_range.mp hi)))
      (v i)).integrable one_le_two
  simp only [elementaryHilbertBrownianSum_def]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [integral_smul_const, hW.integral_mul_sub_eq_zero (hstep i (Finset.mem_range.mp hi))
    (hξ i (Finset.mem_range.mp hi)), zero_smul]

/-- Integrability of the squared Hilbert norm $\|I_n(\cdot)\|^2 \in L^1(\Omega, P)$ for an
elementary Brownian stochastic integral with $L^2$ predictable weights. -/
theorem integrable_norm_elementaryHilbertBrownianSum_sq
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hτ : MonotoneOn τ (Set.Iic n))
    (hξ : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (ξ i))
    (hξ₂ : ∀ i < n, MemLp (ξ i) 2 P) (v : ℕ → H) :
    Integrable (fun ω ↦ ‖elementaryHilbertBrownianSum W τ n ξ v ω‖ ^ 2) P := by
  have hm := memLp_elementaryHilbertBrownianSum hW hτ hξ hξ₂ v
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm

/-- Exact Hilbert-space Itô isometry for elementary Brownian stochastic integrals:
$\int_\Omega \|I_n(\omega)\|^2\,dP(\omega) = \sum_{i = 0}^{n - 1} (\int_\Omega \xi_i(\omega)^2\,dP)
\,\|v_i\|^2\,(\tau_{i+1} - \tau_i)$. -/
theorem integral_norm_elementaryHilbertBrownianSum_sq
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hτ : MonotoneOn τ (Set.Iic n))
    (hξ : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (ξ i))
    (hξ₂ : ∀ i < n, MemLp (ξ i) 2 P) (v : ℕ → H) :
    ∫ ω, ‖elementaryHilbertBrownianSum W τ n ξ v ω‖ ^ 2 ∂P =
      ∑ i ∈ Finset.range n, (∫ ω, ξ i ω ^ 2 ∂P) * ‖v i‖ ^ 2 * ((τ (i + 1) : ℝ) - τ i) := by
  let Z (i : ℕ) (ω : Ω) : ℝ := ξ i ω * (W (τ (i + 1)) ω - W (τ i) ω)
  let X (i : ℕ) (ω : Ω) : H := Z i ω • v i
  have hstep (i : ℕ) (hi : i < n) : τ i ≤ τ (i + 1) :=
    hτ (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)
  have hordered (i j : ℕ) (hij : i < j) (hj : j < n) : τ (i + 1) ≤ τ j :=
    hτ (Set.mem_Iic.mpr ((Nat.succ_le_of_lt hij).trans hj.le))
      (Set.mem_Iic.mpr hj.le) (Nat.succ_le_of_lt hij)
  have hZ (i : ℕ) (hi : i < n) : MemLp (Z i) 2 P :=
    hW.memLp_mul_sub (hstep i hi) (hξ i hi) (hξ₂ i hi)
  have hoff (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i < j) :
      ∫ ω, Z i ω * Z j ω ∂P = 0 :=
    hW.integral_mul_sub_mul_mul_sub_eq_zero (hstep i hi)
      (hordered i j hij hj) (hstep j hj) (hξ i hi) (hξ j hj)
  have hpair (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
      ∫ ω, Z i ω * Z j ω ∂P = 0 := by
    rcases hij.lt_or_gt with hij | hij
    · exact hoff i j hi hj hij
    · simpa only [mul_comm] using hoff j i hj hi hij
  have hiso := TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
    (X := X) (s := Finset.range n)
    (fun i hi j hj ↦ by
      have hm : Integrable (fun ω ↦ (Z j ω * Z i ω) * ⟪v i, v j⟫) P :=
        ((hZ j (Finset.mem_range.mp hj)).integrable_mul
          (hZ i (Finset.mem_range.mp hi))).mul_const ⟪v i, v j⟫
      refine hm.congr (Eventually.of_forall fun ω ↦ ?_)
      simp only [X, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring)
    (fun i hi j hj hij ↦ by
      change ∫ ω, ⟪X i ω, X j ω⟫ ∂P = 0
      have heq (ω : Ω) : ⟪X i ω, X j ω⟫ = (Z i ω * Z j ω) * ⟪v i, v j⟫ := by
        simp only [X, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
      simp_rw [heq]
      rw [integral_mul_const,
        hpair i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij, zero_mul])
  simp only [elementaryHilbertBrownianSum_def]
  change ∫ ω, ‖∑ i ∈ Finset.range n, X i ω‖ ^ 2 ∂P = _
  rw [hiso]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [X, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_mul_const, hW.integral_sq_mul_sub (hstep i (Finset.mem_range.mp hi))
    (hξ i (Finset.mem_range.mp hi))]
  ring

end FilteredBrownian

end ElementaryHilbertIto

end ProbabilityTheory
