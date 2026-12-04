module

public import PaperLib.Probability.BranchingProcess.Semigroup
public import TauCeti.Probability.HasLaw

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Random-Sum Count Operator, Wald's Identity, Blackwell–Girshick Variance, and Cross-Covariance

This module defines the discrete random-sum count operator `PaperLib.ProbabilityTheory.countSum`
($S(X, Z)(\omega) = \sum_{r=0}^{X(\omega)-1} Z_r(\omega)$) and develops its distributional,
generating-function, first-moment, variance, and covariance theory for an $\mathbb{N}$-valued
count variable $X$ and an independent i.i.d. $\mathbb{N}$-valued counting sequence
$Z = (Z_r)_{r \ge 0}$, proved under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.countSum`: the random-sum count operator
  $S(X, Z)(\omega) = \sum_{r < X(\omega)} Z_r(\omega)$.

## Main results

- `PaperLib.ProbabilityTheory.countSum_apply`, `PaperLib.ProbabilityTheory.countSum_zero_left`,
  `PaperLib.ProbabilityTheory.countSum_zero_right`,
  `PaperLib.ProbabilityTheory.countSum_le_of_le_one`,
  `PaperLib.ProbabilityTheory.measurable_countSum`,
  `PaperLib.ProbabilityTheory.aemeasurable_countSum`,
  `PaperLib.ProbabilityTheory.countSum_congr_ae`: pointwise evaluation, zero and domination
  bounds, measurability, and a.e. congruence for `countSum`.
- `PaperLib.ProbabilityTheory.hasLaw_countSum`, `PaperLib.ProbabilityTheory.hasLaw_countSum_cond`,
  `PaperLib.ProbabilityTheory.pgf_countSum`: compound random-sum law, conditional $n$-fold
  convolution law on $\{X = n\}$, and generating-function composition
  $G_{S(X, Z)}(u) = G_X(G_{Z_0}(u))$ on $[-1, 1]$.
- `PaperLib.ProbabilityTheory.integrable_countSum`,
  `PaperLib.ProbabilityTheory.integral_countSum`: Wald's integrability and expectation identity
  $\mathbb{E}[S(X, Z)] = \mathbb{E}[Z_0]\,\mathbb{E}[X]$ under $L^1$ hypotheses.
- `PaperLib.ProbabilityTheory.memLp_two_countSum`,
  `PaperLib.ProbabilityTheory.integral_sq_countSum`,
  `PaperLib.ProbabilityTheory.variance_countSum`: $L^2$ closure, second moment, and
  Blackwell–Girshick variance formula
  $\mathrm{Var}(S(X, Z)) = \mathrm{Var}(Z_0)\,\mathbb{E}[X]
  + (\mathbb{E}[Z_0])^2\,\mathrm{Var}(X)$.
- `PaperLib.ProbabilityTheory.covariance_countSum_right`,
  `PaperLib.ProbabilityTheory.covariance_countSum_left`: covariance with an external
  square-integrable variable $Y$ such that $(X, Y)$ is independent of $Z$.
- `PaperLib.ProbabilityTheory.covariance_countSum_countSum`,
  `PaperLib.ProbabilityTheory.covariance_countSum_countSum_same`,
  `PaperLib.ProbabilityTheory.covariance_countSum_countSum_indep`: bivariate cross-dependent
  random-sum covariance formula and its common-count and uncorrelated-counting-series
  specializations.

## References

- A. Wald, *On Cumulative Sums of Random Variables*, Ann. Math. Statist. **15** (1944), 283–296,
  DOI `10.1214/aoms/1177731235`.
- D. Blackwell and M. A. Girshick, *On Functions of Sequences of Independent Chance Vectors with
  Applications to the Problem of the "Random Walk" in $k$ Dimensions*, Ann. Math. Statist.
  **17** (1946), 310–317, DOI `10.1214/aoms/1177730943`.
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. 1, Wiley, 1968.
- A. Gut, *Probability: A Graduate Course*, Springer, 2012, DOI `10.1007/978-1-4614-4708-5`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. The random-sum count operator and basic measurability API -/

section CountSumBasic

variable {Ω : Type*}

/-- The random-sum count operator $S(X, Z)(\omega) = \sum_{r=0}^{X(\omega)-1} Z_r(\omega)$
summing the counting series $Z : \mathbb{N} \to \Omega \to \mathbb{N}$ up to the random count
$X : \Omega \to \mathbb{N}$. -/
def countSum (X : Ω → ℕ) (Z : ℕ → Ω → ℕ) (ω : Ω) : ℕ :=
  ∑ r ∈ Finset.range (X ω), Z r ω

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.countSum`. -/
@[grind =]
theorem countSum_apply (X : Ω → ℕ) (Z : ℕ → Ω → ℕ) (ω : Ω) :
    countSum X Z ω = ∑ r ∈ Finset.range (X ω), Z r ω := by
  unfold countSum; rfl

/-- Summing a counting series up to the identically zero count gives `0`. -/
@[simp]
theorem countSum_zero_left (Z : ℕ → Ω → ℕ) : countSum 0 Z = 0 := by ext ω; simp [countSum_apply]

/-- Summing the identically zero counting series up to any count gives `0`. -/
@[simp]
theorem countSum_zero_right (X : Ω → ℕ) : countSum X 0 = 0 := by ext ω; simp [countSum_apply]

/-- If every jump $Z_r(\omega)$ is at most `1`, then `countSum X Z ω ≤ X ω`. -/
theorem countSum_le_of_le_one {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} {ω : Ω}
    (hZ : ∀ r, Z r ω ≤ 1) : countSum X Z ω ≤ X ω := by
  rw [countSum_apply]
  calc ∑ r ∈ Finset.range (X ω), Z r ω ≤ ∑ _r ∈ Finset.range (X ω), 1 :=
        Finset.sum_le_sum fun r _ ↦ hZ r
    _ = X ω := by simp

private theorem measurable_countSum_pair :
    Measurable fun z : ℕ × (ℕ → ℕ) ↦ ∑ r ∈ Finset.range z.1, z.2 r :=
  measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun r _ ↦ measurable_pi_apply r

variable [MeasurableSpace Ω]

/-- The random-sum count `countSum X Z` is measurable whenever `X` and every `Z r` are
measurable. -/
@[fun_prop]
theorem measurable_countSum {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : Measurable X) (hZ : ∀ r, Measurable (Z r)) :
    Measurable (countSum X Z) := by
  have hfun : countSum X Z =
      (fun z : ℕ × (ℕ → ℕ) ↦ ∑ r ∈ Finset.range z.1, z.2 r) ∘
        (fun ω ↦ (X ω, fun r ↦ Z r ω)) := by ext ω; simp [countSum_apply]
  rw [hfun]
  exact measurable_countSum_pair.comp (hX.prodMk (Measurable.of_eval hZ))

/-- The random-sum count `countSum X Z` is almost everywhere measurable whenever `X` and every
`Z r` are almost everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_countSum {μ : Measure Ω} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ) :
    AEMeasurable (countSum X Z) μ := by
  have hfun : countSum X Z =
      (fun z : ℕ × (ℕ → ℕ) ↦ ∑ r ∈ Finset.range z.1, z.2 r) ∘
        (fun ω ↦ (X ω, fun r ↦ Z r ω)) := by ext ω; simp [countSum_apply]
  rw [hfun]
  exact measurable_countSum_pair.comp_aemeasurable (hX.prodMk (aemeasurable_pi_iff.2 hZ))

/-- Almost everywhere equal counts and counting sequences yield almost everywhere equal random-sum
counts. -/
theorem countSum_congr_ae {μ : Measure Ω} {X X' : Ω → ℕ} {Z Z' : ℕ → Ω → ℕ}
    (hX : X =ᵐ[μ] X') (hZ : ∀ r, Z r =ᵐ[μ] Z' r) :
    countSum X Z =ᵐ[μ] countSum X' Z' := by
  filter_upwards [hX, ae_all_iff.2 hZ] with ω hωX hωZ
  simp only [countSum_apply, hωX]
  exact Finset.sum_congr rfl fun r _ ↦ hωZ r

end CountSumBasic

/-! ### 2. Distributional law, conditional law, and probability generating function -/

section LawAndPGF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Compound random-sum law of `countSum`.** Under a probability measure, if `X` is independent
of the i.i.d. counting sequence `(Z_r)`, then `countSum X Z` has law
`compoundRandomSumMeasure (μ.map X) (μ.map (Z 0))`. -/
theorem hasLaw_countSum [IsProbabilityMeasure μ] {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ) :
    HasLaw (countSum X Z) (compoundRandomSumMeasure (μ.map X) (μ.map (Z 0))) μ := by
  have hN : HasLaw X (μ.map X) μ := ⟨hX, rfl⟩
  have hZ_law : ∀ r, HasLaw (Z r) (μ.map (Z 0)) μ := fun r ↦ ⟨hZ r, (hZid r).map_eq⟩
  have hpair := hXZ.hasLaw_prod hN (hZi.hasLaw_infinitePi hZ_law (aemeasurable_pi_iff.2 hZ))
  have hlaw : HasLaw (fun z : ℕ × (ℕ → ℕ) ↦ ∑ r ∈ Finset.range z.1, z.2 r)
      (compoundRandomSumMeasure (μ.map X) (μ.map (Z 0)))
      ((μ.map X).prod (Measure.infinitePi fun _ : ℕ ↦ μ.map (Z 0))) := by
    refine ⟨measurable_countSum_pair.aemeasurable, ?_⟩
    rw [compoundRandomSumMeasure_def]
    exact Measure.map_sum_range_prod_infinitePi (μ.map X) (μ.map (Z 0))
  have hcomp : (fun z : ℕ × (ℕ → ℕ) ↦ ∑ r ∈ Finset.range z.1, z.2 r) ∘
      (fun ω ↦ (X ω, fun r ↦ Z r ω)) = countSum X Z := by ext ω; simp [countSum_apply]
  rw [← hcomp]
  exact hlaw.comp hpair

/-- **Conditional law on `{X = n}`.** Conditioned on an event `{ω | X ω = n}` of positive
probability, `countSum X Z` has the `n`-fold convolution power law `(μ.map (Z 0)).convolutionPower
n`. -/
theorem hasLaw_countSum_cond [IsProbabilityMeasure μ] {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ) {n : ℕ} (hn : μ {ω | X ω = n} ≠ 0) :
    HasLaw (countSum X Z) ((μ.map (Z 0)).convolutionPower n)
      (_root_.ProbabilityTheory.cond μ {ω | X ω = n}) := by
  have hm_sum : AEMeasurable (countSum X Z) (_root_.ProbabilityTheory.cond μ {ω | X ω = n}) :=
    (aemeasurable_countSum hX hZ).mono_ac cond_absolutelyContinuous
  have hnull : NullMeasurableSet {ω | X ω = n} μ := hX.nullMeasurable (measurableSet_singleton n)
  refine ⟨hm_sum, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm_sum hA, _root_.ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply₀' hnull, smul_eq_mul]
  let X' : Ω → ℕ := hX.mk X
  let Z' : ℕ → Ω → ℕ := fun r ↦ (hZ r).mk (Z r)
  let Sn : Ω → ℕ := fun ω ↦ ∑ r ∈ Finset.range n, Z r ω
  let Sn' : Ω → ℕ := fun ω ↦ ∑ r ∈ Finset.range n, Z' r ω
  have hZ_ae : (fun ω r ↦ Z r ω) =ᵐ[μ] fun ω r ↦ Z' r ω :=
    (ae_all_iff.2 fun r ↦ (hZ r).ae_eq_mk).mono fun _ hω ↦ funext hω
  have hSn_ae : Sn =ᵐ[μ] Sn' :=
    (ae_all_iff.2 fun r ↦ (hZ r).ae_eq_mk).mono fun _ hω ↦ Finset.sum_congr rfl fun r _ ↦ hω r
  have hSn_law : HasLaw Sn ((μ.map (Z 0)).convolutionPower n) μ := by
    simpa only [Finset.card_range, Finset.sum_fn, Sn] using
      hZi.hasLaw_finset_sum_convolutionPower (fun r ↦ ⟨hZ r, (hZid r).map_eq⟩) (Finset.range n)
  have hX'Sn'_ind : IndepFun X' Sn' μ :=
    (hXZ.congr hX.ae_eq_mk hZ_ae).comp measurable_id
      (Finset.measurable_sum (Finset.range n) fun r _ ↦ measurable_pi_apply r)
  have hinter_ae : (countSum X Z ⁻¹' A ∩ {ω | X ω = n} : Set Ω) =ᵐ[μ]
      (X' ⁻¹' {n} ∩ Sn' ⁻¹' A : Set Ω) := by
    filter_upwards [hX.ae_eq_mk, hSn_ae] with ω hωX hωS
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hmem, hXn⟩
      exact ⟨hωX.symm.trans hXn, by simpa only [countSum_apply, hXn, Sn, hωS] using hmem⟩
    · rintro ⟨hXn, hmem⟩
      exact ⟨by simpa only [countSum_apply, hωX.trans hXn, Sn, hωS] using hmem, hωX.trans hXn⟩
  have hX'_ae : (X' ⁻¹' {n} : Set Ω) =ᵐ[μ] {ω | X ω = n} :=
    hX.ae_eq_mk.mono fun ω hω ↦ by simp [X', hω]
  have hSn'_ae : (Sn' ⁻¹' A : Set Ω) =ᵐ[μ] (Sn ⁻¹' A : Set Ω) :=
    hSn_ae.mono fun ω hω ↦ by simp [Sn', hω]
  have hμ_inter : μ (countSum X Z ⁻¹' A ∩ {ω | X ω = n}) =
      μ {ω | X ω = n} * ((μ.map (Z 0)).convolutionPower n) A := by
    rw [measure_congr hinter_ae,
      hX'Sn'_ind.measure_inter_preimage_eq_mul {n} A (measurableSet_singleton n) hA,
      measure_congr hX'_ae, measure_congr hSn'_ae,
      ← Measure.map_apply_of_aemeasurable hSn_law.aemeasurable hA, hSn_law.map_eq]
  rw [hμ_inter, ← mul_assoc, ENNReal.inv_mul_cancel hn (measure_ne_top μ _), one_mul]

/-- **Probability generating function of `countSum`.** Under a probability measure, for every
$u \in [-1, 1]$, $G_{S(X, Z)}(u) = G_X(G_{Z_0}(u))$. -/
theorem pgf_countSum [IsProbabilityMeasure μ] {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ) {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf (countSum X Z) μ u =
      TauCeti.Probability.pgf X μ (TauCeti.Probability.pgf (Z 0) μ u) := by
  have hlaw := hasLaw_countSum hX hZ hXZ hZi hZid
  rw [TauCeti.Probability.HasLaw.pgf_eq hlaw u,
    pgf_compoundRandomSumMeasure (μ.map X) (μ.map (Z 0)) (abs_le.mp hu),
    TauCeti.Probability.pgf_map (hZ 0), TauCeti.Probability.pgf_map hX]

end LawAndPGF

/-! ### 3. Wald's integrability and first-moment identity -/

section WaldIdentity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def indNat (r n : ℕ) : ℝ≥0∞ := if r < n then 1 else 0

private lemma tsum_indNat (n : ℕ) : (∑' r : ℕ, indNat r n) = (n : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := Finset.range n)]
  · simp [indNat, Finset.filter_true_of_mem fun _ hx ↦ Finset.mem_range.mp hx]
  · intro r hr
    simp only [Finset.mem_range, not_lt] at hr
    simp [indNat, not_lt.mpr hr]

private lemma tsum_indNat_mul (n : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' r : ℕ, indNat r n * f r) = ∑ r ∈ Finset.range n, f r := by
  rw [tsum_eq_sum (s := Finset.range n)]
  · exact Finset.sum_congr rfl fun r hr ↦ by simp [indNat, Finset.mem_range.mp hr]
  · intro r hr
    simp only [Finset.mem_range, not_lt] at hr
    simp [indNat, not_lt.mpr hr]

private lemma enorm_natCast_eq (n : ℕ) : ‖(n : ℝ)‖ₑ = (n : ℝ≥0∞) := by simp

private lemma lintegral_natCast_lt_top {f : Ω → ℕ} (hf : Integrable (fun ω ↦ (f ω : ℝ)) μ) :
    ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ < ⊤ := by
  simpa only [HasFiniteIntegral, enorm_natCast_eq] using hf.hasFiniteIntegral

private lemma lintegral_natCast_sq_lt_top {f : Ω → ℕ}
    (hf : MemLp (fun ω ↦ (f ω : ℝ)) 2 μ) : ∫⁻ ω, (f ω : ℝ≥0∞) ^ 2 ∂μ < ⊤ := by
  simpa only [HasFiniteIntegral, eNorm_pow, enorm_natCast_eq] using
    hf.integrable_sq.hasFiniteIntegral

private lemma lintegral_natCast_mul_lt_top {f g : Ω → ℕ}
    (hfg : Integrable (fun ω ↦ (f ω : ℝ) * (g ω : ℝ)) μ) :
    ∫⁻ ω, (f ω : ℝ≥0∞) * (g ω : ℝ≥0∞) ∂μ < ⊤ := by
  simpa only [HasFiniteIntegral, eNorm_mul, enorm_natCast_eq] using hfg.hasFiniteIntegral

private lemma integral_natCast_eq_toReal_lintegral (f : Ω → ℕ)
    (hf : Integrable (fun ω ↦ (f ω : ℝ)) μ) :
    ∫ ω, (f ω : ℝ) ∂μ = (∫⁻ ω, (f ω : ℝ≥0∞) ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    hf.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr fun ω ↦ by simp [ENNReal.ofReal_natCast])

private lemma integral_natCast_sq_eq_toReal_lintegral (f : Ω → ℕ)
    (hf : Integrable (fun ω ↦ (f ω : ℝ) ^ 2) μ) :
    ∫ ω, (f ω : ℝ) ^ 2 ∂μ = (∫⁻ ω, (f ω : ℝ≥0∞) ^ 2 ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hf.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr fun ω ↦ by
    simp [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast])

private lemma integral_natCast_mul_eq_toReal_lintegral (f g : Ω → ℕ)
    (hfg : Integrable (fun ω ↦ (f ω : ℝ) * (g ω : ℝ)) μ) :
    ∫ ω, (f ω : ℝ) * (g ω : ℝ) ∂μ = (∫⁻ ω, (f ω : ℝ≥0∞) * (g ω : ℝ≥0∞) ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hfg.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr fun ω ↦ by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast])

private lemma lintegral_mul_countSum_eq {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} {W : Ω → ℝ≥0∞}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ) (hW : AEMeasurable W μ)
    (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ)
    (hXZ : IndepFun (fun ω ↦ (X ω, W ω)) (fun ω r ↦ Z r ω) μ) :
    ∫⁻ ω, W ω * (countSum X Z ω : ℝ≥0∞) ∂μ =
      (∫⁻ ω, W ω * (X ω : ℝ≥0∞) ∂μ) * (∫⁻ ω, (Z 0 ω : ℝ≥0∞) ∂μ) := by
  have hsum_pt (ω : Ω) : W ω * (countSum X Z ω : ℝ≥0∞) =
      ∑' r : ℕ, (W ω * indNat r (X ω)) * (Z r ω : ℝ≥0∞) := by
    rw [countSum_apply, Nat.cast_sum, ← tsum_indNat_mul (X ω) (fun r ↦ (Z r ω : ℝ≥0∞)),
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun r ↦ by ring
  have hmeas_left (r : ℕ) : AEMeasurable (fun ω ↦ W ω * indNat r (X ω)) μ :=
    hW.mul ((measurable_of_countable (indNat r)).comp_aemeasurable hX)
  have hmeas_right (r : ℕ) : AEMeasurable (fun ω ↦ (Z r ω : ℝ≥0∞)) μ :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp_aemeasurable (hZ r)
  have hfact (r : ℕ) :
      ∫⁻ ω, (W ω * indNat r (X ω)) * (Z r ω : ℝ≥0∞) ∂μ =
        (∫⁻ ω, W ω * indNat r (X ω) ∂μ) * (∫⁻ ω, (Z 0 ω : ℝ≥0∞) ∂μ) := by
    have hind : IndepFun (fun ω ↦ W ω * indNat r (X ω)) (fun ω ↦ (Z r ω : ℝ≥0∞)) μ :=
      hXZ.comp (measurable_snd.mul ((measurable_of_countable (indNat r)).comp measurable_fst))
        ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_pi_apply r))
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hmeas_left r) (hmeas_right r) hind]
    congr 1
    rw [← lintegral_map' (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable (hZ r),
      (hZid r).map_eq,
      lintegral_map' (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable (hZ 0)]
  calc ∫⁻ ω, W ω * (countSum X Z ω : ℝ≥0∞) ∂μ
      = ∫⁻ ω, ∑' r : ℕ, (W ω * indNat r (X ω)) * (Z r ω : ℝ≥0∞) ∂μ := by simp_rw [hsum_pt]
    _ = ∑' r : ℕ, ∫⁻ ω, (W ω * indNat r (X ω)) * (Z r ω : ℝ≥0∞) ∂μ :=
        lintegral_tsum fun r ↦ (hmeas_left r).fun_mul (hmeas_right r)
    _ = ∑' r : ℕ, (∫⁻ ω, W ω * indNat r (X ω) ∂μ) * (∫⁻ ω, (Z 0 ω : ℝ≥0∞) ∂μ) :=
        tsum_congr hfact
    _ = (∑' r : ℕ, ∫⁻ ω, W ω * indNat r (X ω) ∂μ) * (∫⁻ ω, (Z 0 ω : ℝ≥0∞) ∂μ) :=
        ENNReal.tsum_mul_right
    _ = (∫⁻ ω, ∑' r : ℕ, W ω * indNat r (X ω) ∂μ) * (∫⁻ ω, (Z 0 ω : ℝ≥0∞) ∂μ) := by
        rw [lintegral_tsum hmeas_left]
    _ = (∫⁻ ω, W ω * (X ω : ℝ≥0∞) ∂μ) * (∫⁻ ω, (Z 0 ω : ℝ≥0∞) ∂μ) := by
        congr 1
        exact lintegral_congr fun ω ↦ by rw [ENNReal.tsum_mul_left, tsum_indNat]

private lemma lintegral_countSum_eq {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ) :
    ∫⁻ ω, (countSum X Z ω : ℝ≥0∞) ∂μ =
      (∫⁻ ω, (Z 0 ω : ℝ≥0∞) ∂μ) * (∫⁻ ω, (X ω : ℝ≥0∞) ∂μ) := by
  have h := lintegral_mul_countSum_eq hX hZ
    (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ (1 : ℝ≥0∞)) μ) hZid
    (hXZ.comp (measurable_id.prodMk measurable_const) measurable_id)
  simpa only [one_mul, mul_one, mul_comm] using h

/-- **Wald integrability.** If `X` and `Z 0` are integrable, `X` is independent of `(Z_r)`, and
the `Z_r` are identically distributed, then `countSum X Z` is integrable. -/
theorem integrable_countSum {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ)
    (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) (hZ1 : Integrable (fun ω ↦ (Z 0 ω : ℝ)) μ) :
    Integrable (fun ω ↦ (countSum X Z ω : ℝ)) μ := by
  refine ⟨((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
    (aemeasurable_countSum hX hZ)).aestronglyMeasurable, ?_⟩
  change ∫⁻ ω, ‖(countSum X Z ω : ℝ)‖ₑ ∂μ < ⊤
  simp_rw [enorm_natCast_eq]
  rw [lintegral_countSum_eq hX hZ hXZ hZid]
  exact ENNReal.mul_lt_top (lintegral_natCast_lt_top hZ1) (lintegral_natCast_lt_top hX1)

/-- **Wald's identity.** If `X` and `Z 0` are integrable, `X` is independent of `(Z_r)`, and the
`Z_r` are identically distributed, then $\mathbb{E}[S(X, Z)] = \mathbb{E}[Z_0]\,\mathbb{E}[X]$. -/
theorem integral_countSum {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ)
    (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) (hZ1 : Integrable (fun ω ↦ (Z 0 ω : ℝ)) μ) :
    ∫ ω, (countSum X Z ω : ℝ) ∂μ = (∫ ω, (Z 0 ω : ℝ) ∂μ) * (∫ ω, (X ω : ℝ) ∂μ) := by
  have hS1 := integrable_countSum hX hZ hXZ hZid hX1 hZ1
  rw [integral_natCast_eq_toReal_lintegral (countSum X Z) hS1,
    integral_natCast_eq_toReal_lintegral (Z 0) hZ1,
    integral_natCast_eq_toReal_lintegral X hX1,
    lintegral_countSum_eq hX hZ hXZ hZid, ENNReal.toReal_mul]

end WaldIdentity

/-! ### 4. Second moment, Blackwell–Girshick variance, and bivariate cross-covariance -/

section SecondMomentAndCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma filter_eq_range_prod (a b : ℕ) :
    ((Finset.range a ×ˢ Finset.range b).filter (fun p : ℕ × ℕ ↦ p.1 = p.2)) =
      (Finset.range (min a b)).image (fun r ↦ (r, r)) := by
  ext ⟨r₁, r₂⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
    lt_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨r₁, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨r, ⟨h1, h2⟩, hreq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hreq; exact ⟨⟨h1, h2⟩, rfl⟩

private lemma card_prod_filter_ne {a b : ℕ} :
    ((Finset.range a ×ˢ Finset.range b).filter (fun p : ℕ × ℕ ↦ p.1 ≠ p.2)).card =
      a * b - min a b := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range a ×ˢ Finset.range b) (p := fun p : ℕ × ℕ ↦ p.1 = p.2)
  rw [Finset.card_product, Finset.card_range, Finset.card_range, filter_eq_range_prod,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range,
    add_comm] at hsplit
  simpa only [ne_eq] using Nat.eq_sub_of_add_eq hsplit

private lemma sum_prod_range_split_diag (a b : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ r₁ ∈ Finset.range a, ∑ r₂ ∈ Finset.range b, f r₁ r₂ =
      ∑ r ∈ Finset.range (min a b), f r r +
        ∑ p ∈ (Finset.range a ×ˢ Finset.range b).filter (fun p : ℕ × ℕ ↦ p.1 ≠ p.2),
          f p.1 p.2 := by
  rw [← Finset.sum_product']
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.range a ×ˢ Finset.range b) (fun p : ℕ × ℕ ↦ p.1 = p.2) (fun p ↦ f p.1 p.2)
  rw [← hsplit, filter_eq_range_prod, Finset.sum_image]
  intro _ _ _ _ h
  exact (Prod.mk.inj h).1

private lemma offDiag_indNat_eq_zero {a b : ℕ} {p : {p : ℕ × ℕ // p.1 ≠ p.2}}
    (hp : p ∉ (Finset.range a ×ˢ Finset.range b).subtype (fun p : ℕ × ℕ ↦ p.1 ≠ p.2)) :
    indNat p.1.1 a * indNat p.1.2 b = 0 := by
  by_cases h1 : p.1.1 < a <;> by_cases h2 : p.1.2 < b
  · exact absurd (Finset.mem_subtype.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩)) hp
  · simp [indNat, h2]
  · simp [indNat, h1]
  · simp [indNat, h1, h2]

private lemma tsum_offDiag_indNat (a b : ℕ) :
    (∑' p : {p : ℕ × ℕ // p.1 ≠ p.2}, indNat p.1.1 a * indNat p.1.2 b) =
      ((a * b - min a b : ℕ) : ℝ≥0∞) := by
  let s : Finset {p : ℕ × ℕ // p.1 ≠ p.2} :=
    (Finset.range a ×ˢ Finset.range b).subtype (fun p : ℕ × ℕ ↦ p.1 ≠ p.2)
  rw [tsum_eq_sum (s := s)]
  · have hsum : ∑ p ∈ s, indNat p.1.1 a * indNat p.1.2 b = ∑ _p ∈ s, (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [s, Finset.mem_subtype, Finset.mem_product, Finset.mem_range] at hp
      simp [indNat, hp.1, hp.2]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp only [s, Finset.card_subtype, card_prod_filter_ne]
  · exact fun p hp ↦ offDiag_indNat_eq_zero hp

private lemma tsum_offDiag_indNat_mul (a b : ℕ) (f : ℕ → ℕ → ℝ≥0∞) :
    (∑' p : {p : ℕ × ℕ // p.1 ≠ p.2}, (indNat p.1.1 a * indNat p.1.2 b) * f p.1.1 p.1.2) =
      ∑ p ∈ (Finset.range a ×ˢ Finset.range b).filter (fun p : ℕ × ℕ ↦ p.1 ≠ p.2),
        f p.1 p.2 := by
  let s : Finset {p : ℕ × ℕ // p.1 ≠ p.2} :=
    (Finset.range a ×ˢ Finset.range b).subtype (fun p : ℕ × ℕ ↦ p.1 ≠ p.2)
  rw [tsum_eq_sum (s := s)]
  · have hcongr : ∑ p ∈ s, (indNat p.1.1 a * indNat p.1.2 b) * f p.1.1 p.1.2 =
        ∑ p ∈ s, f p.1.1 p.1.2 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [s, Finset.mem_subtype, Finset.mem_product, Finset.mem_range] at hp
      simp [indNat, hp.1, hp.2]
    rw [hcongr]
    exact Finset.sum_subtype_eq_sum_filter (fun p : ℕ × ℕ ↦ f p.1 p.2)
  · intro p hp
    rw [offDiag_indNat_eq_zero hp, zero_mul]

private lemma lintegral_diag_term_eq {X₁ X₂ : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX₁ : AEMeasurable X₁ μ) (hX₂ : AEMeasurable X₂ μ)
    (hZ₁ : ∀ r, AEMeasurable (Z₁ r) μ) (hZ₂ : ∀ r, AEMeasurable (Z₂ r) μ)
    (hZpair_id : ∀ r, IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 0 ω, Z₂ 0 ω)) μ μ)
    (hXZ : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω r ↦ (Z₁ r ω, Z₂ r ω)) μ) (r : ℕ) :
    ∫⁻ ω, indNat r (min (X₁ ω) (X₂ ω)) * ((Z₁ r ω : ℝ≥0∞) * (Z₂ r ω : ℝ≥0∞)) ∂μ =
      (∫⁻ ω, indNat r (min (X₁ ω) (X₂ ω)) ∂μ) *
        (∫⁻ ω, (Z₁ 0 ω : ℝ≥0∞) * (Z₂ 0 ω : ℝ≥0∞) ∂μ) := by
  have hφ : Measurable fun q : ℕ × ℕ ↦ indNat r (min q.1 q.2) := measurable_of_countable _
  have hψ : Measurable fun z : ℕ → ℕ × ℕ ↦ ((z r).1 : ℝ≥0∞) * ((z r).2 : ℝ≥0∞) :=
    (measurable_of_countable fun q : ℕ × ℕ ↦ (q.1 : ℝ≥0∞) * (q.2 : ℝ≥0∞)).comp
      (measurable_pi_apply r)
  have hleft : AEMeasurable (fun ω ↦ indNat r (min (X₁ ω) (X₂ ω))) μ :=
    (measurable_of_countable (indNat r)).comp_aemeasurable (hX₁.min hX₂)
  have hright : AEMeasurable (fun ω ↦ (Z₁ r ω : ℝ≥0∞) * (Z₂ r ω : ℝ≥0∞)) μ :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp_aemeasurable (hZ₁ r)).fun_mul
      ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp_aemeasurable (hZ₂ r))
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hleft hright (hXZ.comp hφ hψ)]
  congr 1
  have hmul : Measurable fun q : ℕ × ℕ ↦ (q.1 : ℝ≥0∞) * (q.2 : ℝ≥0∞) := measurable_of_countable _
  rw [← lintegral_map' hmul.aemeasurable ((hZ₁ r).prodMk (hZ₂ r)), (hZpair_id r).map_eq,
    lintegral_map' hmul.aemeasurable ((hZ₁ 0).prodMk (hZ₂ 0))]

private lemma lintegral_offDiag_term_eq {X₁ X₂ : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX₁ : AEMeasurable X₁ μ) (hX₂ : AEMeasurable X₂ μ)
    (hZ₁ : ∀ r, AEMeasurable (Z₁ r) μ) (hZ₂ : ∀ r, AEMeasurable (Z₂ r) μ)
    (hZpair_i : iIndepFun (fun r ω ↦ (Z₁ r ω, Z₂ r ω)) μ)
    (hZpair_id : ∀ r, IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 0 ω, Z₂ 0 ω)) μ μ)
    (hXZ : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω r ↦ (Z₁ r ω, Z₂ r ω)) μ)
    (p : {p : ℕ × ℕ // p.1 ≠ p.2}) :
    ∫⁻ ω, (indNat p.1.1 (X₁ ω) * indNat p.1.2 (X₂ ω)) *
        ((Z₁ p.1.1 ω : ℝ≥0∞) * (Z₂ p.1.2 ω : ℝ≥0∞)) ∂μ =
      (∫⁻ ω, indNat p.1.1 (X₁ ω) * indNat p.1.2 (X₂ ω) ∂μ) *
        ((∫⁻ ω, (Z₁ 0 ω : ℝ≥0∞) ∂μ) * (∫⁻ ω, (Z₂ 0 ω : ℝ≥0∞) ∂μ)) := by
  have hφ : Measurable fun q : ℕ × ℕ ↦ indNat p.1.1 q.1 * indNat p.1.2 q.2 :=
    measurable_of_countable _
  have hψ : Measurable fun z : ℕ → ℕ × ℕ ↦ ((z p.1.1).1 : ℝ≥0∞) * ((z p.1.2).2 : ℝ≥0∞) := by
    simpa only [Function.comp_def] using
      (measurable_of_countable fun q : ℕ × ℕ ↦ (q.1 : ℝ≥0∞) * (q.2 : ℝ≥0∞)).comp
        ((measurable_fst.comp (measurable_pi_apply p.1.1)).prodMk
          (measurable_snd.comp (measurable_pi_apply p.1.2)))
  have hleft : AEMeasurable (fun ω ↦ indNat p.1.1 (X₁ ω) * indNat p.1.2 (X₂ ω)) μ :=
    ((measurable_of_countable (indNat p.1.1)).comp_aemeasurable hX₁).fun_mul
      ((measurable_of_countable (indNat p.1.2)).comp_aemeasurable hX₂)
  have hZ1_enn : AEMeasurable (fun ω ↦ (Z₁ p.1.1 ω : ℝ≥0∞)) μ :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp_aemeasurable (hZ₁ p.1.1)
  have hZ2_enn : AEMeasurable (fun ω ↦ (Z₂ p.1.2 ω : ℝ≥0∞)) μ :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp_aemeasurable (hZ₂ p.1.2)
  have hind2 : IndepFun (fun ω ↦ (Z₁ p.1.1 ω : ℝ≥0∞)) (fun ω ↦ (Z₂ p.1.2 ω : ℝ≥0∞)) μ :=
    (hZpair_i.indepFun p.2).comp
      ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp measurable_fst)
      ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp measurable_snd)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hleft (hZ1_enn.fun_mul hZ2_enn)
      (hXZ.comp hφ hψ),
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hZ1_enn hZ2_enn hind2]
  congr 1
  have hZ1_id : IdentDistrib (Z₁ p.1.1) (Z₁ 0) μ μ := (hZpair_id p.1.1).comp measurable_fst
  have hZ2_id : IdentDistrib (Z₂ p.1.2) (Z₂ 0) μ μ := (hZpair_id p.1.2).comp measurable_snd
  congr 1
  · rw [← lintegral_map' (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable
      (hZ₁ p.1.1), hZ1_id.map_eq,
      lintegral_map' (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable (hZ₁ 0)]
  · rw [← lintegral_map' (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable
      (hZ₂ p.1.2), hZ2_id.map_eq,
      lintegral_map' (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable (hZ₂ 0)]

private lemma lintegral_countSum_mul_countSum {X₁ X₂ : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    (hX₁ : AEMeasurable X₁ μ) (hX₂ : AEMeasurable X₂ μ)
    (hZ₁ : ∀ r, AEMeasurable (Z₁ r) μ) (hZ₂ : ∀ r, AEMeasurable (Z₂ r) μ)
    (hZpair_i : iIndepFun (fun r ω ↦ (Z₁ r ω, Z₂ r ω)) μ)
    (hZpair_id : ∀ r, IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 0 ω, Z₂ 0 ω)) μ μ)
    (hXZ : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω r ↦ (Z₁ r ω, Z₂ r ω)) μ) :
    ∫⁻ ω, (countSum X₁ Z₁ ω : ℝ≥0∞) * (countSum X₂ Z₂ ω : ℝ≥0∞) ∂μ =
      (∫⁻ ω, (min (X₁ ω) (X₂ ω) : ℝ≥0∞) ∂μ) *
        (∫⁻ ω, (Z₁ 0 ω : ℝ≥0∞) * (Z₂ 0 ω : ℝ≥0∞) ∂μ) +
      (∫⁻ ω, ((X₁ ω * X₂ ω - min (X₁ ω) (X₂ ω) : ℕ) : ℝ≥0∞) ∂μ) *
        ((∫⁻ ω, (Z₁ 0 ω : ℝ≥0∞) ∂μ) * (∫⁻ ω, (Z₂ 0 ω : ℝ≥0∞) ∂μ)) := by
  have hpt (ω : Ω) :
      (countSum X₁ Z₁ ω : ℝ≥0∞) * (countSum X₂ Z₂ ω : ℝ≥0∞) =
        (∑' r : ℕ, indNat r (min (X₁ ω) (X₂ ω)) * ((Z₁ r ω : ℝ≥0∞) * (Z₂ r ω : ℝ≥0∞))) +
          ∑' p : {p : ℕ × ℕ // p.1 ≠ p.2},
            (indNat p.1.1 (X₁ ω) * indNat p.1.2 (X₂ ω)) *
              ((Z₁ p.1.1 ω : ℝ≥0∞) * (Z₂ p.1.2 ω : ℝ≥0∞)) := by
    have hnat : countSum X₁ Z₁ ω * countSum X₂ Z₂ ω =
        (∑ r ∈ Finset.range (min (X₁ ω) (X₂ ω)), Z₁ r ω * Z₂ r ω) +
          ∑ p ∈ (Finset.range (X₁ ω) ×ˢ Finset.range (X₂ ω)).filter
            (fun p : ℕ × ℕ ↦ p.1 ≠ p.2), Z₁ p.1 ω * Z₂ p.2 ω := by
      rw [countSum_apply, countSum_apply, Finset.sum_mul_sum, sum_prod_range_split_diag]
    rw [← Nat.cast_mul, hnat, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    simp_rw [Nat.cast_mul]
    rw [tsum_indNat_mul (min (X₁ ω) (X₂ ω)) (fun r ↦ (Z₁ r ω : ℝ≥0∞) * (Z₂ r ω : ℝ≥0∞)),
      tsum_offDiag_indNat_mul (X₁ ω) (X₂ ω) (fun r₁ r₂ ↦ (Z₁ r₁ ω : ℝ≥0∞) * (Z₂ r₂ ω : ℝ≥0∞))]
  have hZ1_enn (r : ℕ) : AEMeasurable (fun ω ↦ (Z₁ r ω : ℝ≥0∞)) μ :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp_aemeasurable (hZ₁ r)
  have hZ2_enn (r : ℕ) : AEMeasurable (fun ω ↦ (Z₂ r ω : ℝ≥0∞)) μ :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp_aemeasurable (hZ₂ r)
  have hdiag_ind_meas (r : ℕ) : AEMeasurable (fun ω ↦ indNat r (min (X₁ ω) (X₂ ω))) μ :=
    (measurable_of_countable (indNat r)).comp_aemeasurable (hX₁.min hX₂)
  have hoff_ind_meas (p : {p : ℕ × ℕ // p.1 ≠ p.2}) :
      AEMeasurable (fun ω ↦ indNat p.1.1 (X₁ ω) * indNat p.1.2 (X₂ ω)) μ :=
    ((measurable_of_countable (indNat p.1.1)).comp_aemeasurable hX₁).fun_mul
      ((measurable_of_countable (indNat p.1.2)).comp_aemeasurable hX₂)
  have hmin_enn : ∀ ω, ((min (X₁ ω) (X₂ ω) : ℕ) : ℝ≥0∞) = min (X₁ ω : ℝ≥0∞) (X₂ ω : ℝ≥0∞) :=
    fun _ ↦ (Nat.mono_cast (α := ℝ≥0∞)).map_min
  have hdiag_sum :
      ∫⁻ ω, ∑' r : ℕ, indNat r (min (X₁ ω) (X₂ ω)) * ((Z₁ r ω : ℝ≥0∞) * (Z₂ r ω : ℝ≥0∞)) ∂μ =
        (∫⁻ ω, min (X₁ ω : ℝ≥0∞) (X₂ ω : ℝ≥0∞) ∂μ) *
          (∫⁻ ω, (Z₁ 0 ω : ℝ≥0∞) * (Z₂ 0 ω : ℝ≥0∞) ∂μ) := by
    rw [lintegral_tsum fun r ↦ (hdiag_ind_meas r).fun_mul ((hZ1_enn r).fun_mul (hZ2_enn r))]
    simp_rw [lintegral_diag_term_eq hX₁ hX₂ hZ₁ hZ₂ hZpair_id hXZ, ENNReal.tsum_mul_right,
      ← lintegral_tsum hdiag_ind_meas, tsum_indNat, hmin_enn]
  have hoff_sum :
      ∫⁻ ω, ∑' p : {p : ℕ × ℕ // p.1 ≠ p.2},
          (indNat p.1.1 (X₁ ω) * indNat p.1.2 (X₂ ω)) *
            ((Z₁ p.1.1 ω : ℝ≥0∞) * (Z₂ p.1.2 ω : ℝ≥0∞)) ∂μ =
        (∫⁻ ω, ((X₁ ω * X₂ ω - min (X₁ ω) (X₂ ω) : ℕ) : ℝ≥0∞) ∂μ) *
          ((∫⁻ ω, (Z₁ 0 ω : ℝ≥0∞) ∂μ) * (∫⁻ ω, (Z₂ 0 ω : ℝ≥0∞) ∂μ)) := by
    rw [lintegral_tsum fun p ↦ (hoff_ind_meas p).fun_mul ((hZ1_enn p.1.1).fun_mul (hZ2_enn p.1.2))]
    simp_rw [lintegral_offDiag_term_eq hX₁ hX₂ hZ₁ hZ₂ hZpair_i hZpair_id hXZ,
      ENNReal.tsum_mul_right, ← lintegral_tsum hoff_ind_meas, tsum_offDiag_indNat]
  have hdiag_aesm : AEMeasurable
      (fun ω ↦ ∑' r : ℕ, indNat r (min (X₁ ω) (X₂ ω)) * ((Z₁ r ω : ℝ≥0∞) * (Z₂ r ω : ℝ≥0∞))) μ :=
    AEMeasurable.tsum fun r ↦ (hdiag_ind_meas r).fun_mul ((hZ1_enn r).fun_mul (hZ2_enn r))
  simp_rw [hpt]
  rw [lintegral_add_left' hdiag_aesm, hdiag_sum, hoff_sum]

private lemma lintegral_countSum_sq {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ) :
    ∫⁻ ω, (countSum X Z ω : ℝ≥0∞) ^ 2 ∂μ =
      (∫⁻ ω, (X ω : ℝ≥0∞) ∂μ) * (∫⁻ ω, (Z 0 ω : ℝ≥0∞) ^ 2 ∂μ) +
        (∫⁻ ω, ((X ω * X ω - X ω : ℕ) : ℝ≥0∞) ∂μ) * (∫⁻ ω, (Z 0 ω : ℝ≥0∞) ∂μ) ^ 2 := by
  have h := lintegral_countSum_mul_countSum hX hX hZ hZ
    (hZi.comp (fun _ n ↦ (n, n)) (fun _ ↦ measurable_id.prodMk measurable_id))
    (fun r ↦ (hZid r).comp (measurable_id.prodMk measurable_id))
    (hXZ.comp (measurable_id.prodMk measurable_id)
      (Measurable.of_eval fun r ↦ (measurable_pi_apply r).prodMk (measurable_pi_apply r)))
  simpa only [min_self, ← pow_two] using h

private lemma lintegral_mul_sub_self_lt_top {X : Ω → ℕ} (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) :
    ∫⁻ ω, ((X ω * X ω - X ω : ℕ) : ℝ≥0∞) ∂μ < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (lintegral_natCast_sq_lt_top hX2)
  calc ((X ω * X ω - X ω : ℕ) : ℝ≥0∞) ≤ ((X ω * X ω : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Nat.sub_le (X ω * X ω) (X ω)
    _ = (X ω : ℝ≥0∞) ^ 2 := by rw [Nat.cast_mul, sq]

/-- **Second-moment closure.** If `X` and `Z 0` belong to $L^2(\mu)$, `X` is independent of the
i.i.d. counting sequence `(Z_r)`, then `countSum X Z` belongs to $L^2(\mu)$. -/
theorem memLp_two_countSum [IsProbabilityMeasure μ] {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hZ2 : MemLp (fun ω ↦ (Z 0 ω : ℝ)) 2 μ) :
    MemLp (fun ω ↦ (countSum X Z ω : ℝ)) 2 μ := by
  have hS_aesm : AEStronglyMeasurable (fun ω ↦ (countSum X Z ω : ℝ)) μ :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
      (aemeasurable_countSum hX hZ)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hS_aesm]
  refine ⟨hS_aesm.pow 2, ?_⟩
  change ∫⁻ ω, ‖(countSum X Z ω : ℝ) ^ 2‖ₑ ∂μ < ⊤
  simp_rw [eNorm_pow, enorm_natCast_eq]
  rw [lintegral_countSum_sq hX hZ hXZ hZi hZid]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (lintegral_natCast_lt_top (hX2.integrable one_le_two))
      (lintegral_natCast_sq_lt_top hZ2),
    ENNReal.mul_lt_top (lintegral_mul_sub_self_lt_top hX2)
      (ENNReal.pow_lt_top (lintegral_natCast_lt_top (hZ2.integrable one_le_two)))⟩

/-- **Second moment of `countSum`.** Under `L²` hypotheses,
$\mathbb{E}[S(X, Z)^2] = \mathbb{E}[Z_0^2]\,\mathbb{E}[X] +
(\mathbb{E}[Z_0])^2\,\mathbb{E}[X^2 - X]$. -/
theorem integral_sq_countSum [IsProbabilityMeasure μ] {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hZ2 : MemLp (fun ω ↦ (Z 0 ω : ℝ)) 2 μ) :
    ∫ ω, (countSum X Z ω : ℝ) ^ 2 ∂μ =
      (∫ ω, (Z 0 ω : ℝ) ^ 2 ∂μ) * (∫ ω, (X ω : ℝ) ∂μ) +
        (∫ ω, (Z 0 ω : ℝ) ∂μ) ^ 2 * (∫ ω, ((X ω : ℝ) ^ 2 - (X ω : ℝ)) ∂μ) := by
  have hS2 := memLp_two_countSum hX hZ hXZ hZi hZid hX2 hZ2
  have hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ := hX2.integrable one_le_two
  have hZ1 : Integrable (fun ω ↦ (Z 0 ω : ℝ)) μ := hZ2.integrable one_le_two
  have hsub_eq : (∫⁻ ω, ((X ω * X ω - X ω : ℕ) : ℝ≥0∞) ∂μ).toReal =
      ∫ ω, ((X ω : ℝ) ^ 2 - (X ω : ℝ)) ∂μ := by
    have hcast : ∀ ω, (((X ω * X ω - X ω : ℕ) : ℝ)) = (X ω : ℝ) ^ 2 - (X ω : ℝ) := fun ω ↦ by
      rw [Nat.cast_sub (Nat.le_mul_self (X ω)), Nat.cast_mul, sq]
    rw [← integral_natCast_eq_toReal_lintegral (fun ω ↦ X ω * X ω - X ω)
      ((hX2.integrable_sq.sub hX1).congr (Eventually.of_forall fun ω ↦ (hcast ω).symm))]
    exact integral_congr_ae (Eventually.of_forall hcast)
  rw [integral_natCast_sq_eq_toReal_lintegral (countSum X Z) hS2.integrable_sq,
    lintegral_countSum_sq hX hZ hXZ hZi hZid,
    ENNReal.toReal_add (ENNReal.mul_ne_top (lintegral_natCast_lt_top hX1).ne
      (lintegral_natCast_sq_lt_top hZ2).ne)
      (ENNReal.mul_ne_top (lintegral_mul_sub_self_lt_top hX2).ne
        (ENNReal.pow_lt_top (lintegral_natCast_lt_top hZ1)).ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ← integral_natCast_eq_toReal_lintegral X hX1,
    ← integral_natCast_sq_eq_toReal_lintegral (Z 0) hZ2.integrable_sq,
    ← integral_natCast_eq_toReal_lintegral (Z 0) hZ1, hsub_eq]
  ring

/-- **Blackwell–Girshick variance formula.** Under `L²` hypotheses,
$\mathrm{Var}(S(X, Z)) = \mathrm{Var}(Z_0)\,\mathbb{E}[X] +
(\mathbb{E}[Z_0])^2\,\mathrm{Var}(X)$. -/
theorem variance_countSum [IsProbabilityMeasure μ] {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hXZ : IndepFun X (fun ω r ↦ Z r ω) μ) (hZi : iIndepFun Z μ)
    (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hZ2 : MemLp (fun ω ↦ (Z 0 ω : ℝ)) 2 μ) :
    Var[fun ω ↦ (countSum X Z ω : ℝ); μ] =
      Var[fun ω ↦ (Z 0 ω : ℝ); μ] * (∫ ω, (X ω : ℝ) ∂μ) +
        (∫ ω, (Z 0 ω : ℝ) ∂μ) ^ 2 * Var[fun ω ↦ (X ω : ℝ); μ] := by
  have hS2 := memLp_two_countSum hX hZ hXZ hZi hZid hX2 hZ2
  have hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ := hX2.integrable one_le_two
  have hZ1 : Integrable (fun ω ↦ (Z 0 ω : ℝ)) μ := hZ2.integrable one_le_two
  rw [variance_eq_sub hS2, variance_eq_sub hZ2, variance_eq_sub hX2]
  simp only [Pi.pow_apply]
  rw [integral_sq_countSum hX hZ hXZ hZi hZid hX2 hZ2,
    integral_countSum hX hZ hXZ hZid hX1 hZ1, integral_sub hX2.integrable_sq hX1]
  ring

private lemma lintegral_nnreal_mul_countSum_toReal {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} {W : Ω → ℝ≥0}
    (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ) (hW : AEMeasurable W μ)
    (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ)
    (hXZ : IndepFun (fun ω ↦ (X ω, W ω)) (fun ω r ↦ Z r ω) μ)
    (hWX : Integrable (fun ω ↦ (W ω : ℝ) * (X ω : ℝ)) μ)
    (hZ1 : Integrable (fun ω ↦ (Z 0 ω : ℝ)) μ) :
    Integrable (fun ω ↦ (W ω : ℝ) * (countSum X Z ω : ℝ)) μ ∧
      ∫ ω, (W ω : ℝ) * (countSum X Z ω : ℝ) ∂μ =
        (∫ ω, (W ω : ℝ) * (X ω : ℝ) ∂μ) * (∫ ω, (Z 0 ω : ℝ) ∂μ) := by
  have hW_enn : AEMeasurable (fun ω ↦ (W ω : ℝ≥0∞)) μ :=
    measurable_coe_nnreal_ennreal.comp_aemeasurable hW
  have hlint := lintegral_mul_countSum_eq hX hZ hW_enn hZid
    (hXZ.comp (measurable_fst.prodMk (measurable_coe_nnreal_ennreal.comp measurable_snd))
      measurable_id)
  have hltWX : ∫⁻ ω, (W ω : ℝ≥0∞) * (X ω : ℝ≥0∞) ∂μ < ⊤ := by
    simpa only [HasFiniteIntegral, eNorm_mul, Real.eNorm_of_nonneg (W _).coe_nonneg,
      ENNReal.ofReal_coe_nnreal, enorm_natCast_eq] using hWX.hasFiniteIntegral
  have hWS_aesm : AEStronglyMeasurable (fun ω ↦ (W ω : ℝ) * (countSum X Z ω : ℝ)) μ :=
    ((measurable_coe_nnreal_real.comp_aemeasurable hW).mul
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
        (aemeasurable_countSum hX hZ))).aestronglyMeasurable
  have hWS_int : Integrable (fun ω ↦ (W ω : ℝ) * (countSum X Z ω : ℝ)) μ := by
    refine ⟨hWS_aesm, ?_⟩
    change ∫⁻ ω, ‖(W ω : ℝ) * (countSum X Z ω : ℝ)‖ₑ ∂μ < ⊤
    have heq : (fun ω ↦ ‖(W ω : ℝ) * (countSum X Z ω : ℝ)‖ₑ) =
        fun ω ↦ (W ω : ℝ≥0∞) * (countSum X Z ω : ℝ≥0∞) := by
      ext ω
      rw [eNorm_mul, Real.eNorm_of_nonneg (W ω).coe_nonneg, ENNReal.ofReal_coe_nnreal,
        enorm_natCast_eq]
    rw [heq, hlint]
    exact ENNReal.mul_lt_top hltWX (lintegral_natCast_lt_top hZ1)
  refine ⟨hWS_int, ?_⟩
  have htoReal (f : Ω → ℕ) (hf : Integrable (fun ω ↦ (W ω : ℝ) * (f ω : ℝ)) μ) :
      ∫ ω, (W ω : ℝ) * (f ω : ℝ) ∂μ = (∫⁻ ω, (W ω : ℝ≥0∞) * (f ω : ℝ≥0∞) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ mul_nonneg (W _).coe_nonneg (Nat.cast_nonneg _))
      hf.aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_congr fun ω ↦ by
      rw [ENNReal.ofReal_mul (W ω).coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast])
  rw [htoReal (countSum X Z) hWS_int, htoReal X hWX, hlint, ENNReal.toReal_mul,
    ← integral_natCast_eq_toReal_lintegral (Z 0) hZ1]

private lemma covariance_eq_sub_of_integrable [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    cov[f, g; μ] = (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
  rw [covariance]
  have hsub1 : Integrable (fun ω ↦ f ω * g ω - f ω * ∫ ω', g ω' ∂μ) μ := hfg.sub (hf.mul_const _)
  have hsub2 : Integrable (fun ω ↦ (∫ ω', f ω' ∂μ) * g ω -
      (∫ ω', f ω' ∂μ) * ∫ ω', g ω' ∂μ) μ := (hg.const_mul _).sub (integrable_const _)
  have hexp (ω : Ω) : (f ω - ∫ ω', f ω' ∂μ) * (g ω - ∫ ω', g ω' ∂μ) =
      (f ω * g ω - f ω * ∫ ω', g ω' ∂μ) -
        ((∫ ω', f ω' ∂μ) * g ω - (∫ ω', f ω' ∂μ) * ∫ ω', g ω' ∂μ) := by ring
  simp_rw [hexp]
  rw [integral_sub hsub1 hsub2, integral_sub hfg (hf.mul_const _),
    integral_sub (hg.const_mul _) (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

private lemma memLp_two_toNNReal_of_le {Y : Ω → ℝ} (hY2 : MemLp Y 2 μ) {f : Ω → ℝ≥0}
    (hf : AEMeasurable f μ) (hle : ∀ ω, (f ω : ℝ) ≤ |Y ω|) :
    MemLp (fun ω ↦ (f ω : ℝ)) 2 μ := by
  refine hY2.of_le ((measurable_coe_nnreal_real.comp_aemeasurable hf).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (f ω).coe_nonneg, Real.norm_eq_abs]
  exact hle ω

/-- **Covariance with an external variable (right argument).** For any square-integrable
real-valued `Y` such that `(X, Y)` is independent of `(Z_r)`,
$\mathrm{Cov}(Y, S(X, Z)) = \mathbb{E}[Z_0]\,\mathrm{Cov}(Y, X)$. -/
theorem covariance_countSum_right [IsProbabilityMeasure μ] {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    {Y : Ω → ℝ} (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hY : AEMeasurable Y μ) (hXZ : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω r ↦ Z r ω) μ)
    (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hZ2 : MemLp (fun ω ↦ (Z 0 ω : ℝ)) 2 μ)
    (hY2 : MemLp Y 2 μ) :
    cov[Y, fun ω ↦ (countSum X Z ω : ℝ); μ] =
      (∫ ω, (Z 0 ω : ℝ) ∂μ) * cov[Y, fun ω ↦ (X ω : ℝ); μ] := by
  let Yp : Ω → ℝ≥0 := fun ω ↦ (Y ω).toNNReal
  let Ym : Ω → ℝ≥0 := fun ω ↦ (-Y ω).toNNReal
  have hYp_meas : AEMeasurable Yp μ := measurable_real_toNNReal.comp_aemeasurable hY
  have hYm_meas : AEMeasurable Ym μ := measurable_real_toNNReal.comp_aemeasurable hY.neg
  have hYp2 : MemLp (fun ω ↦ (Yp ω : ℝ)) 2 μ :=
    memLp_two_toNNReal_of_le hY2 hYp_meas fun ω ↦ max_le (le_abs_self _) (abs_nonneg _)
  have hYm2 : MemLp (fun ω ↦ (Ym ω : ℝ)) 2 μ :=
    memLp_two_toNNReal_of_le hY2 hYm_meas fun ω ↦ max_le (neg_le_abs _) (abs_nonneg _)
  have hYpX : Integrable (fun ω ↦ (Yp ω : ℝ) * (X ω : ℝ)) μ := hYp2.integrable_mul hX2
  have hYmX : Integrable (fun ω ↦ (Ym ω : ℝ) * (X ω : ℝ)) μ := hYm2.integrable_mul hX2
  have hZ1 : Integrable (fun ω ↦ (Z 0 ω : ℝ)) μ := hZ2.integrable one_le_two
  have hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ := hX2.integrable one_le_two
  have hXZ' : IndepFun X (fun ω r ↦ Z r ω) μ := hXZ.comp measurable_fst measurable_id
  obtain ⟨hYpS_int, hYpS_eq⟩ := lintegral_nnreal_mul_countSum_toReal hX hZ hYp_meas hZid
    (hXZ.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)) measurable_id)
    hYpX hZ1
  obtain ⟨hYmS_int, hYmS_eq⟩ := lintegral_nnreal_mul_countSum_toReal hX hZ hYm_meas hZid
    (hXZ.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd.neg))
      measurable_id) hYmX hZ1
  have hY_split (ω : Ω) : Y ω = (Yp ω : ℝ) - (Ym ω : ℝ) := by simp [Yp, Ym, Real.coe_toNNReal']
  have hYS_int : Integrable (fun ω ↦ Y ω * (countSum X Z ω : ℝ)) μ :=
    (hYpS_int.sub hYmS_int).congr (Eventually.of_forall fun ω ↦ by simp [hY_split ω, sub_mul])
  have hYS_eq : ∫ ω, Y ω * (countSum X Z ω : ℝ) ∂μ =
      (∫ ω, Y ω * (X ω : ℝ) ∂μ) * (∫ ω, (Z 0 ω : ℝ) ∂μ) := by
    simp_rw [hY_split, sub_mul]
    rw [integral_sub hYpS_int hYmS_int, hYpS_eq, hYmS_eq, integral_sub hYpX hYmX]
    ring
  rw [covariance_eq_sub_of_integrable (hY2.integrable one_le_two)
      (integrable_countSum hX hZ hXZ' hZid hX1 hZ1) hYS_int,
    hYS_eq, integral_countSum hX hZ hXZ' hZid hX1 hZ1, covariance_eq_sub hY2 hX2]
  simp only [Pi.mul_apply]
  ring

/-- **Covariance with an external variable (left argument).** -/
theorem covariance_countSum_left [IsProbabilityMeasure μ] {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    {Y : Ω → ℝ} (hX : AEMeasurable X μ) (hZ : ∀ r, AEMeasurable (Z r) μ)
    (hY : AEMeasurable Y μ) (hXZ : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω r ↦ Z r ω) μ)
    (hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hZ2 : MemLp (fun ω ↦ (Z 0 ω : ℝ)) 2 μ)
    (hY2 : MemLp Y 2 μ) :
    cov[fun ω ↦ (countSum X Z ω : ℝ), Y; μ] =
      (∫ ω, (Z 0 ω : ℝ) ∂μ) * cov[fun ω ↦ (X ω : ℝ), Y; μ] := by
  rw [covariance_comm, covariance_comm (fun ω ↦ (X ω : ℝ)) Y]
  exact covariance_countSum_right hX hZ hY hXZ hZid hX2 hZ2 hY2

/-- **Bivariate cross-dependent random-sum covariance.** For $L^2$ counts $X_1, X_2$ and an i.i.d.
$\mathbb{N}^2$-valued counting sequence $(Z^{(1)}_r, Z^{(2)}_r)_{r \ge 0}$ in $L^2$ independent of
$(X_1, X_2)$,
$\mathrm{Cov}(S(X_1, Z^{(1)}), S(X_2, Z^{(2)})) =
\mathrm{Cov}(Z^{(1)}_0, Z^{(2)}_0)\,\mathbb{E}[\min(X_1, X_2)] +
\mathbb{E}[Z^{(1)}_0]\,\mathbb{E}[Z^{(2)}_0]\,\mathrm{Cov}(X_1, X_2)$. -/
theorem covariance_countSum_countSum [IsProbabilityMeasure μ] {X₁ X₂ : Ω → ℕ}
    {Z₁ Z₂ : ℕ → Ω → ℕ} (hX₁ : AEMeasurable X₁ μ) (hX₂ : AEMeasurable X₂ μ)
    (hZ₁ : ∀ r, AEMeasurable (Z₁ r) μ) (hZ₂ : ∀ r, AEMeasurable (Z₂ r) μ)
    (hZpair_i : iIndepFun (fun r ω ↦ (Z₁ r ω, Z₂ r ω)) μ)
    (hZpair_id : ∀ r, IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 0 ω, Z₂ 0 ω)) μ μ)
    (hXZ : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω r ↦ (Z₁ r ω, Z₂ r ω)) μ)
    (hX₁2 : MemLp (fun ω ↦ (X₁ ω : ℝ)) 2 μ) (hX₂2 : MemLp (fun ω ↦ (X₂ ω : ℝ)) 2 μ)
    (hZ₁2 : MemLp (fun ω ↦ (Z₁ 0 ω : ℝ)) 2 μ) (hZ₂2 : MemLp (fun ω ↦ (Z₂ 0 ω : ℝ)) 2 μ) :
    cov[fun ω ↦ (countSum X₁ Z₁ ω : ℝ), fun ω ↦ (countSum X₂ Z₂ ω : ℝ); μ] =
      cov[fun ω ↦ (Z₁ 0 ω : ℝ), fun ω ↦ (Z₂ 0 ω : ℝ); μ] *
          (∫ ω, (min (X₁ ω) (X₂ ω) : ℝ) ∂μ) +
        (∫ ω, (Z₁ 0 ω : ℝ) ∂μ) * (∫ ω, (Z₂ 0 ω : ℝ) ∂μ) *
          cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); μ] := by
  have hZ₁_i : iIndepFun Z₁ μ := hZpair_i.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hZ₂_i : iIndepFun Z₂ μ := hZpair_i.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hZ₁_id : ∀ r, IdentDistrib (Z₁ r) (Z₁ 0) μ μ := fun r ↦ (hZpair_id r).comp measurable_fst
  have hZ₂_id : ∀ r, IdentDistrib (Z₂ r) (Z₂ 0) μ μ := fun r ↦ (hZpair_id r).comp measurable_snd
  have hXZ₁ : IndepFun X₁ (fun ω r ↦ Z₁ r ω) μ :=
    hXZ.comp measurable_fst (Measurable.of_eval fun r ↦ measurable_fst.comp (measurable_pi_apply r))
  have hXZ₂ : IndepFun X₂ (fun ω r ↦ Z₂ r ω) μ :=
    hXZ.comp measurable_snd (Measurable.of_eval fun r ↦ measurable_snd.comp (measurable_pi_apply r))
  have hS₁2 := memLp_two_countSum hX₁ hZ₁ hXZ₁ hZ₁_i hZ₁_id hX₁2 hZ₁2
  have hS₂2 := memLp_two_countSum hX₂ hZ₂ hXZ₂ hZ₂_i hZ₂_id hX₂2 hZ₂2
  have hX₁1 : Integrable (fun ω ↦ (X₁ ω : ℝ)) μ := hX₁2.integrable one_le_two
  have hX₂1 : Integrable (fun ω ↦ (X₂ ω : ℝ)) μ := hX₂2.integrable one_le_two
  have hZ₁1 : Integrable (fun ω ↦ (Z₁ 0 ω : ℝ)) μ := hZ₁2.integrable one_le_two
  have hZ₂1 : Integrable (fun ω ↦ (Z₂ 0 ω : ℝ)) μ := hZ₂2.integrable one_le_two
  have hmin_int : Integrable (fun ω ↦ ((min (X₁ ω) (X₂ ω) : ℕ) : ℝ)) μ := by
    refine hX₁1.mono (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
      (hX₁.min hX₂)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (min_le_left _ _)
  have hmin_cast : (fun ω ↦ min (X₁ ω : ℝ) (X₂ ω : ℝ)) =
      fun ω ↦ ((min (X₁ ω) (X₂ ω) : ℕ) : ℝ) := funext fun ω ↦ (Nat.cast_min _ _).symm
  have hmin_enn : (fun ω ↦ min (X₁ ω : ℝ≥0∞) (X₂ ω : ℝ≥0∞)) =
      fun ω ↦ ((min (X₁ ω) (X₂ ω) : ℕ) : ℝ≥0∞) :=
    funext fun _ ↦ ((Nat.mono_cast (α := ℝ≥0∞)).map_min).symm
  have hXprod_int : Integrable (fun ω ↦ (X₁ ω : ℝ) * (X₂ ω : ℝ)) μ := hX₁2.integrable_mul hX₂2
  have hZprod_int : Integrable (fun ω ↦ (Z₁ 0 ω : ℝ) * (Z₂ 0 ω : ℝ)) μ :=
    hZ₁2.integrable_mul hZ₂2
  have hlt_min : ∫⁻ ω, min (X₁ ω : ℝ≥0∞) (X₂ ω : ℝ≥0∞) ∂μ ≠ ⊤ := by
    rw [hmin_enn]
    exact (lintegral_natCast_lt_top hmin_int).ne
  have hlt_off : ∫⁻ ω, ((X₁ ω * X₂ ω - min (X₁ ω) (X₂ ω) : ℕ) : ℝ≥0∞) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (lintegral_natCast_mul_lt_top hXprod_int).ne
      (lintegral_mono fun ω ↦ ?_)
    calc ((X₁ ω * X₂ ω - min (X₁ ω) (X₂ ω) : ℕ) : ℝ≥0∞) ≤ ((X₁ ω * X₂ ω : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.sub_le (X₁ ω * X₂ ω) (min (X₁ ω) (X₂ ω))
      _ = (X₁ ω : ℝ≥0∞) * (X₂ ω : ℝ≥0∞) := Nat.cast_mul _ _
  have hoff_eq : (∫⁻ ω, ((X₁ ω * X₂ ω - min (X₁ ω) (X₂ ω) : ℕ) : ℝ≥0∞) ∂μ).toReal =
      (∫ ω, (X₁ ω : ℝ) * (X₂ ω : ℝ) ∂μ) - (∫ ω, ((min (X₁ ω) (X₂ ω) : ℕ) : ℝ) ∂μ) := by
    have hcast : ∀ ω, (((X₁ ω * X₂ ω - min (X₁ ω) (X₂ ω) : ℕ) : ℝ)) =
        (X₁ ω : ℝ) * (X₂ ω : ℝ) - ((min (X₁ ω) (X₂ ω) : ℕ) : ℝ) := fun ω ↦ by
      have hle : min (X₁ ω) (X₂ ω) ≤ X₁ ω * X₂ ω := by
        rcases Nat.eq_zero_or_pos (X₁ ω) with h | _
        · simp [h]
        rcases Nat.eq_zero_or_pos (X₂ ω) with h2 | h2
        · simp [h2]
        exact (min_le_left _ _).trans (Nat.le_mul_of_pos_right _ h2)
      rw [Nat.cast_sub hle, Nat.cast_mul]
    rw [← integral_natCast_eq_toReal_lintegral (fun ω ↦ X₁ ω * X₂ ω - min (X₁ ω) (X₂ ω))
      ((hXprod_int.sub hmin_int).congr (Eventually.of_forall fun ω ↦ (hcast ω).symm)),
      integral_congr_ae (Eventually.of_forall hcast), integral_sub hXprod_int hmin_int]
  have hmin_enn_eq : (∫⁻ ω, min (X₁ ω : ℝ≥0∞) (X₂ ω : ℝ≥0∞) ∂μ).toReal =
      ∫ ω, ((min (X₁ ω) (X₂ ω) : ℕ) : ℝ) ∂μ := by
    rw [hmin_enn]
    exact (integral_natCast_eq_toReal_lintegral (fun ω ↦ min (X₁ ω) (X₂ ω)) hmin_int).symm
  have hprod_eq :
      ∫ ω, (countSum X₁ Z₁ ω : ℝ) * (countSum X₂ Z₂ ω : ℝ) ∂μ =
        (∫ ω, ((min (X₁ ω) (X₂ ω) : ℕ) : ℝ) ∂μ) * (∫ ω, (Z₁ 0 ω : ℝ) * (Z₂ 0 ω : ℝ) ∂μ) +
          ((∫ ω, (X₁ ω : ℝ) * (X₂ ω : ℝ) ∂μ) - (∫ ω, ((min (X₁ ω) (X₂ ω) : ℕ) : ℝ) ∂μ)) *
            ((∫ ω, (Z₁ 0 ω : ℝ) ∂μ) * (∫ ω, (Z₂ 0 ω : ℝ) ∂μ)) := by
    rw [integral_natCast_mul_eq_toReal_lintegral (countSum X₁ Z₁) (countSum X₂ Z₂)
        (hS₁2.integrable_mul hS₂2),
      lintegral_countSum_mul_countSum hX₁ hX₂ hZ₁ hZ₂ hZpair_i hZpair_id hXZ,
      ENNReal.toReal_add (ENNReal.mul_ne_top hlt_min (lintegral_natCast_mul_lt_top hZprod_int).ne)
        (ENNReal.mul_ne_top hlt_off (ENNReal.mul_ne_top (lintegral_natCast_lt_top hZ₁1).ne
          (lintegral_natCast_lt_top hZ₂1).ne)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, hmin_enn_eq,
      ← integral_natCast_mul_eq_toReal_lintegral (Z₁ 0) (Z₂ 0) hZprod_int,
      ← integral_natCast_eq_toReal_lintegral (Z₁ 0) hZ₁1,
      ← integral_natCast_eq_toReal_lintegral (Z₂ 0) hZ₂1, hoff_eq]
  rw [covariance_eq_sub hS₁2 hS₂2, covariance_eq_sub hZ₁2 hZ₂2, covariance_eq_sub hX₁2 hX₂2]
  simp only [Pi.mul_apply, hmin_cast]
  rw [hprod_eq, integral_countSum hX₁ hZ₁ hXZ₁ hZ₁_id hX₁1 hZ₁1,
    integral_countSum hX₂ hZ₂ hXZ₂ hZ₂_id hX₂1 hZ₂1]
  ring

/-- **Common-count specialization of bivariate random-sum covariance.** When $X_1 = X_2 = N$,
$\mathrm{Cov}(S(N, Z^{(1)}), S(N, Z^{(2)})) = \mathrm{Cov}(Z^{(1)}_0, Z^{(2)}_0)\,\mathbb{E}[N] +
\mathbb{E}[Z^{(1)}_0]\,\mathbb{E}[Z^{(2)}_0]\,\mathrm{Var}(N)$. -/
theorem covariance_countSum_countSum_same [IsProbabilityMeasure μ] {N : Ω → ℕ}
    {Z₁ Z₂ : ℕ → Ω → ℕ} (hN : AEMeasurable N μ)
    (hZ₁ : ∀ r, AEMeasurable (Z₁ r) μ) (hZ₂ : ∀ r, AEMeasurable (Z₂ r) μ)
    (hZpair_i : iIndepFun (fun r ω ↦ (Z₁ r ω, Z₂ r ω)) μ)
    (hZpair_id : ∀ r, IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 0 ω, Z₂ 0 ω)) μ μ)
    (hNZ : IndepFun N (fun ω r ↦ (Z₁ r ω, Z₂ r ω)) μ)
    (hN2 : MemLp (fun ω ↦ (N ω : ℝ)) 2 μ)
    (hZ₁2 : MemLp (fun ω ↦ (Z₁ 0 ω : ℝ)) 2 μ) (hZ₂2 : MemLp (fun ω ↦ (Z₂ 0 ω : ℝ)) 2 μ) :
    cov[fun ω ↦ (countSum N Z₁ ω : ℝ), fun ω ↦ (countSum N Z₂ ω : ℝ); μ] =
      cov[fun ω ↦ (Z₁ 0 ω : ℝ), fun ω ↦ (Z₂ 0 ω : ℝ); μ] * (∫ ω, (N ω : ℝ) ∂μ) +
        (∫ ω, (Z₁ 0 ω : ℝ) ∂μ) * (∫ ω, (Z₂ 0 ω : ℝ) ∂μ) * Var[fun ω ↦ (N ω : ℝ); μ] := by
  have hNZ2 : IndepFun (fun ω ↦ (N ω, N ω)) (fun ω r ↦ (Z₁ r ω, Z₂ r ω)) μ :=
    hNZ.comp (measurable_id.prodMk measurable_id) measurable_id
  have hN_cast : AEMeasurable (fun ω ↦ (N ω : ℝ)) μ :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable hN
  rw [covariance_countSum_countSum hN hN hZ₁ hZ₂ hZpair_i hZpair_id hNZ2 hN2 hN2 hZ₁2 hZ₂2,
    covariance_self hN_cast]
  simp only [min_self]

/-- **Uncorrelated-jumps specialization of bivariate random-sum covariance.** When $Z^{(1)}_0$ and
$Z^{(2)}_0$ are independent,
$\mathrm{Cov}(S(X_1, Z^{(1)}), S(X_2, Z^{(2)})) =
\mathbb{E}[Z^{(1)}_0]\,\mathbb{E}[Z^{(2)}_0]\,\mathrm{Cov}(X_1, X_2)$. -/
theorem covariance_countSum_countSum_indep [IsProbabilityMeasure μ] {X₁ X₂ : Ω → ℕ}
    {Z₁ Z₂ : ℕ → Ω → ℕ} (hX₁ : AEMeasurable X₁ μ) (hX₂ : AEMeasurable X₂ μ)
    (hZ₁ : ∀ r, AEMeasurable (Z₁ r) μ) (hZ₂ : ∀ r, AEMeasurable (Z₂ r) μ)
    (hZpair_i : iIndepFun (fun r ω ↦ (Z₁ r ω, Z₂ r ω)) μ)
    (hZpair_id : ∀ r, IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 0 ω, Z₂ 0 ω)) μ μ)
    (hXZ : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω r ↦ (Z₁ r ω, Z₂ r ω)) μ)
    (hZ₀_indep : IndepFun (Z₁ 0) (Z₂ 0) μ)
    (hX₁2 : MemLp (fun ω ↦ (X₁ ω : ℝ)) 2 μ) (hX₂2 : MemLp (fun ω ↦ (X₂ ω : ℝ)) 2 μ)
    (hZ₁2 : MemLp (fun ω ↦ (Z₁ 0 ω : ℝ)) 2 μ) (hZ₂2 : MemLp (fun ω ↦ (Z₂ 0 ω : ℝ)) 2 μ) :
    cov[fun ω ↦ (countSum X₁ Z₁ ω : ℝ), fun ω ↦ (countSum X₂ Z₂ ω : ℝ); μ] =
      (∫ ω, (Z₁ 0 ω : ℝ) ∂μ) * (∫ ω, (Z₂ 0 ω : ℝ) ∂μ) *
        cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); μ] := by
  have hZ₀_real : IndepFun (fun ω ↦ (Z₁ 0 ω : ℝ)) (fun ω ↦ (Z₂ 0 ω : ℝ)) μ :=
    hZ₀_indep.comp (measurable_of_countable _) (measurable_of_countable _)
  rw [covariance_countSum_countSum hX₁ hX₂ hZ₁ hZ₂ hZpair_i hZpair_id hXZ hX₁2 hX₂2 hZ₁2 hZ₂2,
    hZ₀_real.covariance_eq_zero hZ₁2 hZ₂2, zero_mul, zero_add]

end SecondMomentAndCovariance

/-! ### 5. Nontrivial intended-domain witness on `Measure.infinitePi` -/

section Witness

private lemma lintegral_sq_binaryOffspring_witness :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ^ 2 ∂binaryOffspringMeasure (1 / 2) (1 / 2) 0 =
      ENNReal.ofReal (1 / 2) := by
  rw [lintegral_countable', tsum_eq_single 1]
  · simp [binaryOffspringMeasure_apply]
  · intro k hk
    rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk
    · simp [binaryOffspringMeasure_apply]

private lemma memLp_natCast_binaryOffspring_witness :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (binaryOffspringMeasure (1 / 2) (1 / 2) 0) := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable]
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  change ∫⁻ k : ℕ, ‖(k : ℝ) ^ 2‖ₑ ∂binaryOffspringMeasure (1 / 2) (1 / 2) 0 < ⊤
  simp_rw [eNorm_pow, enorm_natCast_eq, lintegral_sq_binaryOffspring_witness]
  exact ENNReal.ofReal_lt_top

private lemma integral_eval_infinitePi_binaryOffspring_comp (i : ℕ) (f : ℕ → ℝ) :
    ∫ ω : ℕ → ℕ, f (ω i) ∂Measure.infinitePi (fun _ ↦ binaryOffspringMeasure (1 / 2) (1 / 2) 0) =
      ∫ k : ℕ, f k ∂binaryOffspringMeasure (1 / 2) (1 / 2) 0 := by
  let ν : Measure ℕ := binaryOffspringMeasure (1 / 2) (1 / 2) 0
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) (by norm_num) le_rfl (by ring)
  simpa only [Function.comp_def, Function.eval] using
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw.integral_comp
      (f := f) (measurable_of_countable _).aestronglyMeasurable

private lemma integral_sq_eval_infinitePi_binaryOffspring (i : ℕ) :
    ∫ ω : ℕ → ℕ, (ω i : ℝ) ^ 2 ∂Measure.infinitePi
        (fun _ ↦ binaryOffspringMeasure (1 / 2) (1 / 2) 0) = 1 / 2 := by
  rw [integral_eval_infinitePi_binaryOffspring_comp i (fun k ↦ (k : ℝ) ^ 2)]
  have h := integral_natCast_sq_eq_toReal_lintegral id
    memLp_natCast_binaryOffspring_witness.integrable_sq
  simp only [id_eq] at h
  rw [h, lintegral_sq_binaryOffspring_witness, ENNReal.toReal_ofReal (by norm_num)]

private lemma integral_eval_infinitePi_binaryOffspring (i : ℕ) :
    ∫ ω : ℕ → ℕ, (ω i : ℝ) ∂Measure.infinitePi
        (fun _ ↦ binaryOffspringMeasure (1 / 2) (1 / 2) 0) = 1 / 2 := by
  have hmean := offspringMean_binaryOffspringMeasure (p₀ := 1 / 2) (p₁ := 1 / 2) (p₂ := 0)
    (by norm_num) (by norm_num) le_rfl
  rw [offspringMean_def] at hmean
  rw [integral_eval_infinitePi_binaryOffspring_comp i (fun k ↦ (k : ℝ)), hmean]
  norm_num

-- Joint intended-domain non-vacuity witness: on `Measure.infinitePi` over the symmetric
-- Bernoulli law `binaryOffspringMeasure (1 / 2) (1 / 2) 0` on `{0, 1}`, choosing `X ω = ω 0`
-- and `Z r ω = ω (r + 1)` inhabits every hypothesis of the random-sum theorems jointly with
-- strictly positive expectation and variance.
example :
    ∃ (ν : Measure ℕ) (X : (ℕ → ℕ) → ℕ) (Z : ℕ → (ℕ → ℕ) → ℕ),
      IsProbabilityMeasure ν ∧
        let μ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ ↦ ν
        IsProbabilityMeasure μ ∧
          AEMeasurable X μ ∧ (∀ r, AEMeasurable (Z r) μ) ∧
          IndepFun X (fun ω r ↦ Z r ω) μ ∧ iIndepFun Z μ ∧
          (∀ r, IdentDistrib (Z r) (Z 0) μ μ) ∧
          MemLp (fun ω ↦ (X ω : ℝ)) 2 μ ∧ MemLp (fun ω ↦ (Z 0 ω : ℝ)) 2 μ ∧
          0 < ∫ ω, (countSum X Z ω : ℝ) ∂μ ∧
          0 < Var[fun ω ↦ (countSum X Z ω : ℝ); μ] := by
  let ν : Measure ℕ := binaryOffspringMeasure (1 / 2) (1 / 2) 0
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) (by norm_num) le_rfl (by ring)
  let μ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ ↦ ν
  let X : (ℕ → ℕ) → ℕ := fun ω ↦ ω 0
  let Z : ℕ → (ℕ → ℕ) → ℕ := fun r ω ↦ ω (r + 1)
  have hX : AEMeasurable X μ := (measurable_pi_apply 0).aemeasurable
  have hZ : ∀ r, AEMeasurable (Z r) μ := fun r ↦ (measurable_pi_apply (r + 1)).aemeasurable
  have hST : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by
    rw [Set.disjoint_singleton_left]
    simp
  have hXZ : IndepFun X (fun ω r ↦ Z r ω) μ := by
    have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ν) hST
    exact hind.comp (measurable_pi_apply ⟨0, rfl⟩)
      (Measurable.of_eval fun r ↦ measurable_pi_apply ⟨r + 1, Nat.le_add_left 1 r⟩)
  have hZi : iIndepFun Z μ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).precomp Nat.succ_injective
  have hZid : ∀ r, IdentDistrib (Z r) (Z 0) μ μ := fun r ↦
    Measure.identDistrib_eval_infinitePi ν (r + 1) 1
  have hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ :=
    memLp_natCast_binaryOffspring_witness.comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ ↦ ν) 0)
  have hZ2 : MemLp (fun ω ↦ (Z 0 ω : ℝ)) 2 μ :=
    memLp_natCast_binaryOffspring_witness.comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ ↦ ν) 1)
  have hX_mean : ∫ ω, (X ω : ℝ) ∂μ = 1 / 2 := integral_eval_infinitePi_binaryOffspring 0
  have hZ_mean : ∫ ω, (Z 0 ω : ℝ) ∂μ = 1 / 2 := integral_eval_infinitePi_binaryOffspring 1
  have hX_var : Var[fun ω ↦ (X ω : ℝ); μ] = 1 / 4 := by
    rw [variance_eq_sub hX2]; simp only [Pi.pow_apply]
    rw [integral_sq_eval_infinitePi_binaryOffspring 0, hX_mean]; norm_num
  have hZ_var : Var[fun ω ↦ (Z 0 ω : ℝ); μ] = 1 / 4 := by
    rw [variance_eq_sub hZ2]; simp only [Pi.pow_apply]
    rw [integral_sq_eval_infinitePi_binaryOffspring 1, hZ_mean]; norm_num
  have hS_mean : 0 < ∫ ω, (countSum X Z ω : ℝ) ∂μ := by
    rw [integral_countSum hX hZ hXZ hZid (hX2.integrable one_le_two) (hZ2.integrable one_le_two),
      hZ_mean, hX_mean]
    norm_num
  have hS_var : 0 < Var[fun ω ↦ (countSum X Z ω : ℝ); μ] := by
    rw [variance_countSum hX hZ hXZ hZi hZid hX2 hZ2, hZ_var, hX_mean, hZ_mean, hX_var]
    norm_num
  exact ⟨ν, X, Z, hν_prob, inferInstance, hX, hZ, hXZ, hZi, hZid, hX2, hZ2, hS_mean, hS_var⟩

end Witness

end PaperLib.ProbabilityTheory
