/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Gaussian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# General-Adjacency Functional Privacy and Sharp Hölder Regularity of Gaussian Trade-Off Curves

This module complements `PaperLib.InformationTheory.tradeoff` and
`PaperLib.InformationTheory.gaussianTradeoff` under standard Lean axioms with four groups of
results:

1. **Additional trade-off and Gaussian quantile API**: greatest-lower-bound characterization
   `PaperLib.InformationTheory.le_tradeoff_iff`, translation and nonzero-scaling invariance of
   `PaperLib.InformationTheory.tradeoff`, and the negative-quantile and complementary-CDF identities
   $G_\mu(\alpha) = \Phi(-\Phi^{-1}(\alpha) - \mu)$ and
   $1 - G_\mu(\alpha) = \Phi(\Phi^{-1}(\alpha) + \mu)$ on $(0, 1)$.
2. **Symmetric $(\varepsilon, \delta)$-DP trade-off curve**: defines
   `PaperLib.InformationTheory.dpTradeOffCurve`
   $f_{\varepsilon, \delta}(\alpha) = \max(0, 1 - \delta - e^\varepsilon \alpha,
   e^{-\varepsilon}(1 - \delta - \alpha))$ and proves its exact equivalence with
   `InformationTheory.IsApproxIndistinguishable`.
3. **General-adjacency functional and Gaussian differential privacy**: defines
   `PaperLib.InformationTheory.IsFunctionDP` and `PaperLib.InformationTheory.IsGaussianDP` for an
   arbitrary adjacency relation $\mathrm{Adj}$ on a dataset type $D$, establishing monotonicity,
   measurable post-processing invariance, the scalar Gaussian mechanism privacy guarantee, and a
   concrete Boolean separation witness.
4. **Sharp Hölder regularity of `PaperLib.InformationTheory.gaussianTradeoff` and shifted Gaussian
   integrals**: proves a monotone-difference comparison lemma for `HolderOnWith`, local
   monotonicity of $x \mapsto x^r - (1 - G_\mu(x))$ near $0$, global $r$-Hölder continuity of
   $G_\mu$ on $[0, 1]$ for all $\mu \ge 0$ and $r \in [0, 1)$, non-Lipschitz sharpness at $r = 1$
   for $\mu > 0$, and the shifted Gaussian integral bound
   $\int_{a+1}^{b+1} e^{-x^2}\,dx \le C \bigl(\int_a^b e^{-x^2}\,dx\bigr)^r$.

## Main declarations

- `PaperLib.InformationTheory.le_tradeoff_iff`, `PaperLib.InformationTheory.tradeoff_map_add_right`,
  `PaperLib.InformationTheory.tradeoff_map_smul₀`,
  `PaperLib.InformationTheory.gaussianTradeoff_eq_cdf_neg`,
  `PaperLib.InformationTheory.one_sub_gaussianTradeoff_of_mem_Ioo`.
- `PaperLib.InformationTheory.dpTradeOffCurve`,
  `PaperLib.InformationTheory.isApproxIndistinguishable_iff_dpTradeOffCurve_le_tradeoff`.
- `PaperLib.InformationTheory.IsFunctionDP`, `PaperLib.InformationTheory.IsFunctionDP.mono`,
  `PaperLib.InformationTheory.IsFunctionDP.map`, `PaperLib.InformationTheory.IsGaussianDP`,
  `PaperLib.InformationTheory.IsGaussianDP.mono`, `PaperLib.InformationTheory.IsGaussianDP.map`,
  `PaperLib.InformationTheory.isGaussianDP_gaussianMechanism`,
  `PaperLib.InformationTheory.exists_isGaussianDP_and_not_zero`.
- `PaperLib.InformationTheory.holderOnWith_of_monotoneOn_sub`,
  `PaperLib.InformationTheory.exists_monotoneOn_rpow_sub_one_sub_gaussianTradeoff`,
  `PaperLib.InformationTheory.exists_holderOnWith_gaussianTradeoff`,
  `PaperLib.InformationTheory.not_exists_lipschitzOnWith_gaussianTradeoff`,
  `PaperLib.InformationTheory.exists_shifted_gaussian_integral_le_rpow`.

## References

- L. Wasserman and S. Zhou, *A statistical framework for differential privacy*, J. Amer. Statist.
  Assoc. 105 (2010), no. 489, 375–389.
- P. Kairouz, S. Oh, and P. Viswanath, *The composition theorem for differential privacy*, IEEE
  Trans. Inform. Theory 63 (2017), no. 6, 4037–4049.
- J. Dong, A. Roth, and W. J. Su, *Gaussian differential privacy*, J. R. Stat. Soc. Ser. B. Stat.
  Methodol. 84 (2022), no. 1, 3–37.
-/

public section

open InformationTheory

namespace PaperLib.InformationTheory

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Additional API for `tradeoff` and `gaussianTradeoff` -/

/-- Greatest-lower-bound characterization of $c \le T(P, Q)(\alpha)$ for $\alpha \ge 0$. -/
theorem le_tradeoff_iff {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure Q] {α c : ℝ} (hα : 0 ≤ α) :
    c ≤ tradeoff P Q α ↔
      ∀ φ : X → ℝ, IsRandomizedTest φ → testPower φ P ≤ α → c ≤ 1 - testPower φ Q := by
  have hne : ((fun φ : X → ℝ ↦ 1 - testPower φ Q) ''
      {φ | IsRandomizedTest φ ∧ testPower φ P ≤ α}).Nonempty :=
    ⟨1 - testPower 0 Q, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα⟩, rfl⟩
  have hbdd : BddBelow ((fun φ : X → ℝ ↦ 1 - testPower φ Q) ''
      {φ | IsRandomizedTest φ ∧ testPower φ P ≤ α}) :=
    ⟨0, by rintro _ ⟨φ, ⟨hφ, _⟩, rfl⟩; exact sub_nonneg.mpr (hφ.testPower_le_one Q)⟩
  rw [tradeoff_def, le_csInf_iff hbdd hne]
  exact ⟨fun h φ hφ hP ↦ h _ ⟨φ, ⟨hφ, hP⟩, rfl⟩,
    by rintro h _ ⟨φ, ⟨hφ, hP⟩, rfl⟩; exact h φ hφ hP⟩

/-- Translation invariance of `tradeoff` on any measurable additive group. -/
theorem tradeoff_map_add_right {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (P Q : Measure G) [IsFiniteMeasure Q] (c : G) (α : ℝ) :
    tradeoff (P.map (· + c)) (Q.map (· + c)) α = tradeoff P Q α :=
  tradeoff_map_measurableEquiv P Q (MeasurableEquiv.addRight c) α

/-- Nonzero scaling invariance of `tradeoff` under a measurable group-with-zero action. -/
theorem tradeoff_map_smul₀ {𝕜 X : Type*} [GroupWithZero 𝕜] [MeasurableSpace X] [MulAction 𝕜 X]
    [MeasurableConstSMul 𝕜 X] (P Q : Measure X) [IsFiniteMeasure Q] {c : 𝕜} (hc : c ≠ 0) (α : ℝ) :
    tradeoff (P.map (c • ·)) (Q.map (c • ·)) α = tradeoff P Q α :=
  tradeoff_map_measurableEquiv P Q (MeasurableEquiv.smul₀ c hc) α

/-- Symmetry identity on $(0, 1)$: $G_\mu(\alpha) = \Phi(-\Phi^{-1}(\alpha) - \mu)$. -/
theorem gaussianTradeoff_eq_cdf_neg (μ : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    gaussianTradeoff μ α = cdf (gaussianReal 0 1) (-stdNormalQuantile α - μ) := by
  rw [gaussianTradeoff_eq_cdf_of_mem_Ioo μ hα, stdNormalQuantile_one_sub hα.1 hα.2]

/-- Complementary CDF identity on $(0, 1)$:
$1 - G_\mu(\alpha) = \Phi(\Phi^{-1}(\alpha) + \mu)$. -/
theorem one_sub_gaussianTradeoff_of_mem_Ioo (μ : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    1 - gaussianTradeoff μ α = cdf (gaussianReal 0 1) (stdNormalQuantile α + μ) := by
  rw [gaussianTradeoff_eq_cdf_neg μ hα]
  have hsym := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (stdNormalQuantile α + μ)
  have hneg : -(stdNormalQuantile α + μ) = -stdNormalQuantile α - μ := by ring
  linarith [hneg ▸ hsym]

/-! ### Classical $(\varepsilon, \delta)$-DP trade-off curve -/

/-- The symmetric $(\varepsilon, \delta)$-differential privacy trade-off curve
$f_{\varepsilon, \delta}(\alpha) = \max\bigl(0,\, 1 - \delta - e^\varepsilon \alpha,\,
e^{-\varepsilon}(1 - \delta - \alpha)\bigr)$. -/
noncomputable def dpTradeOffCurve (ε δ α : ℝ) : ℝ :=
  max 0 (max (1 - δ - Real.exp ε * α) (Real.exp (-ε) * (1 - δ - α)))

/-- Definitional unfolding of `PaperLib.InformationTheory.dpTradeOffCurve`. -/
lemma dpTradeOffCurve_def (ε δ : ℝ) :
    dpTradeOffCurve ε δ = fun α ↦
      max 0 (max (1 - δ - Real.exp ε * α) (Real.exp (-ε) * (1 - δ - α))) := (rfl)

/-- Pointwise evaluation of `PaperLib.InformationTheory.dpTradeOffCurve`. -/
@[simp, grind =]
lemma dpTradeOffCurve_apply (ε δ α : ℝ) :
    dpTradeOffCurve ε δ α =
      max 0 (max (1 - δ - Real.exp ε * α) (Real.exp (-ε) * (1 - δ - α))) := (rfl)

/-- **Hypothesis-Testing Characterization of $(\varepsilon, \delta)$-Indistinguishability**:
two probability measures $P, Q$ are $(\varepsilon, \delta)$-indistinguishable if and only if
both trade-off functions $T(P, Q)$ and $T(Q, P)$ dominate `dpTradeOffCurve ε δ` on $[0, 1]$. -/
theorem isApproxIndistinguishable_iff_dpTradeOffCurve_le_tradeoff {Y : Type*}
    [MeasurableSpace Y] {ε δ : ℝ} (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsApproxIndistinguishable ε δ P Q ↔
      (∀ α ∈ Icc (0 : ℝ) 1, dpTradeOffCurve ε δ α ≤ tradeoff P Q α) ∧
        (∀ α ∈ Icc (0 : ℝ) 1, dpTradeOffCurve ε δ α ≤ tradeoff Q P α) := by
  refine ⟨fun hPQ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hline := (isApproxIndistinguishable_iff_tradeoff_ge P Q ε δ).mp hPQ
    refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
    · rw [dpTradeOffCurve_apply]
      exact max_le (tradeoff_nonneg P Q α)
        (max_le (hline α hα).1 (IsApproxIndistinguishable.tradeoff_ge_conj hPQ hα))
    · rw [dpTradeOffCurve_apply]
      exact max_le (tradeoff_nonneg Q P α)
        (max_le (hline α hα).2 (IsApproxIndistinguishable.tradeoff_ge_conj hPQ.symm hα))
  · refine (isApproxIndistinguishable_iff_tradeoff_ge P Q ε δ).mpr fun α hα ↦ ⟨?_, ?_⟩
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (h1 α hα)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (h2 α hα)

/-! ### General-adjacency functional DP and Gaussian DP -/

/-- Functional differential privacy ($f$-DP) with respect to an arbitrary adjacency relation
$\mathrm{Adj}$: a mechanism $M : D \to \mathrm{Measure}\,Y$ satisfies `IsFunctionDP Adj M f` if
$f(\alpha) \le T(M(d), M(d'))(\alpha)$ for all adjacent $d, d' \in D$ and all
$\alpha \in [0, 1]$. -/
def IsFunctionDP {D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (M : D → Measure Y) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃d d' : D⦄, Adj d d' → ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoff (M d) (M d') α

/-- Definitional unfolding of `PaperLib.InformationTheory.IsFunctionDP`. -/
lemma isFunctionDP_def {D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (M : D → Measure Y) (f : ℝ → ℝ) :
    IsFunctionDP Adj M f =
      (∀ ⦃d d' : D⦄, Adj d d' → ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoff (M d) (M d') α) := (rfl)

/-- Equivalence characterization of `PaperLib.InformationTheory.IsFunctionDP`. -/
@[grind =]
lemma isFunctionDP_iff {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {M : D → Measure Y} {f : ℝ → ℝ} :
    IsFunctionDP Adj M f ↔
      ∀ ⦃d d' : D⦄, Adj d d' → ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoff (M d) (M d') α := (Iff.rfl)

/-- Pointwise lower-curve monotonicity of `PaperLib.InformationTheory.IsFunctionDP`. -/
theorem IsFunctionDP.mono {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {M : D → Measure Y} {f₁ f₂ : ℝ → ℝ}
    (hf : ∀ α ∈ Icc (0 : ℝ) 1, f₂ α ≤ f₁ α) (h : IsFunctionDP Adj M f₁) :
    IsFunctionDP Adj M f₂ :=
  fun _ _ hadj α hα ↦ (hf α hα).trans (h hadj α hα)

/-- Post-processing invariance of `PaperLib.InformationTheory.IsFunctionDP` under measurable maps.
-/
theorem IsFunctionDP.map {D Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {Adj : D → D → Prop} {M : D → Measure Y} [∀ d, IsFiniteMeasure (M d)]
    {f : ℝ → ℝ} (h : IsFunctionDP Adj M f) {T : Y → Z} (hT : Measurable T) :
    IsFunctionDP Adj (fun d ↦ (M d).map T) f :=
  fun d d' hadj α hα ↦ (h hadj α hα).trans (tradeoff_le_tradeoff_map (M d) (M d') hT α)

/-- Gaussian differential privacy ($\mu$-GDP) with respect to an arbitrary adjacency relation
$\mathrm{Adj}$: functional differential privacy with trade-off curve `gaussianTradeoff μ`. -/
def IsGaussianDP {D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (M : D → Measure Y) (μ : ℝ) : Prop :=
  IsFunctionDP Adj M (gaussianTradeoff μ)

/-- Definitional unfolding of `PaperLib.InformationTheory.IsGaussianDP`. -/
lemma isGaussianDP_def {D Y : Type*} [MeasurableSpace Y]
    (Adj : D → D → Prop) (M : D → Measure Y) (μ : ℝ) :
    IsGaussianDP Adj M μ = IsFunctionDP Adj M (gaussianTradeoff μ) := (rfl)

/-- Equivalence characterization of `PaperLib.InformationTheory.IsGaussianDP`. -/
@[simp, grind =]
lemma isGaussianDP_iff {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {M : D → Measure Y} {μ : ℝ} :
    IsGaussianDP Adj M μ ↔ IsFunctionDP Adj M (gaussianTradeoff μ) := (Iff.rfl)

/-- Monotonicity of `PaperLib.InformationTheory.IsGaussianDP` in the privacy parameter $\mu_1 \le
\mu_2$. -/
theorem IsGaussianDP.mono {D Y : Type*} [MeasurableSpace Y]
    {Adj : D → D → Prop} {M : D → Measure Y} {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (h : IsGaussianDP Adj M μ₁) :
    IsGaussianDP Adj M μ₂ :=
  IsFunctionDP.mono (fun α _ ↦ gaussianTradeoff_antitone_param α hμ) h

/-- Post-processing invariance of `PaperLib.InformationTheory.IsGaussianDP` under measurable maps.
-/
theorem IsGaussianDP.map {D Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {Adj : D → D → Prop} {M : D → Measure Y} [∀ d, IsFiniteMeasure (M d)]
    {μ : ℝ} (h : IsGaussianDP Adj M μ) {T : Y → Z} (hT : Measurable T) :
    IsGaussianDP Adj (fun d ↦ (M d).map T) μ :=
  IsFunctionDP.map h hT

/-- **Additive Scalar Gaussian Mechanism**: if $q : D \to \mathbb{R}$ has sensitivity
$|q(d') - q(d)| \le \Delta$ across $\mathrm{Adj}$ and $\sigma > 0$, then releasing
$\mathcal{N}(q(d), \sigma^2)$ satisfies $(\Delta / \sigma)$-Gaussian differential privacy. -/
theorem isGaussianDP_gaussianMechanism {D : Type*} {Adj : D → D → Prop}
    {q : D → ℝ} {Δ σ : ℝ} (hσ : 0 < σ)
    (hsens : ∀ ⦃d d' : D⦄, Adj d d' → |q d' - q d| ≤ Δ) :
    IsGaussianDP Adj (fun d ↦ gaussianReal (q d) ⟨σ ^ 2, sq_nonneg σ⟩) (Δ / σ) := by
  rw [isGaussianDP_iff, isFunctionDP_iff]
  intro d d' hadj α hα
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  have htr := tradeoff_gaussianReal_same_var (q d) (q d') hv hα
  change _ = gaussianTradeoff (|q d' - q d| / √(σ ^ 2)) α at htr
  rw [Real.sqrt_sq hσ.le] at htr
  rw [htr]
  exact gaussianTradeoff_antitone_param α (div_le_div_of_nonneg_right (hsens hadj) hσ.le)

/-- Concrete positive and negative separation witness: the unit-variance Gaussian query mechanism
on Boolean inputs satisfies $1$-GDP under inequality adjacency, has distinct output laws, and
does not satisfy $0$-GDP. -/
theorem exists_isGaussianDP_and_not_zero :
    ∃ M : Bool → Measure ℝ, (∀ b, IsProbabilityMeasure (M b)) ∧
      M false ≠ M true ∧ IsGaussianDP (· ≠ ·) M 1 ∧ ¬ IsGaussianDP (· ≠ ·) M 0 := by
  let q : Bool → ℝ := fun b ↦ if b then 1 else 0
  let M : Bool → Measure ℝ := fun b ↦ gaussianReal (q b) 1
  have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
  refine ⟨M, fun _ ↦ inferInstance, ?_, ?_, ?_⟩
  · intro heq
    have hcdf : cdf (gaussianReal 0 1) 0 = cdf (gaussianReal 1 1) 0 :=
      congrArg (fun ν ↦ cdf ν 0) heq
    have hlt : cdf (gaussianReal 1 1) 0 < cdf (gaussianReal 0 1) 0 := by
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 1 one_ne_zero 0,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 one_ne_zero 0]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
    exact hlt.ne hcdf.symm
  · have hgdp := isGaussianDP_gaussianMechanism (Adj := (· ≠ ·)) (q := q) (Δ := 1) zero_lt_one
      (fun b₁ b₂ _ ↦ by cases b₁ <;> cases b₂ <;> norm_num [q])
    rwa [hv1, div_one] at hgdp
  · intro h0
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hle := h0 Bool.false_ne_true (1 / 2) hhalf
    change gaussianTradeoff 0 (1 / 2) ≤
      tradeoff (gaussianReal 0 1) (gaussianReal 1 1) (1 / 2) at hle
    rw [tradeoff_gaussianReal_zero_one 1 hhalf, abs_one,
      gaussianTradeoff_zero_left hhalf,
      gaussianTradeoff_eq_cdf_of_mem_Ioo 1 (by constructor <;> norm_num),
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, stdNormalQuantile_one_half, zero_sub] at hle
    have hlt : cdf (gaussianReal 0 1) (-1) < 1 / 2 := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 (v := 1) one_ne_zero]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
    linarith

/-! ### Sharp Hölder regularity of `gaussianTradeoff` and shifted Gaussian integrals -/

private lemma holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := fun x hx y hy ↦ by
  rw [edist_dist, edist_dist]
  calc
    ENNReal.ofReal (dist (f x) (f y))
      ≤ ENNReal.ofReal ((C : ℝ) * dist x y ^ (r : ℝ)) := ENNReal.ofReal_le_ofReal (h x hx y hy)
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (r : ℝ) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg]

/-- **Monotone-Difference Hölder Comparison Lemma**: if $f : \mathbb{R} \to \mathbb{R}$ and
$g - f$ are both monotone nondecreasing on $s \subseteq \mathbb{R}$ and $g$ is $(C, r)$-Hölder on
$s$, then $f$ is also $(C, r)$-Hölder on $s$. -/
theorem holderOnWith_of_monotoneOn_sub {f g : ℝ → ℝ} {s : Set ℝ} {C r : ℝ≥0}
    (hf : MonotoneOn f s) (hdiff : MonotoneOn (fun x ↦ g x - f x) s)
    (hg : HolderOnWith C r g s) :
    HolderOnWith C r f s := by
  refine holderOnWith_of_dist_le fun x hx y hy ↦ ?_
  have hstep : ∀ {u v : ℝ}, u ∈ s → v ∈ s → u ≤ v →
      dist (f u) (f v) ≤ (C : ℝ) * dist u v ^ (r : ℝ) := by
    intro u v hu hv huv
    have hfu : 0 ≤ f v - f u := sub_nonneg.mpr (hf hu hv huv)
    have hfg : f v - f u ≤ g v - g u := by linarith [hdiff hu hv huv]
    have hdist : dist (f u) (f v) ≤ dist (g u) (g v) := by
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (f u), abs_sub_comm (g u),
        abs_of_nonneg hfu, abs_of_nonneg (hfu.trans hfg)]
      exact hfg
    exact hdist.trans (hg.dist_le hu hv)
  rcases le_total x y with hxy | hyx
  · exact hstep hx hy hxy
  · rw [dist_comm (f x) (f y), dist_comm x y]; exact hstep hy hx hyx

private lemma hasDerivAt_stdNormalQuantile {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt stdNormalQuantile (gaussianPDFReal 0 1 (stdNormalQuantile x))⁻¹ x := by
  have hy : 2 * x - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
  have herf := ((Real.hasDerivAt_erfInv hy).comp x hlin).const_mul √2
  have heq : (fun u : ℝ ↦ √2 * Real.erfInv (2 * u - 1)) =ᶠ[𝓝 x] stdNormalQuantile := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu using (stdNormalQuantile_eq_erfInv hu).symm
  refine (herf.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, stdNormalQuantile_eq_erfInv hx, mul_inv,
    inv_inv, ← Real.exp_neg, neg_neg,
    show (√2 * Real.erfInv (2 * x - 1)) ^ 2 / 2 = Real.erfInv (2 * x - 1) ^ 2 by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; ring,
    Real.sqrt_mul zero_le_two]
  ring

private lemma hasDerivAt_one_sub_gaussianTradeoff (μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u ↦ 1 - gaussianTradeoff μ u)
      (Real.exp (-μ * stdNormalQuantile x - μ ^ 2 / 2)) x := by
  have hcomp := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    (stdNormalQuantile x + μ)).comp x ((hasDerivAt_stdNormalQuantile hx).add_const μ)
  have heq : (fun u : ℝ ↦ 1 - gaussianTradeoff μ u) =ᶠ[𝓝 x]
      fun u ↦ cdf (gaussianReal 0 1) (stdNormalQuantile u + μ) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu using one_sub_gaussianTradeoff_of_mem_Ioo μ hu
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  let z := stdNormalQuantile x
  change gaussianPDFReal 0 1 (z + μ) * (gaussianPDFReal 0 1 z)⁻¹ = Real.exp (-μ * z - μ ^ 2 / 2)
  have hpos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
    mul_inv, inv_inv, ← Real.exp_neg, neg_neg]
  calc
    (√(2 * Real.pi))⁻¹ * Real.exp (-((z + μ) ^ 2 / 2)) *
        (√(2 * Real.pi) * Real.exp (z ^ 2 / 2))
      = ((√(2 * Real.pi))⁻¹ * √(2 * Real.pi)) *
          (Real.exp (-((z + μ) ^ 2 / 2)) * Real.exp (z ^ 2 / 2)) := by ring
    _ = Real.exp (-μ * z - μ ^ 2 / 2) := by
        rw [inv_mul_cancel₀ hpos.ne', one_mul, ← Real.exp_add]; congr 1; ring

private lemma gaussianTradeoff_one_sub (μ u : ℝ) :
    gaussianTradeoff μ (1 - u) = 1 - gaussianTradeoff (-μ) u := by
  by_cases hu0 : u ≤ 0
  · rw [gaussianTradeoff_of_one_le μ (by linarith), gaussianTradeoff_of_nonpos (-μ) hu0, sub_self]
  · by_cases hu1 : 1 ≤ u
    · rw [gaussianTradeoff_of_nonpos μ (by linarith), gaussianTradeoff_of_one_le (-μ) hu1,
        sub_zero]
    · have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨not_le.mp hu0, not_le.mp hu1⟩
      have h1u : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu_ioo.2, sub_lt_self 1 hu_ioo.1⟩
      rw [gaussianTradeoff_eq_cdf_of_mem_Ioo μ h1u, one_sub_gaussianTradeoff_of_mem_Ioo (-μ) hu_ioo,
        sub_sub_cancel, sub_eq_add_neg]

private lemma tendsto_gaussianTradeoff_nhdsGT_zero (μ : ℝ) :
    Tendsto (gaussianTradeoff μ) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun c hc ↦
    Filter.Eventually.of_forall fun u ↦ (gaussianTradeoff_mem_Icc μ u).2.trans_lt hc⟩
  obtain ⟨B, hB⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (Ioi_mem_nhds hc)).exists
  let δ := 1 - cdf (gaussianReal 0 1) (B + μ)
  have hδ : 0 < δ := sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _)
  filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
  have hu_ioo : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨hu.1, hu.2.trans_le (sub_le_self 1 (cdf_nonneg (gaussianReal 0 1) _))⟩
  rw [gaussianTradeoff_eq_cdf_of_mem_Ioo μ hu_ioo]
  have h1u : cdf (gaussianReal 0 1) (B + μ) < 1 - u := by
    have hu2 : u < 1 - cdf (gaussianReal 0 1) (B + μ) := hu.2
    linarith
  have hq : B + μ < stdNormalQuantile (1 - u) := by
    rw [← stdNormalQuantile_cdf_gaussianReal (B + μ)]
    exact strictMonoOn_stdNormalQuantile
      ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
        TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
      ⟨sub_pos.mpr hu_ioo.2, sub_lt_self 1 hu_ioo.1⟩ h1u
  exact (mem_Ioi.mp hB).trans
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith))

private lemma continuousOn_gaussianTradeoff (μ : ℝ) :
    ContinuousOn (gaussianTradeoff μ) (Icc (0 : ℝ) 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have hc0 : ContinuousWithinAt (gaussianTradeoff μ) (Ioi (0 : ℝ)) 0 := by
      rw [ContinuousWithinAt, gaussianTradeoff_zero]
      exact tendsto_gaussianTradeoff_nhdsGT_zero μ
    exact (continuousWithinAt_insert_self.mpr hc0).mono fun u hu ↦
      (eq_or_lt_of_le hu.1).imp Eq.symm id
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have hc1 : ContinuousWithinAt (gaussianTradeoff μ) (Iio (1 : ℝ)) 1 := by
        rw [ContinuousWithinAt, gaussianTradeoff_one]
        refine tendsto_order.mpr ⟨fun c hc ↦ Filter.Eventually.of_forall fun u ↦
          hc.trans_le (gaussianTradeoff_mem_Icc μ u).1, fun c hc ↦ ?_⟩
        have h1c : 1 - c < 1 := sub_lt_self 1 hc
        have hev := (tendsto_order.mp (tendsto_gaussianTradeoff_nhdsGT_zero (-μ))).1 (1 - c) h1c
        rw [eventually_nhdsWithin_iff] at hev ⊢
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
        refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun u hu hu_lt ↦ ?_⟩
        have hdist1 : dist (1 - u) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hu_lt)]
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hu_lt)] at hu
          exact hu
        have hgt := hball hdist1 (sub_pos.mpr hu_lt)
        have hid := gaussianTradeoff_one_sub μ (1 - u)
        rw [sub_sub_cancel] at hid
        linarith
      exact (continuousWithinAt_insert_self.mpr hc1).mono fun u hu ↦
        (eq_or_lt_of_le hu.2).imp id id
    · have hd := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_one_sub_gaussianTradeoff μ ⟨hx0, hx1⟩)
      have hfun : ((fun _ : ℝ ↦ (1 : ℝ)) - fun u ↦ 1 - gaussianTradeoff μ u) =
          gaussianTradeoff μ := by ext u; simp
      rw [hfun] at hd
      exact hd.continuousAt.continuousWithinAt

private lemma cdf_gaussianReal_neg_le_exp {z : ℝ} (hz : 0 ≤ z) :
    cdf (gaussianReal 0 1) (-z) ≤ Real.exp (-z ^ 2 / 2) := by
  rw [cdf_eq_real]
  have hind_le : ∀ u : ℝ, (Iic (-z)).indicator (1 : ℝ → ℝ) u ≤ Real.exp (-z * u - z ^ 2) := by
    intro u; by_cases hu : u ∈ Iic (-z)
    · rw [indicator_of_mem hu, Pi.one_apply]; exact Real.one_le_exp (by nlinarith [mem_Iic.mp hu])
    · rw [indicator_of_notMem hu]; exact (Real.exp_pos _).le
  have heq : (fun u : ℝ ↦ Real.exp (-z * u - z ^ 2)) =
      fun u ↦ Real.exp (-z ^ 2) * Real.exp (-z * u) := by
    ext u; rw [← Real.exp_add]; ring_nf
  have hint_exp : Integrable (fun u : ℝ ↦ Real.exp (-z * u - z ^ 2)) (gaussianReal 0 1) := by
    rw [heq]; exact (integrable_exp_mul_gaussianReal (-z)).const_mul (Real.exp (-z ^ 2))
  have hint_ind : Integrable ((Iic (-z)).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_indicator_iff measurableSet_Iic).mpr integrableOn_const
  calc
    (gaussianReal 0 1).real (Iic (-z))
      = ∫ u, (Iic (-z)).indicator (1 : ℝ → ℝ) u ∂gaussianReal 0 1 :=
        (integral_indicator_one measurableSet_Iic).symm
    _ ≤ ∫ u, Real.exp (-z * u - z ^ 2) ∂gaussianReal 0 1 :=
        integral_mono hint_ind hint_exp hind_le
    _ = Real.exp (-z ^ 2) * ∫ u, Real.exp (-z * u) ∂gaussianReal 0 1 := by
        rw [heq, integral_const_mul]
    _ = Real.exp (-z ^ 2 / 2) := by
        rw [TauCeti.Probability.gaussian_exp_integral (-z), ← Real.exp_add]; congr 1; ring

/-- **Boundary Monotonicity Near Zero**: for every $\mu \in \mathbb{R}$ and $r \in (0, 1)$, there
exists $\varepsilon \in (0, 1)$ such that $x \mapsto x^r - (1 - G_\mu(x))$ is monotone
nondecreasing on $[0, \varepsilon]$. -/
theorem exists_monotoneOn_rpow_sub_one_sub_gaussianTradeoff (μ : ℝ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ ε ∈ Ioo (0 : ℝ) 1,
      MonotoneOn (fun x : ℝ ↦ x ^ r - (1 - gaussianTradeoff μ x)) (Icc 0 ε) := by
  let s := 1 - r
  have hs : 0 < s := sub_pos.mpr hr.2
  have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  let z₀ := max 1 (2 * (μ + (-Real.log r) + 1) / s)
  have hz₀_one : 1 ≤ z₀ := le_max_left _ _
  let ε := cdf (gaussianReal 0 1) (-z₀)
  have hε_pos : 0 < ε := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-z₀)
  have hε_lt : ε < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (-z₀)
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, ?_⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r - (1 - gaussianTradeoff μ x)) (Icc 0 ε) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hr.1.le).sub
      (continuousOn_const.sub
        ((continuousOn_gaussianTradeoff μ).mono (Icc_subset_Icc_right hε_lt.le)))
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ε) hcont
    (f' := fun x ↦ r * x ^ (r - 1) - Real.exp (-μ * stdNormalQuantile x - μ ^ 2 / 2)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ r) (r * x ^ (r - 1)) x := by
      simpa using (hasDerivAt_id x).rpow_const (Or.inl hx.1.ne')
    exact (hd1.sub (hasDerivAt_one_sub_gaussianTradeoff μ
      ⟨hx.1, hx.2.trans hε_lt⟩)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hε_lt⟩
    let z := -stdNormalQuantile x
    have hq_lt : stdNormalQuantile x < -z₀ := by
      rw [← stdNormalQuantile_cdf_gaussianReal (-z₀)]
      exact strictMonoOn_stdNormalQuantile hx_ioo ⟨hε_pos, hε_lt⟩ hx.2
    have hz_gt : z₀ < z := by dsimp only [z]; linarith
    have hz_one : 1 ≤ z := hz₀_one.trans hz_gt.le
    have hx_le_exp : x ≤ Real.exp (-z ^ 2 / 2) := by
      have hx_eq : x = cdf (gaussianReal 0 1) (-z) := by
        dsimp only [z]; rw [neg_neg, cdf_gaussianReal_stdNormalQuantile hx.1 (hx.2.trans hε_lt)]
      rw [hx_eq]; exact cdf_gaussianReal_neg_le_exp (zero_le_one.trans hz_one)
    have hrpow_ge : Real.exp (s * z ^ 2 / 2) ≤ x ^ (r - 1) := by
      have hexp_eq : Real.exp (s * z ^ 2 / 2) = (Real.exp (-z ^ 2 / 2)) ^ (-s) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [show r - 1 = -s by dsimp only [s]; ring, hexp_eq,
        Real.rpow_neg (Real.exp_pos _).le, Real.rpow_neg hx.1.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx.1 s) (Real.rpow_le_rpow hx.1.le hx_le_exp hs.le)
    have hquad : μ * z - μ ^ 2 / 2 ≤ Real.log r + s * z ^ 2 / 2 := by
      have hz_bound : 2 * (μ + (-Real.log r) + 1) / s ≤ z := (le_max_right _ _).trans hz_gt.le
      have hsz : μ + (-Real.log r) + 1 ≤ s * z / 2 := by rw [div_le_iff₀ hs] at hz_bound; linarith
      have hmul := mul_le_mul_of_nonneg_right hsz (zero_le_one.trans hz_one)
      have hμ_sq : 0 ≤ μ ^ 2 / 2 := by positivity
      nlinarith
    have hexp_le : Real.exp (-μ * stdNormalQuantile x - μ ^ 2 / 2) ≤ r * x ^ (r - 1) := by
      rw [show -μ * stdNormalQuantile x - μ ^ 2 / 2 = μ * z - μ ^ 2 / 2 by dsimp only [z]; ring]
      calc
        Real.exp (μ * z - μ ^ 2 / 2)
          ≤ Real.exp (Real.log r + s * z ^ 2 / 2) := Real.exp_le_exp.mpr hquad
        _ = r * Real.exp (s * z ^ 2 / 2) := by rw [Real.exp_add, Real.exp_log hr.1]
        _ ≤ r * x ^ (r - 1) := mul_le_mul_of_nonneg_left hrpow_ge hr.1.le
    linarith

private lemma holderOnWith_rpow_Ici {r : ℝ≥0} (hr : (r : ℝ) ≤ 1) :
    HolderOnWith 1 r (fun x : ℝ ↦ x ^ (r : ℝ)) (Ici 0) := by
  refine holderOnWith_of_dist_le fun x hx y hy ↦ ?_
  have hstep : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      dist (u ^ (r : ℝ)) (v ^ (r : ℝ)) ≤ (1 : ℝ) * dist u v ^ (r : ℝ) := by
    intro u v hu huv
    have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
    have hmon := Real.rpow_le_rpow hu huv r.coe_nonneg
    rw [one_mul, Real.dist_eq, Real.dist_eq, abs_sub_comm (u ^ (r : ℝ)), abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr hmon), abs_of_nonneg hvu]
    let a : ℝ≥0 := ⟨v - u, hvu⟩
    let b : ℝ≥0 := ⟨u, hu⟩
    have hcoe := NNReal.coe_le_coe.mpr (NNReal.rpow_add_le_add_rpow a b r.coe_nonneg hr)
    rw [NNReal.coe_add, NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_rpow, NNReal.coe_rpow] at hcoe
    change (v - u + u) ^ (r : ℝ) ≤ (v - u) ^ (r : ℝ) + u ^ (r : ℝ) at hcoe
    rw [sub_add_cancel] at hcoe
    linarith
  rcases le_total x y with hxy | hyx
  · exact hstep hx hxy
  · rw [dist_comm (x ^ (r : ℝ)), dist_comm x y]; exact hstep hy hyx

/-- **Main Hölder Regularity Theorem for `gaussianTradeoff`**: for every $\mu \ge 0$ and every
exponent $r \in [0, 1)$, there exists a strictly positive constant $C > 0$ such that
`gaussianTradeoff μ` is $(C, r)$-Hölder continuous on $[0, 1]$. -/
theorem exists_holderOnWith_gaussianTradeoff {μ : ℝ} (hμ : 0 ≤ μ) {r : ℝ≥0} (hr : (r : ℝ) < 1) :
    ∃ C : ℝ≥0, 0 < C ∧ HolderOnWith C r (gaussianTradeoff μ) (Icc (0 : ℝ) 1) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · refine ⟨1, zero_lt_one, holderOnWith_of_dist_le fun x _ y _ ↦ ?_⟩
    simp only [NNReal.coe_zero, Real.rpow_zero, NNReal.coe_one, one_mul, Real.dist_eq]
    have hx := gaussianTradeoff_mem_Icc μ x
    have hy := gaussianTradeoff_mem_Icc μ y
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · have hr_ioo : (r : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0), hr⟩
    obtain ⟨ε, hε, hmono_diff⟩ :=
      exists_monotoneOn_rpow_sub_one_sub_gaussianTradeoff μ hr_ioo
    let h : ℝ → ℝ := fun x ↦ 1 - gaussianTradeoff μ x
    have hh_mono : MonotoneOn h (Icc 0 1) := fun _ _ _ _ huv ↦
      sub_le_sub_left (gaussianTradeoff_antitone μ huv) 1
    have hhol_left : HolderOnWith 1 r h (Icc 0 ε) :=
      holderOnWith_of_monotoneOn_sub (hh_mono.mono (Icc_subset_Icc_right hε.2.le)) hmono_diff
        ((holderOnWith_rpow_Ici hr.le).mono fun _ hx ↦ hx.1)
    let Lval : ℝ := Real.exp (-μ * stdNormalQuantile ε - μ ^ 2 / 2)
    have hL_pos : 0 < Lval := Real.exp_pos _
    let L : ℝ≥0 := ⟨Lval, hL_pos.le⟩
    have hright : ∀ {u v : ℝ}, ε ≤ u → u ≤ v → v ≤ 1 →
        h v - h u ≤ (L : ℝ) * (v - u) ^ (r : ℝ) := by
      intro u v hu huv hv
      rcases eq_or_lt_of_le huv with rfl | hlt
      · simp [hr_ioo.1.ne']
      · have hcont : ContinuousOn h (Icc u v) :=
          continuousOn_const.sub ((continuousOn_gaussianTradeoff μ).mono
            (Icc_subset_Icc (hε.1.le.trans hu) hv))
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
          (fun x ↦ Real.exp (-μ * stdNormalQuantile x - μ ^ 2 / 2)) hlt hcont
          (fun x hx ↦ hasDerivAt_one_sub_gaussianTradeoff μ
            ⟨lt_of_le_of_lt (hε.1.le.trans hu) hx.1, hx.2.trans_le hv⟩)
        have hc_gt : ε < c := lt_of_le_of_lt hu hc.1
        have hqc : stdNormalQuantile ε ≤ stdNormalQuantile c :=
          (strictMonoOn_stdNormalQuantile hε ⟨lt_trans hε.1 hc_gt, hc.2.trans_le hv⟩ hc_gt).le
        have hderiv_le : Real.exp (-μ * stdNormalQuantile c - μ ^ 2 / 2) ≤ Lval :=
          Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hqc hμ])
        have hvu_pos : 0 < v - u := sub_pos.mpr hlt
        have hlip : h v - h u ≤ Lval * (v - u) := by
          rw [eq_div_iff hvu_pos.ne'] at hslope; nlinarith
        have hrpow_ge : v - u ≤ (v - u) ^ (r : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hvu_pos (by linarith [hε.1]) hr.le
        exact hlip.trans (mul_le_mul_of_nonneg_left hrpow_ge hL_pos.le)
    refine ⟨L + 1, add_pos_of_nonneg_of_pos L.coe_nonneg zero_lt_one,
      holderOnWith_of_dist_le fun x hx y hy ↦ ?_⟩
    have hstep : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
        dist (gaussianTradeoff μ u) (gaussianTradeoff μ v) ≤
          ((L + 1 : ℝ≥0) : ℝ) * dist u v ^ (r : ℝ) := by
      intro u v hu hv huv
      have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
      have hhu : 0 ≤ h v - h u := sub_nonneg.mpr (hh_mono hu hv huv)
      have hdist_eq : dist (gaussianTradeoff μ u) (gaussianTradeoff μ v) = h v - h u := by
        rw [Real.dist_eq, show gaussianTradeoff μ u - gaussianTradeoff μ v = h v - h u by
          dsimp only [h]; ring, abs_of_nonneg hhu]
      have hdist_uv : dist u v = v - u := by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hvu]
      rw [hdist_eq, hdist_uv, NNReal.coe_add, NNReal.coe_one]
      by_cases hvε : v ≤ ε
      · have hle := hhol_left.dist_le ⟨hu.1, huv.trans hvε⟩ ⟨hv.1, hvε⟩
        rw [Real.dist_eq, abs_sub_comm (h u), abs_of_nonneg hhu, hdist_uv, NNReal.coe_one,
          one_mul] at hle
        nlinarith [Real.rpow_nonneg hvu (r : ℝ), L.coe_nonneg]
      · by_cases huε : ε ≤ u
        · have hle := hright huε huv hv.2
          nlinarith [Real.rpow_nonneg hvu (r : ℝ)]
        · have hu_lt : u < ε := not_le.mp huε
          have hv_gt : ε < v := not_le.mp hvε
          have h1 := hhol_left.dist_le ⟨hu.1, hu_lt.le⟩ ⟨hε.1.le, le_rfl⟩
          have heu : 0 ≤ ε - u := sub_nonneg.mpr hu_lt.le
          have hheu : 0 ≤ h ε - h u :=
            sub_nonneg.mpr (hh_mono hu ⟨hε.1.le, hε.2.le⟩ hu_lt.le)
          rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (h u), abs_sub_comm u ε,
            abs_of_nonneg hheu, abs_of_nonneg heu, NNReal.coe_one, one_mul] at h1
          have h2 := hright le_rfl hv_gt.le hv.2
          have hm1 := Real.rpow_le_rpow heu (by linarith : ε - u ≤ v - u) r.coe_nonneg
          have hm2 := Real.rpow_le_rpow (sub_nonneg.mpr hv_gt.le)
            (by linarith : v - ε ≤ v - u) r.coe_nonneg
          calc
            h v - h u = (h v - h ε) + (h ε - h u) := by ring
            _ ≤ (L : ℝ) * (v - ε) ^ (r : ℝ) + (ε - u) ^ (r : ℝ) := add_le_add h2 h1
            _ ≤ (L : ℝ) * (v - u) ^ (r : ℝ) + (v - u) ^ (r : ℝ) :=
                add_le_add (mul_le_mul_of_nonneg_left hm2 L.coe_nonneg) hm1
            _ = ((L : ℝ) + 1) * (v - u) ^ (r : ℝ) := by ring
    rcases le_total x y with hxy | hyx
    · exact hstep hx hy hxy
    · rw [dist_comm (gaussianTradeoff μ x), dist_comm x y]; exact hstep hy hx hyx

/-- **Sharpness at $r = 1$**: for every strictly positive separation $\mu > 0$,
`gaussianTradeoff μ` is **not** Lipschitz on $[0, 1]$. -/
theorem not_exists_lipschitzOnWith_gaussianTradeoff {μ : ℝ} (hμ : 0 < μ) :
    ¬ ∃ K : ℝ≥0, LipschitzOnWith K (gaussianTradeoff μ) (Icc (0 : ℝ) 1) := by
  rintro ⟨K, hlip⟩
  let t : ℝ := max 1 ((Real.log ((K : ℝ) + 1) + μ ^ 2 / 2 + 1) / μ)
  let α := cdf (gaussianReal 0 1) (-t)
  have hα_pos : 0 < α := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-t)
  have hα_lt : α < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (-t)
  have hdist := hlip.dist_le_mul 0 ⟨le_rfl, zero_le_one⟩ α ⟨hα_pos.le, hα_lt.le⟩
  rw [gaussianTradeoff_zero, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg,
    abs_of_pos hα_pos, abs_of_nonneg (sub_nonneg.mpr (gaussianTradeoff_mem_Icc μ α).2)] at hdist
  let h : ℝ → ℝ := fun x ↦ 1 - gaussianTradeoff μ x
  have hcont : ContinuousOn h (Icc 0 α) :=
    continuousOn_const.sub
      ((continuousOn_gaussianTradeoff μ).mono (Icc_subset_Icc_right hα_lt.le))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
    (fun x ↦ Real.exp (-μ * stdNormalQuantile x - μ ^ 2 / 2)) hα_pos hcont
    (fun x hx ↦ hasDerivAt_one_sub_gaussianTradeoff μ ⟨hx.1, hx.2.trans hα_lt⟩)
  have hqc : stdNormalQuantile c < -t := by
    rw [← stdNormalQuantile_cdf_gaussianReal (-t)]
    exact strictMonoOn_stdNormalQuantile ⟨hc.1, hc.2.trans hα_lt⟩ ⟨hα_pos, hα_lt⟩ hc.2
  have ht_bound : (Real.log ((K : ℝ) + 1) + μ ^ 2 / 2 + 1) / μ ≤ t := le_max_right _ _
  have hμt : Real.log ((K : ℝ) + 1) + μ ^ 2 / 2 + 1 ≤ μ * t := by
    rw [div_le_iff₀ hμ] at ht_bound; linarith
  have hexp_gt : (K : ℝ) + 1 < Real.exp (-μ * stdNormalQuantile c - μ ^ 2 / 2) := by
    rw [← Real.exp_log (by positivity : 0 < (K : ℝ) + 1)]
    exact Real.exp_lt_exp.mpr (by nlinarith [mul_lt_mul_of_pos_left hqc hμ])
  have h0 : h 0 = 0 := by simp [h]
  rw [h0, sub_zero, sub_zero, eq_div_iff hα_pos.ne'] at hslope
  have hgt : ((K : ℝ) + 1) * α < h α := by
    rw [← hslope]; exact mul_lt_mul_of_pos_right hexp_gt hα_pos
  dsimp only [h] at hgt
  nlinarith

private lemma intervalIntegral_exp_neg_sq_eq_cdf (u v : ℝ) :
    (∫ x in u..v, Real.exp (-x ^ 2)) =
      √Real.pi * (cdf (gaussianReal 0 1) (√2 * v) - cdf (gaussianReal 0 1) (√2 * u)) := by
  let F : ℝ → ℝ := fun x ↦ √Real.pi * cdf (gaussianReal 0 1) (√2 * x)
  have hderiv : ∀ x ∈ uIcc u v, HasDerivAt F (Real.exp (-x ^ 2)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ √2 * y) √2 x := by
      simpa using (hasDerivAt_id x).const_mul √2
    have hcomp := ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      (√2 * x)).comp x hlin).const_mul √Real.pi
    refine hcomp.congr_deriv ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sqrt_mul zero_le_two,
      show -((√2 * x) ^ 2 / 2) = -x ^ 2 by rw [mul_pow, Real.sq_sqrt zero_le_two]; ring]
    have hp : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h2 : 0 < (√2 : ℝ) := Real.sqrt_pos.mpr zero_lt_two
    field_simp [hp.ne', h2.ne']
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)]
  dsimp only [F]; ring

/-- **Shifted Gaussian Integral Inequality**: for every $r \in [0, 1)$, there exists a constant
$C > 0$ such that for all real numbers $a \le b$,
$\int_{a+1}^{b+1} e^{-x^2}\,dx \le C \bigl(\int_a^b e^{-x^2}\,dx\bigr)^r$. -/
theorem exists_shifted_gaussian_integral_le_rpow {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ∃ C > 0, ∀ ⦃a b : ℝ⦄, a ≤ b →
      (∫ x in a + 1..b + 1, Real.exp (-x ^ 2)) ≤ C * (∫ x in a..b, Real.exp (-x ^ 2)) ^ r := by
  obtain ⟨K, hK_pos, hhol⟩ :=
    exists_holderOnWith_gaussianTradeoff (μ := √2) (Real.sqrt_nonneg 2) (r := ⟨r, hr.1⟩) hr.2
  have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let C : ℝ := (√Real.pi) ^ (1 - r) * (K : ℝ)
  refine ⟨C, mul_pos (Real.rpow_pos_of_pos hpi_pos _) (NNReal.coe_pos.mpr hK_pos),
    fun a b hab ↦ ?_⟩
  let α₁ := cdf (gaussianReal 0 1) (√2 * a)
  let α₂ := cdf (gaussianReal 0 1) (√2 * b)
  have hα₁_ioo : α₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
  have hα₂_ioo : α₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
  have hα_le : α₁ ≤ α₂ :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg 2))
  have hshift : ∀ t : ℝ, cdf (gaussianReal 0 1) (√2 * (t + 1)) =
      1 - gaussianTradeoff √2 (cdf (gaussianReal 0 1) (√2 * t)) := fun t ↦ by
    have ht_ioo : cdf (gaussianReal 0 1) (√2 * t) ∈ Ioo (0 : ℝ) 1 :=
      ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
        TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
    rw [one_sub_gaussianTradeoff_of_mem_Ioo √2 ht_ioo, stdNormalQuantile_cdf_gaussianReal (√2 * t)]
    congr 1; ring
  rw [intervalIntegral_exp_neg_sq_eq_cdf (a + 1) (b + 1), intervalIntegral_exp_neg_sq_eq_cdf a b,
    hshift b, hshift a]
  change √Real.pi * ((1 - gaussianTradeoff √2 α₂) - (1 - gaussianTradeoff √2 α₁)) ≤
    C * (√Real.pi * (α₂ - α₁)) ^ r
  have hdiff_nn : 0 ≤ gaussianTradeoff √2 α₁ - gaussianTradeoff √2 α₂ :=
    sub_nonneg.mpr (gaussianTradeoff_antitone √2 hα_le)
  have hhol_le := hhol.dist_le ⟨hα₁_ioo.1.le, hα₁_ioo.2.le⟩ ⟨hα₂_ioo.1.le, hα₂_ioo.2.le⟩
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hdiff_nn, abs_sub_comm α₁ α₂,
    abs_of_nonneg (sub_nonneg.mpr hα_le)] at hhol_le
  rw [show (1 - gaussianTradeoff √2 α₂) - (1 - gaussianTradeoff √2 α₁) =
    gaussianTradeoff √2 α₁ - gaussianTradeoff √2 α₂ by ring]
  calc
    √Real.pi * (gaussianTradeoff √2 α₁ - gaussianTradeoff √2 α₂)
      ≤ √Real.pi * ((K : ℝ) * (α₂ - α₁) ^ r) :=
        mul_le_mul_of_nonneg_left hhol_le hpi_pos.le
    _ = ((√Real.pi) ^ (1 - r) * (√Real.pi) ^ r) * (K : ℝ) * (α₂ - α₁) ^ r := by
        rw [← Real.rpow_add hpi_pos, sub_add_cancel, Real.rpow_one]; ring
    _ = C * (√Real.pi * (α₂ - α₁)) ^ r := by
        rw [Real.mul_rpow hpi_pos.le (sub_nonneg.mpr hα_le)]; dsimp only [C]; ring

end PaperLib.InformationTheory
