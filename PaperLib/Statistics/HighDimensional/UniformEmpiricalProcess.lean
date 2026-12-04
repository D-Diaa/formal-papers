/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.Bracketing
public import PaperLib.Probability.EmpiricalProcess.UniformEntropy
public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.Concentration.SubGamma

/-!
# Pollard's Uniform-Entropy Empirical Central Limit Theorem and Wiener Bridge

This module formalizes empirical Brownian-bridge covariance matrices, uniform $L^2(Q)$ covering
numbers scaled by an envelope $F$, Pollard's uniform-entropy integrability condition, Pollard's
uniform-entropy empirical process central limit theorem on the canonical empirical process carrier
`ProbabilityTheory.empiricalProcessOfFintype`, the functional Donsker Wiener-measure invariance
principle on `C([0, 1], ℝ)`, and sharpness separations for Laplace tails and finite-set indicators.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Statistics.HighDimensional.empiricalProcessCovMatrix`: empirical Brownian-bridge
  covariance matrix $\Sigma_P(J)_{f, g} = \int f g \, dP - (\int f \, dP)(\int g \, dP)$ on a
  finite function collection $J$.
* `PaperLib.Statistics.HighDimensional.uniformEntropyNumber`: uniform $L^2(Q)$ covering number
  $\sup_Q N(\mathcal{F}, L^2(Q), \varepsilon \|F\|_{L^2(Q)})$ over finitely supported probability
  measures $Q$.
* `PaperLib.Statistics.HighDimensional.HasUniformEntropy`: Pollard's uniform-entropy
  integrability condition $\int_0^1 \sqrt{\log N_{\mathrm{unif}}(\mathcal{F}, F, \varepsilon)}
  \, d\varepsilon < \infty$.

## Main results

* `PaperLib.Statistics.HighDimensional.empiricalProcessCovMatrix_eq_covariance`,
  `PaperLib.Statistics.HighDimensional.empiricalProcessCovMatrix_posSemidef`: identification of
  `empiricalProcessCovMatrix` with `ProbabilityTheory.covariance` and positive semidefiniteness for
  $L^2(P)$ classes.
* `PaperLib.Statistics.HighDimensional.uniformEntropyNumber_empty`,
  `PaperLib.Statistics.HighDimensional.uniformEntropyNumber_singleton`,
  `PaperLib.Statistics.HighDimensional.uniformEntropyNumber_anti`,
  `PaperLib.Statistics.HighDimensional.uniformEntropyNumber_mono_set`,
  `PaperLib.Statistics.HighDimensional.discreteLqCoveringNumber_le_uniformEntropyNumber`,
  `PaperLib.Statistics.HighDimensional.uniformEntropyNumber_union_le`,
  `PaperLib.Statistics.HighDimensional.HasUniformEntropy.mono_set`,
  `PaperLib.Statistics.HighDimensional.HasUniformEntropy.tendsto_integral_zero`: order,
  monotonicity, subadditivity, subset stability, and small-scale vanishing of the uniform entropy
  integral.
* `PaperLib.Statistics.HighDimensional.donsker_of_uniform_entropy`: Pollard–Donsker
  uniform-entropy empirical process theorem (finite-dimensional CLT, $L^2(P)$ total boundedness,
  Giné–Zinn symmetrized oscillation bound, and local empirical Rademacher control).
* `PaperLib.Statistics.HighDimensional.donsker_wienerMeasure_bridge`: weak convergence of
  normalized polygonal Donsker walks in `C([0, 1], ℝ)` to `ProbabilityTheory.wienerMeasure`.
* `PaperLib.Statistics.HighDimensional.exists_non_donsker_rademacher_sharpness`: sharpness
  separation showing that standard Laplace has no sub-Gaussian MGF and that finite-set indicators
  fail the Glivenko–Cantelli property under Lebesgue measure on $[0, 1]$.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics* (1996), Springer Series in Statistics, Chapters 2.5 and 2.6,
  doi:10.1007/978-1-4757-2545-2, ISBN 0-387-94640-3.
* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), Wiley Series in
  Probability and Statistics, Chapter 2, doi:10.1002/9780470316962, ISBN 0-471-19745-9, MR1700749.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence* (2013), Oxford University Press, Chapters 2 and 11--13,
  doi:10.1093/acprof:oso/9780199535255.001.0001, ISBN 978-0-19-953525-5.

## Tags

empirical process, uniform entropy, Pollard Donsker theorem, Wiener measure, Rademacher complexity
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace PaperLib.Statistics.HighDimensional

/-! ### 1. Empirical Process Covariance Matrix and Uniform Entropy -/

section Definitions

/-- Empirical Brownian-bridge covariance matrix `Σ_{f, g} = P(f g) - (P f)(P g)` on `J`. -/
def empiricalProcessCovMatrix {α : Type*} [MeasurableSpace α] (P : Measure α)
    (J : Finset (α → ℝ)) : Matrix J J ℝ :=
  fun f g ↦ ∫ a, f.1 a * g.1 a ∂P - (∫ a, f.1 a ∂P) * (∫ a, g.1 a ∂P)

/-- Definitional expansion of `empiricalProcessCovMatrix`. -/
lemma empiricalProcessCovMatrix_def {α : Type*} [MeasurableSpace α] (P : Measure α)
    (J : Finset (α → ℝ)) :
    empiricalProcessCovMatrix P J =
      fun f g ↦ ∫ a, f.1 a * g.1 a ∂P - (∫ a, f.1 a ∂P) * (∫ a, g.1 a ∂P) := by rfl

/-- Entrywise evaluation of `empiricalProcessCovMatrix`. -/
@[grind =]
theorem empiricalProcessCovMatrix_apply {α : Type*} [MeasurableSpace α] (P : Measure α)
    (J : Finset (α → ℝ)) (f g : J) :
    empiricalProcessCovMatrix P J f g =
      ∫ a, f.1 a * g.1 a ∂P - (∫ a, f.1 a ∂P) * (∫ a, g.1 a ∂P) := by rfl

/-- The empirical process covariance matrix `empiricalProcessCovMatrix P J` is symmetric. -/
theorem empiricalProcessCovMatrix_transpose {α : Type*} [MeasurableSpace α] (P : Measure α)
    (J : Finset (α → ℝ)) :
    (empiricalProcessCovMatrix P J)ᵀ = empiricalProcessCovMatrix P J := by
  ext f g
  simp only [Matrix.transpose_apply, empiricalProcessCovMatrix_apply]
  have hmul : (∫ a, g.1 a * f.1 a ∂P) = ∫ a, f.1 a * g.1 a ∂P :=
    integral_congr_ae (ae_of_all _ fun a ↦ mul_comm _ _)
  rw [hmul, mul_comm (∫ a, g.1 a ∂P) (∫ a, f.1 a ∂P)]

/-- The real matrix `empiricalProcessCovMatrix P J` is Hermitian. -/
theorem empiricalProcessCovMatrix_isHermitian {α : Type*} [MeasurableSpace α] (P : Measure α)
    (J : Finset (α → ℝ)) :
    (empiricalProcessCovMatrix P J).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact empiricalProcessCovMatrix_transpose P J

/-- For `L^2(P)` functions on a probability space, `empiricalProcessCovMatrix P J f g` equals the
probabilistic covariance `cov[f.1, g.1; P]`. -/
theorem empiricalProcessCovMatrix_eq_covariance {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (J : Finset (α → ℝ)) {f g : J} (hf : MemLp f.1 2 P)
    (hg : MemLp g.1 2 P) :
    empiricalProcessCovMatrix P J f g = cov[f.1, g.1; P] := by
  rw [empiricalProcessCovMatrix_apply, ProbabilityTheory.covariance_eq_sub hf hg]
  rfl

/-- Diagonal entries of `empiricalProcessCovMatrix P J` equal the variances `Var[f.1; P]`. -/
theorem empiricalProcessCovMatrix_diag_eq_variance {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (J : Finset (α → ℝ)) {f : J} (hf : MemLp f.1 2 P) :
    empiricalProcessCovMatrix P J f f = Var[f.1; P] := by
  rw [empiricalProcessCovMatrix_eq_covariance P J hf hf,
    ProbabilityTheory.covariance_self hf.aemeasurable]

/-- Diagonal entries of `empiricalProcessCovMatrix P J` are nonnegative for `L^2(P)` functions. -/
theorem empiricalProcessCovMatrix_diag_nonneg {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (J : Finset (α → ℝ)) {f : J} (hf : MemLp f.1 2 P) :
    0 ≤ empiricalProcessCovMatrix P J f f := by
  rw [empiricalProcessCovMatrix_diag_eq_variance P J hf]
  exact ProbabilityTheory.variance_nonneg _ _

/-- The empirical process covariance matrix `empiricalProcessCovMatrix P J` is positive
semidefinite whenever every function in `J` belongs to `L^2(P)`. -/
theorem empiricalProcessCovMatrix_posSemidef {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (J : Finset (α → ℝ)) (hJ_L2 : ∀ f ∈ J, MemLp f 2 P) :
    (empiricalProcessCovMatrix P J).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (empiricalProcessCovMatrix_isHermitian P J) fun x ↦ ?_
  have hx_L2 : ∀ f : J, MemLp (fun a ↦ x f * f.1 a) 2 P :=
    fun f ↦ (hJ_L2 f.1 f.2).const_mul (x f)
  have hquad : star x ⬝ᵥ ((empiricalProcessCovMatrix P J) *ᵥ x) =
      Var[fun a ↦ ∑ f : J, x f * f.1 a; P] := by
    rw [← ProbabilityTheory.covariance_self
      (Finset.aemeasurable_fun_sum Finset.univ
        fun f _ ↦ (hx_L2 f).aestronglyMeasurable.aemeasurable),
      ProbabilityTheory.covariance_fun_sum_fun_sum hx_L2 hx_L2]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    rw [empiricalProcessCovMatrix_eq_covariance P J (hJ_L2 f.1 f.2) (hJ_L2 g.1 g.2),
      ProbabilityTheory.covariance_const_mul_left,
      ProbabilityTheory.covariance_const_mul_right]
    ring
  rw [hquad]
  exact ProbabilityTheory.variance_nonneg _ _

/-- Uniform $L^2(Q)$ covering number `sup_Q N(ℱ, L^2(Q), ε ‖F‖_{L^2(Q)})` over finitely
supported probability measures `Q = ∑_{a ∈ s} w(a) δ_a`. -/
def uniformEntropyNumber {α : Type*} (ℱ : Set (α → ℝ)) (F : α → ℝ) (ε : ℝ) : ℕ∞ :=
  ⨆ (s : Finset α) (w : α → ℝ≥0) (_ : ∑ a ∈ s, w a = 1),
    ProbabilityTheory.discreteLqCoveringNumber s w 2
      (ε * ProbabilityTheory.discreteLqDist s w 2 F 0) ℱ

/-- Definitional expansion of `uniformEntropyNumber`. -/
lemma uniformEntropyNumber_def {α : Type*} (ℱ : Set (α → ℝ)) (F : α → ℝ) (ε : ℝ) :
    uniformEntropyNumber ℱ F ε =
      ⨆ (s : Finset α) (w : α → ℝ≥0) (_ : ∑ a ∈ s, w a = 1),
        ProbabilityTheory.discreteLqCoveringNumber s w 2
          (ε * ProbabilityTheory.discreteLqDist s w 2 F 0) ℱ := by rfl

/-- Evaluation identity for `uniformEntropyNumber`. -/
@[grind =]
theorem uniformEntropyNumber_apply {α : Type*} (ℱ : Set (α → ℝ)) (F : α → ℝ) (ε : ℝ) :
    uniformEntropyNumber ℱ F ε =
      ⨆ (s : Finset α) (w : α → ℝ≥0) (_ : ∑ a ∈ s, w a = 1),
        ProbabilityTheory.discreteLqCoveringNumber s w 2
          (ε * ProbabilityTheory.discreteLqDist s w 2 F 0) ℱ := by rfl

/-- The uniform covering number of the empty class is `0`. -/
@[simp]
theorem uniformEntropyNumber_empty {α : Type*} (F : α → ℝ) (ε : ℝ) :
    uniformEntropyNumber (∅ : Set (α → ℝ)) F ε = 0 := by
  rw [uniformEntropyNumber_def]
  simp only [ProbabilityTheory.discreteLqCoveringNumber_empty]
  exact le_antisymm (iSup₂_le fun _ _ ↦ iSup_le fun _ ↦ le_rfl) (OrderBot.bot_le _)

/-- Every discrete probability-weighted $L^2(Q)$ covering number at radius
`ε * ‖F‖_{L^2(Q)}` is bounded above by `uniformEntropyNumber ℱ F ε`. -/
theorem discreteLqCoveringNumber_le_uniformEntropyNumber {α : Type*} (s : Finset α)
    (w : α → ℝ≥0) (hw : ∑ a ∈ s, w a = 1) (ℱ : Set (α → ℝ)) (F : α → ℝ) (ε : ℝ) :
    ProbabilityTheory.discreteLqCoveringNumber s w 2
        (ε * ProbabilityTheory.discreteLqDist s w 2 F 0) ℱ ≤
      uniformEntropyNumber ℱ F ε := by
  rw [uniformEntropyNumber_def]
  exact le_iSup₂_of_le s w (le_iSup_of_le hw le_rfl)

/-- Upper bound criterion for `uniformEntropyNumber ℱ F ε` over all finitely supported
probability weights `(s, w)`. -/
theorem uniformEntropyNumber_le {α : Type*} {ℱ : Set (α → ℝ)} {F : α → ℝ} {ε : ℝ} {M : ℕ∞}
    (h : ∀ (s : Finset α) (w : α → ℝ≥0), ∑ a ∈ s, w a = 1 →
      ProbabilityTheory.discreteLqCoveringNumber s w 2
        (ε * ProbabilityTheory.discreteLqDist s w 2 F 0) ℱ ≤ M) :
    uniformEntropyNumber ℱ F ε ≤ M := by
  rw [uniformEntropyNumber_def]
  exact iSup₂_le fun s w ↦ iSup_le fun hw ↦ h s w hw

/-- The uniform covering number of a singleton class on a nonempty domain at nonnegative radius
is `1`. -/
theorem uniformEntropyNumber_singleton {α : Type*} [Nonempty α] (f F : α → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    uniformEntropyNumber ({f} : Set (α → ℝ)) F ε = 1 := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  refine le_antisymm (uniformEntropyNumber_le fun s w _ ↦ ?_) ?_
  · rw [ProbabilityTheory.discreteLqCoveringNumber_singleton s w zero_lt_two
      (mul_nonneg hε (ProbabilityTheory.discreteLqDist_nonneg s w 2 F 0)) f]
  · have hcov := discreteLqCoveringNumber_le_uniformEntropyNumber {a₀} (fun _ ↦ 1) (by simp)
      {f} F ε
    rwa [ProbabilityTheory.discreteLqCoveringNumber_singleton {a₀} (fun _ ↦ 1) zero_lt_two
      (mul_nonneg hε (ProbabilityTheory.discreteLqDist_nonneg _ _ _ _ _)) f] at hcov

/-- Antitonicity of `uniformEntropyNumber` in the relative scale parameter `ε`. -/
@[gcongr]
theorem uniformEntropyNumber_anti {α : Type*} (ℱ : Set (α → ℝ)) (F : α → ℝ) {ε₁ ε₂ : ℝ}
    (hle : ε₁ ≤ ε₂) :
    uniformEntropyNumber ℱ F ε₂ ≤ uniformEntropyNumber ℱ F ε₁ := by
  simp_rw [uniformEntropyNumber_def]
  exact iSup₂_mono fun s w ↦ iSup_mono fun _ ↦
    ProbabilityTheory.discreteLqCoveringNumber_anti s w 2
      (mul_le_mul_of_nonneg_right hle (ProbabilityTheory.discreteLqDist_nonneg _ _ _ _ _)) ℱ

/-- Monotonicity of `uniformEntropyNumber` in the function class `ℱ`. -/
@[gcongr]
theorem uniformEntropyNumber_mono_set {α : Type*} {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢)
    (F : α → ℝ) (ε : ℝ) :
    uniformEntropyNumber ℱ F ε ≤ uniformEntropyNumber 𝒢 F ε := by
  simp_rw [uniformEntropyNumber_def]
  exact iSup₂_mono fun s w ↦ iSup_mono fun _ ↦
    ProbabilityTheory.discreteLqCoveringNumber_mono_set s w 2 _ hsub

/-- Subadditivity of `uniformEntropyNumber` under binary unions of function classes. -/
theorem uniformEntropyNumber_union_le {α : Type*} (ℱ 𝒢 : Set (α → ℝ)) (F : α → ℝ) (ε : ℝ) :
    uniformEntropyNumber (ℱ ∪ 𝒢) F ε ≤
      uniformEntropyNumber ℱ F ε + uniformEntropyNumber 𝒢 F ε :=
  uniformEntropyNumber_le fun s w hw ↦
    (ProbabilityTheory.discreteLqCoveringNumber_union_le s w 2 _ ℱ 𝒢).trans
      (add_le_add
        (discreteLqCoveringNumber_le_uniformEntropyNumber s w hw ℱ F ε)
        (discreteLqCoveringNumber_le_uniformEntropyNumber s w hw 𝒢 F ε))

/-- Pollard's uniform entropy condition for `ℱ` with envelope `F`. -/
def HasUniformEntropy {α : Type*} (ℱ : Set (α → ℝ)) (F : α → ℝ) : Prop :=
  (∀ ε ∈ Set.Ioc 0 1, uniformEntropyNumber ℱ F ε ≠ ⊤) ∧
    MeasureTheory.IntegrableOn
      (fun ε : ℝ ↦ Real.sqrt (Real.log ((uniformEntropyNumber ℱ F ε).toNat : ℝ)))
      (Set.Ioc 0 1)

/-- Definitional expansion of `HasUniformEntropy`. -/
lemma hasUniformEntropy_def {α : Type*} (ℱ : Set (α → ℝ)) (F : α → ℝ) :
    HasUniformEntropy ℱ F =
      ((∀ ε ∈ Set.Ioc 0 1, uniformEntropyNumber ℱ F ε ≠ ⊤) ∧
        MeasureTheory.IntegrableOn
          (fun ε : ℝ ↦ Real.sqrt (Real.log ((uniformEntropyNumber ℱ F ε).toNat : ℝ)))
          (Set.Ioc 0 1)) := by rfl

/-- Characterization of `HasUniformEntropy`. -/
@[grind =]
theorem hasUniformEntropy_iff {α : Type*} {ℱ : Set (α → ℝ)} {F : α → ℝ} :
    HasUniformEntropy ℱ F ↔
      (∀ ε ∈ Set.Ioc 0 1, uniformEntropyNumber ℱ F ε ≠ ⊤) ∧
        MeasureTheory.IntegrableOn
          (fun ε : ℝ ↦ Real.sqrt (Real.log ((uniformEntropyNumber ℱ F ε).toNat : ℝ)))
          (Set.Ioc 0 1) := by rfl

/-- Finiteness of uniform covering numbers on `(0, 1]` extracted from `HasUniformEntropy`. -/
theorem HasUniformEntropy.ne_top {α : Type*} {ℱ : Set (α → ℝ)} {F : α → ℝ}
    (h : HasUniformEntropy ℱ F) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    uniformEntropyNumber ℱ F ε ≠ ⊤ :=
  (hasUniformEntropy_iff.mp h).1 ε hε

/-- Integrability of the uniform entropy integrand on `(0, 1]` extracted from
`HasUniformEntropy`. -/
theorem HasUniformEntropy.integrableOn {α : Type*} {ℱ : Set (α → ℝ)} {F : α → ℝ}
    (h : HasUniformEntropy ℱ F) :
    MeasureTheory.IntegrableOn
      (fun ε : ℝ ↦ Real.sqrt (Real.log ((uniformEntropyNumber ℱ F ε).toNat : ℝ)))
      (Set.Ioc 0 1) :=
  (hasUniformEntropy_iff.mp h).2

/-- The empty class satisfies `HasUniformEntropy` for every envelope `F`. -/
@[simp]
theorem hasUniformEntropy_empty {α : Type*} (F : α → ℝ) :
    HasUniformEntropy (∅ : Set (α → ℝ)) F := by
  rw [hasUniformEntropy_iff]
  refine ⟨fun ε _ ↦ by simp, ?_⟩
  simp only [uniformEntropyNumber_empty, ENat.toNat_zero, Nat.cast_zero, Real.log_zero,
    Real.sqrt_zero]
  exact integrableOn_zero

end Definitions

/-! ### 2. Monotonicity Helpers and Pollard–Donsker Uniform-Entropy Theorem -/

section PollardDonsker

private lemma sqrt_log_natCast_mono {m n : ℕ} (h : m ≤ n) :
    Real.sqrt (Real.log (m : ℝ)) ≤ Real.sqrt (Real.log (n : ℝ)) := by
  refine Real.sqrt_le_sqrt ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hn)
  · exact Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

private lemma sqrt_log_enat_toNat_mono {a b : ℕ∞} (hab : a ≤ b) (hb : b ≠ ⊤) :
    Real.sqrt (Real.log (a.toNat : ℝ)) ≤ Real.sqrt (Real.log (b.toNat : ℝ)) :=
  sqrt_log_natCast_mono (ENat.toNat_le_toNat hab hb)

private lemma aestronglyMeasurable_of_antitoneOn_Ioc {h : ℝ → ℝ} {δ : ℝ}
    (hh : AntitoneOn h (Set.Ioc 0 δ)) :
    AEStronglyMeasurable h (volume.restrict (Set.Ioc 0 δ)) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [Set.Ioc_eq_empty_of_le hδ, Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure h
  · let a : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
    have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos hδ (by positivity)
    have ha_lt : ∀ n, a n < δ := fun n ↦
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith)
    let g : ℕ → ℝ → ℝ := fun n x ↦ h (max (a n) (min x δ))
    have hg_mem : ∀ n x, max (a n) (min x δ) ∈ Set.Ioc 0 δ := fun n x ↦
      ⟨(ha_pos n).trans_le (le_max_left _ _), max_le (ha_lt n).le (min_le_right _ _)⟩
    have hg_anti : ∀ n, Antitone (g n) := fun n _ _ hxy ↦
      hh (hg_mem n _) (hg_mem n _) (max_le_max_left _ (min_le_min_right _ hxy))
    have ha_tendsto : Tendsto a atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 δ)),
        Tendsto (fun n ↦ g n x) atTop (𝓝 (h x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.mp ha_tendsto).2 x hx.1] with n hn
      dsimp only [g]
      rw [min_eq_left hx.2, max_eq_right hn.le]
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hg_anti n).measurable.aestronglyMeasurable) hlim

/-- Subset stability of `HasUniformEntropy`: every subclass `𝒢 ⊆ ℱ` inherits
`HasUniformEntropy` from `ℱ`. -/
theorem HasUniformEntropy.mono_set {α : Type*} {ℱ 𝒢 : Set (α → ℝ)} (hsub : 𝒢 ⊆ ℱ)
    {F : α → ℝ} (h : HasUniformEntropy ℱ F) :
    HasUniformEntropy 𝒢 F := by
  rw [hasUniformEntropy_iff]
  have hfin : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, uniformEntropyNumber 𝒢 F ε ≠ ⊤ := fun ε hε ↦
    ne_top_of_le_ne_top (h.ne_top hε) (uniformEntropyNumber_mono_set hsub F ε)
  refine ⟨hfin, ?_⟩
  have hanti : AntitoneOn
      (fun ε : ℝ ↦ Real.sqrt (Real.log ((uniformEntropyNumber 𝒢 F ε).toNat : ℝ)))
      (Set.Ioc 0 1) :=
    fun _ hε₁ _ _ hle ↦ sqrt_log_enat_toNat_mono
      (uniformEntropyNumber_anti 𝒢 F hle) (hfin _ hε₁)
  refine h.integrableOn.mono' (aestronglyMeasurable_of_antitoneOn_Ioc hanti) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_log_enat_toNat_mono (uniformEntropyNumber_mono_set hsub F ε) (h.ne_top hε)

/-- Under Pollard's uniform entropy condition, the uniform entropy integral over `(0, δ]`
vanishes as `δ ↓ 0`. -/
theorem HasUniformEntropy.tendsto_integral_zero {α : Type*} {ℱ : Set (α → ℝ)} {F : α → ℝ}
    (hUnif : HasUniformEntropy ℱ F) :
    Tendsto (fun δ : ℝ ↦ ∫ ε in Set.Ioc 0 δ,
      Real.sqrt (Real.log ((uniformEntropyNumber ℱ F ε).toNat : ℝ))) (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun ε ↦ Real.sqrt (Real.log ((uniformEntropyNumber ℱ F ε).toNat : ℝ))
  have hg_int : IntegrableOn g (Set.Ioc 0 1) := hUnif.integrableOn
  have hdom : Tendsto (fun δ : ℝ ↦ ∫ ε, (Set.Ioc 0 δ).indicator g ε)
      (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun ε ↦ ‖(Set.Ioc 0 1).indicator g ε‖) ?_ ?_
      (hg_int.integrable_indicator measurableSet_Ioc).norm (ae_of_all _ fun ε ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      have hsub : Set.Ioc 0 δ ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc_right hδ.2.le
      rw [← Set.inter_eq_self_of_subset_left hsub, ← Set.indicator_indicator]
      exact (hg_int.integrable_indicator measurableSet_Ioc).aestronglyMeasurable.indicator
        measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      refine ae_of_all _ fun ε ↦ ?_
      by_cases hε : ε ∈ Set.Ioc 0 δ
      · rw [Set.indicator_of_mem hε,
          Set.indicator_of_mem (Set.Ioc_subset_Ioc_right hδ.2.le hε)]
      · rw [Set.indicator_of_notMem hε, norm_zero]
        exact norm_nonneg _
    · rcases le_or_gt ε 0 with hε | hε
      · exact tendsto_const_nhds.congr fun δ ↦
          (Set.indicator_of_notMem (by simp [hε]) g).symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
        exact (Set.indicator_of_notMem (by simp [not_le.mpr hδ.2]) g).symm
  simpa only [g, integral_indicator measurableSet_Ioc, integral_zero] using hdom

private lemma memLp_of_abs_le_memLp {α : Type*} [MeasurableSpace α] {P : Measure α}
    {f F : α → ℝ} (hf : Measurable f) (hF : MemLp F 2 P) (hbd : ∀ a, |f a| ≤ F a) :
    MemLp f 2 P :=
  hF.mono' hf.aestronglyMeasurable (ae_of_all _ fun a ↦ (Real.norm_eq_abs _).trans_le (hbd a))

private lemma sSup_const_mul_image {β : Type*} {s : Set β} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (φ : β → ℝ) (hbdd : BddAbove (φ '' s)) :
    sSup ((fun b ↦ c * φ b) '' s) = c * sSup (φ '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨b₀, hb₀⟩ := hs
    have himg : ((fun b ↦ (0 : ℝ) * φ b) '' s) = {0} := by
      ext r
      simp only [mem_image, zero_mul, mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun h ↦ ⟨b₀, hb₀, h.symm⟩⟩
    rw [himg, csSup_singleton, zero_mul]
  · refine le_antisymm (csSup_le (hs.image _) ?_) ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨b, hb, rfl⟩) hc_pos.le
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (hs.image _) ?_
      rintro _ ⟨b, hb, rfl⟩
      rw [le_div_iff₀' hc_pos]
      exact le_csSup ⟨c * sSup (φ '' s), by
        rintro _ ⟨b', hb', rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨b', hb', rfl⟩) hc_pos.le⟩ ⟨b, hb, rfl⟩

private lemma empiricalProcess_fdd_clt {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (P : Measure α) [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hX : ∀ k, Measurable (X k)) (hmap : ∀ k, μ.map (X k) = P)
    (hindep : iIndepFun X μ) (J : Finset (α → ℝ)) (hJ_meas : ∀ f ∈ J, Measurable f)
    (hJ_L2 : ∀ f ∈ J, MemLp f 2 P) :
    let _ := Classical.decEq (α → ℝ)
    (empiricalProcessCovMatrix P J).PosSemidef ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : Ω) ↦ WithLp.toLp 2 (fun f : J ↦
          ProbabilityTheory.empiricalProcessOfFintype P (fun k : Fin n ↦ X k ω) f.1))
        atTop (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J)
        (fun _ ↦ μ) (ProbabilityTheory.multivariateGaussian 0 (empiricalProcessCovMatrix P J)) := by
  intro instDec
  let Y : ℕ → Ω → EuclideanSpace ℝ J := fun k ω ↦ WithLp.toLp 2 (fun f : J ↦ f.1 (X k ω))
  have hφ : Measurable (fun a : α ↦ WithLp.toLp 2 (fun f : J ↦ f.1 a)) :=
    (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun f ↦ hJ_meas f.1 f.2)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ hφ.comp (hX k)
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun _ a ↦ WithLp.toLp 2 (fun f : J ↦ f.1 a)) (fun _ ↦ hφ)
  have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) μ μ := fun k ↦
    { aemeasurable_fst := (hY_meas k).aemeasurable
      aemeasurable_snd := (hY_meas 0).aemeasurable
      map_eq := by
        change μ.map ((fun a ↦ WithLp.toLp 2 (fun f : J ↦ f.1 a)) ∘ X k) =
          μ.map ((fun a ↦ WithLp.toLp 2 (fun f : J ↦ f.1 a)) ∘ X 0)
        rw [← Measure.map_map hφ (hX k), ← Measure.map_map hφ (hX 0), hmap k, hmap 0] }
  have hY0_L2 : MemLp (Y 0) 2 μ := by
    rw [memLp_piLp_iff]
    intro f
    change MemLp (f.1 ∘ X 0) 2 μ
    exact (memLp_map_measure_iff (hJ_meas f.1 f.2).aestronglyMeasurable
      (hX 0).aemeasurable).mp ((hmap 0).symm ▸ hJ_L2 f.1 f.2)
  have hcov_eq : TauCeti.covMatrix (μ.map (Y 0)) = empiricalProcessCovMatrix P J := by
    ext f g
    rw [ProbabilityTheory.covMatrix_map_apply hY0_L2 f g,
      empiricalProcessCovMatrix_eq_covariance P J (hJ_L2 f.1 f.2) (hJ_L2 g.1 g.2)]
    change cov[f.1 ∘ X 0, g.1 ∘ X 0; μ] = _
    rw [← covariance_map (hJ_meas f.1 f.2).aestronglyMeasurable
      (hJ_meas g.1 g.2).aestronglyMeasurable (hX 0).aemeasurable, hmap 0]
  have hclt :=
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      (P := μ) (P' := ProbabilityTheory.multivariateGaussian 0 (empiricalProcessCovMatrix P J))
      (Z := id) hY_indep hY_ident hY0_L2 (by rw [hcov_eq]; exact HasLaw.id)
  refine ⟨empiricalProcessCovMatrix_posSemidef P J hJ_L2, ?_⟩
  have hfun_eq : (fun (n : ℕ) (ω : Ω) ↦ (√(n : ℝ))⁻¹ •
      (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • ∫ ω', Y 0 ω' ∂μ)) =
      fun (n : ℕ) (ω : Ω) ↦ WithLp.toLp 2 (fun f : J ↦
        ProbabilityTheory.empiricalProcessOfFintype P (fun k : Fin n ↦ X k ω) f.1) := by
    ext n ω f
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_sum, Pi.smul_apply, Pi.sub_apply,
      Finset.sum_apply, smul_eq_mul, ProbabilityTheory.empiricalProcessOfFintype_def,
      ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
    have hmean_f : (∫ ω', Y 0 ω' ∂μ).ofLp f = ∫ a, f.1 a ∂P := by
      let πf : EuclideanSpace ℝ J →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) f
      change πf (∫ ω', Y 0 ω' ∂μ) = _
      rw [← πf.integral_comp_comm (hY0_L2.integrable one_le_two)]
      change ∫ ω', f.1 (X 0 ω') ∂μ = ∫ a, f.1 a ∂P
      rw [← integral_map (hX 0).aemeasurable (hJ_meas f.1 f.2).aestronglyMeasurable, hmap 0]
    have hsum_f : ∑ k ∈ Finset.range n, (Y k ω).ofLp f = ∑ k ∈ Finset.range n, f.1 (X k ω) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hmean_f, hsum_f, Fin.sum_univ_eq_sum_range (fun k ↦ f.1 (X k ω))]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hsq, hn_ne]
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  rwa [hfun_eq] at hclt

private lemma exists_pairwise_L2_separated_of_not_totallyBounded {α : Type*} [MeasurableSpace α]
    (P : Measure α) {ℱ : Set (α → ℝ)} {ε : ℝ}
    (hno : ∀ 𝒩 : Finset (α → ℝ), (𝒩 : Set (α → ℝ)) ⊆ ℱ →
      ∃ f ∈ ℱ, ∀ g ∈ 𝒩, ε < √(∫ a, (f a - g a) ^ 2 ∂P)) :
    ∀ m : ℕ, ∃ g : Fin m → α → ℝ,
      (∀ i, g i ∈ ℱ) ∧ Pairwise (fun i j ↦ ε < √(∫ a, (g i a - g j a) ^ 2 ∂P)) := by
  classical
  intro m
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨g, hg_mem, hg_pair⟩ := ih
    obtain ⟨f_new, hf_new, hfar⟩ := hno (Finset.univ.image g) (fun _ hf ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
      exact hg_mem i)
    refine ⟨Fin.snoc g f_new, fun i ↦ Fin.lastCases (by simpa using hf_new)
      (fun k ↦ by simpa using hg_mem k) i, fun i j hij ↦ ?_⟩
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact False.elim (hij rfl)
      | cast j' =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact hfar (g j') (Finset.mem_image_of_mem g (Finset.mem_univ j'))
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        have hcomm : ∫ a, (g i' a - f_new a) ^ 2 ∂P = ∫ a, (f_new a - g i' a) ^ 2 ∂P :=
          integral_congr_ae (ae_of_all _ fun a ↦ by ring)
        rw [hcomm]
        exact hfar (g i') (Finset.mem_image_of_mem g (Finset.mem_univ i'))
      | cast j' =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hg_pair fun h ↦ hij (congrArg Fin.castSucc h)

private lemma totallyBounded_L2_of_uniformEntropy {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    {F : α → ℝ} (hF_L2 : MemLp F 2 P) (hEnv : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ F a)
    (hUnif : ∀ ε ∈ Set.Ioc 0 1, uniformEntropyNumber ℱ F ε ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒩 : Finset (α → ℝ), (𝒩 : Set (α → ℝ)) ⊆ ℱ ∧
      ∀ f ∈ ℱ, ∃ g ∈ 𝒩, √(∫ a, (f a - g a) ^ 2 ∂P) ≤ ε := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact ⟨∅, by simp, fun _ h ↦ False.elim h⟩
  have hF2_int : Integrable (fun a ↦ F a ^ 2) P := hF_L2.integrable_sq
  have hF2_nn : 0 ≤ ∫ a, F a ^ 2 ∂P := integral_nonneg fun a ↦ sq_nonneg (F a)
  rcases eq_or_lt_of_le hF2_nn with hF0 | hF_pos
  · -- Step 1: When `‖F‖_{L^2(P)} = 0`, all functions in `ℱ` agree a.e. with `f₀`.
    refine ⟨{f₀}, Finset.coe_singleton f₀ ▸ Set.singleton_subset_iff.mpr hf₀,
        fun f hf ↦ ⟨f₀, Finset.mem_singleton_self _, ?_⟩⟩
    have hle : ∫ a, (f a - f₀ a) ^ 2 ∂P ≤ 4 * ∫ a, F a ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_mono ((memLp_of_abs_le_memLp (hℱ_meas f hf) hF_L2 (hEnv f hf)).sub
        (memLp_of_abs_le_memLp (hℱ_meas f₀ hf₀) hF_L2 (hEnv f₀ hf₀))).integrable_sq
        (hF2_int.const_mul 4) fun a ↦ ?_
      have habs : |f a - f₀ a| ≤ 2 * F a := by
        have htri := abs_sub_le (f a) 0 (f₀ a)
        simp only [sub_zero, zero_sub, abs_neg] at htri
        linarith [hEnv f hf a, hEnv f₀ hf₀ a]
      nlinarith [sq_abs (f a - f₀ a), abs_nonneg (f a - f₀ a)]
    have h0 : ∫ a, (f a - f₀ a) ^ 2 ∂P = 0 :=
      le_antisymm (hle.trans_eq (by rw [← hF0, mul_zero])) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [h0, Real.sqrt_zero]
    exact hε.le
  · -- Step 2: By contradiction, extract a `(K + 1)`-tuple separated by `ε` in `L^2(P)`.
    set σF : ℝ := √(∫ a, F a ^ 2 ∂P)
    have hσF_pos : 0 < σF := Real.sqrt_pos.mpr hF_pos
    set η : ℝ := min 1 (ε / (4 * σF))
    have hη_mem : η ∈ Set.Ioc 0 1 := ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩
    let K : ℕ := (uniformEntropyNumber ℱ F η).toNat
    by_contra! hno
    obtain ⟨g, hg_mem, hg_pair⟩ :=
      exists_pairwise_L2_separated_of_not_totallyBounded P hno (K + 1)
    -- Step 3: Apply the strong law on `infinitePi` to pass separation to an empirical sample.
    let μ_inf : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ P
    have hX_meas : ∀ k : ℕ, Measurable (fun ω : ℕ → α ↦ ω k) := fun k ↦ measurable_pi_apply k
    have hX_map : ∀ k : ℕ, μ_inf.map (fun ω : ℕ → α ↦ ω k) = P :=
      fun k ↦ Measure.infinitePi_map_eval _ k
    have hX_indep : Pairwise fun i j : ℕ ↦ (fun ω : ℕ → α ↦ ω i) ⟂ᵢ[μ_inf] (fun ω ↦ ω j) :=
      fun _ _ hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ a ↦ a)
        fun _ ↦ measurable_id).indepFun hij
    have hsl_F := ProbabilityTheory.ae_tendsto_empiricalExpectation_sub_integral_zero
      hX_meas hX_map hX_indep hF2_int
    have hsl_pair : ∀ p : Fin (K + 1) × Fin (K + 1),
        ∀ᵐ ω ∂μ_inf, Tendsto (fun n : ℕ ↦
          ProbabilityTheory.empiricalExpectation (fun k : Fin (n + 1) ↦ ω k)
            (fun a ↦ (g p.1 a - g p.2 a) ^ 2) - ∫ a, (g p.1 a - g p.2 a) ^ 2 ∂P)
          atTop (𝓝 0) := fun p ↦
      ProbabilityTheory.ae_tendsto_empiricalExpectation_sub_integral_zero hX_meas hX_map hX_indep
        ((memLp_of_abs_le_memLp (hℱ_meas _ (hg_mem p.1)) hF_L2 (hEnv _ (hg_mem p.1))).sub
          (memLp_of_abs_le_memLp (hℱ_meas _ (hg_mem p.2)) hF_L2
            (hEnv _ (hg_mem p.2)))).integrable_sq
    obtain ⟨ω, hω_F, hω_pair⟩ := (hsl_F.and (ae_all_iff.mpr hsl_pair)).exists
    have hev_F : ∀ᶠ n : ℕ in atTop,
        ProbabilityTheory.empiricalExpectation (fun k : Fin (n + 1) ↦ ω k) (fun a ↦ F a ^ 2) ≤
          2 * ∫ a, F a ^ 2 ∂P := by
      filter_upwards [hω_F (Metric.ball_mem_nhds 0 hF_pos)] with n hn
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hn
      linarith
    have hev_pair : ∀ᶠ n : ℕ in atTop, ∀ p : Fin (K + 1) × Fin (K + 1), p.1 ≠ p.2 →
        ((3 / 4 : ℝ) * ε) ^ 2 <
          ProbabilityTheory.empiricalExpectation (fun k : Fin (n + 1) ↦ ω k)
            (fun a ↦ (g p.1 a - g p.2 a) ^ 2) := by
      refine Filter.eventually_all.mpr fun p ↦ ?_
      by_cases hij : p.1 = p.2
      · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h hij)
      · have hsq_gt : ε ^ 2 < ∫ a, (g p.1 a - g p.2 a) ^ 2 ∂P := by
          nlinarith [hg_pair hij,
            Real.sq_sqrt (integral_nonneg (μ := P) fun a ↦ sq_nonneg (g p.1 a - g p.2 a))]
        have hgap : 0 < ∫ a, (g p.1 a - g p.2 a) ^ 2 ∂P - ((3 / 4 : ℝ) * ε) ^ 2 := by nlinarith
        filter_upwards [(hω_pair p) (Metric.ball_mem_nhds 0 hgap)] with n hn _
        rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hn
        linarith
    -- Step 4: Pigeonhole on a uniform `L^2(P_n)` net of size `≤ K` yields a contradiction.
    obtain ⟨n, hn_F, hn_pair⟩ := (hev_F.and hev_pair).exists
    let x : Fin (n + 1) → α := fun k ↦ ω k
    let s : Finset α := ProbabilityTheory.empiricalSupport x
    let w : α → ℝ≥0 := ProbabilityTheory.empiricalWeight x
    let δ : ℝ := η * ProbabilityTheory.discreteLqDist s w 2 F 0
    have hF_emp : ProbabilityTheory.discreteLqDist s w 2 F 0 ≤ √2 * σF := by
      rw [← ProbabilityTheory.empiricalL2Dist_eq_discreteLqDist_two,
        ProbabilityTheory.empiricalL2Dist_def]
      simpa [sub_zero, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt hn_F
    have hδ_le : δ ≤ (√2 / 4) * ε := calc
      δ ≤ (ε / (4 * σF)) * (√2 * σF) := mul_le_mul (min_le_right _ _) hF_emp
          (ProbabilityTheory.discreteLqDist_nonneg _ _ _ _ _) (by positivity)
      _ = (√2 / 4) * ε := by field_simp [hσF_pos.ne']
    have hcov_fin : ProbabilityTheory.discreteLqCoveringNumber s w 2 δ ℱ ≤ (K : ℕ∞) := by
      have hle_u := discreteLqCoveringNumber_le_uniformEntropyNumber s w
        (ProbabilityTheory.sum_empiricalWeight x) ℱ F η
      exact hle_u.trans (le_of_eq (ENat.natCast_toNat (hUnif η hη_mem)).symm)
    obtain ⟨𝒩, h𝒩_net, h𝒩_card⟩ : ∃ 𝒩 : Finset (α → ℝ),
        ProbabilityTheory.IsDiscreteLqNet s w 2 δ ℱ 𝒩 ∧ 𝒩.card ≤ K := by
      rw [ProbabilityTheory.discreteLqCoveringNumber_def] at hcov_fin
      by_contra! hno_net
      have hge := (le_iInf₂ fun 𝒩 h𝒩 ↦ Nat.cast_le.mpr (hno_net 𝒩 h𝒩)).trans hcov_fin
      norm_cast at hge
      omega
    choose φ hφ_mem hφ_dist using fun i : Fin (K + 1) ↦
      (ProbabilityTheory.isDiscreteLqNet_iff.mp h𝒩_net) (g i) (hg_mem i)
    obtain ⟨i, j, hij, heq_φ⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (K + 1) ↦ (⟨φ k, hφ_mem k⟩ : 𝒩))
      (by simpa using Nat.lt_succ_of_le h𝒩_card)
    have hφ_eq : φ i = φ j := Subtype.mk.inj heq_φ
    have htri : ProbabilityTheory.empiricalL2Dist x (g i) (g j) ≤ 2 * δ := by
      calc ProbabilityTheory.empiricalL2Dist x (g i) (g j)
          ≤ ProbabilityTheory.empiricalL2Dist x (g i) (φ i) +
              ProbabilityTheory.empiricalL2Dist x (φ i) (g j) :=
            ProbabilityTheory.empiricalL2Dist_triangle x _ _ _
        _ = ProbabilityTheory.discreteLqDist s w 2 (g i) (φ i) +
              ProbabilityTheory.discreteLqDist s w 2 (g j) (φ j) := by
            rw [ProbabilityTheory.empiricalL2Dist_comm x (φ i) (g j), hφ_eq,
              ProbabilityTheory.empiricalL2Dist_eq_discreteLqDist_two,
              ProbabilityTheory.empiricalL2Dist_eq_discreteLqDist_two]
        _ ≤ 2 * δ := by linarith [hφ_dist i, hφ_dist j]
    have hdist_gt : (3 / 4 : ℝ) * ε < ProbabilityTheory.empiricalL2Dist x (g i) (g j) := by
      rw [ProbabilityTheory.empiricalL2Dist_def, Real.lt_sqrt (by positivity)]
      exact hn_pair ⟨i, j⟩ hij
    have hsq2 : √2 < (3 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith

private lemma absEmpiricalRademacherComplexity_le_uniformEntropy {α : Type*} {ℱ : Set (α → ℝ)}
    {F : α → ℝ} (hEnv : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ F a) (hUnif : HasUniformEntropy ℱ F)
    {n : ℕ} (hn : 0 < n) (x : Fin n → α) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    (𝒢₀ : Finset (α → ℝ)) (h0 : 0 ∈ 𝒢₀) (h𝒢₀_sub : (𝒢₀ : Set (α → ℝ)) ⊆ ℱ)
    (hdiam : ∀ f ∈ 𝒢₀, ∀ g ∈ 𝒢₀,
      ProbabilityTheory.empiricalL2Dist x f g ≤ δ * ProbabilityTheory.empiricalL2Dist x F 0) :
    ProbabilityTheory.absEmpiricalRademacherComplexity (𝒢₀ : Set (α → ℝ)) x ≤
      (24 / √(n : ℝ)) *
        (δ * Real.sqrt (Real.log 2) +
          ∫ u in Set.Ioc 0 δ, Real.sqrt (Real.log ((uniformEntropyNumber ℱ F u).toNat : ℝ))) *
        ProbabilityTheory.empiricalL2Dist x F 0 := by
  have hfin_ne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  generalize hRF_def : ProbabilityTheory.empiricalL2Dist x F 0 = RF
  rw [hRF_def] at hdiam
  have hRF_nn : 0 ≤ RF := hRF_def ▸ ProbabilityTheory.empiricalL2Dist_nonneg x F 0
  rcases eq_or_lt_of_le hRF_nn with hRF0 | hRF_pos
  · -- Step 1: When `‖F‖_{L^2(P_n)} = 0`, every `f ∈ 𝒢₀` vanishes on the sample `x`.
    have hF_zero : ∀ i : Fin n, F (x i) = 0 := by
      have hsq : ProbabilityTheory.empiricalExpectation x (fun a ↦ F a ^ 2) = 0 := by
        have h1 := ProbabilityTheory.empiricalL2Dist_sq x F 0
        rw [hRF_def, ← hRF0] at h1
        simpa using h1.symm
      rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin] at hsq
      have hsum0 : ∑ i : Fin n, F (x i) ^ 2 = 0 :=
        (mul_eq_zero.mp hsq).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
      intro i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (F (x j))).mp
        hsum0 i (Finset.mem_univ i))
    have hrad0 : ProbabilityTheory.absEmpiricalRademacherComplexity (𝒢₀ : Set (α → ℝ)) x = 0 :=
      le_antisymm
        (ProbabilityTheory.absEmpiricalRademacherComplexity_le_of_bdd le_rfl fun f hf i ↦ by
          have hab := (hEnv f (h𝒢₀_sub hf) (x i)).trans_eq (hF_zero i)
          exact abs_nonpos_iff.mpr
            (le_antisymm (abs_le.mp hab).2 (by linarith [(abs_le.mp hab).1])))
        (ProbabilityTheory.absEmpiricalRademacherComplexity_nonneg _ _)
    rw [hrad0, ← hRF0, mul_zero]
  · -- Step 2: Chain on `EmpiricalL2 x` and rescale the Dudley entropy integral via `ε = 2 R_F u`.
    have hD_pos : 0 < δ * RF := mul_pos hδ.1 hRF_pos
    have h2RF_pos : 0 < 2 * RF := mul_pos two_pos hRF_pos
    have hchain :=
      ProbabilityTheory.absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral
        x h0 hD_pos.le hdiam
    rw [Fintype.card_fin] at hchain
    let S_img : Set (ProbabilityTheory.EmpiricalL2 x) :=
      ProbabilityTheory.toEmpiricalL2 x '' (𝒢₀ : Set (α → ℝ))
    let h : ℝ → ℝ := fun ε ↦ Real.sqrt (Real.log
      (2 * ((Metric.coveringNumber (Real.toNNReal ε) S_img).toNat : ℝ)))
    have hcov_fin : ∀ ε : ℝ, Metric.coveringNumber (Real.toNNReal ε) S_img ≠ ⊤ := fun ε ↦
      ((Metric.coveringNumber_le_encard_self _).trans_lt
        (Set.encard_lt_top_iff.mpr (𝒢₀.finite_toSet.image _))).ne
    have h_anti : Antitone h := fun ε₁ ε₂ hle ↦ by
      have hle_n : (Metric.coveringNumber (Real.toNNReal ε₂) S_img).toNat ≤
          (Metric.coveringNumber (Real.toNNReal ε₁) S_img).toNat :=
        ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono hle)) (hcov_fin ε₁)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        sqrt_log_natCast_mono (Nat.mul_le_mul_left 2 hle_n)
    have hch_var : ProbabilityTheory.absDudleyEntropyIntegral (δ * RF) S_img =
        (2 * RF) * ∫ u in Set.Ioc 0 (δ / 2), h ((2 * RF) * u) := by
      rw [ProbabilityTheory.absDudleyEntropyIntegral_def]
      change ∫ ε in Set.Ioc 0 (δ * RF), h ε = _
      rw [← intervalIntegral.integral_of_le hD_pos.le,
        ← intervalIntegral.integral_of_le (div_nonneg hδ.1.le zero_le_two)]
      have hcv := intervalIntegral.integral_comp_mul_left h h2RF_pos.ne' (a := 0) (b := δ / 2)
      rw [mul_zero, show (2 * RF) * (δ / 2) = δ * RF by ring, smul_eq_mul] at hcv
      rw [hcv, ← mul_assoc, mul_inv_cancel₀ h2RF_pos.ne', one_mul]
    -- Step 3: Dominate internal covering numbers by `uniformEntropyNumber` and integrate.
    let gU : ℝ → ℝ := fun u ↦ Real.sqrt (Real.log ((uniformEntropyNumber ℱ F u).toNat : ℝ))
    have hgU_int : IntegrableOn gU (Set.Ioc 0 1) := hUnif.integrableOn
    have hpt_u : ∀ u ∈ Set.Ioc 0 (δ / 2), h ((2 * RF) * u) ≤ Real.sqrt (Real.log 2) + gU u := by
      intro u hu
      have hu1 : u ∈ Set.Ioc 0 1 := ⟨hu.1, hu.2.trans (by linarith [hδ.2])⟩
      have hcov_le : Metric.coveringNumber (Real.toNNReal ((2 * RF) * u)) S_img ≤
          uniformEntropyNumber ℱ F u := by
        have hnn_eq : Real.toNNReal ((2 * RF) * u) = 2 * Real.toNNReal (u * RF) := by
          rw [show (2 * RF) * u = 2 * (u * RF) by ring, Real.toNNReal_mul zero_le_two]
          simp
        rw [hnn_eq]
        refine (Metric.coveringNumber_two_mul_le_externalCoveringNumber
          (Real.toNNReal (u * RF)) S_img).trans ?_
        refine (Metric.externalCoveringNumber_mono_set (Set.image_mono h𝒢₀_sub)).trans ?_
        refine (ProbabilityTheory.externalCoveringNumber_toEmpiricalL2_le_discreteLqCoveringNumber
          x (mul_nonneg hu.1.le hRF_pos.le) ℱ).trans ?_
        have hsup_le := discreteLqCoveringNumber_le_uniformEntropyNumber
          (ProbabilityTheory.empiricalSupport x) (ProbabilityTheory.empiricalWeight x)
          (ProbabilityTheory.sum_empiricalWeight x) ℱ F u
        rwa [← ProbabilityTheory.empiricalL2Dist_eq_discreteLqDist_two, hRF_def] at hsup_le
      set N_img : ℕ := (Metric.coveringNumber (Real.toNNReal ((2 * RF) * u)) S_img).toNat
      set M : ℕ := (uniformEntropyNumber ℱ F u).toNat
      have htoNat : N_img ≤ M := ENat.toNat_le_toNat hcov_le (hUnif.ne_top hu1)
      have hlog_le : Real.log (2 * (N_img : ℝ)) ≤ Real.log 2 + Real.log (M : ℝ) := by
        rcases Nat.eq_zero_or_pos N_img with h0' | hp'
        · rw [h0']
          simp only [Nat.cast_zero, mul_zero, Real.log_zero]
          rcases Nat.eq_zero_or_pos M with hM0 | hMp
          · rw [hM0]; simp [Real.log_nonneg]
          · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num),
              Real.log_nonneg (by exact_mod_cast hMp : (1 : ℝ) ≤ M)]
        · have hM_pos : (0 : ℝ) < M := by exact_mod_cast hp'.trans_le htoNat
          rw [← Real.log_mul two_ne_zero hM_pos.ne']
          exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 htoNat)
      refine (Real.sqrt_le_sqrt hlog_le).trans ?_
      rw [Real.sqrt_le_left (by positivity)]
      have h1 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have h2 : 0 ≤ Real.log (M : ℝ) := by
        rcases Nat.eq_zero_or_pos M with h0' | hp'
        · rw [h0']; simp
        · exact Real.log_nonneg (by exact_mod_cast hp')
      nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sqrt_nonneg (Real.log 2),
        Real.sqrt_nonneg (Real.log (M : ℝ))]
    have hsub_half : Set.Ioc 0 (δ / 2) ⊆ Set.Ioc 0 δ :=
      Set.Ioc_subset_Ioc_right (by linarith [hδ.1])
    have hsub_one : Set.Ioc 0 δ ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc_right hδ.2
    have hbound_int : IntegrableOn (fun u : ℝ ↦ Real.sqrt (Real.log 2) + gU u)
        (Set.Ioc 0 (δ / 2)) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
        (hgU_int.mono_set (hsub_half.trans hsub_one))
    have hh_int : IntegrableOn (fun u : ℝ ↦ h ((2 * RF) * u)) (Set.Ioc 0 (δ / 2)) :=
      hbound_int.mono' (h_anti.comp_monotone
        (monotone_id.const_mul h2RF_pos.le)).measurable.aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact hpt_u u hu)
    have hint_le : ∫ u in Set.Ioc 0 (δ / 2), h ((2 * RF) * u) ≤
        δ * Real.sqrt (Real.log 2) + ∫ u in Set.Ioc 0 δ, gU u := by
      calc ∫ u in Set.Ioc 0 (δ / 2), h ((2 * RF) * u)
          ≤ ∫ u in Set.Ioc 0 (δ / 2), (Real.sqrt (Real.log 2) + gU u) :=
            setIntegral_mono_on hh_int hbound_int measurableSet_Ioc hpt_u
        _ = (δ / 2) * Real.sqrt (Real.log 2) + ∫ u in Set.Ioc 0 (δ / 2), gU u := by
            rw [integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (hgU_int.mono_set (hsub_half.trans hsub_one)),
              setIntegral_const, Real.volume_real_Ioc_of_le (div_nonneg hδ.1.le zero_le_two),
              sub_zero, smul_eq_mul]
        _ ≤ δ * Real.sqrt (Real.log 2) + ∫ u in Set.Ioc 0 δ, gU u :=
            add_le_add (mul_le_mul_of_nonneg_right (by linarith [hδ.1]) (Real.sqrt_nonneg _))
              (setIntegral_mono_set (hgU_int.mono_set hsub_one)
                (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) hsub_half.eventuallySubset)
    calc ProbabilityTheory.absEmpiricalRademacherComplexity (𝒢₀ : Set (α → ℝ)) x
        ≤ 12 / √(n : ℝ) * ((2 * RF) * ∫ u in Set.Ioc 0 (δ / 2), h ((2 * RF) * u)) := by
          rwa [hch_var] at hchain
      _ ≤ 12 / √(n : ℝ) * ((2 * RF) * (δ * Real.sqrt (Real.log 2) + ∫ u in Set.Ioc 0 δ, gU u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le h2RF_pos.le) (by positivity)
      _ = (24 / √(n : ℝ)) * (δ * Real.sqrt (Real.log 2) + ∫ u in Set.Ioc 0 δ, gU u) * RF := by
          ring

/-- **Pollard–Donsker Uniform-Entropy Empirical Process Theorem**:
for any countable $P$-measurable class `ℱ` with $L^2(P)$-integrable envelope `F` satisfying
Pollard's uniform entropy condition `HasUniformEntropy ℱ F`:
1. every finite marginal `(G_n(f))_{f ∈ J}` converges in distribution to `N(0, Σ_J)` where
   `Σ_{f, g} = P(f g) - (P f)(P g)` is positive semidefinite;
2. `(ℱ, L^2(P))` is totally bounded;
3. for any uniformly bounded subclass `𝒢 ⊆ ℱ` (`|g| ≤ b`), expected uniform oscillation satisfies
   `E[sup_{g ∈ 𝒢} |G_n(g)|] ≤ 2 √n R_n(𝒢 ∪ -𝒢)`;
4. the uniform entropy integral vanishes as `δ ↓ 0` and controls the empirical Rademacher
   complexity of any finite `δ ‖F‖_{L^2(P_n)}`-ball in `ℱ`. -/
theorem donsker_of_uniform_entropy {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (P : Measure α) [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hX : ∀ k, Measurable (X k)) (hmap : ∀ k, μ.map (X k) = P)
    (hindep : iIndepFun X μ)
    {ℱ : Set (α → ℝ)} (hℱ_cnt : ℱ.Countable) (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    {F : α → ℝ} (hF_L2 : MemLp F 2 P) (hEnv : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ F a)
    (hUnif : HasUniformEntropy ℱ F) :
    (∀ J : Finset (α → ℝ), (J : Set (α → ℝ)) ⊆ ℱ →
      let _ := Classical.decEq (α → ℝ)
      (empiricalProcessCovMatrix P J).PosSemidef ∧
        TendstoInDistribution
          (fun (n : ℕ) (ω : Ω) ↦ WithLp.toLp 2 (fun f : J ↦
            ProbabilityTheory.empiricalProcessOfFintype P (fun k : Fin n ↦ X k ω) f.1))
          atTop (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J)
          (fun _ ↦ μ)
          (ProbabilityTheory.multivariateGaussian 0 (empiricalProcessCovMatrix P J))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ 𝒩 : Finset (α → ℝ), (𝒩 : Set (α → ℝ)) ⊆ ℱ ∧
      ∀ f ∈ ℱ, ∃ g ∈ 𝒩, √(∫ a, (f a - g a) ^ 2 ∂P) ≤ ε) ∧
    (∀ {𝒢 : Set (α → ℝ)}, 𝒢 ⊆ ℱ → 𝒢.Nonempty → ∀ {b : ℝ}, 0 ≤ b →
      (∀ g ∈ 𝒢, ∀ a : α, |g a| ≤ b) → ∀ {n : ℕ}, 0 < n →
        ∫ ω, sSup ((fun g ↦
            |ProbabilityTheory.empiricalProcessOfFintype P (fun k : Fin n ↦ X k ω) g|) '' 𝒢) ∂μ ≤
          2 * √(n : ℝ) *
            ProbabilityTheory.populationRademacherComplexity (Fin n) P (𝒢 ∪ (-·) '' 𝒢)) ∧
    (Tendsto (fun δ : ℝ ↦ ∫ ε in Set.Ioc 0 δ,
        Real.sqrt (Real.log ((uniformEntropyNumber ℱ F ε).toNat : ℝ))) (𝓝[>] 0) (𝓝 0) ∧
      ∀ {n : ℕ}, 0 < n → ∀ (x : Fin n → α) {δ : ℝ}, δ ∈ Set.Ioc 0 1 →
        ∀ (𝒢₀ : Finset (α → ℝ)), 0 ∈ 𝒢₀ → (𝒢₀ : Set (α → ℝ)) ⊆ ℱ →
        (∀ f ∈ 𝒢₀, ∀ g ∈ 𝒢₀,
          ProbabilityTheory.empiricalL2Dist x f g ≤ δ * ProbabilityTheory.empiricalL2Dist x F 0) →
        ProbabilityTheory.absEmpiricalRademacherComplexity (𝒢₀ : Set (α → ℝ)) x ≤
          (24 / √(n : ℝ)) *
            (δ * Real.sqrt (Real.log 2) +
              ∫ u in Set.Ioc 0 δ,
                Real.sqrt (Real.log ((uniformEntropyNumber ℱ F u).toNat : ℝ))) *
            ProbabilityTheory.empiricalL2Dist x F 0) := by
  refine ⟨fun J hJ ↦ empiricalProcess_fdd_clt P hX hmap hindep J
      (fun f hf ↦ hℱ_meas f (hJ hf))
      (fun f hf ↦ memLp_of_abs_le_memLp (hℱ_meas f (hJ hf)) hF_L2 (hEnv f (hJ hf))),
    fun ε hε ↦ totallyBounded_L2_of_uniformEntropy P hℱ_meas hF_L2 hEnv
      (fun _ hδ ↦ hUnif.ne_top hδ) hε,
    fun {𝒢} h𝒢_sub h𝒢_ne {b} hb hbdd {n} hn ↦ ?_,
    hUnif.tendsto_integral_zero,
    fun {n} hn x {δ} hδ 𝒢₀ h0 h𝒢₀_sub hdiam ↦
      absEmpiricalRademacherComplexity_le_uniformEntropy hEnv hUnif hn x hδ 𝒢₀ h0 h𝒢₀_sub hdiam⟩
  have hfin_ne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h𝒢_cnt : 𝒢.Countable := hℱ_cnt.mono h𝒢_sub
  have h𝒢_meas : ∀ g ∈ 𝒢, Measurable g := fun g hg ↦ hℱ_meas g (h𝒢_sub hg)
  let proj : Ω → Fin n → α := fun ω k ↦ X k ω
  have hproj_meas : Measurable proj := Measurable.of_eval fun k ↦ hX k
  have hindep_fin : iIndepFun (fun k : Fin n ↦ X k) μ := hindep.precomp Fin.val_injective
  have hmap_proj : μ.map proj = Measure.pi (fun _ : Fin n ↦ P) := by
    change μ.map (fun ω (k : Fin n) ↦ X k ω) = _
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun k : Fin n ↦ (hX k).aemeasurable).mp hindep_fin]
    congr 1
    funext k
    exact hmap k
  have hsym : (∫ x : Fin n → α, ProbabilityTheory.empiricalSupDiscrepancy P 𝒢 x
      ∂Measure.pi fun _ : Fin n ↦ P) ≤
      2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P (𝒢 ∪ (fun g ↦ -g) '' 𝒢) := by
    refine (ProbabilityTheory.integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n)
      P h𝒢_cnt h𝒢_meas hb hbdd).trans_eq ?_
    rw [ProbabilityTheory.absPopulationRademacherComplexity_def,
      ProbabilityTheory.populationRademacherComplexity_def]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦
      ProbabilityTheory.absEmpiricalRademacherComplexity_eq_union_neg 𝒢 x)
  have hdisc_meas : Measurable (ProbabilityTheory.empiricalSupDiscrepancy P 𝒢 : (Fin n → α) → ℝ) :=
    ProbabilityTheory.measurable_empiricalSupDiscrepancy P h𝒢_cnt h𝒢_meas
  have hmap_int : ∫ ω, ProbabilityTheory.empiricalSupDiscrepancy P 𝒢 (proj ω) ∂μ =
      ∫ x : Fin n → α, ProbabilityTheory.empiricalSupDiscrepancy P 𝒢 x
        ∂Measure.pi (fun _ : Fin n ↦ P) := by
    rw [← hmap_proj, integral_map hproj_meas.aemeasurable hdisc_meas.aestronglyMeasurable]
  have hpt_eq : ∀ ω, sSup ((fun g ↦
        |ProbabilityTheory.empiricalProcessOfFintype P (fun k : Fin n ↦ X k ω) g|) '' 𝒢) =
      √(n : ℝ) * ProbabilityTheory.empiricalSupDiscrepancy P 𝒢 (proj ω) := fun ω ↦ by
    have hbdd_img : BddAbove ((fun g ↦
        |ProbabilityTheory.empiricalExpectation (proj ω) g - ∫ a, g a ∂P|) '' 𝒢) := by
      refine ⟨2 * b, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      have h1 : |ProbabilityTheory.empiricalExpectation (proj ω) g| ≤ b := by
        rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        calc (n : ℝ)⁻¹ * |∑ k : Fin n, g (proj ω k)|
            ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, |g (proj ω k)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, b :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hbdd g hg _) (by positivity)
          _ = b := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
      have h2 : |∫ a, g a ∂P| ≤ b := by
        calc |∫ a, g a ∂P| ≤ ∫ a, |g a| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _a, b ∂P :=
              integral_mono (Integrable.of_bound (h𝒢_meas g hg).aestronglyMeasurable b
                (ae_of_all _ fun a ↦ by simpa [Real.norm_eq_abs] using hbdd g hg a)).abs
                (integrable_const b) (fun a ↦ hbdd g hg a)
          _ = b := by simp
      linarith [abs_sub (ProbabilityTheory.empiricalExpectation (proj ω) g) (∫ a, g a ∂P)]
    rw [ProbabilityTheory.empiricalSupDiscrepancy_def,
      ← sSup_const_mul_image h𝒢_ne (Real.sqrt_nonneg _)
        (fun g ↦ |ProbabilityTheory.empiricalExpectation (proj ω) g - ∫ a, g a ∂P|)
        hbdd_img]
    congr 1
    ext r
    simp only [mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, by
        rw [ProbabilityTheory.empiricalProcessOfFintype_def, Fintype.card_fin, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, by
        rw [ProbabilityTheory.empiricalProcessOfFintype_def, Fintype.card_fin, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]⟩
  simp_rw [hpt_eq, integral_const_mul]
  rw [hmap_int]
  exact (mul_le_mul_of_nonneg_left hsym (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- **Functional Donsker Wiener-measure bridge**: for i.i.d. centered `L^2` variables `X` with
variance `v`, the polygonal Donsker walk converges weakly in `C([0, 1], ℝ)` to `wienerMeasure v`. -/
theorem donsker_wienerMeasure_bridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) {v : ℝ≥0} (hv : Var[X 0; P] = v) :
    Tendsto (β := ProbabilityMeasure C(unitInterval, ℝ))
      (fun n ↦ ⟨P.map (ProbabilityTheory.donskerWalk n X), inferInstance⟩)
      atTop (𝓝 (ProbabilityTheory.wienerMeasure v)) :=
  ProbabilityTheory.tendsto_donskerWalk_wienerMeasure hindep hident hL2 hmean hv

end PollardDonsker

/-! ### 3. Non-Degenerate Example and Sharpness Separations -/

section Sharpness

-- Non-degenerate Bernoulli example jointly instantiating all hypotheses of
-- `donsker_of_uniform_entropy` with strictly positive empirical covariance on `Bool`.
example :
    Nontrivial (Bool → ℝ) ∧
    (let P : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
     let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ P
     let X : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
     let f : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else -1
     let ℱ : Set (Bool → ℝ) := {f, (0 : Bool → ℝ)}
     let F : Bool → ℝ := fun _ ↦ 1
     IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧
       (∀ k, Measurable (X k)) ∧ (∀ k, μ.map (X k) = P) ∧ iIndepFun X μ ∧
       ℱ.Countable ∧ (∀ g ∈ ℱ, Measurable g) ∧ MemLp F 2 P ∧
       (∀ g ∈ ℱ, ∀ a : Bool, |g a| ≤ F a) ∧ HasUniformEntropy ℱ F ∧
       empiricalProcessCovMatrix P {f} ⟨f, Finset.mem_singleton_self f⟩
         ⟨f, Finset.mem_singleton_self f⟩ = 1) := by
  classical
  refine ⟨inferInstance, ?_⟩
  let P : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ P
  let X : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
  let f : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else -1
  let ℱ : Set (Bool → ℝ) := {f, (0 : Bool → ℝ)}
  let F : Bool → ℝ := fun _ ↦ 1
  have hX_indep : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ a ↦ a) fun _ ↦ measurable_id
  have hEnv : ∀ g ∈ ℱ, ∀ a : Bool, |g a| ≤ F a := by
    rintro g (rfl | rfl) a
    · cases a <;> norm_num [f, F]
    · norm_num [F]
  refine ⟨inferInstance, inferInstance, fun k ↦ measurable_pi_apply k,
    fun k ↦ Measure.infinitePi_map_eval _ k, hX_indep, (Set.toFinite ℱ).countable,
    fun _ _ ↦ measurable_of_finite _, memLp_const (1 : ℝ), hEnv, ?_, ?_⟩
  · have hunif_le : ∀ ε : ℝ, 0 ≤ ε → uniformEntropyNumber ℱ F ε ≤ 2 := fun ε hε ↦ by
      refine uniformEntropyNumber_le fun s w _ ↦ ?_
      have hnet : ProbabilityTheory.IsDiscreteLqNet s w 2
          (ε * ProbabilityTheory.discreteLqDist s w 2 F 0) ℱ {f, 0} := by
        rw [ProbabilityTheory.isDiscreteLqNet_iff]
        rintro g (rfl | rfl)
        · exact ⟨f, by simp, by
            rw [ProbabilityTheory.discreteLqDist_self _ _ zero_lt_two]
            exact mul_nonneg hε (ProbabilityTheory.discreteLqDist_nonneg _ _ _ _ _)⟩
        · exact ⟨0, by simp, by
            rw [ProbabilityTheory.discreteLqDist_self _ _ zero_lt_two]
            exact mul_nonneg hε (ProbabilityTheory.discreteLqDist_nonneg _ _ _ _ _)⟩
      exact hnet.discreteLqCoveringNumber_le_card.trans (by exact_mod_cast Finset.card_le_two)
    have hfin : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, uniformEntropyNumber ℱ F ε ≠ ⊤ := fun ε hε ↦
      ne_top_of_le_ne_top (by decide : (2 : ℕ∞) ≠ ⊤) (hunif_le ε hε.1.le)
    refine ⟨hfin, ?_⟩
    let h_cap : ℝ → ℝ := fun ε ↦
      Real.sqrt (Real.log ((min (uniformEntropyNumber ℱ F ε) 2).toNat : ℝ))
    have hanti_cap : Antitone h_cap := fun ε₁ ε₂ hle ↦ by
      have hle_n : (min (uniformEntropyNumber ℱ F ε₂) 2).toNat ≤
          (min (uniformEntropyNumber ℱ F ε₁) 2).toNat :=
        ENat.toNat_le_toNat (min_le_min_right 2 (uniformEntropyNumber_anti ℱ F hle))
          (ne_top_of_le_ne_top (by decide : (2 : ℕ∞) ≠ ⊤) (min_le_right _ _))
      exact sqrt_log_natCast_mono hle_n
    have hcongr : (fun ε : ℝ ↦
        Real.sqrt (Real.log ((uniformEntropyNumber ℱ F ε).toNat : ℝ))) =ᵐ[
          volume.restrict (Set.Ioc 0 1)] h_cap := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
      dsimp only [h_cap]
      rw [min_eq_left (hunif_le ε hε.1.le)]
    refine ((integrableOn_const (C := √(Real.log 2)) (hs := measure_Ioc_lt_top.ne)).mono'
      hanti_cap.measurable.aestronglyMeasurable ?_).congr hcongr.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε _
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_log_natCast_mono (ENat.toNat_le_of_le_natCast (min_le_right _ _))
  · rw [empiricalProcessCovMatrix_apply]
    simp only [ProbabilityTheory.integral_bernoulliMeasure]
    norm_num

/-- **Sharpness separation**: a non-sub-Gaussian Laplace variable and a non-Donsker countable
indicator class failing uniform Glivenko–Cantelli convergence. -/
theorem exists_non_donsker_rademacher_sharpness :
    (∀ c : ℝ≥0, ¬ ProbabilityTheory.HasSubgaussianMGF (fun x : ℝ ↦ x) c
        (TauCeti.Probability.laplaceMeasure 0 1)) ∧
    ¬ ProbabilityTheory.IsGlivenkoCantelli
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (ProbabilityTheory.finiteIndicatorClass ℝ) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  exact ⟨fun c hc ↦ ProbabilityTheory.not_hasSubgaussianMGF_sub_laplaceMeasure 0 one_pos
      c (by simpa [sub_zero] using hc),
    ProbabilityTheory.not_isGlivenkoCantelli_finiteIndicatorClass
      (volume.restrict (Set.Icc (0 : ℝ) 1))⟩

end Sharpness

end PaperLib.Statistics.HighDimensional
