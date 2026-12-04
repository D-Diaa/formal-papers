/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.Periodic.Duality
public import PaperLib.Probability.SingularSPDE.TorusBesov
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Periodic Nonhomogeneous Besov Spaces on the Torus

This module develops dyadic Littlewood–Paley projection blocks and nonhomogeneous Besov spaces
$B^s_{p,r}((\mathbb{R}/T\mathbb{Z})^d)$ for periodic distributions `TorusDistribution (Fin d) T` on
the $d$-dimensional torus of period $T > 0$ equipped with a Borel measure $\mu$.

## Main declarations

* `TorusDistribution.periodicLPBlock`: the dyadic Littlewood–Paley block $\Delta_j u \in
  C^\infty((\mathbb{R}/T\mathbb{Z})^d, \mathbb{C})$ built from a smooth dyadic partition
  $(\chi, \varrho)$.
* `TorusDistribution.periodicLPBlock_apply`, `TorusDistribution.periodicLPBlock_zero`,
  `TorusDistribution.periodicLPBlock_add`, `TorusDistribution.periodicLPBlock_neg`,
  `TorusDistribution.periodicLPBlock_sub`, `TorusDistribution.periodicLPBlock_smul`,
  `TorusDistribution.fourierCoeff_periodicLPBlock`,
  `TorusDistribution.periodicLPBlock_ofSmooth_fourierMode`: linearity, Fourier coefficient identity,
  and exact mode projection of dyadic blocks.
* `TorusDistribution.periodicBesovBlockTerm`, `TorusDistribution.periodicBesovENorm`,
  `TorusDistribution.periodicBesovNorm`, `TorusDistribution.MemPeriodicBesov`: weighted dyadic
  $L^p$ block norms, extended-valued and real-valued nonhomogeneous Besov norms
  $\|u\|_{B^s_{p,r}}$, and membership predicate $u \in B^s_{p,r}((\mathbb{R}/T\mathbb{Z})^d)$.
* `TorusDistribution.periodicBesovBlockTerm_le_periodicBesovENorm`,
  `TorusDistribution.periodicBesovENorm_zero`, `TorusDistribution.periodicBesovENorm_smul`,
  `TorusDistribution.periodicBesovENorm_add_le`, `TorusDistribution.periodicBesovENorm_mono_smooth`,
  `TorusDistribution.memPeriodicBesov_ofSmooth_fourierMode`,
  `TorusDistribution.not_memPeriodicBesov_dirac_zero`: single-block lower bound, quasi-norm
  properties, smoothness monotonicity, trigonometric-mode membership, and singular Dirac witness.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open PaperLib
open scoped ENNReal NNReal

noncomputable section

namespace TorusDistribution

open PaperLib.TorusDistribution

/-! ### 1. Dyadic Littlewood–Paley blocks on `TorusDistribution (Fin d) T` -/

section LittlewoodPaleyBlock

variable {d : ℕ} (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
variable {T : ℝ} [Fact (0 < T)]

/-- The `j`-th dyadic Littlewood–Paley projection block $\Delta_j u \in
C^\infty((\mathbb{R}/T\mathbb{Z})^d, \mathbb{C})$ of a periodic distribution
`u : TorusDistribution (Fin d) T`. -/
@[expose] def periodicLPBlock (j : ℤ) (u : TorusDistribution (Fin d) T) :
    SmoothTorusFun (Fin d) T :=
  ∑ k ∈ torusFreqCube d j,
    ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.fourierCoeff k) • SmoothTorusFun.fourierMode k

/-- Definitional unfolding of `TorusDistribution.periodicLPBlock`. -/
theorem periodicLPBlock_def (j : ℤ) (u : TorusDistribution (Fin d) T) :
    periodicLPBlock χ ϱ j u =
      ∑ k ∈ torusFreqCube d j,
        ((lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.fourierCoeff k) • SmoothTorusFun.fourierMode k :=
  rfl

/-- Pointwise evaluation of `TorusDistribution.periodicLPBlock`. -/
@[simp, grind =]
theorem periodicLPBlock_apply (j : ℤ) (u : TorusDistribution (Fin d) T)
    (z : Fin d → AddCircle T) :
    periodicLPBlock χ ϱ j u z =
      ∑ k ∈ torusFreqCube d j,
        (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.fourierCoeff k *
          SmoothTorusFun.fourierMode k z := by
  simp [periodicLPBlock_def]

/-- Every dyadic block vanishes identically for $j < -1$. -/
theorem periodicLPBlock_of_lt_neg_one {j : ℤ} (hj : j < -1) (u : TorusDistribution (Fin d) T) :
    periodicLPBlock χ ϱ j u = 0 := by
  ext z
  simp [periodicLPBlock_apply, lpSymbol_of_lt_neg_one χ ϱ hj]

/-- The dyadic block of the zero distribution vanishes. -/
@[simp, grind =]
theorem periodicLPBlock_zero (j : ℤ) :
    periodicLPBlock χ ϱ j (0 : TorusDistribution (Fin d) T) = 0 := by
  ext z
  simp [periodicLPBlock_apply]

/-- Additivity of the dyadic block $\Delta_j(u + v) = \Delta_j u + \Delta_j v$. -/
theorem periodicLPBlock_add (j : ℤ) (u v : TorusDistribution (Fin d) T) :
    periodicLPBlock χ ϱ j (u + v) = periodicLPBlock χ ϱ j u + periodicLPBlock χ ϱ j v := by
  ext z
  simp only [periodicLPBlock_apply, fourierCoeff_add, IsAddApply.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Negation equivariance of the dyadic block $\Delta_j(-u) = -\Delta_j u$. -/
theorem periodicLPBlock_neg (j : ℤ) (u : TorusDistribution (Fin d) T) :
    periodicLPBlock χ ϱ j (-u) = -periodicLPBlock χ ϱ j u := by
  ext z
  simp only [periodicLPBlock_apply, fourierCoeff_neg, IsNegApply.neg_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Subtraction equivariance of the dyadic block $\Delta_j(u - v) = \Delta_j u - \Delta_j v$. -/
theorem periodicLPBlock_sub (j : ℤ) (u v : TorusDistribution (Fin d) T) :
    periodicLPBlock χ ϱ j (u - v) = periodicLPBlock χ ϱ j u - periodicLPBlock χ ϱ j v := by
  rw [sub_eq_add_neg, periodicLPBlock_add, periodicLPBlock_neg, sub_eq_add_neg]

/-- Complex scalar homogeneity of the dyadic block $\Delta_j(c u) = c \Delta_j u$. -/
theorem periodicLPBlock_smul (j : ℤ) (c : ℂ) (u : TorusDistribution (Fin d) T) :
    periodicLPBlock χ ϱ j (c • u) = c • periodicLPBlock χ ϱ j u := by
  ext z
  simp only [periodicLPBlock_apply, fourierCoeff_smul, IsSMulApply.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma fourierCoeff_finsetSum {ι : Type*} (s : Finset ι)
    (g : ι → SmoothTorusFun (Fin d) T) (k : Fin d → ℤ) :
    (∑ i ∈ s, g i).fourierCoeff k = ∑ i ∈ s, (g i).fourierCoeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, SmoothTorusFun.fourierCoeff_add, ih, Finset.sum_insert ha]

/-- Fourier coefficient identity $\widehat{\Delta_j u}(k) = \phi_j(k) \widehat{u}(k)$. -/
theorem fourierCoeff_periodicLPBlock {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℤ) (u : TorusDistribution (Fin d) T) (k : Fin d → ℤ) :
    (periodicLPBlock χ ϱ j u).fourierCoeff k =
      (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.fourierCoeff k := by
  classical
  rw [periodicLPBlock_def, fourierCoeff_finsetSum]
  simp_rw [SmoothTorusFun.fourierCoeff_smul, SmoothTorusFun.fourierCoeff_fourierMode]
  by_cases hk : k ∈ torusFreqCube d j
  · rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd hk h)]
    simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      have hmk : m ≠ k := fun h ↦ hk (h ▸ hm)
      simp [hmk]]
    simp [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hk]

/-- Exact action of $\Delta_j$ on a single exponential Fourier mode $e^{i k_0 \cdot x}$. -/
theorem periodicLPBlock_ofSmooth_fourierMode {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℤ) (k₀ : Fin d → ℤ) :
    periodicLPBlock χ ϱ j (ofSmooth (SmoothTorusFun.fourierMode k₀ : SmoothTorusFun (Fin d) T)) =
      (lpSymbol χ ϱ j (torusFreqVec k₀) : ℂ) •
        (SmoothTorusFun.fourierMode k₀ : SmoothTorusFun (Fin d) T) := by
  refine SmoothTorusFun.eq_of_fourierCoeff_eq fun k ↦ ?_
  classical
  rw [fourierCoeff_periodicLPBlock hLP, fourierCoeff_ofSmooth, SmoothTorusFun.fourierCoeff_smul,
    SmoothTorusFun.fourierCoeff_fourierMode]
  by_cases hk : k₀ = k
  · subst hk; simp
  · simp [hk]

end LittlewoodPaleyBlock

/-! ### 2. Nonhomogeneous periodic Besov spaces $B^s_{p,r}((\mathbb{R}/T\mathbb{Z})^d)$ -/

section PeriodicBesovSpace

variable {d : ℕ} (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
variable {T : ℝ} [Fact (0 < T)]

/-- The `n`-th dyadic weighted $L^p$ block term $2^{s(n-1)} \|\Delta_{n-1} u\|_{L^p(\mu)}$ for
`n : ℕ` (corresponding to Littlewood–Paley level $j = n - 1 \ge -1$). -/
@[expose] def periodicBesovBlockTerm (s : ℝ) (p : ℝ≥0∞) (μ : Measure (Fin d → AddCircle T))
    (u : TorusDistribution (Fin d) T) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (s * ((n : ℤ) - 1))) *
    eLpNorm (fun z ↦ periodicLPBlock χ ϱ ((n : ℤ) - 1) u z) p μ

/-- Definitional unfolding of `TorusDistribution.periodicBesovBlockTerm`. -/
theorem periodicBesovBlockTerm_def (s : ℝ) (p : ℝ≥0∞) (μ : Measure (Fin d → AddCircle T))
    (u : TorusDistribution (Fin d) T) (n : ℕ) :
    periodicBesovBlockTerm χ ϱ s p μ u n =
      ENNReal.ofReal ((2 : ℝ) ^ (s * ((n : ℤ) - 1))) *
        eLpNorm (fun z ↦ periodicLPBlock χ ϱ ((n : ℤ) - 1) u z) p μ :=
  rfl

/-- Each weighted dyadic block term of the zero distribution vanishes. -/
@[simp]
theorem periodicBesovBlockTerm_zero (s : ℝ) (p : ℝ≥0∞) (μ : Measure (Fin d → AddCircle T))
    (n : ℕ) :
    periodicBesovBlockTerm χ ϱ s p μ (0 : TorusDistribution (Fin d) T) n = 0 := by
  have h0 : (fun z : Fin d → AddCircle T ↦
      periodicLPBlock χ ϱ ((n : ℤ) - 1) (0 : TorusDistribution (Fin d) T) z) = 0 := by
    ext z; simp
  rw [periodicBesovBlockTerm_def, h0, eLpNorm_zero, mul_zero]

/-- Complex scalar homogeneity of `periodicBesovBlockTerm`. -/
theorem periodicBesovBlockTerm_smul (s : ℝ) (p : ℝ≥0∞) (μ : Measure (Fin d → AddCircle T))
    (c : ℂ) (u : TorusDistribution (Fin d) T) (n : ℕ) :
    periodicBesovBlockTerm χ ϱ s p μ (c • u) n =
      ENNReal.ofReal ‖c‖ * periodicBesovBlockTerm χ ϱ s p μ u n := by
  have hsmul : (fun z : Fin d → AddCircle T ↦ periodicLPBlock χ ϱ ((n : ℤ) - 1) (c • u) z) =
      c • fun z ↦ periodicLPBlock χ ϱ ((n : ℤ) - 1) u z := by
    ext z; simp [periodicLPBlock_smul]
  rw [periodicBesovBlockTerm_def, periodicBesovBlockTerm_def, hsmul, eLpNorm_const_smul,
    ← ofReal_norm, mul_left_comm]

/-- Subadditivity of `periodicBesovBlockTerm` for `1 ≤ p`. -/
theorem periodicBesovBlockTerm_add_le (s : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ : Measure (Fin d → AddCircle T)) (u v : TorusDistribution (Fin d) T) (n : ℕ) :
    periodicBesovBlockTerm χ ϱ s p μ (u + v) n ≤
      periodicBesovBlockTerm χ ϱ s p μ u n + periodicBesovBlockTerm χ ϱ s p μ v n := by
  have hadd : (fun z : Fin d → AddCircle T ↦ periodicLPBlock χ ϱ ((n : ℤ) - 1) (u + v) z) =
      (fun z ↦ periodicLPBlock χ ϱ ((n : ℤ) - 1) u z) +
        fun z ↦ periodicLPBlock χ ϱ ((n : ℤ) - 1) v z := by
    ext z; simp [periodicLPBlock_add]
  rw [periodicBesovBlockTerm_def, periodicBesovBlockTerm_def, periodicBesovBlockTerm_def,
    hadd, ← mul_add]
  exact mul_le_mul_right (eLpNorm_add_le hp) _

/-- Extended-valued nonhomogeneous periodic Besov quasi-norm $\|u\|_{B^s_{p,r}} \in [0, \infty]$. -/
@[expose] def periodicBesovENorm (s : ℝ) (p r : ℝ≥0∞) (μ : Measure (Fin d → AddCircle T))
    (u : TorusDistribution (Fin d) T) : ℝ≥0∞ :=
  if r = ⊤ then ⨆ n : ℕ, periodicBesovBlockTerm χ ϱ s p μ u n
  else (∑' n : ℕ, (periodicBesovBlockTerm χ ϱ s p μ u n) ^ r.toReal) ^ (1 / r.toReal)

/-- Definitional unfolding of `TorusDistribution.periodicBesovENorm`. -/
theorem periodicBesovENorm_def (s : ℝ) (p r : ℝ≥0∞) (μ : Measure (Fin d → AddCircle T))
    (u : TorusDistribution (Fin d) T) :
    periodicBesovENorm χ ϱ s p r μ u =
      if r = ⊤ then ⨆ n : ℕ, periodicBesovBlockTerm χ ϱ s p μ u n
      else (∑' n : ℕ, (periodicBesovBlockTerm χ ϱ s p μ u n) ^ r.toReal) ^ (1 / r.toReal) :=
  rfl

/-- Evaluation of `periodicBesovENorm` at $r = \infty$. -/
theorem periodicBesovENorm_top (s : ℝ) (p : ℝ≥0∞) (μ : Measure (Fin d → AddCircle T))
    (u : TorusDistribution (Fin d) T) :
    periodicBesovENorm χ ϱ s p ⊤ μ u = ⨆ n : ℕ, periodicBesovBlockTerm χ ϱ s p μ u n := by
  simp [periodicBesovENorm_def]

/-- Evaluation of `periodicBesovENorm` for $r \neq \infty$. -/
theorem periodicBesovENorm_of_ne_top (s : ℝ) (p : ℝ≥0∞) {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (μ : Measure (Fin d → AddCircle T)) (u : TorusDistribution (Fin d) T) :
    periodicBesovENorm χ ϱ s p r μ u =
      (∑' n : ℕ, (periodicBesovBlockTerm χ ϱ s p μ u n) ^ r.toReal) ^ (1 / r.toReal) := by
  simp [periodicBesovENorm_def, hr]

/-- Real-valued nonhomogeneous periodic Besov norm $\|u\|_{B^s_{p,r}} \in \mathbb{R}$. -/
@[expose] def periodicBesovNorm (s : ℝ) (p r : ℝ≥0∞) (μ : Measure (Fin d → AddCircle T))
    (u : TorusDistribution (Fin d) T) : ℝ :=
  (periodicBesovENorm χ ϱ s p r μ u).toReal

/-- Definitional unfolding of `TorusDistribution.periodicBesovNorm`. -/
theorem periodicBesovNorm_def (s : ℝ) (p r : ℝ≥0∞) (μ : Measure (Fin d → AddCircle T))
    (u : TorusDistribution (Fin d) T) :
    periodicBesovNorm χ ϱ s p r μ u = (periodicBesovENorm χ ϱ s p r μ u).toReal :=
  rfl

/-- Membership predicate $u \in B^s_{p,r}((\mathbb{R}/T\mathbb{Z})^d)$ for a periodic
distribution $u$. -/
@[expose] def MemPeriodicBesov (s : ℝ) (p r : ℝ≥0∞) (μ : Measure (Fin d → AddCircle T))
    (u : TorusDistribution (Fin d) T) : Prop :=
  periodicBesovENorm χ ϱ s p r μ u < ⊤

/-- Characterization of `TorusDistribution.MemPeriodicBesov`. -/
@[simp, grind =]
theorem memPeriodicBesov_iff (s : ℝ) (p r : ℝ≥0∞) (μ : Measure (Fin d → AddCircle T))
    (u : TorusDistribution (Fin d) T) :
    MemPeriodicBesov χ ϱ s p r μ u ↔ periodicBesovENorm χ ϱ s p r μ u < ⊤ :=
  Iff.rfl

/-- Single-block lower bound $2^{s(n-1)} \|\Delta_{n-1} u\|_{L^p} \le \|u\|_{B^s_{p,r}}$ for
`0 < r`. -/
theorem periodicBesovBlockTerm_le_periodicBesovENorm (s : ℝ) (p : ℝ≥0∞) {r : ℝ≥0∞} (hr : 0 < r)
    (μ : Measure (Fin d → AddCircle T)) (u : TorusDistribution (Fin d) T) (n : ℕ) :
    periodicBesovBlockTerm χ ϱ s p μ u n ≤ periodicBesovENorm χ ϱ s p r μ u := by
  by_cases hrt : r = ⊤
  · rw [hrt, periodicBesovENorm_top]
    exact le_iSup (periodicBesovBlockTerm χ ϱ s p μ u) n
  · rw [periodicBesovENorm_of_ne_top χ ϱ s p hrt]
    have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hrt
    rw [show periodicBesovBlockTerm χ ϱ s p μ u n =
        ((periodicBesovBlockTerm χ ϱ s p μ u n) ^ r.toReal) ^ (1 / r.toReal) by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]]
    exact ENNReal.rpow_le_rpow
      (le_tsum (f := fun k : ℕ ↦ (periodicBesovBlockTerm χ ϱ s p μ u k) ^ r.toReal) n)
      (by positivity)

/-- The periodic Besov quasi-norm of the zero distribution vanishes for `0 < r`. -/
@[simp]
theorem periodicBesovENorm_zero (s : ℝ) (p : ℝ≥0∞) {r : ℝ≥0∞} (hr : 0 < r)
    (μ : Measure (Fin d → AddCircle T)) :
    periodicBesovENorm χ ϱ s p r μ (0 : TorusDistribution (Fin d) T) = 0 := by
  by_cases hrt : r = ⊤
  · simp [periodicBesovENorm_def, hrt]
  · have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hrt
    rw [periodicBesovENorm_of_ne_top χ ϱ s p hrt]
    simp_rw [periodicBesovBlockTerm_zero, ENNReal.zero_rpow_of_pos hr0, tsum_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 hr0)]

/-- The real-valued periodic Besov norm of the zero distribution vanishes for `0 < r`. -/
@[simp]
theorem periodicBesovNorm_zero (s : ℝ) (p : ℝ≥0∞) {r : ℝ≥0∞} (hr : 0 < r)
    (μ : Measure (Fin d → AddCircle T)) :
    periodicBesovNorm χ ϱ s p r μ (0 : TorusDistribution (Fin d) T) = 0 := by
  simp [periodicBesovNorm_def, periodicBesovENorm_zero χ ϱ s p hr μ]

/-- The zero distribution belongs to every periodic Besov space for `0 < r`. -/
theorem memPeriodicBesov_zero (s : ℝ) (p : ℝ≥0∞) {r : ℝ≥0∞} (hr : 0 < r)
    (μ : Measure (Fin d → AddCircle T)) :
    MemPeriodicBesov χ ϱ s p r μ (0 : TorusDistribution (Fin d) T) := by
  simp [memPeriodicBesov_iff, periodicBesovENorm_zero χ ϱ s p hr μ]

/-- Complex scalar homogeneity of `periodicBesovENorm` for `0 < r`. -/
theorem periodicBesovENorm_smul (s : ℝ) (p : ℝ≥0∞) {r : ℝ≥0∞} (hr : 0 < r)
    (μ : Measure (Fin d → AddCircle T)) (c : ℂ) (u : TorusDistribution (Fin d) T) :
    periodicBesovENorm χ ϱ s p r μ (c • u) =
      ENNReal.ofReal ‖c‖ * periodicBesovENorm χ ϱ s p r μ u := by
  by_cases hrt : r = ⊤
  · simp only [periodicBesovENorm_def, hrt, ↓reduceIte, periodicBesovBlockTerm_smul,
      ENNReal.mul_iSup]
  · have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hrt
    rw [periodicBesovENorm_of_ne_top χ ϱ s p hrt, periodicBesovENorm_of_ne_top χ ϱ s p hrt]
    simp_rw [periodicBesovBlockTerm_smul, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
      ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr0).le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- Triangle inequality for `periodicBesovENorm` when `1 ≤ p` and `1 ≤ r`. -/
theorem periodicBesovENorm_add_le (s : ℝ) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (μ : Measure (Fin d → AddCircle T)) (u v : TorusDistribution (Fin d) T) :
    periodicBesovENorm χ ϱ s p r μ (u + v) ≤
      periodicBesovENorm χ ϱ s p r μ u + periodicBesovENorm χ ϱ s p r μ v := by
  by_cases hrt : r = ⊤
  · rw [hrt, periodicBesovENorm_top, periodicBesovENorm_top, periodicBesovENorm_top]
    exact iSup_le fun n ↦ (periodicBesovBlockTerm_add_le χ ϱ s hp μ u v n).trans
      (add_le_add (le_iSup _ n) (le_iSup _ n))
  · have hr_ne0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
    have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr_ne0 hrt
    by_cases htop : periodicBesovENorm χ ϱ s p r μ u = ⊤ ∨ periodicBesovENorm χ ϱ s p r μ v = ⊤
    · rcases htop with h | h <;> simp [h]
    push Not at htop
    have ha_fin (n : ℕ) : periodicBesovBlockTerm χ ϱ s p μ u n ≠ ⊤ := ne_top_of_le_ne_top htop.1
      (periodicBesovBlockTerm_le_periodicBesovENorm χ ϱ s p
        (lt_of_lt_of_le zero_lt_one hr) μ u n)
    have hb_fin (n : ℕ) : periodicBesovBlockTerm χ ϱ s p μ v n ≠ ⊤ := ne_top_of_le_ne_top htop.2
      (periodicBesovBlockTerm_le_periodicBesovENorm χ ϱ s p
        (lt_of_lt_of_le zero_lt_one hr) μ v n)
    let a : ℕ → ℝ := fun n ↦ (periodicBesovBlockTerm χ ϱ s p μ u n).toReal
    let b : ℕ → ℝ := fun n ↦ (periodicBesovBlockTerm χ ϱ s p μ v n).toReal
    have hel_eq (w : ℕ → ℝ) : eLpNorm w r Measure.count =
        (∑' n : ℕ, ‖w n‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 hrt
        (Measurable.of_discrete (f := w)).aestronglyMeasurable, lintegral_count]
    have htri := eLpNorm_add_le (f := a) (g := b) (μ := (Measure.count : Measure ℕ)) hr
    rw [hel_eq, hel_eq, hel_eq] at htri
    have hab_eq (n : ℕ) : ‖a n + b n‖ₑ =
        periodicBesovBlockTerm χ ϱ s p μ u n + periodicBesovBlockTerm χ ϱ s p μ v n := by
      rw [Real.eNorm_eq_ofReal (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ha_fin n), ENNReal.ofReal_toReal (hb_fin n)]
    have ha_eq (n : ℕ) : ‖a n‖ₑ = periodicBesovBlockTerm χ ϱ s p μ u n := by
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_fin n)]
    have hb_eq (n : ℕ) : ‖b n‖ₑ = periodicBesovBlockTerm χ ϱ s p μ v n := by
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hb_fin n)]
    simp only [Pi.add_apply, hab_eq, ha_eq, hb_eq] at htri
    rw [periodicBesovENorm_of_ne_top χ ϱ s p hrt, periodicBesovENorm_of_ne_top χ ϱ s p hrt,
      periodicBesovENorm_of_ne_top χ ϱ s p hrt]
    exact (ENNReal.rpow_le_rpow (tsum_le_tsum fun n ↦
      ENNReal.rpow_le_rpow (periodicBesovBlockTerm_add_le χ ϱ s hp μ u v n) hr0.le)
      (one_div_pos.2 hr0).le).trans htri

/-- Closure of `MemPeriodicBesov` under addition for `1 ≤ p` and `1 ≤ r`. -/
theorem memPeriodicBesov_add {s : ℝ} {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    {μ : Measure (Fin d → AddCircle T)} {u v : TorusDistribution (Fin d) T}
    (hu : MemPeriodicBesov χ ϱ s p r μ u) (hv : MemPeriodicBesov χ ϱ s p r μ v) :
    MemPeriodicBesov χ ϱ s p r μ (u + v) :=
  lt_of_le_of_lt (periodicBesovENorm_add_le χ ϱ s hp hr μ u v) (ENNReal.add_lt_top.2 ⟨hu, hv⟩)

/-- Closure of `MemPeriodicBesov` under scalar multiplication for `0 < r`. -/
theorem memPeriodicBesov_smul {s : ℝ} {p r : ℝ≥0∞} (hr : 0 < r)
    {μ : Measure (Fin d → AddCircle T)} (c : ℂ) {u : TorusDistribution (Fin d) T}
    (hu : MemPeriodicBesov χ ϱ s p r μ u) :
    MemPeriodicBesov χ ϱ s p r μ (c • u) := by
  rw [memPeriodicBesov_iff, periodicBesovENorm_smul χ ϱ s p hr μ c u]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu

/-- Smoothness monotonicity $\|u\|_{B^{s'}_{p,r}} \le 2^{s - s'} \|u\|_{B^s_{p,r}}$
for $s' \le s$. -/
theorem periodicBesovENorm_mono_smooth {s' s : ℝ} (hss : s' ≤ s) (p : ℝ≥0∞) {r : ℝ≥0∞}
    (hr : 0 < r) (μ : Measure (Fin d → AddCircle T)) (u : TorusDistribution (Fin d) T) :
    periodicBesovENorm χ ϱ s' p r μ u ≤
      ENNReal.ofReal ((2 : ℝ) ^ (s - s')) * periodicBesovENorm χ ϱ s p r μ u := by
  have hterm : ∀ n : ℕ, periodicBesovBlockTerm χ ϱ s' p μ u n ≤
      ENNReal.ofReal ((2 : ℝ) ^ (s - s')) * periodicBesovBlockTerm χ ϱ s p μ u n := fun n ↦ by
    rw [periodicBesovBlockTerm_def, periodicBesovBlockTerm_def, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
      one_le_two ?_)) _
    push_cast
    have hn : (-1 : ℝ) ≤ (n : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  by_cases hrt : r = ⊤
  · rw [hrt, periodicBesovENorm_top, periodicBesovENorm_top, ENNReal.mul_iSup]
    exact iSup_le fun n ↦ (hterm n).trans (le_iSup (fun m ↦
      ENNReal.ofReal ((2 : ℝ) ^ (s - s')) * periodicBesovBlockTerm χ ϱ s p μ u m) n)
  · have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hrt
    rw [periodicBesovENorm_of_ne_top χ ϱ s' p hrt, periodicBesovENorm_of_ne_top χ ϱ s p hrt]
    have hmul : ENNReal.ofReal ((2 : ℝ) ^ (s - s')) *
        (∑' n : ℕ, (periodicBesovBlockTerm χ ϱ s p μ u n) ^ r.toReal) ^ (1 / r.toReal) =
        (∑' n : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (s - s')) *
          periodicBesovBlockTerm χ ϱ s p μ u n) ^ r.toReal) ^ (1 / r.toReal) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.tsum_mul_left,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr0).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
    rw [hmul]
    exact ENNReal.rpow_le_rpow (tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow (hterm n) hr0.le)
      (one_div_pos.2 hr0).le

/-- Every single exponential Fourier mode belongs to $B^s_{p,r}((\mathbb{R}/T\mathbb{Z})^d)$ for
all $s \in \mathbb{R}$, $1 \le p \le \infty$, and $0 < r \le \infty$ under any finite measure. -/
theorem memPeriodicBesov_ofSmooth_fourierMode {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (s : ℝ) (p : ℝ≥0∞) {r : ℝ≥0∞} (hr : 0 < r)
    {μ : Measure (Fin d → AddCircle T)} [IsFiniteMeasure μ] (k₀ : Fin d → ℤ) :
    MemPeriodicBesov χ ϱ s p r μ
      (ofSmooth (SmoothTorusFun.fourierMode k₀ : SmoothTorusFun (Fin d) T)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖torusFreqVec k₀‖ + 2)
  have hvanish : ∀ n : ℕ, N + 2 ≤ n →
      periodicBesovBlockTerm χ ϱ s p μ
        (ofSmooth (SmoothTorusFun.fourierMode k₀ : SmoothTorusFun (Fin d) T)) n = 0 := by
    intro n hn
    have hgt : (2 : ℝ) ^ (n - 2) * (3 / 4 : ℝ) > ‖torusFreqVec k₀‖ := by
      have hp : ((n - 2 : ℕ) : ℝ) < (2 : ℝ) ^ (n - 2) := by
        exact_mod_cast Nat.lt_two_pow_self (n := n - 2)
      have hn_real : (N : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
      nlinarith [norm_nonneg (torusFreqVec k₀)]
    have hsym : lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k₀) = 0 := by
      rw [lpSymbol_of_nonneg χ ϱ (by omega)]
      by_contra hne
      have hmem := (hLP.2.2.2.1 (subset_tsupport ϱ hne)).1
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hmem
      have hmul := mul_le_mul_of_nonneg_left hmem (zpow_pos two_pos ((n : ℤ) - 1)).le
      rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul] at hmul
      have hcast : ((n : ℤ) - 1) = ((n - 2 : ℕ) : ℤ) + 1 := by omega
      rw [hcast, zpow_add₀ (by norm_num), zpow_one, zpow_natCast] at hmul
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := pow_pos two_pos (n - 2)
      linarith
    have hblk : periodicLPBlock χ ϱ ((n : ℤ) - 1)
        (ofSmooth (SmoothTorusFun.fourierMode k₀ : SmoothTorusFun (Fin d) T)) = 0 := by
      rw [periodicLPBlock_ofSmooth_fourierMode hLP, hsym, Complex.ofReal_zero, zero_smul]
    have h0 : (fun z : Fin d → AddCircle T ↦
        periodicLPBlock χ ϱ ((n : ℤ) - 1)
          (ofSmooth (SmoothTorusFun.fourierMode k₀ : SmoothTorusFun (Fin d) T)) z) = 0 := by
      ext z; simp [hblk]
    rw [periodicBesovBlockTerm_def, h0, eLpNorm_zero, mul_zero]
  have hfin : ∀ n : ℕ, periodicBesovBlockTerm χ ϱ s p μ
      (ofSmooth (SmoothTorusFun.fourierMode k₀ : SmoothTorusFun (Fin d) T)) n < ⊤ := by
    intro n
    rw [periodicBesovBlockTerm_def]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    let blk := periodicLPBlock χ ϱ ((n : ℤ) - 1)
      (ofSmooth (SmoothTorusFun.fourierMode k₀ : SmoothTorusFun (Fin d) T))
    have hmemLp : MemLp (fun z ↦ blk z) p μ :=
      MemLp.of_bound blk.continuous.aestronglyMeasurable (SmoothTorusFun.seminorm 0 blk)
        (Filter.Eventually.of_forall fun z ↦ blk.norm_apply_le_seminorm 0 z)
    exact hmemLp.eLpNorm_lt_top
  rw [memPeriodicBesov_iff]
  by_cases hrt : r = ⊤
  · rw [hrt, periodicBesovENorm_top]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
      (((Finset.range (N + 2)).sup_lt_iff (bot_lt_top (α := ℝ≥0∞))).2 fun n _ ↦ hfin n)
    by_cases hn : n ∈ Finset.range (N + 2)
    · exact Finset.le_sup hn
    · rw [Finset.mem_range, not_lt] at hn
      rw [hvanish n hn]
      exact bot_le
  · have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hrt
    rw [periodicBesovENorm_of_ne_top χ ϱ s p hrt,
      tsum_eq_sum (s := Finset.range (N + 2)) fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        rw [hvanish n hn, ENNReal.zero_rpow_of_pos hr0]]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    exact ENNReal.sum_lt_top.2 fun n _ ↦ ENNReal.rpow_lt_top_of_nonneg hr0.le (hfin n).ne

/-- Negative witness: for $d \ge 1$ and $s > 0$, the Dirac delta distribution $\delta_0$ does not
belong to $B^s_{\infty,\infty}((\mathbb{R}/T\mathbb{Z})^d)$ under any open-positive Borel measure
$\mu$. -/
theorem not_memPeriodicBesov_dirac_zero {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (μ : Measure (Fin d → AddCircle T)) [Measure.IsOpenPosMeasure μ] :
    ¬ MemPeriodicBesov (canonicalLPChi d) (canonicalLPRho d) s ⊤ ⊤ μ
        (dirac (0 : Fin d → AddCircle T)) := by
  intro hmem
  have hlt := hmem
  rw [memPeriodicBesov_iff] at hlt
  obtain ⟨M, hM⟩ := exists_nat_gt ((periodicBesovENorm (canonicalLPChi d) (canonicalLPRho d) s ⊤ ⊤ μ
    (dirac (0 : Fin d → AddCircle T))).toReal / s + 3 + 1 / s)
  let m : ℕ := max M 3
  have hm_ge3 : 3 ≤ m := le_max_right _ _
  let k₀ : Fin d → ℤ := fun i ↦ if i.val = 0 then 11 * (2 : ℤ) ^ (m - 3) else 0
  have hnorm_k₀ : ‖torusFreqVec k₀‖ = (11 / 8 : ℝ) * (2 : ℝ) ^ m := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖(torusFreqVec k₀).ofLp i‖ ^ 2 =
        ((11 / 8 : ℝ) * (2 : ℝ) ^ m) ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [k₀, ↓reduceIte, torusFreqVec_apply, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
        have hpos : 0 ≤ (11 : ℝ) * (2 : ℝ) ^ (m - 3) := by positivity
        rw [Real.norm_of_nonneg hpos]
        have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 3) * (2 : ℝ) ^ (3 : ℕ) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        ring
      · intro i _ hi
        have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [k₀, hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_sq (by positivity)]
  have hj_eq : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
  have hsym_eq : lpSymbol (canonicalLPChi d) (canonicalLPRho d) (((m + 1 : ℕ) : ℤ) - 1)
      (torusFreqVec k₀) = 1 := by
    have hpart := isDyadicLPPartition_canonical d
    have hsum := hpart.2.2.2.2 (torusFreqVec k₀)
    have hchi0 : canonicalLPChi d (torusFreqVec k₀) = 0 := by
      refine canonicalLPChi_eq_zero_of_le_norm ?_
      rw [hnorm_k₀]
      have h2m : (8 : ℝ) ≤ (2 : ℝ) ^ m := by
        have : (2 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ one_le_two hm_ge3
        linarith
      linarith
    have hother : ∀ j : ℕ, j ≠ m →
        canonicalLPRho d (((2 : ℝ) ^ (-(j : ℤ))) • torusFreqVec k₀) = 0 := by
      intro j hjm
      by_contra hne
      have hmem := hpart.2.2.2.1 (subset_tsupport _ hne)
      rw [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by positivity), hnorm_k₀] at hmem
      rcases lt_or_gt_of_ne hjm with hlt_j | hgt_j
      · have hle : (m : ℤ) ≥ (j : ℤ) + 1 := by omega
        have hp : (2 : ℝ) ^ ((j : ℤ) + 1) ≤ (2 : ℝ) ^ (m : ℤ) :=
          zpow_le_zpow_right₀ one_le_two hle
        have hmul := mul_le_mul_of_nonneg_left hmem.2 (zpow_pos two_pos (j : ℤ)).le
        rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul,
          zpow_natCast] at hmul
        rw [zpow_add₀ (by norm_num), zpow_one, zpow_natCast, zpow_natCast] at hp
        have h2j : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
        linarith
      · have hle : (j : ℤ) ≥ (m : ℤ) + 1 := by omega
        have hp : (2 : ℝ) ^ ((m : ℤ) + 1) ≤ (2 : ℝ) ^ (j : ℤ) :=
          zpow_le_zpow_right₀ one_le_two hle
        have hmul := mul_le_mul_of_nonneg_left hmem.1 (zpow_pos two_pos (j : ℤ)).le
        rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul,
          zpow_natCast] at hmul
        rw [zpow_add₀ (by norm_num), zpow_one, zpow_natCast, zpow_natCast] at hp
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
        linarith
    have htsum := hsum.tsum_eq
    rw [tsum_eq_single m (fun j hj ↦ hother j hj), hchi0, sub_zero] at htsum
    rw [hj_eq, lpSymbol_of_nonneg _ _ (Nat.cast_nonneg m), htsum]
  have hsym_nonneg : ∀ k : Fin d → ℤ,
      0 ≤ lpSymbol (canonicalLPChi d) (canonicalLPRho d) (((m + 1 : ℕ) : ℤ) - 1)
        (torusFreqVec k) := by
    intro k
    rw [hj_eq, lpSymbol_of_nonneg _ _ (Nat.cast_nonneg m)]
    exact canonicalLPRho_nonneg d _
  have hval_zero : periodicLPBlock (canonicalLPChi d) (canonicalLPRho d) (((m + 1 : ℕ) : ℤ) - 1)
      (dirac (0 : Fin d → AddCircle T)) 0 =
      ∑ k ∈ torusFreqCube d (((m + 1 : ℕ) : ℤ) - 1),
        (lpSymbol (canonicalLPChi d) (canonicalLPRho d) (((m + 1 : ℕ) : ℤ) - 1)
          (torusFreqVec k) : ℂ) := by
    simp [periodicLPBlock_apply, SmoothTorusFun.fourierMode_apply]
  have hk₀_mem : k₀ ∈ torusFreqCube d (((m + 1 : ℕ) : ℤ) - 1) := by
    by_contra hnot
    have hz := lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube
      (isDyadicLPPartition_canonical d) (((m + 1 : ℕ) : ℤ) - 1) hnot
    rw [hz] at hsym_eq
    norm_num at hsym_eq
  have hge_one : (1 : ℝ) ≤ ‖periodicLPBlock (canonicalLPChi d) (canonicalLPRho d)
      (((m + 1 : ℕ) : ℤ) - 1) (dirac (0 : Fin d → AddCircle T)) 0‖ := by
    rw [hval_zero, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hsym_nonneg k)]
    calc (1 : ℝ) = lpSymbol (canonicalLPChi d) (canonicalLPRho d)
            (((m + 1 : ℕ) : ℤ) - 1) (torusFreqVec k₀) := hsym_eq.symm
      _ ≤ ∑ k ∈ torusFreqCube d (((m + 1 : ℕ) : ℤ) - 1),
            lpSymbol (canonicalLPChi d) (canonicalLPRho d) (((m + 1 : ℕ) : ℤ) - 1)
              (torusFreqVec k) :=
          Finset.single_le_sum (fun k _ ↦ hsym_nonneg k) hk₀_mem
  let blk := periodicLPBlock (canonicalLPChi d) (canonicalLPRho d) (((m + 1 : ℕ) : ℤ) - 1)
    (dirac (0 : Fin d → AddCircle T))
  have hcont_norm : Continuous fun z : Fin d → AddCircle T ↦ ‖blk z‖ₑ :=
    blk.continuous.eNorm
  have hel_ge : (1 / 2 : ℝ≥0∞) ≤ eLpNorm (fun z ↦ blk z) ⊤ μ := by
    have hel_eq : eLpNorm (fun z ↦ blk z) ⊤ μ = eLpNormEssSup (fun z ↦ blk z) μ :=
      eLpNorm_exponent_top blk.continuous.aestronglyMeasurable
    rw [hel_eq]
    by_contra hlt_half
    push Not at hlt_half
    have hopen : IsOpen {z : Fin d → AddCircle T | (1 / 2 : ℝ≥0∞) < ‖blk z‖ₑ} :=
      isOpen_lt continuous_const hcont_norm
    have hne_empty : {z : Fin d → AddCircle T | (1 / 2 : ℝ≥0∞) < ‖blk z‖ₑ}.Nonempty := by
      refine ⟨0, ?_⟩
      rw [Set.mem_ofPred_eq, ← ofReal_norm]
      exact lt_of_lt_of_le (by norm_num) (ENNReal.ofReal_le_ofReal hge_one)
    have hae : ∀ᵐ z ∂μ, ‖blk z‖ₑ ≤ eLpNormEssSup (fun z ↦ blk z) μ :=
      ae_le_eLpNormEssSup (f := fun z ↦ blk z)
    have hsub : {z : Fin d → AddCircle T | (1 / 2 : ℝ≥0∞) < ‖blk z‖ₑ} ⊆
        {z : Fin d → AddCircle T | ¬ (‖blk z‖ₑ ≤ eLpNormEssSup (fun z ↦ blk z) μ)} := by
      intro z hz hle
      change 1 / 2 < ‖blk z‖ₑ at hz
      exact not_lt.2 (hle.trans_lt hlt_half).le hz
    exact hopen.measure_ne_zero μ hne_empty (measure_mono_null hsub hae)
  have hterm_ge : ENNReal.ofReal ((2 : ℝ) ^ (s * (m : ℝ))) * (1 / 2 : ℝ≥0∞) ≤
      periodicBesovENorm (canonicalLPChi d) (canonicalLPRho d) s ⊤ ⊤ μ
        (dirac (0 : Fin d → AddCircle T)) := by
    have hle := periodicBesovBlockTerm_le_periodicBesovENorm (canonicalLPChi d) (canonicalLPRho d)
      s ⊤ (r := ⊤) (by norm_num) μ (dirac (0 : Fin d → AddCircle T)) (m + 1)
    have hblk_ge : ENNReal.ofReal ((2 : ℝ) ^ (s * (m : ℝ))) * (1 / 2 : ℝ≥0∞) ≤
        periodicBesovBlockTerm (canonicalLPChi d) (canonicalLPRho d) s ⊤ μ
          (dirac (0 : Fin d → AddCircle T)) (m + 1) := by
      rw [periodicBesovBlockTerm_def]
      refine mul_le_mul ?_ hel_ge (by positivity) (by positivity)
      exact ENNReal.ofReal_le_ofReal (le_of_eq (congrArg ((2 : ℝ) ^ ·) (by push_cast; ring)))
    exact hblk_ge.trans hle
  have hreal_ge := ENNReal.toReal_mono hlt.ne hterm_ge
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by norm_num] at hreal_ge
  have hsm_gt : (periodicBesovENorm (canonicalLPChi d) (canonicalLPRho d) s ⊤ ⊤ μ
      (dirac (0 : Fin d → AddCircle T))).toReal + 3 * s + 1 < s * (m : ℝ) := by
    have hm_gt : (periodicBesovENorm (canonicalLPChi d) (canonicalLPRho d) s ⊤ ⊤ μ
        (dirac (0 : Fin d → AddCircle T))).toReal / s + 3 + 1 / s < (m : ℝ) :=
      lt_of_lt_of_le hM (Nat.cast_le.2 (le_max_left _ _))
    have hmul := mul_lt_mul_of_pos_left hm_gt hs
    have hsimp : s * ((periodicBesovENorm (canonicalLPChi d) (canonicalLPRho d) s ⊤ ⊤ μ
        (dirac (0 : Fin d → AddCircle T))).toReal / s + 3 + 1 / s) =
        (periodicBesovENorm (canonicalLPChi d) (canonicalLPRho d) s ⊤ ⊤ μ
          (dirac (0 : Fin d → AddCircle T))).toReal + 3 * s + 1 := by
      field_simp [hs.ne']
    linarith
  have h2_ge : (2 : ℝ) ^ (s * (m : ℝ) - 1) ≥ s * (m : ℝ) - 1 := by
    have hpos_sm : 0 < s * (m : ℝ) - 1 := by
      linarith [ENNReal.toReal_nonneg (a := periodicBesovENorm (canonicalLPChi d)
        (canonicalLPRho d) s ⊤ ⊤ μ (dirac (0 : Fin d → AddCircle T)))]
    let k : ℕ := Nat.floor (s * (m : ℝ) - 1)
    have hk_le : (k : ℝ) ≤ s * (m : ℝ) - 1 := Nat.floor_le hpos_sm.le
    have hlt_k1 : s * (m : ℝ) - 1 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (s * (m : ℝ) - 1) := by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le one_le_two hk_le
    have hk_pow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
    push_cast at hk_pow
    linarith
  have hpow_split : (2 : ℝ) ^ (s * (m : ℝ)) * (1 / 2 : ℝ) = (2 : ℝ) ^ (s * (m : ℝ) - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg_one, one_div]
  linarith [ENNReal.toReal_nonneg (a := periodicBesovENorm (canonicalLPChi d)
    (canonicalLPRho d) s ⊤ ⊤ μ (dirac (0 : Fin d → AddCircle T)))]

end PeriodicBesovSpace

end TorusDistribution
