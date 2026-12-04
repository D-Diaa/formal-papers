/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HighDimensional.BoundedRiesz.FunctionSystem

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rademacher Symmetrization for Sparse Empirical Gram Deviations

Empirical Rademacher quadratic suprema, complexities, and $L^p$ Rademacher moments for bounded
complex and real function systems, $L^1$ and $L^p$ ($p \ge 1$) Rademacher symmetrization
inequalities for uniform and sparse empirical Gram deviations and restricted isometry constants,
and the conditional sub-Gaussian increment property of the normalized Rademacher quadratic process
in the empirical $\ell_\infty$ seminorm.

## Main definitions

- `PaperLib.Statistics.HighDimensional.BoundedRiesz.rademacherQuadSup`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.rademacherQuadComplexity`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.rademacherQuadLpMoment`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.rademacherQuadProcess`:
  empirical Rademacher quadratic supremum, Rademacher complexity, $p$-th Rademacher moment, and
  conditional normalized Rademacher quadratic process.

## Main results

- `rademacherQuadComplexity_eq_absEmpiricalRademacherComplexity` (in
  `PaperLib.Statistics.HighDimensional.BoundedRiesz`):
  exact bridge to `ProbabilityTheory.absEmpiricalRademacherComplexity`.
- `integral_gramDeviationSup_le_two_mul_rademacher`,
  `integral_sparseGramDeviation_le_two_mul_rademacher`,
  `integral_sparseRipConst_le_two_mul_rademacher`,
  `integral_real_gramDeviationSup_le_two_mul_rademacher` (in
  `PaperLib.Statistics.HighDimensional.BoundedRiesz`):
  $L^1$ Rademacher symmetrization inequalities for complex and real empirical Gram deviations and
  sparse restricted isometry constants.
- `integral_rpow_empiricalSupDiscrepancy_finset_le`,
  `integral_rpow_gramDeviationSup_le_two_rpow_mul_rademacher`,
  `integral_rpow_sparseRipConst_le` (in
  `PaperLib.Statistics.HighDimensional.BoundedRiesz`):
  $L^p$ ($p \ge 1$) Rademacher symmetrization inequalities.
- `PaperLib.Statistics.HighDimensional.BoundedRiesz.rademacherQuadProcess_subgaussian_mgf`:
  conditional sub-Gaussian increment MGF bound in the empirical $\ell_\infty$ seminorm
  (Rudelson--Vershynin 2008, Lemma 3.6; Foucart--Rauhut 2013, Lemma 12.25).

## References

- M. Rudelson and R. Vershynin, *On sparse reconstruction from Fourier and Gaussian measurements*,
  Comm. Pure Appl. Math. 61 (2008), no. 8, 1025--1045. DOI: 10.1002/cpa.20227.
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Lemma 8.4 and Chapter 12, §§12.3--12.4. DOI: 10.1007/978-0-8176-4948-7.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace PaperLib.Statistics.HighDimensional.BoundedRiesz

/-! ### 1. Empirical Rademacher Quadratic Supremum, Complexity, and Process -/

section Definitions

variable {Ω I : Type*}

/-- Empirical Rademacher quadratic supremum
$R_T(\phi, t, \varepsilon) = \sup_{x \in T} \bigl|m^{-1} \sum_{k=1}^m \varepsilon_k
|\sum_{j \in I} x_j \phi_j(t_k)|^2\bigr|$. -/
def rademacherQuadSup [Fintype I] {m : ℕ} (φ : I → Ω → ℂ) (T : Set (I → ℂ))
    (t : Fin m → Ω) (ε : Fin m → ℤˣ) : ℝ :=
  sSup ((fun x : I → ℂ ↦
    |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k)|) '' T)

/-- Definitional expansion of `rademacherQuadSup`. -/
lemma rademacherQuadSup_def [Fintype I] {m : ℕ} (φ : I → Ω → ℂ) (T : Set (I → ℂ))
    (t : Fin m → Ω) (ε : Fin m → ℤˣ) :
    rademacherQuadSup φ T t ε =
      sSup ((fun x : I → ℂ ↦
        |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k)|) '' T) := by
  rfl

/-- Empirical Rademacher quadratic complexity
$\widehat{\mathfrak{R}}_T(\phi, t) = \mathbb{E}_\varepsilon[R_T(\phi, t, \varepsilon)]$. -/
def rademacherQuadComplexity [Fintype I] {m : ℕ} (φ : I → Ω → ℂ) (T : Set (I → ℂ))
    (t : Fin m → Ω) : ℝ :=
  𝔼 ε : Fin m → ℤˣ, rademacherQuadSup φ T t ε

/-- Definitional expansion of `rademacherQuadComplexity`. -/
lemma rademacherQuadComplexity_def [Fintype I] {m : ℕ} (φ : I → Ω → ℂ) (T : Set (I → ℂ))
    (t : Fin m → Ω) :
    rademacherQuadComplexity φ T t = 𝔼 ε : Fin m → ℤˣ, rademacherQuadSup φ T t ε := by
  rfl

/-- Empirical $p$-th Rademacher quadratic moment
$\widehat{\mathfrak{R}}_{T, p}(\phi, t) = \mathbb{E}_\varepsilon[R_T(\phi, t, \varepsilon)^p]$. -/
def rademacherQuadLpMoment [Fintype I] {m : ℕ} (p : ℝ) (φ : I → Ω → ℂ) (T : Set (I → ℂ))
    (t : Fin m → Ω) : ℝ :=
  𝔼 ε : Fin m → ℤˣ, (rademacherQuadSup φ T t ε) ^ p

/-- Definitional expansion of `rademacherQuadLpMoment`. -/
lemma rademacherQuadLpMoment_def [Fintype I] {m : ℕ} (p : ℝ) (φ : I → Ω → ℂ)
    (T : Set (I → ℂ)) (t : Fin m → Ω) :
    rademacherQuadLpMoment p φ T t = 𝔼 ε : Fin m → ℤˣ, (rademacherQuadSup φ T t ε) ^ p := by
  rfl

/-- Conditional normalized Rademacher quadratic process
$Z_{t, x}(\varepsilon) = m^{-1/2} \sum_{k=1}^m \varepsilon_k |\sum_{j \in I} x_j \phi_j(t_k)|^2$. -/
def rademacherQuadProcess [Fintype I] {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω)
    (x : I → ℂ) (ε : Fin m → ℤˣ) : ℝ :=
  (Real.sqrt (m : ℝ))⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k)

/-- Definitional expansion of `rademacherQuadProcess`. -/
lemma rademacherQuadProcess_def [Fintype I] {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω)
    (x : I → ℂ) (ε : Fin m → ℤˣ) :
    rademacherQuadProcess φ t x ε =
      (Real.sqrt (m : ℝ))⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k) := by
  rfl

lemma rademacherQuadSup_nonneg [Fintype I] {m : ℕ} (φ : I → Ω → ℂ) (T : Set (I → ℂ))
    (t : Fin m → Ω) (ε : Fin m → ℤˣ) : 0 ≤ rademacherQuadSup φ T t ε :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

lemma rademacherQuadComplexity_nonneg [Fintype I] {m : ℕ} (φ : I → Ω → ℂ) (T : Set (I → ℂ))
    (t : Fin m → Ω) : 0 ≤ rademacherQuadComplexity φ T t :=
  Finset.expect_nonneg fun _ _ ↦ rademacherQuadSup_nonneg φ T t _

lemma rademacherQuadLpMoment_nonneg [Fintype I] {m : ℕ} (p : ℝ) (φ : I → Ω → ℂ)
    (T : Set (I → ℂ)) (t : Fin m → Ω) : 0 ≤ rademacherQuadLpMoment p φ T t :=
  Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (rademacherQuadSup_nonneg φ T t _) p

@[simp, grind =]
lemma rademacherQuadSup_empty [Fintype I] {m : ℕ} (φ : I → Ω → ℂ)
    (t : Fin m → Ω) (ε : Fin m → ℤˣ) : rademacherQuadSup φ ∅ t ε = 0 := by
  simp [rademacherQuadSup_def]

@[simp, grind =]
lemma rademacherQuadComplexity_empty [Fintype I] {m : ℕ} (φ : I → Ω → ℂ)
    (t : Fin m → Ω) : rademacherQuadComplexity φ ∅ t = 0 := by
  simp [rademacherQuadComplexity_def]

@[simp]
lemma rademacherQuadLpMoment_empty [Fintype I] {m : ℕ} {p : ℝ} (hp : p ≠ 0)
    (φ : I → Ω → ℂ) (t : Fin m → Ω) : rademacherQuadLpMoment p φ ∅ t = 0 := by
  simp [rademacherQuadLpMoment_def, Real.zero_rpow hp]

private lemma univ_pi_units_congr {κ : Type*} [Fintype κ] (d₁ d₂ : DecidableEq κ) :
    @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₂ _ _) := by
  ext; simp

private lemma expect_pi_units_congr {κ : Type*} [Fintype κ] (d₁ d₂ : DecidableEq κ)
    (f g : (κ → ℤˣ) → ℝ) (h : ∀ ε, f ε = g ε) :
    (@Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₁ _ _)).expect f =
      (@Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₂ _ _)).expect g := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, univ_pi_units_congr d₁ d₂]
  congr 1
  exact Finset.sum_congr rfl fun ε _ ↦ h ε

private lemma abs_inv_card_sum_units_mul_le {m : ℕ} (ε : Fin m → ℤˣ) {v : Fin m → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ k, |v k| ≤ M) :
    |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * v k| ≤ M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hM
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm0.le)]
    calc (m : ℝ)⁻¹ * |∑ k : Fin m, ((ε k : ℤ) : ℝ) * v k|
        ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, |((ε k : ℤ) : ℝ) * v k| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm0.le)
      _ ≤ (m : ℝ)⁻¹ * ∑ _k : Fin m, M := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
            (inv_nonneg.mpr hm0.le)
          have h1 : |((ε k : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]
          rw [abs_mul, h1, one_mul]; exact hv k
      _ = M := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hm0.ne']

private lemma sSup_image_eq_dense {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : Continuous f) {T D : Set E} (hBddT : BddAbove (f '' T)) (hDT : D ⊆ T)
    (hdense : T ⊆ closure D) : sSup (f '' T) = sSup (f '' D) := by
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · have hTe : T = ∅ := Set.eq_empty_of_subset_empty (hdense.trans (by simp))
    simp [hTe]
  · have hBddD := hBddT.mono (image_mono hDT)
    apply le_antisymm
    · refine csSup_le ((hDne.mono hDT).image _) ?_
      rintro _ ⟨x, hxT, rfl⟩
      have hclosed : IsClosed {y : E | f y ≤ sSup (f '' D)} := isClosed_le hf continuous_const
      exact closure_minimal (fun y hyD ↦ le_csSup hBddD ⟨y, hyD, rfl⟩) hclosed (hdense hxT)
    · exact csSup_le_csSup hBddT (hDne.image _) (image_mono hDT)

private lemma continuous_rademacherQuadArg [Fintype I] {m : ℕ} (φ : I → Ω → ℂ)
    (t : Fin m → Ω) (ε : Fin m → ℤˣ) :
    Continuous (fun x : I → ℂ ↦
      |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k)|) := by
  simp only [sqEvalProfile_def]
  fun_prop

private lemma rademacherQuadArg_le [Fintype I] {m : ℕ} (φ : I → Ω → ℂ)
    (t : Fin m → Ω) (ε : Fin m → ℤˣ) (x : I → ℂ) :
    |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k)| ≤
      ((m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : I, ‖φ j (t k)‖) ^ 2) * ‖x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hpos : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hpt : ∀ k : Fin m,
        |((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k)| ≤ (∑ j : I, ‖φ j (t k)‖) ^ 2 * ‖x‖ ^ 2 := by
      intro k
      have h1 : |((ε k : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]
      rw [abs_mul, h1, one_mul, abs_of_nonneg (sqEvalProfile_nonneg φ x (t k)), sqEvalProfile_def]
      have h2 : ‖∑ j : I, x j * φ j (t k)‖ ≤ (∑ j : I, ‖φ j (t k)‖) * ‖x‖ :=
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦
          (norm_mul (x j) (φ j (t k))).trans_le
            (mul_le_mul_of_nonneg_right (norm_le_pi_norm x j) (norm_nonneg _))).trans_eq
          (by rw [← Finset.mul_sum, mul_comm])
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by ring)
    rw [abs_mul, abs_of_nonneg hpos]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ hpt k)) hpos).trans_eq
      (by rw [← Finset.sum_mul]; ring)

private lemma bddAbove_rademacherQuadSup_image [Fintype I] {m : ℕ} (φ : I → Ω → ℂ)
    {T : Set (I → ℂ)} (hT : Bornology.IsBounded T) (t : Fin m → Ω) (ε : Fin m → ℤˣ) :
    BddAbove ((fun x : I → ℂ ↦
      |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * sqEvalProfile φ x (t k)|) '' T) := by
  obtain ⟨R, hR⟩ := hT.exists_norm_le
  set C : ℝ := ((m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : I, ‖φ j (t k)‖) ^ 2) * max R 0 ^ 2
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hxT, rfl⟩
  have hpow : ‖x‖ ^ 2 ≤ max R 0 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((hR x hxT).trans (le_max_left R 0)) 2
  have hcoeff : 0 ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : I, ‖φ j (t k)‖) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact (rademacherQuadArg_le φ t ε x).trans (mul_le_mul_of_nonneg_left hpow hcoeff)

/-- Dense-subset invariance of `rademacherQuadSup` for any bounded $T \subseteq \mathbb{C}^I$. -/
theorem rademacherQuadSup_eq_dense [Fintype I] {m : ℕ} (φ : I → Ω → ℂ) {T D : Set (I → ℂ)}
    (hT : Bornology.IsBounded T) (hDT : D ⊆ T) (hdense : T ⊆ closure D)
    (t : Fin m → Ω) (ε : Fin m → ℤˣ) :
    rademacherQuadSup φ T t ε = rademacherQuadSup φ D t ε :=
  sSup_image_eq_dense (continuous_rademacherQuadArg φ t ε)
    (bddAbove_rademacherQuadSup_image φ hT t ε) hDT hdense

/-- Dense-subset invariance of `rademacherQuadComplexity` for bounded $T \subseteq \mathbb{C}^I$. -/
theorem rademacherQuadComplexity_eq_dense [Fintype I] {m : ℕ} (φ : I → Ω → ℂ)
    {T D : Set (I → ℂ)} (hT : Bornology.IsBounded T) (hDT : D ⊆ T) (hdense : T ⊆ closure D)
    (t : Fin m → Ω) :
    rademacherQuadComplexity φ T t = rademacherQuadComplexity φ D t :=
  Finset.expect_congr rfl fun ε _ ↦ rademacherQuadSup_eq_dense φ hT hDT hdense t ε

/-- Exact bridge between `rademacherQuadComplexity` and
`ProbabilityTheory.absEmpiricalRademacherComplexity` applied to the squared evaluation profiles. -/
theorem rademacherQuadComplexity_eq_absEmpiricalRademacherComplexity [Fintype I] {m : ℕ}
    (φ : I → Ω → ℂ) (T : Set (I → ℂ)) (t : Fin m → Ω) :
    rademacherQuadComplexity φ T t =
      ProbabilityTheory.absEmpiricalRademacherComplexity (sqEvalProfile φ '' T) t := by
  rw [rademacherQuadComplexity_def, ProbabilityTheory.absEmpiricalRademacherComplexity_def]
  exact expect_pi_units_congr (instDecidableEqFin m) (Classical.decEq (Fin m)) _ _ fun ε ↦ by
    rw [rademacherQuadSup_def, Set.image_image, Fintype.card_fin]

private lemma measurable_sqEvalProfile [MeasurableSpace Ω] [Fintype I] {φ : I → Ω → ℂ} {K : ℝ}
    (hφ : IsBoundedFunctionSystem φ K) (x : I → ℂ) :
    Measurable (sqEvalProfile φ x) := by
  have heq : sqEvalProfile φ x = fun s ↦ ‖∑ j : I, x j * φ j s‖ ^ 2 :=
    funext fun s ↦ sqEvalProfile_def φ x s
  rw [heq]
  exact (Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (hφ.measurable j)).norm.pow_const 2

/-- Borel measurability of $t \mapsto R_T(\phi, t, \varepsilon)$ on $\Omega^m$ for bounded
$T \subseteq \mathbb{C}^I$ and a $K$-bounded function system $\phi$. -/
theorem measurable_rademacherQuadSup [MeasurableSpace Ω] [Fintype I] {m : ℕ}
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) {T : Set (I → ℂ)}
    (hT : Bornology.IsBounded T) (ε : Fin m → ℤˣ) :
    Measurable (fun t : Fin m → Ω ↦ rademacherQuadSup φ T t ε) := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp [measurable_const]
  · obtain ⟨D, hDcount, hDT, hDdense⟩ := TopologicalSpace.exists_countable_dense_subset T
    have heq : (fun t : Fin m → Ω ↦ rademacherQuadSup φ T t ε) =
        fun t ↦ ⨆ x : D,
          |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * sqEvalProfile φ x.1 (t k)| := by
      ext t
      rw [rademacherQuadSup_eq_dense φ hT hDT hDdense t ε, rademacherQuadSup_def, iSup]
      congr 1; ext r; simp
    rw [heq]
    have hDc : Countable D := hDcount.to_subtype
    refine Measurable.iSup fun x : D ↦ continuous_abs.measurable.comp (measurable_const.mul ?_)
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_sqEvalProfile hφ x.1).comp (measurable_pi_apply k))

/-- Borel measurability of $t \mapsto \widehat{\mathfrak{R}}_T(\phi, t)$ on $\Omega^m$. -/
theorem measurable_rademacherQuadComplexity [MeasurableSpace Ω] [Fintype I] {m : ℕ}
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) {T : Set (I → ℂ)}
    (hT : Bornology.IsBounded T) :
    Measurable (fun t : Fin m → Ω ↦ rademacherQuadComplexity φ T t) := by
  simp only [rademacherQuadComplexity_def, Fintype.expect_eq_sum_div_card]
  exact (Finset.measurable_sum Finset.univ fun ε _ ↦
    measurable_rademacherQuadSup hφ hT ε).div_const _

/-- Borel measurability of $t \mapsto \widehat{\mathfrak{R}}_{T, p}(\phi, t)$ on $\Omega^m$. -/
theorem measurable_rademacherQuadLpMoment [MeasurableSpace Ω] [Fintype I] {m : ℕ} (p : ℝ)
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) {T : Set (I → ℂ)}
    (hT : Bornology.IsBounded T) :
    Measurable (fun t : Fin m → Ω ↦ rademacherQuadLpMoment p φ T t) := by
  simp only [rademacherQuadLpMoment_def, Fintype.expect_eq_sum_div_card]
  exact (Finset.measurable_sum Finset.univ fun ε _ ↦
    (measurable_rademacherQuadSup hφ hT ε).pow_const p).div_const _

end Definitions

/-! ### 2. $L^1$ Rademacher Symmetrization Theorems -/

section L1Symmetrization

variable {Ω I : Type*}

private lemma sqEvalProfile_le_of_isBounded [MeasurableSpace Ω] [Fintype I] {φ : I → Ω → ℂ}
    {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) {T : Set (I → ℂ)} (hT : Bornology.IsBounded T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ T, ∀ s : Ω, sqEvalProfile φ x s ≤ M := by
  obtain ⟨R, hR⟩ := hT.exists_norm_le
  set R' := max R 0
  refine ⟨((Fintype.card I : ℝ) * R' * K) ^ 2, sq_nonneg _, fun x hxT s ↦ ?_⟩
  have hx : ‖x‖ ≤ R' := (hR x hxT).trans (le_max_left R 0)
  have hsum : ‖∑ j : I, x j * φ j s‖ ≤ (Fintype.card I : ℝ) * R' * K := by
    calc ‖∑ j : I, x j * φ j s‖
        ≤ ∑ j : I, ‖x j * φ j s‖ := norm_sum_le _ _
      _ = ∑ j : I, ‖x j‖ * ‖φ j s‖ := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ ∑ _j : I, R' * K := Finset.sum_le_sum fun j _ ↦
          mul_le_mul ((norm_le_pi_norm x j).trans hx) (hφ.norm_le j s)
            (norm_nonneg _) (le_max_right R 0)
      _ = (Fintype.card I : ℝ) * R' * K := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [sqEvalProfile_def]
  exact pow_le_pow_left₀ (norm_nonneg _) hsum 2

private lemma gramDeviationSup_empiricalSub_eq_empiricalSupDiscrepancy [MeasurableSpace Ω]
    [Fintype I] {μ : Measure Ω} [IsFiniteMeasure μ] {m : ℕ} {φ : I → Ω → ℂ} {K : ℝ}
    (hφ : IsBoundedFunctionSystem φ K) (D : Set (I → ℂ)) (t : Fin m → Ω) :
    gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ) D =
      ProbabilityTheory.empiricalSupDiscrepancy μ (sqEvalProfile φ '' D) t := by
  rw [gramDeviationSup_def, ProbabilityTheory.empiricalSupDiscrepancy_def, Set.image_image]
  congr 1
  refine Set.image_congr fun x _ ↦ ?_
  rw [hermitianQuadForm_empiricalGramMatrix_sub hφ t x,
    ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]

/-- **$L^1$ Rademacher symmetrization** for uniform empirical Gram deviations over any bounded
subset $T \subseteq \mathbb{C}^I$. -/
theorem integral_gramDeviationSup_le_two_mul_rademacher [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K)
    {T : Set (I → ℂ)} (hT : Bornology.IsBounded T) :
    ∫ t : Fin m → Ω, gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ) T
        ∂Measure.pi (fun _ : Fin m ↦ μ) ≤
      2 * ∫ t : Fin m → Ω, rademacherQuadComplexity φ T t ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨D, hDcount, hDT, hDdense⟩ := TopologicalSpace.exists_countable_dense_subset T
    obtain ⟨M, hM, hMbdd⟩ := sqEvalProfile_le_of_isBounded hφ hT
    have hFcount : (sqEvalProfile φ '' D).Countable := hDcount.image _
    have hFmeas : ∀ f ∈ sqEvalProfile φ '' D, Measurable f := by
      rintro _ ⟨x, _, rfl⟩; exact measurable_sqEvalProfile hφ x
    have hFbdd : ∀ f ∈ sqEvalProfile φ '' D, ∀ s : Ω, |f s| ≤ M := by
      rintro _ ⟨x, hxD, rfl⟩ s
      rw [abs_of_nonneg (sqEvalProfile_nonneg φ x s)]
      exact hMbdd x (hDT hxD) s
    have hsym := ProbabilityTheory.integral_empiricalSupDiscrepancy_le_two_mul_of_bdd
      (κ := Fin m) μ hFcount hFmeas hM hFbdd
    rw [ProbabilityTheory.absPopulationRademacherComplexity_def] at hsym
    have hLHS :
        (fun t : Fin m → Ω ↦
          gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ) T) =
          fun t ↦ ProbabilityTheory.empiricalSupDiscrepancy μ (sqEvalProfile φ '' D) t := by
      ext t
      rw [gramDeviationSup_eq_dense _ hT hDT hDdense,
        gramDeviationSup_empiricalSub_eq_empiricalSupDiscrepancy hφ D t]
    have hRHS :
        (fun t : Fin m → Ω ↦ rademacherQuadComplexity φ T t) =
          fun t ↦ ProbabilityTheory.absEmpiricalRademacherComplexity (sqEvalProfile φ '' D) t := by
      ext t
      rw [rademacherQuadComplexity_eq_dense φ hT hDT hDdense t,
        rademacherQuadComplexity_eq_absEmpiricalRademacherComplexity]
    simpa only [hLHS, hRHS] using hsym

/-- **$L^1$ Rademacher symmetrization** specialized to the $s$-sparse empirical Gram deviation on
$D_{s, I}$. -/
theorem integral_sparseGramDeviation_le_two_mul_rademacher [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) (s : ℕ) :
    ∫ t : Fin m → Ω, sparseGramDeviation (samplingMatrix φ t) (populationGramMatrix μ φ) s
        ∂Measure.pi (fun _ : Fin m ↦ μ) ≤
      2 * ∫ t : Fin m → Ω, rademacherQuadComplexity φ (Matrix.complexSparseUnitBall s I) t
        ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  simpa only [sparseGramDeviation_def, ← empiricalGramMatrix_def] using
    integral_gramDeviationSup_le_two_mul_rademacher hm hφ (isBounded_complexSparseUnitBall s)

/-- **$L^1$ Rademacher symmetrization** for the complex $s$-sparse restricted isometry constant
$\delta_s(A(t))$ of a $K$-bounded orthonormal function system. -/
theorem integral_sparseRipConst_le_two_mul_rademacher [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedOrthonormalFunctionSystem μ φ K) (s : ℕ) :
    ∫ t : Fin m → Ω, sparseRipConst (samplingMatrix φ t) s ∂Measure.pi (fun _ : Fin m ↦ μ) ≤
      2 * ∫ t : Fin m → Ω, rademacherQuadComplexity φ (Matrix.complexSparseUnitBall s I) t
        ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  simpa only [sparseRipConst_def, ← populationGramMatrix_eq_one hφ] using
    integral_sparseGramDeviation_le_two_mul_rademacher hm hφ.isBounded s

private lemma real_sqEval_le_of_isBounded [Fintype I] {X : Ω → I → ℝ} {w : I → ℝ}
    (hw : ∀ j : I, ∀ s : Ω, |X s j| ≤ w j) {T : Set (I → ℝ)} (hT : Bornology.IsBounded T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ T, ∀ s : Ω, (∑ j : I, z j * X s j) ^ 2 ≤ M := by
  obtain ⟨R, hR⟩ := hT.exists_norm_le
  set R' := max R 0
  set W : ℝ := ∑ j : I, max (w j) 0
  refine ⟨(R' * W) ^ 2, sq_nonneg _, fun z hzT s ↦ ?_⟩
  have hz : ‖z‖ ≤ R' := (hR z hzT).trans (le_max_left R 0)
  have hsum : |∑ j : I, z j * X s j| ≤ R' * W := by
    calc |∑ j : I, z j * X s j|
        ≤ ∑ j : I, |z j * X s j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : I, |z j| * |X s j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : I, R' * max (w j) 0 := Finset.sum_le_sum fun j _ ↦
          mul_le_mul ((norm_le_pi_norm z j).trans hz) ((hw j s).trans (le_max_left _ _))
            (abs_nonneg _) (le_max_right R 0)
      _ = R' * W := by rw [← Finset.mul_sum]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hsum 2

private lemma continuous_real_integral_sq [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → I → ℝ} (hX : Measurable X) {w : I → ℝ}
    (hw : ∀ j : I, ∀ s : Ω, |X s j| ≤ w j) :
    Continuous (fun z : I → ℝ ↦ ∫ s, (∑ j : I, z j * X s j) ^ 2 ∂μ) := by
  have hint : ∀ j l : I, Integrable (fun s ↦ X s j * X s l) μ := fun j l ↦
    Integrable.of_bound
      (((measurable_pi_apply j).comp hX).mul ((measurable_pi_apply l).comp hX)).aestronglyMeasurable
      (max (w j) 0 * max (w l) 0) (ae_of_all μ fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hw j s).trans (le_max_left _ _)) ((hw l s).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _))
  have heq : (fun z : I → ℝ ↦ ∫ s, (∑ j : I, z j * X s j) ^ 2 ∂μ) =
      fun z : I → ℝ ↦ ∑ j : I, ∑ l : I, (z j * z l) * ∫ s, X s j * X s l ∂μ := by
    ext z
    have hpt : (fun s ↦ (∑ j : I, z j * X s j) ^ 2) =
        fun s ↦ ∑ j : I, ∑ l : I, (z j * z l) * (X s j * X s l) := by
      ext s; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hpt, integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun l _ ↦ (hint j l).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ (hint j l).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  rw [heq]; fun_prop

private lemma real_gramDev_sSup_eq_dense [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Ω → I → ℝ} (hX : Measurable X) {w : I → ℝ}
    (hw : ∀ j : I, ∀ s : Ω, |X s j| ≤ w j) {T D : Set (I → ℝ)} (hT : Bornology.IsBounded T)
    (hDT : D ⊆ T) (hdense : T ⊆ closure D) (t : Fin m → Ω) :
    sSup ((fun z : I → ℝ ↦
      |(m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : I, z j * X (t k) j) ^ 2 -
        ∫ s, (∑ j : I, z j * X s j) ^ 2 ∂μ|) '' T) =
      sSup ((fun z : I → ℝ ↦
        |(m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : I, z j * X (t k) j) ^ 2 -
          ∫ s, (∑ j : I, z j * X s j) ^ 2 ∂μ|) '' D) := by
  obtain ⟨M, hM, hMbdd⟩ := real_sqEval_le_of_isBounded hw hT
  have hcont : Continuous (fun z : I → ℝ ↦
      |(m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : I, z j * X (t k) j) ^ 2 -
        ∫ s, (∑ j : I, z j * X s j) ^ 2 ∂μ|) := by
    have hc1 : Continuous (fun z : I → ℝ ↦
        (m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : I, z j * X (t k) j) ^ 2) := by fun_prop
    exact continuous_abs.comp (hc1.sub (continuous_real_integral_sq hX hw))
  refine sSup_image_eq_dense hcont ⟨2 * M, ?_⟩ hDT hdense
  rintro _ ⟨z, hzT, rfl⟩
  have h1 : |(m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : I, z j * X (t k) j) ^ 2| ≤ M := by
    simpa only [Units.val_one, Int.cast_one, one_mul] using
      abs_inv_card_sum_units_mul_le (fun _ : Fin m ↦ (1 : ℤˣ)) hM fun k ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact hMbdd z hzT (t k)
  have h2 : |∫ s, (∑ j : I, z j * X s j) ^ 2 ∂μ| ≤ M := by
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hint : Integrable (fun s ↦ (∑ j : I, z j * X s j) ^ 2) μ := by
      have hm' : Measurable (fun s ↦ (∑ j : I, z j * X s j) ^ 2) :=
        (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp hX)).pow_const 2
      refine Integrable.of_bound hm'.aestronglyMeasurable M (ae_of_all μ fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hMbdd z hzT s
    exact (integral_mono hint (integrable_const M) fun s ↦ hMbdd z hzT s).trans_eq (by simp)
  linarith [abs_sub ((m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : I, z j * X (t k) j) ^ 2)
    (∫ s, (∑ j : I, z j * X s j) ^ 2 ∂μ)]

private lemma real_absEmpiricalRademacherComplexity_eq_dense [Fintype I] {m : ℕ}
    {X : Ω → I → ℝ} {w : I → ℝ} (hw : ∀ j : I, ∀ s : Ω, |X s j| ≤ w j)
    {T D : Set (I → ℝ)} (hT : Bornology.IsBounded T) (hDT : D ⊆ T) (hdense : T ⊆ closure D)
    (t : Fin m → Ω) :
    ProbabilityTheory.absEmpiricalRademacherComplexity
        ((fun (z : I → ℝ) (s : Ω) ↦ (∑ j : I, z j * X s j) ^ 2) '' T) t =
      ProbabilityTheory.absEmpiricalRademacherComplexity
        ((fun (z : I → ℝ) (s : Ω) ↦ (∑ j : I, z j * X s j) ^ 2) '' D) t := by
  classical
  rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def,
    ProbabilityTheory.absEmpiricalRademacherComplexity_def]
  refine Finset.expect_congr rfl fun ε _ ↦ ?_
  rw [Set.image_image, Set.image_image]
  obtain ⟨M, hM, hMbdd⟩ := real_sqEval_le_of_isBounded hw hT
  have hcont : Continuous (fun z : I → ℝ ↦
      |(Fintype.card (Fin m) : ℝ)⁻¹ *
        ∑ k : Fin m, ((ε k : ℤ) : ℝ) * (∑ j : I, z j * X (t k) j) ^ 2|) := by fun_prop
  refine sSup_image_eq_dense hcont ⟨M, ?_⟩ hDT hdense
  rintro _ ⟨z, hzT, rfl⟩
  simp only [Fintype.card_fin]
  exact abs_inv_card_sum_units_mul_le ε hM fun k ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; exact hMbdd z hzT (t k)

/-- Direct real-valued **$L^1$ Rademacher symmetrization** for measurable random vectors
$X : \Omega \to \mathbb{R}^I$ with coordinatewise envelope $|X_j(s)| \le w_j$ and any bounded
parameter set $T \subseteq \mathbb{R}^I$. -/
theorem integral_real_gramDeviationSup_le_two_mul_rademacher [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {X : Ω → I → ℝ} (hX : Measurable X) {w : I → ℝ} (hw : ∀ j : I, ∀ s : Ω, |X s j| ≤ w j)
    {T : Set (I → ℝ)} (hT : Bornology.IsBounded T) :
    ∫ t : Fin m → Ω,
        sSup ((fun z : I → ℝ ↦
          |(m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : I, z j * X (t k) j) ^ 2 -
            ∫ s, (∑ j : I, z j * X s j) ^ 2 ∂μ|) '' T)
        ∂Measure.pi (fun _ : Fin m ↦ μ) ≤
      2 * ∫ t : Fin m → Ω,
        ProbabilityTheory.absEmpiricalRademacherComplexity
          ((fun (z : I → ℝ) (s : Ω) ↦ (∑ j : I, z j * X s j) ^ 2) '' T) t
        ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨D, hDcount, hDT, hDdense⟩ := TopologicalSpace.exists_countable_dense_subset T
    obtain ⟨M, hM, hMbdd⟩ := real_sqEval_le_of_isBounded hw hT
    let g : (I → ℝ) → Ω → ℝ := fun z s ↦ (∑ j : I, z j * X s j) ^ 2
    have hFcount : (g '' D).Countable := hDcount.image _
    have hFmeas : ∀ f ∈ g '' D, Measurable f := by
      rintro _ ⟨z, _, rfl⟩
      exact (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp hX)).pow_const 2
    have hFbdd : ∀ f ∈ g '' D, ∀ s : Ω, |f s| ≤ M := by
      rintro _ ⟨z, hzD, rfl⟩ s
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hMbdd z (hDT hzD) s
    have hsym := ProbabilityTheory.integral_empiricalSupDiscrepancy_le_two_mul_of_bdd
      (κ := Fin m) μ hFcount hFmeas hM hFbdd
    rw [ProbabilityTheory.absPopulationRademacherComplexity_def] at hsym
    have hLHS :
        (fun t : Fin m → Ω ↦
          sSup ((fun z : I → ℝ ↦
            |(m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : I, z j * X (t k) j) ^ 2 -
              ∫ s, (∑ j : I, z j * X s j) ^ 2 ∂μ|) '' T)) =
          fun t ↦ ProbabilityTheory.empiricalSupDiscrepancy μ (g '' D) t := by
      ext t
      rw [real_gramDev_sSup_eq_dense hX hw hT hDT hDdense t,
        ProbabilityTheory.empiricalSupDiscrepancy_def, Set.image_image]
      congr 1; refine Set.image_congr fun z _ ↦ ?_
      rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
    have hRHS :
        (fun t : Fin m → Ω ↦
          ProbabilityTheory.absEmpiricalRademacherComplexity (g '' T) t) =
          fun t ↦ ProbabilityTheory.absEmpiricalRademacherComplexity (g '' D) t := by
      ext t; exact real_absEmpiricalRademacherComplexity_eq_dense hw hT hDT hDdense t
    simpa only [g, hLHS, hRHS] using hsym

end L1Symmetrization

/-! ### 3. $L^p$ ($p \ge 1$) Rademacher Symmetrization Theorems -/

section LpSymmetrization

variable {Ω I : Type*}

private def coordSwap {α κ : Type*} (ε : κ → ℤˣ) (p : (κ → α) × (κ → α)) :
    (κ → α) × (κ → α) :=
  (fun i ↦ if ε i = 1 then p.fst i else p.snd i,
   fun i ↦ if ε i = 1 then p.snd i else p.fst i)

private lemma measurePreserving_coordSwap {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] (ε : κ → ℤˣ) :
    MeasurePreserving (coordSwap (α := α) ε)
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P))
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α κ
  let f (i : κ) : α × α → α × α := if ε i = 1 then id else Prod.swap
  have mp_f : ∀ i : κ, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : ε i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α κ (fun _ ↦ P) (fun _ ↦ P)
  rw [← show (e1 ∘ (fun (z : κ → α × α) i ↦ f i (z i)) ∘ e1.symm) = coordSwap ε by
    ext p i <;> by_cases h : ε i = 1 <;> simp [e1, f, coordSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma add_rpow_le_two_rpow_sub_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hmid := (convexOn_rpow hp).2 ha hb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hlhs : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ p = (a + b) ^ p / 2 ^ p := by
    rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
      Real.div_rpow (add_nonneg ha hb) zero_le_two]
  rw [hlhs] at hmid
  have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two p)).mp hmid
  calc (a + b) ^ p
      ≤ ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) * 2 ^ p := hmul
    _ = 2 ^ p * (2 : ℝ)⁻¹ * (a ^ p + b ^ p) := by ring
    _ = 2 ^ (p - 1) * (a ^ p + b ^ p) := by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one, div_eq_mul_inv]

private lemma measurable_sup' {β ι : Type*} [MeasurableSpace β] (S : Finset ι) (hS : S.Nonempty)
    (g : ι → β → ℝ) (hg : ∀ i ∈ S, Measurable (g i)) :
    Measurable (fun a ↦ S.sup' hS (g · a)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hg i (Finset.mem_singleton_self i)
  | cons i s _ hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hg i (Finset.mem_cons_self i s)).max
      (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma integrable_sup'_of_bounded {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] (S : Finset ι) (hS : S.Nonempty) (g : ι → α → ℝ)
    (hg : ∀ i ∈ S, Measurable (g i)) {C : ℝ} (hC : ∀ i ∈ S, ∀ a : α, |g i a| ≤ C) :
    Integrable (fun a ↦ S.sup' hS (g · a)) ν := by
  refine Integrable.of_bound (measurable_sup' S hS g hg).aestronglyMeasurable (max C 0)
    (ae_of_all ν fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have ⟨i₀, hi₀⟩ := hS
  exact ⟨(by linarith [abs_le.mp (hC i₀ hi₀ a), le_max_left C 0] : -(max C 0) ≤ g i₀ a).trans
      (Finset.le_sup' (g · a) hi₀),
    (Finset.sup'_le_iff hS _).mpr fun i hi ↦
      (le_abs_self _).trans ((hC i hi a).trans (le_max_left C 0))⟩

private lemma integrable_rpow_of_bounded {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) {p C : ℝ} (hp : 0 ≤ p)
    (hnn : ∀ a, 0 ≤ f a) (hC : ∀ a, f a ≤ C) :
    Integrable (fun a ↦ (f a) ^ p) ν :=
  Integrable.of_bound (hf.pow_const p).aestronglyMeasurable (C ^ p) (ae_of_all ν fun a ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hnn a) p)]
    exact Real.rpow_le_rpow (hnn a) (hC a) hp)

private def finsetDiffSup {Ω : Type*} (m : ℕ) (ℱ : Finset (Ω → ℝ)) (hℱ : ℱ.Nonempty)
    (q : (Fin m → Ω) × (Fin m → Ω)) : ℝ :=
  ℱ.sup' hℱ fun f ↦ |empiricalExpectation q.fst f - empiricalExpectation q.snd f|

private def finsetRadSup {Ω : Type*} (m : ℕ) (ℱ : Finset (Ω → ℝ)) (hℱ : ℱ.Nonempty)
    (ε : Fin m → ℤˣ) (t : Fin m → Ω) : ℝ :=
  ℱ.sup' hℱ fun f ↦ |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * f (t k)|

private lemma finsetDiffSup_nonneg {Ω : Type*} (m : ℕ) (ℱ : Finset (Ω → ℝ)) (hℱ : ℱ.Nonempty)
    (q : (Fin m → Ω) × (Fin m → Ω)) : 0 ≤ finsetDiffSup m ℱ hℱ q := by
  rw [finsetDiffSup, Finset.sup'_eq_csSup_image]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

private lemma finsetRadSup_nonneg {Ω : Type*} (m : ℕ) (ℱ : Finset (Ω → ℝ)) (hℱ : ℱ.Nonempty)
    (ε : Fin m → ℤˣ) (t : Fin m → Ω) : 0 ≤ finsetRadSup m ℱ hℱ ε t := by
  rw [finsetRadSup, Finset.sup'_eq_csSup_image]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

private lemma measurable_finsetDiffSup [MeasurableSpace Ω] (m : ℕ) (ℱ : Finset (Ω → ℝ))
    (hℱ : ℱ.Nonempty) (hm_f : ∀ f ∈ ℱ, Measurable f) :
    Measurable (finsetDiffSup m ℱ hℱ) :=
  measurable_sup' ℱ hℱ _ fun f hf ↦ continuous_abs.measurable.comp
    (((measurable_empiricalExpectation (hm_f f hf)).comp measurable_fst).sub
      ((measurable_empiricalExpectation (hm_f f hf)).comp measurable_snd))

private lemma measurable_finsetRadSup [MeasurableSpace Ω] (m : ℕ) (ℱ : Finset (Ω → ℝ))
    (hℱ : ℱ.Nonempty) (hm_f : ∀ f ∈ ℱ, Measurable f) (ε : Fin m → ℤˣ) :
    Measurable (finsetRadSup m ℱ hℱ ε) :=
  measurable_sup' ℱ hℱ _ fun f hf ↦ continuous_abs.measurable.comp (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((hm_f f hf).comp (measurable_pi_apply k))))

private lemma finsetDiffSup_le {Ω : Type*} {m : ℕ} (hm : 0 < m) (ℱ : Finset (Ω → ℝ))
    (hℱ : ℱ.Nonempty) {M₀ : ℝ} (hMbdd : ∀ f ∈ ℱ, ∀ s : Ω, |f s| ≤ M₀)
    (q : (Fin m → Ω) × (Fin m → Ω)) : finsetDiffSup m ℱ hℱ q ≤ 2 * M₀ := by
  refine (Finset.sup'_le_iff hℱ _).mpr fun f hf ↦ ?_
  have hemp_le : ∀ u : Fin m → Ω, |empiricalExpectation u f| ≤ M₀ := fun u ↦ by
    have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hMbdd f hf (u ⟨0, hm⟩))
    simpa only [empiricalExpectation_def, Fintype.card_fin, Units.val_one, Int.cast_one, one_mul]
      using abs_inv_card_sum_units_mul_le (fun _ : Fin m ↦ (1 : ℤˣ)) hM₀ fun k ↦ hMbdd f hf (u k)
  linarith [abs_sub (empiricalExpectation q.fst f) (empiricalExpectation q.snd f),
    hemp_le q.fst, hemp_le q.snd]

private lemma finsetRadSup_le {Ω : Type*} {m : ℕ} (hm : 0 < m) (ℱ : Finset (Ω → ℝ))
    (hℱ : ℱ.Nonempty) {M₀ : ℝ} (hMbdd : ∀ f ∈ ℱ, ∀ s : Ω, |f s| ≤ M₀)
    (ε : Fin m → ℤˣ) (t : Fin m → Ω) : finsetRadSup m ℱ hℱ ε t ≤ M₀ :=
  (Finset.sup'_le_iff hℱ _).mpr fun f hf ↦ abs_inv_card_sum_units_mul_le ε
    ((abs_nonneg _).trans (hMbdd f hf (t ⟨0, hm⟩))) fun k ↦ hMbdd f hf (t k)

private lemma rpow_empDisc_le_integral_diffSup [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 ≤ p)
    {ℱ : Finset (Ω → ℝ)} (hℱ : ℱ.Nonempty) (hm_f : ∀ f ∈ ℱ, Measurable f)
    {M₀ : ℝ} (hMbdd : ∀ f ∈ ℱ, ∀ s : Ω, |f s| ≤ M₀)
    (hint_f : ∀ f ∈ ℱ, Integrable f μ) (t : Fin m → Ω) :
    (ProbabilityTheory.empiricalSupDiscrepancy μ (ℱ : Set (Ω → ℝ)) t) ^ p ≤
      ∫ t' : Fin m → Ω, (finsetDiffSup m ℱ hℱ (t, t')) ^ p ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let ν : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m ↦ μ)
  have hp0 : 0 ≤ p := by linarith
  have hslice_meas : Measurable (fun t' ↦ finsetDiffSup m ℱ hℱ (t, t')) :=
    (measurable_finsetDiffSup m ℱ hℱ hm_f).comp (measurable_const.prodMk measurable_id)
  have hslice_int : Integrable (fun t' ↦ finsetDiffSup m ℱ hℱ (t, t')) ν :=
    Integrable.of_bound hslice_meas.aestronglyMeasurable (2 * M₀) (ae_of_all ν fun t' ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (finsetDiffSup_nonneg m ℱ hℱ (t, t'))]
      exact finsetDiffSup_le hm ℱ hℱ hMbdd (t, t'))
  have hslice_rpow_int : Integrable (fun t' ↦ (finsetDiffSup m ℱ hℱ (t, t')) ^ p) ν :=
    integrable_rpow_of_bounded hslice_meas hp0 (fun t' ↦ finsetDiffSup_nonneg m ℱ hℱ (t, t'))
      (fun t' ↦ finsetDiffSup_le hm ℱ hℱ hMbdd (t, t'))
  have hpt_sup :
      ProbabilityTheory.empiricalSupDiscrepancy μ (ℱ : Set (Ω → ℝ)) t ≤
        ∫ t' : Fin m → Ω, finsetDiffSup m ℱ hℱ (t, t') ∂ν := by
    rw [ProbabilityTheory.empiricalSupDiscrepancy_coe_finset_eq_sup' μ hℱ]
    refine (Finset.sup'_le_iff hℱ _).mpr fun f hf ↦ ?_
    have hemp_pi : Integrable (fun t' : Fin m → Ω ↦ empiricalExpectation t' f) ν :=
      integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
        (fun i ↦ (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq) (hint_f f hf)
    have hconst_int : Integrable (fun _ : Fin m → Ω ↦ empiricalExpectation t f) ν :=
      integrable_const _
    have hexp :
        empiricalExpectation t f - ∫ s, f s ∂μ =
          ∫ t' : Fin m → Ω, (empiricalExpectation t f - empiricalExpectation t' f) ∂ν := by
      rw [integral_sub hconst_int hemp_pi, integral_const, probReal_univ, one_smul,
        ProbabilityTheory.integral_empiricalExpectation_pi (κ := Fin m) (hint_f f hf)]
    rw [hexp]
    exact abs_integral_le_integral_abs.trans
      (integral_mono (hconst_int.sub hemp_pi).abs hslice_int fun t' ↦
        Finset.le_sup' (fun g ↦ |empiricalExpectation t g - empiricalExpectation t' g|) hf)
  have h1 := Real.rpow_le_rpow (ProbabilityTheory.empiricalSupDiscrepancy_nonneg μ _ t) hpt_sup hp0
  have h2 := (convexOn_rpow hp).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0) isClosed_Ici
    (ae_of_all ν fun t' ↦ finsetDiffSup_nonneg m ℱ hℱ (t, t')) hslice_int hslice_rpow_int
  exact h1.trans h2

private lemma integral_diffSup_rpow_le_rademacher [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 ≤ p)
    {ℱ : Finset (Ω → ℝ)} (hℱ : ℱ.Nonempty) (hm_f : ∀ f ∈ ℱ, Measurable f)
    {M₀ : ℝ} (hMbdd : ∀ f ∈ ℱ, ∀ s : Ω, |f s| ≤ M₀) (ε : Fin m → ℤˣ) :
    ∫ q : (Fin m → Ω) × (Fin m → Ω), (finsetDiffSup m ℱ hℱ q) ^ p
        ∂((Measure.pi (fun _ : Fin m ↦ μ)).prod (Measure.pi (fun _ : Fin m ↦ μ))) ≤
      2 ^ p * ∫ t : Fin m → Ω, (finsetRadSup m ℱ hℱ ε t) ^ p ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  let ν : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m ↦ μ)
  have hp0 : 0 ≤ p := by linarith
  have hdiff_meas := measurable_finsetDiffSup m ℱ hℱ hm_f
  have hdiff_rpow_int : Integrable (fun q ↦ (finsetDiffSup m ℱ hℱ q) ^ p) (ν.prod ν) :=
    integrable_rpow_of_bounded hdiff_meas hp0
      (finsetDiffSup_nonneg m ℱ hℱ) (finsetDiffSup_le hm ℱ hℱ hMbdd)
  have hrad_int : Integrable (fun t : Fin m → Ω ↦ (finsetRadSup m ℱ hℱ ε t) ^ p) ν :=
    integrable_rpow_of_bounded (measurable_finsetRadSup m ℱ hℱ hm_f ε) hp0
      (finsetRadSup_nonneg m ℱ hℱ ε) (finsetRadSup_le hm ℱ hℱ hMbdd ε)
  have hmp := measurePreserving_coordSwap μ ε
  have heq_map :
      ∫ q : (Fin m → Ω) × (Fin m → Ω), (finsetDiffSup m ℱ hℱ q) ^ p ∂(ν.prod ν) =
        ∫ q : (Fin m → Ω) × (Fin m → Ω),
          (finsetDiffSup m ℱ hℱ (coordSwap ε q)) ^ p ∂(ν.prod ν) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable (hdiff_meas.pow_const p).aestronglyMeasurable
  have hcomp1 := hrad_int.comp_fst ν
  have hcomp2 := hrad_int.comp_snd ν
  have hpt : ∀ q : (Fin m → Ω) × (Fin m → Ω),
      (finsetDiffSup m ℱ hℱ (coordSwap ε q)) ^ p ≤
        2 ^ (p - 1) *
          ((finsetRadSup m ℱ hℱ ε q.fst) ^ p + (finsetRadSup m ℱ hℱ ε q.snd) ^ p) := by
    intro q
    have hlin : finsetDiffSup m ℱ hℱ (coordSwap ε q) ≤
        finsetRadSup m ℱ hℱ ε q.fst + finsetRadSup m ℱ hℱ ε q.snd := by
      refine (Finset.sup'_le_iff hℱ _).mpr fun f hf ↦ ?_
      have hdecomp :
          empiricalExpectation (coordSwap ε q).fst f -
              empiricalExpectation (coordSwap ε q).snd f =
            ((m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * f (q.fst k)) -
              ((m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * f (q.snd k)) := by
        simp only [empiricalExpectation_def, Fintype.card_fin, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases Int.units_eq_one_or (ε k) with hk | hk <;> simp [coordSwap, hk]
      rw [hdecomp]
      exact (abs_sub _ _).trans (add_le_add
        (Finset.le_sup' (fun g ↦ |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * g (q.fst k)|) hf)
        (Finset.le_sup' (fun g ↦ |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * g (q.snd k)|) hf))
    exact (Real.rpow_le_rpow (finsetDiffSup_nonneg m ℱ hℱ _) hlin hp0).trans
      (add_rpow_le_two_rpow_sub_one (finsetRadSup_nonneg m ℱ hℱ ε q.fst)
        (finsetRadSup_nonneg m ℱ hℱ ε q.snd) hp)
  rw [heq_map]
  calc ∫ q : (Fin m → Ω) × (Fin m → Ω), (finsetDiffSup m ℱ hℱ (coordSwap ε q)) ^ p ∂(ν.prod ν)
      ≤ ∫ q : (Fin m → Ω) × (Fin m → Ω),
          2 ^ (p - 1) *
            ((finsetRadSup m ℱ hℱ ε q.fst) ^ p +
              (finsetRadSup m ℱ hℱ ε q.snd) ^ p) ∂(ν.prod ν) := by
        refine integral_mono ?_ ((hcomp1.add hcomp2).const_mul _) hpt
        exact (integrable_map_measure (hdiff_meas.pow_const p).aestronglyMeasurable
          hmp.measurable.aemeasurable).mp (by rwa [hmp.map_eq])
    _ = 2 ^ (p - 1) * (2 * ∫ t : Fin m → Ω, (finsetRadSup m ℱ hℱ ε t) ^ p ∂ν) := by
        rw [integral_const_mul, integral_add hcomp1 hcomp2,
          integral_prod _ hcomp1, integral_prod_symm _ hcomp2]
        simp [two_mul]
    _ = 2 ^ p * ∫ t : Fin m → Ω, (finsetRadSup m ℱ hℱ ε t) ^ p ∂ν := by
        rw [← mul_assoc, mul_comm (2 ^ (p - 1)) 2,
          show (2 : ℝ) * 2 ^ (p - 1) = (2 : ℝ) ^ (1 : ℝ) * 2 ^ (p - 1) by simp,
          ← Real.rpow_add zero_lt_two]
        congr 2; ring

/-- **$L^p$ ($p \ge 1$) Rademacher symmetrization** for nonempty finite uniformly bounded
measurable function classes. -/
theorem integral_rpow_empiricalSupDiscrepancy_finset_le [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 ≤ p)
    {ℱ : Finset (Ω → ℝ)} (hℱ : ℱ.Nonempty) (hm_f : ∀ f ∈ ℱ, Measurable f)
    {M : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ s : Ω, |f s| ≤ M) :
    ∫ t : Fin m → Ω,
        (ProbabilityTheory.empiricalSupDiscrepancy μ (ℱ : Set (Ω → ℝ)) t) ^ p
        ∂Measure.pi (fun _ : Fin m ↦ μ) ≤
      2 ^ p * ∫ t : Fin m → Ω,
        (𝔼 ε : Fin m → ℤˣ,
          (sSup ((fun f : Ω → ℝ ↦
            |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * f (t k)|) ''
              (ℱ : Set (Ω → ℝ)))) ^ p)
        ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let ν : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m ↦ μ)
  let M₀ : ℝ := max M 0
  have hp0 : 0 ≤ p := by linarith
  have hMbdd : ∀ f ∈ ℱ, ∀ s : Ω, |f s| ≤ M₀ := fun f hf s ↦ (hbdd f hf s).trans (le_max_left M 0)
  have hint_f : ∀ f ∈ ℱ, Integrable f μ := fun f hf ↦
    Integrable.of_bound (hm_f f hf).aestronglyMeasurable M₀
      (ae_of_all μ fun s ↦ (Real.norm_eq_abs _).trans_le (hMbdd f hf s))
  have hdiff_rpow_int : Integrable (fun q ↦ (finsetDiffSup m ℱ hℱ q) ^ p) (ν.prod ν) :=
    integrable_rpow_of_bounded (measurable_finsetDiffSup m ℱ hℱ hm_f) hp0
      (finsetDiffSup_nonneg m ℱ hℱ) (finsetDiffSup_le hm ℱ hℱ hMbdd)
  have hLHS_int : Integrable
      (fun t : Fin m → Ω ↦
        (ProbabilityTheory.empiricalSupDiscrepancy μ (ℱ : Set (Ω → ℝ)) t) ^ p) ν :=
    integrable_rpow_of_bounded
      (ProbabilityTheory.measurable_empiricalSupDiscrepancy (κ := Fin m) μ
        ℱ.finite_toSet.countable hm_f)
      hp0 (ProbabilityTheory.empiricalSupDiscrepancy_nonneg μ (ℱ : Set (Ω → ℝ))) fun t ↦
        ProbabilityTheory.empiricalSupDiscrepancy_le_of_osc μ hint_f (B := 2 * M₀)
          (by positivity)
          (fun f hf a b ↦ by linarith [abs_sub (f a) (f b), hMbdd f hf a, hMbdd f hf b]) t
  have hdesym :
      ∫ t : Fin m → Ω,
          (ProbabilityTheory.empiricalSupDiscrepancy μ (ℱ : Set (Ω → ℝ)) t) ^ p ∂ν ≤
        ∫ q : (Fin m → Ω) × (Fin m → Ω), (finsetDiffSup m ℱ hℱ q) ^ p ∂(ν.prod ν) :=
    (integral_mono hLHS_int hdiff_rpow_int.integral_prod_left fun t ↦
      rpow_empDisc_le_integral_diffSup hm hp hℱ hm_f hMbdd hint_f t).trans_eq
      (integral_prod (fun q ↦ (finsetDiffSup m ℱ hℱ q) ^ p) hdiff_rpow_int).symm
  have havg := Finset.le_expect Finset.univ_nonempty fun ε (_ : ε ∈ Finset.univ) ↦
    integral_diffSup_rpow_le_rademacher (μ := μ) hm hp hℱ hm_f hMbdd ε
  have hrad_int : ∀ ε, Integrable (fun t : Fin m → Ω ↦ (finsetRadSup m ℱ hℱ ε t) ^ p) ν :=
    fun ε ↦ integrable_rpow_of_bounded (measurable_finsetRadSup m ℱ hℱ hm_f ε) hp0
      (finsetRadSup_nonneg m ℱ hℱ ε) (finsetRadSup_le hm ℱ hℱ hMbdd ε)
  have hexp_eq :
      (𝔼 ε : Fin m → ℤˣ, 2 ^ p * ∫ t : Fin m → Ω, (finsetRadSup m ℱ hℱ ε t) ^ p ∂ν) =
        2 ^ p * ∫ t : Fin m → Ω,
          (𝔼 ε : Fin m → ℤˣ,
            (sSup ((fun f : Ω → ℝ ↦
              |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * f (t k)|) ''
                (ℱ : Set (Ω → ℝ)))) ^ p) ∂ν := by
    rw [← Finset.mul_expect, Fintype.expect_eq_sum_div_card,
      ← integral_finsetSum Finset.univ fun ε _ ↦ hrad_int ε, ← integral_div]
    congr 1; refine integral_congr_ae (ae_of_all ν fun t ↦ ?_)
    dsimp only
    rw [Fintype.expect_eq_sum_div_card]; congr 1
    exact Finset.sum_congr rfl fun ε _ ↦ by rw [finsetRadSup, Finset.sup'_eq_csSup_image]
  exact hdesym.trans (havg.trans_eq hexp_eq)

private lemma rademacherQuadSup_mono [Fintype I] {m : ℕ} (φ : I → Ω → ℂ)
    {T₁ T₂ : Set (I → ℂ)} (hsub : T₁ ⊆ T₂) (hne : T₁.Nonempty) (hT₂ : Bornology.IsBounded T₂)
    (t : Fin m → Ω) (ε : Fin m → ℤˣ) :
    rademacherQuadSup φ T₁ t ε ≤ rademacherQuadSup φ T₂ t ε :=
  csSup_le_csSup (bddAbove_rademacherQuadSup_image φ hT₂ t ε) (hne.image _) (image_mono hsub)

private lemma rademacherQuadSup_le_of_isBounded [MeasurableSpace Ω] [Fintype I] {m : ℕ}
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) {T : Set (I → ℂ)}
    (hT : Bornology.IsBounded T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : Fin m → Ω, ∀ ε : Fin m → ℤˣ, rademacherQuadSup φ T t ε ≤ M := by
  obtain ⟨M, hM, hMbdd⟩ := sqEvalProfile_le_of_isBounded hφ hT
  refine ⟨M, hM, fun t ε ↦ ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp [hM]
  · refine csSup_le (hTne.image _) ?_
    rintro _ ⟨x, hxT, rfl⟩
    exact abs_inv_card_sum_units_mul_le ε hM fun k ↦ by
      rw [abs_of_nonneg (sqEvalProfile_nonneg φ x (t k))]; exact hMbdd x hxT (t k)

private lemma tendsto_sup'_range_nat {ι : Type*} (u : ℕ → ι) (ψ : ι → ℝ)
    (hbdd : BddAbove (range fun k ↦ ψ (u k))) :
    Tendsto (fun n : ℕ ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ ψ (u k))
      atTop (𝓝 (sSup (range fun k ↦ ψ (u k)))) :=
  tendsto_atTop_isLUB (fun _ _ hmn ↦ Finset.sup'_mono (fun k ↦ ψ (u k))
    (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one)
    ⟨by rintro _ ⟨n, rfl⟩; exact (Finset.sup'_le_iff _ _).mpr fun k _ ↦ le_csSup hbdd ⟨k, rfl⟩,
     fun _ hb ↦ csSup_le (range_nonempty _) fun _ ⟨k, h⟩ ↦ h ▸ (Finset.le_sup' (fun m ↦ ψ (u m))
       (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hb ⟨k, rfl⟩)⟩

private lemma integrable_rademacherQuadLpMoment_of_le [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) {T : Set (I → ℂ)}
    (hT : Bornology.IsBounded T) {M_rad : ℝ}
    (hM_rad : ∀ t : Fin m → Ω, ∀ ε : Fin m → ℤˣ, rademacherQuadSup φ T t ε ≤ M_rad) :
    Integrable (fun t : Fin m → Ω ↦ rademacherQuadLpMoment p φ T t)
      (Measure.pi fun _ : Fin m ↦ μ) := by
  refine Integrable.of_bound (measurable_rademacherQuadLpMoment p hφ hT).aestronglyMeasurable
    (M_rad ^ p) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rademacherQuadLpMoment_nonneg p φ T t)]
  exact (Finset.expect_le_expect fun ε (_ : ε ∈ Finset.univ) ↦
    Real.rpow_le_rpow (rademacherQuadSup_nonneg φ T t ε) (hM_rad t ε) hp).trans_eq
    (Finset.expect_const Finset.univ_nonempty _)

/-- **$L^p$ ($p \ge 1$) Rademacher symmetrization** for uniform empirical Gram deviations over any
bounded subset $T \subseteq \mathbb{C}^I$. -/
theorem integral_rpow_gramDeviationSup_le_two_rpow_mul_rademacher [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 ≤ p)
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K)
    {T : Set (I → ℂ)} (hT : Bornology.IsBounded T) :
    ∫ t : Fin m → Ω,
        (gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ) T) ^ p
        ∂Measure.pi (fun _ : Fin m ↦ μ) ≤
      2 ^ p * ∫ t : Fin m → Ω, rademacherQuadLpMoment p φ T t
        ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hpne : p ≠ 0 := by linarith
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp [Real.zero_rpow hpne, rademacherQuadLpMoment_empty hpne]
  · have hp0 : 0 ≤ p := by linarith
    obtain ⟨D, hDcount, hDT, hDdense⟩ := TopologicalSpace.exists_countable_dense_subset T
    have hDne : D.Nonempty := by
      by_contra hDe; rw [Set.not_nonempty_iff_eq_empty] at hDe; subst hDe
      exact hTne.ne_empty (Set.eq_empty_of_subset_empty (hDdense.trans (by simp)))
    obtain ⟨u, hu⟩ := hDcount.exists_eq_range hDne
    obtain ⟨M, _, hMbdd⟩ := sqEvalProfile_le_of_isBounded hφ hT
    obtain ⟨M_rad, _, hM_rad_bdd⟩ := rademacherQuadSup_le_of_isBounded (m := m) hφ hT
    let ν : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m ↦ μ)
    let U (n : ℕ) : Finset (I → ℂ) := (Finset.range (n + 1)).image u
    let ℱ (n : ℕ) : Finset (Ω → ℝ) := (U n).image (sqEvalProfile φ)
    have hUn_ne : ∀ n, (U n : Set (I → ℂ)).Nonempty := fun n ↦
      Finset.coe_nonempty.mpr (Finset.Nonempty.image Finset.nonempty_range_add_one u)
    have hUn_sub : ∀ n, (U n : Set (I → ℂ)) ⊆ T := fun n x hx ↦ by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); subst hk
      exact hDT (hu ▸ mem_range_self k)
    have hFn_ne : ∀ n, (ℱ n).Nonempty := fun n ↦
      Finset.Nonempty.image (Finset.Nonempty.image Finset.nonempty_range_add_one u) _
    have hFn_meas : ∀ n, ∀ f ∈ ℱ n, Measurable f := fun n f hf ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf; exact measurable_sqEvalProfile hφ x
    have hFn_bdd : ∀ n, ∀ f ∈ ℱ n, ∀ s : Ω, |f s| ≤ M := fun n f hf s ↦ by
      obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hf
      rw [abs_of_nonneg (sqEvalProfile_nonneg φ x s)]; exact hMbdd x (hUn_sub n hxU) s
    have hrad_int := integrable_rademacherQuadLpMoment_of_le (μ := μ) hp0 hφ hT hM_rad_bdd
    have hstep : ∀ n : ℕ,
        ∫ t : Fin m → Ω,
            (gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ)
              (U n : Set (I → ℂ))) ^ p ∂ν ≤
          2 ^ p * ∫ t : Fin m → Ω, rademacherQuadLpMoment p φ T t ∂ν := by
      intro n
      have hfin := integral_rpow_empiricalSupDiscrepancy_finset_le (μ := μ) hm hp (hFn_ne n)
        (hFn_meas n) (hFn_bdd n)
      have hcoe : (ℱ n : Set (Ω → ℝ)) = sqEvalProfile φ '' (U n : Set (I → ℂ)) := Finset.coe_image
      have hLHS_n :
          (fun t : Fin m → Ω ↦
            (ProbabilityTheory.empiricalSupDiscrepancy μ (ℱ n : Set (Ω → ℝ)) t) ^ p) =
            fun t ↦ (gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ)
              (U n : Set (I → ℂ))) ^ p :=
        funext fun t ↦ by rw [hcoe, gramDeviationSup_empiricalSub_eq_empiricalSupDiscrepancy hφ _ t]
      have hRHS_n :
          (fun t : Fin m → Ω ↦
            𝔼 ε : Fin m → ℤˣ,
              (sSup ((fun f : Ω → ℝ ↦ |(m : ℝ)⁻¹ * ∑ k : Fin m, ((ε k : ℤ) : ℝ) * f (t k)|) ''
                (ℱ n : Set (Ω → ℝ)))) ^ p) =
            fun t ↦ rademacherQuadLpMoment p φ (U n : Set (I → ℂ)) t :=
        funext fun t ↦ by
          rw [rademacherQuadLpMoment_def]
          exact Finset.expect_congr rfl fun ε _ ↦ by
            rw [hcoe, rademacherQuadSup_def, Set.image_image]
      rw [hLHS_n, hRHS_n] at hfin
      have hrad_n_int := integrable_rademacherQuadLpMoment_of_le (μ := μ) hp0 hφ
        (U n).finite_toSet.isBounded fun t ε ↦
          (rademacherQuadSup_mono φ (hUn_sub n) (hUn_ne n) hT t ε).trans (hM_rad_bdd t ε)
      have hmono :
          ∫ t : Fin m → Ω, rademacherQuadLpMoment p φ (U n : Set (I → ℂ)) t ∂ν ≤
            ∫ t : Fin m → Ω, rademacherQuadLpMoment p φ T t ∂ν :=
        integral_mono hrad_n_int hrad_int fun t ↦ Finset.expect_le_expect fun ε _ ↦
          Real.rpow_le_rpow (rademacherQuadSup_nonneg φ _ t ε)
            (rademacherQuadSup_mono φ (hUn_sub n) (hUn_ne n) hT t ε) hp0
      exact hfin.trans (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg zero_le_two p))
    have htend :
        Tendsto
          (fun n : ℕ ↦
            ∫ t : Fin m → Ω,
              (gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ)
                (U n : Set (I → ℂ))) ^ p ∂ν)
          atTop
          (𝓝 (∫ t : Fin m → Ω,
            (gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ) T) ^ p ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ p)
        (fun n ↦
          ((measurable_gramDeviationSup hφ _ (U n).finite_toSet.isBounded).pow_const
            p).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all ν fun t ↦ ?_) (ae_of_all ν fun t ↦ ?_)
      · have hg_nn := gramDeviationSup_nonneg
          (empiricalGramMatrix φ t - populationGramMatrix μ φ) (U n).finite_toSet.isBounded
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hg_nn p)]
        have hg_le : gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ)
            (U n : Set (I → ℂ)) ≤ 2 * M := by
          rw [show gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ)
                (U n : Set (I → ℂ)) =
              ProbabilityTheory.empiricalSupDiscrepancy μ (ℱ n : Set (Ω → ℝ)) t from by
            rw [show (ℱ n : Set (Ω → ℝ)) = sqEvalProfile φ '' (U n : Set (I → ℂ)) from
              Finset.coe_image, gramDeviationSup_empiricalSub_eq_empiricalSupDiscrepancy hφ _ t]]
          exact ProbabilityTheory.empiricalSupDiscrepancy_le_of_osc μ
            (fun f hf ↦ Integrable.of_bound (hFn_meas n f hf).aestronglyMeasurable M
              (ae_of_all μ fun s ↦ (Real.norm_eq_abs _).trans_le (hFn_bdd n f hf s)))
            (B := 2 * M) (by positivity)
            (fun f hf a b ↦ by linarith [abs_sub (f a) (f b), hFn_bdd n f hf a, hFn_bdd n f hf b])
            t
        exact Real.rpow_le_rpow hg_nn hg_le hp0
      · have hdisc :
            Tendsto
              (fun n : ℕ ↦ gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ)
                (U n : Set (I → ℂ)))
              atTop
              (𝓝 (gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ) T)) := by
          rw [gramDeviationSup_eq_dense _ hT hDT hDdense, gramDeviationSup_def, hu, ← range_comp]
          have heq :
              (fun n : ℕ ↦ gramDeviationSup (empiricalGramMatrix φ t - populationGramMatrix μ φ)
                (U n : Set (I → ℂ))) =
                fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
                  |hermitianQuadForm (empiricalGramMatrix φ t - populationGramMatrix μ φ)
                    (u k)| := by
            ext n
            rw [gramDeviationSup_def, Finset.coe_image, ← Set.image_comp,
              Finset.sup'_eq_csSup_image]
            rfl
          rw [heq]
          refine tendsto_sup'_range_nat u
            (fun x ↦ |hermitianQuadForm (empiricalGramMatrix φ t - populationGramMatrix μ φ) x|)
            ((bddAbove_abs_hermitianQuadForm_image
              (empiricalGramMatrix φ t - populationGramMatrix μ φ) hT).mono ?_)
          rintro _ ⟨k, rfl⟩
          exact ⟨u k, hDT (hu ▸ mem_range_self k), rfl⟩
        exact hdisc.rpow_const (Or.inr hp0)
    exact le_of_tendsto htend (Eventually.of_forall hstep)

/-- **$L^p$ ($p \ge 1$) Rademacher symmetrization** for the complex $s$-sparse restricted isometry
constant $\delta_s(A(t))$ of a $K$-bounded orthonormal function system. -/
theorem integral_rpow_sparseRipConst_le [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 ≤ p)
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedOrthonormalFunctionSystem μ φ K) (s : ℕ) :
    ∫ t : Fin m → Ω, (sparseRipConst (samplingMatrix φ t) s) ^ p
        ∂Measure.pi (fun _ : Fin m ↦ μ) ≤
      2 ^ p * ∫ t : Fin m → Ω,
        rademacherQuadLpMoment p φ (Matrix.complexSparseUnitBall s I) t
        ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  simpa only [sparseRipConst_def, sparseGramDeviation_def, ← empiricalGramMatrix_def,
    ← populationGramMatrix_eq_one hφ] using
    integral_rpow_gramDeviationSup_le_two_rpow_mul_rademacher hm hp hφ.isBounded
      (isBounded_complexSparseUnitBall s)

end LpSymmetrization

/-! ### 4. Conditional Sub-Gaussian Increments in the Empirical $\ell_\infty$ Seminorm -/

section SubgaussianIncrements

variable {Ω I : Type*}

/-- **Conditional sub-Gaussian increment MGF bound** (Rudelson--Vershynin 2008, Lemma 3.6;
Foucart--Rauhut 2013, Lemma 12.25): conditioned on samples $t : \mathrm{Fin}\, m \to \Omega$, for
any $x, y \in \mathbb{C}^I$ with $\|A(t) x\|_2 \le \beta$ and $\|A(t) y\|_2 \le \beta$,
$\mathbb{E}_\varepsilon[\exp(\lambda (Z_{t, x}(\varepsilon) - Z_{t, y}(\varepsilon)))]
\le \exp(2 \lambda^2 \beta^2 \|B(t)(x - y)\|_\infty^2)$. -/
theorem rademacherQuadProcess_subgaussian_mgf [Fintype I] {m : ℕ}
    (φ : I → Ω → ℂ) (t : Fin m → Ω) {β : ℝ} (hβ : 0 ≤ β) {x y : I → ℂ}
    (hx : ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec x)‖ ≤ β)
    (hy : ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec y)‖ ≤ β) (lam : ℝ) :
    𝔼 ε : Fin m → ℤˣ,
        Real.exp (lam * (rademacherQuadProcess φ t x ε - rademacherQuadProcess φ t y ε)) ≤
      Real.exp (2 * lam ^ 2 * β ^ 2 * Matrix.rowMaxSeminorm (evalMatrix φ t) (x - y) ^ 2) := by
  have hproc : ∀ (z : I → ℂ) (ε : Fin m → ℤˣ), rademacherQuadProcess φ t z ε =
      ProbabilityTheory.normalizedRademacherProcess t (sqEvalProfile φ z)
        (fun k ↦ ((ε k : ℤ) : ℝ)) := fun z ε ↦ by
    simp only [rademacherQuadProcess_def, ProbabilityTheory.normalizedRademacherProcess_def,
      Fintype.card_fin]
  have hexp :
      (𝔼 ε : Fin m → ℤˣ,
          Real.exp (lam * (rademacherQuadProcess φ t x ε - rademacherQuadProcess φ t y ε))) =
        ∫ ω : Fin m → ℝ, Real.exp (lam *
            (ProbabilityTheory.normalizedRademacherProcess t (sqEvalProfile φ x) ω -
              ProbabilityTheory.normalizedRademacherProcess t (sqEvalProfile φ y) ω))
          ∂Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) := by
    rw [ProbabilityTheory.integral_pi_rademacherMeasure_eq_expect]
    exact expect_pi_units_congr (instDecidableEqFin m) (Classical.decEq (Fin m)) _ _ fun ε ↦ by
      rw [hproc, hproc]
  rw [hexp]
  have hmgf := ((ProbabilityTheory.isSubgaussianIncrementProcess_iff_mgf.mp
    (ProbabilityTheory.isSubgaussianIncrementProcess_normalizedRademacherProcess t)).2
    (ProbabilityTheory.toEmpiricalL2 t (sqEvalProfile φ x))
    (ProbabilityTheory.toEmpiricalL2 t (sqEvalProfile φ y)) lam).2
  have hdist :
      dist (ProbabilityTheory.toEmpiricalL2 t (sqEvalProfile φ x))
          (ProbabilityTheory.toEmpiricalL2 t (sqEvalProfile φ y)) =
        ProbabilityTheory.empiricalL2Dist t (sqEvalProfile φ x) (sqEvalProfile φ y) := rfl
  simp only [ProbabilityTheory.toEmpiricalL2_symm_apply, NNReal.coe_one, one_pow, mul_one,
    hdist] at hmgf
  have := empiricalL2Dist_sqEvalProfile_le φ t hβ hx hy
  have := ProbabilityTheory.empiricalL2Dist_nonneg t (sqEvalProfile φ x) (sqEvalProfile φ y)
  refine hmgf.trans (Real.exp_le_exp.mpr ?_)
  calc lam ^ 2 *
          ProbabilityTheory.empiricalL2Dist t (sqEvalProfile φ x) (sqEvalProfile φ y) ^ 2 / 2
      ≤ lam ^ 2 * (2 * β * Matrix.rowMaxSeminorm (evalMatrix φ t) (x - y)) ^ 2 / 2 := by
        gcongr
    _ = 2 * lam ^ 2 * β ^ 2 * Matrix.rowMaxSeminorm (evalMatrix φ t) (x - y) ^ 2 := by ring

end SubgaussianIncrements

/-! ### 5. Non-Vacuity Checks (Private) -/

section Checks

private example :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ) (φ : Fin 2 → Fin 2 → ℂ),
      IsBoundedOrthonormalFunctionSystem μ φ 1 ∧
      (∫ t : Fin 2 → Fin 2, sparseRipConst (samplingMatrix φ t) 2 ∂Measure.pi (fun _ ↦ μ) ≤
        2 * ∫ t : Fin 2 → Fin 2,
          rademacherQuadComplexity φ (Matrix.complexSparseUnitBall 2 (Fin 2)) t
          ∂Measure.pi (fun _ ↦ μ)) ∧
      (∫ t : Fin 2 → Fin 2, (sparseRipConst (samplingMatrix φ t) 2) ^ (2 : ℝ)
          ∂Measure.pi (fun _ ↦ μ) ≤
        (2 : ℝ) ^ (2 : ℝ) * ∫ t : Fin 2 → Fin 2,
          rademacherQuadLpMoment 2 φ (Matrix.complexSparseUnitBall 2 (Fin 2)) t
          ∂Measure.pi (fun _ ↦ μ)) := by
  let μ : Measure (Fin 2) := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hreal : ∀ i : Fin 2, μ.real {i} = 1 / 2 := fun i ↦ by
    fin_cases i <;> simp [μ, Measure.real, smul_apply, add_apply]
  let φ : Fin 2 → Fin 2 → ℂ := fun j s ↦ if j = 1 ∧ s = 1 then (-1 : ℂ) else 1
  have hbos : IsBoundedOrthonormalFunctionSystem μ φ 1 := by
    rw [isBoundedOrthonormalFunctionSystem_def, isBoundedFunctionSystem_def,
      isComplexOrthonormalSystem_def]
    refine ⟨⟨zero_le_one, fun _ ↦ measurable_of_finite _, fun j s ↦ ?_⟩,
      ⟨fun _ ↦ (measurable_of_finite _).aestronglyMeasurable, ?_, ?_⟩⟩
    · fin_cases j <;> fin_cases s <;> simp [φ]
    · intro j
      rw [integral_fintype Integrable.of_finite]
      fin_cases j
      · simp [φ, hreal]
      · norm_num [φ, Fin.sum_univ_two, hreal]
    · intro j l hjl
      rw [integral_fintype Integrable.of_finite]
      fin_cases j <;> fin_cases l <;> simp [φ, Fin.sum_univ_two, hreal] at hjl ⊢
  refine ⟨μ, hprob, φ, hbos,
    integral_sparseRipConst_le_two_mul_rademacher (by decide) hbos 2,
    integral_rpow_sparseRipConst_le (by decide) (by norm_num) hbos 2⟩

private example :
    ∃ (φ : Fin 2 → Fin 2 → ℂ) (t : Fin 2 → Fin 2) (x y : Fin 2 → ℂ) (β : ℝ),
      0 < β ∧
      ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec x)‖ ≤ β ∧
      ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec y)‖ ≤ β ∧
      0 < Matrix.rowMaxSeminorm (evalMatrix φ t) (x - y) ∧
      ∀ lam : ℝ,
        𝔼 ε : Fin 2 → ℤˣ,
          Real.exp (lam * (rademacherQuadProcess φ t x ε - rademacherQuadProcess φ t y ε)) ≤
        Real.exp (2 * lam ^ 2 * β ^ 2 * Matrix.rowMaxSeminorm (evalMatrix φ t) (x - y) ^ 2) := by
  let φ : Fin 2 → Fin 2 → ℂ := fun j s ↦ if j = 1 ∧ s = 1 then (-1 : ℂ) else 1
  let t : Fin 2 → Fin 2 := id
  let x : Fin 2 → ℂ := ![1, 0]
  let y : Fin 2 → ℂ := ![0, 1]
  have hx : ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec x)‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec x)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [φ, t, x, Fin.sum_univ_two, samplingMatrix_apply, Matrix.mulVec, dotProduct]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((samplingMatrix φ t).mulVec x))]
  have hy : ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec y)‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec y)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      norm_num [φ, t, y, Fin.sum_univ_two, samplingMatrix_apply, Matrix.mulVec, dotProduct]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((samplingMatrix φ t).mulVec y))]
  have hrow : 0 < Matrix.rowMaxSeminorm (evalMatrix φ t) (x - y) := by
    rw [Matrix.rowMaxSeminorm_def]
    have h0 : ((evalMatrix φ t).mulVec (x - y)) 1 = 2 := by
      norm_num [φ, t, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, evalMatrix_apply]
    have hnorm0 : 0 < ‖((evalMatrix φ t).mulVec (x - y)) 1‖ := by rw [h0]; norm_num
    exact hnorm0.trans_le (norm_le_pi_norm ((evalMatrix φ t).mulVec (x - y)) 1)
  exact ⟨φ, t, x, y, 1, zero_lt_one, hx, hy, hrow,
    fun lam ↦ rademacherQuadProcess_subgaussian_mgf φ t zero_le_one hx hy lam⟩

end Checks

end PaperLib.Statistics.HighDimensional.BoundedRiesz
