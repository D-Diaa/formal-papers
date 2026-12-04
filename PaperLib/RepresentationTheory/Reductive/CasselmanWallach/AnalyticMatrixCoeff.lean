/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Continuous.CasselmanWallach
public import PaperLib.RepresentationTheory.Lie.HarishChandraModule
public import PaperLib.RepresentationTheory.Reductive.CasselmanWallach.SmoothVectorAction
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Exponential.Generation

/-!
# Analyticity of Matrix Coefficients and Derived Lie Algebra Continuity

This module develops regularity, moderate growth, real-analyticity of one-parameter and $K$-orbit
matrix coefficients, automatic continuity of the derived Lie algebra action, and ODE integration of
infinitesimal intertwiners on smooth Banach representations of real Lie groups (Casselman,
*Canad. J. Math.* 41 (1989); Wallach, *Real Reductive Groups II*, Chapter 11), proved
unconditionally under standard Lean axioms:

1. **Smoothness and moderate growth of matrix coefficients**: `repMatrixCoeff`, global $C^\infty$
   regularity (`contMDiff_repMatrixCoeff_of_isLieSmoothVector`) on arbitrary locally convex
   representations, and polynomial moderate-growth bounds for Casselman–Wallach representations
   (`exists_moderateGrowth_bound_repMatrixCoeff`).
2. **Cauchy derivative-majorant analyticity and $K$-finite orbits**: a general Banach-space
   real-analyticity criterion via Taylor's integral remainder (`analyticAt_of_iteratedDeriv_bound`),
   global one-parameter real-analyticity for analytic vectors
   (`analyticAt_repMatrixCoeff_of_cauchyBound`), automatic Lie smoothness and one-parameter
   real-analyticity for jointly continuous finite-dimensional representations
   (`isLieSmoothVector_of_finiteDimensional`, `analyticAt_repMatrixCoeff_finiteDimensional`), and
   global real-analyticity along $K$-orbits (`Y ∈ 𝔨`) and right $K$-finiteness of $K$-finite matrix
   coefficients (`analyticAt_kFinite_orbit_matrixCoeff`,
   `finiteDimensional_rightTranslate_repMatrixCoeff`).
3. **Derived Lie algebra continuity and ODE lifting**: linearity (`smoothLieDerivLinearMap`) and
   automatic Closed-Graph / Banach–Steinhaus continuity (`continuous_smoothLieDeriv`,
   `smoothLieDerivCLM`) of $d\pi(X)$ on smooth Banach representations, generation of $G$ by $K$ and
   $\exp(\mathfrak{g})$ (`subgroup_closure_k_lieExp_eq_top`), and ODE integration of infinitesimal
   intertwiners along one-parameter subgroups (`intertwines_lieExp_of_intertwines_smoothLieDeriv`).

## References

* W. Casselman, *Canonical extensions of Harish-Chandra modules to representations of $G$*,
  Canad. J. Math. 41 (1989), 385–438, MR1013462, Zbl 0684.22007.
* N. R. Wallach, *Real Reductive Groups II*, Pure and Applied Mathematics 132-II, Academic Press,
  Boston, 1992, Chapter 11, ISBN 0-12-732961-7, MR1170566, Zbl 0785.22001.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, Boston, 2002, ISBN 978-0-8176-4259-4, MR1920389, Zbl 1075.22501.
-/

public section

open Filter Manifold MeasureTheory Set TopologicalGroup Topology
open scoped BigOperators ContDiff NNReal PaperLib.ContRepresentation
open _root_.ContRepresentation
open scoped _root_.ContRepresentation

namespace PaperLib.RepresentationTheory.Reductive.CasselmanWallach

/-! ### 1. Smoothness, Moderate Growth, and Real-Analyticity of Matrix Coefficients -/

section MatrixCoefficients

/-- The **matrix coefficient** $c_{v, \varphi}(g) = \varphi(\pi(g) v)$ of a continuous complex
representation $\pi$ associated to $v \in V$ and $\varphi \in V'$. -/
@[expose] def repMatrixCoeff {G V : Type*} [Monoid G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]
    (π : ContRepresentation ℂ G V) (v : V) (φ : StrongDual ℂ V) (g : G) : ℂ :=
  φ (π g v)

/-- Evaluation formula for `repMatrixCoeff`. -/
@[simp]
theorem repMatrixCoeff_apply {G V : Type*} [Monoid G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]
    (π : ContRepresentation ℂ G V) (v : V) (φ : StrongDual ℂ V) (g : G) :
    repMatrixCoeff π v φ g = φ (π g v) :=
  rfl

/-- Every matrix coefficient of a Lie smooth vector `v` against a continuous linear functional
`φ : StrongDual ℂ V` is globally `C^∞` on `G`, on any locally convex (in particular Fréchet or
Banach) representation space `V`. -/
theorem contMDiff_repMatrixCoeff_of_isLieSmoothVector {G V E H : Type*}
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    {π : ContRepresentation ℂ G V} {v : V}
    (hv : PaperLib.ContRepresentation.IsLieSmoothVector I π v) (φ : StrongDual ℂ V) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (repMatrixCoeff π v φ) := by
  let q : Seminorm ℂ V := (normSeminorm ℂ ℂ).comp φ.toLinearMap
  have hq : Continuous q := continuous_norm.comp φ.continuous
  let L : q.LocalCompletion →L[ℂ] ℂ :=
    q.localCompletionLift φ.toLinearMap 1 fun x ↦ by
      simp [q]
  let Lℝ : RestrictScalars ℝ ℂ q.LocalCompletion →L[ℝ] ℂ :=
    { toFun := fun z ↦ L (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion z)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r z ↦ by
        change L (algebraMap ℝ ℂ r • RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion z) =
          r • L (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion z)
        rw [map_smul, algebraMap_smul]
      cont := L.continuous }
  have hcomp := Lℝ.contDiff.contMDiff.comp (hv.contMDiff hq)
  refine hcomp.congr fun g ↦ ?_
  change φ (π g v) = L ((RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion)
    ((RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm (q.toLocalCompletion (π g v))))
  rw [AddEquiv.apply_symm_apply, Seminorm.localCompletionLift_apply_toLocalCompletion]
  rfl

/-- Every matrix coefficient of a Casselman–Wallach representation satisfies a polynomial
moderate-growth bound `‖φ (π g v)‖ ≤ C * σ g ^ N`. -/
theorem exists_moderateGrowth_bound_repMatrixCoeff {G V E H : Type*}
    [Group G] [TopologicalSpace G]
    [AddCommGroup V] [UniformSpace V] [IsTopologicalAddGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H G]
    {π : ContRepresentation ℂ G V} {σ : G → ℝ}
    (hCW : PaperLib.ContRepresentation.IsCasselmanWallach I π σ)
    (hσ : ContRepresentation.IsGroupScale σ) (v : V) (φ : StrongDual ℂ V) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ g : G, ‖repMatrixCoeff π v φ g‖ ≤ C * (σ g) ^ N := by
  let q : Seminorm ℂ V := (normSeminorm ℂ ℂ).comp φ.toLinearMap
  have hq : Continuous q := continuous_norm.comp φ.continuous
  obtain ⟨r, _, C₀, N, hC₀, hbd⟩ :=
    (ContRepresentation.isModerateGrowth_iff π σ).mp hCW.isModerateGrowth q hq
  refine ⟨C₀ * (r v + 1), N, by positivity [apply_nonneg r v], fun g ↦ ?_⟩
  have h1 : ‖repMatrixCoeff π v φ g‖ ≤ C₀ * (σ g) ^ N * r v := hbd g v
  have hpow : 0 ≤ (σ g) ^ N := pow_nonneg (hσ.nonneg g) N
  calc ‖repMatrixCoeff π v φ g‖
      ≤ C₀ * (σ g) ^ N * r v := h1
    _ ≤ C₀ * (σ g) ^ N * (r v + 1) := by gcongr; linarith
    _ = C₀ * (r v + 1) * (σ g) ^ N := by ring

/-- **Cauchy Derivative-Majorant Analyticity Criterion**: a smooth function $u : \mathbb{R} \to F$
into a Banach space whose derivatives satisfy $\|u^{(n)}(t)\| \le C R^n n!$ uniformly on
$[t_0 - \delta, t_0 + \delta]$ is real-analytic at $t_0$. -/
theorem analyticAt_of_iteratedDeriv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {u : ℝ → F} (hu : ContDiff ℝ ∞ u) {t₀ δ C R : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hR : 0 < R)
    (hbd : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (t₀ - δ) (t₀ + δ) →
      ‖iteratedDeriv n u t‖ ≤ C * R ^ n * (n.factorial : ℝ)) :
    AnalyticAt ℝ u t₀ := by
  let p : FormalMultilinearSeries ℝ ℝ F := fun n ↦
    ContinuousMultilinearMap.mkPiRing ℝ (Fin n) ((n.factorial : ℝ)⁻¹ • iteratedDeriv n u t₀)
  let r₀ : ℝ := min δ (2 * R)⁻¹
  have hr₀_pos : 0 < r₀ := lt_min hδ (by positivity)
  let rNN : ℝ≥0 := ⟨r₀, hr₀_pos.le⟩
  have hr_le : (rNN : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound C fun n ↦ ?_
    have hnorm : ‖p n‖ = (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n u t₀‖ := by
      rw [ContinuousMultilinearMap.norm_mkPiRing, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rw [hnorm]
    have ht₀ : t₀ ∈ Set.Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
    have hr_le_R : (rNN : ℝ) ≤ R⁻¹ :=
      (min_le_right δ (2 * R)⁻¹).trans (inv_anti₀ hR (by linarith))
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n u t₀‖ * (rNN : ℝ) ^ n
        ≤ (n.factorial : ℝ)⁻¹ * (C * R ^ n * (n.factorial : ℝ)) * (R⁻¹) ^ n := by
          gcongr
          exact hbd n t₀ ht₀
      _ = C * ((R * R⁻¹) ^ n * ((n.factorial : ℝ)⁻¹ * (n.factorial : ℝ))) := by
          rw [mul_pow]; ring
      _ = C := by
          rw [mul_inv_cancel₀ hR.ne', inv_mul_cancel₀ hfac_pos.ne', one_pow, mul_one, mul_one]
  refine ⟨p, (rNN : ENNReal), ⟨hr_le, ENNReal.coe_pos.mpr (by exact_mod_cast hr₀_pos), ?_⟩⟩
  intro y hy
  have hy_lt : ‖y‖ < r₀ := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
    exact_mod_cast hy
  have hy_abs : |y| < r₀ := by simpa [Real.norm_eq_abs] using hy_lt
  have hy_δ : |y| < δ := hy_abs.trans_le (min_le_left _ _)
  have hy_R : R * |y| < 1 / 2 := by
    have h1 : |y| < (2 * R)⁻¹ := hy_abs.trans_le (min_le_right _ _)
    have h2 : R * |y| < R * (2 * R)⁻¹ := mul_lt_mul_of_pos_left h1 hR
    have h3 : R * (2 * R)⁻¹ = 1 / 2 := by field_simp [hR.ne']
    exact h3 ▸ h2
  rcases eq_or_ne y 0 with rfl | hy0
  · have h0 : (p 0 fun _ ↦ (0 : ℝ)) = u (t₀ + 0) := by
      simp [p, ContinuousMultilinearMap.mkPiRing_apply]
    rw [← h0]
    refine hasSum_single 0 fun n hn ↦ ?_
    simp [p, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, zero_pow hn]
  · have hsumm_norm : Summable fun n : ℕ ↦ ‖p n fun _ ↦ y‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (r := R * |y|) (by positivity) (by linarith)).mul_left C)
      have h1 : ‖p n fun _ ↦ y‖ = |y| ^ n * ((n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n u t₀‖) := by
        simp only [p, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, norm_smul, Real.norm_eq_abs, abs_pow, abs_inv,
          Nat.abs_cast]
      rw [h1]
      have ht₀ : t₀ ∈ Set.Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      calc |y| ^ n * ((n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n u t₀‖)
          ≤ |y| ^ n * ((n.factorial : ℝ)⁻¹ * (C * R ^ n * (n.factorial : ℝ))) := by
            gcongr; exact hbd n t₀ ht₀
        _ = C * ((R * |y|) ^ n * ((n.factorial : ℝ)⁻¹ * (n.factorial : ℝ))) := by
            rw [mul_pow]; ring
        _ = C * (R * |y|) ^ n := by rw [inv_mul_cancel₀ hfac_pos.ne', mul_one]
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm, tendsto_iff_norm_sub_tendsto_zero,
      ← tendsto_add_atTop_iff_nat 1]
    have hne : t₀ ≠ t₀ + y := fun h ↦ hy0 (by linarith)
    have hrem : ∀ n : ℕ,
        ‖(∑ k ∈ Finset.range (n + 1), p k fun _ ↦ y) - u (t₀ + y)‖ ≤
          2 * C * (3 / 4 : ℝ) ^ (n + 1) := fun n ↦ by
      have htsum : (∑ k ∈ Finset.range (n + 1), p k fun _ ↦ y) =
          taylorWithinEval u n (Set.uIcc t₀ (t₀ + y)) t₀ (t₀ + y) := by
        rw [taylor_within_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hdk : iteratedDerivWithin k u (Set.uIcc t₀ (t₀ + y)) t₀ = iteratedDeriv k u t₀ :=
          iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
            (hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) Set.left_mem_uIcc
        rw [hdk]
        simp [p, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, smul_smul, mul_comm]
      rw [htsum, norm_sub_rev,
        taylor_integral_remainder (hu.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))]
      have hconst : ∀ t ∈ Set.uIoc t₀ (t₀ + y),
          ‖(((t₀ + y - t) ^ n / (n.factorial : ℝ)) •
            iteratedDerivWithin (n + 1) u (Set.uIcc t₀ (t₀ + y)) t)‖ ≤
          C * R ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * |y| ^ n := fun t ht ↦ by
        have ht_uIcc : t ∈ Set.uIcc t₀ (t₀ + y) := Set.uIoc_subset_uIcc ht
        have ht_Icc : t ∈ Set.Icc (t₀ - δ) (t₀ + δ) := by
          rw [Set.uIcc, Set.mem_Icc] at ht_uIcc
          have h1 : t₀ - δ ≤ min t₀ (t₀ + y) :=
            le_min (by linarith) (by linarith [(abs_lt.mp hy_δ).1])
          have h2 : max t₀ (t₀ + y) ≤ t₀ + δ :=
            max_le (by linarith) (by linarith [(abs_lt.mp hy_δ).2])
          exact ⟨h1.trans ht_uIcc.1, ht_uIcc.2.trans h2⟩
        have hdt : iteratedDerivWithin (n + 1) u (Set.uIcc t₀ (t₀ + y)) t =
            iteratedDeriv (n + 1) u t :=
          iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
            (hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) ht_uIcc
        have hdist : |t₀ + y - t| ≤ |y| := by
          rw [Set.uIcc, Set.mem_Icc] at ht_uIcc
          rcases le_or_gt 0 y with hy_nn | hy_neg
          · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht_uIcc
            rw [abs_of_nonneg (by linarith), abs_of_nonneg hy_nn]; linarith
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at ht_uIcc
            rw [abs_of_nonpos (by linarith), abs_of_neg hy_neg]; linarith
        rw [hdt, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
        have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        calc |t₀ + y - t| ^ n / (n.factorial : ℝ) * ‖iteratedDeriv (n + 1) u t‖
            ≤ |y| ^ n / (n.factorial : ℝ) * (C * R ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
              gcongr
              exact hbd (n + 1) t ht_Icc
          _ = C * R ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * |y| ^ n := by
              rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hfac_pos.ne']
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hconst
      rw [show |t₀ + y - t₀| = |y| by simp] at hint_le
      have hbern : ((n + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ (n + 1) := by
        have h1 : (1 : ℝ) + ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ (1 + 1 / 2 : ℝ) ^ (n + 1) :=
          one_add_mul_le_pow (by norm_num) (n + 1)
        rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num] at h1
        linarith
      have hRy_le : (R * |y|) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) hy_R.le (n + 1)
      calc ‖∫ t in t₀..(t₀ + y), ((t₀ + y - t) ^ n / (n.factorial : ℝ)) •
              iteratedDerivWithin (n + 1) u (Set.uIcc t₀ (t₀ + y)) t‖
          ≤ C * R ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * |y| ^ n * |y| := hint_le
        _ = C * ((n + 1 : ℕ) : ℝ) * (R * |y|) ^ (n + 1) := by
            rw [mul_pow, pow_succ]; ring
        _ ≤ C * (2 * (3 / 2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ (n + 1) := by
            gcongr
        _ = 2 * C * (3 / 4 : ℝ) ^ (n + 1) := by
            rw [mul_assoc, mul_assoc, ← mul_pow]; norm_num; ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hrem ?_
    have h0 : Tendsto (fun n : ℕ ↦ 2 * C * (3 / 4 : ℝ) ^ (n + 1)) atTop (𝓝 (2 * C * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)).const_mul (2 * C)
    simpa [mul_zero] using h0

/-- **Analyticity of One-Parameter Matrix Coefficients for Analytic Vectors**: if a Lie smooth
vector `v` satisfies a Cauchy derivative bound `‖(smoothLieDeriv X π)^[n] v‖ ≤ C * R ^ n * n!`,
then every matrix coefficient `s ↦ φ (π (g * lieExp (s • X)) v)` is globally real-analytic. -/
theorem analyticAt_repMatrixCoeff_of_cauchyBound {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous)
    (X : LeftInvariantDerivation (𝓡 d) G) {v : V}
    (hv : PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hbd : ∀ n : ℕ, ‖(smoothLieDeriv X π)^[n] v‖ ≤ C * R ^ n * (n.factorial : ℝ))
    (φ : StrongDual ℂ V) (g : G) (t₀ : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ repMatrixCoeff π v φ (g * lieExp (s • X))) t₀ := by
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have hcurve_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ π (g * lieExp (s • X)) v) :=
    contDiff_orbit_lieExp X hv g
  have hu_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ repMatrixCoeff π v φ (g * lieExp (s • X))) :=
    (φ.restrictScalars ℝ).contDiff.comp hcurve_cd
  have h_op_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (t₀ - 1) (t₀ + 1),
      ‖π (g * lieExp (s • X))‖ ≤ M := by
    have hpt : ∀ w : V, ∃ B : ℝ, ∀ s : Set.Icc (t₀ - 1) (t₀ + 1),
        ‖π (g * lieExp (s.1 • X)) w‖ ≤ B := fun w ↦ by
      have hcont : Continuous fun s : ℝ ↦ π (g * lieExp (s • X)) w :=
        (hπ.continuous_apply w).comp
          (continuous_const.mul ((contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp
            (continuous_id.smul continuous_const)))
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
      exact ⟨B, fun s ↦ hB s.1 s.2⟩
    obtain ⟨M, hM⟩ := banach_steinhaus hpt
    exact ⟨max M 0, le_max_right _ _, fun s hs ↦ (hM ⟨s, hs⟩).trans (le_max_left _ _)⟩
  obtain ⟨M, hM_nn, hM⟩ := h_op_bdd
  refine analyticAt_of_iteratedDeriv_bound hu_cd zero_lt_one
    (mul_nonneg (mul_nonneg (norm_nonneg φ) hM_nn) hC) hR fun n t ht ↦ ?_
  have hiter : iteratedDeriv n (fun s : ℝ ↦ repMatrixCoeff π v φ (g * lieExp (s • X))) t =
      φ (π (g * lieExp (t • X)) ((smoothLieDeriv X π)^[n] v)) := by
    have hfd := (φ.restrictScalars ℝ).iteratedFDeriv_comp_left (i := n) (x := t)
      (hcurve_cd.contDiffAt (x := t)) (WithTop.coe_le_coe.mpr le_top)
    have hev := congrArg (fun L : ℝ [×n]→L[ℝ] ℂ ↦ L fun _ ↦ (1 : ℝ)) hfd
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have h1 : iteratedDeriv n (fun s : ℝ ↦ π (g * lieExp (s • X)) v) t =
        π (g * lieExp (t • X)) ((smoothLieDeriv X π)^[n] v) := by
      have hshift : (fun s : ℝ ↦ π (g * lieExp (s • X)) v) =
          (π g).restrictScalars ℝ ∘ fun s : ℝ ↦ π (lieExp (s • X)) v := by
        ext s; simp [map_mul]
      rw [hshift]
      have hcd1 : ContDiff ℝ ∞ (fun s : ℝ ↦ π (lieExp (s • X)) v) := by
        simpa only [one_mul] using contDiff_orbit_lieExp X hv 1
      have hfdg := ((π g).restrictScalars ℝ).iteratedFDeriv_comp_left (i := n) (x := t)
        (hcd1.contDiffAt (x := t))
        (WithTop.coe_le_coe.mpr le_top)
      have hevg := congrArg (fun L : ℝ [×n]→L[ℝ] V ↦ L fun _ ↦ (1 : ℝ)) hfdg
      rw [iteratedDeriv_eq_iteratedFDeriv]
      change (iteratedFDeriv ℝ n ((π g).restrictScalars ℝ ∘ fun s : ℝ ↦ π (lieExp (s • X)) v) t)
          (fun _ ↦ 1) = _
      rw [hevg]
      change π g (iteratedDeriv n (fun s : ℝ ↦ π (lieExp (s • X)) v) t) = _
      rw [iteratedDeriv_orbit_lieExp X hv n t]
      simp [map_mul]
    rw [← h1, iteratedDeriv_eq_iteratedFDeriv]
    exact hev
  rw [hiter]
  calc ‖φ (π (g * lieExp (t • X)) ((smoothLieDeriv X π)^[n] v))‖
      ≤ ‖φ‖ * ‖π (g * lieExp (t • X)) ((smoothLieDeriv X π)^[n] v)‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * (‖π (g * lieExp (t • X))‖ * ‖(smoothLieDeriv X π)^[n] v‖) := by
        gcongr; exact (π _).le_opNorm _
    _ ≤ ‖φ‖ * (M * (C * R ^ n * (n.factorial : ℝ))) := by
        gcongr
        · exact hM t ht
        · exact hbd n
    _ = ‖φ‖ * M * C * R ^ n * (n.factorial : ℝ) := by ring

/-- **Automatic Smoothness of Finite-Dimensional Representations**: every vector in a jointly
continuous representation of a smooth real Lie group on a finite-dimensional complex Banach space
is a Lie smooth vector. -/
theorem isLieSmoothVector_of_finiteDimensional {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous) (v : V) :
    PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v := by
  have _ : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  have _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let b := Module.finBasis ℝ V
  let m := Module.finrank ℝ V
  let ev : (V →L[ℝ] V) ≃ₗ[ℝ] (Fin m → V) :=
    { toFun := fun T i ↦ T (b i)
      invFun := fun f ↦ LinearMap.toContinuousLinearMap (b.constr ℝ f)
      left_inv := fun T ↦ ContinuousLinearMap.coe_injective (b.ext fun i ↦ by simp)
      right_inv := fun f ↦ funext fun i ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcont_op : Continuous (fun g : G ↦ (π g).restrictScalars ℝ) := by
    have hcomp : Continuous (fun g : G ↦ fun i : Fin m ↦ π g (b i)) :=
      continuous_pi fun i ↦ hπ.continuous_apply (b i)
    have hev_cont : Continuous ev.symm := ev.symm.toLinearMap.continuous_of_finiteDimensional
    refine (hev_cont.comp hcomp).congr fun g ↦ ?_
    exact ev.left_inv ((π g).restrictScalars ℝ)
  let Φ : G →* (V →L[ℝ] V)ˣ :=
    { toFun := fun g ↦
        { val := (π g).restrictScalars ℝ
          inv := (π g⁻¹).restrictScalars ℝ
          val_inv := ContinuousLinearMap.ext fun w ↦ by
            change π g (π g⁻¹ w) = w
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
              mul_inv_cancel, map_one, one_apply_eq_self]
          inv_val := ContinuousLinearMap.ext fun w ↦ by
            change π g⁻¹ (π g w) = w
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
              inv_mul_cancel, map_one, one_apply_eq_self] }
      map_one' := Units.ext (ContinuousLinearMap.ext fun w ↦ by simp)
      map_mul' := fun g₁ g₂ ↦ Units.ext (ContinuousLinearMap.ext fun w ↦ by
        change π (g₁ * g₂) w = π g₁ (π g₂ w)
        rw [map_mul]; rfl) }
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have hΦ_cont : Continuous Φ :=
    Units.continuous_iff.mpr ⟨hcont_op, hcont_op.comp continuous_inv⟩
  have hΦ_md : ContMDiff (𝓡 d) 𝓘(ℝ, V →L[ℝ] V) ∞ Φ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom Φ hΦ_cont
  have hval_md : ContMDiff (𝓡 d) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun g : G ↦ (π g).restrictScalars ℝ) :=
    Units.contMDiff_val.comp hΦ_md
  rw [PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex]
  exact (ContinuousLinearMap.apply ℝ V v).contDiff.contMDiff.comp hval_md

/-- **Global One-Parameter Real-Analyticity of Finite-Dimensional Matrix Coefficients**: for every
jointly continuous finite-dimensional representation of a smooth real Lie group, every
one-parameter matrix coefficient `s ↦ φ (π (g * lieExp (s • X)) v)` is globally real-analytic on
`ℝ`. -/
theorem analyticAt_repMatrixCoeff_finiteDimensional {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous)
    (X : LeftInvariantDerivation (𝓡 d) G) (v : V) (φ : StrongDual ℂ V) (g : G) (t₀ : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ repMatrixCoeff π v φ (g * lieExp (s • X))) t₀ := by
  have _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hsm : ∀ w : V, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π w :=
    isLieSmoothVector_of_finiteDimensional hπ
  let A : V →L[ℂ] V := LinearMap.toContinuousLinearMap
    { toFun := smoothLieDeriv X π
      map_add' := fun u w ↦ by
        have hu := (contDiff_orbit_lieExp X (hsm u) 1).differentiable (by simp) 0
        have hw := (contDiff_orbit_lieExp X (hsm w) 1).differentiable (by simp) 0
        simp only [one_mul] at hu hw
        change deriv (fun t : ℝ ↦ π (lieExp (t • X)) (u + w)) 0 =
          deriv (fun t : ℝ ↦ π (lieExp (t • X)) u) 0 +
          deriv (fun t : ℝ ↦ π (lieExp (t • X)) w) 0
        simp_rw [map_add]
        exact deriv_add hu hw
      map_smul' := fun c u ↦ by
        have hu := (contDiff_orbit_lieExp X (hsm u) 1).differentiable (by simp) 0
        simp only [one_mul] at hu
        change deriv (fun t : ℝ ↦ π (lieExp (t • X)) (c • u)) 0 =
          c • deriv (fun t : ℝ ↦ π (lieExp (t • X)) u) 0
        simp_rw [map_smul]
        exact deriv_const_smul c hu }
  have hiter_eq : ∀ n : ℕ, ∀ w : V, (smoothLieDeriv X π)^[n] w = (A ^ n) w := fun n ↦ by
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', ih, pow_succ']
      rfl
  have hnorm_pow : ∀ n : ℕ, ‖(A ^ n) v‖ ≤ ‖A‖ ^ n * ‖v‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      calc ‖(A * A ^ n) v‖ = ‖A ((A ^ n) v)‖ := rfl
        _ ≤ ‖A‖ * ‖(A ^ n) v‖ := A.le_opNorm _
        _ ≤ ‖A‖ * (‖A‖ ^ n * ‖v‖) := by gcongr
        _ = ‖A‖ * ‖A‖ ^ n * ‖v‖ := by ring
  refine analyticAt_repMatrixCoeff_of_cauchyBound hπ X (hsm v) (norm_nonneg v)
    (by positivity : 0 < ‖A‖ + 1) (fun n ↦ ?_) φ g t₀
  rw [hiter_eq n v]
  have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos n)
  calc ‖(A ^ n) v‖ ≤ ‖A‖ ^ n * ‖v‖ := hnorm_pow n
    _ ≤ (‖A‖ + 1) ^ n * ‖v‖ := by gcongr; linarith
    _ = ‖v‖ * (‖A‖ + 1) ^ n * 1 := by ring
    _ ≤ ‖v‖ * (‖A‖ + 1) ^ n * (n.factorial : ℝ) := by gcongr

/-- **Real-Analyticity Along `K`-Orbits of `K`-Finite Matrix Coefficients**: for any `K`-finite
vector `v` of any jointly continuous complex normed representation `π` of a topological group `G`
and any continuous homomorphism `ιK : K →ₜ* G` from a smooth real Lie group `K`, the `K`-orbit
matrix coefficient `s ↦ φ (π (g * ιK (k * lieExp (s • Y))) v)` along `Y ∈ 𝔨` is globally
real-analytic on `ℝ`. -/
theorem analyticAt_kFinite_orbit_matrixCoeff {dK : ℕ} {K G V : Type*}
    [Group K] [TopologicalSpace K] [T2Space K]
    [ChartedSpace (EuclideanSpace ℝ (Fin dK)) K] [LieGroup (𝓡 dK) ∞ K]
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous)
    (ιK : K →ₜ* G) {v : V}
    (hv : v ∈ (π.restrict ιK.toMonoidHom).toRepresentation.kFiniteSubmodule)
    (Y : LeftInvariantDerivation (𝓡 dK) K) (φ : StrongDual ℂ V) (g : G) (k : K) (t₀ : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ repMatrixCoeff π v φ (g * ιK (k * lieExp (s • Y)))) t₀ := by
  let ρ : Representation ℂ K V := (π.restrict ιK.toMonoidHom).toRepresentation
  let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun h : K ↦ ρ h v)
  have _ : FiniteDimensional ℂ W := (Representation.mem_kFiniteSubmodule ρ).mp hv
  have hW_inv : ∀ h : K, ∀ w ∈ W, (π.restrict ιK.toMonoidHom) h w ∈ W := fun h w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨h', rfl⟩ := hx
      refine Submodule.subset_span ⟨h * h', ?_⟩
      change π (ιK (h * h')) v = π (ιK h) (π (ιK h') v)
      rw [map_mul, map_mul]
      rfl
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
    | smul c _ _ ha => rw [map_smul]; exact W.smul_mem c ha
  let πW : ContRepresentation ℂ K W := (π.restrict ιK.toMonoidHom).subrepresentation W hW_inv
  have hπW_jc : πW.IsJointlyContinuous :=
    (hπ.restrict ιK).subrepresentation W hW_inv
  let vW : W := ⟨v, Submodule.subset_span ⟨1, by
    change π (ιK 1) v = v
    simp⟩⟩
  let φW : StrongDual ℂ W := (φ.comp (π g)).comp W.subtypeL
  have han := analyticAt_repMatrixCoeff_finiteDimensional hπW_jc Y vW φW k t₀
  refine han.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [repMatrixCoeff, φW, πW, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype]
  rw [ContRepresentation.coe_subrepresentation_apply]
  change φ (π g (π (ιK (k * lieExp (s • Y))) v)) =
    φ (π (g * ιK (k * lieExp (s • Y))) v)
  rw [map_mul π g]
  rfl

/-- Right `K`-finiteness of matrix coefficients of `K`-finite vectors: the right `K`-translates of
`g ↦ φ (π g v)` span a finite-dimensional subspace of `G → ℂ`. -/
theorem finiteDimensional_rightTranslate_repMatrixCoeff {K G V : Type*}
    [Monoid K] [Monoid G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]
    (π : ContRepresentation ℂ G V) (ιK : K →* G) {v : V}
    (hv : v ∈ (π.restrict ιK).toRepresentation.kFiniteSubmodule) (φ : StrongDual ℂ V) :
    FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k : K ↦ fun g : G ↦ repMatrixCoeff π v φ (g * ιK k))) := by
  let ρ : Representation ℂ K V := (π.restrict ιK).toRepresentation
  let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun k : K ↦ ρ k v)
  have _ : FiniteDimensional ℂ W := (Representation.mem_kFiniteSubmodule ρ).mp hv
  let Φ : W →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun w g ↦ φ (π g w.1)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hle : Submodule.span ℂ
      (Set.range fun k : K ↦ fun g : G ↦ repMatrixCoeff π v φ (g * ιK k)) ≤ LinearMap.range Φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨π (ιK k) v, Submodule.subset_span ⟨k, rfl⟩⟩, funext fun g ↦ ?_⟩
    change φ (π g (π (ιK k) v)) = φ (π (g * ιK k) v)
    rw [map_mul]
    rfl
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end MatrixCoefficients

/-! ### 2. Derived Lie Algebra Continuity and ODE Integration -/

section DerivedActionAndLifting

variable {d : ℕ} {K G V₁ V₂ : Type*}
  [Monoid K] [Group G] [TopologicalSpace G] [T2Space G]
  [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [CompleteSpace V₂]

/-- The derived Lie algebra operator `dπ(X)` as a `ℂ`-linear map on a Banach representation whose
vectors are all Lie smooth. -/
@[expose] noncomputable def smoothLieDerivLinearMap
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V₁}
    (hsm : let _ := cs; ∀ v : V₁, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    V₁ →ₗ[ℂ] V₁ where
  toFun := smoothLieDeriv (cs := cs) X π
  map_add' u w := by
    let _ := cs
    have hu := (contDiff_orbit_lieExp X (hsm u) 1).differentiable (by simp) 0
    have hw := (contDiff_orbit_lieExp X (hsm w) 1).differentiable (by simp) 0
    simp only [one_mul] at hu hw
    change deriv (fun t : ℝ ↦ π (lieExp (t • X)) (u + w)) 0 =
      deriv (fun t : ℝ ↦ π (lieExp (t • X)) u) 0 +
      deriv (fun t : ℝ ↦ π (lieExp (t • X)) w) 0
    simp_rw [map_add]
    exact deriv_add hu hw
  map_smul' c u := by
    let _ := cs
    have hu := (contDiff_orbit_lieExp X (hsm u) 1).differentiable (by simp) 0
    simp only [one_mul] at hu
    change deriv (fun t : ℝ ↦ π (lieExp (t • X)) (c • u)) 0 =
      c • deriv (fun t : ℝ ↦ π (lieExp (t • X)) u) 0
    simp_rw [map_smul]
    exact deriv_const_smul c hu

/-- **Automatic Continuity of the Derived Lie Action**: on any jointly continuous complex Banach
representation where every vector is Lie smooth, the directional derivative `dπ(X)` has a closed
graph and is therefore continuous (`LinearMap.continuous_of_seq_closed_graph`). -/
theorem continuous_smoothLieDeriv
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V₁} (hπ : π.IsJointlyContinuous)
    (hsm : let _ := cs; ∀ v : V₁, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    Continuous (smoothLieDerivLinearMap X hsm) := by
  let _ := cs
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hcd_orb : ∀ w : V₁, ContDiff ℝ ∞ (fun t : ℝ ↦ π (lieExp (t • X)) w) := fun w ↦ by
    simpa only [one_mul] using contDiff_orbit_lieExp X (hsm w) 1
  refine (smoothLieDerivLinearMap X hsm).continuous_of_seq_closed_graph fun u x y hux huy ↦ ?_
  have hpt : ∀ w : V₁, ∃ B : ℝ, ∀ t : Set.Icc (0 : ℝ) 1, ‖π (lieExp (t.1 • X)) w‖ ≤ B := fun w ↦ by
    have hcont : Continuous fun t : ℝ ↦ π (lieExp (t • X)) w :=
      (hπ.continuous_apply w).comp
        ((contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp
          (continuous_id.smul continuous_const))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨B, fun t ↦ hB t.1 t.2⟩
  obtain ⟨M, hM⟩ := banach_steinhaus hpt
  have hftc : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      π (lieExp (h • X)) x - x = ∫ t in (0 : ℝ)..h, π (lieExp (t • X)) y := fun h hh ↦ by
    have hlim_lhs : Tendsto (fun n ↦ π (lieExp (h • X)) (u n) - u n) atTop
        (𝓝 (π (lieExp (h • X)) x - x)) :=
      ((π (lieExp (h • X))).continuous.tendsto x |>.comp hux).sub hux
    have hlim_rhs :
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..h, π (lieExp (t • X)) (smoothLieDeriv X π (u n)))
          atTop (𝓝 (∫ t in (0 : ℝ)..h, π (lieExp (t • X)) y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_int : ∀ n,
          IntervalIntegrable (fun t : ℝ ↦ π (lieExp (t • X)) (smoothLieDeriv X π (u n)))
            volume 0 h := fun n ↦
        (hcd_orb _).continuous.intervalIntegrable 0 h
      have h_inty : IntervalIntegrable (fun t : ℝ ↦ π (lieExp (t • X)) y) volume 0 h :=
        (hcd_orb y).continuous.intervalIntegrable 0 h
      have hbd_n : ∀ n,
          ‖(∫ t in (0 : ℝ)..h, π (lieExp (t • X)) (smoothLieDeriv X π (u n))) -
            (∫ t in (0 : ℝ)..h, π (lieExp (t • X)) y)‖ ≤
          max M 0 * h * ‖smoothLieDeriv X π (u n) - y‖ := fun n ↦ by
        rw [← intervalIntegral.integral_sub (h_int n) h_inty]
        have hpt_bd : ∀ t ∈ Set.uIoc (0 : ℝ) h,
            ‖π (lieExp (t • X)) (smoothLieDeriv X π (u n)) - π (lieExp (t • X)) y‖ ≤
              max M 0 * ‖smoothLieDeriv X π (u n) - y‖ := fun t ht ↦ by
          rw [Set.uIoc_of_le hh.1.le] at ht
          have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans hh.2⟩
          rw [← map_sub]
          calc ‖π (lieExp (t • X)) (smoothLieDeriv X π (u n) - y)‖
              ≤ ‖π (lieExp (t • X))‖ * ‖smoothLieDeriv X π (u n) - y‖ := (π _).le_opNorm _
            _ ≤ max M 0 * ‖smoothLieDeriv X π (u n) - y‖ := by
                gcongr; exact (hM ⟨t, htI⟩).trans (le_max_left _ _)
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
        rw [sub_zero, abs_of_pos hh.1] at hle
        linarith
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd_n ?_
      have h0 : Tendsto (fun n ↦ max M 0 * h * ‖smoothLieDeriv X π (u n) - y‖) atTop
          (𝓝 (max M 0 * h * 0)) :=
        ((tendsto_iff_norm_sub_tendsto_zero.mp huy).const_mul (max M 0 * h))
      simpa [mul_zero] using h0
    have heq_n : ∀ n : ℕ, π (lieExp (h • X)) (u n) - u n =
        ∫ t in (0 : ℝ)..h, π (lieExp (t • X)) (smoothLieDeriv X π (u n)) := fun n ↦ by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun s : ℝ ↦ π (lieExp (s • X)) (u n))
            (π (lieExp (t • X)) (smoothLieDeriv X π (u n))) t := fun t _ ↦ by
        have hd := ((hcd_orb (u n)).differentiable (by simp) t).hasDerivAt
        have heq_d : deriv (fun s : ℝ ↦ π (lieExp (s • X)) (u n)) t =
            π (lieExp (t • X)) (smoothLieDeriv X π (u n)) := by
          simpa using iteratedDeriv_orbit_lieExp X (hsm (u n)) 1 t
        exact heq_d ▸ hd
      have hint : IntervalIntegrable (fun t : ℝ ↦ π (lieExp (t • X)) (smoothLieDeriv X π (u n)))
          volume 0 h :=
        (hcd_orb _).continuous.intervalIntegrable 0 h
      simpa [zero_smul, lieExp_zero] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
    exact tendsto_nhds_unique (hlim_lhs.congr heq_n) hlim_rhs
  have hslope_y : Tendsto (fun h : ℝ ↦ h⁻¹ • (π (lieExp (h • X)) x - x)) (𝓝[>] 0) (𝓝 y) := by
    have hcont_y : ContinuousAt (fun t : ℝ ↦ π (lieExp (t • X)) y) 0 :=
      (hcd_orb y).continuous.continuousAt
    have havg : Tendsto (fun h : ℝ ↦ h⁻¹ • ∫ t in (0 : ℝ)..h, π (lieExp (t • X)) y)
        (𝓝[>] 0) (𝓝 (π (lieExp ((0 : ℝ) • X)) y)) := by
      have hder := intervalIntegral.integral_hasDerivAt_right
        ((hcd_orb y).continuous.intervalIntegrable 0 0)
        (hcd_orb y).continuous.stronglyMeasurable.stronglyMeasurableAtFilter hcont_y
      have hts := (hasDerivAt_iff_tendsto_slope_zero.mp hder).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)
      simpa [slope_def_field, intervalIntegral.integral_same] using hts
    simp only [zero_smul, lieExp_zero, map_one, one_apply_eq_self] at havg
    refine havg.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    rw [hftc h hh]
  have hslope_x : Tendsto (fun h : ℝ ↦ h⁻¹ • (π (lieExp (h • X)) x - x))
      (𝓝[>] 0) (𝓝 (smoothLieDeriv X π x)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ π (lieExp (s • X)) x) (smoothLieDeriv X π x) 0 :=
      ((hcd_orb x).differentiable (by simp) 0).hasDerivAt
    have hts := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)
    simpa [zero_smul, lieExp_zero] using hts
  exact tendsto_nhds_unique hslope_y hslope_x

/-- The derived Lie algebra operator `dπ(X)` bundled as a continuous linear operator `V₁ →L[ℂ] V₁`
on any smooth Banach representation. -/
@[expose] noncomputable def smoothLieDerivCLM
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V₁} (hπ : π.IsJointlyContinuous)
    (hsm : let _ := cs; ∀ v : V₁, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    V₁ →L[ℂ] V₁ where
  toLinearMap := smoothLieDerivLinearMap X hsm
  cont := continuous_smoothLieDeriv X hπ hsm

/-- **Generation by `K` and `exp(𝔤)`**: if every connected component of a smooth real Lie group
`G` meets `ιK(K)`, then `ιK(K)` and `lieExp(𝔤)` generate `G`. -/
theorem subgroup_closure_k_lieExp_eq_top
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (ιK : K →* G)
    (hcomp : ∀ g : G, ∃ k : K, (ιK k)⁻¹ * g ∈ connectedComponent (1 : G)) :
    let _ := cs
    Subgroup.closure (Set.range ιK ∪ Set.range (lieExp (I := 𝓡 d) (G := G))) = ⊤ := by
  let _ := cs
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  rw [eq_top_iff]
  intro g _
  obtain ⟨k, hk⟩ := hcomp g
  have hconn : (ιK k)⁻¹ * g ∈ Subgroup.closure (Set.range (lieExp (I := 𝓡 d) (G := G))) := by
    rw [TauCeti.closure_range_lieExp_eq_connectedComponentOfOne]
    exact hk
  have h1 : ιK k ∈ Subgroup.closure (Set.range ιK ∪ Set.range (lieExp (I := 𝓡 d) (G := G))) :=
    Subgroup.subset_closure (Or.inl ⟨k, rfl⟩)
  have h2 : (ιK k)⁻¹ * g ∈
      Subgroup.closure (Set.range ιK ∪ Set.range (lieExp (I := 𝓡 d) (G := G))) :=
    Subgroup.closure_mono Set.subset_union_right hconn
  have h3 := Subgroup.mul_mem _ h1 h2
  rwa [mul_inv_cancel_left] at h3

/-- **ODE Integration of Infinitesimal Intertwiners**: if a continuous linear map `T : V₁ →L[ℂ] V₂`
intertwines `smoothLieDeriv X` on two smooth Banach representations `π₁, π₂`, then `T` intertwines
the entire one-parameter subgroup `t ↦ lieExp (t • X)`. -/
theorem intertwines_lieExp_of_intertwines_smoothLieDeriv
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π₁ : ContRepresentation ℂ G V₁} {π₂ : ContRepresentation ℂ G V₂}
    (hπ₂ : π₂.IsJointlyContinuous)
    (hsm₁ : let _ := cs; ∀ v : V₁, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₁ v)
    (hsm₂ : let _ := cs; ∀ w : V₂, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₂ w)
    (T : V₁ →L[ℂ] V₂)
    (hT : ∀ v : V₁, T (smoothLieDeriv (cs := cs) X π₁ v) = smoothLieDeriv (cs := cs) X π₂ (T v))
    (t : ℝ) (v : V₁) :
    let _ := cs
    T (π₁ (lieExp (t • X)) v) = π₂ (lieExp (t • X)) (T v) := by
  let _ := cs
  let γ : ℝ → V₂ := fun s ↦ π₂ (lieExp (-s • X)) (T (π₁ (lieExp (s • X)) v))
  have hderiv0 : ∀ s : ℝ, HasDerivAt γ 0 s := fun s ↦ by
    let u : V₁ := π₁ (lieExp (s • X)) v
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 : Tendsto (fun h : ℝ ↦ h⁻¹ • (T (π₁ (lieExp (h • X)) u) - T u)) (𝓝[≠] 0)
        (𝓝 (T (smoothLieDeriv X π₁ u))) := by
      have hcd : ContDiff ℝ ∞ (fun h : ℝ ↦ π₁ (lieExp (h • X)) u) := by
        simpa only [one_mul] using contDiff_orbit_lieExp X (hsm₁ u) 1
      have hd : HasDerivAt (fun h : ℝ ↦ T (π₁ (lieExp (h • X)) u)) (T (smoothLieDeriv X π₁ u)) 0 :=
        (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
          ((hcd.differentiable (by simp) 0).hasDerivAt)
      simpa [zero_smul, lieExp_zero] using hasDerivAt_iff_tendsto_slope_zero.mp hd
    have h2 : Tendsto (fun h : ℝ ↦ h⁻¹ • (π₂ (lieExp (-h • X)) (T u) - T u)) (𝓝[≠] 0)
        (𝓝 (-smoothLieDeriv X π₂ (T u))) := by
      have hcd : ContDiff ℝ ∞ (fun h : ℝ ↦ π₂ (lieExp (h • X)) (T u)) := by
        simpa only [one_mul] using contDiff_orbit_lieExp X (hsm₂ (T u)) 1
      have hd1 : HasDerivAt (fun h : ℝ ↦ π₂ (lieExp (h • X)) (T u))
          (smoothLieDeriv X π₂ (T u)) 0 := (hcd.differentiable (by simp) 0).hasDerivAt
      have hd_neg : HasDerivAt (fun h : ℝ ↦ π₂ (lieExp (-h • X)) (T u))
          (-smoothLieDeriv X π₂ (T u)) 0 := by
        have hd1' : HasDerivAt (fun h : ℝ ↦ π₂ (lieExp (h • X)) (T u))
            (smoothLieDeriv X π₂ (T u)) (-0) := by simpa only [neg_zero] using hd1
        simpa only [Function.comp_def, neg_one_smul] using
          hd1'.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa [zero_smul, lieExp_zero] using hasDerivAt_iff_tendsto_slope_zero.mp hd_neg
    have h_exp_cont : Tendsto (fun h : ℝ ↦ lieExp (-h • X)) (𝓝[≠] 0) (𝓝 (1 : G)) := by
      have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
        finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
      have hc : Continuous fun h : ℝ ↦ lieExp (-h • X) :=
        (contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp
          (continuous_neg.smul continuous_const)
      simpa [zero_smul, lieExp_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1_act : Tendsto
        (fun h : ℝ ↦ π₂ (lieExp (-h • X)) (h⁻¹ • (T (π₁ (lieExp (h • X)) u) - T u)))
        (𝓝[≠] 0) (𝓝 (T (smoothLieDeriv X π₁ u))) := by
      have hpair := h_exp_cont.prodMk_nhds h1
      have hact := ((ContRepresentation.isJointlyContinuous_iff.mp hπ₂).tendsto
        (1, T (smoothLieDeriv X π₁ u))).comp hpair
      simpa only [Function.comp_def, map_one, one_apply_eq_self] using hact
    have hsum : Tendsto
        (fun h : ℝ ↦ π₂ (lieExp (-s • X))
          (π₂ (lieExp (-h • X)) (h⁻¹ • (T (π₁ (lieExp (h • X)) u) - T u)) +
            h⁻¹ • (π₂ (lieExp (-h • X)) (T u) - T u)))
        (𝓝[≠] 0) (𝓝 0) := by
      have hinner := h1_act.add h2
      rw [hT u, add_neg_cancel] at hinner
      simpa only [Function.comp_def, map_zero] using
        ((π₂ (lieExp (-s • X))).continuous.tendsto 0).comp hinner
    refine hsum.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    have hstep1 : lieExp ((s + h) • X) = lieExp (h • X) * lieExp (s • X) := by
      rw [add_comm, lieExp_add_smul]
    have hstep2 : lieExp (-(s + h) • X) = lieExp (-s • X) * lieExp (-h • X) := by
      rw [neg_add, lieExp_add_smul]
    have hsmul : ∀ (g : G) (c : ℝ) (w : V₂), π₂ g (c • w) = c • π₂ g w := fun g c w ↦
      ((π₂ g).restrictScalars ℝ).map_smul c w
    change π₂ (lieExp (-s • X))
        (π₂ (lieExp (-h • X)) (h⁻¹ • (T (π₁ (lieExp (h • X)) u) - T u)) +
          h⁻¹ • (π₂ (lieExp (-h • X)) (T u) - T u)) =
      h⁻¹ • (π₂ (lieExp (-(s + h) • X)) (T (π₁ (lieExp ((s + h) • X)) v)) -
        π₂ (lieExp (-s • X)) (T (π₁ (lieExp (s • X)) v)))
    rw [hstep1, hstep2]
    have hπ1 : π₁ (lieExp (h • X) * lieExp (s • X)) v = π₁ (lieExp (h • X)) u := by
      rw [map_mul]; rfl
    rw [hπ1, map_add, hsmul, hsmul, hsmul, ← smul_add]
    congr 1
    rw [map_mul]
    change π₂ (lieExp (-s • X)) (π₂ (lieExp (-h • X)) (T (π₁ (lieExp (h • X)) u) - T u)) +
        π₂ (lieExp (-s • X)) (π₂ (lieExp (-h • X)) (T u) - T u) =
      π₂ (lieExp (-s • X)) (π₂ (lieExp (-h • X)) (T (π₁ (lieExp (h • X)) u))) -
        π₂ (lieExp (-s • X)) (T u)
    rw [map_sub, map_sub, map_sub]
    abel
  have hconst : γ t = γ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv0 s).differentiableAt)
      (fun s ↦ (hderiv0 s).deriv) t 0
  have h0 : γ 0 = T v := by simp [γ]
  rw [h0] at hconst
  calc T (π₁ (lieExp (t • X)) v)
      = π₂ (lieExp (t • X)) (π₂ (lieExp (-t • X)) (T (π₁ (lieExp (t • X)) v))) := by
        change T (π₁ (lieExp (t • X)) v) =
          (π₂ (lieExp (t • X)) * π₂ (lieExp (-t • X))) (T (π₁ (lieExp (t • X)) v))
        rw [← map_mul, ← lieExp_add_smul, add_neg_cancel, zero_smul, lieExp_zero,
          map_one, one_apply_eq_self]
    _ = π₂ (lieExp (t • X)) (T v) := by
        change π₂ (lieExp (t • X)) (γ t) = π₂ (lieExp (t • X)) (T v)
        rw [hconst]

end DerivedActionAndLifting

end PaperLib.RepresentationTheory.Reductive.CasselmanWallach
