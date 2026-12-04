module

public import PaperLib.Geometry.MetricMagnitude.Compact

import PaperLib.Geometry.MetricMagnitude.FiniteDimL1
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Leinster–Meckes Finite-Dimensional $L_1$-Subspace Magnitude Theorem

This module proves unconditionally (under standard Lean axioms) the theorem of Leinster and
Meckes on the finite magnitude and one-point property of compact subsets of finite-dimensional
subspaces of $L_1([0, 1])$, deduced from the general measure-space theorem
`Metric.hasFiniteMagAt_and_onePointProperty_finiteDim_lp_one` in
`PaperLib.Geometry.MetricMagnitude.FiniteDimL1`, together with standard corollaries, base cases,
and hypothesis-sharpness counterexamples.

## Main declarations

* `Metric.leinsterMeckes_finiteDim_L1_compact_hasFiniteMag_and_onePointProperty`: unconditional
  theorem (Leinster–Meckes 2023, Theorem 3.1) stating that every compact subset of a
  finite-dimensional vector subspace of $L_1([0, 1])$ has finite magnitude and (when nonempty)
  satisfies the one-point property.
* `Metric.hasFiniteMag_of_subset_finiteDim_L1`,
  `Metric.hasOnePointProperty_of_subset_finiteDim_L1`: formulations for compact subsets of
  $L_1([0, 1])$ contained in a finite-dimensional subspace.
* `Metric.hasFiniteMag_of_linearIsometryEquiv_finiteDim_L1`,
  `Metric.hasOnePointProperty_of_linearIsometryEquiv_finiteDim_L1`,
  `Metric.hasFiniteMag_closedBall_of_linearIsometryEquiv_finiteDim_L1`: transfer along linear
  isometric equivalences onto finite-dimensional subspaces of $L_1([0, 1])$, including closed
  balls.
* `Metric.hasFiniteMag_and_onePointProperty_singleton_L1`,
  `Metric.hasFiniteMag_and_onePointProperty_Icc_zero_one_embedding_L1`,
  `Metric.exists_linearIsometry_real_L1_hasFiniteMag_and_onePointProperty`: explicit base cases for
  singletons and $[0, 1]$-embeddings in $L_1([0, 1])$ (with explicit witness via
  `Metric.piLpOneToLpOneIcc`).
* `Metric.not_hasFiniteMag_range_linearIsometry_real_L1`,
  `Metric.not_isCompact_closedBall_lp_one_Icc`: sharpness counterexamples showing that neither
  compactness nor finite-dimensionality can be dropped.
-/

@[expose] public section

namespace Metric

open scoped ENNReal

/-! ### Leinster–Meckes finite-dimensional $L_1([0, 1])$ magnitude and one-point property -/

/-- **Leinster–Meckes finite-dimensional $L_1$ magnitude and one-point property**: every
compact subset of a finite-dimensional vector subspace of $L_1([0, 1])$ has finite magnitude
and (when nonempty) satisfies the one-point property (Leinster–Meckes 2023). -/
theorem leinsterMeckes_finiteDim_L1_compact_hasFiniteMag_and_onePointProperty
    (W : Submodule ℝ (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))))
    [FiniteDimensional ℝ W] {K : Set W} (hK : IsCompact K) :
    HasFiniteMag K ∧ (K.Nonempty → HasOnePointProperty K) :=
  let h := hasFiniteMagAt_and_onePointProperty_finiteDim_lp_one
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) W hK
  ⟨h.1 zero_le_one, h.2⟩

/-! ### Standard corollaries -/

/-- Every compact subset of $L_1([0, 1])$ contained in a finite-dimensional subspace has finite
magnitude. -/
theorem hasFiniteMag_of_subset_finiteDim_L1
    (W : Submodule ℝ (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))))
    [FiniteDimensional ℝ W]
    {K : Set (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))}
    (hKW : K ⊆ (W : Set _)) (hK : IsCompact K) :
    HasFiniteMag K := by
  let K₀ : Set W := ((↑) : W → _) ⁻¹' K
  have himg : ((↑) : W → _) '' K₀ = K := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right, K₀]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hKW hx, hx⟩⟩
  have hK₀ : IsCompact K₀ := Subtype.isCompact_iff.mpr (himg.symm ▸ hK)
  have hfin :=
    (leinsterMeckes_finiteDim_L1_compact_hasFiniteMag_and_onePointProperty W hK₀).1
  rw [← himg]
  exact (isometry_subtype_coe.hasFiniteMag_image K₀).mpr hfin

/-- Every nonempty compact subset of $L_1([0, 1])$ contained in a finite-dimensional subspace
satisfies the one-point property. -/
theorem hasOnePointProperty_of_subset_finiteDim_L1
    (W : Submodule ℝ (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))))
    [FiniteDimensional ℝ W]
    {K : Set (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))}
    (hKW : K ⊆ (W : Set _)) (hK : IsCompact K) (hKne : K.Nonempty) :
    HasOnePointProperty K := by
  let K₀ : Set W := ((↑) : W → _) ⁻¹' K
  have himg : ((↑) : W → _) '' K₀ = K := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right, K₀]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hKW hx, hx⟩⟩
  have hK₀ : IsCompact K₀ := Subtype.isCompact_iff.mpr (himg.symm ▸ hK)
  have hK₀ne : K₀.Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    exact ⟨⟨x, hKW hx⟩, hx⟩
  have hopp :=
    (leinsterMeckes_finiteDim_L1_compact_hasFiniteMag_and_onePointProperty W hK₀).2 hK₀ne
  rw [← himg]
  exact (isometry_subtype_coe.hasOnePointProperty_image_iff K₀).mpr hopp

/-- Every compact subset of a real normed space linearly isometric to a finite-dimensional
subspace of $L_1([0, 1])$ has finite magnitude. -/
theorem hasFiniteMag_of_linearIsometryEquiv_finiteDim_L1
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Submodule ℝ (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))}
    [FiniteDimensional ℝ W] (e : V ≃ₗᵢ[ℝ] W) {K : Set V} (hK : IsCompact K) :
    HasFiniteMag K :=
  (e.isometry.hasFiniteMag_image K).mp
    (leinsterMeckes_finiteDim_L1_compact_hasFiniteMag_and_onePointProperty W
      (hK.image e.continuous)).1

/-- Every nonempty compact subset of a real normed space linearly isometric to a finite-dimensional
subspace of $L_1([0, 1])$ satisfies the one-point property. -/
theorem hasOnePointProperty_of_linearIsometryEquiv_finiteDim_L1
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Submodule ℝ (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))}
    [FiniteDimensional ℝ W] (e : V ≃ₗᵢ[ℝ] W) {K : Set V} (hK : IsCompact K)
    (hKne : K.Nonempty) :
    HasOnePointProperty K :=
  (e.isometry.hasOnePointProperty_image_iff K).mp
    ((leinsterMeckes_finiteDim_L1_compact_hasFiniteMag_and_onePointProperty W
      (hK.image e.continuous)).2 (hKne.image e))

/-- Every closed ball in a real normed space linearly isometric to a finite-dimensional subspace of
$L_1([0, 1])$ has finite magnitude. -/
theorem hasFiniteMag_closedBall_of_linearIsometryEquiv_finiteDim_L1
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Submodule ℝ (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))}
    [FiniteDimensional ℝ W] (e : V ≃ₗᵢ[ℝ] W) (x : V) (r : ℝ) :
    HasFiniteMag (closedBall x r) := by
  have : FiniteDimensional ℝ V := e.symm.toLinearEquiv.finiteDimensional
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  exact hasFiniteMag_of_linearIsometryEquiv_finiteDim_L1 e (isCompact_closedBall x r)

/-! ### Base cases and hypothesis-sharpness counterexamples -/

/-- Base case (under standard Lean axioms): every singleton in $L_1([0, 1])$ has finite magnitude
  and
satisfies the one-point property. -/
theorem hasFiniteMag_and_onePointProperty_singleton_L1
    (x : MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    HasFiniteMag ({x} : Set _) ∧ HasOnePointProperty ({x} : Set _) :=
  ⟨hasFiniteMag_singleton x, hasOnePointProperty_singleton x⟩

/-- Base case (under standard Lean axioms): for every linear isometry $f : \mathbb{R}
\to_{\mathrm{li}} L_1([0, 1])$,
the embedded unit interval $f([0, 1])$ has finite magnitude and satisfies the one-point property. -/
theorem hasFiniteMag_and_onePointProperty_Icc_zero_one_embedding_L1
    (f : ℝ →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    HasFiniteMag (f '' Set.Icc (0 : ℝ) 1) ∧ HasOnePointProperty (f '' Set.Icc (0 : ℝ) 1) :=
  ⟨(f.isometry.hasFiniteMag_image _).mpr (hasFiniteMagAt_Icc_zero_one zero_le_one),
    (f.isometry.hasOnePointProperty_image_iff _).mpr hasOnePointProperty_Icc_zero_one⟩

private def realToPiLpOne : ℝ →ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 1 ↦ ℝ) where
  toFun r := WithLp.toLp 1 (fun _ ↦ r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' r := by
    rw [PiLp.norm_eq_of_L1]
    simp only [Fin.sum_univ_one]
    rfl

/-- Under standard Lean axioms, inhabitant witness for $[0, 1]$-embeddings into $L_1([0, 1])$ via
`Metric.piLpOneToLpOneIcc`. -/
theorem exists_linearIsometry_real_L1_hasFiniteMag_and_onePointProperty :
    ∃ f : ℝ →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasFiniteMag (f '' Set.Icc (0 : ℝ) 1) ∧ HasOnePointProperty (f '' Set.Icc (0 : ℝ) 1) :=
  ⟨(piLpOneToLpOneIcc 1).comp realToPiLpOne,
    hasFiniteMag_and_onePointProperty_Icc_zero_one_embedding_L1 _⟩

/-- Sharpness (under standard Lean axioms) counterexample (dropping compactness): for every linear
isometry
$f : \mathbb{R} \to_{\mathrm{li}} L_1([0, 1])$, its full range $f(\mathbb{R})$ does not have
finite magnitude, even though it is a $1$-dimensional subspace. -/
theorem not_hasFiniteMag_range_linearIsometry_real_L1
    (f : ℝ →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ¬ HasFiniteMag (Set.range f) := by
  rw [← Set.image_univ, f.isometry.hasFiniteMag_image]
  exact not_hasFiniteMag_univ_real

private noncomputable def dyadicSlice (n : ℕ) : Set ℝ :=
  Set.Ico ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n)

private lemma dyadicSlice_subset_Icc (n : ℕ) : dyadicSlice n ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  refine ⟨le_trans (by positivity) ht.1, ht.2.le.trans ?_⟩
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma pairwise_disjoint_dyadicSlice : Pairwise (Function.onFun Disjoint dyadicSlice) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro t htm htn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
    linarith [htm.1, htn.2]
  · have hle : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
    linarith [htn.1, htm.2]

private lemma volume_Icc_dyadicSlice (n : ℕ) :
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) (dyadicSlice n) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
  rw [dyadicSlice, MeasureTheory.Measure.restrict_apply measurableSet_Ico, ← dyadicSlice,
    Set.inter_eq_left.mpr (dyadicSlice_subset_Icc n), dyadicSlice, Real.volume_Ico]
  congr 1
  ring

private noncomputable def dyadicNormalizedLp (n : ℕ) :
    MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  MeasureTheory.indicatorConstLp 1
    (measurableSet_Ico (a := (1 / 2 : ℝ) ^ (n + 1)) (b := (1 / 2 : ℝ) ^ n))
    (MeasureTheory.measure_ne_top _ _) ((2 : ℝ) ^ (n + 1))

private lemma norm_dyadicNormalizedLp (n : ℕ) : ‖dyadicNormalizedLp n‖ = 1 := by
  rw [dyadicNormalizedLp, MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num),
    ENNReal.toReal_one, div_one, Real.rpow_one, MeasureTheory.measureReal_def,
    ← dyadicSlice, volume_Icc_dyadicSlice n, ENNReal.toReal_ofReal (by positivity),
    Real.norm_of_nonneg (by positivity), ← mul_pow]
  norm_num

private lemma dist_dyadicNormalizedLp {m n : ℕ} (hmn : m ≠ n) :
    dist (dyadicNormalizedLp m) (dyadicNormalizedLp n) = 2 := by
  let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  let f : ℝ → ℝ :=
    (dyadicSlice m).indicator (fun _ ↦ (2 : ℝ) ^ (m + 1)) -
      (dyadicSlice n).indicator (fun _ ↦ (2 : ℝ) ^ (n + 1))
  have hae : ⇑(dyadicNormalizedLp m - dyadicNormalizedLp n) =ᵐ[μ] f := by
    filter_upwards [MeasureTheory.Lp.coeFn_sub (dyadicNormalizedLp m) (dyadicNormalizedLp n),
      MeasureTheory.indicatorConstLp_coeFn (μ := μ) (p := 1)
        (hs := measurableSet_Ico (a := (1 / 2 : ℝ) ^ (m + 1)) (b := (1 / 2 : ℝ) ^ m))
        (hμs := MeasureTheory.measure_ne_top _ _) (c := (2 : ℝ) ^ (m + 1)),
      MeasureTheory.indicatorConstLp_coeFn (μ := μ) (p := 1)
        (hs := measurableSet_Ico (a := (1 / 2 : ℝ) ^ (n + 1)) (b := (1 / 2 : ℝ) ^ n))
        (hμs := MeasureTheory.measure_ne_top _ _) (c := (2 : ℝ) ^ (n + 1))] with t hsub hm hn
    rw [hsub, Pi.sub_apply]
    dsimp only [dyadicNormalizedLp]
    rw [hm, hn]
    rfl
  have hsm : MeasureTheory.AEStronglyMeasurable f μ := by
    refine MeasureTheory.AEStronglyMeasurable.sub ?_ ?_ <;>
      exact (MeasureTheory.aestronglyMeasurable_const).indicator measurableSet_Ico
  have hnorm : ∀ t : ℝ, ‖f t‖ =
      (dyadicSlice m).indicator (fun _ ↦ (2 : ℝ) ^ (m + 1)) t +
        (dyadicSlice n).indicator (fun _ ↦ (2 : ℝ) ^ (n + 1)) t := by
    intro t
    rw [Real.norm_eq_abs]
    dsimp only [f, Pi.sub_apply]
    by_cases htm : t ∈ dyadicSlice m
    · have htn : t ∉ dyadicSlice n :=
        Set.disjoint_left.mp (pairwise_disjoint_dyadicSlice hmn) htm
      simp only [Set.indicator_of_mem htm, Set.indicator_of_notMem htn, sub_zero, add_zero]
      exact abs_of_nonneg (by positivity)
    · by_cases htn : t ∈ dyadicSlice n
      · simp only [Set.indicator_of_notMem htm, Set.indicator_of_mem htn, zero_sub, zero_add,
          abs_neg]
        exact abs_of_nonneg (by positivity)
      · simp [htm, htn]
  have hint_m : MeasureTheory.Integrable
      ((dyadicSlice m).indicator (fun _ ↦ (2 : ℝ) ^ (m + 1))) μ :=
    (MeasureTheory.integrable_const _).indicator measurableSet_Ico
  have hint_n : MeasureTheory.Integrable
      ((dyadicSlice n).indicator (fun _ ↦ (2 : ℝ) ^ (n + 1))) μ :=
    (MeasureTheory.integrable_const _).indicator measurableSet_Ico
  rw [dist_eq_norm, MeasureTheory.Lp.norm_def, MeasureTheory.eLpNorm_congr_ae hae,
    MeasureTheory.toReal_eLpNorm, MeasureTheory.lpNorm_one_eq_integral_norm hsm]
  simp_rw [hnorm]
  rw [MeasureTheory.integral_add hint_m hint_n]
  have hint_eval : ∀ k : ℕ,
      ∫ t, (dyadicSlice k).indicator (fun _ ↦ (2 : ℝ) ^ (k + 1)) t ∂μ = 1 := fun k ↦ by
    rw [dyadicSlice, MeasureTheory.integral_indicator measurableSet_Ico,
      MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      ← dyadicSlice, volume_Icc_dyadicSlice k, ENNReal.toReal_ofReal (by positivity), ← mul_pow]
    norm_num
  rw [hint_eval m, hint_eval n]
  norm_num

/-- Sharpness (under standard Lean axioms) counterexample (dropping finite-dimensionality): the unit
closed ball in $L_1([0, 1])$ is not compact, witnessed by the sequence of normalized dyadic
indicators $2^{n+1} \cdot \mathbf{1}_{[2^{-(n+1)}, 2^{-n}]}$ at mutual distance $2$. -/
theorem not_isCompact_closedBall_lp_one_Icc :
    ¬ IsCompact (closedBall
      (0 : MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) 1) := by
  intro hcomp
  obtain ⟨t, ht_fin, ht⟩ := (totallyBounded_iff.mp hcomp.totallyBounded) 1 zero_lt_one
  have hmem : ∀ n : ℕ, ∃ y ∈ t, dist (dyadicNormalizedLp n) y < 1 := fun n ↦ by
    have hball : dyadicNormalizedLp n ∈
        closedBall (0 : MeasureTheory.Lp ℝ 1
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_dyadicNormalizedLp]
    obtain ⟨y, hy⟩ := Set.mem_iUnion₂.mp (ht hball)
    exact ⟨y, hy.1, mem_ball.mp hy.2⟩
  choose φ hφt hφdist using hmem
  have hfin : Finite ↥t := ht_fin.to_subtype
  obtain ⟨m, n, hmn, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨φ k, hφt k⟩ : ↥t))
  have hφeq : φ m = φ n := congrArg Subtype.val heq
  have hdist_lt : dist (dyadicNormalizedLp m) (dyadicNormalizedLp n) < 2 := by
    calc dist (dyadicNormalizedLp m) (dyadicNormalizedLp n)
        ≤ dist (dyadicNormalizedLp m) (φ m) + dist (dyadicNormalizedLp n) (φ m) :=
          dist_triangle_right _ _ _
      _ = dist (dyadicNormalizedLp m) (φ m) + dist (dyadicNormalizedLp n) (φ n) := by rw [hφeq]
      _ < 1 + 1 := add_lt_add (hφdist m) (hφdist n)
      _ = 2 := by norm_num
  linarith [dist_dyadicNormalizedLp hmn]

end Metric
