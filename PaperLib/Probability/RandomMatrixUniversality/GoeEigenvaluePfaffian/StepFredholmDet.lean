/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.FredholmKernel
public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.HermiteVolterra
public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.OrderedDensity
public import PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit

import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreLOEDet
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-! # GOE Step-Function Generating Function and Scalar Fredholm Determinant Factorization
This module establishes the finite-`N` (`N = 2 * (m + 1)`) scalar Fredholm determinant
factorization for the squared GOE multiplicative step-weight generating function associated with
any finite step function `goeStepFunc γ u v` supported in `(a, ∞)`.

## Main declarations
* `ProbabilityTheory.goeStepSet`, `ProbabilityTheory.goeClipEnd`, `ProbabilityTheory.goeStepFunc`,
  `ProbabilityTheory.goeStepFunc_mem_Ico`, `ProbabilityTheory.abs_one_sub_goeStepFunc_le_one`:
  bounded and unbounded half-open step intervals `(u, v₀]` / `(u, ∞)` and finite step functions.
* `ProbabilityTheory.hermiteGOE_ratio_sq_eq_det_skewGram`,
  `ProbabilityTheory.integral_goe_rescaled_prod_sq_eq_det_skewGram`: de Bruijn skew-Gram
  determinant ratio identity for `goeRescaledSymmWeight` and squared GOE product expectations.
* `ProbabilityTheory.hermiteGOECoeff`, `ProbabilityTheory.hermiteSubKernel`,
  `ProbabilityTheory.goeStepSubKernelDiff`, `ProbabilityTheory.goeStepVolterraDiff`,
  `ProbabilityTheory.goeStepQKernel`, `ProbabilityTheory.goeStepLeftVec`,
  `ProbabilityTheory.goeStepRightVec`, `ProbabilityTheory.goeStepLastMoment`,
  `ProbabilityTheory.goeStepPKernel`: step-endpoint scalar Fredholm kernels and rank-one terms
  built from `hermiteKernel N`, `ψ_{N - 1}`, `V_{N - 2}`, `V_{N - 1}`, and `I_{N - 2}`.
* `ProbabilityTheory.det_skewGram_stepWeight_eq_fredholmDet`,
  `ProbabilityTheory.hermiteGOE_stepWeight_ratio_sq_eq_fredholmDet`,
  `ProbabilityTheory.integral_goe_stepWeight_sq_eq_fredholmDet`,
  `ProbabilityTheory.one_sub_goeStepFunc_singleRay`,
  `ProbabilityTheory.goeStepQKernel_singleRay_of_gt`,
  `ProbabilityTheory.hermiteGOE_maxWeight_ratio_sq_eq_fredholmDet`,
  `ProbabilityTheory.exists_nontrivial_goeStepFunc`,
  `ProbabilityTheory.hermiteGOE_stepWeight_ratio_pos_witness`: finite-`N` step-weight and
  single-ray scalar Fredholm determinant identities, plus concrete non-vacuity witnesses.

## Source correspondence
Under standard Lean axioms, finite-`N` GOE step-weight skew-Gram to scalar Fredholm determinant
reduction for the real symmetric Gaussian Orthogonal Ensemble.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set TauCeti.Probability
open scoped Matrix Topology

namespace ProbabilityTheory

/-! ### Step intervals and step functions on `(a, ∞)` -/

/-- Step interval `Set.Ioc u v₀` when `v = some v₀`, and `Set.Ioi u` when `v = none`. -/
def goeStepSet (u : ℝ) (v : Option ℝ) : Set ℝ :=
  match v with | some v₀ => Set.Ioc u v₀ | none => Set.Ioi u

/-- Definitional expansion of `ProbabilityTheory.goeStepSet`. -/
theorem goeStepSet_def (u : ℝ) (v : Option ℝ) :
    goeStepSet u v = match v with | some v₀ => Set.Ioc u v₀ | none => Set.Ioi u := by rfl

@[simp, grind =] theorem goeStepSet_some (u v₀ : ℝ) : goeStepSet u (some v₀) = Set.Ioc u v₀ := by
  rfl

@[simp, grind =] theorem goeStepSet_none (u : ℝ) : goeStepSet u none = Set.Ioi u := by rfl

/-- Every `goeStepSet u v` is Borel measurable. -/
theorem measurableSet_goeStepSet (u : ℝ) (v : Option ℝ) : MeasurableSet (goeStepSet u v) := by
  cases v <;> simp [measurableSet_Ioc, measurableSet_Ioi]

/-- Whenever `a ≤ u`, `goeStepSet u v` is contained in `Set.Ioi a`. -/
theorem goeStepSet_subset_Ioi {a u : ℝ} {v : Option ℝ} (hau : a ≤ u) :
    goeStepSet u v ⊆ Set.Ioi a := by
  cases v with
  | some _ => exact fun _ hx ↦ lt_of_le_of_lt hau hx.1
  | none => exact Set.Ioi_subset_Ioi hau

/-- Clipped upper endpoint `min y v₀` for `v = some v₀`, and `y` for `v = none`. -/
def goeClipEnd (y : ℝ) (v : Option ℝ) : ℝ :=
  match v with | some v₀ => min y v₀ | none => y

/-- Definitional expansion of `ProbabilityTheory.goeClipEnd`. -/
theorem goeClipEnd_def (y : ℝ) (v : Option ℝ) :
    goeClipEnd y v = match v with | some v₀ => min y v₀ | none => y := by rfl

@[simp, grind =] theorem goeClipEnd_some (y v₀ : ℝ) : goeClipEnd y (some v₀) = min y v₀ := by rfl

@[simp, grind =] theorem goeClipEnd_none (y : ℝ) : goeClipEnd y none = y := by rfl

/-- Exact intersection of `Set.Ioc a y` with `goeStepSet u v` when `a ≤ u`. -/
theorem Ioc_inter_goeStepSet {a u y : ℝ} {v : Option ℝ} (hau : a ≤ u) :
    Set.Ioc a y ∩ goeStepSet u v = if u < y then Set.Ioc u (goeClipEnd y v) else ∅ := by
  cases v with
  | none =>
      by_cases huy : u < y <;> simp only [goeStepSet_none, goeClipEnd_none, huy, ↓reduceIte] <;>
        ext t <;> simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, Set.mem_empty_iff_false,
          iff_false]
      · exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨lt_of_le_of_lt hau h.1, h.2⟩, h.1⟩⟩
      · exact fun h ↦ huy (lt_of_lt_of_le h.2 h.1.2)
  | some v₀ =>
      by_cases huy : u < y <;> simp only [goeStepSet_some, goeClipEnd_some, huy, ↓reduceIte] <;>
        ext t <;> simp only [Set.mem_inter_iff, Set.mem_Ioc, le_min_iff, Set.mem_empty_iff_false,
          iff_false]
      · exact ⟨fun h ↦ ⟨h.2.1, h.1.2, h.2.2⟩, fun h ↦ ⟨⟨lt_of_le_of_lt hau h.1, h.2.1⟩, h.1, h.2.2⟩⟩
      · exact fun h ↦ huy (lt_of_lt_of_le h.2.1 h.1.2)

/-- Almost-everywhere characterization of `goeStepSet u v ∩ Set.Iio y` under Lebesgue measure. -/
theorem goeStepSet_inter_Iio_ae_eq (u : ℝ) (v : Option ℝ) (y : ℝ) :
    (goeStepSet u v ∩ Set.Iio y : Set ℝ) =ᵐ[volume]
      if u < y then Set.Ioc u (goeClipEnd y v) else ∅ := by
  cases v with
  | none =>
      by_cases huy : u < y <;> simp only [goeStepSet_none, goeClipEnd_none, huy, ↓reduceIte]
      · rw [Set.Ioi_inter_Iio]; exact MeasureTheory.Ioo_ae_eq_Ioc
      · rw [show Set.Ioi u ∩ Set.Iio y = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun t ⟨h1, h2⟩ ↦ huy (lt_trans h1 h2)]
  | some v₀ =>
      by_cases huy : u < y <;> simp only [goeStepSet_some, goeClipEnd_some, huy, ↓reduceIte]
      · by_cases hy_le : y ≤ v₀
        · rw [show Set.Ioc u v₀ ∩ Set.Iio y = Set.Ioo u y from Set.ext fun t ↦
            ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, le_trans h.2.le hy_le⟩, h.2⟩⟩,
            min_eq_left hy_le]; exact MeasureTheory.Ioo_ae_eq_Ioc
        · have hv_lt := lt_of_not_ge hy_le
          rw [show Set.Ioc u v₀ ∩ Set.Iio y = Set.Ioc u v₀ from Set.ext fun t ↦
            ⟨And.left, fun h ↦ ⟨h, lt_of_le_of_lt h.2 hv_lt⟩⟩, min_eq_right hv_lt.le]
      · rw [show Set.Ioc u v₀ ∩ Set.Iio y = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun t ⟨h1, h2⟩ ↦ huy (lt_trans h1.1 h2)]

/-- Finite step function `φ(x) = ∑ r : Fin p, γ r * 1_{goeStepSet (u r) (v r)}(x)` on `ℝ`. -/
def goeStepFunc {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) (x : ℝ) : ℝ :=
  ∑ r : Fin p, γ r * (goeStepSet (u r) (v r)).indicator (1 : ℝ → ℝ) x

/-- Definitional expansion of `ProbabilityTheory.goeStepFunc`. -/
theorem goeStepFunc_def {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) (x : ℝ) :
    goeStepFunc γ u v x =
      ∑ r : Fin p, γ r * (goeStepSet (u r) (v r)).indicator (1 : ℝ → ℝ) x := by rfl

@[simp, grind =] theorem goeStepFunc_zero_card (γ : Fin 0 → ℝ) (u : Fin 0 → ℝ)
    (v : Fin 0 → Option ℝ) (x : ℝ) : goeStepFunc γ u v x = 0 := by simp [goeStepFunc_def]

/-- `goeStepFunc γ u v` is Borel measurable. -/
theorem measurable_goeStepFunc {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) :
    Measurable (goeStepFunc γ u v) := by
  unfold goeStepFunc; exact Finset.measurable_sum _ fun r _ ↦
    measurable_const.mul (measurable_const.indicator (measurableSet_goeStepSet (u r) (v r)))

/-- Uniform `ℓ¹` bound `|goeStepFunc γ u v x| ≤ ∑ r, |γ r|`. -/
theorem abs_goeStepFunc_le {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) (x : ℝ) :
    |goeStepFunc γ u v x| ≤ ∑ r : Fin p, |γ r| := by
  rw [goeStepFunc_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul]; by_cases hx : x ∈ goeStepSet (u r) (v r) <;> simp [hx]

/-- When all step left-endpoints satisfy `a ≤ u r`, `goeStepFunc γ u v x = 0` for all `x ≤ a`. -/
theorem goeStepFunc_eq_zero_of_le {p : ℕ} {a : ℝ} {γ : Fin p → ℝ} {u : Fin p → ℝ}
    {v : Fin p → Option ℝ} (hu : ∀ r, a ≤ u r) {x : ℝ} (hx : x ≤ a) :
    goeStepFunc γ u v x = 0 := by
  rw [goeStepFunc_def]; exact Finset.sum_eq_zero fun r _ ↦ by
    simp [Set.indicator_of_notMem fun hm ↦ not_lt_of_ge hx (goeStepSet_subset_Ioi (hu r) hm)]

/-- For pairwise disjoint step sets with weights `γ r ∈ [0, 1)`, `goeStepFunc γ u v` takes values
strictly in `[0, 1)`. -/
theorem goeStepFunc_mem_Ico {p : ℕ} {γ : Fin p → ℝ} {u : Fin p → ℝ} {v : Fin p → Option ℝ}
    (hdisj : Pairwise (fun r s ↦ Disjoint (goeStepSet (u r) (v r)) (goeStepSet (u s) (v s))))
    (hγ : ∀ r, γ r ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) :
    0 ≤ goeStepFunc γ u v x ∧ goeStepFunc γ u v x < 1 := by
  classical
  rw [goeStepFunc_def]; by_cases hex : ∃ r : Fin p, x ∈ goeStepSet (u r) (v r)
  · obtain ⟨r₀, hr₀⟩ := hex
    rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by
      simp [Set.indicator_of_notMem fun hmr ↦ Set.disjoint_left.mp (hdisj hne) hmr hr₀])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simpa [Set.indicator_of_mem hr₀] using hγ r₀
  · push Not at hex
    rw [Finset.sum_eq_zero fun r _ ↦ by simp [Set.indicator_of_notMem (hex r)]]
    exact ⟨le_rfl, zero_lt_one⟩

/-- For pairwise disjoint step sets with weights `γ r ∈ [0, 1)`, `|1 - goeStepFunc γ u v x| ≤ 1`. -/
theorem abs_one_sub_goeStepFunc_le_one {p : ℕ} {γ : Fin p → ℝ} {u : Fin p → ℝ}
    {v : Fin p → Option ℝ}
    (hdisj : Pairwise (fun r s ↦ Disjoint (goeStepSet (u r) (v r)) (goeStepSet (u s) (v s))))
    (hγ : ∀ r, γ r ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) :
    |1 - goeStepFunc γ u v x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := goeStepFunc_mem_Ico hdisj hγ x
  rw [abs_of_pos (sub_pos.mpr h1)]; linarith

/-! ### Hermite--GOE skew-Gram determinant ratio identity -/

private lemma integrable_mul_hermiteFunction_of_bdd {w : ℝ → ℝ} (hw_meas : Measurable w)
    {C : ℝ} (hw_bd : ∀ x, |w x| ≤ C) (k : ℕ) :
    Integrable (fun x : ℝ ↦ w x * TauCeti.hermiteFunction k x) volume := by
  have hint := TauCeti.integrable_hermiteFunction k
  refine (hint.norm.const_mul C).mono'
    (hw_meas.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
  filter_upwards with x; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hw_bd x) (abs_nonneg _)

private lemma hermiteGOE_debruijn_sq_eq_det (m : ℕ) {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_bd : ∃ C, ∀ x, |w x| ≤ C) :
    let N := 2 * (m + 1)
    ((((2 : ℝ) ^ (m + 1) * (N.factorial : ℝ))⁻¹ * hermitePolyDetConst N) *
        ∫ x : Fin N → ℝ, (∏ j : Fin N, w (x j)) * goeRescaledSymmWeight x ∂volume) ^ 2 =
      (skewGram Set.univ
        (fun k : Fin N ↦ fun x ↦ w x * TauCeti.hermiteFunction k.val x)).det := by
  intro N; obtain ⟨C, hC⟩ := hw_bd
  let ψw : Fin N → ℝ → ℝ := fun k x ↦ w x * TauCeti.hermiteFunction k.val x
  have hdb := debruijn_sq_integral_eq_det (m := m + 1) (s := Set.univ) MeasurableSet.univ
    (f := ψw) (fun k ↦ (integrable_mul_hermiteFunction_of_bdd hw_meas hC k.val).integrableOn)
  rw [show Set.univ.pi (fun _ : Fin N ↦ (Set.univ : Set ℝ)) = Set.univ by ext x; simp,
    MeasureTheory.setIntegral_univ, show ∫ x : Fin N → ℝ,
      (Matrix.of fun i j : Fin N ↦ ψw i (x j)).det *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) ∂volume =
      hermitePolyDetConst N *
        ∫ x : Fin N → ℝ, (∏ j : Fin N, w (x j)) * goeRescaledSymmWeight x ∂volume by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [ψw]; rw [det_mul_hermiteFunction_mul_realSign_eq, goeRescaledSymmWeight_def]
        ring), ← mul_assoc] at hdb
  exact hdb

/-- **Exact weighted skew-Gram ratio identity**: for even `N = 2 * (m + 1)` and any bounded
measurable weight `w : ℝ → ℝ`, the squared expectation ratio of `∏ j, w (x j)` under
`goeRescaledSymmWeight` equals `(hermiteTridiagInv N).det * det(skewGram Set.univ (w · ψ))`. -/
theorem hermiteGOE_ratio_sq_eq_det_skewGram (m : ℕ) {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_bd : ∃ C, ∀ x, |w x| ≤ C) :
    let N := 2 * (m + 1)
    ((∫ x : Fin N → ℝ, (∏ j : Fin N, w (x j)) * goeRescaledSymmWeight x ∂volume) /
        (∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume)) ^ 2 =
      (hermiteTridiagInv N).det *
        (skewGram Set.univ
          (fun k : Fin N ↦ fun x ↦ w x * TauCeti.hermiteFunction k.val x)).det := by
  intro N; have hN1 : 1 ≤ N := by dsimp [N]; omega
  let A_inf := skewGram Set.univ (fun k : Fin N ↦ TauCeti.hermiteFunction k.val)
  let A_w := skewGram Set.univ (fun k : Fin N ↦ fun x ↦ w x * TauCeti.hermiteFunction k.val x)
  let J := hermiteTridiagInv N
  have hdb_w := hermiteGOE_debruijn_sq_eq_det m hw_meas hw_bd
  have hdb_1 := hermiteGOE_debruijn_sq_eq_det m (w := fun _ ↦ 1) measurable_const
    ⟨1, fun _ ↦ by simp⟩
  simp only [Finset.prod_const_one, one_mul] at hdb_1
  obtain ⟨_, hJA⟩ := skewGram_hermiteFunction_univ_mul_tridiagInv m
  have hJdet_Adet : J.det * A_inf.det = 1 := by
    rw [← Matrix.det_mul]; simpa [A_inf, J, N] using congrArg Matrix.det hJA
  let Knorm : ℝ := (((2 : ℝ) ^ (m + 1) * (N.factorial : ℝ))⁻¹ * hermitePolyDetConst N) ^ 2
  have hK_ne : Knorm ≠ 0 := pow_ne_zero 2 (mul_ne_zero (inv_ne_zero (mul_ne_zero (by positivity)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))) (hermitePolyDetConst_ne_zero N))
  let Z₀ : ℝ := ∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume
  let Zw : ℝ := ∫ x : Fin N → ℝ, (∏ j : Fin N, w (x j)) * goeRescaledSymmWeight x ∂volume
  change (Zw / Z₀) ^ 2 = J.det * A_w.det
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (integral_goeRescaledSymmWeight_pos N hN1).ne')]
  have hmul_1 : Knorm * Z₀ ^ 2 = A_inf.det := by dsimp only [Knorm, Z₀]; rw [← mul_pow]; exact hdb_1
  have hmul_w : Knorm * Zw ^ 2 = A_w.det := by dsimp only [Knorm, Zw]; rw [← mul_pow]; exact hdb_w
  refine mul_left_cancel₀ hK_ne ?_
  calc Knorm * Zw ^ 2 = A_w.det * (J.det * A_inf.det) := by rw [hmul_w, hJdet_Adet, mul_one]
    _ = Knorm * (J.det * A_w.det * Z₀ ^ 2) := by rw [← hmul_1]; ring

/-- **Squared GOE product expectation skew-Gram identity**: for even `N = 2 * (m + 1)` and any
bounded measurable weight `w : ℝ → ℝ`, the squared GOE expectation of `∏ i, w (x_i)` on the
Hermite-rescaled eigenvalues `x_i = √(N / 2) μ_i` equals
`(hermiteTridiagInv N).det * det(skewGram Set.univ (w · ψ))`. -/
theorem integral_goe_rescaled_prod_sq_eq_det_skewGram (m : ℕ) {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_bd : ∃ C, ∀ x, |w x| ≤ C) :
    let N := 2 * (m + 1)
    (∫ g, (∏ i : Fin N, w (Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i))) ∂(gaussianMatrixMeasure N)) ^ 2 =
      (hermiteTridiagInv N).det *
        (skewGram Set.univ
          (fun k : Fin N ↦ fun x ↦ w x * TauCeti.hermiteFunction k.val x)).det := by
  intro N; rw [integral_goe_rescaled_prod_eq N (by dsimp [N]; omega) hw_meas hw_bd]
  exact hermiteGOE_ratio_sq_eq_det_skewGram m hw_meas hw_bd

/-! ### Step-endpoint kernels built from `hermiteKernel N`, `ψ_{N-1}`, `V_{N-2}`, and `V_{N-1}` -/

/-- Exact scalar coefficient `c_N = (1 / 2) * √((N - 1) / 2) * I_{N - 2}` in the finite-`N` GOE
rank-one Fredholm determinant decomposition. -/
def hermiteGOECoeff (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * hermitePsiTotal (N - 2)

/-- Definitional expansion of `ProbabilityTheory.hermiteGOECoeff`. -/
theorem hermiteGOECoeff_def (N : ℕ) :
    hermiteGOECoeff N =
      (1 / 2 : ℝ) * Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * hermitePsiTotal (N - 2) := by rfl

@[simp, grind =] theorem hermiteGOECoeff_zero : hermiteGOECoeff 0 = 0 := by
  rw [hermiteGOECoeff_def]; simp

@[simp, grind =] theorem hermiteGOECoeff_one : hermiteGOECoeff 1 = 0 := by
  rw [hermiteGOECoeff_def]; simp

/-- Truncated Hermite kernel `K_{N - 1}(x, z) = K_N(x, z) - ψ_{N - 1}(x) ψ_{N - 1}(z)`. -/
def hermiteSubKernel (N : ℕ) (x z : ℝ) : ℝ :=
  hermiteKernel N x z - TauCeti.hermiteFunction (N - 1) x * TauCeti.hermiteFunction (N - 1) z

/-- Definitional expansion of `ProbabilityTheory.hermiteSubKernel`. -/
theorem hermiteSubKernel_def (N : ℕ) (x z : ℝ) :
    hermiteSubKernel N x z =
      hermiteKernel N x z -
        TauCeti.hermiteFunction (N - 1) x * TauCeti.hermiteFunction (N - 1) z := by rfl

/-- For `1 ≤ N`, `hermiteSubKernel N x z = ∑ k ∈ Finset.range (N - 1), ψ_k(x) ψ_k(z)`. -/
theorem hermiteSubKernel_eq_sum_range {N : ℕ} (hN : 1 ≤ N) (x z : ℝ) :
    hermiteSubKernel N x z =
      ∑ k ∈ Finset.range (N - 1), TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k z := by
  rw [hermiteSubKernel_def, hermiteKernel_def,
    show Finset.range N = Finset.range ((N - 1) + 1) from congrArg Finset.range (by omega),
    Finset.sum_range_succ, add_sub_cancel_right]

/-- Step-endpoint difference of `hermiteSubKernel N x ·` across `goeStepSet u v`. -/
def goeStepSubKernelDiff (N : ℕ) (x u : ℝ) (v : Option ℝ) : ℝ :=
  match v with
  | some v₀ => if u ≤ v₀ then hermiteSubKernel N x v₀ - hermiteSubKernel N x u else 0
  | none => -hermiteSubKernel N x u

/-- Definitional expansion of `ProbabilityTheory.goeStepSubKernelDiff`. -/
theorem goeStepSubKernelDiff_def (N : ℕ) (x u : ℝ) (v : Option ℝ) :
    goeStepSubKernelDiff N x u v =
      match v with
      | some v₀ => if u ≤ v₀ then hermiteSubKernel N x v₀ - hermiteSubKernel N x u else 0
      | none => -hermiteSubKernel N x u := by rfl

@[simp, grind =] theorem goeStepSubKernelDiff_some (N : ℕ) (x u v₀ : ℝ) :
    goeStepSubKernelDiff N x u (some v₀) =
      if u ≤ v₀ then hermiteSubKernel N x v₀ - hermiteSubKernel N x u else 0 := by rfl

@[simp, grind =] theorem goeStepSubKernelDiff_none (N : ℕ) (x u : ℝ) :
    goeStepSubKernelDiff N x u none = -hermiteSubKernel N x u := by rfl

/-- Step-endpoint difference of `hermitePsiVolterra k` across `goeStepSet u v`. -/
def goeStepVolterraDiff (k : ℕ) (u : ℝ) (v : Option ℝ) : ℝ :=
  match v with
  | some v₀ => if u ≤ v₀ then hermitePsiVolterra k u - hermitePsiVolterra k v₀ else 0
  | none => hermitePsiVolterra k u + (1 / 2 : ℝ) * hermitePsiTotal k

/-- Definitional expansion of `ProbabilityTheory.goeStepVolterraDiff`. -/
theorem goeStepVolterraDiff_def (k : ℕ) (u : ℝ) (v : Option ℝ) :
    goeStepVolterraDiff k u v =
      match v with
      | some v₀ => if u ≤ v₀ then hermitePsiVolterra k u - hermitePsiVolterra k v₀ else 0
      | none => hermitePsiVolterra k u + (1 / 2 : ℝ) * hermitePsiTotal k := by rfl

@[simp, grind =] theorem goeStepVolterraDiff_some (k : ℕ) (u v₀ : ℝ) :
    goeStepVolterraDiff k u (some v₀) =
      if u ≤ v₀ then hermitePsiVolterra k u - hermitePsiVolterra k v₀ else 0 := by rfl

@[simp, grind =] theorem goeStepVolterraDiff_none (k : ℕ) (u : ℝ) :
    goeStepVolterraDiff k u none = hermitePsiVolterra k u + (1 / 2 : ℝ) * hermitePsiTotal k := by
  rfl

/-- Exact integral of `ψ_k` over `goeStepSet u v` in terms of `goeStepVolterraDiff`. -/
theorem setIntegral_goeStepSet_hermiteFunction (k : ℕ) (u : ℝ) (v : Option ℝ) :
    ∫ t in goeStepSet u v, TauCeti.hermiteFunction k t ∂volume = goeStepVolterraDiff k u v := by
  cases v with
  | some v₀ =>
      simp only [goeStepSet_some, goeStepVolterraDiff_some]; by_cases huv : u ≤ v₀
      · rw [ite_eq_left_iff.mpr fun h ↦ (h huv).elim,
          hermitePsiVolterra_sub_eq_setIntegral_Ioc k huv]
      · rw [ite_eq_right_iff.mpr fun h ↦ (huv h).elim, Set.Ioc_eq_empty (fun h ↦ huv h.le),
          MeasureTheory.setIntegral_empty]
  | none =>
      simp only [goeStepSet_none, goeStepVolterraDiff_none]
      linarith [hermitePsiVolterra_eq_tail_sub_half_total k u]

/-- Exact integral of `deriv (TauCeti.hermiteFunction k)` over `goeStepSet u v`. -/
theorem setIntegral_goeStepSet_deriv_hermiteFunction (k : ℕ) (u : ℝ) (v : Option ℝ) :
    ∫ t in goeStepSet u v, deriv (TauCeti.hermiteFunction k) t ∂volume =
      match v with
      | some v₀ => if u ≤ v₀ then TauCeti.hermiteFunction k v₀ - TauCeti.hermiteFunction k u else 0
      | none => -TauCeti.hermiteFunction k u := by
  cases v with
  | some v₀ =>
      simp only [goeStepSet_some]; by_cases huv : u ≤ v₀
      · rw [ite_eq_left_iff.mpr fun h ↦ (h huv).elim, integral_Ioc_deriv_hermiteFunction k huv]
      · rw [ite_eq_right_iff.mpr fun h ↦ (huv h).elim, Set.Ioc_eq_empty (fun h ↦ huv h.le),
          MeasureTheory.setIntegral_empty]
  | none => simp only [goeStepSet_none]; exact integral_Ioi_deriv_hermiteFunction_eq k u

/-- Primary finite-`N` GOE step-weight scalar Fredholm kernel `goeStepQKernel`, built solely from
`hermiteSubKernel N` (i.e., `hermiteKernel N` and `TauCeti.hermiteFunction (N - 1)`),
`hermitePsiVolterra (N - 2)`, `goeStepFunc`, and finite step-endpoint evaluations. -/
def goeStepQKernel (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (x y : ℝ) : ℝ :=
  let φy := goeStepFunc γ u v y
  let sN1 := Real.sqrt (((N - 1 : ℕ) : ℝ) / 2)
  φy * (hermiteSubKernel N x y - sN1 * TauCeti.hermiteFunction (N - 1) x *
      hermitePsiVolterra (N - 2) y) +
    (1 - φy) * ∑ r : Fin p,
      if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
        γ r * ((hermiteSubKernel N x (goeClipEnd y (v r)) - hermiteSubKernel N x (u r)) +
          sN1 * TauCeti.hermiteFunction (N - 1) x *
            (hermitePsiVolterra (N - 2) (u r) - hermitePsiVolterra (N - 2) (goeClipEnd y (v r))))
      else 0

/-- Definitional expansion of `ProbabilityTheory.goeStepQKernel`. -/
theorem goeStepQKernel_def (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (x y : ℝ) :
    goeStepQKernel N γ u v x y =
      goeStepFunc γ u v y *
          (hermiteSubKernel N x y -
            Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (N - 1) x *
              hermitePsiVolterra (N - 2) y) +
        (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
          if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
            γ r * ((hermiteSubKernel N x (goeClipEnd y (v r)) - hermiteSubKernel N x (u r)) +
              Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (N - 1) x *
                (hermitePsiVolterra (N - 2) (u r) -
                  hermitePsiVolterra (N - 2) (goeClipEnd y (v r))))
          else 0 := by rfl

/-- Left rank-one factor `b_φ ⬝ᵥ f(x)` in the shifted GOE step-weight Fredholm kernel. -/
def goeStepLeftVec (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (x : ℝ) : ℝ :=
  ∑ r : Fin p, γ r *
    ((-goeStepSubKernelDiff N x (u r) (v r)) -
      Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (N - 1) x *
        goeStepVolterraDiff (N - 2) (u r) (v r))

/-- Definitional expansion of `ProbabilityTheory.goeStepLeftVec`. -/
theorem goeStepLeftVec_def (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (x : ℝ) :
    goeStepLeftVec N γ u v x =
      ∑ r : Fin p, γ r *
        ((-goeStepSubKernelDiff N x (u r) (v r)) -
          Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (N - 1) x *
            goeStepVolterraDiff (N - 2) (u r) (v r)) := by rfl

/-- Right rank-one factor `g_{N - 1}(y)` in the shifted GOE step-weight Fredholm kernel. -/
def goeStepRightVec (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (y : ℝ) : ℝ :=
  goeStepFunc γ u v y * hermitePsiVolterra (N - 1) y -
    (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
      if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
        γ r * (hermitePsiVolterra (N - 1) (u r) - hermitePsiVolterra (N - 1) (goeClipEnd y (v r)))
      else 0

/-- Definitional expansion of `ProbabilityTheory.goeStepRightVec`. -/
theorem goeStepRightVec_def (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (y : ℝ) :
    goeStepRightVec N γ u v y =
      goeStepFunc γ u v y * hermitePsiVolterra (N - 1) y -
        (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
          if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
            γ r * (hermitePsiVolterra (N - 1) (u r) -
              hermitePsiVolterra (N - 1) (goeClipEnd y (v r)))
          else 0 := by rfl

/-- Terminal Hermite step moment `b_φ (N - 1) = ∫ φ(t) ψ_{N - 1}(t) dt` for even `N`, expressed
solely in terms of `hermitePsiVolterra (N - 1)` at the step endpoints. -/
def goeStepLastMoment (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) : ℝ :=
  ∑ r : Fin p, γ r *
    match v r with
    | some v₀ =>
        if u r ≤ v₀ then hermitePsiVolterra (N - 1) (u r) - hermitePsiVolterra (N - 1) v₀ else 0
    | none => hermitePsiVolterra (N - 1) (u r)

/-- Definitional expansion of `ProbabilityTheory.goeStepLastMoment`. -/
theorem goeStepLastMoment_def (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) :
    goeStepLastMoment N γ u v =
      ∑ r : Fin p, γ r *
        match v r with
        | some v₀ =>
            if u r ≤ v₀ then hermitePsiVolterra (N - 1) (u r) - hermitePsiVolterra (N - 1) v₀
            else 0
        | none => hermitePsiVolterra (N - 1) (u r) := by rfl

/-- Rank-one-shifted finite-`N` GOE step-weight scalar Fredholm kernel `goeStepPKernel`. -/
def goeStepPKernel (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ)
    (x y : ℝ) : ℝ :=
  goeStepQKernel N γ u v x y +
    hermiteGOECoeff N * goeStepLeftVec N γ u v x * goeStepRightVec N γ u v y

/-- Definitional expansion of `ProbabilityTheory.goeStepPKernel`. -/
theorem goeStepPKernel_def (N : ℕ) {p : ℕ} (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (x y : ℝ) :
    goeStepPKernel N γ u v x y =
      goeStepQKernel N γ u v x y +
        hermiteGOECoeff N * goeStepLeftVec N γ u v x * goeStepRightVec N γ u v y := by rfl

/-! ### Exact step-weight skew-Gram to scalar Fredholm determinant theorem -/

private lemma integrable_bounded_kernel_prod {s₁ s₂ : Set ℝ} {K : ℝ × ℝ → ℝ}
    {g₁ g₂ : ℝ → ℝ} (hK_meas : Measurable K) (hK_bd : ∀ q, |K q| ≤ 1)
    (hg₁ : IntegrableOn g₁ s₁ volume) (hg₂ : IntegrableOn g₂ s₂ volume) :
    Integrable (fun q : ℝ × ℝ ↦ K q * g₁ q.1 * g₂ q.2)
      ((volume.restrict s₁).prod (volume.restrict s₂)) := by
  have hp := hg₁.mul_prod hg₂
  refine hp.norm.mono'
    ((hK_meas.aestronglyMeasurable.mul hp.aestronglyMeasurable).congr
      (Eventually.of_forall fun q ↦ by dsimp only [Pi.mul_apply]; rw [mul_assoc])) ?_
  filter_upwards with q; rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
  simpa using mul_le_mul_of_nonneg_right (hK_bd q) (abs_nonneg (g₁ q.1 * g₂ q.2))

private lemma integrableOn_bdd_mul {s : Set ℝ} {w g : ℝ → ℝ} (hw_meas : Measurable w)
    {M : ℝ} (hw_bd : ∀ x, |w x| ≤ M) (hg : IntegrableOn g s volume) :
    IntegrableOn (fun x ↦ w x * g x) s volume := by
  refine (hg.norm.const_mul M).mono'
    (hw_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hw_bd x) (abs_nonneg _)

private lemma integrable_deriv_hermiteFunction (i : ℕ) :
    Integrable (deriv (TauCeti.hermiteFunction i)) volume := by
  rw [funext (TauCeti.deriv_hermiteFunction i)]
  exact ((TauCeti.integrable_hermiteFunction (i - 1)).const_mul _).sub
    ((TauCeti.integrable_hermiteFunction (i + 1)).const_mul _)

private lemma measurable_prefixIntegral_Ioc (a : ℝ) {g : ℝ → ℝ} (hg : Integrable g volume) :
    Measurable (fun x : ℝ ↦ ∫ y in Set.Ioc a x, g y ∂volume) := by
  rw [show (fun x : ℝ ↦ ∫ y in Set.Ioc a x, g y ∂volume) =
      fun x ↦ if a ≤ x then ∫ y in a..x, g y else 0 by
    funext x; by_cases hx : a ≤ x
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, intervalIntegral.integral_of_le hx]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, Set.Ioc_eq_empty (fun h ↦ hx h.le),
        MeasureTheory.setIntegral_empty]]
  exact (intervalIntegral.continuous_primitive (fun _ _ ↦ hg.intervalIntegrable)
    a).measurable.ite measurableSet_Ici measurable_const

private lemma abs_prefixIntegral_Ioc_le (a : ℝ) {g : ℝ → ℝ} (hg : Integrable g volume) (x : ℝ) :
    |∫ y in Set.Ioc a x, g y ∂volume| ≤ ∫ y : ℝ, |g y| ∂volume :=
  MeasureTheory.abs_integral_le_integral_abs.trans
    (MeasureTheory.setIntegral_le_integral hg.abs (Eventually.of_forall fun _ ↦ abs_nonneg _))

private lemma skewGram_one_sub_expand {N : ℕ} {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    {Mφ : ℝ} (hφ_bd : ∀ x, |φ x| ≤ Mφ) (i j : Fin N) :
    let ψ : Fin N → ℝ → ℝ := fun k x ↦ TauCeti.hermiteFunction k.val x
    skewGram Set.univ (fun k x ↦ (1 - φ x) * ψ k x) i j =
      skewGram Set.univ ψ i j -
        (1 / 2 : ℝ) * (∫ x : ℝ, ∫ y : ℝ, realSign (y - x) * (φ x * ψ i x) * ψ j y ∂volume ∂volume) -
        (1 / 2 : ℝ) * (∫ x : ℝ, ∫ y : ℝ, realSign (y - x) * ψ i x * (φ y * ψ j y) ∂volume ∂volume) +
        (1 / 2 : ℝ) * (∫ x : ℝ, ∫ y : ℝ,
          realSign (y - x) * (φ x * ψ i x) * (φ y * ψ j y) ∂volume ∂volume) := by
  intro ψ
  have hφψ_int (k : Fin N) := integrable_mul_hermiteFunction_of_bdd hφ_meas hφ_bd k.val
  have hint_i := TauCeti.integrable_hermiteFunction i.val
  have hint_j := TauCeti.integrable_hermiteFunction j.val
  have hm_sgn2 : Measurable (fun q : ℝ × ℝ ↦ realSign (q.2 - q.1)) :=
    measurable_realSign.comp (measurable_snd.sub measurable_fst)
  have hp_univ (g₁ g₂ : ℝ → ℝ) (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) :
      Integrable (fun q : ℝ × ℝ ↦ realSign (q.2 - q.1) * g₁ q.1 * g₂ q.2) (volume.prod volume) := by
    simpa [Measure.restrict_univ] using integrable_bounded_kernel_prod (s₁ := Set.univ)
      (s₂ := Set.univ) hm_sgn2 (fun _ ↦ abs_realSign_le_one _) hg₁.integrableOn hg₂.integrableOn
  have hp1 := hp_univ (ψ i) (ψ j) hint_i hint_j
  have hp2 := hp_univ (fun x ↦ φ x * ψ i x) (ψ j) (hφψ_int i) hint_j
  have hp3 := hp_univ (ψ i) (fun y ↦ φ y * ψ j y) hint_i (hφψ_int j)
  have hp4 := hp_univ (fun x ↦ φ x * ψ i x) (fun y ↦ φ y * ψ j y) (hφψ_int i) (hφψ_int j)
  rw [skewGram_def, skewGram_def, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ]
  have hinner_int (g : ℝ → ℝ) (hg : Integrable g volume) (x c : ℝ) :
      Integrable (fun y : ℝ ↦ realSign (y - x) * c * g y) volume := by
    have hm : Measurable (fun y : ℝ ↦ realSign (y - x)) :=
      measurable_realSign.comp (measurable_id.sub measurable_const)
    exact ((integrableOn_univ.mp (integrableOn_bdd_mul hm (fun _ ↦ abs_realSign_le_one _)
      hg.integrableOn)).const_mul c).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hpt (x : ℝ) :
      ∫ y in Set.univ, realSign (y - x) * ((1 - φ x) * ψ i x) * ((1 - φ y) * ψ j y) ∂volume =
        (∫ y : ℝ, realSign (y - x) * ψ i x * ψ j y ∂volume) -
          (∫ y : ℝ, realSign (y - x) * (φ x * ψ i x) * ψ j y ∂volume) -
          (∫ y : ℝ, realSign (y - x) * ψ i x * (φ y * ψ j y) ∂volume) +
          (∫ y : ℝ, realSign (y - x) * (φ x * ψ i x) * (φ y * ψ j y) ∂volume) := by
    rw [MeasureTheory.setIntegral_univ]
    have hs1 := hinner_int (ψ j) hint_j x (ψ i x)
    have hs2 := hinner_int (ψ j) hint_j x (φ x * ψ i x)
    have hs3 := hinner_int (fun y ↦ φ y * ψ j y) (hφψ_int j) x (ψ i x)
    have hs4 := hinner_int (fun y ↦ φ y * ψ j y) (hφψ_int j) x (φ x * ψ i x)
    have h12 := MeasureTheory.integral_sub hs1 hs2
    have h123 := MeasureTheory.integral_sub (hs1.sub hs2) hs3
    have h1234 := MeasureTheory.integral_add ((hs1.sub hs2).sub hs3) hs4
    dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123 h1234
    rw [MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ show
      realSign (y - x) * ((1 - φ x) * ψ i x) * ((1 - φ y) * ψ j y) =
        ((realSign (y - x) * ψ i x * ψ j y - realSign (y - x) * (φ x * ψ i x) * ψ j y -
          realSign (y - x) * ψ i x * (φ y * ψ j y)) +
          realSign (y - x) * (φ x * ψ i x) * (φ y * ψ j y)) by ring), h1234, h123, h12]
  simp_rw [hpt]
  have ho1 := MeasureTheory.integral_sub hp1.integral_prod_left hp2.integral_prod_left
  have ho2 := MeasureTheory.integral_sub
    (hp1.integral_prod_left.sub hp2.integral_prod_left) hp3.integral_prod_left
  have ho3 := MeasureTheory.integral_add
    ((hp1.integral_prod_left.sub hp2.integral_prod_left).sub hp3.integral_prod_left)
    hp4.integral_prod_left
  dsimp only [Pi.add_apply, Pi.sub_apply] at ho1 ho2 ho3
  rw [ho3, ho2, ho1,
    show ∫ x : ℝ, ∫ y in Set.univ, realSign (y - x) * ψ i x * ψ j y ∂volume ∂volume =
      ∫ x : ℝ, ∫ y : ℝ, realSign (y - x) * ψ i x * ψ j y ∂volume ∂volume from
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [MeasureTheory.setIntegral_univ])]; ring

private lemma skewGram_right_phi_term {N : ℕ} {a : ℝ} {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    {Mφ : ℝ} (hφ_bd : ∀ x, |φ x| ≤ Mφ) (hφ_zero : ∀ x ≤ a, φ x = 0) (i j : Fin N) :
    let ψ : Fin N → ℝ → ℝ := fun k x ↦ TauCeti.hermiteFunction k.val x
    (-(1 / 2 : ℝ) * (∫ x : ℝ, ∫ y : ℝ,
        realSign (y - x) * ψ i x * (φ y * ψ j y) ∂volume ∂volume) =
      -(1 / 2 : ℝ) * hermitePsiTotal i.val * (∫ y in Set.Ioi a, φ y * ψ j y ∂volume) +
        ∫ x in Set.Ioi a, ψ i x * (∫ y in Set.Ioc a x, φ y * ψ j y ∂volume) ∂volume) := by
  intro ψ; have hφψ_j := integrable_mul_hermiteFunction_of_bdd hφ_meas hφ_bd j.val
  have hint_i := TauCeti.integrable_hermiteFunction i.val
  have hm_sgn2 : Measurable (fun q : ℝ × ℝ ↦ realSign (q.2 - q.1)) :=
    measurable_realSign.comp (measurable_snd.sub measurable_fst)
  have hp3 : Integrable (fun q : ℝ × ℝ ↦ realSign (q.2 - q.1) * ψ i q.1 * (φ q.2 * ψ j q.2))
      (volume.prod volume) := by
    simpa [Measure.restrict_univ] using integrable_bounded_kernel_prod (s₁ := Set.univ)
      (s₂ := Set.univ) hm_sgn2 (fun _ ↦ abs_realSign_le_one _)
      hint_i.integrableOn hφψ_j.integrableOn
  rw [MeasureTheory.integral_integral_swap hp3,
    show ∫ y : ℝ, ∫ x : ℝ, realSign (y - x) * ψ i x * (φ y * ψ j y) ∂volume ∂volume =
      ∫ y in Set.Ioi a, (-2 : ℝ) * hermitePsiVolterra i.val y * (φ y * ψ j y) ∂volume by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
      by_cases hy : y ∈ Set.Ioi a
      · rw [Set.indicator_of_mem hy, hermitePsiVolterra_def,
          show ∫ x : ℝ, realSign (y - x) * ψ i x * (φ y * ψ j y) ∂volume =
            (-(φ y * ψ j y)) * ∫ x : ℝ, realSign (x - y) * ψ i x ∂volume by
            rw [← MeasureTheory.integral_const_mul]
            exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by
              dsimp only; rw [← neg_sub x y, realSign_neg]; ring)]; dsimp only [ψ]; ring
      · rw [Set.indicator_of_notMem hy, hφ_zero y (not_lt.mp hy)]; simp,
    ← MeasureTheory.integral_const_mul]
  have hint_a : IntegrableOn (fun y ↦ (-(1 / 2 : ℝ) * hermitePsiTotal i.val) * (φ y * ψ j y))
      (Set.Ioi a) volume := hφψ_j.integrableOn.const_mul _
  have hint_b : IntegrableOn (fun y ↦ (∫ x in Set.Ioi y, ψ i x ∂volume) * (φ y * ψ j y))
      (Set.Ioi a) volume :=
    ((integrableOn_bdd_mul (s := Set.Ioi a) hφ_meas hφ_bd
      (integrable_hermiteFunction_mul_volterra j.val i.val).integrableOn).add
        (hφψ_j.integrableOn.const_mul ((1 / 2 : ℝ) * hermitePsiTotal i.val))).congr_fun
      (fun y _ ↦ by
        dsimp only [Pi.add_apply, ψ]; rw [hermitePsiVolterra_eq_tail_sub_half_total]; ring)
      measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ show
      (-(1 / 2 : ℝ)) * ((-2 : ℝ) * hermitePsiVolterra i.val y * (φ y * ψ j y)) =
        (-(1 / 2 : ℝ) * hermitePsiTotal i.val) * (φ y * ψ j y) +
          (∫ x in Set.Ioi y, ψ i x ∂volume) * (φ y * ψ j y) by
      rw [hermitePsiVolterra_eq_tail_sub_half_total i.val y]; dsimp only [ψ]; ring),
    MeasureTheory.integral_add hint_a hint_b, MeasureTheory.integral_const_mul]; congr 1
  have hfub := integrable_bounded_kernel_prod (s₁ := Set.Ioi a) (s₂ := Set.Ioi a)
    (K := fun q : ℝ × ℝ ↦ if q.2 < q.1 then (1 : ℝ) else 0)
    (measurable_const.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const)
    (fun _ ↦ by split_ifs <;> norm_num) hint_i.integrableOn hφψ_j.integrableOn
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ show
      (∫ x in Set.Ioi y, ψ i x ∂volume) * (φ y * ψ j y) =
        ∫ x in Set.Ioi a, (if y < x then (1 : ℝ) else 0) * ψ i x * (φ y * ψ j y) ∂volume by
      rw [← MeasureTheory.integral_mul_const, show ∫ x in Set.Ioi y, ψ i x * (φ y * ψ j y) ∂volume =
          ∫ x in Set.Ioi y, ψ i x * (φ y * ψ j y) ∂(volume.restrict (Set.Ioi a)) by
        rw [Measure.restrict_restrict measurableSet_Ioi,
          Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hy.le)],
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        by_cases hxy : y < x <;> simp [hxy]),
    setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ show
      ψ i x * (∫ y in Set.Ioc a x, φ y * ψ j y ∂volume) =
        ∫ y in Set.Ioi a, (if y < x then (1 : ℝ) else 0) * ψ i x * (φ y * ψ j y) ∂volume by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul,
        show ∫ y in Set.Ioo a x, ψ i x * (φ y * ψ j y) ∂volume =
          ∫ y in Set.Iio x, ψ i x * (φ y * ψ j y) ∂(volume.restrict (Set.Ioi a)) by
        rw [Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi],
        ← MeasureTheory.integral_indicator measurableSet_Iio]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        by_cases hxy : y < x <;> simp [hxy]),
    ← MeasureTheory.integral_integral_swap hfub]

private lemma skewGram_both_phi_term {N : ℕ} {a : ℝ} {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    {Mφ : ℝ} (hφ_bd : ∀ x, |φ x| ≤ Mφ) (hφ_zero : ∀ x ≤ a, φ x = 0) (i j : Fin N) :
    let ψ : Fin N → ℝ → ℝ := fun k x ↦ TauCeti.hermiteFunction k.val x
    let b_φ : Fin N → ℝ := fun k ↦ ∫ y in Set.Ioi a, φ y * ψ k y ∂volume
    (1 / 2 : ℝ) * (∫ x : ℝ, ∫ y : ℝ,
          realSign (y - x) * (φ x * ψ i x) * (φ y * ψ j y) ∂volume ∂volume) -
        (1 / 2 : ℝ) * b_φ i * b_φ j =
      -(∫ x in Set.Ioi a, ψ i x * (φ x * ∫ y in Set.Ioc a x, φ y * ψ j y ∂volume) ∂volume) := by
  intro ψ b_φ
  have hφψ_int (k : Fin N) : Integrable (fun x ↦ φ x * ψ k x) volume :=
    integrable_mul_hermiteFunction_of_bdd hφ_meas hφ_bd k.val
  have hm_sgn2 : Measurable (fun q : ℝ × ℝ ↦ realSign (q.2 - q.1)) :=
    measurable_realSign.comp (measurable_snd.sub measurable_fst)
  rw [show ∫ x : ℝ, ∫ y : ℝ, realSign (y - x) * (φ x * ψ i x) * (φ y * ψ j y) ∂volume ∂volume =
      ∫ x in Set.Ioi a, ∫ y in Set.Ioi a,
        realSign (y - x) * (φ x * ψ i x) * (φ y * ψ j y) ∂volume ∂volume by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
      by_cases hx : x ∈ Set.Ioi a
      · rw [Set.indicator_of_mem hx, ← MeasureTheory.integral_indicator measurableSet_Ioi]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
        by_cases hy : y ∈ Set.Ioi a
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, hφ_zero y (not_lt.mp hy)]; ring
      · rw [Set.indicator_of_notMem hx, hφ_zero x (not_lt.mp hx)]; simp,
    mul_assoc, show b_φ i * b_φ j =
      ∫ x in Set.Ioi a, ∫ y in Set.Ioi a, (φ x * ψ i x) * (φ y * ψ j y) ∂volume ∂volume by
      dsimp only [b_φ]; rw [← MeasureTheory.integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
        (MeasureTheory.integral_const_mul _ _).symm, ← mul_sub]
  have hp4_r := integrable_bounded_kernel_prod (s₁ := Set.Ioi a) (s₂ := Set.Ioi a) hm_sgn2
    (fun _ ↦ abs_realSign_le_one _) (hφψ_int i).integrableOn (hφψ_int j).integrableOn
  have hprod_r := ((hφψ_int i).integrableOn (s := Set.Ioi a)).mul_prod
    ((hφψ_int j).integrableOn (s := Set.Ioi a))
  rw [← MeasureTheory.integral_sub hp4_r.integral_prod_left hprod_r.integral_prod_left,
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  have h1_base : IntegrableOn (fun y ↦ realSign (y - x) * (φ y * ψ j y)) (Set.Ioi a) volume :=
    integrableOn_bdd_mul (measurable_realSign.comp (measurable_id.sub measurable_const))
      (fun _ ↦ abs_realSign_le_one _) (hφψ_int j).integrableOn
  have h1 : IntegrableOn (fun y ↦ realSign (y - x) * (φ x * ψ i x) * (φ y * ψ j y))
      (Set.Ioi a) volume :=
    MeasureTheory.IntegrableOn.congr_fun (h1_base.const_mul (φ x * ψ i x))
      (fun _ _ ↦ by ring) measurableSet_Ioi
  dsimp only; rw [← MeasureTheory.integral_sub h1 ((hφψ_int j).integrableOn.const_mul _),
    ← MeasureTheory.integral_const_mul,
    show -(ψ i x * (φ x * ∫ y in Set.Ioc a x, φ y * ψ j y ∂volume)) =
      ∫ y in Set.Ioi a, (Set.Iio x).indicator (fun y ↦ -(φ x * ψ i x) * (φ y * ψ j y)) y ∂volume by
        rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi,
          MeasureTheory.integral_const_mul]; ring]
  have hnull : (volume.restrict (Set.Ioi a)) ({x} : Set ℝ) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
  have hne : ∀ᵐ y ∂(volume.restrict (Set.Ioi a)), y ≠ x := by rw [ae_iff]; simp [hnull]
  refine MeasureTheory.integral_congr_ae ?_; filter_upwards [hne] with y hy
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · rw [Set.indicator_of_mem hlt, realSign_of_neg (sub_neg.mpr hlt)]; ring
  · rw [Set.indicator_of_notMem (not_lt.mpr hgt.le), realSign_of_pos (sub_pos.mpr hgt)]; ring

private lemma skewGram_stepWeight_sub_half_sq {N p : ℕ} {a : ℝ} (γ : Fin p → ℝ)
    (u : Fin p → ℝ) (v : Fin p → Option ℝ) (hu : ∀ r, a ≤ u r) (i j : Fin N) :
    let φ := goeStepFunc γ u v
    let ψ : Fin N → ℝ → ℝ := fun k x ↦ TauCeti.hermiteFunction k.val x
    let b_φ : Fin N → ℝ := fun k ↦ ∫ y in Set.Ioi a, φ y * ψ k y ∂volume
    let g_φ : Fin N → ℝ → ℝ := fun k y ↦
      φ y * hermitePsiVolterra k.val y - (1 - φ y) * ∫ t in Set.Ioc a y, φ t * ψ k t ∂volume
    skewGram Set.univ (fun k x ↦ (1 - φ x) * ψ k x) i j - (1 / 2 : ℝ) * b_φ i * b_φ j =
      skewGram Set.univ ψ i j - (∫ y in Set.Ioi a, ψ i y * g_φ j y ∂volume) -
        (1 / 2 : ℝ) * hermitePsiTotal i.val * b_φ j := by
  intro φ ψ b_φ g_φ
  have hφ_meas : Measurable φ := measurable_goeStepFunc γ u v
  have hφ_bd := abs_goeStepFunc_le γ u v
  have hφ_zero : ∀ x ≤ a, φ x = 0 := fun _ hx ↦ goeStepFunc_eq_zero_of_le hu hx
  have hφψ_int (k : Fin N) := integrable_mul_hermiteFunction_of_bdd hφ_meas hφ_bd k.val
  have hint_i := TauCeti.integrable_hermiteFunction i.val
  have hA_expand := skewGram_one_sub_expand hφ_meas hφ_bd i j
  have hterm2 : (1 / 2 : ℝ) * (∫ x : ℝ, ∫ y : ℝ,
      realSign (y - x) * (φ x * ψ i x) * ψ j y ∂volume ∂volume) =
        ∫ x in Set.Ioi a, ψ i x * (φ x * hermitePsiVolterra j.val x) ∂volume := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    by_cases hx : x ∈ Set.Ioi a
    · rw [Set.indicator_of_mem hx, hermitePsiVolterra_def,
        show ∫ y : ℝ, realSign (y - x) * (φ x * ψ i x) * ψ j y ∂volume =
          (φ x * ψ i x) * ∫ y : ℝ, realSign (y - x) * ψ j y ∂volume by
            rw [← MeasureTheory.integral_const_mul]
            exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by
              dsimp only; ring)]; dsimp only [ψ]; ring
    · rw [Set.indicator_of_notMem hx, hφ_zero x (not_lt.mp hx)]; simp
  have hterm3 := skewGram_right_phi_term hφ_meas hφ_bd hφ_zero i j
  have hterm4 := skewGram_both_phi_term hφ_meas hφ_bd hφ_zero i j
  dsimp only at hA_expand hterm3 hterm4
  have hcombine :
      -(∫ x in Set.Ioi a, ψ i x * (φ x * hermitePsiVolterra j.val x) ∂volume) +
          (∫ x in Set.Ioi a, ψ i x * (∫ y in Set.Ioc a x, φ y * ψ j y ∂volume) ∂volume) -
          (∫ x in Set.Ioi a, ψ i x * (φ x * ∫ y in Set.Ioc a x, φ y * ψ j y ∂volume) ∂volume) =
        -(∫ y in Set.Ioi a, ψ i y * g_φ j y ∂volume) := by
    have hmP := measurable_prefixIntegral_Ioc a (hφψ_int j)
    have hbP := abs_prefixIntegral_Ioc_le a (hφψ_int j)
    have hint0 : IntegrableOn (fun x ↦ ψ i x * (φ x * hermitePsiVolterra j.val x))
        (Set.Ioi a) volume :=
      (integrableOn_bdd_mul (s := Set.Ioi a) hφ_meas hφ_bd
        (integrable_hermiteFunction_mul_volterra i.val j.val).integrableOn).congr_fun
        (fun _ _ ↦ by dsimp only [ψ]; ring) measurableSet_Ioi
    have hint1 : IntegrableOn (fun x ↦ ψ i x * ∫ y in Set.Ioc a x, φ y * ψ j y ∂volume)
        (Set.Ioi a) volume :=
      (integrableOn_bdd_mul (s := Set.Ioi a) hmP hbP hint_i.integrableOn).congr_fun
        (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
    have hint2 : IntegrableOn (fun x ↦ ψ i x * (φ x * ∫ y in Set.Ioc a x, φ y * ψ j y ∂volume))
        (Set.Ioi a) volume :=
      (integrableOn_bdd_mul (s := Set.Ioi a) hmP hbP (hφψ_int i).integrableOn).congr_fun
        (fun _ _ ↦ by ring) measurableSet_Ioi
    have hsub12 := MeasureTheory.integral_sub hint1 hint2
    have hsub0 := MeasureTheory.integral_sub hint0 (hint1.sub hint2)
    dsimp only [Pi.sub_apply] at hsub12 hsub0
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ show
        ψ i x * g_φ j x = ψ i x * (φ x * hermitePsiVolterra j.val x) -
          (ψ i x * (∫ y in Set.Ioc a x, φ y * ψ j y ∂volume) -
            ψ i x * (φ x * ∫ y in Set.Ioc a x, φ y * ψ j y ∂volume)) by dsimp only [g_φ]; ring),
      hsub0, hsub12]; ring
  change skewGram Set.univ (fun k x ↦ (1 - φ x) * ψ k x) i j = _ at hA_expand
  change -(1 / 2 : ℝ) * _ = -(1 / 2 : ℝ) * hermitePsiTotal i.val * b_φ j + _ at hterm3
  change (1 / 2 : ℝ) * _ - (1 / 2 : ℝ) * b_φ i * b_φ j = _ at hterm4
  linarith

private lemma fredholmDet_congr_Ioi {K₁ K₂ : ℝ → ℝ → ℝ} {a : ℝ}
    (h : ∀ x ∈ Set.Ioi a, ∀ y ∈ Set.Ioi a, K₁ x y = K₂ x y) :
    bbpFredDet K₁ a = bbpFredDet K₂ a := by
  rw [bbpFredDet_def, bbpFredDet_def]; congr 1; ext k; congr 1
  rw [bbp_fhTerm_def, bbp_fhTerm_def]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun x hx ↦ ?_
  congr 1; ext i j; exact h (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j))

private lemma stepClipCond_iff (u y : ℝ) (v : Option ℝ) :
    (u < y ∧ v.all (fun v₀ ↦ decide (u ≤ v₀)) = true) ↔ u < y ∧ u ≤ goeClipEnd y v := by
  cases v with
  | none =>
      simp only [Option.all_none, goeClipEnd_none, and_true]
      exact ⟨fun h ↦ ⟨h, h.le⟩, And.left⟩
  | some v₀ =>
      simp only [Option.all_some, decide_eq_true_eq, goeClipEnd_some, le_min_iff]
      exact ⟨fun h ↦ ⟨h.1, h.1.le, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

private lemma abs_indicator_one_le_one (s : Set ℝ) (t : ℝ) :
    |s.indicator (1 : ℝ → ℝ) t| ≤ 1 := by by_cases ht : t ∈ s <;> simp [Set.indicator, ht]

private lemma setIntegral_goeStepFunc_mul_of_measurableSet {p : ℕ} {s : Set ℝ}
    (hs : MeasurableSet s) {γ : Fin p → ℝ} {u : Fin p → ℝ} {v : Fin p → Option ℝ}
    {h : ℝ → ℝ} (hh : Integrable h volume) :
    ∫ t in s, goeStepFunc γ u v t * h t ∂volume =
      ∑ r : Fin p, γ r * ∫ t in s ∩ goeStepSet (u r) (v r), h t ∂volume := by
  have hterm_int (r : Fin p) :
      IntegrableOn (fun t ↦ γ r * ((goeStepSet (u r) (v r)).indicator (1 : ℝ → ℝ) t * h t))
        s volume :=
    (integrableOn_bdd_mul (M := 1)
      (measurable_const.indicator (measurableSet_goeStepSet (u r) (v r)))
      (abs_indicator_one_le_one _) hh.integrableOn).const_mul (γ r)
  rw [setIntegral_congr_fun hs (fun t _ ↦ show goeStepFunc γ u v t * h t =
      ∑ r : Fin p, γ r * ((goeStepSet (u r) (v r)).indicator (1 : ℝ → ℝ) t * h t) by
        rw [goeStepFunc_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring),
    integral_finsetSum _ fun r _ ↦ hterm_int r]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, setIntegral_congr_fun hs (fun t _ ↦ show
      (goeStepSet (u r) (v r)).indicator (1 : ℝ → ℝ) t * h t =
        (goeStepSet (u r) (v r)).indicator h t by
      by_cases ht : t ∈ goeStepSet (u r) (v r) <;> simp [Set.indicator, ht]),
    MeasureTheory.setIntegral_indicator (measurableSet_goeStepSet (u r) (v r))]

private lemma setIntegral_Ioi_goeStepFunc_mul {p : ℕ} {a : ℝ} {γ : Fin p → ℝ} {u : Fin p → ℝ}
    {v : Fin p → Option ℝ} (hu : ∀ r, a ≤ u r) {h : ℝ → ℝ} (hh : Integrable h volume) :
    ∫ t in Set.Ioi a, goeStepFunc γ u v t * h t ∂volume =
      ∑ r : Fin p, γ r * ∫ t in goeStepSet (u r) (v r), h t ∂volume := by
  rw [setIntegral_goeStepFunc_mul_of_measurableSet measurableSet_Ioi hh]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [Set.inter_eq_right.mpr (goeStepSet_subset_Ioi (hu r))]

private lemma setIntegral_Ioc_goeStepFunc_mul {p : ℕ} {a y : ℝ} {γ : Fin p → ℝ}
    {u : Fin p → ℝ} {v : Fin p → Option ℝ} (hu : ∀ r, a ≤ u r) {h : ℝ → ℝ}
    (hh : Integrable h volume) :
    ∫ t in Set.Ioc a y, goeStepFunc γ u v t * h t ∂volume =
      ∑ r : Fin p,
        if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
          γ r * ∫ t in Set.Ioc (u r) (goeClipEnd y (v r)), h t ∂volume
        else 0 := by
  rw [setIntegral_goeStepFunc_mul_of_measurableSet measurableSet_Ioc hh]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Ioc_inter_goeStepSet (hu r)]
  by_cases hcond : u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc ((stepClipCond_iff _ _ _).mp hcond).1).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]; by_cases huy : u r < y
    · have hnle : ¬ u r ≤ goeClipEnd y (v r) := fun hle ↦
        hcond ((stepClipCond_iff _ _ _).mpr ⟨huy, hle⟩)
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc huy).elim,
        Set.Ioc_eq_empty (fun hlt ↦ hnle hlt.le), MeasureTheory.setIntegral_empty, mul_zero]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (huy hc).elim, MeasureTheory.setIntegral_empty, mul_zero]

private lemma sum_tridiag_mul_eq_range_add_last {N : ℕ} (hN : 1 ≤ N) (α β : Fin N → ℝ) :
    ∑ k : Fin N, (hermiteTridiagInv N).mulVec α k * β k =
      (∑ i ∈ Finset.range (N - 1),
          if h : i < N then α ⟨i, h⟩ * (-(hermiteTridiagInv N).mulVec β ⟨i, h⟩) else 0) +
        α ⟨N - 1, by omega⟩ * (-(hermiteTridiagInv N).mulVec β ⟨N - 1, by omega⟩) := by
  let J := hermiteTridiagInv N
  have hskew (i k : Fin N) : J k i = -J i k := by
    have h := congrFun (congrFun (hermiteTridiagInv_transpose N) i) k
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; exact h
  have hswap : ∑ k : Fin N, J.mulVec α k * β k = ∑ i : Fin N, α i * (-(J.mulVec β i)) := by
    calc ∑ k : Fin N, J.mulVec α k * β k
        = ∑ k : Fin N, ∑ i : Fin N, J k i * α i * β k :=
            Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      _ = ∑ i : Fin N, ∑ k : Fin N, J k i * α i * β k := Finset.sum_comm
      _ = ∑ i : Fin N, α i * (-(J.mulVec β i)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [hskew i k]; ring
  rw [hswap, show ∑ i : Fin N, α i * (-(J.mulVec β i)) =
      ∑ i ∈ Finset.range N, if h : i < N then α ⟨i, h⟩ * (-(J.mulVec β ⟨i, h⟩)) else 0 by
        rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ ↦ by simp,
    show Finset.range N = Finset.range ((N - 1) + 1) from congrArg Finset.range (by omega),
    Finset.sum_range_succ]
  have hlt : N - 1 < N := by omega
  simp [hlt, J]

private lemma mulVec_setIntegral_goeStepFunc_mul {N p : ℕ} (s : Set ℝ) {γ : Fin p → ℝ}
    {u : Fin p → ℝ} {v : Fin p → Option ℝ} (i : Fin N) :
    (hermiteTridiagInv N).mulVec
        (fun k : Fin N ↦ ∫ t in s, goeStepFunc γ u v t * TauCeti.hermiteFunction k.val t ∂volume)
        i =
      ∫ t in s, goeStepFunc γ u v t *
        (hermiteTridiagInv N).mulVec (fun k ↦ TauCeti.hermiteFunction k.val t) i ∂volume := by
  have hφψ_int (k : Fin N) := integrable_mul_hermiteFunction_of_bdd
    (measurable_goeStepFunc γ u v) (abs_goeStepFunc_le γ u v) k.val
  rw [show (fun t ↦ goeStepFunc γ u v t *
        (hermiteTridiagInv N).mulVec (fun k ↦ TauCeti.hermiteFunction k.val t) i) =
      fun t ↦ ∑ k : Fin N, hermiteTridiagInv N i k *
        (goeStepFunc γ u v t * TauCeti.hermiteFunction k.val t) by
    funext t; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum _ fun k _ ↦ (hφψ_int k).integrableOn.const_mul _,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ (MeasureTheory.integral_const_mul _ _).symm

private lemma mulVec_stepG_neg {N p : ℕ} (a : ℝ) (γ : Fin p → ℝ) (u : Fin p → ℝ)
    (v : Fin p → Option ℝ) (y : ℝ) (i : Fin N) :
    -((hermiteTridiagInv N).mulVec
        (fun k : Fin N ↦ goeStepFunc γ u v y * hermitePsiVolterra k.val y -
          (1 - goeStepFunc γ u v y) *
            ∫ s in Set.Ioc a y, goeStepFunc γ u v s * TauCeti.hermiteFunction k.val s ∂volume) i) =
      goeStepFunc γ u v y *
          (-((hermiteTridiagInv N).mulVec (fun k ↦ hermitePsiVolterra k.val y) i)) +
        (1 - goeStepFunc γ u v y) * ∫ s in Set.Ioc a y, goeStepFunc γ u v s *
          (hermiteTridiagInv N).mulVec (fun k ↦ TauCeti.hermiteFunction k.val s) i ∂volume := by
  rw [← mulVec_setIntegral_goeStepFunc_mul (Set.Ioc a y) i]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma goeStepQKernel_range_sum {N p : ℕ} (hN : 1 ≤ N) {a : ℝ} (γ : Fin p → ℝ)
    (u : Fin p → ℝ) (v : Fin p → Option ℝ) (hu : ∀ r, a ≤ u r) (x y : ℝ) :
    let ψ : Fin N → ℝ → ℝ := fun k t ↦ TauCeti.hermiteFunction k.val t
    let g : Fin N → ℝ → ℝ := fun k t ↦
      goeStepFunc γ u v t * hermitePsiVolterra k.val t -
        (1 - goeStepFunc γ u v t) * ∫ s in Set.Ioc a t, goeStepFunc γ u v s * ψ k s ∂volume
    (∑ i ∈ Finset.range (N - 1),
        if h : i < N then ψ ⟨i, h⟩ x * (-(hermiteTridiagInv N).mulVec (fun k ↦ g k y) ⟨i, h⟩)
        else 0) =
      goeStepFunc γ u v y * hermiteSubKernel N x y +
        (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
          if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
            γ r * (hermiteSubKernel N x (goeClipEnd y (v r)) - hermiteSubKernel N x (u r))
          else 0 := by
  intro ψ g
  have hterm (i : ℕ) (hi : i ∈ Finset.range (N - 1)) :
      (if h : i < N then ψ ⟨i, h⟩ x * (-(hermiteTridiagInv N).mulVec (fun k ↦ g k y) ⟨i, h⟩)
        else 0) =
        goeStepFunc γ u v y * (TauCeti.hermiteFunction i x * TauCeti.hermiteFunction i y) +
          (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
            if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
              γ r * (TauCeti.hermiteFunction i x * TauCeti.hermiteFunction i (goeClipEnd y (v r)) -
                TauCeti.hermiteFunction i x * TauCeti.hermiteFunction i (u r))
            else 0 := by
    have hi1 : i + 1 < N := by rw [Finset.mem_range] at hi; omega
    have hiN : i < N := by omega
    simp only [hiN, ↓reduceDIte]; dsimp only [g, ψ]; rw [mulVec_stepG_neg a γ u v y ⟨i, hiN⟩]
    have hvol := hermiteTridiagInv_mulVec_volterra_of_lt (⟨i, hiN⟩ : Fin N) hi1 y
    have hJpsi : ∫ s in Set.Ioc a y, goeStepFunc γ u v s *
        (hermiteTridiagInv N).mulVec (fun k ↦ TauCeti.hermiteFunction k.val s) ⟨i, hiN⟩ ∂volume =
          ∑ r : Fin p, if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
            γ r * (TauCeti.hermiteFunction i (goeClipEnd y (v r)) - TauCeti.hermiteFunction i (u r))
          else 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ by
          rw [hermiteTridiagInv_mulVec_hermiteFunction_of_lt (⟨i, hiN⟩ : Fin N) hi1 s]),
        setIntegral_Ioc_goeStepFunc_mul hu (integrable_deriv_hermiteFunction i)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hcond : u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
          integral_Ioc_deriv_hermiteFunction i ((stepClipCond_iff _ _ _).mp hcond).2]
      · rw [ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]
    rw [hvol, neg_neg, hJpsi, mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1; · ring
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hcond : u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim]; ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← hermiteSubKernel_eq_sum_range hN x y, ← Finset.mul_sum]
  congr 2; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hcond : u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true
  · simp_rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      ← hermiteSubKernel_eq_sum_range hN, ← hermiteSubKernel_eq_sum_range hN]
  · simp_rw [ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]; simp

private lemma goeStepQKernel_eq_sum_tridiag {N p : ℕ} (hN : 1 ≤ N) {a : ℝ} {γ : Fin p → ℝ}
    {u : Fin p → ℝ} {v : Fin p → Option ℝ} (hu : ∀ r, a ≤ u r) (x y : ℝ) :
    let ψ : Fin N → ℝ → ℝ := fun k t ↦ TauCeti.hermiteFunction k.val t
    let f : Fin N → ℝ → ℝ := fun k t ↦ (hermiteTridiagInv N).mulVec (fun i ↦ ψ i t) k
    let g : Fin N → ℝ → ℝ := fun k t ↦
      goeStepFunc γ u v t * hermitePsiVolterra k.val t -
        (1 - goeStepFunc γ u v t) * ∫ s in Set.Ioc a t, goeStepFunc γ u v s * ψ k s ∂volume
    ∑ k : Fin N, f k x * g k y = goeStepQKernel N γ u v x y := by
  intro ψ f g
  have hsplit := sum_tridiag_mul_eq_range_add_last hN (fun i ↦ ψ i x) (fun k ↦ g k y)
  change ∑ k : Fin N, f k x * g k y = _ at hsplit
  have hfirst := goeStepQKernel_range_sum hN γ u v hu x y
  change (∑ i ∈ Finset.range (N - 1),
      if h : i < N then ψ ⟨i, h⟩ x * (-(hermiteTridiagInv N).mulVec (fun k ↦ g k y) ⟨i, h⟩)
      else 0) = _ at hfirst
  have hlast :
      ψ ⟨N - 1, by omega⟩ x * (-(hermiteTridiagInv N).mulVec (fun k ↦ g k y) ⟨N - 1, by omega⟩) =
        goeStepFunc γ u v y * (-Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) *
            TauCeti.hermiteFunction (N - 1) x * hermitePsiVolterra (N - 2) y) +
          (1 - goeStepFunc γ u v y) * ∑ r : Fin p,
            if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
              γ r * (Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (N - 1) x *
                (hermitePsiVolterra (N - 2) (u r) -
                  hermitePsiVolterra (N - 2) (goeClipEnd y (v r))))
            else 0 := by
    dsimp only [g, ψ]; rw [mulVec_stepG_neg a γ u v y ⟨N - 1, by omega⟩]
    have hvol := hermiteTridiagInv_mulVec_volterra_last hN y
    have hJpsi : ∫ s in Set.Ioc a y, goeStepFunc γ u v s *
        (hermiteTridiagInv N).mulVec (fun k ↦ TauCeti.hermiteFunction k.val s)
          ⟨N - 1, by omega⟩ ∂volume =
        Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * ∑ r : Fin p,
          if u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true then
            γ r * (hermitePsiVolterra (N - 2) (u r) -
              hermitePsiVolterra (N - 2) (goeClipEnd y (v r)))
          else 0 := by
      rw [show ∫ s in Set.Ioc a y, goeStepFunc γ u v s *
            (hermiteTridiagInv N).mulVec (fun k ↦ TauCeti.hermiteFunction k.val s)
              ⟨N - 1, by omega⟩ ∂volume =
          Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) *
            ∫ s in Set.Ioc a y, goeStepFunc γ u v s * TauCeti.hermiteFunction (N - 2) s ∂volume by
        rw [← MeasureTheory.integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          rw [hermiteTridiagInv_mulVec_hermiteFunction_last hN s]; ring,
        setIntegral_Ioc_goeStepFunc_mul hu (TauCeti.integrable_hermiteFunction (N - 2))]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hcond : u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
          ← hermitePsiVolterra_sub_eq_setIntegral_Ioc (N - 2) ((stepClipCond_iff _ _ _).mp hcond).2]
      · rw [ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]
    rw [hvol, hJpsi, mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1; · ring
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hcond : u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim]; ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]; ring
  rw [hsplit, hfirst, hlast, goeStepQKernel_def, add_add_add_comm]; congr 1; · ring
  rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hcond : u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim, ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim]; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]; ring

private lemma goeStepLeftVec_eq_dotProduct {N p : ℕ} (hN : 1 ≤ N) {a : ℝ} {γ : Fin p → ℝ}
    {u : Fin p → ℝ} {v : Fin p → Option ℝ} (hu : ∀ r, a ≤ u r) (x : ℝ) :
    let ψ : Fin N → ℝ → ℝ := fun k t ↦ TauCeti.hermiteFunction k.val t
    let f : Fin N → ℝ → ℝ := fun k t ↦ (hermiteTridiagInv N).mulVec (fun i ↦ ψ i t) k
    let b_φ : Fin N → ℝ := fun k ↦ ∫ t in Set.Ioi a, goeStepFunc γ u v t * ψ k t ∂volume
    dotProduct b_φ (fun k ↦ f k x) = goeStepLeftVec N γ u v x := by
  intro ψ f b_φ; rw [dotProduct_comm]
  have hsplit := sum_tridiag_mul_eq_range_add_last hN (fun i ↦ ψ i x) b_φ
  change dotProduct (fun k ↦ f k x) b_φ = _ at hsplit
  have hfirst : (∑ i ∈ Finset.range (N - 1),
      if h : i < N then ψ ⟨i, h⟩ x * (-(hermiteTridiagInv N).mulVec b_φ ⟨i, h⟩) else 0) =
        ∑ r : Fin p, γ r * (-goeStepSubKernelDiff N x (u r) (v r)) := by
    have hterm (i : ℕ) (hi : i ∈ Finset.range (N - 1)) :
        (if h : i < N then ψ ⟨i, h⟩ x * (-(hermiteTridiagInv N).mulVec b_φ ⟨i, h⟩) else 0) =
          ∑ r : Fin p, γ r * (TauCeti.hermiteFunction i x *
            (-(∫ t in goeStepSet (u r) (v r), deriv (TauCeti.hermiteFunction i) t ∂volume))) := by
      have hi1 : i + 1 < N := by rw [Finset.mem_range] at hi; omega
      have hiN : i < N := by omega
      simp only [hiN, ↓reduceDIte]; dsimp only [b_φ, ψ]
      rw [mulVec_setIntegral_goeStepFunc_mul (Set.Ioi a) ⟨i, hiN⟩,
        setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by
          rw [hermiteTridiagInv_mulVec_hermiteFunction_of_lt (⟨i, hiN⟩ : Fin N) hi1 t]),
        setIntegral_Ioi_goeStepFunc_mul hu (integrable_deriv_hermiteFunction i),
        ← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1; simp_rw [setIntegral_goeStepSet_deriv_hermiteFunction]
    cases vr : v r with
    | none => simp only [goeStepSubKernelDiff_none, neg_neg, hermiteSubKernel_eq_sum_range hN]
    | some v₀ =>
        simp only [goeStepSubKernelDiff_some]; by_cases huv : u r ≤ v₀
        · simp only [huv, ↓reduceIte, neg_sub, hermiteSubKernel_eq_sum_range hN,
            ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp [huv]
  have hlast : ψ ⟨N - 1, by omega⟩ x * (-(hermiteTridiagInv N).mulVec b_φ ⟨N - 1, by omega⟩) =
      ∑ r : Fin p, γ r * (-(Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) *
        TauCeti.hermiteFunction (N - 1) x * goeStepVolterraDiff (N - 2) (u r) (v r))) := by
    dsimp only [b_φ, ψ]; rw [mulVec_setIntegral_goeStepFunc_mul (Set.Ioi a) ⟨N - 1, by omega⟩,
      show ∫ t in Set.Ioi a, goeStepFunc γ u v t *
          (hermiteTridiagInv N).mulVec (fun k ↦ TauCeti.hermiteFunction k.val t)
            ⟨N - 1, by omega⟩ ∂volume =
        Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) *
          ∫ t in Set.Ioi a, goeStepFunc γ u v t * TauCeti.hermiteFunction (N - 2) t ∂volume by
        rw [← MeasureTheory.integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          rw [hermiteTridiagInv_mulVec_hermiteFunction_last hN t]; ring,
      setIntegral_Ioi_goeStepFunc_mul hu (TauCeti.integrable_hermiteFunction (N - 2)),
      Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [setIntegral_goeStepSet_hermiteFunction]; ring
  rw [hsplit, hfirst, hlast, ← Finset.sum_add_distrib, goeStepLeftVec_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma stepWeight_rankOne_fredholm_det {N p : ℕ} (hN : 1 ≤ N) {a : ℝ} {γ : Fin p → ℝ}
    {u : Fin p → ℝ} {v : Fin p → Option ℝ} (hu : ∀ r, a ≤ u r) :
    let ψ : Fin N → ℝ → ℝ := fun k x ↦ TauCeti.hermiteFunction k.val x
    let φ := goeStepFunc γ u v
    let b_φ : Fin N → ℝ := fun j ↦ ∫ x in Set.Ioi a, φ x * ψ j x ∂volume
    let g : Fin N → ℝ → ℝ := fun j y ↦
      φ y * hermitePsiVolterra j.val y - (1 - φ y) * ∫ t in Set.Ioc a y, φ t * ψ j t ∂volume
    let H : Matrix (Fin N) (Fin N) ℝ :=
      hermiteTridiagInv N * Matrix.of fun i j ↦ ∫ y in Set.Ioi a, ψ i y * g j y ∂volume
    let eLast : Fin N → ℝ := Pi.single ⟨N - 1, by omega⟩ 1
    (1 - H).det = bbpFredDet (goeStepQKernel N γ u v) a ∧
      (1 - H + Matrix.vecMulVec ((-hermiteGOECoeff N) • eLast) (Hᵀ.mulVec b_φ)).det =
        bbpFredDet (goeStepPKernel N γ u v) a := by
  intro ψ φ b_φ g H eLast
  let J := hermiteTridiagInv N
  let f : Fin N → ℝ → ℝ := fun k x ↦ J.mulVec (fun i ↦ ψ i x) k
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  have hφ_meas : Measurable φ := measurable_goeStepFunc γ u v
  have h1mφ_bd (x : ℝ) : |1 - φ x| ≤ 1 + ∑ r : Fin p, |γ r| :=
    (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (abs_goeStepFunc_le γ u v x) 1)
  have hpsi_g_int (i j : Fin N) : Integrable (fun y ↦ ψ i y * g j y) volume := by
    have hφψ_j := integrable_mul_hermiteFunction_of_bdd hφ_meas (abs_goeStepFunc_le γ u v) j.val
    have hm_g : Measurable (g j) :=
      (hφ_meas.mul (continuous_hermitePsiVolterra j.val).measurable).sub
        ((measurable_const.sub hφ_meas).mul (measurable_prefixIntegral_Ioc a hφψ_j))
    have hbd_g (y : ℝ) : |g j y| ≤
        (∑ r : Fin p, |γ r|) * ((1 / 2 : ℝ) * ∫ t : ℝ, |ψ j t| ∂volume) +
          (1 + ∑ r : Fin p, |γ r|) * ∫ t : ℝ, |φ t * ψ j t| ∂volume := by
      dsimp only [g]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul (abs_goeStepFunc_le γ u v y)
          (abs_hermitePsiVolterra_le j.val y) (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul (h1mφ_bd y) (abs_prefixIntegral_Ioc_le a hφψ_j y)
          (abs_nonneg _) (by positivity)
    exact (integrable_mul_hermiteFunction_of_bdd hm_g hbd_g i.val).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hfg_sum (k j : Fin N) :
      (fun y ↦ f k y * g j y) = fun y ↦ ∑ i : Fin N, J k i * (ψ i y * g j y) := by
    funext y; simp only [f, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfg_int (k j : Fin N) : IntegrableOn (fun y ↦ f k y * g j y) (Set.Ioi a) volume := by
    rw [hfg_sum k j]
    exact integrable_finsetSum _ fun i _ ↦ (hpsi_g_int i j).integrableOn.const_mul _
  have hH_eq : H = Matrix.of fun k j ↦ ∫ y in Set.Ioi a, f k y * g j y ∂volume := by
    ext k j; simp only [H, Matrix.mul_apply, Matrix.of_apply]; rw [hfg_sum k j,
      integral_finsetSum _ fun i _ ↦ (hpsi_g_int i j).integrableOn.const_mul _]
    exact Finset.sum_congr rfl fun _ _ ↦ (MeasureTheory.integral_const_mul _ _).symm
  refine ⟨by rw [hH_eq, ← fredholmDet_finiteRank_eq_det_one_sub hfg_int]; exact
    fredholmDet_congr_Ioi fun x _ y _ ↦ goeStepQKernel_eq_sum_tridiag hN hu x y, ?_⟩
  let fMod : Fin N → ℝ → ℝ := fun k x ↦
    f k x + (if k = lastIdx then hermiteGOECoeff N * dotProduct b_φ (fun r ↦ f r x) else 0)
  have hdot_sum (j : Fin N) : (fun x ↦ dotProduct b_φ (fun r ↦ f r x) * g j x) =
      fun x ↦ ∑ r : Fin N, b_φ r * (f r x * g j x) := by
    funext x; simp only [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdot_int (j : Fin N) :
      IntegrableOn (fun x ↦ dotProduct b_φ (fun r ↦ f r x) * g j x) (Set.Ioi a) volume := by
    rw [hdot_sum j]; exact integrable_finsetSum _ fun r _ ↦ (hfg_int r j).const_mul _
  have hfMod_int (k j : Fin N) : IntegrableOn (fun x ↦ fMod k x * g j x) (Set.Ioi a) volume := by
    by_cases hk : k = lastIdx
    · rw [show (fun x ↦ fMod k x * g j x) = fun x ↦ f k x * g j x +
          hermiteGOECoeff N * (dotProduct b_φ (fun r ↦ f r x) * g j x) by
        funext x; simp only [fMod, hk, ↓reduceIte]; ring]
      exact (hfg_int k j).add ((hdot_int j).const_mul _)
    · rw [show (fun x ↦ fMod k x * g j x) = fun x ↦ f k x * g j x by funext x; simp [fMod, hk]]
      exact hfg_int k j
  have hP_mat : 1 - H + Matrix.vecMulVec ((-hermiteGOECoeff N) • eLast) (Hᵀ.mulVec b_φ) =
      1 - Matrix.of fun k j ↦ ∫ x in Set.Ioi a, fMod k x * g j x ∂volume := by
    ext k j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    have hH_kj : H k j = ∫ x in Set.Ioi a, f k x * g j x ∂volume := by rw [hH_eq]; rfl
    have hHtb : Hᵀ.mulVec b_φ j =
        ∫ x in Set.Ioi a, dotProduct b_φ (fun r ↦ f r x) * g j x ∂volume := by
      rw [Matrix.mulVec, dotProduct, hdot_sum j,
        integral_finsetSum _ fun r _ ↦ (hfg_int r j).const_mul _]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [MeasureTheory.integral_const_mul, Matrix.transpose_apply, hH_eq, Matrix.of_apply,
          mul_comm]
    by_cases hk : k = lastIdx
    · rw [show (fun x ↦ fMod k x * g j x) = fun x ↦ f k x * g j x +
          hermiteGOECoeff N * (dotProduct b_φ (fun r ↦ f r x) * g j x) by
        funext x; simp only [fMod, hk, ↓reduceIte]; ring,
        MeasureTheory.integral_add (hfg_int k j) ((hdot_int j).const_mul _),
        MeasureTheory.integral_const_mul, ← hH_kj, ← hHtb]
      simp only [eLast, lastIdx, hk, Pi.single_eq_same, mul_one]; ring
    · rw [show (fun x ↦ fMod k x * g j x) = fun x ↦ f k x * g j x by funext x; simp [fMod, hk],
        ← hH_kj]; simp [eLast, lastIdx, hk]
  have hg_last (y : ℝ) : g lastIdx y = goeStepRightVec N γ u v y := by
    dsimp only [g, lastIdx, ψ, φ]
    rw [setIntegral_Ioc_goeStepFunc_mul hu (TauCeti.integrable_hermiteFunction (N - 1)),
      goeStepRightVec_def]; congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hcond : u r < y ∧ (v r).all (fun v₀ ↦ decide (u r ≤ v₀)) = true
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
        ← hermitePsiVolterra_sub_eq_setIntegral_Ioc (N - 1) ((stepClipCond_iff _ _ _).mp hcond).2]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]
  rw [hP_mat, ← fredholmDet_finiteRank_eq_det_one_sub hfMod_int]
  refine fredholmDet_congr_Ioi fun x _ y _ ↦ ?_
  have hsplit : ∑ k : Fin N, fMod k x * g k y = (∑ k : Fin N, f k x * g k y) +
      hermiteGOECoeff N * dotProduct b_φ (fun r ↦ f r x) * g lastIdx y := by
    simp_rw [show ∀ k : Fin N, fMod k x * g k y = f k x * g k y +
        (if k = lastIdx then hermiteGOECoeff N * dotProduct b_φ (fun r ↦ f r x) * g k y else 0) by
      intro k; dsimp only [fMod]; split_ifs <;> ring, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_ite_eq']; simp
  rw [hsplit, goeStepQKernel_eq_sum_tridiag hN hu x y, goeStepLeftVec_eq_dotProduct hN hu x,
    hg_last y, goeStepPKernel_def]

/-- **Exact step-weight skew-Gram to scalar Fredholm determinant theorem**: for every `m : ℕ`
(`N = 2 * (m + 1)`), threshold `a : ℝ`, and finite step parameters `γ : Fin p → ℝ`,
`u : Fin p → ℝ`, `v : Fin p → Option ℝ` with `∀ r, a ≤ u r`, the normalized skew-Gram determinant
`(hermiteTridiagInv N).det * det(skewGram Set.univ ((1 - φ) · ψ))` equals an explicit linear
combination of two scalar Fredholm determinants `bbpFredDet` on `Set.Ioi a` built from
`goeStepQKernel N γ u v` and `goeStepPKernel N γ u v`. -/
theorem det_skewGram_stepWeight_eq_fredholmDet (m : ℕ) (a : ℝ) {p : ℕ}
    (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) (hu : ∀ r : Fin p, a ≤ u r) :
    let N := 2 * (m + 1)
    let φ := goeStepFunc γ u v
    (hermiteTridiagInv N).det *
        (skewGram Set.univ
          (fun k : Fin N ↦ fun x ↦ (1 - φ x) * TauCeti.hermiteFunction k.val x)).det =
      (-hermiteGOECoeff N * goeStepLastMoment N γ u v) *
          bbpFredDet (goeStepQKernel N γ u v) a +
        bbpFredDet (goeStepPKernel N γ u v) a := by
  intro N φ; have hN1 : 1 ≤ N := by dsimp [N]; omega
  let ψ : Fin N → ℝ → ℝ := fun k x ↦ TauCeti.hermiteFunction k.val x
  let A_inf : Matrix (Fin N) (Fin N) ℝ := skewGram Set.univ ψ
  let A_w : Matrix (Fin N) (Fin N) ℝ := skewGram Set.univ (fun k x ↦ (1 - φ x) * ψ k x)
  let J : Matrix (Fin N) (Fin N) ℝ := hermiteTridiagInv N
  let b_φ : Fin N → ℝ := fun j ↦ ∫ x in Set.Ioi a, φ x * ψ j x ∂volume
  let a_inf : Fin N → ℝ := fun j ↦ hermitePsiTotal j.val
  let g : Fin N → ℝ → ℝ := fun j y ↦
    φ y * hermitePsiVolterra j.val y - (1 - φ y) * ∫ t in Set.Ioc a y, φ t * ψ j t ∂volume
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let eLast : Fin N → ℝ := Pi.single lastIdx 1
  have h1mφ_bd (x : ℝ) : |1 - φ x| ≤ 1 + ∑ r : Fin p, |γ r| :=
    (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (abs_goeStepFunc_le γ u v x) 1)
  have hAw_skew : A_wᵀ = -A_w := skewGram_transpose fun k ↦
    (integrable_mul_hermiteFunction_of_bdd (measurable_const.sub (measurable_goeStepFunc γ u v))
      h1mφ_bd k.val).integrableOn
  let H_raw : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ ∫ y in Set.Ioi a, ψ i y * g j y ∂volume
  let H : Matrix (Fin N) (Fin N) ℝ := J * H_raw
  have hmat_eq : A_w + Matrix.vecMulVec ((-(1 / 2 : ℝ)) • b_φ) b_φ =
      A_inf - H_raw - Matrix.vecMulVec ((1 / 2 : ℝ) • a_inf) b_φ := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, H_raw, Matrix.of_apply, A_w, A_inf, b_φ, a_inf, g, φ, ψ]
    have h := skewGram_stepWeight_sub_half_sq γ u v hu i j; dsimp only at h; linarith
  obtain ⟨_, hJA⟩ := skewGram_hermiteFunction_univ_mul_tridiagInv m
  have hJmul_eq : J * (A_inf - H_raw - Matrix.vecMulVec ((1 / 2 : ℝ) • a_inf) b_φ) =
      1 - H + Matrix.vecMulVec ((-hermiteGOECoeff N) • eLast) b_φ := by
    have hJtot := hermiteTridiagInv_mulVec_total m
    have hJrk : J * Matrix.vecMulVec ((1 / 2 : ℝ) • a_inf) b_φ =
        Matrix.vecMulVec (hermiteGOECoeff N • eLast) b_φ := by
      ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ k : Fin N, J i k * ((1 / 2 : ℝ) * a_inf k * b_φ j) =
          (1 / 2 : ℝ) * (J.mulVec a_inf i) * b_φ j by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      have h2 := congr_fun hJtot i; simp only [Pi.smul_apply, smul_eq_mul] at h2
      change (1 / 2 : ℝ) *
        ((hermiteTridiagInv N).mulVec (fun k : Fin N ↦ hermitePsiTotal k.val) i) * b_φ j = _
      rw [h2, hermiteGOECoeff_def]; dsimp only [eLast, lastIdx]; ring
    rw [Matrix.mul_sub, Matrix.mul_sub, hJA, hJrk]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, H]; ring
  rw [(det_skewSymm_add_symmRankOne hAw_skew b_φ (-(1 / 2 : ℝ))).symm, hmat_eq, ← Matrix.det_mul,
    hJmul_eq, det_one_sub_add_rankOne_eq H ((-hermiteGOECoeff N) • eLast) b_φ]
  have hlast_mom : b_φ lastIdx = goeStepLastMoment N γ u v := by
    dsimp only [b_φ, lastIdx, ψ, φ]
    rw [setIntegral_Ioi_goeStepFunc_mul hu (TauCeti.integrable_hermiteFunction (N - 1)),
      goeStepLastMoment_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [setIntegral_goeStepSet_hermiteFunction]
    cases vr : v r with
    | some _ => simp
    | none =>
        simp only [goeStepVolterraDiff_none]
        rw [show N - 1 = 2 * m + 1 by dsimp [N]; omega, hermitePsiTotal_odd m, mul_zero, add_zero]
  have hdot : dotProduct b_φ ((-hermiteGOECoeff N) • eLast) =
      -hermiteGOECoeff N * goeStepLastMoment N γ u v := by
    rw [dotProduct_smul, smul_eq_mul, ← hlast_mom]; congr 1
    rw [dotProduct, Finset.sum_eq_single lastIdx (fun _ _ hk ↦ by simp [eLast, hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [eLast]
  obtain ⟨hdetQ, hdetP⟩ := stepWeight_rankOne_fredholm_det hN1 hu
  rw [hdot, hdetQ, hdetP]

/-- **Combined finite-`N` Hermite--GOE step-weight generating function theorem**: for every `m : ℕ`
(`N = 2 * (m + 1)`), threshold `a : ℝ`, and finite step parameters `γ : Fin p → ℝ`,
`u : Fin p → ℝ`, `v : Fin p → Option ℝ` with `∀ r, a ≤ u r`, the squared expectation ratio of
`∏ j, (1 - goeStepFunc γ u v (x j))` under `goeRescaledSymmWeight` equals the explicit rank-one
combination of scalar Fredholm determinants `bbpFredDet` on `Set.Ioi a`. -/
theorem hermiteGOE_stepWeight_ratio_sq_eq_fredholmDet (m : ℕ) (a : ℝ) {p : ℕ}
    (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) (hu : ∀ r : Fin p, a ≤ u r) :
    let N := 2 * (m + 1)
    let φ := goeStepFunc γ u v
    ((∫ x : Fin N → ℝ, (∏ j : Fin N, (1 - φ (x j))) * goeRescaledSymmWeight x ∂volume) /
        (∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume)) ^ 2 =
      (-hermiteGOECoeff N * goeStepLastMoment N γ u v) *
          bbpFredDet (goeStepQKernel N γ u v) a +
        bbpFredDet (goeStepPKernel N γ u v) a := by
  intro N φ
  exact (hermiteGOE_ratio_sq_eq_det_skewGram m
    (measurable_const.sub (measurable_goeStepFunc γ u v))
    ⟨1 + ∑ r : Fin p, |γ r|, fun x ↦ (abs_sub _ _).trans
      (by rw [abs_one]; exact add_le_add_right (abs_goeStepFunc_le γ u v x) 1)⟩).trans
    (det_skewGram_stepWeight_eq_fredholmDet m a γ u v hu)

/-- **Exact finite-`N` GOE step-weight expectation-square Fredholm determinant identity**: for even
`N = 2 * (m + 1)` and any finite step function `goeStepFunc γ u v` supported in `(a, ∞)`, the
squared GOE expectation of `∏ i, (1 - φ(√(N / 2) μ_i))` equals the explicit rank-one combination of
scalar Fredholm determinants `bbpFredDet` on `Set.Ioi a`. -/
theorem integral_goe_stepWeight_sq_eq_fredholmDet (m : ℕ) (a : ℝ) {p : ℕ}
    (γ : Fin p → ℝ) (u : Fin p → ℝ) (v : Fin p → Option ℝ) (hu : ∀ r : Fin p, a ≤ u r) :
    let N := 2 * (m + 1)
    let φ := goeStepFunc γ u v
    (∫ g, (∏ i : Fin N, (1 - φ (Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)))) ∂(gaussianMatrixMeasure N)) ^ 2 =
      (-hermiteGOECoeff N * goeStepLastMoment N γ u v) *
          bbpFredDet (goeStepQKernel N γ u v) a +
        bbpFredDet (goeStepPKernel N γ u v) a := by
  intro N φ
  exact (integral_goe_rescaled_prod_sq_eq_det_skewGram m
    (measurable_const.sub (measurable_goeStepFunc γ u v))
    ⟨1 + ∑ r : Fin p, |γ r|, fun x ↦ (abs_sub _ _).trans
      (by rw [abs_one]; exact add_le_add_right (abs_goeStepFunc_le γ u v x) 1)⟩).trans
    (det_skewGram_stepWeight_eq_fredholmDet m a γ u v hu)

/-! ### Single-ray Tracy--Widom GOE specialization and non-vacuity witnesses -/

/-- For a single unbounded ray `(t, ∞)` with weight `γ = 1`, `1 - goeStepFunc` equals the indicator
of `(-∞, t]`. -/
theorem one_sub_goeStepFunc_singleRay (t x : ℝ) :
    1 - goeStepFunc (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ t) (fun _ ↦ none) x =
      (Set.Iic t).indicator (1 : ℝ → ℝ) x := by
  rw [goeStepFunc_def, Fin.sum_univ_one]; by_cases hx : x ≤ t
  · simp [Set.indicator, show x ∈ Set.Iic t from hx, show x ∉ Set.Ioi t from not_lt.mpr hx]
  · simp [Set.indicator, show x ∉ Set.Iic t from hx, show x ∈ Set.Ioi t from lt_of_not_ge hx]

/-- On `y ∈ Set.Ioi t`, the single-ray `goeStepQKernel` (`p = 1`, `γ = 1`, `u = t`, `v = none`)
simplifies to `K_{N - 1}(x, y) - √((N - 1) / 2) ψ_{N - 1}(x) V_{N - 2}(y)`. -/
theorem goeStepQKernel_singleRay_of_gt (N : ℕ) {t : ℝ} (x : ℝ) {y : ℝ} (hy : t < y) :
    goeStepQKernel N (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ t) (fun _ ↦ none) x y =
      hermiteSubKernel N x y -
        Real.sqrt (((N - 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction (N - 1) x *
          hermitePsiVolterra (N - 2) y := by
  have hφ : goeStepFunc (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ t) (fun _ ↦ none) y = 1 := by
    rw [goeStepFunc_def, Fin.sum_univ_one]; simp [Set.indicator, show y ∈ Set.Ioi t from hy]
  rw [goeStepQKernel_def, hφ]; ring

/-- **Single-ray Hermite--GOE maximum-eigenvalue gap identity**: for even `N = 2 * (m + 1)` and any
threshold `t : ℝ`, the squared ratio of the `(-∞, t]^N` integral of `goeRescaledSymmWeight` to its
total integral equals the single-ray rank-one combination of scalar Fredholm determinants on
`Set.Ioi t`. -/
theorem hermiteGOE_maxWeight_ratio_sq_eq_fredholmDet (m : ℕ) (t : ℝ) :
    let N := 2 * (m + 1)
    let γ : Fin 1 → ℝ := fun _ ↦ 1
    let u : Fin 1 → ℝ := fun _ ↦ t
    let v : Fin 1 → Option ℝ := fun _ ↦ none
    ((∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Iic t), goeRescaledSymmWeight x ∂volume) /
        (∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume)) ^ 2 =
      (-hermiteGOECoeff N * hermitePsiVolterra (N - 1) t) *
          bbpFredDet (goeStepQKernel N γ u v) t +
        bbpFredDet (goeStepPKernel N γ u v) t := by
  intro N γ u v
  have hmain := hermiteGOE_stepWeight_ratio_sq_eq_fredholmDet m t γ u v (fun _ ↦ le_rfl)
  have hmom : goeStepLastMoment N γ u v = hermitePsiVolterra (N - 1) t := by
    rw [goeStepLastMoment_def, Fin.sum_univ_one]; simp [γ, u, v]
  rw [show ∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Iic t), goeRescaledSymmWeight x ∂volume =
      ∫ x : Fin N → ℝ,
        (∏ j : Fin N, (1 - goeStepFunc γ u v (x j))) * goeRescaledSymmWeight x ∂volume by
    rw [← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [γ, u, v]; simp_rw [one_sub_goeStepFunc_singleRay t]
    by_cases hx : x ∈ Set.univ.pi (fun _ : Fin N ↦ Set.Iic t)
    · rw [Set.indicator_of_mem hx, Finset.prod_eq_one fun j _ ↦ by
        simp [Set.indicator_of_mem (hx j (Set.mem_univ j))], one_mul]
    · rw [Set.indicator_of_notMem hx]; simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨j₀, hj₀⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Set.indicator_of_notMem hj₀]),
        zero_mul]]
  dsimp only at hmain; rw [hmom] at hmain; exact hmain

/-- Concrete non-vacuity witness for `goeStepFunc_mem_Ico` on two disjoint intervals
`(0, 1]` and `(2, ∞)` indexed by `Fin 2`. -/
theorem exists_nontrivial_goeStepFunc :
    ∃ (γ : Fin 2 → ℝ) (u : Fin 2 → ℝ) (v : Fin 2 → Option ℝ),
      Pairwise (fun r s ↦ Disjoint (goeStepSet (u r) (v r)) (goeStepSet (u s) (v s))) ∧
      (∀ r, γ r ∈ Set.Ico (0 : ℝ) 1) ∧ (∀ r, (0 : ℝ) ≤ u r) ∧
      goeStepFunc γ u v 0 = 0 ∧ goeStepFunc γ u v (1 / 2 : ℝ) = 1 / 2 ∧
      goeStepFunc γ u v 3 = 1 / 3 := by
  let γ : Fin 2 → ℝ := ![1 / 2, 1 / 3]
  let u : Fin 2 → ℝ := ![0, 2]
  let v : Fin 2 → Option ℝ := ![some 1, none]
  have h01 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 2) :=
    Set.disjoint_left.2 fun t ht1 ht2 ↦ by
      rw [Set.mem_Ioc] at ht1; rw [Set.mem_Ioi] at ht2; linarith
  have hdisj : Pairwise (fun r s ↦ Disjoint (goeStepSet (u r) (v r)) (goeStepSet (u s) (v s))) := by
    intro r s hrs
    fin_cases r <;> fin_cases s
    · exact absurd rfl hrs
    · exact h01
    · exact h01.symm
    · exact absurd rfl hrs
  refine ⟨γ, u, v, hdisj, fun r ↦ ?_, fun r ↦ ?_,
    goeStepFunc_eq_zero_of_le (fun r ↦ ?_) le_rfl, ?_, ?_⟩
  · fin_cases r <;> refine ⟨by norm_num [γ], by norm_num [γ]⟩
  · fin_cases r <;> norm_num [u]
  · fin_cases r <;> norm_num [u]
  · rw [goeStepFunc_def, Fin.sum_univ_two]
    have hm0 : (1 / 2 : ℝ) ∈ goeStepSet (u 0) (v 0) := by
      simp [u, v]; norm_num
    have hm1 : (1 / 2 : ℝ) ∉ goeStepSet (u 1) (v 1) := by
      simp [u, v]; norm_num
    rw [Set.indicator_of_mem hm0, Set.indicator_of_notMem hm1]
    simp [γ]
  · rw [goeStepFunc_def, Fin.sum_univ_two]
    have hm0 : (3 : ℝ) ∉ goeStepSet (u 0) (v 0) := by
      simp [u, v]
    have hm1 : (3 : ℝ) ∈ goeStepSet (u 1) (v 1) := by
      simp [u, v]; norm_num
    rw [Set.indicator_of_notMem hm0, Set.indicator_of_mem hm1]
    simp [γ]

/-- Concrete non-vacuity witness for `hermiteGOE_stepWeight_ratio_sq_eq_fredholmDet` at `m = 0`
(`N = 2`): for the two-step function with weights `1 / 2` on `(0, 1]` and `1 / 3` on `(2, ∞)`,
the Fredholm-determinant combination is strictly positive. -/
theorem hermiteGOE_stepWeight_ratio_pos_witness :
    let γ : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    let u : Fin 2 → ℝ := ![0, 2]
    let v : Fin 2 → Option ℝ := ![some 1, none]
    0 < (-hermiteGOECoeff 2 * goeStepLastMoment 2 γ u v) *
          bbpFredDet (goeStepQKernel 2 γ u v) 0 +
        bbpFredDet (goeStepPKernel 2 γ u v) 0 := by
  intro γ u v
  have hu : ∀ r, (0 : ℝ) ≤ u r := fun r ↦ by fin_cases r <;> norm_num [u]
  rw [← hermiteGOE_stepWeight_ratio_sq_eq_fredholmDet 0 0 γ u v hu]
  have h01 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 2) :=
    Set.disjoint_left.2 fun t ht1 ht2 ↦ by
      rw [Set.mem_Ioc] at ht1; rw [Set.mem_Ioi] at ht2; linarith
  have hdisj : Pairwise (fun r s ↦ Disjoint (goeStepSet (u r) (v r)) (goeStepSet (u s) (v s))) := by
    intro r s hrs
    fin_cases r <;> fin_cases s
    · exact absurd rfl hrs
    · exact h01
    · exact h01.symm
    · exact absurd rfl hrs
  have hγ_mem : ∀ r, γ r ∈ Set.Ico (0 : ℝ) 1 := fun r ↦ by
    fin_cases r <;> refine ⟨by norm_num [γ], by norm_num [γ]⟩
  have hγ_le (t : ℝ) : (1 / 2 : ℝ) ≤ 1 - goeStepFunc γ u v t := by
    have hmem := goeStepFunc_mem_Ico hdisj hγ_mem t
    have hval : goeStepFunc γ u v t ≤ 1 / 2 := by
      rw [goeStepFunc_def, Fin.sum_univ_two]
      by_cases ht0 : t ∈ goeStepSet (u 0) (v 0)
      · have ht1 : t ∉ goeStepSet (u 1) (v 1) :=
          Set.disjoint_left.1 (hdisj (by decide : (0 : Fin 2) ≠ 1)) ht0
        rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht1]
        simp [γ]
      · by_cases ht1 : t ∈ goeStepSet (u 1) (v 1)
        · rw [Set.indicator_of_notMem ht0, Set.indicator_of_mem ht1]
          simp [γ]; norm_num
        · rw [Set.indicator_of_notMem ht0, Set.indicator_of_notMem ht1]
          norm_num
    linarith [hmem.1]
  have hprod_ge (x : Fin 2 → ℝ) :
      (1 / 4 : ℝ) * goeRescaledSymmWeight x ≤
        (∏ j : Fin 2, (1 - goeStepFunc γ u v (x j))) * goeRescaledSymmWeight x := by
    refine mul_le_mul_of_nonneg_right ?_ (goeRescaledSymmWeight_nonneg x)
    rw [Fin.prod_univ_two]; nlinarith [hγ_le (x 0), hγ_le (x 1)]
  have hint0 := integrable_goeRescaledSymmWeight 2 (by omega)
  have hmeas_prod : Measurable (fun x : Fin 2 → ℝ ↦ ∏ j : Fin 2, (1 - goeStepFunc γ u v (x j))) :=
    Finset.measurable_prod _ fun j _ ↦
      (measurable_const.sub (measurable_goeStepFunc γ u v)).comp (measurable_pi_apply j)
  have hint_w : Integrable (fun x : Fin 2 → ℝ ↦
      (∏ j : Fin 2, (1 - goeStepFunc γ u v (x j))) * goeRescaledSymmWeight x) volume := by
    refine hint0.norm.mono' (hmeas_prod.aestronglyMeasurable.mul hint0.aestronglyMeasurable) ?_
    filter_upwards with x; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have hbd : ∏ j : Fin 2, |1 - goeStepFunc γ u v (x j)| ≤ 1 := by
      rw [Fin.prod_univ_two]
      nlinarith [abs_nonneg (1 - goeStepFunc γ u v (x 0)), abs_nonneg (1 - goeStepFunc γ u v (x 1)),
        abs_one_sub_goeStepFunc_le_one hdisj hγ_mem (x 0),
        abs_one_sub_goeStepFunc_le_one hdisj hγ_mem (x 1)]
    simpa using mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  have hle := MeasureTheory.integral_mono (hint0.const_mul (1 / 4 : ℝ)) hint_w hprod_ge
  rw [MeasureTheory.integral_const_mul] at hle
  exact sq_pos_of_pos (div_pos (by linarith [integral_goeRescaledSymmWeight_pos 2 (by omega)])
    (integral_goeRescaledSymmWeight_pos 2 (by omega)))

end ProbabilityTheory
