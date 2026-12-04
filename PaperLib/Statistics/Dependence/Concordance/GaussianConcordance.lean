/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import PaperLib.Statistics.Dependence.Concordance.GradeCorrelation
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import PaperLib.Probability.Distributions.BivariateGaussian.Plackett
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Greiner's Equality, Moran's Equality, and Monotone Invariance of Rank Correlations

This module establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
the classical closed-form concordance evaluations for the standard bivariate normal distribution
and the strict monotone and antitone invariance of population Kendall's tau and Spearman's grade
correlation on real random variables:

1. **Greiner's Equality for Bivariate Normal Kendall's Tau**: For every correlation parameter
   `|ρ| ≤ 1`, independent-copy differencing `(Y₁ - Y₂) / √2` preserves the standard bivariate
   normal law, reducing Kendall's tau to `4 * Φ₂(0, 0; ρ) - 1 = (2 / π) * arcsin ρ`.
2. **Moran's Equality for Bivariate Normal Spearman's Grade Correlation**: For every `|ρ| ≤ 1`,
   the probability integral transforms `Φ(Y₁)` and `Φ(Y₂)` have uniform `[0, 1]` laws with mean
   `1 / 2`, variance `1 / 12`, and product expectation `Φ₂(0, 0; ρ / 2)`, yielding
   `spearmanGradeCorr Prod.fst Prod.snd (bivariateStdNormal ρ) = (6 / π) * arcsin (ρ / 2)`.
3. **Strict Monotone and Antitone Invariance on Random Variables**: Under strictly increasing or
   strictly decreasing coordinate transformations `f, g : ℝ → ℝ`, both `kendallTauFun (f ∘ X)
   (g ∘ Y) μ` and (under atom-free marginals for antitone maps) `spearmanGradeCorr (f ∘ X)
   (g ∘ Y) μ` coincide with their untransformed counterparts.

## Main results

* `ProbabilityTheory.kendallTau_bivariateStdNormal`: Greiner's equality
  `kendallTau (bivariateStdNormal ρ) = (2 / π) * Real.arcsin ρ` for `|ρ| ≤ 1`.
* `ProbabilityTheory.spearmanGradeCorr_bivariateStdNormal`: Moran's equality
  `spearmanGradeCorr Prod.fst Prod.snd (bivariateStdNormal ρ) = (6 / π) * Real.arcsin (ρ / 2)`
  for `|ρ| ≤ 1`.
* `ProbabilityTheory.kendallTauFun_comp_strictMono`,
  `ProbabilityTheory.kendallTauFun_comp_strictAnti`: strict monotone and strict antitone
  invariance of population Kendall's tau on random variables.
* `ProbabilityTheory.spearmanGradeCorr_comp_strictMono`,
  `ProbabilityTheory.spearmanGradeCorr_comp_strictAnti`: strict monotone and strict antitone
  invariance of population Spearman grade correlation (with atom-free marginals in the antitone
  case).

## References

* M. G. Kendall, *A new measure of rank correlation*, Biometrika **30** (1938), no. 1/2, 81–93,
  `doi:10.1093/biomet/30.1-2.81`.
* P. A. P. Moran, *Rank correlation and product-moment correlation*, Biometrika **35** (1948),
  no. 1/2, 203–206, `doi:10.1093/biomet/35.1-2.203`.
* W. H. Kruskal, *Ordinal measures of association*, J. Amer. Statist. Assoc. **53** (1958),
  no. 284, 814–861, `doi:10.1080/01621459.1958.10501481`.
* R. B. Nelsen, *An Introduction to Copulas*, 2nd ed., Springer, New York, 2006,
  `doi:10.1007/0-387-28678-0`.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Bivariate Standard Normal Concordance (Greiner's and Moran's Equalities) -/

private lemma prod_eq_of_prod_rect {M : Measure ((ℝ × ℝ) × (ℝ × ℝ))} [IsFiniteMeasure M]
    {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hrect : ∀ ⦃A₁ A₂ B₁ B₂ : Set ℝ⦄,
      MeasurableSet A₁ → MeasurableSet A₂ → MeasurableSet B₁ → MeasurableSet B₂ →
      M ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) = (μ.prod μ) ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂))) :
    M = μ.prod μ := by
  have hleft : ∀ ⦃A₁ A₂ : Set ℝ⦄, MeasurableSet A₁ → MeasurableSet A₂ →
      ∀ ⦃B : Set (ℝ × ℝ)⦄, MeasurableSet B →
      M ((A₁ ×ˢ A₂) ×ˢ B) = μ (A₁ ×ˢ A₂) * μ B := by
    intro A₁ A₂ hA₁ hA₂
    let Ml : Measure (ℝ × ℝ) := (M.restrict ((A₁ ×ˢ A₂) ×ˢ univ)).map Prod.snd
    have hMl_apply : ∀ ⦃B : Set (ℝ × ℝ)⦄, MeasurableSet B → Ml B = M ((A₁ ×ˢ A₂) ×ˢ B) := by
      intro B hB
      rw [Measure.map_apply measurable_snd hB,
        Measure.restrict_apply (hB.preimage measurable_snd)]
      congr 1
      ext ⟨a, b⟩
      simp [and_comm]
    have hMl_eq : Ml = μ (A₁ ×ˢ A₂) • μ := by
      refine Measure.ext_prod fun {B₁ B₂} hB₁ hB₂ ↦ ?_
      rw [hMl_apply (hB₁.prod hB₂), hrect hA₁ hA₂ hB₁ hB₂, Measure.prod_prod, smul_apply,
        smul_eq_mul]
    intro B hB
    rw [← hMl_apply hB, hMl_eq, smul_apply, smul_eq_mul]
  have hpair : ∀ ⦃A B : Set (ℝ × ℝ)⦄, MeasurableSet A → MeasurableSet B →
      M (A ×ˢ B) = μ A * μ B := by
    intro A B hA hB
    let Mr : Measure (ℝ × ℝ) := (M.restrict (univ ×ˢ B)).map Prod.fst
    have hMr_apply : ∀ ⦃A : Set (ℝ × ℝ)⦄, MeasurableSet A → Mr A = M (A ×ˢ B) := by
      intro A hA
      rw [Measure.map_apply measurable_fst hA,
        Measure.restrict_apply (hA.preimage measurable_fst)]
      congr 1
      ext ⟨a, b⟩
      simp
    have hMr_eq : Mr = μ B • μ := by
      refine Measure.ext_prod fun {A₁ A₂} hA₁ hA₂ ↦ ?_
      rw [hMr_apply (hA₁.prod hA₂), hleft hA₁ hA₂ hB, mul_comm, smul_apply, smul_eq_mul]
    rw [← hMr_apply hA, hMr_eq, smul_apply, smul_eq_mul, mul_comm]
  exact Measure.ext_prod fun {A B} hA hB ↦ (hpair hA hB).trans (Measure.prod_prod A B).symm

private lemma map_diff_div_sqrt_two_bivariateStdNormal {ρ₁ ρ₂ : ℝ} (hρ₁ : |ρ₁| ≤ 1)
    (hρ₂ : |ρ₂| ≤ 1) :
    ((bivariateStdNormal ρ₁).prod (bivariateStdNormal ρ₂)).map
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((p.1.1 - p.2.1) / √2, (p.1.2 - p.2.2) / √2)) =
      bivariateStdNormal ((ρ₁ + ρ₂) / 2) := by
  -- Step 1: Realize `(bivariateStdNormal ρ₁).prod (bivariateStdNormal ρ₂)` as a linear map of
  -- four i.i.d. standard normal coordinates.
  let γ : Measure ℝ := gaussianReal 0 1
  let γ₂ : Measure (ℝ × ℝ) := γ.prod γ
  let P : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ γ
  let ψ : (Fin 4 → ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun x ↦ ((x 0, x 1), (x 2, x 3))
  have hψ_meas : Measurable ψ := by fun_prop
  have hP_map : P.map ψ = γ₂.prod γ₂ := by
    refine prod_eq_of_prod_rect fun A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ ↦ ?_
    rw [Measure.map_apply hψ_meas ((hA₁.prod hA₂).prod (hB₁.prod hB₂))]
    let S : Fin 4 → Set ℝ := ![A₁, A₂, B₁, B₂]
    have hpre : ψ ⁻¹' ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) = univ.pi S := by
      ext x
      simp only [mem_preimage, mem_prod, mem_univ_pi, ψ]
      refine ⟨fun h i ↦ ?_, fun h ↦ ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩⟩
      fin_cases i <;> simp [S, h]
    rw [hpre, Measure.pi_pi, Fin.prod_univ_four, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod]
    simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  let s₁ : ℝ := √(1 - ρ₁ ^ 2)
  let s₂ : ℝ := √(1 - ρ₂ ^ 2)
  have hs₁_sq : s₁ ^ 2 = 1 - ρ₁ ^ 2 := Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg ρ₁])
  have hs₂_sq : s₂ ^ 2 = 1 - ρ₂ ^ 2 := Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg ρ₂])
  let φ₁ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ρ₁ * p.1 + s₁ * p.2)
  let φ₂ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ρ₂ * p.1 + s₂ * p.2)
  have hφ₁ : Measurable φ₁ := by fun_prop
  have hφ₂ : Measurable φ₂ := by fun_prop
  have hprod_biv : (bivariateStdNormal ρ₁).prod (bivariateStdNormal ρ₂) =
      P.map ((Prod.map φ₁ φ₂) ∘ ψ) := by
    rw [bivariateStdGaussian_eq_map_prod_gaussianReal hρ₁,
      bivariateStdGaussian_eq_map_prod_gaussianReal hρ₂]
    have hprod_map : (γ₂.map φ₁).prod (γ₂.map φ₂) = (γ₂.prod γ₂).map (Prod.map φ₁ φ₂) :=
      Measure.map_prod_map γ₂ γ₂ hφ₁ hφ₂
    change (γ₂.map φ₁).prod (γ₂.map φ₂) = P.map ((Prod.map φ₁ φ₂) ∘ ψ)
    rw [hprod_map, ← hP_map, Measure.map_map (hφ₁.prodMap hφ₂) hψ_meas]
  -- Step 2: Express the normalized difference as `L : ℝ⁴ → ℝ²` and match covariances.
  let c : ℝ := (√2)⁻¹
  have hc_sq : c ^ 2 = 1 / 2 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let L : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then c else if j = 2 then -c else 0)
      else (if j = 0 then c * ρ₁ else if j = 1 then c * s₁ else if j = 2 then -c * ρ₂ else -c * s₂)
  have hL_cov : L * (1 : Matrix (Fin 4) (Fin 4) ℝ) * L.transpose =
      corrMatrix ((ρ₁ + ρ₂) / 2) := by
    ext i j
    rw [Matrix.mul_one, corrMatrix_def]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Fin.zero_eta,
        Fin.isValue, Fin.mk_one, Matrix.of_apply, L, Fin.reduceEq, ite_true, ite_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · linear_combination 2 * hc_sq
    · calc
        c * (c * ρ₁) + 0 * (c * s₁) + -c * (-c * ρ₂) + 0 * (-c * s₂)
            = c ^ 2 * (ρ₁ + ρ₂) := by ring
        _ = (ρ₁ + ρ₂) / 2 := by rw [hc_sq]; ring
    · calc
        c * ρ₁ * c + c * s₁ * 0 + -c * ρ₂ * -c + -c * s₂ * 0
            = c ^ 2 * (ρ₁ + ρ₂) := by ring
        _ = (ρ₁ + ρ₂) / 2 := by rw [hc_sq]; ring
    · calc
        c * ρ₁ * (c * ρ₁) + c * s₁ * (c * s₁) + -c * ρ₂ * (-c * ρ₂) + -c * s₂ * (-c * s₂)
            = c ^ 2 * (ρ₁ ^ 2 + s₁ ^ 2 + ρ₂ ^ 2 + s₂ ^ 2) := by ring
        _ = 1 := by rw [hc_sq, hs₁_sq, hs₂_sq]; ring
  have h_aff :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) 1).map
          (fun x ↦ L.toEuclideanLin x + 0) =
        multivariateGaussian 0 (corrMatrix ((ρ₁ + ρ₂) / 2)) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian _ Matrix.PosSemidef.one L 0,
      hL_cov, map_zero, add_zero]
  have h_one : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) 1 = P.map (WithLp.toLp 2) := by
    simpa [P, γ] using
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin 4))
  let T : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
    fun p ↦ ((p.1.1 - p.2.1) / √2, (p.1.2 - p.2.2) / √2)
  have hcomp : T ∘ ((Prod.map φ₁ φ₂) ∘ ψ) =
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) ∘
        ((fun x : EuclideanSpace ℝ (Fin 4) ↦ L.toEuclideanLin x + 0) ∘ WithLp.toLp 2) := by
    ext x
    · simp only [Function.comp_apply, T, Prod.map_apply, ψ, φ₁, φ₂, Matrix.toLpLin_apply,
        add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_four, L, Matrix.of_apply,
        Fin.isValue, ite_true, Fin.reduceEq, ite_false, c, div_eq_mul_inv]
      ring
    · simp only [Function.comp_apply, T, Prod.map_apply, ψ, φ₁, φ₂, Matrix.toLpLin_apply,
        add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_four, L, Matrix.of_apply,
        Fin.isValue, Fin.reduceEq, ite_false, ite_true, c, div_eq_mul_inv]
      ring
  rw [hprod_biv, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), ← h_one, h_aff, bivariateStdNormal_def]

private lemma fst_bivariateStdNormal {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivariateStdNormal ρ).map Prod.fst = gaussianReal 0 1 := by
  rw [bivariateStdGaussian_eq_map_prod_gaussianReal hρ,
    Measure.map_map measurable_fst (by fun_prop)]
  simp [Function.comp_def]

private lemma snd_bivariateStdNormal {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivariateStdNormal ρ).map Prod.snd = gaussianReal 0 1 := by
  rw [← bivariateStdGaussian_map_swap ρ, Measure.map_map measurable_snd measurable_swap]
  simpa [Function.comp_def] using fst_bivariateStdNormal hρ

/-- **Greiner's equality**: population Kendall's tau of the standard bivariate normal distribution
with correlation `ρ ∈ [-1, 1]` equals `(2 / π) * Real.arcsin ρ`. -/
theorem kendallTau_bivariateStdNormal {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    kendallTau (bivariateStdNormal ρ) = (2 / π) * Real.arcsin ρ := by
  -- Step 1: Push `πρ.prod πρ` forward by normalized differencing `T` back to `πρ`.
  let πρ : Measure (ℝ × ℝ) := bivariateStdNormal ρ
  let T : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
    fun p ↦ ((p.1.1 - p.2.1) / √2, (p.1.2 - p.2.2) / √2)
  have hT_meas : Measurable T := by fun_prop
  have hT_map : (πρ.prod πρ).map T = πρ := by
    have h := map_diff_div_sqrt_two_bivariateStdNormal hρ hρ
    simpa [πρ, T, add_halves] using h
  let Qpos : Set (ℝ × ℝ) := (Ioi (0 : ℝ) ×ˢ Ioi 0) ∪ (Iio (0 : ℝ) ×ˢ Iio 0)
  let Qneg : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 * z.2 < 0}
  let Qzero : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 = 0 ∨ z.2 = 0}
  have hQpos_meas : MeasurableSet Qpos :=
    (measurableSet_Ioi.prod measurableSet_Ioi).union (measurableSet_Iio.prod measurableSet_Iio)
  have hQneg_meas : MeasurableSet Qneg :=
    measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const
  have hQzero_meas : MeasurableSet Qzero :=
    (measurableSet_eq_fun measurable_fst measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)
  have hQpos_eq : Qpos = {z : ℝ × ℝ | 0 < z.1 * z.2} := by
    ext ⟨x, y⟩
    simp [Qpos, mul_pos_iff]
  have hdiv_T : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      ((p.1.1 - p.2.1) / √2) * ((p.1.2 - p.2.2) / √2) =
        ((p.1.1 - p.2.1) * (p.1.2 - p.2.2)) / 2 := fun p ↦ by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  have hpre_pos : T ⁻¹' Qpos = {p : (ℝ × ℝ) × (ℝ × ℝ) | 0 < (p.1.1 - p.2.1) * (p.1.2 - p.2.2)} := by
    rw [hQpos_eq]
    ext p
    simp only [mem_preimage, mem_ofPred_eq, T, hdiv_T,
      lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul]
  have hpre_neg : T ⁻¹' Qneg = {p : (ℝ × ℝ) × (ℝ × ℝ) | (p.1.1 - p.2.1) * (p.1.2 - p.2.2) < 0} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, Qneg, T, hdiv_T,
      div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul]
  -- Step 2: Evaluate `πρ.real Qpos` by reflection symmetry and show `Qzero` is `πρ`-null.
  have hQpos_val : πρ.real Qpos = 2 * bivariateStdGaussianCDF 0 0 ρ := by
    have hdisj : Disjoint (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (Iio (0 : ℝ) ×ˢ Iio (0 : ℝ)) :=
      disjoint_left.mpr fun z h1 h2 ↦ h1.1.not_gt h2.1
    dsimp only [Qpos]
    rw [measureReal_union (μ := πρ) hdisj (measurableSet_Iio.prod measurableSet_Iio)]
    have h1 : πρ.real (Ioi (0 : ℝ) ×ˢ Ioi 0) = bivariateStdGaussianCDF 0 0 ρ := by
      simpa [πρ] using (bivariateStdGaussianCDF_eq_measureReal_Ioi 0 0 hρ).symm
    have h2 : πρ.real (Iio (0 : ℝ) ×ˢ Iio 0) = bivariateStdGaussianCDF 0 0 ρ := by
      rw [← h1]
      have hneg_meas : πρ.map (fun z : ℝ × ℝ ↦ (-z.1, -z.2)) = πρ :=
        bivariateStdGaussian_map_neg ρ
      conv_rhs =>
        rw [← hneg_meas,
          map_measureReal_apply (by fun_prop) (measurableSet_Ioi.prod measurableSet_Ioi)]
      congr 1
      ext ⟨x, y⟩
      simp
    rw [h1, h2]
    ring
  have hQzero_null : πρ Qzero = 0 := by
    have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have haxis (proj : ℝ × ℝ → ℝ) (hproj : Measurable proj) (hm : πρ.map proj = gaussianReal 0 1) :
        πρ {z : ℝ × ℝ | proj z = 0} = 0 := by
      have h0 : (πρ.map proj) {0} = 0 := by rw [hm, measure_singleton]
      rwa [Measure.map_apply hproj (measurableSet_singleton 0)] at h0
    exact measure_union_null
      (haxis Prod.fst measurable_fst (fst_bivariateStdNormal hρ))
      (haxis Prod.snd measurable_snd (snd_bivariateStdNormal hρ))
  -- Step 3: Partition `ℝ²` into `Qpos ⊔ Qneg ⊔ Qzero` and apply Sheppard's median formula.
  have hpart : Qpos ∪ Qneg ∪ Qzero = univ := by
    rw [hQpos_eq]
    ext ⟨x, y⟩
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true, Qneg, Qzero]
    rcases lt_trichotomy (x * y) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · rcases mul_eq_zero.mp heq with hx | hy
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hy)
    · exact Or.inl (Or.inl hgt)
  have hsum : πρ.real Qpos + πρ.real Qneg = 1 := by
    have hd1 : Disjoint Qpos Qneg := by
      rw [hQpos_eq]
      refine disjoint_left.mpr fun z h1 h2 ↦ ?_
      simp only [mem_ofPred_eq, Qneg] at h1 h2
      exact lt_asymm h1 h2
    have hd2 : Disjoint (Qpos ∪ Qneg) Qzero := by
      rw [hQpos_eq]
      refine disjoint_left.mpr fun z h1 h2 ↦ ?_
      simp only [mem_union, mem_ofPred_eq, Qneg, Qzero] at h1 h2
      have h0 : z.1 * z.2 = 0 := by
        rcases h2 with h2 | h2 <;> simp [h2]
      rcases h1 with h1 | h1 <;> linarith
    have huniv : πρ.real (Qpos ∪ Qneg ∪ Qzero) = 1 := by rw [hpart, probReal_univ]
    rw [measureReal_union (μ := πρ) hd2 hQzero_meas,
      measureReal_union (μ := πρ) hd1 hQneg_meas,
      show πρ.real Qzero = 0 by rw [measureReal_def, hQzero_null, ENNReal.toReal_zero],
      add_zero] at huniv
    exact huniv
  have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [kendallTau_def, ← hpre_pos, ← hpre_neg,
    ← map_measureReal_apply hT_meas hQpos_meas,
    ← map_measureReal_apply hT_meas hQneg_meas,
    hT_map, hQpos_val, show πρ.real Qneg = 1 - 2 * bivariateStdGaussianCDF 0 0 ρ by linarith,
    bivariateStdGaussianCDF_zero_zero hρ]
  field_simp
  ring

private lemma integral_Icc_zero_one_id : (∫ x in Icc (0 : ℝ) 1, x) = 1 / 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private lemma integral_Icc_zero_one_sub_half_sq :
    (∫ x in Icc (0 : ℝ) 1, (x - 1 / 2) ^ 2) = 1 / 12 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) (1 / 2),
    integral_pow 2]
  norm_num

private lemma map_cdf_fst_bivariateStdNormal {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivariateStdNormal ρ).map (cdf (gaussianReal 0 1) ∘ Prod.fst) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← Measure.map_map (monotone_cdf _).measurable measurable_fst, fst_bivariateStdNormal hρ,
    (gaussianReal 0 1).cdf_map_eq_volume_restrict]

private lemma integral_cdf_bivariateStdNormal_fst {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (∫ z : ℝ × ℝ, (cdf (gaussianReal 0 1) ∘ Prod.fst) z ∂bivariateStdNormal ρ) = 1 / 2 := by
  have hU_meas : Measurable (cdf (gaussianReal 0 1) ∘ Prod.fst : ℝ × ℝ → ℝ) :=
    (monotone_cdf _).measurable.comp measurable_fst
  have hm := integral_map (μ := bivariateStdNormal ρ) hU_meas.aemeasurable
    (f := id) aestronglyMeasurable_id
  rw [map_cdf_fst_bivariateStdNormal hρ] at hm
  simp only [id_eq] at hm
  exact hm.symm.trans integral_Icc_zero_one_id

private lemma variance_cdf_bivariateStdNormal_fst {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Var[cdf (gaussianReal 0 1) ∘ Prod.fst; bivariateStdNormal ρ] = 1 / 12 := by
  have hU_meas : Measurable (cdf (gaussianReal 0 1) ∘ Prod.fst : ℝ × ℝ → ℝ) :=
    (monotone_cdf _).measurable.comp measurable_fst
  rw [variance_eq_integral hU_meas.aemeasurable, integral_cdf_bivariateStdNormal_fst hρ]
  have hm := integral_map (μ := bivariateStdNormal ρ) hU_meas.aemeasurable
    (f := fun t : ℝ ↦ (t - 1 / 2) ^ 2) (by fun_prop)
  rw [map_cdf_fst_bivariateStdNormal hρ] at hm
  exact hm.symm.trans integral_Icc_zero_one_sub_half_sq

private lemma integral_mul_cdf_bivariateStdNormal {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (∫ z : ℝ × ℝ, cdf (gaussianReal 0 1) z.1 * cdf (gaussianReal 0 1) z.2
      ∂bivariateStdNormal ρ) = bivariateStdGaussianCDF 0 0 (ρ / 2) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let γ₂ : Measure (ℝ × ℝ) := γ.prod γ
  let πρ : Measure (ℝ × ℝ) := bivariateStdNormal ρ
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.1 ≤ q.2.1 ∧ q.1.2 ≤ q.2.2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  let Ψ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := S.indicator 1
  have hΨ_int : Integrable Ψ (γ₂.prod πρ) := (integrable_const (1 : ℝ)).indicator hS_meas
  have hΨ_slice (z : ℝ × ℝ) :
      (∫ u : ℝ × ℝ, Ψ (u, z) ∂γ₂) = cdf γ z.1 * cdf γ z.2 := by
    have hprod_ind (u : ℝ × ℝ) :
        Ψ (u, z) =
          (Iic z.1).indicator (1 : ℝ → ℝ) u.1 * (Iic z.2).indicator (1 : ℝ → ℝ) u.2 := by
      by_cases h1 : u.1 ≤ z.1 <;> by_cases h2 : u.2 ≤ z.2 <;>
        simp [Ψ, S, h1, h2]
    simp_rw [hprod_ind]
    rw [integral_prod_mul (fun u₁ : ℝ ↦ (Iic z.1).indicator (1 : ℝ → ℝ) u₁)
      (fun u₂ : ℝ ↦ (Iic z.2).indicator (1 : ℝ → ℝ) u₂),
      integral_indicator_one measurableSet_Iic, integral_indicator_one measurableSet_Iic,
      cdf_eq_real, cdf_eq_real]
  let T : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
    fun q ↦ ((q.1.1 - q.2.1) / √2, (q.1.2 - q.2.2) / √2)
  have hT_meas : Measurable T := by fun_prop
  have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hS_pre : S = T ⁻¹' (Iic (0 : ℝ) ×ˢ Iic 0) := by
    ext ⟨⟨u₁, u₂⟩, ⟨z₁, z₂⟩⟩
    simp only [S, T, mem_ofPred_eq, mem_preimage, mem_prod, mem_Iic,
      div_le_iff₀ hs2_pos, zero_mul, sub_nonpos]
  have hγ₂_eq : γ₂ = bivariateStdNormal 0 := by
    rw [bivariateStdGaussian_eq_map_prod_gaussianReal (by norm_num : |(0 : ℝ)| ≤ 1)]
    simp [γ₂, γ]
  have hT_map : (γ₂.prod πρ).map T = bivariateStdNormal (ρ / 2) := by
    rw [hγ₂_eq]
    have h := map_diff_div_sqrt_two_bivariateStdNormal (by norm_num : |(0 : ℝ)| ≤ 1) hρ
    simpa [πρ, T, zero_add] using h
  calc
    (∫ z : ℝ × ℝ, cdf γ z.1 * cdf γ z.2 ∂πρ)
        = ∫ z : ℝ × ℝ, (∫ u : ℝ × ℝ, Ψ (u, z) ∂γ₂) ∂πρ := by simp_rw [← hΨ_slice]
    _ = ∫ q : (ℝ × ℝ) × (ℝ × ℝ), Ψ q ∂(γ₂.prod πρ) :=
        (integral_prod_symm Ψ hΨ_int).symm
    _ = (γ₂.prod πρ).real S := integral_indicator_one hS_meas
    _ = ((γ₂.prod πρ).map T).real (Iic (0 : ℝ) ×ˢ Iic 0) := by
        rw [hS_pre, map_measureReal_apply hT_meas (measurableSet_Iic.prod measurableSet_Iic)]
    _ = bivariateStdGaussianCDF 0 0 (ρ / 2) := by
        rw [hT_map, bivariateStdGaussianCDF_def]

/-- **Moran's equality**: population Spearman grade correlation of the coordinates of the standard
bivariate normal distribution with correlation `ρ ∈ [-1, 1]` equals
`(6 / π) * Real.arcsin (ρ / 2)`. -/
theorem spearmanGradeCorr_bivariateStdNormal {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    spearmanGradeCorr Prod.fst Prod.snd (bivariateStdNormal ρ) =
      (6 / π) * Real.arcsin (ρ / 2) := by
  -- Step 1: Compute the uniform `[0, 1]` means `1 / 2` and variances `1 / 12` of the PITs.
  let πρ : Measure (ℝ × ℝ) := bivariateStdNormal ρ
  let U : ℝ × ℝ → ℝ := cdf (gaussianReal 0 1) ∘ Prod.fst
  let V : ℝ × ℝ → ℝ := cdf (gaussianReal 0 1) ∘ Prod.snd
  have hfst : πρ.map Prod.fst = gaussianReal 0 1 := fst_bivariateStdNormal hρ
  have hsnd : πρ.map Prod.snd = gaussianReal 0 1 := snd_bivariateStdNormal hρ
  have hswap_meas : πρ.map Prod.swap = πρ := bivariateStdGaussian_map_swap ρ
  have hU_meas_raw : Measurable U := (monotone_cdf _).measurable.comp measurable_fst
  have hV_meas_raw : Measurable V := (monotone_cdf _).measurable.comp measurable_snd
  have hLp_cdf (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
      MemLp (cdf (gaussianReal 0 1) ∘ f) 2 πρ :=
    MemLp.of_bound ((monotone_cdf _).measurable.comp hf).aestronglyMeasurable 1 (ae_of_all _
      fun z ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
        exact cdf_le_one _ _)
  have hU_Lp : MemLp U 2 πρ := hLp_cdf Prod.fst measurable_fst
  have hV_Lp : MemLp V 2 πρ := hLp_cdf Prod.snd measurable_snd
  have hEU : πρ[U] = 1 / 2 := integral_cdf_bivariateStdNormal_fst hρ
  have hEV : πρ[V] = 1 / 2 := by
    have hswap : πρ[V] = πρ[U] := by
      change (∫ z : ℝ × ℝ, U z.swap ∂πρ) = ∫ z : ℝ × ℝ, U z ∂πρ
      conv_rhs => rw [← hswap_meas]
      exact (integral_map (f := U) measurable_swap.aemeasurable
        hU_meas_raw.aestronglyMeasurable).symm
    exact hswap.trans hEU
  have hVarU : Var[U; πρ] = 1 / 12 := variance_cdf_bivariateStdNormal_fst hρ
  have hVarV : Var[V; πρ] = 1 / 12 := by
    have hswap : Var[V; πρ] = Var[U; πρ] := by
      rw [variance_eq_integral hV_meas_raw.aemeasurable,
        variance_eq_integral hU_meas_raw.aemeasurable, hEV, hEU]
      change (∫ z : ℝ × ℝ, (U z.swap - 1 / 2) ^ 2 ∂πρ) = ∫ z : ℝ × ℝ, (U z - 1 / 2) ^ 2 ∂πρ
      conv_rhs => rw [← hswap_meas]
      exact (integral_map (f := fun z : ℝ × ℝ ↦ (U z - 1 / 2) ^ 2) measurable_swap.aemeasurable
        ((hU_meas_raw.sub measurable_const).pow_const 2).aestronglyMeasurable).symm
    exact hswap.trans hVarU
  -- Step 2: Evaluate `cov[U, V; πρ]` via Fubini and Sheppard's formula at `ρ / 2`.
  have hρ_half : |ρ / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg ρ]
  have hcov : cov[U, V; πρ] = Real.arcsin (ρ / 2) / (2 * π) := by
    rw [covariance_eq_sub hU_Lp hV_Lp, hEU, hEV]
    have hmul : (∫ z : ℝ × ℝ, (U * V) z ∂πρ) = bivariateStdGaussianCDF 0 0 (ρ / 2) :=
      integral_mul_cdf_bivariateStdNormal hρ
    rw [hmul, bivariateStdGaussianCDF_zero_zero hρ_half]
    ring
  have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [spearmanGradeCorr_def, hfst, hsnd, pearsonCorr_def]
  change cov[U, V; πρ] / (√Var[U; πρ] * √Var[V; πρ]) = (6 / π) * Real.arcsin (ρ / 2)
  rw [hcov, hVarU, hVarV, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 12)]
  field_simp
  ring

/-! ### 2. Strict Monotone and Antitone Invariance on Random Variables -/

/-- Population Kendall's tau of real random variables is invariant under strictly increasing
coordinate transformations. -/
theorem kendallTauFun_comp_strictMono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    kendallTauFun (f ∘ X) (g ∘ Y) μ = kendallTauFun X Y μ := by
  rw [kendallTauFun_def, kendallTauFun_def,
    show (fun ω ↦ ((f ∘ X) ω, (g ∘ Y) ω)) = (Prod.map f g) ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable
      (hf.monotone.measurable.prodMap hg.monotone.measurable).aemeasurable (hX.prodMk hY),
    kendallTau_map_prodMap_of_strictMono _ hf hg]

/-- Population Kendall's tau of real random variables is invariant under simultaneous strictly
decreasing coordinate transformations. -/
theorem kendallTauFun_comp_strictAnti {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {f g : ℝ → ℝ} (hf : StrictAnti f) (hg : StrictAnti g) :
    kendallTauFun (f ∘ X) (g ∘ Y) μ = kendallTauFun X Y μ := by
  rw [kendallTauFun_def, kendallTauFun_def,
    show (fun ω ↦ ((f ∘ X) ω, (g ∘ Y) ω)) = (Prod.map f g) ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable
      (hf.antitone.measurable.prodMap hg.antitone.measurable).aemeasurable (hX.prodMk hY),
    kendallTau_map_prodMap_of_strictAnti _ hf hg]

private lemma cdf_map_strictMono (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : StrictMono f) (x : ℝ) :
    cdf (ν.map f) (f x) = cdf ν x := by
  rw [ν.cdf_map f hf.monotone.measurable.aemeasurable (f x), cdf_eq_real]
  have hpre : f ⁻¹' Iic (f x) = Iic x := by
    ext t
    simp [hf.le_iff_le]
  rw [hpre]

private lemma cdf_map_strictAnti (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {f : ℝ → ℝ} (hf : StrictAnti f) (x : ℝ) :
    cdf (ν.map f) (f x) = 1 - cdf ν x := by
  rw [ν.cdf_map f hf.antitone.measurable.aemeasurable (f x), cdf_eq_real]
  have hpre : f ⁻¹' Iic (f x) = Ici x := by
    ext t
    simp [hf.le_iff_ge]
  have hioi : ν.real (Ici x) = ν.real (Ioi x) := by
    refine (measureReal_eq_measureReal_of_null_sdiff Ioi_subset_Ici_self ?_).symm
    have hsdiff : Ici x \ Ioi x = {x} := by
      ext t
      simp [le_antisymm_iff]
    rw [hsdiff, measureReal_def, measure_singleton, ENNReal.toReal_zero]
  have hcompl : ν.real (Iic x) + ν.real (Ioi x) = 1 := by
    rw [← compl_Iic, measureReal_add_measureReal_compl measurableSet_Iic, probReal_univ]
  rw [hpre, hioi]
  linarith

/-- Population Spearman grade correlation of real random variables is invariant under strictly
increasing coordinate transformations. -/
theorem spearmanGradeCorr_comp_strictMono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    spearmanGradeCorr (f ∘ X) (g ∘ Y) μ = spearmanGradeCorr X Y μ := by
  have hmapX : μ.map (f ∘ X) = (μ.map X).map f :=
    (AEMeasurable.map_map_of_aemeasurable hf.monotone.measurable.aemeasurable hX).symm
  have hmapY : μ.map (g ∘ Y) = (μ.map Y).map g :=
    (AEMeasurable.map_map_of_aemeasurable hg.monotone.measurable.aemeasurable hY).symm
  have _ : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ]; simp⟩
  have _ : IsProbabilityMeasure (μ.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ]; simp⟩
  have hU : cdf (μ.map (f ∘ X)) ∘ (f ∘ X) = cdf (μ.map X) ∘ X := by
    ext ω
    simp only [Function.comp_apply, hmapX]
    exact cdf_map_strictMono (μ.map X) hf (X ω)
  have hV : cdf (μ.map (g ∘ Y)) ∘ (g ∘ Y) = cdf (μ.map Y) ∘ Y := by
    ext ω
    simp only [Function.comp_apply, hmapY]
    exact cdf_map_strictMono (μ.map Y) hg (Y ω)
  rw [spearmanGradeCorr_def, spearmanGradeCorr_def, hU, hV]

/-- Population Spearman grade correlation of real random variables with atom-free marginal laws
is invariant under simultaneous strictly decreasing coordinate transformations. -/
theorem spearmanGradeCorr_comp_strictAnti {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {f g : ℝ → ℝ} (hf : StrictAnti f) (hg : StrictAnti g) :
    spearmanGradeCorr (f ∘ X) (g ∘ Y) μ = spearmanGradeCorr X Y μ := by
  have hmapX : μ.map (f ∘ X) = (μ.map X).map f :=
    (AEMeasurable.map_map_of_aemeasurable hf.antitone.measurable.aemeasurable hX).symm
  have hmapY : μ.map (g ∘ Y) = (μ.map Y).map g :=
    (AEMeasurable.map_map_of_aemeasurable hg.antitone.measurable.aemeasurable hY).symm
  have _ : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ]; simp⟩
  have _ : IsProbabilityMeasure (μ.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ]; simp⟩
  let U : Ω → ℝ := cdf (μ.map X) ∘ X
  let V : Ω → ℝ := cdf (μ.map Y) ∘ Y
  have hU_Lp : MemLp U 2 μ := (μ.map X).memLp_cdf_comp hX 2
  have hV_Lp : MemLp V 2 μ := (μ.map Y).memLp_cdf_comp hY 2
  have hU : cdf (μ.map (f ∘ X)) ∘ (f ∘ X) = fun ω ↦ (-U) ω + 1 := by
    ext ω
    simp only [Function.comp_apply, hmapX, Pi.neg_apply, U]
    rw [cdf_map_strictAnti (μ.map X) hf (X ω)]
    ring
  have hV : cdf (μ.map (g ∘ Y)) ∘ (g ∘ Y) = fun ω ↦ (-V) ω + 1 := by
    ext ω
    simp only [Function.comp_apply, hmapY, Pi.neg_apply, V]
    rw [cdf_map_strictAnti (μ.map Y) hg (Y ω)]
    ring
  rw [spearmanGradeCorr_def, spearmanGradeCorr_def, hU, hV,
    pearsonCorr_add_const_left hU_Lp.neg 1, pearsonCorr_add_const_right hV_Lp.neg 1,
    pearsonCorr_neg_neg]

end ProbabilityTheory

end
