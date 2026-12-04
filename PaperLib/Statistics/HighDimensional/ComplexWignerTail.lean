module

public import PaperLib.Optimization.FirstOrder.PhaseSynchronization

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Covering.PackingNumber
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Concentration Inequalities for Proper Complex Hermitian Wigner Matrices

Non-asymptotic concentration bounds for `Optimization.properComplexWignerMeasure n σ` under the
$\ell^2$-operator norm and column linear forms, proved entirely under standard Lean axioms:

1. **Deterministic matrix norm bounds**:
   Zeroing out the $k$-th row and column does not increase the $\ell^2$-operator norm
   (`PaperLib.Optimization.opNorm_zeroRowCol_le`), and each column's Euclidean norm is bounded by
   the $\ell^2$-operator norm (`PaperLib.Optimization.norm_col_le_opNorm`).
2. **Column linear-form tail bounds**:
   Sub-Gaussian tail bounds for fixed linear combinations of a column of a proper complex Wigner
   matrix (`PaperLib.Optimization.measureReal_properComplexWignerMeasure_col_inner_gt_le`) and for
   leave-one-out adaptive vectors depending only on `zeroRowCol W k` via product-measure
   disintegration
   (`PaperLib.Optimization.measureReal_properComplexWignerMeasure_indep_col_inner_gt_le`).
3. **Operator-norm tail bounds via covering nets**:
   A $1/4$-net argument on the complex unit ball coupled with the Hermitian spectral theorem yields
   an exponential tail bound
   (`PaperLib.Optimization.measureReal_properComplexWignerMeasure_opNorm_gt_le`) and the
   high-probability $12\sigma\sqrt{n}$ specialization
   (`PaperLib.Optimization.measureReal_properComplexWignerMeasure_opNorm_gt_twelve_le`).

## Main results

- `PaperLib.Optimization.opNorm_zeroRowCol_le`
- `PaperLib.Optimization.norm_col_le_opNorm`
- `PaperLib.Optimization.measureReal_properComplexWignerMeasure_col_inner_gt_le`
- `PaperLib.Optimization.measureReal_properComplexWignerMeasure_indep_col_inner_gt_le`
- `PaperLib.Optimization.measureReal_properComplexWignerMeasure_opNorm_gt_le`
- `PaperLib.Optimization.measureReal_properComplexWignerMeasure_opNorm_gt_twelve_le`
-/

public section

open MeasureTheory Optimization ProbabilityTheory Matrix
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace NNReal Matrix.Norms.L2Operator

namespace PaperLib.Optimization

/-! ### Deterministic $\ell^2$-operator norm bounds -/

/-- Zeroing out the $k$-th row and $k$-th column of a complex square matrix does not increase its
$\ell^2$-operator norm. -/
theorem opNorm_zeroRowCol_le {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    ‖zeroRowCol W k‖ ≤ ‖W‖ := by
  let d : Fin n → ℂ := fun i ↦ if i = k then 0 else 1
  have hfac : zeroRowCol W k = Matrix.diagonal d * W * Matrix.diagonal d := by
    ext i j
    simp only [zeroRowCol_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, d]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  have hd : ‖Matrix.diagonal d‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    by_cases hi : i = k <;> simp [d, hi]
  calc ‖zeroRowCol W k‖
      = ‖Matrix.diagonal d * W * Matrix.diagonal d‖ := by rw [hfac]
    _ ≤ ‖Matrix.diagonal d * W‖ * ‖Matrix.diagonal d‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Matrix.diagonal d‖ * ‖W‖) * ‖Matrix.diagonal d‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖W‖) * 1 := by gcongr
    _ = ‖W‖ := by ring

/-- The Euclidean norm of the $k$-th column of a complex square matrix is bounded above by its
$\ell^2$-operator norm. -/
theorem norm_col_le_opNorm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    ‖WithLp.toLp 2 (fun l : Fin n ↦ W l k)‖ ≤ ‖W‖ := by
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single k (1 : ℂ)
  have hmul : W *ᵥ e.ofLp = fun l : Fin n ↦ W l k := by
    ext l
    simp only [Matrix.mulVec, dotProduct]
    have hsingle : ∀ j : Fin n, e.ofLp j = if j = k then 1 else 0 := fun j ↦ by
      change (EuclideanSpace.single k (1 : ℂ)) j = _
      simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
    simp_rw [hsingle]
    simp
  have he : ‖e‖ = 1 := by simp [e]
  have h := Matrix.l2_opNorm_mulVec W e
  simpa [EuclideanSpace.equiv, hmul, he] using h

/-! ### Sub-Gaussian tails for scalar proper complex Gaussians -/

private theorem hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c c' : ℝ≥0} (h : HasSubgaussianMGF X c μ) (hle : c ≤ c') :
    HasSubgaussianMGF X c' μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans <| Real.exp_le_exp.mpr <| by
    have hle' : (c : ℝ) ≤ (c' : ℝ) := hle
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    nlinarith

private theorem hasSubgaussianMGF_id_gaussianReal_zero (v : ℝ≥0) :
    HasSubgaussianMGF id v (gaussianReal 0 v) where
  integrable_exp_mul t := ProbabilityTheory.integrable_exp_mul_gaussianReal t
  mgf_le t := by
    rw [ProbabilityTheory.mgf_id_gaussianReal]
    simp

private theorem posSemidef_sq_smul_one_fin1 (σ : ℝ) :
    ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
  have heq : ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext i j; simp [Complex.real_smul]
  rw [heq]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sq_nonneg σ))

private theorem hasSubgaussianMGF_re_mul_eval_properComplexGaussianMeasure (σ : ℝ) (a : ℂ) :
    HasSubgaussianMGF (fun z : Fin 1 → ℂ ↦ (a * z 0).re)
      ⟨(σ ^ 2 / 2) * ‖a‖ ^ 2, by positivity⟩
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) := by
  let μ₀ : Measure (Fin 1 → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  let L : (Fin 1 → ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.mulLeftRight ℝ ℂ a 1).comp
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)))
  have hL_apply : ∀ z : Fin 1 → ℂ, L z = (a * z 0).re := fun z ↦ by
    simp [L]
  have hL_fun : (L : (Fin 1 → ℂ) → ℝ) = fun z ↦ (a * z 0).re := funext hL_apply
  have hL_meas : Measurable (fun z : Fin 1 → ℂ ↦ (a * z 0).re) := by
    simpa only [← hL_fun] using L.continuous.measurable
  have _ : IsGaussian μ₀ :=
    TauCeti.Probability.isGaussian_properComplexGaussianMeasure _ _
  have hgauss : HasGaussianLaw L μ₀ :=
    ⟨L.continuous.measurable.aemeasurable,
      ProbabilityTheory.isGaussian_map_of_measurable L.continuous.measurable⟩
  have hmean : μ₀[L] = 0 := by
    have hint_id : Integrable (fun z : Fin 1 → ℂ ↦ z) μ₀ := by
      rw [MeasureTheory.integrable_pi_iff]
      intro i
      exact (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) i 1
        ENNReal.one_ne_top).integrable le_rfl
    have hcomp := L.integral_comp_comm hint_id
    rw [TauCeti.Probability.integral_id_properComplexGaussianMeasure] at hcomp
    simpa using hcomp
  have hpsd := posSemidef_sq_smul_one_fin1 σ
  have hsq_pointwise : ∀ z : Fin 1 → ℂ,
      (L z) ^ 2 = (1 / 2 : ℝ) * (‖a‖ ^ 2 * ‖z 0‖ ^ 2 + (a ^ 2 * (z 0 * z 0)).re) := by
    intro z
    rw [hL_apply]
    have hnorm : ‖a * z 0‖ ^ 2 = (a * z 0).re ^ 2 + (a * z 0).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq_re : ((a * z 0) ^ 2).re = (a * z 0).re ^ 2 - (a * z 0).im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    have hmul_norm : ‖a * z 0‖ ^ 2 = ‖a‖ ^ 2 * ‖z 0‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    have hmul_sq : (a * z 0) ^ 2 = a ^ 2 * (z 0 * z 0) := by ring
    rw [← hmul_sq, ← hmul_norm, hnorm, hsq_re]
    ring
  have hint1 : Integrable (fun z : Fin 1 → ℂ ↦ ‖a‖ ^ 2 * ‖z 0‖ ^ 2) μ₀ := by
    have h := TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (0 : Fin 1)
    simpa only [Pi.zero_apply, sub_zero] using h.const_mul (‖a‖ ^ 2)
  have hint2_c : Integrable (fun z : Fin 1 → ℂ ↦ z 0 * z 0) μ₀ := by
    have h := TauCeti.Probability.integrable_mul_sub_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (0 : Fin 1) (0 : Fin 1)
    simpa only [Pi.zero_apply, sub_zero] using h
  have hint2 : Integrable (fun z : Fin 1 → ℂ ↦ (a ^ 2 * (z 0 * z 0)).re) μ₀ :=
    Complex.reCLM.integrable_comp (hint2_c.const_mul (a ^ 2))
  have hvar : Var[L; μ₀] = (σ ^ 2 / 2) * ‖a‖ ^ 2 := by
    rw [variance_eq_integral L.continuous.measurable.aemeasurable]
    simp only [hmean, sub_zero]
    simp_rw [hsq_pointwise]
    rw [integral_const_mul, integral_add hint1 hint2, integral_const_mul]
    have h1 : ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂μ₀ = σ ^ 2 := by
      have h := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) hpsd (0 : Fin 1)
      have h' : ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂μ₀ = (((σ ^ 2 : ℝ) : ℂ)).re := by
        simpa [μ₀, Complex.real_smul] using h
      exact h'.trans (Complex.ofReal_re (σ ^ 2))
    have h2 : ∫ z : Fin 1 → ℂ, (a ^ 2 * (z 0 * z 0)).re ∂μ₀ = 0 := by
      have hc := Complex.reCLM.integral_comp_comm (hint2_c.const_mul (a ^ 2))
      have hmul0 : ∫ z : Fin 1 → ℂ, z 0 * z 0 ∂μ₀ = 0 := by
        have h := TauCeti.Probability.integral_mul_sub_properComplexGaussianMeasure
          (0 : Fin 1 → ℂ) hpsd (0 : Fin 1) (0 : Fin 1)
        simpa [μ₀] using h
      rw [integral_const_mul, hmul0, mul_zero] at hc
      simpa using hc
    rw [h1, h2]
    ring
  have hmap : μ₀.map (fun z : Fin 1 → ℂ ↦ (a * z 0).re) =
      gaussianReal 0 ⟨(σ ^ 2 / 2) * ‖a‖ ^ 2, by positivity⟩ := by
    have hm := hgauss.map_eq_gaussianReal
    rw [hmean, hvar] at hm
    have hnn : ((σ ^ 2 / 2) * ‖a‖ ^ 2).toNNReal = ⟨(σ ^ 2 / 2) * ‖a‖ ^ 2, by positivity⟩ := by
      ext
      simp only [Real.coe_toNNReal', max_eq_left (show 0 ≤ (σ ^ 2 / 2) * ‖a‖ ^ 2 by positivity)]
      rfl
    rw [← hL_fun, hm, hnn]
  exact (HasSubgaussianMGF.id_map_iff hL_meas.aemeasurable).mp <| by
    rw [hmap]
    exact hasSubgaussianMGF_id_gaussianReal_zero _

private theorem hasSubgaussianMGF_sum_strictUpper {n : ℕ} (σ : ℝ)
    (coeff : StrictUpperFin n → ℂ) :
    HasSubgaussianMGF
      (fun g : StrictUpperFin n → Fin 1 → ℂ ↦ ∑ e : StrictUpperFin n, (coeff e * g e 0).re)
      (∑ e : StrictUpperFin n, ⟨(σ ^ 2 / 2) * ‖coeff e‖ ^ 2, by positivity⟩)
      (Measure.pi fun _ : StrictUpperFin n ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
          ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) := by
  let μ₀ : Measure (Fin 1 → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  let P : Measure (StrictUpperFin n → Fin 1 → ℂ) := Measure.pi fun _ : StrictUpperFin n ↦ μ₀
  let φ : StrictUpperFin n → (Fin 1 → ℂ) → ℝ := fun e z ↦ (coeff e * z 0).re
  have hφ_meas : ∀ e : StrictUpperFin n, Measurable (φ e) := fun e ↦
    Complex.continuous_re.measurable.comp
      (measurable_const.mul (measurable_pi_apply (0 : Fin 1)))
  have hindep_coord : iIndepFun (fun (e : StrictUpperFin n) (g : StrictUpperFin n → Fin 1 → ℂ) ↦
      g e) P := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hindep : iIndepFun (fun e g ↦ φ e (g e)) P := hindep_coord.comp φ hφ_meas
  refine HasSubgaussianMGF.sum_of_iIndepFun hindep fun e _ ↦ ?_
  have mp := MeasureTheory.measurePreserving_eval (fun _ : StrictUpperFin n ↦ μ₀) e
  have hsub : HasSubgaussianMGF (φ e) ⟨(σ ^ 2 / 2) * ‖coeff e‖ ^ 2, by positivity⟩
      (P.map (Function.eval e)) := by
    rw [mp.map_eq]
    exact hasSubgaussianMGF_re_mul_eval_properComplexGaussianMeasure σ (coeff e)
  have hres : HasSubgaussianMGF (φ e ∘ Function.eval e)
      ⟨(σ ^ 2 / 2) * ‖coeff e‖ ^ 2, by positivity⟩ P :=
    HasSubgaussianMGF.of_map (measurable_pi_apply e).aemeasurable hsub
  exact hres

/-! ### Column linear-form concentration bounds -/

private theorem col_inner_re_eq_sum_strictUpper {n : ℕ} (k : Fin n)
    (v : EuclideanSpace ℂ (Fin n)) (g : StrictUpperFin n → Fin 1 → ℂ) :
    (∑ l : Fin n, star (hermitianOfStrictUpper g l k) * v l).re =
      ∑ e : StrictUpperFin n,
        ((if e.1.2 = k then star (v e.1.1) else if e.1.1 = k then v e.1.2 else 0) * g e 0).re := by
  classical
  let coeff : StrictUpperFin n → ℂ := fun e ↦
    if e.1.2 = k then star (v e.1.1) else if e.1.1 = k then v e.1.2 else 0
  let S₁ : Finset (StrictUpperFin n) := Finset.univ.filter fun e ↦ e.1.2 = k
  let S₂ : Finset (StrictUpperFin n) := Finset.univ.filter fun e ↦ e.1.1 = k
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact e.2.ne (he₂.trans he₁.symm)
  have hsub_sum : ∑ e : StrictUpperFin n, (coeff e * g e 0).re =
      ∑ e ∈ S₁ ∪ S₂, (coeff e * g e 0).re := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at he
    simp [coeff, he.1, he.2]
  rw [hsub_sum, Finset.sum_union hdisj]
  have hS₁ : ∑ e ∈ S₁, (coeff e * g e 0).re =
      ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < k),
        (star (hermitianOfStrictUpper g l k) * v l).re := by
    refine Finset.sum_bij (fun e _ ↦ e.1.1) ?_ ?_ ?_ ?_
    · intro e he
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simpa only [he] using e.2
    · intro e₁ he₁ e₂ he₂ h
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      apply Subtype.ext; apply Prod.ext
      · exact h
      · exact he₁.trans he₂.symm
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact ⟨⟨(l, k), hl⟩, by simp [S₁], rfl⟩
    · intro e he
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hlt : e.1.1 < k := by simpa only [he] using e.2
      have he_eq : (⟨(e.1.1, k), hlt⟩ : StrictUpperFin n) = e := by
        apply Subtype.ext; apply Prod.ext <;> simp [he]
      rw [hermitianOfStrictUpper_apply_of_lt _ hlt, he_eq]
      simp only [coeff, he, ↓reduceIte]
      have hconj : (star (g e 0) * v e.1.1).re = (star (v e.1.1) * g e 0).re := by
        have h := Complex.conj_re (star (g e 0) * v e.1.1)
        simp [mul_comm] at h ⊢
      exact hconj.symm
  have hS₂ : ∑ e ∈ S₂, (coeff e * g e 0).re =
      ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ k < l),
        (star (hermitianOfStrictUpper g l k) * v l).re := by
    refine Finset.sum_bij (fun e _ ↦ e.1.2) ?_ ?_ ?_ ?_
    · intro e he
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simpa only [he] using e.2
    · intro e₁ he₁ e₂ he₂ h
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      apply Subtype.ext; apply Prod.ext
      · exact he₁.trans he₂.symm
      · exact h
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact ⟨⟨(k, l), hl⟩, by simp [S₂], rfl⟩
    · intro e he
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hgt : k < e.1.2 := by simpa only [he] using e.2
      have hne : e.1.2 ≠ k := hgt.ne'
      have he_eq : (⟨(k, e.1.2), hgt⟩ : StrictUpperFin n) = e := by
        apply Subtype.ext; apply Prod.ext <;> simp [he]
      rw [hermitianOfStrictUpper_apply_of_gt _ hgt, he_eq]
      simp [coeff, he, hne, mul_comm]
  rw [hS₁, hS₂, Complex.re_sum]
  have hpart : (Finset.univ.filter (fun l : Fin n ↦ l < k)) ∪
      (Finset.univ.filter (fun l : Fin n ↦ k < l)) = Finset.univ.erase k := by
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    exact ne_iff_lt_or_gt.symm
  have hdisj_l : Disjoint (Finset.univ.filter (fun l : Fin n ↦ l < k))
      (Finset.univ.filter (fun l : Fin n ↦ k < l)) := by
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
    exact lt_asymm hl₁ hl₂
  rw [← Finset.sum_union hdisj_l, hpart]
  symm
  refine Finset.sum_subset (Finset.erase_subset _ _) fun l _ hl ↦ ?_
  have hlk : l = k := by
    by_contra hne
    exact hl (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ l⟩)
  subst hlk
  simp

private theorem sum_norm_sq_col_coeff_le {n : ℕ} (k : Fin n) (v : EuclideanSpace ℂ (Fin n)) :
    ∑ e : StrictUpperFin n,
      ‖(if e.1.2 = k then star (v e.1.1) else if e.1.1 = k then v e.1.2 else 0)‖ ^ 2 ≤
        ‖v‖ ^ 2 := by
  classical
  let coeff : StrictUpperFin n → ℂ := fun e ↦
    if e.1.2 = k then star (v e.1.1) else if e.1.1 = k then v e.1.2 else 0
  let S₁ : Finset (StrictUpperFin n) := Finset.univ.filter fun e ↦ e.1.2 = k
  let S₂ : Finset (StrictUpperFin n) := Finset.univ.filter fun e ↦ e.1.1 = k
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact e.2.ne (he₂.trans he₁.symm)
  have hsub_sum : ∑ e : StrictUpperFin n, ‖coeff e‖ ^ 2 = ∑ e ∈ S₁ ∪ S₂, ‖coeff e‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at he
    simp [coeff, he.1, he.2]
  rw [hsub_sum, Finset.sum_union hdisj]
  have hS₁ : ∑ e ∈ S₁, ‖coeff e‖ ^ 2 =
      ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < k), ‖v l‖ ^ 2 := by
    refine Finset.sum_bij (fun e _ ↦ e.1.1) ?_ ?_ ?_ ?_
    · intro e he
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simpa only [he] using e.2
    · intro e₁ he₁ e₂ he₂ h
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      apply Subtype.ext; apply Prod.ext <;> [exact h; exact he₁.trans he₂.symm]
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact ⟨⟨(l, k), hl⟩, by simp [S₁], rfl⟩
    · intro e he
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp [coeff, he]
  have hS₂ : ∑ e ∈ S₂, ‖coeff e‖ ^ 2 =
      ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ k < l), ‖v l‖ ^ 2 := by
    refine Finset.sum_bij (fun e _ ↦ e.1.2) ?_ ?_ ?_ ?_
    · intro e he
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simpa only [he] using e.2
    · intro e₁ he₁ e₂ he₂ h
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      apply Subtype.ext; apply Prod.ext <;> [exact he₁.trans he₂.symm; exact h]
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact ⟨⟨(k, l), hl⟩, by simp [S₂], rfl⟩
    · intro e he
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hne : e.1.2 ≠ k := (by simpa only [he] using e.2 : k < e.1.2).ne'
      simp [coeff, he, hne]
  have hdisj_l : Disjoint (Finset.univ.filter (fun l : Fin n ↦ l < k))
      (Finset.univ.filter (fun l : Fin n ↦ k < l)) := by
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
    exact lt_asymm hl₁ hl₂
  rw [hS₁, hS₂, ← Finset.sum_union hdisj_l, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private theorem measureReal_properComplexWignerMeasure_col_inner_re_ge_le {n : ℕ} {σ R s : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (hs : 0 ≤ s) (k : Fin n)
    {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ ≤ R) :
    (properComplexWignerMeasure n σ).real
      {W | s ≤ (∑ l : Fin n, star (W l k) * v l).re} ≤
        Real.exp (-s ^ 2 / (σ ^ 2 * R ^ 2)) := by
  let coeff : StrictUpperFin n → ℂ := fun e ↦
    if e.1.2 = k then star (v e.1.1) else if e.1.1 = k then v e.1.2 else 0
  let P : Measure (StrictUpperFin n → Fin 1 → ℂ) :=
    Measure.pi fun _ : StrictUpperFin n ↦
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have hsub0 := hasSubgaussianMGF_sum_strictUpper σ coeff
  let c : StrictUpperFin n → ℝ≥0 := fun e ↦ ⟨(σ ^ 2 / 2) * ‖coeff e‖ ^ 2, by positivity⟩
  have hcle : (∑ e : StrictUpperFin n, c e) ≤ ⟨(σ ^ 2 / 2) * R ^ 2, by positivity⟩ := by
    refine NNReal.coe_le_coe.mp ?_
    rw [NNReal.coe_sum]
    change ∑ e : StrictUpperFin n, (σ ^ 2 / 2) * ‖coeff e‖ ^ 2 ≤ (σ ^ 2 / 2) * R ^ 2
    rw [← Finset.mul_sum]
    have hv2 : ‖v‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v]
    have hsum_le : ∑ e : StrictUpperFin n, ‖coeff e‖ ^ 2 ≤ R ^ 2 :=
      (sum_norm_sq_col_coeff_le k v).trans hv2
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hsub := hasSubgaussianMGF_mono hsub0 hcle
  have htail := hsub.measure_ge_le hs
  have hmeas_set : MeasurableSet
      {W : Matrix (Fin n) (Fin n) ℂ | s ≤ (∑ l : Fin n, star (W l k) * v l).re} := by
    refine measurableSet_le measurable_const ?_
    refine Complex.continuous_re.measurable.comp ?_
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    exact (continuous_star.measurable.comp Matrix.measurable_apply).mul measurable_const
  have hmap_eq : (properComplexWignerMeasure n σ).real
      {W | s ≤ (∑ l : Fin n, star (W l k) * v l).re} =
      P.real {g | s ≤ ∑ e : StrictUpperFin n, (coeff e * g e 0).re} := by
    rw [properComplexWignerMeasure_def, Measure.real_def,
      Measure.map_apply (measurable_hermitianOfStrictUpper n) hmeas_set, ← Measure.real_def]
    congr 1
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [col_inner_re_eq_sum_strictUpper k v g]
  rw [hmap_eq]
  refine htail.trans_eq ?_
  congr 1
  change -s ^ 2 / (2 * ((σ ^ 2 / 2) * R ^ 2)) = -s ^ 2 / (σ ^ 2 * R ^ 2)
  field_simp [hσ.ne', hR.ne']

/-- Sub-Gaussian tail bound for the inner product of the $k$-th column of a proper complex Wigner
matrix with a deterministic vector $v$ of Euclidean norm at most $R$. -/
theorem measureReal_properComplexWignerMeasure_col_inner_gt_le {n : ℕ} {σ R t : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (ht : 0 ≤ t) (k : Fin n)
    {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ ≤ R) :
    (properComplexWignerMeasure n σ).real
      {W | t < ‖∑ l : Fin n, star (W l k) * v l‖} ≤
        4 * Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2)) := by
  let μ := properComplexWignerMeasure n σ
  let s := t / Real.sqrt 2
  have hs : 0 ≤ s := div_nonneg ht (Real.sqrt_nonneg 2)
  let S : Matrix (Fin n) (Fin n) ℂ → ℂ := fun W ↦ ∑ l : Fin n, star (W l k) * v l
  let A₁ : Set (Matrix (Fin n) (Fin n) ℂ) := {W | s ≤ (S W).re}
  let A₂ : Set (Matrix (Fin n) (Fin n) ℂ) := {W | s ≤ -(S W).re}
  let A₃ : Set (Matrix (Fin n) (Fin n) ℂ) := {W | s ≤ (S W).im}
  let A₄ : Set (Matrix (Fin n) (Fin n) ℂ) := {W | s ≤ -(S W).im}
  have hsub : {W | t < ‖S W‖} ⊆ ((A₁ ∪ A₂) ∪ A₃) ∪ A₄ := by
    intro W hW
    have hW' : t < ‖S W‖ := hW
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, A₁, A₂, A₃, A₄] at hnot
    have hre : (S W).re ^ 2 < s ^ 2 := by
      have habs : |(S W).re| < s := abs_lt.mpr ⟨by linarith [hnot.1.1.2], hnot.1.1.1⟩
      exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hs])
    have him : (S W).im ^ 2 < s ^ 2 := by
      have habs : |(S W).im| < s := abs_lt.mpr ⟨by linarith [hnot.2], hnot.1.2⟩
      exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hs])
    have hs2 : 2 * s ^ 2 = t ^ 2 := by
      dsimp [s]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hnorm2 : ‖S W‖ ^ 2 < t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    have hlt2 : t ^ 2 < ‖S W‖ ^ 2 := by nlinarith [norm_nonneg (S W)]
    linarith
  have hunit (u : ℂ) (hu : ‖u‖ = 1) :
      μ.real {W | s ≤ (u * S W).re} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2)) := by
    have hv' : ‖u • v‖ ≤ R := by rw [norm_smul, hu, one_mul]; exact hv
    have heq : ∀ W, u * S W = ∑ l : Fin n, star (W l k) * (u • v) l := fun W ↦ by
      simp only [S, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have h := measureReal_properComplexWignerMeasure_col_inner_re_ge_le hσ hR hs k hv'
    have harg : -s ^ 2 / (σ ^ 2 * R ^ 2) = -t ^ 2 / (2 * σ ^ 2 * R ^ 2) := by
      dsimp [s]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hσ.ne', hR.ne']
    simpa only [← heq, harg] using h
  have h1 : μ.real A₁ ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2)) := by
    simpa [A₁] using hunit 1 (by simp)
  have h2 : μ.real A₂ ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2)) := by
    simpa [A₂] using hunit (-1) (by simp)
  have h3 : μ.real A₃ ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2)) := by
    have hI : ∀ W, ((-Complex.I) * S W).re = (S W).im := fun W ↦ by simp
    simpa [A₃, hI] using hunit (-Complex.I) (by simp)
  have h4 : μ.real A₄ ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2)) := by
    have hI : ∀ W, (Complex.I * S W).re = -(S W).im := fun W ↦ by simp
    simpa [A₄, hI] using hunit Complex.I (by simp)
  calc μ.real {W | t < ‖S W‖}
      ≤ μ.real (((A₁ ∪ A₂) ∪ A₃) ∪ A₄) := measureReal_mono hsub
    _ ≤ μ.real ((A₁ ∪ A₂) ∪ A₃) + μ.real A₄ := measureReal_union_le _ _
    _ ≤ (μ.real (A₁ ∪ A₂) + μ.real A₃) + μ.real A₄ := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ ((μ.real A₁ + μ.real A₂) + μ.real A₃) + μ.real A₄ := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2)) := by linarith

/-- Leave-one-out tail bound for the inner product of column $k$ of a proper complex Wigner matrix
with a measurable vector-valued function depending only on `zeroRowCol W k`. -/
theorem measureReal_properComplexWignerMeasure_indep_col_inner_gt_le {n : ℕ} {σ R t : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (ht : 0 ≤ t) (k : Fin n)
    {f : Matrix (Fin n) (Fin n) ℂ → EuclideanSpace ℂ (Fin n)}
    (hf_meas : Measurable f) (hf_norm : ∀ M, ‖f M‖ ≤ R) :
    (properComplexWignerMeasure n σ).real
      {W | t < ‖∑ l : Fin n, star (W l k) * f (zeroRowCol W k) l‖} ≤
        4 * Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2)) := by
  let μ := properComplexWignerMeasure n σ
  let X : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun W ↦ zeroRowCol W k
  let Y : Matrix (Fin n) (Fin n) ℂ → (Fin n → ℂ) := fun W l ↦ W l k
  have hX : Measurable X := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [X, zeroRowCol_apply]
    by_cases h : i = k ∨ j = k
    · simp [h, measurable_const]
    · simp only [h, ↓reduceIte]; exact Matrix.measurable_apply
  have hY : Measurable Y := measurable_pi_iff.2 fun l ↦ Matrix.measurable_apply
  have hXY : Measurable (fun W ↦ (X W, Y W)) := hX.prodMk hY
  have hprod : μ.map (fun W ↦ (X W, Y W)) = (μ.map X).prod (μ.map Y) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp
      (indepFun_zeroRowCol_col_properComplexWignerMeasure n σ k)
  let S : Set (Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ)) :=
    {p | t < ‖∑ l : Fin n, star (p.2 l) * f p.1 l‖}
  have hS : MeasurableSet S := by
    refine measurableSet_lt measurable_const ?_
    refine Continuous.measurable continuous_norm |>.comp ?_
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    have h1 : Measurable fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) ↦ star (p.2 l) :=
      continuous_star.measurable.comp ((measurable_pi_apply l).comp measurable_snd)
    have h2 : Measurable fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) ↦ f p.1 l :=
      (EuclideanSpace.proj l).continuous.measurable.comp (hf_meas.comp measurable_fst)
    exact h1.mul h2
  have hsec_meas (M : Matrix (Fin n) (Fin n) ℂ) : MeasurableSet (Prod.mk M ⁻¹' S) :=
    hS.preimage (measurable_const.prodMk measurable_id)
  have hbound_enn : μ {W | t < ‖∑ l : Fin n, star (W l k) * f (zeroRowCol W k) l‖} ≤
      ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2))) := by
    have hpre : {W | t < ‖∑ l : Fin n, star (W l k) * f (zeroRowCol W k) l‖} =
        (fun W ↦ (X W, Y W)) ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply hXY hS, hprod, Measure.prod_apply hS]
    have hle_pt : ∀ M : Matrix (Fin n) (Fin n) ℂ,
        (μ.map Y) (Prod.mk M ⁻¹' S) ≤
          ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2))) := by
      intro M
      rw [Measure.map_apply hY (hsec_meas M)]
      have hreal := measureReal_properComplexWignerMeasure_col_inner_gt_le hσ hR ht k (hf_norm M)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hreal
    have _ : IsProbabilityMeasure (μ.map X) :=
      ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    calc ∫⁻ M, (μ.map Y) (Prod.mk M ⁻¹' S) ∂(μ.map X)
        ≤ ∫⁻ _, ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2))) ∂(μ.map X) :=
          lintegral_mono hle_pt
      _ = ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (2 * σ ^ 2 * R ^ 2))) := by
          simp
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-! ### Hermitian spectral norm, volumetric covering net, and operator-norm tails -/

private theorem exists_unit_quadForm_eq_opNorm {n : ℕ} (hn : 1 ≤ n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) :
    ∃ x₀ : EuclideanSpace ℂ (Fin n),
      ‖x₀‖ = 1 ∧ ‖W‖ = |(star x₀.ofLp ⬝ᵥ (W *ᵥ x₀.ofLp)).re| := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i ↦ |hW.eigenvalues i|) hne
  let b := hW.eigenvectorBasis
  let x₀ : EuclideanSpace ℂ (Fin n) := b i₀
  have hx₀_norm : ‖x₀‖ = 1 := b.orthonormal.1 i₀
  have hmul : W *ᵥ x₀.ofLp = (hW.eigenvalues i₀ : ℂ) • x₀.ofLp := by
    simpa [x₀, b, Complex.real_smul] using hW.mulVec_eigenvectorBasis i₀
  have hquad : |(star x₀.ofLp ⬝ᵥ (W *ᵥ x₀.ofLp)).re| = |hW.eigenvalues i₀| := by
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hdot : star x₀.ofLp ⬝ᵥ x₀.ofLp = (1 : ℂ) := by
      have hinner : ⟪x₀, x₀⟫_ℂ = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hx₀_norm]; simp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
      exact hinner
    rw [hdot, mul_one, Complex.ofReal_re]
  have hle_op : |hW.eigenvalues i₀| ≤ ‖W‖ := by
    have h1 : ‖WithLp.toLp 2 (W *ᵥ x₀.ofLp)‖ = |hW.eigenvalues i₀| := by
      have hvec : WithLp.toLp 2 (W *ᵥ x₀.ofLp) = (hW.eigenvalues i₀ : ℂ) • x₀ := by
        ext j; simp [hmul]
      rw [hvec, norm_smul, Complex.norm_real, Real.norm_eq_abs, hx₀_norm, mul_one]
    rw [← h1]
    have h2 := Matrix.l2_opNorm_mulVec W x₀
    simpa [EuclideanSpace.equiv, hx₀_norm] using h2
  have hop_le : ‖W‖ ≤ |hW.eigenvalues i₀| := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_
    have hT_apply : Matrix.toEuclideanCLM (𝕜 := ℂ) W x = WithLp.toLp 2 (W *ᵥ x.ofLp) := rfl
    have hcoeff : ∀ j : Fin n,
        b.repr (Matrix.toEuclideanCLM (𝕜 := ℂ) W x) j =
          (hW.eigenvalues j : ℂ) * b.repr x j := by
      intro j
      rw [b.repr_apply_apply]
      have hsymm : ⟪b j, WithLp.toLp 2 (W *ᵥ x.ofLp)⟫_ℂ =
          ⟪WithLp.toLp 2 (W *ᵥ (b j).ofLp), x⟫_ℂ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec, Pi.star_apply,
          star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        have hqp : star (W p q) = W q p := by rw [← Matrix.conjTranspose_apply, hW.eq]
        rw [hqp]
        ring
      have hbj : WithLp.toLp 2 (W *ᵥ (b j).ofLp) = (hW.eigenvalues j : ℂ) • b j := by
        ext l; simpa [b, Complex.real_smul] using congrFun (hW.mulVec_eigenvectorBasis j) l
      rw [hT_apply, hsymm, hbj, inner_smul_left, Complex.conj_ofReal, b.repr_apply_apply]
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W x‖ ^ 2 ≤ (|hW.eigenvalues i₀| * ‖x‖) ^ 2 := by
      rw [← b.repr.norm_map (Matrix.toEuclideanCLM (𝕜 := ℂ) W x), ← b.repr.norm_map x,
        mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hcoeff j, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      have hj : |hW.eigenvalues j| ^ 2 ≤ |hW.eigenvalues i₀| ^ 2 := by
        have hle := hi₀ j (Finset.mem_univ j)
        nlinarith [abs_nonneg (hW.eigenvalues j), abs_nonneg (hW.eigenvalues i₀)]
      exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) W x),
      mul_nonneg (abs_nonneg (hW.eigenvalues i₀)) (norm_nonneg x)]
  exact ⟨x₀, hx₀_norm, (le_antisymm hop_le hle_op).trans hquad.symm⟩

private theorem exists_quarter_net_complex_unitBall (n : ℕ) :
    ∃ 𝒩 : Finset (EuclideanSpace ℂ (Fin n)),
      (∀ y ∈ 𝒩, ‖y‖ ≤ 1) ∧
      (∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ ≤ 1 → ∃ y ∈ 𝒩, ‖x - y‖ ≤ 1 / 4) ∧
      (𝒩.card : ℝ) ≤ (9 : ℝ) ^ (2 * n) := by
  let E := EuclideanSpace ℂ (Fin n)
  let μ : Measure E := Measure.addHaar
  have hfinrank : Module.finrank ℝ E = 2 * n := by
    have h := Module.finrank_mul_finrank ℝ ℂ E
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h
    exact h.symm
  have hB₀ : μ (Metric.closedBall (0 : E) 1) ≠ 0 :=
    (Metric.measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
  have hB_top : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
    MeasureTheory.measure_closedBall_lt_top.ne
  let ε : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  let m : ℝ≥0∞ := ENNReal.ofReal ((1 / 8 : ℝ) ^ (2 * n)) * μ (Metric.closedBall (0 : E) 1)
  have hε2 : (ε : ℝ) / 2 = 1 / 8 := by change (1 / 4 : ℝ) / 2 = 1 / 8; norm_num
  have hm : ∀ x ∈ Metric.closedBall (0 : E) 1, m ≤ μ (Metric.closedBall x ((ε : ℝ) / 2)) := by
    intro x _
    rw [hε2, Measure.addHaar_closedBall' μ x (by norm_num : (0 : ℝ) ≤ 1 / 8), hfinrank]
  have hm₀ : m ≠ 0 :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hB₀).ne'
  have hthick_sub : Metric.cthickening ((ε : ℝ) / 2) (Metric.closedBall (0 : E) 1) ⊆
      Metric.closedBall (0 : E) (9 / 8) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hinf : Metric.infDist y (Metric.closedBall (0 : E) 1) ≤ 1 / 8 := by
      have h := Metric.mem_cthickening_iff.mp hy
      rw [hε2] at h
      change (Metric.infEDist y (Metric.closedBall (0 : E) 1)).toReal ≤ 1 / 8
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    obtain ⟨w, hw, hyw⟩ :=
      (Metric.infDist_lt_iff ⟨(0 : E), Metric.mem_closedBall_self zero_le_one⟩).mp
        (lt_add_of_le_of_pos hinf hδ)
    have htri : dist y 0 ≤ dist y w + dist w 0 := dist_triangle y w 0
    rw [dist_zero_right] at htri
    have hw1 : dist w 0 ≤ 1 := Metric.mem_closedBall.mp hw
    linarith
  have hthick_le : μ (Metric.cthickening ((ε : ℝ) / 2) (Metric.closedBall (0 : E) 1)) ≤
      ENNReal.ofReal ((9 / 8 : ℝ) ^ (2 * n)) * μ (Metric.closedBall (0 : E) 1) := by
    calc μ (Metric.cthickening ((ε : ℝ) / 2) (Metric.closedBall (0 : E) 1))
        ≤ μ (Metric.closedBall (0 : E) (9 / 8)) := measure_mono hthick_sub
      _ = ENNReal.ofReal ((9 / 8 : ℝ) ^ (2 * n)) * μ (Metric.closedBall (0 : E) 1) := by
          rw [Measure.addHaar_closedBall' μ (0 : E) (by norm_num : (0 : ℝ) ≤ 9 / 8), hfinrank]
  have hμ_ne_top : μ (Metric.cthickening ((ε : ℝ) / 2) (Metric.closedBall (0 : E) 1)) ≠ ∞ :=
    (hthick_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_top.lt_top)).ne
  obtain ⟨𝒩, hsub, hcov, -, hcard⟩ :=
    TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall hm hm₀ hμ_ne_top
  refine ⟨𝒩, ?_, ?_, ?_⟩
  · intro y hy
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hy
  · intro x hx
    have hx' : x ∈ Metric.closedBall (0 : E) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rcases Set.mem_iUnion₂.mp ((Metric.isCover_iff_subset_iUnion_closedBall.mp hcov) hx') with
      ⟨y, hy, hxy⟩
    refine ⟨y, hy, ?_⟩
    have hxy' : ‖x - y‖ ≤ (ε : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hxy
    exact hxy'
  · have hle_enn : (𝒩.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 8 : ℝ) ^ (2 * n)) *
        μ (Metric.closedBall (0 : E) 1) ≤
        ENNReal.ofReal ((9 / 8 : ℝ) ^ (2 * n)) * μ (Metric.closedBall (0 : E) 1) := by
      simpa [m, mul_assoc] using hcard.trans hthick_le
    have hle_enn' : (𝒩.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 8 : ℝ) ^ (2 * n)) ≤
        ENNReal.ofReal ((9 / 8 : ℝ) ^ (2 * n)) :=
      (ENNReal.mul_le_mul_iff_left hB₀ hB_top).mp hle_enn
    have hle_real : (𝒩.card : ℝ) * (1 / 8 : ℝ) ^ (2 * n) ≤ (9 / 8 : ℝ) ^ (2 * n) := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn'
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at h
    have h9 : (9 / 8 : ℝ) ^ (2 * n) = (9 : ℝ) ^ (2 * n) * (1 / 8 : ℝ) ^ (2 * n) := by
      rw [← mul_pow]; norm_num
    rw [h9] at hle_real
    exact le_of_mul_le_mul_right hle_real (by positivity)

private theorem quadForm_re_eq_sum_strictUpper {n : ℕ} (y : EuclideanSpace ℂ (Fin n))
    (g : StrictUpperFin n → Fin 1 → ℂ) :
    (star y.ofLp ⬝ᵥ (hermitianOfStrictUpper g *ᵥ y.ofLp)).re =
      ∑ e : StrictUpperFin n, (2 * star (y e.1.1) * y e.1.2 * g e 0).re := by
  classical
  have hexpand : star y.ofLp ⬝ᵥ (hermitianOfStrictUpper g *ᵥ y.ofLp) =
      ∑ p : Fin n × Fin n, star (y p.1) * hermitianOfStrictUpper g p.1 p.2 * y p.2 := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, Complex.re_sum]
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let L : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact lt_asymm hp₁ hp₂
  have hsub_sum :
      ∑ p : Fin n × Fin n, (star (y p.1) * hermitianOfStrictUpper g p.1 p.2 * y p.2).re =
        ∑ p ∈ U ∪ L, (star (y p.1) * hermitianOfStrictUpper g p.1 p.2 * y p.2).re := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hp
    have heq : p.1 = p.2 := le_antisymm hp.2 hp.1
    rw [heq, hermitianOfStrictUpper_apply_self]
    simp
  rw [hsub_sum, Finset.sum_union hdisj]
  have hU : ∑ p ∈ U, (star (y p.1) * hermitianOfStrictUpper g p.1 p.2 * y p.2).re =
      ∑ e : StrictUpperFin n, (star (y e.1.1) * y e.1.2 * g e 0).re := by
    refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro e _; exact ⟨e.1, by simp [U, e.2], rfl⟩
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [hermitianOfStrictUpper_apply_of_lt _ hlt]
      congr 1; ring
  have hL : ∑ p ∈ L, (star (y p.1) * hermitianOfStrictUpper g p.1 p.2 * y p.2).re =
      ∑ e : StrictUpperFin n, (star (y e.1.1) * y e.1.2 * g e 0).re := by
    refine Finset.sum_bij (fun p hp ↦ ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      have h' := congrArg Subtype.val h
      apply Prod.ext
      · exact congrArg Prod.snd h'
      · exact congrArg Prod.fst h'
    · intro e _; exact ⟨(e.1.2, e.1.1), by simp [L, e.2], by cases e; rfl⟩
    · intro p hp
      have hgt : p.2 < p.1 := (Finset.mem_filter.mp hp).2
      rw [hermitianOfStrictUpper_apply_of_gt _ hgt]
      have hconj := Complex.conj_re (star (y p.1) * star (g ⟨(p.2, p.1), hgt⟩ 0) * y p.2)
      rw [← hconj]
      congr 1
      simp only [map_mul, Complex.star_def, starRingEnd_self_apply]
      ring
  rw [hU, hL, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h2 : (2 * star (y e.1.1) * y e.1.2 * g e 0).re =
      2 * (star (y e.1.1) * y e.1.2 * g e 0).re := by
    have heq : 2 * star (y e.1.1) * y e.1.2 * g e 0 =
        ((2 : ℝ) : ℂ) * (star (y e.1.1) * y e.1.2 * g e 0) := by push_cast; ring
    rw [heq, Complex.re_ofReal_mul]
  linarith

private theorem sum_norm_sq_quad_coeff_le {n : ℕ} (y : EuclideanSpace ℂ (Fin n)) :
    ∑ e : StrictUpperFin n, ‖2 * star (y e.1.1) * y e.1.2‖ ^ 2 ≤ 2 * ‖y‖ ^ 4 := by
  classical
  have hterm : ∀ e : StrictUpperFin n,
      ‖2 * star (y e.1.1) * y e.1.2‖ ^ 2 = 4 * (‖y e.1.1‖ ^ 2 * ‖y e.1.2‖ ^ 2) := fun e ↦ by
    rw [norm_mul, norm_mul, norm_star]
    norm_num
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let L : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact lt_asymm hp₁ hp₂
  have hU : ∑ e : StrictUpperFin n, ‖y e.1.1‖ ^ 2 * ‖y e.1.2‖ ^ 2 =
      ∑ p ∈ U, ‖y p.1‖ ^ 2 * ‖y p.2‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro e _; exact ⟨e.1, by simp [U, e.2], rfl⟩
    · intro _ _; rfl
  have hL : ∑ e : StrictUpperFin n, ‖y e.1.1‖ ^ 2 * ‖y e.1.2‖ ^ 2 =
      ∑ p ∈ L, ‖y p.1‖ ^ 2 * ‖y p.2‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun p hp ↦ ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      have h' := congrArg Subtype.val h
      apply Prod.ext <;> [exact congrArg Prod.snd h'; exact congrArg Prod.fst h']
    · intro e _; exact ⟨(e.1.2, e.1.1), by simp [L, e.2], by cases e; rfl⟩
    · intro _ _; dsimp; ring
  have htwo : 2 * ∑ e : StrictUpperFin n, ‖y e.1.1‖ ^ 2 * ‖y e.1.2‖ ^ 2 ≤ ‖y‖ ^ 4 := by
    have hsum : 2 * ∑ e : StrictUpperFin n, ‖y e.1.1‖ ^ 2 * ‖y e.1.2‖ ^ 2 =
        ∑ p ∈ U ∪ L, ‖y p.1‖ ^ 2 * ‖y p.2‖ ^ 2 := by
      rw [Finset.sum_union hdisj, ← hU, ← hL]; ring
    rw [hsum]
    have htotal : ∑ p : Fin n × Fin n, ‖y p.1‖ ^ 2 * ‖y p.2‖ ^ 2 = ‖y‖ ^ 4 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]
      ring
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
  linarith

private theorem measureReal_properComplexWignerMeasure_quadForm_abs_ge_le {n : ℕ} {σ s : ℝ}
    (hσ : 0 < σ) (hs : 0 ≤ s) {y : EuclideanSpace ℂ (Fin n)} (hy : ‖y‖ ≤ 1) :
    (properComplexWignerMeasure n σ).real
      {W | s ≤ |(star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re|} ≤
        2 * Real.exp (-s ^ 2 / (2 * σ ^ 2)) := by
  let coeff : StrictUpperFin n → ℂ := fun e ↦ 2 * star (y e.1.1) * y e.1.2
  let P : Measure (StrictUpperFin n → Fin 1 → ℂ) :=
    Measure.pi fun _ : StrictUpperFin n ↦
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have hsub0 := hasSubgaussianMGF_sum_strictUpper σ coeff
  let c : StrictUpperFin n → ℝ≥0 := fun e ↦ ⟨(σ ^ 2 / 2) * ‖coeff e‖ ^ 2, by positivity⟩
  have hcle : (∑ e : StrictUpperFin n, c e) ≤ ⟨σ ^ 2, sq_nonneg σ⟩ := by
    refine NNReal.coe_le_coe.mp ?_
    rw [NNReal.coe_sum]
    change ∑ e : StrictUpperFin n, (σ ^ 2 / 2) * ‖coeff e‖ ^ 2 ≤ σ ^ 2
    rw [← Finset.mul_sum]
    have hy4 : ‖y‖ ^ 4 ≤ 1 := by
      have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      nlinarith [sq_nonneg ‖y‖]
    have hsum_le : ∑ e : StrictUpperFin n, ‖coeff e‖ ^ 2 ≤ 2 := by
      linarith [sum_norm_sq_quad_coeff_le y]
    nlinarith [sq_nonneg σ]
  have hsub := hasSubgaussianMGF_mono hsub0 hcle
  have htail_pos : P.real {g | s ≤ ∑ e : StrictUpperFin n, (coeff e * g e 0).re} ≤
      Real.exp (-s ^ 2 / (2 * σ ^ 2)) := hsub.measure_ge_le hs
  have htail_neg : P.real {g | s ≤ -∑ e : StrictUpperFin n, (coeff e * g e 0).re} ≤
      Real.exp (-s ^ 2 / (2 * σ ^ 2)) := hsub.neg.measure_ge_le hs
  let q : Matrix (Fin n) (Fin n) ℂ → ℝ := fun W ↦ (star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re
  have hq_meas : Measurable q := by
    refine Complex.continuous_re.measurable.comp ?_
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    refine measurable_const.mul ?_
    change Measurable fun W : Matrix (Fin n) (Fin n) ℂ ↦ ∑ j : Fin n, W i j * y j
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact Matrix.measurable_apply.mul measurable_const
  have hpos_eq : (properComplexWignerMeasure n σ).real {W | s ≤ q W} =
      P.real {g | s ≤ ∑ e : StrictUpperFin n, (coeff e * g e 0).re} := by
    rw [properComplexWignerMeasure_def, Measure.real_def,
      Measure.map_apply (measurable_hermitianOfStrictUpper n)
        (measurableSet_le measurable_const hq_meas), ← Measure.real_def]
    congr 1
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, q]
    rw [quadForm_re_eq_sum_strictUpper y g]
  have hneg_eq : (properComplexWignerMeasure n σ).real {W | s ≤ -q W} =
      P.real {g | s ≤ -∑ e : StrictUpperFin n, (coeff e * g e 0).re} := by
    have hmeas_neg : MeasurableSet {W : Matrix (Fin n) (Fin n) ℂ | s ≤ -q W} :=
      measurableSet_le measurable_const hq_meas.neg
    rw [properComplexWignerMeasure_def, Measure.real_def,
      Measure.map_apply (measurable_hermitianOfStrictUpper n) hmeas_neg, ← Measure.real_def]
    congr 1
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, q]
    rw [quadForm_re_eq_sum_strictUpper y g]
  have habs_sub : {W | s ≤ |q W|} ⊆ {W | s ≤ q W} ∪ {W | s ≤ -q W} := fun W hW ↦ by
    change s ≤ |q W| at hW
    rcases le_abs.mp hW with h | h <;> [exact Or.inl h; exact Or.inr h]
  calc (properComplexWignerMeasure n σ).real {W | s ≤ |q W|}
      ≤ (properComplexWignerMeasure n σ).real ({W | s ≤ q W} ∪ {W | s ≤ -q W}) :=
        measureReal_mono habs_sub
    _ ≤ (properComplexWignerMeasure n σ).real {W | s ≤ q W} +
          (properComplexWignerMeasure n σ).real {W | s ≤ -q W} :=
        measureReal_union_le _ _
    _ = P.real {g | s ≤ ∑ e : StrictUpperFin n, (coeff e * g e 0).re} +
          P.real {g | s ≤ -∑ e : StrictUpperFin n, (coeff e * g e 0).re} := by
        rw [hpos_eq, hneg_eq]
    _ ≤ Real.exp (-s ^ 2 / (2 * σ ^ 2)) + Real.exp (-s ^ 2 / (2 * σ ^ 2)) :=
        add_le_add htail_pos htail_neg
    _ = 2 * Real.exp (-s ^ 2 / (2 * σ ^ 2)) := by ring

/-- Non-asymptotic $\ell^2$-operator norm tail bound for `properComplexWignerMeasure n σ` proved
via a $1/4$-net on the complex unit ball. -/
theorem measureReal_properComplexWignerMeasure_opNorm_gt_le {n : ℕ} (hn : 1 ≤ n)
    {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    (properComplexWignerMeasure n σ).real {W | t < ‖W‖} ≤
      2 * (9 : ℝ) ^ (2 * n) * Real.exp (-t ^ 2 / (8 * σ ^ 2)) := by
  let μ := properComplexWignerMeasure n σ
  obtain ⟨𝒩, h𝒩_norm, h𝒩_cov, h𝒩_card⟩ := exists_quarter_net_complex_unitBall n
  have hquad_bound (W : Matrix (Fin n) (Fin n) ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
      ‖star u.ofLp ⬝ᵥ (W *ᵥ v.ofLp)‖ ≤ ‖u‖ * ‖W‖ * ‖v‖ := by
    have hinner : star u.ofLp ⬝ᵥ (W *ᵥ v.ofLp) = ⟪u, WithLp.toLp 2 (W *ᵥ v.ofLp)⟫_ℂ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner]
    calc ‖⟪u, WithLp.toLp 2 (W *ᵥ v.ofLp)⟫_ℂ‖
        ≤ ‖u‖ * ‖WithLp.toLp 2 (W *ᵥ v.ofLp)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖W‖ * ‖v‖) := by
          gcongr
          simpa [EuclideanSpace.equiv] using Matrix.l2_opNorm_mulVec W v
      _ = ‖u‖ * ‖W‖ * ‖v‖ := by ring
  have hnet_cover : ∀ W : Matrix (Fin n) (Fin n) ℂ, W.IsHermitian → t < ‖W‖ →
      ∃ y ∈ 𝒩, t / 2 ≤ |(star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re| := by
    intro W hW htW
    obtain ⟨x₀, hx₀, hW_eq⟩ := exists_unit_quadForm_eq_opNorm hn hW
    obtain ⟨y, hy, hxy⟩ := h𝒩_cov x₀ hx₀.le
    refine ⟨y, hy, ?_⟩
    have hdiff_id : star x₀.ofLp ⬝ᵥ (W *ᵥ x₀.ofLp) - star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp) =
        star (x₀ - y).ofLp ⬝ᵥ (W *ᵥ x₀.ofLp) + star y.ofLp ⬝ᵥ (W *ᵥ (x₀ - y).ofLp) := by
      have hsub_ofLp : (x₀ - y).ofLp = x₀.ofLp - y.ofLp := rfl
      rw [hsub_ofLp, star_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
      ring
    have hdiff_le : |(star x₀.ofLp ⬝ᵥ (W *ᵥ x₀.ofLp)).re -
        (star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re| ≤ (1 / 2) * ‖W‖ := by
      have hre : |(star x₀.ofLp ⬝ᵥ (W *ᵥ x₀.ofLp)).re - (star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re| ≤
          ‖star x₀.ofLp ⬝ᵥ (W *ᵥ x₀.ofLp) - star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)‖ := by
        simpa [Complex.sub_re] using
          Complex.abs_re_le_norm (star x₀.ofLp ⬝ᵥ (W *ᵥ x₀.ofLp) - star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp))
      have h1 := hquad_bound W (x₀ - y) x₀
      have h2 := hquad_bound W y (x₀ - y)
      have hW_nn : 0 ≤ ‖W‖ := norm_nonneg W
      have hy1 : ‖y‖ ≤ 1 := h𝒩_norm y hy
      calc |(star x₀.ofLp ⬝ᵥ (W *ᵥ x₀.ofLp)).re - (star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re|
          ≤ ‖star (x₀ - y).ofLp ⬝ᵥ (W *ᵥ x₀.ofLp) + star y.ofLp ⬝ᵥ (W *ᵥ (x₀ - y).ofLp)‖ := by
            rwa [← hdiff_id]
        _ ≤ ‖star (x₀ - y).ofLp ⬝ᵥ (W *ᵥ x₀.ofLp)‖ + ‖star y.ofLp ⬝ᵥ (W *ᵥ (x₀ - y).ofLp)‖ :=
            norm_add_le _ _
        _ ≤ ‖x₀ - y‖ * ‖W‖ * ‖x₀‖ + ‖y‖ * ‖W‖ * ‖x₀ - y‖ := add_le_add h1 h2
        _ ≤ (1 / 4) * ‖W‖ * 1 + 1 * ‖W‖ * (1 / 4) := by
            rw [hx₀]; gcongr
        _ = (1 / 2) * ‖W‖ := by ring
    have htri : |(star x₀.ofLp ⬝ᵥ (W *ᵥ x₀.ofLp)).re| -
        |(star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re| ≤
        |(star x₀.ofLp ⬝ᵥ (W *ᵥ x₀.ofLp)).re - (star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re| :=
      abs_sub_abs_le_abs_sub _ _
    linarith
  have hae : {W : Matrix (Fin n) (Fin n) ℂ | t < ‖W‖} ≤ᵐ[μ]
      (⋃ y ∈ 𝒩, {W : Matrix (Fin n) (Fin n) ℂ | t / 2 ≤ |(star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re|} :
        Set (Matrix (Fin n) (Fin n) ℂ)) := by
    filter_upwards [ae_isHermitian_properComplexWignerMeasure n σ] with W hW
    change t < ‖W‖ → W ∈ ⋃ y ∈ 𝒩, {W | t / 2 ≤ |(star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re|}
    intro htW
    obtain ⟨y, hy, hbound⟩ := hnet_cover W hW htW
    exact Set.mem_biUnion hy hbound
  have hmono : μ.real {W | t < ‖W‖} ≤
      μ.real (⋃ y ∈ 𝒩, {W | t / 2 ≤ |(star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re|}) := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae)
  have hunion : μ.real (⋃ y ∈ 𝒩, {W | t / 2 ≤ |(star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re|}) ≤
      ∑ y ∈ 𝒩, μ.real {W | t / 2 ≤ |(star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re|} :=
    measureReal_biUnion_finset_le 𝒩 _
  have hsum_le : ∑ y ∈ 𝒩, μ.real {W | t / 2 ≤ |(star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re|} ≤
      (𝒩.card : ℝ) * (2 * Real.exp (-t ^ 2 / (8 * σ ^ 2))) := by
    calc ∑ y ∈ 𝒩, μ.real {W | t / 2 ≤ |(star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re|}
        ≤ ∑ _y ∈ 𝒩, (2 * Real.exp (-t ^ 2 / (8 * σ ^ 2))) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have h := measureReal_properComplexWignerMeasure_quadForm_abs_ge_le
            hσ (by positivity : 0 ≤ t / 2) (h𝒩_norm y hy)
          have harg : -(t / 2) ^ 2 / (2 * σ ^ 2) = -t ^ 2 / (8 * σ ^ 2) := by
            field_simp [hσ.ne']; ring
          simpa only [harg] using h
      _ = (𝒩.card : ℝ) * (2 * Real.exp (-t ^ 2 / (8 * σ ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc μ.real {W | t < ‖W‖}
      ≤ (𝒩.card : ℝ) * (2 * Real.exp (-t ^ 2 / (8 * σ ^ 2))) :=
        hmono.trans (hunion.trans hsum_le)
    _ ≤ (9 : ℝ) ^ (2 * n) * (2 * Real.exp (-t ^ 2 / (8 * σ ^ 2))) := by
        gcongr
    _ = 2 * (9 : ℝ) ^ (2 * n) * Real.exp (-t ^ 2 / (8 * σ ^ 2)) := by ring

/-- High-probability operator-norm bound at threshold $12\sigma\sqrt{n}$ for
`properComplexWignerMeasure n σ` when $n \ge 16$. -/
theorem measureReal_properComplexWignerMeasure_opNorm_gt_twelve_le {n : ℕ} (hn : 16 ≤ n)
    {σ : ℝ} (hσ : 0 < σ) :
    (properComplexWignerMeasure n σ).real {W | 12 * σ * Real.sqrt n < ‖W‖} ≤
      2 / (n : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have ht : 0 ≤ 12 * σ * Real.sqrt n := by positivity
  have htail := measureReal_properComplexWignerMeasure_opNorm_gt_le hn1 hσ ht
  have hexp_arg : -(12 * σ * Real.sqrt n) ^ 2 / (8 * σ ^ 2) = -18 * (n : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [hσ.ne']
    ring
  have h81 : (9 : ℝ) ^ (2 * n) ≤ Real.exp (7 * (n : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h81_le : (81 : ℝ) ≤ Real.exp 7 := by
      calc (81 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := by gcongr
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    calc (9 : ℝ) ^ (2 * n) = ((9 : ℝ) ^ 2) ^ n := by rw [pow_mul]
      _ = (81 : ℝ) ^ n := by norm_num
      _ ≤ (Real.exp 7) ^ n := by gcongr
      _ = Real.exp (7 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hprod : (9 : ℝ) ^ (2 * n) * Real.exp (-18 * (n : ℝ)) ≤ (Real.exp (11 * (n : ℝ)))⁻¹ := by
    calc (9 : ℝ) ^ (2 * n) * Real.exp (-18 * (n : ℝ))
        ≤ Real.exp (7 * (n : ℝ)) * Real.exp (-18 * (n : ℝ)) := by gcongr
      _ = Real.exp (-(11 * (n : ℝ))) := by rw [← Real.exp_add]; ring_nf
      _ = (Real.exp (11 * (n : ℝ)))⁻¹ := Real.exp_neg _
  have hn2_le : (n : ℝ) ^ 2 ≤ Real.exp (11 * (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 11 * (n : ℝ)) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  calc (properComplexWignerMeasure n σ).real {W | 12 * σ * Real.sqrt n < ‖W‖}
      ≤ 2 * (9 : ℝ) ^ (2 * n) * Real.exp (-(12 * σ * Real.sqrt n) ^ 2 / (8 * σ ^ 2)) := htail
    _ = 2 * ((9 : ℝ) ^ (2 * n) * Real.exp (-18 * (n : ℝ))) := by rw [hexp_arg]; ring
    _ ≤ 2 * (Real.exp (11 * (n : ℝ)))⁻¹ := by gcongr
    _ ≤ 2 * ((n : ℝ) ^ 2)⁻¹ := by gcongr
    _ = 2 / (n : ℝ) ^ 2 := by rw [div_eq_mul_inv]

end PaperLib.Optimization

end
