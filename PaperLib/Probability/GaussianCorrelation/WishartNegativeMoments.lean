module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Wishart.Nonsingular
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Wishart.Bartlett
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Diagonal

/-!
# Negative-Moment Integrability for Diagonal Entries of Nonsingular Wishart Matrices

This module proves almost-sure positivity and sharp joint negative-moment integrability for the
half-diagonal entries `(W j j / 2) ^ (-k j)` of a nonsingular Wishart random matrix `W`
distributed according to `TauCeti.Probability.nonsingularWishartMeasure n A` for real degree
`n > d - 1` and positive-definite scale `A`.

## Main results

* `ProbabilityTheory.ae_pos_half_diag_nonsingularWishartMeasure` — every half-diagonal entry
  `W j j / 2` is almost surely positive.
* `ProbabilityTheory.iIndepFun_diag_nonsingularWishartMeasure_one` — at the identity scale `1`,
  the diagonal entries `W j j` are mutually independent.
* `ProbabilityTheory.integrable_prod_half_diag_rpow_neg_nonsingularWishartMeasure` — the product
  `∏ j, (W j j / 2) ^ (-k j)` is integrable whenever `0 < k j ∧ k j < n / 2` for every `j`.
* `ProbabilityTheory.integrable_prod_half_diag_rpow_neg_hasLaw_nonsingularWishartMeasure` — the
  `HasLaw` form of the integrability result.
* `ProbabilityTheory.nonsingularWishartMeasure_half_diag_rpow_neg_witness` — a non-degenerate
  witness in dimension `2` with non-integer degree `5 / 2`, correlated scale matrix, and `k ≡ 1`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace ProbabilityTheory

/-! ### Almost-sure positivity of half-diagonal entries -/

/-- Each half-diagonal entry `(W : Matrix (Fin d) (Fin d) ℝ) j j / 2` of a nonsingular Wishart
random matrix is almost surely positive. -/
theorem ae_pos_half_diag_nonsingularWishartMeasure {d : ℕ} (n : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    ∀ᵐ W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)
      ∂(TauCeti.Probability.nonsingularWishartMeasure n A),
      0 < (W : Matrix (Fin d) (Fin d) ℝ) j j / 2 := by
  filter_upwards [TauCeti.Probability.ae_posDef_nonsingularWishartMeasure n A] with W hW
  exact half_pos (hW.diag_pos (i := j))

/-! ### Independence of diagonal entries at identity scale -/

private lemma lowerTriangleGram_diag_eq_sum_fiber {d : ℕ} (x : TauCeti.lowerTriangle d → ℝ)
    (j : Fin d) :
    (TauCeti.lowerTriangleGram d x : Matrix (Fin d) (Fin d) ℝ) j j =
      ∑ ij : {ij : TauCeti.lowerTriangle d // ij.1.1 = j}, x ij.1 ^ 2 := by
  rw [TauCeti.coe_lowerTriangleGram, Matrix.mul_apply]
  have hterm : ∀ l : Fin d,
      TauCeti.lowerTriangleMatrix d x j l * (TauCeti.lowerTriangleMatrix d x)ᵀ l j =
        if h : l ≤ j then x ⟨(j, l), h⟩ ^ 2 else 0 := by
    intro l
    rw [Matrix.transpose_apply]
    split_ifs with h
    · rw [TauCeti.lowerTriangleMatrix_apply_of_le x h, sq]
    · rw [TauCeti.lowerTriangleMatrix_apply_of_lt x (not_le.mp h), mul_zero]
  simp_rw [hterm]
  let e : {ij : TauCeti.lowerTriangle d // ij.1.1 = j} ≃ {l : Fin d // l ≤ j} :=
    { toFun := fun ij ↦ ⟨ij.1.1.2, le_trans ij.1.2 ij.2.le⟩
      invFun := fun l ↦ ⟨⟨(j, l.1), l.2⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨r, c⟩, hrc⟩, rfl⟩
        rfl
      right_inv := by
        rintro ⟨l, hl⟩
        rfl }
  symm
  calc
    ∑ ij : {ij : TauCeti.lowerTriangle d // ij.1.1 = j}, x ij.1 ^ 2
      = ∑ l : {l : Fin d // l ≤ j}, x ⟨(j, l.1), l.2⟩ ^ 2 := by
          refine Fintype.sum_equiv e _ (fun l ↦ x ⟨(j, l.1), l.2⟩ ^ 2) ?_
          rintro ⟨⟨⟨r, c⟩, hrc⟩, rfl⟩
          rfl
    _ = ∑ l ∈ Finset.univ.filter (fun l : Fin d ↦ l ≤ j),
          (if h : l ≤ j then x ⟨(j, l), h⟩ ^ 2 else 0) := by
          rw [Finset.sum_subtype (p := fun l : Fin d ↦ l ≤ j)
            (Finset.univ.filter (fun l : Fin d ↦ l ≤ j)) (fun l ↦ by simp)
            (fun l ↦ if h : l ≤ j then x ⟨(j, l), h⟩ ^ 2 else 0)]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs with h'
          · rfl
          · exact absurd l.2 h'
    _ = ∑ l : Fin d, if h : l ≤ j then x ⟨(j, l), h⟩ ^ 2 else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases h : l ≤ j <;> simp [h]

/-- At the identity scale `1`, the diagonal entries of a nonsingular Wishart random matrix are
mutually independent. -/
theorem iIndepFun_diag_nonsingularWishartMeasure_one {d : ℕ} {n : ℝ} (hn : (d : ℝ) - 1 < n) :
    iIndepFun
      (fun (j : Fin d) (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) ↦
        (W : Matrix (Fin d) (Fin d) ℝ) j j)
      (TauCeti.Probability.nonsingularWishartMeasure n (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let μ₁ := TauCeti.Probability.nonsingularWishartMeasure n (1 : Matrix (Fin d) (Fin d) ℝ)
  have _ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn
  have hmeas : ∀ j : Fin d, Measurable
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (W : Matrix (Fin d) (Fin d) ℝ) j j) := fun j ↦
    (continuous_subtype_val.matrix_elem j j).measurable
  rw [iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hmeas j).aemeasurable]
  have _ : ∀ ij : TauCeti.lowerTriangle d,
      IsProbabilityMeasure (TauCeti.Probability.bartlettCoordinateMeasure n ij) :=
    TauCeti.Probability.isProbabilityMeasure_bartlettCoordinateMeasure hn
  let g (j : Fin d) (y : {ij : TauCeti.lowerTriangle d // ij.1.1 = j} → ℝ) : ℝ :=
    ∑ ij, y ij ^ 2
  let ν (j : Fin d) : Measure ℝ :=
    (Measure.pi fun ij : {ij : TauCeti.lowerTriangle d // ij.1.1 = j} ↦
      TauCeti.Probability.bartlettCoordinateMeasure n ij.1).map (g j)
  have _ : ∀ j : Fin d, IsProbabilityMeasure (ν j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hmp : MeasurePreserving
      (fun (x : TauCeti.lowerTriangle d → ℝ) (j : Fin d) ↦ g j (fun ij ↦ x ij.1))
      (Measure.pi (TauCeti.Probability.bartlettCoordinateMeasure (p := d) n))
      (Measure.pi ν) :=
    TauCeti.measurePreserving_pi_fiberwise (fun ij : TauCeti.lowerTriangle d ↦ ij.1.1)
      (TauCeti.Probability.bartlettCoordinateMeasure n) ν
      (fun j ↦ ⟨by fun_prop, rfl⟩)
  have hpi : μ₁.map (fun (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) (j : Fin d) ↦
      (W : Matrix (Fin d) (Fin d) ℝ) j j) = Measure.pi ν := by
    have hW1 : μ₁ = (Measure.pi (TauCeti.Probability.bartlettCoordinateMeasure (p := d) n)).map
        (TauCeti.lowerTriangleGram d) :=
      TauCeti.Probability.nonsingularWishartMeasure_one_eq_map_lowerTriangleGram hn
    rw [hW1, Measure.map_map (measurable_pi_iff.mpr hmeas) (TauCeti.measurable_lowerTriangleGram d)]
    have hcomp :
        (fun (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) (j : Fin d) ↦
            (W : Matrix (Fin d) (Fin d) ℝ) j j) ∘ TauCeti.lowerTriangleGram d =
          fun x j ↦ g j (fun ij ↦ x ij.1) := by
      funext x j
      exact lowerTriangleGram_diag_eq_sum_fiber x j
    rw [hcomp, hmp.map_eq]
  rw [hpi]
  congr 1
  funext j
  rw [← (measurePreserving_eval ν j).map_eq, ← hpi,
    Measure.map_map (measurable_pi_apply j) (measurable_pi_iff.mpr hmeas)]
  rfl

/-! ### Identity-scale negative-moment integrability -/

private lemma integrable_prod_half_diag_rpow_neg_one {d : ℕ} (hd : 0 < d) {n : ℝ}
    (hn : (d : ℝ) - 1 < n) {k : Fin d → ℝ} (hk : ∀ j, 0 < k j ∧ k j < n / 2) :
    Integrable
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        ∏ j : Fin d, ((W : Matrix (Fin d) (Fin d) ℝ) j j / 2) ^ (-k j))
      (TauCeti.Probability.nonsingularWishartMeasure n (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : 0 < n := by linarith
  let μ₁ := TauCeti.Probability.nonsingularWishartMeasure n (1 : Matrix (Fin d) (Fin d) ℝ)
  have hmeas_diag : ∀ j : Fin d, Measurable
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (W : Matrix (Fin d) (Fin d) ℝ) j j) := fun j ↦
    (continuous_subtype_val.matrix_elem j j).measurable
  let f (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : ℝ :=
    ∏ j : Fin d, ((W : Matrix (Fin d) (Fin d) ℝ) j j / 2) ^ (-k j)
  have hf_meas : Measurable f := by
    refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
    exact ((hmeas_diag j).div_const 2).pow_const (-k j)
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  let X (j : Fin d) (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : ℝ≥0∞ :=
    ENNReal.ofReal (((W : Matrix (Fin d) (Fin d) ℝ) j j / 2) ^ (-k j))
  have hX_meas : ∀ j : Fin d, Measurable (X j) := fun j ↦
    (((hmeas_diag j).div_const 2).pow_const (-k j)).ennreal_ofReal
  have hX_indep : iIndepFun X μ₁ :=
    (iIndepFun_diag_nonsingularWishartMeasure_one hn).comp
      (fun j x ↦ ENNReal.ofReal ((x / 2) ^ (-k j)))
      (fun j ↦ ((measurable_id.div_const 2).pow_const (-k j)).ennreal_ofReal)
  have hae_pos : ∀ᵐ W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ∂μ₁,
      ∀ j : Fin d, 0 < (W : Matrix (Fin d) (Fin d) ℝ) j j / 2 :=
    ae_all_iff.mpr fun j ↦
      ae_pos_half_diag_nonsingularWishartMeasure n (1 : Matrix (Fin d) (Fin d) ℝ) j
  have hae_enorm : (fun W ↦ ‖f W‖ₑ) =ᵐ[μ₁] fun W ↦ ∏ j : Fin d, X j W := by
    filter_upwards [hae_pos] with W hW
    have hnonneg : ∀ j : Fin d, 0 ≤ ((W : Matrix (Fin d) (Fin d) ℝ) j j / 2) ^ (-k j) :=
      fun j ↦ (Real.rpow_pos_of_pos (hW j) (-k j)).le
    have hprod_nn : 0 ≤ f W := Finset.prod_nonneg fun j _ ↦ hnonneg j
    rw [Real.eNorm_of_nonneg hprod_nn,
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hnonneg j]
  rw [HasFiniteIntegral, lintegral_congr_ae hae_enorm,
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hX_indep hX_meas]
  refine ENNReal.prod_lt_top fun j _ ↦ ?_
  have hmap : μ₁.map (fun (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) ↦
      (W : Matrix (Fin d) (Fin d) ℝ) j j) = TauCeti.Probability.chiSquaredMeasure n := by
    rw [TauCeti.Probability.map_coe_apply_nonsingularWishartMeasure Matrix.PosDef.one hn j]
    simp
  have hint_chi : Integrable (fun x : ℝ ↦ (x / 2) ^ (-k j))
      (TauCeti.Probability.chiSquaredMeasure n) := by
    have hbase : Integrable (fun x : ℝ ↦ x ^ (-k j))
        (TauCeti.Probability.chiSquaredMeasure n) :=
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hn0 (-k j)).mpr (by
        linarith [(hk j).2])
    have hscaled : Integrable (fun x : ℝ ↦ (2⁻¹ : ℝ) ^ (-k j) * x ^ (-k j))
        (TauCeti.Probability.chiSquaredMeasure n) := hbase.const_mul _
    refine hscaled.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hn0] with x hx
    rw [div_eq_mul_inv, mul_comm x 2⁻¹, Real.mul_rpow (by positivity) hx.le]
  have hfin_chi : ∫⁻ x : ℝ, ENNReal.ofReal ((x / 2) ^ (-k j))
      ∂(TauCeti.Probability.chiSquaredMeasure n) < ⊤ := by
    have hae_x : (fun x : ℝ ↦ ENNReal.ofReal ((x / 2) ^ (-k j))) =ᵐ[
        TauCeti.Probability.chiSquaredMeasure n] fun x : ℝ ↦ ‖(x / 2) ^ (-k j)‖ₑ := by
      filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hn0] with x hx
      rw [Real.eNorm_of_nonneg (Real.rpow_pos_of_pos (half_pos hx) (-k j)).le]
    rw [lintegral_congr_ae hae_x]
    exact hint_chi.hasFiniteIntegral
  have hlin_eq : ∫⁻ W, X j W ∂μ₁ =
      ∫⁻ x : ℝ, ENNReal.ofReal ((x / 2) ^ (-k j))
        ∂(TauCeti.Probability.chiSquaredMeasure n) := by
    rw [← hmap, lintegral_map
      (f := fun x : ℝ ↦ ENNReal.ofReal ((x / 2) ^ (-k j)))
      (((measurable_id.div_const 2).pow_const (-k j)).ennreal_ofReal) (hmeas_diag j)]
  rw [hlin_eq]
  exact hfin_chi

/-! ### Scalar-scale pushforward and general-scale density domination -/

private lemma integrable_prod_half_diag_rpow_neg_smul_one {d : ℕ} (hd : 0 < d) {n : ℝ}
    (hn : (d : ℝ) - 1 < n) {M : ℝ} (hM : 0 < M) {k : Fin d → ℝ}
    (hk : ∀ j, 0 < k j ∧ k j < n / 2) :
    Integrable
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        ∏ j : Fin d, ((W : Matrix (Fin d) (Fin d) ℝ) j j / 2) ^ (-k j))
      (TauCeti.Probability.nonsingularWishartMeasure n (M • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  let C : Matrix (Fin d) (Fin d) ℝ := Real.sqrt M • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hsqrt : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hdet : C.det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hsqrt.ne'
  have hscale : C * (1 : Matrix (Fin d) (Fin d) ℝ) * Cᵀ =
      M • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp only [C, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hM.le]
  have hmap :=
    TauCeti.Probability.map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero
      n (1 : Matrix (Fin d) (Fin d) ℝ) hdet
  rw [hscale] at hmap
  rw [← hmap]
  let T := Matrix.symmetricCongruenceLinearMap C
  have hT_meas : Measurable T := T.continuous_of_finiteDimensional.measurable
  let f (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : ℝ :=
    ∏ j : Fin d, ((W : Matrix (Fin d) (Fin d) ℝ) j j / 2) ^ (-k j)
  have hf_meas : AEStronglyMeasurable f
      ((TauCeti.Probability.nonsingularWishartMeasure n (1 : Matrix (Fin d) (Fin d) ℝ)).map T) := by
    refine (Finset.measurable_prod Finset.univ fun j _ ↦ ?_).aestronglyMeasurable
    exact (((continuous_subtype_val.matrix_elem j j).measurable).div_const 2).pow_const (-k j)
  rw [integrable_map_measure hf_meas hT_meas.aemeasurable]
  have hbase := integrable_prod_half_diag_rpow_neg_one hd hn hk
  have hscaled : Integrable
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (∏ j : Fin d, M ^ (-k j)) * f W)
      (TauCeti.Probability.nonsingularWishartMeasure n (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    hbase.const_mul _
  refine hscaled.congr ?_
  filter_upwards [TauCeti.Probability.ae_posDef_nonsingularWishartMeasure n
      (1 : Matrix (Fin d) (Fin d) ℝ)] with W hW
  have hTW : ∀ j : Fin d,
      ((T W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ) j j = M * (W : Matrix (Fin d) (Fin d) ℝ) j j := by
    intro j
    rw [Matrix.coe_symmetricCongruenceLinearMap_apply]
    simp only [C, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt hM.le]
  simp only [Function.comp_apply, f, hTW]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hdiag_pos : 0 < (W : Matrix (Fin d) (Fin d) ℝ) j j / 2 := half_pos (hW.diag_pos (i := j))
  rw [mul_div_assoc, Real.mul_rpow hM.le hdiag_pos.le]

private lemma trace_mul_nonneg_of_posSemidef {d : ℕ} {P W : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) (hW : W.PosSemidef) : 0 ≤ (P * W).trace := by
  simpa only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using
    hP.trace_transpose_mul_mul_mul_nonneg hW 1

private lemma exists_pos_smul_one_le_inv {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (A⁻¹ - c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  have hinv : A⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let c : ℝ := Finset.univ.inf' hne hinv.1.eigenvalues
  have hc_pos : 0 < c := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hinv.eigenvalues_pos i
  refine ⟨c, hc_pos, ?_⟩
  have hc_le : ∀ i : Fin d, c ≤ hinv.1.eigenvalues i := fun i ↦
    Finset.inf'_le _ (Finset.mem_univ i)
  have hdiag : (Matrix.diagonal fun i : Fin d ↦ hinv.1.eigenvalues i - c).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (hc_le i)
  have hconj :
      Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hinv.1.eigenvectorUnitary
        (Matrix.diagonal fun i : Fin d ↦ hinv.1.eigenvalues i - c) =
      A⁻¹ - c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hsplit : (Matrix.diagonal fun i : Fin d ↦ hinv.1.eigenvalues i - c) =
        Matrix.diagonal (RCLike.ofReal ∘ hinv.1.eigenvalues) -
          c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hsplit, map_sub, map_smul, map_one, ← hinv.1.spectral_theorem]
  rw [← hconj, Unitary.conjStarAlgAut_apply]
  have hu : IsUnit (hinv.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) :=
    Unitary.isUnit_coe
  exact Matrix.IsUnit.posSemidef_star_right_conjugate_iff hu |>.mpr hdiag

private lemma nonsingularWishartPDF_le_smul_one {d : ℕ} (hd : 0 < d) {n : ℝ}
    (hn : (d : ℝ) - 1 < n) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∃ M : ℝ, 0 < M ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
        TauCeti.Probability.nonsingularWishartPDF n A W ≤
          ENNReal.ofReal K *
            TauCeti.Probability.nonsingularWishartPDF n (M • (1 : Matrix (Fin d) (Fin d) ℝ)) W := by
  obtain ⟨c, hc_pos, hc_psd⟩ := exists_pos_smul_one_le_inv hd hA
  let M : ℝ := c⁻¹
  have hM_pos : 0 < M := inv_pos.mpr hc_pos
  have hM_pd : (M • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hM_pos
  have hM_inv : (M • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hc_pos.ne', one_smul]
  let K : ℝ := (M • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (n / 2) / A.det ^ (n / 2)
  have hK_nn : 0 ≤ K :=
    div_nonneg (Real.rpow_pos_of_pos hM_pd.det_pos _).le (Real.rpow_pos_of_pos hA.det_pos _).le
  refine ⟨M, hM_pos, K, hK_nn, fun W ↦ ?_⟩
  by_cases hW : (W : Matrix (Fin d) (Fin d) ℝ).PosDef
  · have htr_sub : 0 ≤ ((A⁻¹ - c • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        (W : Matrix (Fin d) (Fin d) ℝ)).trace :=
      trace_mul_nonneg_of_posSemidef hc_psd hW.posSemidef
    have htr_le : ((M • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
        (W : Matrix (Fin d) (Fin d) ℝ)).trace ≤
        (A⁻¹ * (W : Matrix (Fin d) (Fin d) ℝ)).trace := by
      rw [hM_inv]
      rw [Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at htr_sub
      exact htr_sub
    have hexp_le :
        Real.exp (-(A⁻¹ * (W : Matrix (Fin d) (Fin d) ℝ)).trace / 2) ≤
          Real.exp (-((M • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
            (W : Matrix (Fin d) (Fin d) ℝ)).trace / 2) := by
      apply Real.exp_le_exp.mpr
      linarith
    rw [TauCeti.Probability.nonsingularWishartPDF_of_posDef n A hW,
      TauCeti.Probability.nonsingularWishartPDF_of_posDef n (M • 1) hW,
      ← ENNReal.ofReal_mul hK_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hn0 : 0 < n := by linarith
    have hΓ : 0 < TauCeti.multivariateGamma d (n / 2) :=
      TauCeti.multivariateGamma_pos (by linarith)
    have hdet_W : 0 ≤ (W : Matrix (Fin d) (Fin d) ℝ).det ^ ((n - (d : ℝ) - 1) / 2) :=
      (Real.rpow_pos_of_pos hW.det_pos _).le
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (n * (d : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
    have hdetA : (0 : ℝ) < A.det ^ (n / 2) := Real.rpow_pos_of_pos hA.det_pos _
    have hdetM : (0 : ℝ) < (M • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (n / 2) :=
      Real.rpow_pos_of_pos hM_pd.det_pos _
    calc
      (W : Matrix (Fin d) (Fin d) ℝ).det ^ ((n - (d : ℝ) - 1) / 2) *
          Real.exp (-(A⁻¹ * (W : Matrix (Fin d) (Fin d) ℝ)).trace / 2) /
          ((2 : ℝ) ^ (n * (d : ℝ) / 2) * A.det ^ (n / 2) *
            TauCeti.multivariateGamma d (n / 2))
        ≤ (W : Matrix (Fin d) (Fin d) ℝ).det ^ ((n - (d : ℝ) - 1) / 2) *
            Real.exp (-((M • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
              (W : Matrix (Fin d) (Fin d) ℝ)).trace / 2) /
            ((2 : ℝ) ^ (n * (d : ℝ) / 2) * A.det ^ (n / 2) *
              TauCeti.multivariateGamma d (n / 2)) := by
          gcongr
      _ = K * ((W : Matrix (Fin d) (Fin d) ℝ).det ^ ((n - (d : ℝ) - 1) / 2) *
            Real.exp (-((M • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
              (W : Matrix (Fin d) (Fin d) ℝ)).trace / 2) /
            ((2 : ℝ) ^ (n * (d : ℝ) / 2) *
              (M • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (n / 2) *
              TauCeti.multivariateGamma d (n / 2))) := by
          dsimp [K]
          field_simp
  · rw [TauCeti.Probability.nonsingularWishartPDF_of_not_posDef n A hW,
      TauCeti.Probability.nonsingularWishartPDF_of_not_posDef n (M • 1) hW, mul_zero]

/-! ### Main joint negative-moment integrability theorems -/

/-- **Sharp joint negative-moment integrability for Wishart diagonal entries.** For a nonsingular
Wishart random matrix `W` of degree `n > d - 1` and positive-definite scale `A`, the product
`∏ j, (W j j / 2) ^ (-k j)` is integrable whenever `0 < k j < n / 2` for every `j`. -/
theorem integrable_prod_half_diag_rpow_neg_nonsingularWishartMeasure {d : ℕ} {n : ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hn : (d : ℝ) - 1 < n) {k : Fin d → ℝ}
    (hk : ∀ j, 0 < k j ∧ k j < n / 2) :
    Integrable
      (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        ∏ j : Fin d, ((W : Matrix (Fin d) (Fin d) ℝ) j j / 2) ^ (-k j))
      (TauCeti.Probability.nonsingularWishartMeasure n A) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have _ := TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure hA hn
    simp
  · obtain ⟨M, hM_pos, K, _, hdom⟩ := nonsingularWishartPDF_le_smul_one hd hn hA
    have hM_pd : (M • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      Matrix.PosDef.smul Matrix.PosDef.one hM_pos
    let f (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : ℝ :=
      ∏ j : Fin d, ((W : Matrix (Fin d) (Fin d) ℝ) j j / 2) ^ (-k j)
    have hf_meas : Measurable f := by
      refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
      exact (((continuous_subtype_val.matrix_elem j j).measurable).div_const 2).pow_const (-k j)
    have hM_int : Integrable f
        (TauCeti.Probability.nonsingularWishartMeasure n
          (M • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      integrable_prod_half_diag_rpow_neg_smul_one hd hn hM_pos hk
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, TauCeti.Probability.nonsingularWishartMeasure_of_posDef hA hn,
      lintegral_withDensity_eq_lintegral_mul₀
        (TauCeti.Probability.measurable_nonsingularWishartPDF n A).aemeasurable
        hf_meas.eNorm.aemeasurable]
    have hle :
        (∫⁻ W, TauCeti.Probability.nonsingularWishartPDF n A W * ‖f W‖ₑ
          ∂TauCeti.symmetricLebesgue d) ≤
        ENNReal.ofReal K *
          (∫⁻ W, TauCeti.Probability.nonsingularWishartPDF n
            (M • (1 : Matrix (Fin d) (Fin d) ℝ)) W * ‖f W‖ₑ
            ∂TauCeti.symmetricLebesgue d) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun W ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (hdom W) ‖f W‖ₑ
    refine lt_of_le_of_lt hle ?_
    have hM_fin :
        (∫⁻ W, TauCeti.Probability.nonsingularWishartPDF n
          (M • (1 : Matrix (Fin d) (Fin d) ℝ)) W * ‖f W‖ₑ
          ∂TauCeti.symmetricLebesgue d) < ⊤ := by
      have h_eq :
          (∫⁻ W, TauCeti.Probability.nonsingularWishartPDF n
            (M • (1 : Matrix (Fin d) (Fin d) ℝ)) W * ‖f W‖ₑ
            ∂TauCeti.symmetricLebesgue d) =
          ∫⁻ W, ‖f W‖ₑ ∂(TauCeti.Probability.nonsingularWishartMeasure n
            (M • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
        rw [TauCeti.Probability.nonsingularWishartMeasure_of_posDef hM_pd hn,
          lintegral_withDensity_eq_lintegral_mul₀
            (TauCeti.Probability.measurable_nonsingularWishartPDF n (M • 1)).aemeasurable
            hf_meas.eNorm.aemeasurable]
        rfl
      rw [h_eq]
      exact hM_int.hasFiniteIntegral
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_fin

/-- `HasLaw` version of
`ProbabilityTheory.integrable_prod_half_diag_rpow_neg_nonsingularWishartMeasure`. -/
theorem integrable_prod_half_diag_rpow_neg_hasLaw_nonsingularWishartMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {n : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    (hW : HasLaw W (TauCeti.Probability.nonsingularWishartMeasure n A) P)
    (hA : A.PosDef) (hn : (d : ℝ) - 1 < n) {k : Fin d → ℝ}
    (hk : ∀ j, 0 < k j ∧ k j < n / 2) :
    Integrable
      (fun ω ↦ ∏ j : Fin d, ((W ω : Matrix (Fin d) (Fin d) ℝ) j j / 2) ^ (-k j)) P :=
  hW.integrable_fun_comp
    (integrable_prod_half_diag_rpow_neg_nonsingularWishartMeasure hA hn hk)

/-! ### Non-degenerate witness -/

/-- Non-degenerate witness for joint negative-moment integrability of nonsingular Wishart diagonal
entries: `d = 2`, non-integer degree `n = 5 / 2`, correlated scale matrix
`A = !![1, 1 / 2; 1 / 2, 1]`, and exponents `k = fun _ ↦ 1`. -/
theorem nonsingularWishartMeasure_half_diag_rpow_neg_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
    A.PosDef ∧ ((2 : ℝ) - 1 < 5 / 2) ∧
      Integrable
        (fun W : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          ∏ j : Fin 2, ((W : Matrix (Fin 2) (Fin 2) ℝ) j j / 2) ^ (-(1 : ℝ)))
        (TauCeti.Probability.nonsingularWishartMeasure (5 / 2) A) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
  have hHerm : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    have hquad : star x ⬝ᵥ A *ᵥ x = (x 0 + x 1 / 2) ^ 2 + 3 / 4 * (x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, A,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hquad]
    rcases hne with h0 | h1
    · by_cases h1' : x 1 = 0
      · simp only [h1', zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]
        exact sq_pos_of_ne_zero h0
      · positivity
    · positivity
  have hn : (2 : ℝ) - 1 < 5 / 2 := by norm_num
  have hk : ∀ j : Fin 2, 0 < (1 : ℝ) ∧ (1 : ℝ) < (5 / 2 : ℝ) / 2 := fun _ ↦ by norm_num
  exact ⟨hA, hn, integrable_prod_half_diag_rpow_neg_nonsingularWishartMeasure hA hn hk⟩

end ProbabilityTheory
