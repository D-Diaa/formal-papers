module

public import PaperLib.Analysis.Fourier.FejerRiesz.LaurentToeplitz
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Operator-Valued Wiener Algebra, Block Toeplitz Calculus, and Disk Taylor Series

Constructs the absolutely summable operator-valued Wiener algebra on `ℤ` and its associated
bilateral Laurent operators on `lp (fun _ : ℤ ↦ H) 2` and block Toeplitz operators on
`lp (fun _ : ℕ ↦ H) 2` over any complete complex Hilbert space `H : Type u`, together with
unit-circle Fourier coefficient extraction and holomorphic disk Taylor series.

## Main declarations

- `PaperLib.lp.wienerLaurentOp`, `PaperLib.lp.wienerLaurentOp_def`,
  `PaperLib.lp.norm_wienerLaurentOp_le`, `PaperLib.lp.inner_single_wienerLaurentOp_single`,
  `PaperLib.lp.adjoint_wienerLaurentOp`, `PaperLib.lp.star_wienerLaurentOp`: absolutely
  convergent bilateral Laurent series operators on `lp (fun _ : ℤ ↦ H) 2`.
- `PaperLib.lp.wienerToeplitzOp`, `PaperLib.lp.wienerToeplitzOp_def`,
  `PaperLib.lp.norm_wienerToeplitzOp_le`, `PaperLib.lp.inner_single_wienerToeplitzOp_single`,
  `PaperLib.lp.adjoint_wienerToeplitzOp`, `PaperLib.lp.star_wienerToeplitzOp`: block Toeplitz
  compressions on `lp (fun _ : ℕ ↦ H) 2`.
- `PaperLib.lp.wienerConv`, `PaperLib.lp.wienerConv_def`, `PaperLib.lp.summable_norm_wienerConv`,
  `PaperLib.lp.tsum_norm_wienerConv_le`, `PaperLib.lp.wienerLaurentOp_comp`,
  `PaperLib.lp.wienerLaurentOp_comp_vecHardyEmbedCLM_of_neg_eq_zero`,
  `PaperLib.lp.wienerToeplitzOp_comp_of_neg_eq_zero`,
  `PaperLib.lp.wienerToeplitzOp_comp_of_pos_eq_zero`: two-sided Cauchy convolution in the
  operator Wiener algebra, bilateral multiplicativity, Hardy subspace invariance, and analytic /
  co-analytic block Toeplitz multiplicativity.
- `PaperLib.lp.fourierCoeff_unitCircle_tsum`: unit-circle Fourier coefficient extraction for
  absolutely convergent Banach-space-valued Fourier series.
- `PaperLib.lp.diskTaylorSeq`, `PaperLib.lp.diskTaylorSeq_def`,
  `PaperLib.lp.summable_norm_diskTaylorSeq`, `PaperLib.lp.hasSum_diskTaylorSeq`,
  `PaperLib.lp.wienerConv_diskTaylorSeq`: Taylor coefficient sequences of holomorphic functions on
  open disks `Metric.ball 0 R` (`1 < R`) and compatibility with operator Wiener convolution.

## Implementation notes

All results are proved under standard Lean axioms without introducing additional axioms or
postulates.
-/

public section

universe u

open scoped InnerProduct InnerProductSpace ComplexOrder ENNReal NNReal Nat
open scoped PaperLib.AddGroupStarAlgebra LaurentPolynomial
open Complex MeasureTheory _root_.LaurentPolynomial PaperLib.LaurentPolynomial

namespace PaperLib.lp

section WienerOperators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem ext_clm_of_inner_single {ι : Type*} [DecidableEq ι]
    {A B : lp (fun _ : ι ↦ H) 2 →L[ℂ] lp (fun _ : ι ↦ H) 2}
    (h : ∀ i j : ι, ∀ v w : H,
      ⟪_root_.lp.single 2 i v, A (_root_.lp.single 2 j w)⟫_ℂ =
        ⟪_root_.lp.single 2 i v, B (_root_.lp.single 2 j w)⟫_ℂ) :
    A = B := by
  have hsingle (j : ι) (w : H) : A (_root_.lp.single 2 j w) = B (_root_.lp.single 2 j w) := by
    ext i
    refine ext_inner_left ℂ fun v ↦ ?_
    simpa [_root_.lp.inner_single_left] using h i j v w
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hhasSum := _root_.lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ
  exact (hhasSum.mapL A).unique ((hhasSum.mapL B).congr_fun fun j ↦ hsingle j (ξ j))

private theorem laurentSeqRep_C (A : H →L[ℂ] H) :
    laurentSeqRep (_root_.LaurentPolynomial.C A) = _root_.lp.ampliation ℤ 2 A := by
  refine ext_clm_of_inner_single fun i j v w ↦ ?_
  rw [inner_single_laurentSeqRep_single, _root_.lp.inner_single_left,
    _root_.lp.ampliation_apply_apply, _root_.lp.coeFn_single, _root_.LaurentPolynomial.C_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
    simp [hij, hsub]

private theorem norm_laurentSeqRep_T_le (k : ℤ) :
    ‖laurentSeqRep (_root_.LaurentPolynomial.T k : (H →L[ℂ] H)[T;T⁻¹])‖ ≤ 1 := by
  set U := laurentSeqRep (_root_.LaurentPolynomial.T k : (H →L[ℂ] H)[T;T⁻¹])
  have hstar : star U * U = 1 := by
    change star (laurentSeqRep (T k)) * laurentSeqRep (T k) = 1
    rw [← map_star, ← map_mul, star_T, ← _root_.LaurentPolynomial.T_add,
      neg_add_cancel, _root_.LaurentPolynomial.T_zero, map_one]
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, hstar]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg U]

private theorem norm_laurentSeqRep_single_le (k : ℤ) (A : H →L[ℂ] H) :
    ‖laurentSeqRep (.single k A)‖ ≤ ‖A‖ := by
  rw [_root_.LaurentPolynomial.single_eq_C_mul_T, map_mul, laurentSeqRep_C]
  calc
    ‖_root_.lp.ampliation ℤ 2 A *
        laurentSeqRep (_root_.LaurentPolynomial.T k : (H →L[ℂ] H)[T;T⁻¹])‖
      ≤ ‖_root_.lp.ampliation ℤ 2 A‖ *
          ‖laurentSeqRep (_root_.LaurentPolynomial.T k : (H →L[ℂ] H)[T;T⁻¹])‖ :=
        norm_mul_le _ _
    _ ≤ ‖A‖ * 1 := mul_le_mul (_root_.lp.norm_ampliation_le A) (norm_laurentSeqRep_T_le k)
        (norm_nonneg _) (norm_nonneg _)
    _ = ‖A‖ := mul_one _

private theorem summable_norm_laurentSeqRep_single {f : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) :
    Summable (fun k : ℤ ↦ ‖laurentSeqRep (.single k (f k))‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_laurentSeqRep_single_le k (f k)) hf

private theorem summable_laurentSeqRep_single {f : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) :
    Summable (fun k : ℤ ↦ laurentSeqRep (.single k (f k))) :=
  (summable_norm_laurentSeqRep_single hf).of_norm

private noncomputable def singleLaurentCLM (k : ℤ) :
    (H →L[ℂ] H) →L[ℂ] (lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ laurentSeqRep (.single k A)
      map_add' := fun A B ↦ by
        rw [_root_.AddMonoidAlgebra.single_add, map_add]
      map_smul' := fun c A ↦ by
        simp only [RingHom.id_apply]
        rw [← _root_.AddMonoidAlgebra.smul_single, map_smul] }
    1 (fun A ↦ by simpa [one_mul] using norm_laurentSeqRep_single_le k A)

omit [CompleteSpace H] in
private theorem norm_vecHardyEmbedCLM_le : ‖vecHardyEmbedCLM H‖ ≤ 1 := by
  rw [vecHardyEmbedCLM_def]
  exact (vecHardyEmbed H).norm_toContinuousLinearMap_le

private theorem norm_adjoint_vecHardyEmbedCLM_le : ‖(vecHardyEmbedCLM H)†‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact norm_vecHardyEmbedCLM_le

/-- Bilateral Laurent operator on `lp (fun _ : ℤ ↦ H) 2` associated to an operator-valued
Fourier coefficient sequence `f : ℤ → (H →L[ℂ] H)`, defined as the norm-convergent series
`∑' k : ℤ, PaperLib.LaurentPolynomial.laurentSeqRep (.single k (f k))`. -/
noncomputable def wienerLaurentOp (f : ℤ → (H →L[ℂ] H)) :
    lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2 :=
  ∑' k : ℤ, laurentSeqRep (.single k (f k))

/-- Definitional formula for `PaperLib.lp.wienerLaurentOp`. -/
theorem wienerLaurentOp_def (f : ℤ → (H →L[ℂ] H)) :
    wienerLaurentOp f = ∑' k : ℤ, laurentSeqRep (.single k (f k)) := by
  rfl

/-- The bilateral Laurent operator associated to the zero sequence is `0`. -/
@[simp] theorem wienerLaurentOp_zero :
    wienerLaurentOp (0 : ℤ → (H →L[ℂ] H)) = 0 := by
  rw [wienerLaurentOp_def]
  simp [_root_.AddMonoidAlgebra.single_zero]

/-- Block Toeplitz operator on `lp (fun _ : ℕ ↦ H) 2` associated to an operator-valued symbol
sequence `f : ℤ → (H →L[ℂ] H)`, defined as the Hardy compression
`(PaperLib.lp.vecHardyEmbedCLM H)† ∘L PaperLib.lp.wienerLaurentOp f ∘L`
`PaperLib.lp.vecHardyEmbedCLM H`. -/
noncomputable def wienerToeplitzOp (f : ℤ → (H →L[ℂ] H)) :
    lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2 :=
  (vecHardyEmbedCLM H)† ∘L wienerLaurentOp f ∘L vecHardyEmbedCLM H

/-- Definitional formula for `PaperLib.lp.wienerToeplitzOp`. -/
theorem wienerToeplitzOp_def (f : ℤ → (H →L[ℂ] H)) :
    wienerToeplitzOp f =
      (vecHardyEmbedCLM H)† ∘L wienerLaurentOp f ∘L vecHardyEmbedCLM H := by
  rfl

/-- The block Toeplitz operator associated to the zero sequence is `0`. -/
@[simp] theorem wienerToeplitzOp_zero :
    wienerToeplitzOp (0 : ℤ → (H →L[ℂ] H)) = 0 := by
  rw [wienerToeplitzOp_def, wienerLaurentOp_zero]
  simp

/-- Wiener-norm bound for bilateral Laurent operators:
`‖PaperLib.lp.wienerLaurentOp f‖ ≤ ∑' k : ℤ, ‖f k‖`. -/
theorem norm_wienerLaurentOp_le {f : ℤ → (H →L[ℂ] H)} (hf : Summable (fun k : ℤ ↦ ‖f k‖)) :
    ‖wienerLaurentOp f‖ ≤ ∑' k : ℤ, ‖f k‖ := by
  rw [wienerLaurentOp_def]
  have hnorm := summable_norm_laurentSeqRep_single hf
  calc
    ‖∑' k : ℤ, laurentSeqRep (.single k (f k))‖
      ≤ ∑' k : ℤ, ‖laurentSeqRep (.single k (f k))‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℤ, ‖f k‖ :=
        hnorm.tsum_le_tsum (fun k ↦ norm_laurentSeqRep_single_le k (f k)) hf

/-- Wiener-norm bound for block Toeplitz operators:
`‖PaperLib.lp.wienerToeplitzOp f‖ ≤ ∑' k : ℤ, ‖f k‖`. -/
theorem norm_wienerToeplitzOp_le {f : ℤ → (H →L[ℂ] H)} (hf : Summable (fun k : ℤ ↦ ‖f k‖)) :
    ‖wienerToeplitzOp f‖ ≤ ∑' k : ℤ, ‖f k‖ := by
  rw [wienerToeplitzOp_def]
  calc
    ‖(vecHardyEmbedCLM H)† ∘L wienerLaurentOp f ∘L vecHardyEmbedCLM H‖
      ≤ ‖(vecHardyEmbedCLM H)†‖ * ‖wienerLaurentOp f ∘L vecHardyEmbedCLM H‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖wienerLaurentOp f‖ * ‖vecHardyEmbedCLM H‖) :=
        mul_le_mul norm_adjoint_vecHardyEmbedCLM_le
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖wienerLaurentOp f‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left norm_vecHardyEmbedCLM_le (norm_nonneg _)) zero_le_one
    _ = ‖wienerLaurentOp f‖ := by ring
    _ ≤ ∑' k : ℤ, ‖f k‖ := norm_wienerLaurentOp_le hf

/-- Matrix entries of `PaperLib.lp.wienerLaurentOp f` on coordinate vectors in
`lp (fun _ : ℤ ↦ H) 2`. -/
theorem inner_single_wienerLaurentOp_single {f : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) (i j : ℤ) (v w : H) :
    ⟪_root_.lp.single 2 i v, wienerLaurentOp f (_root_.lp.single 2 j w)⟫_ℂ =
      ⟪v, f (i - j) w⟫_ℂ := by
  rw [wienerLaurentOp_def]
  let Φ : (lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2) →L[ℂ] ℂ :=
    (innerSL ℂ (_root_.lp.single 2 i v)).comp
      (ContinuousLinearMap.apply ℂ (lp (fun _ : ℤ ↦ H) 2) (_root_.lp.single 2 j w))
  have hmap := Φ.map_tsum (summable_laurentSeqRep_single hf)
  change Φ (∑' k : ℤ, laurentSeqRep (.single k (f k))) = _
  rw [hmap]
  have hterm : ∀ k : ℤ, Φ (laurentSeqRep (.single k (f k))) =
      if k = i - j then ⟪v, f (i - j) w⟫_ℂ else 0 := fun k ↦ by
    change ⟪_root_.lp.single 2 i v,
      laurentSeqRep (.single k (f k)) (_root_.lp.single 2 j w)⟫_ℂ = _
    rw [inner_single_laurentSeqRep_single, _root_.AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hk : k = i - j
    · subst hk; simp
    · simp [hk]
  simp_rw [hterm]
  rw [tsum_ite_eq]

/-- Block Toeplitz matrix entries of `PaperLib.lp.wienerToeplitzOp f` on coordinate vectors in
`lp (fun _ : ℕ ↦ H) 2`. -/
theorem inner_single_wienerToeplitzOp_single {f : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) (i j : ℕ) (v w : H) :
    ⟪_root_.lp.single 2 i v, wienerToeplitzOp f (_root_.lp.single 2 j w)⟫_ℂ =
      ⟪v, f ((i : ℤ) - (j : ℤ)) w⟫_ℂ := by
  rw [wienerToeplitzOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, vecHardyEmbedCLM_single,
    vecHardyEmbedCLM_single, inner_single_wienerLaurentOp_single hf]

private theorem summable_norm_adjoint_neg {f : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) :
    Summable (fun k : ℤ ↦ ‖(f (-k))†‖) := by
  have hneg : Summable (fun k : ℤ ↦ ‖f (-k)‖) := (Equiv.neg ℤ).summable_iff.mpr hf
  simpa [LinearIsometryEquiv.norm_map] using hneg

/-- Hilbert-space adjoint of a bilateral Wiener Laurent operator:
`(PaperLib.lp.wienerLaurentOp f)† = PaperLib.lp.wienerLaurentOp (fun k ↦ (f (-k))†)`. -/
theorem adjoint_wienerLaurentOp {f : ℤ → (H →L[ℂ] H)} (hf : Summable (fun k : ℤ ↦ ‖f k‖)) :
    (wienerLaurentOp f)† = wienerLaurentOp (fun k ↦ (f (-k))†) := by
  refine ext_clm_of_inner_single fun i j v w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  conv_lhs => rw [← inner_conj_symm]
  rw [inner_single_wienerLaurentOp_single hf, inner_conj_symm,
    ← ContinuousLinearMap.adjoint_inner_right,
    inner_single_wienerLaurentOp_single (summable_norm_adjoint_neg hf), neg_sub]

/-- Operator `⋆`-adjoint of a bilateral Wiener Laurent operator. -/
theorem star_wienerLaurentOp {f : ℤ → (H →L[ℂ] H)} (hf : Summable (fun k : ℤ ↦ ‖f k‖)) :
    star (wienerLaurentOp f) = wienerLaurentOp (fun k ↦ (f (-k))†) :=
  (ContinuousLinearMap.star_eq_adjoint _).trans (adjoint_wienerLaurentOp hf)

/-- Hilbert-space adjoint of a block Wiener Toeplitz operator:
`(PaperLib.lp.wienerToeplitzOp f)† = PaperLib.lp.wienerToeplitzOp (fun k ↦ (f (-k))†)`. -/
theorem adjoint_wienerToeplitzOp {f : ℤ → (H →L[ℂ] H)} (hf : Summable (fun k : ℤ ↦ ‖f k‖)) :
    (wienerToeplitzOp f)† = wienerToeplitzOp (fun k ↦ (f (-k))†) := by
  rw [wienerToeplitzOp_def, wienerToeplitzOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    adjoint_wienerLaurentOp hf, ContinuousLinearMap.comp_assoc]

/-- Operator `⋆`-adjoint of a block Wiener Toeplitz operator. -/
theorem star_wienerToeplitzOp {f : ℤ → (H →L[ℂ] H)} (hf : Summable (fun k : ℤ ↦ ‖f k‖)) :
    star (wienerToeplitzOp f) = wienerToeplitzOp (fun k ↦ (f (-k))†) :=
  (ContinuousLinearMap.star_eq_adjoint _).trans (adjoint_wienerToeplitzOp hf)

end WienerOperators

section WienerConvolution

private def intShearEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := Prod.ext (sub_add_cancel p.1 p.2) rfl
  right_inv p := Prod.ext (add_sub_cancel_right p.1 p.2) rfl

section NormedConv

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Two-sided Cauchy convolution in the operator-valued Wiener algebra on `ℤ`:
`wienerConv f g n = ∑' k : ℤ, f (n - k) ∘L g k`. -/
noncomputable def wienerConv (f g : ℤ → (H →L[ℂ] H)) (n : ℤ) : H →L[ℂ] H :=
  ∑' k : ℤ, f (n - k) ∘L g k

/-- Definitional formula for `PaperLib.lp.wienerConv`. -/
theorem wienerConv_def (f g : ℤ → (H →L[ℂ] H)) (n : ℤ) :
    wienerConv f g n = ∑' k : ℤ, f (n - k) ∘L g k := by
  rfl

/-- Convolution with `0` on the left vanishes. -/
@[simp] theorem wienerConv_zero_left (g : ℤ → (H →L[ℂ] H)) :
    wienerConv (0 : ℤ → (H →L[ℂ] H)) g = 0 := by
  ext n v
  simp [wienerConv_def]

/-- Convolution with `0` on the right vanishes. -/
@[simp] theorem wienerConv_zero_right (f : ℤ → (H →L[ℂ] H)) :
    wienerConv f (0 : ℤ → (H →L[ℂ] H)) = 0 := by
  ext n v
  simp [wienerConv_def]

private theorem summable_shear_norm_mul {f g : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) (hg : Summable (fun k : ℤ ↦ ‖g k‖)) :
    Summable (fun p : ℤ × ℤ ↦ ‖f (p.1 - p.2)‖ * ‖g p.2‖) := by
  have hprod : Summable (fun p : ℤ × ℤ ↦ ‖f p.1‖ * ‖g p.2‖) :=
    hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  exact intShearEquiv.summable_iff.mpr hprod

private theorem summable_norm_comp_slice {f g : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) (hg : Summable (fun k : ℤ ↦ ‖g k‖)) (n : ℤ) :
    Summable (fun k : ℤ ↦ ‖f (n - k) ∘L g k‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ ContinuousLinearMap.opNorm_comp_le (f (n - k)) (g k))
    ((summable_shear_norm_mul hf hg).prod_factor n)

/-- Absolute summability of two-sided Wiener convolution `PaperLib.lp.wienerConv f g` whenever both
`f` and `g` lie in the operator Wiener algebra. -/
theorem summable_norm_wienerConv {f g : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) (hg : Summable (fun k : ℤ ↦ ‖g k‖)) :
    Summable (fun n : ℤ ↦ ‖wienerConv f g n‖) := by
  have hshear := summable_shear_norm_mul hf hg
  have houter : Summable (fun n : ℤ ↦ ∑' k : ℤ, ‖f (n - k)‖ * ‖g k‖) := hshear.prod
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) houter
  rw [wienerConv_def]
  have hslice_mul := hshear.prod_factor n
  have hslice_comp := summable_norm_comp_slice hf hg n
  calc
    ‖∑' k : ℤ, f (n - k) ∘L g k‖
      ≤ ∑' k : ℤ, ‖f (n - k) ∘L g k‖ := norm_tsum_le_tsum_norm hslice_comp
    _ ≤ ∑' k : ℤ, ‖f (n - k)‖ * ‖g k‖ :=
        hslice_comp.tsum_le_tsum
          (fun k ↦ ContinuousLinearMap.opNorm_comp_le (f (n - k)) (g k)) hslice_mul

/-- Submultiplicativity of the operator Wiener norm under convolution:
`∑' n : ℤ, ‖PaperLib.lp.wienerConv f g n‖ ≤ (∑' k : ℤ, ‖f k‖) * (∑' k : ℤ, ‖g k‖)`. -/
theorem tsum_norm_wienerConv_le {f g : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) (hg : Summable (fun k : ℤ ↦ ‖g k‖)) :
    ∑' n : ℤ, ‖wienerConv f g n‖ ≤ (∑' k : ℤ, ‖f k‖) * (∑' k : ℤ, ‖g k‖) := by
  have hshear := summable_shear_norm_mul hf hg
  have houter : Summable (fun n : ℤ ↦ ∑' k : ℤ, ‖f (n - k)‖ * ‖g k‖) := hshear.prod
  have hprod : Summable (fun p : ℤ × ℤ ↦ ‖f p.1‖ * ‖g p.2‖) :=
    hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  calc
    ∑' n : ℤ, ‖wienerConv f g n‖
      ≤ ∑' n : ℤ, ∑' k : ℤ, ‖f (n - k)‖ * ‖g k‖ := by
        refine (summable_norm_wienerConv hf hg).tsum_le_tsum (fun n ↦ ?_) houter
        rw [wienerConv_def]
        have hslice_mul := hshear.prod_factor n
        have hslice_comp := summable_norm_comp_slice hf hg n
        exact (norm_tsum_le_tsum_norm hslice_comp).trans
          (hslice_comp.tsum_le_tsum
            (fun k ↦ ContinuousLinearMap.opNorm_comp_le (f (n - k)) (g k)) hslice_mul)
    _ = ∑' p : ℤ × ℤ, ‖f (p.1 - p.2)‖ * ‖g p.2‖ :=
        (hshear.tsum_prod' hshear.prod_factor).symm
    _ = ∑' p : ℤ × ℤ, ‖f p.1‖ * ‖g p.2‖ :=
        intShearEquiv.tsum_eq (fun p : ℤ × ℤ ↦ ‖f p.1‖ * ‖g p.2‖)
    _ = (∑' k : ℤ, ‖f k‖) * (∑' k : ℤ, ‖g k‖) :=
        (hf.tsum_mul_tsum hg hprod).symm

end NormedConv

section Multiplicativity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bilateral multiplicativity of Wiener Laurent operators:
`PaperLib.lp.wienerLaurentOp f ∘L PaperLib.lp.wienerLaurentOp g =`
`PaperLib.lp.wienerLaurentOp (PaperLib.lp.wienerConv f g)`. -/
theorem wienerLaurentOp_comp {f g : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) (hg : Summable (fun k : ℤ ↦ ‖g k‖)) :
    wienerLaurentOp f ∘L wienerLaurentOp g = wienerLaurentOp (wienerConv f g) := by
  change wienerLaurentOp f * wienerLaurentOp g = wienerLaurentOp (wienerConv f g)
  rw [wienerLaurentOp_def f, wienerLaurentOp_def g, wienerLaurentOp_def (wienerConv f g)]
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_laurentSeqRep_single hf)
    (summable_norm_laurentSeqRep_single hg)]
  have hmul : (fun p : ℤ × ℤ ↦
      laurentSeqRep (.single p.1 (f p.1)) *
      laurentSeqRep (.single p.2 (g p.2))) =
      fun p : ℤ × ℤ ↦
        laurentSeqRep (.single (p.1 + p.2) (f p.1 ∘L g p.2)) := by
    ext p
    rw [← map_mul, _root_.AddMonoidAlgebra.single_mul_single]
    rfl
  rw [hmul]
  rw [← intShearEquiv.tsum_eq (fun p : ℤ × ℤ ↦
    laurentSeqRep (.single (p.1 + p.2) (f p.1 ∘L g p.2)))]
  have hshear_term : (fun p : ℤ × ℤ ↦
      laurentSeqRep (.single ((intShearEquiv p).1 + (intShearEquiv p).2)
        (f (intShearEquiv p).1 ∘L g (intShearEquiv p).2))) =
      fun p : ℤ × ℤ ↦
        laurentSeqRep (.single p.1 (f (p.1 - p.2) ∘L g p.2)) := by
    ext p
    simp [intShearEquiv, sub_add_cancel]
  rw [hshear_term]
  have hsum_prod : Summable (fun p : ℤ × ℤ ↦
      laurentSeqRep (.single p.1 (f (p.1 - p.2) ∘L g p.2))) := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (summable_shear_norm_mul hf hg)).of_norm
    exact (norm_laurentSeqRep_single_le p.1 (f (p.1 - p.2) ∘L g p.2)).trans
      (ContinuousLinearMap.opNorm_comp_le _ _)
  rw [hsum_prod.tsum_prod' hsum_prod.prod_factor]
  refine tsum_congr fun n ↦ ?_
  have hslice : Summable (fun k : ℤ ↦ f (n - k) ∘L g k) :=
    (summable_norm_comp_slice hf hg n).of_norm
  have hclm := (singleLaurentCLM (H := H) n).map_tsum hslice
  rw [wienerConv_def]
  exact hclm.symm

/-- **Hardy intertwining for analytic Wiener symbols**: if `g` has no strictly negative modes
(`∀ k < 0, g k = 0`), then `PaperLib.lp.wienerLaurentOp g` leaves the Hardy subspace invariant
and intertwines `PaperLib.lp.vecHardyEmbedCLM H` with `PaperLib.lp.wienerToeplitzOp g`. -/
theorem wienerLaurentOp_comp_vecHardyEmbedCLM_of_neg_eq_zero {g : ℤ → (H →L[ℂ] H)}
    (hg : Summable (fun k : ℤ ↦ ‖g k‖)) (hg0 : ∀ k : ℤ, k < 0 → g k = 0) :
    wienerLaurentOp g ∘L vecHardyEmbedCLM H =
      vecHardyEmbedCLM H ∘L wienerToeplitzOp g := by
  rw [wienerToeplitzOp_def, wienerLaurentOp_def]
  have hsum := summable_laurentSeqRep_single hg
  let R : (lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2) →L[ℂ]
      (lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2) :=
    (ContinuousLinearMap.compL ℂ (lp (fun _ : ℕ ↦ H) 2) (lp (fun _ : ℤ ↦ H) 2)
      (lp (fun _ : ℤ ↦ H) 2)).flip (vecHardyEmbedCLM H)
  let Q : (lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2) →L[ℂ]
      (lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) :=
    ContinuousLinearMap.compL ℂ (lp (fun _ : ℕ ↦ H) 2) (lp (fun _ : ℤ ↦ H) 2)
      (lp (fun _ : ℕ ↦ H) 2) ((vecHardyEmbedCLM H)†)
  let S : (lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) →L[ℂ]
      (lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2) :=
    ContinuousLinearMap.compL ℂ (lp (fun _ : ℕ ↦ H) 2) (lp (fun _ : ℕ ↦ H) 2)
      (lp (fun _ : ℤ ↦ H) 2) (vecHardyEmbedCLM H)
  let P : (lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2) →L[ℂ]
      (lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2) :=
    S.comp (Q.comp R)
  change R (∑' k : ℤ, laurentSeqRep (.single k (g k))) =
    P (∑' k : ℤ, laurentSeqRep (.single k (g k)))
  rw [R.map_tsum hsum, P.map_tsum hsum]
  refine tsum_congr fun k ↦ ?_
  change laurentSeqRep (.single k (g k)) ∘L vecHardyEmbedCLM H =
    vecHardyEmbedCLM H ∘L ((vecHardyEmbedCLM H)† ∘L
      laurentSeqRep (.single k (g k)) ∘L vecHardyEmbedCLM H)
  by_cases hk : 0 ≤ k
  · rw [← toeplitzSeqOp_eq_compress]
    refine laurentSeqRep_comp_vecHardyEmbedCLM_of_coeff_neg_eq_zero
      fun m hm ↦ ?_
    rw [_root_.AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact ite_eq_right (by omega)
  · rw [hg0 k (lt_of_not_ge hk), _root_.AddMonoidAlgebra.single_zero, map_zero]
    simp

/-- **Analytic multiplicativity of block Wiener Toeplitz operators**: if `g` has no strictly
negative modes (`∀ k < 0, g k = 0`), then
`PaperLib.lp.wienerToeplitzOp f ∘L PaperLib.lp.wienerToeplitzOp g =`
`PaperLib.lp.wienerToeplitzOp (PaperLib.lp.wienerConv f g)`. -/
theorem wienerToeplitzOp_comp_of_neg_eq_zero {f g : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) (hg : Summable (fun k : ℤ ↦ ‖g k‖))
    (hg0 : ∀ k : ℤ, k < 0 → g k = 0) :
    wienerToeplitzOp f ∘L wienerToeplitzOp g = wienerToeplitzOp (wienerConv f g) := by
  rw [wienerToeplitzOp_def f, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← wienerLaurentOp_comp_vecHardyEmbedCLM_of_neg_eq_zero hg hg0,
    ← ContinuousLinearMap.comp_assoc (wienerLaurentOp f),
    wienerLaurentOp_comp hf hg, ← wienerToeplitzOp_def]

private theorem adjoint_wienerConv_neg (f g : ℤ → (H →L[ℂ] H)) (n : ℤ) :
    (wienerConv (fun k ↦ (g (-k))†) (fun k ↦ (f (-k))†) (-n))† = wienerConv f g n := by
  rw [wienerConv_def, wienerConv_def]
  have hadj : ContinuousLinearMap.adjoint (∑' k : ℤ, (g (-(-n - k)))† ∘L (f (-k))†) =
      ∑' k : ℤ, ((g (-(-n - k)))† ∘L (f (-k))†)† :=
    (ContinuousLinearMap.adjoint (E := H) (F := H)).toContinuousLinearEquiv.map_tsum
  rw [hadj]
  have hsimp : (fun k : ℤ ↦ ((g (-(-n - k)))† ∘L (f (-k))†)†) =
      fun k : ℤ ↦ f (-k) ∘L g (n + k) := by
    ext k
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_adjoint, show -(-n - k) = n + k by omega]
  rw [hsimp]
  let e : ℤ ≃ ℤ := Equiv.addLeft n
  rw [← e.tsum_eq (fun m : ℤ ↦ f (n - m) ∘L g m)]
  refine tsum_congr fun k ↦ ?_
  simp [e]

/-- **Co-analytic multiplicativity of block Wiener Toeplitz operators**: if `f` has no strictly
positive modes (`∀ k > 0, f k = 0`), then
`PaperLib.lp.wienerToeplitzOp f ∘L PaperLib.lp.wienerToeplitzOp g =`
`PaperLib.lp.wienerToeplitzOp (PaperLib.lp.wienerConv f g)`. -/
theorem wienerToeplitzOp_comp_of_pos_eq_zero {f g : ℤ → (H →L[ℂ] H)}
    (hf : Summable (fun k : ℤ ↦ ‖f k‖)) (hg : Summable (fun k : ℤ ↦ ‖g k‖))
    (hf0 : ∀ k : ℤ, 0 < k → f k = 0) :
    wienerToeplitzOp f ∘L wienerToeplitzOp g = wienerToeplitzOp (wienerConv f g) := by
  let f' : ℤ → (H →L[ℂ] H) := fun k ↦ (f (-k))†
  let g' : ℤ → (H →L[ℂ] H) := fun k ↦ (g (-k))†
  have hf' : Summable (fun k : ℤ ↦ ‖f' k‖) := summable_norm_adjoint_neg hf
  have hg' : Summable (fun k : ℤ ↦ ‖g' k‖) := summable_norm_adjoint_neg hg
  have hf'0 : ∀ k : ℤ, k < 0 → f' k = 0 := fun k hk ↦ by
    simp [f', hf0 (-k) (by omega)]
  have hmul : wienerToeplitzOp g' ∘L wienerToeplitzOp f' = wienerToeplitzOp (wienerConv g' f') :=
    wienerToeplitzOp_comp_of_neg_eq_zero hg' hf' hf'0
  have hcomp_adj := congrArg ContinuousLinearMap.adjoint hmul
  rw [ContinuousLinearMap.adjoint_comp, adjoint_wienerToeplitzOp hf',
    adjoint_wienerToeplitzOp hg',
    adjoint_wienerToeplitzOp (summable_norm_wienerConv hg' hf')] at hcomp_adj
  have hff : (fun k : ℤ ↦ (f' (-k))†) = f := by
    ext k; simp [f']
  have hgg : (fun k : ℤ ↦ (g' (-k))†) = g := by
    ext k; simp [g']
  have hconv : (fun n : ℤ ↦ (wienerConv g' f' (-n))†) = wienerConv f g :=
    funext fun n ↦ adjoint_wienerConv_neg f g n
  rw [hff, hgg, hconv] at hcomp_adj
  exact hcomp_adj

end Multiplicativity

end WienerConvolution

section FourierAndTaylor

private theorem integral_exp_int_mul_I_mul (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [intervalIntegral.integral_const]
  · rw [ite_eq_right hm]
    have hne : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    rw [integral_exp_mul_complex hne]
    have h2pi : Complex.exp ((m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h2pi]
    simp

/-- **Unit-circle Fourier coefficient extraction**: if `f : ℤ → E` is absolutely summable in a
complex Banach space `E` and `F (e^{i θ}) = ∑' k : ℤ, e^{i k θ} • f k` for all `θ : ℝ`, then
the `j`-th Fourier integral recovers `f j`. -/
theorem fourierCoeff_unitCircle_tsum {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E} {f : ℤ → E} (hf : Summable (fun k : ℤ ↦ ‖f k‖))
    (hF : ∀ θ : ℝ, F (Complex.exp ((θ : ℂ) * Complex.I)) =
      ∑' k : ℤ, Complex.exp ((k : ℂ) * Complex.I * θ) • f k) (j : ℤ) :
    (2 * Real.pi : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-((j : ℂ) * Complex.I * θ)) • F (Complex.exp ((θ : ℂ) * Complex.I)) = f j := by
  have hnorm_exp (m : ℤ) (θ : ℝ) :
      ‖Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))‖ = 1 := by
    rw [show (m : ℂ) * Complex.I * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  let g : ℤ → C(ℝ, E) := fun k ↦
    ⟨fun θ : ℝ ↦ Complex.exp (((k - j : ℤ) : ℂ) * Complex.I * (θ : ℂ)) • f k, by fun_prop⟩
  have hrew : ∀ θ : ℝ, Complex.exp (-((j : ℂ) * Complex.I * θ)) •
      F (Complex.exp ((θ : ℂ) * Complex.I)) = ∑' k : ℤ, g k θ := fun θ ↦ by
    rw [hF θ]
    have hsum_θ : Summable (fun k : ℤ ↦ Complex.exp ((k : ℂ) * Complex.I * θ) • f k) := by
      refine Summable.of_norm ?_
      simpa only [norm_smul, hnorm_exp, one_mul] using hf
    change (Complex.exp (-((j : ℂ) * Complex.I * θ)) • ContinuousLinearMap.id ℂ E)
      (∑' k : ℤ, Complex.exp ((k : ℂ) * Complex.I * θ) • f k) = _
    rw [(Complex.exp (-((j : ℂ) * Complex.I * θ)) •
      ContinuousLinearMap.id ℂ E).map_tsum hsum_θ]
    refine tsum_congr fun k ↦ ?_
    simp only [g, ContinuousMap.coe_mk, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hrew]
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc (0 : ℝ) (2 * Real.pi), isCompact_uIcc⟩
  have hg_sum : Summable (fun k : ℤ ↦ ‖(g k).restrict K‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hf
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro θ
    change ‖Complex.exp (((k - j : ℤ) : ℂ) * Complex.I * ((θ : ℝ) : ℂ)) • f k‖ ≤ ‖f k‖
    rw [norm_smul, hnorm_exp, one_mul]
  rw [← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hg_sum]
  have hterm : ∀ k : ℤ, ∫ θ in (0 : ℝ)..(2 * Real.pi), g k θ =
      if k = j then (2 * Real.pi : ℂ) • f j else 0 := fun k ↦ by
    change ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (((k - j : ℤ) : ℂ) * Complex.I * (θ : ℂ)) • f k = _
    rw [intervalIntegral.integral_smul_const, integral_exp_int_mul_I_mul]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : k - j ≠ 0 := sub_ne_zero.mpr hkj
      simp [hkj, hne]
  simp_rw [hterm]
  rw [tsum_ite_eq, smul_smul]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [inv_mul_cancel₀ h2pi_ne, one_smul]

/-- Two-sided Taylor coefficient sequence of a Banach-space-valued function `F : ℂ → E` at `0`,
supported on `k ≥ 0` with `diskTaylorSeq F k = (k ! : ℂ)⁻¹ • iteratedDeriv k F 0` for `k : ℕ`
and `0` for `k < 0`. -/
noncomputable def diskTaylorSeq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (k : ℤ) : E :=
  if 0 ≤ k then (k.toNat ! : ℂ)⁻¹ • iteratedDeriv k.toNat F 0 else 0

/-- Definitional formula for `PaperLib.lp.diskTaylorSeq`. -/
theorem diskTaylorSeq_def {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (k : ℤ) :
    diskTaylorSeq F k = if 0 ≤ k then (k.toNat ! : ℂ)⁻¹ • iteratedDeriv k.toNat F 0 else 0 := by
  rfl

/-- Evaluation of `PaperLib.lp.diskTaylorSeq` at a nonnegative integer `n : ℕ`. -/
@[simp] theorem diskTaylorSeq_natCast {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (n : ℕ) :
    diskTaylorSeq F (n : ℤ) = (n ! : ℂ)⁻¹ • iteratedDeriv n F 0 := by
  rw [diskTaylorSeq_def, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

/-- `PaperLib.lp.diskTaylorSeq` vanishes on strictly negative integer indices. -/
@[simp] theorem diskTaylorSeq_of_neg {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) {k : ℤ} (hk : k < 0) :
    diskTaylorSeq F k = 0 := by
  rw [diskTaylorSeq_def, ite_eq_right (not_le.mpr hk)]

/-- The Taylor series of a holomorphic function `F` on `Metric.ball 0 R` converges to `F z` at
every `z ∈ Metric.ball 0 R`. -/
theorem hasSum_diskTaylorSeq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E} {R : ℝ} (hF : DifferentiableOn ℂ F (Metric.ball 0 R))
    {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
    HasSum (fun k : ℕ ↦ z ^ k • diskTaylorSeq F k) (F z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hF hz
  refine h.congr_fun fun n ↦ ?_
  rw [diskTaylorSeq_natCast, sub_zero, smul_comm]

/-- Absolute summability of the Taylor coefficients of any holomorphic function on
`Metric.ball 0 R` with `1 < R`. -/
theorem summable_norm_diskTaylorSeq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E} {R : ℝ} (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) :
    Summable (fun k : ℤ ↦ ‖diskTaylorSeq F k‖) := by
  obtain ⟨r', hr'1, hr'R⟩ := exists_between hR
  have hr'pos : 0 < r' := zero_lt_one.trans hr'1
  lift r' to ℝ≥0 using hr'pos.le
  have hsub : Metric.closedBall (0 : ℂ) r' ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hr'R
  have hp : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 r') 0 r' :=
    (hF.mono hsub).hasFPowerSeriesOnBall (by exact_mod_cast hr'pos)
  have h1mem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (cauchyPowerSeries F 0 r').radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_one]
    calc
      (1 : ℝ≥0∞) < (r' : ℝ≥0∞) := by exact_mod_cast hr'1
      _ ≤ (cauchyPowerSeries F 0 r').radius := hp.r_le
  have hnat_p : Summable (fun n : ℕ ↦ ‖cauchyPowerSeries F 0 r' n (fun _ ↦ (1 : ℂ))‖) :=
    (cauchyPowerSeries F 0 r').summable_norm_apply h1mem
  have hcoeff : ∀ n : ℕ, cauchyPowerSeries F 0 r' n (fun _ ↦ (1 : ℂ)) =
      diskTaylorSeq F (n : ℤ) := fun n ↦ by
    have hfac := hp.factorial_smul n (y := (1 : ℂ))
    rw [← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have hcast : ((n ! : ℂ) • cauchyPowerSeries F 0 r' n (fun _ ↦ (1 : ℂ))) =
        iteratedDeriv n F 0 := by
      simpa [Nat.cast_smul_eq_nsmul ℂ] using hfac
    have hne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [diskTaylorSeq_natCast, ← hcast, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hnat : Summable (fun n : ℕ ↦ ‖diskTaylorSeq F (n : ℤ)‖) := by
    simpa only [hcoeff] using hnat_p
  refine (Nat.cast_injective.summable_iff (f := fun k : ℤ ↦ ‖diskTaylorSeq F k‖) ?_).mp hnat
  intro k hk
  have hk_neg : k < 0 := by
    by_contra hge
    exact hk ⟨k.toNat, Int.toNat_of_nonneg (not_lt.mp hge)⟩
  simp [diskTaylorSeq_of_neg F hk_neg]

private theorem unitCircle_tsum_diskTaylorSeq {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {F : ℂ → E} {R : ℝ} (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) (θ : ℝ) :
    F (Complex.exp ((θ : ℂ) * Complex.I)) =
      ∑' k : ℤ, Complex.exp ((k : ℂ) * Complex.I * θ) • diskTaylorSeq F k := by
  have hz : Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    exact hR
  have hnat : HasSum (fun n : ℕ ↦ Complex.exp ((θ : ℂ) * Complex.I) ^ n • diskTaylorSeq F n)
      (F (Complex.exp ((θ : ℂ) * Complex.I))) :=
    hasSum_diskTaylorSeq hF hz
  have hnat_eq : (fun n : ℕ ↦ Complex.exp ((θ : ℂ) * Complex.I) ^ n • diskTaylorSeq F n) =
      fun n : ℕ ↦ Complex.exp (((n : ℤ) : ℂ) * Complex.I * θ) • diskTaylorSeq F (n : ℤ) := by
    ext n
    rw [← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [hnat_eq] at hnat
  have hint : HasSum (fun k : ℤ ↦ Complex.exp ((k : ℂ) * Complex.I * θ) • diskTaylorSeq F k)
      (F (Complex.exp ((θ : ℂ) * Complex.I))) := by
    refine (Function.Injective.hasSum_iff Nat.cast_injective ?_).mp hnat
    intro k hk
    have hk_neg : k < 0 := by
      by_contra hge
      exact hk ⟨k.toNat, Int.toNat_of_nonneg (not_lt.mp hge)⟩
    simp [diskTaylorSeq_of_neg F hk_neg]
  exact hint.tsum_eq.symm

/-- **Wiener convolution of disk Taylor sequences**: for holomorphic operator-valued functions
`F, G : ℂ → (H →L[ℂ] H)` on `Metric.ball 0 R` (`1 < R`), the Wiener convolution of their
Taylor sequences equals the Taylor sequence of their pointwise composition `z ↦ F z ∘L G z`. -/
theorem wienerConv_diskTaylorSeq {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {F G : ℂ → (H →L[ℂ] H)} {R : ℝ} (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R)) :
    wienerConv (diskTaylorSeq F) (diskTaylorSeq G) = diskTaylorSeq (fun z ↦ F z ∘L G z) := by
  have hFG : DifferentiableOn ℂ (fun z ↦ F z ∘L G z) (Metric.ball 0 R) := hF.clm_comp hG
  have hf := summable_norm_diskTaylorSeq hR hF
  have hg := summable_norm_diskTaylorSeq hR hG
  have hfg := summable_norm_diskTaylorSeq hR hFG
  have hconv := summable_norm_wienerConv hf hg
  have hnorm_exp (k : ℤ) (θ : ℝ) :
      ‖Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))‖ = 1 := by
    rw [show (k : ℂ) * Complex.I * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hseries : ∀ θ : ℝ, (F (Complex.exp ((θ : ℂ) * Complex.I)) ∘L
      G (Complex.exp ((θ : ℂ) * Complex.I))) =
      ∑' n : ℤ, Complex.exp ((n : ℂ) * Complex.I * θ) •
        wienerConv (diskTaylorSeq F) (diskTaylorSeq G) n := fun θ ↦ by
    change F (Complex.exp ((θ : ℂ) * Complex.I)) * G (Complex.exp ((θ : ℂ) * Complex.I)) = _
    rw [unitCircle_tsum_diskTaylorSeq hR hF θ, unitCircle_tsum_diskTaylorSeq hR hG θ]
    have hfθ : Summable (fun k : ℤ ↦ ‖Complex.exp ((k : ℂ) * Complex.I * θ) •
        diskTaylorSeq F k‖) := by
      simpa only [norm_smul, hnorm_exp, one_mul] using hf
    have hgθ : Summable (fun k : ℤ ↦ ‖Complex.exp ((k : ℂ) * Complex.I * θ) •
        diskTaylorSeq G k‖) := by
      simpa only [norm_smul, hnorm_exp, one_mul] using hg
    rw [tsum_mul_tsum_of_summable_norm hfθ hgθ]
    have hmul : (fun p : ℤ × ℤ ↦ (Complex.exp ((p.1 : ℂ) * Complex.I * θ) •
        diskTaylorSeq F p.1) *
        (Complex.exp ((p.2 : ℂ) * Complex.I * θ) • diskTaylorSeq G p.2)) =
        fun p : ℤ × ℤ ↦ Complex.exp (((p.1 + p.2 : ℤ) : ℂ) * Complex.I * θ) •
          (diskTaylorSeq F p.1 ∘L diskTaylorSeq G p.2) := by
      ext p
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, smul_smul, ← Complex.exp_add]
      congr 2
      push_cast
      ring_nf
    rw [hmul]
    rw [← intShearEquiv.tsum_eq (fun p : ℤ × ℤ ↦
      Complex.exp (((p.1 + p.2 : ℤ) : ℂ) * Complex.I * θ) •
        (diskTaylorSeq F p.1 ∘L diskTaylorSeq G p.2))]
    have hshear_term : (fun p : ℤ × ℤ ↦
        Complex.exp ((((intShearEquiv p).1 + (intShearEquiv p).2 : ℤ) : ℂ) * Complex.I * θ) •
          (diskTaylorSeq F (intShearEquiv p).1 ∘L diskTaylorSeq G (intShearEquiv p).2)) =
        fun p : ℤ × ℤ ↦ Complex.exp ((p.1 : ℂ) * Complex.I * θ) •
          (diskTaylorSeq F (p.1 - p.2) ∘L diskTaylorSeq G p.2) := by
      ext p
      simp [intShearEquiv, sub_add_cancel]
    rw [hshear_term]
    have hsum_prod : Summable (fun p : ℤ × ℤ ↦ Complex.exp ((p.1 : ℂ) * Complex.I * θ) •
        (diskTaylorSeq F (p.1 - p.2) ∘L diskTaylorSeq G p.2)) := by
      refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
        (summable_shear_norm_mul hf hg)).of_norm
      rw [norm_smul, hnorm_exp, one_mul]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    rw [hsum_prod.tsum_prod' hsum_prod.prod_factor]
    refine tsum_congr fun n ↦ ?_
    have hslice : Summable (fun k : ℤ ↦ diskTaylorSeq F (n - k) ∘L diskTaylorSeq G k) :=
      (summable_norm_comp_slice hf hg n).of_norm
    rw [wienerConv_def]
    have hmap := (Complex.exp ((n : ℂ) * Complex.I * θ) •
      ContinuousLinearMap.id ℂ (H →L[ℂ] H)).map_tsum hslice
    simpa only [smul_apply, ContinuousLinearMap.id_apply] using hmap.symm
  funext j
  have h1 := fourierCoeff_unitCircle_tsum (F := fun z ↦ F z ∘L G z) hconv hseries j
  have h2 := fourierCoeff_unitCircle_tsum (F := fun z ↦ F z ∘L G z) hfg
    (fun θ ↦ unitCircle_tsum_diskTaylorSeq hR hFG θ) j
  exact h1.symm.trans h2

end FourierAndTaylor

end PaperLib.lp
