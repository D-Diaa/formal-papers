module

public import PaperLib.Probability.SpikedSampleCovariance.SilversteinResolventCore

import PaperLib.Probability.RandomMatrix.QuadraticForm
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Fixed-Population Companion Stieltjes Concentration and Herglotz Bounds

This module proves the bounded-differences variance concentration and uniform Herglotz /
imaginary-part lower bounds for the companion Stieltjes transform of
`Matrix.anisotropicSampleCovariance A (Z ω)` for a deterministic positive-semidefinite matrix `A`
with `‖A‖_op ≤ M` and an independent standardized fourth-moment matrix `Z`:

1. **Bounded-differences concentration** (`integral_norm_companion_sub_mean_sq_le`,
   `integral_norm_trace_mul_resolvent_sub_mean_sq_le`): columnwise rank-`≤ 2` perturbations yield
   explicit `O(n⁻¹)` variance bounds for both `m̃(A, Z, z)` and `n⁻¹ tr(A * R(z))`.
2. **Uniform Herglotz and imaginary-part bounds on `w := E[m̃]`** (`mean_companion_spec`):
   `0 < w.im`, `0 ≤ (z * w).im`, `z.im ≤ (-w⁻¹).im`, `‖w‖ ≤ z.im⁻¹`, and a uniform positive lower
   bound `c₀ / 2 ≤ w.im` depending only on `p / n`, `M`, and `z`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix Set
open scoped ComplexConjugate ComplexOrder ENNReal Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### Reusable matrix, measurability, independence, and Cauchy–Schwarz helpers -/

section FixedPopHelpers

variable {p n : ℕ}

private lemma pos_of_nonempty_fin {m : ℕ} [Nonempty (Fin m)] : 0 < m := by
  simpa using (Fintype.card_pos (α := Fin m))

private def colBlock (j : Fin n) : Finset (Fin p × Fin n) :=
  Finset.univ.image fun i : Fin p ↦ (i, j)

private lemma pairwise_disjoint_colBlock :
    Pairwise (Disjoint on (colBlock (p := p) (n := n))) := by
  intro j₁ j₂ hne
  change Disjoint (colBlock j₁) (colBlock j₂)
  rw [Finset.disjoint_left]
  intro q h1 h2
  rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨i₂, _, h2'⟩
  exact hne (Prod.mk.inj h2').2.symm

private def matOfCols (u : ∀ j : Fin n, colBlock (p := p) j → ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  fun i j ↦ u j ⟨(i, j), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

private lemma measurable_matOfCols : Measurable (matOfCols (p := p) (n := n)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  exact (measurable_pi_apply _).comp (measurable_pi_apply j)

/-- Zero out column `j` of a real `p × n` matrix, used for leave-one-out decoupling. -/
@[expose] def eraseCol (j : Fin n) (Z : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  fun i k ↦ if k = j then 0 else Z i k

@[simp]
theorem eraseCol_apply (j : Fin n) (Z : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (k : Fin n) :
    eraseCol j Z i k = if k = j then 0 else Z i k := rfl

theorem measurable_eraseCol (j : Fin n) : Measurable (eraseCol (p := p) j) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k = j
  · simp [eraseCol, hk]
  · simp only [eraseCol, hk, ↓reduceIte]
    exact (measurable_pi_apply k).comp (measurable_pi_apply i)

private lemma eraseCol_matOfCols_eq {j : Fin n}
    {u u' : ∀ k : Fin n, colBlock (p := p) k → ℝ} (h : ∀ l, l ≠ j → u l = u' l) :
    eraseCol j (matOfCols u) = eraseCol j (matOfCols u') := by
  ext i k
  by_cases hk : k = j
  · simp [eraseCol, hk]
  · simp only [eraseCol, hk, ↓reduceIte, matOfCols, h k hk]

theorem measurable_map_ofReal_matrix :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.map Complex.ofReal) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  exact Complex.continuous_ofReal.measurable.comp
    ((measurable_pi_apply j).comp (measurable_pi_apply i))

theorem measurable_resolvent_complex (z : ℂ) :
    Measurable (fun B : Matrix (Fin p) (Fin p) ℂ ↦ (B - z • 1)⁻¹) :=
  TauCeti.measurable_matrix_inv.comp <| Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.sub_apply]
    exact Matrix.measurable_apply.sub measurable_const

theorem measurable_anisotropicComplex (A : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (fun Z : Matrix (Fin p) (Fin n) ℝ ↦
      (Matrix.anisotropicSampleCovariance A Z).map Complex.ofReal) :=
  measurable_map_ofReal_matrix.comp (Matrix.measurable_anisotropicSampleCovariance A)

theorem measurable_trace_matrix :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace) := by
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact (measurable_pi_apply i).comp (measurable_pi_apply i)

theorem measurable_mul_left_matrix (C : Matrix (Fin p) (Fin p) ℂ) :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ C * M) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ Matrix.measurable_apply.const_mul (C i k)

theorem measurable_mul_right_matrix (C : Matrix (Fin p) (Fin p) ℂ) :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M * C) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ Matrix.measurable_apply.mul_const (C k j)

/-- Column `j` of a real `p × n` matrix, lifted to `ℂ`. -/
@[expose] def colVec (Z : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) : Fin p → ℂ :=
  fun i ↦ (Z i j : ℂ)

@[simp]
theorem colVec_apply (Z : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (i : Fin p) :
    colVec Z j i = (Z i j : ℂ) := rfl

/-- Linearly colored column `j` of `Z`: `(CFC.sqrt A).map ofReal *ᵥ colVec Z j`. -/
def coloredVec (A : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) : Fin p → ℂ :=
  (CFC.sqrt A).map Complex.ofReal *ᵥ colVec Z j

theorem coloredVec_apply (A : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) (i : Fin p) :
    coloredVec A Z j i = (((CFC.sqrt A * Z) i j : ℝ) : ℂ) := by
  simp [coloredVec, colVec, Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem star_coloredVec_eq (A : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    star (coloredVec A Z j) = coloredVec A Z j := by
  ext i
  simp [coloredVec_apply]

theorem anisotropicComplex_eq_sum_vecMulVec (A : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin p) (Fin n) ℝ) :
    (Matrix.anisotropicSampleCovariance A Z).map Complex.ofReal =
      ∑ j : Fin n, (((n : ℝ)⁻¹ : ℝ) : ℂ) •
        vecMulVec (coloredVec A Z j) (star (coloredVec A Z j)) := by
  rw [Matrix.anisotropicSampleCovariance_eq_sampleCovariance_mul]
  ext a b
  simp only [Matrix.map_apply, Matrix.sampleCovariance_apply, Fintype.card_fin, one_div,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, star_coloredVec_eq,
    coloredVec_apply, star_trivial, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, Finset.mul_sum]

theorem anisotropicComplex_sub_eraseCol (A : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    (Matrix.anisotropicSampleCovariance A Z).map Complex.ofReal =
      (Matrix.anisotropicSampleCovariance A (eraseCol j Z)).map Complex.ofReal +
        (((n : ℝ)⁻¹ : ℝ) : ℂ) • vecMulVec (coloredVec A Z j) (star (coloredVec A Z j)) := by
  rw [anisotropicComplex_eq_sum_vecMulVec A Z,
    anisotropicComplex_eq_sum_vecMulVec A (eraseCol j Z),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hzero : coloredVec A (eraseCol j Z) j = 0 := by
    ext i
    simp [coloredVec, colVec, eraseCol, Matrix.mulVec, dotProduct]
  have hrest :
      ∑ k ∈ Finset.univ.erase j, (((n : ℝ)⁻¹ : ℝ) : ℂ) •
          vecMulVec (coloredVec A Z k) (star (coloredVec A Z k)) =
        ∑ k ∈ Finset.univ.erase j, (((n : ℝ)⁻¹ : ℝ) : ℂ) •
          vecMulVec (coloredVec A (eraseCol j Z) k) (star (coloredVec A (eraseCol j Z) k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hcol : colVec Z k = colVec (eraseCol j Z) k := by
      ext i; simp [colVec, eraseCol, hkj]
    simp [coloredVec, hcol]
  rw [hzero, star_zero, vecMulVec_zero, smul_zero, zero_add, hrest, add_comm]

theorem rank_smul_vecMulVec_le_one_psd (c : ℂ) (u v : Fin p → ℂ) :
    (c • vecMulVec u v).rank ≤ 1 := by
  let L : Matrix (Fin p) (Fin 1) ℂ := Matrix.of fun i _ ↦ c * u i
  let R : Matrix (Fin 1) (Fin p) ℂ := Matrix.of fun _ j ↦ v j
  have h1 : c • vecMulVec u v = L * R := by
    ext i j
    simp [L, R, vecMulVec_apply, Matrix.mul_apply, mul_assoc]
  rw [h1]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using Matrix.rank_le_width L)

theorem rank_anisotropicComplex_sub_eraseCol_le_one (A : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin p) (Fin n) ℝ) (j : Fin n) :
    ((Matrix.anisotropicSampleCovariance A Z).map Complex.ofReal -
      (Matrix.anisotropicSampleCovariance A (eraseCol j Z)).map Complex.ofReal).rank ≤ 1 := by
  rw [anisotropicComplex_sub_eraseCol A Z j, add_sub_cancel_left]
  exact rank_smul_vecMulVec_le_one_psd _ _ _

theorem rank_anisotropicComplex_sub_le_two (A : Matrix (Fin p) (Fin p) ℝ)
    {Z Z' : Matrix (Fin p) (Fin n) ℝ} {j : Fin n} (h : eraseCol j Z = eraseCol j Z') :
    ((Matrix.anisotropicSampleCovariance A Z).map Complex.ofReal -
      (Matrix.anisotropicSampleCovariance A Z').map Complex.ofReal).rank ≤ 2 := by
  set B := (Matrix.anisotropicSampleCovariance A Z).map Complex.ofReal
  set B' := (Matrix.anisotropicSampleCovariance A Z').map Complex.ofReal
  set B0 := (Matrix.anisotropicSampleCovariance A (eraseCol j Z)).map Complex.ofReal
  have hsplit : B - B' = (B - B0) + -(B' - B0) := by abel
  rw [hsplit]
  calc
    ((B - B0) + -(B' - B0)).rank ≤ (B - B0).rank + (-(B' - B0)).rank :=
      Matrix.rank_add_le _ _
    _ = (B - B0).rank + (B' - B0).rank := by rw [Matrix.rank_neg]
    _ ≤ 1 + 1 := add_le_add (rank_anisotropicComplex_sub_eraseCol_le_one A Z j)
      (by simpa only [B0, h] using rank_anisotropicComplex_sub_eraseCol_le_one A Z' j)
    _ = 2 := by norm_num

theorem l2_opNorm_sqrt_sq_le {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {M : ℝ} (hAM : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ M) :
    open scoped Matrix.Norms.L2Operator in
    ‖(CFC.sqrt A).map Complex.ofReal‖ ^ 2 ≤ M := by
  open scoped Matrix.Norms.L2Operator in
  have hS_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_sq : CFC.sqrt A ^ 2 = A := by
    rw [sq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [l2_opNorm_map_ofReal hS_psd.isHermitian, hS_psd.l2_opNorm_eq_nthEigenvalue_zero,
    ← hS_psd.nthEigenvalue_sq 0]
  have hchar : (CFC.sqrt A ^ 2).charpoly = A.charpoly := congrArg Matrix.charpoly hS_sq
  rw [(hS_psd.isHermitian.pow 2).nthEigenvalue_eq_of_charpoly_eq hA.isHermitian hchar 0,
    ← hA.l2_opNorm_eq_nthEigenvalue_zero]
  exact hAM

theorem sqrtComplex_mul_sqrtComplex {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    (CFC.sqrt A).map Complex.ofReal * (CFC.sqrt A).map Complex.ofReal = A.map Complex.ofReal := by
  have hSS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (by simpa only [Matrix.mul_apply] using congrFun (congrFun hSS i) j)

theorem isHermitian_sqrtComplex (A : Matrix (Fin p) (Fin p) ℝ) :
    ((CFC.sqrt A).map Complex.ofReal).IsHermitian :=
  isHermitian_map_ofReal (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

theorem norm_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℂ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ‖∫ ω, f ω * g ω ∂P‖ ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) := by
  have hif2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hig2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hifg : Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) P := hf.norm.integrable_mul hg.norm
  have hle1 : ‖∫ ω, f ω * g ω ∂P‖ ≤ ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (ae_of_all _ fun ω ↦ norm_mul (f ω) (g ω))
  set A := ∫ ω, ‖f ω‖ ^ 2 ∂P
  set B := ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P
  set C := ∫ ω, ‖g ω‖ ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (a b : ℝ) : 0 ≤ a ^ 2 * A - 2 * a * b * B + b ^ 2 * C := by
    have hnn : 0 ≤ ∫ ω, (a * ‖f ω‖ - b * ‖g ω‖) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : Integrable (fun ω ↦ a ^ 2 * ‖f ω‖ ^ 2 - 2 * a * b * (‖f ω‖ * ‖g ω‖)) P :=
      (hif2.const_mul (a ^ 2)).sub (hifg.const_mul (2 * a * b))
    rw [integral_congr_ae (ae_of_all _ fun ω ↦ (by ring :
        (a * ‖f ω‖ - b * ‖g ω‖) ^ 2 =
          (a ^ 2 * ‖f ω‖ ^ 2 - 2 * a * b * (‖f ω‖ * ‖g ω‖)) + b ^ 2 * ‖g ω‖ ^ 2)),
      integral_add hsub (hig2.const_mul (b ^ 2)),
      integral_sub (hif2.const_mul (a ^ 2)) (hifg.const_mul (2 * a * b)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : B ^ 2 ≤ A * C := by
    rcases hA.eq_or_lt with hA0 | hApos
    · have hB0 : B = 0 := by_contra fun hBne ↦ by
        have h1 := hquad ((C + 1) / (2 * B)) 1
        rw [← hA0] at h1
        have h2 : 2 * ((C + 1) / (2 * B)) * 1 * B = C + 1 := by field_simp
        linarith
      rw [hB0, ← hA0]; norm_num
    · have := hquad B A; nlinarith
  have hsqrt : B ≤ Real.sqrt A * Real.sqrt C := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hsq
  exact hle1.trans hsqrt

theorem norm_integral_le_sqrt_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℂ} (hf : MemLp f 2 P) :
    ‖∫ ω, f ω ∂P‖ ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have h := norm_integral_mul_le_sqrt_mul_sqrt hf (memLp_const (1 : ℂ))
  simpa using h

private lemma integral_norm_sub_mean_sq_eq_add_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℂ} (hf : MemLp f 2 P) :
    ∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P =
      Var[fun ω ↦ (f ω).re; P] + Var[fun ω ↦ (f ω).im; P] := by
  have hre_mem : MemLp (fun ω ↦ (f ω).re) 2 P := Complex.reCLM.comp_memLp' hf
  have him_mem : MemLp (fun ω ↦ (f ω).im) 2 P := Complex.imCLM.comp_memLp' hf
  have hre_int : (∫ ω', f ω' ∂P).re = ∫ ω', (f ω').re ∂P := by
    simpa using (Complex.reCLM.integral_comp_comm (hf.integrable one_le_two)).symm
  have him_int : (∫ ω', f ω' ∂P).im = ∫ ω', (f ω').im ∂P := by
    simpa using (Complex.imCLM.integral_comp_comm (hf.integrable one_le_two)).symm
  have hre_sq : Integrable (fun ω ↦ ((f ω).re - ∫ ω', (f ω').re ∂P) ^ 2) P := by
    have hsub : MemLp (fun ω ↦ (f ω).re - ∫ ω', (f ω').re ∂P) 2 P := hre_mem.sub (memLp_const _)
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  have him_sq : Integrable (fun ω ↦ ((f ω).im - ∫ ω', (f ω').im ∂P) ^ 2) P := by
    have hsub : MemLp (fun ω ↦ (f ω).im - ∫ ω', (f ω').im ∂P) 2 P := him_mem.sub (memLp_const _)
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  have hpt (ω : Ω) : ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 =
      ((f ω).re - ∫ ω', (f ω').re ∂P) ^ 2 + ((f ω).im - ∫ ω', (f ω').im ∂P) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hre_int, him_int, sq]
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add hre_sq him_sq,
    variance_eq_integral hre_mem.aestronglyMeasurable.aemeasurable,
    variance_eq_integral him_mem.aestronglyMeasurable.aemeasurable]

theorem memLp_four_ofReal_entry_psd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    MemLp (fun ω ↦ (Z ω i j : ℂ)) 4 P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ (Z ω i j : ℂ)) P :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hZ.integrable_entry i j).aestronglyMeasurable
  rw [← MeasureTheory.integrable_norm_rpow_iff haesm (by norm_num) (by norm_num)]
  refine (hZ.integrable_pow_four_entry i j).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show Z ω i j ^ 4 = (Z ω i j ^ 2) ^ 2 by ring, ← sq_abs (Z ω i j)]
  ring

theorem indepFun_eraseCol_colVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (j : Fin n) :
    IndepFun (fun ω ↦ eraseCol j (Z ω)) (fun ω i ↦ (Z ω i j : ℂ)) P := by
  let S_rest : Finset (Fin p × Fin n) := Finset.univ.filter fun q : Fin p × Fin n ↦ q.2 ≠ j
  let S_j : Finset (Fin p × Fin n) := colBlock j
  have hdisj : Disjoint S_rest S_j := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hne : q.2 ≠ j := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
    exact hne rfl
  have hind := hZ.iIndepFun.indepFun_finset₀ S_rest S_j hdisj
    (fun q ↦ hZ.aemeasurable_entry q.1 q.2)
  let φ_rest : (S_rest → ℝ) → Matrix (Fin p) (Fin n) ℝ := fun u i k ↦
    if hk : k = j then 0 else u ⟨(i, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let φ_col : (S_j → ℝ) → (Fin p → ℂ) := fun v i ↦
    (v ⟨(i, j), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : ℂ)
  have hφ_rest : Measurable φ_rest := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ ?_
    by_cases hk : k = j
    · simp [φ_rest, hk]
    · simp only [φ_rest, hk, ↓reduceDIte]
      exact measurable_pi_apply _
  have hφ_col : Measurable φ_col :=
    measurable_pi_iff.mpr fun i ↦
      Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)
  have hcomp := hind.comp hφ_rest hφ_col
  have hleft : (φ_rest ∘ fun ω (q : S_rest) ↦ Z ω q.1.1 q.1.2) = fun ω ↦ eraseCol j (Z ω) := by
    funext ω; ext i k
    dsimp only [Function.comp_apply, φ_rest, eraseCol]
    split_ifs <;> rfl
  have hright : (φ_col ∘ fun ω (q : S_j) ↦ Z ω q.1.1 q.1.2) = fun ω i ↦ (Z ω i j : ℂ) := by
    funext ω; ext i; rfl
  rwa [hleft, hright] at hcomp

theorem iIndepFun_colVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (j : Fin n) :
    iIndepFun (fun (i : Fin p) ω ↦ (Z ω i j : ℂ)) P := by
  have hind1 : iIndepFun (fun (i : Fin p) ω ↦ Z ω i j) P :=
    hZ.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).1)
  exact hind1.comp (fun _ ↦ Complex.ofReal) (fun _ ↦ Complex.continuous_ofReal.measurable)

private lemma integral_trace_anisotropicSampleCovariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty (Fin n)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) :
    ∫ ω, (Matrix.anisotropicSampleCovariance A (Z ω)).trace ∂P = A.trace := by
  have hn_pos : 0 < n := pos_of_nonempty_fin
  have hhn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hmem2 (i : Fin p) (j : Fin n) : MemLp (fun ω ↦ Z ω i j) 2 P := by
    have h4 := (memLp_four_ofReal_entry_psd hZ i j).mono_exponent (p := 2) (by norm_num)
    simpa [Function.comp_def] using Complex.reCLM.comp_memLp' h4
  have hint_prod (a b : Fin p) (j : Fin n) : Integrable (fun ω ↦ Z ω a j * Z ω b j) P :=
    (hmem2 a j).integrable_mul (hmem2 b j)
  have hint_ab (a b : Fin p) :
      Integrable (fun ω ↦ A a b * (((n : ℝ)⁻¹ : ℝ) * ∑ j : Fin n, Z ω b j * Z ω a j)) P :=
    ((integrable_finsetSum _ fun j _ ↦ hint_prod b a j).const_mul _).const_mul _
  have htr_eq (ω : Ω) : (Matrix.anisotropicSampleCovariance A (Z ω)).trace =
      ∑ a : Fin p, ∑ b : Fin p,
        A a b * (((n : ℝ)⁻¹ : ℝ) * ∑ j : Fin n, Z ω b j * Z ω a j) := by
    rw [Matrix.anisotropicSampleCovariance_def, Matrix.trace_mul_cycle,
      CFC.sqrt_mul_sqrt_self A hA.nonneg]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sampleCovariance_apply,
      Fintype.card_fin, one_div, smul_eq_mul, star_trivial]
  simp_rw [htr_eq]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hint_ab a b, Finset.sum_eq_single a]
  · rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hint_prod a a j]
    have hsum : (∑ j : Fin n, ∫ ω, Z ω a j * Z ω a j ∂P) = (n : ℝ) := by
      have heach (j : Fin n) : ∫ ω, Z ω a j * Z ω a j ∂P = 1 := by
        simpa only [sq] using hZ.integral_sq_entry a j
      simp [heach]
    rw [hsum, inv_mul_cancel₀ hhn, mul_one, Matrix.diag_apply]
  · intro b _ hba
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hint_prod b a j]
    have hsum0 : (∑ j : Fin n, ∫ ω, Z ω b j * Z ω a j ∂P) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hind : IndepFun (fun ω ↦ Z ω b j) (fun ω ↦ Z ω a j) P :=
        hZ.iIndepFun.indepFun (show (b, j) ≠ (a, j) from fun h ↦ hba (Prod.mk.inj h).1)
      rw [hind.integral_fun_mul_eq_mul_integral
        (hZ.integrable_entry b j).aestronglyMeasurable
        (hZ.integrable_entry a j).aestronglyMeasurable,
        hZ.integral_entry b j, zero_mul]
    rw [hsum0, mul_zero, mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma trace_le_card_mul_l2_opNorm_real {A : Matrix (Fin p) (Fin p) ℝ}
    {M : ℝ} (hAM : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ M) :
    A.trace ≤ (p : ℝ) * M := by
  open scoped Matrix.Norms.L2Operator in
  have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm A
  simp only [Fintype.card_fin, Real.norm_eq_abs] at h1
  exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hAM (Nat.cast_nonneg _)))

end FixedPopHelpers

/-! ### Bounded-differences variance bounds for `m̃` and `n⁻¹ tr(A * R)` -/

section BoundedDifferencesConcentration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ}

theorem memLp_two_bounded_diff_complex
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄)
    {F : Matrix (Fin p) (Fin n) ℝ → ℂ} (hF : Measurable F)
    {C : ℝ} (hF_bd : ∀ M, ‖F M‖ ≤ C) :
    MemLp (fun ω ↦ F (Z ω)) 2 P :=
  MemLp.of_bound (hF.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ hF_bd (Z ω))

private lemma integral_norm_sub_mean_sq_le_of_col_diff
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄)
    {F : Matrix (Fin p) (Fin n) ℝ → ℂ} (hF : Measurable F)
    {C D : ℝ} (hF_bd : ∀ M, ‖F M‖ ≤ C)
    (hdiff : ∀ (j : Fin n) (M M' : Matrix (Fin p) (Fin n) ℝ),
      eraseCol j M = eraseCol j M' → ‖F M - F M'‖ ≤ D) :
    ∫ ω, ‖F (Z ω) - ∫ ω', F (Z ω') ∂P‖ ^ 2 ∂P ≤ 2 * (n : ℝ) * (D / 2) ^ 2 := by
  have hMem : MemLp (fun ω ↦ F (Z ω)) 2 P := memLp_two_bounded_diff_complex hZ hF hF_bd
  rw [integral_norm_sub_mean_sq_eq_add_variance hMem]
  let X : ∀ j : Fin n, Ω → (colBlock (p := p) j → ℝ) :=
    fun j ω q ↦ Z ω q.1.1 q.1.2
  have hX_meas : ∀ j : Fin n, AEMeasurable (X j) P :=
    fun j ↦ aemeasurable_pi_iff.mpr fun q ↦ hZ.aemeasurable_entry q.1.1 q.1.2
  have hX_indep : iIndepFun X P :=
    hZ.iIndepFun.finsets_comp (fun q ↦ hZ.aemeasurable_entry q.1 q.2)
      colBlock pairwise_disjoint_colBlock
  have hcomp (ω : Ω) : matOfCols (fun j ↦ X j ω) = Z ω := by
    ext i j; rfl
  let fRe : (∀ j : Fin n, colBlock (p := p) j → ℝ) → ℝ := fun u ↦ (F (matOfCols u)).re
  let fIm : (∀ j : Fin n, colBlock (p := p) j → ℝ) → ℝ := fun u ↦ (F (matOfCols u)).im
  have hfRe_meas : Measurable fRe :=
    Complex.continuous_re.measurable.comp (hF.comp measurable_matOfCols)
  have hfIm_meas : Measurable fIm :=
    Complex.continuous_im.measurable.comp (hF.comp measurable_matOfCols)
  have hbdRe (j : Fin n) (u u' : ∀ k : Fin n, colBlock (p := p) k → ℝ)
      (h : ∀ l, l ≠ j → u l = u' l) : |fRe u - fRe u'| ≤ D := by
    have heq := eraseCol_matOfCols_eq h
    have h1 := hdiff j (matOfCols u) (matOfCols u') heq
    have hre : |fRe u - fRe u'| ≤ ‖F (matOfCols u) - F (matOfCols u')‖ := by
      simpa [fRe] using Complex.abs_re_le_norm (F (matOfCols u) - F (matOfCols u'))
    exact hre.trans h1
  have hbdIm (j : Fin n) (u u' : ∀ k : Fin n, colBlock (p := p) k → ℝ)
      (h : ∀ l, l ≠ j → u l = u' l) : |fIm u - fIm u'| ≤ D := by
    have heq := eraseCol_matOfCols_eq h
    have h1 := hdiff j (matOfCols u) (matOfCols u') heq
    have him : |fIm u - fIm u'| ≤ ‖F (matOfCols u) - F (matOfCols u')‖ := by
      simpa [fIm] using Complex.abs_im_le_norm (F (matOfCols u) - F (matOfCols u'))
    exact him.trans h1
  have hvarRe := hX_indep.variance_le_of_bounded_differences hX_meas hfRe_meas (fun _ ↦ D) hbdRe
  have hvarIm := hX_indep.variance_le_of_bounded_differences hX_meas hfIm_meas (fun _ ↦ D) hbdIm
  have hEqRe : (fun ω ↦ fRe (fun j ↦ X j ω)) = fun ω ↦ (F (Z ω)).re := by
    funext ω; simp [fRe, hcomp]
  have hEqIm : (fun ω ↦ fIm (fun j ↦ X j ω)) = fun ω ↦ (F (Z ω)).im := by
    funext ω; simp [fIm, hcomp]
  rw [hEqRe] at hvarRe
  rw [hEqIm] at hvarIm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvarRe hvarIm
  linarith

theorem resolventTransform_anisotropic_eq_inv_card_trace [Nonempty (Fin p)]
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform
        ((Matrix.anisotropicSampleCovariance A Z).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance A Z) : Measure ℝ) z =
      ((p : ℂ)⁻¹) *
        (((Matrix.anisotropicSampleCovariance A Z).map Complex.ofReal - z • 1)⁻¹).trace := by
  have hBh := Matrix.isHermitian_anisotropicSampleCovariance A Z
  have hBch := isHermitian_map_ofReal hBh
  rw [← spectralMeasure_map_ofReal_psd hBh,
    Matrix.resolventTransform_spectralMeasure _ hBch (hBch.notMem_spectrum_of_im_ne_zero hz),
    Fintype.card_fin]

theorem norm_companion_le [Nonempty (Fin p)] [Nonempty (Fin n)] (A : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖((p : ℂ) / (n : ℂ)) *
        resolventTransform
          ((Matrix.anisotropicSampleCovariance A Z).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance A Z) : Measure ℝ) z +
        (((p : ℂ) / (n : ℂ)) - 1) / z‖ ≤ z.im⁻¹ := by
  rw [companionResolventTransform_eq_gram A Z hz.ne']
  refine (norm_resolventTransform_le hz.ne').trans_eq ?_
  simp [abs_of_pos hz, probReal_univ]

theorem measurable_companion [Nonempty (Fin p)] (A : Matrix (Fin p) (Fin p) ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    Measurable (fun Z : Matrix (Fin p) (Fin n) ℝ ↦
      ((p : ℂ) / (n : ℂ)) *
        resolventTransform
          ((Matrix.anisotropicSampleCovariance A Z).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance A Z) : Measure ℝ) z +
        (((p : ℂ) / (n : ℂ)) - 1) / z) := by
  have heq :
      (fun Z : Matrix (Fin p) (Fin n) ℝ ↦
        ((p : ℂ) / (n : ℂ)) *
          resolventTransform
            ((Matrix.anisotropicSampleCovariance A Z).spectralMeasure
              (Matrix.isHermitian_anisotropicSampleCovariance A Z) : Measure ℝ) z +
          (((p : ℂ) / (n : ℂ)) - 1) / z) =
      fun Z ↦ ((p : ℂ) / (n : ℂ)) * (((p : ℂ)⁻¹) *
        (((Matrix.anisotropicSampleCovariance A Z).map Complex.ofReal - z • 1)⁻¹).trace) +
        (((p : ℂ) / (n : ℂ)) - 1) / z :=
    funext fun Z ↦ by rw [resolventTransform_anisotropic_eq_inv_card_trace A Z hz]
  rw [heq]
  exact (((measurable_trace_matrix.comp ((measurable_resolvent_complex z).comp
    (measurable_anisotropicComplex A))).const_mul _).const_mul _).add measurable_const

/-- Bounded-differences `L²` concentration of the companion Stieltjes transform for any
deterministic population matrix `A` and standardized fourth-moment data matrix `Z`. -/
theorem integral_norm_companion_sub_mean_sq_le [Nonempty (Fin p)] [Nonempty (Fin n)]
    (A : Matrix (Fin p) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) :
    let mtilde : Ω → ℂ := fun ω ↦
      ((p : ℂ) / (n : ℂ)) *
        resolventTransform
          ((Matrix.anisotropicSampleCovariance A (Z ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance A (Z ω)) : Measure ℝ) z +
        (((p : ℂ) / (n : ℂ)) - 1) / z
    ∫ ω, ‖mtilde ω - ∫ ω', mtilde ω' ∂P‖ ^ 2 ∂P ≤ 2 / ((n : ℝ) * z.im ^ 2) := by
  intro mtilde
  let F : Matrix (Fin p) (Fin n) ℝ → ℂ := fun M ↦
    ((p : ℂ) / (n : ℂ)) *
      resolventTransform
        ((Matrix.anisotropicSampleCovariance A M).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance A M) : Measure ℝ) z +
      (((p : ℂ) / (n : ℂ)) - 1) / z
  have hF_meas : Measurable F := measurable_companion A hz.ne'
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr pos_of_nonempty_fin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr pos_of_nonempty_fin
  have hdiff (j : Fin n) (M M' : Matrix (Fin p) (Fin n) ℝ) (h : eraseCol j M = eraseCol j M') :
      ‖F M - F M'‖ ≤ 2 / ((n : ℝ) * z.im) := by
    have h1 : F M - F M' =
        ((p : ℂ) / (n : ℂ)) *
          (resolventTransform
            (((Matrix.anisotropicSampleCovariance A M).map Complex.ofReal).spectralMeasure
              (isHermitian_map_ofReal (Matrix.isHermitian_anisotropicSampleCovariance A M)) :
              Measure ℝ) z -
          resolventTransform
            (((Matrix.anisotropicSampleCovariance A M').map Complex.ofReal).spectralMeasure
              (isHermitian_map_ofReal (Matrix.isHermitian_anisotropicSampleCovariance A M')) :
              Measure ℝ) z) := by
      dsimp only [F]
      rw [spectralMeasure_map_ofReal_psd (Matrix.isHermitian_anisotropicSampleCovariance A M),
        spectralMeasure_map_ofReal_psd (Matrix.isHermitian_anisotropicSampleCovariance A M')]
      ring
    rw [h1, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hrank := Matrix.IsHermitian.norm_resolventTransform_spectralMeasure_sub_le_rank
      (isHermitian_map_ofReal (Matrix.isHermitian_anisotropicSampleCovariance A M))
      (isHermitian_map_ofReal (Matrix.isHermitian_anisotropicSampleCovariance A M')) hz.ne'
    simp only [Fintype.card_fin, abs_of_pos hz] at hrank
    have hr2 : (((Matrix.anisotropicSampleCovariance A M).map Complex.ofReal -
        (Matrix.anisotropicSampleCovariance A M').map Complex.ofReal).rank : ℝ) ≤ 2 := by
      exact_mod_cast rank_anisotropicComplex_sub_le_two A h
    calc
      (p : ℝ) / (n : ℝ) * ‖_‖ ≤ (p : ℝ) / (n : ℝ) * (2 / ((p : ℝ) * z.im)) := by
        refine mul_le_mul_of_nonneg_left (hrank.trans ?_) (by positivity)
        exact div_le_div_of_nonneg_right hr2 (by positivity)
      _ = 2 / ((n : ℝ) * z.im) := by field_simp [hp_pos.ne', hn_pos.ne', hz.ne']
  have hvar := integral_norm_sub_mean_sq_le_of_col_diff hZ hF_meas
    (fun M ↦ norm_companion_le A M hz) hdiff
  refine hvar.trans_eq ?_
  field_simp [hn_pos.ne', hz.ne']

/-- Bounded-differences `L²` concentration of `n⁻¹ tr(A * R(z))`. -/
theorem integral_norm_trace_mul_resolvent_sub_mean_sq_le [Nonempty (Fin n)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {M : ℝ} (hM : 0 ≤ M) (hAM : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ M)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) :
    let tAll : Ω → ℂ := fun ω ↦
      ((n : ℂ)⁻¹) * (A.map Complex.ofReal *
        ((Matrix.anisotropicSampleCovariance A (Z ω)).map Complex.ofReal - z • 1)⁻¹).trace
    ∫ ω, ‖tAll ω - ∫ ω', tAll ω' ∂P‖ ^ 2 ∂P ≤ 2 * M ^ 2 / ((n : ℝ) * z.im ^ 2) := by
  intro tAll
  let Ac : Matrix (Fin p) (Fin p) ℂ := A.map Complex.ofReal
  let F : Matrix (Fin p) (Fin n) ℝ → ℂ := fun Z0 ↦
    ((n : ℂ)⁻¹) *
      (Ac * ((Matrix.anisotropicSampleCovariance A Z0).map Complex.ofReal - z • 1)⁻¹).trace
  have hF_meas : Measurable F :=
    (measurable_trace_matrix.comp ((measurable_mul_left_matrix Ac).comp
      ((measurable_resolvent_complex z).comp (measurable_anisotropicComplex A)))).const_mul _
  have hAc_op : open scoped Matrix.Norms.L2Operator in ‖Ac‖ ≤ M := by
    open scoped Matrix.Norms.L2Operator in
    rw [l2_opNorm_map_ofReal hA.isHermitian]
    exact hAM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr pos_of_nonempty_fin
  have hF_bd (Z0 : Matrix (Fin p) (Fin n) ℝ) : ‖F Z0‖ ≤ (p : ℝ) * M / ((n : ℝ) * z.im) := by
    open scoped Matrix.Norms.L2Operator in
    dsimp only [F]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hBh := isHermitian_map_ofReal (Matrix.isHermitian_anisotropicSampleCovariance A Z0)
    have htr := Matrix.norm_trace_le_card_mul_l2_opNorm
      (Ac * ((Matrix.anisotropicSampleCovariance A Z0).map Complex.ofReal - z • 1)⁻¹)
    simp only [Fintype.card_fin] at htr
    have hmul : ‖Ac * ((Matrix.anisotropicSampleCovariance A Z0).map Complex.ofReal - z • 1)⁻¹‖ ≤
        M * z.im⁻¹ := by
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul hAc_op ?_ (norm_nonneg _) hM
      simpa only [RCLike.im_to_complex, abs_of_pos hz] using
        hBh.l2_opNorm_inv_sub_smul_one_le hz.ne'
    calc
      (n : ℝ)⁻¹ * ‖_‖ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (M * z.im⁻¹)) :=
        mul_le_mul_of_nonneg_left (htr.trans (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)))
          (by positivity)
      _ = (p : ℝ) * M / ((n : ℝ) * z.im) := by ring
  have hdiff (j : Fin n) (Z1 Z2 : Matrix (Fin p) (Fin n) ℝ) (h : eraseCol j Z1 = eraseCol j Z2) :
      ‖F Z1 - F Z2‖ ≤ 2 * M / ((n : ℝ) * z.im) := by
    open scoped Matrix.Norms.L2Operator in
    have hsub : F Z1 - F Z2 = ((n : ℂ)⁻¹) *
        (Ac * (((Matrix.anisotropicSampleCovariance A Z1).map Complex.ofReal - z • 1)⁻¹ -
          ((Matrix.anisotropicSampleCovariance A Z2).map Complex.ofReal - z • 1)⁻¹)).trace := by
      dsimp only [F]
      rw [← mul_sub, ← Matrix.trace_sub, ← Matrix.mul_sub]
    rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
    have hbd := norm_trace_mul_inv_sub_smul_one_sub_le_psd (D := Ac)
      (isHermitian_map_ofReal (Matrix.isHermitian_anisotropicSampleCovariance A Z1))
      (isHermitian_map_ofReal (Matrix.isHermitian_anisotropicSampleCovariance A Z2)) hz.ne'
    rw [abs_of_pos hz] at hbd
    have hr2 : (((Matrix.anisotropicSampleCovariance A Z1).map Complex.ofReal -
        (Matrix.anisotropicSampleCovariance A Z2).map Complex.ofReal).rank : ℝ) ≤ 2 := by
      exact_mod_cast rank_anisotropicComplex_sub_le_two A h
    calc
      (n : ℝ)⁻¹ * ‖_‖ ≤ (n : ℝ)⁻¹ * (2 * M / z.im) := by
        refine mul_le_mul_of_nonneg_left (hbd.trans ?_) (by positivity)
        exact div_le_div_of_nonneg_right
          (mul_le_mul hr2 hAc_op (norm_nonneg _) (by positivity)) hz.le
      _ = 2 * M / ((n : ℝ) * z.im) := by ring
  have hvar := integral_norm_sub_mean_sq_le_of_col_diff hZ hF_meas hF_bd hdiff
  refine hvar.trans_eq ?_
  field_simp [hn_pos.ne', hz.ne']

end BoundedDifferencesConcentration

/-! ### Uniform Herglotz and positive imaginary-part bounds on `w := E[m̃]` -/

section MeanCompanionSpec

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]

private lemma integrable_id_spectralMeasure {q : ℕ} [Nonempty (Fin q)]
    (B : Matrix (Fin q) (Fin q) ℝ) (hB : B.IsHermitian) :
    Integrable (fun t : ℝ ↦ t) (B.spectralMeasure hB : Measure ℝ) := by
  let C : ℝ := ∑ i : Fin q, |hB.eigenvalues i|
  refine Integrable.of_bound aestronglyMeasurable_id C ?_
  rw [ae_iff]
  have hmeas : MeasurableSet {t : ℝ | ¬‖t‖ ≤ C} :=
    (measurableSet_le continuous_norm.measurable measurable_const).compl
  rw [Matrix.spectralMeasure_apply B hB hmeas]
  have hsum0 :
      ∑ i : Fin q, ({t : ℝ | ¬‖t‖ ≤ C}).indicator (1 : ℝ → ℝ≥0∞) (hB.eigenvalues i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hle : |hB.eigenvalues i| ≤ C :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (hB.eigenvalues j)) (Finset.mem_univ i)
    simp [hle]
  rw [hsum0, mul_zero]

/-- Uniform Herglotz properties and quantitative imaginary-part lower bound for the expected
companion Stieltjes transform `w = ∫ m̃ dP`. -/
theorem mean_companion_spec
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {M : ℝ} (hM : 0 ≤ M) (hAM : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ M)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) :
    let mtilde : Ω → ℂ := fun ω ↦
      ((p : ℂ) / (n : ℂ)) *
        resolventTransform
          ((Matrix.anisotropicSampleCovariance A (Z ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance A (Z ω)) : Measure ℝ) z +
        (((p : ℂ) / (n : ℂ)) - 1) / z
    let w : ℂ := ∫ ω, mtilde ω ∂P
    let c₀ : ℝ := z.im / ((2 * ((p : ℝ) / (n : ℝ)) * M + 1 + |z.re|) ^ 2 + z.im ^ 2)
    0 < w.im ∧ 0 ≤ (z * w).im ∧ z.im ≤ (-w⁻¹).im ∧ c₀ / 2 ≤ w.im ∧ ‖w‖ ≤ z.im⁻¹ := by
  intro mtilde w c₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr pos_of_nonempty_fin
  have hmt_mem : MemLp mtilde 2 P :=
    memLp_two_bounded_diff_complex hZ (measurable_companion A hz.ne')
      (fun Z0 ↦ norm_companion_le A Z0 hz)
  have hmt_int : Integrable mtilde P := hmt_mem.integrable one_le_two
  let X (ω : Ω) : Matrix (Fin p) (Fin n) ℝ :=
    ((Real.sqrt (n : ℝ))⁻¹) • (CFC.sqrt A * Z ω)
  let Btilde (ω : Ω) : Matrix (Fin n) (Fin n) ℝ := (X ω)ᴴ * X ω
  have hBtilde_psd (ω : Ω) : (Btilde ω).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self (X ω)
  have hmt_gram (ω : Ω) : mtilde ω =
      resolventTransform
        ((Btilde ω).spectralMeasure (Matrix.isHermitian_conjTranspose_mul_self (X ω)) :
          Measure ℝ) z :=
    companionResolventTransform_eq_gram A (Z ω) hz.ne'
  have hpt (ω : Ω) :
      0 < (mtilde ω).im ∧ 0 ≤ (z * mtilde ω).im ∧
        z.im * ‖mtilde ω‖ ^ 2 ≤ (mtilde ω).im := by
    rw [hmt_gram ω]
    exact resolventTransform_properties_of_support_nonneg
      ((hBtilde_psd ω).ae_mem_Ici_spectralMeasure) hz
  have hw_im_eq : w.im = ∫ ω, (mtilde ω).im ∂P := by
    simpa [w] using (Complex.imCLM.integral_comp_comm hmt_int).symm
  have hzw_im_nn : 0 ≤ (z * w).im := by
    have hswap : (z * w).im = ∫ ω, (z * mtilde ω).im ∂P := by
      dsimp only [w]
      rw [← integral_const_mul]
      simpa using (Complex.imCLM.integral_comp_comm (hmt_int.const_mul z)).symm
    rw [hswap]
    exact integral_nonneg fun ω ↦ (hpt ω).2.1
  have hw_norm_le : ‖w‖ ≤ z.im⁻¹ := by
    dsimp only [w]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦
      norm_companion_le A (Z ω) hz)).trans_eq (by rw [probReal_univ, mul_one])
  set K : ℝ := ((p : ℝ) / (n : ℝ)) * M
  set L : ℝ := 2 * K + 1
  have hK_nn : 0 ≤ K := by positivity
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hc₀_pos : 0 < c₀ := div_pos hz (by positivity)
  have htr_Btilde (ω : Ω) : (Btilde ω).trace =
      (Matrix.anisotropicSampleCovariance A (Z ω)).trace := by
    dsimp only [Btilde]
    rw [Matrix.trace_mul_comm]
    congr 1
    dsimp only [X]
    rw [Matrix.anisotropicSampleCovariance_eq_sampleCovariance_mul, Matrix.sampleCovariance_def,
      conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt hn_pos.le, one_div, Fintype.card_fin]
  have hpt_lower (ω : Ω) :
      c₀ * (1 - ((n : ℝ)⁻¹ * (Matrix.anisotropicSampleCovariance A (Z ω)).trace) / L) ≤
        (mtilde ω).im := by
    rw [hmt_gram ω]
    let μ : Measure ℝ :=
      ((Btilde ω).spectralMeasure (Matrix.isHermitian_conjTranspose_mul_self (X ω)) : Measure ℝ)
    have hsupp : ∀ᵐ t ∂μ, 0 ≤ t := (hBtilde_psd ω).ae_mem_Ici_spectralMeasure
    have hint_res : Integrable (resolvent (R := ℝ) z) μ :=
      integrable_resolvent_of_im_ne_zero hz.ne'
    have him_int : (resolventTransform μ z).im =
        ∫ t : ℝ, z.im / Complex.normSq ((t : ℂ) - z) ∂μ := by
      rw [resolventTransform_apply]
      have hswap : (∫ t : ℝ, resolvent (R := ℝ) z t ∂μ).im =
          ∫ t : ℝ, (resolvent (R := ℝ) z t).im ∂μ := by
        simpa using (Complex.imCLM.integral_comp_comm hint_res).symm
      rw [hswap]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [resolvent, Ring.inverse_eq_inv', Complex.inv_im, Complex.normSq_apply]
    have hmean_t : ∫ t : ℝ, t ∂μ =
        (n : ℝ)⁻¹ * (Matrix.anisotropicSampleCovariance A (Z ω)).trace := by
      have h1 := Matrix.integral_pow_spectralMeasure (Btilde ω)
        (Matrix.isHermitian_conjTranspose_mul_self (X ω)) 1
      simpa only [pow_one, Fintype.card_fin, RCLike.re_to_real, htr_Btilde ω] using h1
    have htid : Integrable (fun t : ℝ ↦ t) μ :=
      integrable_id_spectralMeasure (Btilde ω) (Matrix.isHermitian_conjTranspose_mul_self (X ω))
    have hlin_int : Integrable (fun t : ℝ ↦ c₀ * (1 - t / L)) μ :=
      ((integrable_const (1 : ℝ)).sub (htid.div_const L)).const_mul c₀
    have hker_int : Integrable (fun t : ℝ ↦ z.im / Complex.normSq ((t : ℂ) - z)) μ := by
      refine (Complex.imCLM.integrable_comp hint_res).congr (ae_of_all _ fun t ↦ ?_)
      simp [resolvent, Ring.inverse_eq_inv', Complex.inv_im, Complex.normSq_apply]
    have hpt_t : ∀ᵐ (t : ℝ) ∂μ, c₀ * (1 - t / L) ≤ z.im / Complex.normSq ((t : ℂ) - z) := by
      filter_upwards [hsupp] with t ht
      by_cases htL : L ≤ t
      · have hnonpos : 1 - t / L ≤ 0 := by
          have : 1 ≤ t / L := (one_le_div hL_pos).mpr htL
          linarith
        exact (mul_nonpos_of_nonneg_of_nonpos hc₀_pos.le hnonpos).trans
          (div_nonneg hz.le (Complex.normSq_nonneg _))
      · push Not at htL
        have hnsq_le : Complex.normSq ((t : ℂ) - z) ≤ (L + |z.re|) ^ 2 + z.im ^ 2 := by
          rw [Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
            zero_sub, mul_neg, neg_mul, neg_neg]
          have habs : |t - z.re| ≤ L + |z.re| :=
            (abs_sub t z.re).trans (by rw [abs_of_nonneg ht]; linarith)
          have hsq : (t - z.re) ^ 2 ≤ (L + |z.re|) ^ 2 := by
            rw [← sq_abs (t - z.re)]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          nlinarith
        have hnsq_pos : 0 < Complex.normSq ((t : ℂ) - z) := by
          rw [Complex.normSq_pos]
          exact fun h ↦ hz.ne' (by simpa using (congrArg Complex.im h).symm)
        have hL_eq : L = 2 * ((p : ℝ) / (n : ℝ)) * M + 1 := by dsimp only [L, K]; ring
        rw [hL_eq] at hnsq_le
        have hc₀_le : c₀ ≤ z.im / Complex.normSq ((t : ℂ) - z) :=
          div_le_div_of_nonneg_left hz.le hnsq_pos hnsq_le
        have h1_le : c₀ * (1 - t / L) ≤ c₀ := by
          have : 0 ≤ t / L := div_nonneg ht hL_pos.le
          nlinarith
        exact h1_le.trans hc₀_le
    have hmono := integral_mono_ae hlin_int hker_int hpt_t
    rw [← him_int] at hmono
    refine le_trans ?_ hmono
    rw [integral_const_mul, integral_sub (integrable_const _) (htid.div_const L),
      integral_const, probReal_univ, one_smul, integral_div, hmean_t]
  have htr_int : Integrable (fun ω ↦ (Matrix.anisotropicSampleCovariance A (Z ω)).trace) P := by
    have hmem2 (i : Fin p) (j : Fin n) : MemLp (fun ω ↦ Z ω i j) 2 P := by
      have h4 := (memLp_four_ofReal_entry_psd hZ i j).mono_exponent (p := 2) (by norm_num)
      simpa [Function.comp_def] using Complex.reCLM.comp_memLp' h4
    have htr_eq (ω : Ω) : (Matrix.anisotropicSampleCovariance A (Z ω)).trace =
        ∑ a : Fin p, ∑ b : Fin p,
          A a b * (((n : ℝ)⁻¹ : ℝ) * ∑ j : Fin n, Z ω b j * Z ω a j) := by
      rw [Matrix.anisotropicSampleCovariance_def, Matrix.trace_mul_cycle,
        CFC.sqrt_mul_sqrt_self A hA.nonneg]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sampleCovariance_apply,
        Fintype.card_fin, one_div, smul_eq_mul, star_trivial]
    simp_rw [htr_eq]
    exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      ((integrable_finsetSum _ fun j _ ↦
        (hmem2 b j).integrable_mul (hmem2 a j)).const_mul _).const_mul _
  have hw_im_lower : c₀ / 2 ≤ w.im := by
    rw [hw_im_eq]
    have hsub_int : Integrable (fun ω ↦
        1 - ((n : ℝ)⁻¹ * (Matrix.anisotropicSampleCovariance A (Z ω)).trace) / L) P :=
      (integrable_const (1 : ℝ)).sub ((htr_int.const_mul (n : ℝ)⁻¹).div_const L)
    have hmono := integral_mono (hsub_int.const_mul c₀)
      (Complex.imCLM.integrable_comp hmt_int) hpt_lower
    have him_eq : (∫ ω, Complex.imCLM (mtilde ω) ∂P) = ∫ ω, (mtilde ω).im ∂P := rfl
    rw [him_eq, integral_const_mul,
      integral_sub (integrable_const _) ((htr_int.const_mul (n : ℝ)⁻¹).div_const L),
      integral_const, probReal_univ, one_smul, integral_div, integral_const_mul,
      integral_trace_anisotropicSampleCovariance hA hZ] at hmono
    have htr_le : (n : ℝ)⁻¹ * A.trace ≤ K := by
      calc
        (n : ℝ)⁻¹ * A.trace ≤ (n : ℝ)⁻¹ * ((p : ℝ) * M) :=
          mul_le_mul_of_nonneg_left (trace_le_card_mul_l2_opNorm_real hAM) (by positivity)
        _ = K := by dsimp only [K]; ring
    have hfrac : ((n : ℝ)⁻¹ * A.trace) / L ≤ K / L := div_le_div_of_nonneg_right htr_le hL_pos.le
    have hhalf : (1 : ℝ) / 2 ≤ 1 - K / L := by
      rw [div_le_iff₀ zero_lt_two]
      have : K / L ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL_pos zero_lt_two]
        dsimp only [L]; linarith
      linarith
    calc
      c₀ / 2 = c₀ * (1 / 2) := by ring
      _ ≤ c₀ * (1 - K / L) := mul_le_mul_of_nonneg_left hhalf hc₀_pos.le
      _ ≤ c₀ * (1 - ((n : ℝ)⁻¹ * A.trace) / L) :=
        mul_le_mul_of_nonneg_left (by linarith) hc₀_pos.le
      _ ≤ ∫ ω, (mtilde ω).im ∂P := hmono
  have hw_im_pos : 0 < w.im := (half_pos hc₀_pos).trans_le hw_im_lower
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hw_im_pos; exact lt_irrefl _ hw_im_pos
  have hneg_inv_im : z.im ≤ (-w⁻¹).im := by
    have hcs : z.im * ‖w‖ ^ 2 ≤ w.im := by
      have h1 : ‖w‖ ^ 2 ≤ ∫ ω, ‖mtilde ω‖ ^ 2 ∂P := by
        have hle := norm_integral_le_sqrt_integral_norm_sq hmt_mem
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
          (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _))
      calc
        z.im * ‖w‖ ^ 2 ≤ z.im * ∫ ω, ‖mtilde ω‖ ^ 2 ∂P := mul_le_mul_of_nonneg_left h1 hz.le
        _ = ∫ ω, z.im * ‖mtilde ω‖ ^ 2 ∂P := (integral_const_mul _ _).symm
        _ ≤ ∫ ω, (mtilde ω).im ∂P :=
          integral_mono (((memLp_two_iff_integrable_sq_norm
            hmt_mem.aestronglyMeasurable).1 hmt_mem).const_mul z.im)
            (Complex.imCLM.integrable_comp hmt_int) (fun ω ↦ (hpt ω).2.2)
        _ = w.im := hw_im_eq.symm
    simp only [Complex.neg_im, Complex.inv_im, neg_div, neg_neg, Complex.normSq_eq_norm_sq]
    rw [le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))]
    exact hcs
  exact ⟨hw_im_pos, hzw_im_nn, hneg_inv_im, hw_im_lower, hw_norm_le⟩

end MeanCompanionSpec

end ProbabilityTheory
