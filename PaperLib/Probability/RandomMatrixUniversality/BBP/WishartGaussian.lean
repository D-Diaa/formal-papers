module

public import PaperLib.Probability.RandomMatrixUniversality.SilversteinResolvent
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartSpectral

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Canonical Gaussian Sample Covariance Ensembles and Smooth Trigonometric Interpolation

This module constructs the canonical standard real (`β = 1`) and complex (`β = 2`) Gaussian sample
covariance data matrices on `stdRealMatrixMeasure` and `stdComplexMatrixMeasure`, proves they
satisfy `IsSampleCovarianceDataEnsemble` and `IsRealDataEnsemble` / `IsComplexDataEnsemble` with
an explicit uniform moment bound `gaussianMomentBound`, and establishes that smooth trigonometric
interpolation `trigInterpMatrix θ X G = (cos θ : ℂ) • X + (sin θ : ℂ) • G` on the product
space preserves `IsSampleCovarianceDataEnsemble` (with a `θ`-independent moment bound) as well as
real and complex symmetry classes.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Canonical real and complex Gaussian data matrices -/

section CanonicalGaussianEnsembles

/-- Canonical standard real Gaussian sample covariance data matrix
`((√n)⁻¹ : ℂ) • X.map Complex.ofReal` on `Matrix (Fin p) (Fin n) ℝ`. -/
def realGaussianDataMatrix (p n : ℕ) (X : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin n) ℂ :=
  (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) • X.map Complex.ofReal

/-- Definitional expansion of `ProbabilityTheory.realGaussianDataMatrix`. -/
theorem realGaussianDataMatrix_def (p n : ℕ) (X : Matrix (Fin p) (Fin n) ℝ) :
    realGaussianDataMatrix p n X =
      (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) • X.map Complex.ofReal := (rfl)

/-- Canonical standard complex Gaussian sample covariance data matrix
`((√(2 * n))⁻¹ : ℂ) • X` on `Matrix (Fin p) (Fin n) ℂ` (entry variance `n⁻¹` under
`stdComplexMatrixMeasure p n`). -/
def complexGaussianDataMatrix (p n : ℕ) (X : Matrix (Fin p) (Fin n) ℂ) :
    Matrix (Fin p) (Fin n) ℂ :=
  (((Real.sqrt (2 * (n : ℝ)))⁻¹ : ℝ) : ℂ) • X

/-- Definitional expansion of `ProbabilityTheory.complexGaussianDataMatrix`. -/
theorem complexGaussianDataMatrix_def (p n : ℕ) (X : Matrix (Fin p) (Fin n) ℂ) :
    complexGaussianDataMatrix p n X =
      (((Real.sqrt (2 * (n : ℝ)))⁻¹ : ℝ) : ℂ) • X := (rfl)

/-- Explicit uniform `q`-th moment bound shared by standard real and complex Gaussian ensembles:
`2 ^ (q + 1) * ∫ |x|^q dN(0, 1) + 1`. -/
def gaussianMomentBound (q : ℕ) : ℝ :=
  (2 : ℝ) ^ (q + 1) * (∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) + 1

/-- Definitional expansion of `ProbabilityTheory.gaussianMomentBound`. -/
theorem gaussianMomentBound_def (q : ℕ) :
    gaussianMomentBound q =
      (2 : ℝ) ^ (q + 1) * (∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) + 1 := (rfl)

/-- `gaussianMomentBound q` is strictly positive for every `q : ℕ`. -/
theorem gaussianMomentBound_pos (q : ℕ) : 0 < gaussianMomentBound q := by
  rw [gaussianMomentBound_def]
  have hnn : 0 ≤ ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1 :=
    integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) q
  positivity

private lemma integral_comp_mp {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg]

private lemma integrable_comp_mp {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → E} (hg : Integrable g ν) :
    Integrable (fun x ↦ g (f x)) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving hf)

private lemma measurePreserving_entry_pi {α : Type*} [MeasurableSpace α] (p n : ℕ)
    (ν : Measure α) [IsProbabilityMeasure ν] (i : Fin p) (j : Fin n) :
    MeasurePreserving (fun X : Fin p → Fin n → α ↦ X i j)
      (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ ν) ν :=
  (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ν) j).comp
    (MeasureTheory.measurePreserving_eval (fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ ν) i)

private lemma iIndepFun_entries_pi {α : Type*} [MeasurableSpace α] (p n : ℕ)
    (ν : Measure α) [IsProbabilityMeasure ν] :
    iIndepFun (fun idx : Fin p × Fin n ↦ fun X : Fin p → Fin n → α ↦ X idx.1 idx.2)
      (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ ν) := by
  let uncurry : (Fin p → Fin n → α) → (Fin p × Fin n → α) := fun X ij ↦ X ij.1 ij.2
  have hu_meas : Measurable uncurry :=
    measurable_pi_iff.mpr fun ij ↦ (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  have hu_mp : MeasurePreserving uncurry
      (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ ν)
      (Measure.pi fun _ : Fin p × Fin n ↦ ν) :=
    ⟨hu_meas, map_pi_uncurry p n ν⟩
  have hpi : iIndepFun (fun idx : Fin p × Fin n ↦ fun f : Fin p × Fin n → α ↦ f idx)
      (Measure.pi fun _ : Fin p × Fin n ↦ ν) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
  intro S sets hsets
  have hS : ∀ idx ∈ S, (fun X : Fin p → Fin n → α ↦ X idx.1 idx.2) ⁻¹' sets idx =
      uncurry ⁻¹' ((fun f : Fin p × Fin n → α ↦ f idx) ⁻¹' sets idx) := fun _ _ ↦ rfl
  have hpre :
      (⋂ idx ∈ S, (fun X : Fin p → Fin n → α ↦ X idx.1 idx.2) ⁻¹' sets idx) =
      uncurry ⁻¹'
        (⋂ idx ∈ S, (fun f : Fin p × Fin n → α ↦ f idx) ⁻¹' sets idx) := by
    ext X; simp [uncurry]
  have hmeas_inter :
      MeasurableSet (⋂ idx ∈ S, (fun f : Fin p × Fin n → α ↦ f idx) ⁻¹' sets idx) :=
    MeasurableSet.biInter S.countable_toSet fun idx hidx ↦
      (hsets idx hidx).preimage (measurable_pi_apply idx)
  rw [hpre, hu_mp.measure_preimage hmeas_inter.nullMeasurableSet, hpi S hsets]
  refine Finset.prod_congr rfl fun idx hidx ↦ ?_
  rw [hS idx hidx, hu_mp.measure_preimage
    ((hsets idx hidx).preimage (measurable_pi_apply idx)).nullMeasurableSet]

private lemma integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simpa [integral_id_gaussianReal] using hv

private lemma integral_ofReal_gaussianReal_zero_one :
    ∫ x : ℝ, (x : ℂ) ∂gaussianReal 0 1 = 0 := by
  have h := Complex.ofRealCLM.integral_comp_comm
    ((memLp_id_gaussianReal' 1 ENNReal.one_ne_top (μ := 0) (v := 1)).integrable le_rfl)
  simpa [integral_id_gaussianReal] using h

private lemma add_pow_le_two_pow_mul_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ q ≤ (2 * max a b) ^ q := pow_le_pow_left₀ (by linarith) h1 q
  rw [mul_pow] at h2
  have h3 : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha q]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb q]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

private lemma complexPair_measurePreserving :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) stdComplexGaussian := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
    have h : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
        fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      ext ⟨a, b⟩; simp [Complex.ext_iff]
    rw [h]; fun_prop
  exact ⟨hmeas, by rw [stdComplexGaussian_def]⟩

/-- The canonical real Gaussian ensemble `realGaussianDataMatrix (pDim n) n` under
`stdRealMatrixMeasure (pDim n) n` satisfies `IsSampleCovarianceDataEnsemble` with moment bound
`gaussianMomentBound`. -/
theorem isSampleCovarianceDataEnsemble_realGaussianDataMatrix {pDim : ℕ → ℕ}
    (hp : ∀ n ≥ 1, 1 ≤ pDim n) :
    IsSampleCovarianceDataEnsemble (fun n ↦ stdRealMatrixMeasure (pDim n) n) pDim
      (fun n X ↦ realGaussianDataMatrix (pDim n) n X) gaussianMomentBound := by
  rw [isSampleCovarianceDataEnsemble_def]
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hmp_entry (i : Fin (pDim n)) (j : Fin n) :
      MeasurePreserving (fun X : Matrix (Fin (pDim n)) (Fin n) ℝ ↦ X i j)
        (stdRealMatrixMeasure (pDim n) n) (gaussianReal 0 1) := by
    simp only [stdRealMatrixMeasure_def, stdRealVecMeasure_def]
    exact measurePreserving_entry_pi (pDim n) n (gaussianReal 0 1) i j
  have hentry_eq (X : Matrix (Fin (pDim n)) (Fin n) ℝ) (i : Fin (pDim n)) (j : Fin n) :
      realGaussianDataMatrix (pDim n) n X i j =
        (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * (X i j : ℂ) := by
    simp [realGaussianDataMatrix_def]
  refine ⟨hp n hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp_rw [hentry_eq]
    exact (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (hmp_entry i j).measurable)).aemeasurable
  · have hind := iIndepFun_entries_pi (pDim n) n (gaussianReal 0 1)
    have hcomp := hind.comp (fun _ : Fin (pDim n) × Fin n ↦
        fun x : ℝ ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * (x : ℂ))
      (fun _ ↦ measurable_const.mul Complex.continuous_ofReal.measurable)
    have hfun : (fun idx : Fin (pDim n) × Fin n ↦
        fun X : Matrix (Fin (pDim n)) (Fin n) ℝ ↦
          realGaussianDataMatrix (pDim n) n X idx.1 idx.2) =
        (fun idx : Fin (pDim n) × Fin n ↦
          (fun x : ℝ ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * (x : ℂ)) ∘
            (fun X : Fin (pDim n) → Fin n → ℝ ↦ X idx.1 idx.2)) := by
      ext idx X; exact hentry_eq X idx.1 idx.2
    rw [hfun]
    simp only [stdRealMatrixMeasure_def, stdRealVecMeasure_def]
    exact hcomp
  · intro i j
    simp_rw [hentry_eq]
    rw [integral_const_mul,
      integral_comp_mp (hmp_entry i j) (g := fun x : ℝ ↦ (x : ℂ))
        Complex.continuous_ofReal.measurable.aestronglyMeasurable,
      integral_ofReal_gaussianReal_zero_one, mul_zero]
  · intro i j
    have hnorm : ∀ X : Matrix (Fin (pDim n)) (Fin n) ℝ,
        ‖realGaussianDataMatrix (pDim n) n X i j‖ ^ 2 =
          (n : ℝ)⁻¹ * (X i j) ^ 2 := fun X ↦ by
      rw [hentry_eq, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hsqn.le), Real.norm_eq_abs, mul_pow, inv_pow,
        Real.sq_sqrt hn0.le, sq_abs]
    simp_rw [hnorm]
    rw [integral_const_mul,
      integral_comp_mp (hmp_entry i j) (g := fun x : ℝ ↦ x ^ 2)
        (continuous_pow 2).measurable.aestronglyMeasurable,
      integral_sq_gaussianReal_zero_one, mul_one]
  · intro q hq
    refine ⟨gaussianMomentBound_pos q, fun i j ↦ ?_⟩
    have hscaled : ∀ X : Matrix (Fin (pDim n)) (Fin n) ℝ,
        ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * realGaussianDataMatrix (pDim n) n X i j =
          (X i j : ℂ) := fun X ↦ by
      rw [hentry_eq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hsqn.ne',
        Complex.ofReal_one, one_mul]
    simp_rw [hscaled]
    have hmem_real : MemLp (fun x : ℝ ↦ (x : ℂ)) q (gaussianReal 0 1) := by
      have hm : MemLp (id : ℝ → ℝ) (q : ℝ≥0∞) (gaussianReal 0 1) :=
        memLp_id_gaussianReal' (q : ℝ≥0∞) (ENNReal.natCast_ne_top q)
      refine hm.mono Complex.continuous_ofReal.measurable.aestronglyMeasurable ?_
      exact Eventually.of_forall fun x ↦ by simp
    refine ⟨hmem_real.comp_measurePreserving (hmp_entry i j), ?_⟩
    have hnorm_q : ∀ X : Matrix (Fin (pDim n)) (Fin n) ℝ,
        ‖(X i j : ℂ)‖ ^ q = |X i j| ^ q := fun X ↦ by simp
    simp_rw [hnorm_q]
    rw [integral_comp_mp (hmp_entry i j)
        (continuous_abs.measurable.pow_const q).aestronglyMeasurable,
      gaussianMomentBound_def]
    have hnn : 0 ≤ ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1 :=
      integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) q
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (q + 1) := one_le_pow₀ (by norm_num)
    nlinarith

/-- `realGaussianDataMatrix` satisfies `IsRealDataEnsemble`. -/
theorem isRealDataEnsemble_realGaussianDataMatrix (pDim : ℕ → ℕ) :
    IsRealDataEnsemble pDim (fun n X ↦ realGaussianDataMatrix (pDim n) n X) := by
  rw [isRealDataEnsemble_def]
  intro n _ X i j
  simp [realGaussianDataMatrix_def]

/-- The canonical complex Gaussian ensemble `complexGaussianDataMatrix (pDim n) n` under
`stdComplexMatrixMeasure (pDim n) n` satisfies `IsSampleCovarianceDataEnsemble` with moment bound
`gaussianMomentBound`. -/
theorem isSampleCovarianceDataEnsemble_complexGaussianDataMatrix {pDim : ℕ → ℕ}
    (hp : ∀ n ≥ 1, 1 ≤ pDim n) :
    IsSampleCovarianceDataEnsemble (fun n ↦ stdComplexMatrixMeasure (pDim n) n) pDim
      (fun n X ↦ complexGaussianDataMatrix (pDim n) n X) gaussianMomentBound := by
  rw [isSampleCovarianceDataEnsemble_def]
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq2n : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hmp_entry (i : Fin (pDim n)) (j : Fin n) :
      MeasurePreserving (fun X : Matrix (Fin (pDim n)) (Fin n) ℂ ↦ X i j)
        (stdComplexMatrixMeasure (pDim n) n) stdComplexGaussian := by
    simp only [stdComplexMatrixMeasure_def, stdComplexVecMeasure_def]
    exact measurePreserving_entry_pi (pDim n) n stdComplexGaussian i j
  have hentry_eq (X : Matrix (Fin (pDim n)) (Fin n) ℂ) (i : Fin (pDim n)) (j : Fin n) :
      complexGaussianDataMatrix (pDim n) n X i j =
        (((Real.sqrt (2 * (n : ℝ)))⁻¹ : ℝ) : ℂ) * X i j := by
    simp [complexGaussianDataMatrix_def]
  have hint_g1 : Integrable (fun x : ℝ ↦ (x : ℂ)) (gaussianReal 0 1) := by
    have hm : MemLp (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
      memLp_id_gaussianReal' 1 ENNReal.one_ne_top
    exact (hm.mono Complex.continuous_ofReal.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp)).integrable le_rfl
  have hint_g2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  refine ⟨hp n hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp_rw [hentry_eq]
    exact (measurable_const.mul (hmp_entry i j).measurable).aemeasurable
  · have hind := iIndepFun_entries_pi (pDim n) n stdComplexGaussian
    have hcomp := hind.comp (fun _ : Fin (pDim n) × Fin n ↦
        fun z : ℂ ↦ (((Real.sqrt (2 * (n : ℝ)))⁻¹ : ℝ) : ℂ) * z)
      (fun _ ↦ measurable_const.mul measurable_id)
    have hfun : (fun idx : Fin (pDim n) × Fin n ↦
        fun X : Matrix (Fin (pDim n)) (Fin n) ℂ ↦
          complexGaussianDataMatrix (pDim n) n X idx.1 idx.2) =
        (fun idx : Fin (pDim n) × Fin n ↦
          (fun z : ℂ ↦ (((Real.sqrt (2 * (n : ℝ)))⁻¹ : ℝ) : ℂ) * z) ∘
            (fun X : Fin (pDim n) → Fin n → ℂ ↦ X idx.1 idx.2)) := by
      ext idx X; exact hentry_eq X idx.1 idx.2
    rw [hfun]
    simp only [stdComplexMatrixMeasure_def, stdComplexVecMeasure_def]
    exact hcomp
  · intro i j
    simp_rw [hentry_eq]
    rw [integral_const_mul,
      integral_comp_mp (hmp_entry i j) (g := fun z : ℂ ↦ z)
        measurable_id.aestronglyMeasurable,
      ← integral_comp_mp complexPair_measurePreserving (g := fun z : ℂ ↦ z)
        measurable_id.aestronglyMeasurable]
    have heq : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
        fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      ext ⟨a, b⟩; simp [Complex.ext_iff]
    rw [heq,
      integral_add (integrable_comp_mp MeasureTheory.measurePreserving_fst hint_g1)
        (integrable_comp_mp MeasureTheory.measurePreserving_snd (hint_g1.mul_const Complex.I)),
      integral_comp_mp MeasureTheory.measurePreserving_fst (g := fun x : ℝ ↦ (x : ℂ))
        Complex.continuous_ofReal.measurable.aestronglyMeasurable,
      integral_comp_mp MeasureTheory.measurePreserving_snd
        (g := fun x : ℝ ↦ (x : ℂ) * Complex.I)
        (Complex.continuous_ofReal.measurable.mul_const Complex.I).aestronglyMeasurable,
      integral_mul_const, integral_ofReal_gaussianReal_zero_one]
    simp
  · intro i j
    have hnorm : ∀ X : Matrix (Fin (pDim n)) (Fin n) ℂ,
        ‖complexGaussianDataMatrix (pDim n) n X i j‖ ^ 2 =
          (2 * (n : ℝ))⁻¹ * ‖X i j‖ ^ 2 := fun X ↦ by
      rw [hentry_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hsq2n.le), mul_pow, inv_pow,
        Real.sq_sqrt (by positivity)]
    simp_rw [hnorm]
    rw [integral_const_mul,
      integral_comp_mp (hmp_entry i j) (g := fun z : ℂ ↦ ‖z‖ ^ 2)
        (continuous_norm.measurable.pow_const 2).aestronglyMeasurable,
      ← integral_comp_mp complexPair_measurePreserving (g := fun z : ℂ ↦ ‖z‖ ^ 2)
        (continuous_norm.measurable.pow_const 2).aestronglyMeasurable]
    have hsq : ∀ p : ℝ × ℝ,
        ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := fun ⟨a, b⟩ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp_rw [hsq]
    rw [integral_add (integrable_comp_mp MeasureTheory.measurePreserving_fst hint_g2)
        (integrable_comp_mp MeasureTheory.measurePreserving_snd hint_g2),
      integral_comp_mp MeasureTheory.measurePreserving_fst (g := fun x : ℝ ↦ x ^ 2)
        (continuous_pow 2).measurable.aestronglyMeasurable,
      integral_comp_mp MeasureTheory.measurePreserving_snd (g := fun x : ℝ ↦ x ^ 2)
        (continuous_pow 2).measurable.aestronglyMeasurable,
      integral_sq_gaussianReal_zero_one]
    field_simp [hn0.ne']; ring
  · intro q hq
    refine ⟨gaussianMomentBound_pos q, fun i j ↦ ?_⟩
    have hscaled : ∀ X : Matrix (Fin (pDim n)) (Fin n) ℂ,
        ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * complexGaussianDataMatrix (pDim n) n X i j =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * X i j := fun X ↦ by
      rw [hentry_eq, ← mul_assoc, ← Complex.ofReal_mul, Real.sqrt_mul two_pos.le, mul_inv,
        mul_comm (Real.sqrt 2)⁻¹, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn0).ne',
        one_mul]
    simp_rw [hscaled]
    have hmp_pair := complexPair_measurePreserving
    have hm1 : MemLp (fun p : ℝ × ℝ ↦ p.1) q ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (memLp_id_gaussianReal' (q : ℝ≥0∞) (ENNReal.natCast_ne_top q)).comp_measurePreserving
        MeasureTheory.measurePreserving_fst
    have hm2 : MemLp (fun p : ℝ × ℝ ↦ p.2) q ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (memLp_id_gaussianReal' (q : ℝ≥0∞) (ENNReal.natCast_ne_top q)).comp_measurePreserving
        MeasureTheory.measurePreserving_snd
    have hm_pair :
        MemLp (fun p : ℝ × ℝ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (⟨p.1, p.2⟩ : ℂ)) q
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      have hm_sum : MemLp (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) q
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hm1.abs.add hm2.abs
      refine hm_sum.mono' (measurable_const.mul hmp_pair.measurable).aestronglyMeasurable
        (Eventually.of_forall fun ⟨a, b⟩ ↦ ?_)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
      have hle1 : (Real.sqrt 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
      exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans
        (by simpa using Complex.norm_le_abs_re_add_abs_im (⟨a, b⟩ : ℂ))
    have hm_std :
        MemLp (fun z : ℂ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z) q stdComplexGaussian := by
      rw [← hmp_pair.map_eq]
      exact (memLp_map_measure_iff
        (measurable_const.mul measurable_id).aestronglyMeasurable
        hmp_pair.measurable.aemeasurable).mpr hm_pair
    refine ⟨hm_std.comp_measurePreserving (hmp_entry i j), ?_⟩
    have haesm_q : AEStronglyMeasurable
        (fun z : ℂ ↦ ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z‖ ^ q) stdComplexGaussian :=
      ((continuous_const.mul continuous_id).norm.pow q).measurable.aestronglyMeasurable
    rw [integral_comp_mp (hmp_entry i j) haesm_q, ← integral_comp_mp hmp_pair haesm_q]
    have hpw : ∀ p : ℝ × ℝ,
        ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (⟨p.1, p.2⟩ : ℂ)‖ ^ q ≤
          (2 : ℝ) ^ q * (|p.1| ^ q + |p.2| ^ q) := fun ⟨a, b⟩ ↦ by
      have h1 : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (⟨a, b⟩ : ℂ)‖ ≤ |a| + |b| := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
        have hle1 : (Real.sqrt 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
        exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans
          (by simpa using Complex.norm_le_abs_re_add_abs_im (⟨a, b⟩ : ℂ))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 q).trans
        (add_pow_le_two_pow_mul_add_pow (abs_nonneg a) (abs_nonneg b) q)
    have hint_lhs : Integrable (fun p : ℝ × ℝ ↦
        ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (⟨p.1, p.2⟩ : ℂ)‖ ^ q)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      hm_pair.integrable_norm_pow (by omega)
    have hint_q : Integrable (fun x : ℝ ↦ |x| ^ q) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal' (q : ℝ≥0∞) (ENNReal.natCast_ne_top q)
        (μ := 0) (v := 1)).integrable_norm_pow (by omega)
      simpa using h
    have hint_rhs : Integrable (fun p : ℝ × ℝ ↦ (2 : ℝ) ^ q * (|p.1| ^ q + |p.2| ^ q))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      ((integrable_comp_mp MeasureTheory.measurePreserving_fst hint_q).add
        (integrable_comp_mp MeasureTheory.measurePreserving_snd hint_q)).const_mul _
    calc ∫ p : ℝ × ℝ, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (⟨p.1, p.2⟩ : ℂ)‖ ^ q
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
        ≤ ∫ p : ℝ × ℝ, (2 : ℝ) ^ q * (|p.1| ^ q + |p.2| ^ q)
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
          integral_mono hint_lhs hint_rhs hpw
      _ = (2 : ℝ) ^ q * ((∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) +
            ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) := by
          rw [integral_const_mul, integral_add
              (integrable_comp_mp MeasureTheory.measurePreserving_fst hint_q)
              (integrable_comp_mp MeasureTheory.measurePreserving_snd hint_q),
            integral_comp_mp MeasureTheory.measurePreserving_fst
              (continuous_abs.measurable.pow_const q).aestronglyMeasurable,
            integral_comp_mp MeasureTheory.measurePreserving_snd
              (continuous_abs.measurable.pow_const q).aestronglyMeasurable]
      _ = (2 : ℝ) ^ (q + 1) * (∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) := by rw [pow_succ]; ring
      _ ≤ gaussianMomentBound q := by rw [gaussianMomentBound_def]; linarith

/-- `complexGaussianDataMatrix` satisfies `IsComplexDataEnsemble`. -/
theorem isComplexDataEnsemble_complexGaussianDataMatrix (pDim : ℕ → ℕ) :
    IsComplexDataEnsemble (fun n ↦ stdComplexMatrixMeasure (pDim n) n) pDim
      (fun n X ↦ complexGaussianDataMatrix (pDim n) n X) := by
  rw [isComplexDataEnsemble_def]
  intro n hn i j
  have hmp_entry : MeasurePreserving (fun X : Matrix (Fin (pDim n)) (Fin n) ℂ ↦ X i j)
      (stdComplexMatrixMeasure (pDim n) n) stdComplexGaussian := by
    simp only [stdComplexMatrixMeasure_def, stdComplexVecMeasure_def]
    exact measurePreserving_entry_pi (pDim n) n stdComplexGaussian i j
  have hre : ∀ X : Matrix (Fin (pDim n)) (Fin n) ℂ,
      (complexGaussianDataMatrix (pDim n) n X i j).re =
        (Real.sqrt (2 * (n : ℝ)))⁻¹ * (X i j).re := fun X ↦ by
    simp only [complexGaussianDataMatrix_def, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him : ∀ X : Matrix (Fin (pDim n)) (Fin n) ℂ,
      (complexGaussianDataMatrix (pDim n) n X i j).im =
        (Real.sqrt (2 * (n : ℝ)))⁻¹ * (X i j).im := fun X ↦ by
    simp only [complexGaussianDataMatrix_def, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  constructor
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    set c : ℝ := (Real.sqrt (2 * (n : ℝ)))⁻¹
    have hre_pre : (fun X ↦ (complexGaussianDataMatrix (pDim n) n X i j).re) ⁻¹' s =
        (fun X ↦ X i j) ⁻¹' ((fun z : ℂ ↦ c * z.re) ⁻¹' s) := by
      ext X; simp [hre, c]
    have him_pre : (fun X ↦ (complexGaussianDataMatrix (pDim n) n X i j).im) ⁻¹' t =
        (fun X ↦ X i j) ⁻¹' ((fun z : ℂ ↦ c * z.im) ⁻¹' t) := by
      ext X; simp [him, c]
    set s' : Set ℝ := (fun x : ℝ ↦ c * x) ⁻¹' s
    set t' : Set ℝ := (fun x : ℝ ↦ c * x) ⁻¹' t
    have hs_c : MeasurableSet ((fun z : ℂ ↦ c * z.re) ⁻¹' s) :=
      hs.preimage (measurable_const.mul Complex.continuous_re.measurable)
    have ht_c : MeasurableSet ((fun z : ℂ ↦ c * z.im) ⁻¹' t) :=
      ht.preimage (measurable_const.mul Complex.continuous_im.measurable)
    rw [hre_pre, him_pre, ← Set.preimage_inter,
      hmp_entry.measure_preimage (hs_c.inter ht_c).nullMeasurableSet,
      hmp_entry.measure_preimage hs_c.nullMeasurableSet,
      hmp_entry.measure_preimage ht_c.nullMeasurableSet,
      ← complexPair_measurePreserving.measure_preimage (hs_c.inter ht_c).nullMeasurableSet,
      ← complexPair_measurePreserving.measure_preimage hs_c.nullMeasurableSet,
      ← complexPair_measurePreserving.measure_preimage ht_c.nullMeasurableSet]
    have hp1 : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) ⁻¹'
        (((fun z : ℂ ↦ c * z.re) ⁻¹' s) ∩
          ((fun z : ℂ ↦ c * z.im) ⁻¹' t)) = s' ×ˢ t' := by
      ext ⟨a, b⟩; simp [s', t']
    have hp2 : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) ⁻¹'
        ((fun z : ℂ ↦ c * z.re) ⁻¹' s) = s' ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp [s']
    have hp3 : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) ⁻¹'
        ((fun z : ℂ ↦ c * z.im) ⁻¹' t) = Set.univ ×ˢ t' := by
      ext ⟨a, b⟩; simp [t']
    rw [hp1, hp2, hp3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
      mul_one, one_mul]
  · simp_rw [hre, him, mul_pow, integral_const_mul]
    congr 1
    rw [integral_comp_mp hmp_entry
        (Complex.continuous_re.measurable.pow_const 2).aestronglyMeasurable,
      integral_comp_mp hmp_entry
        (Complex.continuous_im.measurable.pow_const 2).aestronglyMeasurable,
      ← integral_comp_mp complexPair_measurePreserving
        (Complex.continuous_re.measurable.pow_const 2).aestronglyMeasurable,
      ← integral_comp_mp complexPair_measurePreserving
        (Complex.continuous_im.measurable.pow_const 2).aestronglyMeasurable]
    change ∫ p : ℝ × ℝ, p.1 ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ p : ℝ × ℝ, p.2 ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
    rw [integral_comp_mp MeasureTheory.measurePreserving_fst (g := fun x : ℝ ↦ x ^ 2)
        (continuous_pow 2).measurable.aestronglyMeasurable,
      integral_comp_mp MeasureTheory.measurePreserving_snd (g := fun x : ℝ ↦ x ^ 2)
        (continuous_pow 2).measurable.aestronglyMeasurable]

end CanonicalGaussianEnsembles

/-! ### Smooth trigonometric interpolation -/

section TrigonometricInterpolation

/-- Smooth trigonometric interpolation between two `p × n` complex matrices:
`trigInterpMatrix θ X G = (cos θ : ℂ) • X + (sin θ : ℂ) • G`. -/
def trigInterpMatrix {p n : ℕ} (θ : ℝ) (X G : Matrix (Fin p) (Fin n) ℂ) :
    Matrix (Fin p) (Fin n) ℂ :=
  (Real.cos θ : ℂ) • X + (Real.sin θ : ℂ) • G

/-- Definitional expansion of `ProbabilityTheory.trigInterpMatrix`. -/
theorem trigInterpMatrix_def {p n : ℕ} (θ : ℝ) (X G : Matrix (Fin p) (Fin n) ℂ) :
    trigInterpMatrix θ X G = (Real.cos θ : ℂ) • X + (Real.sin θ : ℂ) • G := (rfl)

/-- At `θ = 0`, `trigInterpMatrix 0 X G = X`. -/
@[simp, grind =]
theorem trigInterpMatrix_zero {p n : ℕ} (X G : Matrix (Fin p) (Fin n) ℂ) :
    trigInterpMatrix 0 X G = X := by
  simp [trigInterpMatrix_def]

/-- At `θ = π / 2`, `trigInterpMatrix (π / 2) X G = G`. -/
@[simp, grind =]
theorem trigInterpMatrix_pi_div_two {p n : ℕ} (X G : Matrix (Fin p) (Fin n) ℂ) :
    trigInterpMatrix (Real.pi / 2) X G = G := by
  simp [trigInterpMatrix_def]

/-- Uniform `θ`-independent moment bound for trigonometric interpolation of two ensembles with
moment bounds `μ₁` and `μ₂`: `2 ^ q * (μ₁ q + μ₂ q)`. -/
def trigInterpMomentBound (μ₁ μ₂ : ℕ → ℝ) (q : ℕ) : ℝ :=
  (2 : ℝ) ^ q * (μ₁ q + μ₂ q)

/-- Definitional expansion of `ProbabilityTheory.trigInterpMomentBound`. -/
theorem trigInterpMomentBound_def (μ₁ μ₂ : ℕ → ℝ) (q : ℕ) :
    trigInterpMomentBound μ₁ μ₂ q = (2 : ℝ) ^ q * (μ₁ q + μ₂ q) := (rfl)

private lemma iIndepFun_prod_pair {ι Ω₁ Ω₂ E F : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E] [MeasurableSpace F]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {f : ι → Ω₁ → E} {g : ι → Ω₂ → F}
    (hf_m : ∀ i, Measurable (f i)) (hg_m : ∀ i, Measurable (g i))
    (hf : iIndepFun f P₁) (hg : iIndepFun g P₂) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ (f i p.1, g i p.2)) (P₁.prod P₂) := by
  classical
  let h : ι → Ω₁ × Ω₂ → E × F := fun i p ↦ (f i p.1, g i p.2)
  let rect : Set (Set (E × F)) :=
    Set.image2 (· ×ˢ ·) {s : Set E | MeasurableSet s} {t : Set F | MeasurableSet t}
  let piSys : ι → Set (Set (Ω₁ × Ω₂)) := fun i ↦ (fun A ↦ h i ⁻¹' A) '' rect
  have hm_le : ∀ i, MeasurableSpace.comap (h i) Prod.instMeasurableSpace ≤
      Prod.instMeasurableSpace := fun i ↦
    (((hf_m i).comp measurable_fst).prodMk ((hg_m i).comp measurable_snd)).comap_le
  have hpi : ∀ i, IsPiSystem (piSys i) := fun i ↦ isPiSystem_prod.comap (h i)
  have hgen : ∀ i, MeasurableSpace.comap (h i) Prod.instMeasurableSpace =
      MeasurableSpace.generateFrom (piSys i) := fun i ↦ by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
  have hind_sets : iIndepSets piSys (P₁.prod P₂) := by
    rw [iIndepSets_iff]
    intro S t ht
    have hex : ∀ i ∈ S, ∃ B : Set E, ∃ C : Set F, MeasurableSet B ∧ MeasurableSet C ∧
        t i = (f i ⁻¹' B) ×ˢ (g i ⁻¹' C) := fun i hi ↦ by
      obtain ⟨A, ⟨B, hB, C, hC, rfl⟩, hAeq⟩ := ht i hi
      refine ⟨B, C, hB, hC, ?_⟩
      rw [← hAeq]
      ext ⟨ω₁, ω₂⟩; simp [h]
    choose B C hB hC hBC using hex
    let B' : ι → Set E := fun i ↦ if hi : i ∈ S then B i hi else Set.univ
    let C' : ι → Set F := fun i ↦ if hi : i ∈ S then C i hi else Set.univ
    have hInter : (⋂ i ∈ S, t i) =
        (⋂ i ∈ S, f i ⁻¹' B' i) ×ˢ (⋂ i ∈ S, g i ⁻¹' C' i) := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_iInter, Set.mem_prod, Set.mem_preimage]
      constructor
      · intro h1
        exact ⟨fun i hi ↦ by
            have h2 := h1 i hi; rw [hBC i hi] at h2
            simp only [B', hi, ↓reduceDIte]; exact h2.1,
          fun i hi ↦ by
            have h2 := h1 i hi; rw [hBC i hi] at h2
            simp only [C', hi, ↓reduceDIte]; exact h2.2⟩
      · intro ⟨h1, h2⟩ i hi
        rw [hBC i hi]
        exact ⟨by simpa [B', hi] using h1 i hi, by simpa [C', hi] using h2 i hi⟩
    rw [hInter, Measure.prod_prod,
      hf.measure_inter_preimage_eq_mul S (fun i hi ↦ by simpa [B', hi] using hB i hi),
      hg.measure_inter_preimage_eq_mul S (fun i hi ↦ by simpa [C', hi] using hC i hi),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hBC i hi, Measure.prod_prod]
    simp [B', C', hi]
  exact hind_sets.iIndep hm_le piSys hpi hgen

private lemma iIndepFun_prod_pair_aemeas {ι Ω₁ Ω₂ E F : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E] [MeasurableSpace F]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : ι → Ω₁ → E} {g : ι → Ω₂ → F}
    (hf_m : ∀ i, AEMeasurable (f i) P₁) (hg_m : ∀ i, AEMeasurable (g i) P₂)
    (hf : iIndepFun f P₁) (hg : iIndepFun g P₂) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ (f i p.1, g i p.2)) (P₁.prod P₂) := by
  let f' : ι → Ω₁ → E := fun i ↦ (hf_m i).mk (f i)
  let g' : ι → Ω₂ → F := fun i ↦ (hg_m i).mk (g i)
  have hf'_ind : iIndepFun f' P₁ := hf.congr fun i ↦ (hf_m i).ae_eq_mk
  have hg'_ind : iIndepFun g' P₂ := hg.congr fun i ↦ (hg_m i).ae_eq_mk
  have hpair := iIndepFun_prod_pair (fun i ↦ (hf_m i).measurable_mk)
    (fun i ↦ (hg_m i).measurable_mk) hf'_ind hg'_ind
  refine hpair.congr fun i ↦ ?_
  have h1 : (fun p : Ω₁ × Ω₂ ↦ f' i p.1) =ᵐ[P₁.prod P₂] fun p ↦ f i p.1 :=
    MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp (hf_m i).ae_eq_mk.symm
  have h2 : (fun p : Ω₁ × Ω₂ ↦ g' i p.2) =ᵐ[P₁.prod P₂] fun p ↦ g i p.2 :=
    MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae_eq_comp (hg_m i).ae_eq_mk.symm
  filter_upwards [h1, h2] with p hp1 hp2
  exact Prod.ext hp1 hp2

private lemma integrable_entry_of_memLp_scaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} (hn : 1 ≤ n) {f : Ω → ℂ}
    (hf : MemLp (fun ω ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * f ω) (1 : ℕ) P) :
    Integrable f P := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have h1 : Integrable (fun ω ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * f ω) P :=
    hf.integrable (by norm_num)
  refine (h1.const_mul (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)).congr
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hsqn.ne', Complex.ofReal_one,
    one_mul]

private lemma integrable_norm_sq_of_memLp_scaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {f : Ω → ℂ}
    (hf : MemLp (fun ω ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * f ω) (2 : ℕ) P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have h2 : Integrable (fun ω ↦ ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * f ω‖ ^ 2) P :=
    hf.integrable_norm_pow (by omega)
  refine (h2.const_mul (n : ℝ)⁻¹).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqn.le, mul_pow,
    Real.sq_sqrt hn0.le, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]

/-- **Trigonometric interpolation preserves `IsSampleCovarianceDataEnsemble`** with the
`θ`-independent moment bound `trigInterpMomentBound μ₁ μ₂`. -/
theorem isSampleCovarianceDataEnsemble_trigInterpMatrix {Ω₁ Ω₂ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    {P₁ : ∀ n, Measure (Ω₁ n)} {P₂ : ∀ n, Measure (Ω₂ n)}
    [∀ n, IsProbabilityMeasure (P₁ n)] [∀ n, IsProbabilityMeasure (P₂ n)]
    {pDim : ℕ → ℕ}
    {X₁ : ∀ n, Ω₁ n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {X₂ : ∀ n, Ω₂ n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {μ₁ μ₂ : ℕ → ℝ}
    (hX₁ : IsSampleCovarianceDataEnsemble P₁ pDim X₁ μ₁)
    (hX₂ : IsSampleCovarianceDataEnsemble P₂ pDim X₂ μ₂) (θ : ℝ) :
    IsSampleCovarianceDataEnsemble (fun n ↦ (P₁ n).prod (P₂ n)) pDim
      (fun n p ↦ trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2))
      (trigInterpMomentBound μ₁ μ₂) := by
  rw [isSampleCovarianceDataEnsemble_def] at hX₁ hX₂ ⊢
  intro n hn
  obtain ⟨hp1, hm1, hind1, hmean1, hvar1, hmom1⟩ := hX₁ n hn
  obtain ⟨_, hm2, hind2, hmean2, hvar2, hmom2⟩ := hX₂ n hn
  have hentry (p : Ω₁ n × Ω₂ n) (i : Fin (pDim n)) (j : Fin n) :
      trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) i j =
        (Real.cos θ : ℂ) * X₁ n p.1 i j + (Real.sin θ : ℂ) * X₂ n p.2 i j := by
    simp only [trigInterpMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hmem_one₁ (i : Fin (pDim n)) (j : Fin n) :
      Integrable (fun ω ↦ X₁ n ω i j) (P₁ n) :=
    integrable_entry_of_memLp_scaled hn ((hmom1 1 le_rfl).2 i j).1
  have hmem_one₂ (i : Fin (pDim n)) (j : Fin n) :
      Integrable (fun ω ↦ X₂ n ω i j) (P₂ n) :=
    integrable_entry_of_memLp_scaled hn ((hmom2 1 le_rfl).2 i j).1
  have hmem_two₁ (i : Fin (pDim n)) (j : Fin n) :
      Integrable (fun ω ↦ ‖X₁ n ω i j‖ ^ 2) (P₁ n) :=
    integrable_norm_sq_of_memLp_scaled hn ((hmom1 2 (by omega)).2 i j).1
  have hmem_two₂ (i : Fin (pDim n)) (j : Fin n) :
      Integrable (fun ω ↦ ‖X₂ n ω i j‖ ^ 2) (P₂ n) :=
    integrable_norm_sq_of_memLp_scaled hn ((hmom2 2 (by omega)).2 i j).1
  refine ⟨hp1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp_rw [hentry]
    exact (((hm1 i j).comp_quasiMeasurePreserving
        MeasureTheory.measurePreserving_fst.quasiMeasurePreserving).const_mul _).add
      (((hm2 i j).comp_quasiMeasurePreserving
        MeasureTheory.measurePreserving_snd.quasiMeasurePreserving).const_mul _)
  · have hpair := iIndepFun_prod_pair_aemeas
      (fun idx : Fin (pDim n) × Fin n ↦ hm1 idx.1 idx.2)
      (fun idx : Fin (pDim n) × Fin n ↦ hm2 idx.1 idx.2) hind1 hind2
    have hcomp := hpair.comp (fun _ : Fin (pDim n) × Fin n ↦
        fun z : ℂ × ℂ ↦ (Real.cos θ : ℂ) * z.1 + (Real.sin θ : ℂ) * z.2)
      (fun _ ↦ (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
    have hfun : (fun idx : Fin (pDim n) × Fin n ↦ fun p : Ω₁ n × Ω₂ n ↦
        trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) idx.1 idx.2) =
        (fun idx : Fin (pDim n) × Fin n ↦
          (fun z : ℂ × ℂ ↦ (Real.cos θ : ℂ) * z.1 + (Real.sin θ : ℂ) * z.2) ∘
            (fun p : Ω₁ n × Ω₂ n ↦ (X₁ n p.1 idx.1 idx.2, X₂ n p.2 idx.1 idx.2))) := by
      ext idx p; exact hentry p idx.1 idx.2
    rw [hfun]
    exact hcomp
  · intro i j
    simp_rw [hentry]
    have ht1 : Integrable (fun p : Ω₁ n × Ω₂ n ↦ (Real.cos θ : ℂ) * X₁ n p.1 i j)
        ((P₁ n).prod (P₂ n)) :=
      (integrable_comp_mp MeasureTheory.measurePreserving_fst (hmem_one₁ i j)).const_mul _
    have ht2 : Integrable (fun p : Ω₁ n × Ω₂ n ↦ (Real.sin θ : ℂ) * X₂ n p.2 i j)
        ((P₁ n).prod (P₂ n)) :=
      (integrable_comp_mp MeasureTheory.measurePreserving_snd (hmem_one₂ i j)).const_mul _
    rw [integral_add ht1 ht2, integral_const_mul, integral_const_mul,
      integral_comp_mp MeasureTheory.measurePreserving_fst (hmem_one₁ i j).aestronglyMeasurable,
      integral_comp_mp MeasureTheory.measurePreserving_snd (hmem_one₂ i j).aestronglyMeasurable,
      hmean1 i j, hmean2 i j, mul_zero, mul_zero, add_zero]
  · intro i j
    have hexpand : ∀ p : Ω₁ n × Ω₂ n,
        ‖trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) i j‖ ^ 2 =
          (Real.cos θ ^ 2 * ‖X₁ n p.1 i j‖ ^ 2 +
            Real.sin θ ^ 2 * ‖X₂ n p.2 i j‖ ^ 2) +
          2 * Real.cos θ * Real.sin θ *
            (X₁ n p.1 i j * star (X₂ n p.2 i j)).re := fun p ↦ by
      rw [hentry, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
      simp only [Complex.normSq_mul, Complex.normSq_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hexpand]
    have hint_t1 :
        Integrable (fun p : Ω₁ n × Ω₂ n ↦ Real.cos θ ^ 2 * ‖X₁ n p.1 i j‖ ^ 2)
          ((P₁ n).prod (P₂ n)) :=
      (integrable_comp_mp MeasureTheory.measurePreserving_fst (hmem_two₁ i j)).const_mul _
    have hint_t2 :
        Integrable (fun p : Ω₁ n × Ω₂ n ↦ Real.sin θ ^ 2 * ‖X₂ n p.2 i j‖ ^ 2)
          ((P₁ n).prod (P₂ n)) :=
      (integrable_comp_mp MeasureTheory.measurePreserving_snd (hmem_two₂ i j)).const_mul _
    have hint_sum : Integrable (fun p : Ω₁ n × Ω₂ n ↦
        Real.cos θ ^ 2 * ‖X₁ n p.1 i j‖ ^ 2 + Real.sin θ ^ 2 * ‖X₂ n p.2 i j‖ ^ 2)
        ((P₁ n).prod (P₂ n)) := hint_t1.add hint_t2
    have hint_prod_c :
        Integrable (fun p : Ω₁ n × Ω₂ n ↦ X₁ n p.1 i j * star (X₂ n p.2 i j))
          ((P₁ n).prod (P₂ n)) :=
      (hmem_one₁ i j).mul_prod
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hmem_one₂ i j))
    have hint_cross : Integrable (fun p : Ω₁ n × Ω₂ n ↦
        2 * Real.cos θ * Real.sin θ * (X₁ n p.1 i j * star (X₂ n p.2 i j)).re)
        ((P₁ n).prod (P₂ n)) :=
      (Complex.reCLM.integrable_comp hint_prod_c).const_mul _
    have hcross_zero : ∫ p : Ω₁ n × Ω₂ n,
        (X₁ n p.1 i j * star (X₂ n p.2 i j)).re ∂((P₁ n).prod (P₂ n)) = 0 := by
      have hre_int := Complex.reCLM.integral_comp_comm hint_prod_c
      dsimp only [Complex.reCLM_apply] at hre_int
      have hstar_zero : ∫ ω₂, star (X₂ n ω₂ i j) ∂(P₂ n) = 0 := by
        have h := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hmem_one₂ i j)
        simpa [Complex.star_def, hmean2 i j] using h
      rw [hre_int, integral_prod _ hint_prod_c]
      simp_rw [integral_const_mul, hstar_zero, mul_zero]
      simp
    rw [integral_add hint_sum hint_cross, integral_add hint_t1 hint_t2,
      integral_const_mul, integral_const_mul, integral_const_mul, hcross_zero, mul_zero, add_zero,
      integral_comp_mp MeasureTheory.measurePreserving_fst (hmem_two₁ i j).aestronglyMeasurable,
      integral_comp_mp MeasureTheory.measurePreserving_snd (hmem_two₂ i j).aestronglyMeasurable,
      hvar1 i j, hvar2 i j, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]
  · intro q hq
    obtain ⟨hμ1_pos, hq1⟩ := hmom1 q hq
    obtain ⟨hμ2_pos, hq2⟩ := hmom2 q hq
    refine ⟨by rw [trigInterpMomentBound_def]; positivity, fun i j ↦ ?_⟩
    set sn : ℂ := ((Real.sqrt (n : ℝ) : ℝ) : ℂ)
    have hm_q1 :
        MemLp (fun p : Ω₁ n × Ω₂ n ↦ sn * X₁ n p.1 i j) q ((P₁ n).prod (P₂ n)) :=
      (hq1 i j).1.comp_measurePreserving MeasureTheory.measurePreserving_fst
    have hm_q2 :
        MemLp (fun p : Ω₁ n × Ω₂ n ↦ sn * X₂ n p.2 i j) q ((P₁ n).prod (P₂ n)) :=
      (hq2 i j).1.comp_measurePreserving MeasureTheory.measurePreserving_snd
    have hsplit : ∀ p : Ω₁ n × Ω₂ n,
        sn * trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) i j =
          (Real.cos θ : ℂ) * (sn * X₁ n p.1 i j) +
            (Real.sin θ : ℂ) * (sn * X₂ n p.2 i j) := fun p ↦ by
      rw [hentry]; ring
    have hmem_q : MemLp (fun p : Ω₁ n × Ω₂ n ↦
        sn * trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) i j) q ((P₁ n).prod (P₂ n)) := by
      simp_rw [hsplit]
      exact (hm_q1.const_mul _).add (hm_q2.const_mul _)
    refine ⟨hmem_q, ?_⟩
    have hpw : ∀ p : Ω₁ n × Ω₂ n,
        ‖sn * trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) i j‖ ^ q ≤
          (2 : ℝ) ^ q *
            (‖sn * X₁ n p.1 i j‖ ^ q + ‖sn * X₂ n p.2 i j‖ ^ q) := fun p ↦ by
      have htri : ‖sn * trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) i j‖ ≤
          ‖sn * X₁ n p.1 i j‖ + ‖sn * X₂ n p.2 i j‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)
      exact (pow_le_pow_left₀ (norm_nonneg _) htri q).trans
        (add_pow_le_two_pow_mul_add_pow (norm_nonneg _) (norm_nonneg _) q)
    have hint_lhs := hmem_q.integrable_norm_pow (by omega)
    have hint_r1 := hm_q1.integrable_norm_pow (by omega)
    have hint_r2 := hm_q2.integrable_norm_pow (by omega)
    have hfst_int :
        ∫ p : Ω₁ n × Ω₂ n, ‖sn * X₁ n p.1 i j‖ ^ q ∂((P₁ n).prod (P₂ n)) =
          ∫ ω₁, ‖sn * X₁ n ω₁ i j‖ ^ q ∂(P₁ n) :=
      integral_comp_mp MeasureTheory.measurePreserving_fst
        ((hq1 i j).1.integrable_norm_pow (by omega)).aestronglyMeasurable
    have hsnd_int :
        ∫ p : Ω₁ n × Ω₂ n, ‖sn * X₂ n p.2 i j‖ ^ q ∂((P₁ n).prod (P₂ n)) =
          ∫ ω₂, ‖sn * X₂ n ω₂ i j‖ ^ q ∂(P₂ n) :=
      integral_comp_mp MeasureTheory.measurePreserving_snd
        ((hq2 i j).1.integrable_norm_pow (by omega)).aestronglyMeasurable
    calc ∫ p : Ω₁ n × Ω₂ n,
            ‖sn * trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) i j‖ ^ q
              ∂((P₁ n).prod (P₂ n))
        ≤ ∫ p : Ω₁ n × Ω₂ n,
            (2 : ℝ) ^ q * (‖sn * X₁ n p.1 i j‖ ^ q + ‖sn * X₂ n p.2 i j‖ ^ q)
              ∂((P₁ n).prod (P₂ n)) :=
          integral_mono hint_lhs ((hint_r1.add hint_r2).const_mul _) hpw
      _ = (2 : ℝ) ^ q * ((∫ ω₁, ‖sn * X₁ n ω₁ i j‖ ^ q ∂(P₁ n)) +
            ∫ ω₂, ‖sn * X₂ n ω₂ i j‖ ^ q ∂(P₂ n)) := by
          rw [integral_const_mul, integral_add hint_r1 hint_r2, hfst_int, hsnd_int]
      _ ≤ trigInterpMomentBound μ₁ μ₂ q := by
          rw [trigInterpMomentBound_def]
          exact mul_le_mul_of_nonneg_left (add_le_add (hq1 i j).2 (hq2 i j).2) (by positivity)

/-- Trigonometric interpolation preserves `IsRealDataEnsemble`. -/
theorem isRealDataEnsemble_trigInterpMatrix {Ω₁ Ω₂ : ℕ → Type*} {pDim : ℕ → ℕ}
    {X₁ : ∀ n, Ω₁ n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {X₂ : ∀ n, Ω₂ n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    (hR₁ : IsRealDataEnsemble pDim X₁) (hR₂ : IsRealDataEnsemble pDim X₂) (θ : ℝ) :
    IsRealDataEnsemble pDim
      (fun n (p : Ω₁ n × Ω₂ n) ↦ trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2)) := by
  rw [isRealDataEnsemble_def] at hR₁ hR₂ ⊢
  intro n hn p i j
  simp only [trigInterpMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    hR₁ n hn p.1 i j, hR₂ n hn p.2 i j, mul_zero, zero_mul, add_zero]

private lemma iIndepFun_bool_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (h : IndepFun f g P) :
    iIndepFun (fun b : Bool ↦ fun ω ↦ if b then g ω else f ω) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases hf_mem : false ∈ S <;> by_cases ht_mem : true ∈ S
  · have hS : S = {false, true} := by ext b; cases b <;> simp [hf_mem, ht_mem]
    have hInter :
        (⋂ b ∈ ({false, true} : Finset Bool),
          (fun ω ↦ if b then g ω else f ω) ⁻¹' sets b) =
        f ⁻¹' sets false ∩ g ⁻¹' sets true := by
      ext ω; simp [Bool.forall_bool]
    rw [hS, hInter, Finset.prod_pair (by decide)]
    exact h.measure_inter_preimage_eq_mul (sets false) (sets true)
      (hsets false hf_mem) (hsets true ht_mem)
  · have hS : S = {false} := by ext b; cases b <;> simp [hf_mem, ht_mem]
    rw [hS]; simp
  · have hS : S = {true} := by ext b; cases b <;> simp [hf_mem, ht_mem]
    rw [hS]; simp
  · have hS : S = ∅ := by ext b; cases b <;> simp [hf_mem, ht_mem]
    rw [hS]; simp

private lemma integral_trig_lin_sq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (θ : ℝ) {g₁ : Ω₁ → ℝ} {g₂ : Ω₂ → ℝ}
    (hg1 : Integrable g₁ P₁) (hg2 : Integrable g₂ P₂)
    (hsq1 : Integrable (fun ω ↦ g₁ ω ^ 2) P₁)
    (hsq2 : Integrable (fun ω ↦ g₂ ω ^ 2) P₂)
    (hm2_zero : ∫ ω, g₂ ω ∂P₂ = 0) :
    ∫ p : Ω₁ × Ω₂,
        (Real.cos θ * g₁ p.1 + Real.sin θ * g₂ p.2) ^ 2 ∂(P₁.prod P₂) =
      Real.cos θ ^ 2 * (∫ ω, g₁ ω ^ 2 ∂P₁) +
        Real.sin θ ^ 2 * (∫ ω, g₂ ω ^ 2 ∂P₂) := by
  have hexp : ∀ p : Ω₁ × Ω₂,
      (Real.cos θ * g₁ p.1 + Real.sin θ * g₂ p.2) ^ 2 =
        (Real.cos θ ^ 2 * g₁ p.1 ^ 2 + Real.sin θ ^ 2 * g₂ p.2 ^ 2) +
          2 * Real.cos θ * Real.sin θ * (g₁ p.1 * g₂ p.2) := fun p ↦ by ring
  simp_rw [hexp]
  have ht1 :
      Integrable (fun p : Ω₁ × Ω₂ ↦ Real.cos θ ^ 2 * g₁ p.1 ^ 2) (P₁.prod P₂) :=
    (integrable_comp_mp MeasureTheory.measurePreserving_fst hsq1).const_mul _
  have ht2 :
      Integrable (fun p : Ω₁ × Ω₂ ↦ Real.sin θ ^ 2 * g₂ p.2 ^ 2) (P₁.prod P₂) :=
    (integrable_comp_mp MeasureTheory.measurePreserving_snd hsq2).const_mul _
  have hsum : Integrable (fun p : Ω₁ × Ω₂ ↦
      Real.cos θ ^ 2 * g₁ p.1 ^ 2 + Real.sin θ ^ 2 * g₂ p.2 ^ 2) (P₁.prod P₂) :=
    ht1.add ht2
  have hcr : Integrable (fun p : Ω₁ × Ω₂ ↦ g₁ p.1 * g₂ p.2) (P₁.prod P₂) :=
    hg1.mul_prod hg2
  have hcr_zero : ∫ p : Ω₁ × Ω₂, g₁ p.1 * g₂ p.2 ∂(P₁.prod P₂) = 0 := by
    rw [integral_prod _ hcr]
    simp [integral_const_mul, hm2_zero]
  rw [integral_add hsum (hcr.const_mul _), integral_add ht1 ht2,
    integral_const_mul, integral_const_mul, integral_const_mul, hcr_zero, mul_zero, add_zero,
    integral_comp_mp MeasureTheory.measurePreserving_fst hsq1.aestronglyMeasurable,
    integral_comp_mp MeasureTheory.measurePreserving_snd hsq2.aestronglyMeasurable]

/-- Trigonometric interpolation preserves `IsComplexDataEnsemble`. -/
theorem isComplexDataEnsemble_trigInterpMatrix {Ω₁ Ω₂ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    {P₁ : ∀ n, Measure (Ω₁ n)} {P₂ : ∀ n, Measure (Ω₂ n)}
    [∀ n, IsProbabilityMeasure (P₁ n)] [∀ n, IsProbabilityMeasure (P₂ n)]
    {pDim : ℕ → ℕ}
    {X₁ : ∀ n, Ω₁ n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {X₂ : ∀ n, Ω₂ n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {μ₁ μ₂ : ℕ → ℝ}
    (hX₁ : IsSampleCovarianceDataEnsemble P₁ pDim X₁ μ₁)
    (hX₂ : IsSampleCovarianceDataEnsemble P₂ pDim X₂ μ₂)
    (hC₁ : IsComplexDataEnsemble P₁ pDim X₁)
    (hC₂ : IsComplexDataEnsemble P₂ pDim X₂) (θ : ℝ) :
    IsComplexDataEnsemble (fun n ↦ (P₁ n).prod (P₂ n)) pDim
      (fun n p ↦ trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2)) := by
  rw [isSampleCovarianceDataEnsemble_def] at hX₁ hX₂
  rw [isComplexDataEnsemble_def] at hC₁ hC₂ ⊢
  intro n hn i j
  obtain ⟨_, hm1, _, _, _, hmom1⟩ := hX₁ n hn
  obtain ⟨_, hm2, _, hmean2, _, hmom2⟩ := hX₂ n hn
  obtain ⟨hc1_ind, hc1_eq⟩ := hC₁ n hn i j
  obtain ⟨hc2_ind, hc2_eq⟩ := hC₂ n hn i j
  have hre (p : Ω₁ n × Ω₂ n) : (trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) i j).re =
      Real.cos θ * (X₁ n p.1 i j).re + Real.sin θ * (X₂ n p.2 i j).re := by
    simp only [trigInterpMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have him (p : Ω₁ n × Ω₂ n) : (trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) i j).im =
      Real.cos θ * (X₁ n p.1 i j).im + Real.sin θ * (X₂ n p.2 i j).im := by
    simp only [trigInterpMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  constructor
  · let f₁ : Bool → Ω₁ n → ℝ :=
      fun b ω ↦ if b then (X₁ n ω i j).im else (X₁ n ω i j).re
    let f₂ : Bool → Ω₂ n → ℝ :=
      fun b ω ↦ if b then (X₂ n ω i j).im else (X₂ n ω i j).re
    have hf1_m : ∀ b, AEMeasurable (f₁ b) (P₁ n) := fun b ↦ by
      cases b
      · exact Complex.continuous_re.measurable.comp_aemeasurable (hm1 i j)
      · exact Complex.continuous_im.measurable.comp_aemeasurable (hm1 i j)
    have hf2_m : ∀ b, AEMeasurable (f₂ b) (P₂ n) := fun b ↦ by
      cases b
      · exact Complex.continuous_re.measurable.comp_aemeasurable (hm2 i j)
      · exact Complex.continuous_im.measurable.comp_aemeasurable (hm2 i j)
    have hpair := (iIndepFun_prod_pair_aemeas hf1_m hf2_m
      (iIndepFun_bool_of_indepFun hc1_ind) (iIndepFun_bool_of_indepFun hc2_ind)).comp
      (fun _ : Bool ↦ fun q : ℝ × ℝ ↦ Real.cos θ * q.1 + Real.sin θ * q.2)
      (fun _ ↦ (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
    have h01 := hpair.indepFun (show false ≠ true by decide)
    have hre_fn :
        (fun p : Ω₁ n × Ω₂ n ↦ (trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) i j).re) =
        (fun q : ℝ × ℝ ↦ Real.cos θ * q.1 + Real.sin θ * q.2) ∘
          (fun p : Ω₁ n × Ω₂ n ↦ (f₁ false p.1, f₂ false p.2)) := by
      ext p; exact hre p
    have him_fn :
        (fun p : Ω₁ n × Ω₂ n ↦ (trigInterpMatrix θ (X₁ n p.1) (X₂ n p.2) i j).im) =
        (fun q : ℝ × ℝ ↦ Real.cos θ * q.1 + Real.sin θ * q.2) ∘
          (fun p : Ω₁ n × Ω₂ n ↦ (f₁ true p.1, f₂ true p.2)) := by
      ext p; exact him p
    rw [hre_fn, him_fn]
    exact h01
  · have hint_c₁ := integrable_entry_of_memLp_scaled hn ((hmom1 1 le_rfl).2 i j).1
    have hint_c₂ := integrable_entry_of_memLp_scaled hn ((hmom2 1 le_rfl).2 i j).1
    have hint_re1 : Integrable (fun ω ↦ (X₁ n ω i j).re) (P₁ n) :=
      Complex.reCLM.integrable_comp hint_c₁
    have hint_im1 : Integrable (fun ω ↦ (X₁ n ω i j).im) (P₁ n) :=
      Complex.imCLM.integrable_comp hint_c₁
    have hint_re2 : Integrable (fun ω ↦ (X₂ n ω i j).re) (P₂ n) :=
      Complex.reCLM.integrable_comp hint_c₂
    have hint_im2 : Integrable (fun ω ↦ (X₂ n ω i j).im) (P₂ n) :=
      Complex.imCLM.integrable_comp hint_c₂
    have hmean_re2 : ∫ ω, (X₂ n ω i j).re ∂(P₂ n) = 0 := by
      have h := Complex.reCLM.integral_comp_comm hint_c₂
      simpa [hmean2 i j] using h
    have hmean_im2 : ∫ ω, (X₂ n ω i j).im ∂(P₂ n) = 0 := by
      have h := Complex.imCLM.integral_comp_comm hint_c₂
      simpa [hmean2 i j] using h
    have hint_sq_c₁ := integrable_norm_sq_of_memLp_scaled hn ((hmom1 2 (by omega)).2 i j).1
    have hint_sq_c₂ := integrable_norm_sq_of_memLp_scaled hn ((hmom2 2 (by omega)).2 i j).1
    have hsq_re1 : Integrable (fun ω ↦ (X₁ n ω i j).re ^ 2) (P₁ n) :=
      hint_sq_c₁.mono'
        ((Complex.continuous_re.measurable.pow_const 2).comp_aemeasurable
          (hm1 i j)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply]
          nlinarith)
    have hsq_im1 : Integrable (fun ω ↦ (X₁ n ω i j).im ^ 2) (P₁ n) :=
      hint_sq_c₁.mono'
        ((Complex.continuous_im.measurable.pow_const 2).comp_aemeasurable
          (hm1 i j)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply]
          nlinarith)
    have hsq_re2 : Integrable (fun ω ↦ (X₂ n ω i j).re ^ 2) (P₂ n) :=
      hint_sq_c₂.mono'
        ((Complex.continuous_re.measurable.pow_const 2).comp_aemeasurable
          (hm2 i j)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply]
          nlinarith)
    have hsq_im2 : Integrable (fun ω ↦ (X₂ n ω i j).im ^ 2) (P₂ n) :=
      hint_sq_c₂.mono'
        ((Complex.continuous_im.measurable.pow_const 2).comp_aemeasurable
          (hm2 i j)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply]
          nlinarith)
    simp_rw [hre, him]
    rw [integral_trig_lin_sq θ hint_re1 hint_re2 hsq_re1 hsq_re2 hmean_re2,
      integral_trig_lin_sq θ hint_im1 hint_im2 hsq_im1 hsq_im2 hmean_im2, hc1_eq, hc2_eq]

/-- Real Gaussian trigonometric interpolation preserves `IsSampleCovarianceDataEnsemble` with the
`θ`-independent moment bound `trigInterpMomentBound μ gaussianMomentBound`. -/
theorem isSampleCovarianceDataEnsemble_trigInterpRealGaussian {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble P pDim X μ) (θ : ℝ) :
    IsSampleCovarianceDataEnsemble (fun n ↦ (P n).prod (stdRealMatrixMeasure (pDim n) n)) pDim
      (fun n p ↦ trigInterpMatrix θ (X n p.1) (realGaussianDataMatrix (pDim n) n p.2))
      (trigInterpMomentBound μ gaussianMomentBound) :=
  isSampleCovarianceDataEnsemble_trigInterpMatrix hX
    (isSampleCovarianceDataEnsemble_realGaussianDataMatrix fun n hn ↦
      ((isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX n hn).1) θ

/-- Real Gaussian trigonometric interpolation preserves `IsRealDataEnsemble`. -/
theorem isRealDataEnsemble_trigInterpRealGaussian {Ω : ℕ → Type*} {pDim : ℕ → ℕ}
    {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    (hR : IsRealDataEnsemble pDim X) (θ : ℝ) :
    IsRealDataEnsemble pDim (fun n (p : Ω n × Matrix (Fin (pDim n)) (Fin n) ℝ) ↦
      trigInterpMatrix θ (X n p.1) (realGaussianDataMatrix (pDim n) n p.2)) :=
  isRealDataEnsemble_trigInterpMatrix hR (isRealDataEnsemble_realGaussianDataMatrix pDim) θ

/-- Complex Gaussian trigonometric interpolation preserves `IsSampleCovarianceDataEnsemble` with
the `θ`-independent moment bound `trigInterpMomentBound μ gaussianMomentBound`. -/
theorem isSampleCovarianceDataEnsemble_trigInterpComplexGaussian {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble P pDim X μ) (θ : ℝ) :
    IsSampleCovarianceDataEnsemble
      (fun n ↦ (P n).prod (stdComplexMatrixMeasure (pDim n) n)) pDim
      (fun n p ↦ trigInterpMatrix θ (X n p.1) (complexGaussianDataMatrix (pDim n) n p.2))
      (trigInterpMomentBound μ gaussianMomentBound) :=
  isSampleCovarianceDataEnsemble_trigInterpMatrix hX
    (isSampleCovarianceDataEnsemble_complexGaussianDataMatrix fun n hn ↦
      ((isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX n hn).1) θ

/-- Complex Gaussian trigonometric interpolation preserves `IsComplexDataEnsemble`. -/
theorem isComplexDataEnsemble_trigInterpComplexGaussian {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hC : IsComplexDataEnsemble P pDim X) (θ : ℝ) :
    IsComplexDataEnsemble (fun n ↦ (P n).prod (stdComplexMatrixMeasure (pDim n) n)) pDim
      (fun n p ↦ trigInterpMatrix θ (X n p.1) (complexGaussianDataMatrix (pDim n) n p.2)) :=
  isComplexDataEnsemble_trigInterpMatrix hX
    (isSampleCovarianceDataEnsemble_complexGaussianDataMatrix fun n hn ↦
      ((isSampleCovarianceDataEnsemble_def P pDim X μ).mp hX n hn).1)
    hC (isComplexDataEnsemble_complexGaussianDataMatrix pDim) θ

end TrigonometricInterpolation

end ProbabilityTheory
