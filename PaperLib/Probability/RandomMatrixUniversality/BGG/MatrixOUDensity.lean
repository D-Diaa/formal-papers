/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.MatrixOUKernel

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Matrix Ornstein-Uhlenbeck Coordinate Density

This module lifts the 1D OU kernel and density from `MatrixOUKernel` to the real symmetric matrix
coordinate space `SymCoord N := (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)`:

1. Product factorization of `Measure.pi` under `upperEquivSymCoord N` and of `goeCoordMeasure N`.
2. The matrix OU coordinate measure `ouCoordMeasure N t μ₀` and its exact product Radon-Nikodym
   density `ouMatrixDensity N t μ₀ c` relative to `goeCoordMeasure N`.
3. `O(N)`-invariant global upper/lower/log bounds, `symFrobSq` Gaussian moment integrability
   (`integrable_symFrobSq_pow_goe`), the initial KL entropy bound
   `≤ N^2 * (|log (1 - exp (-t))| + B₀^2)`, and the matrix Mehler semigroup identity.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ## Section 1: Product Factorization and Matrix OU Measure -/

private def sumEquivUpper (N : ℕ) :
    Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} ≃ {ij : Fin N × Fin N // ij.1 ≤ ij.2} where
  toFun := Sum.elim (fun i ↦ ⟨(i, i), le_rfl⟩) (fun p ↦ ⟨p.1, p.2.le⟩)
  invFun := fun p ↦
    if h : p.1.1 = p.1.2 then Sum.inl p.1.1
    else Sum.inr ⟨p.1, lt_of_le_of_ne p.2 h⟩
  left_inv := fun s ↦ by
    cases s with
    | inl i => simp
    | inr p => simp [p.2.ne]
  right_inv := fun p ↦ by
    by_cases h : p.1.1 = p.1.2
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
      ext <;> simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]

/-- Pushing a product measure on upper-triangular coordinates through `upperEquivSymCoord N`
splits it into the product of diagonal and strict-upper product measures. -/
theorem map_upperEquivSymCoord_pi {N : ℕ}
    (μ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, SigmaFinite (μ p)] :
    (Measure.pi μ).map (upperEquivSymCoord N) =
      (Measure.pi fun i : Fin N ↦ μ ⟨(i, i), le_rfl⟩).prod
        (Measure.pi fun p : {ij : Fin N × Fin N // ij.1 < ij.2} ↦ μ ⟨p.1, p.2.le⟩) := by
  set e := sumEquivUpper N
  have hcomp : (upperEquivSymCoord N :
      ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) →
        (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).symm := by
    funext u
    ext i
    · simp [upperEquivSymCoord_apply, e, sumEquivUpper, MeasurableEquiv.sumPiEquivProdPi,
        MeasurableEquiv.piCongrLeft]
    · simp [upperEquivSymCoord_apply, e, sumEquivUpper, MeasurableEquiv.sumPiEquivProdPi,
        MeasurableEquiv.piCongrLeft]
  have hmp_left : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
      (Measure.pi fun s ↦ μ (e s)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hmp_sum : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} ↦ ℝ))
      (Measure.pi fun s ↦ μ (e s))
      ((Measure.pi fun i : Fin N ↦ μ ⟨(i, i), le_rfl⟩).prod
        (Measure.pi fun p : {ij : Fin N × Fin N // ij.1 < ij.2} ↦ μ ⟨p.1, p.2.le⟩)) := by
    simpa [e, sumEquivUpper] using
      measurePreserving_sumPiEquivProdPi
        (μ := fun s : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} ↦ μ (e s))
  rw [hcomp]
  exact (hmp_sum.comp hmp_left.symm).map_eq

/-- Diagonal product Gaussian factor of `goeCoordMeasure N`. -/
def goeDiagMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ gaussianReal 0 (Real.toNNReal (2 / (N : ℝ)))

/-- Definitional expansion of `ProbabilityTheory.goeDiagMeasure`. -/
theorem goeDiagMeasure_def (N : ℕ) :
    goeDiagMeasure N =
      Measure.pi fun _ : Fin N ↦ gaussianReal 0 (Real.toNNReal (2 / (N : ℝ))) := (rfl)

/-- Strict-upper product Gaussian factor of `goeCoordMeasure N`. -/
def goeOffDiagMeasure (N : ℕ) :
    Measure ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
  Measure.pi fun _ : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
    gaussianReal 0 (Real.toNNReal (1 / (N : ℝ)))

/-- Definitional expansion of `ProbabilityTheory.goeOffDiagMeasure`. -/
theorem goeOffDiagMeasure_def (N : ℕ) :
    goeOffDiagMeasure N =
      Measure.pi fun _ : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
        gaussianReal 0 (Real.toNNReal (1 / (N : ℝ))) := (rfl)

instance isProbabilityMeasure_goeDiagMeasure (N : ℕ) :
    IsProbabilityMeasure (goeDiagMeasure N) := by
  rw [goeDiagMeasure_def]; infer_instance

instance isProbabilityMeasure_goeOffDiagMeasure (N : ℕ) :
    IsProbabilityMeasure (goeOffDiagMeasure N) := by
  rw [goeOffDiagMeasure_def]; infer_instance

/-- Exact product factorization of `goeCoordMeasure N` into diagonal and off-diagonal factors. -/
theorem goeCoordMeasure_eq_prod (N : ℕ) :
    goeCoordMeasure N = (goeDiagMeasure N).prod (goeOffDiagMeasure N) := by
  rw [goeCoordMeasure_def, map_upperEquivSymCoord_pi]
  congr 1
  · rw [goeDiagMeasure_def]; congr 1; funext i; simp [goeEntryMeasure_def]
  · rw [goeOffDiagMeasure_def]; congr 1; funext p; simp [goeEntryMeasure_def, p.2.ne]

/-- Product of `withDensity` measures on a finite index set has the product density. -/
theorem pi_withDensity_ofReal {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → ℝ → ℝ) (hf_nn : ∀ i x, 0 ≤ f i x)
    (hf_int : ∀ i, Integrable (f i) (μ i))
    (hprob : ∀ i, (μ i).withDensity (fun x ↦ ENNReal.ofReal (f i x)) Set.univ = 1) :
    Measure.pi (fun i ↦ (μ i).withDensity (fun x ↦ ENNReal.ofReal (f i x))) =
      (Measure.pi μ).withDensity (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) := by
  have hsf : ∀ i, SigmaFinite ((μ i).withDensity (fun x ↦ ENNReal.ofReal (f i x))) := fun i ↦
    @IsFiniteMeasure.toSigmaFinite ℝ _ ((μ i).withDensity (fun x ↦ ENNReal.ofReal (f i x)))
      ⟨by rw [hprob i]; exact ENNReal.one_lt_top⟩
  refine @Measure.pi_eq ι (fun _ ↦ ℝ) _ _ _ hsf _ fun s hs ↦ ?_
  have hprod_nn : ∀ x : ι → ℝ, 0 ≤ ∏ i, f i (x i) := fun x ↦
    Finset.prod_nonneg fun i _ ↦ hf_nn i (x i)
  have hrect : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hrect]
  have hind : ∀ i, ∫⁻ t in s i, ENNReal.ofReal (f i t) ∂(μ i) =
      ENNReal.ofReal (∫ t, (s i).indicator (f i) t ∂(μ i)) := fun i ↦ by
    rw [← lintegral_indicator (hs i)]
    have hcon : (s i).indicator (fun t ↦ ENNReal.ofReal (f i t)) =
        fun t ↦ ENNReal.ofReal ((s i).indicator (f i) t) := by
      funext t; by_cases ht : t ∈ s i <;> simp [ht]
    rw [hcon]
    exact (ofReal_integral_eq_lintegral_ofReal ((hf_int i).indicator (hs i))
      (ae_of_all _ fun t ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn i _) _)).symm
  have heq_ind : (Set.univ.pi s).indicator (fun x : ι → ℝ ↦ ∏ i, f i (x i)) =
      fun x ↦ ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  have hint_rect : Integrable
      ((Set.univ.pi s).indicator (fun x : ι → ℝ ↦ ∏ i, f i (x i))) (Measure.pi μ) := by
    rw [heq_ind]
    exact Integrable.fintype_prod fun i ↦ (hf_int i).indicator (hs i)
  rw [← lintegral_indicator hrect]
  have hcongr : (Set.univ.pi s).indicator
      (fun y : ι → ℝ ↦ ENNReal.ofReal (∏ i, f i (y i))) =
      fun x ↦ ENNReal.ofReal ((Set.univ.pi s).indicator (fun y ↦ ∏ i, f i (y i)) x) := by
    funext x; by_cases hx : x ∈ Set.univ.pi s <;> simp [hx]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_rect
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hprod_nn _) _),
    heq_ind, integral_fintype_prod_eq_prod (f := fun i t ↦ (s i).indicator (f i) t),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg fun t ↦
      Set.indicator_nonneg (fun _ _ ↦ hf_nn i _) _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [withDensity_apply _ (hs i), hind i]

private theorem measurable_ouDensity1D (v t : ℝ) (ν₀ : Measure ℝ) [SFinite ν₀] :
    Measurable (ouDensity1D v t ν₀) := by
  have heq : ouDensity1D v t ν₀ = fun x ↦ ∫ z, ouKernel1D v t x z ∂ν₀ :=
    funext fun x ↦ ouDensity1D_def v t ν₀ x
  rw [heq]
  exact (continuous_ouKernel1D_xz v t).measurable.stronglyMeasurable
    |>.integral_prod_right.measurable

private theorem integrable_ouDensity1D {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] :
    Integrable (ouDensity1D v t ν₀) (gaussianReal 0 (Real.toNNReal v)) := by
  refine ⟨(measurable_ouDensity1D v t ν₀).aestronglyMeasurable, ?_⟩
  have hwd := congr_arg (fun m : Measure ℝ ↦ m Set.univ)
    (ouConvMeasure_eq_withDensity_ouDensity1D hv ht ν₀)
  have hadd : Measurable (fun q : ℝ × ℝ ↦ Real.exp (-t / 2) * q.1 + q.2) := by fun_prop
  have hprob : IsProbabilityMeasure
      (ouConvMeasure (Real.exp (-t / 2)) (Real.toNNReal (v * (1 - Real.exp (-t)))) ν₀) := by
    rw [ouConvMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff hadd.aemeasurable).mpr inferInstance
  rw [@measure_univ _ _ _ hprob, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hwd
  rw [HasFiniteIntegral]
  calc ∫⁻ x, ‖ouDensity1D v t ν₀ x‖ₑ ∂(gaussianReal 0 (Real.toNNReal v))
      = ∫⁻ x, ENNReal.ofReal (ouDensity1D v t ν₀ x) ∂(gaussianReal 0 (Real.toNNReal v)) :=
        lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (ouDensity1D_nonneg _ _ _ _)
    _ = 1 := hwd.symm
    _ < ∞ := ENNReal.one_lt_top

/-- The matrix OU coordinate measure obtained by pushing `Measure.pi (ouFlowEntryMeasure ...)`
through `upperEquivSymCoord N`. -/
def ouCoordMeasure (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) :
    Measure ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
  (Measure.pi fun p ↦ ouFlowEntryMeasure N t p (μ₀ p)).map (upperEquivSymCoord N)

/-- Definitional expansion of `ProbabilityTheory.ouCoordMeasure`. -/
theorem ouCoordMeasure_def (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) :
    ouCoordMeasure N t μ₀ =
      (Measure.pi fun p ↦ ouFlowEntryMeasure N t p (μ₀ p)).map (upperEquivSymCoord N) := (rfl)

instance isProbabilityMeasure_ouCoordMeasure (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)] :
    IsProbabilityMeasure (ouCoordMeasure N t μ₀) := by
  rw [ouCoordMeasure_def]
  exact ⟨by rw [Measure.map_apply (upperEquivSymCoord N).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The product Radon-Nikodym density `p_t(c)` of `ouCoordMeasure N t μ₀` with respect to
`goeCoordMeasure N`. -/
def ouMatrixDensity (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
    (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p))

/-- Definitional expansion of `ProbabilityTheory.ouMatrixDensity`. -/
theorem ouMatrixDensity_def (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ouMatrixDensity N t μ₀ c =
      (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
        (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) := (rfl)

theorem ouMatrixDensity_nonneg (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    0 ≤ ouMatrixDensity N t μ₀ c := by
  rw [ouMatrixDensity_def]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ouDensity1D_nonneg _ _ _ _)
    (Finset.prod_nonneg fun _ _ ↦ ouDensity1D_nonneg _ _ _ _)

/-- Exact Radon-Nikodym density identity for `ouCoordMeasure N t μ₀` relative to
`goeCoordMeasure N`. -/
theorem ouCoordMeasure_eq_withDensity {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)] :
    ouCoordMeasure N t μ₀ =
      (goeCoordMeasure N).withDensity
        (fun c ↦ ENNReal.ofReal (ouMatrixDensity N t μ₀ c)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hv_d : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  have hv_o : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  rw [ouCoordMeasure_def, map_upperEquivSymCoord_pi, goeCoordMeasure_eq_prod]
  let fd : Fin N → ℝ → ℝ := fun i ↦
    ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩)
  let fo : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ → ℝ := fun p ↦
    ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩)
  set γd := gaussianReal 0 (Real.toNNReal (2 / (N : ℝ)))
  set γo := gaussianReal 0 (Real.toNNReal (1 / (N : ℝ)))
  have hdiag_entry : ∀ i : Fin N,
      ouFlowEntryMeasure N t ⟨(i, i), le_rfl⟩ (μ₀ ⟨(i, i), le_rfl⟩) =
        γd.withDensity (fun x ↦ ENNReal.ofReal (fd i x)) := fun i ↦ by
    rw [ouFlowEntryMeasure_def]
    simp only [↓reduceIte]
    rw [show 2 * (1 - Real.exp (-t)) / (N : ℝ) = (2 / (N : ℝ)) * (1 - Real.exp (-t)) by ring]
    exact ouConvMeasure_eq_withDensity_ouDensity1D hv_d ht (μ₀ ⟨(i, i), le_rfl⟩)
  have hprob_d : ∀ i : Fin N,
      γd.withDensity (fun x ↦ ENNReal.ofReal (fd i x)) Set.univ = 1 := fun i ↦ by
    rw [← hdiag_entry i]; exact measure_univ
  have hdiag : (Measure.pi fun i : Fin N ↦ ouFlowEntryMeasure N t ⟨(i, i), le_rfl⟩
      (μ₀ ⟨(i, i), le_rfl⟩)) =
      (goeDiagMeasure N).withDensity (fun x ↦ ENNReal.ofReal (∏ i : Fin N, fd i (x i))) := by
    rw [show (fun i ↦ ouFlowEntryMeasure N t ⟨(i, i), le_rfl⟩ (μ₀ ⟨(i, i), le_rfl⟩)) =
        fun i ↦ γd.withDensity (fun x ↦ ENNReal.ofReal (fd i x)) from funext hdiag_entry,
      goeDiagMeasure_def]
    exact pi_withDensity_ofReal (fun _ ↦ γd) fd
      (fun i x ↦ ouDensity1D_nonneg _ _ _ _)
      (fun i ↦ integrable_ouDensity1D hv_d ht _) hprob_d
  have hoff_entry : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      ouFlowEntryMeasure N t ⟨p.1, p.2.le⟩ (μ₀ ⟨p.1, p.2.le⟩) =
        γo.withDensity (fun x ↦ ENNReal.ofReal (fo p x)) := fun p ↦ by
    rw [ouFlowEntryMeasure_def]
    simp only [p.2.ne, ↓reduceIte]
    rw [show 1 * (1 - Real.exp (-t)) / (N : ℝ) = (1 / (N : ℝ)) * (1 - Real.exp (-t)) by ring]
    exact ouConvMeasure_eq_withDensity_ouDensity1D hv_o ht (μ₀ ⟨p.1, p.2.le⟩)
  have hprob_o : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      γo.withDensity (fun x ↦ ENNReal.ofReal (fo p x)) Set.univ = 1 := fun p ↦ by
    rw [← hoff_entry p]; exact measure_univ
  have hoff : (Measure.pi fun p : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
      ouFlowEntryMeasure N t ⟨p.1, p.2.le⟩ (μ₀ ⟨p.1, p.2.le⟩)) =
      (goeOffDiagMeasure N).withDensity (fun y ↦ ENNReal.ofReal
        (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, fo p (y p))) := by
    rw [show (fun p : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
          ouFlowEntryMeasure N t ⟨p.1, p.2.le⟩ (μ₀ ⟨p.1, p.2.le⟩)) =
        fun p ↦ γo.withDensity (fun x ↦ ENNReal.ofReal (fo p x)) from funext hoff_entry,
      goeOffDiagMeasure_def]
    exact pi_withDensity_ofReal (fun _ ↦ γo) fo
      (fun p x ↦ ouDensity1D_nonneg _ _ _ _)
      (fun p ↦ integrable_ouDensity1D hv_o ht _) hprob_o
  rw [hdiag, hoff]
  have hmd : Measurable (fun x : Fin N → ℝ ↦ ENNReal.ofReal (∏ i : Fin N, fd i (x i))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_ouDensity1D _ _ _).comp (measurable_pi_apply i))
  have hmo : Measurable (fun y : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ ↦ ENNReal.ofReal
      (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, fo p (y p))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Finset.measurable_prod Finset.univ fun p _ ↦
        (measurable_ouDensity1D _ _ _).comp (measurable_pi_apply p))
  rw [prod_withDensity hmd hmo]
  congr 1
  funext c
  rw [ouMatrixDensity_def, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦
    ouDensity1D_nonneg _ _ _ _)]

theorem measurable_ouMatrixDensity (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, SFinite (μ₀ p)] :
    Measurable (ouMatrixDensity N t μ₀) := by
  have heq : ouMatrixDensity N t μ₀ = fun c ↦
      (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
        (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) := rfl
  rw [heq]
  exact (Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_ouDensity1D _ _ _).comp ((measurable_pi_apply i).comp measurable_fst)).mul
    (Finset.measurable_prod Finset.univ fun p _ ↦
      (measurable_ouDensity1D _ _ _).comp ((measurable_pi_apply p).comp measurable_snd))

/-- `ouMatrixDensity N t μ₀` integrates to `1` under `goeCoordMeasure N`. -/
theorem integral_ouMatrixDensity_eq_one {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)] :
    ∫ c, ouMatrixDensity N t μ₀ c ∂(goeCoordMeasure N) = 1 := by
  have hwd := congr_arg (fun m ↦ m Set.univ) (ouCoordMeasure_eq_withDensity hN ht μ₀)
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hwd
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (ouMatrixDensity_nonneg N t μ₀))
    (measurable_ouMatrixDensity N t μ₀).aestronglyMeasurable, hwd.symm, ENNReal.toReal_one]

/-! ## Section 2: `O(N)`-Invariant Bounds, Gaussian Moments, KL Bound, and Semigroup -/

/-- `symFrobSq` is invariant under orthogonal conjugation `adSymCLM U`. -/
@[simp]
theorem symFrobSq_adSymCLM {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symFrobSq (adSymCLM U c) = symFrobSq c := by
  have hUtU : U.1ᵀ * U.1 = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [symFrobSq_def, symFrobSq_def, ← trace_sq_realSymOfCoord, ← trace_sq_realSymOfCoord,
    realSymOfCoord_adSymCLM, sq, sq]
  calc (U.1 * realSymOfCoord c * U.1ᵀ * (U.1 * realSymOfCoord c * U.1ᵀ)).trace
      = (U.1 * realSymOfCoord c * (U.1ᵀ * U.1) * realSymOfCoord c * U.1ᵀ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (U.1 * realSymOfCoord c * realSymOfCoord c * U.1ᵀ).trace := by
        rw [hUtU, Matrix.mul_one]
    _ = (U.1ᵀ * U.1 * realSymOfCoord c * realSymOfCoord c).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (realSymOfCoord c * realSymOfCoord c).trace := by
        rw [hUtU, one_mul]

/-- Explicit upper bound constant `ouMatrixUpperBound N B₀ t` for `ouMatrixDensity` (decreasing in
`t` for `t > 0`). -/
def ouMatrixUpperBound (N : ℕ) (B₀ t : ℝ) : ℝ :=
  ((Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B₀ ^ 2 / 4)) ^ N *
    ((Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B₀ ^ 2 / 2)) ^
      (Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2})

/-- Definitional expansion of `ProbabilityTheory.ouMatrixUpperBound`. -/
theorem ouMatrixUpperBound_def (N : ℕ) (B₀ t : ℝ) :
    ouMatrixUpperBound N B₀ t =
      ((Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B₀ ^ 2 / 4)) ^ N *
        ((Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B₀ ^ 2 / 2)) ^
          (Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}) := (rfl)

theorem ouMatrixUpperBound_pos {t : ℝ} (ht : 0 < t) (N : ℕ) (B₀ : ℝ) :
    0 < ouMatrixUpperBound N B₀ t := by
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  rw [ouMatrixUpperBound_def]; positivity

theorem ouMatrixUpperBound_anti {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂)
    (N : ℕ) (B₀ : ℝ) :
    ouMatrixUpperBound N B₀ t₂ ≤ ouMatrixUpperBound N B₀ t₁ := by
  have hs₁ : 0 < 1 - Real.exp (-t₁) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht₁)]
  have hs_le : 1 - Real.exp (-t₁) ≤ 1 - Real.exp (-t₂) := by
    have : Real.exp (-t₂) ≤ Real.exp (-t₁) := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [ouMatrixUpperBound_def, ouMatrixUpperBound_def]
  gcongr

/-- Global uniform upper bound on `ouMatrixDensity N t μ₀ c` under `|z| ≤ B₀ / √N` a.e. -/
theorem ouMatrixDensity_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ouMatrixDensity N t μ₀ c ≤ ouMatrixUpperBound N B₀ t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hv_d : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  have hv_o : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hBsq_d : (B₀ / Real.sqrt N) ^ 2 / (2 * (2 / (N : ℝ))) = B₀ ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt hNpos.le]; field_simp [hNpos.ne']; ring
  have hBsq_o : (B₀ / Real.sqrt N) ^ 2 / (2 * (1 / (N : ℝ))) = B₀ ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt hNpos.le]; field_simp [hNpos.ne']
  rw [ouMatrixDensity_def, ouMatrixUpperBound_def]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ ouDensity1D_nonneg _ _ _ _)
    (by
      have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
      positivity)
  · calc ∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)
        ≤ ∏ _i : Fin N, (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B₀ ^ 2 / 4) := by
          gcongr with i
          · exact fun _ _ ↦ ouDensity1D_nonneg _ _ _ _
          · rw [← hBsq_d]; exact ouDensity1D_le hv_d ht (hbd ⟨(i, i), le_rfl⟩) (c.1 i)
      _ = ((Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B₀ ^ 2 / 4)) ^ N := by simp
  · calc ∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)
        ≤ ∏ _p : {ij : Fin N × Fin N // ij.1 < ij.2},
          (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B₀ ^ 2 / 2) := by
          gcongr with p
          · exact fun _ _ ↦ ouDensity1D_nonneg _ _ _ _
          · rw [← hBsq_o]; exact ouDensity1D_le hv_o ht (hbd ⟨p.1, p.2.le⟩) (c.2 p)
      _ = ((Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B₀ ^ 2 / 2)) ^
            (Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}) := by simp

/-- `O(N)`-invariant explicit positive Gaussian lower bound on `ouMatrixDensity N t μ₀ c`! -/
theorem ouMatrixDensity_ge {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ((Real.sqrt (1 - Real.exp (-t)))⁻¹) ^
        (N + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}) *
      Real.exp (-(N : ℝ) * Real.exp (-t) / (2 * (1 - Real.exp (-t))) * symFrobSq c -
        ((N : ℝ) / 2 + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}) *
          B₀ ^ 2 / (1 - Real.exp (-t))) ≤
      ouMatrixDensity N t μ₀ c := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  have hv_d : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  have hv_o : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  set s := 1 - Real.exp (-t)
  set e := Real.exp (-t)
  set K := Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}
  have hdiag : (∏ i : Fin N, (Real.sqrt s)⁻¹ *
      Real.exp (-(e * (c.1 i) ^ 2 + (B₀ / Real.sqrt N) ^ 2) / ((2 / (N : ℝ)) * s))) ≤
      ∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) := by
    gcongr with i
    exact ouDensity1D_ge hv_d ht (hbd ⟨(i, i), le_rfl⟩) (c.1 i)
  have hoff : (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (Real.sqrt s)⁻¹ *
      Real.exp (-(e * (c.2 p) ^ 2 + (B₀ / Real.sqrt N) ^ 2) / ((1 / (N : ℝ)) * s))) ≤
      ∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) := by
    gcongr with p
    exact ouDensity1D_ge hv_o ht (hbd ⟨p.1, p.2.le⟩) (c.2 p)
  have hprod_le := mul_le_mul hdiag hoff (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (Finset.prod_nonneg fun _ _ ↦ ouDensity1D_nonneg _ _ _ _)
  rw [← ouMatrixDensity_def] at hprod_le
  refine le_trans ?_ hprod_le
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Real.exp_sum]
  have hexp_eq :
      -(N : ℝ) * e / (2 * s) * symFrobSq c - ((N : ℝ) / 2 + K) * B₀ ^ 2 / s =
        (∑ i : Fin N, -(e * (c.1 i) ^ 2 + (B₀ / Real.sqrt N) ^ 2) / ((2 / (N : ℝ)) * s)) +
        (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          -(e * (c.2 p) ^ 2 + (B₀ / Real.sqrt N) ^ 2) / ((1 / (N : ℝ)) * s)) := by
    have hsd : ∀ i : Fin N,
        -(e * (c.1 i) ^ 2 + (B₀ / Real.sqrt N) ^ 2) / ((2 / (N : ℝ)) * s) =
        -(N : ℝ) * e / (2 * s) * (c.1 i) ^ 2 - B₀ ^ 2 / (2 * s) := fun i ↦ by
      rw [div_pow, Real.sq_sqrt hNpos.le]; field_simp [hNpos.ne', hs.ne']; ring
    have hso : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        -(e * (c.2 p) ^ 2 + (B₀ / Real.sqrt N) ^ 2) / ((1 / (N : ℝ)) * s) =
        (-(N : ℝ) * e / s) * (c.2 p) ^ 2 - B₀ ^ 2 / s := fun p ↦ by
      rw [div_pow, Real.sq_sqrt hNpos.le]; field_simp [hNpos.ne', hs.ne']; ring
    simp_rw [hsd, hso, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [symFrobSq_def]
    dsimp only [K]
    field_simp [hs.ne']
    ring
  rw [hexp_eq, Real.exp_add, pow_add]
  exact le_of_eq (mul_mul_mul_comm _ _ _ _)

theorem ouMatrixDensity_pos {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    0 < ouMatrixDensity N t μ₀ c := by
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  exact lt_of_lt_of_le (by positivity) (ouMatrixDensity_ge hN ht μ₀ hbd c)

/-- Explicit `O(N)`-invariant quadratic bound on `|log (ouMatrixDensity N t μ₀ c)|`. -/
theorem abs_log_ouMatrixDensity_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    |Real.log (ouMatrixDensity N t μ₀ c)| ≤
      (N + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) *
        (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 2 + B₀ ^ 2 / (1 - Real.exp (-t))) +
      ((N : ℝ) / (2 * (1 - Real.exp (-t)))) * symFrobSq c := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  have hs1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  have hlogs : Real.log (1 - Real.exp (-t)) ≤ 0 := Real.log_nonpos hs.le hs1
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set K := Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}
  have hpos := ouMatrixDensity_pos hN ht μ₀ hbd c
  have hup : Real.log (ouMatrixDensity N t μ₀ c) ≤
      ((N : ℝ) + K) * (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 2) := by
    calc Real.log (ouMatrixDensity N t μ₀ c)
        ≤ Real.log (ouMatrixUpperBound N B₀ t) :=
          Real.log_le_log hpos (ouMatrixDensity_le hN ht μ₀ hbd c)
      _ = (N : ℝ) * (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 4) +
            (K : ℝ) * (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 2) := by
          rw [ouMatrixUpperBound_def, Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow,
            Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_inv, Real.log_sqrt hs.le, Real.log_exp, Real.log_exp]
          dsimp only [K]; ring
      _ ≤ ((N : ℝ) + K) * (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 2) := by
          nlinarith [sq_nonneg B₀]
  have hlo : -(((N : ℝ) + K) * (B₀ ^ 2 / (1 - Real.exp (-t))) +
      ((N : ℝ) / (2 * (1 - Real.exp (-t)))) * symFrobSq c) ≤
      Real.log (ouMatrixDensity N t μ₀ c) := by
    have hge := Real.log_le_log (by positivity) (ouMatrixDensity_ge hN ht μ₀ hbd c)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_inv,
      Real.log_sqrt hs.le, Real.log_exp] at hge
    have hsf_nn : 0 ≤ symFrobSq c := by
      rw [symFrobSq_def]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have h1 : (N : ℝ) * Real.exp (-t) / (2 * (1 - Real.exp (-t))) * symFrobSq c ≤
        (N : ℝ) / (2 * (1 - Real.exp (-t))) * symFrobSq c := by
      have : (N : ℝ) * Real.exp (-t) ≤ (N : ℝ) := by nlinarith
      gcongr
    have h2 : ((N : ℝ) / 2 + K) * B₀ ^ 2 / (1 - Real.exp (-t)) ≤
        ((N : ℝ) + K) * (B₀ ^ 2 / (1 - Real.exp (-t))) := by
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hs.le
      nlinarith [sq_nonneg B₀]
    have h3 : 0 ≤ ((N + K : ℕ) : ℝ) * -(Real.log (1 - Real.exp (-t)) / 2) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have h4 : (-(N : ℝ) * Real.exp (-t) / (2 * (1 - Real.exp (-t)))) * symFrobSq c =
        -((N : ℝ) * Real.exp (-t) / (2 * (1 - Real.exp (-t))) * symFrobSq c) := by ring
    dsimp only [K] at hge h2 h3 ⊢
    linarith [hge, h1, h2, h3, h4]
  rw [abs_le]
  have hA_nn : 0 ≤ ((N : ℝ) + K) *
      (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 2) :=
    mul_nonneg (by positivity) (by nlinarith [sq_nonneg B₀])
  have hB_nn : 0 ≤ ((N : ℝ) + K) * (B₀ ^ 2 / (1 - Real.exp (-t))) := by positivity
  have hC_nn : 0 ≤ ((N : ℝ) / (2 * (1 - Real.exp (-t)))) * symFrobSq c := by
    have hsf_nn : 0 ≤ symFrobSq c := by
      rw [symFrobSq_def]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    positivity
  constructor <;> dsimp only [K] at hup hlo hA_nn hB_nn ⊢ <;> linarith

/-! ## Section 3: Gaussian Moments, Initial KL Bound, and Matrix Mehler Semigroup -/

/-- Exact cardinality identity `Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} = N * (N - 1) / 2`
expressed over `ℝ`. -/
theorem card_strictUpper_cast (N : ℕ) :
    (Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hnat : 2 * Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} + N = N * N := by
    have hsum : Fintype.card (Fin N × Fin N) =
        Fintype.card {ij : Fin N × Fin N // ij.1 = ij.2} +
        Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} +
        Fintype.card {ij : Fin N × Fin N // ij.2 < ij.1} := by
      have hd1 : Disjoint (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2)
          ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2) ∪
           (Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1)) := by
        rw [Finset.disjoint_left]
        intro ⟨i, j⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h1 h2
        rcases h2 with h | h <;> exact h.ne (by omega)
      have hd2 : Disjoint (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2)
          (Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1) := by
        rw [Finset.disjoint_left]
        intro ⟨i, j⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact lt_asymm h1 h2
      have hunion : (Finset.univ : Finset (Fin N × Fin N)) =
          (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2) ∪
          ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2) ∪
           (Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1)) := by
        ext ⟨i, j⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have h1 : (Finset.univ : Finset (Fin N × Fin N)).card =
          (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card +
          ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card +
           (Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1).card) := by
        conv_lhs => rw [hunion]
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
      simp only [Fintype.card_subtype]
      rw [← Finset.card_univ]
      omega
    have hdiag : Fintype.card {ij : Fin N × Fin N // ij.1 = ij.2} = N := by
      refine Fintype.card_congr
        { toFun := fun p ↦ p.1.1
          invFun := fun i ↦ ⟨(i, i), rfl⟩
          left_inv := fun ⟨⟨i, j⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h)
          right_inv := fun _ ↦ rfl } |>.trans (Fintype.card_fin N)
    have hswap : Fintype.card {ij : Fin N × Fin N // ij.2 < ij.1} =
        Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} :=
      Fintype.card_congr
        { toFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩
          invFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have htot : Fintype.card (Fin N × Fin N) = N * N := by simp
    omega
  have hreal : (2 : ℝ) * (Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) + (N : ℝ) =
      (N : ℝ) * (N : ℝ) := by exact_mod_cast hnat
  linarith

private theorem integrable_pi_coord_pow {ι : Type*} [Fintype ι] {v : ℝ≥0} (k : ℕ) (i : ι) :
    Integrable (fun x : ι → ℝ ↦ (x i) ^ k) (Measure.pi fun _ : ι ↦ gaussianReal 0 v) := by
  have h1 : Integrable (fun t : ℝ ↦ t ^ k) (gaussianReal 0 v) := by
    by_cases hk : k = 0
    · subst hk; simp
    · have hmem := memLp_id_gaussianReal (μ := 0) (v := v) (k : ℝ≥0)
      have hne0 : (((k : ℝ≥0) : ℝ≥0∞)) ≠ 0 := by positivity
      have hint := hmem.integrable_norm_rpow hne0 ENNReal.coe_ne_top
      refine hint.mono'
        (by fun_prop : Continuous fun t : ℝ ↦ t ^ k).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      have htr : (((k : ℝ≥0) : ℝ≥0∞)).toReal = (k : ℝ) := by
        rw [ENNReal.coe_toReal, NNReal.coe_natCast]
      rw [htr, Real.norm_eq_abs, abs_pow, id_eq, Real.norm_eq_abs, Real.rpow_natCast]
  exact (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 v) i).integrable_comp_of_integrable
    h1

/-- Every power `(symFrobSq c)^k` is integrable under `goeCoordMeasure N`. -/
theorem integrable_symFrobSq_goe (N : ℕ) :
    Integrable (fun c ↦ symFrobSq c) (goeCoordMeasure N) := by
  rw [goeCoordMeasure_eq_prod]
  have hd : Integrable (fun x : Fin N → ℝ ↦ ∑ i : Fin N, (x i) ^ 2) (goeDiagMeasure N) :=
    integrable_finsetSum _ fun i _ ↦ integrable_pi_coord_pow 2 i
  have ho : Integrable (fun y : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ ↦
      2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (y p) ^ 2) (goeOffDiagMeasure N) :=
    (integrable_finsetSum _ fun p _ ↦ integrable_pi_coord_pow 2 p).const_mul 2
  have heq : (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
      symFrobSq c) =
      fun c ↦ (∑ i : Fin N, (c.1 i) ^ 2) +
        2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2 :=
    funext fun c ↦ symFrobSq_def c
  rw [heq]
  exact (hd.comp_fst (goeOffDiagMeasure N)).add (ho.comp_snd (goeDiagMeasure N))

theorem integrable_symFrobSq_pow_goe (N k : ℕ) :
    Integrable (fun c ↦ (symFrobSq c) ^ k) (goeCoordMeasure N) := by
  rw [goeCoordMeasure_eq_prod]
  have hm : (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
      (symFrobSq c) ^ k) =
      fun c ↦ ((∑ i : Fin N, (c.1 i) ^ 2) +
        2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2) ^ k :=
    funext fun c ↦ by rw [symFrobSq_def]
  rw [hm]
  set M : ℕ := N + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}
  have hc_cont : Continuous
      (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
        ((∑ i : Fin N, (c.1 i) ^ 2) +
          2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2) ^ k) := by fun_prop
  by_cases hM : M = 0
  · refine Integrable.of_bound hc_cont.aestronglyMeasurable 1 (ae_of_all _ fun c ↦ ?_)
    have hN0 : N = 0 := by omega
    subst hN0
    have hemp : IsEmpty {ij : Fin 0 × Fin 0 // ij.1 < ij.2} := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, norm_pow, norm_zero,
      ge_iff_le]
    rcases k with _ | k <;> simp
  · have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    let S : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) → ℝ := fun c ↦
      ((2 * (M : ℝ)) ^ k) *
        ((∑ i : Fin N, ((c.1 i) ^ 2) ^ k) +
          ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, ((c.2 p) ^ 2) ^ k)
    have hS_int : Integrable S ((goeDiagMeasure N).prod (goeOffDiagMeasure N)) := by
      have hd : Integrable (fun x : Fin N → ℝ ↦ ∑ i : Fin N, (x i) ^ (2 * k))
          (goeDiagMeasure N) :=
        integrable_finsetSum _ fun i _ ↦ integrable_pi_coord_pow (2 * k) i
      have ho : Integrable (fun y : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ ↦
          ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (y p) ^ (2 * k)) (goeOffDiagMeasure N) :=
        integrable_finsetSum _ fun p _ ↦ integrable_pi_coord_pow (2 * k) p
      have heqS : S = fun c ↦ ((2 * (M : ℝ)) ^ k) *
          ((∑ i : Fin N, (c.1 i) ^ (2 * k)) +
            ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ (2 * k)) := by
        funext c; dsimp only [S]; simp_rw [← pow_mul]
      rw [heqS]
      exact ((hd.comp_fst _).add (ho.comp_snd _)).const_mul _
    refine hS_int.mono' hc_cont.aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
    have hnn : 0 ≤ (∑ i : Fin N, (c.1 i) ^ 2) +
        2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [Real.norm_of_nonneg (pow_nonneg hnn k)]
    rcases k with _ | k
    · simp only [pow_zero, S, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, one_mul]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM
      have hMeq : (N : ℝ) +
          (Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) = (M : ℝ) := by
        dsimp only [M]; push_cast; ring
      linarith
    · let f : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ :=
        Sum.elim (fun i ↦ (c.1 i) ^ 2) (fun p ↦ (c.2 p) ^ 2)
      have hcard : Fintype.card (Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2}) = M := by
        simp [M]
      have hne_univ :
          (Finset.univ : Finset (Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2})).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
      obtain ⟨s₀, _, hs₀⟩ := Finset.exists_max_image Finset.univ f hne_univ
      have hf_nn : ∀ s, 0 ≤ f s := fun s ↦ by cases s <;> exact sq_nonneg _
      have hle_sum : (∑ i : Fin N, (c.1 i) ^ 2) +
          2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2 ≤
          2 * ∑ s : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2}, f s := by
        rw [Fintype.sum_sum_type]
        simp only [f, Sum.elim_inl, Sum.elim_inr]
        have : 0 ≤ ∑ i : Fin N, (c.1 i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      have hsum_le_max : ∑ s, f s ≤ (M : ℝ) * f s₀ := by
        calc ∑ s, f s ≤ ∑ _s : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2}, f s₀ :=
              Finset.sum_le_sum fun s _ ↦ hs₀ s (Finset.mem_univ s)
          _ = (M : ℝ) * f s₀ := by simp [Finset.card_univ, hcard]
      have hmax_le_sum : (f s₀) ^ (k + 1) ≤ ∑ s, (f s) ^ (k + 1) :=
        Finset.single_le_sum (fun s _ ↦ pow_nonneg (hf_nn s) _) (Finset.mem_univ s₀)
      calc ((∑ i : Fin N, (c.1 i) ^ 2) +
            2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2) ^ (k + 1)
          ≤ (2 * ∑ s, f s) ^ (k + 1) := pow_le_pow_left₀ hnn hle_sum _
        _ ≤ (2 * ((M : ℝ) * f s₀)) ^ (k + 1) := by
            gcongr
            exact mul_nonneg zero_le_two (Finset.sum_nonneg fun s _ ↦ hf_nn s)
        _ = (2 * (M : ℝ)) ^ (k + 1) * (f s₀) ^ (k + 1) := by
            rw [← mul_assoc, mul_pow]
        _ ≤ (2 * (M : ℝ)) ^ (k + 1) * ∑ s, (f s) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hmax_le_sum (by positivity)
        _ = S c := by
            dsimp only [S]
            rw [Fintype.sum_sum_type]
            simp only [f, Sum.elim_inl, Sum.elim_inr]

/-- Additive KL factorization for a product of densities on a finite product measure. -/
private theorem integral_pi_prod_mul_log {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → ℝ → ℝ) (hf_pos : ∀ i x, 0 < f i x)
    (hf_int : ∀ i, Integrable (f i) (μ i))
    (hf_one : ∀ i, ∫ x, f i x ∂(μ i) = 1)
    (hfl_int : ∀ i, Integrable (fun x ↦ f i x * Real.log (f i x)) (μ i)) :
    ∫ x, (∏ i, f i (x i)) * Real.log (∏ i, f i (x i)) ∂(Measure.pi μ) =
      ∑ i, ∫ t, f i t * Real.log (f i t) ∂(μ i) := by
  classical
  let g : ι → ι → ℝ → ℝ := fun i j t ↦
    if j = i then f j t * Real.log (f j t) else f j t
  have hlog : ∀ x : ι → ℝ,
      (∏ i, f i (x i)) * Real.log (∏ i, f i (x i)) =
        ∑ i : ι, ∏ j : ι, g i j (x j) := by
    intro x
    rw [Real.log_prod (fun i _ ↦ (hf_pos i (x i)).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : (∏ j : ι, g i j (x j)) =
        (∏ j ∈ Finset.univ.erase i, f j (x j)) * (f i (x i) * Real.log (f i (x i))) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g i j (x j)) (Finset.mem_univ i),
        mul_comm]
      have hi : g i i (x i) = f i (x i) * Real.log (f i (x i)) := by simp [g]
      rw [hi]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [g, Finset.ne_of_mem_erase hj]
    rw [hsplit, ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ i)]
    ring
  simp_rw [hlog]
  have hint_term : ∀ i : ι, Integrable (fun x : ι → ℝ ↦ ∏ j : ι, g i j (x j))
      (Measure.pi μ) := fun i ↦
    Integrable.fintype_prod (f := g i) fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [g] using hfl_int j
      · simpa [g, hj] using hf_int j
  rw [integral_finsetSum _ fun i _ ↦ hint_term i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_fintype_prod_eq_prod (f := g i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : ∫ t, g i i t ∂(μ i) = ∫ t, f i t * Real.log (f i t) ∂(μ i) := by
    simp [g]
  have h1 : ∏ j ∈ Finset.univ.erase i, ∫ t, g i j t ∂(μ j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    simp [g, Finset.ne_of_mem_erase hj, hf_one j]
  rw [hi, h1, mul_one]

private theorem integrable_pi_prod_mul_log {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → ℝ → ℝ) (hf_pos : ∀ i x, 0 < f i x)
    (hf_int : ∀ i, Integrable (f i) (μ i))
    (hfl_int : ∀ i, Integrable (fun x ↦ f i x * Real.log (f i x)) (μ i)) :
    Integrable (fun x : ι → ℝ ↦ (∏ i, f i (x i)) * Real.log (∏ i, f i (x i)))
      (Measure.pi μ) := by
  classical
  let g : ι → ι → ℝ → ℝ := fun i j t ↦
    if j = i then f j t * Real.log (f j t) else f j t
  have hlog : (fun x : ι → ℝ ↦ (∏ i, f i (x i)) * Real.log (∏ i, f i (x i))) =
      fun x ↦ ∑ i : ι, ∏ j : ι, g i j (x j) := by
    funext x
    rw [Real.log_prod (fun i _ ↦ (hf_pos i (x i)).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : (∏ j : ι, g i j (x j)) =
        (∏ j ∈ Finset.univ.erase i, f j (x j)) * (f i (x i) * Real.log (f i (x i))) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g i j (x j)) (Finset.mem_univ i),
        mul_comm]
      have hi : g i i (x i) = f i (x i) * Real.log (f i (x i)) := by simp [g]
      rw [hi]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [g, Finset.ne_of_mem_erase hj]
    rw [hsplit, ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ i)]
    ring
  rw [hlog]
  refine integrable_finsetSum _ fun i _ ↦ Integrable.fintype_prod (f := g i) fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa [g] using hfl_int j
  · simpa [g, hj] using hf_int j

/-- Exact KL entropy upper bound for `ouMatrixDensity N t μ₀` under entrywise support bound
`|z| ≤ B₀ / √N`:
`∫ p_t * log p_t dγ_GOE ≤ N^2 * (|log (1 - exp (-t))| + B₀^2)`. -/
theorem integral_ouMatrixDensity_mul_log_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    ∫ c, ouMatrixDensity N t μ₀ c * Real.log (ouMatrixDensity N t μ₀ c)
        ∂(goeCoordMeasure N) ≤
      (N : ℝ) ^ 2 * (|Real.log (1 - Real.exp (-t))| + B₀ ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hv_d : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  have hv_o : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  have hlogs : Real.log (1 - Real.exp (-t)) ≤ 0 :=
    Real.log_nonpos hs.le (by linarith [Real.exp_pos (-t)])
  set fd : Fin N → ℝ → ℝ :=
    fun i ↦ ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩)
  set fo : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ → ℝ :=
    fun p ↦ ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩)
  set γd := gaussianReal 0 (Real.toNNReal (2 / (N : ℝ)))
  set γo := gaussianReal 0 (Real.toNNReal (1 / (N : ℝ)))
  have hfd_pos : ∀ i x, 0 < fd i x := fun i x ↦ ouDensity1D_pos hv_d ht (hbd _) x
  have hfo_pos : ∀ p x, 0 < fo p x := fun p x ↦ ouDensity1D_pos hv_o ht (hbd _) x
  have hfd_one : ∀ i, ∫ x, fd i x ∂γd = 1 := fun i ↦ integral_ouDensity1D_eq_one hv_d ht _
  have hfo_one : ∀ p, ∫ x, fo p x ∂γo = 1 := fun p ↦ integral_ouDensity1D_eq_one hv_o ht _
  have hfd_int : ∀ i, Integrable (fd i) γd := fun i ↦ integrable_ouDensity1D hv_d ht _
  have hfo_int : ∀ p, Integrable (fo p) γo := fun p ↦ integrable_ouDensity1D hv_o ht _
  have hint_log_1d : ∀ (v B : ℝ) (hv : 0 < v) (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (h : ∀ᵐ z ∂ν, |z| ≤ B),
      Integrable (fun x ↦ ouDensity1D v t ν x * Real.log (ouDensity1D v t ν x))
        (gaussianReal 0 (Real.toNNReal v)) := fun v B hv ν _ h ↦ by
    set hM := (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v))
    have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 (Real.toNNReal v)) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_id_gaussianReal (μ := 0) (v := Real.toNNReal v) 2).integrable_sq
    have hdom : Integrable (fun x : ℝ ↦ hM *
        (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) +
          (x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t)))))
        (gaussianReal 0 (Real.toNNReal v)) :=
      ((integrable_const _).add ((hx2.add (integrable_const _)).div_const _)).const_mul _
    refine hdom.mono' (Real.continuous_mul_log.comp
      (contDiff_ouDensity1D hv ht h).continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouDensity1D_nonneg _ _ _ _)]
    exact mul_le_mul (ouDensity1D_le hv ht h x) (abs_log_ouDensity1D_le hv ht h x)
      (abs_nonneg _) (by positivity)
  have hfdl_int : ∀ i, Integrable (fun x ↦ fd i x * Real.log (fd i x)) γd := fun i ↦
    hint_log_1d _ _ hv_d _ (hbd _)
  have hfol_int : ∀ p, Integrable (fun x ↦ fo p x * Real.log (fo p x)) γo := fun p ↦
    hint_log_1d _ _ hv_o _ (hbd _)
  let Pd : (Fin N → ℝ) → ℝ := fun x ↦ ∏ i : Fin N, fd i (x i)
  let Po : ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) → ℝ := fun y ↦ ∏ p, fo p (y p)
  have hPd_pos : ∀ x, 0 < Pd x := fun x ↦ Finset.prod_pos fun i _ ↦ hfd_pos i (x i)
  have hPo_pos : ∀ y, 0 < Po y := fun y ↦ Finset.prod_pos fun p _ ↦ hfo_pos p (y p)
  have hPd_int : Integrable Pd (goeDiagMeasure N) := by
    rw [goeDiagMeasure_def]; exact Integrable.fintype_prod hfd_int
  have hPo_int : Integrable Po (goeOffDiagMeasure N) := by
    rw [goeOffDiagMeasure_def]; exact Integrable.fintype_prod hfo_int
  have hPd_one : ∫ x, Pd x ∂(goeDiagMeasure N) = 1 := by
    rw [goeDiagMeasure_def, integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_one fun i _ ↦ hfd_one i
  have hPo_one : ∫ y, Po y ∂(goeOffDiagMeasure N) = 1 := by
    rw [goeOffDiagMeasure_def, integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_one fun p _ ↦ hfo_one p
  have hPd_log_int : Integrable (fun x ↦ Pd x * Real.log (Pd x)) (goeDiagMeasure N) := by
    rw [goeDiagMeasure_def]
    exact integrable_pi_prod_mul_log _ fd hfd_pos hfd_int hfdl_int
  have hPo_log_int : Integrable (fun y ↦ Po y * Real.log (Po y)) (goeOffDiagMeasure N) := by
    rw [goeOffDiagMeasure_def]
    exact integrable_pi_prod_mul_log _ fo hfo_pos hfo_int hfol_int
  have hsplit_eq : (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
      ouMatrixDensity N t μ₀ c * Real.log (ouMatrixDensity N t μ₀ c)) =
      fun c ↦ (Pd c.1 * Real.log (Pd c.1)) * Po c.2 + Pd c.1 * (Po c.2 * Real.log (Po c.2)) := by
    funext c
    rw [ouMatrixDensity_def]
    change (Pd c.1 * Po c.2) * Real.log (Pd c.1 * Po c.2) = _
    rw [Real.log_mul (hPd_pos c.1).ne' (hPo_pos c.2).ne']
    ring
  rw [goeCoordMeasure_eq_prod, hsplit_eq,
    integral_add (hPd_log_int.mul_prod hPo_int) (hPd_int.mul_prod hPo_log_int),
    integral_prod_mul (f := fun x ↦ Pd x * Real.log (Pd x)) (g := Po),
    integral_prod_mul (f := Pd) (g := fun y ↦ Po y * Real.log (Po y)),
    hPo_one, hPd_one, mul_one, one_mul]
  rw [show ∫ x, Pd x * Real.log (Pd x) ∂(goeDiagMeasure N) =
      ∑ i : Fin N, ∫ u, fd i u * Real.log (fd i u) ∂γd from
      integral_pi_prod_mul_log _ fd hfd_pos hfd_int hfd_one hfdl_int,
    show ∫ y, Po y * Real.log (Po y) ∂(goeOffDiagMeasure N) =
      ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, ∫ u, fo p u * Real.log (fo p u) ∂γo from
      integral_pi_prod_mul_log _ fo hfo_pos hfo_int hfo_one hfol_int]
  have hBsq_d : (B₀ / Real.sqrt N) ^ 2 / (2 * (2 / (N : ℝ))) = B₀ ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt hNpos.le]; field_simp [hNpos.ne']; ring
  have hBsq_o : (B₀ / Real.sqrt N) ^ 2 / (2 * (1 / (N : ℝ))) = B₀ ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt hNpos.le]; field_simp [hNpos.ne']
  have hsum_d : (∑ i : Fin N, ∫ u, fd i u * Real.log (fd i u) ∂γd) ≤
      (N : ℝ) * (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 4) := by
    calc (∑ i : Fin N, ∫ u, fd i u * Real.log (fd i u) ∂γd)
        ≤ ∑ _i : Fin N, (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 4) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← hBsq_d]
            exact integral_ouDensity1D_mul_log_le hv_d ht (hbd _)
      _ = (N : ℝ) * (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 4) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_o : (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        ∫ u, fo p u * Real.log (fo p u) ∂γo) ≤
      (Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) *
        (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 2) := by
    calc (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
            ∫ u, fo p u * Real.log (fo p u) ∂γo)
        ≤ ∑ _p : {ij : Fin N × Fin N // ij.1 < ij.2},
            (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 2) :=
          Finset.sum_le_sum fun p _ ↦ by
            rw [← hBsq_o]
            exact integral_ouDensity1D_mul_log_le hv_o ht (hbd _)
      _ = (Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) *
            (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 2) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have habs_log : -(1 / 2) * Real.log (1 - Real.exp (-t)) =
      (1 / 2) * |Real.log (1 - Real.exp (-t))| := by
    rw [abs_of_nonpos hlogs]; ring
  rw [habs_log] at hsum_d hsum_o
  rw [card_strictUpper_cast] at hsum_o
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nn : 0 ≤ |Real.log (1 - Real.exp (-t))| := abs_nonneg _
  set L := |Real.log (1 - Real.exp (-t))|
  calc (∑ i : Fin N, ∫ u, fd i u * Real.log (fd i u) ∂γd) +
        (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, ∫ u, fo p u * Real.log (fo p u) ∂γo)
      ≤ (N : ℝ) * (1 / 2 * L + B₀ ^ 2 / 4) +
          (N : ℝ) * ((N : ℝ) - 1) / 2 * (1 / 2 * L + B₀ ^ 2 / 2) := add_le_add hsum_d hsum_o
    _ = ((N : ℝ) * ((N : ℝ) + 1) / 4) * L + ((N : ℝ) ^ 2 / 4) * B₀ ^ 2 := by ring
    _ ≤ (N : ℝ) ^ 2 * L + (N : ℝ) ^ 2 * B₀ ^ 2 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (by nlinarith) hlog_nn
        · exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg B₀)
    _ = (N : ℝ) ^ 2 * (L + B₀ ^ 2) := by ring

/-- Matrix Mehler semigroup identity for `ouMatrixDensity`:
`∫ y, p_t(e^{-s/2} c + √(1 - e^{-s}) y) dγ_GOE(y) = p_{t+s}(c)`. -/
theorem integral_ouMatrixDensity_mehler {N : ℕ} (hN : 1 ≤ N) {t s B₀ : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ∫ y, ouMatrixDensity N t μ₀
        (Real.exp (-s / 2) • c + Real.sqrt (1 - Real.exp (-s)) • y) ∂(goeCoordMeasure N) =
      ouMatrixDensity N (t + s) μ₀ c := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hv_d : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  have hv_o : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  rw [goeCoordMeasure_eq_prod]
  let gd : Fin N → ℝ → ℝ := fun i u ↦
    ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩)
      (Real.exp (-s / 2) * c.1 i + Real.sqrt (1 - Real.exp (-s)) * u)
  let go : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ → ℝ := fun p u ↦
    ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩)
      (Real.exp (-s / 2) * c.2 p + Real.sqrt (1 - Real.exp (-s)) * u)
  have hrew : (fun y : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
      ouMatrixDensity N t μ₀
        (Real.exp (-s / 2) • c + Real.sqrt (1 - Real.exp (-s)) • y)) =
      fun y ↦ (∏ i : Fin N, gd i (y.1 i)) * (∏ p, go p (y.2 p)) := by
    funext y
    rw [ouMatrixDensity_def]
    simp [gd, go, smul_eq_mul]
  rw [hrew,
    integral_prod_mul (f := fun x : Fin N → ℝ ↦ ∏ i : Fin N, gd i (x i))
      (g := fun y : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ ↦ ∏ p, go p (y p)),
    goeDiagMeasure_def, goeOffDiagMeasure_def,
    integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod, ouMatrixDensity_def]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact integral_ouDensity1D_mehler hv_d ht hs (hbd _) (c.1 i)
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    exact integral_ouDensity1D_mehler hv_o ht hs (hbd _) (c.2 p)

end ProbabilityTheory
