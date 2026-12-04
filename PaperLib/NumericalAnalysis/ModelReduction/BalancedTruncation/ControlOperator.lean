module

public import PaperLib.NumericalAnalysis.ModelReduction.BalancedTruncation.ErrorBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous-Time LTI $L^2(0, T)$ Control-to-Output Operators and Error Bound

Extends continuous-time LTI trajectories (`NumericalAnalysis.ltiOutput`) and the
Glover--Enns--Antoulas balanced truncation output error bound from continuous inputs to
square-integrable Hilbert-space controls $L^2((0, T); \mathbb{R}^l)$:

1. **$L^2((0, T); \mathbb{R}^q)$ trajectory regularity and boundedness**:
   proves continuity on $[0, T]$ of `ltiOutput A B C u` for `IntegrableOn u (Set.Ioo 0 T) volume`
   (`NumericalAnalysis.continuousOn_ltiOutput_of_integrableOn`), $L^2(0, T)$ membership
   (`NumericalAnalysis.memLp_ltiOutput_of_memLp`), the $L^2(0, T)$ triangle inequality on
   `MemLp` signals (`NumericalAnalysis.ltiL2Norm_add_le_of_memLp`), uniform $L^2(0, T)$ operator
   boundedness (`NumericalAnalysis.exists_ltiL2Norm_ltiOutput_le`), and Glover's error bound for
   all `MemLp u 2 (volume.restrict (Set.Ioo 0 T))`
   (`NumericalAnalysis.l2Norm_ltiOutput_sub_trunc_le_of_memLp`).
2. **Canonical Hilbert-space control-to-output operators `NumericalAnalysis.ltiOutputCLM`**:
   constructs the bounded linear operator
   `ltiOutputCLM T hT A B C` on `Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))`
   into `Lp (EuclideanSpace ℝ (Fin p)) 2 (volume.restrict (Set.Ioo 0 T))`
   matching `ltiOutput A B C` almost everywhere (`coeFn_ltiOutputCLM`), proves a.e. invariance
   under similarity (`ltiOutput_conj_equiv`), and lifts Glover's bound directly to the operator norm
   `‖ltiOutputCLM ... u - ltiOutputCLM ... (trunc...) u‖ ≤ 2 * (∑ σ_j) * ‖u‖`
   (`NumericalAnalysis.norm_ltiOutputCLM_sub_trunc_le`).

## Main declarations

- `NumericalAnalysis.continuousOn_ltiOutput_of_integrableOn`
- `NumericalAnalysis.memLp_ltiOutput_of_memLp`
- `NumericalAnalysis.ltiL2Norm_add_le_of_memLp`
- `NumericalAnalysis.exists_ltiL2Norm_ltiOutput_le`
- `NumericalAnalysis.l2Norm_ltiOutput_sub_trunc_le_of_memLp`
- `NumericalAnalysis.ltiOutputCLM`
- `NumericalAnalysis.coeFn_ltiOutputCLM`
- `NumericalAnalysis.norm_ltiOutputCLM_apply`
- `NumericalAnalysis.ltiOutputCLM_add`
- `NumericalAnalysis.ltiOutputCLM_smul`
- `NumericalAnalysis.ltiOutputCLM_conj_equiv`
- `NumericalAnalysis.norm_ltiOutputCLM_sub_trunc_le`
-/

@[expose] public section

open Matrix MeasureTheory intervalIntegral NormedSpace
open scoped Matrix InnerProductSpace

namespace NumericalAnalysis

/-! ### 1. $L^2(0, T)$ Trajectory Regularity and Dense Extension of Glover's Bound -/

section MemLpExtension

private noncomputable abbrev opMatrixCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap A.mulVecLin

private lemma integrable_sum_univ {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {m : ℕ} {f : Fin m → α → E}
    (hf : ∀ j : Fin m, Integrable (f j) μ) :
    Integrable (fun x ↦ ∑ j : Fin m, f j x) μ := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hfun : (fun x ↦ ∑ j : Fin (k + 1), f j x) =
        fun x ↦ f 0 x + ∑ j : Fin k, f j.succ x := funext fun _ ↦ Fin.sum_univ_succ _
    rw [hfun]; exact (hf 0).add (ih fun j ↦ hf j.succ)

private lemma intervalIntegrable_exp_mulVec_of_integrableOn {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin l → ℝ}
    (hu : IntegrableOn u (Set.Ioo 0 T) volume) :
    IntervalIntegrable (fun s ↦ exp ((-s) • opMatrixCLM A) (B *ᵥ u s)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
  have hBu : IntegrableOn (fun s ↦ B *ᵥ u s) (Set.Ioo 0 T) volume :=
    (opMatrixCLM B).integrable_comp hu
  have hexp_cont : Continuous (fun s : ℝ ↦ exp ((-s) • opMatrixCLM A)) :=
    (differentiable_exp_smul_const ℝ (opMatrixCLM A)).continuous.comp continuous_neg
  have hsum : (fun s ↦ exp ((-s) • opMatrixCLM A) (B *ᵥ u s)) =
      fun s ↦ ∑ j : Fin n, (B *ᵥ u s) j • exp ((-s) • opMatrixCLM A) (Pi.single j 1) := by
    ext s i
    have hvec : B *ᵥ u s = ∑ j : Fin n, (B *ᵥ u s) j • Pi.single j (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hvec, map_sum]
    simp [Finset.sum_apply, map_smul]
  rw [hsum]
  refine integrable_sum_univ fun j ↦ ?_
  have hj : IntegrableOn (fun s ↦ (B *ᵥ u s) j) (Set.Ioo 0 T) volume :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).integrable_comp hBu
  have hv_cont : Continuous (fun s : ℝ ↦ exp ((-s) • opMatrixCLM A) (Pi.single j 1)) :=
    hexp_cont.clm_apply continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv_cont.continuousOn : ContinuousOn _ (Set.Icc 0 T))
  refine hj.smul_of_top_left (memLp_top_of_bound hv_cont.aestronglyMeasurable C ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hC s (Set.Ioo_subset_Icc_self hs)

/-- Continuity on `[0, T]` of `ltiOutput A B C u` for any locally integrable input
`IntegrableOn u (Set.Ioo 0 T) volume` (`0 ≤ T`). -/
theorem continuousOn_ltiOutput_of_integrableOn {n l p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin l → ℝ}
    (hu : IntegrableOn u (Set.Ioo 0 T) volume) :
    ContinuousOn (ltiOutput A B C u) (Set.Icc 0 T) := by
  have hint := intervalIntegrable_exp_mulVec_of_integrableOn A B hT hu
  have hprim : ContinuousOn
      (fun t ↦ ∫ s in (0 : ℝ)..t, exp ((-s) • opMatrixCLM A) (B *ᵥ u s)) (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  exact (opMatrixCLM C).continuous.comp_continuousOn
    (((differentiable_exp_smul_const ℝ (opMatrixCLM A)).continuous.continuousOn).clm_apply hprim)

/-- `MemLp (ltiOutput A B C u) 2 (volume.restrict (Set.Ioo 0 T))` whenever `0 ≤ T` and
`MemLp u 2 (volume.restrict (Set.Ioo 0 T))`. -/
theorem memLp_ltiOutput_of_memLp {n l p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin l → ℝ}
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 T))) :
    MemLp (ltiOutput A B C u) 2 (volume.restrict (Set.Ioo 0 T)) := by
  let μ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hcont := continuousOn_ltiOutput_of_integrableOn A B C hT (hu.integrable (by norm_num))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound
    ((hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hM t (Set.Ioo_subset_Icc_self ht)

private lemma ltiL2Norm_neg {q : ℕ} (T : ℝ) (f : ℝ → Fin q → ℝ) :
    ltiL2Norm T (fun t ↦ -f t) = ltiL2Norm T f := by simp [ltiL2Norm_def]

private lemma ltiL2Norm_congr_Ioo {q : ℕ} {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → Fin q → ℝ}
    (hfg : ∀ t ∈ Set.Ioo 0 T, f t = g t) : ltiL2Norm T f = ltiL2Norm T g := by
  rw [ltiL2Norm_def, ltiL2Norm_def]
  congr 1
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [hfg t ht]

/-- Triangle inequality for `ltiL2Norm` on `MemLp` signals over `(0, T)` (`0 ≤ T`). -/
theorem ltiL2Norm_add_le_of_memLp {q : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → Fin q → ℝ} (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo 0 T))) :
    ltiL2Norm T (fun t ↦ f t + g t) ≤ ltiL2Norm T f + ltiL2Norm T g := by
  let e : (Fin q → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin q) :=
    (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toContinuousLinearEquiv
  let μ := volume.restrict (Set.Ioo 0 T)
  have hfE : MemLp (fun t ↦ WithLp.toLp 2 (f t)) 2 μ :=
    (e : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q)).comp_memLp' hf
  have hgE : MemLp (fun t ↦ WithLp.toLp 2 (g t)) 2 μ :=
    (e : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q)).comp_memLp' hg
  have hfgE : MemLp (fun t ↦ WithLp.toLp 2 (f t + g t)) 2 μ :=
    (e : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q)).comp_memLp' (hf.add hg)
  have hnorm (h : ℝ → Fin q → ℝ) (hhE : MemLp (fun t ↦ WithLp.toLp 2 (h t)) 2 μ) :
      ‖hhE.toLp (fun t ↦ WithLp.toLp 2 (h t))‖ = ltiL2Norm T h := by
    let u := hhE.toLp (fun t ↦ WithLp.toLp 2 (h t))
    have hsq : ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..T, ∑ k : Fin q, (h t k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hhE] with t ht
      rw [show u t = _ from ht, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [ltiL2Norm_def, ← hsq, Real.sqrt_sq (norm_nonneg u)]
  rw [← hnorm _ hfgE, ← hnorm _ hfE, ← hnorm _ hgE]
  have hadd_lp : hfgE.toLp (fun t ↦ WithLp.toLp 2 (f t + g t)) =
      hfE.toLp (fun t ↦ WithLp.toLp 2 (f t)) + hgE.toLp (fun t ↦ WithLp.toLp 2 (g t)) := by
    rw [← MemLp.toLp_add hfE hgE]
    exact MemLp.toLp_congr hfgE (hfE.add hgE) (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hadd_lp]; exact norm_add_le _ _

/-- Uniform $L^2(0, T)$ boundedness of the LTI control-to-output map `u ↦ ltiOutput A B C u` for
square-integrable inputs `MemLp u 2 (volume.restrict (Set.Ioo 0 T))` (`0 ≤ T`). -/
theorem exists_ltiL2Norm_ltiOutput_le {n l p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ {u : ℝ → Fin l → ℝ}, MemLp u 2 (volume.restrict (Set.Ioo 0 T)) →
      ltiL2Norm T (ltiOutput A B C u) ≤ M * ltiL2Norm T u := by
  have hexp1 : Continuous (fun t : ℝ ↦ exp (t • opMatrixCLM A)) :=
    (differentiable_exp_smul_const ℝ (opMatrixCLM A)).continuous
  have hexp2 : Continuous (fun s : ℝ ↦ exp ((-s) • opMatrixCLM A)) :=
    hexp1.comp continuous_neg
  obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hexp1.continuousOn : ContinuousOn _ (Set.Icc 0 T))
  obtain ⟨K₂, hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hexp2.continuousOn : ContinuousOn _ (Set.Icc 0 T))
  let K : ℝ :=
    Real.sqrt p * (max K₁ 0 * (max K₂ 0 * ‖opMatrixCLM B‖ * Real.sqrt l)) * ‖opMatrixCLM C‖
  refine ⟨K * T, mul_nonneg (by positivity) hT, fun {u} hu ↦ ?_⟩
  let μ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hu_int : IntegrableOn u (Set.Ioo 0 T) volume := hu.integrable (by norm_num)
  let eL : (Fin l → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin l) :=
    (WithLp.linearEquiv 2 ℝ (Fin l → ℝ)).symm.toContinuousLinearEquiv
  have hu_norm_mem : MemLp (fun s ↦ ‖WithLp.toLp 2 (u s)‖) 2 μ :=
    ((eL : (Fin l → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin l)).comp_memLp' hu).norm
  have hu_norm_int : IntegrableOn (fun s ↦ ‖WithLp.toLp 2 (u s)‖) (Set.Ioo 0 T) volume :=
    hu_norm_mem.integrable (by norm_num)
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := memLp_const 1
  have hcs_u : (∫ s, ‖WithLp.toLp 2 (u s)‖ ∂μ) ≤ Real.sqrt T * ltiL2Norm T u := by
    let oneLp := h1_mem.toLp (fun _ ↦ (1 : ℝ))
    let uLp := hu_norm_mem.toLp (fun s ↦ ‖WithLp.toLp 2 (u s)‖)
    have hinner : ⟪oneLp, uLp⟫_ℝ = ∫ s, ‖WithLp.toLp 2 (u s)‖ ∂μ := by
      rw [L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp h1_mem, MemLp.coeFn_toLp hu_norm_mem] with s hs1 hsu
      change ⟪oneLp s, uLp s⟫_ℝ = ‖WithLp.toLp 2 (u s)‖
      rw [show oneLp s = 1 from hs1, show uLp s = _ from hsu]; simp
    have hnorm1 : ‖oneLp‖ = Real.sqrt T := by
      have hsq : ‖oneLp‖ ^ 2 = T := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcongr : ∫ s, ⟪oneLp s, oneLp s⟫_ℝ ∂μ = ∫ _ : ℝ, (1 : ℝ) ∂μ := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp h1_mem] with s hs
          rw [show oneLp s = 1 from hs]; simp
        rw [hcongr]
        change ∫ _ : ℝ in Set.Ioo 0 T, (1 : ℝ) = T
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
          intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hnormu : ‖uLp‖ = ltiL2Norm T u := by
      have hsq : ‖uLp‖ ^ 2 = ∫ s in (0 : ℝ)..T, ∑ k : Fin l, (u s k) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hu_norm_mem] with s hs
        rw [show uLp s = _ from hs, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs,
          EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      rw [ltiL2Norm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    calc ∫ s, ‖WithLp.toLp 2 (u s)‖ ∂μ
        = ⟪oneLp, uLp⟫_ℝ := hinner.symm
      _ ≤ ‖oneLp‖ * ‖uLp‖ := real_inner_le_norm _ _
      _ = Real.sqrt T * ltiL2Norm T u := by rw [hnorm1, hnormu]
  have hpt : ∀ t ∈ Set.Icc 0 T,
      ∑ k : Fin p, (ltiOutput A B C u t k) ^ 2 ≤ (K * Real.sqrt T * ltiL2Norm T u) ^ 2 := by
    intro t ht
    have hint_sub : IntegrableOn (fun s ↦ exp ((-s) • opMatrixCLM A) (B *ᵥ u s))
        (Set.Ioc 0 t) volume :=
      (intervalIntegrable_exp_mulVec_of_integrableOn A B ht.1
        (hu_int.mono_set (Set.Ioo_subset_Ioo_right ht.2))).1
    have hnorm_int : ‖∫ s in (0 : ℝ)..t, exp ((-s) • opMatrixCLM A) (B *ᵥ u s)‖ ≤
        max K₂ 0 * ‖opMatrixCLM B‖ * Real.sqrt l * (Real.sqrt T * ltiL2Norm T u) := by
      rw [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hle1 := MeasureTheory.norm_integral_le_integral_norm
        (f := fun s ↦ exp ((-s) • opMatrixCLM A) (B *ᵥ u s))
        (μ := volume.restrict (Set.Ioo 0 t))
      have hle2 : ∫ s in Set.Ioo 0 t, ‖exp ((-s) • opMatrixCLM A) (B *ᵥ u s)‖ ≤
          ∫ s in Set.Ioo 0 t,
            max K₂ 0 * ‖opMatrixCLM B‖ * Real.sqrt l * ‖WithLp.toLp 2 (u s)‖ := by
        refine MeasureTheory.integral_mono_ae
          ((hint_sub.mono_set Set.Ioo_subset_Ioc_self).norm)
          ((hu_norm_int.mono_set (Set.Ioo_subset_Ioo_right ht.2)).const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hsup_le : ‖u s‖ ≤ Real.sqrt l * ‖WithLp.toLp 2 (u s)‖ := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro j
          have hj_sq : (u s j) ^ 2 ≤ ‖WithLp.toLp 2 (u s)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            calc (u s j) ^ 2 = ‖u s j‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
              _ ≤ ∑ i : Fin l, ‖u s i‖ ^ 2 :=
                Finset.single_le_sum (f := fun i : Fin l ↦ ‖u s i‖ ^ 2)
                  (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
          have h1 : |u s j| ≤ ‖WithLp.toLp 2 (u s)‖ := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
            exact Real.sqrt_le_sqrt hj_sq
          have hl1 : (1 : ℝ) ≤ Real.sqrt l := by
            by_cases hl : l = 0
            · subst hl; exact Fin.elim0 j
            · simpa using Real.sqrt_le_sqrt
                (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hl) : (1 : ℝ) ≤ l)
          calc ‖u s j‖ = |u s j| := Real.norm_eq_abs _
            _ ≤ 1 * ‖WithLp.toLp 2 (u s)‖ := by linarith
            _ ≤ Real.sqrt l * ‖WithLp.toLp 2 (u s)‖ :=
              mul_le_mul_of_nonneg_right hl1 (norm_nonneg _)
        calc ‖exp ((-s) • opMatrixCLM A) (B *ᵥ u s)‖
            ≤ ‖exp ((-s) • opMatrixCLM A)‖ * ‖opMatrixCLM B (u s)‖ :=
              (exp ((-s) • opMatrixCLM A)).le_opNorm _
          _ ≤ max K₂ 0 * (‖opMatrixCLM B‖ * ‖u s‖) :=
              mul_le_mul ((hK₂ s hsT).trans (le_max_left _ _))
                ((opMatrixCLM B).le_opNorm _) (norm_nonneg _) (le_max_right _ _)
          _ ≤ max K₂ 0 * (‖opMatrixCLM B‖ * (Real.sqrt l * ‖WithLp.toLp 2 (u s)‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsup_le (norm_nonneg _)) (le_max_right _ _)
          _ = max K₂ 0 * ‖opMatrixCLM B‖ * Real.sqrt l * ‖WithLp.toLp 2 (u s)‖ := by ring
      have hle3 :
          ∫ s in Set.Ioo 0 t, ‖WithLp.toLp 2 (u s)‖ ≤ ∫ s, ‖WithLp.toLp 2 (u s)‖ ∂μ :=
        MeasureTheory.setIntegral_mono_set hu_norm_int
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo_right ht.2))
      rw [MeasureTheory.integral_const_mul] at hle2
      exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_left (hle3.trans hcs_u) (by positivity)))
    have hnorm_out : ‖ltiOutput A B C u t‖ ≤
        (max K₁ 0 * (max K₂ 0 * ‖opMatrixCLM B‖ * Real.sqrt l)) * ‖opMatrixCLM C‖ *
          (Real.sqrt T * ltiL2Norm T u) := by
      calc ‖ltiOutput A B C u t‖
          = ‖opMatrixCLM C (exp (t • opMatrixCLM A)
              (∫ s in (0 : ℝ)..t, exp ((-s) • opMatrixCLM A) (B *ᵥ u s)))‖ := rfl
        _ ≤ ‖opMatrixCLM C‖ * (‖exp (t • opMatrixCLM A)‖ *
              ‖∫ s in (0 : ℝ)..t, exp ((-s) • opMatrixCLM A) (B *ᵥ u s)‖) :=
            ((opMatrixCLM C).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((exp (t • opMatrixCLM A)).le_opNorm _) (norm_nonneg _))
        _ ≤ ‖opMatrixCLM C‖ * (max K₁ 0 *
              (max K₂ 0 * ‖opMatrixCLM B‖ * Real.sqrt l * (Real.sqrt T * ltiL2Norm T u))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul ((hK₁ t ht).trans (le_max_left _ _)) hnorm_int
                (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
        _ = _ := by ring
    calc ∑ k : Fin p, (ltiOutput A B C u t k) ^ 2
        ≤ ∑ _k : Fin p, ‖ltiOutput A B C u t‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk : |ltiOutput A B C u t k| ≤ ‖ltiOutput A B C u t‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (ltiOutput A B C u t) k
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hk)
      _ = p * ‖ltiOutput A B C u t‖ ^ 2 := by simp
      _ = (Real.sqrt p * ‖ltiOutput A B C u t‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      _ ≤ (K * Real.sqrt T * ltiL2Norm T u) ^ 2 := by
          have hnonneg : 0 ≤ Real.sqrt p * ‖ltiOutput A B C u t‖ := by positivity
          have hbound : Real.sqrt p * ‖ltiOutput A B C u t‖ ≤ K * Real.sqrt T * ltiL2Norm T u := by
            calc Real.sqrt p * ‖ltiOutput A B C u t‖
                ≤ Real.sqrt p * ((max K₁ 0 * (max K₂ 0 * ‖opMatrixCLM B‖ * Real.sqrt l)) *
                    ‖opMatrixCLM C‖ * (Real.sqrt T * ltiL2Norm T u)) :=
                  mul_le_mul_of_nonneg_left hnorm_out (Real.sqrt_nonneg _)
              _ = K * Real.sqrt T * ltiL2Norm T u := by dsimp [K]; ring
          have hu_nonneg : 0 ≤ ltiL2Norm T u := Real.sqrt_nonneg _
          nlinarith
  have hint_sq : IntervalIntegrable
      (fun t ↦ ∑ k : Fin p, (ltiOutput A B C u t k) ^ 2) volume 0 T := by
    have hcont_out := continuousOn_ltiOutput_of_integrableOn A B C hT hu_int
    have hcont_k : ∀ k : Fin p,
        ContinuousOn (fun t ↦ (ltiOutput A B C u t k) ^ 2) (Set.Icc 0 T) := fun k ↦
      ((continuous_apply k).continuousOn.comp hcont_out (Set.mapsTo_univ _ _)).pow 2
    have hcont_sq : ContinuousOn (fun t ↦ ∑ k : Fin p, (ltiOutput A B C u t k) ^ 2)
        (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT]
      have hfun : (fun t ↦ ∑ k : Fin p, (ltiOutput A B C u t k) ^ 2) =
          ∑ k : Fin p, fun t ↦ (ltiOutput A B C u t k) ^ 2 := by
        ext t; simp
      rw [hfun]
      exact Finset.sum_induction (fun k t ↦ (ltiOutput A B C u t k) ^ 2)
        (fun f ↦ ContinuousOn f (Set.Icc 0 T))
        (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun k _ ↦ hcont_k k
    exact hcont_sq.intervalIntegrable
  have hint_le : (∫ t in (0 : ℝ)..T, ∑ k : Fin p, (ltiOutput A B C u t k) ^ 2) ≤
      (K * T * ltiL2Norm T u) ^ 2 := by
    calc (∫ t in (0 : ℝ)..T, ∑ k : Fin p, (ltiOutput A B C u t k) ^ 2)
        ≤ ∫ _t in (0 : ℝ)..T, (K * Real.sqrt T * ltiL2Norm T u) ^ 2 :=
          intervalIntegral.integral_mono_on hT hint_sq intervalIntegrable_const hpt
      _ = T * (K * Real.sqrt T * ltiL2Norm T u) ^ 2 := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
      _ = (K * T * ltiL2Norm T u) ^ 2 := by
          have hTsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
          calc T * (K * Real.sqrt T * ltiL2Norm T u) ^ 2
              = T * (K ^ 2 * Real.sqrt T ^ 2 * ltiL2Norm T u ^ 2) := by ring
            _ = T * (K ^ 2 * T * ltiL2Norm T u ^ 2) := by rw [hTsq]
            _ = (K * T * ltiL2Norm T u) ^ 2 := by ring
  rw [ltiL2Norm_def]
  have hrhs_nonneg : 0 ≤ K * T * ltiL2Norm T u := by
    have : 0 ≤ ltiL2Norm T u := Real.sqrt_nonneg _; positivity
  exact (Real.sqrt_le_sqrt hint_le).trans (Real.sqrt_sq hrhs_nonneg).le

private lemma exists_continuous_approx_of_memLp {q : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → Fin q → ℝ} (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 T)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → Fin q → ℝ, Continuous g ∧
      MemLp g 2 (volume.restrict (Set.Ioo 0 T)) ∧
      ltiL2Norm T (fun t ↦ u t - g t) ≤ ε := by
  let μ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let e : (Fin q → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin q) :=
    (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toContinuousLinearEquiv
  have huE : MemLp (fun t ↦ WithLp.toLp 2 (u t)) 2 μ :=
    (e : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q)).comp_memLp' hu
  let uLp := huE.toLp (fun t ↦ WithLp.toLp 2 (u t))
  have hdense := BoundedContinuousFunction.toLp_denseRange
    (α := ℝ) (E := EuclideanSpace ℝ (Fin q)) (μ := μ) (𝕜 := ℝ) (p := 2) (by norm_num)
  rw [Metric.denseRange_iff] at hdense
  obtain ⟨g_bcf, hg_dist⟩ := hdense uLp ε hε
  let g : ℝ → Fin q → ℝ := fun t ↦ (g_bcf t).ofLp
  have hg_cont : Continuous g :=
    (e.symm : EuclideanSpace ℝ (Fin q) →L[ℝ] (Fin q → ℝ)).continuous.comp g_bcf.continuous
  have hg_mem : MemLp g 2 μ :=
    (e.symm : EuclideanSpace ℝ (Fin q) →L[ℝ] (Fin q → ℝ)).comp_memLp'
      ((g_bcf.memLp_top (μ := μ)).mono_exponent le_top)
  refine ⟨g, hg_cont, hg_mem, ?_⟩
  let diffLp := uLp - BoundedContinuousFunction.toLp 2 μ ℝ g_bcf
  have hnorm_diff : ‖diffLp‖ = ltiL2Norm T (fun t ↦ u t - g t) := by
    have hsq : ‖diffLp‖ ^ 2 = ∫ t in (0 : ℝ)..T, ∑ k : Fin q, ((u t - g t) k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub uLp (BoundedContinuousFunction.toLp 2 μ ℝ g_bcf),
        MemLp.coeFn_toLp huE,
        g_bcf.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with t hsub hu_ae hg_ae
      dsimp only [diffLp]
      rw [show (uLp - BoundedContinuousFunction.toLp 2 μ ℝ g_bcf) t = _ from hsub,
        Pi.sub_apply, show uLp t = _ from hu_ae,
        show (BoundedContinuousFunction.toLp 2 μ ℝ g_bcf) t = _ from hg_ae,
        real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      simp [g, Real.norm_eq_abs, sq_abs]
    rw [ltiL2Norm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hnorm_diff, ← dist_eq_norm]; exact hg_dist.le

private lemma ltiOutput_add_of_integrableOn {n l p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {u₁ u₂ : ℝ → Fin l → ℝ} (T : ℝ)
    (hu₁ : IntegrableOn u₁ (Set.Ioo 0 T) volume) (hu₂ : IntegrableOn u₂ (Set.Ioo 0 T) volume)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ltiOutput A B C (fun s ↦ u₁ s + u₂ s) t = ltiOutput A B C u₁ t + ltiOutput A B C u₂ t := by
  have hint₁ := intervalIntegrable_exp_mulVec_of_integrableOn A B ht.1
    (hu₁.mono_set (Set.Ioo_subset_Ioo_right ht.2))
  have hint₂ := intervalIntegrable_exp_mulVec_of_integrableOn A B ht.1
    (hu₂.mono_set (Set.Ioo_subset_Ioo_right ht.2))
  have hfun : (fun s ↦ exp ((-s) • opMatrixCLM A) (B *ᵥ (u₁ s + u₂ s))) =
      fun s ↦ exp ((-s) • opMatrixCLM A) (B *ᵥ u₁ s) +
        exp ((-s) • opMatrixCLM A) (B *ᵥ u₂ s) := by
    ext s i; rw [mulVec_add, map_add]
  rw [ltiOutput_def, ltiOutput_def, ltiOutput_def, ltiState_def, ltiState_def, ltiState_def, hfun,
    intervalIntegral.integral_add hint₁ hint₂, map_add, mulVec_add]

private lemma ltiOutput_smul {n l p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (c : ℝ) (u : ℝ → Fin l → ℝ) (t : ℝ) :
    ltiOutput A B C (fun s ↦ c • u s) t = c • ltiOutput A B C u t := by
  have hfun : (fun s ↦ exp ((-s) • opMatrixCLM A) (B *ᵥ (c • u s))) =
      fun s ↦ c • exp ((-s) • opMatrixCLM A) (B *ᵥ u s) := by
    ext s i; rw [mulVec_smul, map_smul]
  rw [ltiOutput_def, ltiOutput_def, ltiState_def, ltiState_def, hfun,
    intervalIntegral.integral_smul, map_smul, mulVec_smul]

private lemma ltiOutput_congr_ae_Ioo {n l p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} {u₁ u₂ : ℝ → Fin l → ℝ}
    (hu : u₁ =ᵐ[volume.restrict (Set.Ioo 0 T)] u₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ltiOutput A B C u₁ t = ltiOutput A B C u₂ t := by
  have hsub_ae : u₁ =ᵐ[volume.restrict (Set.Ioc 0 t)] u₂ := by
    have hdiff_null : volume ({t} : Set ℝ) = 0 := Real.volume_singleton
    have hsub : Set.Ioc 0 t ⊆ Set.Ioo 0 T ∪ {t} := fun s hs ↦ by
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · exact Or.inl ⟨hs.1, lt_of_lt_of_le hlt ht.2⟩
      · exact Or.inr rfl
    refine ae_iff.mpr (le_antisymm ?_ bot_le)
    have h1 : (volume.restrict (Set.Ioo 0 T)) {s | u₁ s ≠ u₂ s} = 0 := ae_iff.mp hu
    have h2 : (volume.restrict ({t} : Set ℝ)) {s | u₁ s ≠ u₂ s} = 0 := by
      rw [Measure.restrict_apply' (measurableSet_singleton t)]
      exact measure_mono_null Set.inter_subset_right hdiff_null
    calc (volume.restrict (Set.Ioc 0 t)) {s | u₁ s ≠ u₂ s}
        ≤ (volume.restrict (Set.Ioo 0 T ∪ {t})) {s | u₁ s ≠ u₂ s} :=
          Measure.restrict_mono hsub le_rfl _
      _ ≤ (volume.restrict (Set.Ioo 0 T) + volume.restrict {t}) {s | u₁ s ≠ u₂ s} :=
          Measure.restrict_union_le _ _ _
      _ = (volume.restrict (Set.Ioo 0 T)) {s | u₁ s ≠ u₂ s} +
            (volume.restrict ({t} : Set ℝ)) {s | u₁ s ≠ u₂ s} := rfl
      _ = 0 := by rw [h1, h2, zero_add]
  rw [ltiOutput_def, ltiOutput_def, ltiState_def, ltiState_def]
  congr 2
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hsub_ae] with s hs
  rw [hs]

/-- Glover--Enns--Antoulas balanced truncation $L^2(0, T)$ output error bound for arbitrary
square-integrable inputs `hu : MemLp u 2 (volume.restrict (Set.Ioo 0 T))` (`r ≤ n`, `0 ≤ T`),
proved by dense continuous approximation from `l2Norm_ltiOutput_sub_trunc_le`. -/
theorem l2Norm_ltiOutput_sub_trunc_le_of_memLp {n l p : ℕ} (r : ℕ) (hr : r ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin l) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {σ : Fin n → ℝ} (hbal : IsBalancedLTI A B C σ)
    {T : ℝ} {u : ℝ → Fin l → ℝ} (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 T))) (hT : 0 ≤ T) :
    ltiL2Norm T (fun t ↦ ltiOutput A B C u t -
      ltiOutput (truncLeadingA r hr A) (truncLeadingB r hr B)
        (truncLeadingC r hr C) u t) ≤
      2 * (∑ j : Fin (n - r), σ ⟨r + j.1, by omega⟩) * ltiL2Norm T u := by
  let μ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨M₁, hM₁, hbound₁⟩ := exists_ltiL2Norm_ltiOutput_le A B C hT
  obtain ⟨M₂, hM₂, hbound₂⟩ := exists_ltiL2Norm_ltiOutput_le
    (truncLeadingA r hr A) (truncLeadingB r hr B) (truncLeadingC r hr C) hT
  let S_tail : ℝ := ∑ j : Fin (n - r), σ ⟨r + j.1, by omega⟩
  have hS_nonneg : 0 ≤ S_tail := Finset.sum_nonneg fun j _ ↦ hbal.1 _
  let K : ℝ := M₁ + M₂ + 2 * S_tail
  have hK_nonneg : 0 ≤ K := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε₀ : ℝ := ε / (K + 1)
  have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
  obtain ⟨g, hg_cont, hg_mem, hg_approx⟩ := exists_continuous_approx_of_memLp hT hu hε₀
  let Ar := truncLeadingA r hr A
  let Br := truncLeadingB r hr B
  let Cr := truncLeadingC r hr C
  let d : ℝ → Fin l → ℝ := fun t ↦ u t - g t
  have hd_mem : MemLp d 2 μ := hu.sub hg_mem
  have hg_int : IntegrableOn g (Set.Ioo 0 T) volume := hg_mem.integrable (by norm_num)
  have hd_int : IntegrableOn d (Set.Ioo 0 T) volume := hd_mem.integrable (by norm_num)
  have hdecomp : ∀ t ∈ Set.Ioo 0 T,
      (ltiOutput A B C u t - ltiOutput Ar Br Cr u t) =
        (ltiOutput A B C d t - ltiOutput Ar Br Cr d t) +
        (ltiOutput A B C g t - ltiOutput Ar Br Cr g t) := by
    intro t ht
    have hu_eq : u = fun s ↦ d s + g s := by ext s k; simp [d]
    have h1 := ltiOutput_add_of_integrableOn A B C T hd_int hg_int (Set.Ioo_subset_Icc_self ht)
    have h2 := ltiOutput_add_of_integrableOn Ar Br Cr T hd_int hg_int (Set.Ioo_subset_Icc_self ht)
    rw [← hu_eq] at h1 h2; rw [h1, h2]; abel
  have hd_diff_bound :
      ltiL2Norm T (fun t ↦ ltiOutput A B C d t - ltiOutput Ar Br Cr d t) ≤
        (M₁ + M₂) * ltiL2Norm T d := by
    have hmem₁ : MemLp (ltiOutput A B C d) 2 μ := memLp_ltiOutput_of_memLp A B C hT hd_mem
    have hmem₂ : MemLp (fun t ↦ -ltiOutput Ar Br Cr d t) 2 μ :=
      (memLp_ltiOutput_of_memLp Ar Br Cr hT hd_mem).neg
    have htri := ltiL2Norm_add_le_of_memLp hT hmem₁ hmem₂
    have hsub : (fun t ↦ ltiOutput A B C d t - ltiOutput Ar Br Cr d t) =
        fun t ↦ ltiOutput A B C d t + -ltiOutput Ar Br Cr d t := by
      ext t k; exact sub_eq_add_neg _ _
    rw [hsub]
    calc ltiL2Norm T (fun t ↦ ltiOutput A B C d t + -ltiOutput Ar Br Cr d t)
        ≤ ltiL2Norm T (ltiOutput A B C d) + ltiL2Norm T (fun t ↦ -ltiOutput Ar Br Cr d t) := htri
      _ = ltiL2Norm T (ltiOutput A B C d) + ltiL2Norm T (ltiOutput Ar Br Cr d) := by
          rw [ltiL2Norm_neg]
      _ ≤ M₁ * ltiL2Norm T d + M₂ * ltiL2Norm T d := add_le_add (hbound₁ hd_mem) (hbound₂ hd_mem)
      _ = (M₁ + M₂) * ltiL2Norm T d := by ring
  have hg_err := l2Norm_ltiOutput_sub_trunc_le r hr hbal hg_cont hT
  have hg_norm_le : ltiL2Norm T g ≤ ltiL2Norm T u + ltiL2Norm T d := by
    have htri := ltiL2Norm_add_le_of_memLp hT hu hd_mem.neg
    have hsplit : (fun t ↦ u t + (-d) t) = g := by ext t k; simp [d]
    rw [hsplit] at htri
    exact htri.trans_eq (by rw [show ltiL2Norm T (-d) = ltiL2Norm T d from ltiL2Norm_neg T d])
  have hd_mem_out := (memLp_ltiOutput_of_memLp A B C hT hd_mem).sub
    (memLp_ltiOutput_of_memLp Ar Br Cr hT hd_mem)
  have hg_mem_out := (memLp_ltiOutput_of_memLp A B C hT hg_mem).sub
    (memLp_ltiOutput_of_memLp Ar Br Cr hT hg_mem)
  have hmain_tri := ltiL2Norm_add_le_of_memLp hT hd_mem_out hg_mem_out
  rw [ltiL2Norm_congr_Ioo hT hdecomp]
  calc ltiL2Norm T (fun t ↦ (ltiOutput A B C d t - ltiOutput Ar Br Cr d t) +
          (ltiOutput A B C g t - ltiOutput Ar Br Cr g t))
      ≤ ltiL2Norm T (fun t ↦ ltiOutput A B C d t - ltiOutput Ar Br Cr d t) +
          ltiL2Norm T (fun t ↦ ltiOutput A B C g t - ltiOutput Ar Br Cr g t) := hmain_tri
    _ ≤ (M₁ + M₂) * ltiL2Norm T d + 2 * S_tail * ltiL2Norm T g := add_le_add hd_diff_bound hg_err
    _ ≤ (M₁ + M₂) * ε₀ + 2 * S_tail * (ltiL2Norm T u + ε₀) :=
        add_le_add (mul_le_mul_of_nonneg_left hg_approx (by positivity))
          (mul_le_mul_of_nonneg_left (hg_norm_le.trans (add_le_add_right hg_approx _))
            (by positivity))
    _ = 2 * S_tail * ltiL2Norm T u + K * ε₀ := by dsimp [K]; ring
    _ ≤ 2 * S_tail * ltiL2Norm T u + ε := by
        have hK1 : K * ε₀ ≤ (K + 1) * ε₀ := mul_le_mul_of_nonneg_right (by linarith) hε₀.le
        have hK2 : (K + 1) * ε₀ = ε := by
          dsimp [ε₀]
          have hpos : K + 1 ≠ 0 := by positivity
          field_simp
        linarith

end MemLpExtension

/-! ### 2. Canonical Hilbert-Space Control-to-Output Operators -/

section ControlCLM

private lemma lp_norm_eq_ltiL2Norm {q : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u : Lp (EuclideanSpace ℝ (Fin q)) 2 (volume.restrict (Set.Ioo 0 T))) :
    ‖u‖ = ltiL2Norm T (fun t ↦ (u t).ofLp) := by
  have hsq : ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..T, ∑ k : Fin q, ((u t).ofLp k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with t
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [ltiL2Norm_def, ← hsq, Real.sqrt_sq (norm_nonneg u)]

private lemma memLp_ofLp {q : ℕ} {T : ℝ}
    (u : Lp (EuclideanSpace ℝ (Fin q)) 2 (volume.restrict (Set.Ioo 0 T))) :
    MemLp (fun t ↦ (u t).ofLp) 2 (volume.restrict (Set.Ioo 0 T)) :=
  let eInv : EuclideanSpace ℝ (Fin q) →L[ℝ] (Fin q → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toContinuousLinearEquiv
  eInv.comp_memLp' (Lp.memLp u)

private lemma memLp_ltiOutput_toLp {n l p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (u : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))) :
    MemLp (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u s).ofLp) t)) 2
      (volume.restrict (Set.Ioo 0 T)) :=
  let e : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearEquiv
  e.comp_memLp' (memLp_ltiOutput_of_memLp A B C hT (memLp_ofLp u))

private lemma ltiOutputCLM_add_proof {n l p : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (u₁ u₂ : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))) :
    (memLp_ltiOutput_toLp A B C hT (u₁ + u₂)).toLp
        (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ ((u₁ + u₂) s).ofLp) t)) =
      (memLp_ltiOutput_toLp A B C hT u₁).toLp
        (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u₁ s).ofLp) t)) +
      (memLp_ltiOutput_toLp A B C hT u₂).toLp
        (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u₂ s).ofLp) t)) := by
  let μ := volume.restrict (Set.Ioo 0 T)
  have hmem₁ := memLp_ltiOutput_toLp A B C hT u₁
  have hmem₂ := memLp_ltiOutput_toLp A B C hT u₂
  have hmem₁₂ := memLp_ltiOutput_toLp A B C hT (u₁ + u₂)
  have hu₁_int : IntegrableOn (fun s ↦ (u₁ s).ofLp) (Set.Ioo 0 T) volume :=
    (memLp_ofLp u₁).integrable (by norm_num)
  have hu₂_int : IntegrableOn (fun s ↦ (u₂ s).ofLp) (Set.Ioo 0 T) volume :=
    (memLp_ofLp u₂).integrable (by norm_num)
  have hadd_ae : (fun s ↦ ((u₁ + u₂) s).ofLp) =ᵐ[μ] fun s ↦ (u₁ s).ofLp + (u₂ s).ofLp := by
    filter_upwards [Lp.coeFn_add u₁ u₂] with s hs
    rw [hs, Pi.add_apply]; rfl
  rw [← MemLp.toLp_add hmem₁ hmem₂]
  refine MemLp.toLp_congr hmem₁₂ (hmem₁.add hmem₂) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change WithLp.toLp 2 (ltiOutput A B C (fun s ↦ ((u₁ + u₂) s).ofLp) t) =
    WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u₁ s).ofLp) t) +
    WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u₂ s).ofLp) t)
  rw [ltiOutput_congr_ae_Ioo A B C hadd_ae (Set.Ioo_subset_Icc_self ht),
    ltiOutput_add_of_integrableOn A B C T hu₁_int hu₂_int (Set.Ioo_subset_Icc_self ht)]
  rfl

private lemma ltiOutputCLM_smul_proof {n l p : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (c : ℝ)
    (u : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))) :
    (memLp_ltiOutput_toLp A B C hT (c • u)).toLp
        (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ ((c • u) s).ofLp) t)) =
      c • (memLp_ltiOutput_toLp A B C hT u).toLp
        (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u s).ofLp) t)) := by
  let μ := volume.restrict (Set.Ioo 0 T)
  have hmem := memLp_ltiOutput_toLp A B C hT u
  have hmem_c := memLp_ltiOutput_toLp A B C hT (c • u)
  have hsmul_ae : (fun s ↦ ((c • u) s).ofLp) =ᵐ[μ] fun s ↦ c • (u s).ofLp := by
    filter_upwards [Lp.coeFn_smul c u] with s hs
    rw [hs, Pi.smul_apply]; rfl
  rw [← MemLp.toLp_const_smul c hmem]
  refine MemLp.toLp_congr hmem_c (hmem.const_smul c) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change WithLp.toLp 2 (ltiOutput A B C (fun s ↦ ((c • u) s).ofLp) t) =
    c • WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u s).ofLp) t)
  rw [ltiOutput_congr_ae_Ioo A B C hsmul_ae (Set.Ioo_subset_Icc_self ht),
    ltiOutput_smul A B C c]
  rfl

private lemma ltiOutputCLM_bound_proof {n l p : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (u : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))) :
    ‖(memLp_ltiOutput_toLp A B C hT u).toLp
        (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u s).ofLp) t))‖ ≤
      Classical.choose (exists_ltiL2Norm_ltiOutput_le A B C hT) * ‖u‖ := by
  let μ := volume.restrict (Set.Ioo 0 T)
  have hspec : ∀ {v : ℝ → Fin l → ℝ}, MemLp v 2 μ →
      ltiL2Norm T (ltiOutput A B C v) ≤
        Classical.choose (exists_ltiL2Norm_ltiOutput_le A B C hT) * ltiL2Norm T v :=
    (Classical.choose_spec (exists_ltiL2Norm_ltiOutput_le A B C hT)).2
  have hmem := memLp_ltiOutput_toLp A B C hT u
  have hcoe :
      (hmem.toLp (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u s).ofLp) t))) =ᵐ[μ]
        fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u s).ofLp) t) :=
    MemLp.coeFn_toLp hmem
  have hnorm_lhs :
      ‖hmem.toLp (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u s).ofLp) t))‖ =
        ltiL2Norm T (ltiOutput A B C fun s ↦ (u s).ofLp) := by
    let y := hmem.toLp (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u s).ofLp) t))
    have hsq : ‖y‖ ^ 2 = ∫ t in (0 : ℝ)..T,
        ∑ k : Fin p, (ltiOutput A B C (fun s ↦ (u s).ofLp) t k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hcoe] with t ht
      rw [show y t = _ from ht, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [ltiL2Norm_def, ← hsq, Real.sqrt_sq (norm_nonneg y)]
  rw [hnorm_lhs, lp_norm_eq_ltiL2Norm hT u]
  exact hspec (memLp_ofLp u)

/-- Canonical bounded linear control-to-output operator on
`Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))` induced by the continuous-time
LTI system `(A, B, C)` (`0 ≤ T`). -/
@[no_expose] noncomputable def ltiOutputCLM {n l p : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin p)) 2 (volume.restrict (Set.Ioo 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (memLp_ltiOutput_toLp A B C hT u).toLp
          (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u s).ofLp) t))
      map_add' := ltiOutputCLM_add_proof T hT A B C
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply]
        exact ltiOutputCLM_smul_proof T hT A B C c u }
    (Classical.choose (exists_ltiL2Norm_ltiOutput_le A B C hT))
    (ltiOutputCLM_bound_proof T hT A B C)

/-- Almost-everywhere evaluation of `NumericalAnalysis.ltiOutputCLM` on `(0, T)`. -/
theorem coeFn_ltiOutputCLM {n l p : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (u : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))) :
    (ltiOutputCLM T hT A B C u : ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u s).ofLp) t) := by
  change ((memLp_ltiOutput_toLp A B C hT u).toLp
      (fun t ↦ WithLp.toLp 2 (ltiOutput A B C (fun s ↦ (u s).ofLp) t)) :
      ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[volume.restrict (Set.Ioo 0 T)] _
  exact MemLp.coeFn_toLp (memLp_ltiOutput_toLp A B C hT u)

/-- Exact Hilbert-space norm identity for `NumericalAnalysis.ltiOutputCLM` via `ltiL2Norm`. -/
theorem norm_ltiOutputCLM_apply {n l p : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (u : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))) :
    ‖ltiOutputCLM T hT A B C u‖ = ltiL2Norm T (ltiOutput A B C fun s ↦ (u s).ofLp) := by
  have hsq : ‖ltiOutputCLM T hT A B C u‖ ^ 2 =
      ∫ t in (0 : ℝ)..T, ∑ k : Fin p, (ltiOutput A B C (fun s ↦ (u s).ofLp) t k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [coeFn_ltiOutputCLM T hT A B C u] with t ht
    rw [ht, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [ltiL2Norm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

@[simp]
theorem ltiOutputCLM_add {n l p : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (u v : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))) :
    ltiOutputCLM T hT A B C (u + v) =
      ltiOutputCLM T hT A B C u + ltiOutputCLM T hT A B C v :=
  map_add _ u v

/-- Scalar homogeneity of the LTI control-to-output continuous linear map. -/
theorem ltiOutputCLM_smul {n l p : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (c : ℝ)
    (u : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))) :
    ltiOutputCLM T hT A B C (c • u) = c • ltiOutputCLM T hT A B C u :=
  map_smul _ c u

/-- Operator invariance under invertible state similarity on $L^2((0, T); \mathbb{R}^l)$. -/
theorem ltiOutputCLM_conj_equiv {n l p : ℕ} (T : ℝ) (hT : 0 ≤ T)
    {A A_hat : Matrix (Fin n) (Fin n) ℝ} {B B_hat : Matrix (Fin n) (Fin l) ℝ}
    {C C_hat : Matrix (Fin p) (Fin n) ℝ}
    (T₁ T₂ : Matrix (Fin n) (Fin n) ℝ) (hT₁₂ : T₁ * T₂ = 1) (hT₂₁ : T₂ * T₁ = 1)
    (hA : T₁ * A = A_hat * T₁) (hB : T₁ * B = B_hat) (hC : C = C_hat * T₁) :
    ltiOutputCLM T hT A_hat B_hat C_hat = ltiOutputCLM T hT A B C := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_ltiOutputCLM T hT A_hat B_hat C_hat u,
    coeFn_ltiOutputCLM T hT A B C u] with t ht1 ht2
  rw [ht1, ht2, ltiOutput_conj_equiv T₁ T₂ hT₁₂ hT₂₁ hA hB hC]

/-- **Glover--Enns--Antoulas $L^2(0, T)$ balanced truncation bound in operator form**:
for any balanced realization `(A, B, C, σ)` of order `n` and any `r ≤ n`,
`‖ltiOutputCLM T hT A B C u - ltiOutputCLM T hT A_r B_r C_r u‖ ≤ 2 * (∑ σ_j) * ‖u‖`
on `Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))`. -/
theorem norm_ltiOutputCLM_sub_trunc_le {n l p : ℕ} (T : ℝ) (hT : 0 ≤ T) (r : ℕ) (hr : r ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin l) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {σ : Fin n → ℝ} (hbal : IsBalancedLTI A B C σ)
    (u : Lp (EuclideanSpace ℝ (Fin l)) 2 (volume.restrict (Set.Ioo 0 T))) :
    ‖ltiOutputCLM T hT A B C u -
      ltiOutputCLM T hT (truncLeadingA r hr A) (truncLeadingB r hr B)
        (truncLeadingC r hr C) u‖ ≤
      2 * (∑ j : Fin (n - r), σ ⟨r + j.1, by omega⟩) * ‖u‖ := by
  let S := ltiOutputCLM T hT A B C u
  let S_r := ltiOutputCLM T hT (truncLeadingA r hr A) (truncLeadingB r hr B)
    (truncLeadingC r hr C) u
  have hnorm_diff : ‖S - S_r‖ =
      ltiL2Norm T (fun t ↦ ltiOutput A B C (fun s ↦ (u s).ofLp) t -
        ltiOutput (truncLeadingA r hr A) (truncLeadingB r hr B)
          (truncLeadingC r hr C) (fun s ↦ (u s).ofLp) t) := by
    have hsq : ‖S - S_r‖ ^ 2 = ∫ t in (0 : ℝ)..T, ∑ k : Fin p,
        ((ltiOutput A B C (fun s ↦ (u s).ofLp) t -
          ltiOutput (truncLeadingA r hr A) (truncLeadingB r hr B)
            (truncLeadingC r hr C) (fun s ↦ (u s).ofLp) t) k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub S S_r, coeFn_ltiOutputCLM T hT A B C u,
        coeFn_ltiOutputCLM T hT (truncLeadingA r hr A) (truncLeadingB r hr B)
          (truncLeadingC r hr C) u] with t hsub hS hSr
      rw [show (S - S_r) t = _ from hsub, Pi.sub_apply, show S t = _ from hS,
        show S_r t = _ from hSr, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [ltiL2Norm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm_diff, lp_norm_eq_ltiL2Norm hT u]
  exact l2Norm_ltiOutput_sub_trunc_le_of_memLp r hr hbal (memLp_ofLp u) hT

end ControlCLM

end NumericalAnalysis
