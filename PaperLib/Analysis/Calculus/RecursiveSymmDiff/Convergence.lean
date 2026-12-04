/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.RecursiveSymmDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Recursive Symmetric Directional Differences: Box Integrals and Quadratic Convergence

Proves the recursive interval integral representation, the $n$-dimensional box integral
representation over `[-1, 1]^n`, and the universal $\mathcal{O}(\sum \varepsilon_i^2 \|v_i\|^2)$
quadratic convergence bound with constant `1 / 6` for `ContDiff.recSymmDiffOp` to
`iteratedFDeriv ℝ n f u`.

## Main declarations

* `ContDiff.recSymmDiffOp_eq_integral_succ`
* `ContDiff.recSymmDiffOp_two_eq_integral`
* `ContDiff.recSymmDiffOp_eq_boxIntegral`
* `ContDiff.norm_recSymmDiffOp_sub_iteratedFDeriv_le_of_contDiffAt_closedBall`
* `ContDiff.norm_recSymmDiffOp_sub_iteratedFDeriv_le_of_closedBall`
* `ContDiff.norm_recSymmDiffOp_sub_iteratedFDeriv_le`
* `ContDiff.norm_symmDirDiff_sub_fderiv_le`
* `ContDiff.norm_recSymmDiffOp_two_sub_iteratedFDeriv_le`
* `ContDiff.norm_recSymmDiffOp_three_sub_iteratedFDeriv_le`
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ContDiff Topology

namespace ContDiff

section IntegralAndConvergence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma add_smul_mem_closedBall {u v : E} {s ε R : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hR : |ε| * ‖v‖ ≤ R) :
    u + (s * ε) • v ∈ Metric.closedBall u R := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_mul, mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg ε) (norm_nonneg v))
    (abs_le.mpr hs)).trans hR

private lemma add_sum_mem_closedBall {n : ℕ} {u : E} {s ε : Fin n → ℝ} {v : Fin n → E} {R : ℝ}
    (hs : ∀ i, |s i| ≤ 1) (hR : ∑ i : Fin n, |ε i| * ‖v i‖ ≤ R) :
    u + ∑ i : Fin n, (s i * ε i) • v i ∈ Metric.closedBall u R := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  calc ‖∑ i : Fin n, (s i * ε i) • v i‖
      ≤ ∑ i : Fin n, ‖(s i * ε i) • v i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |s i| * (|ε i| * ‖v i‖) := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
    _ ≤ ∑ i : Fin n, 1 * (|ε i| * ‖v i‖) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hs i) (mul_nonneg (abs_nonneg (ε i)) (norm_nonneg (v i)))
    _ ≤ R := by simpa using hR

private lemma iteratedFDeriv_fderiv_apply_of_contDiffAt {f : E → F} {z : E} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1) f z) (w : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ f y w) z v =
      iteratedFDeriv ℝ (n + 1) f z (Fin.snoc (α := fun _ ↦ E) v w) := by
  have hf' : ContDiffAt ℝ n (fderiv ℝ f) z := hf.fderiv_right (by norm_cast)
  have hcomp := (ContinuousLinearMap.apply ℝ F w).iteratedFDeriv_comp_left hf' le_rfl
  have h1 : iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ f y w) z v =
      iteratedFDeriv ℝ n (fderiv ℝ f) z v w := by
    have hfun : (fun y ↦ fderiv ℝ f y w) =
        ⇑(ContinuousLinearMap.apply ℝ F w) ∘ fderiv ℝ f := rfl
    rw [hfun, hcomp]
    rfl
  rw [h1, iteratedFDeriv_succ_apply_right (f := f) (x := z)
    (Fin.snoc (α := fun _ ↦ E) v w), Fin.init_snoc, Fin.snoc_last]

private lemma norm_iteratedFDeriv_fderiv_apply_le_of_contDiffAt {f : E → F} {z : E} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1) f z) (w : E) :
    ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ f y w) z‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f z‖ * ‖w‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v ↦ ?_
  rw [iteratedFDeriv_fderiv_apply_of_contDiffAt hf]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  calc ‖iteratedFDeriv ℝ (n + 1) f z‖ * ((∏ i : Fin n, ‖v i‖) * ‖w‖)
      = (‖iteratedFDeriv ℝ (n + 1) f z‖ * ‖w‖) * ∏ i : Fin n, ‖v i‖ := by ring
    _ ≤ (‖iteratedFDeriv ℝ (n + 1) f z‖ * ‖w‖) * ∏ i : Fin n, ‖v i‖ := le_rfl

/-- **One-step integral recurrence** for `ContDiff.recSymmDiffOp` over `[-1, 1]`. -/
theorem recSymmDiffOp_eq_integral_succ [CompleteSpace F] {f : E → F} {n : ℕ} {u : E} {R : ℝ}
    (hf : ∀ z ∈ Metric.closedBall u R, ContDiffAt ℝ 1 f z) {ε : Fin (n + 1) → ℝ}
    (hε : ε (Fin.last n) ≠ 0) (v : Fin (n + 1) → E)
    (hR : ∑ i : Fin (n + 1), |ε i| * ‖v i‖ ≤ R) :
    recSymmDiffOp f (n + 1) ε v u =
      (1 / 2 : ℝ) • ∫ s in (-1 : ℝ)..1,
        recSymmDiffOp (fun z ↦ fderiv ℝ f z (v (Fin.last n))) n (Fin.init ε) (Fin.init v)
          (u + (s * ε (Fin.last n)) • v (Fin.last n)) := by
  have hmem : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ σ : Fin n → Bool,
      u + (s * ε (Fin.last n)) • v (Fin.last n) +
        ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * Fin.init ε i) • Fin.init v i ∈
        Metric.closedBall u R := by
    intro s hs σ
    let s' : Fin (n + 1) → ℝ := Fin.snoc (fun i ↦ if σ i then (1 : ℝ) else -1) s
    have hs' : ∀ i : Fin (n + 1), |s' i| ≤ 1 := Fin.lastCases
      (by simpa [s'] using abs_le.mpr hs)
      fun j ↦ by simp [s', Fin.snoc_castSucc]; cases σ j <;> norm_num
    have heq : u + (s * ε (Fin.last n)) • v (Fin.last n) +
        ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * Fin.init ε i) • Fin.init v i =
        u + ∑ i : Fin (n + 1), (s' i * ε i) • v i := by
      rw [Fin.sum_univ_castSucc]
      simp [s', Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
      abel
    rw [heq]
    exact add_sum_mem_closedBall hs' hR
  rw [recSymmDiffOp_succ, symmDirDiff_eq_integral_of_contDiffAt hε
    fun s hs ↦ contDiffAt_recSymmDiffOp fun σ ↦ hf _ (hmem s hs σ)]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
  exact fderiv_recSymmDiffOp_apply (v (Fin.last n))
    fun σ ↦ (hf _ (hmem s hs σ)).differentiableAt one_ne_zero

/-- **Iterated two-variable symmetric integral representation** of `recSymmDiffOp f 2`. -/
theorem recSymmDiffOp_two_eq_integral [CompleteSpace F] {f : E → F} {u : E} {R : ℝ}
    (hf : ∀ z ∈ Metric.closedBall u R, ContDiffAt ℝ 2 f z) {ε : Fin 2 → ℝ}
    (hε0 : ε 0 ≠ 0) (hε1 : ε 1 ≠ 0) (v : Fin 2 → E)
    (hR : |ε 0| * ‖v 0‖ + |ε 1| * ‖v 1‖ ≤ R) :
    recSymmDiffOp f 2 ε v u =
      (1 / 4 : ℝ) • ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
        iteratedFDeriv ℝ 2 f (u + (t * ε 0) • v 0 + (s * ε 1) • v 1) ![v 0, v 1] := by
  have hR' : ∑ i : Fin 2, |ε i| * ‖v i‖ ≤ R := by simpa [Fin.sum_univ_two] using hR
  rw [recSymmDiffOp_eq_integral_succ (fun z hz ↦ (hf z hz).of_le one_le_two) hε1 v hR']
  have hinner : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
      recSymmDiffOp (fun z ↦ fderiv ℝ f z (v (Fin.last 1))) 1 (Fin.init ε) (Fin.init v)
          (u + (s * ε (Fin.last 1)) • v (Fin.last 1)) =
        (1 / 2 : ℝ) • ∫ t in (-1 : ℝ)..1,
          iteratedFDeriv ℝ 2 f (u + (t * ε 0) • v 0 + (s * ε 1) • v 1) ![v 0, v 1] := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hε0' : Fin.init ε 0 ≠ 0 := hε0
    rw [recSymmDiffOp_one, symmDirDiff_eq_integral_of_contDiffAt hε0']
    · congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hmem : u + (s * ε 1) • v 1 + (t * ε 0) • v 0 ∈ Metric.closedBall u R := by
        have hsn : u + (s * ε 1) • v 1 + (t * ε 0) • v 0 =
            u + ∑ i : Fin 2, (![t, s] i * ε i) • v i := by
          simp [Fin.sum_univ_two]; abel
        rw [hsn]
        refine add_sum_mem_closedBall (fun i ↦ ?_) hR'
        fin_cases i <;> simp [abs_le.mpr ht, abs_le.mpr hs]
      change fderiv ℝ (fun z ↦ fderiv ℝ f z (v 1))
          (u + (s * ε 1) • v 1 + (t * ε 0) • v 0) (v 0) =
        iteratedFDeriv ℝ 2 f (u + (t * ε 0) • v 0 + (s * ε 1) • v 1) ![v 0, v 1]
      have hpt : u + (s * ε 1) • v 1 + (t * ε 0) • v 0 =
          u + (t * ε 0) • v 0 + (s * ε 1) • v 1 := by abel
      rw [hpt] at hmem ⊢
      have hd : DifferentiableAt ℝ (fderiv ℝ f) (u + (t * ε 0) • v 0 + (s * ε 1) • v 1) :=
        ((hf _ hmem).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
      rw [iteratedFDeriv_two_apply, show (fun z ↦ fderiv ℝ f z (v 1)) =
          (ContinuousLinearMap.apply ℝ F (v 1)) ∘ fderiv ℝ f from rfl,
        ((ContinuousLinearMap.apply ℝ F (v 1)).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv]
      rfl
    · intro t ht
      have hmem : u + (s * ε 1) • v 1 + (t * ε 0) • v 0 ∈ Metric.closedBall u R := by
        have hsn : u + (s * ε 1) • v 1 + (t * ε 0) • v 0 =
            u + ∑ i : Fin 2, (![t, s] i * ε i) • v i := by
          simp [Fin.sum_univ_two]; abel
        rw [hsn]
        refine add_sum_mem_closedBall (fun i ↦ ?_) hR'
        fin_cases i <;> simp [abs_le.mpr ht, abs_le.mpr hs]
      exact ((hf _ hmem).fderiv_right le_rfl).clm_apply contDiffAt_const
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_smul, smul_smul]
  norm_num

/-- **Multi-dimensional symmetric box integral representation** of `ContDiff.recSymmDiffOp` over
`[-1, 1]^n`. -/
theorem recSymmDiffOp_eq_boxIntegral [CompleteSpace F] {f : E → F} {n : ℕ} {u : E} {R : ℝ}
    (hf : ∀ z ∈ Metric.closedBall u R, ContDiffAt ℝ n f z) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i ≠ 0) (v : Fin n → E) (hR : ∑ i : Fin n, |ε i| * ‖v i‖ ≤ R) :
    recSymmDiffOp f n ε v u =
      ((2 : ℝ) ^ n)⁻¹ • ∫ s in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1),
        iteratedFDeriv ℝ n f (u + ∑ i : Fin n, (s i * ε i) • v i) v := by
  induction n generalizing f u R with
  | zero =>
    rw [recSymmDiffOp_zero]
    simp only [pow_zero, inv_one, one_smul]
    have hpi : (Set.pi Set.univ fun _ : Fin 0 ↦ Set.Icc (-1 : ℝ) 1) = Set.univ := by
      ext s; simp
    have hvol : (MeasureTheory.volume (Set.univ : Set (Fin 0 → ℝ))).toReal = 1 := by
      rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ]
      simp
    simp only [hpi, MeasureTheory.setIntegral_univ, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero]
    rw [MeasureTheory.integral_const, Measure.real_def, hvol, one_smul,
      Subsingleton.elim v Fin.elim0]
    simp
  | succ n ih =>
    have hmem : ∀ s : Fin (n + 1) → ℝ,
        s ∈ Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Icc (-1 : ℝ) 1) →
        u + ∑ i : Fin (n + 1), (s i * ε i) • v i ∈ Metric.closedBall u R := fun s hs ↦
      add_sum_mem_closedBall (fun i ↦ abs_le.mpr (hs i (Set.mem_univ i))) hR
    have hcont : ContinuousOn
        (fun s : Fin (n + 1) → ℝ ↦
          iteratedFDeriv ℝ (n + 1) f (u + ∑ i : Fin (n + 1), (s i * ε i) • v i) v)
        (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (-1 : ℝ) 1) := by
      intro s hs
      have hca : ContinuousAt (iteratedFDeriv ℝ (n + 1) f)
          (u + ∑ i : Fin (n + 1), (s i * ε i) • v i) :=
        (hf _ (hmem s hs)).continuousAt_iteratedFDeriv le_rfl
      have harg :
          Continuous (fun t : Fin (n + 1) → ℝ ↦ u + ∑ i : Fin (n + 1), (t i * ε i) • v i) :=
        continuous_const.add (continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).mul continuous_const).smul continuous_const)
      have hcomp : ContinuousAt
          (fun t : Fin (n + 1) → ℝ ↦
            iteratedFDeriv ℝ (n + 1) f (u + ∑ i : Fin (n + 1), (t i * ε i) • v i)) s :=
        ContinuousAt.comp (g := iteratedFDeriv ℝ (n + 1) f) hca harg.continuousAt
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ E) F
        v).continuous.continuousAt.comp hcomp).continuousWithinAt
    have hint : IntegrableOn
        (fun s : Fin (n + 1) → ℝ ↦
          iteratedFDeriv ℝ (n + 1) f (u + ∑ i : Fin (n + 1), (s i * ε i) • v i) v)
        (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (-1 : ℝ) 1) :=
      hcont.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
    have he_mp : MeasurePreserving e (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
    have hpre :
        e ⁻¹' (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (-1 : ℝ) 1) =
          Set.Icc (-1 : ℝ) 1 ×ˢ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
      ext ⟨t, s'⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine ⟨fun h ↦ ⟨by simpa using h (Fin.last n), fun j ↦ by
          simpa using h j.castSucc⟩,
        fun ⟨ht, hs'⟩ ↦ Fin.lastCases (by simpa using ht) (fun j ↦ by
          simpa using hs' j)⟩
    have hint_prod : IntegrableOn
        (fun p : ℝ × (Fin n → ℝ) ↦
          iteratedFDeriv ℝ (n + 1) f (u + ∑ i : Fin (n + 1), (e p i * ε i) • v i) v)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1))
        (volume.prod volume) := by
      rw [← hpre]
      exact (he_mp.integrableOn_comp_preimage e.measurableEmbedding).mpr hint
    have hfubini :
        (∫ s in Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Icc (-1 : ℝ) 1),
          iteratedFDeriv ℝ (n + 1) f (u + ∑ i : Fin (n + 1), (s i * ε i) • v i) v) =
          ∫ t in (-1 : ℝ)..1,
            ∫ s' in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1),
              iteratedFDeriv ℝ (n + 1) f
                (u + (t * ε (Fin.last n)) • v (Fin.last n) +
                  ∑ i : Fin n, (s' i * Fin.init ε i) • Fin.init v i) v := by
      have hmp := he_mp.setIntegral_preimage_emb e.measurableEmbedding
        (fun s ↦ iteratedFDeriv ℝ (n + 1) f (u + ∑ i : Fin (n + 1), (s i * ε i) • v i) v)
        (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (-1 : ℝ) 1)
      rw [← hmp, hpre, MeasureTheory.setIntegral_prod _ hint_prod,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
        fun s' _ ↦ ?_
      congr 1
      rw [Fin.sum_univ_castSucc]
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last,
        Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      have hsum_init : (∑ i : Fin n, (s' i * ε i.castSucc) • v i.castSucc) =
          ∑ i : Fin n, (s' i * Fin.init ε i) • Fin.init v i := by
        refine Finset.sum_congr rfl fun i _ ↦ rfl
      rw [hsum_init]
      abel
    rw [recSymmDiffOp_eq_integral_succ (fun z hz ↦ (hf z hz).of_le (by norm_cast; omega))
      (hε (Fin.last n)) v hR]
    have hrec : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        recSymmDiffOp (fun z ↦ fderiv ℝ f z (v (Fin.last n))) n (Fin.init ε) (Fin.init v)
            (u + (t * ε (Fin.last n)) • v (Fin.last n)) =
          ((2 : ℝ) ^ n)⁻¹ •
            ∫ s' in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1),
              iteratedFDeriv ℝ (n + 1) f
                (u + (t * ε (Fin.last n)) • v (Fin.last n) +
                  ∑ i : Fin n, (s' i * Fin.init ε i) • Fin.init v i) v := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      let ut := u + (t * ε (Fin.last n)) • v (Fin.last n)
      let R' := ∑ i : Fin n, |Fin.init ε i| * ‖Fin.init v i‖
      have hsub : Metric.closedBall ut R' ⊆ Metric.closedBall u R := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
        calc ‖z - u‖ = ‖(z - ut) + (t * ε (Fin.last n)) • v (Fin.last n)‖ := by
              congr 1; simp [ut]; abel
          _ ≤ ‖z - ut‖ + |t| * (|ε (Fin.last n)| * ‖v (Fin.last n)‖) := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
          _ ≤ R' + 1 * (|ε (Fin.last n)| * ‖v (Fin.last n)‖) := by
              refine add_le_add hz ?_
              exact mul_le_mul_of_nonneg_right (abs_le.mpr ht)
                (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          _ ≤ R := by
              simpa [R', Fin.sum_univ_castSucc, Fin.init] using hR
      have hih := ih (f := fun z ↦ fderiv ℝ f z (v (Fin.last n))) (u := ut) (R := R')
        (fun z hz ↦ ((hf z (hsub hz)).fderiv_right (by norm_cast)).clm_apply contDiffAt_const)
        (ε := Fin.init ε) (fun i ↦ hε i.castSucc) (Fin.init v) le_rfl
      change recSymmDiffOp (fun z ↦ fderiv ℝ f z (v (Fin.last n))) n (Fin.init ε) (Fin.init v)
        ut = _
      rw [hih]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun s' hs' ↦ ?_
      have hpt_mem : ut + ∑ i : Fin n, (s' i * Fin.init ε i) • Fin.init v i ∈
          Metric.closedBall ut R' :=
        add_sum_mem_closedBall (fun i ↦ abs_le.mpr (hs' i (Set.mem_univ i))) le_rfl
      have hsnoc : Fin.snoc (α := fun _ ↦ E) (Fin.init v) (v (Fin.last n)) = v :=
        Fin.snoc_init_self v
      have hid := iteratedFDeriv_fderiv_apply_of_contDiffAt (hf _ (hsub hpt_mem)) (v (Fin.last n))
        (Fin.init v)
      rw [hsnoc] at hid
      exact hid
    rw [intervalIntegral.integral_congr hrec, intervalIntegral.integral_smul, smul_smul, hfubini,
      pow_succ]
    congr 1
    ring

private lemma norm_sub_sub_fderiv_le_half_closedBall [CompleteSpace F] {h : E → F} {u y : E}
    {R M : ℝ} (hh : ∀ z ∈ Metric.closedBall u R, ContDiffAt ℝ 2 h z)
    (hM : ∀ z ∈ Metric.closedBall u R, ‖iteratedFDeriv ℝ 2 h z‖ ≤ M) (hy : ‖y‖ ≤ R) :
    ‖h (u + y) - h u - fderiv ℝ h u y‖ ≤ (1 / 2 : ℝ) * M * ‖y‖ ^ 2 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (1 + 1) h (u + t • y) := fun t ht ↦ by
    refine hh _ ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans hy
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hseg
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply, one_smul,
    iteratedFDeriv_one_apply, pow_one] at htay
  have hrem : h (u + y) - h u - fderiv ℝ h u y =
      ∫ t in (0 : ℝ)..1, (1 - t) • iteratedFDeriv ℝ 2 h (u + t • y) (fun _ ↦ y) := by
    rw [htay]; abel
  rw [hrem]
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM u (Metric.mem_closedBall_self (le_trans (norm_nonneg y) hy)))
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - t) • iteratedFDeriv ℝ 2 h (u + t • y) (fun _ ↦ y)‖ ≤ (1 - t) * (M * ‖y‖ ^ 2) := by
    intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    have hz : u + t • y ∈ Metric.closedBall u R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans hy
    calc ‖iteratedFDeriv ℝ 2 h (u + t • y) (fun _ ↦ y)‖
        ≤ ‖iteratedFDeriv ℝ 2 h (u + t • y)‖ * ∏ _i : Fin 2, ‖y‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ M * ‖y‖ ^ 2 := by
          simpa using mul_le_mul_of_nonneg_right (hM _ hz) (by positivity)
  calc ‖∫ t in (0 : ℝ)..1, (1 - t) • iteratedFDeriv ℝ 2 h (u + t • y) (fun _ ↦ y)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖(1 - t) • iteratedFDeriv ℝ 2 h (u + t • y) (fun _ ↦ y)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖y‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_
          (Continuous.intervalIntegrable (by fun_prop) _ _) hbound
        have hcont : ContinuousOn
            (fun t : ℝ ↦ (1 - t) • iteratedFDeriv ℝ 2 h (u + t • y) (fun _ ↦ y))
            (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          intro t ht
          have hca : ContinuousAt (iteratedFDeriv ℝ 2 h) (u + t • y) :=
            (hseg t ht).continuousAt_iteratedFDeriv le_rfl
          have hcomp : ContinuousAt (fun s : ℝ ↦ iteratedFDeriv ℝ 2 h (u + s • y)) t :=
            hca.comp (f := fun s : ℝ ↦ u + s • y) (by fun_prop)
          have hev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) F
            (fun _ ↦ y)).continuous.continuousAt.comp hcomp
          exact (continuousAt_const.sub continuousAt_id |>.smul hev).continuousWithinAt
        exact hcont.norm.intervalIntegrable
    _ = (1 / 2 : ℝ) * M * ‖y‖ ^ 2 := by
        rw [intervalIntegral.integral_mul_const]
        have hint : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
          have hsub : ∫ t in (0 : ℝ)..1, (1 - t) =
              (∫ _t in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, t :=
            intervalIntegral.integral_sub intervalIntegrable_const
              (continuous_id.intervalIntegrable _ _)
          rw [hsub, intervalIntegral.integral_const, integral_id]
          norm_num
        rw [hint]
        ring

/-- **Quadratic $\mathcal{O}(\varepsilon^2)$ convergence of recursive symmetric differences**
with universal constant `1 / 6` under local `C^{n+2}` regularity on a closed ball `closedBall u R`.
-/
theorem norm_recSymmDiffOp_sub_iteratedFDeriv_le_of_contDiffAt_closedBall [CompleteSpace F]
    {f : E → F} {n : ℕ} {u : E} {R M : ℝ}
    (hf : ∀ z ∈ Metric.closedBall u R, ContDiffAt ℝ (n + 2) f z)
    (hM : ∀ z ∈ Metric.closedBall u R, ‖iteratedFDeriv ℝ (n + 2) f z‖ ≤ M)
    {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) (v : Fin n → E)
    (hR : ∑ i : Fin n, |ε i| * ‖v i‖ ≤ R) :
    ‖recSymmDiffOp f n ε v u - iteratedFDeriv ℝ n f u v‖ ≤
      (1 / 6 : ℝ) * M * (∏ i : Fin n, ‖v i‖) * ∑ i : Fin n, (ε i * ‖v i‖) ^ 2 := by
  induction n generalizing f u R M with
  | zero => simp [recSymmDiffOp_zero]
  | succ n ih =>
    let g : E → F := fun z ↦ fderiv ℝ f z (v (Fin.last n))
    let w := v (Fin.last n)
    have hg : ∀ z ∈ Metric.closedBall u R, ContDiffAt ℝ (n + 2) g z := fun z hz ↦
      ((hf z hz).fderiv_right (by norm_cast)).clm_apply contDiffAt_const
    have hgM : ∀ z ∈ Metric.closedBall u R, ‖iteratedFDeriv ℝ (n + 2) g z‖ ≤ M * ‖w‖ :=
      fun z hz ↦ (norm_iteratedFDeriv_fderiv_apply_le_of_contDiffAt
        ((hf z hz).of_le (by norm_cast)) w).trans
        (mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg w))
    have hrec := recSymmDiffOp_eq_integral_succ (fun z hz ↦ (hf z hz).of_le (by norm_cast; omega))
      (hε (Fin.last n)) v hR
    have hD : iteratedFDeriv ℝ (n + 1) f u v =
        iteratedFDeriv ℝ n g u (Fin.init v) := by
      have hsnoc : Fin.snoc (α := fun _ ↦ E) (Fin.init v) w = v := Fin.snoc_init_self v
      have htmp := (iteratedFDeriv_fderiv_apply_of_contDiffAt
        ((hf u (Metric.mem_closedBall_self (le_trans (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (abs_nonneg _) (norm_nonneg _)) hR))).of_le (by norm_cast; omega)) w
        (Fin.init v)).symm
      rw [hsnoc] at htmp
      exact htmp
    let h : E → F := fun z ↦ iteratedFDeriv ℝ n g z (Fin.init v)
    have h_diff_split :
        recSymmDiffOp f (n + 1) ε v u - iteratedFDeriv ℝ (n + 1) f u v =
          (1 / 2 : ℝ) • ∫ s in (-1 : ℝ)..1,
            ((recSymmDiffOp g n (Fin.init ε) (Fin.init v) (u + (s * ε (Fin.last n)) • w) -
              h (u + (s * ε (Fin.last n)) • w)) +
            (h (u + (s * ε (Fin.last n)) • w) - h u -
              fderiv ℝ h u ((s * ε (Fin.last n)) • w))) := by
      rw [hrec, hD]
      have hconst_int : iteratedFDeriv ℝ n g u (Fin.init v) =
          (1 / 2 : ℝ) • ∫ _s in (-1 : ℝ)..1, h u := by
        change h u = _
        rw [intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_smul]
        simp
      have hsub_eq :
          ((1 / 2 : ℝ) • ∫ s in (-1 : ℝ)..1,
              recSymmDiffOp (fun z ↦ fderiv ℝ f z (v (Fin.last n))) n (Fin.init ε) (Fin.init v)
                (u + (s * ε (Fin.last n)) • v (Fin.last n))) -
            iteratedFDeriv ℝ n g u (Fin.init v) =
            (1 / 2 : ℝ) • (∫ s in (-1 : ℝ)..1,
              recSymmDiffOp g n (Fin.init ε) (Fin.init v) (u + (s * ε (Fin.last n)) • w)) -
            (1 / 2 : ℝ) • ∫ _s in (-1 : ℝ)..1, h u := by
        conv_lhs => rhs; rw [hconst_int]
      have hlin : ∫ s in (-1 : ℝ)..1, fderiv ℝ h u ((s * ε (Fin.last n)) • w) = 0 := by
        have heq : ∀ s : ℝ, fderiv ℝ h u ((s * ε (Fin.last n)) • w) =
            s • fderiv ℝ h u (ε (Fin.last n) • w) := fun s ↦ by
          rw [← smul_smul, map_smul, map_smul]
        simp_rw [heq, intervalIntegral.integral_smul_const]
        have hs0 : ∫ s in (-1 : ℝ)..1, s = 0 := by simp
        rw [hs0, zero_smul]
      have hint1 : IntervalIntegrable
          (fun s : ℝ ↦ recSymmDiffOp g n (Fin.init ε) (Fin.init v)
            (u + (s * ε (Fin.last n)) • w)) volume (-1) 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        intro s hs
        have hca : ContinuousAt (recSymmDiffOp g n (Fin.init ε) (Fin.init v))
            (u + (s * ε (Fin.last n)) • w) := by
          refine (contDiffAt_recSymmDiffOp (m := 0) fun σ ↦ ?_).continuousAt
          let s' : Fin (n + 1) → ℝ := Fin.snoc (fun i ↦ if σ i then (1 : ℝ) else -1) s
          have hmem : u + (s * ε (Fin.last n)) • w +
              ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * Fin.init ε i) • Fin.init v i ∈
              Metric.closedBall u R := by
            have heq : u + (s * ε (Fin.last n)) • w +
                ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * Fin.init ε i) • Fin.init v i =
                u + ∑ i : Fin (n + 1), (s' i * ε i) • v i := by
              rw [Fin.sum_univ_castSucc]; simp [s', w, Fin.init]; abel
            rw [heq]
            exact add_sum_mem_closedBall (Fin.lastCases (by simpa [s'] using abs_le.mpr hs)
              fun j ↦ by simp [s']; cases σ j <;> norm_num) hR
          exact (hg _ hmem).of_le (by simp)
        exact (hca.comp (f := fun t : ℝ ↦ u + (t * ε (Fin.last n)) • w)
          (by fun_prop)).continuousWithinAt
      have hint2 : IntervalIntegrable
          (fun s : ℝ ↦ h (u + (s * ε (Fin.last n)) • w)) volume (-1) 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        intro s hs
        have hmem := add_smul_mem_closedBall (u := u) hs (by
          calc |ε (Fin.last n)| * ‖w‖ = |ε (Fin.last n)| * ‖v (Fin.last n)‖ := rfl
            _ ≤ ∑ i : Fin (n + 1), |ε i| * ‖v i‖ :=
              Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ |ε i| * ‖v i‖)
                (fun i _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
                (Finset.mem_univ (Fin.last n))
            _ ≤ R := hR)
        have hca : ContinuousAt h (u + (s * ε (Fin.last n)) • w) :=
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) F
            (Fin.init v)).continuous.continuousAt.comp
            ((hg _ hmem).continuousAt_iteratedFDeriv (by norm_cast; omega)))
        exact (hca.comp (f := fun t : ℝ ↦ u + (t * ε (Fin.last n)) • w)
          (by fun_prop)).continuousWithinAt
      have hint3 : IntervalIntegrable (fun _ : ℝ ↦ h u) volume (-1) 1 := intervalIntegrable_const
      have hint4 : IntervalIntegrable
          (fun s : ℝ ↦ fderiv ℝ h u ((s * ε (Fin.last n)) • w)) volume (-1) 1 := by
        have : (fun s : ℝ ↦ fderiv ℝ h u ((s * ε (Fin.last n)) • w)) =
            fun s : ℝ ↦ s • fderiv ℝ h u (ε (Fin.last n) • w) := by
          funext s; rw [← smul_smul, map_smul, map_smul]
        rw [this]
        exact (continuous_id.smul continuous_const).intervalIntegrable _ _
      rw [hsub_eq, intervalIntegral.integral_add (hint1.sub hint2) ((hint2.sub hint3).sub hint4),
        intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_sub (hint2.sub hint3) hint4, hlin, sub_zero,
        intervalIntegral.integral_sub hint2 hint3, smul_add, smul_sub, smul_sub,
        sub_add_sub_cancel]
    rw [h_diff_split, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) F (Fin.init v)
    have hev_norm : ‖ev‖ ≤ ∏ i : Fin n, ‖Fin.init v i‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        fun L ↦ ?_
      change ‖L (Fin.init v)‖ ≤ (∏ i : Fin n, ‖Fin.init v i‖) * ‖L‖
      rw [mul_comm]
      exact ContinuousMultilinearMap.le_opNorm L (Fin.init v)
    have hh2 : ∀ z ∈ Metric.closedBall u R, ContDiffAt ℝ 2 h z := fun z hz ↦
      (ev.contDiff.contDiffAt).comp z
        ((hg z hz).iteratedFDeriv_right (i := n) (m := 2) (by norm_cast; omega))
    have hhM : ∀ z ∈ Metric.closedBall u R,
        ‖iteratedFDeriv ℝ 2 h z‖ ≤ (M * ‖w‖) * ∏ i : Fin n, ‖Fin.init v i‖ := by
      intro z hz
      have hfd := ev.iteratedFDeriv_comp_left
        ((hg z hz).iteratedFDeriv_right (i := n) (m := 2) (by norm_cast; omega))
        (le_rfl : (2 : ℕ∞ω) ≤ 2)
      have hfun : h = ⇑ev ∘ iteratedFDeriv ℝ n g := rfl
      rw [hfun, hfd]
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      rw [TauCeti.norm_iteratedFDeriv_iteratedFDeriv g 2 n z, add_comm 2 n, mul_comm (M * ‖w‖)]
      exact mul_le_mul hev_norm (hgM z hz) (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    let C1 : ℝ := (1 / 6 : ℝ) * (M * ‖w‖) * (∏ i : Fin n, ‖Fin.init v i‖) *
      ∑ i : Fin n, (Fin.init ε i * ‖Fin.init v i‖) ^ 2
    let C2 : ℝ := (1 / 2 : ℝ) * ((M * ‖w‖) * ∏ i : Fin n, ‖Fin.init v i‖) *
      (ε (Fin.last n) * ‖w‖) ^ 2
    have hpt_bound : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        ‖(recSymmDiffOp g n (Fin.init ε) (Fin.init v) (u + (s * ε (Fin.last n)) • w) -
            h (u + (s * ε (Fin.last n)) • w)) +
          (h (u + (s * ε (Fin.last n)) • w) - h u -
            fderiv ℝ h u ((s * ε (Fin.last n)) • w))‖ ≤ C1 + s ^ 2 * C2 := by
      intro s hs
      let us := u + (s * ε (Fin.last n)) • w
      let R' := ∑ i : Fin n, |Fin.init ε i| * ‖Fin.init v i‖
      have hsub : Metric.closedBall us R' ⊆ Metric.closedBall u R := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
        calc ‖z - u‖ = ‖(z - us) + (s * ε (Fin.last n)) • w‖ := by
              congr 1; simp [us]; abel
          _ ≤ ‖z - us‖ + |s| * (|ε (Fin.last n)| * ‖w‖) := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
          _ ≤ R' + 1 * (|ε (Fin.last n)| * ‖w‖) :=
              add_le_add hz (mul_le_mul_of_nonneg_right (abs_le.mpr hs)
                (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
          _ ≤ R := by simpa [R', Fin.sum_univ_castSucc, Fin.init, w] using hR
      have h1 : ‖recSymmDiffOp g n (Fin.init ε) (Fin.init v) us - h us‖ ≤ C1 :=
        ih (fun z hz ↦ hg z (hsub hz)) (fun z hz ↦ hgM z (hsub hz))
          (fun i ↦ hε i.castSucc) (Fin.init v) le_rfl
      have h2_norm : ‖(s * ε (Fin.last n)) • w‖ ≤ R := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
        calc |s| * (|ε (Fin.last n)| * ‖w‖) ≤ 1 * (|ε (Fin.last n)| * ‖w‖) :=
              mul_le_mul_of_nonneg_right (abs_le.mpr hs)
                (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          _ ≤ R := by
              rw [one_mul]
              calc |ε (Fin.last n)| * ‖w‖ = |ε (Fin.last n)| * ‖v (Fin.last n)‖ := rfl
                _ ≤ ∑ i : Fin (n + 1), |ε i| * ‖v i‖ :=
                  Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ |ε i| * ‖v i‖)
                    (fun i _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
                    (Finset.mem_univ (Fin.last n))
                _ ≤ R := hR
      have h2 : ‖h us - h u - fderiv ℝ h u ((s * ε (Fin.last n)) • w)‖ ≤ s ^ 2 * C2 := by
        have hraw := norm_sub_sub_fderiv_le_half_closedBall hh2 hhM h2_norm
        have hsq : ‖(s * ε (Fin.last n)) • w‖ ^ 2 = s ^ 2 * (ε (Fin.last n) * ‖w‖) ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        rw [hsq] at hraw
        calc ‖h us - h u - fderiv ℝ h u ((s * ε (Fin.last n)) • w)‖
            ≤ (1 / 2 : ℝ) * ((M * ‖w‖) * ∏ i : Fin n, ‖Fin.init v i‖) *
                (s ^ 2 * (ε (Fin.last n) * ‖w‖) ^ 2) := hraw
          _ = s ^ 2 * C2 := by simp [C2]; ring
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hint_lhs : IntervalIntegrable
        (fun s : ℝ ↦
          ‖(recSymmDiffOp g n (Fin.init ε) (Fin.init v) (u + (s * ε (Fin.last n)) • w) -
              h (u + (s * ε (Fin.last n)) • w)) +
            (h (u + (s * ε (Fin.last n)) • w) - h u -
              fderiv ℝ h u ((s * ε (Fin.last n)) • w))‖) volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro s hs
      have hca1 : ContinuousAt (fun t : ℝ ↦ recSymmDiffOp g n (Fin.init ε) (Fin.init v)
          (u + (t * ε (Fin.last n)) • w)) s := by
        refine ContinuousAt.comp ?_ (by fun_prop)
        refine (contDiffAt_recSymmDiffOp (m := 0) fun σ ↦ ?_).continuousAt
        let s' : Fin (n + 1) → ℝ := Fin.snoc (fun i ↦ if σ i then (1 : ℝ) else -1) s
        have hmem : u + (s * ε (Fin.last n)) • w +
            ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * Fin.init ε i) • Fin.init v i ∈
            Metric.closedBall u R := by
          have heq : u + (s * ε (Fin.last n)) • w +
              ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * Fin.init ε i) • Fin.init v i =
              u + ∑ i : Fin (n + 1), (s' i * ε i) • v i := by
            rw [Fin.sum_univ_castSucc]; simp [s', w, Fin.init]; abel
          rw [heq]
          exact add_sum_mem_closedBall (Fin.lastCases (by simpa [s'] using abs_le.mpr hs)
            fun j ↦ by simp [s']; cases σ j <;> norm_num) hR
        exact (hg _ hmem).of_le (by simp)
      have hmem0 := add_smul_mem_closedBall (u := u) hs (by
        calc |ε (Fin.last n)| * ‖w‖ = |ε (Fin.last n)| * ‖v (Fin.last n)‖ := rfl
          _ ≤ ∑ i : Fin (n + 1), |ε i| * ‖v i‖ :=
            Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ |ε i| * ‖v i‖)
              (fun i _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
              (Finset.mem_univ (Fin.last n))
          _ ≤ R := hR)
      have hca2 : ContinuousAt (fun t : ℝ ↦ h (u + (t * ε (Fin.last n)) • w)) s :=
        ((hh2 _ hmem0).continuousAt.comp
          (f := fun t : ℝ ↦ u + (t * ε (Fin.last n)) • w) (by fun_prop))
      have hca3 : ContinuousAt (fun t : ℝ ↦ fderiv ℝ h u ((t * ε (Fin.last n)) • w)) s := by
        have : (fun t : ℝ ↦ fderiv ℝ h u ((t * ε (Fin.last n)) • w)) =
            fun t : ℝ ↦ t • fderiv ℝ h u (ε (Fin.last n) • w) := by
          funext t; rw [← smul_smul, map_smul, map_smul]
        rw [this]
        exact (continuousAt_id.smul continuousAt_const)
      exact (((hca1.sub hca2).add ((hca2.sub continuousAt_const).sub hca3)).norm).continuousWithinAt
    have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ C1 + s ^ 2 * C2) volume (-1) 1 :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    calc (1 / 2 : ℝ) * ‖∫ s in (-1 : ℝ)..1,
          (recSymmDiffOp g n (Fin.init ε) (Fin.init v) (u + (s * ε (Fin.last n)) • w) -
              h (u + (s * ε (Fin.last n)) • w)) +
            (h (u + (s * ε (Fin.last n)) • w) - h u -
              fderiv ℝ h u ((s * ε (Fin.last n)) • w))‖
        ≤ (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1,
            ‖(recSymmDiffOp g n (Fin.init ε) (Fin.init v) (u + (s * ε (Fin.last n)) • w) -
                h (u + (s * ε (Fin.last n)) • w)) +
              (h (u + (s * ε (Fin.last n)) • w) - h u -
                fderiv ℝ h u ((s * ε (Fin.last n)) • w))‖ :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm (by norm_num)) (by positivity)
      _ ≤ (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, (C1 + s ^ 2 * C2) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs hpt_bound)
            (by positivity)
      _ = (1 / 6 : ℝ) * M * (∏ i : Fin (n + 1), ‖v i‖) *
            ∑ i : Fin (n + 1), (ε i * ‖v i‖) ^ 2 := by
          have hint_sq : ∫ s in (-1 : ℝ)..1, s ^ 2 = (2 / 3 : ℝ) := by
            rw [integral_pow]; norm_num
          have hint_s2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * C2) volume (-1) 1 :=
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          rw [intervalIntegral.integral_add intervalIntegrable_const hint_s2,
            intervalIntegral.integral_const, intervalIntegral.integral_mul_const, hint_sq,
            Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [C1, C2, Fin.init, w]
          ring

/-- **Quadratic $\mathcal{O}(\varepsilon^2)$ convergence** on a closed ball `closedBall u R` for
`ContDiffOn ℝ (n + 2) f` on an open superset (or globally `ContDiff`). -/
theorem norm_recSymmDiffOp_sub_iteratedFDeriv_le_of_closedBall [CompleteSpace F]
    {f : E → F} {n : ℕ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ (n + 2) f U)
    {u : E} {R M : ℝ} (hsub : Metric.closedBall u R ⊆ U)
    (hM : ∀ z ∈ Metric.closedBall u R, ‖iteratedFDeriv ℝ (n + 2) f z‖ ≤ M)
    {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) (v : Fin n → E)
    (hR : ∑ i : Fin n, |ε i| * ‖v i‖ ≤ R) :
    ‖recSymmDiffOp f n ε v u - iteratedFDeriv ℝ n f u v‖ ≤
      (1 / 6 : ℝ) * M * (∏ i : Fin n, ‖v i‖) * ∑ i : Fin n, (ε i * ‖v i‖) ^ 2 :=
  norm_recSymmDiffOp_sub_iteratedFDeriv_le_of_contDiffAt_closedBall
    (fun _ hz ↦ hf.contDiffAt (hU.mem_nhds (hsub hz))) hM hε v hR

/-- **Global $\mathcal{O}(\varepsilon^2)$ convergence** of `ContDiff.recSymmDiffOp` to
`iteratedFDeriv ℝ n f u` with universal constant `1 / 6`. -/
theorem norm_recSymmDiffOp_sub_iteratedFDeriv_le [CompleteSpace F]
    {f : E → F} {n : ℕ} (hf : ContDiff ℝ (n + 2) f) {M : ℝ}
    (hM : ∀ z, ‖iteratedFDeriv ℝ (n + 2) f z‖ ≤ M)
    {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) (v : Fin n → E) (u : E) :
    ‖recSymmDiffOp f n ε v u - iteratedFDeriv ℝ n f u v‖ ≤
      (1 / 6 : ℝ) * M * (∏ i : Fin n, ‖v i‖) * ∑ i : Fin n, (ε i * ‖v i‖) ^ 2 :=
  norm_recSymmDiffOp_sub_iteratedFDeriv_le_of_contDiffAt_closedBall
    (fun _ _ ↦ hf.contDiffAt) (fun z _ ↦ hM z) hε v le_rfl

/-- **Order-1 $\mathcal{O}(\varepsilon^2)$ convergence** of `symmDirDiff f ε v u` to
`fderiv ℝ f u v` (`(1 / 6) * M * ε ^ 2 * ‖v‖ ^ 3`). -/
theorem norm_symmDirDiff_sub_fderiv_le [CompleteSpace F]
    {f : E → F} (hf : ContDiff ℝ 3 f) {M : ℝ} (hM : ∀ z, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M)
    {ε : ℝ} (hε : ε ≠ 0) (v u : E) :
    ‖symmDirDiff f ε v u - fderiv ℝ f u v‖ ≤ (1 / 6 : ℝ) * M * ε ^ 2 * ‖v‖ ^ 3 := by
  have h1 := norm_recSymmDiffOp_sub_iteratedFDeriv_le (n := 1) hf hM
    (ε := fun _ ↦ ε) (fun _ ↦ hε) (fun _ ↦ v) u
  simp only [Fin.prod_univ_one, Fin.sum_univ_one] at h1
  simpa [recSymmDiffOp_one_apply, iteratedFDeriv_one_apply] using
    h1.trans_eq (by ring)

/-- **Order-2 $\mathcal{O}(\varepsilon_1^2 + \varepsilon_2^2)$ convergence** of `recSymmDiffOp f 2`.
-/
theorem norm_recSymmDiffOp_two_sub_iteratedFDeriv_le [CompleteSpace F]
    {f : E → F} (hf : ContDiff ℝ 4 f) {M : ℝ} (hM : ∀ z, ‖iteratedFDeriv ℝ 4 f z‖ ≤ M)
    {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (v₁ v₂ u : E) :
    ‖recSymmDiffOp f 2 ![ε₁, ε₂] ![v₁, v₂] u - iteratedFDeriv ℝ 2 f u ![v₁, v₂]‖ ≤
      (1 / 6 : ℝ) * M * (‖v₁‖ * ‖v₂‖) * ((ε₁ * ‖v₁‖) ^ 2 + (ε₂ * ‖v₂‖) ^ 2) := by
  have h2 := norm_recSymmDiffOp_sub_iteratedFDeriv_le (n := 2) hf hM
    (ε := ![ε₁, ε₂]) (Fin.forall_fin_two.mpr ⟨hε₁, hε₂⟩) ![v₁, v₂] u
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using h2

/-- **Order-3 $\mathcal{O}(\varepsilon_1^2 + \varepsilon_2^2 + \varepsilon_3^2)$ convergence** of
`recSymmDiffOp f 3`. -/
theorem norm_recSymmDiffOp_three_sub_iteratedFDeriv_le [CompleteSpace F]
    {f : E → F} (hf : ContDiff ℝ 5 f) {M : ℝ} (hM : ∀ z, ‖iteratedFDeriv ℝ 5 f z‖ ≤ M)
    {ε₁ ε₂ ε₃ : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hε₃ : ε₃ ≠ 0) (v₁ v₂ v₃ u : E) :
    ‖recSymmDiffOp f 3 ![ε₁, ε₂, ε₃] ![v₁, v₂, v₃] u -
        iteratedFDeriv ℝ 3 f u ![v₁, v₂, v₃]‖ ≤
      (1 / 6 : ℝ) * M * (‖v₁‖ * ‖v₂‖ * ‖v₃‖) *
        ((ε₁ * ‖v₁‖) ^ 2 + (ε₂ * ‖v₂‖) ^ 2 + (ε₃ * ‖v₃‖) ^ 2) := by
  have h3 := norm_recSymmDiffOp_sub_iteratedFDeriv_le (n := 3) hf hM
    (ε := ![ε₁, ε₂, ε₃]) (Fin.forall_fin_succ.mpr ⟨hε₁, Fin.forall_fin_two.mpr ⟨hε₂, hε₃⟩⟩)
    ![v₁, v₂, v₃] u
  simpa [Fin.prod_univ_three, Fin.sum_univ_three, mul_assoc, add_assoc] using h3

end IntegralAndConvergence

end ContDiff
