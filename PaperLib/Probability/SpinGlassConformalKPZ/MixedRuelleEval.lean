module

public import PaperLib.Probability.SpinGlassConformalKPZ.MixedDyadicBridge

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Mixed $p$-Spin Ruelle Tree Cavity Polynomial Evaluation

Proves `ruelle_tree_mixed_cavity_poly_bound`, bounding the error between the finite-branching
Ruelle tree cavity expectation and its finite-degree polynomial approximation in terms of
`mixedCovDerivMat` and `mixedCovThetaMat`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal Matrix Polynomial

namespace ProbabilityTheory

section MixedRuellePolyEval

private lemma sum_ite_f_sub_eq {k : ℕ} (f : Fin (k + 1) → ℝ) (t : Fin (k + 1)) :
    (∑ s : Fin k, if (s : ℕ) < (t : ℕ) then f s.succ - f s.castSucc else 0) =
      f t - f 0 := by
  induction t using Fin.induction with
  | zero => simp
  | succ t' ih =>
    have hsplit (s : Fin k) :
        (if (s : ℕ) < (t'.succ : ℕ) then f s.succ - f s.castSucc else 0) =
          (if (s : ℕ) < (t'.castSucc : ℕ) then f s.succ - f s.castSucc else 0) +
            if s = t' then f s.succ - f s.castSucc else 0 := by
      by_cases hlt : (s : ℕ) < (t' : ℕ)
      · have hne : s ≠ t' := fun h ↦ by subst h; omega
        simp [Fin.val_succ, Fin.val_castSucc, hlt, hne, show (s : ℕ) < (t' : ℕ) + 1 by omega]
      · by_cases heq : s = t'
        · subst heq; simp [Fin.val_succ, Fin.val_castSucc]
        · have hnot : ¬ (s : ℕ) < (t' : ℕ) + 1 := by
            have : (s : ℕ) ≠ (t' : ℕ) := fun h ↦ heq (Fin.ext h)
            omega
          simp [Fin.val_succ, Fin.val_castSucc, hlt, heq, hnot]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih]
    ring

private lemma measurableSet_ruelleWeightGood' :
    ∀ {k : ℕ} (B : Fin k → ℕ),
      MeasurableSet {ωW : RuelleWeightState k B | RuelleWeightGood ωW}
  | 0, _ => by simp [RuelleWeightGood]
  | _ + 1, B => by
    have heq : {ωW : RuelleWeightState (_ + 1) B | RuelleWeightGood ωW} =
        ⋂ i : Fin (B 0),
          ((fun x : ℝ × RuelleWeightState _ (B ∘ Fin.succ) ↦ x.1) ∘ Function.eval i ⁻¹'
            Set.Ioo (0 : ℝ) 1) ∩
          ((fun x : ℝ × RuelleWeightState _ (B ∘ Fin.succ) ↦ x.2) ∘ Function.eval i ⁻¹'
            {ωW' | RuelleWeightGood ωW'}) := by
      ext ωW
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
        Set.mem_preimage, Function.comp_apply]
      exact Iff.rfl
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_Ioo.preimage (measurable_fst.comp (measurable_pi_apply i))
    · exact (measurableSet_ruelleWeightGood' (B ∘ Fin.succ)).preimage
        (measurable_snd.comp (measurable_pi_apply i))

private lemma polynomial_eval_eq_zero_add' {P : ℝ[X]} (x : ℝ) :
    P.eval x = P.eval 0 + ∑ r ∈ Finset.Ico 1 (P.natDegree + 1), P.coeff r * x ^ r := by
  rw [Polynomial.eval_eq_sum_range, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ P.natDegree), pow_zero, mul_one,
    Polynomial.coeff_zero_eq_eval_zero]

/-- Bounds the difference between the Ruelle-tree cavity expectation and its polynomial
approximation using `mixedCovDerivMat` and `mixedCovThetaMat`. -/
lemma ruelle_tree_mixed_cavity_poly_bound {k : ℕ} (hk : 1 ≤ k) (M : ℕ) (β : ℕ → ℝ)
    (h : ℝ) {m : Fin k → ℝ} (_hm : StrictRuelleWeights m) {B : Fin k → ℕ}
    (hB : PosBranching B) {L : ℝ} (hL : 0 ≤ L) {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ u ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval u - Real.log u| < εz)
    (hPy : ∀ u ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval u - Real.log u| < εy) :
    let q := unifGrid k
    let vZ := pSpinCovDeriv (pSpinTruncWeights M β) 1
    let vY := pSpinCovTheta (pSpinTruncWeights M β) 1
    let fz : ℝ → ℝ := fun z ↦ 2 * Real.cosh (satL L z + h)
    let fy : ℝ → ℝ := fun y ↦ Real.exp (satL L y)
    let ruelleVal : ℝ := ∫ ω : RuelleState k B,
      ((Real.log (ruelleTreeZ m (mixedInc M β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
          Real.log (ruelleTreeZ m (mixedInc M β q) B (fun _ ↦ 1) h ω)) -
        (Real.log (ruelleTreeZ m (mixedRadInc M β q) B Real.exp 0 ω) -
          Real.log (ruelleTreeZ m (mixedRadInc M β q) B (fun _ ↦ 1) 0 ω)))
      ∂ruelleMeasure k B
    let ruellePoly : ℝ :=
      (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
        ∑ d : Fin r → Fin r → Fin (k + 1),
          (∫ ωW : RuelleWeightState k B,
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r
            ∂ruelleWeightMeasure k B) *
          gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) -
      (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
        ∑ d : Fin r → Fin r → Fin (k + 1),
          (∫ ωW : RuelleWeightState k B,
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r
            ∂ruelleWeightMeasure k B) *
          gaussProdExpect fy r (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))))
    |ruellePoly - ruelleVal| ≤
      εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
        8 * Real.exp (-L / 2 + 9 / 2 * vY) := by
  classical
  dsimp only
  let q := unifGrid k
  have hq : Monotone q := monotone_unifGrid k
  have hq0 : q 0 = 0 := unifGrid_zero k
  have hq1 : q (Fin.last k) = 1 := unifGrid_last hk
  let vZ := pSpinCovDeriv (pSpinTruncWeights M β) 1
  let vY := pSpinCovTheta (pSpinTruncWeights M β) 1
  have hvZ0 : 0 ≤ vZ := by
    dsimp only [vZ]
    rw [pSpinCovDeriv_trunc_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hvY0 : 0 ≤ vY := by
    dsimp only [vY]
    rw [pSpinCovTheta_trunc_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  let S := RuelleLeaf k B
  obtain ⟨α₀⟩ := nonempty_ruelleLeaf hB
  let μW := ruelleWeightMeasure k B
  let μG := ruelleGaussMeasure k B
  let fz : ℝ → ℝ := fun z ↦ 2 * Real.cosh (satL L z + h)
  let fy : ℝ → ℝ := fun y ↦ Real.exp (satL L y)
  have hfz : Continuous fz := by fun_prop
  have hfy : Continuous fy := by fun_prop
  have hfz_bdd : ∀ z, |fz z| ≤ 2 * Real.cosh (L + |h|) := fun z ↦ by
    have hm' := two_cosh_satL_mem_Icc hL h z
    rw [abs_of_nonneg (by linarith [hm'.1])]
    exact hm'.2
  have hfy_bdd : ∀ y, |fy y| ≤ Real.exp L := fun y ↦ by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_satL_mem_Icc hL y).2
  let w : RuelleWeightState k B → S → ℝ := fun ωW α ↦
    if RuelleWeightGood ωW then leafWeight m B ωW α / ruelleTotalZ m B ωW
    else (Fintype.card S : ℝ)⁻¹
  have hw_nn (ωW : RuelleWeightState k B) (α : S) : 0 ≤ w ωW α := by
    dsimp only [w]
    split_ifs with hg
    · exact div_nonneg (leafWeight_pos_of_good m B hB hg α).le
        (ruelleTotalZ_pos_of_good m B hB hg).le
    · positivity
  have hw_sum (ωW : RuelleWeightState k B) : ∑ α : S, w ωW α = 1 := by
    dsimp only [w]
    split_ifs with hg
    · rw [← Finset.sum_div,
        show ∑ α : S, leafWeight m B ωW α = ruelleTotalZ m B ωW from rfl,
        div_self (ruelleTotalZ_pos_of_good m B hB hg).ne']
    · have hcard : (Fintype.card S : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨α₀⟩)
      simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  have hw_meas (α : S) : Measurable (fun ωW : RuelleWeightState k B ↦ w ωW α) :=
    Measurable.ite (measurableSet_ruelleWeightGood' B)
      ((measurable_leafWeight m B α).div (measurable_ruelleTotalZ m B)) measurable_const
  let Z : RuelleGaussState k B → S → ℝ := fun ωG α ↦ leafField (mixedInc M β q) ωG α
  let Y : RuelleGaussState k B → S → ℝ := fun ωG α ↦ leafField (mixedRadInc M β q) ωG α
  have hZm (α : S) : Measurable (fun ωG ↦ Z ωG α) := measurable_leafField _ _ _
  have hYm (α : S) : Measurable (fun ωG ↦ Y ωG α) := measurable_leafField _ _ _
  have hZ_law : HasGaussianLaw (fun ωG ↦ Z ωG) μG := hasGaussianLaw_leafField _ _
  have hY_law : HasGaussianLaw (fun ωG ↦ Y ωG) μG := hasGaussianLaw_leafField _ _
  have hEZ (α : S) : ∫ ωG, Z ωG α ∂μG = 0 := integral_leafField _ _
  have hEY (α : S) : ∫ ωG, Y ωG α ∂μG = 0 := integral_leafField _ _
  have hcovZ (α₁ α₂ : S) :
      cov[fun ωG ↦ Z ωG α₁, fun ωG ↦ Z ωG α₂; μG] =
        pSpinCovDeriv (pSpinTruncWeights M β) (q (meetDepth α₁ α₂)) := by
    rw [covariance_leafField]
    have hterm (s : Fin k) :
        (if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then
            mixedInc M β q s * mixedInc M β q s else 0) =
          if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then
            pSpinCovDeriv (pSpinTruncWeights M β) (q s.succ) -
              pSpinCovDeriv (pSpinTruncWeights M β) (q s.castSucc) else 0 := by
      split_ifs
      · rw [mixedInc_def]
        have hnn : 0 ≤ pSpinCovDeriv (pSpinTruncWeights M β) (q s.succ) -
            pSpinCovDeriv (pSpinTruncWeights M β) (q s.castSucc) := by
          rw [pSpinCovDeriv_trunc_eq_sum, pSpinCovDeriv_trunc_eq_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_nonneg fun k' _ ↦ ?_
          rw [← mul_sub]
          refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
          exact pow_le_pow_left₀ ((le_of_eq hq0.symm).trans (hq (Fin.zero_le _)))
            (hq (Fin.castSucc_le_succ s)) _
        exact Real.mul_self_sqrt hnn
      · rfl
    simp_rw [hterm, sum_ite_f_sub_eq (fun r ↦ pSpinCovDeriv (pSpinTruncWeights M β) (q r))]
    rw [hq0, pSpinCovDeriv_trunc_eq_sum]
    simp
  have hcovY (α₁ α₂ : S) :
      cov[fun ωG ↦ Y ωG α₁, fun ωG ↦ Y ωG α₂; μG] =
        pSpinCovTheta (pSpinTruncWeights M β) (q (meetDepth α₁ α₂)) := by
    rw [covariance_leafField]
    have hterm (s : Fin k) :
        (if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then
            mixedRadInc M β q s * mixedRadInc M β q s else 0) =
          if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then
            pSpinCovTheta (pSpinTruncWeights M β) (q s.succ) -
              pSpinCovTheta (pSpinTruncWeights M β) (q s.castSucc) else 0 := by
      split_ifs
      · rw [mixedRadInc_def]
        have hnn : 0 ≤ pSpinCovTheta (pSpinTruncWeights M β) (q s.succ) -
            pSpinCovTheta (pSpinTruncWeights M β) (q s.castSucc) := by
          rw [pSpinCovTheta_trunc_eq_sum, pSpinCovTheta_trunc_eq_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_nonneg fun k' _ ↦ ?_
          rw [← mul_sub]
          refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
          exact pow_le_pow_left₀ ((le_of_eq hq0.symm).trans (hq (Fin.zero_le _)))
            (hq (Fin.castSucc_le_succ s)) _
        exact Real.mul_self_sqrt hnn
      · rfl
    simp_rw [hterm, sum_ite_f_sub_eq (fun r ↦ pSpinCovTheta (pSpinTruncWeights M β) (q r))]
    rw [hq0, pSpinCovTheta_trunc_eq_sum]
    simp
  have hvZ_law (α : S) : μG.map (fun ωG ↦ Z ωG α) = gaussianReal 0 vZ.toNNReal := by
    have hlaw := (hZ_law.eval α).map_eq_gaussianReal
    have hvar : Var[fun ωG ↦ Z ωG α; μG] = vZ := by
      rw [← covariance_self (hZ_law.eval α).aemeasurable, hcovZ α α, meetDepth_self, hq1]
    simpa [Z, hEZ α, hvar] using hlaw
  have hvY_law (α : S) : μG.map (fun ωG ↦ Y ωG α) = gaussianReal 0 vY.toNNReal := by
    have hlaw := (hY_law.eval α).map_eq_gaussianReal
    have hvar : Var[fun ωG ↦ Y ωG α; μG] = vY := by
      rw [← covariance_self (hY_law.eval α).aemeasurable, hcovY α α, meetDepth_self, hq1]
    simpa [Y, hEY α, hvar] using hlaw
  let cavFn : RuelleWeightState k B → ℝ := fun ωW ↦
    (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG) -
    (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)
  let polyFn : RuelleWeightState k B → ℝ := fun ωW ↦
    (∫ ωG, Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
    (∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)
  have hrhs_eq :
      (∫ ω : RuelleState k B,
          ((Real.log (ruelleTreeZ m (mixedInc M β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (mixedInc M β q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (mixedRadInc M β q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (mixedRadInc M β q) B (fun _ ↦ 1) 0 ω)))
        ∂ruelleMeasure k B) = ∫ ωW, cavFn ωW ∂μW := by
    let F_split : RuelleWeightState k B × RuelleGaussState k B → ℝ := fun p ↦
      (Real.log (∑ α : S, leafWeight m B p.1 α * (2 * Real.cosh (h + Z p.2 α))) -
          Real.log (ruelleTotalZ m B p.1)) -
        (Real.log (∑ α : S, leafWeight m B p.1 α * Real.exp (Y p.2 α)) -
          Real.log (ruelleTotalZ m B p.1))
    have hsplit_eq :
        (fun ω : RuelleState k B ↦
          ((Real.log (ruelleTreeZ m (mixedInc M β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (mixedInc M β q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (mixedRadInc M β q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (mixedRadInc M β q) B (fun _ ↦ 1) 0 ω)))) =
          F_split ∘ ruelleStateSplit k B := by
      ext ω
      simp only [Function.comp_apply, F_split, ruelleTreeZ_eq_sum_leafWeight, Z, Y,
        add_comm h, zero_add, mul_one]
      rfl
    have hint_orig : Integrable (F_split ∘ ruelleStateSplit k B) (ruelleMeasure k B) := by
      rw [← hsplit_eq]
      exact ((integrable_log_ruelleTreeZ m (mixedInc M β q) B admissibleLeaf_two_cosh hB h).sub
          (integrable_log_ruelleTreeZ m (mixedInc M β q) B admissibleLeaf_one hB h)).sub
        ((integrable_log_ruelleTreeZ m (mixedRadInc M β q) B admissibleLeaf_exp hB 0).sub
          (integrable_log_ruelleTreeZ m (mixedRadInc M β q) B admissibleLeaf_one hB 0))
    have hint_prod : Integrable F_split (μW.prod μG) :=
      ((measurePreserving_ruelleStateSplit k B).integrable_comp_emb
        (ruelleStateSplit k B).measurableEmbedding).mp hint_orig
    have hmp_int :
        ∫ ω : RuelleState k B, F_split (ruelleStateSplit k B ω) ∂ruelleMeasure k B =
          ∫ p : RuelleWeightState k B × RuelleGaussState k B, F_split p ∂(μW.prod μG) := by
      have hmeas :
          AEStronglyMeasurable F_split ((ruelleMeasure k B).map (ruelleStateSplit k B)) :=
        hint_prod.aestronglyMeasurable.mono_measure
          (measurePreserving_ruelleStateSplit k B).map_eq.le
      rw [← integral_map (ruelleStateSplit k B).measurable.aemeasurable hmeas,
        (measurePreserving_ruelleStateSplit k B).map_eq]
    rw [hsplit_eq]
    change (∫ ω, F_split (ruelleStateSplit k B ω) ∂ruelleMeasure k B) = _
    rw [hmp_int, integral_prod _ hint_prod]
    refine integral_congr_ae ?_
    filter_upwards [ae_ruelleWeightGood B] with ωW hg
    have hz_pos : 0 < ruelleTotalZ m B ωW := ruelleTotalZ_pos_of_good m B hB hg
    have hw_eq (α : S) : w ωW α = leafWeight m B ωW α / ruelleTotalZ m B ωW := by simp [w, hg]
    have hZ_sum_pos (ωG : RuelleGaussState k B) :
        0 < ∑ α : S, leafWeight m B ωW α * (2 * Real.cosh (h + Z ωG α)) :=
      Finset.sum_pos (fun α _ ↦ mul_pos (leafWeight_pos_of_good m B hB hg α)
        (by linarith [Real.one_le_cosh (h + Z ωG α)])) ⟨α₀, Finset.mem_univ _⟩
    have hY_sum_pos (ωG : RuelleGaussState k B) :
        0 < ∑ α : S, leafWeight m B ωW α * Real.exp (Y ωG α) :=
      Finset.sum_pos (fun α _ ↦ mul_pos (leafWeight_pos_of_good m B hB hg α)
        (Real.exp_pos _)) ⟨α₀, Finset.mem_univ _⟩
    have hpt (ωG : RuelleGaussState k B) :
        F_split (ωW, ωG) =
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) -
            Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) := by
      dsimp only [F_split]
      have h1 : Real.log (∑ α : S, leafWeight m B ωW α * (2 * Real.cosh (h + Z ωG α))) -
          Real.log (ruelleTotalZ m B ωW) =
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) := by
        rw [← Real.log_div (hZ_sum_pos ωG).ne' hz_pos.ne', Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hw_eq α, add_comm h (Z ωG α), div_mul_eq_mul_div]
      have h2 : Real.log (∑ α : S, leafWeight m B ωW α * Real.exp (Y ωG α)) -
          Real.log (ruelleTotalZ m B ωW) =
          Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) := by
        rw [← Real.log_div (hY_sum_pos ωG).ne' hz_pos.ne', Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hw_eq α, div_mul_eq_mul_div]
      rw [h1, h2]
    simp_rw [hpt]
    exact integral_sub
      (integrable_log_sum_two_cosh (w ωW) (hw_nn ωW) (hw_sum ωW) h hZm hvZ_law)
      (integrable_log_sum_exp (w ωW) (hw_nn ωW) (hw_sum ωW) hYm hvY_law)
  have hpoly_eq :
      ((Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∫ ωW : RuelleWeightState k B,
              leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
            gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) -
        (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∫ ωW : RuelleWeightState k B,
              leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
            gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))))) =
        ∫ ωW, polyFn ωW ∂μW := by
    have hZ_pow (r : ℕ) (ωW : RuelleWeightState k B) :
        (∫ ωG, (∑ α : S, w ωW α * fz (Z ωG α)) ^ r ∂μG) =
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j))) := by
      have hgauss (τ : Fin r → S) :
          (∫ ωG, ∏ i : Fin r, fz (Z ωG (τ i)) ∂μG) =
            gaussProdExpect fz r
              (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (meetDepth (τ i) (τ j)))) := by
        have hX_gauss : HasGaussianLaw (fun ωG i ↦ Z ωG (τ i)) μG :=
          hasGaussianLaw_leafField (mixedInc M β q) τ
        have hX_cov (i j : Fin r) :
            cov[fun ωG ↦ Z ωG (τ i), fun ωG ↦ Z ωG (τ j); μG] =
              (mixedCovDerivMat M β
                (Matrix.of fun a b : Fin r ↦ q (meetDepth (τ a) (τ b)))) i j := by
          simpa [mixedCovDerivMat_apply] using hcovZ (τ i) (τ j)
        have hultra : IsUltrametricOn (Finset.univ : Finset (Fin r))
            (fun i j ↦ meetDepth (τ i) (τ j)) :=
          ⟨fun i _ j _ ↦ meetDepth_symm (τ i) (τ j), fun i _ ↦ meetDepth_self (τ i),
            fun i _ j _ l _ ↦ min_meetDepth_le (τ i) (τ j) (τ l)⟩
        have hpsd := posSemidef_mixedCovDerivMat M β
          (posSemidef_ultrametric_matrix hultra hq (by rw [hq0]))
        exact integral_prod_eq_gaussProdExpect hX_gauss (fun i ↦ hEZ (τ i)) hpsd hX_cov hfz
          (by positivity) hfz_bdd
      have hhint (τ : Fin r → S) :
          Integrable (fun ωG ↦ (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fz (Z ωG (τ i)))
            μG := by
        have hm' : Measurable (fun ωG ↦
            (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fz (Z ωG (τ i))) :=
          measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
            hfz.measurable.comp (hZm (τ i)))
        refine Integrable.of_bound hm'.aestronglyMeasurable
          ((∏ i : Fin r, w ωW (τ i)) * (2 * Real.cosh (L + |h|)) ^ r)
          (.of_forall fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i))]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i))
        rw [Finset.abs_prod]
        calc ∏ i : Fin r, |fz (Z ωG (τ i))|
            ≤ ∏ _i : Fin r, (2 * Real.cosh (L + |h|)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfz_bdd _
          _ = (2 * Real.cosh (L + |h|)) ^ r := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpow_eq : (fun ωG ↦ (∑ α : S, w ωW α * fz (Z ωG α)) ^ r) =
          fun ωG ↦ ∑ τ : Fin r → S, (∏ i : Fin r, w ωW (τ i)) *
            ∏ i : Fin r, fz (Z ωG (τ i)) := by
        ext ωG
        have hprod_eq : (∑ α : S, w ωW α * fz (Z ωG α)) ^ r =
            ∏ _i : Fin r, ∑ α : S, w ωW α * fz (Z ωG α) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod_eq, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.prod_mul_distrib]
      rw [hpow_eq, integral_finsetSum Finset.univ fun τ _ ↦ hhint τ]
      have heval_τ :
          (∑ τ : Fin r → S,
              ∫ ωG, (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fz (Z ωG (τ i)) ∂μG) =
            ∑ τ : Fin r → S, (∏ i : Fin r, w ωW (τ i)) *
              gaussProdExpect fz r
                (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (meetDepth (τ i) (τ j)))) := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [integral_const_mul, hgauss τ]
      rw [heval_τ]
      have hfiber (τ : Fin r → S) :
          (∏ i : Fin r, w ωW (τ i)) *
              gaussProdExpect fz r
                (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (meetDepth (τ i) (τ j)))) =
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
               else 0) *
                gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j))) := by
        let dτ : Fin r → Fin r → Fin (k + 1) := fun i j ↦ meetDepth (τ i) (τ j)
        rw [Finset.sum_eq_single dτ]
        · simp [dτ]
        · intro d _ hdne
          have hnot : ¬ ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j :=
            fun hc ↦ hdne (funext fun i ↦ funext fun j ↦ (hc i j).symm)
          simp [hnot]
        · intro hmem; exact absurd (Finset.mem_univ dτ) hmem
      simp_rw [hfiber]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_mul]
    have hY_pow (r : ℕ) (ωW : RuelleWeightState k B) :
        (∫ ωG, (∑ α : S, w ωW α * fy (Y ωG α)) ^ r ∂μG) =
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))) := by
      have hgauss (τ : Fin r → S) :
          (∫ ωG, ∏ i : Fin r, fy (Y ωG (τ i)) ∂μG) =
            gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (meetDepth (τ i) (τ j)))) := by
        have hX_gauss : HasGaussianLaw (fun ωG i ↦ Y ωG (τ i)) μG :=
          hasGaussianLaw_leafField (mixedRadInc M β q) τ
        have hX_cov (i j : Fin r) :
            cov[fun ωG ↦ Y ωG (τ i), fun ωG ↦ Y ωG (τ j); μG] =
              (mixedCovThetaMat M β (Matrix.of fun a b : Fin r ↦ q (meetDepth (τ a) (τ b))))
                i j := by
          simpa [mixedCovThetaMat_apply] using hcovY (τ i) (τ j)
        have hultra : IsUltrametricOn (Finset.univ : Finset (Fin r))
            (fun i j ↦ meetDepth (τ i) (τ j)) :=
          ⟨fun i _ j _ ↦ meetDepth_symm (τ i) (τ j), fun i _ ↦ meetDepth_self (τ i),
            fun i _ j _ l _ ↦ min_meetDepth_le (τ i) (τ j) (τ l)⟩
        have hpsd := posSemidef_mixedCovThetaMat M β
          (posSemidef_ultrametric_matrix hultra hq (by rw [hq0]))
        exact integral_prod_eq_gaussProdExpect hX_gauss (fun i ↦ hEY (τ i)) hpsd hX_cov hfy
          (Real.exp_pos _).le hfy_bdd
      have hhint (τ : Fin r → S) :
          Integrable (fun ωG ↦ (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fy (Y ωG (τ i)))
            μG := by
        have hm' : Measurable (fun ωG ↦
            (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fy (Y ωG (τ i))) :=
          measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
            hfy.measurable.comp (hYm (τ i)))
        refine Integrable.of_bound hm'.aestronglyMeasurable
          ((∏ i : Fin r, w ωW (τ i)) * (Real.exp L) ^ r)
          (.of_forall fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i))]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i))
        rw [Finset.abs_prod]
        calc ∏ i : Fin r, |fy (Y ωG (τ i))|
            ≤ ∏ _i : Fin r, Real.exp L :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfy_bdd _
          _ = (Real.exp L) ^ r := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpow_eq : (fun ωG ↦ (∑ α : S, w ωW α * fy (Y ωG α)) ^ r) =
          fun ωG ↦ ∑ τ : Fin r → S, (∏ i : Fin r, w ωW (τ i)) *
            ∏ i : Fin r, fy (Y ωG (τ i)) := by
        ext ωG
        have hprod_eq : (∑ α : S, w ωW α * fy (Y ωG α)) ^ r =
            ∏ _i : Fin r, ∑ α : S, w ωW α * fy (Y ωG α) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod_eq, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.prod_mul_distrib]
      rw [hpow_eq, integral_finsetSum Finset.univ fun τ _ ↦ hhint τ]
      have heval_τ :
          (∑ τ : Fin r → S,
              ∫ ωG, (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fy (Y ωG (τ i)) ∂μG) =
            ∑ τ : Fin r → S, (∏ i : Fin r, w ωW (τ i)) *
              gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (meetDepth (τ i) (τ j)))) := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [integral_const_mul, hgauss τ]
      rw [heval_τ]
      have hfiber (τ : Fin r → S) :
          (∏ i : Fin r, w ωW (τ i)) *
              gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (meetDepth (τ i) (τ j)))) =
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
               else 0) *
                gaussProdExpect fy r
                  (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))) := by
        let dτ : Fin r → Fin r → Fin (k + 1) := fun i j ↦ meetDepth (τ i) (τ j)
        rw [Finset.sum_eq_single dτ]
        · simp [dτ]
        · intro d _ hdne
          have hnot : ¬ ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j :=
            fun hc ↦ hdne (funext fun i ↦ funext fun j ↦ (hc i j).symm)
          simp [hnot]
        · intro hmem; exact absurd (Finset.mem_univ dτ) hmem
      simp_rw [hfiber]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_mul]
    have hblock_ae (r : ℕ) (d : Fin r → Fin r → Fin (k + 1)) :
        (fun ωW : RuelleWeightState k B ↦
          ∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
            else 0) =ᵐ[μW]
        fun ωW ↦ leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r := by
      filter_upwards [ae_ruelleWeightGood B] with ωW hg
      have hw_eq (α : S) : w ωW α = leafWeight m B ωW α / ruelleTotalZ m B ωW := by simp [w, hg]
      let eqv : (Fin r → S) ≃ (↥(Finset.univ : Finset (Fin r)) → S) :=
        ⟨fun τ i ↦ τ i.1, fun α i ↦ α ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let fτ : (Fin r → S) → ℝ := fun τ ↦
        if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
          ∏ i : Fin r, leafWeight m B ωW (τ i)
        else 0
      change (∑ τ : Fin r → S, if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
          ∏ i : Fin r, w ωW (τ i) else 0) =
        (∑ α : ↥(Finset.univ : Finset (Fin r)) → S,
          if ∀ u v : ↥(Finset.univ : Finset (Fin r)),
              meetDepth (α u) (α v) = d u.1 v.1 then
            ∏ u : ↥(Finset.univ : Finset (Fin r)), leafWeight m B ωW (α u) else 0) /
          (ruelleTotalZ m B ωW) ^ r
      rw [← Fintype.sum_equiv eqv fτ (fun α ↦
        if ∀ u v : ↥(Finset.univ : Finset (Fin r)), meetDepth (α u) (α v) = d u.1 v.1 then
          ∏ u : ↥(Finset.univ : Finset (Fin r)), leafWeight m B ωW (α u) else 0)
        (fun τ ↦ by
          have hcond :
              (∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j) ↔
                (∀ u v : ↥(Finset.univ : Finset (Fin r)),
                  meetDepth (eqv τ u) (eqv τ v) = d u.1 v.1) :=
            ⟨fun hc u v ↦ hc u.1 v.1,
              fun hc i j ↦ hc ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩⟩
          dsimp only [fτ]
          by_cases h1 : ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j
          · have h2 := hcond.mp h1
            simp only [eq_true h1, eq_true h2, ite_true]
            let eqvFin : Fin r ≃ ↥(Finset.univ : Finset (Fin r)) :=
              ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
            exact Fintype.prod_equiv eqvFin
              (fun i ↦ leafWeight m B ωW (τ i))
              (fun u ↦ leafWeight m B ωW (eqv τ u)) (fun _ ↦ rfl)
          · have h2 : ¬ ∀ u v : ↥(Finset.univ : Finset (Fin r)),
                meetDepth (eqv τ u) (eqv τ v) = d u.1 v.1 := fun h ↦ h1 (hcond.mpr h)
            simp only [eq_false h1, eq_false h2, ite_false]), Finset.sum_div]
      dsimp only [fτ]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      split_ifs
      · simp_rw [hw_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      · simp
    have hint_w_block (r : ℕ) (d : Fin r → Fin r → Fin (k + 1)) :
        Integrable (fun ωW : RuelleWeightState k B ↦
          ∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
            else 0) μW := by
      have hm_b : Measurable (fun ωW : RuelleWeightState k B ↦
          ∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
            else 0) := by
        refine Finset.measurable_sum Finset.univ fun τ _ ↦ ?_
        by_cases hcond : ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j
        · simp only [eq_true hcond, ite_true]
          exact Finset.measurable_prod Finset.univ fun i _ ↦ hw_meas (τ i)
        · simp only [eq_false hcond, ite_false]
          exact measurable_const
      refine Integrable.of_bound hm_b.aestronglyMeasurable 1 (.of_forall fun ωW ↦ ?_)
      have hnn : 0 ≤ ∑ τ : Fin r → S,
          if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
          else 0 :=
        Finset.sum_nonneg fun τ _ ↦ by
          split_ifs
          · exact Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i)
          · exact le_rfl
      have hle : (∑ τ : Fin r → S,
          if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
          else 0) ≤ 1 := by
        calc _ ≤ ∑ τ : Fin r → S, ∏ i : Fin r, w ωW (τ i) :=
              Finset.sum_le_sum fun τ _ ↦ by
                split_ifs
                · exact le_rfl
                · exact Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i)
          _ = (∑ α : S, w ωW α) ^ r := by
              have hpow : (∑ α : S, w ωW α) ^ r =
                  ∏ _i : Fin r, ∑ α : S, w ωW α := by simp
              rw [hpow, Fintype.prod_sum]
          _ = 1 := by rw [hw_sum ωW, one_pow]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
    have hpoly_pt (ωW : RuelleWeightState k B) :
        polyFn ωW =
          (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) -
          (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))) := by
      have hZ_pow_int (r : ℕ) :
          Integrable (fun ωG ↦ Pz.coeff r * (∑ α : S, w ωW α * fz (Z ωG α)) ^ r) μG := by
        have hm' :
            Measurable (fun ωG ↦ Pz.coeff r * (∑ α : S, w ωW α * fz (Z ωG α)) ^ r) :=
          measurable_const.mul ((Finset.measurable_sum Finset.univ fun α _ ↦
            measurable_const.mul (hfz.measurable.comp (hZm α))).pow_const r)
        refine Integrable.of_bound hm'.aestronglyMeasurable
          (|Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r) (.of_forall fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
        calc |∑ α : S, w ωW α * fz (Z ωG α)|
            ≤ ∑ α : S, w ωW α * (2 * Real.cosh (L + |h|)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn ωW α), abs_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hfz_bdd _)) (hw_nn ωW α))
          _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
      have hY_pow_int (r : ℕ) :
          Integrable (fun ωG ↦ Py.coeff r * (∑ α : S, w ωW α * fy (Y ωG α)) ^ r) μG := by
        have hm' :
            Measurable (fun ωG ↦ Py.coeff r * (∑ α : S, w ωW α * fy (Y ωG α)) ^ r) :=
          measurable_const.mul ((Finset.measurable_sum Finset.univ fun α _ ↦
            measurable_const.mul (hfy.measurable.comp (hYm α))).pow_const r)
        refine Integrable.of_bound hm'.aestronglyMeasurable
          (|Py.coeff r| * (Real.exp L) ^ r) (.of_forall fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
        calc |∑ α : S, w ωW α * fy (Y ωG α)|
            ≤ ∑ α : S, w ωW α * Real.exp L :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn ωW α), abs_of_nonneg (Real.exp_pos _).le]
                exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hfy_bdd _)) (hw_nn ωW α))
          _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
      have hZ_eval :
          (∫ ωG, Pz.eval (∑ α : S, w ωW α * fz (Z ωG α)) ∂μG) =
            Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
              ∑ d : Fin r → Fin r → Fin (k + 1),
                (∑ τ : Fin r → S,
                  if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
                    ∏ i : Fin r, w ωW (τ i)
                  else 0) *
                gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j))) := by
        have hpeq : (fun ωG ↦ Pz.eval (∑ α : S, w ωW α * fz (Z ωG α))) =
            fun ωG ↦ Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
              Pz.coeff r * (∑ α : S, w ωW α * fz (Z ωG α)) ^ r :=
          funext fun _ ↦ polynomial_eval_eq_zero_add' _
        rw [hpeq, integral_add (integrable_const (Pz.eval 0) (μ := μG))
            (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hZ_pow_int r),
          integral_const, Measure.real_def, (inferInstance : IsProbabilityMeasure μG).measure_univ,
          ENNReal.toReal_one, one_smul,
          integral_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hZ_pow_int r]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_const_mul, hZ_pow r ωW]
      have hY_eval :
          (∫ ωG, Py.eval (∑ α : S, w ωW α * fy (Y ωG α)) ∂μG) =
            Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
              ∑ d : Fin r → Fin r → Fin (k + 1),
                (∑ τ : Fin r → S,
                  if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
                    ∏ i : Fin r, w ωW (τ i)
                  else 0) *
                gaussProdExpect fy r
                  (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))) := by
        have hpeq : (fun ωG ↦ Py.eval (∑ α : S, w ωW α * fy (Y ωG α))) =
            fun ωG ↦ Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
              Py.coeff r * (∑ α : S, w ωW α * fy (Y ωG α)) ^ r :=
          funext fun _ ↦ polynomial_eval_eq_zero_add' _
        rw [hpeq, integral_add (integrable_const (Py.eval 0) (μ := μG))
            (integrable_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hY_pow_int r),
          integral_const, Measure.real_def, (inferInstance : IsProbabilityMeasure μG).measure_univ,
          ENNReal.toReal_one, one_smul,
          integral_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hY_pow_int r]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_const_mul, hY_pow r ωW]
      dsimp only [polyFn]
      rw [hZ_eval, hY_eval]
    have hZ_int :
        (∫ ωW, (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fz r
                (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) ∂μW) =
          Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∫ ωW, leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
              gaussProdExpect fz r
                (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j))) := by
      have hint_r (r : ℕ) : Integrable (fun ωW ↦ Pz.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fz r
              (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) μW :=
        (integrable_finsetSum Finset.univ fun d _ ↦
          (hint_w_block r d).mul_const _).const_mul _
      rw [integral_add (integrable_const (Pz.eval 0) (μ := μW))
          (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_r r),
        integral_const, Measure.real_def, (instIsProbRuelleWeight k B).measure_univ,
        ENNReal.toReal_one, one_smul,
        integral_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_r r]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun d _ ↦
        (hint_w_block r d).mul_const _]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [integral_mul_const, integral_congr_ae (hblock_ae r d)]
    have hY_int :
        (∫ ωW, (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))) ∂μW) =
          Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∫ ωW, leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
              gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))) := by
      have hint_r (r : ℕ) : Integrable (fun ωW ↦ Py.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))) μW :=
        (integrable_finsetSum Finset.univ fun d _ ↦
          (hint_w_block r d).mul_const _).const_mul _
      rw [integral_add (integrable_const (Py.eval 0) (μ := μW))
          (integrable_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_r r),
        integral_const, Measure.real_def, (instIsProbRuelleWeight k B).measure_univ,
        ENNReal.toReal_one, one_smul,
        integral_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_r r]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun d _ ↦
        (hint_w_block r d).mul_const _]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [integral_mul_const, integral_congr_ae (hblock_ae r d)]
    have hint_Z_tot : Integrable (fun ωW ↦ Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
        Pz.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
          (∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
              ∏ i : Fin r, w ωW (τ i) else 0) *
          gaussProdExpect fz r
            (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) μW :=
      (integrable_const _).add (integrable_finsetSum _ fun r _ ↦
        (integrable_finsetSum _ fun d _ ↦ (hint_w_block r d).mul_const _).const_mul _)
    have hint_Y_tot : Integrable (fun ωW ↦ Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
        Py.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
          (∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
              ∏ i : Fin r, w ωW (τ i) else 0) *
          gaussProdExpect fy r
            (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))) μW :=
      (integrable_const _).add (integrable_finsetSum _ fun r _ ↦
        (integrable_finsetSum _ fun d _ ↦ (hint_w_block r d).mul_const _).const_mul _)
    simp_rw [hpoly_pt]
    rw [integral_sub hint_Z_tot hint_Y_tot, hZ_int, hY_int]
  have hpoly_int : Integrable polyFn μW := by
    have hm_pz : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Pz.eval (∑ α : S, w p.1 α * (2 * Real.cosh (satL L (Z p.2 α) + h)))) :=
      Pz.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul (measurable_const.mul
          (Real.continuous_cosh.measurable.comp
            (((continuous_satL L).measurable.comp ((hZm α).comp measurable_snd)).add
              measurable_const))))
    have hm_py : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Py.eval (∑ α : S, w p.1 α * Real.exp (satL L (Y p.2 α)))) :=
      Py.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul (Real.continuous_exp.measurable.comp
          ((continuous_satL L).measurable.comp ((hYm α).comp measurable_snd))))
    have hint_pz : Integrable (fun ωW ↦ ∫ ωG,
        Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) μW := by
      let Mpz : ℝ := ∑ r ∈ Finset.range (Pz.natDegree + 1),
        |Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Pz.eval (∑ α : S, w p.1 α * (2 * Real.cosh (satL L (Z p.2 α) + h))))
          (μW.prod μG) := by
        refine Integrable.of_bound hm_pz.aestronglyMeasurable Mpz (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ r) (abs_nonneg _)
        calc |∑ α : S, w p.1 α * (2 * Real.cosh (satL L (Z p.2 α) + h))|
            ≤ ∑ α : S, w p.1 α * (2 * Real.cosh (L + |h|)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn p.1 α), abs_of_pos (by positivity)]
                exact mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h _).2 (hw_nn p.1 α))
          _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
      exact hp_int.integral_prod_left
    have hint_py : Integrable (fun ωW ↦ ∫ ωG,
        Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) μW := by
      let Mpy : ℝ := ∑ r ∈ Finset.range (Py.natDegree + 1), |Py.coeff r| * (Real.exp L) ^ r
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Py.eval (∑ α : S, w p.1 α * Real.exp (satL L (Y p.2 α)))) (μW.prod μG) := by
        refine Integrable.of_bound hm_py.aestronglyMeasurable Mpy (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ r) (abs_nonneg _)
        calc |∑ α : S, w p.1 α * Real.exp (satL L (Y p.2 α))|
            ≤ ∑ α : S, w p.1 α * Real.exp L :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn p.1 α), abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL _).2 (hw_nn p.1 α))
          _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
      exact hp_int.integral_prod_left
    exact hint_pz.sub hint_py
  have hcav_int : Integrable cavFn μW := by
    have hm_cz : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Real.log (∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)))) :=
      Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul (measurable_const.mul
          (Real.continuous_cosh.measurable.comp
            (((hZm α).comp measurable_snd).add measurable_const))))
    have hm_cy : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Real.log (∑ α : S, w p.1 α * Real.exp (Y p.2 α))) :=
      Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul
          (Real.continuous_exp.measurable.comp ((hYm α).comp measurable_snd)))
    have hint_z_abs (α : S) : Integrable (fun ωG ↦ |Z ωG α|) μG :=
      ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
        ⟨hZm α, hvZ_law α⟩).integrable one_le_two
    have hint_y_abs (α : S) : Integrable (fun ωG ↦ |Y ωG α|) μG :=
      ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
        ⟨hYm α, hvY_law α⟩).integrable one_le_two
    have hint_cz : Integrable (fun ωW ↦ ∫ ωG,
        Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG) μW := by
      have hdom : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Real.log 2 + |h| + ∑ α : S, |Z p.2 α|) (μW.prod μG) :=
        ((integrable_const _).add (integrable_const _)).add
          (integrable_finsetSum Finset.univ fun α _ ↦ (hint_z_abs α).comp_snd μW)
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Real.log (∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)))) (μW.prod μG) := by
        refine hdom.mono' hm_cz.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        have hlo : 2 ≤ ∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)) := by
          calc (2 : ℝ) = ∑ α : S, w p.1 α * 2 := by
                rw [← Finset.sum_mul, hw_sum p.1, one_mul]
            _ ≤ _ := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
                (by linarith [Real.one_le_cosh (Z p.2 α + h)]) (hw_nn p.1 α)
        have hhi : ∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)) ≤
            2 * Real.exp (|h| + ∑ α' : S, |Z p.2 α'|) := by
          calc _ ≤ ∑ α : S, w p.1 α * (2 * Real.exp (|h| + ∑ α' : S, |Z p.2 α'|)) := by
                refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn p.1 α)
                have hc : Real.cosh (Z p.2 α + h) ≤ Real.exp |Z p.2 α + h| := by
                  rw [Real.cosh_eq]
                  linarith [Real.exp_le_exp.mpr (le_abs_self (Z p.2 α + h)),
                    Real.exp_le_exp.mpr (neg_le_abs (Z p.2 α + h))]
                have habs : |Z p.2 α + h| ≤ |h| + ∑ α' : S, |Z p.2 α'| :=
                  (abs_add_le _ _).trans (by
                    rw [add_comm |h|]
                    exact add_le_add (Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Z p.2 α'))
                      (Finset.mem_univ α)) le_rfl)
                exact mul_le_mul_of_nonneg_left (hc.trans (Real.exp_le_exp.mpr habs)) zero_le_two
            _ = 2 * Real.exp (|h| + ∑ α' : S, |Z p.2 α'|) := by
                rw [← Finset.sum_mul, hw_sum p.1, one_mul]
        rw [Real.norm_eq_abs, abs_le]
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hsum_nn : 0 ≤ ∑ α' : S, |Z p.2 α'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        constructor
        · linarith [Real.log_le_log zero_lt_two hlo, abs_nonneg h]
        · have h1 := Real.log_le_log (by linarith) hhi
          rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp] at h1
          linarith
      exact hp_int.integral_prod_left
    have hint_cy : Integrable (fun ωW ↦ ∫ ωG,
        Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG) μW := by
      have hdom : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          ∑ α : S, |Y p.2 α|) (μW.prod μG) :=
        integrable_finsetSum Finset.univ fun α _ ↦ (hint_y_abs α).comp_snd μW
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Real.log (∑ α : S, w p.1 α * Real.exp (Y p.2 α))) (μW.prod μG) := by
        refine hdom.mono' hm_cy.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        have hlo :
            Real.exp (-∑ α' : S, |Y p.2 α'|) ≤
              ∑ α : S, w p.1 α * Real.exp (Y p.2 α) := by
          calc Real.exp (-∑ α' : S, |Y p.2 α'|)
              = ∑ α : S, w p.1 α * Real.exp (-∑ α' : S, |Y p.2 α'|) := by
                rw [← Finset.sum_mul, hw_sum p.1, one_mul]
            _ ≤ _ := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by
                  linarith [neg_abs_le (Y p.2 α),
                    Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Y p.2 α'))
                      (Finset.mem_univ α)]))
                (hw_nn p.1 α)
        have hhi :
            ∑ α : S, w p.1 α * Real.exp (Y p.2 α) ≤ Real.exp (∑ α' : S, |Y p.2 α'|) := by
          calc _ ≤ ∑ α : S, w p.1 α * Real.exp (∑ α' : S, |Y p.2 α'|) :=
                Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr ((le_abs_self (Y p.2 α)).trans
                    (Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Y p.2 α'))
                      (Finset.mem_univ α))))
                  (hw_nn p.1 α)
            _ = Real.exp (∑ α' : S, |Y p.2 α'|) := by
                rw [← Finset.sum_mul, hw_sum p.1, one_mul]
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have h1 := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at h1
        · have h1 := Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi; rwa [Real.log_exp] at h1
      exact hp_int.integral_prod_left
    exact hint_cz.sub hint_cy
  have hpt (ωW : RuelleWeightState k B) :
      |polyFn ωW - cavFn ωW| ≤
        εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
          8 * Real.exp (-L / 2 + 9 / 2 * vY) := by
    have hz_sat := abs_integral_log_sum_two_cosh_sub_satL (w ωW) (hw_nn ωW) (hw_sum ωW) h hL
      (fun _ ↦ le_rfl) hvZ0 hZm hvZ_law
    have hy_sat := abs_integral_log_sum_exp_sub_satL (w ωW) (hw_nn ωW) (hw_sum ωW) hL
      (fun _ ↦ le_rfl) hvY0 hYm hvY_law
    have hargZ_mem (ωG : RuelleGaussState k B) :
        ∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)) ∈
          Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)) :=
      ⟨by calc (2 : ℝ) = ∑ α : S, w ωW α * 2 := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h _).1 (hw_nn ωW α),
       by calc _ ≤ ∑ α : S, w ωW α * (2 * Real.cosh (L + |h|)) :=
              Finset.sum_le_sum fun α _ ↦
                mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h _).2 (hw_nn ωW α)
          _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]⟩
    have hargY_mem (ωG : RuelleGaussState k B) :
        ∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)) ∈
          Set.Icc (Real.exp (-L)) (Real.exp L) :=
      ⟨by calc Real.exp (-L) = ∑ α : S, w ωW α * Real.exp (-L) := by
                rw [← Finset.sum_mul, hw_sum ωW, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL _).1 (hw_nn ωW α),
       by calc _ ≤ ∑ α : S, w ωW α * Real.exp L := Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL _).2 (hw_nn ωW α)
          _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]⟩
    have hlog_cosh_nn : 0 ≤ Real.log (2 * Real.cosh (L + |h|)) :=
      Real.log_nonneg (by linarith [Real.one_le_cosh (L + |h|)])
    have hz_poly :
        |(∫ ωG,
            Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG,
            Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG)| ≤
          εz := by
      have hm1 : Measurable (fun ωG ↦
          Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) :=
        Pz.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
            (((continuous_satL L).measurable.comp (hZm α)).add measurable_const))))
      have hm2 : Measurable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
            (((continuous_satL L).measurable.comp (hZm α)).add measurable_const))))
      have hint2 : Integrable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) μG := by
        refine Integrable.of_bound hm2.aestronglyMeasurable
          (Real.log (2 * Real.cosh (L + |h|))) (.of_forall fun ωG ↦ ?_)
        have hm' := hargZ_mem ωG
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [Real.log_le_log two_pos hm'.1,
            Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
          Real.log_le_log (by linarith [hm'.1]) hm'.2⟩
      have hint1 : Integrable (fun ωG ↦
          Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) μG := by
        refine Integrable.of_bound hm1.aestronglyMeasurable
          (Real.log (2 * Real.cosh (L + |h|)) + |εz|) (.of_forall fun ωG ↦ ?_)
        have hm' := hargZ_mem ωG
        have hlog_bnd :
            |Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))| ≤
            Real.log (2 * Real.cosh (L + |h|)) :=
          abs_le.mpr ⟨by linarith [Real.log_le_log two_pos hm'.1,
              Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
            Real.log_le_log (by linarith [hm'.1]) hm'.2⟩
        rw [Real.norm_eq_abs]
        have hlt := (hPz _ hm').le
        linarith [abs_sub_abs_le_abs_sub
          (Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))))
          (Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))),
          le_abs_self εz]
      rw [← integral_sub hint1 hint2]
      calc |∫ ωG, (Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) -
              Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) ∂μG|
          ≤ ∫ ωG, |Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) -
              Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))|
                ∂μG := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ωG ↦
              Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) -
                Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))))
        _ ≤ ∫ _ωG, εz ∂μG :=
            integral_mono (hint1.sub hint2).abs (integrable_const εz) fun ωG ↦
              (hPz _ (hargZ_mem ωG)).le
        _ = εz := by simp [Measure.real_def]
    have hy_poly :
        |(∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)| ≤
          εy := by
      have hm1 :
          Measurable (fun ωG ↦ Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) :=
        Py.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp
            ((continuous_satL L).measurable.comp (hYm α))))
      have hm2 : Measurable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp
            ((continuous_satL L).measurable.comp (hYm α))))
      have hint2 : Integrable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) μG := by
        refine Integrable.of_bound hm2.aestronglyMeasurable L (.of_forall fun ωG ↦ ?_)
        have hm' := hargY_mem ωG
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by have := Real.log_le_log (Real.exp_pos _) hm'.1; rwa [Real.log_exp] at this,
          by have := Real.log_le_log ((Real.exp_pos _).trans_le hm'.1) hm'.2
             rwa [Real.log_exp] at this⟩
      have hint1 : Integrable (fun ωG ↦
          Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) μG := by
        refine Integrable.of_bound hm1.aestronglyMeasurable (L + |εy|) (.of_forall fun ωG ↦ ?_)
        have hm' := hargY_mem ωG
        have hlog_bnd : |Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))| ≤ L :=
          abs_le.mpr
            ⟨by have := Real.log_le_log (Real.exp_pos _) hm'.1; rwa [Real.log_exp] at this,
             by have := Real.log_le_log ((Real.exp_pos _).trans_le hm'.1) hm'.2
                rwa [Real.log_exp] at this⟩
        rw [Real.norm_eq_abs]
        have hlt := (hPy _ hm').le
        linarith [abs_sub_abs_le_abs_sub
          (Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))))
          (Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))), le_abs_self εy]
      rw [← integral_sub hint1 hint2]
      calc |∫ ωG, (Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) -
              Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) ∂μG|
          ≤ ∫ ωG, |Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) -
              Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))| ∂μG := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ωG ↦
              Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) -
                Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))))
        _ ≤ ∫ _ωG, εy ∂μG :=
            integral_mono (hint1.sub hint2).abs (integrable_const εy) fun ωG ↦
              (hPy _ (hargY_mem ωG)).le
        _ = εy := by simp [Measure.real_def]
    dsimp only [polyFn, cavFn]
    have hZ_tot :
        |(∫ ωG,
            Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG)| ≤
          εz + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) := by
      have htri := abs_sub_le
        (∫ ωG, Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG)
      rw [abs_sub_comm
        (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG)] at hz_sat
      linarith
    have hY_tot :
        |(∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)| ≤
          εy + 8 * Real.exp (-L / 2 + 9 / 2 * vY) := by
      have htri := abs_sub_le
        (∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)
      rw [abs_sub_comm
        (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)] at hy_sat
      linarith
    have hsub_eq :
        ((∫ ωG,
            Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)) -
        ((∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)) =
        ((∫ ωG,
            Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG)) -
        ((∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)) := by ring
    rw [hsub_eq]
    exact (abs_sub _ _).trans (by linarith)
  rw [hpoly_eq, hrhs_eq, ← integral_sub hpoly_int hcav_int]
  calc |∫ ωW, (polyFn ωW - cavFn ωW) ∂μW|
      ≤ ∫ ωW, |polyFn ωW - cavFn ωW| ∂μW := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ωW ↦ polyFn ωW - cavFn ωW)
    _ ≤ ∫ _ωW, (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
          8 * Real.exp (-L / 2 + 9 / 2 * vY)) ∂μW :=
        integral_mono (hpoly_int.sub hcav_int).abs (integrable_const _) hpt
    _ = εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
          8 * Real.exp (-L / 2 + 9 / 2 * vY) := by simp [Measure.real_def]

end MixedRuellePolyEval

end ProbabilityTheory
