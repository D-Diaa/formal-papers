module

public import PaperLib.Probability.LinearQuadraticGaussian.TimeItoQuad

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed

/-!
# Backward Carathéodory Linear Lyapunov–Itô Matrix ODEs

This module establishes global existence, uniqueness, symmetry preservation, stochastic quadratic
representation, Loewner positivity, Loewner monotonicity, and exponential state-energy lower
bounds under standard Lean axioms for non-autonomous backward Carathéodory linear Lyapunov–Itô
matrix ODEs on `[a, b]`:
$$P(t) = F + \int_t^b \Bigl(Q(s) + A(s)^\top P(s) + P(s) A(s)
  + \sum_{k \in \iota} C_k(s)^\top P(s) C_k(s)\Bigr)\,ds.$$

## Main declarations

- `ProbabilityTheory.linearLyapItoRHS`, `ProbabilityTheory.linearLyapItoRHS_def`,
  `ProbabilityTheory.linearLyapItoRHS_apply`, `ProbabilityTheory.linearLyapItoRHS_transpose`
- `ProbabilityTheory.existsUnique_backward_linearLyapIto`
- `ProbabilityTheory.isSymm_of_backward_linearLyapIto`
- `ProbabilityTheory.dotProduct_mulVec_backward_linearLyapIto_eq`
- `ProbabilityTheory.posSemidef_of_backward_linearLyapIto`
- `ProbabilityTheory.loewner_mono_of_backward_linearLyapIto`
- `ProbabilityTheory.smul_one_le_of_backward_linearLyapIto`
- `ProbabilityTheory.exists_not_posSemidef_backward_linearLyapIto`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability ODE
open scoped NNReal ENNReal Topology Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### 1. Operator Definition and Carathéodory–Lipschitz Existence/Uniqueness -/

section LinearLyapIto

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- Linear backward Lyapunov–Itô matrix ODE operator
$$\mathcal{L}_{\mathrm{lyap}}(t, P) = Q(t) + A(t)^\top P + P A(t)
  + \sum_{k \in \iota} C_k(t)^\top P C_k(t).$$ -/
def linearLyapItoRHS (A : ℝ → Matrix n n ℝ) (C : ι → ℝ → Matrix n n ℝ)
    (Q : ℝ → Matrix n n ℝ) (t : ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Q t + (A t)ᵀ * P + P * A t + ∑ k : ι, (C k t)ᵀ * P * C k t

/-- Definitional unfolding of `ProbabilityTheory.linearLyapItoRHS`. -/
theorem linearLyapItoRHS_def (A : ℝ → Matrix n n ℝ) (C : ι → ℝ → Matrix n n ℝ)
    (Q : ℝ → Matrix n n ℝ) (t : ℝ) (P : Matrix n n ℝ) :
    linearLyapItoRHS A C Q t P =
      Q t + (A t)ᵀ * P + P * A t + ∑ k : ι, (C k t)ᵀ * P * C k t := rfl

/-- Entrywise evaluation of `ProbabilityTheory.linearLyapItoRHS`. -/
@[simp, grind =]
theorem linearLyapItoRHS_apply (A : ℝ → Matrix n n ℝ) (C : ι → ℝ → Matrix n n ℝ)
    (Q : ℝ → Matrix n n ℝ) (t : ℝ) (P : Matrix n n ℝ) (i j : n) :
    linearLyapItoRHS A C Q t P i j =
      (Q t + (A t)ᵀ * P + P * A t + ∑ k : ι, (C k t)ᵀ * P * C k t) i j := rfl

/-- Symmetry of `linearLyapItoRHS` under transposition when `Q` is symmetric. -/
theorem linearLyapItoRHS_transpose (A : ℝ → Matrix n n ℝ) (C : ι → ℝ → Matrix n n ℝ)
    {Q : ℝ → Matrix n n ℝ} {t : ℝ} (hQ : (Q t).IsSymm) (P : Matrix n n ℝ) :
    (linearLyapItoRHS A C Q t P)ᵀ = linearLyapItoRHS A C Q t Pᵀ := by
  simp only [linearLyapItoRHS, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_sum, hQ.eq, Matrix.mul_assoc]
  abel

end LinearLyapIto

section WellPosedness

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

private lemma linfty_opNorm_transpose_le (M : Matrix n n ℝ) :
    ‖Mᵀ‖ ≤ (Fintype.card n : ℝ) * ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hrow (i : n) : ∑ j : n, ‖Mᵀ i j‖₊ ≤ (Fintype.card n : ℝ≥0) * ‖M‖₊ := by
    calc ∑ j : n, ‖Mᵀ i j‖₊
        ≤ ∑ _j : n, ‖M‖₊ := Finset.sum_le_sum fun j _ ↦ by
            simpa only [Matrix.transpose_apply] using Matrix.nnNorm_apply_le_linfty_opNNNorm M j i
      _ = (Fintype.card n : ℝ≥0) * ‖M‖₊ := by simp
  exact_mod_cast (Finset.sup_le fun i _ ↦ hrow i)

omit [DecidableEq n] in
private lemma matrix_stronglyMeasurable_of_measurable {f : ℝ → Matrix n n ℝ}
    (hf : Measurable f) : StronglyMeasurable f := by
  classical
  have hsum : f = fun t ↦ ∑ i : n, ∑ j : n, f t i j • Matrix.single i j (1 : ℝ) := by
    ext t i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hsum]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  exact (hf.eval_matrix).stronglyMeasurable.smul_const (Matrix.single i j (1 : ℝ))

omit [DecidableEq n] in
private lemma measurable_linearLyapItoRHS {A : ℝ → Matrix n n ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {Q : ℝ → Matrix n n ℝ} (hA : Measurable A) (hC : ∀ k, Measurable (C k))
    (hQ : Measurable Q) (P : Matrix n n ℝ) :
    Measurable (fun t ↦ linearLyapItoRHS A C Q t P) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [linearLyapItoRHS, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sum_apply]
  refine (((hQ.eval_matrix).add
    (Finset.measurable_sum Finset.univ fun k _ ↦ (hA.eval_matrix).mul measurable_const)).add
    (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (hA.eval_matrix))).add ?_
  refine Finset.measurable_sum Finset.univ fun k _ ↦
    Finset.measurable_sum Finset.univ fun r _ ↦ ?_
  exact (Finset.measurable_sum Finset.univ fun s _ ↦
    ((hC k).eval_matrix).mul measurable_const).mul ((hC k).eval_matrix)

private lemma isCaratheodoryLipschitzOn_neg_linearLyapItoRHS
    {A : ℝ → Matrix n n ℝ} {C : ι → ℝ → Matrix n n ℝ} {Q : ℝ → Matrix n n ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hA_meas : Measurable A) (hC_meas : ∀ k, Measurable (C k)) (hQ_meas : Measurable Q)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b)) :
    ∃ K_const : ℝ, 0 ≤ K_const ∧
      IsCaratheodoryLipschitzOn (fun t P ↦ -linearLyapItoRHS A C Q t P) a b (fun _ ↦ K_const) := by
  let MA : ℝ := max 0 (sSup ((fun s ↦ ‖A s‖) '' Set.Icc a b))
  let MC (k : ι) : ℝ := max 0 (sSup ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
  let MQ : ℝ := max 0 (sSup ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
  have hA_le {s : ℝ} (hs : s ∈ Set.Icc a b) : ‖A s‖ ≤ MA :=
    (le_csSup hA_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  have hC_le {k : ι} {s : ℝ} (hs : s ∈ Set.Icc a b) : ‖C k s‖ ≤ MC k :=
    (le_csSup (hC_bdd k) ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  have hQ_le {s : ℝ} (hs : s ∈ Set.Icc a b) : ‖Q s‖ ≤ MQ :=
    (le_csSup hQ_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  let K_const : ℝ := (Fintype.card n : ℝ) * MA + MA +
    ∑ k : ι, (Fintype.card n : ℝ) * MC k * MC k
  have hMA_nn : 0 ≤ MA := le_max_left 0 _
  have hMC_nn (k : ι) : 0 ≤ MC k := le_max_left 0 _
  have hK_nn : 0 ≤ K_const := by positivity
  refine ⟨K_const, hK_nn, hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    .of_forall fun _ ↦ hK_nn, ?_, ?_, ?_⟩
  · intro P
    have hm : Measurable (fun t ↦ -linearLyapItoRHS A C Q t P) :=
      Matrix.measurable_iff.mpr fun i j ↦
        (measurable_linearLyapItoRHS hA_meas hC_meas hQ_meas P).eval_matrix.neg
    exact (matrix_stronglyMeasurable_of_measurable hm).aestronglyMeasurable
  · have hm0 : Measurable (fun t ↦ -linearLyapItoRHS A C Q t 0) :=
      Matrix.measurable_iff.mpr fun i j ↦
        (measurable_linearLyapItoRHS hA_meas hC_meas hQ_meas 0).eval_matrix.neg
    refine (integrableOn_const (C := MQ) (hs := measure_Icc_lt_top.ne)).mono'
      (matrix_stronglyMeasurable_of_measurable hm0).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have heq : -linearLyapItoRHS A C Q t 0 = -Q t := by
      ext i j; simp [linearLyapItoRHS]
    rw [heq, norm_neg]
    exact hQ_le ht
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht P₁ P₂
    have hdiff : -linearLyapItoRHS A C Q t P₁ - (-linearLyapItoRHS A C Q t P₂) =
        -((A t)ᵀ * (P₁ - P₂) + (P₁ - P₂) * A t +
          ∑ k : ι, (C k t)ᵀ * (P₁ - P₂) * C k t) := by
      simp only [linearLyapItoRHS, mul_sub, sub_mul]
      simp only [Finset.sum_sub_distrib]
      abel
    rw [hdiff, norm_neg]
    have h1 : ‖(A t)ᵀ * (P₁ - P₂)‖ ≤ (Fintype.card n : ℝ) * MA * ‖P₁ - P₂‖ := by
      refine (Matrix.linfty_opNorm_mul _ _).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((linfty_opNorm_transpose_le (A t)).trans
          (mul_le_mul_of_nonneg_left (hA_le ht) (Nat.cast_nonneg _)))
        (norm_nonneg _)
    have h2 : ‖(P₁ - P₂) * A t‖ ≤ MA * ‖P₁ - P₂‖ := by
      refine (Matrix.linfty_opNorm_mul _ _).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hA_le ht) (norm_nonneg _)
    have h3 (k : ι) : ‖(C k t)ᵀ * (P₁ - P₂) * C k t‖ ≤
        (Fintype.card n : ℝ) * MC k * MC k * ‖P₁ - P₂‖ := by
      have hc1 : ‖(C k t)ᵀ * (P₁ - P₂) * C k t‖ ≤
          ‖(C k t)ᵀ‖ * ‖P₁ - P₂‖ * ‖C k t‖ :=
        (Matrix.linfty_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
      have hCt : ‖(C k t)ᵀ‖ ≤ (Fintype.card n : ℝ) * MC k :=
        (linfty_opNorm_transpose_le (C k t)).trans
          (mul_le_mul_of_nonneg_left (hC_le ht) (Nat.cast_nonneg _))
      calc ‖(C k t)ᵀ * (P₁ - P₂) * C k t‖
          ≤ ‖(C k t)ᵀ‖ * ‖P₁ - P₂‖ * ‖C k t‖ := hc1
        _ ≤ ((Fintype.card n : ℝ) * MC k) * ‖P₁ - P₂‖ * MC k := by
            gcongr; exact hC_le ht
        _ = (Fintype.card n : ℝ) * MC k * MC k * ‖P₁ - P₂‖ := by ring
    calc ‖(A t)ᵀ * (P₁ - P₂) + (P₁ - P₂) * A t + ∑ k : ι, (C k t)ᵀ * (P₁ - P₂) * C k t‖
        ≤ ‖(A t)ᵀ * (P₁ - P₂)‖ + ‖(P₁ - P₂) * A t‖ +
            ∑ k : ι, ‖(C k t)ᵀ * (P₁ - P₂) * C k t‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))
      _ ≤ (Fintype.card n : ℝ) * MA * ‖P₁ - P₂‖ + MA * ‖P₁ - P₂‖ +
            ∑ k : ι, (Fintype.card n : ℝ) * MC k * MC k * ‖P₁ - P₂‖ :=
          add_le_add (add_le_add h1 h2) (Finset.sum_le_sum fun k _ ↦ h3 k)
      _ = K_const * ‖P₁ - P₂‖ := by
          simp only [K_const, add_mul, ← Finset.sum_mul]

/-- **Existence and uniqueness for backward Carathéodory linear Lyapunov–Itô matrix ODEs** on
`[a, b]`: there is a continuous (in fact Lipschitz / AC) matrix curve `P : ℝ → Matrix n n ℝ`
solving `P t i j = F i j + ∫ s in t..b, linearLyapItoRHS A C Q s (P s) i j` for all `t ∈ [a, b]`,
and any continuous integral solution agrees with `P` on `[a, b]`. -/
theorem existsUnique_backward_linearLyapIto
    {A : ℝ → Matrix n n ℝ} {C : ι → ℝ → Matrix n n ℝ} {Q : ℝ → Matrix n n ℝ}
    (F : Matrix n n ℝ) {a b : ℝ} (hab : a ≤ b)
    (hA_meas : Measurable A) (hC_meas : ∀ k, Measurable (C k)) (hQ_meas : Measurable Q)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b)) :
    ∃ P : ℝ → Matrix n n ℝ,
      ContinuousOn P (Set.Icc a b) ∧
      (∀ i j : n, IntegrableOn (fun s ↦ linearLyapItoRHS A C Q s (P s) i j) (Set.Icc a b)) ∧
      (∀ t ∈ Set.Icc a b, ∀ i j : n,
        P t i j = F i j + ∫ s in t..b, linearLyapItoRHS A C Q s (P s) i j) ∧
      (∀ P' : ℝ → Matrix n n ℝ, ContinuousOn P' (Set.Icc a b) →
        (∀ t ∈ Set.Icc a b, ∀ i j : n,
          P' t i j = F i j + ∫ s in t..b, linearLyapItoRHS A C Q s (P' s) i j) →
        Set.EqOn P' P (Set.Icc a b)) := by
  obtain ⟨K_const, -, hCL⟩ := isCaratheodoryLipschitzOn_neg_linearLyapItoRHS hab
    hA_meas hC_meas hQ_meas hA_bdd hC_bdd hQ_bdd
  let P := hCL.backwardSol F
  have hP_cont : ContinuousOn P (Set.Icc a b) := hCL.continuousOn_backwardSol F
  have hint_mat : IntegrableOn (fun s ↦ -linearLyapItoRHS A C Q s (P s)) (Set.Icc a b) :=
    hCL.integrableOn_comp hP_cont
  let hproj (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ (n → ℝ)) i)
  have hproj_apply (i j : n) (M : Matrix n n ℝ) : hproj i j M = M i j := rfl
  have hint_ij (i j : n) :
      IntegrableOn (fun s ↦ linearLyapItoRHS A C Q s (P s) i j) (Set.Icc a b) := by
    have h1 := ((hproj i j).integrable_comp hint_mat).neg
    exact IntegrableOn.congr_fun h1 (fun s _ ↦ by simp [hproj_apply]) measurableSet_Icc
  refine ⟨P, hP_cont, hint_ij, fun t ht i j ↦ ?_, fun P' hP'_cont hP'_eq t ht ↦ ?_⟩
  · have heq := hCL.backwardSol_eq_sub_intervalIntegral F t ht
    have h_entry : P t i j = F i j - (∫ s in t..b, -linearLyapItoRHS A C Q s (P s)) i j := by
      simpa [Matrix.sub_apply] using congrFun (congrFun heq i) j
    have hint_ii : IntervalIntegrable (fun s ↦ -linearLyapItoRHS A C Q s (P s)) volume t b :=
      (_root_.intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hint_mat.mono_set (Set.Icc_subset_Icc ht.1 le_rfl))
    have hcomm := (hproj i j).intervalIntegral_comp_comm hint_ii
    change ∫ s in t..b, (-linearLyapItoRHS A C Q s (P s) i j) =
        (∫ s in t..b, -linearLyapItoRHS A C Q s (P s)) i j at hcomm
    rw [intervalIntegral.integral_neg] at hcomm
    rw [h_entry, ← hcomm]
    ring
  · refine hCL.eqOn_backwardSol_of_eq_sub_intervalIntegral hP'_cont (fun r hr ↦ ?_) ht
    ext i j
    have hint_mat' : IntegrableOn (fun s ↦ -linearLyapItoRHS A C Q s (P' s)) (Set.Icc a b) :=
      hCL.integrableOn_comp hP'_cont
    have hint_ii' : IntervalIntegrable (fun s ↦ -linearLyapItoRHS A C Q s (P' s)) volume r b :=
      (_root_.intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
        (hint_mat'.mono_set (Set.Icc_subset_Icc hr.1 le_rfl))
    have hcomm := (hproj i j).intervalIntegral_comp_comm hint_ii'
    change ∫ s in r..b, (-linearLyapItoRHS A C Q s (P' s) i j) =
        (∫ s in r..b, -linearLyapItoRHS A C Q s (P' s)) i j at hcomm
    rw [intervalIntegral.integral_neg] at hcomm
    rw [Matrix.sub_apply, ← hcomm, hP'_eq r hr i j]
    ring

/-- **Symmetry preservation** for backward Carathéodory linear Lyapunov–Itô matrix ODEs: if `F` is
symmetric and `Q s` is symmetric for all `s ∈ [a, b]`, then every continuous backward solution `P`
is symmetric on `[a, b]`. -/
theorem isSymm_of_backward_linearLyapIto
    {A : ℝ → Matrix n n ℝ} {C : ι → ℝ → Matrix n n ℝ} {Q : ℝ → Matrix n n ℝ}
    {F : Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA_meas : Measurable A) (hC_meas : ∀ k, Measurable (C k)) (hQ_meas : Measurable Q)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hF_symm : F.IsSymm) (hQ_symm : ∀ s ∈ Set.Icc a b, (Q s).IsSymm)
    {P : ℝ → Matrix n n ℝ} (hP_cont : ContinuousOn P (Set.Icc a b))
    (hP_eq : ∀ t ∈ Set.Icc a b, ∀ i j : n,
      P t i j = F i j + ∫ s in t..b, linearLyapItoRHS A C Q s (P s) i j) :
    ∀ t ∈ Set.Icc a b, (P t).IsSymm := by
  obtain ⟨P₀, -, -, -, huniq⟩ := existsUnique_backward_linearLyapIto F hab
    hA_meas hC_meas hQ_meas hA_bdd hC_bdd hQ_bdd
  have hPt_cont : ContinuousOn (fun t ↦ (P t)ᵀ) (Set.Icc a b) :=
    (Continuous.matrix_transpose continuous_id).comp_continuousOn hP_cont
  have hPt_eq : ∀ t ∈ Set.Icc a b, ∀ i j : n,
      (P t)ᵀ i j = F i j + ∫ s in t..b, linearLyapItoRHS A C Q s (P s)ᵀ i j := by
    intro t ht i j
    rw [Matrix.transpose_apply, hP_eq t ht j i, hF_symm.apply j i]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc a b := by
      rw [Set.uIcc_of_le ht.2] at hs
      exact ⟨ht.1.trans hs.1, hs.2⟩
    rw [← linearLyapItoRHS_transpose A C (hQ_symm s hs_mem) (P s), Matrix.transpose_apply]
  intro t ht
  exact ((huniq _ hPt_cont hPt_eq ht).trans (huniq P hP_cont hP_eq ht).symm)

/-! ### 2. Stochastic Quadratic Representation, Positivity, and Loewner Comparison -/

private lemma linearSDE_shifted_bounded {n' : Type*} [Fintype n']
    (M : ℝ → Matrix n' n' ℝ) (hM_meas : Measurable M) (a T_len : ℝ)
    (hM_bdd : BddAbove ((fun s ↦ ‖M s‖) '' Set.Icc a (a + T_len))) :
    Measurable (fun s : ℝ≥0 ↦ if (s : ℝ) ≤ T_len then M (a + (s : ℝ)) else 0) ∧
      ∀ U : ℝ≥0, ∀ i j : n', BddAbove
        ((fun s : ℝ≥0 ↦ |(if (s : ℝ) ≤ T_len then M (a + (s : ℝ)) else 0) i j|) ''
          Set.Icc 0 U) := by
  have hm : Measurable (fun s : ℝ≥0 ↦ if (s : ℝ) ≤ T_len then M (a + (s : ℝ)) else 0) :=
    Measurable.ite (measurableSet_le NNReal.continuous_coe.measurable measurable_const)
      (hM_meas.comp (measurable_const.add NNReal.continuous_coe.measurable)) measurable_const
  refine ⟨hm, fun U i j ↦ ?_⟩
  let K : ℝ := max 0 (sSup ((fun s ↦ ‖M s‖) '' Set.Icc a (a + T_len)))
  refine ⟨K, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  by_cases hs : (s : ℝ) ≤ T_len
  · have hmem : a + (s : ℝ) ∈ Set.Icc a (a + T_len) := ⟨by linarith [s.coe_nonneg], by linarith⟩
    have h1 : |M (a + (s : ℝ)) i j| ≤ ‖M (a + (s : ℝ))‖ := by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm (M (a + (s : ℝ))) i j
    dsimp only; split_ifs
    exact h1.trans ((le_csSup hM_bdd ⟨a + (s : ℝ), hmem, rfl⟩).trans (le_max_right _ _))
  · dsimp only; split_ifs
    simp only [Matrix.zero_apply, abs_zero]
    exact le_max_left 0 _

/-- **Stochastic quadratic representation** for backward Carathéodory linear Lyapunov–Itô ODEs:
for any `t₀ ∈ [a, b]` and vector `x₀ : n → ℝ`, letting `T₀ := (b - t₀).toNNReal` and running the
shifted linear Itô SDE `X` on `MultiWienerSpace ι` from `x₀` over `[0, T₀]`,
$$x_0^\top P(t_0) x_0 = \mathbb{E}\bigl[X(T_0)^\top F X(T_0)\bigr]
  + \int_{(0, T_0] \times \Omega} X_s^\top Q(t_0 + s) X_s\,
    d(\mathrm{timeMeasure}\,T_0 \otimes P).$$ -/
theorem dotProduct_mulVec_backward_linearLyapIto_eq
    {A : ℝ → Matrix n n ℝ} {C : ι → ℝ → Matrix n n ℝ} {Q : ℝ → Matrix n n ℝ}
    {F : Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA_meas : Measurable A) (hC_meas : ∀ k, Measurable (C k)) (hQ_meas : Measurable Q)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hF_symm : F.IsSymm) (hQ_symm : ∀ s ∈ Set.Icc a b, (Q s).IsSymm)
    {P : ℝ → Matrix n n ℝ} (hP_cont : ContinuousOn P (Set.Icc a b))
    (hP_int : ∀ i j : n, IntegrableOn (fun s ↦ linearLyapItoRHS A C Q s (P s) i j) (Set.Icc a b))
    (hP_eq : ∀ t ∈ Set.Icc a b, ∀ i j : n,
      P t i j = F i j + ∫ s in t..b, linearLyapItoRHS A C Q s (P s) i j)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (x₀ : n → ℝ) :
    let T₀ : ℝ≥0 := (b - t₀).toNNReal
    let A_sh : ℝ≥0 → Matrix n n ℝ :=
      fun s ↦ if (s : ℝ) ≤ (T₀ : ℝ) then A (t₀ + (s : ℝ)) else 0
    let C_sh : ι → ℝ≥0 → Matrix n n ℝ :=
      fun k s ↦ if (s : ℝ) ≤ (T₀ : ℝ) then C k (t₀ + (s : ℝ)) else 0
    let X : ℝ≥0 → MultiWienerSpace ι → EuclideanSpace ℝ n :=
      linearItoSDE (multiWienerFiltration ι) (multiWienerCoord (κ := ι))
        (multiWienerMeasure ι) (isFilteredPreBrownianReal_multiWienerCoord (κ := ι))
        A_sh 0 C_sh 0 (fun _ ↦ WithLp.toLp 2 x₀)
    x₀ ⬝ᵥ (P t₀ *ᵥ x₀) =
      (∫ ω, (X T₀ ω).ofLp ⬝ᵥ (F *ᵥ (X T₀ ω).ofLp) ∂(multiWienerMeasure ι)) +
        ∫ p, (X p.1 p.2).ofLp ⬝ᵥ (Q (t₀ + (p.1 : ℝ)) *ᵥ (X p.1 p.2).ofLp)
          ∂((timeMeasure T₀).prod (multiWienerMeasure ι)) := by
  intro T₀ A_sh C_sh X
  have hT₀_coe : (T₀ : ℝ) = b - t₀ := Real.coe_toNNReal (b - t₀) (sub_nonneg.mpr ht₀.2)
  have ht₀T : t₀ + (T₀ : ℝ) = b := by linarith
  have hsub_t₀ : Set.Icc t₀ (t₀ + (T₀ : ℝ)) ⊆ Set.Icc a b := by
    rw [ht₀T]; exact Set.Icc_subset_Icc_left ht₀.1
  obtain ⟨hAsh_m, hAsh_bdd⟩ := linearSDE_shifted_bounded A hA_meas t₀ (T₀ : ℝ) (hA_bdd.mono
    (Set.image_mono hsub_t₀))
  have hCsh_pair (k : ι) := linearSDE_shifted_bounded (C k) (hC_meas k) t₀ (T₀ : ℝ)
    ((hC_bdd k).mono (Set.image_mono hsub_t₀))
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := ι)
  let hW_cont : ∀ k, ∀ᵐ ω ∂(multiWienerMeasure ι),
      Continuous (fun t ↦ multiWienerCoord (κ := ι) k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  let hW_orth := isCrossOrthogonalBrownian_multiWienerCoord (κ := ι)
  have hbi0 : ∀ i : n, BrownianIntegrable (multiWienerFiltration ι) (multiWienerMeasure ι)
      (fun s ω ↦ ((0 : ℝ≥0 → MultiWienerSpace ι → EuclideanSpace ℝ n) s ω).ofLp i) := fun _ ↦ by
    simpa only [Pi.zero_apply, WithLp.ofLp_zero] using
      (brownianIntegrable_const_iff (P := multiWienerMeasure ι)).mpr
        ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hX_sol : IsLinearItoSDESolution (multiWienerFiltration ι) (multiWienerCoord (κ := ι))
      (multiWienerMeasure ι) hW A_sh 0 C_sh 0 (fun _ ↦ WithLp.toLp 2 x₀) X :=
    isLinearItoSDESolution_linearItoSDE hW hW_cont hAsh_m hAsh_bdd hbi0
      (fun k ↦ (hCsh_pair k).1) (fun T k ↦ (hCsh_pair k).2 T) (fun _ ↦ hbi0)
      stronglyMeasurable_const (memLp_const _)
  have hP_symm : ∀ t ∈ Set.Icc a b, (P t).IsSymm :=
    isSymm_of_backward_linearLyapIto hab hA_meas hC_meas hQ_meas hA_bdd hC_bdd hQ_bdd
      hF_symm hQ_symm hP_cont hP_eq
  let P_sh (r : ℝ) : Matrix n n ℝ := P (t₀ + r)
  let Q'_sh (r : ℝ) : Matrix n n ℝ := -linearLyapItoRHS A C Q (t₀ + r) (P (t₀ + r))
  have hPsh_symm : ∀ r ∈ Set.Icc (0 : ℝ) (T₀ : ℝ), (P_sh r).IsSymm := fun r hr ↦
    hP_symm (t₀ + r) ⟨by linarith [ht₀.1, hr.1], by linarith [hr.2, hT₀_coe]⟩
  have hQ'_sh_int (i k : n) : IntegrableOn (fun u ↦ Q'_sh u i k) (Set.Icc (0 : ℝ) (T₀ : ℝ)) := by
    have hpre : (fun u ↦ t₀ + u) ⁻¹' Set.Icc t₀ b = Set.Icc (0 : ℝ) (T₀ : ℝ) := by
      ext u; simp only [Set.mem_preimage, Set.mem_Icc, hT₀_coe]; constructor <;>
        intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hsub : IntegrableOn (fun u ↦ -linearLyapItoRHS A C Q u (P u) i k) (Set.Icc t₀ b) :=
      ((hP_int i k).mono_set (Set.Icc_subset_Icc_left ht₀.1)).neg
    have hcomp := (measurePreserving_add_left (volume : Measure ℝ) t₀).integrableOn_comp_preimage
      (Homeomorph.addLeft t₀).measurableEmbedding |>.mpr hsub
    simpa only [Q'_sh, Matrix.neg_apply, Function.comp_def, hpre] using hcomp
  have hPsh_eq (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (T₀ : ℝ)) (i k : n) :
      P_sh s i k = P_sh (T₀ : ℝ) i k - ∫ u in s..(T₀ : ℝ), Q'_sh u i k := by
    have hs_mem : t₀ + s ∈ Set.Icc a b :=
      ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2, hT₀_coe]⟩
    have hPb : P b i k = F i k := by
      simpa only [intervalIntegral.integral_same, add_zero] using hP_eq b ⟨hab, le_rfl⟩ i k
    have hrew : ∫ u in s..(T₀ : ℝ), Q'_sh u i k =
        -∫ τ in (t₀ + s)..b, linearLyapItoRHS A C Q τ (P τ) i k := by
      simp only [Q'_sh, Matrix.neg_apply, intervalIntegral.integral_neg]
      congr 1
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun τ ↦ linearLyapItoRHS A C Q τ (P τ) i k) t₀ (a := s) (b := (T₀ : ℝ))
      have hb_eq : (T₀ : ℝ) + t₀ = b := by linarith
      simpa only [add_comm t₀, hb_eq] using hcomp
    dsimp only [P_sh]
    rw [ht₀T, hPb, hrew, sub_neg_eq_add, hP_eq (t₀ + s) hs_mem i k]
  have hquad :=
    hX_sol.isVectorMultiItoProcess.integral_quadForm_sub_eq_prod_of_eq_sub_intervalIntegral
      hW_cont hW_orth hPsh_symm hQ'_sh_int hPsh_eq
  have hPshT : P_sh (T₀ : ℝ) = F := by
    dsimp only [P_sh]; rw [ht₀T]
    ext i j; simpa only [intervalIntegral.integral_same, add_zero] using hP_eq b ⟨hab, le_rfl⟩ i j
  have hPsh0 : P_sh 0 = P t₀ := by simp only [P_sh, add_zero]
  have hlhs_init : ∫ ω, (WithLp.toLp 2 x₀ : EuclideanSpace ℝ n).ofLp ⬝ᵥ
      (P_sh 0 *ᵥ (WithLp.toLp 2 x₀ : EuclideanSpace ℝ n).ofLp) ∂(multiWienerMeasure ι) =
      x₀ ⬝ᵥ (P t₀ *ᵥ x₀) := by
    simp only [hPsh0, integral_const, probReal_univ, one_smul]
  have hrhs_ae :
      (fun p : ℝ≥0 × MultiWienerSpace ι ↦
        (X p.1 p.2).ofLp ⬝ᵥ (Q'_sh (p.1 : ℝ) *ᵥ (X p.1 p.2).ofLp) +
          2 * ((X p.1 p.2).ofLp ⬝ᵥ (P_sh (p.1 : ℝ) *ᵥ
            (WithLp.toLp 2 (A_sh p.1 *ᵥ (X p.1 p.2).ofLp) +
              (0 : ℝ≥0 → MultiWienerSpace ι → EuclideanSpace ℝ n) p.1 p.2).ofLp)) +
          ∑ j : ι,
            (WithLp.toLp 2 (C_sh j p.1 *ᵥ (X p.1 p.2).ofLp) +
              (0 : ι → ℝ≥0 → MultiWienerSpace ι → EuclideanSpace ℝ n) j p.1 p.2).ofLp ⬝ᵥ
            (P_sh (p.1 : ℝ) *ᵥ
              (WithLp.toLp 2 (C_sh j p.1 *ᵥ (X p.1 p.2).ofLp) +
                (0 : ι → ℝ≥0 → MultiWienerSpace ι → EuclideanSpace ℝ n) j p.1 p.2).ofLp)) =ᵐ[
          (timeMeasure T₀).prod (multiWienerMeasure ι)]
        fun p : ℝ≥0 × MultiWienerSpace ι ↦
          -((X p.1 p.2).ofLp ⬝ᵥ (Q (t₀ + (p.1 : ℝ)) *ᵥ (X p.1 p.2).ofLp)) := by
    have hs_ae : ∀ᵐ s : ℝ≥0 ∂(timeMeasure T₀), s ∈ Set.Ioc (0 : ℝ≥0) T₀ := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T₀))
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae] with ⟨s, ω⟩ hs
    have hs_le : (s : ℝ) ≤ (T₀ : ℝ) := NNReal.coe_le_coe.mpr hs.2
    have hmem_s : t₀ + (s : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [ht₀.1, s.coe_nonneg], by linarith [hs_le, hT₀_coe]⟩
    have hPs_symm : (P (t₀ + (s : ℝ))).IsSymm := hP_symm (t₀ + (s : ℝ)) hmem_s
    simp only [Pi.zero_apply, add_zero, WithLp.ofLp_toLp, A_sh, C_sh, hs_le, ↓reduceIte,
      Q'_sh, P_sh]
    set x := (X s ω).ofLp
    set Pt := P (t₀ + (s : ℝ))
    have hneg_mv : (-linearLyapItoRHS A C Q (t₀ + (s : ℝ)) Pt) *ᵥ x =
        -(Q (t₀ + (s : ℝ)) *ᵥ x + (A (t₀ + (s : ℝ)))ᵀ *ᵥ (Pt *ᵥ x) +
          Pt *ᵥ (A (t₀ + (s : ℝ)) *ᵥ x) +
          ∑ k : ι, (C k (t₀ + (s : ℝ)))ᵀ *ᵥ (Pt *ᵥ (C k (t₀ + (s : ℝ)) *ᵥ x))) := by
      simp only [linearLyapItoRHS, neg_mulVec, add_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.sum_mulVec]
    have htr1 : x ⬝ᵥ ((A (t₀ + (s : ℝ)))ᵀ *ᵥ (Pt *ᵥ x)) =
        x ⬝ᵥ (Pt *ᵥ (A (t₀ + (s : ℝ)) *ᵥ x)) := by
      rw [dotProduct_mulVec, vecMul_transpose, hPs_symm.dotProduct_mulVec_comm]
    have htr2 (k : ι) : x ⬝ᵥ ((C k (t₀ + (s : ℝ)))ᵀ *ᵥ (Pt *ᵥ (C k (t₀ + (s : ℝ)) *ᵥ x))) =
        (C k (t₀ + (s : ℝ)) *ᵥ x) ⬝ᵥ (Pt *ᵥ (C k (t₀ + (s : ℝ)) *ᵥ x)) := by
      rw [dotProduct_mulVec, vecMul_transpose]
    rw [hneg_mv, dotProduct_neg, dotProduct_add, dotProduct_add, dotProduct_add,
      htr1, dotProduct_sum]
    simp_rw [htr2]
    ring
  rw [hPshT, hlhs_init] at hquad
  rw [integral_congr_ae hrhs_ae, integral_neg] at hquad
  linarith

/-- **Loewner positivity preservation** for backward Carathéodory linear Lyapunov–Itô ODEs:
if `F` and `Q s` (`s ∈ [a, b]`) are symmetric and positive semidefinite, then `P t` is symmetric
and positive semidefinite for all `t ∈ [a, b]`. -/
theorem posSemidef_of_backward_linearLyapIto
    {A : ℝ → Matrix n n ℝ} {C : ι → ℝ → Matrix n n ℝ} {Q : ℝ → Matrix n n ℝ}
    {F : Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA_meas : Measurable A) (hC_meas : ∀ k, Measurable (C k)) (hQ_meas : Measurable Q)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hF_psd : F.PosSemidef)
    (hQ_psd : ∀ s ∈ Set.Icc a b, (Q s).PosSemidef)
    {P : ℝ → Matrix n n ℝ} (hP_cont : ContinuousOn P (Set.Icc a b))
    (hP_int : ∀ i j : n, IntegrableOn (fun s ↦ linearLyapItoRHS A C Q s (P s) i j) (Set.Icc a b))
    (hP_eq : ∀ t ∈ Set.Icc a b, ∀ i j : n,
      P t i j = F i j + ∫ s in t..b, linearLyapItoRHS A C Q s (P s) i j) :
    ∀ t ∈ Set.Icc a b, (P t).PosSemidef := by
  have hF_symm : F.IsSymm := hF_psd.isHermitian
  have hQ_symm : ∀ s ∈ Set.Icc a b, (Q s).IsSymm := fun s hs ↦ (hQ_psd s hs).isHermitian
  have hP_symm := isSymm_of_backward_linearLyapIto hab hA_meas hC_meas hQ_meas hA_bdd hC_bdd
    hQ_bdd hF_symm hQ_symm hP_cont hP_eq
  intro t₀ ht₀
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (hP_symm t₀ ht₀))
    fun x₀ ↦ ?_
  have hrep := dotProduct_mulVec_backward_linearLyapIto_eq hab hA_meas hC_meas hQ_meas
    hA_bdd hC_bdd hQ_bdd hF_symm hQ_symm hP_cont hP_int hP_eq ht₀ x₀
  dsimp only at hrep
  rw [star_trivial, hrep]
  have hT₀_coe : ((b - t₀).toNNReal : ℝ) = b - t₀ :=
    Real.coe_toNNReal (b - t₀) (sub_nonneg.mpr ht₀.2)
  have hs_ae : ∀ᵐ p : ℝ≥0 × MultiWienerSpace ι ∂((timeMeasure (b - t₀).toNNReal).prod
      (multiWienerMeasure ι)), p.1 ∈ Set.Ioc (0 : ℝ≥0) (b - t₀).toNNReal := by
    refine Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ?_
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) (b - t₀).toNNReal))
  refine add_nonneg (integral_nonneg fun ω ↦ ?_) (integral_nonneg_of_ae (hs_ae.mono fun p hp ↦ ?_))
  · dsimp only [Pi.zero_apply]
    simpa only [star_trivial] using hF_psd.dotProduct_mulVec_nonneg _
  · have hmem : t₀ + (p.1 : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [ht₀.1, p.1.coe_nonneg],
        by linarith [NNReal.coe_le_coe.mpr hp.2, hT₀_coe]⟩
    dsimp only [Pi.zero_apply]
    simpa only [star_trivial] using (hQ_psd (t₀ + (p.1 : ℝ)) hmem).dotProduct_mulVec_nonneg _

/-- **Loewner monotonicity** for backward Carathéodory linear Lyapunov–Itô ODEs: if `F₁ ≤ F₂`
and `Q₁ s ≤ Q₂ s` on `[a, b]` (with all data symmetric), then `P₁ t ≤ P₂ t` for all `t ∈ [a, b]`.
-/
theorem loewner_mono_of_backward_linearLyapIto
    {A : ℝ → Matrix n n ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {Q₁ Q₂ : ℝ → Matrix n n ℝ} {F₁ F₂ : Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA_meas : Measurable A) (hC_meas : ∀ k, Measurable (C k))
    (hQ₁_meas : Measurable Q₁) (hQ₂_meas : Measurable Q₂)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hQ₁_bdd : BddAbove ((fun s ↦ ‖Q₁ s‖) '' Set.Icc a b))
    (hQ₂_bdd : BddAbove ((fun s ↦ ‖Q₂ s‖) '' Set.Icc a b))
    (hF_le : F₁ ≤ F₂) (hQ_le : ∀ s ∈ Set.Icc a b, Q₁ s ≤ Q₂ s)
    {P₁ P₂ : ℝ → Matrix n n ℝ}
    (hP₁_cont : ContinuousOn P₁ (Set.Icc a b)) (hP₂_cont : ContinuousOn P₂ (Set.Icc a b))
    (hP₁_int : ∀ i j : n, IntegrableOn (fun s ↦ linearLyapItoRHS A C Q₁ s (P₁ s) i j) (Set.Icc a b))
    (hP₂_int : ∀ i j : n, IntegrableOn (fun s ↦ linearLyapItoRHS A C Q₂ s (P₂ s) i j) (Set.Icc a b))
    (hP₁_eq : ∀ t ∈ Set.Icc a b, ∀ i j : n,
      P₁ t i j = F₁ i j + ∫ s in t..b, linearLyapItoRHS A C Q₁ s (P₁ s) i j)
    (hP₂_eq : ∀ t ∈ Set.Icc a b, ∀ i j : n,
      P₂ t i j = F₂ i j + ∫ s in t..b, linearLyapItoRHS A C Q₂ s (P₂ s) i j) :
    ∀ t ∈ Set.Icc a b, P₁ t ≤ P₂ t := by
  let MQ₁ := max 0 (sSup ((fun s ↦ ‖Q₁ s‖) '' Set.Icc a b))
  let MQ₂ := max 0 (sSup ((fun s ↦ ‖Q₂ s‖) '' Set.Icc a b))
  have hQdiff_meas : Measurable (Q₂ - Q₁) :=
    Matrix.measurable_iff.mpr fun i j ↦ hQ₂_meas.eval_matrix.sub hQ₁_meas.eval_matrix
  have hQdiff_bdd : BddAbove ((fun s ↦ ‖(Q₂ - Q₁) s‖) '' Set.Icc a b) := by
    refine ⟨MQ₂ + MQ₁, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (norm_sub_le (Q₂ s) (Q₁ s)).trans (add_le_add
      ((le_csSup hQ₂_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _))
      ((le_csSup hQ₁_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)))
  have hlin_sub (s : ℝ) (i j : n) :
      linearLyapItoRHS A C (Q₂ - Q₁) s (P₂ s - P₁ s) i j =
        linearLyapItoRHS A C Q₂ s (P₂ s) i j - linearLyapItoRHS A C Q₁ s (P₁ s) i j := by
    simp only [linearLyapItoRHS, Pi.sub_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.sum_apply, Finset.sum_sub_distrib]
    abel
  have hdiff_int (i j : n) :
      IntegrableOn (fun s ↦ linearLyapItoRHS A C (Q₂ - Q₁) s (P₂ s - P₁ s) i j) (Set.Icc a b) := by
    simp_rw [hlin_sub]; exact (hP₂_int i j).sub (hP₁_int i j)
  have hdiff_eq (t : ℝ) (ht : t ∈ Set.Icc a b) (i j : n) :
      (P₂ t - P₁ t) i j = (F₂ - F₁) i j +
        ∫ s in t..b, linearLyapItoRHS A C (Q₂ - Q₁) s (P₂ s - P₁ s) i j := by
    simp_rw [hlin_sub]
    rw [intervalIntegral.integral_sub
      ((_root_.intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        ((hP₂_int i j).mono_set (Set.Icc_subset_Icc ht.1 le_rfl)))
      ((_root_.intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        ((hP₁_int i j).mono_set (Set.Icc_subset_Icc ht.1 le_rfl)))]
    simp only [Matrix.sub_apply, hP₂_eq t ht i j, hP₁_eq t ht i j]
    ring
  intro t ht
  rw [Matrix.le_iff]
  exact posSemidef_of_backward_linearLyapIto hab hA_meas hC_meas hQdiff_meas
    hA_bdd hC_bdd hQdiff_bdd (Matrix.le_iff.mp hF_le)
    (fun s hs ↦ Matrix.le_iff.mp (hQ_le s hs))
    (hP₂_cont.sub hP₁_cont) hdiff_int hdiff_eq t ht

/-- **Lower Loewner bound via exponential state energy decay**: if `Q s ≥ 0` on `[a, b]`,
`α • 1 ≤ F` (`0 ≤ α`), and for all `t₀ ∈ [a, b]` and `x₀ : n → ℝ` the shifted homogeneous SDE
satisfies `exp (-M * (b - t₀)) * ‖x₀‖ ^ 2 ≤ 𝔼[‖X_{b - t₀}‖ ^ 2]`, then
`α * exp (-M * (b - a)) • 1 ≤ P t₀` for every `t₀ ∈ [a, b]`. -/
theorem smul_one_le_of_backward_linearLyapIto
    {A : ℝ → Matrix n n ℝ} {C : ι → ℝ → Matrix n n ℝ} {Q : ℝ → Matrix n n ℝ}
    {F : Matrix n n ℝ} {a b M α : ℝ} (hab : a ≤ b) (hα : 0 ≤ α) (hM : 0 ≤ M)
    (hA_meas : Measurable A) (hC_meas : ∀ k, Measurable (C k)) (hQ_meas : Measurable Q)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hF_le : α • (1 : Matrix n n ℝ) ≤ F) (hQ_psd : ∀ s ∈ Set.Icc a b, (Q s).PosSemidef)
    {P : ℝ → Matrix n n ℝ} (hP_cont : ContinuousOn P (Set.Icc a b))
    (hP_int : ∀ i j : n, IntegrableOn (fun s ↦ linearLyapItoRHS A C Q s (P s) i j) (Set.Icc a b))
    (hP_eq : ∀ t ∈ Set.Icc a b, ∀ i j : n,
      P t i j = F i j + ∫ s in t..b, linearLyapItoRHS A C Q s (P s) i j)
    (henergy : ∀ (t₀ : ℝ) (_ : t₀ ∈ Set.Icc a b) (x₀ : n → ℝ),
      let T₀ : ℝ≥0 := (b - t₀).toNNReal
      let A_sh : ℝ≥0 → Matrix n n ℝ :=
        fun s ↦ if (s : ℝ) ≤ (T₀ : ℝ) then A (t₀ + (s : ℝ)) else 0
      let C_sh : ι → ℝ≥0 → Matrix n n ℝ :=
        fun k s ↦ if (s : ℝ) ≤ (T₀ : ℝ) then C k (t₀ + (s : ℝ)) else 0
      let X : ℝ≥0 → MultiWienerSpace ι → EuclideanSpace ℝ n :=
        linearItoSDE (multiWienerFiltration ι) (multiWienerCoord (κ := ι))
          (multiWienerMeasure ι) (isFilteredPreBrownianReal_multiWienerCoord (κ := ι))
          A_sh 0 C_sh 0 (fun _ ↦ WithLp.toLp 2 x₀)
      Real.exp (-M * (b - t₀)) * (x₀ ⬝ᵥ x₀) ≤
        ∫ ω, (X T₀ ω).ofLp ⬝ᵥ (X T₀ ω).ofLp ∂(multiWienerMeasure ι)) :
    ∀ t₀ ∈ Set.Icc a b, (α * Real.exp (-M * (b - a))) • (1 : Matrix n n ℝ) ≤ P t₀ := by
  have hF_psd : F.PosSemidef := by
    have h1 : (α • (1 : Matrix n n ℝ)).PosSemidef := (PosSemidef.one (R := ℝ)).smul hα
    rw [← Matrix.nonneg_iff_posSemidef] at h1 ⊢
    exact h1.trans hF_le
  have hF_symm : F.IsSymm := hF_psd.isHermitian
  have hQ_symm : ∀ s ∈ Set.Icc a b, (Q s).IsSymm := fun s hs ↦ (hQ_psd s hs).isHermitian
  have hP_symm := isSymm_of_backward_linearLyapIto hab hA_meas hC_meas hQ_meas hA_bdd hC_bdd
    hQ_bdd hF_symm hQ_symm hP_cont hP_eq
  intro t₀ ht₀
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ((hP_symm t₀ ht₀).sub (IsSymm.smul isSymm_one _))) fun x₀ ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  have hrep := dotProduct_mulVec_backward_linearLyapIto_eq hab hA_meas hC_meas hQ_meas
    hA_bdd hC_bdd hQ_bdd hF_symm hQ_symm hP_cont hP_int hP_eq ht₀ x₀
  dsimp only at hrep
  rw [hrep]
  have hT₀_coe : ((b - t₀).toNNReal : ℝ) = b - t₀ :=
    Real.coe_toNNReal (b - t₀) (sub_nonneg.mpr ht₀.2)
  have hs_ae : ∀ᵐ p : ℝ≥0 × MultiWienerSpace ι ∂((timeMeasure (b - t₀).toNNReal).prod
      (multiWienerMeasure ι)), p.1 ∈ Set.Ioc (0 : ℝ≥0) (b - t₀).toNNReal := by
    refine Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ?_
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) (b - t₀).toNNReal))
  let T₀ : ℝ≥0 := (b - t₀).toNNReal
  let A_sh : ℝ≥0 → Matrix n n ℝ :=
    fun s ↦ if (s : ℝ) ≤ (T₀ : ℝ) then A (t₀ + (s : ℝ)) else 0
  let C_sh : ι → ℝ≥0 → Matrix n n ℝ :=
    fun k s ↦ if (s : ℝ) ≤ (T₀ : ℝ) then C k (t₀ + (s : ℝ)) else 0
  let X : ℝ≥0 → MultiWienerSpace ι → EuclideanSpace ℝ n :=
    linearItoSDE (multiWienerFiltration ι) (multiWienerCoord (κ := ι))
      (multiWienerMeasure ι) (isFilteredPreBrownianReal_multiWienerCoord (κ := ι))
      A_sh 0 C_sh 0 (fun _ ↦ WithLp.toLp 2 x₀)
  have hQ_nn : 0 ≤ ∫ p, (X p.1 p.2).ofLp ⬝ᵥ (Q (t₀ + (p.1 : ℝ)) *ᵥ (X p.1 p.2).ofLp)
      ∂((timeMeasure T₀).prod (multiWienerMeasure ι)) := by
    refine integral_nonneg_of_ae (hs_ae.mono fun p hp ↦ ?_)
    have hmem : t₀ + (p.1 : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [ht₀.1, p.1.coe_nonneg],
        by linarith [NNReal.coe_le_coe.mpr hp.2, hT₀_coe]⟩
    dsimp only [Pi.zero_apply]
    simpa only [star_trivial] using (hQ_psd (t₀ + (p.1 : ℝ)) hmem).dotProduct_mulVec_nonneg _
  have hF_lb : ∀ ω, α * ((X T₀ ω).ofLp ⬝ᵥ (X T₀ ω).ofLp) ≤
      (X T₀ ω).ofLp ⬝ᵥ (F *ᵥ (X T₀ ω).ofLp) := fun ω ↦ by
    have h0 := (Matrix.le_iff.mp hF_le).dotProduct_mulVec_nonneg (X T₀ ω).ofLp
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] using h0
  have hsub_t₀ : Set.Icc t₀ (t₀ + (T₀ : ℝ)) ⊆ Set.Icc a b := by
    rw [hT₀_coe, add_sub_cancel]; exact Set.Icc_subset_Icc_left ht₀.1
  obtain ⟨hAsh_m, hAsh_bdd⟩ := linearSDE_shifted_bounded A hA_meas t₀ (T₀ : ℝ)
    (hA_bdd.mono (Set.image_mono hsub_t₀))
  have hCsh_pair (k : ι) := linearSDE_shifted_bounded (C k) (hC_meas k) t₀ (T₀ : ℝ)
    ((hC_bdd k).mono (Set.image_mono hsub_t₀))
  have hbi0 : ∀ i : n, BrownianIntegrable (multiWienerFiltration ι) (multiWienerMeasure ι)
      (fun s ω ↦ ((0 : ℝ≥0 → MultiWienerSpace ι → EuclideanSpace ℝ n) s ω).ofLp i) := fun _ ↦ by
    simpa only [Pi.zero_apply, WithLp.ofLp_zero] using
      (brownianIntegrable_const_iff (P := multiWienerMeasure ι)).mpr
        ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hX_sol := isLinearItoSDESolution_linearItoSDE
    (isFilteredPreBrownianReal_multiWienerCoord (κ := ι))
    (fun k ↦ .of_forall (continuous_multiWienerCoord k))
    hAsh_m hAsh_bdd hbi0 (fun k ↦ (hCsh_pair k).1) (fun T k ↦ (hCsh_pair k).2 T)
    (fun _ ↦ hbi0) stronglyMeasurable_const
    (memLp_const (WithLp.toLp 2 x₀ : EuclideanSpace ℝ n))
  have hXT_lp : MemLp (X T₀) 2 (multiWienerMeasure ι) := hX_sol.memLp T₀
  have hint_dot : Integrable (fun ω ↦ (X T₀ ω).ofLp ⬝ᵥ (X T₀ ω).ofLp)
      (multiWienerMeasure ι) := by
    have hsq := (memLp_two_iff_integrable_sq_norm hXT_lp.aestronglyMeasurable).mp hXT_lp
    refine hsq.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hint_F : Integrable (fun ω ↦ (X T₀ ω).ofLp ⬝ᵥ (F *ᵥ (X T₀ ω).ofLp))
      (multiWienerMeasure ι) := by
    have hc := memLp_two_euclidean_iff.mp hXT_lp
    have hrew : (fun ω ↦ (X T₀ ω).ofLp ⬝ᵥ (F *ᵥ (X T₀ ω).ofLp)) =
        fun ω ↦ ∑ i : n, ∑ j : n, F i j * ((X T₀ ω).ofLp i * (X T₀ ω).ofLp j) := by
      ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((hc i).integrable_mul (hc j)).const_mul (F i j)
  have h1 : α * (Real.exp (-M * (b - t₀)) * (x₀ ⬝ᵥ x₀)) ≤
      ∫ ω, (X T₀ ω).ofLp ⬝ᵥ (F *ᵥ (X T₀ ω).ofLp) ∂(multiWienerMeasure ι) := by
    calc α * (Real.exp (-M * (b - t₀)) * (x₀ ⬝ᵥ x₀))
        ≤ α * ∫ ω, (X T₀ ω).ofLp ⬝ᵥ (X T₀ ω).ofLp ∂(multiWienerMeasure ι) :=
          mul_le_mul_of_nonneg_left (henergy t₀ ht₀ x₀) hα
      _ = ∫ ω, α * ((X T₀ ω).ofLp ⬝ᵥ (X T₀ ω).ofLp) ∂(multiWienerMeasure ι) :=
          (integral_const_mul α _).symm
      _ ≤ ∫ ω, (X T₀ ω).ofLp ⬝ᵥ (F *ᵥ (X T₀ ω).ofLp) ∂(multiWienerMeasure ι) :=
          integral_mono (hint_dot.const_mul α) hint_F hF_lb
  have hexp_mono : Real.exp (-M * (b - a)) ≤ Real.exp (-M * (b - t₀)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [ht₀.1]
  have hxx : 0 ≤ x₀ ⬝ᵥ x₀ := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x₀ i)
  calc α * Real.exp (-M * (b - a)) * (x₀ ⬝ᵥ x₀)
      ≤ α * (Real.exp (-M * (b - t₀)) * (x₀ ⬝ᵥ x₀)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_mono hxx) hα
    _ ≤ _ := by linarith

end WellPosedness

/-! ### 3. Sharpness Witness -/

section Witnesses

/-- **Sharpness witness**: without `Q s ≥ 0` (or `F ≥ 0`), `posSemidef_of_backward_linearLyapIto`
fails: for `A = 0`, `C = 0`, `F = 0`, and `Q = -1` on `[0, 1]`, the unique backward Lyapunov–Itô
solution is `P(t) = -(1 - t) • 1`, which is strictly negative definite at `t = 0`. -/
theorem exists_not_posSemidef_backward_linearLyapIto :
    ∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      ContinuousOn P (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (P t).IsSymm) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 2,
        P t i j = (0 : Matrix (Fin 2) (Fin 2) ℝ) i j +
          ∫ s in t..1, linearLyapItoRHS (n := Fin 2) (ι := Fin 1)
            0 0 (fun _ ↦ -1) s (P s) i j) ∧
      ¬ (P 0).PosSemidef := by
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ -(1 - t) • 1
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_const.sub continuous_id).neg.smul continuous_const).continuousOn
  · intro t _; exact Matrix.isSymm_one.smul (-(1 - t))
  · intro t ht i j
    have hconst : (fun s : ℝ ↦ linearLyapItoRHS (n := Fin 2) (ι := Fin 1)
        0 0 (fun _ ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ)) s (P s) i j) =
        fun _ ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      ext s; simp [linearLyapItoRHS]
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
    simp only [P, Matrix.zero_apply, zero_add, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  · intro hpsd
    have h0 := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    simp only [P, star_trivial, sub_zero, neg_smul, one_smul, Matrix.neg_mulVec,
      Matrix.one_mulVec, dotProduct_neg] at h0
    norm_num [dotProduct, Fin.sum_univ_two] at h0

end Witnesses

end ProbabilityTheory

end
end
