module

public import PaperLib.Probability.LinearQuadraticGaussian.StochasticRiccatiBellman

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed

/-!
# Global Existence, Uniqueness, and Comparison for Continuous-Time Stochastic Riccati ODEs

This module establishes global existence, uniqueness, symmetry, Loewner positivity, and
open-loop comparison under standard Lean axioms for backward continuous-time Carathéodory
stochastic Riccati ODEs on $[a, b]$ via Bellman–Kalaba monotone policy iteration
(`StochasticRiccatiBellman`):

1. **Coercive-$R$ global existence and uniqueness**
   (`existsUnique_stochRiccati_of_uniformlyCoercive`,
   `existsUnique_stochRiccati_of_posDef_continuousOn`,
   `existsUnique_stochRiccati_of_uniformlyCoercive_zeroCross`) when $F \succeq 0$,
   $\begin{pmatrix} Q & M \\ M^\top & R \end{pmatrix} \succeq 0$, and
   $R(t) \succeq \delta I_q$ ($\delta > 0$).
2. **Singular-$R \succeq 0$ ($D$-elliptic) global existence and uniqueness**
   (`existsUnique_stochRiccati_of_D_elliptic`) when $R(t) \succeq 0$ is potentially singular,
   $F \succeq \alpha I_n$ ($\alpha > 0$), and $\sum_{k \in \iota} D_k(t)^\top D_k(t) \succeq c I_q$
   ($c > 0$).
3. **Open-loop Lyapunov comparison** (`stochRiccati_le_zeroControlLyap`) and **explicit
   witnesses** (`exists_singularR_stochRiccati_witness_fin_two`,
   `exists_finiteTimeBlowup_negR_riccati`, `exists_coupled_fin_two_riccati_and_lyap_comparison`).

## Main declarations

- `ProbabilityTheory.existsUnique_stochRiccati_of_uniformlyCoercive`,
  `ProbabilityTheory.existsUnique_stochRiccati_of_posDef_continuousOn`,
  `ProbabilityTheory.existsUnique_stochRiccati_of_uniformlyCoercive_zeroCross`
- `ProbabilityTheory.existsUnique_stochRiccati_of_D_elliptic`
- `ProbabilityTheory.stochRiccati_le_zeroControlLyap`
- `ProbabilityTheory.exists_singularR_stochRiccati_witness_fin_two`,
  `ProbabilityTheory.exists_finiteTimeBlowup_negR_riccati`,
  `ProbabilityTheory.exists_coupled_fin_two_riccati_and_lyap_comparison`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability ODE
open scoped NNReal ENNReal Topology Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### 1. Coercive-$R$ Global Existence, Uniqueness, and $C^1$ Regularity -/

section CoerciveExistence

open scoped Matrix.Norms.Operator

private lemma posSemidef_finset_sum {r ι : Type*}
    {s : Finset ι} {f : ι → Matrix r r ℝ} (hf : ∀ k ∈ s, (f k).PosSemidef) :
    (∑ k ∈ s, f k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact PosSemidef.zero
  | @insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a T)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private def restrictToIcc {r s : Type*} (a b : ℝ) (f : ℝ → Matrix r s ℝ) (t : ℝ) :
    Matrix r s ℝ :=
  if t ∈ Set.Icc a b then f t else 0

private lemma measurable_restrictToIcc {r s : Type*} {a b : ℝ} {f : ℝ → Matrix r s ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : Measurable (restrictToIcc a b f) :=
  measurable_indicator_of_continuousOn_matrix hf

private lemma bddAbove_restrictToIcc {r s : Type*} [Fintype r] [Fintype s] {a b : ℝ}
    {f : ℝ → Matrix r s ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    BddAbove ((fun t ↦ ‖restrictToIcc a b f t‖) '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn
    ((continuousOn_linfty_opNorm_matrix hf).congr fun t ht ↦ by
      simp [restrictToIcc, ht])).bddAbove

variable {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]

/-- **Theorem 1 (Coercive-$R$ Carathéodory stochastic Riccati existence and uniqueness)**:
on `[a, b]` with measurable bounded coefficients `(A, B, C, D, Q, R, M)`, positive-semidefinite
terminal matrix `F`, positive-semidefinite running cost block `fromBlocks Q M Mᵀ R`, and uniform
control coercivity `δ • 1 ≤ R t` (`δ > 0`), there exists a unique continuous positive-semidefinite
solution `P` of `IsStochRiccatiSolOn` on `[a, b]`. -/
theorem existsUnique_stochRiccati_of_uniformlyCoercive
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {F : Matrix n n ℝ} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hC_meas : ∀ k, Measurable (C k)) (hD_meas : ∀ k, Measurable (D k))
    (hQ_meas : Measurable Q) (hR_meas : Measurable R) (hM_meas : Measurable M)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hB_bdd : BddAbove ((fun s ↦ ‖B s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hD_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hR_bdd : BddAbove ((fun s ↦ ‖R s‖) '' Set.Icc a b))
    (hM_bdd : BddAbove ((fun s ↦ ‖M s‖) '' Set.Icc a b))
    (hF_psd : F.PosSemidef)
    (hblock_psd : ∀ s ∈ Set.Icc a b,
      (Matrix.fromBlocks (Q s) (M s) (M s)ᵀ (R s)).PosSemidef)
    (hR_coercive : ∀ s ∈ Set.Icc a b, δ • (1 : Matrix q q ℝ) ≤ R s) :
    ∃ P : ℝ → Matrix n n ℝ,
      (∀ t ∈ Set.Icc a b, (P t).PosSemidef) ∧
      IsStochRiccatiSolOn A B C D Q R M F a b P ∧
      (∀ P' : ℝ → Matrix n n ℝ, IsStochRiccatiSolOn A B C D Q R M F a b P' →
        (∀ t ∈ Set.Icc a b, (P' t).PosSemidef) → Set.EqOn P' P (Set.Icc a b)) := by
  classical
  have hhess_of_psd : ∀ (P₀ : ℝ → Matrix n n ℝ) (hP₀ : ∀ t ∈ Set.Icc a b, (P₀ t).PosSemidef),
      ∀ t ∈ Set.Icc a b,
        δ • (1 : Matrix q q ℝ) ≤ stochRiccatiHessian (R t) (fun k ↦ D k t) (P₀ t) :=
    fun P₀ hP₀ t ht ↦ (hR_coercive t ht).trans (le_add_of_nonneg_right (by
      rw [Matrix.le_iff, sub_zero]
      exact posSemidef_finset_sum fun k _ ↦ by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hP₀ t ht).conjTranspose_mul_mul_same (D k t)))
  obtain ⟨P, hP_psd, hP_hess, hP_sol⟩ := exists_stochRiccati_of_uniformHessian hab hδ
    hA_meas hB_meas hC_meas hD_meas hQ_meas hR_meas hM_meas
    hA_bdd hB_bdd hC_bdd hD_bdd hQ_bdd hR_bdd hM_bdd hF_psd hblock_psd
    (fun _ _ _ P₀ _ hP₀_psd _ _ ↦ hhess_of_psd P₀ hP₀_psd)
  refine ⟨P, hP_psd, hP_sol, fun P' hP' hP'_psd ↦ ?_⟩
  exact eqOn_of_isStochRiccatiSolOn hA_bdd hB_bdd hC_bdd hD_bdd hM_bdd hP' hP_sol hδ
    (fun t ht ↦ hhess_of_psd P' hP'_psd t ht) hP_hess

/-- **Continuous positive-definite specialization** of
`existsUnique_stochRiccati_of_uniformlyCoercive`, additionally yielding pointwise differentiability
(`HasDerivWithinAt`) on `[a, b]` when `(A, B, C, D, Q, R, M)` are continuous on `[a, b]`,
`F` and `fromBlocks Q M Mᵀ R` are positive semidefinite, and `R t` is pointwise positive
definite (`(R t).PosDef`) on `[a, b]`. -/
theorem existsUnique_stochRiccati_of_posDef_continuousOn
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {F : Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA_cont : ContinuousOn A (Set.Icc a b)) (hB_cont : ContinuousOn B (Set.Icc a b))
    (hC_cont : ∀ k, ContinuousOn (C k) (Set.Icc a b))
    (hD_cont : ∀ k, ContinuousOn (D k) (Set.Icc a b))
    (hQ_cont : ContinuousOn Q (Set.Icc a b)) (hR_cont : ContinuousOn R (Set.Icc a b))
    (hM_cont : ContinuousOn M (Set.Icc a b))
    (hF_psd : F.PosSemidef)
    (hblock_psd : ∀ s ∈ Set.Icc a b,
      (Matrix.fromBlocks (Q s) (M s) (M s)ᵀ (R s)).PosSemidef)
    (hR_pd : ∀ s ∈ Set.Icc a b, (R s).PosDef) :
    ∃ P : ℝ → Matrix n n ℝ,
      (∀ t ∈ Set.Icc a b, (P t).PosSemidef) ∧
      IsStochRiccatiSolOn A B C D Q R M F a b P ∧
      (∀ t ∈ Set.Icc a b, ∀ i j : n, HasDerivWithinAt (fun u ↦ P u i j)
        (-stochRiccatiRHS (A t) (B t) (fun k ↦ C k t) (fun k ↦ D k t)
          (Q t) (R t) (M t) (P t) i j) (Set.Icc a b) t) ∧
      (∀ P' : ℝ → Matrix n n ℝ, IsStochRiccatiSolOn A B C D Q R M F a b P' →
        (∀ t ∈ Set.Icc a b, (P' t).PosSemidef) → Set.EqOn P' P (Set.Icc a b)) := by
  classical
  obtain ⟨δ, hδ, hR_coercive⟩ := posDef_continuousOn_exists_smul_one_le hab hR_cont hR_pd
  obtain ⟨P, hP_psd, hP_sol_ext, hP_uniq_ext⟩ :=
    existsUnique_stochRiccati_of_uniformlyCoercive hab hδ
      (measurable_restrictToIcc hA_cont) (measurable_restrictToIcc hB_cont)
      (fun k ↦ measurable_restrictToIcc (hC_cont k))
      (fun k ↦ measurable_restrictToIcc (hD_cont k))
      (measurable_restrictToIcc hQ_cont) (measurable_restrictToIcc hR_cont)
      (measurable_restrictToIcc hM_cont)
      (bddAbove_restrictToIcc hA_cont) (bddAbove_restrictToIcc hB_cont)
      (fun k ↦ bddAbove_restrictToIcc (hC_cont k))
      (fun k ↦ bddAbove_restrictToIcc (hD_cont k))
      (bddAbove_restrictToIcc hQ_cont) (bddAbove_restrictToIcc hR_cont)
      (bddAbove_restrictToIcc hM_cont) hF_psd
      (fun s hs ↦ by simpa [restrictToIcc, hs] using hblock_psd s hs)
      (fun s hs ↦ by simpa [restrictToIcc, hs] using hR_coercive s hs)
  have hsol_iff (P' : ℝ → Matrix n n ℝ) :
      IsStochRiccatiSolOn (restrictToIcc a b A) (restrictToIcc a b B)
          (fun k ↦ restrictToIcc a b (C k)) (fun k ↦ restrictToIcc a b (D k))
          (restrictToIcc a b Q) (restrictToIcc a b R) (restrictToIcc a b M) F a b P' ↔
        IsStochRiccatiSolOn A B C D Q R M F a b P' := by
    have hrhs_eq : ∀ s ∈ Set.Icc a b,
        stochRiccatiRHS (restrictToIcc a b A s) (restrictToIcc a b B s)
          (fun k ↦ restrictToIcc a b (C k) s) (fun k ↦ restrictToIcc a b (D k) s)
          (restrictToIcc a b Q s) (restrictToIcc a b R s) (restrictToIcc a b M s) (P' s) =
        stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (Q s) (R s) (M s) (P' s) := fun s hs ↦ by simp [restrictToIcc, hs]
    refine ⟨fun h ↦ ⟨h.1, h.2.1, fun i j ↦ ?_, fun t ht i j ↦ ?_⟩,
      fun h ↦ ⟨h.1, h.2.1, fun i j ↦ ?_, fun t ht i j ↦ ?_⟩⟩
    · exact (h.2.2.1 i j).congr_fun (fun s hs ↦ congrArg (fun M ↦ M i j) (hrhs_eq s hs))
        measurableSet_Icc
    · rw [h.2.2.2 t ht i j]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.2] at hs
      exact congrArg (fun M ↦ M i j) (hrhs_eq s ⟨ht.1.trans hs.1, hs.2⟩)
    · exact (h.2.2.1 i j).congr_fun (fun s hs ↦ congrArg (fun M ↦ M i j) (hrhs_eq s hs).symm)
        measurableSet_Icc
    · rw [h.2.2.2 t ht i j]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.2] at hs
      exact congrArg (fun M ↦ M i j) (hrhs_eq s ⟨ht.1.trans hs.1, hs.2⟩).symm
  have hP_sol : IsStochRiccatiSolOn A B C D Q R M F a b P := (hsol_iff P).mp hP_sol_ext
  have hP_unit : ∀ t ∈ Set.Icc a b, IsUnit (stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)) :=
    fun t ht ↦ (posDef_of_smul_one_le hδ ((hR_coercive t ht).trans (le_add_of_nonneg_right (by
      rw [Matrix.le_iff, sub_zero]
      exact posSemidef_finset_sum fun k _ ↦ by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hP_psd t ht).conjTranspose_mul_mul_same (D k t))))).isUnit
  exact ⟨P, hP_psd, hP_sol, hP_sol.hasDerivWithinAt_of_continuousOn hA_cont hB_cont hC_cont hD_cont
    hQ_cont hR_cont hM_cont hP_unit, fun P' hP' hP'_psd ↦
    hP_uniq_ext P' ((hsol_iff P').mpr hP') hP'_psd⟩

/-- **Zero cross-term (`M = 0`) specialization** of
`existsUnique_stochRiccati_of_uniformlyCoercive` under separate `Q s ≥ 0` and `δ • 1 ≤ R s`
hypotheses. -/
theorem existsUnique_stochRiccati_of_uniformlyCoercive_zeroCross
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {F : Matrix n n ℝ} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hC_meas : ∀ k, Measurable (C k)) (hD_meas : ∀ k, Measurable (D k))
    (hQ_meas : Measurable Q) (hR_meas : Measurable R)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hB_bdd : BddAbove ((fun s ↦ ‖B s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hD_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hR_bdd : BddAbove ((fun s ↦ ‖R s‖) '' Set.Icc a b))
    (hF_psd : F.PosSemidef) (hQ_psd : ∀ s ∈ Set.Icc a b, (Q s).PosSemidef)
    (hR_coercive : ∀ s ∈ Set.Icc a b, δ • (1 : Matrix q q ℝ) ≤ R s) :
    ∃ P : ℝ → Matrix n n ℝ,
      (∀ t ∈ Set.Icc a b, (P t).PosSemidef) ∧
      IsStochRiccatiSolOn A B C D Q R 0 F a b P ∧
      (∀ P' : ℝ → Matrix n n ℝ, IsStochRiccatiSolOn A B C D Q R 0 F a b P' →
        (∀ t ∈ Set.Icc a b, (P' t).PosSemidef) → Set.EqOn P' P (Set.Icc a b)) := by
  classical
  have hblk : ∀ s ∈ Set.Icc a b,
      (Matrix.fromBlocks (Q s) (0 : Matrix n q ℝ) (0 : Matrix n q ℝ)ᵀ (R s)).PosSemidef := by
    intro s hs
    have hR_psd : (R s).PosSemidef := by
      have h1 : (δ • (1 : Matrix q q ℝ)).PosSemidef := (PosSemidef.one (R := ℝ)).smul hδ.le
      rw [← Matrix.nonneg_iff_posSemidef] at h1 ⊢
      exact h1.trans (hR_coercive s hs)
    simpa only [Matrix.transpose_zero] using
      posSemidef_fromBlocks_zero_iff.mpr ⟨hQ_psd s hs, hR_psd⟩
  exact existsUnique_stochRiccati_of_uniformlyCoercive hab hδ hA_meas hB_meas hC_meas hD_meas
    hQ_meas hR_meas measurable_const hA_bdd hB_bdd hC_bdd hD_bdd hQ_bdd hR_bdd
    ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩ hF_psd hblk hR_coercive

end CoerciveExistence

/-! ### 2. Singular-$R \succeq 0$ ($D$-Elliptic) Global Existence and Open-Loop Comparison -/

section SingularRAndComparison

open scoped Matrix.Norms.Operator

variable {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]

private lemma dotProduct_mulVec_sq_norm_le {r s : Type*} [Fintype r] [Fintype s]
    (A : Matrix r s ℝ) (x : s → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤
      (Fintype.card r : ℝ) * (Fintype.card s : ℝ) * ‖A‖ ^ 2 * (x ⬝ᵥ x) := by
  have hrow (i : r) : (A *ᵥ x) i ^ 2 ≤ (Fintype.card s : ℝ) * ‖A‖ ^ 2 * (x ⬝ᵥ x) := by
    have h1 : (A *ᵥ x) i ^ 2 ≤ (∑ j : s, A i j ^ 2) * (x ⬝ᵥ x) := by
      simpa only [Matrix.mulVec, dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) x
    have h2 : ∑ j : s, A i j ^ 2 ≤ (Fintype.card s : ℝ) * ‖A‖ ^ 2 := by
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      have hij : |A i j| ≤ ‖A‖ := by
        simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm A i j
      nlinarith [sq_abs (A i j), abs_nonneg (A i j)]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  calc (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ∑ i : r, (A *ᵥ x) i ^ 2 := by
        simp only [dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
    _ ≤ ∑ _i : r, ((Fintype.card s : ℝ) * ‖A‖ ^ 2 * (x ⬝ᵥ x)) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (Fintype.card r : ℝ) * (Fintype.card s : ℝ) * ‖A‖ ^ 2 * (x ⬝ᵥ x) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma closedLoop_matrix_coercive_shift
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : ι → Matrix n n ℝ} {D : ι → Matrix n q ℝ}
    {c : ℝ} (hc : 0 < c) (hD : c • (1 : Matrix q q ℝ) ≤ ∑ k : ι, (D k)ᵀ * D k)
    (K : Matrix q n ℝ) (x : n → ℝ) :
    0 ≤ x ⬝ᵥ (((A - B * K)ᵀ + (A - B * K) + ∑ k : ι, (C k - D k * K)ᵀ * (C k - D k * K)) *ᵥ x) +
      c⁻¹ * (((Bᵀ *ᵥ x + ∑ k : ι, (D k)ᵀ *ᵥ (C k *ᵥ x))) ⬝ᵥ
        (Bᵀ *ᵥ x + ∑ k : ι, (D k)ᵀ *ᵥ (C k *ᵥ x))) - 2 * (x ⬝ᵥ (A *ᵥ x)) := by
  let u : q → ℝ := -(K *ᵥ x)
  let v : q → ℝ := Bᵀ *ᵥ x + ∑ k : ι, (D k)ᵀ *ᵥ (C k *ᵥ x)
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  have hsq : 0 ≤ (Real.sqrt c • u + (Real.sqrt c)⁻¹ • v) ⬝ᵥ
      (Real.sqrt c • u + (Real.sqrt c)⁻¹ • v) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hsqrt : Real.sqrt c * (Real.sqrt c)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne'
  have hexp : (Real.sqrt c • u + (Real.sqrt c)⁻¹ • v) ⬝ᵥ
      (Real.sqrt c • u + (Real.sqrt c)⁻¹ • v) =
      c * (u ⬝ᵥ u) + 2 * (u ⬝ᵥ v) + c⁻¹ * (v ⬝ᵥ v) := by
    have hsq2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hinv2 : (Real.sqrt c)⁻¹ ^ 2 = c⁻¹ := by rw [inv_pow, hsq2]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, dotProduct_comm v u]
    ring_nf; rw [hsq2, hinv2, hsqrt]; ring
  have hu_dot : c * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((∑ k : ι, (D k)ᵀ * D k) *ᵥ u) := by
    have h0 := (Matrix.le_iff.mp hD).dotProduct_mulVec_nonneg u
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] using h0
  have hid : x ⬝ᵥ (((A - B * K)ᵀ + (A - B * K) +
        ∑ k : ι, (C k - D k * K)ᵀ * (C k - D k * K)) *ᵥ x) =
      2 * (x ⬝ᵥ (A *ᵥ x)) + 2 * (u ⬝ᵥ v) + u ⬝ᵥ ((∑ k : ι, (D k)ᵀ * D k) *ᵥ u) +
        ∑ k : ι, (C k *ᵥ x) ⬝ᵥ (C k *ᵥ x) := by
    have hK : K *ᵥ x = -u := by simp [u]
    have hbu : x ⬝ᵥ (B *ᵥ (K *ᵥ x)) = -(u ⬝ᵥ (Bᵀ *ᵥ x)) := by
      rw [hK, mulVec_neg, dotProduct_neg, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
    have h1 : x ⬝ᵥ ((A - B * K)ᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + u ⬝ᵥ (Bᵀ *ᵥ x) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, Matrix.sub_mulVec,
        dotProduct_sub, ← Matrix.mulVec_mulVec, hbu]
      ring
    have h2 : x ⬝ᵥ ((A - B * K) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + u ⬝ᵥ (Bᵀ *ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, hbu]
      ring
    have h3 (k : ι) : x ⬝ᵥ (((C k - D k * K)ᵀ * (C k - D k * K)) *ᵥ x) =
        (C k *ᵥ x) ⬝ᵥ (C k *ᵥ x) + 2 * (u ⬝ᵥ ((D k)ᵀ *ᵥ (C k *ᵥ x))) +
          u ⬝ᵥ (((D k)ᵀ * D k) *ᵥ u) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, hK, mulVec_neg]
      have hd : (C k *ᵥ x) ⬝ᵥ (D k *ᵥ u) = u ⬝ᵥ ((D k)ᵀ *ᵥ (C k *ᵥ x)) := by
        rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
      have hdd : (D k *ᵥ u) ⬝ᵥ (D k *ᵥ u) = u ⬝ᵥ (((D k)ᵀ * D k) *ᵥ u) := by
        symm; rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp only [sub_neg_eq_add, add_dotProduct, dotProduct_add, hd, dotProduct_comm (D k *ᵥ u),
        hdd]
      ring
    simp only [add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum, h1, h2]
    simp_rw [h3]
    simp only [v, dotProduct_add, dotProduct_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hC_nn : 0 ≤ ∑ k : ι, (C k *ᵥ x) ⬝ᵥ (C k *ᵥ x) :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  linarith [hsq, hu_dot, hC_nn, hexp]

private lemma closedLoop_smul_one_le [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {F : Matrix n n ℝ} {a b α c : ℝ}
    (_hab : a ≤ b) (hα : 0 < α) (hc : 0 < c)
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hC_meas : ∀ k, Measurable (C k)) (hD_meas : ∀ k, Measurable (D k))
    (hQ_meas : Measurable Q) (hR_meas : Measurable R) (hM_meas : Measurable M)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hB_bdd : BddAbove ((fun s ↦ ‖B s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hD_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hR_bdd : BddAbove ((fun s ↦ ‖R s‖) '' Set.Icc a b))
    (hM_bdd : BddAbove ((fun s ↦ ‖M s‖) '' Set.Icc a b))
    (hF_le : α • (1 : Matrix n n ℝ) ≤ F)
    (hblock_psd : ∀ s ∈ Set.Icc a b,
      (Matrix.fromBlocks (Q s) (M s) (M s)ᵀ (R s)).PosSemidef)
    (hD_ell : ∀ s ∈ Set.Icc a b, c • (1 : Matrix q q ℝ) ≤ ∑ k : ι, (D k s)ᵀ * D k s) :
    ∃ γ : ℝ, 0 ≤ γ ∧
      ∀ (t₁ : ℝ), t₁ ∈ Set.Icc a b →
      ∀ (K : ℝ → Matrix q n ℝ), Measurable K → BddAbove ((fun s ↦ ‖K s‖) '' Set.Icc t₁ b) →
      ∀ (P : ℝ → Matrix n n ℝ), ContinuousOn P (Set.Icc t₁ b) →
      (∀ i j : n, IntegrableOn (fun s ↦ stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (K s) (P s) i j) (Set.Icc t₁ b)) →
      (∀ t ∈ Set.Icc t₁ b, ∀ i j : n,
        P t i j = F i j + ∫ s in t..b, stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s)
          (fun k ↦ D k s) (Q s) (R s) (M s) (K s) (P s) i j) →
      ∀ t ∈ Set.Icc t₁ b, (α * Real.exp (-γ * (b - a))) • (1 : Matrix n n ℝ) ≤ P t := by
  let MA := max 0 (sSup ((fun s ↦ ‖A s‖) '' Set.Icc a b))
  let MB := max 0 (sSup ((fun s ↦ ‖B s‖) '' Set.Icc a b))
  let MC (k : ι) := max 0 (sSup ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
  let MD (k : ι) := max 0 (sSup ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
  let c_n : ℝ := Fintype.card n
  let c_q : ℝ := Fintype.card q
  let c_ι : ℝ := Fintype.card ι
  let C_v : ℝ := (1 + c_ι) * (c_q * c_n * (c_n * MB) ^ 2 +
    ∑ k : ι, (c_q * c_n * (c_n * MD k) ^ 2) * (c_n * c_n * MC k ^ 2))
  let γ : ℝ := c⁻¹ * C_v + (1 + c_n * c_n * MA ^ 2)
  have hMA_nn : 0 ≤ MA := le_max_left 0 _
  have hMB_nn : 0 ≤ MB := le_max_left 0 _
  have hMC_nn (k : ι) : 0 ≤ MC k := le_max_left 0 _
  have hMD_nn (k : ι) : 0 ≤ MD k := le_max_left 0 _
  have hγ_nn : 0 ≤ γ := by positivity
  refine ⟨γ, hγ_nn, fun t₁ ht₁ K hKm hKb P hP_cont hP_int hP_eq t₀ ht₀ ↦ ?_⟩
  have hsub1 : Set.Icc t₁ b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left ht₁.1
  have hQ_symm (s : ℝ) (hs : s ∈ Set.Icc a b) : (Q s).IsSymm := by
    simpa [Matrix.IsSymm, Matrix.fromBlocks_transpose] using
      congrArg Matrix.toBlocks₁₁ (hblock_psd s hs).isHermitian.eq
  have hR_symm (s : ℝ) (hs : s ∈ Set.Icc a b) : (R s).IsSymm := by
    simpa [Matrix.IsSymm, Matrix.fromBlocks_transpose] using
      congrArg Matrix.toBlocks₂₂ (hblock_psd s hs).isHermitian.eq
  let A_cl : ℝ → Matrix n n ℝ := fun s ↦ A s - B s * K s
  let C_cl : ι → ℝ → Matrix n n ℝ := fun k s ↦ C k s - D k s * K s
  let Q_cl : ℝ → Matrix n n ℝ := fun s ↦ stochRiccatiClosedLoopQ (Q s) (R s) (M s) (K s)
  obtain ⟨hAcl_m, hCcl_m, hQcl_m, hAcl_b, hCcl_b, hQcl_b⟩ := closedLoop_data_meas_bdd
    hA_meas hB_meas hC_meas hD_meas hQ_meas hR_meas hM_meas
    (hA_bdd.mono (Set.image_mono hsub1)) (hB_bdd.mono (Set.image_mono hsub1))
    (fun k ↦ (hC_bdd k).mono (Set.image_mono hsub1))
    (fun k ↦ (hD_bdd k).mono (Set.image_mono hsub1))
    (hQ_bdd.mono (Set.image_mono hsub1)) (hR_bdd.mono (Set.image_mono hsub1))
    (hM_bdd.mono (Set.image_mono hsub1)) hKm hKb
  let φ (s : ℝ) : ℝ := α * Real.exp (-γ * (b - s))
  let G_cl (s : ℝ) : Matrix n n ℝ :=
    (A_cl s)ᵀ + A_cl s + ∑ k : ι, (C_cl k s)ᵀ * C_cl k s + γ • (1 : Matrix n n ℝ)
  let Q_W (s : ℝ) : Matrix n n ℝ := Q_cl s + φ s • G_cl s
  let W (s : ℝ) : Matrix n n ℝ := P s - φ s • (1 : Matrix n n ℝ)
  have hG_psd (s : ℝ) (hs : s ∈ Set.Icc t₁ b) : (G_cl s).PosSemidef := by
    have hsab : s ∈ Set.Icc a b := hsub1 hs
    have hG_symm : (G_cl s).IsSymm := by
      simp only [G_cl, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose,
        Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one]
      abel
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hG_symm) fun x ↦ ?_
    have h1 := closedLoop_matrix_coercive_shift
      (A := A s) (B := B s) (C := fun k ↦ C k s) (D := fun k ↦ D k s) hc (hD_ell s hsab) (K s) x
    let v : q → ℝ := (B s)ᵀ *ᵥ x + ∑ k : ι, (D k s)ᵀ *ᵥ (C k s *ᵥ x)
    have hA_le : ‖A s‖ ≤ MA := (le_csSup hA_bdd ⟨s, hsab, rfl⟩).trans (le_max_right _ _)
    have hB_le : ‖B s‖ ≤ MB := (le_csSup hB_bdd ⟨s, hsab, rfl⟩).trans (le_max_right _ _)
    have hC_le (k : ι) : ‖C k s‖ ≤ MC k :=
      (le_csSup (hC_bdd k) ⟨s, hsab, rfl⟩).trans (le_max_right _ _)
    have hD_le (k : ι) : ‖D k s‖ ≤ MD k :=
      (le_csSup (hD_bdd k) ⟨s, hsab, rfl⟩).trans (le_max_right _ _)
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hBT_bnd : ((B s)ᵀ *ᵥ x) ⬝ᵥ ((B s)ᵀ *ᵥ x) ≤ c_q * c_n * (c_n * MB) ^ 2 * (x ⬝ᵥ x) := by
      have hBT : ‖(B s)ᵀ‖ ≤ c_n * MB := (linfty_opNorm_transpose_le (B s)).trans
        (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _))
      exact (dotProduct_mulVec_sq_norm_le (B s)ᵀ x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (B s)ᵀ, hMB_nn]) hBT)
          (by positivity)) hxx)
    have hDC_bnd (k : ι) : ((D k s)ᵀ *ᵥ (C k s *ᵥ x)) ⬝ᵥ ((D k s)ᵀ *ᵥ (C k s *ᵥ x)) ≤
        (c_q * c_n * (c_n * MD k) ^ 2) * (c_n * c_n * MC k ^ 2) * (x ⬝ᵥ x) := by
      have hDT : ‖(D k s)ᵀ‖ ≤ c_n * MD k := (linfty_opNorm_transpose_le (D k s)).trans
        (mul_le_mul_of_nonneg_left (hD_le k) (Nat.cast_nonneg _))
      have hCk := dotProduct_mulVec_sq_norm_le (C k s) x
      have hCk2 : (C k s *ᵥ x) ⬝ᵥ (C k s *ᵥ x) ≤ c_n * c_n * MC k ^ 2 * (x ⬝ᵥ x) := hCk.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [norm_nonneg (C k s), hMC_nn k]) (hC_le k)) (by positivity)) hxx)
      exact (dotProduct_mulVec_sq_norm_le (D k s)ᵀ (C k s *ᵥ x)).trans (le_trans
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [norm_nonneg (D k s)ᵀ, hMD_nn k]) hDT)
          (by positivity)) hCk2 (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (by positivity))
        (le_of_eq (by ring)))
    have hv_bnd : v ⬝ᵥ v ≤ C_v * (x ⬝ᵥ x) := by
      let f : Option ι → q → ℝ :=
        fun o ↦ Option.elim o ((B s)ᵀ *ᵥ x) fun k ↦ (D k s)ᵀ *ᵥ (C k s *ᵥ x)
      have hv_sum : v = fun i ↦ ∑ o : Option ι, f o i := by
        ext i; simp [v, f, Fintype.sum_option]
      have hopt_pt (i : q) : (∑ o : Option ι, f o i) ^ 2 ≤
          (1 + c_ι) * (f none i ^ 2 + ∑ k : ι, f (some k) i ^ 2) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Option ι))
          (fun _ ↦ (1 : ℝ)) (fun o ↦ f o i)
        have hcard : (∑ _o : Option ι, (1 : ℝ) ^ 2) = 1 + c_ι := by
          simp [c_ι, add_comm]
        have hsum : (∑ o : Option ι, f o i ^ 2) =
            f none i ^ 2 + ∑ k : ι, f (some k) i ^ 2 := by
          rw [Fintype.sum_option]
        have h1f : (∑ o : Option ι, 1 * f o i) = ∑ o : Option ι, f o i := by
          simp only [one_mul]
        rw [h1f, hcard, hsum] at hcs
        exact hcs
      have hopt : v ⬝ᵥ v ≤ (1 + c_ι) * (((B s)ᵀ *ᵥ x) ⬝ᵥ ((B s)ᵀ *ᵥ x) +
          ∑ k : ι, ((D k s)ᵀ *ᵥ (C k s *ᵥ x)) ⬝ᵥ ((D k s)ᵀ *ᵥ (C k s *ᵥ x))) := by
        calc v ⬝ᵥ v = ∑ i : q, (∑ o : Option ι, f o i) ^ 2 := by
              simp only [dotProduct, hv_sum, sq]
          _ ≤ ∑ i : q, (1 + c_ι) * (f none i ^ 2 + ∑ k : ι, f (some k) i ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hopt_pt i
          _ = (1 + c_ι) * (((B s)ᵀ *ᵥ x) ⬝ᵥ ((B s)ᵀ *ᵥ x) +
                ∑ k : ι, ((D k s)ᵀ *ᵥ (C k s *ᵥ x)) ⬝ᵥ ((D k s)ᵀ *ᵥ (C k s *ᵥ x))) := by
              simp only [f, Option.elim_none, Option.elim_some, dotProduct, sq,
                ← Finset.mul_sum, Finset.sum_add_distrib]
              rw [Finset.sum_comm]
      exact hopt.trans ((mul_le_mul_of_nonneg_left (add_le_add hBT_bnd
        (Finset.sum_le_sum fun k _ ↦ hDC_bnd k)) (by positivity)).trans_eq (by
          simp only [C_v, ← Finset.sum_mul]; ring))
    have hAx : -(2 * (x ⬝ᵥ (A s *ᵥ x))) ≤ (1 + c_n * c_n * MA ^ 2) * (x ⬝ᵥ x) := by
      have hsq : 0 ≤ (x + A s *ᵥ x) ⬝ᵥ (x + A s *ᵥ x) :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hAn := (dotProduct_mulVec_sq_norm_le (A s) x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [norm_nonneg (A s), hMA_nn]) hA_le)
          (by positivity)) hxx)
      simp only [add_dotProduct, dotProduct_add, dotProduct_comm (A s *ᵥ x) x] at hsq
      linarith
    have hc_inv_v : c⁻¹ * (v ⬝ᵥ v) ≤ c⁻¹ * C_v * (x ⬝ᵥ x) :=
      (mul_le_mul_of_nonneg_left hv_bnd (by positivity)).trans_eq (by ring)
    have hG_eval : x ⬝ᵥ (G_cl s *ᵥ x) = x ⬝ᵥ (((A_cl s)ᵀ + A_cl s +
        ∑ k : ι, (C_cl k s)ᵀ * C_cl k s) *ᵥ x) + γ * (x ⬝ᵥ x) := by
      simp [G_cl, add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    rw [star_trivial, hG_eval]
    dsimp only [A_cl, C_cl, γ]
    rw [add_mul]
    dsimp only [v] at hc_inv_v
    linarith [h1, hAx, hc_inv_v]
  have hQ_W_psd (s : ℝ) (hs : s ∈ Set.Icc t₁ b) : (Q_W s).PosSemidef :=
    (posSemidef_stochRiccatiClosedLoopQ (hQ_symm s (hsub1 hs)) (hR_symm s (hsub1 hs))
      (hblock_psd s (hsub1 hs)) (K s)).add ((hG_psd s hs).smul (by positivity))
  have hQW_m : Measurable Q_W := by
    have hφm : Measurable φ := measurable_const.mul ((measurable_const.mul
      (measurable_const.sub measurable_id)).exp)
    have hGm : Measurable G_cl := Matrix.measurable_iff.mpr fun i j ↦ by
      simp only [G_cl, Matrix.add_apply, Matrix.transpose_apply, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((hAcl_m.eval_matrix.add hAcl_m.eval_matrix).add (Finset.measurable_sum Finset.univ
        fun k _ ↦ Finset.measurable_sum Finset.univ fun r _ ↦
          (hCcl_m k).eval_matrix.mul (hCcl_m k).eval_matrix)).add measurable_const
    exact Matrix.measurable_iff.mpr fun i j ↦ hQcl_m.eval_matrix.add (hφm.mul hGm.eval_matrix)
  have hQW_b : BddAbove ((fun s ↦ ‖Q_W s‖) '' Set.Icc t₁ b) := by
    obtain ⟨MQcl, hMQcl⟩ := hQcl_b
    obtain ⟨MAcl, hMAcl⟩ := hAcl_b
    let MCcl (k : ι) := max 0 (sSup ((fun s ↦ ‖C_cl k s‖) '' Set.Icc t₁ b))
    refine ⟨MQcl + α * ((c_n + 1) * max 0 MAcl + (∑ k : ι, c_n * MCcl k * MCcl k) + γ * 1), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hφ_le : φ s ≤ α := mul_le_of_le_one_right hα.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_nn)
        (sub_nonneg.mpr hs.2)))
    have hA_le : ‖A_cl s‖ ≤ max 0 MAcl := (hMAcl ⟨s, hs, rfl⟩).trans (le_max_right 0 _)
    have hAT_le : ‖(A_cl s)ᵀ‖ ≤ c_n * max 0 MAcl :=
      (linfty_opNorm_transpose_le (A_cl s)).trans
        (mul_le_mul_of_nonneg_left hA_le (Nat.cast_nonneg _))
    have hC_le (k : ι) : ‖C_cl k s‖ ≤ MCcl k :=
      (le_csSup (hCcl_b k) ⟨s, hs, rfl⟩).trans (le_max_right 0 _)
    have hCp (k : ι) : ‖(C_cl k s)ᵀ * C_cl k s‖ ≤ c_n * MCcl k * MCcl k :=
      (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((linfty_opNorm_transpose_le _).trans
        (mul_le_mul_of_nonneg_left (hC_le k) (Nat.cast_nonneg _))) (hC_le k) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (le_max_left 0 _)))
    have h1_le : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.linfty_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ norm_one.le
    have hG_le : ‖G_cl s‖ ≤ (c_n + 1) * max 0 MAcl + (∑ k : ι, c_n * MCcl k * MCcl k) + γ * 1 := by
      have hAs : ‖(A_cl s)ᵀ + A_cl s‖ ≤ (c_n + 1) * max 0 MAcl :=
        (norm_add_le _ _).trans ((add_le_add hAT_le hA_le).trans_eq (by ring))
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hAs
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hCp k))))
        ((norm_smul γ (1 : Matrix n n ℝ)).trans_le (by
          rw [Real.norm_of_nonneg hγ_nn]
          exact mul_le_mul_of_nonneg_left h1_le hγ_nn)))
    exact (norm_add_le _ _).trans (add_le_add (hMQcl ⟨s, hs, rfl⟩)
      ((norm_smul (φ s) (G_cl s)).trans_le (by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul hφ_le hG_le (norm_nonneg _) hα.le)))
  have hW_id (s : ℝ) : linearLyapItoRHS A_cl C_cl Q_W s (W s) =
      stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (Q s) (R s) (M s) (K s) (P s) + (γ * φ s) • (1 : Matrix n n ℝ) := by
    have h1 : (A_cl s)ᵀ * W s + W s * A_cl s = (A_cl s)ᵀ * P s + P s * A_cl s -
        φ s • ((A_cl s)ᵀ + A_cl s) := by
      simp [W, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have h2 : ∑ k : ι, (C_cl k s)ᵀ * W s * C_cl k s =
        (∑ k : ι, (C_cl k s)ᵀ * P s * C_cl k s) -
          φ s • ∑ k : ι, (C_cl k s)ᵀ * C_cl k s := by
      simp [W, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, Finset.smul_sum]
    rw [linearLyapItoRHS_def, stochRiccatiClosedLoopRHS_def, add_assoc (Q_W s), h1, h2]
    ext i j
    simp [Q_W, G_cl, Q_cl, A_cl, C_cl, stochRiccatiClosedLoopQ_def]
    ring
  have hφ_int (t : ℝ) : IntervalIntegrable (fun s ↦ γ * φ s) volume t b :=
    (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))))).continuousOn.intervalIntegrable
  have hW_int (i j : n) :
      IntegrableOn (fun s ↦ linearLyapItoRHS A_cl C_cl Q_W s (W s) i j) (Set.Icc t₁ b) := by
    simp_rw [hW_id]
    refine (hP_int i j).add (((continuousOn_const.mul (continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (continuousOn_const.sub continuousOn_id))))).mul
      continuousOn_const).integrableOn_Icc)
  have hW_cont : ContinuousOn W (Set.Icc t₁ b) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    exact ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
      hP_cont)).sub (((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))).mul
        continuousOn_const))
  have hW_eq (t : ℝ) (ht : t ∈ Set.Icc t₁ b) (i j : n) :
      W t i j = (F - α • (1 : Matrix n n ℝ)) i j +
        ∫ s in t..b, linearLyapItoRHS A_cl C_cl Q_W s (W s) i j := by
    simp_rw [hW_id, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_add
      ((_root_.intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        ((hP_int i j).mono_set (Set.Icc_subset_Icc ht.1 le_rfl)))
      ((hφ_int t).mul_const ((1 : Matrix n n ℝ) i j))]
    rw [intervalIntegral.integral_mul_const]
    have hφ_deriv (s : ℝ) : HasDerivAt φ (γ * φ s) s := by
      have h1 : HasDerivAt (fun s ↦ -γ * (b - s)) γ s := by
        simpa using ((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul (-γ)
      have h2 : HasDerivAt φ (α * (Real.exp (-γ * (b - s)) * γ)) s := (h1.exp).const_mul α
      convert h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s) (hφ_int t)]
    have hφb : φ b = α := by simp [φ]
    simp only [W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hφb, hP_eq t ht i j]
    ring
  have hW_psd := posSemidef_of_backward_linearLyapIto ht₁.2 hAcl_m hCcl_m hQW_m
    hAcl_b hCcl_b hQW_b (Matrix.le_iff.mp hF_le) hQ_W_psd hW_cont hW_int hW_eq t₀ ht₀
  have hφ_lb : α * Real.exp (-γ * (b - a)) ≤ φ t₀ := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hα.le
    nlinarith [ht₁.1, ht₀.1]
  calc (α * Real.exp (-γ * (b - a))) • (1 : Matrix n n ℝ)
      ≤ φ t₀ • (1 : Matrix n n ℝ) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact (PosSemidef.one (R := ℝ)).smul (sub_nonneg.mpr hφ_lb)
    _ ≤ P t₀ := by rwa [Matrix.le_iff]

private lemma measurable_gain_from_continuousOn
    {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ} {D : ι → ℝ → Matrix n q ℝ}
    {R : ℝ → Matrix q q ℝ} {M : ℝ → Matrix n q ℝ} {P : ℝ → Matrix n n ℝ}
    {t₁ b : ℝ} (hB_m : Measurable B) (hC_m : ∀ k, Measurable (C k))
    (hD_m : ∀ k, Measurable (D k)) (hR_m : Measurable R) (hM_m : Measurable M)
    (hP_cont : ContinuousOn P (Set.Icc t₁ b)) :
    Measurable (fun s ↦ if s ∈ Set.Icc t₁ b then
      stochRiccatiGain (B s) (fun k ↦ C k s) (fun k ↦ D k s) (M s) (R s) (P s) else 0) := by
  let P_ext : ℝ → Matrix n n ℝ := fun s ↦ if s ∈ Set.Icc t₁ b then P s else 0
  have hPext : Measurable P_ext := measurable_indicator_of_continuousOn_matrix hP_cont
  have hHm : Measurable (fun s ↦ stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s)) :=
    Matrix.measurable_iff.mpr fun i j ↦ by
      simp only [stochRiccatiHessian_def, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact (hR_m.eval_matrix (i := i) (j := j)).add
        (Finset.measurable_sum (Finset.univ : Finset ι) fun k _ ↦
          Finset.measurable_sum (Finset.univ : Finset n) fun r _ ↦
            (Finset.measurable_sum (Finset.univ : Finset n) fun u _ ↦
              ((hD_m k).eval_matrix (i := u) (j := i)).mul
                (hPext.eval_matrix (i := u) (j := r))).mul
              ((hD_m k).eval_matrix (i := r) (j := j)))
  have hHinv : Measurable (fun s ↦ (stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s))⁻¹) := by
    have heq : (fun s ↦ (stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s))⁻¹) =
        fun s ↦ (stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s)).det⁻¹ •
          (stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s)).adjugate := by
      ext s i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    have hdet : Measurable (fun s ↦ (stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s)).det) := by
      simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact Finset.measurable_sum (Finset.univ : Finset (Equiv.Perm q)) fun σ _ ↦
        measurable_const.mul (Finset.measurable_prod Finset.univ fun k _ ↦ hHm.eval_matrix)
    have hadj : Measurable
        (fun s ↦ (stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s)).adjugate i j) := by
      simp_rw [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul,
        Matrix.updateRow_apply]
      refine Finset.measurable_sum (Finset.univ : Finset (Equiv.Perm q)) fun σ _ ↦
        measurable_const.mul (Finset.measurable_prod (Finset.univ : Finset q) fun k _ ↦ ?_)
      by_cases hk : σ k = j
      · simp only [hk, ↓reduceIte]; exact measurable_const
      · simp only [hk, ↓reduceIte]; exact hHm.eval_matrix
    have hdet_inv :
        Measurable (fun s ↦ (stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s)).det⁻¹) :=
      hdet.inv
    have hprod : Measurable (fun s ↦
        (stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s)).det⁻¹ *
          (stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s)).adjugate i j) :=
      hdet_inv.mul hadj
    simpa only [Matrix.smul_apply, smul_eq_mul] using hprod
  have hGm : Measurable
      (fun s ↦ stochRiccatiCross (B s) (fun k ↦ C k s) (fun k ↦ D k s) (M s) (P_ext s)) :=
    Matrix.measurable_iff.mpr fun i j ↦ by
      simp only [stochRiccatiCross_def, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact ((Finset.measurable_sum (Finset.univ : Finset n) fun r _ ↦
        (hB_m.eval_matrix (i := r) (j := i)).mul (hPext.eval_matrix (i := r) (j := j))).add
        (Finset.measurable_sum (Finset.univ : Finset ι) fun k _ ↦
          Finset.measurable_sum (Finset.univ : Finset n) fun r _ ↦
            (Finset.measurable_sum (Finset.univ : Finset n) fun u _ ↦
              ((hD_m k).eval_matrix (i := u) (j := i)).mul
                (hPext.eval_matrix (i := u) (j := r))).mul
              ((hC_m k).eval_matrix (i := r) (j := j)))).add
        (hM_m.eval_matrix (i := j) (j := i))
  have heq_ext : (fun s ↦ if s ∈ Set.Icc t₁ b then
      stochRiccatiGain (B s) (fun k ↦ C k s) (fun k ↦ D k s) (M s) (R s) (P s) else 0) =
      (fun s ↦ if s ∈ Set.Icc t₁ b then
        stochRiccatiGain (B s) (fun k ↦ C k s) (fun k ↦ D k s) (M s) (R s) (P_ext s) else 0) := by
    ext s i j; dsimp only [P_ext]; split_ifs <;> rfl
  rw [heq_ext]
  refine Measurable.ite measurableSet_Icc (Matrix.measurable_iff.mpr fun i j ↦ ?_) measurable_const
  simp_rw [stochRiccatiGain_def, Matrix.mul_apply]
  exact Finset.measurable_sum (Finset.univ : Finset q) fun r _ ↦
    (hHinv.eval_matrix (i := i) (j := r)).mul (hGm.eval_matrix (i := r) (j := j))

/-- **Theorem 2 (Singular-$R \succeq 0$ / $D$-elliptic Carathéodory stochastic Riccati existence
and uniqueness)**: on `[a, b]` with measurable bounded coefficients, positive-semidefinite
running cost block, uniformly positive-definite terminal cost `α • 1 ≤ F` (`α > 0`), and
uniformly elliptic control diffusion `c • 1 ≤ ∑ k, (D k s)ᵀ * D k s` (`c > 0`), there exists a
unique continuous positive-semidefinite solution `P` of `IsStochRiccatiSolOn` on `[a, b]`.
Moreover `P` stays uniformly positive definite (`β • 1 ≤ P t` for some `β > 0`) on `[a, b]`,
even when `R` is identically zero or singular. -/
theorem existsUnique_stochRiccati_of_D_elliptic [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {F : Matrix n n ℝ} {a b α c : ℝ}
    (hab : a ≤ b) (hα : 0 < α) (hc : 0 < c)
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hC_meas : ∀ k, Measurable (C k)) (hD_meas : ∀ k, Measurable (D k))
    (hQ_meas : Measurable Q) (hR_meas : Measurable R) (hM_meas : Measurable M)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hB_bdd : BddAbove ((fun s ↦ ‖B s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hD_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hR_bdd : BddAbove ((fun s ↦ ‖R s‖) '' Set.Icc a b))
    (hM_bdd : BddAbove ((fun s ↦ ‖M s‖) '' Set.Icc a b))
    (hF_le : α • (1 : Matrix n n ℝ) ≤ F)
    (hblock_psd : ∀ s ∈ Set.Icc a b,
      (Matrix.fromBlocks (Q s) (M s) (M s)ᵀ (R s)).PosSemidef)
    (hD_ell : ∀ s ∈ Set.Icc a b, c • (1 : Matrix q q ℝ) ≤ ∑ k : ι, (D k s)ᵀ * D k s) :
    ∃ P : ℝ → Matrix n n ℝ,
      (∃ β : ℝ, 0 < β ∧ ∀ t ∈ Set.Icc a b, β • (1 : Matrix n n ℝ) ≤ P t) ∧
      IsStochRiccatiSolOn A B C D Q R M F a b P ∧
      (∀ P' : ℝ → Matrix n n ℝ, IsStochRiccatiSolOn A B C D Q R M F a b P' →
        (∀ t ∈ Set.Icc a b, (P' t).PosSemidef) → Set.EqOn P' P (Set.Icc a b)) := by
  obtain ⟨γ, hγ_nn, hcl_lb⟩ := closedLoop_smul_one_le hab hα hc hA_meas hB_meas hC_meas hD_meas
    hQ_meas hR_meas hM_meas hA_bdd hB_bdd hC_bdd hD_bdd hQ_bdd hR_bdd hM_bdd
    hF_le hblock_psd hD_ell
  let β : ℝ := α * Real.exp (-γ * (b - a))
  have hβ : 0 < β := mul_pos hα (Real.exp_pos _)
  have hβ_le_α : β ≤ α := mul_le_of_le_one_right hα.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_nn)
      (sub_nonneg.mpr hab)))
  have hδ : 0 < c * β := mul_pos hc hβ
  have hF_psd : F.PosSemidef := by
    have h1 : (α • (1 : Matrix n n ℝ)).PosSemidef := (PosSemidef.one (R := ℝ)).smul hα.le
    rw [← Matrix.nonneg_iff_posSemidef] at h1 ⊢
    exact h1.trans hF_le
  have hQ_symm (s : ℝ) (hs : s ∈ Set.Icc a b) : (Q s).IsSymm := by
    simpa [Matrix.IsSymm, Matrix.fromBlocks_transpose] using
      congrArg Matrix.toBlocks₁₁ (hblock_psd s hs).isHermitian.eq
  have hR_symm (s : ℝ) (hs : s ∈ Set.Icc a b) : (R s).IsSymm := by
    simpa [Matrix.IsSymm, Matrix.fromBlocks_transpose] using
      congrArg Matrix.toBlocks₂₂ (hblock_psd s hs).isHermitian.eq
  have hR_psd (s : ℝ) (hs : s ∈ Set.Icc a b) : (R s).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (hR_symm s hs))
      fun u ↦ ?_
    have h0 := (hblock_psd s hs).dotProduct_mulVec_nonneg (Sum.elim 0 u)
    simpa [star_trivial, Matrix.fromBlocks, dotProduct, Matrix.mulVec,
      Fintype.sum_sum_type] using h0
  have hH_of_P {t : ℝ} (ht : t ∈ Set.Icc a b) {P₀ : Matrix n n ℝ} {η : ℝ} (hη : 0 ≤ η)
      (hP₀ : η • (1 : Matrix n n ℝ) ≤ P₀) :
      (c * η) • (1 : Matrix q q ℝ) ≤ stochRiccatiHessian (R t) (fun k ↦ D k t) P₀ := by
    have hDsum : (c * η) • (1 : Matrix q q ℝ) ≤ ∑ k : ι, (D k t)ᵀ * P₀ * D k t := by
      have h1 : (c * η) • (1 : Matrix q q ℝ) ≤ η • ∑ k : ι, (D k t)ᵀ * D k t := by
        rw [mul_comm c η, mul_smul, Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp (hD_ell t ht)).smul hη
      refine h1.trans ?_
      rw [Matrix.le_iff, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine posSemidef_finset_sum fun k _ ↦ ?_
      have heq : (D k t)ᵀ * P₀ * D k t - η • ((D k t)ᵀ * D k t) =
          (D k t)ᵀ * (P₀ - η • 1) * D k t := by
        simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [heq]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hP₀).conjTranspose_mul_mul_same (D k t)
    calc (c * η) • (1 : Matrix q q ℝ) ≤ ∑ k : ι, (D k t)ᵀ * P₀ * D k t := hDsum
      _ = 0 + ∑ k : ι, (D k t)ᵀ * P₀ * D k t := (zero_add _).symm
      _ ≤ R t + ∑ k : ι, (D k t)ᵀ * P₀ * D k t :=
          add_le_add ((Matrix.le_iff.mpr (by simpa using hR_psd t ht))) le_rfl
  obtain ⟨P, hP_psd, hP_hess, hP_sol⟩ := exists_stochRiccati_of_uniformHessian hab hδ
    hA_meas hB_meas hC_meas hD_meas hQ_meas hR_meas hM_meas
    hA_bdd hB_bdd hC_bdd hD_bdd hQ_bdd hR_bdd hM_bdd hF_psd hblock_psd
    (fun K hKm hKb P₀ hP₀_c _ hP₀_i hP₀_e t ht ↦
      hH_of_P ht hβ.le (hcl_lb a (left_mem_Icc.mpr hab) K hKm hKb P₀ hP₀_c hP₀_i hP₀_e t ht))
  have gain_sub {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) {P₀ : ℝ → Matrix n n ℝ}
      (hP₀_sol : IsStochRiccatiSolOn A B C D Q R M F a b P₀)
      (hP₀_symm : ∀ s ∈ Set.Icc t₁ b, (P₀ s).IsSymm)
      {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
      (hH₀ : ∀ s ∈ Set.Icc t₁ b,
        δ₀ • (1 : Matrix q q ℝ) ≤ stochRiccatiHessian (R s) (fun k ↦ D k s) (P₀ s)) :
      ∀ t ∈ Set.Icc t₁ b, β • (1 : Matrix n n ℝ) ≤ P₀ t := by
    let K' (s : ℝ) : Matrix q n ℝ := if s ∈ Set.Icc t₁ b then
      stochRiccatiGain (B s) (fun k ↦ C k s) (fun k ↦ D k s) (M s) (R s) (P₀ s) else 0
    have hK'm : Measurable K' := measurable_gain_from_continuousOn hB_meas hC_meas hD_meas hR_meas
      hM_meas (hP₀_sol.2.1.mono (Set.Icc_subset_Icc_left ht₁.1))
    have hK'b : BddAbove ((fun s ↦ ‖K' s‖) '' Set.Icc t₁ b) := by
      obtain ⟨MB, hMB⟩ := hB_bdd
      obtain ⟨MM, hMM⟩ := hM_bdd
      have hMC (k : ι) : ∃ MCk, ∀ s ∈ Set.Icc a b, ‖C k s‖ ≤ MCk := by
        obtain ⟨x, hx⟩ := hC_bdd k; exact ⟨x, fun s hs ↦ hx ⟨s, hs, rfl⟩⟩
      choose MC hMC using hMC
      have hMD (k : ι) : ∃ MDk, ∀ s ∈ Set.Icc a b, ‖D k s‖ ≤ MDk := by
        obtain ⟨x, hx⟩ := hD_bdd k; exact ⟨x, fun s hs ↦ hx ⟨s, hs, rfl⟩⟩
      choose MD hMD using hMD
      obtain ⟨RP, hRP⟩ := (isCompact_Icc.image_of_continuousOn
        (continuousOn_linfty_opNorm_matrix hP₀_sol.2.1)).bddAbove
      let Cinv := (Fintype.card q : ℝ) * δ₀⁻¹
      let RP' := max 0 RP
      let BG := (Fintype.card n : ℝ) * max 0 MB * RP' +
        (∑ k : ι, (Fintype.card n : ℝ) * max 0 (MD k) * RP' * max 0 (MC k)) +
        (Fintype.card n : ℝ) * max 0 MM
      refine ⟨Cinv * BG, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hsab : s ∈ Set.Icc a b := ⟨ht₁.1.trans hs.1, hs.2⟩
      simp only [K', hs, ↓reduceIte, stochRiccatiGain_def]
      have hinv : ‖(stochRiccatiHessian (R s) (fun k ↦ D k s) (P₀ s))⁻¹‖ ≤ Cinv :=
        linfty_opNorm_inv_le_of_smul_one_le hδ₀ (hH₀ s hs)
      have hP_le : ‖P₀ s‖ ≤ RP' := (hRP ⟨s, hsab, rfl⟩).trans (le_max_right 0 _)
      have hB_le : ‖B s‖ ≤ max 0 MB := (hMB ⟨s, hsab, rfl⟩).trans (le_max_right 0 _)
      have hM_le : ‖M s‖ ≤ max 0 MM := (hMM ⟨s, hsab, rfl⟩).trans (le_max_right 0 _)
      have hC_le (k : ι) : ‖C k s‖ ≤ max 0 (MC k) := (hMC k s hsab).trans (le_max_right 0 _)
      have hD_le (k : ι) : ‖D k s‖ ≤ max 0 (MD k) := (hMD k s hsab).trans (le_max_right 0 _)
      have hG : ‖stochRiccatiCross (B s) (fun k ↦ C k s) (fun k ↦ D k s) (M s) (P₀ s)‖ ≤ BG := by
        rw [stochRiccatiCross_def]
        have h1 : ‖(B s)ᵀ * P₀ s‖ ≤ (Fintype.card n : ℝ) * max 0 MB * RP' :=
          (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((linfty_opNorm_transpose_le (B s)).trans
            (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _))) hP_le (norm_nonneg _)
            (by positivity))
        have h2 (k : ι) : ‖(D k s)ᵀ * P₀ s * C k s‖ ≤
            (Fintype.card n : ℝ) * max 0 (MD k) * RP' * max 0 (MC k) :=
          (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
            (mul_le_mul ((linfty_opNorm_transpose_le (D k s)).trans
              (mul_le_mul_of_nonneg_left (hD_le k) (Nat.cast_nonneg _))) hP_le (norm_nonneg _)
              (by positivity))) (hC_le k) (norm_nonneg _) (by positivity))
        have h3 : ‖(M s)ᵀ‖ ≤ (Fintype.card n : ℝ) * max 0 MM :=
          (linfty_opNorm_transpose_le (M s)).trans
            (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _))
        have h12 : ‖(B s)ᵀ * P₀ s + ∑ k : ι, (D k s)ᵀ * P₀ s * C k s‖ ≤
            (Fintype.card n : ℝ) * max 0 MB * RP' +
              ∑ k : ι, (Fintype.card n : ℝ) * max 0 (MD k) * RP' * max 0 (MC k) :=
          (norm_add_le _ _).trans (add_le_add h1 ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ h2 k)))
        exact (norm_add_le _ _).trans (add_le_add h12 h3)
      exact (Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul hinv hG (norm_nonneg _) (by positivity))
    have hcl_eq_rhs : ∀ s ∈ Set.Icc t₁ b,
        stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (Q s) (R s) (M s) (K' s) (P₀ s) =
        stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (Q s) (R s) (M s) (P₀ s) := fun s hs ↦ by
      have hsab : s ∈ Set.Icc a b := ⟨ht₁.1.trans hs.1, hs.2⟩
      simp only [K', hs, ↓reduceIte]
      exact (stochRiccatiRHS_eq_closedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (hQ_symm s hsab) (hR_symm s hsab) (M s) (hP₀_symm s hs)
        (posDef_of_smul_one_le hδ₀ (hH₀ s hs)).isUnit).symm
    have hcl_int (i j : n) : IntegrableOn (fun s ↦ stochRiccatiClosedLoopRHS (A s) (B s)
        (fun k ↦ C k s) (fun k ↦ D k s) (Q s) (R s) (M s) (K' s) (P₀ s) i j) (Set.Icc t₁ b) :=
      ((hP₀_sol.2.2.1 i j).mono_set (Set.Icc_subset_Icc_left ht₁.1)).congr_fun
        (fun s hs ↦ congrArg (fun N ↦ N i j) (hcl_eq_rhs s hs).symm) measurableSet_Icc
    have hcl_eq (t : ℝ) (ht : t ∈ Set.Icc t₁ b) (i j : n) : P₀ t i j = F i j + ∫ s in t..b,
        stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (Q s) (R s) (M s) (K' s) (P₀ s) i j := by
      rw [hP₀_sol.2.2.2 t ⟨ht₁.1.trans ht.1, ht.2⟩ i j]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.2] at hs
      exact congrArg (fun N ↦ N i j) (hcl_eq_rhs s ⟨ht.1.trans hs.1, hs.2⟩).symm
    exact hcl_lb t₁ ht₁ K' hK'm hK'b P₀ (hP₀_sol.2.1.mono (Set.Icc_subset_Icc_left ht₁.1))
      hcl_int hcl_eq
  have hP_lb : ∀ t ∈ Set.Icc a b, β • (1 : Matrix n n ℝ) ≤ P t :=
    gain_sub (left_mem_Icc.mpr hab) hP_sol (fun s hs ↦ (hP_psd s hs).isHermitian) hδ hP_hess
  refine ⟨P, ⟨β, hβ, hP_lb⟩, hP_sol, fun P' hP'_sol hP'_psd ↦ ?_⟩
  let S : Set ℝ := { t ∈ Set.Icc a b | ∀ s ∈ Set.Icc t b, (β / 2) • (1 : Matrix n n ℝ) ≤ P' s }
  have hb_mem : b ∈ S := ⟨right_mem_Icc.mpr hab, fun s hs ↦ by
    have hsb : s = b := le_antisymm hs.2 hs.1
    have hPb : P' b = F := by
      ext i j; simpa using hP'_sol.2.2.2 b (right_mem_Icc.mpr hab) i j
    rw [hsb, hPb]
    have hbh : (β / 2) • (1 : Matrix n n ℝ) ≤ α • (1 : Matrix n n ℝ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact (PosSemidef.one (R := ℝ)).smul (by linarith)
    exact hbh.trans hF_le⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ h ↦ h.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ Set.Icc a b := ⟨le_csInf ⟨b, hb_mem⟩ fun _ h ↦ h.1.1, csInf_le hS_bdd hb_mem⟩
  have h_gt_lb : ∀ s ∈ Set.Ioc t₀ b, β • (1 : Matrix n n ℝ) ≤ P' s := fun s hs ↦ by
    obtain ⟨t₂, ht₂_mem, ht₂_lt⟩ := exists_lt_of_csInf_lt ⟨b, hb_mem⟩ hs.1
    have ht₂_sub : ∀ u ∈ Set.Icc s b, (β / 2) • (1 : Matrix n n ℝ) ≤ P' u :=
      fun u hu ↦ ht₂_mem.2 u ⟨ht₂_lt.le.trans hu.1, hu.2⟩
    have hs_mem : s ∈ Set.Icc a b := ⟨ht₀_mem.1.trans hs.1.le, hs.2⟩
    exact gain_sub hs_mem hP'_sol (fun u hu ↦ (hP'_psd u ⟨hs_mem.1.trans hu.1, hu.2⟩).isHermitian)
      (mul_pos hc (half_pos hβ)) (fun u hu ↦ hH_of_P ⟨hs_mem.1.trans hu.1, hu.2⟩
        (half_pos hβ).le (ht₂_sub u hu)) s (left_mem_Icc.mpr hs.2)
  have ht₀_lb : β • (1 : Matrix n n ℝ) ≤ P' t₀ := by
    by_cases htb : t₀ = b
    · have hPb : P' b = F := by
        ext i j; simpa using hP'_sol.2.2.2 b (right_mem_Icc.mpr hab) i j
      rw [htb, hPb]
      have hba : β • (1 : Matrix n n ℝ) ≤ α • (1 : Matrix n n ℝ) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact (PosSemidef.one (R := ℝ)).smul (sub_nonneg.mpr hβ_le_α)
      exact hba.trans hF_le
    · have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_mem.2 htb
      rw [Matrix.le_iff]
      refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr
        (((hP'_psd t₀ ht₀_mem).isHermitian).sub (Matrix.isSymm_one.smul β))) fun x ↦ ?_
      have hqf_cont : ContinuousOn (fun s ↦ x ⬝ᵥ (P' s *ᵥ x)) (Set.Icc a b) :=
        continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul
          (continuousOn_finsetSum Finset.univ fun j _ ↦ ((continuous_apply j).comp_continuousOn
            ((continuous_apply i).comp_continuousOn hP'_sol.2.1)).mul continuousOn_const)
      have hle_nhds : 𝓝[>] t₀ ≤ 𝓝[Set.Icc a b] t₀ :=
        nhdsWithin_le_iff.mpr (Filter.eventually_of_mem (Ioc_mem_nhdsGT ht₀_lt) fun s hs ↦
          ⟨ht₀_mem.1.trans hs.1.le, hs.2⟩)
      have hqf_tend : Tendsto (fun s ↦ x ⬝ᵥ (P' s *ᵥ x)) (𝓝[>] t₀) (𝓝 (x ⬝ᵥ (P' t₀ *ᵥ x))) :=
        (hqf_cont t₀ ht₀_mem).tendsto.mono_left hle_nhds
      have hqf_ev : ∀ᶠ s in 𝓝[>] t₀, β * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P' s *ᵥ x) :=
        Filter.eventually_of_mem (Ioc_mem_nhdsGT ht₀_lt) fun s hs ↦ by
          have h0 := (Matrix.le_iff.mp (h_gt_lb s hs)).dotProduct_mulVec_nonneg x
          simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
            Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] using h0
      have hlim := ge_of_tendsto hqf_tend hqf_ev
      simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] using hlim
  have ht₀_eq_a : t₀ = a := by
    by_contra hne
    have hat₀ : a < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm hne)
    let c_n : ℝ := max 1 (Fintype.card n : ℝ)
    have hcn_pos : 0 < c_n := by positivity
    have hnorm_cont : ContinuousWithinAt (fun s ↦ ‖P' s - P' t₀‖) (Set.Icc a b) t₀ :=
      (continuousOn_linfty_opNorm_matrix (hP'_sol.2.1.sub continuousOn_const)) t₀ ht₀_mem
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.mp hnorm_cont (β / (2 * c_n * c_n))
      (by positivity)
    let t₁ : ℝ := max a (t₀ - min (η / 2) ((t₀ - a) / 2))
    have ht₁_lt : t₁ < t₀ :=
      max_lt hat₀ (by linarith [lt_min (half_pos hη) (half_pos (sub_pos.mpr hat₀))])
    have ht₁_mem : t₁ ∈ Set.Icc a b := ⟨le_max_left _ _, ht₁_lt.le.trans ht₀_mem.2⟩
    have ht₁_S : t₁ ∈ S := ⟨ht₁_mem, fun s hs ↦ by
      by_cases hst : t₀ < s
      · have hle : (β / 2) • (1 : Matrix n n ℝ) ≤ β • (1 : Matrix n n ℝ) := by
          rw [Matrix.le_iff, ← sub_smul]; exact (PosSemidef.one (R := ℝ)).smul (by linarith)
        exact hle.trans (h_gt_lb s ⟨hst, hs.2⟩)
      · push Not at hst
        have hs_mem : s ∈ Set.Icc a b := ⟨ht₁_mem.1.trans hs.1, hs.2⟩
        have hdist : dist s t₀ < η := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
          have ht₁_ge : t₀ - η / 2 ≤ t₁ :=
            (sub_le_sub_left (min_le_left _ _) t₀).trans (le_max_right _ _)
          linarith [hs.1]
        have hnorm_lt : ‖P' s - P' t₀‖ < β / (2 * c_n * c_n) := by
          simpa [Real.dist_eq] using hη_ball hs_mem hdist
        rw [Matrix.le_iff]
        refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr
          (((hP'_psd s hs_mem).isHermitian).sub (Matrix.isSymm_one.smul (β / 2)))) fun x ↦ ?_
        have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have hdiff_bnd : x ⬝ᵥ ((P' t₀ - P' s) *ᵥ x) ≤ (β / 2) * (x ⬝ᵥ x) := by
          have hcs : (x ⬝ᵥ ((P' t₀ - P' s) *ᵥ x)) ^ 2 ≤
              (x ⬝ᵥ x) * (((P' t₀ - P' s) *ᵥ x) ⬝ᵥ ((P' t₀ - P' s) *ᵥ x)) := by
            simpa only [dotProduct, sq] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x ((P' t₀ - P' s) *ᵥ x)
          have hmv : ((P' t₀ - P' s) *ᵥ x) ⬝ᵥ ((P' t₀ - P' s) *ᵥ x) ≤
              c_n * c_n * ‖P' s - P' t₀‖ ^ 2 * (x ⬝ᵥ x) := by
            have h0 := dotProduct_mulVec_sq_norm_le (P' t₀ - P' s) x
            have hle_cn : (Fintype.card n : ℝ) ≤ c_n := le_max_right _ _
            have hnm : ‖P' t₀ - P' s‖ = ‖P' s - P' t₀‖ := norm_sub_rev _ _
            rw [hnm] at h0
            have hcn_nn : (Fintype.card n : ℝ) * (Fintype.card n : ℝ) ≤ c_n * c_n :=
              mul_le_mul hle_cn hle_cn (Nat.cast_nonneg (Fintype.card n)) hcn_pos.le
            exact h0.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcn_nn (sq_nonneg _)) hxx)
          have hsq_le : (x ⬝ᵥ ((P' t₀ - P' s) *ᵥ x)) ^ 2 ≤ ((β / 2) * (x ⬝ᵥ x)) ^ 2 := by
            have hlt1 : c_n * c_n * ‖P' s - P' t₀‖ ≤ β / 2 := by
              have := mul_lt_mul_of_pos_left hnorm_lt (mul_pos hcn_pos hcn_pos)
              have heq : c_n * c_n * (β / (2 * c_n * c_n)) = β / 2 := by field_simp
              linarith
            have hle_cn_inv : 1 ≤ c_n * c_n := one_le_mul_of_one_le_of_one_le
              (le_max_left 1 (Fintype.card n : ℝ)) (le_max_left 1 (Fintype.card n : ℝ))
            have hlt' : c_n * c_n * ‖P' s - P' t₀‖ ^ 2 ≤ (β / 2) ^ 2 := by
              calc c_n * c_n * ‖P' s - P' t₀‖ ^ 2
                  = 1 * (c_n * c_n * ‖P' s - P' t₀‖ ^ 2) := (one_mul _).symm
                _ ≤ (c_n * c_n) * (c_n * c_n * ‖P' s - P' t₀‖ ^ 2) :=
                    mul_le_mul_of_nonneg_right hle_cn_inv (by positivity)
                _ = (c_n * c_n * ‖P' s - P' t₀‖) ^ 2 := by ring
                _ ≤ (β / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hlt1 2
            have hmv2 : (x ⬝ᵥ x) * (c_n * c_n * ‖P' s - P' t₀‖ ^ 2 * (x ⬝ᵥ x)) ≤
                ((β / 2) * (x ⬝ᵥ x)) ^ 2 := by
              nlinarith [hlt', sq_nonneg (x ⬝ᵥ x)]
            exact hcs.trans ((mul_le_mul_of_nonneg_left hmv hxx).trans hmv2)
          exact le_of_sq_le_sq hsq_le (by positivity)
        have ht₀x : β * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P' t₀ *ᵥ x) := by
          have h0 := (Matrix.le_iff.mp ht₀_lb).dotProduct_mulVec_nonneg x
          simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
            Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] using h0
        simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hdiff_bnd ⊢
        linarith⟩
    exact not_lt_of_ge (csInf_le hS_bdd ht₁_S) ht₁_lt
  have hP'_lb : ∀ s ∈ Set.Icc a b, β • (1 : Matrix n n ℝ) ≤ P' s := fun s hs ↦ by
    by_cases hsa : s = t₀
    · subst hsa; exact ht₀_lb
    · exact h_gt_lb s ⟨lt_of_le_of_ne (ht₀_eq_a ▸ hs.1) (Ne.symm hsa), hs.2⟩
  exact eqOn_of_isStochRiccatiSolOn hA_bdd hB_bdd hC_bdd hD_bdd hM_bdd hP'_sol hP_sol hδ
    (fun t ht ↦ hH_of_P ht hβ.le (hP'_lb t ht)) hP_hess

/-- **Open-loop backward Lyapunov comparison**: any continuous symmetric positive-semidefinite
solution `P` of `IsStochRiccatiSolOn` on `[a, b]` with measurable bounded coefficients and
uniformly coercive control Hessian is dominated in the Loewner order by the unique solution
`P₀` of the zero-control (`K = 0`) linear backward Lyapunov–Itô equation (`Q, A, C, F`):
`∀ t ∈ [a, b], P t ≤ P₀ t`. -/
theorem stochRiccati_le_zeroControlLyap
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {F : Matrix n n ℝ} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hC_meas : ∀ k, Measurable (C k)) (hD_meas : ∀ k, Measurable (D k))
    (hQ_meas : Measurable Q) (hR_meas : Measurable R) (hM_meas : Measurable M)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hB_bdd : BddAbove ((fun s ↦ ‖B s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hD_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hR_bdd : BddAbove ((fun s ↦ ‖R s‖) '' Set.Icc a b))
    (hM_bdd : BddAbove ((fun s ↦ ‖M s‖) '' Set.Icc a b))
    (hQ_symm : ∀ s ∈ Set.Icc a b, (Q s).IsSymm)
    (hR_symm : ∀ s ∈ Set.Icc a b, (R s).IsSymm)
    {P : ℝ → Matrix n n ℝ} (hP_sol : IsStochRiccatiSolOn A B C D Q R M F a b P)
    (hP_symm : ∀ t ∈ Set.Icc a b, (P t).IsSymm)
    (hP_hess : ∀ t ∈ Set.Icc a b, δ • (1 : Matrix q q ℝ) ≤
      stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)) :
    ∃ P₀ : ℝ → Matrix n n ℝ,
      ContinuousOn P₀ (Set.Icc a b) ∧
      (∀ i j : n, IntegrableOn (fun s ↦ linearLyapItoRHS A C Q s (P₀ s) i j) (Set.Icc a b)) ∧
      (∀ t ∈ Set.Icc a b, ∀ i j : n,
        P₀ t i j = F i j + ∫ s in t..b, linearLyapItoRHS A C Q s (P₀ s) i j) ∧
      (∀ t ∈ Set.Icc a b, P t ≤ P₀ t) := by
  classical
  obtain ⟨P₀, hP₀_cont, hP₀_int, hP₀_eq, _⟩ := existsUnique_backward_linearLyapIto F hab
    hA_meas hC_meas hQ_meas hA_bdd hC_bdd hQ_bdd
  let K (s : ℝ) : Matrix q n ℝ := if s ∈ Set.Icc a b then
    stochRiccatiGain (B s) (fun k ↦ C k s) (fun k ↦ D k s) (M s) (R s) (P s) else 0
  have hK_m : Measurable K := measurable_gain_from_continuousOn hB_meas hC_meas hD_meas hR_meas
    hM_meas hP_sol.2.1
  obtain ⟨MB, hMB⟩ := hB_bdd
  obtain ⟨MM, hMM⟩ := hM_bdd
  have hMC (k : ι) : ∃ MCk, ∀ s ∈ Set.Icc a b, ‖C k s‖ ≤ MCk := by
    obtain ⟨x, hx⟩ := hC_bdd k; exact ⟨x, fun s hs ↦ hx ⟨s, hs, rfl⟩⟩
  choose MC hMC using hMC
  have hMD (k : ι) : ∃ MDk, ∀ s ∈ Set.Icc a b, ‖D k s‖ ≤ MDk := by
    obtain ⟨x, hx⟩ := hD_bdd k; exact ⟨x, fun s hs ↦ hx ⟨s, hs, rfl⟩⟩
  choose MD hMD using hMD
  obtain ⟨RP, hRP⟩ := (isCompact_Icc.image_of_continuousOn
    (continuousOn_linfty_opNorm_matrix hP_sol.2.1)).bddAbove
  let Cinv := (Fintype.card q : ℝ) * δ⁻¹
  let RP' := max 0 RP
  let BG := (Fintype.card n : ℝ) * max 0 MB * RP' +
    (∑ k : ι, (Fintype.card n : ℝ) * max 0 (MD k) * RP' * max 0 (MC k)) +
    (Fintype.card n : ℝ) * max 0 MM
  have hK_b : BddAbove ((fun s ↦ ‖K s‖) '' Set.Icc a b) := by
    refine ⟨Cinv * BG, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    simp only [K, hs, ↓reduceIte, stochRiccatiGain_def]
    have hinv := linfty_opNorm_inv_le_of_smul_one_le hδ (hP_hess s hs)
    have hP_le : ‖P s‖ ≤ RP' := (hRP ⟨s, hs, rfl⟩).trans (le_max_right 0 _)
    have hB_le : ‖B s‖ ≤ max 0 MB := (hMB ⟨s, hs, rfl⟩).trans (le_max_right 0 _)
    have hM_le : ‖M s‖ ≤ max 0 MM := (hMM ⟨s, hs, rfl⟩).trans (le_max_right 0 _)
    have hC_le (k : ι) : ‖C k s‖ ≤ max 0 (MC k) := (hMC k s hs).trans (le_max_right 0 _)
    have hD_le (k : ι) : ‖D k s‖ ≤ max 0 (MD k) := (hMD k s hs).trans (le_max_right 0 _)
    have hG : ‖stochRiccatiCross (B s) (fun k ↦ C k s) (fun k ↦ D k s) (M s) (P s)‖ ≤ BG := by
      rw [stochRiccatiCross_def]
      have h1 : ‖(B s)ᵀ * P s‖ ≤ (Fintype.card n : ℝ) * max 0 MB * RP' :=
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((linfty_opNorm_transpose_le (B s)).trans
          (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _))) hP_le (norm_nonneg _)
          (by positivity))
      have h2 (k : ι) : ‖(D k s)ᵀ * P s * C k s‖ ≤
          (Fintype.card n : ℝ) * max 0 (MD k) * RP' * max 0 (MC k) :=
        (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
          (mul_le_mul ((linfty_opNorm_transpose_le (D k s)).trans
            (mul_le_mul_of_nonneg_left (hD_le k) (Nat.cast_nonneg _))) hP_le (norm_nonneg _)
            (by positivity))) (hC_le k) (norm_nonneg _) (by positivity))
      have h3 : ‖(M s)ᵀ‖ ≤ (Fintype.card n : ℝ) * max 0 MM :=
        (linfty_opNorm_transpose_le (M s)).trans
          (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _))
      have h12 : ‖(B s)ᵀ * P s + ∑ k : ι, (D k s)ᵀ * P s * C k s‖ ≤
          (Fintype.card n : ℝ) * max 0 MB * RP' +
            ∑ k : ι, (Fintype.card n : ℝ) * max 0 (MD k) * RP' * max 0 (MC k) :=
        (norm_add_le _ _).trans (add_le_add h1 ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ h2 k)))
      exact (norm_add_le _ _).trans (add_le_add h12 h3)
    exact (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hinv hG (norm_nonneg _) (by positivity))
  let Δ_ext (s : ℝ) : Matrix n n ℝ := if s ∈ Set.Icc a b then
    (K s)ᵀ * stochRiccatiHessian (R s) (fun k ↦ D k s) (P s) * K s else 0
  let Q₂ (s : ℝ) : Matrix n n ℝ := Q s - Δ_ext s
  have hQ₂_m : Measurable Q₂ := by
    have hP_ext : Measurable (fun s ↦ if s ∈ Set.Icc a b then P s else 0) :=
      measurable_indicator_of_continuousOn_matrix hP_sol.2.1
    let H_ext (s : ℝ) : Matrix q q ℝ :=
      stochRiccatiHessian (R s) (fun k ↦ D k s) (if s ∈ Set.Icc a b then P s else 0)
    have hH_m : Measurable H_ext := Matrix.measurable_iff.mpr fun i j ↦ by
      simp only [H_ext, stochRiccatiHessian_def, Matrix.add_apply, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.transpose_apply]
      exact (hR_meas.eval_matrix (i := i) (j := j)).add
        (Finset.measurable_sum (Finset.univ : Finset ι) fun k _ ↦
          Finset.measurable_sum (Finset.univ : Finset n) fun r _ ↦
            (Finset.measurable_sum (Finset.univ : Finset n) fun u _ ↦
              ((hD_meas k).eval_matrix (i := u) (j := i)).mul
                (hP_ext.eval_matrix (i := u) (j := r))).mul
              ((hD_meas k).eval_matrix (i := r) (j := j)))
    have heq_Δ : Δ_ext = fun s ↦ if s ∈ Set.Icc a b then (K s)ᵀ * H_ext s * K s else 0 := by
      ext s i j
      dsimp only [Δ_ext, H_ext]
      split_ifs <;> rfl
    have hΔ_m : Measurable Δ_ext := by
      rw [heq_Δ]
      refine Measurable.ite measurableSet_Icc (Matrix.measurable_iff.mpr fun i j ↦ ?_)
        measurable_const
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum (Finset.univ : Finset q) fun r _ ↦
        (Finset.measurable_sum (Finset.univ : Finset q) fun u _ ↦
          (hK_m.eval_matrix (i := u) (j := i)).mul (hH_m.eval_matrix (i := u) (j := r))).mul
            (hK_m.eval_matrix (i := r) (j := j))
    exact Matrix.measurable_iff.mpr fun i j ↦ hQ_meas.eval_matrix.sub hΔ_m.eval_matrix
  have hΔ_eq (s : ℝ) (hs : s ∈ Set.Icc a b) :
      linearLyapItoRHS A C Q₂ s (P s) =
        stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s) (Q s) (R s) (M s) (P s) := by
    have hH_pd := posDef_of_smul_one_le hδ (hP_hess s hs)
    have h1 := stochRiccatiClosedLoopRHS_sub_stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
      (fun k ↦ D k s) (hQ_symm s hs) (hR_symm s hs) (M s) (hP_symm s hs) hH_pd.isUnit 0
    have h0 : stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (Q s) (R s) (M s) 0 (P s) = linearLyapItoRHS A C Q s (P s) := by
      rw [stochRiccatiClosedLoopRHS_def, stochRiccatiClosedLoopQ_def, linearLyapItoRHS_def]
      simp
    have hK0 : 0 - stochRiccatiGain (B s) (fun k ↦ C k s) (fun k ↦ D k s) (M s) (R s) (P s) =
        -(K s) := by
      dsimp only [K]
      split_ifs
      exact zero_sub _
    rw [h0, hK0] at h1
    have hΔ : Δ_ext s =
        (-K s)ᵀ * stochRiccatiHessian (R s) (fun k ↦ D k s) (P s) * (-K s) := by
      dsimp only [Δ_ext]
      split_ifs
      simp
    have hsub : linearLyapItoRHS A C Q₂ s (P s) = linearLyapItoRHS A C Q s (P s) - Δ_ext s := by
      rw [linearLyapItoRHS_def, linearLyapItoRHS_def]
      ext i j; simp [Q₂]; ring
    rw [hsub, hΔ, ← h1]; abel
  have hQ₂_b : BddAbove ((fun s ↦ ‖Q₂ s‖) '' Set.Icc a b) := by
    obtain ⟨MQ, hMQ⟩ := hQ_bdd
    obtain ⟨MR, hMR⟩ := hR_bdd
    obtain ⟨MK, hMK⟩ := id hK_b
    let MK' := max 0 MK
    let MH := max 0 MR + ∑ k : ι, (Fintype.card n : ℝ) * max 0 (MD k) * RP' * max 0 (MD k)
    refine ⟨max 0 MQ + (Fintype.card q : ℝ) * MK' * MH * MK', ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hQ_le : ‖Q s‖ ≤ max 0 MQ := (hMQ ⟨s, hs, rfl⟩).trans (le_max_right 0 _)
    have hK_le : ‖K s‖ ≤ MK' := (hMK ⟨s, hs, rfl⟩).trans (le_max_right 0 _)
    have hKT_le : ‖(K s)ᵀ‖ ≤ (Fintype.card q : ℝ) * MK' :=
      (linfty_opNorm_transpose_le (K s)).trans (mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg _))
    have hH_le : ‖stochRiccatiHessian (R s) (fun k ↦ D k s) (P s)‖ ≤ MH := by
      rw [stochRiccatiHessian_def]
      refine (norm_add_le _ _).trans (add_le_add ((hMR ⟨s, hs, rfl⟩).trans (le_max_right 0 _))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)))
      have hDk := (hMD k s hs).trans (le_max_right 0 _)
      have hPs := (hRP ⟨s, hs, rfl⟩).trans (le_max_right 0 _)
      exact (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul ((linfty_opNorm_transpose_le (D k s)).trans
          (mul_le_mul_of_nonneg_left hDk (Nat.cast_nonneg _))) hPs (norm_nonneg _)
          (by positivity))) hDk (norm_nonneg _) (by positivity))
    have hΔ_le : ‖Δ_ext s‖ ≤ (Fintype.card q : ℝ) * MK' * MH * MK' := by
      dsimp only [Δ_ext]; split_ifs
      exact (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul hKT_le hH_le (norm_nonneg _) (by positivity))) hK_le (norm_nonneg _)
        (by positivity))
    exact (norm_sub_le (Q s) (Δ_ext s)).trans (add_le_add hQ_le hΔ_le)
  have hQ₂_le_Q (s : ℝ) (hs : s ∈ Set.Icc a b) : Q₂ s ≤ Q s := by
    rw [Matrix.le_iff]
    change (Q s - (Q s - Δ_ext s)).PosSemidef
    rw [sub_sub_cancel]
    dsimp only [Δ_ext]; split_ifs
    have hH_psd := (posDef_of_smul_one_le hδ (hP_hess s hs)).posSemidef
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH_psd.conjTranspose_mul_mul_same (K s)
  have hP_int_Q₂ (i j : n) :
      IntegrableOn (fun s ↦ linearLyapItoRHS A C Q₂ s (P s) i j) (Set.Icc a b) :=
    (hP_sol.2.2.1 i j).congr_fun
      (fun s hs ↦ congrArg (fun N ↦ N i j) (hΔ_eq s hs).symm) measurableSet_Icc
  have hP_eq_Q₂ (t : ℝ) (ht : t ∈ Set.Icc a b) (i j : n) :
      P t i j = F i j + ∫ s in t..b, linearLyapItoRHS A C Q₂ s (P s) i j := by
    rw [hP_sol.2.2.2 t ht i j]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.2] at hs
    exact congrArg (fun N ↦ N i j) (hΔ_eq s ⟨ht.1.trans hs.1, hs.2⟩).symm
  exact ⟨P₀, hP₀_cont, hP₀_int, hP₀_eq,
    loewner_mono_of_backward_linearLyapIto hab hA_meas hC_meas hQ₂_m hQ_meas
      hA_bdd hC_bdd hQ₂_b hQ_bdd le_rfl hQ₂_le_Q hP_sol.2.1 hP₀_cont hP_int_Q₂ hP₀_int
      hP_eq_Q₂ hP₀_eq⟩

end SingularRAndComparison

/-! ### 3. Explicit Benchmark and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.Operator

/-- **Explicit singular-$R$ witness** on `Fin 2 × Fin 2` over `[0, 1]`: for $R \equiv 0$,
$D_0 = I_2$, $F = I_2$, $A = 0$, $B = I_2$, $C_0 = 0$, $Q = 0$, $M = 0$, the smooth matrix
$P(t) = e^{-(1 - t)} I_2$ satisfies `IsStochRiccatiSolOn` and is strictly positive definite on
`[0, 1]`. -/
theorem exists_singularR_stochRiccati_witness_fin_two :
    ∃ P : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      IsStochRiccatiSolOn (n := Fin 2) (q := Fin 2) (ι := Fin 1)
        0 (fun _ ↦ 1) 0 (fun _ _ ↦ 1) 0 0 0 1 0 1 P ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (P t).PosDef) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, P t = Real.exp (-(1 - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Real.exp (-(1 - t)) • 1
  have hPinv (s : ℝ) : (P s)⁻¹ = Real.exp (1 - s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_left_inv (by
      dsimp only [P]
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, ← mul_smul, ← Real.exp_add]
      simp)
  have heq (i j : Fin 2) :
      (fun s : ℝ ↦ stochRiccatiRHS (n := Fin 2) (q := Fin 2) (ι := Fin 1)
        ((0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) s) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (fun k ↦ (0 : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ) k s)
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) s) ((0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) s)
        ((0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) s) (P s) i j) =
      fun s ↦ -Real.exp (-(1 - s)) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    ext s
    rw [stochRiccatiRHS_def, stochRiccatiHessian_def, stochRiccatiCrossLeft_def,
      stochRiccatiCross_def]
    simp only [Pi.zero_apply, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, Fin.sum_univ_one, hPinv s]
    dsimp only [P]
    rw [Matrix.mul_smul, Matrix.smul_mul, one_mul, ← mul_smul, ← Real.exp_add]
    simp
  refine ⟨P, ⟨zero_le_one, ?_, ?_, ?_⟩, fun t _ ↦ ?_, fun _ _ ↦ rfl⟩
  · refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    exact ((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.sub continuousOn_id).neg).mul continuousOn_const)
  · intro i j
    rw [heq i j]
    exact (((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.sub continuousOn_id).neg).neg).mul continuousOn_const).integrableOn_Icc
  · intro t ht i j
    rw [heq i j, intervalIntegral.integral_mul_const]
    have hderiv (s : ℝ) : HasDerivAt (fun u ↦ -Real.exp (-(1 - u))) (-Real.exp (-(1 - s))) s := by
      have h1 : HasDerivAt (fun u ↦ Real.exp (-(1 - u))) (Real.exp (-(1 - s))) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).neg.exp
      exact h1.neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.sub continuousOn_id).neg).neg).intervalIntegrable)]
    simp [P]; ring
  · exact (Matrix.PosDef.one (R := ℝ)).smul (Real.exp_pos _)

/-- **Finite-time blowup sharpness witness** when $R \prec 0$: for $n = q = \lvert\iota\rvert = 1$,
$A = C = D = M = F = 0$, $Q = 1$, $B = 1$, and $R = -1$, the Riccati ODE $-\dot{p} = 1 + p^2$
with $p(\pi/2) = 0$ admits **no** continuous solution on `[0, \pi / 2]`. -/
theorem exists_finiteTimeBlowup_negR_riccati :
    ¬ ∃ P : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      IsStochRiccatiSolOn (n := Fin 1) (q := Fin 1) (ι := Fin 1)
        0 (fun _ ↦ 1) 0 0 (fun _ ↦ 1) (fun _ ↦ -1) 0 0 0 (Real.pi / 2) P := by
  rintro ⟨P, hP⟩
  let p : ℝ → ℝ := fun t ↦ P t 0 0
  have hpi2 : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have h11 : ((-1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = -1 :=
    Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; simp)
  have hRHS_eq (s : ℝ) : stochRiccatiRHS (n := Fin 1) (q := Fin 1) (ι := Fin 1)
      0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 (-1) 0 (P s) 0 0 = 1 + p s ^ 2 := by
    rw [stochRiccatiRHS_def, stochRiccatiHessian_def, stochRiccatiCrossLeft_def,
      stochRiccatiCross_def]
    simp [h11, Matrix.mul_apply, p, sq]
  have hHunit : ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      IsUnit (stochRiccatiHessian (n := Fin 1) (q := Fin 1) (ι := Fin 1)
        ((fun _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) t)
        (fun k ↦ (0 : Fin 1 → ℝ → Matrix (Fin 1) (Fin 1) ℝ) k t) (P t)) := fun t _ ↦ by
    rw [stochRiccatiHessian_def]
    simp only [Pi.zero_apply, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      Finset.sum_const_zero, add_zero]
    exact ⟨⟨-1, -1, by simp, by simp⟩, rfl⟩
  have hp_deriv_all := hP.hasDerivWithinAt_of_continuousOn continuousOn_const continuousOn_const
    (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const) continuousOn_const
    continuousOn_const continuousOn_const hHunit
  have hp_deriv (t : ℝ) (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
      HasDerivWithinAt p (-(1 + p t ^ 2)) (Set.Icc 0 (Real.pi / 2)) t := by
    convert hp_deriv_all t ht 0 0 using 2
    simp only [Pi.zero_apply]
    exact (hRHS_eq t).symm
  let g (t : ℝ) : ℝ := Real.arctan (p t) + t
  have hg_deriv (t : ℝ) (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
      HasDerivWithinAt g 0 (Set.Icc 0 (Real.pi / 2)) t := by
    have h1 := ((Real.hasDerivAt_arctan (p t)).comp_hasDerivWithinAt t (hp_deriv t ht)).add
      (hasDerivWithinAt_id t (Set.Icc 0 (Real.pi / 2)))
    have hg0 : 1 / (1 + p t ^ 2) * -(1 + p t ^ 2) + 1 = 0 := by
      have hne : 1 + p t ^ 2 ≠ 0 := by positivity
      simp only [one_div]
      rw [mul_neg, inv_mul_cancel₀ hne, neg_add_cancel]
    rw [hg0] at h1
    exact h1
  have hg_const : g 0 = g (Real.pi / 2) :=
    (convex_Icc 0 (Real.pi / 2)).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hg_deriv t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg_deriv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hpi2 t ht)]
        simp)
      (left_mem_Icc.mpr hpi2.le) (right_mem_Icc.mpr hpi2.le)
  have hpend : p (Real.pi / 2) = 0 := by
    simpa [p] using hP.2.2.2 (Real.pi / 2) (right_mem_Icc.mpr hpi2.le) 0 0
  have harc : Real.arctan (p 0) = Real.pi / 2 := by
    simp only [g, hpend, Real.arctan_zero, zero_add, add_zero] at hg_const
    exact hg_const
  exact (Real.arctan_lt_pi_div_two (p 0)).ne harc

/-- **Coupled non-diagonal `Fin 2 × Fin 2` SRDE and Lyapunov comparison witness** on `[0, 1]`:
with coupled dynamics $A = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, $B = (1, 0)^\top$,
$C = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, $D = (0, 1)^\top$,
$Q = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, $M = (1, 0)^\top$, $R = 2$, $F = I_2$,
the SRDE solution $P$ and zero-control Lyapunov solution $P_0$ satisfy `P t ≤ P₀ t` on `[0, 1]`
and are strictly distinct (`¬ ∀ t ∈ [0, 1], P t = P₀ t`). -/
theorem exists_coupled_fin_two_riccati_and_lyap_comparison :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 1], ![-1, 0]]
    let B : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![1], ![0]]
    let C : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ Matrix.of ![![0, 1], ![0, 0]]
    let D : Fin 1 → ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ Matrix.of ![![0], ![1]]
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![2, 1], ![1, 2]]
    let R : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![2]]
    let M : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![1], ![0]]
    ∃ P P₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      IsStochRiccatiSolOn A B C D Q R M 1 0 1 P ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (P t).PosSemidef) ∧
      ContinuousOn P₀ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 2,
        P₀ t i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
          ∫ s in t..1, linearLyapItoRHS A C Q s (P₀ s) i j) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, P t ≤ P₀ t) ∧
      ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1, P t = P₀ t) := by
  intro A B C D Q R M
  have hQ_symm (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) : (Q s).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hR_symm (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) : (R s).IsSymm := by
    ext i j; fin_cases i; fin_cases j; simp [R]
  have hR_pd (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) : (R s).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (hR_symm s ‹_›)) fun u hu ↦ ?_
    have hu0 : u 0 ≠ 0 := fun h ↦ hu (funext fun i ↦ by fin_cases i; exact h)
    simp only [R, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_fin_one]
    nlinarith [mul_self_pos.mpr hu0]
  have hblk_psd (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) :
      (Matrix.fromBlocks (Q s) (M s) (M s)ᵀ (R s)).PosSemidef := by
    have hsymm : (Matrix.fromBlocks (Q s) (M s) (M s)ᵀ (R s)).IsSymm := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;> simp [Q, M, R]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun z ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
      Q, M, R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (z (Sum.inl 0) + z (Sum.inl 1)),
      sq_nonneg (z (Sum.inl 0) + z (Sum.inr 0)),
      sq_nonneg (z (Sum.inl 1)), sq_nonneg (z (Sum.inr 0))]
  obtain ⟨P, hP_psd, hP_sol, hP_deriv, _⟩ := existsUnique_stochRiccati_of_posDef_continuousOn
    (A := A) (B := B) (C := C) (D := D) (Q := Q) (R := R) (M := M) (F := 1)
    zero_le_one continuousOn_const continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ ↦ continuousOn_const) continuousOn_const continuousOn_const continuousOn_const
    PosDef.one.posSemidef hblk_psd hR_pd
  have hR_co : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ R s := by
    intro s _; rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (by
      ext i j; fin_cases i; fin_cases j; simp [R])) fun u ↦ by
      simp [R, dotProduct, Matrix.mulVec]; nlinarith [sq_nonneg (u 0)]
  have hP_hess : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
      stochRiccatiHessian (R t) (fun k ↦ D k t) (P t) := fun t ht ↦ (hR_co t ht).trans
    (le_add_of_nonneg_right (by
      rw [Matrix.le_iff, sub_zero]
      exact posSemidef_finset_sum fun k _ ↦ by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hP_psd t ht).conjTranspose_mul_mul_same (D k t)))
  obtain ⟨P₀, hP₀_cont, hP₀_int, hP₀_eq, hP_le⟩ := stochRiccati_le_zeroControlLyap zero_le_one
    zero_lt_one measurable_const measurable_const (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) measurable_const measurable_const measurable_const
    ⟨‖A 0‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
    ⟨‖B 0‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
    (fun k ↦ ⟨‖C k 0‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (fun k ↦ ⟨‖D k 0‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    ⟨‖Q 0‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
    ⟨‖R 0‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
    ⟨‖M 0‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩ hQ_symm hR_symm hP_sol
    (fun t ht ↦ (hP_psd t ht).isHermitian) hP_hess
  refine ⟨P, P₀, hP_sol, hP_psd, hP₀_cont, hP₀_eq, hP_le, fun hEq ↦ ?_⟩
  have hP1 : P 1 = 1 := by
    ext i j; simpa using hP_sol.2.2.2 1 (right_mem_Icc.mpr zero_le_one) i j
  have hlyap_ric (s : ℝ) : stochRiccatiRHS (A s) (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (fun k ↦ C k s) (fun _ : Fin 1 ↦ (0 : Matrix (Fin 2) (Fin 1) ℝ))
      (Q s) (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ) (P₀ s) =
      linearLyapItoRHS A C Q s (P₀ s) := by
    rw [stochRiccatiRHS_def, stochRiccatiCrossLeft_def, stochRiccatiCross_def, linearLyapItoRHS_def]
    simp
  have hP₀_ric : IsStochRiccatiSolOn A 0 C 0 Q (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      0 1 0 1 P₀ :=
    ⟨zero_le_one, hP₀_cont,
      fun i j ↦ (hP₀_int i j).congr_fun
        (fun s _ ↦ congrArg (fun N ↦ N i j) (hlyap_ric s).symm) measurableSet_Icc,
      fun t ht i j ↦ by
        rw [hP₀_eq t ht i j]; congr 1
        exact intervalIntegral.integral_congr fun s _ ↦ congrArg (fun N ↦ N i j) (hlyap_ric s).symm⟩
  have hP₀_deriv := hP₀_ric.hasDerivWithinAt_of_continuousOn continuousOn_const continuousOn_const
    (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const) continuousOn_const
    continuousOn_const continuousOn_const (fun t _ ↦ by
      rw [stochRiccatiHessian_def]
      simp [isUnit_one])
    1 (right_mem_Icc.mpr zero_le_one) 0 0
  have hsame : (fun u ↦ P₀ u 0 0) =ᶠ[𝓝[Set.Icc 0 1] 1] (fun u ↦ P u 0 0) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦
      (congrArg (fun M ↦ M 0 0) (hEq u hu)).symm
  have hP_d1 := hP_deriv 1 (right_mem_Icc.mpr zero_le_one) 0 0
  have hP₀_d1 := hP_d1.congr_of_eventuallyEq hsame
    (congrArg (fun M ↦ M 0 0) (hEq 1 (right_mem_Icc.mpr zero_le_one))).symm
  have hslope_eq := (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)).eq_deriv
    (Set.Icc 0 1) hP₀_d1 hP₀_deriv
  rw [← hEq 1 (right_mem_Icc.mpr zero_le_one), hP1] at hslope_eq
  simp [A, B, C, D, Q, R, M, stochRiccatiHessian_def,
    stochRiccatiCrossLeft_def, stochRiccatiCross_def, Matrix.mul_apply,
    Fin.sum_univ_two] at hslope_eq
  linarith

end Witnesses

end ProbabilityTheory

end
end
