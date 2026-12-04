/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Optimization.Conic.Spectratope

import PaperLib.Analysis.Matrix.FractionalPower
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Optimization.Conic.EllitopeRelaxation
import PaperLib.Optimization.Conic.SemidefiniteCone
import PaperLib.Probability.RandomMatrix.MatrixKhintchine
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Spectratope Bilinear Semidefinite Relaxations and Rounding Bounds

Semidefinite upper bounds for bilinear form maximization over two spectratopes, existence of
minimizers, weak duality, and logarithmic-factor tightness via matrix Khintchine Rademacher
rounding, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.spectratopeBilinMax`: bilinear form supremum
  `sup_{η ∈ U, x ∈ X} ηᵀ M x` over two spectratopes `U` and `X`.
* `PaperLib.Optimization.spectratopeBilinBound`: semidefinite relaxation upper bound on
  `spectratopeBilinMax U X M`.

## Main results

* `PaperLib.Optimization.spectratopeBilinMax_nonneg`,
  `PaperLib.Optimization.spectratopeBilinMax_eq_sSup_abs`,
  `PaperLib.Optimization.dotProduct_mulVec_le_spectratopeBilinMax`,
  `PaperLib.Optimization.abs_dotProduct_mulVec_le_spectratopeBilinMax`: nonnegativity,
  absolute-value symmetry, and evaluation bounds for `spectratopeBilinMax`.
* `PaperLib.Optimization.spectratopeBilinBound_nonneg`,
  `PaperLib.Optimization.spectratopeBilinBound_le`,
  `PaperLib.Optimization.exists_mem_spectratopeBilinBound`: nonnegativity, feasibility upper
  bounds, and exact attainment of the semidefinite bilinear bound `spectratopeBilinBound`.
* `PaperLib.Optimization.spectratopeBilinMax_le_bound`: weak duality
  `spectratopeBilinMax U X M ≤ spectratopeBilinBound U X M`.
* `PaperLib.Optimization.spectratopeBilinBound_le_mul_max`: logarithmic-factor rounding
  tightness `spectratopeBilinBound U X M ≤ √(2 log(5 D_X)) * √(2 log(5 D_U)) *
  spectratopeBilinMax U X M` (Juditsky–Kotsalis–Nemirovski 2022, Theorem 7).

## References

* A. Juditsky, G. Kotsalis, and A. Nemirovski, *Tight computationally efficient approximation of
  matrix norms with applications*, Open J. Math. Optim. **3** (2022), 1–38, Theorem 7,
  doi:10.5802/ojmo.19.
* A. Juditsky and A. Nemirovski, *Statistical Inference via Convex Optimization*, Princeton
  University Press, 2020, ISBN 9780691200316, doi:10.1515/9780691200316.
* J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*, Found. Comput. Math.
  **12** (2012), no. 4, 389–434, doi:10.1007/s10208-011-9099-z.

## Tags

spectratope, semidefinite relaxation, bilinear optimization, matrix Khintchine, Rademacher rounding
-/

public section

noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure Optimization ProbabilityTheory Set
  TauCeti.Probability
open scoped InnerProductSpace Matrix MatrixOrder NNReal

namespace PaperLib.Optimization

section Helpers

private lemma posSemidefRpow_half_mul_self {d : Type*} [Fintype d] [DecidableEq d]
    {Y : Matrix d d ℝ} (hY : Y.PosSemidef) :
    Matrix.posSemidefRpow (1 / 2) Y * Matrix.posSemidefRpow (1 / 2) Y = Y := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hY (1 / 2) (1 / 2),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Matrix.posSemidefRpow_one hY.isHermitian]

private lemma bilinear_proj_eq {q n M N : Type*} [Fintype q] [Fintype n] [Fintype M] [Fintype N]
    (P : Matrix q M ℝ) (C : Matrix q n ℝ) (Q : Matrix n N ℝ) (u : M → ℝ) (y : N → ℝ) :
    (P *ᵥ u) ⬝ᵥ (C *ᵥ (Q *ᵥ y)) = u ⬝ᵥ ((Pᵀ * C * Q) *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  simp only [Matrix.mul_assoc, mulVec_mulVec]

private lemma exists_smul_posDef_sub {m : Type*} [Finite m] {S C₀ : Matrix m m ℝ}
    (hS : S.PosDef) (hC₀ : C₀.IsSymm) : ∃ c : ℝ, 0 < c ∧ (c • S - C₀).PosDef := by
  classical
  cases nonempty_fintype m
  obtain ⟨ω, hω, hpsd⟩ :=
    Matrix.PosDef.exists_nonneg_posSemidef_add_smul (isHermitian_iff_isSymm.mpr hC₀.neg) hS
  have hsub : ((ω + 1) • S - C₀ - S).PosSemidef := by
    convert hpsd using 1
    rw [add_smul, one_smul]
    abel
  refine ⟨ω + 1, by positivity, PosDef.of_dotProduct_mulVec_pos
    (((hS.smul (by positivity)).isHermitian).sub (isHermitian_iff_isSymm.mpr hC₀)) fun y hy ↦ ?_⟩
  have h1 := hsub.dotProduct_mulVec_nonneg y
  have h2 := hS.dotProduct_mulVec_pos hy
  rw [star_trivial, sub_mulVec, dotProduct_sub] at h1
  rw [star_trivial] at h2 ⊢
  linarith

private lemma exists_sInf_mem_of_isClosed {E : Type*} [TopologicalSpace E] {F K : Set E}
    (hFc : IsClosed F) (hKc : IsCompact K) {p₀ : E} (hp₀ : p₀ ∈ F) {φ : E → ℝ}
    (hφc : Continuous φ) (hφ0 : ∀ p ∈ F, 0 ≤ φ p) (hsub : ∀ p ∈ F, φ p ≤ φ p₀ → p ∈ K) :
    ∃ p ∈ F, φ p = sInf (φ '' F) := by
  have hp₀KF : p₀ ∈ K ∩ F := ⟨hsub p₀ hp₀ le_rfl, hp₀⟩
  obtain ⟨p, hpKF, hmin⟩ := (hKc.inter_right hFc).exists_isMinOn ⟨p₀, hp₀KF⟩ hφc.continuousOn
  refine ⟨p, hpKF.2, le_antisymm (le_csInf ⟨φ p₀, p₀, hp₀, rfl⟩ ?_)
    (csInf_le ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hφ0 q hq⟩ ⟨p, hpKF.2, rfl⟩)⟩
  rintro _ ⟨q, hq, rfl⟩
  exact if hv : φ q ≤ φ p₀ then hmin ⟨hsub q hq hv, hq⟩ else (hmin hp₀KF).trans (le_of_not_ge hv)

private lemma diag_quadForm_of_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hHs : H.IsSymm) {z : n → ℝ} (hz : ∀ i, z i ^ 2 = 1) :
    let U : Matrix n n ℝ := ((isHermitian_iff_isSymm.mpr hHs).eigenvectorUnitary : Matrix n n ℝ)
    z ⬝ᵥ ((Uᵀ * H * U) *ᵥ z) = H.trace := by
  intro U
  let hH := isHermitian_iff_isSymm.mpr hHs
  have hU1 : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using hH.eigenvectorUnitary.2.1
  have hsp := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at hsp
  change H = U * diagonal hH.eigenvalues * Uᵀ at hsp
  rw [show Uᵀ * H * U = diagonal hH.eigenvalues by
    rw [show Uᵀ * H * U = (Uᵀ * U) * diagonal hH.eigenvalues * (Uᵀ * U) by
      nth_rw 1 [hsp]
      simp [Matrix.mul_assoc], hU1, Matrix.one_mul, Matrix.mul_one],
    hH.trace_eq_sum_eigenvalues]
  simp only [dotProduct, mulVec_diagonal, RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by linear_combination hH.eigenvalues i * hz i

open scoped Matrix.Norms.L2Operator in
private lemma abs_entry_le_trace_of_posSemidef {d : Type*} [Fintype d]
    {P : Matrix d d ℝ} (hP : P.PosSemidef) (a b : d) : |P a b| ≤ P.trace := by
  classical
  have hent := (Matrix.norm_apply_le_l2_opNorm P a b).trans_eq' (Real.norm_eq_abs _).symm
  rw [hP.isHermitian.l2_opNorm_eq_norm_eigenvalues] at hent
  refine hent.trans ((pi_norm_le_iff_of_nonneg hP.trace_nonneg).mpr fun i ↦ ?_)
  rw [Real.norm_of_nonneg (hP.eigenvalues_nonneg i)]
  exact (Finset.single_le_sum (fun j _ ↦ hP.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq
    (by simpa using hP.isHermitian.trace_eq_sum_eigenvalues.symm)

private lemma exists_le_smul_one_of_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {P : Matrix d d ℝ} (hP : P.PosSemidef) : ∃ (a : ℝ) (V : Matrix d d ℝ),
      0 ≤ a ∧ P ≤ a • (1 : Matrix d d ℝ) ∧ V.PosSemidef ∧ V.trace ≤ 1 ∧ (V * P).trace = a := by
  rcases isEmpty_or_nonempty d with _ | _
  · exact ⟨0, 0, le_rfl, Matrix.le_iff.mpr (by simp [Subsingleton.elim P 0, PosSemidef.zero]),
      PosSemidef.zero, by simp, by simp⟩
  · have hPH := hP.isHermitian
    obtain ⟨j₀, -, hjmax⟩ :=
      Finset.exists_max_image Finset.univ hPH.eigenvalues Finset.univ_nonempty
    let a := hPH.eigenvalues j₀
    let u : d → ℝ := (hPH.eigenvectorBasis j₀).ofLp
    have huu : u ⬝ᵥ u = 1 := by
      have hn := congrArg (· ^ 2) (hPH.eigenvectorBasis.norm_eq_one j₀)
      rw [one_pow, EuclideanSpace.norm_sq_eq] at hn
      simpa [u, dotProduct, sq] using hn
    have hVP : (vecMulVec u u * P).trace = a := by
      rw [show (vecMulVec u u * P).trace = u ⬝ᵥ (P *ᵥ u) by
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hPH.isSymm.apply j i]; ring,
        show P *ᵥ u = a • u by simpa [a, u] using hPH.mulVec_eigenvectorBasis j₀,
        dotProduct_smul, smul_eq_mul, huu, mul_one]
    have hle_a : P ≤ a • (1 : Matrix d d ℝ) := by
      have hsp := hPH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hsp
      let U : Matrix d d ℝ := hPH.eigenvectorUnitary
      have hUU : U * Uᵀ = 1 := by
        simpa [U, star_eq_conjTranspose] using hPH.eigenvectorUnitary.2.2
      have hdiff : a • (1 : Matrix d d ℝ) - P =
          U * diagonal (fun i ↦ a - hPH.eigenvalues i) * Uᴴ := by
        conv_lhs => rhs; rw [hsp]
        simp only [U, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
          id_eq, Function.comp_def]
        rw [show a • (1 : Matrix d d ℝ) = (U * diagonal fun _ : d ↦ a) * Uᵀ by
          rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]]
        dsimp only [U]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
      rw [Matrix.le_iff, hdiff]
      exact (posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr
        (hjmax i (Finset.mem_univ i))).mul_mul_conjTranspose_same U
    exact ⟨a, vecMulVec u u, hP.eigenvalues_nonneg j₀, hle_a,
      by simpa using posSemidef_vecMulVec_self_star u,
      by simpa [Matrix.trace, diag_apply, vecMulVec_apply, dotProduct] using huu.le, hVP⟩

private lemma spectratope_rademacher_half {N K ι : Type*} {f : ι → Type*}
    [Fintype N] [Fintype K] [Fintype ι] [∀ k, Fintype (f k)] [∀ k, DecidableEq (f k)]
    (Y : BasicSpectratope N ι f) (F : Matrix N K ℝ)
    (hdual : ∀ V : ∀ k, Matrix (f k) (f k) ℝ, (∀ k, (V k).PosSemidef) →
      ((∑ k, symmPencilDual (Y.pencil k) (V k)) * (F * Fᵀ)).trace ≤
        (1 / 2 : ℝ) * Y.bound.supportFun (fun k ↦ (V k).trace))
    (hD : 1 ≤ ∑ k : ι, (Fintype.card (f k) : ℝ)) :
    let D : ℝ := ∑ k : ι, (Fintype.card (f k) : ℝ)
    let μR : Measure (K → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
    ∃ B : Set (K → ℝ), μR.real B ≤ 2 / 5 ∧
      ∀ x : K → ℝ, x ∉ B → (Real.sqrt (Real.log (5 * D)))⁻¹ • (F *ᵥ x) ∈ Y.toSet := by
  classical
  intro D μR
  have hFF : (F * Fᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose F
  choose a V ha_nn ha_le hV_psd hV_tr hV_eq using
    fun k ↦ exists_le_smul_one_of_posSemidef (posSemidef_symmPencilPlus (Y.isSymm k) hFF)
  let s (k : ι) := 2 * a k
  have hs_nn (k : ι) : 0 ≤ s k := mul_nonneg zero_le_two (ha_nn k)
  have hs_mem : s ∈ Y.bound.carrier :=
    Y.bound.mem_of_nonneg_of_forall_le_supportFun hs_nn fun μ hμ ↦ by
      have htr_le := hdual (fun k ↦ μ k • V k) fun k ↦ (hV_psd k).smul (hμ k)
      have hlhs : ((∑ k, symmPencilDual (Y.pencil k) (μ k • V k)) * (F * Fᵀ)).trace =
          (1 / 2 : ℝ) * (μ ⬝ᵥ s) := by
        rw [Finset.sum_mul, trace_sum]
        simp only [s, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← trace_mul_symmPencilPlus (Y.isSymm k) ((hV_psd k).isHermitian.isSymm.smul (μ k)),
          Matrix.smul_mul, trace_smul, smul_eq_mul, hV_eq k]
        ring
      have hrhs : Y.bound.supportFun (fun k ↦ (μ k • V k).trace) ≤ Y.bound.supportFun μ :=
        Y.bound.supportFun_mono fun k ↦ by
          rw [trace_smul, smul_eq_mul]
          exact (mul_le_mul_of_nonneg_left (hV_tr k) (hμ k)).trans_eq (mul_one _)
      linarith
  have hlog : 0 < Real.log (5 * D) := Real.log_pos (by linarith)
  let γ := 2 * Real.log (5 * D)
  let Q (k : ι) (m : K) := symmPencilEval (Y.pencil k) (fun i ↦ F i m)
  let bad (k : ι) : Set (K → ℝ) :=
    {x | ¬ (symmMatrixSeries (Q k) x * symmMatrixSeries (Q k) x ≤ (γ * (s k / 2)) • 1)}
  refine ⟨⋃ k, bad k, (measureReal_iUnion_fintype_le (μ := μR) bad).trans ?_,
    fun x hx ↦ ⟨s, hs_mem, fun k ↦ ?_⟩⟩
  · calc ∑ k, μR.real (bad k) ≤ ∑ k, 2 * (Fintype.card (f k) : ℝ) / (5 * D) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hsum : ∑ m, Q k m * Q k m ≤ (s k / 2) • (1 : Matrix (f k) (f k) ℝ) := by
              rw [← symmPencilPlus_mul_transpose]
              simpa [s] using ha_le k
            have htail := ProbabilityTheory.measureReal_not_sq_rademacherMatrixSeries_pi_le
              (γ := γ) (fun m ↦ isSymm_symmPencilEval (Y.isSymm k) _)
              (div_nonneg (hs_nn k) (by norm_num)) (mul_pos (by norm_num) hlog) hsum
            rwa [show Real.exp (-γ / 2) = (5 * D)⁻¹ by
              rw [show -γ / 2 = -Real.log (5 * D) by dsimp [γ]; ring, Real.exp_neg,
                Real.exp_log (by linarith)], ← div_eq_mul_inv] at htail
      _ = 2 * D / (5 * D) := by simp [D, Finset.sum_div, Finset.mul_sum]
      _ = 2 / 5 := mul_div_mul_right 2 5 (by linarith)
  · have hok := not_not.mp ((not_exists.mp (by simpa [mem_iUnion] using hx)) k)
    have hser : symmMatrixSeries (Q k) x = symmPencilEval (Y.pencil k) (F *ᵥ x) := by
      ext a b
      simp only [ProbabilityTheory.symmMatrixSeries_apply, Q, symmPencilEval_apply, mulVec,
        dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlin : symmPencilEval (Y.pencil k) ((Real.sqrt (Real.log (5 * D)))⁻¹ • (F *ᵥ x)) =
        (Real.sqrt (Real.log (5 * D)))⁻¹ • symmPencilEval (Y.pencil k) (F *ᵥ x) := by
      ext a b
      simp [symmPencilEval_apply, Finset.mul_sum, mul_assoc]
    rw [hser, Matrix.le_iff] at hok
    rw [hlin, smul_mul_smul_comm, ← sq, inv_pow, Real.sq_sqrt hlog.le, Matrix.le_iff]
    have hsm := hok.smul (inv_nonneg.mpr hlog.le)
    rwa [smul_sub, smul_smul, show (Real.log (5 * D))⁻¹ * (γ * (s k / 2)) = s k by
      have : Real.log (5 * D) ≠ 0 := hlog.ne'
      dsimp [γ]
      field_simp] at hsm

private lemma isClosed_forall_posSemidef {ι' : Type*} {g : ι' → Type*} :
    IsClosed {V : ∀ i : ι', Matrix (g i) (g i) ℝ | ∀ i, (V i).PosSemidef} := by
  rw [show {V : ∀ i : ι', Matrix (g i) (g i) ℝ | ∀ i, (V i).PosSemidef} =
    ⋂ i : ι', (fun V : ∀ i : ι', Matrix (g i) (g i) ℝ ↦ V i) ⁻¹' {A | A.PosSemidef} by ext; simp]
  exact isClosed_iInter fun i ↦ isClosed_setOfPred_posSemidef.preimage (continuous_apply i)

private lemma posDef_fromBlocks_zero {α β : Type*} [Finite α] [Finite β]
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ} (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosDef := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr
    (Matrix.IsSymm.fromBlocks h₁.isHermitian.isSymm rfl h₂.isHermitian.isSymm)) fun w hw ↦ ?_
  have hw_eq : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext x; cases x <;> rfl
  rw [star_trivial, hw_eq]
  simp only [fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.zero_mulVec, add_zero, zero_add]
  rcases ne_or_eq (w ∘ Sum.inl) 0 with hu | hu
  · exact add_pos_of_pos_of_nonneg (by simpa using h₁.dotProduct_mulVec_pos hu)
      (by simpa using h₂.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (by simpa using h₁.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa using h₂.dotProduct_mulVec_pos fun hy0 ↦ hw (funext fun x ↦ by
        cases x <;> [exact congr_fun hu _; exact congr_fun hy0 _]))

private lemma dotProduct_sum_symmPencilDual_le {N' ι' : Type*} {g : ι' → Type*}
    [Fintype N'] [Fintype ι'] [∀ i, Fintype (g i)] [∀ i, DecidableEq (g i)]
    (Y : BasicSpectratope N' ι' g) (V : ∀ i, Matrix (g i) (g i) ℝ) (hV : ∀ i, (V i).PosSemidef)
    {z : N' → ℝ} {r : ι' → ℝ} (hr : r ∈ Y.bound.carrier)
    (hle : ∀ i, symmPencilEval (Y.pencil i) z * symmPencilEval (Y.pencil i) z ≤ r i • 1) :
    z ⬝ᵥ ((∑ i, symmPencilDual (Y.pencil i) (V i)) *ᵥ z) ≤
      Y.bound.supportFun (fun i ↦ (V i).trace) := by
  rw [sum_mulVec, dotProduct_sum]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (Y.bound.dotProduct_le_supportFun hr _)
  rw [dotProduct_symmPencilDual_mulVec (Y.isSymm i) (hV i).isHermitian.isSymm]
  have hnn := (hV i).trace_mul_nonneg (Matrix.le_iff.mp (hle i))
  rwa [Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul,
    sub_nonneg, mul_comm] at hnn

private def matBox {α' : Type*} (g' : α' → Type*) (R : ℝ) :
    Set (∀ i, Matrix (g' i) (g' i) ℝ) :=
  Set.pi univ fun _ ↦ Set.pi univ fun _ ↦ Set.pi univ fun _ ↦ Icc (-R) R

private lemma isCompact_matBox {α' : Type*} (g' : α' → Type*) (R : ℝ) :
    IsCompact (matBox g' R) :=
  isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma posSemidef_mem_matBox {α' : Type*} {g' : α' → Type*} [Fintype α']
    [∀ i, Fintype (g' i)] {q : ∀ i, Matrix (g' i) (g' i) ℝ} (hq : ∀ i, (q i).PosSemidef)
    {r B : ℝ} (hr : 0 < r) (hle : r * ∑ i, (q i).trace ≤ B) : q ∈ matBox g' (B / r) :=
  fun i _ a _ b _ ↦ abs_le.mp ((abs_entry_le_trace_of_posSemidef (hq i) a b).trans
    ((le_div_iff₀' hr).mpr ((mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ (hq j).trace_nonneg) (Finset.mem_univ i)) hr.le).trans hle)))

end Helpers

section BilinHelpers

variable {q n M_U N_X ιU ιX : Type*} {d : ιU → Type*} {f : ιX → Type*}
  [Fintype q] [Fintype n] [Fintype M_U] [Fintype N_X] [Fintype ιU] [Fintype ιX]
  [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)] [∀ k, Fintype (f k)] [∀ k, DecidableEq (f k)]

private def pencilDualSum {N' ι' : Type*} {g : ι' → Type*} [Fintype N'] [Fintype ι']
    [∀ i, Fintype (g i)] [∀ i, DecidableEq (g i)] (Y : BasicSpectratope N' ι' g) :
    (∀ i, Matrix (g i) (g i) ℝ) →ₗ[ℝ] Matrix N' N' ℝ where
  toFun V := ∑ i, symmPencilDual (Y.pencil i) (V i)
  map_add' _ _ := by ext; simp [Matrix.sum_apply, Matrix.add_mul, trace_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Matrix.sum_apply, trace_smul, Finset.mul_sum]

private lemma isSymm_pencilDualSum {N' ι' : Type*} {g : ι' → Type*} [Fintype N'] [Fintype ι']
    [∀ i, Fintype (g i)] [∀ i, DecidableEq (g i)] (Y : BasicSpectratope N' ι' g)
    {V : ∀ i, Matrix (g i) (g i) ℝ} (hV : ∀ i, (V i).PosSemidef) :
    (pencilDualSum Y V).IsSymm := by
  change (∑ i, symmPencilDual (Y.pencil i) (V i))ᵀ = _
  rw [transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (isSymm_symmPencilDual (Y.isSymm i) (hV i).isHermitian.isSymm).eq

private def bilinBlock (U : Spectratope q M_U ιU d) (X : Spectratope n N_X ιX f) (M : Matrix q n ℝ)
    (Υ : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ) (Λ : ∀ k, Matrix (f k) (f k) ℝ) :
    Matrix (M_U ⊕ N_X) (M_U ⊕ N_X) ℝ :=
  Matrix.fromBlocks (pencilDualSum U.base Υ) (U.projᵀ * M * X.proj)
    ((U.projᵀ * M * X.proj)ᵀ) (pencilDualSum X.base Λ)

private def bilinObj (U : Spectratope q M_U ιU d) (X : Spectratope n N_X ιX f)
    (Υ : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ) (Λ : ∀ k, Matrix (f k) (f k) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (X.base.bound.supportFun (fun k ↦ (Λ k).trace) +
    U.base.bound.supportFun (fun ℓ ↦ (Υ ℓ).trace))

private lemma exists_strict_dual_spectratopeBilin (U : Spectratope q M_U ιU d)
    (X : Spectratope n N_X ιX f) (M : Matrix q n ℝ) :
    ∃ c : ℝ, 0 < c ∧ (bilinBlock U X M (fun _ ↦ c • 1) (fun _ ↦ c • 1)).PosDef := by
  let A := U.projᵀ * M * X.proj
  obtain ⟨c, hc, hpd⟩ := exists_smul_posDef_sub
    (posDef_fromBlocks_zero U.base.sum_symmPencilDual_one_posDef
      X.base.sum_symmPencilDual_one_posDef)
    (Matrix.IsSymm.fromBlocks isSymm_zero (by simp : (-A)ᵀ = -Aᵀ) isSymm_zero)
  refine ⟨c, hc, ?_⟩
  convert hpd using 1
  ext i j
  cases i <;> cases j <;>
    simp [bilinBlock, pencilDualSum, A, Matrix.sum_apply, trace_smul, Finset.mul_sum]

private lemma bddAbove_spectratopeBilin (U : Spectratope q M_U ιU d)
    (X : Spectratope n N_X ιX f) (M : Matrix q n ℝ) :
    BddAbove ((fun p : (q → ℝ) × (n → ℝ) ↦ p.1 ⬝ᵥ (M *ᵥ p.2)) '' (U.toSet ×ˢ X.toSet)) :=
  ((U.isCompact_toSet.prod X.isCompact_toSet).image
    (by simp only [dotProduct, mulVec]; fun_prop : Continuous fun p : (q → ℝ) × (n → ℝ) ↦
      p.1 ⬝ᵥ (M *ᵥ p.2))).bddAbove

end BilinHelpers

section SpectratopeBilin

variable {q n M_U N_X ιU ιX : Type*} {d : ιU → Type*} {f : ιX → Type*}
  [Fintype q] [Fintype n] [Fintype M_U] [Fintype N_X] [Fintype ιU] [Fintype ιX]
  [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)] [∀ k, Fintype (f k)] [∀ k, DecidableEq (f k)]

/-- Bilinear form maximum `sup_{η ∈ U, x ∈ X} ηᵀ M x` over two spectratopes. -/
@[expose] def spectratopeBilinMax (U : Spectratope q M_U ιU d) (X : Spectratope n N_X ιX f)
    (M : Matrix q n ℝ) : ℝ :=
  sSup ((fun p : (q → ℝ) × (n → ℝ) ↦ p.1 ⬝ᵥ (M *ᵥ p.2)) '' (U.toSet ×ˢ X.toSet))

/-- Any pair `η ∈ U.toSet`, `x ∈ X.toSet` satisfies `ηᵀ M x ≤ spectratopeBilinMax U X M`. -/
theorem dotProduct_mulVec_le_spectratopeBilinMax (U : Spectratope q M_U ιU d)
    (X : Spectratope n N_X ιX f) (M : Matrix q n ℝ) {η : q → ℝ} {x : n → ℝ}
    (hη : η ∈ U.toSet) (hx : x ∈ X.toSet) :
    η ⬝ᵥ (M *ᵥ x) ≤ spectratopeBilinMax U X M :=
  le_csSup (bddAbove_spectratopeBilin U X M) ⟨(η, x), ⟨hη, hx⟩, rfl⟩

/-- Nonnegativity of `spectratopeBilinMax U X M`, witnessed at `(0, 0)`. -/
theorem spectratopeBilinMax_nonneg (U : Spectratope q M_U ιU d) (X : Spectratope n N_X ιX f)
    (M : Matrix q n ℝ) : 0 ≤ spectratopeBilinMax U X M := by
  simpa using dotProduct_mulVec_le_spectratopeBilinMax U X M U.zero_mem_toSet X.zero_mem_toSet

/-- Symmetry of `U` equates `spectratopeBilinMax U X M` with `sup_{η ∈ U, x ∈ X} |ηᵀ M x|`. -/
theorem spectratopeBilinMax_eq_sSup_abs (U : Spectratope q M_U ιU d) (X : Spectratope n N_X ιX f)
    (M : Matrix q n ℝ) : spectratopeBilinMax U X M =
      sSup ((fun p : (q → ℝ) × (n → ℝ) ↦ |p.1 ⬝ᵥ (M *ᵥ p.2)|) '' (U.toSet ×ˢ X.toSet)) := by
  have hcomp := U.isCompact_toSet.prod X.isCompact_toSet
  have hne : (U.toSet ×ˢ X.toSet).Nonempty := ⟨(0, 0), U.zero_mem_toSet, X.zero_mem_toSet⟩
  have hb2 :
      BddAbove ((fun p : (q → ℝ) × (n → ℝ) ↦ |p.1 ⬝ᵥ (M *ᵥ p.2)|) '' (U.toSet ×ˢ X.toSet)) :=
    (hcomp.image (by simp only [dotProduct, mulVec]; fun_prop)).bddAbove
  refine le_antisymm (csSup_le (hne.image _) ?_) (csSup_le (hne.image _) ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact (le_abs_self _).trans (le_csSup hb2 ⟨p, hp, rfl⟩)
  · rintro _ ⟨⟨η, x⟩, ⟨hη, hx⟩, rfl⟩
    rw [abs_le]
    have hneg := dotProduct_mulVec_le_spectratopeBilinMax U X M (U.neg_mem_toSet hη) hx
    rw [neg_dotProduct] at hneg
    exact ⟨by linarith, dotProduct_mulVec_le_spectratopeBilinMax U X M hη hx⟩

/-- Any pair `η ∈ U.toSet`, `x ∈ X.toSet` satisfies `|ηᵀ M x| ≤ spectratopeBilinMax U X M`. -/
theorem abs_dotProduct_mulVec_le_spectratopeBilinMax (U : Spectratope q M_U ιU d)
    (X : Spectratope n N_X ιX f) (M : Matrix q n ℝ) {η : q → ℝ} {x : n → ℝ}
    (hη : η ∈ U.toSet) (hx : x ∈ X.toSet) :
    |η ⬝ᵥ (M *ᵥ x)| ≤ spectratopeBilinMax U X M := by
  refine abs_le.mpr ⟨?_, dotProduct_mulVec_le_spectratopeBilinMax U X M hη hx⟩
  have hneg := dotProduct_mulVec_le_spectratopeBilinMax U X M (U.neg_mem_toSet hη) hx
  rw [neg_dotProduct] at hneg
  linarith

/-- Semidefinite bilinear upper bound on two spectratopes `U` and `X`. -/
@[expose] def spectratopeBilinBound (U : Spectratope q M_U ιU d) (X : Spectratope n N_X ιX f)
    (M : Matrix q n ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (Υ : ∀ ℓ : ιU, Matrix (d ℓ) (d ℓ) ℝ) (Λ : ∀ k : ιX, Matrix (f k) (f k) ℝ),
    (∀ ℓ, (Υ ℓ).PosSemidef) ∧ (∀ k, (Λ k).PosSemidef) ∧
    (Matrix.fromBlocks (∑ ℓ, symmPencilDual (U.base.pencil ℓ) (Υ ℓ))
      (U.projᵀ * M * X.proj) ((U.projᵀ * M * X.proj)ᵀ)
      (∑ k, symmPencilDual (X.base.pencil k) (Λ k))).PosSemidef ∧
    v = (1 / 2 : ℝ) * (X.base.bound.supportFun (fun k ↦ (Λ k).trace) +
      U.base.bound.supportFun (fun ℓ ↦ (Υ ℓ).trace))}

/-- Nonnegativity of the semidefinite bilinear upper bound `spectratopeBilinBound U X M`. -/
theorem spectratopeBilinBound_nonneg (U : Spectratope q M_U ιU d) (X : Spectratope n N_X ιX f)
    (M : Matrix q n ℝ) : 0 ≤ spectratopeBilinBound U X M := by
  refine Real.sInf_nonneg ?_
  rintro v ⟨Υ, Λ, _, _, _, rfl⟩
  have := X.base.bound.supportFun_nonneg (fun k ↦ (Λ k).trace)
  have := U.base.bound.supportFun_nonneg (fun ℓ ↦ (Υ ℓ).trace)
  positivity

/-- Any dual-feasible `(Υ, Λ)` gives an upper bound on `spectratopeBilinBound U X M`. -/
theorem spectratopeBilinBound_le (U : Spectratope q M_U ιU d) (X : Spectratope n N_X ιX f)
    (M : Matrix q n ℝ) {Υ : ∀ ℓ : ιU, Matrix (d ℓ) (d ℓ) ℝ} {Λ : ∀ k : ιX, Matrix (f k) (f k) ℝ}
    (hΥ : ∀ ℓ, (Υ ℓ).PosSemidef) (hΛ : ∀ k, (Λ k).PosSemidef)
    (hblk : (Matrix.fromBlocks (∑ ℓ, symmPencilDual (U.base.pencil ℓ) (Υ ℓ))
      (U.projᵀ * M * X.proj) ((U.projᵀ * M * X.proj)ᵀ)
      (∑ k, symmPencilDual (X.base.pencil k) (Λ k))).PosSemidef) :
    spectratopeBilinBound U X M ≤
      (1 / 2 : ℝ) * (X.base.bound.supportFun (fun k ↦ (Λ k).trace) +
        U.base.bound.supportFun (fun ℓ ↦ (Υ ℓ).trace)) :=
  csInf_le ⟨0, by
    rintro v ⟨Υ', Λ', _, _, _, rfl⟩
    have := X.base.bound.supportFun_nonneg (fun k ↦ (Λ' k).trace)
    have := U.base.bound.supportFun_nonneg (fun ℓ ↦ (Υ' ℓ).trace)
    positivity⟩ ⟨Υ, Λ, hΥ, hΛ, hblk, rfl⟩

/-- Attainment of the semidefinite bilinear bound `spectratopeBilinBound U X M`. -/
theorem exists_mem_spectratopeBilinBound (U : Spectratope q M_U ιU d) (X : Spectratope n N_X ιX f)
    (M : Matrix q n ℝ) :
    ∃ (Υ : ∀ ℓ : ιU, Matrix (d ℓ) (d ℓ) ℝ) (Λ : ∀ k : ιX, Matrix (f k) (f k) ℝ),
      (∀ ℓ, (Υ ℓ).PosSemidef) ∧ (∀ k, (Λ k).PosSemidef) ∧
      (Matrix.fromBlocks (∑ ℓ, symmPencilDual (U.base.pencil ℓ) (Υ ℓ))
        (U.projᵀ * M * X.proj) ((U.projᵀ * M * X.proj)ᵀ)
        (∑ k, symmPencilDual (X.base.pencil k) (Λ k))).PosSemidef ∧
      (1 / 2 : ℝ) * (X.base.bound.supportFun (fun k ↦ (Λ k).trace) +
        U.base.bound.supportFun (fun ℓ ↦ (Υ ℓ).trace)) = spectratopeBilinBound U X M := by
  obtain ⟨c, hc, hslater⟩ := exists_strict_dual_spectratopeBilin U X M
  obtain ⟨rU, hrU, hcoercU⟩ := U.base.bound.exists_pos_mul_sum_le_supportFun
  obtain ⟨rX, hrX, hcoercX⟩ := X.base.bound.exists_pos_mul_sum_le_supportFun
  let p₀ : (∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ) × (∀ k, Matrix (f k) (f k) ℝ) :=
    (fun _ ↦ c • 1, fun _ ↦ c • 1)
  let V₀ := bilinObj U X p₀.1 p₀.2
  let F : Set ((∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ) × (∀ k, Matrix (f k) (f k) ℝ)) :=
    ({p | ∀ ℓ, (p.1 ℓ).PosSemidef} ∩ {p | ∀ k, (p.2 k).PosSemidef}) ∩
      {p | (bilinBlock U X M p.1 p.2).PosSemidef}
  have hFc : IsClosed F := (((isClosed_forall_posSemidef.preimage continuous_fst).inter
    (isClosed_forall_posSemidef.preimage continuous_snd)).inter
      (isClosed_setOfPred_posSemidef.preimage (continuous_pi fun i ↦ continuous_pi fun j ↦ by
        cases i <;> cases j <;> simp only [bilinBlock, pencilDualSum, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.sum_apply, symmPencilDual_apply, Matrix.trace, diag_apply,
          Matrix.mul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂] <;> fun_prop)))
  have hcont : Continuous (fun p : (∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ) × (∀ k, Matrix (f k) (f k) ℝ) ↦
      bilinObj U X p.1 p.2) := continuous_const.mul
    ((X.base.bound.continuous_supportFun.comp (continuous_pi fun _ ↦ by
        simp only [Matrix.trace, diag_apply]; fun_prop)).add
     (U.base.bound.continuous_supportFun.comp (continuous_pi fun _ ↦ by
        simp only [Matrix.trace, diag_apply]; fun_prop)))
  obtain ⟨⟨Υ, Λ⟩, ⟨⟨hΥ, hΛ⟩, hblk⟩, heq⟩ := exists_sInf_mem_of_isClosed hFc
    ((isCompact_matBox d (2 * V₀ / rU)).prod (isCompact_matBox f (2 * V₀ / rX)))
    (⟨⟨fun _ ↦ PosDef.one.posSemidef.smul hc.le, fun _ ↦ PosDef.one.posSemidef.smul hc.le⟩,
      hslater.posSemidef⟩ : p₀ ∈ F) hcont
    (fun q _ ↦ mul_nonneg (by norm_num) (add_nonneg (X.base.bound.supportFun_nonneg _)
      (U.base.bound.supportFun_nonneg _)))
    fun q ⟨⟨hqU, hqX⟩, _⟩ (hv : bilinObj U X q.1 q.2 ≤ V₀) ↦ ⟨posSemidef_mem_matBox hqU hrU (by
      have := hcoercU (fun ℓ' ↦ (q.1 ℓ').trace) (fun ℓ' ↦ (hqU ℓ').trace_nonneg)
      have := X.base.bound.supportFun_nonneg (fun k ↦ (q.2 k).trace)
      dsimp only [bilinObj] at hv
      linarith), posSemidef_mem_matBox hqX hrX (by
      have := hcoercX (fun k' ↦ (q.2 k').trace) (fun k' ↦ (hqX k').trace_nonneg)
      have := U.base.bound.supportFun_nonneg (fun ℓ ↦ (q.1 ℓ).trace)
      dsimp only [bilinObj] at hv
      linarith)⟩
  refine ⟨Υ, Λ, hΥ, hΛ, by simpa [bilinBlock, pencilDualSum] using hblk,
    heq.trans (congrArg sInf ?_)⟩
  ext
  constructor
  · rintro ⟨⟨Υ', Λ'⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨Υ', Λ', h1, h2, by simpa [bilinBlock, pencilDualSum] using h3, rfl⟩
  · rintro ⟨Υ', Λ', h1, h2, h3, rfl⟩
    exact ⟨(Υ', Λ'), ⟨⟨h1, h2⟩, by simpa [bilinBlock, pencilDualSum] using h3⟩, rfl⟩

/-- Weak duality `spectratopeBilinMax U X M ≤ spectratopeBilinBound U X M`. -/
theorem spectratopeBilinMax_le_bound (U : Spectratope q M_U ιU d) (X : Spectratope n N_X ιX f)
    (M : Matrix q n ℝ) : spectratopeBilinMax U X M ≤ spectratopeBilinBound U X M := by
  obtain ⟨Υ, Λ, hΥ, hΛ, hblk, hval⟩ := exists_mem_spectratopeBilinBound U X M
  rw [spectratopeBilinMax, ← hval]
  refine csSup_le ⟨_, ⟨(0, 0), ⟨U.zero_mem_toSet, X.zero_mem_toSet⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨_, _⟩, ⟨⟨u, ⟨s, hs, hleU⟩, rfl⟩, ⟨y, ⟨t, ht, hleX⟩, rfl⟩⟩, rfl⟩
  have hq := hblk.dotProduct_mulVec_nonneg (Sum.elim (-u) y)
  rw [star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl,
    Sum.elim_comp_inr, mulVec_neg, neg_dotProduct, dotProduct_add, dotProduct_add, mulVec_neg,
    dotProduct_neg, dotProduct_neg, neg_add_rev, neg_neg,
    show y ⬝ᵥ ((U.projᵀ * M * X.proj)ᵀ *ᵥ u) = u ⬝ᵥ ((U.projᵀ * M * X.proj) *ᵥ y) by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]] at hq
  have hU_le := dotProduct_sum_symmPencilDual_le U.base Υ hΥ hs hleU
  have hX_le := dotProduct_sum_symmPencilDual_le X.base Λ hΛ ht hleX
  have hproj := bilinear_proj_eq U.proj M X.proj u y
  dsimp only
  linarith

/-- Tightness of the semidefinite bilinear bound on two spectratopes:
`spectratopeBilinBound U X M ≤ √(2 log(5 D_X)) * √(2 log(5 D_U)) * spectratopeBilinMax U X M`. -/
theorem spectratopeBilinBound_le_mul_max (U : Spectratope q M_U ιU d) (X : Spectratope n N_X ιX f)
    (M : Matrix q n ℝ) (hDU : 1 ≤ ∑ ℓ : ιU, (Fintype.card (d ℓ) : ℝ))
    (hDX : 1 ≤ ∑ k : ιX, (Fintype.card (f k) : ℝ)) :
    spectratopeBilinBound U X M ≤
      Real.sqrt (2 * Real.log (5 * ∑ k : ιX, (Fintype.card (f k) : ℝ))) *
        Real.sqrt (2 * Real.log (5 * ∑ ℓ : ιU, (Fintype.card (d ℓ) : ℝ))) *
        spectratopeBilinMax U X M := by
  classical
  set B := spectratopeBilinBound U X M
  set Opt := spectratopeBilinMax U X M
  set DU := ∑ ℓ : ιU, (Fintype.card (d ℓ) : ℝ)
  set DX := ∑ k : ιX, (Fintype.card (f k) : ℝ)
  have hlogU : 0 < Real.log (5 * DU) := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log (5 * DX) := Real.log_pos (by linarith)
  by_cases hB : B ≤ 0
  · exact hB.trans (mul_nonneg (by positivity) (spectratopeBilinMax_nonneg U X M))
  push Not at hB
  -- Step 1: Apply conic Slater duality to obtain a dual PSD certificate `W₀`.
  let E := (∀ ℓ : ιU, Matrix (d ℓ) (d ℓ) ℝ) × (∀ k : ιX, Matrix (f k) (f k) ℝ)
  let A := U.projᵀ * M * X.proj
  let A₀ : Matrix (M_U ⊕ N_X) (M_U ⊕ N_X) ℝ := Matrix.fromBlocks 0 (-A) (-Aᵀ) 0
  let L : E →ₗ[ℝ] Matrix (M_U ⊕ N_X) (M_U ⊕ N_X) ℝ :=
    { toFun := fun p ↦ Matrix.fromBlocks (pencilDualSum U.base p.1) 0 0 (pencilDualSum X.base p.2)
      map_add' := fun _ _ ↦ by
        rw [Prod.fst_add, Prod.snd_add, map_add, map_add, fromBlocks_add, add_zero, zero_add]
      map_smul' := fun c p ↦ by
        rw [fromBlocks_smul, smul_zero, smul_zero, RingHom.id_apply]
        change Matrix.fromBlocks (pencilDualSum U.base (c • p.1)) 0 0
          (pencilDualSum X.base (c • p.2)) = _
        rw [map_smul, map_smul] }
  have hLA (p : E) : L p - A₀ = bilinBlock U X M p.1 p.2 := by
    ext i j; cases i <;> cases j <;> simp [L, bilinBlock, A₀, A]
  obtain ⟨c, hc, hslater⟩ := exists_strict_dual_spectratopeBilin U X M
  obtain ⟨W₀, hW₀, hBW₀, hLW₀⟩ := exists_psd_dual_of_bound (E := E) (m := M_U ⊕ N_X)
    (P := {p : E | (∀ ℓ, (p.1 ℓ).PosSemidef) ∧ (∀ k, (p.2 k).PosSemidef)})
    ⟨fun _ ↦ PosSemidef.zero, fun _ ↦ PosSemidef.zero⟩
    (fun _ h₁ _ h₂ ↦ ⟨fun ℓ ↦ (h₁.1 ℓ).add (h₂.1 ℓ), fun k ↦ (h₁.2 k).add (h₂.2 k)⟩)
    (fun _ _ hr h ↦ ⟨fun ℓ ↦ (h.1 ℓ).smul hr, fun k ↦ (h.2 k).smul hr⟩) L
    (fun _ hp ↦ Matrix.IsSymm.fromBlocks
      (isSymm_pencilDualSum U.base hp.1) rfl (isSymm_pencilDualSum X.base hp.2))
    (φ := fun p : E ↦ bilinObj U X p.1 p.2)
    (fun p₁ _ p₂ _ ↦ by
      change (1 / 2 : ℝ) * (X.base.bound.supportFun (fun k ↦ (p₁.2 k + p₂.2 k).trace) +
        U.base.bound.supportFun (fun ℓ ↦ (p₁.1 ℓ + p₂.1 ℓ).trace)) ≤ _
      simp only [trace_add]
      dsimp only [bilinObj]
      have hU := U.base.bound.supportFun_add_le (fun ℓ ↦ (p₁.1 ℓ).trace) (fun ℓ ↦ (p₂.1 ℓ).trace)
      have hX := X.base.bound.supportFun_add_le (fun k ↦ (p₁.2 k).trace) (fun k ↦ (p₂.2 k).trace)
      change U.base.bound.supportFun (fun ℓ ↦ (p₁.1 ℓ).trace + (p₂.1 ℓ).trace) ≤ _ at hU
      change X.base.bound.supportFun (fun k ↦ (p₁.2 k).trace + (p₂.2 k).trace) ≤ _ at hX
      linarith)
    (fun r p hr _ ↦ by
      change (1 / 2 : ℝ) * (X.base.bound.supportFun (fun k ↦ (r • p.2 k).trace) +
        U.base.bound.supportFun (fun ℓ ↦ (r • p.1 ℓ).trace)) = _
      simp only [trace_smul]
      change (1 / 2 : ℝ) * (X.base.bound.supportFun (r • fun k ↦ (p.2 k).trace) +
        U.base.bound.supportFun (r • fun ℓ ↦ (p.1 ℓ).trace)) = _
      rw [U.base.bound.supportFun_smul_of_nonneg hr, X.base.bound.supportFun_smul_of_nonneg hr]
      dsimp only [bilinObj]
      ring)
    (A₀ := A₀) (Matrix.IsSymm.fromBlocks isSymm_zero (by simp) isSymm_zero)
    (p₀ := (fun _ ↦ c • 1, fun _ ↦ c • 1))
    ⟨fun _ ↦ PosDef.one.posSemidef.smul hc.le, fun _ ↦ PosDef.one.posSemidef.smul hc.le⟩
    (by rwa [hLA])
    (B := B) (fun p hp hpsd ↦ spectratopeBilinBound_le U X M hp.1 hp.2 (by
      have hblk : (bilinBlock U X M p.1 p.2).PosSemidef := by rwa [← hLA p]
      simpa [bilinBlock, pencilDualSum] using hblk))
  -- Step 2: Factor `W₀ = F₀ F₀ᵀ` and diagonalize `H` by an orthogonal matrix `O`.
  let F₀ := Matrix.posSemidefRpow (1 / 2) W₀
  have hF₀F₀ : F₀ * F₀ᵀ = W₀ := by
    rw [(Matrix.isSymm_posSemidefRpow (1 / 2) W₀).eq, posSemidefRpow_half_mul_self hW₀]
  let F₁₀ : Matrix M_U (M_U ⊕ N_X) ℝ := Matrix.of fun i m ↦ -F₀ (Sum.inl i) m
  let F₂₀ : Matrix N_X (M_U ⊕ N_X) ℝ := Matrix.of fun j m ↦ F₀ (Sum.inr j) m
  let H := (1 / 2 : ℝ) • (F₁₀ᵀ * A * F₂₀ + (F₁₀ᵀ * A * F₂₀)ᵀ)
  have hHs : H.IsSymm := by
    rw [IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]
  let O : Matrix (M_U ⊕ N_X) (M_U ⊕ N_X) ℝ := (isHermitian_iff_isSymm.mpr hHs).eigenvectorUnitary
  have hOOt : O * Oᵀ = 1 := by
    simpa [O, star_eq_conjTranspose] using (isHermitian_iff_isSymm.mpr hHs).eigenvectorUnitary.2.2
  let F₁ := F₁₀ * O
  let F₂ := F₂₀ * O
  have hF₁W₁ (i₁ i₂ : M_U) : (F₁ * F₁ᵀ) i₁ i₂ = W₀ (Sum.inl i₁) (Sum.inl i₂) := by
    rw [show F₁ * F₁ᵀ = F₁₀ * F₁₀ᵀ by
      rw [show F₁ * F₁ᵀ = F₁₀ * (O * Oᵀ) * F₁₀ᵀ by simp [F₁, transpose_mul, Matrix.mul_assoc],
        hOOt, Matrix.mul_one]]
    simpa [Matrix.mul_apply, transpose_apply, F₁₀] using
      congr_fun (congr_fun hF₀F₀ (Sum.inl i₁)) (Sum.inl i₂)
  have hF₂W₂ (j₁ j₂ : N_X) : (F₂ * F₂ᵀ) j₁ j₂ = W₀ (Sum.inr j₁) (Sum.inr j₂) := by
    rw [show F₂ * F₂ᵀ = F₂₀ * F₂₀ᵀ by
      rw [show F₂ * F₂ᵀ = F₂₀ * (O * Oᵀ) * F₂₀ᵀ by simp [F₂, transpose_mul, Matrix.mul_assoc],
        hOOt, Matrix.mul_one]]
    simpa [Matrix.mul_apply, transpose_apply, F₂₀] using
      congr_fun (congr_fun hF₀F₀ (Sum.inr j₁)) (Sum.inr j₂)
  have hH_tr : B / 2 ≤ H.trace := by
    have hF0A : F₀ᵀ * A₀ * F₀ = (2 : ℝ) • H := by
      ext m₁ m₂
      simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, A₀, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.neg_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add, H,
        Matrix.smul_apply, Matrix.add_apply, F₁₀, F₂₀, Matrix.of_apply, smul_eq_mul, neg_mul,
        mul_neg, Finset.sum_mul]
      rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, add_comm]
      congr 1
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    have htr : (A₀ * W₀).trace = 2 * H.trace := by
      rw [← hF₀F₀, ← Matrix.mul_assoc A₀ F₀ F₀ᵀ, trace_mul_comm (A₀ * F₀) F₀ᵀ,
        ← Matrix.mul_assoc F₀ᵀ A₀ F₀, hF0A, trace_smul, smul_eq_mul]
    linarith
  -- Step 3: Apply the matrix Khintchine Rademacher tail bound separately to `U` and `X`.
  obtain ⟨BU, hBU_le, hBU_ok⟩ := spectratope_rademacher_half U.base F₁ (fun V hV ↦ by
    have htr := hLW₀ (V, 0) ⟨hV, fun _ ↦ PosSemidef.zero⟩
    have htr_eq : (L (V, 0) * W₀).trace = (pencilDualSum U.base V * (F₁ * F₁ᵀ)).trace := by
      simp [L, map_zero, Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_sum_type, hF₁W₁]
    dsimp only [bilinObj] at htr
    rw [show (fun k : ιX ↦ ((0 : ∀ k, Matrix (f k) (f k) ℝ) k).trace) = 0 from by ext; simp,
      X.base.bound.supportFun_zero, zero_add] at htr
    simpa [pencilDualSum, ← one_div] using htr_eq ▸ htr) hDU
  obtain ⟨BX, hBX_le, hBX_ok⟩ := spectratope_rademacher_half X.base F₂ (fun V hV ↦ by
    have htr := hLW₀ (0, V) ⟨fun _ ↦ PosSemidef.zero, hV⟩
    have htr_eq : (L (0, V) * W₀).trace = (pencilDualSum X.base V * (F₂ * F₂ᵀ)).trace := by
      simp [L, map_zero, Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_sum_type, hF₂W₂]
    dsimp only [bilinObj] at htr
    rw [show (fun ℓ : ιU ↦ ((0 : ∀ ℓ, Matrix (d ℓ) (d ℓ) ℝ) ℓ).trace) = 0 from by ext; simp,
      U.base.bound.supportFun_zero, add_zero] at htr
    simpa [pencilDualSum, ← one_div] using htr_eq ▸ htr) hDX
  -- Step 4: Select a Rademacher realization outside `BU ∪ BX ∪ badSgn` and conclude.
  let μR : Measure (M_U ⊕ N_X → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  let badSgn : Set (M_U ⊕ N_X → ℝ) := {x | ¬ ∀ m, x m ^ 2 = 1}
  have hbadSgn0 : μR.real badSgn = 0 := by
    have hae : ∀ᵐ x ∂μR, ∀ m, x m ^ 2 = 1 := Filter.eventually_all.mpr fun m ↦ by
      filter_upwards [(measurePreserving_eval
        (fun _ : M_U ⊕ N_X ↦ rademacherMeasure) m).quasiMeasurePreserving.ae
        (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id)] with x hx
      rcases hx with h1 | h1 <;> (change x m = _ at h1; rw [h1]; norm_num)
    rw [measureReal_def, measure_mono_null (fun _ hx ↦ hx) (ae_iff.mp hae), ENNReal.toReal_zero]
  obtain ⟨epsStar, heps⟩ : ∃ epsStar : M_U ⊕ N_X → ℝ, epsStar ∉ BU ∪ BX ∪ badSgn := by
    by_contra! hall
    have hu1 := measureReal_union_le (μ := μR) (BU ∪ BX) badSgn
    have hu2 := measureReal_union_le (μ := μR) BU BX
    rw [Set.eq_univ_of_forall hall, show μR.real Set.univ = 1 by simp [measureReal_def]] at hu1
    linarith
  simp only [mem_union, not_or] at heps
  let αU := Real.sqrt (Real.log (5 * DU))
  let αX := Real.sqrt (Real.log (5 * DX))
  have hbilin_eq : (F₁ *ᵥ epsStar) ⬝ᵥ (A *ᵥ (F₂ *ᵥ epsStar)) = H.trace := by
    rw [← diag_quadForm_of_sq_eq_one hHs (not_not.mp heps.2), bilinear_proj_eq F₁ A F₂,
      show Oᵀ * H * O = (1 / 2 : ℝ) • (F₁ᵀ * A * F₂ + (F₁ᵀ * A * F₂)ᵀ) by
        simp only [H, F₁, F₂, transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc],
      smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul,
      show epsStar ⬝ᵥ ((F₁ᵀ * A * F₂)ᵀ *ᵥ epsStar) = epsStar ⬝ᵥ ((F₁ᵀ * A * F₂) *ᵥ epsStar) by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]]
    ring
  have hOpt_ge : (αU * αX)⁻¹ * (B / 2) ≤ Opt := by
    have hmem := dotProduct_mulVec_le_spectratopeBilinMax U X M
      ⟨_, hBU_ok epsStar heps.1.1, rfl⟩ ⟨_, hBX_ok epsStar heps.1.2, rfl⟩
    rw [bilinear_proj_eq U.proj M X.proj, show U.projᵀ * M * X.proj = A from rfl, smul_dotProduct,
      mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show αU⁻¹ * (αX⁻¹ * ((F₁ *ᵥ epsStar) ⬝ᵥ (A *ᵥ (F₂ *ᵥ epsStar)))) =
        (αU * αX)⁻¹ * H.trace by rw [hbilin_eq, mul_inv]; ring] at hmem
    exact (mul_le_mul_of_nonneg_left hH_tr (by positivity)).trans hmem
  have hprod_rt : 2 * (αU * αX) =
      Real.sqrt (2 * Real.log (5 * DX)) * Real.sqrt (2 * Real.log (5 * DU)) := by
    dsimp [αU, αX]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    calc 2 * (Real.sqrt (Real.log (5 * DU)) * Real.sqrt (Real.log (5 * DX))) =
          (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sqrt (Real.log (5 * DU)) * Real.sqrt (Real.log (5 * DX))) := by
            rw [Real.mul_self_sqrt (by norm_num)]
      _ = _ := by ring
  rw [inv_mul_le_iff₀' (by positivity), div_le_iff₀' (by norm_num)] at hOpt_ge
  have hOpt2 : B ≤ 2 * (αU * αX) * Opt := by linarith
  rwa [hprod_rt] at hOpt2

end SpectratopeBilin

/- Semidefinite bilinear rounding guarantee instantiated on the `2 × 2` spectral-norm ball. -/
example (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    let U := spectralBallBasicSpectratope.toSpectratope
    spectratopeBilinMax U U M ≤ spectratopeBilinBound U U M ∧
      spectratopeBilinBound U U M ≤
        Real.sqrt (2 * Real.log (5 * 4)) * Real.sqrt (2 * Real.log (5 * 4)) *
          spectratopeBilinMax U U M := by
  intro U
  have hup := spectratopeBilinBound_le_mul_max U U M (by norm_num) (by norm_num)
  rw [show ∑ _ : Fin 1, (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 4 by norm_num] at hup
  exact ⟨spectratopeBilinMax_le_bound U U M, hup⟩

end PaperLib.Optimization
