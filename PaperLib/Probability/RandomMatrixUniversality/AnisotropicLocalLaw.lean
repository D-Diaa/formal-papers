module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.RandomMatrixUniversality.RidgeRiskAlgebra
public import PaperLib.Probability.RandomMatrixUniversality.SilversteinResolvent
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Knowles--Yin Anisotropic Sample Covariance Local Law and Ridge Regression Risk

Under standard Lean axioms, upper-half-plane spectral domain (`knowlesYinSpectralDomain`) and
isotropic control
parameter (`knowlesYinControl`); the canonical Knowles--Yin / Ledoit--Péché / Rubio--Mestre
anisotropic sample covariance local law and quadratic resolvent equivalents `megatheorem`
(`knowles_yin_anisotropic_local_law`) in uniform stochastic domination form; its proved
`@[megatheorem_corollary]` consequences (clause projections, entrywise specializations, isotropic
and genuinely anisotropic two-scale Rademacher specializations, and the proportional-asymptotic
out-of-sample excess risk formula `anisotropic_ridge_condRisk_asymptotic_limit` for anisotropic
ridge regression); and (under standard Lean axioms) `1 × 1` exact Silverstein--Marchenko--Pastur and
two-scale
anisotropic base cases together with a deterministic centering/scaling sharpness counterexample.

## Main declarations

* `knowlesYinSpectralDomain`, `knowlesYinSpectralDomain_def`, `mem_knowlesYinSpectralDomain_iff`,
  `knowlesYinSpectralDomain_nonempty`, `zero_notMem_knowlesYinSpectralDomain`,
  `knowlesYinControl`, `knowlesYinControl_def`, `knowlesYinControl_nonneg`,
  `IsAnisotropicCovEnsemble.posSemidef`, `IsKnowlesYinRegularPopCov`,
  `isKnowlesYinRegularPopCov_def`, `sum_eigenvalues₀_sq_div_norm_one_add_mul_lt`,
  `isKnowlesYinRegularPopCov_one`, `isKnowlesYinRegularPopCov_twoScale`.
* `knowles_yin_anisotropic_local_law` (`megatheorem`), `knowles_yin_uhp_isotropic`,
  `knowles_yin_uhp_trace`, `knowles_yin_ridge_trace`, `knowles_yin_quad_isotropic`,
  `knowles_yin_quad_trace`, `knowles_yin_uhp_entrywise`, `knowles_yin_quad_entrywise`,
  `knowles_yin_isotropic_rademacher`, `knowles_yin_two_scale_anisotropic`,
  `anisotropic_ridge_condRisk_asymptotic_limit` (`@[megatheorem_corollary]`).
* `one_by_one_silverstein_ridge_exact`, `two_scale_anisotropic_quadDenom_pos`,
  `not_isKnowlesYinRegularPopCov_spike`, `const_two_sampleCov_fails_ridge_trace`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Under standard Lean axioms, spectral domain, control parameter, and ensemble helpers -/

/-- Knowles--Yin anisotropic upper-half-plane spectral domain
`{z ∈ ℂ₊ | τ ≤ ‖z‖ ≤ τ⁻¹ ∧ n ^ (-1 + τ) ≤ Im z ≤ τ⁻¹}`. -/
def knowlesYinSpectralDomain (n : ℕ) (τ : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ τ ≤ ‖z‖ ∧ ‖z‖ ≤ τ⁻¹ ∧ (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ z.im ∧ z.im ≤ τ⁻¹}
/-- Definitional expansion of `ProbabilityTheory.knowlesYinSpectralDomain`. -/
theorem knowlesYinSpectralDomain_def (n : ℕ) (τ : ℝ) :
    knowlesYinSpectralDomain n τ =
      {z : ℂ | 0 < z.im ∧ τ ≤ ‖z‖ ∧ ‖z‖ ≤ τ⁻¹ ∧ (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ z.im ∧ z.im ≤ τ⁻¹} :=
  (rfl)
/-- Membership characterization for `ProbabilityTheory.knowlesYinSpectralDomain`. -/
@[simp, grind =] theorem mem_knowlesYinSpectralDomain_iff {n : ℕ} {τ : ℝ} {z : ℂ} :
    z ∈ knowlesYinSpectralDomain n τ ↔
      0 < z.im ∧ τ ≤ ‖z‖ ∧ ‖z‖ ≤ τ⁻¹ ∧ (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ z.im ∧ z.im ≤ τ⁻¹ := Iff.rfl
/-- Non-emptiness witness: for `1 ≤ n` and `τ ∈ (0, 1)`, `Complex.I` lies in
`knowlesYinSpectralDomain n τ`. -/
theorem knowlesYinSpectralDomain_nonempty {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) : (knowlesYinSpectralDomain n τ).Nonempty := by
  refine ⟨Complex.I, ?_⟩
  have hinv_ge1 : (1 : ℝ) ≤ τ⁻¹ := (one_le_inv₀ hτ.1).mpr hτ.2.le
  have hpow_le1 : (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (by linarith [hτ.2])
  rw [mem_knowlesYinSpectralDomain_iff]
  exact ⟨by simp, by simpa using hτ.2.le, by simpa using hinv_ge1, by simpa using hpow_le1,
    by simpa using hinv_ge1⟩
/-- Non-tautology witness: `0` never belongs to `knowlesYinSpectralDomain n τ`. -/
theorem zero_notMem_knowlesYinSpectralDomain (n : ℕ) (τ : ℝ) :
    (0 : ℂ) ∉ knowlesYinSpectralDomain n τ := fun h0 ↦ by have h := h0.1; norm_num at h

/-- Knowles--Yin isotropic local-law control parameter
`√((Im m_{fc,n}(z)) / (n * Im z)) + (n * Im z)⁻¹`. -/
def knowlesYinControl (n : ℕ) {p : ℕ} (S : Matrix (Fin p) (Fin p) ℂ) (hS : S.PosSemidef)
    (z : ℂ) : ℝ :=
  Real.sqrt ((silversteinCompanionTransform n hS z).im / ((n : ℝ) * z.im)) + ((n : ℝ) * z.im)⁻¹
/-- Definitional expansion of `ProbabilityTheory.knowlesYinControl`. -/
theorem knowlesYinControl_def (n : ℕ) {p : ℕ} (S : Matrix (Fin p) (Fin p) ℂ) (hS : S.PosSemidef)
    (z : ℂ) :
    knowlesYinControl n S hS z =
      Real.sqrt ((silversteinCompanionTransform n hS z).im / ((n : ℝ) * z.im)) +
        ((n : ℝ) * z.im)⁻¹ := (rfl)
/-- `ProbabilityTheory.knowlesYinControl` is nonnegative whenever `0 ≤ z.im`. -/
theorem knowlesYinControl_nonneg (n : ℕ) {p : ℕ} (S : Matrix (Fin p) (Fin p) ℂ) (hS : S.PosSemidef)
    {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ knowlesYinControl n S hS z := by
  rw [knowlesYinControl_def]; exact add_nonneg (Real.sqrt_nonneg _) (by positivity)

/-- For every `n ≥ 1`, an anisotropic covariance ensemble has positive semidefinite population
covariance `popCovSeq n`. -/
theorem IsAnisotropicCovEnsemble.posSemidef {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {pDim : ℕ → ℕ}
    {popCovSeq : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ}
    {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γMin γMax σMin σMax : ℝ} {μ : ℕ → ℝ}
    (hCov : IsAnisotropicCovEnsemble P pDim popCovSeq X γMin γMax σMin σMax μ)
    {n : ℕ} (hn : 1 ≤ n) : (popCovSeq n).PosSemidef :=
  (((isAnisotropicCovEnsemble_def _ _ _ _ _ _ _ _ _).mp hCov).2.2.2.2.2 n hn).2.2.choose.posSemidef

/-- Knowles--Yin uniform spectral non-singularity (regularity) condition on the population
covariance sequence `popCovSeq`: there exists `c₀ > 0` such that for all `n ≥ 1`, every `z ∈ ℂ₊`,
and every eigenvalue `t_i` of `popCovSeq n`, `c₀ ≤ ‖1 + t_i * m_{fc,n}(z)‖`.

This rules out supercritical, critical, and downward BBP spikes as well as singular spectral edges
where the deterministic resolvent surrogate `Π_n(z) = -z⁻¹ (I + m_{fc,n}(z) Σ_n)⁻¹` loses uniform
operator-norm boundedness (Knowles--Yin 2017, Definition 2.7(ii); Alt--Erdős--Krüger 2017;
Erdős--Krüger--Schröder 2020, Theorem 2.5). -/
def IsKnowlesYinRegularPopCov (pDim : ℕ → ℕ)
    (popCovSeq : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) : Prop :=
  ∃ c₀ > 0, ∀ n ≥ 1, ∀ (hS : (popCovSeq n).PosSemidef) (z : ℂ), 0 < z.im →
    ∀ i, c₀ ≤
      ‖1 + (hS.isHermitian.eigenvalues₀ i : ℂ) * silversteinCompanionTransform n hS z‖

/-- Definitional expansion of `ProbabilityTheory.IsKnowlesYinRegularPopCov`. -/
theorem isKnowlesYinRegularPopCov_def (pDim : ℕ → ℕ)
    (popCovSeq : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ) :
    IsKnowlesYinRegularPopCov pDim popCovSeq ↔
      ∃ c₀ > 0, ∀ n ≥ 1, ∀ (hS : (popCovSeq n).PosSemidef) (z : ℂ), 0 < z.im →
        ∀ i, c₀ ≤ ‖1 + (hS.isHermitian.eigenvalues₀ i : ℂ) *
          silversteinCompanionTransform n hS z‖ := Iff.rfl

/-- Imaginary-part inequality for the Silverstein companion transform on `ℂ₊`:
`n⁻¹ ∑_i t_i² / ‖1 + t_i m_{fc,n}(z)‖² < ‖m_{fc,n}(z)‖⁻²`. -/
theorem sum_eigenvalues₀_sq_div_norm_one_add_mul_lt {p n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {z : ℂ} (hz : 0 < z.im) :
    (n : ℝ)⁻¹ * ∑ i, (hS.isHermitian.eigenvalues₀ i) ^ 2 /
      ‖1 + (hS.isHermitian.eigenvalues₀ i : ℂ) * silversteinCompanionTransform n hS z‖ ^ 2 <
      (‖silversteinCompanionTransform n hS z‖ ^ 2)⁻¹ := by
  set m := silversteinCompanionTransform n hS z
  set t := hS.isHermitian.eigenvalues₀
  obtain ⟨hm_im, heq⟩ := (isSilversteinCompanionUHP_def n hS z _).mp
    (isSilversteinCompanionUHP_silversteinCompanionTransform hn hS hz)
  have him := congrArg Complex.im heq
  have hterm (i : Fin (Fintype.card (Fin p))) :
      ((t i : ℂ) / (1 + (t i : ℂ) * m)).im =
        -((t i) ^ 2 * m.im / ‖1 + (t i : ℂ) * m‖ ^ 2) := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.inv_im, Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.normSq_eq_norm_sq]
    ring
  rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq, Complex.sub_im,
    show ((n : ℂ)⁻¹ * ∑ i, (t i : ℂ) / (1 + (t i : ℂ) * m)).im =
      (n : ℝ)⁻¹ * ∑ i, ((t i : ℂ) / (1 + (t i : ℂ) * m)).im by
      rw [show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]] at him
  simp_rw [hterm, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add] at him
  have hsum_eq : (n : ℝ)⁻¹ * ∑ i, (t i) ^ 2 * m.im / ‖1 + (t i : ℂ) * m‖ ^ 2 =
      m.im * ((n : ℝ)⁻¹ * ∑ i, (t i) ^ 2 / ‖1 + (t i : ℂ) * m‖ ^ 2) := by
    rw [← mul_assoc, mul_comm m.im, mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [neg_div, neg_neg, hsum_eq, div_eq_mul_inv] at him
  exact lt_of_mul_lt_mul_left (by linarith : m.im * ((n : ℝ)⁻¹ * ∑ i, (t i) ^ 2 /
    ‖1 + (t i : ℂ) * m‖ ^ 2) < m.im * (‖m‖ ^ 2)⁻¹) hm_im.le

private lemma eigenvalues₀_congr {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℂ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card (Fin p))) :
    hA.eigenvalues₀ i = hB.eigenvalues₀ i := by
  subst hAB; rfl

private lemma eigenvalues₀_diagonal_mem_range {p : ℕ} {d : Fin p → ℝ}
    (hH : (Matrix.diagonal fun j : Fin p ↦ (d j : ℂ)).IsHermitian)
    (i : Fin (Fintype.card (Fin p))) : ∃ j : Fin p, hH.eigenvalues₀ i = d j := by
  let k := Fintype.equivOfCardEq (Fintype.card_fin _) i
  have hne : hH.eigenvectorBasis k ≠ 0 := hH.eigenvectorBasis.orthonormal.ne_zero k
  have hex : ∃ j : Fin p, (hH.eigenvectorBasis k).ofLp j ≠ 0 := by
    by_contra h; push Not at h; exact hne (by ext j; exact h j)
  obtain ⟨j, hj⟩ := hex
  have hmul := congr_fun (hH.mulVec_eigenvectorBasis k) j
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply] at hmul
  exact ⟨j, by
    rw [← hH.eigenvalues_apply_equivOfCardEq i]
    exact (Complex.ofReal_injective (mul_right_cancel₀ hj hmul)).symm⟩

private lemma sum_eigenvalues₀_eq_trace_re {p : ℕ} {S : Matrix (Fin p) (Fin p) ℂ}
    (hH : S.IsHermitian) : ∑ i, hH.eigenvalues₀ i = S.trace.re := by
  have hspec : S = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) := hH.spectral_theorem
  have htr : S.trace = ∑ j : Fin p, (hH.eigenvalues j : ℂ) := by
    conv_lhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, Matrix.one_mul, Matrix.trace_diagonal]
    simp
  rw [htr, Complex.re_sum]
  simp_rw [Complex.ofReal_re]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun i ↦ hH.eigenvalues₀ i)).symm

private lemma eigenvalues₀_one_eq_one' {p : ℕ} (i : Fin (Fintype.card (Fin p))) :
    (Matrix.PosSemidef.one (n := Fin p) (R := ℂ)).isHermitian.eigenvalues₀ i = 1 := by
  have h1 : (1 : Matrix (Fin p) (Fin p) ℂ) = Matrix.diagonal fun _ : Fin p ↦ ((1 : ℝ) : ℂ) := by
    ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have hH' : (Matrix.diagonal fun _ : Fin p ↦ ((1 : ℝ) : ℂ)).IsHermitian :=
    h1 ▸ (Matrix.PosSemidef.one (n := Fin p) (R := ℂ)).isHermitian
  obtain ⟨_, hj⟩ := eigenvalues₀_diagonal_mem_range hH' i
  rw [eigenvalues₀_congr h1 _ hH' i, hj]

private lemma norm_one_add_mul_silversteinCompanionTransform_one_ge {n : ℕ} (hn : 1 ≤ n)
    (hS : (1 : Matrix (Fin n) (Fin n) ℂ).PosSemidef) {z : ℂ} (hz : 0 < z.im)
    (i : Fin (Fintype.card (Fin n))) :
    (1 / 2 : ℝ) ≤
      ‖1 + (hS.isHermitian.eigenvalues₀ i : ℂ) * silversteinCompanionTransform n hS z‖ := by
  set m := silversteinCompanionTransform n hS z
  have hm_im : 0 < m.im := ((isSilversteinCompanionUHP_def n hS z _).mp
    (isSilversteinCompanionUHP_silversteinCompanionTransform hn hS hz)).1
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hm_im
  have h1m_pos : 0 < ‖(1 : ℂ) + m‖ := norm_pos_iff.mpr fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hlt := sum_eigenvalues₀_sq_div_norm_one_add_mul_lt hn hS hz
  have heig : ∀ j, hS.isHermitian.eigenvalues₀ j = 1 := eigenvalues₀_one_eq_one'
  simp_rw [heig, one_pow, Complex.ofReal_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hlt
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (n : ℝ)⁻¹ * ((n : ℝ) * (1 / ‖(1 : ℂ) + m‖ ^ 2)) = (‖(1 : ℂ) + m‖ ^ 2)⁻¹ by
    field_simp [hn_ne]] at hlt
  have hsq : ‖m‖ ^ 2 < ‖(1 : ℂ) + m‖ ^ 2 := by
    rwa [inv_lt_inv₀ (sq_pos_of_pos h1m_pos) (sq_pos_of_pos hm_pos)] at hlt
  have hlt_norm : ‖m‖ < ‖(1 : ℂ) + m‖ := by nlinarith [norm_nonneg m, norm_nonneg ((1 : ℂ) + m)]
  have htri : (1 : ℝ) ≤ ‖(1 : ℂ) + m‖ + ‖m‖ := by
    simpa only [add_sub_cancel_right, norm_one] using norm_sub_le ((1 : ℂ) + m) m
  rw [heig i, Complex.ofReal_one, one_mul]; linarith

/-- Isotropic regularity witness: `Σ_n = I_n` satisfies `IsKnowlesYinRegularPopCov` with
uniform non-singularity constant `c₀ = 1 / 2`. -/
theorem isKnowlesYinRegularPopCov_one :
    IsKnowlesYinRegularPopCov (fun n ↦ n) (fun n ↦ (1 : Matrix (Fin n) (Fin n) ℂ)) :=
  ⟨1 / 2, by norm_num, fun _ hn hS _ hz i ↦
    norm_one_add_mul_silversteinCompanionTransform_one_ge hn hS hz i⟩

/-- Two-scale anisotropic regularity witness: `anisotropicTwoScalePopCov` satisfies
`IsKnowlesYinRegularPopCov` with uniform non-singularity constant `c₀ = 1 / 3`. -/
theorem isKnowlesYinRegularPopCov_twoScale :
    IsKnowlesYinRegularPopCov (fun n ↦ n) anisotropicTwoScalePopCov := by
  refine ⟨1 / 3, by norm_num, fun n hn hS z hz i ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : anisotropicTwoScalePopCov 1 = 1 := by
      ext a b; fin_cases a; fin_cases b; simp [anisotropicTwoScalePopCov_def]
    have hhalf : ∀ (S : Matrix (Fin 1) (Fin 1) ℂ), S = 1 → ∀ (hS : S.PosSemidef),
        (1 / 2 : ℝ) ≤
          ‖1 + (hS.isHermitian.eigenvalues₀ i : ℂ) * silversteinCompanionTransform 1 hS z‖ := by
      rintro _ rfl hS
      exact norm_one_add_mul_silversteinCompanionTransform_one_ge le_rfl hS hz i
    linarith [hhalf _ h1 hS]
  · have hn2 : 2 ≤ n := by omega
    set m := silversteinCompanionTransform n hS z
    set t := hS.isHermitian.eigenvalues₀
    have hm_im : 0 < m.im := ((isSilversteinCompanionUHP_def n hS z _).mp
      (isSilversteinCompanionUHP_silversteinCompanionTransform hn hS hz)).1
    have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hm_im
    have h12m_pos : 0 < ‖(1 : ℂ) + 2 * m‖ := norm_pos_iff.mpr fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
    have hdiag : anisotropicTwoScalePopCov n =
        Matrix.diagonal fun j : Fin n ↦ ((if j.val = 0 then (1 : ℝ) else 2 : ℝ) : ℂ) := by
      ext a b; by_cases hab : a = b <;> simp [anisotropicTwoScalePopCov_def, hab]
      split_ifs <;> simp
    have hH' : (Matrix.diagonal fun j : Fin n ↦
        ((if j.val = 0 then (1 : ℝ) else 2 : ℝ) : ℂ)).IsHermitian := hdiag ▸ hS.isHermitian
    have ht_cases : ∀ j, t j = 1 ∨ t j = 2 := fun j ↦ by
      obtain ⟨k, hk⟩ := eigenvalues₀_diagonal_mem_range hH' j
      dsimp only [t]; rw [eigenvalues₀_congr hdiag hS.isHermitian hH' j, hk]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hsum_t : ∑ j, t j = 2 * (n : ℝ) - 1 := by
      rw [sum_eigenvalues₀_eq_trace_re hS.isHermitian, hdiag, Matrix.trace_diagonal, Complex.re_sum]
      simp_rw [Complex.ofReal_re]
      have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      have herase : ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
          (if x.val = 0 then (1 : ℝ) else 2) = 2 * ((n : ℝ) - 1) := by
        calc ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
                (if x.val = 0 then (1 : ℝ) else 2)
            = ∑ _x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (2 : ℝ) :=
              Finset.sum_congr rfl fun x hx ↦ by
                have hx0 : x.val ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hx).1 (Fin.ext hval)
                simp [hx0]
          _ = 2 * ((n : ℝ) - 1) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]; ring
      simp [herase]; ring
    classical
    let s2 := Finset.univ.filter (fun j ↦ t j = 2)
    have hcard_s2 : (s2.card : ℝ) = (n : ℝ) - 1 := by
      have hsplit : ∑ j, t j = ∑ j ∈ s2, t j + ∑ j ∈ s2ᶜ, t j := by
        rw [Finset.sum_add_sum_compl]
      have hs2_sum : ∑ j ∈ s2, t j = 2 * (s2.card : ℝ) := by
        rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
          nsmul_eq_mul]; ring
      have hs1_sum : ∑ j ∈ s2ᶜ, t j = (n : ℝ) - (s2.card : ℝ) := by
        have hval : ∀ j ∈ s2ᶜ, t j = 1 := fun j hj ↦ by
          have hne : t j ≠ 2 := by simpa [s2] using hj
          exact (ht_cases j).resolve_right hne
        have hcard_c : s2ᶜ.card = n - s2.card :=
          (Finset.card_compl s2).trans
            ((congrArg (· - s2.card) (Fintype.card_fin _)).trans
              (congrArg (· - s2.card) (Fintype.card_fin n)))
        have hs2_le : s2.card ≤ n := by simpa [Fintype.card_fin] using s2.card_le_univ
        rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard_c, nsmul_eq_mul, mul_one,
          Nat.cast_sub hs2_le]
      linarith
    have hlt := sum_eigenvalues₀_sq_div_norm_one_add_mul_lt hn hS hz
    have hdrop : (s2.card : ℝ) * (4 / ‖(1 : ℂ) + 2 * m‖ ^ 2) ≤
        ∑ j, (t j) ^ 2 / ‖1 + (t j : ℂ) * m‖ ^ 2 := by
      calc (s2.card : ℝ) * (4 / ‖(1 : ℂ) + 2 * m‖ ^ 2)
          = ∑ _j ∈ s2, (4 : ℝ) / ‖(1 : ℂ) + 2 * m‖ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ j ∈ s2, (t j) ^ 2 / ‖1 + (t j : ℂ) * m‖ ^ 2 :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [(Finset.mem_filter.mp hj).2]; norm_num
        _ ≤ ∑ j, (t j) ^ 2 / ‖1 + (t j : ℂ) * m‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    have hhalf_le : (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
      linarith
    have h2m_lt : 2 * ‖m‖ ^ 2 < ‖(1 : ℂ) + 2 * m‖ ^ 2 := by
      have hstep : 2 / ‖(1 : ℂ) + 2 * m‖ ^ 2 < (‖m‖ ^ 2)⁻¹ := calc
        2 / ‖(1 : ℂ) + 2 * m‖ ^ 2
            = (1 / 2 : ℝ) * (4 / ‖(1 : ℂ) + 2 * m‖ ^ 2) := by ring
        _ ≤ (((n : ℝ) - 1) / (n : ℝ)) * (4 / ‖(1 : ℂ) + 2 * m‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hhalf_le (by positivity)
        _ = (n : ℝ)⁻¹ * ((s2.card : ℝ) * (4 / ‖(1 : ℂ) + 2 * m‖ ^ 2)) := by
            rw [hcard_s2]; ring
        _ ≤ (n : ℝ)⁻¹ * ∑ j, (t j) ^ 2 / ‖1 + (t j : ℂ) * m‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hdrop (by positivity)
        _ < (‖m‖ ^ 2)⁻¹ := hlt
      have hmul := (div_lt_iff₀ (sq_pos_of_pos h12m_pos)).mp hstep
      have hmul2 := mul_lt_mul_of_pos_right hmul (sq_pos_of_pos hm_pos)
      rwa [mul_right_comm, inv_mul_cancel₀ (sq_pos_of_pos hm_pos).ne', one_mul] at hmul2
    rcases ht_cases i with hi1 | hi2
    · rw [hi1, Complex.ofReal_one, one_mul]
      set w : ℂ := 1 + m
      have hmw : m = w - 1 := by simp [w]
      have h2mw : (1 : ℂ) + 2 * m = 2 * w - 1 := by simp [w]; ring
      rw [h2mw, hmw] at h2m_lt
      have hid : ‖2 * w - 1‖ ^ 2 - 2 * ‖w - 1‖ ^ 2 = 2 * ‖w‖ ^ 2 - 1 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
          Complex.re_ofNat, Complex.im_ofNat]
        ring
      have hw_sq : (1 / 2 : ℝ) < ‖w‖ ^ 2 := by linarith
      nlinarith [norm_nonneg w]
    · rw [hi2, Complex.ofReal_ofNat]
      have hmn : ‖m‖ < ‖(1 : ℂ) + 2 * m‖ := by
        nlinarith [norm_nonneg m, norm_nonneg ((1 : ℂ) + 2 * m)]
      have htri : (1 : ℝ) ≤ ‖(1 : ℂ) + 2 * m‖ + 2 * ‖m‖ := by
        have h := norm_sub_le ((1 : ℂ) + 2 * m) (2 * m)
        simpa only [add_sub_cancel_right, norm_one, norm_mul, Complex.norm_ofNat] using h
      linarith

/-! ### Under standard Lean axioms, linear-algebra and stochastic-domination helpers -/

private lemma inner_single_toEuclideanLin_single {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ)
    (i j : Fin p) :
    ⟪EuclideanSpace.single i (1 : ℂ),
      Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℂ))⟫_ℂ = M i j := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct]

private lemma inner_toEuclideanLin_eq_dotProduct {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ)
    (v w : EuclideanSpace ℂ (Fin p)) :
    ⟪v, Matrix.toEuclideanLin M w⟫_ℂ = star v.ofLp ⬝ᵥ M.mulVec w.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, Pi.star_apply, Matrix.toLpLin_apply, mul_comm]

private lemma isAsymptoticallyDominated_congr_of_pos {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : ℕ → Type*} {E : Type*} [SeminormedAddCommGroup E] {P : ∀ n, Measure (Ω n)}
    {U : ∀ n, Set (ι n)} {ξ₁ ξ₂ : ∀ n, ι n → Ω n → E} {ζ₁ ζ₂ : ∀ n, ι n → Ω n → ℝ}
    (h : IsAsymptoticallyDominated P U ξ₁ ζ₁)
    (hξ : ∀ n, 1 ≤ n → ∀ u ∈ U n, ∀ ω, ξ₁ n u ω = ξ₂ n u ω)
    (hζ : ∀ n, 1 ≤ n → ∀ u ∈ U n, ∀ ω, ζ₁ n u ω = ζ₂ n u ω) :
    IsAsymptoticallyDominated P U ξ₂ ζ₂ := by
  rw [isAsymptoticallyDominated_iff] at h ⊢; intro ε hε D hD; obtain ⟨N₀, hN₀⟩ := h ε hε D hD
  refine ⟨max 1 N₀, fun n hn u hu ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  rw [show {ω | (n : ℝ) ^ ε * ζ₂ n u ω < ‖ξ₂ n u ω‖} =
      {ω | (n : ℝ) ^ ε * ζ₁ n u ω < ‖ξ₁ n u ω‖} by
    ext ω; simp only [mem_ofPred_eq, hξ n hn1 u hu ω, hζ n hn1 u hu ω]]
  exact hN₀ n ((le_max_right 1 N₀).trans hn) u hu

private lemma inv_le_rpow_neg_half {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by
  rw [← Real.rpow_neg_one (n : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num)

private lemma l2_opNorm_inv_sigmaMax_smul_popCov_le_one {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {σMax : ℝ} (hσ : 0 < σMax)
    (hle : ∀ i, hS.isHermitian.eigenvalues₀ i ≤ σMax) :
    ‖((σMax⁻¹ : ℝ) : ℂ) • S‖ ≤ 1 := by
  have hS_le : ‖S‖ ≤ σMax := by
    rw [hS.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg hσ.le).mpr fun j ↦ ?_
    rw [Real.norm_of_nonneg (hS.eigenvalues_nonneg j)]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    rw [show hS.isHermitian.eigenvalues j = hS.isHermitian.eigenvalues₀ (e.symm j) by
      simpa [e] using hS.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm j)]
    exact hle (e.symm j)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
  exact (mul_le_mul_of_nonneg_left hS_le (inv_nonneg.mpr hσ.le)).trans_eq (inv_mul_cancel₀ hσ.ne')

private lemma inv_ofReal_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
      ((c⁻¹ : ℝ) : ℂ) • 1 := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]

private lemma silversteinRidgeScale_one_one {n : ℕ} (hn : 1 ≤ n) :
    silversteinRidgeScale n (Matrix.PosSemidef.one (n := Fin n) (R := ℂ)) 1 =
      (1 + Real.sqrt 5) / 2 := by
  set κ : ℝ := silversteinRidgeScale n (Matrix.PosSemidef.one (n := Fin n) (R := ℂ)) 1
  have hκ_pos : 0 < κ := silversteinRidgeScale_pos hn Matrix.PosSemidef.one zero_lt_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfp := silversteinRidgeScale_fixedPoint hn (Matrix.PosSemidef.one (n := Fin n) (R := ℂ))
    zero_lt_one
  have hadd : (1 : Matrix (Fin n) (Fin n) ℂ) + (κ : ℂ) • 1 = ((1 + κ : ℝ) : ℂ) • 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have htr : ((1 : Matrix (Fin n) (Fin n) ℂ) *
      silversteinMasterResolvent n Matrix.PosSemidef.one 1).trace.re = (1 + κ)⁻¹ * n := by
    rw [Matrix.one_mul, silversteinMasterResolvent_def, hadd, inv_ofReal_smul_one (by positivity),
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [htr, show (κ / n) * ((1 + κ)⁻¹ * n) = κ / (1 + κ) by
    field_simp [hn_pos.ne', (show (0 : ℝ) < 1 + κ by positivity).ne']] at hfp
  have hquad : κ ^ 2 - κ - 1 = 0 := by
    have hmul := congrArg (· * (1 + κ)) hfp
    have h1κ : (1 + κ : ℝ) ≠ 0 := by linarith
    field_simp [h1κ] at hmul; linarith
  have hge1 : 1 < κ := by linarith [div_pos hκ_pos (show (0 : ℝ) < 1 + κ by linarith)]
  have h2κ : 2 * κ - 1 = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * κ - 1), show (2 * κ - 1) ^ 2 = 5 by nlinarith]
  linarith

/-! ### Canonical megatheorem: Knowles--Yin anisotropic sample covariance local law -/

/-! ### Proved megatheorem corollaries -/

section Corollaries

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {pDim : ℕ → ℕ} {popCovSeq : ∀ n, Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ}
  {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
  {γMin γMax σMin σMax : ℝ} {μ : ℕ → ℝ}

end Corollaries

/-! ### Concrete isotropic and two-scale anisotropic Rademacher specializations -/

/-! ### Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples -/

/-- **standard Lean axioms `1 × 1` exact Silverstein ridge and Marchenko--Pastur base case.**
For `n = p = 1`
and `Σ = 1`: `(1).anisotropicSampleCov X` has `(0, 0)`-entry `‖X 0 0‖²`, the Silverstein ridge
scale at `λ = 1` equals `(1 + √5) / 2`, and on `ℂ₊` `silversteinCompanionTransform 1 1 z` equals
`resolventTransform (marchenkoPastur 1) z`. -/
theorem one_by_one_silverstein_ridge_exact :
    (∀ X : Matrix (Fin 1) (Fin 1) ℂ,
      ((1 : Matrix (Fin 1) (Fin 1) ℂ).anisotropicSampleCov X) 0 0 = ((‖X 0 0‖ ^ 2 : ℝ) : ℂ)) ∧
    silversteinRidgeScale 1 (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)) 1 =
      (1 + Real.sqrt 5) / 2 ∧
    (∀ z : ℂ, 0 < z.im →
      silversteinCompanionTransform 1 (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)) z =
        resolventTransform (TauCeti.Probability.marchenkoPastur 1) z) := by
  refine ⟨fun X ↦ ?_, silversteinRidgeScale_one_one le_rfl, fun z hz ↦ ?_⟩
  · rw [Matrix.anisotropicSampleCov_one, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.conjTranspose_apply, Complex.star_def, mul_comm,
      ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
  · rw [silversteinCompanionTransform_one_eq_marchenkoPastur (p := 1) (n := 1) le_rfl hz,
      show (⟨((1 : ℕ) : ℝ) / (1 : ℕ), by positivity⟩ : ℝ≥0) = 1 by ext; simp]
    simp only [Nat.cast_one, div_one, one_mul, sub_self, zero_mul, sub_zero]; rfl

/-- **Under standard Lean axioms, genuinely anisotropic two-scale base case.** For `n ≥ 2`,
`anisotropicTwoScalePopCov`
is never a scalar multiple of the identity, yet for every `n ≥ 1`, `τ ∈ (0, 1)`, and
`λ₁, λ₂ ∈ [τ, τ⁻¹]`, `τ / (τ⁻¹ + 2) ≤ silversteinQuadDenom n hS λ₁ λ₂` (in particular `≥ 1 / 8`
at `λ₁ = λ₂ = 1`). -/
theorem two_scale_anisotropic_quadDenom_pos :
    (∀ n, 2 ≤ n → ∀ c : ℂ,
      anisotropicTwoScalePopCov n ≠ c • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
    (∀ n, 1 ≤ n → ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ lam₁ ∈ Set.Icc τ τ⁻¹, ∀ lam₂ ∈ Set.Icc τ τ⁻¹,
      τ / (τ⁻¹ + 2) ≤
        silversteinQuadDenom n (posDef_anisotropicTwoScalePopCov n).posSemidef lam₁ lam₂ ∧
      0 < τ / (τ⁻¹ + 2)) ∧
    (∀ n, 1 ≤ n →
      (1 / 8 : ℝ) ≤
        silversteinQuadDenom n (posDef_anisotropicTwoScalePopCov n).posSemidef 1 1) := by
  have hge : ∀ n, 1 ≤ n → ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ lam₁ ∈ Set.Icc τ τ⁻¹, ∀ lam₂ ∈ Set.Icc τ τ⁻¹,
        τ / (τ⁻¹ + 2) ≤
          silversteinQuadDenom n (posDef_anisotropicTwoScalePopCov n).posSemidef lam₁ lam₂ ∧
        0 < τ / (τ⁻¹ + 2) := fun n hn τ hτ lam₁ hlam₁ lam₂ hlam₂ ↦ by
    have hlow := silversteinQuadDenom_ge hn (posDef_anisotropicTwoScalePopCov n).posSemidef
      (γMax := 1) (σMax := 2) (by rw [div_self (Nat.cast_ne_zero.mpr (by omega))])
      (fun i ↦ (eigenvalues₀_anisotropicTwoScalePopCov_mem_Icc n i).2) (by norm_num)
      hτ.1 hlam₁ hlam₂
    rw [one_mul] at hlow
    exact ⟨hlow, div_pos hτ.1 (by have := hτ.1; positivity)⟩
  refine ⟨fun _ hn c ↦ anisotropicTwoScalePopCov_ne_smul_one hn c, hge, fun n hn ↦ ?_⟩
  have hhalf := (hge n hn (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ 1
    ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, by norm_num⟩).1
  norm_num at hhalf; exact hhalf

/-- **Non-tautology / sharpness witness for `IsKnowlesYinRegularPopCov` (in Lean with standard
axioms).**
The rank-one supercritical BBP spike covariance `Σ_n = diag(1000, 1, …, 1)` fails
`IsKnowlesYinRegularPopCov`: evaluating the Silverstein inverse map at
`m_n = -1/1000 + i · 2 / (1000 √n)` produces `z_n ∈ ℂ₊` with `‖1 + 1000 m_{fc,n}(z_n)‖ = 2 / √n`. -/
theorem not_isKnowlesYinRegularPopCov_spike :
    ¬ IsKnowlesYinRegularPopCov (fun n ↦ n)
      (fun n ↦ Matrix.diagonal fun i : Fin n ↦ if i.val = 0 then (1000 : ℂ) else (1 : ℂ)) := by
  intro ⟨c₀, hc₀, hreg⟩
  let n : ℕ := max 100 (Nat.ceil (4 / c₀ ^ 2) + 1)
  have hn100 : 100 ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlt_c₀ : 2 / Real.sqrt n < c₀ := by
    have hceil : 4 / c₀ ^ 2 < (n : ℝ) := by
      have h1 : Nat.ceil (4 / c₀ ^ 2) < n :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr h1)
    have h4 : (2 / Real.sqrt n) ^ 2 < c₀ ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      rw [div_lt_iff₀ (sq_pos_of_pos hc₀)] at hceil
      rw [div_lt_iff₀ hn_pos]; linarith
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hsqrt_pos.le]
  let S : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun i : Fin n ↦ if i.val = 0 then (1000 : ℂ) else (1 : ℂ)
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; split_ifs <;> norm_num
  have hS : S.PosSemidef := hS_pd.posSemidef
  set t := hS.isHermitian.eigenvalues₀
  have hdiag : S = Matrix.diagonal fun j : Fin n ↦
      ((if j.val = 0 then (1000 : ℝ) else 1 : ℝ) : ℂ) := by
    ext a b; by_cases hab : a = b <;> simp [S, hab]; split_ifs <;> simp
  have hH' : (Matrix.diagonal fun j : Fin n ↦
      ((if j.val = 0 then (1000 : ℝ) else 1 : ℝ) : ℂ)).IsHermitian := hdiag ▸ hS.isHermitian
  have ht_cases : ∀ j, t j = 1000 ∨ t j = 1 := fun j ↦ by
    obtain ⟨k, hk⟩ := eigenvalues₀_diagonal_mem_range hH' j
    dsimp only [t]; rw [eigenvalues₀_congr hdiag hS.isHermitian hH' j, hk]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsum_t : ∑ j, t j = (n : ℝ) + 999 := by
    rw [sum_eigenvalues₀_eq_trace_re hS.isHermitian, hdiag, Matrix.trace_diagonal, Complex.re_sum]
    simp_rw [Complex.ofReal_re]
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have herase : ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        (if x.val = 0 then (1000 : ℝ) else 1) = (n : ℝ) - 1 := by
      calc ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
              (if x.val = 0 then (1000 : ℝ) else 1)
          = ∑ _x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx ↦ by
              have hx0 : x.val ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hx).1 (Fin.ext hval)
              simp [hx0]
        _ = (n : ℝ) - 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, Nat.cast_sub hn1, Nat.cast_one]
    simp [herase]; ring
  classical
  let s1000 := Finset.univ.filter (fun j ↦ t j = 1000)
  have hcard_c : s1000ᶜ.card = n - s1000.card :=
    (Finset.card_compl s1000).trans
      ((congrArg (· - s1000.card) (Fintype.card_fin _)).trans
        (congrArg (· - s1000.card) (Fintype.card_fin n)))
  have hcard_s : s1000.card = 1 := by
    have hsplit : ∑ j, t j = ∑ j ∈ s1000, t j + ∑ j ∈ s1000ᶜ, t j := by
      rw [Finset.sum_add_sum_compl]
    have hs_sum : ∑ j ∈ s1000, t j = 1000 * (s1000.card : ℝ) := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul]; ring
    have hc_sum : ∑ j ∈ s1000ᶜ, t j = (n : ℝ) - (s1000.card : ℝ) := by
      have hval : ∀ j ∈ s1000ᶜ, t j = 1 := fun j hj ↦ by
        have hne : t j ≠ 1000 := by simpa [s1000] using hj
        exact (ht_cases j).resolve_left hne
      have hs_le : s1000.card ≤ n := by simpa [Fintype.card_fin] using s1000.card_le_univ
      rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard_c, nsmul_eq_mul, mul_one,
        Nat.cast_sub hs_le]
    have hcard_real : (s1000.card : ℝ) = 1 := by linarith
    exact_mod_cast hcard_real
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < s1000.card)
  have hti0 : t i0 = 1000 := (Finset.mem_filter.mp hi0).2
  let m : ℂ := ((-1 / 1000 : ℝ) : ℂ) + ((2 / (1000 * Real.sqrt n) : ℝ) : ℂ) * Complex.I
  have hm_re : m.re = -1 / 1000 := by
    dsimp only [m]
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hm_im : m.im = 2 / (1000 * Real.sqrt n) := by
    dsimp only [m]
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hm_im_pos : 0 < m.im := by rw [hm_im]; positivity
  have h1000m : (1 : ℂ) + 1000 * m = ((2 / Real.sqrt n : ℝ) : ℂ) * Complex.I := by
    dsimp only [m]
    push_cast
    have hsq : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    field_simp [hsq]; ring
  have hnorm_1000m : ‖(1 : ℂ) + 1000 * m‖ = 2 / Real.sqrt n := by
    rw [h1000m, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hnorm_m_sq : ‖m‖ ^ 2 ≤ 2 / 1000000 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hm_re, hm_im, ← sq, ← sq, div_pow,
      div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    have hn_ge : (100 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn100
    have h4n : (2 : ℝ) ^ 2 / (1000 ^ 2 * (n : ℝ)) ≤ 1 / 1000000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1 : (-1 : ℝ) ^ 2 / 1000 ^ 2 = 1 / 1000000 := by norm_num
    linarith
  have hnorm_1m_sq : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + m‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, hm_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith
  let z : ℂ := -m⁻¹ + (n : ℂ)⁻¹ * ∑ j, (t j : ℂ) / (1 + (t j : ℂ) * m)
  have hz_im : 0 < z.im := by
    have hterm (j : Fin (Fintype.card (Fin n))) :
        ((t j : ℂ) / (1 + (t j : ℂ) * m)).im =
          -((t j) ^ 2 * m.im / ‖1 + (t j : ℂ) * m‖ ^ 2) := by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.inv_im, Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.normSq_eq_norm_sq]
      ring
    have hz_eq : z.im = m.im * ((‖m‖ ^ 2)⁻¹ -
        (n : ℝ)⁻¹ * ∑ j, (t j) ^ 2 / ‖1 + (t j : ℂ) * m‖ ^ 2) := by
      dsimp only [z]
      rw [Complex.add_im, Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div,
        neg_neg, show ((n : ℂ)⁻¹ * ∑ j, (t j : ℂ) / (1 + (t j : ℂ) * m)).im =
          (n : ℝ)⁻¹ * ∑ j, ((t j : ℂ) / (1 + (t j : ℂ) * m)).im by
          rw [show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]]
      simp_rw [hterm, Finset.sum_neg_distrib, mul_neg]
      rw [mul_sub, div_eq_mul_inv, ← sub_eq_add_neg]
      congr 1
      rw [← mul_assoc, mul_comm m.im, mul_assoc]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hz_eq]
    refine mul_pos hm_im_pos (sub_pos.mpr ?_)
    have hinv_m : (500000 : ℝ) ≤ (‖m‖ ^ 2)⁻¹ := by
      have hm_pos : 0 < ‖m‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hm_im_pos)
      rw [le_inv_comm₀ (by norm_num) hm_pos]; linarith
    have hsum_split : ∑ j, (t j) ^ 2 / ‖1 + (t j : ℂ) * m‖ ^ 2 =
        1000000 / (4 / (n : ℝ)) + ((n : ℝ) - 1) / ‖(1 : ℂ) + m‖ ^ 2 := by
      rw [← Finset.sum_add_sum_compl s1000]
      have hs1 : ∑ j ∈ s1000, (t j) ^ 2 / ‖1 + (t j : ℂ) * m‖ ^ 2 = 1000000 / (4 / (n : ℝ)) := by
        calc ∑ j ∈ s1000, (t j) ^ 2 / ‖1 + (t j : ℂ) * m‖ ^ 2
            = ∑ _j ∈ s1000, (1000000 / (4 / (n : ℝ))) :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [(Finset.mem_filter.mp hj).2, Complex.ofReal_ofNat, hnorm_1000m, div_pow,
                  Real.sq_sqrt hn_pos.le]; norm_num
          _ = 1000000 / (4 / (n : ℝ)) := by rw [Finset.sum_const, hcard_s, one_smul]
      have hs2 : ∑ j ∈ s1000ᶜ, (t j) ^ 2 / ‖1 + (t j : ℂ) * m‖ ^ 2 =
          ((n : ℝ) - 1) / ‖(1 : ℂ) + m‖ ^ 2 := by
        calc ∑ j ∈ s1000ᶜ, (t j) ^ 2 / ‖1 + (t j : ℂ) * m‖ ^ 2
            = ∑ _j ∈ s1000ᶜ, ((1 : ℝ) / ‖(1 : ℂ) + m‖ ^ 2) :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hne : t j ≠ 1000 := by simpa [s1000] using hj
                rw [(ht_cases j).resolve_left hne]; simp
          _ = ((n : ℝ) - 1) / ‖(1 : ℂ) + m‖ ^ 2 := by
              rw [Finset.sum_const, hcard_c, hcard_s, nsmul_eq_mul, Nat.cast_sub hn1,
                Nat.cast_one]; ring
      rw [hs1, hs2]
    have hterm2 : (n : ℝ)⁻¹ * (((n : ℝ) - 1) / ‖(1 : ℂ) + m‖ ^ 2) ≤ 2 := by
      have hdiv : ((n : ℝ) - 1) / ‖(1 : ℂ) + m‖ ^ 2 ≤ 2 * (n : ℝ) := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖(1 : ℂ) + m‖ ^ 2)]; nlinarith
      calc (n : ℝ)⁻¹ * (((n : ℝ) - 1) / ‖(1 : ℂ) + m‖ ^ 2)
          ≤ (n : ℝ)⁻¹ * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 2 := by field_simp [hn_pos.ne']
    rw [hsum_split, mul_add, show (n : ℝ)⁻¹ * (1000000 / (4 / (n : ℝ))) = 250000 by
      field_simp [hn_pos.ne']; norm_num]
    linarith
  have hm_eq : m = silversteinCompanionTransform n hS z :=
    eq_silversteinCompanionTransform_of_uhp hn1 hS hz_im
      ((isSilversteinCompanionUHP_def n hS z m).mpr ⟨hm_im_pos, by dsimp only [z, t]; ring⟩)
  have hbd := hreg n hn1 hS z hz_im i0
  change c₀ ≤ ‖1 + (t i0 : ℂ) * silversteinCompanionTransform n hS z‖ at hbd
  rw [← hm_eq, hti0, Complex.ofReal_ofNat, hnorm_1000m] at hbd
  linarith

/-- **Sharpness of centering/variance hypotheses for the Knowles--Yin ridge trace law (in Lean with
standard axioms).**
The deterministic scaled-identity data sequence `X_n ≡ 2 I_n` paired with `Σ_n = I_n` is real
(`IsRealDataEnsemble`), fails `IsAnisotropicCovEnsemble` for every parameter tuple, and produces an
exact `n`-independent ridge trace discrepancy at `λ = 1`, `A = 1` of size at least `1 / 4`, thereby
refuting the Knowles--Yin `O_≺(n⁻¹)` ridge trace law. -/
theorem const_two_sampleCov_fails_ridge_trace :
    let X : ∀ n, (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
      fun n _ ↦ (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
    IsRealDataEnsemble (fun n ↦ n) X ∧
    (∀ γMin γMax σMin σMax μ,
      ¬ IsAnisotropicCovEnsemble rademacherDataMeasure (fun n ↦ n)
        (fun n ↦ (1 : Matrix (Fin n) (Fin n) ℂ)) X γMin γMax σMin σMax μ) ∧
    (∀ n : ℕ, 1 ≤ n →
      (1 / 4 : ℝ) ≤ ‖(n : ℂ)⁻¹ * ((1 : Matrix (Fin n) (Fin n) ℂ) *
        (anisotropicRidgeResolvent 1 ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) 1 -
          anisotropicRidgeSurrogate n Matrix.PosSemidef.one 1)).trace‖) ∧
    ¬ (∀ τ ∈ Set.Ioo (0 : ℝ) 1, IsAsymptoticallyDominated rademacherDataMeasure
      (fun n ↦ {q : ℝ × Matrix (Fin n) (Fin n) ℂ | q.1 ∈ Set.Icc τ τ⁻¹ ∧ ‖q.2‖ ≤ 1})
      (fun n q ω ↦ (n : ℂ)⁻¹ * (q.2 *
        (anisotropicRidgeResolvent 1 (X n ω) q.1 -
          anisotropicRidgeSurrogate n Matrix.PosSemidef.one q.1)).trace)
      (fun n _ _ ↦ (n : ℝ)⁻¹)) := by
  intro X
  have hgap : ∀ n : ℕ, 1 ≤ n →
      (1 / 4 : ℝ) ≤ ‖(n : ℂ)⁻¹ * ((1 : Matrix (Fin n) (Fin n) ℂ) *
        (anisotropicRidgeResolvent 1 ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) 1 -
          anisotropicRidgeSurrogate n Matrix.PosSemidef.one 1)).trace‖ := fun n hn ↦ by
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set κ : ℝ := silversteinRidgeScale n (Matrix.PosSemidef.one (n := Fin n) (R := ℂ)) 1
    have hκ_ge1 : 1 ≤ κ := by
      rw [show κ = (1 + Real.sqrt 5) / 2 from silversteinRidgeScale_one_one hn]
      have h1 : (1 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hcov4 : (1 : Matrix (Fin n) (Fin n) ℂ).anisotropicSampleCov
        ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = (4 : ℂ) • 1 := by
      rw [Matrix.anisotropicSampleCov_one, Matrix.conjTranspose_smul, Complex.star_def,
        map_ofNat, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul]; norm_num
    have hres : anisotropicRidgeResolvent 1 ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) 1 =
        ((5⁻¹ : ℝ) : ℂ) • 1 := by
      rw [anisotropicRidgeResolvent_def, hcov4, Complex.ofReal_one,
        show (4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (1 : ℂ) • 1 = ((5 : ℝ) : ℂ) • 1 by
          ext i j; by_cases hij : i = j <;> simp [hij]; norm_num]
      exact inv_ofReal_smul_one (by norm_num)
    have hsurr : anisotropicRidgeSurrogate n (Matrix.PosSemidef.one (n := Fin n) (R := ℂ)) 1 =
        ((κ / (1 + κ) : ℝ) : ℂ) • 1 := by
      rw [anisotropicRidgeSurrogate_def, silversteinMasterResolvent_def, div_one,
        show (1 : Matrix (Fin n) (Fin n) ℂ) + (κ : ℂ) • 1 = ((1 + κ : ℝ) : ℂ) • 1 by
          ext i j; by_cases hij : i = j <;> simp [hij],
        inv_ofReal_smul_one (by positivity), smul_smul]
      congr 1; push_cast; ring
    rw [hres, hsurr, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul, ← sub_mul, ← mul_assoc,
      show (((5⁻¹ : ℝ) : ℂ) - ((κ / (1 + κ) : ℝ) : ℂ)) = (((5⁻¹ - κ / (1 + κ)) : ℝ) : ℂ) by
        push_cast; ring,
      show (n : ℂ)⁻¹ * (((5⁻¹ - κ / (1 + κ)) : ℝ) : ℂ) * (n : ℂ) =
        (((5⁻¹ - κ / (1 + κ)) : ℝ) : ℂ) by field_simp [hn_c],
      Complex.norm_real, Real.norm_eq_abs]
    have hhalf : (1 / 2 : ℝ) ≤ κ / (1 + κ) := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [abs_of_nonpos (by linarith)]; linarith
  refine ⟨(isRealDataEnsemble_def _ _).mpr fun _ _ _ i j ↦ by
      by_cases hij : i = j <;> simp [X, hij],
    fun γMin γMax σMin σMax μ hCov ↦ ?_, hgap, fun h ↦ ?_⟩
  · have hdata := ((isAnisotropicCovEnsemble_def _ _ _ _ _ _ _ _ _).mp hCov).2.2.2.2.1
    have hmean := ((isSampleCovarianceDataEnsemble_def _ _ _ _).mp hdata 1 le_rfl).2.2.2.1 0 0
    simp [X] at hmean
  · obtain ⟨N₀, hN₀⟩ := (isAsymptoticallyDominated_iff _ _ _ _).mp
      (h (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩) (2⁻¹ : ℝ) (by norm_num) 1 zero_lt_one
    let n : ℕ := max N₀ 36
    have hn_ge36 : 36 ≤ n := le_max_right N₀ 36
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hdom := hN₀ n (le_max_left N₀ 36) (1, 1)
      ⟨⟨by norm_num, by norm_num⟩, Matrix.l2_opNorm_one_le⟩
    have hlhs_lt : (n : ℝ) ^ (2⁻¹ : ℝ) * (n : ℝ)⁻¹ < 1 / 4 := by
      rw [show (n : ℝ) ^ (2⁻¹ : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ by
        rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos,
          show (2⁻¹ : ℝ) + -1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
          ← Real.sqrt_eq_rpow]]
      have h6 : (6 : ℝ) ≤ Real.sqrt n := by
        calc (6 : ℝ) = Real.sqrt (6 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 6 ^ 2 ≤ n))
      linarith [inv_anti₀ (by positivity : (0 : ℝ) < 6) h6]
    have hlt := hlhs_lt.trans_le (hgap n hn1)
    simp only [X, hlt, Set.ofPred_true, probReal_univ, Real.rpow_neg_one] at hdom
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 36) (by exact_mod_cast hn_ge36 : (36 : ℝ) ≤ n)]

end ProbabilityTheory
