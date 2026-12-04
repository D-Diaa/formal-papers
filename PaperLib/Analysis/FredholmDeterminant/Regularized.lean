module

public import PaperLib.Analysis.FredholmDeterminant.Perturbation
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Regularized (Hilbert–Carleman) Fredholm Determinant: Construction, Symmetries, and Estimates

This module constructs and develops the regularized (Hilbert–Carleman) Fredholm determinant
$\det_2(I + A) = \det((I + A) e^{-A})$ for Hilbert–Schmidt operators `A : H →L[ℂ] H` on a
complete complex Hilbert space `H`.

## Main declarations

- `ContinuousLinearMap.regRemainderTwo`, `ContinuousLinearMap.regRemainderTwo_def`,
  `ContinuousLinearMap.regRemainderTwo_zero`, `ContinuousLinearMap.one_add_regRemainderTwo`,
  `ContinuousLinearMap.isUnit_one_add_regRemainderTwo_iff`,
  `ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_regRemainderTwo_lt_top`,
  `ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_regRemainderTwo_toReal_le`,
  `ContinuousLinearMap.nuclearENorm_pow_sub_pow_le`,
  `ContinuousLinearMap.tendsto_nuclearENorm_regRemainderTwo_of_tendsto_hilbertSchmidt`:
  the trace-class analytic remainder $R_2(A) = (1 + A)\exp(-A) - 1$, its quadratic factorization,
  trace-norm bound, and Hilbert–Schmidt-to-trace-norm continuity.
- `ContinuousLinearMap.fredholmDet₂`, `ContinuousLinearMap.fredholmDet₂_def`,
  `ContinuousLinearMap.fredholmDet₂_of_isHilbertSchmidt`,
  `ContinuousLinearMap.fredholmDet₂_of_not_isHilbertSchmidt`,
  `ContinuousLinearMap.fredholmDet₂_zero`,
  `ContinuousLinearMap.fredholmDet₂_eq_det_restrict_mul_exp_neg_trace`,
  `ContinuousLinearMap.fredholmDet₂_eq_fredholmDet_mul_exp_neg_trace`:
  definition of $\det_2(I + A)$ and its finite-rank and trace-class formulas.
- `ContinuousLinearMap.isUnit_one_add_iff_fredholmDet₂_ne_zero`,
  `ContinuousLinearMap.fredholmDet₂_neg_smul_eq_zero_iff`:
  invertibility criterion and spectral characterization of zeros.
- `ContinuousLinearMap.exists_finiteRank_tendsto_hilbertSchmidt`,
  `ContinuousLinearMap.tendsto_fredholmDet₂_of_tendsto_hilbertSchmidt`,
  `ContinuousLinearMap.tendstoUniformlyOn_fredholmDet₂_neg_smul_of_tendsto_hilbertSchmidt`:
  finite-rank density in the Hilbert–Schmidt ideal, Hilbert–Schmidt continuity, and uniform
  convergence on compact subsets of $\mathbb{C}$.
- `ContinuousLinearMap.fredholmDet₂_conj_linearIsometryEquiv`,
  `ContinuousLinearMap.fredholmDet₂_adjoint`,
  `ContinuousLinearMap.im_fredholmDet₂_of_comm_antiunitary`,
  `ContinuousLinearMap.im_fredholmDet₂_ofReal_smul_of_comm_antiunitary`:
  unitary invariance, adjoint conjugation, and antiunitary reality.
- `ContinuousLinearMap.norm_weierstrassFactorOne_le`,
  `ContinuousLinearMap.norm_fredholmDet₂_le_exp_half_sq`,
  `ContinuousLinearMap.norm_fredholmDet₂_neg_smul_le`:
  elementary Weierstrass primary factor bound and Carleman's exponential growth estimate.
- `ContinuousLinearMap.exists_infiniteRank_hilbertSchmidt_not_traceClass_fredholmDet₂_ne_zero`:
  infinite-dimensional `ℓ²(ℕ, ℂ)` non-vacuity witness that is Hilbert–Schmidt and not trace-class.
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix ComplexOrder lp

namespace ContinuousLinearMap

/-! ### Private nuclear-norm and Hilbert–Schmidt helpers -/

section PrivateHelpers

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma fdRange_of_le {F : H₁ →L[ℂ] H₂} {W : Submodule ℂ H₂} [FiniteDimensional ℂ W]
    (hW : LinearMap.range F.toLinearMap ≤ W) :
    FiniteDimensional ℂ (LinearMap.range F.toLinearMap) :=
  FiniteDimensional.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)

private lemma nuc_lt_of_fd {F : H₁ →L[ℂ] H₂}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) : F.nuclearENorm < ∞ := by
  rw [lt_top_iff_ne_top]
  refine F.nuclearENorm_ne_top_of_rank_le (k := Module.finrank ℂ (LinearMap.range F.toLinearMap)) ?_
  change Module.rank ℂ (LinearMap.range F.toLinearMap) ≤ _; rw [Module.finrank_eq_rank]

private lemma nuc_sub_lt [CompleteSpace H₁] {A B : H₁ →L[ℂ] H₂}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : (A - B).nuclearENorm < ∞ := by
  rw [sub_eq_add_neg]
  exact (nuclearENorm_add_le A (-B)).trans_lt
    (ENNReal.add_lt_top.2 ⟨hA, by simpa [nuclearENorm_neg] using hB⟩)

private lemma nuc_comp_right_le (A : H₁ →L[ℂ] H₂) (B : H →L[ℂ] H₁) :
    (A ∘L B).nuclearENorm ≤ A.nuclearENorm * ‖B‖ₑ := by
  have hid : ‖ContinuousLinearMap.id ℂ H₂‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le).trans_eq ENNReal.ofReal_one
  calc (A ∘L B).nuclearENorm = (ContinuousLinearMap.id ℂ H₂ ∘L A ∘L B).nuclearENorm := rfl
    _ ≤ ‖ContinuousLinearMap.id ℂ H₂‖ₑ * A.nuclearENorm * ‖B‖ₑ := nuclearENorm_comp_comp_le _ A B
    _ ≤ 1 * A.nuclearENorm * ‖B‖ₑ := mul_le_mul' (mul_le_mul' hid le_rfl) le_rfl
    _ = A.nuclearENorm * ‖B‖ₑ := by rw [one_mul]

private lemma norm_pow_le_all (A : H →L[ℂ] H) : ∀ n : ℕ, ‖A ^ n‖ ≤ ‖A‖ ^ n
  | 0 => by simpa [one_def] using ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le_all A n) (norm_nonneg A))

private lemma isUnit_exp_clm [CompleteSpace H] (A : H →L[ℂ] H) : IsUnit (NormedSpace.exp A) :=
  NormedSpace.isUnit_exp_of_mem_ball (𝕂 := ℂ)
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)

private lemma commute_exp_clm [CompleteSpace H] {A B : H →L[ℂ] H} (h : Commute A B) :
    Commute A (NormedSpace.exp B) :=
  ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mul_left A).unique
    (((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mul_right A).congr_fun fun n ↦ by
      rw [smul_mul_assoc, mul_smul_comm, (h.pow_right n).eq])

private lemma mem_traceClass_of_lt [CompleteSpace H₁] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞) :
    A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H₁ H₂).finiteSubmodule := by
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

private lemma isHilbertSchmidt_of_nuclearENorm_lt_top [CompleteSpace H₁] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞) : A.IsHilbertSchmidt := by
  obtain ⟨S₁, S₂, hS₁, -, hfac, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass (mem_traceClass_of_lt hA)
  exact hfac ▸ hS₁.comp_left (adjoint S₂)

private lemma norm_le_hs [CompleteSpace H₁] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₂} (hA : A.IsHilbertSchmidt) : ‖A‖ ≤ A.hilbertSchmidtNorm :=
  A.norm_le_hilbertSchmidtNorm (exists_hilbertBasis ℂ H₁).choose_spec.choose hA

private lemma hs_add_le [CompleteSpace H₁] [CompleteSpace H₂]
    {A B : H₁ →L[ℂ] H₂} (hA : A.IsHilbertSchmidt) (_ : B.IsHilbertSchmidt) :
    (A + B).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm + B.hilbertSchmidtNorm :=
  hilbertSchmidtNorm_add_le A B (exists_hilbertBasis ℂ H₁).choose_spec.choose hA

private lemma hs_neg [CompleteSpace H₁] (A : H₁ →L[ℂ] H₂) :
    (-A).hilbertSchmidtNorm = A.hilbertSchmidtNorm := by
  simpa using hilbertSchmidtNorm_smul (-1 : ℂ) A

private lemma hilbertSchmidtNorm_le_nuclearENorm_toReal [CompleteSpace H₁] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₂} (hA : A.nuclearENorm < ∞) :
    A.hilbertSchmidtNorm ≤ A.nuclearENorm.toReal := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, hmul⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass (mem_traceClass_of_lt hA)
  have h1 := (hilbertSchmidtNorm_comp_comp_le (adjoint S₂) S₁ (ContinuousLinearMap.id ℂ H₁)
    (exists_hilbertBasis ℂ H₁).choose_spec.choose hS₁).trans <|
    (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
      (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _))).trans_eq (mul_one _)
  have h2 : ‖adjoint S₂‖ ≤ S₂.hilbertSchmidtNorm := by
    simpa [hilbertSchmidtNorm_adjoint] using norm_le_hs hS₂.adjoint
  calc A.hilbertSchmidtNorm
      = (adjoint S₂ ∘L S₁ ∘L ContinuousLinearMap.id ℂ H₁).hilbertSchmidtNorm := by rw [hfac]; rfl
    _ ≤ ‖adjoint S₂‖ * S₁.hilbertSchmidtNorm := h1
    _ ≤ S₂.hilbertSchmidtNorm * S₁.hilbertSchmidtNorm :=
      mul_le_mul_of_nonneg_right h2 (hilbertSchmidtNorm_nonneg _)
    _ = A.nuclearENorm.toReal := by rw [mul_comm, hmul]

private lemma tendsto_hilbertSchmidtNorm_of_sub [CompleteSpace H] {α : Type*} {l : Filter α}
    {S : α → H →L[ℂ] H} {X : H →L[ℂ] H} (hX : X.IsHilbertSchmidt)
    (hS : ∀ᶠ n in l, (S n).IsHilbertSchmidt)
    (hlim : Tendsto (fun n ↦ (S n - X).hilbertSchmidtNorm) l (𝓝 0)) :
    Tendsto (fun n ↦ (S n).hilbertSchmidtNorm) l (𝓝 X.hilbertSchmidtNorm) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hS, hlim.eventually (gt_mem_nhds hε)] with n hSn hn
  rw [Real.dist_eq, abs_lt]
  have h1 : (S n).hilbertSchmidtNorm ≤ (S n - X).hilbertSchmidtNorm + X.hilbertSchmidtNorm := by
    simpa using hs_add_le (hSn.sub hX) hX
  have h2 : X.hilbertSchmidtNorm ≤ (S n - X).hilbertSchmidtNorm + (S n).hilbertSchmidtNorm := by
    have h := hs_add_le (hX.sub hSn) hSn
    rwa [sub_add_cancel, show X - S n = -(S n - X) by abel, hs_neg] at h
  constructor <;> linarith

private lemma norm_tsum_powerSeries_clm_le [CompleteSpace H] {c : ℕ → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ (n.factorial : ℝ)⁻¹) (X : H →L[ℂ] H) :
    ‖∑' n : ℕ, c n • X ^ n‖ ≤ Real.exp ‖X‖ := by
  have hsm : Summable fun n : ℕ ↦ ‖c n • X ^ n‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_smul, div_eq_inv_mul]
      exact mul_le_mul (hc n) (norm_pow_le_all X n) (norm_nonneg _) (by positivity))
      (Real.summable_pow_div_factorial ‖X‖)
  rw [Real.exp_eq_exp_ℝ]
  have hsum : HasSum (fun n : ℕ ↦ ‖X‖ ^ n / (n.factorial : ℝ)) (NormedSpace.exp ‖X‖) := by
    simpa [div_eq_inv_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
  refine (norm_tsum_le_tsum_norm hsm).trans ?_; rw [← hsum.tsum_eq]
  refine hsm.tsum_le_tsum (fun n ↦ ?_) hsum.summable
  rw [norm_smul, div_eq_inv_mul]
  exact mul_le_mul (hc n) (norm_pow_le_all X n) (norm_nonneg _) (by positivity)

end PrivateHelpers

/-! ### Trace-class analytic remainder $R_2(A) = (1 + A)\exp(-A) - 1$ -/

section RegRemainderTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **second-order regularized analytic remainder**
$R_2(A) = (1 + A)\exp(-A) - 1$ of a bounded endomorphism `A : H →L[ℂ] H`.
Whenever `A` is Hilbert–Schmidt, `A.regRemainderTwo` is trace-class. -/
noncomputable def regRemainderTwo (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 + A) * NormedSpace.exp (-A) - 1

/-- Definitional unfolding of `ContinuousLinearMap.regRemainderTwo`. -/
theorem regRemainderTwo_def (A : H →L[ℂ] H) :
    A.regRemainderTwo = (1 + A) * NormedSpace.exp (-A) - 1 := (rfl)

/-- The regularized remainder of the zero operator vanishes. -/
@[simp, grind =]
theorem regRemainderTwo_zero : (0 : H →L[ℂ] H).regRemainderTwo = 0 := by simp [regRemainderTwo_def]

/-- Algebraic identity $1 + R_2(A) = (1 + A)\exp(-A)$. -/
theorem one_add_regRemainderTwo (A : H →L[ℂ] H) :
    1 + A.regRemainderTwo = (1 + A) * NormedSpace.exp (-A) := by
  rw [regRemainderTwo_def, add_sub_cancel]

/-- Invertibility equivalence `IsUnit (1 + A.regRemainderTwo) ↔ IsUnit (1 + A)`. -/
theorem isUnit_one_add_regRemainderTwo_iff (A : H →L[ℂ] H) :
    IsUnit (1 + A.regRemainderTwo) ↔ IsUnit (1 + A) := by
  rw [one_add_regRemainderTwo]; obtain ⟨u, hu⟩ := isUnit_exp_clm (-A); rw [← hu]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v * u⁻¹, by simp [hv, mul_assoc]⟩, fun ⟨w, hw⟩ ↦ ⟨w * u, by simp [hw]⟩⟩

private noncomputable def regRemainderTwoFactor (A : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑' n : ℕ, (-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)) • (-A) ^ n

private lemma norm_regRemainderTwoCoeff_le (n : ℕ) :
    ‖-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)‖ ≤ ((n.factorial : ℝ))⁻¹ := by
  have hnum : ‖-(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
    rw [norm_neg, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  have hfac : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [norm_div, hnum, Complex.norm_natCast, hfac, div_le_iff₀ (by positivity)]
  have h2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  calc (n : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1) := by nlinarith
    _ = (n.factorial : ℝ)⁻¹ * (((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1) * (n.factorial : ℝ)) := by
      field_simp [hf]

private lemma regRemainderTwo_hasSum (A : H →L[ℂ] H) :
    HasSum (fun n : ℕ ↦ (-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)) • (-A) ^ (n + 2))
      A.regRemainderTwo := by
  have hexp : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (-A) ^ n) (NormedSpace.exp (-A)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-A)
  have h2 : HasSum (fun n : ℕ ↦ (((n + 2).factorial : ℂ)⁻¹) • (-A) ^ (n + 2))
      (NormedSpace.exp (-A) - (1 - A)) := by
    simpa [Finset.sum_range_succ, sub_eq_add_neg] using
      (hasSum_nat_add_iff' 2 (f := fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (-A) ^ n)).2 hexp
  have h1' : HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℂ)⁻¹) • (-A) ^ (n + 1))
      (NormedSpace.exp (-A) - 1) := by
    simpa [Finset.sum_range_succ] using
      (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (-A) ^ n)).2 hexp
  have hlim : (NormedSpace.exp (-A) - (1 - A)) + A * (NormedSpace.exp (-A) - 1) =
      A.regRemainderTwo := by rw [regRemainderTwo_def, add_mul, one_mul, mul_sub, mul_one]; abel
  refine (hlim ▸ h2.add (h1'.mul_left A)).congr_fun fun n ↦ ?_
  have hAneg : A * (-A) ^ (n + 1) = -((-A) ^ (n + 2)) := by
    calc A * (-A) ^ (n + 1) = -((-A) * (-A) ^ (n + 1)) := by rw [neg_mul, neg_neg]
      _ = -((-A) ^ (n + 2)) := by rw [← pow_succ']
  rw [mul_smul_comm, hAneg, smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1
  have hfac : ((n + 2).factorial : ℂ) = ((n + 2 : ℂ)) * ((n + 1).factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne1 : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hne2 : ((n + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp [hne1, hne2]; rw [hfac]; ring

private lemma regRemainderTwo_eq_sq_mul (A : H →L[ℂ] H) :
    A.regRemainderTwo = A ^ 2 * regRemainderTwoFactor A := by
  have hsm : Summable fun n : ℕ ↦ (-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)) • (-A) ^ n := by
    refine .of_norm_bounded (Real.summable_pow_div_factorial ‖A‖) fun n ↦ ?_
    rw [norm_smul]
    have hcoeff := norm_regRemainderTwoCoeff_le n
    have hpow : ‖(-A) ^ n‖ ≤ ‖A‖ ^ n := by simpa only [norm_neg] using norm_pow_le_all (-A) n
    calc ‖-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)‖ * ‖(-A) ^ n‖
        ≤ (n.factorial : ℝ)⁻¹ * ‖A‖ ^ n := mul_le_mul hcoeff hpow (norm_nonneg _) (by positivity)
      _ = ‖A‖ ^ n / (n.factorial : ℝ) := by ring
  refine (regRemainderTwo_hasSum A).unique ((hsm.hasSum.mul_left (A ^ 2)).congr_fun fun n ↦ ?_)
  rw [mul_smul_comm, show (-A) ^ (n + 2) = A ^ 2 * (-A) ^ n by
    rw [add_comm, pow_add, show (-A) ^ 2 = A ^ 2 by rw [sq, sq, neg_mul_neg]]]

/-- **Nuclearity of the regularized remainder.** If `A : H →L[ℂ] H` is Hilbert–Schmidt, then
`A.regRemainderTwo = (1 + A) * exp (-A) - 1` is trace-class (`nuclearENorm < ∞`). -/
theorem IsHilbertSchmidt.nuclearENorm_regRemainderTwo_lt_top {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) : A.regRemainderTwo.nuclearENorm < ∞ := by
  rw [regRemainderTwo_eq_sq_mul]
  exact (nuc_comp_right_le (A ^ 2) _).trans_lt
    (ENNReal.mul_lt_top (by simpa [sq, mul_def] using hA.nuclearENorm_comp_lt_top hA) eNorm_lt_top)

/-- **Trace-norm bound for the regularized remainder.** For every Hilbert–Schmidt operator
`A : H →L[ℂ] H`, `A.regRemainderTwo.nuclearENorm.toReal ≤ A.hilbertSchmidtNorm ^ 2 * Real.exp ‖A‖`.
-/
theorem IsHilbertSchmidt.nuclearENorm_regRemainderTwo_toReal_le {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) :
    A.regRemainderTwo.nuclearENorm.toReal ≤ A.hilbertSchmidtNorm ^ 2 * Real.exp ‖A‖ := by
  rw [regRemainderTwo_eq_sq_mul]
  have hsq : (A ^ 2).nuclearENorm ≤ ENNReal.ofReal (A.hilbertSchmidtNorm ^ 2) := by
    simpa [sq, mul_def] using hA.nuclearENorm_comp_le_ofReal hA
  have hfac : ‖regRemainderTwoFactor A‖ₑ ≤ ENNReal.ofReal (Real.exp ‖A‖) := by
    rw [← ofReal_norm, regRemainderTwoFactor]
    have h := norm_tsum_powerSeries_clm_le norm_regRemainderTwoCoeff_le (-A)
    rw [norm_neg] at h; exact ENNReal.ofReal_le_ofReal h
  have hle : (A ^ 2 * regRemainderTwoFactor A).nuclearENorm ≤
      ENNReal.ofReal (A.hilbertSchmidtNorm ^ 2 * Real.exp ‖A‖) :=
    (nuc_comp_right_le (A ^ 2) _).trans
      ((mul_le_mul' hsq hfac).trans_eq (ENNReal.ofReal_mul (sq_nonneg _)).symm)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (X Y : R) :
    ∀ m : ℕ, X ^ m - Y ^ m = ∑ j ∈ Finset.range m, X ^ j * (X - Y) * Y ^ (m - 1 - j)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
      show X ^ (m + 1) - Y ^ (m + 1) = (X ^ m - Y ^ m) * Y + X ^ m * (X - Y) by
        rw [pow_succ, pow_succ, sub_mul, mul_sub]; abel,
      pow_sub_pow_eq_sum X Y m, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.1 hj
    rw [mul_assoc, ← pow_succ, show m - 1 - j + 1 = m - j by omega]

/-- **Trace-norm stability of powers of Hilbert–Schmidt operators.** For Hilbert–Schmidt
operators `X, Y : H →L[ℂ] H` and `n : ℕ`, `(X ^ (n + 2) - Y ^ (n + 2)).nuclearENorm` is bounded
by `((n + 2) * max ‖X‖ ‖Y‖ ^ n * max ‖X‖_HS ‖Y‖_HS * ‖X - Y‖_HS)`. -/
theorem nuclearENorm_pow_sub_pow_le {X Y : H →L[ℂ] H}
    (hX : X.IsHilbertSchmidt) (hY : Y.IsHilbertSchmidt) (n : ℕ) :
    (X ^ (n + 2) - Y ^ (n + 2)).nuclearENorm ≤
      ENNReal.ofReal (((n + 2 : ℕ) : ℝ) * (max ‖X‖ ‖Y‖) ^ n *
        max X.hilbertSchmidtNorm Y.hilbertSchmidtNorm * (X - Y).hilbertSchmidtNorm) := by
  let M := max ‖X‖ ‖Y‖; let K := max X.hilbertSchmidtNorm Y.hilbertSchmidtNorm
  have hM0 : 0 ≤ M := le_trans (norm_nonneg X) (le_max_left _ _)
  have hXY0 : 0 ≤ (X - Y).hilbertSchmidtNorm := hilbertSchmidtNorm_nonneg _
  have hXY : (X - Y).IsHilbertSchmidt := hX.sub hY
  have hpowM (T : H →L[ℂ] H) (hT : ‖T‖ ≤ M) (k : ℕ) : ‖T ^ k‖ₑ ≤ ENNReal.ofReal (M ^ k) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((norm_pow_le_all T k).trans (pow_le_pow_left₀ (norm_nonneg T) hT k))
  rw [pow_sub_pow_eq_sum X Y (n + 2)]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (n + 2)) :
      (X ^ j * (X - Y) * Y ^ (n + 2 - 1 - j)).nuclearENorm ≤
        ENNReal.ofReal (M ^ n * K * (X - Y).hilbertSchmidtNorm) := by
    have hj_lt : j < n + 2 := Finset.mem_range.1 hj
    rcases j with _ | j
    · rw [pow_zero, one_mul, show n + 2 - 1 - 0 = n + 1 by omega, pow_succ', ← mul_assoc]
      refine (nuc_comp_right_le ((X - Y) * Y) (Y ^ n)).trans
        ((mul_le_mul' (hXY.nuclearENorm_comp_le_ofReal hY) (hpowM Y (le_max_right _ _) n)).trans ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg hXY0 (hilbertSchmidtNorm_nonneg Y))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show (X - Y).hilbertSchmidtNorm * Y.hilbertSchmidtNorm * M ^ n =
        M ^ n * Y.hilbertSchmidtNorm * (X - Y).hilbertSchmidtNorm by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hM0 n)) hXY0
    · rw [show X ^ (j + 1) * (X - Y) * Y ^ (n + 2 - 1 - (j + 1)) =
        (X ^ j) ∘L ((X * (X - Y)) ∘L (Y ^ (n + 2 - 1 - (j + 1)))) by
          rw [pow_succ]; simp only [← mul_def, mul_assoc]]
      refine (nuclearENorm_comp_comp_le (X ^ j) (X * (X - Y)) _).trans
        ((mul_le_mul' (mul_le_mul' (hpowM X (le_max_left _ _) j)
          (hX.nuclearENorm_comp_le_ofReal hXY)) (hpowM Y (le_max_right _ _) _)).trans ?_)
      rw [← ENNReal.ofReal_mul (pow_nonneg hM0 j), ← ENNReal.ofReal_mul
        (mul_nonneg (pow_nonneg hM0 j) (mul_nonneg (hilbertSchmidtNorm_nonneg X) hXY0))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hMpow : M ^ j * M ^ (n + 2 - 1 - (j + 1)) = M ^ n := by
        rw [← pow_add, show j + (n + 2 - 1 - (j + 1)) = n by omega]
      rw [show M ^ j * (X.hilbertSchmidtNorm * (X - Y).hilbertSchmidtNorm) *
          M ^ (n + 2 - 1 - (j + 1)) =
        (M ^ j * M ^ (n + 2 - 1 - (j + 1))) * X.hilbertSchmidtNorm *
          (X - Y).hilbertSchmidtNorm by ring, hMpow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hM0 n)) hXY0
  exact (nuclearENorm_sum_le _ _).trans <| (Finset.sum_le_sum hterm).trans_eq <| by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring

private lemma nuclearENorm_regRemainderTwo_sub_le {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    (A.regRemainderTwo - B.regRemainderTwo).nuclearENorm.toReal ≤
      (A - B).hilbertSchmidtNorm * max A.hilbertSchmidtNorm B.hilbertSchmidtNorm *
        Real.exp (max ‖A‖ ‖B‖) := by
  let M := max ‖A‖ ‖B‖; let K := max A.hilbertSchmidtNorm B.hilbertSchmidtNorm
  have hM0 : 0 ≤ M := le_trans (norm_nonneg A) (le_max_left _ _)
  have hK0 : 0 ≤ K := le_trans (hilbertSchmidtNorm_nonneg A) (le_max_left _ _)
  have hAB0 : 0 ≤ (A - B).hilbertSchmidtNorm := hilbertSchmidtNorm_nonneg _
  have hdiff_sum : HasSum (fun n : ℕ ↦ (-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)) •
      ((-A) ^ (n + 2) - (-B) ^ (n + 2))) (A.regRemainderTwo - B.regRemainderTwo) :=
    ((regRemainderTwo_hasSum A).sub (regRemainderTwo_hasSum B)).congr_fun fun n ↦ smul_sub _ _ _
  have hterm (n : ℕ) :
      ((-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)) • ((-A) ^ (n + 2) - (-B) ^ (n + 2))).nuclearENorm ≤
        ENNReal.ofReal ((A - B).hilbertSchmidtNorm * K * (M ^ n / (n.factorial : ℝ))) := by
    rw [nuclearENorm_smul, ← ofReal_norm]
    have hpow := nuclearENorm_pow_sub_pow_le hA.neg hB.neg n
    have hAB_neg : (-A - -B).hilbertSchmidtNorm = (A - B).hilbertSchmidtNorm := by
      rw [show -A - -B = -(A - B) by abel, hs_neg]
    simp only [norm_neg, hs_neg, hAB_neg] at hpow
    have hcoe_nn : 0 ≤ ‖-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)‖ := norm_nonneg _
    refine (mul_le_mul' le_rfl hpow).trans ?_
    rw [← ENNReal.ofReal_mul hcoe_nn]; refine ENNReal.ofReal_le_ofReal ?_
    have hcoeff : ‖-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)‖ * ((n + 2 : ℕ) : ℝ) =
        ((n.factorial : ℝ))⁻¹ := by
      have hnum : ‖-(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
        rw [norm_neg, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
          Complex.norm_natCast]; push_cast; ring
      have hfac : ((n + 2).factorial : ℝ) =
          ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [norm_div, hnum, Complex.norm_natCast, hfac]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2, hf]
    refine le_of_eq ?_
    calc ‖-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)‖ *
          (((n + 2 : ℕ) : ℝ) * M ^ n * K * (A - B).hilbertSchmidtNorm)
        = (‖-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)‖ * ((n + 2 : ℕ) : ℝ)) *
          (M ^ n * K * (A - B).hilbertSchmidtNorm) := by ring
      _ = (A - B).hilbertSchmidtNorm * K * (M ^ n / (n.factorial : ℝ)) := by rw [hcoeff]; ring
  have hexpM : HasSum (fun n : ℕ ↦ M ^ n / (n.factorial : ℝ)) (Real.exp M) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_inv_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  have hsum_exp := hexpM.mul_left ((A - B).hilbertSchmidtNorm * K)
  have hle : (A.regRemainderTwo - B.regRemainderTwo).nuclearENorm ≤
      ENNReal.ofReal ((A - B).hilbertSchmidtNorm * K * Real.exp M) :=
    (nuclearENorm_le_tsum_of_hasSum hdiff_sum).trans <| (_root_.tsum_le_tsum hterm).trans_eq <|
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_exp.summable).symm.trans
        (by rw [hsum_exp.tsum_eq])
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Hilbert–Schmidt-to-trace-norm continuity of `regRemainderTwo`.** If a net or sequence `A_n`
of Hilbert–Schmidt operators converges to a Hilbert–Schmidt operator `A` in Hilbert–Schmidt norm,
then `(A_n.regRemainderTwo - A.regRemainderTwo).nuclearENorm.toReal → 0`. -/
theorem tendsto_nuclearENorm_regRemainderTwo_of_tendsto_hilbertSchmidt {α : Type*} {l : Filter α}
    {A_n : α → H →L[ℂ] H} {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt)
    (hAn : ∀ᶠ n in l, (A_n n).IsHilbertSchmidt)
    (hlim : Tendsto (fun n ↦ (A_n n - A).hilbertSchmidtNorm) l (𝓝 0)) :
    Tendsto (fun n ↦ ((A_n n).regRemainderTwo - A.regRemainderTwo).nuclearENorm.toReal)
      l (𝓝 0) := by
  have hA0 : 0 ≤ A.hilbertSchmidtNorm := hilbertSchmidtNorm_nonneg A
  let C := (A.hilbertSchmidtNorm + 1) * Real.exp (A.hilbertSchmidtNorm + 1)
  refine squeeze_zero_norm' (a := fun n ↦ (A_n n - A).hilbertSchmidtNorm * C) ?_
    (by simpa using hlim.mul_const C)
  filter_upwards [hAn, hlim.eventually (gt_mem_nhds zero_lt_one)] with n hAn_hs hsmall
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hAn_le : (A_n n).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm + 1 := by
    linarith [show (A_n n).hilbertSchmidtNorm ≤
      (A_n n - A).hilbertSchmidtNorm + A.hilbertSchmidtNorm by
      simpa using hs_add_le (hAn_hs.sub hA) hA]
  refine (nuclearENorm_regRemainderTwo_sub_le hAn_hs hA).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (max_le hAn_le (by linarith))
        (Real.exp_le_exp.2 (max_le ((norm_le_hs hAn_hs).trans hAn_le)
          ((norm_le_hs hA).trans (by linarith))))
        (Real.exp_nonneg _) (by positivity)) (hilbertSchmidtNorm_nonneg _)

end RegRemainderTwo

/-! ### Finite-dimensional Schur triangularization and regularized determinant -/

section SchurAndFredholmDetTwo

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma exists_orthonormalBasis_isUpperTriangular {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (T : W →ₗ[ℂ] W) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular := by
  classical
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let b₀ := stdOrthonormalBasis ℂ W
  let M := LinearMap.toMatrix b₀.toBasis b₀.toBasis T
  obtain ⟨U, hU, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M
  let u : Fin (Module.finrank ℂ W) → W := fun j ↦ ∑ k, U k j • b₀ k
  have hu_inner (j₁ j₂ : Fin (Module.finrank ℂ W)) : ⟪u j₁, u j₂⟫_ℂ = (star U * U) j₁ j₂ := by
    simp only [u, inner_sum, sum_inner, inner_smul_left, inner_smul_right, Matrix.mul_apply,
      Matrix.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp only [inner_self_eq_norm_sq_to_K, b₀.orthonormal.1 k]; norm_num; ring
    · intro l _ hlk; rw [b₀.orthonormal.2 hlk]; simp
    · simp
  have hu_on : Orthonormal ℂ u := orthonormal_iff_ite.2 fun j₁ j₂ ↦ by
    rw [hu_inner j₁ j₂, Unitary.star_mul_self_of_mem hU]
    by_cases h : j₁ = j₂
    · subst h; simp
    · simp [Matrix.one_apply_ne h, h]
  have hsp : Submodule.span ℂ (Set.range u) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hu_on.linearIndependent, Fintype.card_fin])
  let b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W :=
    OrthonormalBasis.mk hu_on (by rw [hsp])
  have hb_apply (k : Fin (Module.finrank ℂ W)) : b k = u k := by simp [b]
  refine ⟨b, fun i j hij ↦ ?_⟩
  rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply,
    hb_apply, hb_apply]
  have hinner_eq : ⟪u i, T (u j)⟫_ℂ = (star U * M * U) i j := by
    simp only [u, map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      Matrix.mul_apply, Matrix.star_apply, RCLike.star_def]
    have hMb (k l : Fin (Module.finrank ℂ W)) : ⟪b₀ k, T (b₀ l)⟫_ℂ = M k l := by
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, b₀.coe_toBasis, b₀.coe_toBasis_repr_apply, b₀.repr_apply_apply]
    simp_rw [hMb]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hinner_eq]; exact htri hij

private lemma pow_isUpperTriangular {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsUpperTriangular) :
    ∀ k : ℕ, (M ^ k).IsUpperTriangular ∧ ∀ i, (M ^ k) i i = M i i ^ k
  | 0 => ⟨fun _ _ h ↦ Matrix.one_apply_ne (ne_of_gt h), fun i ↦ by simp⟩
  | k + 1 => by
    obtain ⟨hk_tri, hk_diag⟩ := pow_isUpperTriangular hM k
    refine ⟨by rw [pow_succ]; exact hk_tri.mul hM, fun i ↦ ?_⟩
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hk_diag i, pow_succ]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [hk_tri hlt, zero_mul]
      · rw [hM hgt, mul_zero]
    · simp

private lemma exp_diag_of_isUpperTriangular {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsUpperTriangular) (i : Fin m) : NormedSpace.exp M i i = Complex.exp (M i i) := by
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedAlgebra
  have hdiag : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * (M i i) ^ k) (NormedSpace.exp M i i) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map
      (AddMonoidHom.mk' (fun A : Matrix (Fin m) (Fin m) ℂ ↦ A i i) (fun _ _ ↦ rfl))
      ((continuous_apply i).comp (continuous_apply i))).congr_fun fun k ↦ by
        change ((k.factorial : ℂ)⁻¹) * (M i i) ^ k = ((k.factorial : ℂ)⁻¹) * (M ^ k) i i
        rw [(pow_isUpperTriangular hM k).2 i]
  have hexp_c : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * (M i i) ^ k) (Complex.exp (M i i)) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (M i i)
  exact hdiag.unique hexp_c

private lemma range_regRemainderTwo_le [CompleteSpace H] {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    LinearMap.range F.regRemainderTwo.toLinearMap ≤ W := by
  rintro _ ⟨x, rfl⟩
  refine (Submodule.isClosed_of_finiteDimensional W).mem_of_tendsto
    ((regRemainderTwo_hasSum F).mapL (ContinuousLinearMap.apply ℂ H x))
    (Eventually.of_forall fun s ↦ W.sum_mem fun n _ ↦ ?_)
  change (-(n + 1 : ℂ) / ((n + 2).factorial : ℂ)) • ((-F) ^ (n + 2)) x ∈ W
  rw [pow_succ']; exact W.smul_mem _ (W.neg_mem (hW ⟨((-F) ^ (n + 1)) x, rfl⟩))

private lemma matrix_one_add_regRemainderTwo_restrict [CompleteSpace H] {F : H →L[ℂ] H}
    {W : Submodule ℂ H} [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ W) :
    let T_W : W →ₗ[ℂ] W := F.toLinearMap.restrict (p := W) fun x _ ↦ hW ⟨x, rfl⟩
    let M : Matrix (Fin m) (Fin m) ℂ := LinearMap.toMatrix b.toBasis b.toBasis T_W
    LinearMap.toMatrix b.toBasis b.toBasis
      ((1 + F.regRemainderTwo).toLinearMap.restrict (p := W) fun x hx ↦ by
        change x + F.regRemainderTwo x ∈ W
        exact W.add_mem hx (range_regRemainderTwo_le hW ⟨x, rfl⟩)) =
      (1 + M) * NormedSpace.exp (-M) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  intro T_W M; let F_W : W →L[ℂ] W := T_W.toContinuousLinearMap
  have hFW_neg_pow (k : ℕ) (x : W) : (((-F) ^ k) (x : H)) = (((-F_W) ^ k) x : H) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change -(F (((-F) ^ k) (x : H))) = -(F ((((-F_W) ^ k) x : W) : H)); rw [ih]
  have hFW_exp (x : W) : (NormedSpace.exp (-F)) (x : H) = ((NormedSpace.exp (-F_W)) x : H) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-F)).mapL
      (ContinuousLinearMap.apply ℂ H (x : H))).unique
      ((((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-F_W)).mapL
        (ContinuousLinearMap.apply ℂ W x)).mapL W.subtypeL).congr_fun fun k ↦ by
          simp [hFW_neg_pow])
  let φ : (W →L[ℂ] W) →+* Matrix (Fin m) (Fin m) ℂ :=
    (LinearMap.toMatrixAlgEquiv b.toBasis).toRingHom.comp
      { toFun := ContinuousLinearMap.toLinearMap, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hφ_cont : Continuous φ := by
    let φL : (W →L[ℂ] W) →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
      { toFun := φ, map_add' := φ.map_add, map_smul' := fun c L ↦ by
          change LinearMap.toMatrix b.toBasis b.toBasis (c • L.toLinearMap) = _
          rw [map_smul]; rfl }
    exact φL.continuous_of_finiteDimensional
  have hφ_exp : φ (NormedSpace.exp (-F_W)) = NormedSpace.exp (-M) := by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-F_W)).map φ.toAddMonoidHom hφ_cont
    have h2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (-M) ^ k) (NormedSpace.exp (-M)) := by
      let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℂ (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedAlgebra
      exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-M)
    refine h1.unique (h2.congr_fun fun k ↦ ?_)
    have hsmul (c : ℂ) (L : W →L[ℂ] W) : φ (c • L) = c • φ L := by
      change LinearMap.toMatrix b.toBasis b.toBasis (c • L.toLinearMap) = _; rw [map_smul]; rfl
    change φ (((k.factorial : ℂ)⁻¹) • (-F_W) ^ k) = ((k.factorial : ℂ)⁻¹) • (-M) ^ k
    rw [hsmul, map_pow, map_neg]; rfl
  have hres : ((1 + F.regRemainderTwo).toLinearMap.restrict (p := W) fun x hx ↦ by
      change x + F.regRemainderTwo x ∈ W
      exact W.add_mem hx (range_regRemainderTwo_le hW ⟨x, rfl⟩)) =
      ((1 + F_W) * NormedSpace.exp (-F_W)).toLinearMap := by
    ext ⟨x, hx⟩
    change ((1 + F.regRemainderTwo) x : H) = (((1 + F_W) * NormedSpace.exp (-F_W)) ⟨x, hx⟩ : H)
    rw [one_add_regRemainderTwo]
    change ((1 + F) (NormedSpace.exp (-F) x) : H) = _; rw [hFW_exp ⟨x, hx⟩]; rfl
  rw [hres]
  change φ ((1 + F_W) * NormedSpace.exp (-F_W)) = (1 + M) * NormedSpace.exp (-M)
  rw [map_mul, map_add, map_one, hφ_exp]; rfl

variable [CompleteSpace H]

/-- **Regularized (Hilbert–Carleman) Fredholm determinant** $\det_2(I + A)$ of a bounded operator
`A : H →L[ℂ] H`. For Hilbert–Schmidt operators (`A.IsHilbertSchmidt`), it is defined as
`A.regRemainderTwo.fredholmDet = det((I + A) exp(-A))`; for non-Hilbert–Schmidt operators, it
takes the totalized default value `0`. -/
noncomputable def fredholmDet₂ (A : H →L[ℂ] H) : ℂ := by
  classical exact if A.IsHilbertSchmidt then A.regRemainderTwo.fredholmDet else 0

/-- Definitional unfolding of `ContinuousLinearMap.fredholmDet₂`. -/
theorem fredholmDet₂_def (A : H →L[ℂ] H) :
    A.fredholmDet₂ = by classical
      exact if A.IsHilbertSchmidt then A.regRemainderTwo.fredholmDet else 0 := (rfl)

/-- On Hilbert–Schmidt operators, `A.fredholmDet₂` equals `A.regRemainderTwo.fredholmDet`. -/
theorem fredholmDet₂_of_isHilbertSchmidt {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    A.fredholmDet₂ = A.regRemainderTwo.fredholmDet := by
  classical rw [fredholmDet₂_def]; exact ite_eq_left hA

/-- Totalized-value guard: `A.fredholmDet₂ = 0` whenever `¬ A.IsHilbertSchmidt`. -/
theorem fredholmDet₂_of_not_isHilbertSchmidt {A : H →L[ℂ] H} (hA : ¬ A.IsHilbertSchmidt) :
    A.fredholmDet₂ = 0 := by
  classical rw [fredholmDet₂_def]; exact ite_eq_right hA

/-- The regularized Fredholm determinant of the zero operator equals `1`. -/
@[simp, grind =]
theorem fredholmDet₂_zero : (0 : H →L[ℂ] H).fredholmDet₂ = 1 := by
  rw [fredholmDet₂_of_isHilbertSchmidt isHilbertSchmidt_zero, regRemainderTwo_zero,
    fredholmDet_zero]

/-- **Finite-rank formula for the regularized Fredholm determinant.** If `F : H →L[ℂ] H` has range
contained in a finite-dimensional subspace `W : Submodule ℂ H`, then `F.fredholmDet₂` equals
`LinearMap.det ((1 + F)|_W) * Complex.exp (-LinearMap.trace ℂ W (F|_W))`. -/
theorem fredholmDet₂_eq_det_restrict_mul_exp_neg_trace {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    F.fredholmDet₂ =
      LinearMap.det ((1 + F).toLinearMap.restrict (p := W) fun x hx ↦ by
        simpa using W.add_mem hx (hW ⟨x, rfl⟩)) *
      Complex.exp (-LinearMap.trace ℂ W
        (F.toLinearMap.restrict (p := W) fun x _ ↦ hW ⟨x, rfl⟩)) := by
  have hF_hs := isHilbertSchmidt_of_nuclearENorm_lt_top (nuc_lt_of_fd (fdRange_of_le hW))
  let T_W : W →ₗ[ℂ] W := F.toLinearMap.restrict (p := W) fun x _ ↦ hW ⟨x, rfl⟩
  obtain ⟨b, hb_tri⟩ := exists_orthonormalBasis_isUpperTriangular T_W
  rw [fredholmDet₂_of_isHilbertSchmidt hF_hs,
    fredholmDet_eq_det_restrict (range_regRemainderTwo_le hW), ← LinearMap.det_toMatrix b.toBasis,
    matrix_one_add_regRemainderTwo_restrict hW b, Matrix.det_mul,
    Matrix.det_of_isUpperTriangular (Matrix.BlockTriangular.exp hb_tri.neg),
    LinearMap.trace_eq_matrix_trace ℂ b.toBasis T_W, ← Matrix.trace_neg, Matrix.trace,
    Complex.exp_sum]
  congr 1
  · rw [← LinearMap.det_toMatrix b.toBasis]; congr 1
    rw [show ((1 + F).toLinearMap.restrict (p := W) fun x hx ↦ by
      simpa using W.add_mem hx (hW ⟨x, rfl⟩)) = 1 + T_W by ext ⟨x, hx⟩; rfl,
      map_add, LinearMap.toMatrix_one]
  · exact Finset.prod_congr rfl fun i _ ↦ exp_diag_of_isUpperTriangular hb_tri.neg i

private lemma operatorTrace_eq_trace_restrict {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    F.operatorTrace = LinearMap.trace ℂ W
      (F.toLinearMap.restrict (p := W) fun x _ ↦ hW ⟨x, rfl⟩) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W; let bW := stdOrthonormalBasis ℂ W
  have hF_sum : F = ∑ i, rankOne ℂ (bW i : H) (adjoint F (bW i : H)) := by
    ext x
    have hFPW : W.starProjection (F x) = F x :=
      Submodule.starProjection_eq_self_iff.2 (hW ⟨x, rfl⟩)
    rw [← hFPW, bW.starProjection_eq_sum_rankOne]
    simp only [FunLike.coe_sum, Finset.sum_apply, rankOne_apply, adjoint_inner_left]
  have htrF : F.operatorTrace = ∑ i, ⟪(bW i : H), F (bW i : H)⟫_ℂ := by
    conv_lhs => rw [hF_sum]
    have hsum_tr : ∀ s : Finset (Fin (Module.finrank ℂ W)),
        (∑ i ∈ s, rankOne ℂ (bW i : H) (adjoint F (bW i : H))).operatorTrace =
          ∑ i ∈ s, ⟪(bW i : H), F (bW i : H)⟫_ℂ ∧
        (∑ i ∈ s, rankOne ℂ (bW i : H) (adjoint F (bW i : H))) ∈
          ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨by simp [operatorTrace_def], Submodule.zero_mem _⟩
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact ⟨by rw [operatorTrace_add_of_mem_traceClass (rankOne_mem_traceClass _ _) ih.2, ih.1,
          operatorTrace_rankOne, adjoint_inner_left],
          Submodule.add_mem _ (rankOne_mem_traceClass _ _) ih.2⟩
    exact (hsum_tr Finset.univ).1
  rw [htrF, LinearMap.trace_eq_matrix_trace ℂ bW.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply, bW.coe_toBasis, bW.coe_toBasis_repr_apply,
    bW.repr_apply_apply]; rfl

/-- **Density of finite-rank operators in the Hilbert–Schmidt ideal.** Every Hilbert–Schmidt
operator `A : H₁ →L[ℂ] H₂` between complete complex Hilbert spaces is the Hilbert–Schmidt-norm
limit of a sequence of finite-rank operators `F n`. -/
theorem exists_finiteRank_tendsto_hilbertSchmidt [CompleteSpace H₁] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₂} (hA : A.IsHilbertSchmidt) :
    ∃ F : ℕ → (H₁ →L[ℂ] H₂),
      (∀ n, FiniteDimensional ℂ (LinearMap.range (F n).toLinearMap)) ∧
      Tendsto (fun n ↦ (F n - A).hilbertSchmidtNorm) atTop (𝓝 0) := by
  classical
  let ι := (exists_hilbertBasis ℂ H₁).choose; let b := (exists_hilbertBasis ℂ H₁).choose_spec.choose
  have hsq : Summable (fun i : ι ↦ ‖A (b i)‖ ^ 2) := hA.summable_norm_sq_apply b
  have hex (n : ℕ) :
      ∃ s : Finset ι, (∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ s, ‖A (b i)‖ ^ 2 < (((n : ℝ) + 1)⁻¹) ^ 2 := by
    obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.1 hsq.hasSum) ((((n : ℝ) + 1)⁻¹) ^ 2) (by positivity)
    exact ⟨s, by have := hs s le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith⟩
  choose s hs using hex
  let P : Finset ι → (H₁ →L[ℂ] H₁) := fun S ↦ ∑ i ∈ S, rankOne ℂ (b i) (b i)
  let F : ℕ → (H₁ →L[ℂ] H₂) := fun n ↦ A ∘L P (s n)
  refine ⟨F, fun n ↦ ?_, ?_⟩
  · have : FiniteDimensional ℂ (Submodule.span ℂ (A '' (b '' (s n : Set ι)))) :=
      FiniteDimensional.span_of_finite ℂ (((s n).finite_toSet.image b).image A)
    refine fdRange_of_le (W := Submodule.span ℂ (A '' (b '' (s n : Set ι)))) ?_
    rintro _ ⟨x, rfl⟩
    simp only [F, P, coe_coe, comp_apply, FunLike.coe_sum, Finset.sum_apply, rankOne_apply,
      map_sum, map_smul]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨b i, ⟨i, hi, rfl⟩, rfl⟩)
  · refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by rw [one_div])
    have hnorm_i (i : ι) : ‖(A - F n) (b i)‖ ^ 2 = if i ∈ s n then 0 else ‖A (b i)‖ ^ 2 := by
      have hPb : P (s n) (b i) = if i ∈ s n then b i else 0 := by
        simp only [P, FunLike.coe_sum, Finset.sum_apply, rankOne_apply]
        by_cases hi : i ∈ s n
        · rw [Finset.sum_eq_single i]
          · simp [hi, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
          · intro j _ hji; simp [b.orthonormal.2 hji]
          · intro hni; exact (hni hi).elim
        · rw [ite_eq_right hi]
          exact Finset.sum_eq_zero fun j hj ↦ by simp [b.orthonormal.2 (ne_of_mem_of_not_mem hj hi)]
      by_cases hi : i ∈ s n <;> simp [F, sub_apply, comp_apply, hPb, hi]
    have hsum_ite : Summable (fun i : ι ↦ if i ∈ s n then (0 : ℝ) else ‖A (b i)‖ ^ 2) :=
      hsq.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
        (fun i ↦ by split_ifs <;> linarith [sq_nonneg ‖A (b i)‖])
    have hhs_fin : HasSum (fun i : ι ↦ if i ∈ s n then ‖A (b i)‖ ^ 2 else 0)
        (∑ i ∈ s n, ‖A (b i)‖ ^ 2) := by
      have h : HasSum (fun i : ι ↦ if i ∈ s n then ‖A (b i)‖ ^ 2 else 0)
          (∑ i ∈ s n, if i ∈ s n then ‖A (b i)‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero (s := s n)
          (f := fun i : ι ↦ if i ∈ s n then ‖A (b i)‖ ^ 2 else 0) fun i hi ↦ ite_eq_right hi
      rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi] at h
    have hadd : HasSum (fun i : ι ↦ ‖A (b i)‖ ^ 2)
        ((∑' i : ι, if i ∈ s n then (0 : ℝ) else ‖A (b i)‖ ^ 2) + ∑ i ∈ s n, ‖A (b i)‖ ^ 2) :=
      (hsum_ite.hasSum.add hhs_fin).congr_fun fun i ↦ by by_cases hi : i ∈ s n <;> simp [hi]
    have hsq_eq : (F n - A).hilbertSchmidtNorm ^ 2 =
        (∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ s n, ‖A (b i)‖ ^ 2 := by
      have hsub_hs : (A - F n).IsHilbertSchmidt := hA.sub (hA.comp_right (P (s n)))
      have hts := hsub_hs.tsum_norm_sq_apply b; simp_rw [hnorm_i] at hts
      rw [show F n - A = -(A - F n) by abel, hs_neg, ← hts]; linarith [hadd.unique hsq.hasSum]
    rw [← Real.sqrt_sq (hilbertSchmidtNorm_nonneg _), hsq_eq]
    exact (Real.sqrt_le_sqrt (hs n).le).trans_eq (Real.sqrt_sq (by positivity))

/-- **Hilbert–Schmidt continuity of `fredholmDet₂`.** If a net or sequence `A_n` of Hilbert–Schmidt
operators converges to a Hilbert–Schmidt operator `A` in Hilbert–Schmidt norm, then
`(A_n).fredholmDet₂ → A.fredholmDet₂`. -/
theorem tendsto_fredholmDet₂_of_tendsto_hilbertSchmidt {α : Type*} {l : Filter α}
    {A_n : α → H →L[ℂ] H} {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt)
    (hAn : ∀ᶠ n in l, (A_n n).IsHilbertSchmidt)
    (hlim : Tendsto (fun n ↦ (A_n n - A).hilbertSchmidtNorm) l (𝓝 0)) :
    Tendsto (fun n ↦ (A_n n).fredholmDet₂) l (𝓝 A.fredholmDet₂) := by
  have hdet := tendsto_fredholmDet_of_tendsto_nuclearENorm hA.nuclearENorm_regRemainderTwo_lt_top
    (hAn.mono fun _ hn ↦ hn.nuclearENorm_regRemainderTwo_lt_top)
    (tendsto_nuclearENorm_regRemainderTwo_of_tendsto_hilbertSchmidt hA hAn hlim)
  rw [fredholmDet₂_of_isHilbertSchmidt hA]
  exact hdet.congr' (hAn.mono fun _ hn ↦ (fredholmDet₂_of_isHilbertSchmidt hn).symm)

/-- **Uniform convergence on compact sets under Hilbert–Schmidt convergence.** If `A_n` and `A` are
Hilbert–Schmidt and `(A_n - A).hilbertSchmidtNorm → 0`, then `z ↦ ((-z) • A_n).fredholmDet₂`
converges uniformly on every compact set `K ⊆ ℂ` to `z ↦ ((-z) • A).fredholmDet₂`. -/
theorem tendstoUniformlyOn_fredholmDet₂_neg_smul_of_tendsto_hilbertSchmidt
    {α : Type*} {l : Filter α} {A_n : α → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hAn : ∀ᶠ n in l, (A_n n).IsHilbertSchmidt)
    (hlim : Tendsto (fun n ↦ (A_n n - A).hilbertSchmidtNorm) l (𝓝 0))
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n z ↦ ((-z) • A_n n).fredholmDet₂)
      (fun z ↦ ((-z) • A).fredholmDet₂) l K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R₀ := max R 0; have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hA0 : 0 ≤ A.hilbertSchmidtNorm := hilbertSchmidtNorm_nonneg A
  let H₀ := A.hilbertSchmidtNorm + 1; let M₁ := R₀ * H₀
  let C₁ := R₀ ^ 2 * H₀ * Real.exp M₁; let C₂ := Real.exp (M₁ ^ 2 * Real.exp M₁ + 1)
  let C := C₁ * C₂; have hC0 : 0 ≤ C := by positivity
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hAn, hlim.eventually (gt_mem_nhds zero_lt_one),
    hlim.eventually (gt_mem_nhds (div_pos hε (by linarith : 0 < C + 1)))]
    with n hAn_hs hsmall hsmall_eps z hz
  have hzn : ‖z‖ ≤ R₀ :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz : ‖z‖ ≤ R).trans
      (le_max_left _ _)
  have hdiff0 : 0 ≤ (A_n n - A).hilbertSchmidtNorm := hilbertSchmidtNorm_nonneg _
  have hAn_le : (A_n n).hilbertSchmidtNorm ≤ H₀ := by
    linarith [show (A_n n).hilbertSchmidtNorm ≤
      (A_n n - A).hilbertSchmidtNorm + A.hilbertSchmidtNorm by
      simpa using hs_add_le (hAn_hs.sub hA) hA]
  have hA_le : A.hilbertSchmidtNorm ≤ H₀ := by dsimp [H₀]; linarith
  have hzT_hs (T : H →L[ℂ] H) (hT_le : T.hilbertSchmidtNorm ≤ H₀) :
      ((-z) • T).hilbertSchmidtNorm ≤ M₁ := by
    rw [hilbertSchmidtNorm_smul, norm_neg]
    exact mul_le_mul hzn hT_le (hilbertSchmidtNorm_nonneg _) hR₀
  have hzA := hA.smul (-z); have hzAn := hAn_hs.smul (-z)
  rw [dist_eq_norm, norm_sub_rev, fredholmDet₂_of_isHilbertSchmidt hzAn,
    fredholmDet₂_of_isHilbertSchmidt hzA]
  have hdiff_le :
      (((-z) • A_n n).regRemainderTwo - ((-z) • A).regRemainderTwo).nuclearENorm.toReal ≤
        (A_n n - A).hilbertSchmidtNorm * C₁ := by
    have h1 := nuclearENorm_regRemainderTwo_sub_le hzAn hzA
    rw [← smul_sub, hilbertSchmidtNorm_smul, norm_neg] at h1
    refine h1.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left
      (max_le (hzT_hs _ hAn_le) (hzT_hs _ hA_le)) (by positivity))
      (Real.exp_le_exp.2 (max_le ((norm_le_hs hzAn).trans (hzT_hs _ hAn_le))
        ((norm_le_hs hzA).trans (hzT_hs _ hA_le)))) (Real.exp_nonneg _) (by positivity)).trans ?_
    have hle : ‖z‖ * (A_n n - A).hilbertSchmidtNorm * M₁ * Real.exp M₁ ≤
        R₀ * (A_n n - A).hilbertSchmidtNorm * M₁ * Real.exp M₁ := by gcongr
    exact hle.trans_eq (by dsimp [C₁, M₁]; ring)
  have hbound (T : H →L[ℂ] H) (hT : T.IsHilbertSchmidt) (hT_le : T.hilbertSchmidtNorm ≤ H₀) :
      ((-z) • T).regRemainderTwo.nuclearENorm.toReal ≤ M₁ ^ 2 * Real.exp M₁ :=
    ((hT.smul (-z)).nuclearENorm_regRemainderTwo_toReal_le).trans
      (mul_le_mul (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (hzT_hs T hT_le) 2)
        (Real.exp_le_exp.2 ((norm_le_hs (hT.smul (-z))).trans (hzT_hs T hT_le)))
        (Real.exp_nonneg _) (by positivity))
  calc ‖((-z) • A_n n).regRemainderTwo.fredholmDet - ((-z) • A).regRemainderTwo.fredholmDet‖
      ≤ (((-z) • A_n n).regRemainderTwo - ((-z) • A).regRemainderTwo).nuclearENorm.toReal *
          Real.exp (max ((-z) • A_n n).regRemainderTwo.nuclearENorm.toReal
            ((-z) • A).regRemainderTwo.nuclearENorm.toReal + 1) :=
        norm_fredholmDet_sub_le hzAn.nuclearENorm_regRemainderTwo_lt_top
          hzA.nuclearENorm_regRemainderTwo_lt_top
    _ ≤ ((A_n n - A).hilbertSchmidtNorm * C₁) * C₂ :=
        mul_le_mul hdiff_le (Real.exp_le_exp.2
          (by linarith [max_le (hbound _ hAn_hs hAn_le) (hbound _ hA hA_le)]))
          (Real.exp_nonneg _) (by positivity)
    _ ≤ (A_n n - A).hilbertSchmidtNorm * (C + 1) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hdiff0
    _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hsmall_eps (by linarith)
    _ = ε := div_mul_cancel₀ ε (by linarith)

/-- **Relation between `fredholmDet₂` and `fredholmDet` for trace-class operators.** For every
trace-class operator `A : H →L[ℂ] H` (`A.nuclearENorm < ∞`),
`A.fredholmDet₂ = A.fredholmDet * Complex.exp (-A.operatorTrace)`. -/
theorem fredholmDet₂_eq_fredholmDet_mul_exp_neg_trace {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    A.fredholmDet₂ = A.fredholmDet * Complex.exp (-A.operatorTrace) := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_nuclearENorm hA
  have hF_fin (n : ℕ) : (F n).nuclearENorm < ∞ := nuc_lt_of_fd (hF_fd n)
  have hF_hs_lim : Tendsto (fun n ↦ (F n - A).hilbertSchmidtNorm) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _)
      (fun n ↦ hilbertSchmidtNorm_le_nuclearENorm_toReal (nuc_sub_lt (hF_fin n) hA)) hF_lim
  have hdet₂_lim := tendsto_fredholmDet₂_of_tendsto_hilbertSchmidt
    (isHilbertSchmidt_of_nuclearENorm_lt_top hA)
    (Eventually.of_forall fun n ↦ isHilbertSchmidt_of_nuclearENorm_lt_top (hF_fin n)) hF_hs_lim
  have htr_lim : Tendsto (fun n ↦ (F n).operatorTrace) atTop (𝓝 A.operatorTrace) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hF_lim
    have hsub := nuc_sub_lt (hF_fin n) hA
    have hadd := operatorTrace_add_of_mem_traceClass (mem_traceClass_of_lt hsub)
      (mem_traceClass_of_lt hA)
    rw [sub_add_cancel] at hadd
    rw [show (F n).operatorTrace - A.operatorTrace = (F n - A).operatorTrace by
      linear_combination hadd]
    exact norm_operatorTrace_le_nuclearENorm (mem_traceClass_of_lt hsub)
  have hrhs_lim : Tendsto (fun n ↦ (F n).fredholmDet * Complex.exp (-(F n).operatorTrace))
      atTop (𝓝 (A.fredholmDet * Complex.exp (-A.operatorTrace))) :=
    (tendsto_fredholmDet_of_tendsto_nuclearENorm hA (Eventually.of_forall hF_fin) hF_lim).mul
      (Complex.continuous_exp.continuousAt.tendsto.comp htr_lim.neg)
  refine tendsto_nhds_unique (hdet₂_lim.congr fun n ↦ ?_) hrhs_lim
  have := hF_fd n
  rw [fredholmDet₂_eq_det_restrict_mul_exp_neg_trace (le_refl (LinearMap.range (F n).toLinearMap)),
    ← fredholmDet_eq_det_restrict (le_refl (LinearMap.range (F n).toLinearMap)),
    ← operatorTrace_eq_trace_restrict (le_refl (LinearMap.range (F n).toLinearMap))]

/-- **Invertibility criterion for the regularized Fredholm determinant.** For every
Hilbert–Schmidt operator `A : H →L[ℂ] H`, `1 + A` is invertible if and only if
`A.fredholmDet₂ ≠ 0`. -/
theorem isUnit_one_add_iff_fredholmDet₂_ne_zero {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    IsUnit (1 + A) ↔ A.fredholmDet₂ ≠ 0 := by
  rw [fredholmDet₂_of_isHilbertSchmidt hA,
    ← isUnit_one_add_iff_fredholmDet_ne_zero hA.nuclearENorm_regRemainderTwo_lt_top,
    isUnit_one_add_regRemainderTwo_iff]

/-- **Spectral characterization of zeros of `z ↦ ((-z) • A).fredholmDet₂`.** For every
Hilbert–Schmidt operator `A : H →L[ℂ] H` and `z : ℂ`, `((-z) • A).fredholmDet₂ = 0` if and only
if `z ≠ 0` and `z⁻¹ ∈ spectrum ℂ A`. -/
theorem fredholmDet₂_neg_smul_eq_zero_iff {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) (z : ℂ) :
    ((-z) • A).fredholmDet₂ = 0 ↔ z ≠ 0 ∧ z⁻¹ ∈ spectrum ℂ A := by
  rw [← not_iff_not, not_and_or, not_ne_iff]
  change ((-z) • A).fredholmDet₂ ≠ 0 ↔ z = 0 ∨ z⁻¹ ∉ spectrum ℂ A
  rw [← isUnit_one_add_iff_fredholmDet₂_ne_zero (hA.smul (-z))]
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [hz, false_or, spectrum.mem_iff, not_not]
    have heq : 1 + (-z) • A = algebraMap ℂ (H →L[ℂ] H) z * (algebraMap ℂ (H →L[ℂ] H) z⁻¹ - A) := by
      ext x; change x + (-z) • A x = z • (z⁻¹ • x - A x)
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul, neg_smul, sub_eq_add_neg]
    rw [heq]; obtain ⟨u, hu⟩ := (IsUnit.mk0 z hz).map (algebraMap ℂ (H →L[ℂ] H)); rw [← hu]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨u⁻¹ * v, by simp [hv, ← mul_assoc]⟩, fun ⟨w, hw⟩ ↦ ⟨u * w, by simp [hw]⟩⟩

end SchurAndFredholmDetTwo

/-! ### Symmetries and Carleman growth estimate -/

section SymmetriesAndCarleman

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Unitary invariance of the regularized Fredholm determinant.** Conjugating `A : H →L[ℂ] H`
by any unitary equivalence `U : H ≃ₗᵢ[ℂ] H` preserves `A.fredholmDet₂`. -/
theorem fredholmDet₂_conj_linearIsometryEquiv (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap).fredholmDet₂ = A.fredholmDet₂ := by
  let uL : H →L[ℂ] H := U.toLinearIsometry.toContinuousLinearMap
  let uR : H →L[ℂ] H := U.symm.toLinearIsometry.toContinuousLinearMap
  have huLR : uL * uR = 1 := by ext x; simp [uL, uR]
  have huRL : uR * uL = 1 := by ext x; simp [uL, uR]
  have hhs : (uL ∘L A ∘L uR).IsHilbertSchmidt ↔ A.IsHilbertSchmidt := by
    refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_right uR).comp_left uL⟩
    have hback : A = uR ∘L (uL ∘L A ∘L uR) ∘L uL := by ext x; simp [uL, uR]
    exact hback ▸ ((h.comp_right uL).comp_left uR)
  by_cases hA : A.IsHilbertSchmidt
  · let φ : (H →L[ℂ] H) →+* (H →L[ℂ] H) :=
      { toFun T := uL * T * uR, map_one' := by simp [huLR],
        map_mul' S T := by simp only [mul_assoc, ← mul_assoc uR uL, huRL, one_mul],
        map_zero' := by simp, map_add' S T := by simp [mul_add, add_mul] }
    have hexp : uL * NormedSpace.exp (-A) * uR = NormedSpace.exp (-(uL ∘L A ∘L uR)) := by
      have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) φ
        ((continuous_const.mul continuous_id).mul continuous_const) (-A)
        (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
      simpa [φ, ← mul_def, mul_assoc] using h
    have hrem : (uL ∘L A ∘L uR).regRemainderTwo = uL ∘L A.regRemainderTwo ∘L uR := by
      rw [regRemainderTwo_def, regRemainderTwo_def, ← hexp]
      change (1 + uL * (A * uR)) * (uL * NormedSpace.exp (-A) * uR) - 1 =
        uL * (((1 + A) * NormedSpace.exp (-A) - 1) * uR)
      simp only [add_mul, mul_add, one_mul, mul_sub, sub_mul, mul_assoc,
        ← mul_assoc uR uL, huRL, huLR]
    rw [fredholmDet₂_of_isHilbertSchmidt (hhs.2 hA), fredholmDet₂_of_isHilbertSchmidt hA, hrem]
    exact fredholmDet_conj_linearIsometryEquiv U A.regRemainderTwo
  · rw [fredholmDet₂_of_not_isHilbertSchmidt (mt hhs.1 hA), fredholmDet₂_of_not_isHilbertSchmidt hA]

/-- **Adjoint conjugation of the regularized Fredholm determinant.** For every bounded operator
`A : H →L[ℂ] H`, `(adjoint A).fredholmDet₂ = star A.fredholmDet₂`. -/
@[simp]
theorem fredholmDet₂_adjoint (A : H →L[ℂ] H) : (adjoint A).fredholmDet₂ = star A.fredholmDet₂ := by
  by_cases hA : A.IsHilbertSchmidt
  · have hrem : (adjoint A).regRemainderTwo = adjoint A.regRemainderTwo := by
      rw [← star_eq_adjoint, ← star_eq_adjoint, regRemainderTwo_def, regRemainderTwo_def,
        star_sub, star_one, star_mul, star_add, star_one, NormedSpace.star_exp, star_neg]
      rw [(commute_exp_clm ((Commute.one_left _).add_left (Commute.refl _).neg_right)).eq]
    rw [fredholmDet₂_of_isHilbertSchmidt hA.adjoint, fredholmDet₂_of_isHilbertSchmidt hA, hrem,
      fredholmDet_adjoint, Complex.star_def]
  · rw [fredholmDet₂_of_not_isHilbertSchmidt (mt (isHilbertSchmidt_adjoint_iff A).1 hA),
      fredholmDet₂_of_not_isHilbertSchmidt hA, star_zero]

omit [CompleteSpace H] in
private lemma inner_antiunitary (J : H ≃ₗᵢ[ℝ] H)
    (hJ : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x) (x y : H) :
    ⟪J x, J y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  have hadd : ‖J x + J y‖ = ‖x + y‖ := by rw [← map_add, J.norm_map]
  have hsub : ‖J x - J y‖ = ‖x - y‖ := by rw [← map_sub, J.norm_map]
  have hI1 : ‖J x - (RCLike.I : ℂ) • J y‖ = ‖x + (RCLike.I : ℂ) • y‖ := by
    have : J (x + Complex.I • y) = J x - Complex.I • J y := by
      rw [map_add, hJ, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    simpa [RCLike.I_to_complex] using (this ▸ J.norm_map _)
  have hI2 : ‖J x + (RCLike.I : ℂ) • J y‖ = ‖x - (RCLike.I : ℂ) • y‖ := by
    have : J (x - Complex.I • y) = J x + Complex.I • J y := by
      rw [map_sub, hJ, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add]
    simpa [RCLike.I_to_complex] using (this ▸ J.norm_map _)
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (J x) (J y),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y, Complex.star_def, hadd, hsub, hI1, hI2]
  simp only [RCLike.I_to_complex, map_div₀, map_add, map_sub, map_mul, map_pow,
    Complex.conj_I, map_ofNat]
  rw [RCLike.conj_ofReal, RCLike.conj_ofReal, RCLike.conj_ofReal, RCLike.conj_ofReal]
  ring

/-- **Antiunitary reality of the regularized Fredholm determinant.** If an antiunitary bijection
`J : H ≃ₗᵢ[ℝ] H` (conjugate-linear real linear isometry equivalence) commutes with `A : H →L[ℂ] H`,
then `(A.fredholmDet₂).im = 0`. -/
theorem im_fredholmDet₂_of_comm_antiunitary {A : H →L[ℂ] H} (J : H ≃ₗᵢ[ℝ] H)
    (hJ_conj : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x) (hJ_comm : ∀ x : H, J (A x) = A (J x)) :
    (A.fredholmDet₂).im = 0 := by
  classical
  by_cases hA : A.IsHilbertSchmidt
  · have hJ_pow (n : ℕ) (x : H) : J (((-A) ^ n) x) = ((-A) ^ n) (J x) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ']; change J (-A (((-A) ^ n) x)) = -A (((-A) ^ n) (J x))
        rw [map_neg, hJ_comm, ih]
    have hJ_exp (x : H) : J (NormedSpace.exp (-A) x) = NormedSpace.exp (-A) (J x) := by
      have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-A)).mapL
        (ContinuousLinearMap.apply ℂ H x)).map J.toLinearMap.toAddMonoidHom J.continuous
      have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-A)).mapL
        (ContinuousLinearMap.apply ℂ H (J x))
      refine h1.unique (h2.congr_fun fun n ↦ ?_)
      change J ((((n.factorial : ℂ)⁻¹) • (-A) ^ n) x) = (((n.factorial : ℂ)⁻¹) • (-A) ^ n) (J x)
      rw [smul_apply, smul_apply, hJ_conj, hJ_pow, Complex.star_def, map_inv₀, map_natCast]
    have hJ_rem (x : H) : J (A.regRemainderTwo x) = A.regRemainderTwo (J x) := by
      rw [regRemainderTwo_def]
      change J ((1 + A) (NormedSpace.exp (-A) x) - x) = (1 + A) (NormedSpace.exp (-A) (J x)) - J x
      rw [map_sub, add_apply, one_def, id_apply, map_add, hJ_comm, hJ_exp]; rfl
    let ι := (exists_hilbertBasis ℂ H).choose; let b := (exists_hilbertBasis ℂ H).choose_spec.choose
    have hJb_on : Orthonormal ℂ (fun i ↦ J (b i)) := orthonormal_iff_ite.2 fun i j ↦ by
      rw [inner_antiunitary J hJ_conj, orthonormal_iff_ite.1 b.orthonormal i j]
      by_cases hij : i = j <;> simp [hij]
    have hJb_dense : ⊤ ≤ (Submodule.span ℂ (Set.range fun i ↦ J (b i))).topologicalClosure := by
      intro x _
      have hpre : J.symm x ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure := by
        rw [b.dense_span]; trivial
      have hsub : J '' (Submodule.span ℂ (Set.range b) : Set H) ⊆
          (Submodule.span ℂ (Set.range fun i ↦ J (b i)) : Set H) := by
        rintro _ ⟨y, hy, rfl⟩
        exact Submodule.span_induction
          (p := fun y _ ↦ J y ∈ Submodule.span ℂ (Set.range fun i ↦ J (b i)))
          (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩)
          (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
          (fun c _ _ hu ↦ by rw [hJ_conj]; exact Submodule.smul_mem _ _ hu) hy
      exact (closure_minimal (hsub.trans subset_closure) isClosed_closure)
        (image_closure_subset_closure_image J.continuous ⟨J.symm x, hpre, J.apply_symm_apply x⟩)
    let b' : HilbertBasis ι ℂ H := HilbertBasis.mk hJb_on hJb_dense
    have hb'_apply (i : ι) : b' i = J (b i) := by simp [b']
    have hT := hA.nuclearENorm_regRemainderTwo_lt_top
    have heq : A.regRemainderTwo.fredholmDet = starRingEnd ℂ A.regRemainderTwo.fredholmDet := by
      refine tendsto_nhds_unique ((tendsto_det_one_add_matrix_hilbertBasis b' hT).congr fun S ↦ ?_)
        (Complex.continuous_conj.continuousAt.tendsto.comp
          (tendsto_det_one_add_matrix_hilbertBasis b hT))
      dsimp only [Function.comp_def]; rw [(starRingEnd ℂ).map_det _]; congr 1; ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.of_apply, Matrix.of_apply, map_add,
        hb'_apply, hb'_apply, ← hJ_rem, inner_antiunitary J hJ_conj, Complex.star_def]
      by_cases hij : i = j <;> simp [hij]
    rw [fredholmDet₂_of_isHilbertSchmidt hA]; exact Complex.conj_eq_iff_im.1 heq.symm
  · rw [fredholmDet₂_of_not_isHilbertSchmidt hA, Complex.zero_im]

/-- **Antiunitary reality along real scalings.** Under the hypotheses of
`im_fredholmDet₂_of_comm_antiunitary`, `(((t : ℂ) • A).fredholmDet₂).im = 0` for every `t : ℝ`. -/
theorem im_fredholmDet₂_ofReal_smul_of_comm_antiunitary {A : H →L[ℂ] H} (J : H ≃ₗᵢ[ℝ] H)
    (hJ_conj : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x) (hJ_comm : ∀ x : H, J (A x) = A (J x))
    (t : ℝ) : (((t : ℂ) • A).fredholmDet₂).im = 0 :=
  im_fredholmDet₂_of_comm_antiunitary J hJ_conj fun x ↦ by
    rw [smul_apply, smul_apply, hJ_conj, hJ_comm, Complex.star_def, Complex.conj_ofReal]

/-- **Weierstrass primary factor bound.** For every `z : ℂ`,
`‖(1 - z) * Complex.exp z‖ ≤ Real.exp (‖z‖ ^ 2 / 2)`. -/
theorem norm_weierstrassFactorOne_le (z : ℂ) :
    ‖(1 - z) * Complex.exp z‖ ≤ Real.exp (‖z‖ ^ 2 / 2) := by
  have hsq : ‖(1 - z) * Complex.exp z‖ ^ 2 ≤ Real.exp (‖z‖ ^ 2 / 2) ^ 2 := by
    have hnorm_sq : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
        neg_mul_neg]; ring
    rw [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, hnorm_sq,
      show (2 : ℕ) * z.re = ‖z‖ ^ 2 - (‖z‖ ^ 2 - 2 * z.re) by push_cast; ring,
      show (2 : ℕ) * (‖z‖ ^ 2 / 2) = ‖z‖ ^ 2 by push_cast; ring]
    calc (1 - 2 * z.re + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2 - (‖z‖ ^ 2 - 2 * z.re))
        = (‖z‖ ^ 2 - 2 * z.re + 1) * Real.exp (‖z‖ ^ 2 - (‖z‖ ^ 2 - 2 * z.re)) := by ring
      _ ≤ Real.exp (‖z‖ ^ 2 - 2 * z.re) * Real.exp (‖z‖ ^ 2 - (‖z‖ ^ 2 - 2 * z.re)) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_nonneg _)
      _ = Real.exp (‖z‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).1 hsq

private lemma norm_fredholmDet₂_le_of_fd {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
    ‖F.fredholmDet₂‖ ≤ Real.exp (F.hilbertSchmidtNorm ^ 2 / 2) := by
  classical
  have hF_hs := isHilbertSchmidt_of_nuclearENorm_lt_top (nuc_lt_of_fd hF)
  let W := LinearMap.range F.toLinearMap
  let T_W : W →ₗ[ℂ] W := F.toLinearMap.restrict (p := W) fun x _ ↦ ⟨x, rfl⟩
  obtain ⟨b, hb_tri⟩ := exists_orthonormalBasis_isUpperTriangular T_W
  let M := LinearMap.toMatrix b.toBasis b.toBasis T_W
  have htri_prod : ((1 + M) * NormedSpace.exp (-M)).IsUpperTriangular :=
    (Matrix.BlockTriangular.add (fun _ _ h ↦ Matrix.one_apply_ne (ne_of_gt h)) hb_tri).mul
      (Matrix.BlockTriangular.exp hb_tri.neg)
  have hdet_prod : F.fredholmDet₂ = ∏ i, (1 + M i i) * Complex.exp (-M i i) := by
    rw [fredholmDet₂_of_isHilbertSchmidt hF_hs,
      fredholmDet_eq_det_restrict (range_regRemainderTwo_le (le_refl W)),
      ← LinearMap.det_toMatrix b.toBasis, matrix_one_add_regRemainderTwo_restrict (le_refl W) b,
      Matrix.det_of_isUpperTriangular htri_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [Matrix.add_apply, Matrix.one_apply_eq, exp_diag_of_isUpperTriangular hb_tri.neg i,
        Matrix.neg_apply]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have hMij : M i j = 0 := hb_tri hlt
        rw [show (1 + M) i j = 0 by
          rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hlt), hMij, add_zero], zero_mul]
      · rw [Matrix.BlockTriangular.exp hb_tri.neg hgt, mul_zero]
    · simp
  have hdiag_le : ∑ i, ‖M i i‖ ^ 2 ≤ F.hilbertSchmidtNorm ^ 2 := by
    let v : Fin (Module.finrank ℂ W) → H := fun i ↦ (b i : H)
    have hv_on : Orthonormal ℂ v := ⟨fun i ↦ b.orthonormal.1 i, fun i j hij ↦ b.orthonormal.2 hij⟩
    have hv_range : Orthonormal ℂ ((↑) : Set.range v → H) :=
      ⟨by rintro ⟨_, i, rfl⟩; exact hv_on.1 i, by
        rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne
        exact hv_on.2 fun hij ↦ hne (Subtype.ext (by rw [hij]))⟩
    obtain ⟨B, bH, hB_sub, hbH_coe⟩ := hv_range.exists_hilbertBasis_extension
    let emb : Fin (Module.finrank ℂ W) ↪ B :=
      ⟨fun i ↦ ⟨v i, hB_sub ⟨i, rfl⟩⟩, fun i j h ↦
        hv_on.linearIndependent.injective (congrArg (Subtype.val : B → H) h)⟩
    have hsum_le : ∑ i, ‖F (v i)‖ ^ 2 ≤ F.hilbertSchmidtNorm ^ 2 := by
      rw [← hF_hs.tsum_norm_sq_apply bH,
        show ∑ i, ‖F (v i)‖ ^ 2 = ∑ x ∈ Finset.univ.map emb, ‖F (bH x)‖ ^ 2 by
          rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hbi : bH (emb i) = v i := by rw [hbH_coe]; rfl
          rw [hbi]]
      exact (hF_hs.summable_norm_sq_apply bH).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hsum_le
    have hMii : M i i = ⟪v i, F (v i)⟫_ℂ := by
      simp only [M, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
        b.repr_apply_apply]; rfl
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((hMii ▸ norm_inner_le_norm (v i) (F (v i))).trans_eq (by rw [hv_on.1 i, one_mul])) 2
  rw [hdet_prod, norm_prod]
  calc ∏ i, ‖(1 + M i i) * Complex.exp (-M i i)‖
      ≤ ∏ i, Real.exp (‖M i i‖ ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
          simpa [sub_neg_eq_add, norm_neg] using norm_weierstrassFactorOne_le (-M i i)
    _ = Real.exp ((∑ i, ‖M i i‖ ^ 2) / 2) := by rw [← Real.exp_sum, Finset.sum_div]
    _ ≤ Real.exp (F.hilbertSchmidtNorm ^ 2 / 2) := Real.exp_le_exp.2 (by linarith)

/-- **Carleman's exponential growth bound for the regularized Fredholm determinant.** For every
Hilbert–Schmidt operator `A : H →L[ℂ] H`,
`‖A.fredholmDet₂‖ ≤ Real.exp (A.hilbertSchmidtNorm ^ 2 / 2)`. -/
theorem norm_fredholmDet₂_le_exp_half_sq {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    ‖A.fredholmDet₂‖ ≤ Real.exp (A.hilbertSchmidtNorm ^ 2 / 2) := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_hilbertSchmidt hA
  have hF_hs (n : ℕ) := isHilbertSchmidt_of_nuclearENorm_lt_top (nuc_lt_of_fd (hF_fd n))
  exact le_of_tendsto_of_tendsto
    (tendsto_fredholmDet₂_of_tendsto_hilbertSchmidt hA (Eventually.of_forall hF_hs) hF_lim).norm
    (Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_hilbertSchmidtNorm_of_sub hA (Eventually.of_forall hF_hs) hF_lim).pow 2).div_const
        2))
    (Eventually.of_forall fun n ↦ norm_fredholmDet₂_le_of_fd (hF_fd n))

/-- **Carleman growth bound along complex rays.** For every Hilbert–Schmidt operator
`A : H →L[ℂ] H` and `z : ℂ`,
`‖((-z) • A).fredholmDet₂‖ ≤ Real.exp (‖z‖ ^ 2 * A.hilbertSchmidtNorm ^ 2 / 2)`. -/
theorem norm_fredholmDet₂_neg_smul_le {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) (z : ℂ) :
    ‖((-z) • A).fredholmDet₂‖ ≤ Real.exp (‖z‖ ^ 2 * A.hilbertSchmidtNorm ^ 2 / 2) := by
  have h := norm_fredholmDet₂_le_exp_half_sq (hA.smul (-z))
  rwa [hilbertSchmidtNorm_smul, norm_neg, mul_pow] at h

end SymmetriesAndCarleman

/-! ### Infinite-dimensional `ℓ²(ℕ, ℂ)` witness -/

section Witness

private theorem harmonicInvNN_antitone : Antitone (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) :=
  fun _ _ h ↦ inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 h) 1)

/-- **Infinite-dimensional Hilbert–Schmidt non-trace-class witness on `ℓ²(ℕ, ℂ)`.**
The diagonal operator `A e_n = (n + 1)⁻¹ • e_n` on `ℓ²(ℕ, ℂ)` has infinite rank, is
Hilbert–Schmidt, is **not** trace-class (`A.nuclearENorm = ∞`), and satisfies `IsUnit (1 + A)`
and `A.fredholmDet₂ ≠ 0`. -/
theorem exists_infiniteRank_hilbertSchmidt_not_traceClass_fredholmDet₂_ne_zero :
    ∃ A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) ∧
      A.IsHilbertSchmidt ∧
      A.nuclearENorm = ∞ ∧
      IsUnit (1 + A) ∧
      A.fredholmDet₂ ≠ 0 := by
  let d := lp.ofAntitone ℂ harmonicInvNN_antitone
  let A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hb (n : ℕ) : b n = lp.single 2 n (1 : ℂ) := (b.repr_symm_single n).symm
  have hd (n : ℕ) : d n = ((n : ℂ) + 1)⁻¹ := by simp [d, lp.ofAntitone_apply]
  have hA_diag (n : ℕ) : A (b n) = ((n : ℂ) + 1)⁻¹ • b n := by
    rw [hb]; dsimp only [A]
    rw [lp.diagonalCLM_single, hd, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  have hA_hs : A.IsHilbertSchmidt := by
    rw [A.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b,
      A.hilbertSchmidtEnergy_ne_top_iff_summable b]
    have hshift : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) 1).2
        (Real.summable_one_div_nat_pow.2 (by norm_num))
    refine hshift.congr fun n ↦ ?_
    rw [hA_diag, norm_smul, b.orthonormal.1 n, mul_one, norm_inv,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast,
      one_div, inv_pow]
  have hA_not_tc : A.nuclearENorm = ∞ := by
    by_contra hne
    have hsum : Summable fun n : ℕ ↦ (A.singularValue n : ℝ) :=
      NNReal.summable_coe.2 (A.nuclearENorm_ne_top_iff_summable.1 hne)
    have hs' : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := hsum.congr fun n ↦ by
      rw [lp.singularValue_diagonalCLM_ofAntitone harmonicInvNN_antitone n]; push_cast; rw [one_div]
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).1 hs')
  have hinf_rank : ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) := fun _ ↦ by
    have hmem (n : ℕ) : b n ∈ LinearMap.range A.toLinearMap :=
      ⟨((n : ℂ) + 1) • b n, by
        rw [coe_coe, map_smul, hA_diag, smul_smul,
          mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), one_smul]⟩
    have hli : LinearIndependent ℂ (fun n : ℕ ↦ (⟨b n, hmem n⟩ : LinearMap.range A.toLinearMap)) :=
      LinearIndependent.of_comp (LinearMap.range A.toLinearMap).subtype
        b.orthonormal.linearIndependent
    exact not_finite_iff_infinite.2 inferInstance hli.finite
  have hunit : IsUnit (1 + A) := by
    by_contra hnot
    have hcomp : IsCompactOperator A :=
      A.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (hA_hs.hilbertSchmidtEnergy_ne_top b)
    have hnot_res : (-1 : ℂ) ∉ resolventSet ℂ A := fun hu ↦ hnot <| by
      have heq : 1 + A = -((algebraMap ℂ (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) (-1)) - A) := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        change x + A x = -((-1 : ℂ) • x - A x); simp [sub_eq_add_neg, add_comm]
      rw [heq]; exact (spectrum.mem_resolventSet_iff.1 hu).neg
    obtain ⟨w, hw_mem, hw_ne⟩ :=
      ((hcomp.hasEigenvalue_or_mem_resolventSet (by norm_num : (-1 : ℂ) ≠ 0)).resolve_right
        hnot_res).exists_hasEigenvector
    have hAw : A w = -w := by simpa [Module.End.mem_eigenspace_iff] using hw_mem
    have hcoord (n : ℕ) : w n = 0 := by
      have h1 := congrArg (fun f : ℓ^2(ℕ, ℂ) ↦ f n) hAw
      have hAw_n : (A w) n = d n * w n := by simp [A, lp.diagonalCLM_apply]
      rw [hAw_n, hd] at h1
      change ((n : ℂ) + 1)⁻¹ * w n = -w n at h1
      have hne : ((n : ℂ) + 1)⁻¹ + 1 ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        have hinv : (((n : ℂ) + 1)⁻¹).re = ((n : ℝ) + 1)⁻¹ := by
          rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_inv, Complex.ofReal_re]
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hinv] at hre
        linarith [inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      exact mul_left_cancel₀ hne (by linear_combination h1)
    exact hw_ne (lp.ext (funext hcoord))
  exact ⟨A, hinf_rank, hA_hs, hA_not_tc, hunit,
    (isUnit_one_add_iff_fredholmDet₂_ne_zero hA_hs).1 hunit⟩

end Witness

end ContinuousLinearMap
