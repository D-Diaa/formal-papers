module

public import PaperLib.Analysis.FredholmDeterminant.Regularized
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Entire Holomorphy, Plemelj–Smithies Expansion, and Cauchy Bounds for `fredholmDet₂`

This module develops the complex-analytic theory of the regularized (Hilbert–Carleman) Fredholm
determinant `ContinuousLinearMap.fredholmDet₂` on Hilbert–Schmidt operators `A : H →L[ℂ] H`:

1. Entire holomorphy of `z ↦ (z • A).fredholmDet₂` and `z ↦ ((-z) • A).fredholmDet₂` via
   uniform convergence of finite-rank approximations on compact subsets of $\mathbb{C}$.
2. The logarithmic derivative identity on the open disk `‖z‖ * ‖A‖ < 1`:
   `deriv (fun w ↦ ((-w) • A).fredholmDet₂) z` equals
   `((-z) • A).fredholmDet₂ * (-∑' p, (A ^ (p + 2)).operatorTrace * z ^ (p + 1))`.
3. The Plemelj–Smithies lower-Hessenberg determinant `ContinuousLinearMap.plemeljSmithiesDet`, its
   row/column recurrence `ContinuousLinearMap.plemeljSmithiesDet_recurrence`, and the entire
   Plemelj–Smithies Taylor series `ContinuousLinearMap.hasSum_fredholmDet₂_neg_smul`.
4. Carleman-Cauchy coefficient estimates `ContinuousLinearMap.norm_plemeljSmithiesDet_le` and
   explicit $m$-th derivative Taylor-tail bounds
   `ContinuousLinearMap.summable_iteratedDeriv_fredholmDet₂_tail_bound` and
   `ContinuousLinearMap.norm_iteratedDeriv_fredholmDet₂_sq_sub_sum_le`.

## Main declarations

- `ContinuousLinearMap.differentiable_fredholmDet₂_smul`,
  `ContinuousLinearMap.differentiable_fredholmDet₂_neg_smul`,
  `ContinuousLinearMap.deriv_fredholmDet₂_neg_smul`:
  entire holomorphy and logarithmic derivative identity.
- `ContinuousLinearMap.plemeljSmithiesDet`, `ContinuousLinearMap.plemeljSmithiesDet_def`,
  `ContinuousLinearMap.plemeljSmithiesDet_zero`, `ContinuousLinearMap.plemeljSmithiesDet_one`,
  `ContinuousLinearMap.plemeljSmithiesDet_recurrence`,
  `ContinuousLinearMap.hasSum_fredholmDet₂_neg_smul`:
  Plemelj–Smithies Hessenberg determinants, recurrence, and global Taylor expansion.
- `ContinuousLinearMap.norm_plemeljSmithiesDet_le`,
  `ContinuousLinearMap.summable_iteratedDeriv_fredholmDet₂_tail_bound`,
  `ContinuousLinearMap.norm_iteratedDeriv_fredholmDet₂_sq_sub_sum_le`:
  Cauchy coefficient bounds and $m$-th derivative Taylor-tail estimates.
-/

public section

open Filter Finset Topology
open scoped ENNReal NNReal Matrix

namespace ContinuousLinearMap

section HolomorphyAndPlemeljSmithies

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma nuc_lt_of_fd_ps {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) : F.nuclearENorm < ∞ := by
  rw [lt_top_iff_ne_top]
  refine F.nuclearENorm_ne_top_of_rank_le (k := Module.finrank ℂ (LinearMap.range F.toLinearMap)) ?_
  change Module.rank ℂ (LinearMap.range F.toLinearMap) ≤ _; rw [Module.finrank_eq_rank]

private lemma nuc_sub_lt_ps {A B : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (hB : B.nuclearENorm < ∞) : (A - B).nuclearENorm < ∞ := by
  rw [sub_eq_add_neg]
  exact (nuclearENorm_add_le A (-B)).trans_lt
    (ENNReal.add_lt_top.2 ⟨hA, by simpa [nuclearENorm_neg] using hB⟩)

omit [CompleteSpace H] in
private lemma nuc_comp_right_le_ps (A B : H →L[ℂ] H) :
    (A ∘L B).nuclearENorm ≤ A.nuclearENorm * ‖B‖ₑ := by
  have hid : ‖ContinuousLinearMap.id ℂ H‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le).trans_eq ENNReal.ofReal_one
  calc (A ∘L B).nuclearENorm = (ContinuousLinearMap.id ℂ H ∘L A ∘L B).nuclearENorm := rfl
    _ ≤ ‖ContinuousLinearMap.id ℂ H‖ₑ * A.nuclearENorm * ‖B‖ₑ := nuclearENorm_comp_comp_le _ A B
    _ ≤ 1 * A.nuclearENorm * ‖B‖ₑ := mul_le_mul' (mul_le_mul' hid le_rfl) le_rfl
    _ = A.nuclearENorm * ‖B‖ₑ := by rw [one_mul]

omit [CompleteSpace H] in
private lemma norm_pow_le_ps (A : H →L[ℂ] H) : ∀ n : ℕ, ‖A ^ n‖ ≤ ‖A‖ ^ n
  | 0 => by simpa [one_def] using ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le_ps A n) (norm_nonneg A))

private lemma mem_tc_ps {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

private lemma hs_of_nuc_lt_ps {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) : A.IsHilbertSchmidt := by
  obtain ⟨S₁, S₂, hS₁, -, hfac, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass (mem_tc_ps hA)
  exact hfac ▸ hS₁.comp_left (adjoint S₂)

private lemma norm_le_hs_ps {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    ‖A‖ ≤ A.hilbertSchmidtNorm :=
  A.norm_le_hilbertSchmidtNorm (exists_hilbertBasis ℂ H).choose_spec.choose hA

private lemma hs_add_le_ps {A B : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) (_ : B.IsHilbertSchmidt) :
    (A + B).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm + B.hilbertSchmidtNorm :=
  hilbertSchmidtNorm_add_le A B (exists_hilbertBasis ℂ H).choose_spec.choose hA

private lemma nuclearENorm_pow_add_two_le {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) (n : ℕ) :
    (A ^ (n + 2)).nuclearENorm ≤ ENNReal.ofReal (A.hilbertSchmidtNorm ^ 2 * ‖A‖ ^ n) := by
  rw [show A ^ (n + 2) = (A ^ 2) ∘L (A ^ n) by rw [add_comm, pow_add]; rfl]
  refine (nuc_comp_right_le_ps (A ^ 2) (A ^ n)).trans ?_
  have h1 : (A ^ 2).nuclearENorm ≤ ENNReal.ofReal (A.hilbertSchmidtNorm ^ 2) := by
    simpa [sq, mul_def] using hA.nuclearENorm_comp_le_ofReal hA
  have h2 : ‖A ^ n‖ₑ ≤ ENNReal.ofReal (‖A‖ ^ n) := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_pow_le_ps A n)
  exact (mul_le_mul' h1 h2).trans_eq (ENNReal.ofReal_mul (sq_nonneg _)).symm

private lemma norm_operatorTrace_pow_le {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) (n : ℕ) :
    ‖(A ^ (n + 2)).operatorTrace‖ ≤ A.hilbertSchmidtNorm ^ 2 * ‖A‖ ^ n :=
  (norm_operatorTrace_le_nuclearENorm (mem_tc_ps
    ((nuclearENorm_pow_add_two_le hA n).trans_lt ENNReal.ofReal_lt_top))).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (nuclearENorm_pow_add_two_le hA n)).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))

private lemma hasSum_of_traceClass_carrier {term : ℕ → H →L[ℂ] H}
    (htc : ∀ p, term p ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    {g : ℕ → ℝ} (hg : Summable g) (hle : ∀ p, (term p).nuclearENorm.toReal ≤ g p) :
    Summable term ∧ (∑' p, term p).operatorTrace = ∑' p, (term p).operatorTrace := by
  let X := ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier
  let seq : ℕ → X := fun p ↦ ⟨term p, htc p⟩
  have hsum_X : Summable seq := .of_norm_bounded hg fun p ↦ by
    rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact hle p
  let inclMap : X →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun T ↦ T.toContinuousLinearMap, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let incl : X →L[ℂ] (H →L[ℂ] H) := LinearMap.mkContinuous inclMap 1 fun T ↦ by
    rw [one_mul, TauCeti.OperatorGauge.Carrier.norm_def,
      TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorIdealFamily.gauge_traceClass]
    have hlt : T.toContinuousLinearMap.nuclearENorm < ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using T.mem_finiteSubmodule
    have h1 := ENNReal.toReal_mono hlt.ne (enorm_le_nuclearENorm T.toContinuousLinearMap)
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
  have hL := hsum_X.hasSum.mapL incl
  have htr := hsum_X.hasSum.mapL (TauCeti.traceClassTraceCLM ℂ H)
  refine ⟨hL.summable, ?_⟩
  have heq_sum : (∑' p, term p) = (∑' p, seq p).toContinuousLinearMap := hL.tsum_eq
  rw [heq_sum, ← TauCeti.traceClassTraceCLM_apply, ← htr.tsum_eq]
  exact tsum_congr fun p ↦ TauCeti.traceClassTraceCLM_apply (seq p)

/-- **Entire holomorphy of `z ↦ (z • A).fredholmDet₂`.** For every Hilbert–Schmidt operator
`A : H →L[ℂ] H`, the function `z ↦ (z • A).fredholmDet₂` is entire on `ℂ`. -/
theorem differentiable_fredholmDet₂_smul {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    Differentiable ℂ (fun z : ℂ ↦ (z • A).fredholmDet₂) := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_hilbertSchmidt hA
  have hF_hs (n : ℕ) := hs_of_nuc_lt_ps (nuc_lt_of_fd_ps (hF_fd n))
  have hFn_diff (n : ℕ) : Differentiable ℂ (fun z : ℂ ↦ ((-z) • F n).fredholmDet₂) := by
    have := hF_fd n; let W := LinearMap.range (F n).toLinearMap; let b := Module.finBasis ℂ W
    let T₁ : W →ₗ[ℂ] W := (F n).toLinearMap.restrict (p := W) fun x _ ↦ ⟨x, rfl⟩
    let M := LinearMap.toMatrix b b T₁
    have heq (z : ℂ) : ((-z) • F n).fredholmDet₂ =
        (1 + (-z) • M).det * Complex.exp (z * LinearMap.trace ℂ W T₁) := by
      have hw : LinearMap.range ((-z) • F n).toLinearMap ≤ W := by
        rintro _ ⟨x, rfl⟩; exact W.smul_mem (-z) ⟨x, rfl⟩
      rw [fredholmDet₂_eq_det_restrict_mul_exp_neg_trace hw, ← LinearMap.det_toMatrix b]
      have h1 : ((1 + (-z) • F n).toLinearMap.restrict (p := W) fun x hx ↦ by
          simpa using W.add_mem hx (hw ⟨x, rfl⟩)) = 1 + (-z) • T₁ := by ext ⟨x, hx⟩; rfl
      have h2 : (((-z) • F n).toLinearMap.restrict (p := W) fun x _ ↦ hw ⟨x, rfl⟩) =
          (-z) • T₁ := by ext ⟨x, hx⟩; rfl
      rw [h1, h2, map_add, LinearMap.toMatrix_one, map_smul, map_smul, smul_eq_mul, neg_mul,
        neg_neg]
    rw [funext heq]
    have hdet : Differentiable ℂ (fun z : ℂ ↦ (1 + (-z) • M).det) := by
      have hd (z : ℂ) : (1 + (-z) • M).det = ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ W)),
          (Equiv.Perm.sign σ : ℂ) * ∏ i, ((1 : Matrix _ _ ℂ) (σ i) i + (-z) * M (σ i) i) := by
        rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul]; rfl
      rw [funext hd]
      exact Differentiable.fun_sum fun _ _ ↦ Differentiable.const_mul
        (Differentiable.fun_finsetProd fun _ _ ↦
          (differentiable_const _).add (differentiable_id.neg.mul_const _)) _
    exact hdet.mul ((differentiable_id.mul_const _).cexp)
  have hloc : TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ ((-z) • F n).fredholmDet₂)
      (fun z : ℂ ↦ ((-z) • A).fredholmDet₂) atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    exact fun K _ hK ↦ tendstoUniformlyOn_fredholmDet₂_neg_smul_of_tendsto_hilbertSchmidt
      hA (Eventually.of_forall hF_hs) hF_lim hK
  have hneg : Differentiable ℂ (fun z : ℂ ↦ ((-z) • A).fredholmDet₂) :=
    differentiableOn_univ.1 <| hloc.differentiableOn
      (Eventually.of_forall fun n ↦ (hFn_diff n).differentiableOn) isOpen_univ
  have hcomp : Differentiable ℂ (fun z : ℂ ↦ ((-(-z)) • A).fredholmDet₂) :=
    hneg.comp differentiable_neg
  simpa only [neg_neg] using hcomp

/-- **Entire holomorphy of `z ↦ ((-z) • A).fredholmDet₂`.** For every Hilbert–Schmidt operator
`A : H →L[ℂ] H`, `z ↦ ((-z) • A).fredholmDet₂` is entire on `ℂ`. -/
theorem differentiable_fredholmDet₂_neg_smul {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    Differentiable ℂ (fun z : ℂ ↦ ((-z) • A).fredholmDet₂) :=
  (differentiable_fredholmDet₂_smul hA).comp differentiable_neg

private lemma deriv_fredholmDet₂_neg_smul_of_fd {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) {z : ℂ} (hz : ‖z‖ * ‖F‖ < 1) :
    deriv (fun w : ℂ ↦ ((-w) • F).fredholmDet₂) z =
      ((-z) • F).fredholmDet₂ * (-∑' p : ℕ, (F ^ (p + 2)).operatorTrace * z ^ (p + 1)) := by
  have hF_tc : F.nuclearENorm < ∞ := nuc_lt_of_fd_ps hF
  have hzF_lt : ‖z • F‖ < 1 := by rwa [norm_smul]
  have hfun : (fun w : ℂ ↦ ((-w) • F).fredholmDet₂) =
      (fun w : ℂ ↦ ((-w) • F).fredholmDet) * (fun w : ℂ ↦ Complex.exp (w * F.operatorTrace)) := by
    ext w; rw [Pi.mul_apply, fredholmDet₂_eq_fredholmDet_mul_exp_neg_trace (by
      rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hF_tc),
      operatorTrace_smul, neg_mul, neg_neg]
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hzF_lt
  have hjac := hasDerivAt_fredholmDet_of_tendsto_nuclearENorm
    (A := fun w : ℂ ↦ (-w) • F) (A' := -F) (z₀ := z)
    (by rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hF_tc)
    (by rw [nuclearENorm_neg]; exact hF_tc)
    (Eventually.of_forall fun w ↦ by
      rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hF_tc)
    (tendsto_const_nhds.congr' <| eventually_nhdsWithin_iff.2 <| Eventually.of_forall
      fun w (hw : w ≠ 0) ↦ by
        have hq : w⁻¹ • ((-(z + w)) • F - (-z) • F) - (-F) = 0 := by
          rw [← sub_smul, show -(z + w) - -z = -w by ring, smul_smul, mul_neg,
            inv_mul_cancel₀ hw, neg_one_smul, sub_self]
        change (0 : ℝ) = (w⁻¹ • ((-(z + w)) • F - (-z) • F) - (-F)).nuclearENorm.toReal
        rw [hq]; simp)
    (u := u) (by rw [hu, sub_eq_add_neg, neg_smul])
  have hexp_d : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * F.operatorTrace))
      (Complex.exp (z * F.operatorTrace) * F.operatorTrace) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).mul_const F.operatorTrace).cexp
  rw [hfun, (hjac.mul hexp_d).deriv]
  have hu_inv : (u.inv : H →L[ℂ] H) = ∑' p : ℕ, (z • F) ^ p := by
    have h1 : (u : H →L[ℂ] H) * ∑' p : ℕ, (z • F) ^ p = 1 := hu ▸ mul_neg_geom_series (z • F) hzF_lt
    calc (u.inv : H →L[ℂ] H) = u.inv * ((u : H →L[ℂ] H) * ∑' p : ℕ, (z • F) ^ p) := by
          rw [h1, mul_one]
      _ = ∑' p : ℕ, (z • F) ^ p := by rw [← mul_assoc, u.inv_val, one_mul]
  have hpow_le (p : ℕ) :
      (F ^ (p + 1)).nuclearENorm ≤ F.nuclearENorm * ENNReal.ofReal (‖F‖ ^ p) := by
    rw [pow_succ']
    refine (nuc_comp_right_le_ps F (F ^ p)).trans (mul_le_mul' le_rfl ?_)
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_pow_le_ps F p)
  have hpow_to (p : ℕ) : (F ^ (p + 1)).nuclearENorm.toReal ≤ F.nuclearENorm.toReal * ‖F‖ ^ p :=
    (ENNReal.toReal_mono (ENNReal.mul_ne_top hF_tc.ne ENNReal.ofReal_ne_top) (hpow_le p)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])
  obtain ⟨_, htr_series⟩ := hasSum_of_traceClass_carrier (term := fun p ↦ z ^ p • F ^ (p + 1))
    (fun p ↦ mem_tc_ps (by
      rw [nuclearENorm_smul]
      exact ENNReal.mul_lt_top eNorm_lt_top
        ((hpow_le p).trans_lt (ENNReal.mul_lt_top hF_tc ENNReal.ofReal_lt_top))))
    ((summable_geometric_of_lt_one (by positivity) hz).mul_left F.nuclearENorm.toReal) fun p ↦ by
      rw [nuclearENorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
        ENNReal.toReal_ofReal (norm_nonneg _), norm_pow]
      calc ‖z‖ ^ p * (F ^ (p + 1)).nuclearENorm.toReal
          ≤ ‖z‖ ^ p * (F.nuclearENorm.toReal * ‖F‖ ^ p) :=
            mul_le_mul_of_nonneg_left (hpow_to p) (by positivity)
        _ = F.nuclearENorm.toReal * (‖z‖ * ‖F‖) ^ p := by rw [mul_pow]; ring
  have hop_eq : u.inv ∘L F = ∑' p : ℕ, z ^ p • F ^ (p + 1) := by
    change (u.inv : H →L[ℂ] H) * F = _; rw [hu_inv]
    exact (((summable_geometric_of_norm_lt_one hzF_lt).hasSum.mul_right F).congr_fun fun p ↦ by
      change z ^ p • F ^ (p + 1) = (z • F) ^ p * F
      rw [smul_pow, smul_mul_assoc, pow_succ]).tsum_eq.symm
  have htr_uF : (u.inv ∘L (-F)).operatorTrace = -∑' p : ℕ, (F ^ (p + 1)).operatorTrace * z ^ p := by
    rw [ContinuousLinearMap.comp_neg, operatorTrace_neg, hop_eq, htr_series]
    congr 1; refine tsum_congr fun p ↦ ?_; rw [operatorTrace_smul, mul_comm]
  have hsm_p : Summable fun p : ℕ ↦ (F ^ (p + 1)).operatorTrace * z ^ p :=
    .of_norm_bounded (g := fun p ↦ F.nuclearENorm.toReal * (‖z‖ * ‖F‖) ^ p)
      ((summable_geometric_of_lt_one (by positivity) hz).mul_left _) fun p ↦ by
        rw [norm_mul, norm_pow, mul_pow]
        have htr_le : ‖(F ^ (p + 1)).operatorTrace‖ ≤ F.nuclearENorm.toReal * ‖F‖ ^ p :=
          (norm_operatorTrace_le_nuclearENorm (mem_tc_ps
            ((hpow_le p).trans_lt (ENNReal.mul_lt_top hF_tc ENNReal.ofReal_lt_top)))).trans
            (hpow_to p)
        calc ‖(F ^ (p + 1)).operatorTrace‖ * ‖z‖ ^ p
            ≤ (F.nuclearENorm.toReal * ‖F‖ ^ p) * ‖z‖ ^ p :=
              mul_le_mul_of_nonneg_right htr_le (by positivity)
          _ = F.nuclearENorm.toReal * (‖z‖ ^ p * ‖F‖ ^ p) := by ring
  rw [htr_uF, hsm_p.tsum_eq_zero_add,
    fredholmDet₂_eq_fredholmDet_mul_exp_neg_trace (by
      rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hF_tc),
    operatorTrace_smul, neg_mul, neg_neg]
  simp only [zero_add, pow_one, pow_zero, mul_one]; ring

/-- **Logarithmic derivative of `z ↦ ((-z) • A).fredholmDet₂` on the disk `‖z‖ * ‖A‖ < 1`.**
For every Hilbert–Schmidt operator `A : H →L[ℂ] H` and `z : ℂ` with `‖z‖ * ‖A‖ < 1`,
`deriv (fun w ↦ ((-w) • A).fredholmDet₂) z` equals
`((-z) • A).fredholmDet₂ * (-∑' p, (A ^ (p + 2)).operatorTrace * z ^ (p + 1))`. -/
theorem deriv_fredholmDet₂_neg_smul {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) {z : ℂ}
    (hz : ‖z‖ * ‖A‖ < 1) :
    deriv (fun w : ℂ ↦ ((-w) • A).fredholmDet₂) z =
      ((-z) • A).fredholmDet₂ * (-∑' p : ℕ, (A ^ (p + 2)).operatorTrace * z ^ (p + 1)) := by
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_hilbertSchmidt hA
  have hF_hs (n : ℕ) := hs_of_nuc_lt_ps (nuc_lt_of_fd_ps (hF_fd n))
  have hloc : TendstoLocallyUniformlyOn (fun (n : ℕ) (w : ℂ) ↦ ((-w) • F n).fredholmDet₂)
      (fun w : ℂ ↦ ((-w) • A).fredholmDet₂) atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    exact fun K _ hK ↦ tendstoUniformlyOn_fredholmDet₂_neg_smul_of_tendsto_hilbertSchmidt
      hA (Eventually.of_forall hF_hs) hF_lim hK
  have hderiv_lim := (hloc.deriv (Eventually.of_forall fun n ↦
    (differentiable_fredholmDet₂_neg_smul (hF_hs n)).differentiableOn) isOpen_univ).tendsto_at
    (Set.mem_univ z)
  let δ : ℝ := (1 - ‖z‖ * ‖A‖) / (2 * (‖z‖ + 1))
  have hδ : 0 < δ := div_pos (sub_pos.2 hz) (by positivity)
  have hFn_norm_ev : ∀ᶠ n in atTop, ‖F n‖ ≤ ‖A‖ + δ := by
    have hF_op : Tendsto (fun n ↦ ‖F n - A‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_le_hs_ps ((hF_hs n).sub hA)) hF_lim
    filter_upwards [hF_op.eventually (gt_mem_nhds hδ)] with n hn
    linarith [show ‖F n‖ ≤ ‖F n - A‖ + ‖A‖ by simpa using norm_add_le (F n - A) A]
  have hq_lt : ‖z‖ * (‖A‖ + δ) < 1 := by
    have h1 : ‖z‖ * δ ≤ (1 - ‖z‖ * ‖A‖) / 2 := by
      dsimp only [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg z, sub_pos.2 hz]
    linarith
  have hsum_lim : Tendsto (fun n ↦ ∑' p : ℕ, ((F n) ^ (p + 2)).operatorTrace * z ^ (p + 1))
      atTop (𝓝 (∑' p : ℕ, (A ^ (p + 2)).operatorTrace * z ^ (p + 1))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let M := ‖A‖ + δ; have hM0 : 0 ≤ M := by positivity
    have hA0 : 0 ≤ A.hilbertSchmidtNorm := hilbertSchmidtNorm_nonneg A
    let K := A.hilbertSchmidtNorm + 1; have hK0 : 0 ≤ K := by positivity
    have hmaj_sum : Summable fun p : ℕ ↦ ((p + 2 : ℕ) : ℝ) * (‖z‖ * M) ^ p := by
      have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ ‖z‖ * M) hq_lt
      have hlin : Summable fun p : ℕ ↦ (p : ℝ) * (‖z‖ * M) ^ p := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 1
          (by rwa [Real.norm_of_nonneg (by positivity)] : ‖‖z‖ * M‖ < 1)
      exact (hlin.add (hgeom.mul_left 2)).congr fun p ↦ by push_cast; ring
    let C := ‖z‖ * K * (∑' p : ℕ, ((p + 2 : ℕ) : ℝ) * (‖z‖ * M) ^ p)
    refine squeeze_zero_norm' (a := fun n ↦ (F n - A).hilbertSchmidtNorm * C) ?_
      (by simpa using hF_lim.mul_const C)
    filter_upwards [hFn_norm_ev, hF_lim.eventually (gt_mem_nhds zero_lt_one)] with n hFn_norm hFn_s
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hFn_hs_le : (F n).hilbertSchmidtNorm ≤ K := by
      linarith [show (F n).hilbertSchmidtNorm ≤
        (F n - A).hilbertSchmidtNorm + A.hilbertSchmidtNorm by
        simpa using hs_add_le_ps ((hF_hs n).sub hA) hA]
    have hsm_of (T : H →L[ℂ] H) (hT : T.IsHilbertSchmidt) (hTn : ‖T‖ ≤ M) :
        Summable fun p : ℕ ↦ (T ^ (p + 2)).operatorTrace * z ^ (p + 1) :=
      .of_norm_bounded (g := fun p ↦ (T.hilbertSchmidtNorm ^ 2 * ‖z‖) * (‖z‖ * M) ^ p)
        ((summable_geometric_of_lt_one (by positivity) hq_lt).mul_left _) fun p ↦ by
          rw [norm_mul, norm_pow, pow_succ' ‖z‖ p, mul_pow]
          calc ‖(T ^ (p + 2)).operatorTrace‖ * (‖z‖ * ‖z‖ ^ p)
              ≤ (T.hilbertSchmidtNorm ^ 2 * ‖T‖ ^ p) * (‖z‖ * ‖z‖ ^ p) :=
                mul_le_mul_of_nonneg_right (norm_operatorTrace_pow_le hT p) (by positivity)
            _ ≤ (T.hilbertSchmidtNorm ^ 2 * M ^ p) * (‖z‖ * ‖z‖ ^ p) := by gcongr
            _ = T.hilbertSchmidtNorm ^ 2 * ‖z‖ * (‖z‖ ^ p * M ^ p) := by ring
    rw [← (hsm_of (F n) (hF_hs n) hFn_norm).tsum_sub (hsm_of A hA (by dsimp [M]; linarith))]
    have hterm_le (p : ℕ) :
        ‖((F n) ^ (p + 2)).operatorTrace * z ^ (p + 1) -
            (A ^ (p + 2)).operatorTrace * z ^ (p + 1)‖ ≤
          ((F n - A).hilbertSchmidtNorm * ‖z‖ * K) * (((p + 2 : ℕ) : ℝ) * (‖z‖ * M) ^ p) := by
      rw [← sub_mul, norm_mul, norm_pow, pow_succ' ‖z‖ p, mul_pow]
      have hsub_tr : ((F n) ^ (p + 2)).operatorTrace - (A ^ (p + 2)).operatorTrace =
          ((F n) ^ (p + 2) - A ^ (p + 2)).operatorTrace := by
        have h1 := (nuclearENorm_pow_add_two_le (hF_hs n) p).trans_lt ENNReal.ofReal_lt_top
        have h2 := (nuclearENorm_pow_add_two_le hA p).trans_lt ENNReal.ofReal_lt_top
        have hadd := operatorTrace_add_of_mem_traceClass
          (mem_tc_ps (nuc_sub_lt_ps h1 h2)) (mem_tc_ps h2)
        rw [sub_add_cancel] at hadd; linear_combination hadd
      rw [hsub_tr]
      have hpow_le := nuclearENorm_pow_sub_pow_le (hF_hs n) hA p
      have h0M : 0 ≤ max ‖F n‖ ‖A‖ := le_trans (norm_nonneg _) (le_max_left _ _)
      have h0K : 0 ≤ max (F n).hilbertSchmidtNorm A.hilbertSchmidtNorm :=
        le_trans (hilbertSchmidtNorm_nonneg _) (le_max_left _ _)
      have h0d : 0 ≤ (F n - A).hilbertSchmidtNorm := hilbertSchmidtNorm_nonneg _
      have htr_b : ‖((F n) ^ (p + 2) - A ^ (p + 2)).operatorTrace‖ ≤
          ((p + 2 : ℕ) : ℝ) * M ^ p * K * (F n - A).hilbertSchmidtNorm := by
        refine ((norm_operatorTrace_le_nuclearENorm
          (mem_tc_ps (hpow_le.trans_lt ENNReal.ofReal_lt_top))).trans
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow_le).trans_eq
            (ENNReal.toReal_ofReal (by positivity)))).trans ?_
        have hmaxM : max ‖F n‖ ‖A‖ ≤ M := max_le hFn_norm (by dsimp [M]; linarith)
        have hmaxK : max (F n).hilbertSchmidtNorm A.hilbertSchmidtNorm ≤ K :=
          max_le hFn_hs_le (by dsimp [K]; linarith)
        gcongr
      calc ‖((F n) ^ (p + 2) - A ^ (p + 2)).operatorTrace‖ * (‖z‖ * ‖z‖ ^ p)
          ≤ (((p + 2 : ℕ) : ℝ) * M ^ p * K * (F n - A).hilbertSchmidtNorm) * (‖z‖ * ‖z‖ ^ p) :=
            mul_le_mul_of_nonneg_right htr_b (by positivity)
        _ = (F n - A).hilbertSchmidtNorm * ‖z‖ * K * (((p + 2 : ℕ) : ℝ) * (‖z‖ ^ p * M ^ p)) := by
            ring
    have hnorm_sm : Summable fun p : ℕ ↦
        ‖((F n) ^ (p + 2)).operatorTrace * z ^ (p + 1) -
          (A ^ (p + 2)).operatorTrace * z ^ (p + 1)‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hmaj_sum.mul_left _)
    refine (norm_tsum_le_tsum_norm hnorm_sm).trans <|
      (hnorm_sm.tsum_le_tsum hterm_le (hmaj_sum.mul_left _)).trans_eq ?_
    rw [tsum_mul_left]; dsimp only [C]; ring
  refine tendsto_nhds_unique hderiv_lim <| ((hloc.tendsto_at (Set.mem_univ z)).mul
    hsum_lim.neg).congr' ?_
  filter_upwards [hFn_norm_ev] with n hFn_norm
  exact (deriv_fredholmDet₂_neg_smul_of_fd (hF_fd n)
    ((mul_le_mul_of_nonneg_left hFn_norm (norm_nonneg z)).trans_lt hq_lt)).symm

/-- **Plemelj–Smithies Hessenberg determinant** `plemeljSmithiesDet σ j` associated with a trace
sequence `σ : ℕ → ℂ` (where `σ p = tr(A^p)` for `p ≥ 2`). It satisfies `0 ↦ 1`, `1 ↦ 0`, and for
`j ≥ 2` equals the determinant of the `j × j` lower-Hessenberg matrix with superdiagonal
`j - 1, j - 2, …, 1`, zero main diagonal, and strictly lower-triangular entries `σ (r - c + 1)`. -/
noncomputable def plemeljSmithiesDet (σ : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | j + 2 =>
      (Matrix.of fun r c : Fin (j + 2) ↦
        if (c : ℕ) = (r : ℕ) + 1 then ((j + 1 - (r : ℕ) : ℕ) : ℂ)
        else if (c : ℕ) < (r : ℕ) then σ ((r : ℕ) - (c : ℕ) + 1)
        else 0).det

/-- Definitional unfolding of `plemeljSmithiesDet` at `j = 0`. -/
@[simp, grind =] theorem plemeljSmithiesDet_zero (σ : ℕ → ℂ) : plemeljSmithiesDet σ 0 = 1 := (rfl)

/-- Definitional unfolding of `plemeljSmithiesDet` at `j = 1`. -/
@[simp, grind =] theorem plemeljSmithiesDet_one (σ : ℕ → ℂ) : plemeljSmithiesDet σ 1 = 0 := (rfl)

/-- Definitional unfolding of `plemeljSmithiesDet` for `j ≥ 2`. -/
theorem plemeljSmithiesDet_def (σ : ℕ → ℂ) (j : ℕ) :
    plemeljSmithiesDet σ (j + 2) =
      (Matrix.of fun r c : Fin (j + 2) ↦
        if (c : ℕ) = (r : ℕ) + 1 then ((j + 1 - (r : ℕ) : ℕ) : ℂ)
        else if (c : ℕ) < (r : ℕ) then σ ((r : ℕ) - (c : ℕ) + 1)
        else 0).det := (rfl)

private noncomputable def psMatrix (σ : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c : Fin n ↦
    if (c : ℕ) = (r : ℕ) + 1 then ((n - 1 - (r : ℕ) : ℕ) : ℂ)
    else if (c : ℕ) < (r : ℕ) then σ ((r : ℕ) - (c : ℕ) + 1)
    else 0

private lemma plemeljSmithiesDet_eq_det_psMatrix (σ : ℕ → ℂ) :
    ∀ n : ℕ, plemeljSmithiesDet σ n = (psMatrix σ n).det
  | 0 => by simp [psMatrix]
  | 1 => by rw [plemeljSmithiesDet_one, Matrix.det_unique]; simp [psMatrix]
  | j + 2 => by rw [plemeljSmithiesDet_def, psMatrix]; rfl

private lemma det_psMatrix_submatrix_succ_eq (σ : ℕ → ℂ) (n : ℕ) (i : Fin (n + 1)) :
    ((psMatrix σ (n + 1)).submatrix i.succAbove Fin.succ).det =
      (∏ k ∈ Finset.range (i : ℕ), ((n - k : ℕ) : ℂ)) * plemeljSmithiesDet σ (n - (i : ℕ)) := by
  let M : Matrix (Fin n) (Fin n) ℂ := (psMatrix σ (n + 1)).submatrix i.succAbove Fin.succ
  let p : Fin n → Prop := fun x ↦ (x : ℕ) < (i : ℕ)
  have hzero (a b : Fin n) (ha : (a : ℕ) < (i : ℕ)) (hab : (a : ℕ) < (b : ℕ)) : M a b = 0 := by
    have hrow : (i.succAbove a : ℕ) = (a : ℕ) :=
      congrArg Fin.val (Fin.succAbove_of_castSucc_lt i a (Fin.lt_def.2 ha))
    change psMatrix σ (n + 1) (i.succAbove a) b.succ = 0
    simp only [psMatrix, Matrix.of_apply, hrow, Fin.val_succ]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [M.twoBlockTriangular_det' p fun a ha b hb ↦ hzero a b ha (lt_of_lt_of_le ha (not_lt.1 hb))]
  congr 1
  · rw [Matrix.det_of_isLowerTriangular _ fun a b hab ↦ hzero a.1 b.1 a.2 hab]
    let e : {x : Fin n // p x} ≃ Fin (i : ℕ) :=
      { toFun x := ⟨x.1.1, x.2⟩,
        invFun k := ⟨⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ i.2)⟩, k.2⟩,
        left_inv _ := rfl, right_inv _ := rfl }
    rw [← Equiv.prod_comp e.symm (fun x : {x : Fin n // p x} ↦ M.toSquareBlockProp p x x),
      ← Fin.prod_univ_eq_prod_range (fun k ↦ ((n - k : ℕ) : ℂ))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hki : (k : ℕ) < (i : ℕ) := k.2
    have hkn : (k : ℕ) < n := lt_of_lt_of_le hki (Nat.le_of_lt_succ i.2)
    have hrow : (i.succAbove ⟨(k : ℕ), hkn⟩ : ℕ) = (k : ℕ) :=
      congrArg Fin.val (Fin.succAbove_of_castSucc_lt i ⟨(k : ℕ), hkn⟩ (Fin.lt_def.2 hki))
    change psMatrix σ (n + 1) (i.succAbove ⟨(k : ℕ), hkn⟩) (⟨(k : ℕ), hkn⟩ : Fin n).succ =
      ((n - (k : ℕ) : ℕ) : ℂ)
    simp only [psMatrix, Matrix.of_apply, hrow, Fin.val_succ, ↓reduceIte, Nat.add_sub_cancel]
  · rw [plemeljSmithiesDet_eq_det_psMatrix]
    let e : {x : Fin n // ¬ p x} ≃ Fin (n - (i : ℕ)) :=
      { toFun x := ⟨x.1.1 - (i : ℕ), by have := not_lt.1 x.2; omega⟩,
        invFun k := ⟨⟨k.1 + (i : ℕ), by omega⟩, by simp [p]⟩,
        left_inv x := Subtype.ext (Fin.ext (by
          change (x.1.1 - (i : ℕ)) + (i : ℕ) = x.1.1; have := not_lt.1 x.2; omega)),
        right_inv k := Fin.ext (by change (k.1 + (i : ℕ)) - (i : ℕ) = k.1; omega) }
    rw [← Matrix.det_reindex_self e]; congr 1; ext r c
    have hle_i : i ≤ (e.symm r).1.castSucc := Fin.le_def.2 (by change (i : ℕ) ≤ r.1 + i.1; omega)
    have hrow : (i.succAbove (e.symm r).1 : ℕ) = (r : ℕ) + (i : ℕ) + 1 :=
      congrArg Fin.val (Fin.succAbove_of_le_castSucc i (e.symm r).1 hle_i)
    have hcol : ((e.symm c).1.succ : ℕ) = (c : ℕ) + (i : ℕ) + 1 := rfl
    change psMatrix σ (n + 1) (i.succAbove (e.symm r).1) (e.symm c).1.succ =
      psMatrix σ (n - (i : ℕ)) r c
    simp only [psMatrix, Matrix.of_apply, hrow, hcol]
    have h1 : ((c : ℕ) + (i : ℕ) + 1 = (r : ℕ) + (i : ℕ) + 1 + 1) ↔ ((c : ℕ) = (r : ℕ) + 1) := by
      omega
    have h2 : ((c : ℕ) + (i : ℕ) + 1 < (r : ℕ) + (i : ℕ) + 1) ↔ ((c : ℕ) < (r : ℕ)) := by omega
    by_cases hc1 : (c : ℕ) = (r : ℕ) + 1
    · rw [ite_eq_left (h1.2 hc1), ite_eq_left hc1]
      rw [show n + 1 - 1 - ((r : ℕ) + (i : ℕ) + 1) = n - (i : ℕ) - 1 - (r : ℕ) by omega]
    · rw [ite_eq_right (mt h1.1 hc1), ite_eq_right hc1]
      by_cases hc2 : (c : ℕ) < (r : ℕ)
      · rw [ite_eq_left (h2.2 hc2), ite_eq_left hc2]; congr 1; omega
      · rw [ite_eq_right (mt h2.1 hc2), ite_eq_right hc2]

/-- **Plemelj–Smithies Hessenberg recurrence.** Let `c j := (-1)^j * plemeljSmithiesDet σ j / j!`.
Then for every `j ≥ 2`, `j * c j = -∑ p ∈ Finset.Icc 2 j, σ p * c (j - p)`. -/
theorem plemeljSmithiesDet_recurrence (σ : ℕ → ℂ) {j : ℕ} (hj : 2 ≤ j) :
    (j : ℂ) * ((-1 : ℂ) ^ j * plemeljSmithiesDet σ j / (j.factorial : ℂ)) =
      -∑ p ∈ Finset.Icc 2 j,
        σ p * ((-1 : ℂ) ^ (j - p) * plemeljSmithiesDet σ (j - p) / ((j - p).factorial : ℂ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [plemeljSmithiesDet_eq_det_psMatrix, Matrix.det_succ_column_zero]
  have hprod_fac (i : ℕ) (hi : i ≤ m) :
      (∏ k ∈ Finset.range i, ((m - k : ℕ) : ℂ)) * ((m - i).factorial : ℂ) = (m.factorial : ℂ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.prod_range_succ, mul_assoc]
      have hfac : ((m - i : ℕ) : ℂ) * ((m - (i + 1)).factorial : ℂ) = ((m - i).factorial : ℂ) := by
        have hstep : m - i = (m - (i + 1)) + 1 := by omega
        exact_mod_cast (by rw [hstep, Nat.factorial_succ] :
          (m - i) * (m - (i + 1)).factorial = (m - i).factorial)
      rw [hfac]; exact ih (Nat.le_of_succ_le hi)
  have hcol0 (i : Fin (m + 1)) :
      psMatrix σ (m + 1) i 0 = if 1 ≤ (i : ℕ) then σ ((i : ℕ) + 1) else 0 := by
    change (if (0 : ℕ) = (i : ℕ) + 1 then ((m + 1 - 1 - (i : ℕ) : ℕ) : ℂ)
      else if (0 : ℕ) < (i : ℕ) then σ ((i : ℕ) - 0 + 1) else 0) = _
    rw [ite_eq_right (Nat.succ_ne_zero (i : ℕ)).symm]
    by_cases hi : 1 ≤ (i : ℕ)
    · rw [ite_eq_left (by omega : 0 < (i : ℕ)), ite_eq_left hi, Nat.sub_zero]
    · rw [ite_eq_right (by omega : ¬ 0 < (i : ℕ)), ite_eq_right hi]
  have hfac_m1 : (((m + 1).factorial : ℂ)) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  have hmf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hlhs : ((m + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ (m + 1) * (∑ i : Fin (m + 1),
      (-1 : ℂ) ^ (i : ℕ) * psMatrix σ (m + 1) i 0 *
        ((psMatrix σ (m + 1)).submatrix i.succAbove Fin.succ).det) /
      ((m + 1).factorial : ℂ)) =
      ∑ i : Fin (m + 1), (-1 : ℂ) ^ (m + 1 + (i : ℕ)) * psMatrix σ (m + 1) i 0 *
        ((∏ k ∈ Finset.range (i : ℕ), ((m - k : ℕ) : ℂ)) *
          plemeljSmithiesDet σ (m - (i : ℕ))) / (m.factorial : ℂ) := by
    rw [hfac_m1, mul_div_assoc', mul_div_mul_left _ _ hm1_ne, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [det_psMatrix_submatrix_succ_eq, pow_add]; ring
  rw [hlhs, Fin.sum_univ_succ, hcol0 0]
  have h0term : (-1 : ℂ) ^ (m + 1 + (0 : Fin (m + 1)).1) *
      (if 1 ≤ (0 : Fin (m + 1)).1 then σ ((0 : Fin (m + 1)).1 + 1) else 0) *
      ((∏ k ∈ Finset.range (0 : Fin (m + 1)).1, ((m - k : ℕ) : ℂ)) *
        plemeljSmithiesDet σ (m - (0 : Fin (m + 1)).1)) / (m.factorial : ℂ) = 0 := by simp
  rw [h0term, zero_add, ← Finset.sum_neg_distrib]
  have hfin_eq : (∑ i : Fin m, (-1 : ℂ) ^ (m + 1 + (i.succ : ℕ)) * psMatrix σ (m + 1) i.succ 0 *
      ((∏ k ∈ Finset.range (i.succ : ℕ), ((m - k : ℕ) : ℂ)) *
        plemeljSmithiesDet σ (m - (i.succ : ℕ))) / (m.factorial : ℂ)) =
      ∑ k ∈ Finset.range m, (-1 : ℂ) ^ (m + 1 + (k + 1)) * σ (k + 2) *
        ((∏ r ∈ Finset.range (k + 1), ((m - r : ℕ) : ℂ)) *
          plemeljSmithiesDet σ (m - (k + 1))) / (m.factorial : ℂ) := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcol0 i.succ, Fin.val_succ, ite_eq_left (by omega : 1 ≤ (i : ℕ) + 1)]
  rw [hfin_eq]
  refine Finset.sum_bij (fun k _ ↦ k + 2)
    (fun k hk ↦ Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun p hp ↦ ⟨p - 2, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hp; omega),
      by have := Finset.mem_Icc.1 hp; omega⟩)
    fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.1 hk
  have hfk_ne : ((m - (k + 1)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℂ) ^ (m + 1 + (k + 1)) = -((-1 : ℂ) ^ (m - (k + 1))) := by
    rw [show m + 1 + (k + 1) = (m - (k + 1)) + 1 + 2 * (k + 1) by omega,
      pow_add, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one, pow_one]
    ring
  rw [show m + 1 - (k + 2) = m - (k + 1) by omega, hsign]
  field_simp [hmf_ne, hfk_ne]; rw [← hprod_fac (k + 1) (by omega)]; ring

private lemma iteratedDeriv_fredholmDet₂_neg_smul_zero {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    ∀ j : ℕ, iteratedDeriv j (fun w : ℂ ↦ ((-w) • A).fredholmDet₂) 0 =
      (-1 : ℂ) ^ j * plemeljSmithiesDet (fun p ↦ (A ^ p).operatorTrace) j := by
  let f : ℂ → ℂ := fun w ↦ ((-w) • A).fredholmDet₂
  let σ : ℕ → ℂ := fun p ↦ (A ^ p).operatorTrace
  let c : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ j * plemeljSmithiesDet σ j / (j.factorial : ℂ)
  have hf_diff : Differentiable ℂ f := differentiable_fredholmDet₂_neg_smul hA
  let g : ℂ → ℂ := fun w ↦ -∑' p : ℕ, σ (p + 2) * w ^ (p + 1)
  have hr_pos : 0 < (‖A‖ + 1)⁻¹ := by positivity
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 0 else -σ (k + 1)
  let p_g : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hpg_rad : ENNReal.ofReal (‖A‖ + 1)⁻¹ ≤ p_g.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p_g (A.hilbertSchmidtNorm ^ 2 * (‖A‖ + 1))
      fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    rcases k with _ | k
    · simp only [a, ↓reduceIte, norm_zero, pow_zero, mul_one]; positivity
    · simp only [a, Nat.succ_ne_zero, ↓reduceIte, norm_neg]
      rw [Real.coe_toNNReal _ hr_pos.le]
      have h1 : (‖A‖ / (‖A‖ + 1)) ^ k ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      have hinv : (‖A‖ + 1)⁻¹ ≤ ‖A‖ + 1 :=
        (inv_le_one_of_one_le₀ (by linarith [norm_nonneg A])).trans (by linarith [norm_nonneg A])
      calc ‖σ (k + 2)‖ * ((‖A‖ + 1)⁻¹) ^ (k + 1)
          ≤ (A.hilbertSchmidtNorm ^ 2 * ‖A‖ ^ k) * ((‖A‖ + 1)⁻¹) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (norm_operatorTrace_pow_le hA k) (by positivity)
        _ = A.hilbertSchmidtNorm ^ 2 * (‖A‖ + 1)⁻¹ * (‖A‖ / (‖A‖ + 1)) ^ k := by
            rw [pow_succ', div_eq_mul_inv, mul_pow]; ring
        _ ≤ A.hilbertSchmidtNorm ^ 2 * (‖A‖ + 1)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ A.hilbertSchmidtNorm ^ 2 * (‖A‖ + 1) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
  have hpg_ball : HasFPowerSeriesOnBall g p_g 0 (ENNReal.ofReal (‖A‖ + 1)⁻¹) :=
    { r_le := hpg_rad, r_pos := ENNReal.ofReal_pos.2 hr_pos,
      hasSum := fun {w} hw ↦ by
        have hw' : ‖w‖ < (‖A‖ + 1)⁻¹ := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hw
          exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).1 hw
        have hw_lt : ‖w‖ * ‖A‖ < 1 :=
          (mul_le_mul_of_nonneg_right hw'.le (norm_nonneg A)).trans_lt
            ((inv_mul_lt_iff₀ (by positivity)).2 (by linarith))
        have hsm : Summable fun p : ℕ ↦ σ (p + 2) * w ^ (p + 1) :=
          .of_norm_bounded (g := fun p ↦ (A.hilbertSchmidtNorm ^ 2 * ‖w‖) * (‖w‖ * ‖A‖) ^ p)
            ((summable_geometric_of_lt_one (by positivity) hw_lt).mul_left _) fun p ↦ by
              rw [norm_mul, norm_pow, pow_succ', mul_pow]
              calc ‖σ (p + 2)‖ * (‖w‖ * ‖w‖ ^ p)
                  ≤ (A.hilbertSchmidtNorm ^ 2 * ‖A‖ ^ p) * (‖w‖ * ‖w‖ ^ p) :=
                    mul_le_mul_of_nonneg_right (norm_operatorTrace_pow_le hA p) (by positivity)
                _ = A.hilbertSchmidtNorm ^ 2 * ‖w‖ * (‖w‖ ^ p * ‖A‖ ^ p) := by ring
        have h1 : HasSum (fun k ↦ a k * w ^ k) (g w) := by
          rw [← hasSum_nat_add_iff' 1 (f := fun k ↦ a k * w ^ k)]
          simpa [g, a, Finset.sum_range_succ, neg_mul] using hsm.hasSum.neg
        simpa [p_g, FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm] using h1 }
  have hg_deriv (k : ℕ) : iteratedDeriv k g 0 = (k.factorial : ℂ) * a k := by
    have hfs := hpg_ball.factorial_smul 1 (n := k)
    simpa [p_g, FormalMultilinearSeries.apply_eq_prod_smul_coeff, ← iteratedDeriv_eq_iteratedFDeriv]
      using hfs.symm
  have hderiv_eq : deriv f =ᶠ[𝓝 (0 : ℂ)] fun w ↦ f w * g w := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with w hw
    have hw' : ‖w‖ < (‖A‖ + 1)⁻¹ := by simpa [Metric.mem_ball] using hw
    have hw_lt : ‖w‖ * ‖A‖ < 1 :=
      (mul_le_mul_of_nonneg_right hw'.le (norm_nonneg A)).trans_lt
        ((inv_mul_lt_iff₀ (by positivity)).2 (by linarith))
    exact deriv_fredholmDet₂_neg_smul hA hw_lt
  have hcoeff : ∀ j : ℕ, iteratedDeriv j f 0 / (j.factorial : ℂ) = c j := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j
      · simp [c, f]
      · rcases j with _ | j
        · change iteratedDeriv 1 f 0 / (Nat.factorial 1 : ℂ) = c 1
          rw [iteratedDeriv_one, hderiv_eq.self_of_nhds]; simp [c, g]
        · have hiter_eq := hderiv_eq.iteratedDeriv_eq (j + 1)
          rw [← iteratedDeriv_succ'] at hiter_eq
          have hleib := iteratedDeriv_fun_mul (n := j + 1)
            (hf_diff.contDiff.contDiffAt) hpg_ball.analyticAt.contDiffAt
          rw [← hiter_eq] at hleib
          have hj_ne : ((j + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          have hfac_ne (k : ℕ) : (k.factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
          have hrec_lhs :
              ((j + 2 : ℕ) : ℂ) * (iteratedDeriv (j + 2) f 0 / ((j + 2).factorial : ℂ)) =
              -∑ p ∈ Finset.Icc 2 (j + 2), σ p * c (j + 2 - p) := by
            have hfac2 : ((j + 2).factorial : ℂ) = ((j + 2 : ℕ) : ℂ) * ((j + 1).factorial : ℂ) := by
              rw [Nat.factorial_succ]; push_cast; ring
            rw [hfac2, mul_div_assoc', mul_div_mul_left _ _ hj_ne, hleib, Finset.sum_div,
              Finset.sum_range_succ, Nat.sub_self, hg_deriv 0]
            simp only [a, ↓reduceIte, mul_zero, zero_div, add_zero]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun i _ ↦ j + 2 - i)
              (fun i hi ↦ Finset.mem_Icc.2 ⟨by have := Finset.mem_range.1 hi; omega, by omega⟩)
              (fun i₁ hi₁ i₂ hi₂ h ↦ by
                have := Finset.mem_range.1 hi₁; have := Finset.mem_range.1 hi₂; omega)
              (fun p hp ↦ ⟨j + 2 - p, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hp; omega),
                by have := Finset.mem_Icc.1 hp; omega⟩)
              fun i hi ↦ ?_
            have hi_lt : i < j + 1 := Finset.mem_range.1 hi
            rw [hg_deriv (j + 1 - i), show j + 2 - (j + 2 - i) = i by omega, ← ih i (by omega)]
            simp only [a, ite_eq_right (by omega : j + 1 - i ≠ 0),
              show j + 1 - i + 1 = j + 2 - i by omega]
            have hch : (((j + 1).choose i : ℕ) : ℂ) *
                ((i.factorial : ℂ) * ((j + 1 - i).factorial : ℂ)) = ((j + 1).factorial : ℂ) := by
              rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_lt.le
            field_simp [hfac_ne (j + 1), hfac_ne i, hfac_ne (j + 1 - i)]; rw [← hch]; ring
          exact mul_left_cancel₀ hj_ne
            (hrec_lhs.trans (plemeljSmithiesDet_recurrence σ (j := j + 2) (by omega)).symm)
  intro j
  have hjne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have hj := hcoeff j; dsimp only [c] at hj; field_simp [hjne] at hj; exact hj

/-- **Plemelj–Smithies Taylor series for the regularized Fredholm determinant.** For every
Hilbert–Schmidt operator `A : H →L[ℂ] H` and `z : ℂ`, `((-z) • A).fredholmDet₂` is the sum of
`plemeljSmithiesDet (fun p ↦ (A ^ p).operatorTrace) j * ((-z) ^ j / (j.factorial : ℂ))`. -/
theorem hasSum_fredholmDet₂_neg_smul {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) (z : ℂ) :
    HasSum (fun j : ℕ ↦ plemeljSmithiesDet (fun p ↦ (A ^ p).operatorTrace) j *
        ((-z) ^ j / (j.factorial : ℂ))) (((-z) • A).fredholmDet₂) := by
  let f : ℂ → ℂ := fun w ↦ ((-w) • A).fredholmDet₂
  have hfp := (differentiable_fredholmDet₂_neg_smul hA).hasFPowerSeriesOnBall (0 : ℂ)
    (R := (1 : ℝ≥0)) zero_lt_one
  have hf_coeff (j : ℕ) :
      (cauchyPowerSeries f 0 (1 : ℝ≥0)).coeff j = iteratedDeriv j f 0 / (j.factorial : ℂ) := by
    have hfs := hfp.factorial_smul 1 (n := j)
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, one_pow, one_mul,
      ← iteratedDeriv_eq_iteratedFDeriv] at hfs
    have hjne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    field_simp [hjne]; linear_combination hfs
  have hsum := hfp.hasSum (y := z) (by simp)
  rw [zero_add] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  change plemeljSmithiesDet (fun p ↦ (A ^ p).operatorTrace) j *
      ((-z) ^ j / (j.factorial : ℂ)) =
    z ^ j * (cauchyPowerSeries f 0 (1 : ℝ≥0)).coeff j
  rw [hf_coeff j, iteratedDeriv_fredholmDet₂_neg_smul_zero hA j, neg_pow]; ring

/-- **Cauchy coefficient estimate for the Plemelj–Smithies determinants.** For every
Hilbert–Schmidt operator `A : H →L[ℂ] H` and `j ≥ 1`, `‖plemeljSmithiesDet σ j‖` is bounded by
`A.hilbertSchmidtNorm ^ j * Real.exp ((j : ℝ) / 2) * (j.factorial : ℝ) / (j : ℝ) ^ ((j : ℝ) / 2)`
where `σ p = (A ^ p).operatorTrace`. -/
theorem norm_plemeljSmithiesDet_le {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) {j : ℕ}
    (hj : 1 ≤ j) :
    ‖plemeljSmithiesDet (fun p ↦ (A ^ p).operatorTrace) j‖ ≤
      A.hilbertSchmidtNorm ^ j * Real.exp ((j : ℝ) / 2) * (j.factorial : ℝ) /
        (j : ℝ) ^ ((j : ℝ) / 2) := by
  let f : ℂ → ℂ := fun w ↦ ((-w) • A).fredholmDet₂
  have hf_diff : Differentiable ℂ f := differentiable_fredholmDet₂_neg_smul hA
  have hnorm_eq :
      ‖plemeljSmithiesDet (fun p ↦ (A ^ p).operatorTrace) j‖ = ‖iteratedDeriv j f 0‖ := by
    rw [iteratedDeriv_fredholmDet₂_neg_smul_zero hA j, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
  rw [hnorm_eq]
  by_cases hA0 : A.hilbertSchmidtNorm = 0
  · have hAeq : A = 0 := norm_eq_zero.1 (le_antisymm (hA0 ▸ norm_le_hs_ps hA) (norm_nonneg A))
    subst hAeq
    rw [show f = fun _ ↦ (1 : ℂ) by ext w; simp [f], iteratedDeriv_const,
      ite_eq_right (by omega : j ≠ 0), norm_zero]; positivity
  · have hA_pos : 0 < A.hilbertSchmidtNorm :=
      lt_of_le_of_ne (hilbertSchmidtNorm_nonneg A) (Ne.symm hA0)
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (by omega)
    let R : ℝ := Real.sqrt (j : ℝ) / A.hilbertSchmidtNorm
    have hR_pos : 0 < R := div_pos (Real.sqrt_pos.2 hj_pos) hA_pos
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR_pos
      hf_diff.diffContOnCl (c := 0) (C := Real.exp ((j : ℝ) / 2)) fun w hw ↦ by
        have hwn : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
        refine (norm_fredholmDet₂_neg_smul_le hA w).trans (Real.exp_le_exp.2 ?_)
        rw [hwn]; dsimp only [R]
        rw [div_pow, Real.sq_sqrt hj_pos.le, div_mul_cancel₀ _ (pow_ne_zero 2 hA_pos.ne')]
    refine hcauchy.trans_eq ?_
    have hR_pow : R ^ j = (j : ℝ) ^ ((j : ℝ) / 2) / A.hilbertSchmidtNorm ^ j := by
      rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le]
      congr 2; ring
    rw [hR_pow, div_div_eq_mul_div]; ring

/-- **Summability of the explicit $m$-th derivative Plemelj–Smithies tail majorant.** For all
`n m : ℕ`, `B ≥ 0`, and `r : ℝ`, the series of $m$-th derivatives of the Cauchy tail majorants
converges. -/
theorem summable_iteratedDeriv_fredholmDet₂_tail_bound {B : ℝ} (hB : 0 ≤ B) (n m : ℕ) (r : ℝ) :
    Summable fun j : ℕ ↦
      iteratedDeriv m
        (fun t : ℝ ↦ (Real.sqrt (Real.exp 1) * B * t ^ 2 /
          Real.sqrt ((j + n + 1 : ℕ) : ℝ)) ^ (j + n + 1)) r := by
  have heq (j : ℕ) :
      iteratedDeriv m (fun t : ℝ ↦ (Real.sqrt (Real.exp 1) * B * t ^ 2 /
          Real.sqrt ((j + n + 1 : ℕ) : ℝ)) ^ (j + n + 1)) r =
      (Real.sqrt (Real.exp 1) * B / Real.sqrt ((j + n + 1 : ℕ) : ℝ)) ^ (j + n + 1) *
        (((2 * (j + n + 1)).descFactorial m : ℕ) : ℝ) * r ^ (2 * (j + n + 1) - m) := by
    have hfun : (fun t : ℝ ↦ (Real.sqrt (Real.exp 1) * B * t ^ 2 /
        Real.sqrt ((j + n + 1 : ℕ) : ℝ)) ^ (j + n + 1)) =
        fun t : ℝ ↦ (Real.sqrt (Real.exp 1) * B /
          Real.sqrt ((j + n + 1 : ℕ) : ℝ)) ^ (j + n + 1) * t ^ (2 * (j + n + 1)) := by
      ext t; rw [mul_div_right_comm, mul_pow, ← pow_mul]
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]; ring
  simp_rw [heq]
  let K : ℝ := Real.sqrt (Real.exp 1) * B * max 1 |r| ^ 2
  have hK0 : 0 ≤ K := by positivity
  let N : ℕ := max (m + 1) (Nat.ceil ((8 * (K + 1)) ^ 2))
  refine (summable_nat_add_iff N).1 ?_
  have hbase : Summable fun k : ℕ ↦
      ((2 * (k + N + n + 1 : ℕ) : ℝ) ^ m) * (1 / 2 : ℝ) ^ (k + N + n + 1) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one m (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have h2 : Summable fun M : ℕ ↦ ((2 * (M : ℝ)) ^ m) * (1 / 2 : ℝ) ^ M :=
      (h1.mul_left ((2 : ℝ) ^ m)).congr fun M ↦ by rw [mul_pow, mul_assoc]
    exact h2.comp_injective fun a b h ↦ by omega
  refine .of_norm_bounded hbase fun k ↦ ?_
  let M : ℕ := k + N + n + 1; have hM_ge : N ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  have hdesc : ((2 * M).descFactorial m : ℝ) ≤ (2 * (M : ℝ)) ^ m := by
    exact_mod_cast Nat.descFactorial_le_pow (2 * M) m
  have hr_pow : |r| ^ (2 * M - m) ≤ (max 1 |r|) ^ (2 * M) :=
    (pow_le_pow_left₀ (abs_nonneg r) (le_max_right 1 |r|) _).trans
      (pow_le_pow_right₀ (le_max_left 1 |r|) (by omega))
  have hsqrt_big : 8 * (K + 1) ≤ Real.sqrt (M : ℝ) := by
    have h1 : (8 * (K + 1)) ^ 2 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hM_ge))
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hratio : K / Real.sqrt (M : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hM_pos) two_pos]; linarith
  change ‖(Real.sqrt (Real.exp 1) * B / Real.sqrt (M : ℝ)) ^ M *
      (((2 * M).descFactorial m : ℕ) : ℝ) * r ^ (2 * M - m)‖ ≤
    (2 * (M : ℝ)) ^ m * (1 / 2 : ℝ) ^ M
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  calc (Real.sqrt (Real.exp 1) * B / Real.sqrt (M : ℝ)) ^ M * ((2 * M).descFactorial m : ℝ) *
        |r| ^ (2 * M - m)
      ≤ (Real.sqrt (Real.exp 1) * B / Real.sqrt (M : ℝ)) ^ M * (2 * (M : ℝ)) ^ m *
          (max 1 |r|) ^ (2 * M) := by gcongr
    _ = (2 * (M : ℝ)) ^ m * (K / Real.sqrt (M : ℝ)) ^ M := by
        dsimp only [K]; rw [pow_mul, mul_div_right_comm, mul_pow]; ring
    _ ≤ (2 * (M : ℝ)) ^ m * (1 / 2 : ℝ) ^ M := by gcongr

/-- **$m$-th derivative Taylor-tail bound for `w ↦ ((-(w ^ 2)) • A).fredholmDet₂`.** For every
Hilbert–Schmidt operator `A : H →L[ℂ] H`, `B ≥ A.hilbertSchmidtNorm` (`0 ≤ B`), `n m : ℕ`, and
`α : ℂ`, the $m$-th derivative error between `w ↦ ((-(w ^ 2)) • A).fredholmDet₂` and its degree-`n`
Plemelj–Smithies polynomial truncation at `α` is bounded by the summed $m$-th derivatives of the
Cauchy majorants evaluated at `‖α‖`. -/
theorem norm_iteratedDeriv_fredholmDet₂_sq_sub_sum_le {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : A.hilbertSchmidtNorm ≤ B) (n m : ℕ) (α : ℂ) :
    ‖iteratedDeriv m (fun w : ℂ ↦ ((-(w ^ 2)) • A).fredholmDet₂) α -
        iteratedDeriv m (fun w : ℂ ↦ ∑ j ∈ Finset.range (n + 1),
          plemeljSmithiesDet (fun p ↦ (A ^ p).operatorTrace) j *
            ((-(w ^ 2)) ^ j / (j.factorial : ℂ))) α‖ ≤
      ∑' j : ℕ, iteratedDeriv m
        (fun r : ℝ ↦ (Real.sqrt (Real.exp 1) * B * r ^ 2 /
          Real.sqrt ((j + n + 1 : ℕ) : ℝ)) ^ (j + n + 1)) ‖α‖ := by
  let σ : ℕ → ℂ := fun p ↦ (A ^ p).operatorTrace
  let termC : ℕ → ℂ → ℂ := fun k w ↦ plemeljSmithiesDet σ k * ((-(w ^ 2)) ^ k / (k.factorial : ℂ))
  let F : ℂ → ℂ := fun w ↦ ((-(w ^ 2)) • A).fredholmDet₂
  let P : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range (n + 1), termC k w
  have hck_diff (k : ℕ) : Differentiable ℂ (termC k) :=
    (differentiable_const _).mul (((differentiable_id.pow 2).neg.pow k).div_const _)
  have hck_iter_diff (r k : ℕ) : Differentiable ℂ (iteratedDeriv r (termC k)) :=
    (hck_diff k).contDiff.differentiable_iteratedDeriv r (WithTop.coe_lt_top _)
  have hterm_bound (r k : ℕ) (hk : 1 ≤ k) (w : ℂ) :
      ‖iteratedDeriv r (termC k) w‖ ≤
        iteratedDeriv r
          (fun t : ℝ ↦ (Real.sqrt (Real.exp 1) * B * t ^ 2 /
            Real.sqrt ((k : ℕ) : ℝ)) ^ k) ‖w‖ := by
    have hcoeff : ‖plemeljSmithiesDet σ k‖ / (k.factorial : ℝ) ≤
        (Real.sqrt (Real.exp 1) * B / Real.sqrt (k : ℝ)) ^ k := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
      rw [div_le_iff₀ hfac_pos]
      refine (norm_plemeljSmithiesDet_le hA hk).trans ?_
      have hsq_exp : Real.sqrt (Real.exp 1) ^ k = Real.exp ((k : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_nonneg 1),
          ← Real.exp_mul, one_mul, show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring]
      have hsq_k : Real.sqrt (k : ℝ) ^ k = (k : ℝ) ^ ((k : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le,
          show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring]
      rw [div_pow, mul_pow, hsq_exp, hsq_k, mul_comm (Real.exp _), div_mul_eq_mul_div]
      have hBk : A.hilbertSchmidtNorm ^ k ≤ B ^ k :=
        pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg A) hB k
      have hnum_le : A.hilbertSchmidtNorm ^ k * Real.exp ((k : ℝ) / 2) * (k.factorial : ℝ) ≤
          B ^ k * Real.exp ((k : ℝ) / 2) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBk (Real.exp_nonneg _)) hfac_pos.le
      exact div_le_div_of_nonneg_right hnum_le (Real.rpow_pos_of_pos hk_pos _).le
    have hfunC : termC k = fun w : ℂ ↦
        (plemeljSmithiesDet σ k * (-1 : ℂ) ^ k / (k.factorial : ℂ)) * w ^ (2 * k) := by
      ext w; dsimp only [termC]; rw [neg_pow, ← pow_mul]; ring
    have hfunR : (fun t : ℝ ↦ (Real.sqrt (Real.exp 1) * B * t ^ 2 / Real.sqrt (k : ℝ)) ^ k) =
        fun t : ℝ ↦ (Real.sqrt (Real.exp 1) * B / Real.sqrt (k : ℝ)) ^ k * t ^ (2 * k) := by
      ext t; rw [mul_div_right_comm, mul_pow, ← pow_mul]
    rw [hfunC, hfunR, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_pow, iteratedDeriv_pow, norm_mul, norm_mul, norm_div, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hiter_sum (r N : ℕ) (w : ℂ) :
      iteratedDeriv r (fun z ↦ ∑ k ∈ Finset.range N, termC k z) w =
        ∑ k ∈ Finset.range N, iteratedDeriv r (termC k) w := by
    induction r generalizing w with
    | zero => simp
    | succ r ih =>
      rw [iteratedDeriv_succ, show iteratedDeriv r (fun z ↦ ∑ k ∈ Finset.range N, termC k z) =
        fun z ↦ ∑ k ∈ Finset.range N, iteratedDeriv r (termC k) z from funext ih,
        deriv_fun_sum fun k _ ↦ hck_iter_diff r k w]
      simp_rw [iteratedDeriv_succ]
  have hloc_seq : ∀ r : ℕ, TendstoLocallyUniformlyOn
      (fun N w ↦ ∑ k ∈ Finset.range N, iteratedDeriv r (termC k) w)
      (iteratedDeriv r F) atTop Set.univ := by
    intro r; induction r with
    | zero =>
      simp_rw [iteratedDeriv_zero]
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
      intro K _ hK; obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let R₀ := max R 0
      let maj : ℕ → ℝ := fun k ↦ if k = 0 then 0 else
        (Real.sqrt (Real.exp 1) * B * R₀ ^ 2 / Real.sqrt (k : ℝ)) ^ k
      have hmaj_sm : Summable maj := by
        rw [← summable_nat_add_iff 1]
        simpa [maj, iteratedDeriv_zero] using
          summable_iteratedDeriv_fredholmDet₂_tail_bound hB0 0 0 R₀
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hmaj_sm.hasSum.tendsto_sum_nat) ε hε
      filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN w hw
      have hwn : ‖w‖ ≤ R₀ :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw : ‖w‖ ≤ R).trans
          (le_max_left _ _)
      have htail_sum : HasSum (fun j : ℕ ↦ termC (j + N) w)
          (F w - ∑ k ∈ Finset.range N, termC k w) :=
        (hasSum_nat_add_iff' N (f := fun k ↦ termC k w)).2 (hasSum_fredholmDet₂_neg_smul hA (w ^ 2))
      have hterm_le (j : ℕ) : ‖termC (j + N) w‖ ≤ maj (j + N) := by
        have h1 := hterm_bound 0 (j + N) (by omega) w
        simp only [iteratedDeriv_zero, maj, ite_eq_right (by omega : j + N ≠ 0)] at h1 ⊢
        exact h1.trans (pow_le_pow_left₀ (by positivity) (by gcongr) _)
      have hnorm_sm : Summable fun j : ℕ ↦ ‖termC (j + N) w‖ :=
        .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le ((summable_nat_add_iff N).2 hmaj_sm)
      rw [dist_eq_norm, ← htail_sum.tsum_eq]
      calc ‖∑' j : ℕ, termC (j + N) w‖
          ≤ ∑' j : ℕ, ‖termC (j + N) w‖ := norm_tsum_le_tsum_norm hnorm_sm
        _ ≤ ∑' j : ℕ, maj (j + N) :=
            hnorm_sm.tsum_le_tsum hterm_le ((summable_nat_add_iff N).2 hmaj_sm)
        _ = (∑' k, maj k) - ∑ k ∈ Finset.range N, maj k :=
            ((hasSum_nat_add_iff' N).2 hmaj_sm.hasSum).tsum_eq
        _ < ε := by
            have := hN₀ N ((le_max_left N₀ 1).trans hN); rw [Real.dist_eq, abs_lt] at this; linarith
    | succ r ih =>
      have hdiff_s (N : ℕ) : DifferentiableOn ℂ
          (fun w ↦ ∑ k ∈ Finset.range N, iteratedDeriv r (termC k) w) Set.univ :=
        (Differentiable.fun_sum fun k _ ↦ hck_iter_diff r k).differentiableOn
      have hstep : TendstoLocallyUniformlyOn
          (fun N w ↦ ∑ k ∈ Finset.range N, iteratedDeriv (r + 1) (termC k) w)
          (deriv (iteratedDeriv r F)) atTop Set.univ := by
        refine (ih.deriv (Eventually.of_forall hdiff_s) isOpen_univ).congr fun N w _ ↦ ?_
        change deriv (fun z ↦ ∑ k ∈ Finset.range N, iteratedDeriv r (termC k) z) w = _
        rw [deriv_fun_sum fun k _ ↦ hck_iter_diff r k w]; simp_rw [iteratedDeriv_succ]
      exact hstep.congr_right fun w _ ↦ (congrFun (iteratedDeriv_succ (n := r) (f := F)) w).symm
  have hnorm_sum : Summable fun j : ℕ ↦ ‖iteratedDeriv m (termC (j + n + 1)) α‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ hterm_bound m (j + n + 1) (by omega) α)
      (summable_iteratedDeriv_fredholmDet₂_tail_bound hB0 n m ‖α‖)
  have hsum_all : HasSum (fun k : ℕ ↦ iteratedDeriv m (termC k) α) (iteratedDeriv m F α) :=
    (hasSum_iff_tendsto_nat_of_summable_norm
      ((summable_nat_add_iff (n + 1)).1 (by simpa [add_assoc] using hnorm_sum))).2
      ((hloc_seq m).tendsto_at (Set.mem_univ α))
  have hdiff_iter : HasSum (fun j : ℕ ↦ iteratedDeriv m (termC (j + n + 1)) α)
      (iteratedDeriv m F α - iteratedDeriv m P α) := by
    rw [show iteratedDeriv m P α = ∑ k ∈ Finset.range (n + 1), iteratedDeriv m (termC k) α from
      hiter_sum m (n + 1) α]
    simpa [add_assoc] using (hasSum_nat_add_iff' (n + 1)
      (f := fun k ↦ iteratedDeriv m (termC k) α)).2 hsum_all
  rw [← hdiff_iter.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    (hnorm_sum.tsum_le_tsum (fun j ↦ hterm_bound m (j + n + 1) (by omega) α)
      (summable_iteratedDeriv_fredholmDet₂_tail_bound hB0 n m ‖α‖))

end HolomorphyAndPlemeljSmithies

end ContinuousLinearMap
