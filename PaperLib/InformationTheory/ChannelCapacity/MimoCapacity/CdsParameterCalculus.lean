module

public import PaperLib.InformationTheory.MimoCapacity.DeterministicEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.CdsStability
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Parameter Continuity and Exact Differentiation for Weichselberger CDS Equivalents

Establishes Jacobi differentiation of `Matrix.posLogDet`, local Lipschitz stability of the CDS
fixed point along `s ↦ (s : ℂ) • Q k` for general transmit eigenbases `UT`, and exact
`s`-parameter continuity on `[0, ∞)` and differentiation on `(0, ∞)` for
`InformationTheory.cdsJointDE`, under standard Lean axioms.

## Main results

* `PaperLib.InformationTheory.hasDerivAt_cdsJointDE_smul`,
  `PaperLib.InformationTheory.continuousOn_cdsJointDE_smul` (`\label{thm:mimo-cds-smul-deriv}`).

## References

* R. Couillet, M. Debbah, and J. W. Silverstein, *A deterministic equivalent for the analysis of
  correlated MIMO multiple access channels*, IEEE Trans. Inf. Theory 57(6) (2011), 3493–3514.
* A.-A. Lu, X. Gao, and C. Xiao, *Free deterministic equivalents for the analysis of MIMO multiple
  access channel for arbitrary antenna configurations*, IEEE Trans. Inf. Theory 62(8) (2016),
  4604–4629.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology InformationTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace PaperLib.InformationTheory

/-! ### 1. Private Loewner and square-root helpers -/

private lemma inv_real_smul_posDef {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : P.PosDef) {c : ℝ} (hc : 0 < c) : ((c : ℂ) • P)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • P⁻¹ := by
  have : Invertible (c : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.2 hc.ne')
  rw [Matrix.inv_smul P (c : ℂ) ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit),
    invOf_eq_inv, Complex.ofReal_inv]

private lemma quad_le_of_le {L : ℕ} {A B : Matrix (Fin L) (Fin L) ℂ}
    (h : A ≤ B) (v : Fin L → ℂ) : (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  have hq := (Matrix.le_iff.1 h).re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ ((B - A) *ᵥ v)).re at hq
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hq; linarith

private lemma quad_inv_le_of_le {L : ℕ} {R₁ R₂ : Matrix (Fin L) (Fin L) ℂ}
    (hR₁ : R₁.PosSemidef) (hR₁₂ : (R₂ - R₁).PosSemidef) (v : Fin L → ℂ) :
    (star v ⬝ᵥ ((1 + R₂)⁻¹ *ᵥ v)).re ≤ (star v ⬝ᵥ ((1 + R₁)⁻¹ *ᵥ v)).re :=
  quad_le_of_le ((Matrix.PosDef.one.add_posSemidef hR₁).inv_le_inv (by
    rw [Matrix.le_iff]; simpa only [add_sub_add_left_eq_sub] using hR₁₂)) v

private lemma quad_inv_le_self {L : ℕ} {R : Matrix (Fin L) (Fin L) ℂ}
    (hR : R.PosSemidef) (v : Fin L → ℂ) :
    (star v ⬝ᵥ ((1 + R)⁻¹ *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  simpa only [add_zero, inv_one, Matrix.one_mulVec] using
    quad_inv_le_of_le Matrix.PosSemidef.zero (by simpa only [sub_zero] using hR) v

private lemma re_dotProduct_self_nonneg {L : ℕ} (v : Fin L → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  simpa only [Matrix.one_mulVec, RCLike.re_to_complex] using
    Matrix.PosSemidef.one.re_dotProduct_nonneg v

private lemma quad_inv_le_scale {L : ℕ} {R₁ R₂ : Matrix (Fin L) (Fin L) ℂ}
    (hR₁ : R₁.PosSemidef) {c : ℝ} (hc : 1 ≤ c)
    (hR : (R₂ - ((c⁻¹ : ℝ) : ℂ) • R₁).PosSemidef) (v : Fin L → ℂ) :
    (star v ⬝ᵥ ((1 + R₂)⁻¹ *ᵥ v)).re ≤ c * (star v ⬝ᵥ ((1 + R₁)⁻¹ *ᵥ v)).re := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hinv := ((Matrix.PosDef.one.add_posSemidef hR₁).smul
    (RCLike.ofReal_pos.2 (inv_pos.2 hc_pos))).inv_le_inv
      (show ((c⁻¹ : ℝ) : ℂ) • (1 + R₁) ≤ 1 + R₂ by
        rw [Matrix.le_iff, show (1 + R₂) - ((c⁻¹ : ℝ) : ℂ) • (1 + R₁) =
            (((1 - c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) + (R₂ - ((c⁻¹ : ℝ) : ℂ) • R₁) by
          rw [smul_add]; ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
          by_cases hab : a = b <;> simp [hab]; ring]
        exact (posSemidef_smul_real Matrix.PosSemidef.one
          (sub_nonneg.2 (inv_le_one_of_one_le₀ hc))).add hR)
  change (1 + R₂)⁻¹ ≤ (((c⁻¹ : ℝ) : ℂ) • (1 + R₁))⁻¹ at hinv
  rw [inv_real_smul_posDef (Matrix.PosDef.one.add_posSemidef hR₁) (inv_pos.2 hc_pos),
    inv_inv] at hinv
  simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] using
    quad_le_of_le hinv v

private lemma push_through_sqrt {m : ℕ} {Q Ξ : Matrix (Fin m) (Fin m) ℂ}
    (hQ : Q.PosSemidef) (hΞ : Ξ.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : let S := CFC.sqrt Q
    ((t : ℂ) • Q) * (1 + Ξ * ((t : ℂ) • Q))⁻¹ =
      (t : ℂ) • (S * (1 + S * ((t : ℂ) • Ξ) * S)⁻¹ * S) := by
  intro S; have hsq : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Q)).1.eq
  have h1 : IsUnit (1 + S * (((t : ℂ) • Ξ) * S)) := by
    rw [← Matrix.mul_assoc]; refine (Matrix.PosDef.one.add_posSemidef ?_).isUnit
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact posSemidef_smul_real (by simpa only [hS] using hΞ.mul_mul_conjTranspose_same S) ht
  have h2 : IsUnit (1 + (((t : ℂ) • Ξ) * S) * S) := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_one_add_mul_comm (((t : ℂ) • Ξ) * S) S,
      ← Matrix.isUnit_iff_isUnit_det]
  have hpush : (1 + S * (((t : ℂ) • Ξ) * S))⁻¹ * S = S * (1 + (((t : ℂ) • Ξ) * S) * S)⁻¹ := by
    have hmul : (1 + S * (((t : ℂ) • Ξ) * S)) * S = S * (1 + (((t : ℂ) • Ξ) * S) * S) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    calc (1 + S * (((t : ℂ) • Ξ) * S))⁻¹ * S
        = (1 + S * (((t : ℂ) • Ξ) * S))⁻¹ * ((1 + S * (((t : ℂ) • Ξ) * S)) * S) *
            (1 + (((t : ℂ) • Ξ) * S) * S)⁻¹ := by
          rw [hmul, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h2), Matrix.mul_one]
      _ = _ := by
          rw [← Matrix.mul_assoc _ _ S,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1), Matrix.one_mul]
  rw [show Ξ * ((t : ℂ) • Q) = (((t : ℂ) • Ξ) * S) * S by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hsq], Matrix.smul_mul]
  congr 1; rw [Matrix.mul_assoc S _ S, Matrix.mul_assoc S ((t : ℂ) • Ξ) S, hpush,
    ← Matrix.mul_assoc S S _, hsq]

private lemma one_sub_inv_le_sub_one {κ : ℝ} (hκ : 1 ≤ κ) : 1 - κ⁻¹ ≤ κ - 1 := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have h : (κ - 1) - (1 - κ⁻¹) = (κ - 1) ^ 2 / κ := by field_simp [hκ_pos.ne']
  linarith [div_nonneg (sq_nonneg (κ - 1)) hκ_pos.le]

/-! ### 2. Jacobi derivative of `Matrix.posLogDet` and local Lipschitz stability -/

section ParameterCalculus

open scoped Matrix.Norms.Operator

private def posLogDetFDerivCLM {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ ((1 + A₀)⁻¹ * H).trace.re
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := fun r X ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; exact Complex.re_ofReal_mul r _ }

private lemma hasFDerivAt_posLogDet {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℂ}
    (hA₀ : A₀.PosSemidef) : HasFDerivAt (fun A : Matrix (Fin m) (Fin m) ℂ ↦ Matrix.posLogDet A)
      (posLogDetFDerivCLM A₀) A₀ := by
  have hpd := hA₀.one_add_posDef
  have hdet_pos : 0 < (1 + A₀).det.re := (RCLike.pos_iff.1 hpd.det_pos).1
  have hlog_comp := (Real.hasDerivAt_log hdet_pos.ne').comp_hasFDerivAt A₀
    (Complex.reCLM.hasFDerivAt.comp A₀ (((Matrix.hasFDerivAt_det (𝕜 := ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)).restrictScalars ℝ).comp A₀
        ((hasFDerivAt_id A₀).const_add 1)))
  rw [show (fun A : Matrix (Fin m) (Fin m) ℂ ↦ Matrix.posLogDet A) =
      Real.log ∘ (Complex.reCLM ∘ (Matrix.det ∘ (fun A : Matrix (Fin m) (Fin m) ℂ ↦ 1 + A))) by
    funext A; simp [Matrix.posLogDet_def]]
  refine hlog_comp.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change (1 + A₀).det.re⁻¹ * ((1 + A₀).det * ((1 + A₀)⁻¹ * H).trace).re =
    ((1 + A₀)⁻¹ * H).trace.re
  rw [Complex.mul_re, hA₀.im_det_one_add_eq_zero, zero_mul, sub_zero, ← mul_assoc,
    inv_mul_cancel₀ hdet_pos.ne', one_mul]

section LocalLipschitz

variable {K L N : ℕ} {n : Fin K → ℕ} (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
variable (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
variable {Ω : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ} {σsq : ℝ}
variable {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ}

private lemma cdsPsiGeneral_smul_cov_scale_bounds
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) (hQ : ∀ k, (Q k).PosSemidef)
    {γ : Fin K → Fin N → ℝ} (hγ : ∀ k i, 0 ≤ γ k i)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) (k : Fin K) (m : Fin (n k)) :
    cdsPsiGeneral UT Ω (fun k' ↦ (s₁ : ℂ) • Q k') γ k m ≤
        cdsPsiGeneral UT Ω (fun k' ↦ (s₂ : ℂ) • Q k') γ k m ∧
      cdsPsiGeneral UT Ω (fun k' ↦ (s₂ : ℂ) • Q k') γ k m ≤
        (s₂ / s₁) * cdsPsiGeneral UT Ω (fun k' ↦ (s₁ : ℂ) • Q k') γ k m := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hle
  set S := CFC.sqrt (Q k); set Ξ := cdsXiGeneral UT Ω γ k; set A := S * Ξ * S
  set w := S *ᵥ (UT k).col m
  have hS_h : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Q k))).1.eq
  have hΞ_psd := cdsXiGeneral_posSemidef UT hΩ hγ k
  have hA_psd : A.PosSemidef := by simpa only [A, hS_h] using hΞ_psd.mul_mul_conjTranspose_same S
  have hpsi_eval (t : ℝ) (ht : 0 < t) :
      cdsPsiGeneral UT Ω (fun k' ↦ (t : ℂ) • Q k') γ k m =
        t * (star w ⬝ᵥ ((1 + (t : ℂ) • A)⁻¹ *ᵥ w)).re := by
    rw [(cdsPsiGeneral_eq_trace UT hΩ (fun k' ↦ posSemidef_smul_real (hQ k') ht.le)
        hγ k m).1, push_through_sqrt (hQ k) hΞ_psd ht.le,
      show S * ((t : ℂ) • Ξ) * S = (t : ℂ) • A by simp only [A, Matrix.mul_smul, Matrix.smul_mul],
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1; refine congrArg Complex.re ?_
    change star ((UT k).col m) ⬝ᵥ ((S * (1 + (t : ℂ) • A)⁻¹ * S) *ᵥ (UT k).col m) = _
    dsimp only [w]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]; conv_lhs => rw [← hS_h]
    rw [← Matrix.star_mulVec, hS_h]
  rw [hpsi_eval s₁ hs₁, hpsi_eval s₂ hs₂]
  have h1A_s₁ := Matrix.PosDef.one.add_posSemidef (posSemidef_smul_real hA_psd hs₁.le)
  have h1A_s₂ := Matrix.PosDef.one.add_posSemidef (posSemidef_smul_real hA_psd hs₂.le)
  refine ⟨?_, ?_⟩
  · have hinv := (h1A_s₂.smul (RCLike.ofReal_pos.2 (inv_pos.2 hs₂))).inv_le_inv
      (show ((s₂⁻¹ : ℝ) : ℂ) • (1 + (s₂ : ℂ) • A) ≤ ((s₁⁻¹ : ℝ) : ℂ) • (1 + (s₁ : ℂ) • A) by
        rw [Matrix.le_iff, show ((s₁⁻¹ : ℝ) : ℂ) • (1 + (s₁ : ℂ) • A) -
            ((s₂⁻¹ : ℝ) : ℂ) • (1 + (s₂ : ℂ) • A) =
            (((s₁⁻¹ - s₂⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ)) by
          rw [smul_add, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hs₁.ne', inv_mul_cancel₀ hs₂.ne', Complex.ofReal_one, one_smul]
          ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, Complex.ofReal_sub]; by_cases hab : a = b <;> simp [hab]]
        exact posSemidef_smul_real Matrix.PosSemidef.one (sub_nonneg.2 (inv_anti₀ hs₁ hle)))
    change (((s₁⁻¹ : ℝ) : ℂ) • (1 + (s₁ : ℂ) • A))⁻¹ ≤
      (((s₂⁻¹ : ℝ) : ℂ) • (1 + (s₂ : ℂ) • A))⁻¹ at hinv
    rw [inv_real_smul_posDef h1A_s₁ (inv_pos.2 hs₁),
      inv_real_smul_posDef h1A_s₂ (inv_pos.2 hs₂), inv_inv, inv_inv] at hinv
    simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] using
      quad_le_of_le hinv w
  · have hq := quad_inv_le_of_le (posSemidef_smul_real hA_psd hs₁.le) (by
      rw [← sub_smul, ← Complex.ofReal_sub]
      exact posSemidef_smul_real hA_psd (sub_nonneg.2 hle)) w
    calc s₂ * (star w ⬝ᵥ ((1 + (s₂ : ℂ) • A)⁻¹ *ᵥ w)).re
        ≤ s₂ * (star w ⬝ᵥ ((1 + (s₁ : ℂ) • A)⁻¹ *ᵥ w)).re := mul_le_mul_of_nonneg_left hq hs₂.le
      _ = _ := by field_simp [hs₁.ne']

private lemma cdsPsiGeneral_smul_cov_le_quad
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) (hQ : ∀ k, (Q k).PosSemidef)
    {γ : Fin K → Fin N → ℝ} (hγ : ∀ k i, 0 ≤ γ k i)
    {s : ℝ} (hs : 0 ≤ s) (k : Fin K) (m : Fin (n k)) :
    cdsPsiGeneral UT Ω (fun k' ↦ (s : ℂ) • Q k') γ k m ≤
      s * (star ((UT k).col m) ⬝ᵥ (Q k *ᵥ (UT k).col m)).re := by
  have hzero := (cdsPsiGeneral_eq_trace UT hΩ (fun k' ↦ posSemidef_smul_real (hQ k') hs)
    (γ := 0) (fun _ _ ↦ le_rfl) k m).1
  rw [show cdsXiGeneral UT Ω (0 : Fin K → Fin N → ℝ) k = 0 by simp [cdsXiGeneral_def],
    Matrix.zero_mul, add_zero, inv_one, Matrix.mul_one, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul] at hzero
  exact (cdsPsiGeneral_antitone UT hΩ (fun k' ↦ (s : ℂ) • Q k')
    (γ₁ := 0) (γ₂ := γ) (fun _ _ ↦ le_rfl) hγ k m).trans_eq hzero

private lemma cdsGammaFixedPoint_le_uniform
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) (hσ : 0 < σsq) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (t : ℝ) (k : Fin K) (i : Fin N) :
    cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (t : ℂ) • Q k') k i ≤
      σsq⁻¹ * ∑ k' : Fin K, ∑ i' : Fin N, (star ((FR k').col i') ⬝ᵥ (FR k').col i').re := by
  rw [cdsGammaFixedPoint_eq FR UT hΩ hσ (fun k' ↦ (t : ℂ) • Q k') k i, cdsPsiMat_def]
  exact mul_le_mul_of_nonneg_left ((quad_inv_le_self (cdsRMat_posSemidef FR hΩ hσ.le
    (cdsPsiFixedPoint_nonneg FR UT hΩ hσ (fun k' ↦ (t : ℂ) • Q k'))) _).trans
    ((Finset.single_le_sum (f := fun i' ↦ (star ((FR k).col i') ⬝ᵥ (FR k).col i').re)
      (fun i' _ ↦ re_dotProduct_self_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum
        (f := fun k' ↦ ∑ i' : Fin N, (star ((FR k').col i') ⬝ᵥ (FR k').col i').re)
        (fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦ re_dotProduct_self_nonneg _)
        (Finset.mem_univ k)))) (inv_nonneg.2 hσ.le)

private lemma cdsGammaStep_mono_general
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) (hσ : 0 < σsq)
    (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {γ₁ γ₂ : Fin K → Fin N → ℝ} (hγ₁ : ∀ k i, 0 ≤ γ₁ k i) (hle : ∀ k i, γ₁ k i ≤ γ₂ k i)
    (k : Fin K) (i : Fin N) :
    cdsGammaStep FR UT Ω σsq Q γ₁ k i ≤ cdsGammaStep FR UT Ω σsq Q γ₂ k i := by
  rw [cdsGammaStep_def, cdsGammaStep_def, cdsPsiMat_def, cdsPsiMat_def]
  exact mul_le_mul_of_nonneg_left (quad_inv_le_of_le
    (cdsRMat_posSemidef FR hΩ hσ.le (cdsPsiGeneral_nonneg UT hΩ Q
      fun k' i' ↦ le_trans (hγ₁ k' i') (hle k' i')))
    (cdsRMat_sub_posSemidef FR hΩ hσ.le (cdsPsiGeneral_antitone UT hΩ Q hγ₁ hle))
    ((FR k).col i)) (inv_nonneg.2 hσ.le)

private lemma cdsPsiGeneral_scale_ge_general
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) (hQ : ∀ k, (Q k).PosSemidef)
    {cQ : ℝ} (hcQ : 0 ≤ cQ)
    (hQ_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef)
    {cU : ℝ} (hcU : 0 ≤ cU)
    (hU_le : ∀ k, ((cU : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
      UT k * (UT k)ᴴ).PosSemidef)
    {γ : Fin K → Fin N → ℝ} (hγ_nn : ∀ k i, 0 ≤ γ k i)
    {cG : ℝ} (hcG : 0 ≤ cG) (hgain_le : ∀ k m, cdsGain Ω γ k m ≤ cG) {α : ℝ} (hα : 1 ≤ α) :
    let M : ℝ := cQ * (cG * cU); let β : ℝ := 1 + (M / (1 + M)) * (α - 1)
    ∀ k m, β⁻¹ * cdsPsiGeneral UT Ω Q γ k m ≤
      cdsPsiGeneral UT Ω Q (fun k' i ↦ α * γ k' i) k m := by
  intro M β k m
  set cG' := cG * cU
  have hcG' : 0 ≤ cG' := mul_nonneg hcG hcU
  have hM_nn : 0 ≤ M := mul_nonneg hcQ hcG'; have h1M_pos : 0 < 1 + M := by linarith
  have hβ_ge : 1 ≤ β := by
    dsimp only [β]; linarith [mul_nonneg (div_nonneg hM_nn h1M_pos.le) (sub_nonneg.2 hα)]
  set S := CFC.sqrt (Q k); set Ξ := cdsXiGeneral UT Ω γ k; set A := S * Ξ * S
  set w := S *ᵥ (UT k).col m
  have hS_sq : S * S = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ k).nonneg
  have hS_h : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Q k))).1.eq
  have hA_psd : A.PosSemidef := by
    simpa only [A, hS_h] using (cdsXiGeneral_posSemidef UT hΩ hγ_nn k).mul_mul_conjTranspose_same S
  have hA_le_M : ((M : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - A).PosSemidef := by
    have hD_le : ((cG : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
        Matrix.diagonal (fun j : Fin (n k) ↦ (cdsGain Ω γ k j : ℂ))).PosSemidef := by
      rw [show (cG : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
          Matrix.diagonal (fun j : Fin (n k) ↦ (cdsGain Ω γ k j : ℂ)) =
          Matrix.diagonal fun j : Fin (n k) ↦ ((cG - cdsGain Ω γ k j : ℝ) : ℂ) by
        ext a b; by_cases hab : a = b <;> simp [hab]]
      exact Matrix.posSemidef_diagonal_iff.2 fun j ↦
        RCLike.ofReal_nonneg.2 (sub_nonneg.2 (hgain_le k j))
    have hΞ_le : ((cG' : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Ξ).PosSemidef := by
      have hUDU := hD_le.mul_mul_conjTranspose_same (UT k)
      have hUDU_eq : UT k * ((cG : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
          Matrix.diagonal (fun j : Fin (n k) ↦ (cdsGain Ω γ k j : ℂ))) * (UT k)ᴴ =
          (cG : ℂ) • (UT k * (UT k)ᴴ) - Ξ := by
        simp only [Ξ, cdsXiGeneral_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one]
      rw [hUDU_eq] at hUDU
      have hU_scaled := posSemidef_smul_real (hU_le k) hcG
      rw [show (cG' : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Ξ =
          (cG : ℂ) • ((cU : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - UT k * (UT k)ᴴ) +
          ((cG : ℂ) • (UT k * (UT k)ᴴ) - Ξ) by
        rw [smul_sub, smul_smul, show (cG : ℂ) * (cU : ℂ) = (cG' : ℂ) by
          dsimp only [cG']; push_cast; ring]; abel]
      exact hU_scaled.add hUDU
    rw [show (M : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - A =
        (cG' : ℂ) • ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k) +
          S * ((cG' : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Ξ) * S by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS_sq,
        smul_sub, smul_smul, show (M : ℂ) = (cG' : ℂ) * (cQ : ℂ) by
          dsimp only [M, cG']; push_cast; ring]; abel]
    exact (posSemidef_smul_real (hQ_le k) hcG').add
      (by simpa only [hS_h] using hΞ_le.mul_mul_conjTranspose_same S)
  have hinv_le := (Matrix.PosDef.one.add_posSemidef
    (posSemidef_smul_real hA_psd (lt_of_lt_of_le zero_lt_one hα).le)).inv_le_inv (by
      rw [Matrix.le_iff, show (β : ℂ) • (1 + A) - (1 + (α : ℂ) • A) =
          (((α - 1) / (1 + M) : ℝ) : ℂ) •
            ((M : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - A) by
        have h1 : (β : ℂ) - 1 = (((α - 1) / (1 + M) : ℝ) : ℂ) * (M : ℂ) := by
          dsimp only [β]; push_cast; field_simp [h1M_pos.ne']; ring
        have h2 : (α : ℂ) - (β : ℂ) = (((α - 1) / (1 + M) : ℝ) : ℂ) := by
          dsimp only [β]; push_cast; field_simp [h1M_pos.ne']; ring
        ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        by_cases hab : a = b
        · subst hab; simp only [ite_true]; linear_combination h1 - A a a * h2
        · simp only [hab, ite_false, mul_zero, zero_add, zero_sub]
          linear_combination -(A a b * h2)]
      exact posSemidef_smul_real hA_le_M (div_nonneg (sub_nonneg.2 hα) h1M_pos.le))
  rw [inv_real_smul_posDef (Matrix.PosDef.one.add_posSemidef hA_psd)
    (lt_of_lt_of_le zero_lt_one hβ_ge)] at hinv_le
  have hquad := quad_le_of_le hinv_le w
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hquad
  simp only [cdsPsiGeneral_def]
  rwa [show S * cdsXiGeneral UT Ω (fun k' i ↦ α * γ k' i) k * S = (α : ℂ) • A by
    rw [cdsXiGeneral_smul_gamma, Matrix.mul_smul, Matrix.smul_mul]]

private lemma cdsGammaStep_scale_le_general
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    {cQ : ℝ} (hcQ : 0 ≤ cQ)
    (hQ_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef)
    {cU : ℝ} (hcU : 0 ≤ cU)
    (hU_le : ∀ k, ((cU : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
      UT k * (UT k)ᴴ).PosSemidef)
    {γ : Fin K → Fin N → ℝ} (hγ_nn : ∀ k i, 0 ≤ γ k i)
    {cG : ℝ} (hcG : 0 ≤ cG) (hgain_le : ∀ k m, cdsGain Ω γ k m ≤ cG) {α : ℝ} (hα : 1 ≤ α) :
    let M : ℝ := cQ * (cG * cU); let β : ℝ := 1 + (M / (1 + M)) * (α - 1)
    ∀ k i, cdsGammaStep FR UT Ω σsq Q (fun k' i' ↦ α * γ k' i') k i ≤
      β * cdsGammaStep FR UT Ω σsq Q γ k i := by
  intro M β k i
  have hM_nn : 0 ≤ M := mul_nonneg hcQ (mul_nonneg hcG hcU); have h1M : 0 ≤ 1 + M := by linarith
  have hβ_ge : 1 ≤ β := by
    dsimp only [β]; linarith [mul_nonneg (div_nonneg hM_nn h1M) (sub_nonneg.2 hα)]
  have hR_sub : (cdsRMat FR Ω σsq (cdsPsiGeneral UT Ω Q (fun k' i' ↦ α * γ k' i')) -
      ((β⁻¹ : ℝ) : ℂ) • cdsRMat FR Ω σsq (cdsPsiGeneral UT Ω Q γ)).PosSemidef := by
    rw [← cdsRMat_smul]; exact cdsRMat_sub_posSemidef FR hΩ hσ.le
      (cdsPsiGeneral_scale_ge_general UT hΩ hQ hcQ hQ_le hcU hU_le hγ_nn hcG hgain_le hα)
  have hq := quad_inv_le_scale
    (cdsRMat_posSemidef FR hΩ hσ.le (cdsPsiGeneral_nonneg UT hΩ Q hγ_nn)) hβ_ge hR_sub
    ((FR k).col i)
  rw [cdsGammaStep_def, cdsGammaStep_def, cdsPsiMat_def, cdsPsiMat_def]
  have := mul_le_mul_of_nonneg_left hq (inv_nonneg.2 hσ.le); linarith

private lemma cdsGammaFixedPoint_bounds_general
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    {M_R : ℝ} (hMR : 0 ≤ M_R) (hR_le : ((M_R : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) -
      cdsRMat FR Ω σsq (cdsPsiFixedPoint FR UT Ω σsq Q)).PosSemidef) :
    ∀ k i, σsq⁻¹ * (1 + M_R)⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re ≤
          cdsGammaFixedPoint FR UT Ω σsq Q k i ∧
        cdsGammaFixedPoint FR UT Ω σsq Q k i ≤
          σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re := by
  intro k i; set R := cdsRMat FR Ω σsq (cdsPsiFixedPoint FR UT Ω σsq Q)
  have hR_psd := cdsRMat_posSemidef FR hΩ hσ.le (cdsPsiFixedPoint_nonneg FR UT hΩ hσ Q)
  rw [show cdsGammaFixedPoint FR UT Ω σsq Q k i =
      σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ ((1 + R)⁻¹ *ᵥ (FR k).col i)).re by
    simpa only [R, cdsPsiMat_def] using cdsGammaFixedPoint_eq FR UT hΩ hσ Q k i]
  have hinv_low := (Matrix.PosDef.one.add_posSemidef hR_psd).inv_le_inv (by
    rw [Matrix.le_iff, show ((1 + M_R : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - (1 + R) =
        (M_R : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - R by
      ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one]; by_cases hab : a = b <;> simp [hab]]
    exact hR_le : (1 + R) ≤ ((1 + M_R : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))
  rw [inv_real_smul_posDef Matrix.PosDef.one (by linarith : 0 < 1 + M_R), inv_one] at hinv_low
  have hq_low := quad_le_of_le hinv_low ((FR k).col i)
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul] at hq_low
  refine ⟨?_, mul_le_mul_of_nonneg_left (quad_inv_le_self hR_psd _) (inv_nonneg.2 hσ.le)⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq_low (inv_nonneg.2 hσ.le)

private lemma cdsGammaFixedPoint_smul_ratio_bounds
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    {cQ cU cG M_R s₁ s₂ : ℝ} (hcQ : 0 ≤ cQ) (hcU : 0 ≤ cU) (hcG : 0 ≤ cG) (hMR : 0 ≤ M_R)
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂)
    (hQ₁_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - (s₁ : ℂ) • Q k).PosSemidef)
    (hU_le : ∀ k, ((cU : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
      UT k * (UT k)ᴴ).PosSemidef)
    (hgain₁ : ∀ k m,
      cdsGain Ω (cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (s₁ : ℂ) • Q k')) k m ≤ cG)
    (hgain₂ : ∀ k m,
      cdsGain Ω (cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (s₂ : ℂ) • Q k')) k m ≤ cG)
    (hR₁ : ((M_R : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) -
      cdsRMat FR Ω σsq (cdsPsiFixedPoint FR UT Ω σsq
        (fun k' ↦ (s₁ : ℂ) • Q k'))).PosSemidef)
    (hR₂ : ((M_R : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) -
      cdsRMat FR Ω σsq (cdsPsiFixedPoint FR UT Ω σsq
        (fun k' ↦ (s₂ : ℂ) • Q k'))).PosSemidef)
    (hratio : s₂ / s₁ ≤ 1 + 1 / (2 * (1 + cQ * (cG * cU)))) :
    let κ : ℝ := 1 + 2 * (1 + cQ * (cG * cU)) * (s₂ / s₁ - 1)
    ∀ k i, κ⁻¹ * cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (s₁ : ℂ) • Q k') k i ≤
          cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (s₂ : ℂ) • Q k') k i ∧
        cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (s₂ : ℂ) • Q k') k i ≤
          κ * cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (s₁ : ℂ) • Q k') k i := by
  intro κ; set M := cQ * (cG * cU); set θ := M / (1 + M); set α := s₂ / s₁
  have hM_nn : 0 ≤ M := mul_nonneg hcQ (mul_nonneg hcG hcU); have h1M_pos : 0 < 1 + M := by linarith
  have hθ₀ : 0 ≤ θ := div_nonneg hM_nn h1M_pos.le
  have hθ₁ : θ < 1 := (div_lt_one h1M_pos).2 (by linarith)
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs₁₂; have hα_ge : 1 ≤ α := (one_le_div hs₁).2 hs₁₂
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge
  have h1mαθ_ge : 1 / (2 * (1 + M)) ≤ 1 - α * θ := by
    have := mul_le_mul_of_nonneg_right hratio hθ₀
    have : 1 - ((1 + 1 / (2 * (1 + M))) * (M / (1 + M)) + 1 / (2 * (1 + M))) =
        1 / (2 * (1 + M) ^ 2) := by field_simp [h1M_pos.ne']; ring
    linarith [show (0 : ℝ) ≤ 1 / (2 * (1 + M) ^ 2) by positivity]
  have hαθ : α * θ < 1 := by linarith [show (0 : ℝ) < 1 / (2 * (1 + M)) by positivity]
  set Q₁ := fun k ↦ (s₁ : ℂ) • Q k; set Q₂ := fun k ↦ (s₂ : ℂ) • Q k
  have hQ₁ : ∀ k, (Q₁ k).PosSemidef := fun k ↦ posSemidef_smul_real (hQ k) hs₁.le
  have hQ₂ : ∀ k, (Q₂ k).PosSemidef := fun k ↦ posSemidef_smul_real (hQ k) hs₂.le
  set γ₁ := cdsGammaFixedPoint FR UT Ω σsq Q₁
  set γ₂ := cdsGammaFixedPoint FR UT Ω σsq Q₂
  have hγ₁_nn := cdsGammaFixedPoint_nonneg FR UT hΩ hσ Q₁
  have hγ₂_nn := cdsGammaFixedPoint_nonneg FR UT hΩ hσ Q₂
  let T_flat : (Fin K × Fin N → ℝ) → (Fin K × Fin N → ℝ) :=
    fun x p ↦ cdsGammaStep FR UT Ω σsq Q₁ (fun k i ↦ x (k, i)) p.1 p.2
  have happrox : ∀ p : Fin K × Fin N, α⁻¹ * T_flat (fun q ↦ γ₂ q.1 q.2) p ≤ γ₂ p.1 p.2 ∧
      γ₂ p.1 p.2 ≤ α * T_flat (fun q ↦ γ₂ q.1 q.2) p := fun ⟨k, i⟩ ↦ by
    have hψ_cmp := cdsPsiGeneral_smul_cov_scale_bounds UT hΩ hQ hγ₂_nn hs₁ hs₁₂
    set R₁ := cdsRMat FR Ω σsq (cdsPsiGeneral UT Ω Q₁ γ₂)
    set R₂ := cdsRMat FR Ω σsq (cdsPsiGeneral UT Ω Q₂ γ₂)
    have hR₁_psd := cdsRMat_posSemidef FR hΩ hσ.le (cdsPsiGeneral_nonneg UT hΩ Q₁ hγ₂_nn)
    have hR₂_psd := cdsRMat_posSemidef FR hΩ hσ.le (cdsPsiGeneral_nonneg UT hΩ Q₂ hγ₂_nn)
    have hfp₂ : γ₂ k i = σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ ((1 + R₂)⁻¹ *ᵥ (FR k).col i)).re := by
      simpa only [γ₂, R₂, cdsPsiMat_def, cdsPsiFixedPoint_def] using
        cdsGammaFixedPoint_eq FR UT hΩ hσ Q₂ k i
    have hT₂_eq : T_flat (fun q ↦ γ₂ q.1 q.2) (k, i) =
        σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ ((1 + R₁)⁻¹ *ᵥ (FR k).col i)).re := rfl
    have hR_sub : (R₁ - ((α⁻¹ : ℝ) : ℂ) • R₂).PosSemidef := by
      rw [← cdsRMat_smul]; refine cdsRMat_sub_posSemidef FR hΩ hσ.le fun k' m' ↦ ?_
      have h := mul_le_mul_of_nonneg_left (hψ_cmp k' m').2 (inv_nonneg.2 hα_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at h
    refine ⟨?_, (by
      rw [hfp₂, hT₂_eq]; exact mul_le_mul_of_nonneg_left (quad_inv_le_of_le hR₁_psd
        (cdsRMat_sub_posSemidef FR hΩ hσ.le fun k' m' ↦ (hψ_cmp k' m').1) ((FR k).col i))
        (inv_nonneg.2 hσ.le) : γ₂ k i ≤ T_flat (fun q ↦ γ₂ q.1 q.2) (k, i)).trans
        (le_mul_of_one_le_left (mul_nonneg (inv_nonneg.2 hσ.le)
          ((Matrix.PosDef.one.add_posSemidef hR₁_psd).inv.posSemidef.re_dotProduct_nonneg _))
          hα_ge)⟩
    rw [hT₂_eq, hfp₂]
    have h := mul_le_mul_of_nonneg_left (quad_inv_le_scale hR₂_psd hα_ge hR_sub ((FR k).col i))
      (inv_nonneg.2 hα_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at h
    have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hσ.le); linarith
  have hinit : 1 ≤ 1 + M_R ∧ ∀ p : Fin K × Fin N,
      γ₂ p.1 p.2 ≤ (1 + M_R) * γ₁ p.1 p.2 ∧ γ₁ p.1 p.2 ≤ (1 + M_R) * γ₂ p.1 p.2 :=
    ⟨by linarith, fun ⟨k, i⟩ ↦ by
      have hb₁ := cdsGammaFixedPoint_bounds_general FR UT hΩ hσ hMR hR₁ k i
      have hb₂ := cdsGammaFixedPoint_bounds_general FR UT hΩ hσ hMR hR₂ k i
      have h1MR : 0 < 1 + M_R := by linarith
      exact ⟨hb₂.2.trans ((by field_simp [h1MR.ne'] : _ = (1 + M_R) * _).trans_le
          (mul_le_mul_of_nonneg_left hb₁.1 h1MR.le)),
        hb₁.2.trans ((by field_simp [h1MR.ne'] : _ = (1 + M_R) * _).trans_le
          (mul_le_mul_of_nonneg_left hb₂.1 h1MR.le))⟩⟩
  have hbound := mul_contraction_fixedPoint_bounds (T := T_flat)
    (γStar := fun q : Fin K × Fin N ↦ γ₁ q.1 q.2) (γBar := fun q : Fin K × Fin N ↦ γ₂ q.1 q.2)
    (θ := θ) (ρ := α) (α₀ := 1 + M_R) (fun x y hx _ hxy ⟨k, i⟩ ↦
      cdsGammaStep_mono_general FR UT hΩ hσ Q₁ (fun k' i' ↦ hx (k', i'))
        (fun k' i' ↦ hxy (k', i')) k i)
    (fun ⟨k, i⟩ ↦ hγ₁_nn k i) (fun ⟨k, i⟩ ↦ hγ₂_nn k i)
    (funext fun ⟨k, i⟩ ↦ (cdsGammaFixedPoint_eq FR UT hΩ hσ Q₁ k i).symm)
    hθ₀ hα_ge hαθ happrox hinit
    (fun c hc ⟨k, i⟩ ↦
      cdsGammaStep_scale_le_general FR UT hΩ hσ hQ₁ hcQ hQ₁_le hcU hU_le hγ₁_nn hcG hgain₁ hc k i)
    (fun c hc ⟨k, i⟩ ↦
      cdsGammaStep_scale_le_general FR UT hΩ hσ hQ₁ hcQ hQ₁_le hcU hU_le hγ₂_nn hcG hgain₂ hc k i)
  dsimp only at hbound; set αInf : ℝ := 1 + (α - 1) / (1 - α * θ)
  have hαInf_le_κ : αInf ≤ κ := by
    have h1 := div_le_div_of_nonneg_left (sub_nonneg.2 hα_ge)
      (by positivity : 0 < 1 / (2 * (1 + M))) h1mαθ_ge
    rw [div_div_eq_mul_div, div_one] at h1; dsimp only [αInf, κ]; linarith
  have hαInf_pos : 0 < αInf := by
    dsimp only [αInf]; linarith [div_nonneg (sub_nonneg.2 hα_ge) (sub_pos.2 hαθ).le]
  exact fun k i ↦ ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hαInf_pos hαInf_le_κ)
      (hγ₁_nn k i)).trans (hbound (k, i)).1,
    (hbound (k, i)).2.trans (mul_le_mul_of_nonneg_right hαInf_le_κ (hγ₁_nn k i))⟩

private lemma cdsFixedPoint_local_lipschitz
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    {s₀ : ℝ} (hs₀ : 0 < s₀) : ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧ ∀ s : ℝ, |s - s₀| < δ →
        (∀ k i, |cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (s : ℂ) • Q k') k i -
            cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (s₀ : ℂ) • Q k') k i| ≤
          C * |s - s₀|) ∧
        (∀ k m, |cdsPsiFixedPoint FR UT Ω σsq (fun k' ↦ (s : ℂ) • Q k') k m -
            cdsPsiFixedPoint FR UT Ω σsq (fun k' ↦ (s₀ : ℂ) • Q k') k m| ≤
          C * |s - s₀|) := by
  let γF (t : ℝ) := cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (t : ℂ) • Q k')
  let ψF (t : ℝ) := cdsPsiFixedPoint FR UT Ω σsq (fun k' ↦ (t : ℂ) • Q k')
  let B : ℝ := 2 * s₀; let cQ₀ : ℝ := ∑ k : Fin K, (Q k).trace.re; let cQ : ℝ := B * cQ₀
  have hcQ₀ : 0 ≤ cQ₀ := Finset.sum_nonneg fun k _ ↦ (re_trace_nonneg_of_posSemidef (hQ k)).1
  have hcQ : 0 ≤ cQ := by positivity
  have hQ_le_cQ : ∀ t ∈ Set.Icc (0 : ℝ) B, ∀ k,
      ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - (t : ℂ) • Q k).PosSemidef :=
        fun t ht k ↦ by
    have htr_le : (Q k).trace.re ≤ cQ₀ := Finset.single_le_sum (f := fun k' ↦ (Q k').trace.re)
      (fun k' _ ↦ (re_trace_nonneg_of_posSemidef (hQ k')).1) (Finset.mem_univ k)
    rw [show (cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - (t : ℂ) • Q k =
        (((B - t) * cQ₀ + t * (cQ₀ - (Q k).trace.re) : ℝ) : ℂ) •
            (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) +
          (t : ℂ) • (((Q k).trace.re : ℂ) • 1 - Q k) by
      rw [smul_sub, smul_smul, show (cQ : ℂ) =
        (((B - t) * cQ₀ + t * (cQ₀ - (Q k).trace.re) : ℝ) : ℂ) + (t : ℂ) * ((Q k).trace.re : ℂ) by
        dsimp only [cQ]; push_cast; ring, add_smul]; abel]
    exact (posSemidef_smul_real Matrix.PosSemidef.one (add_nonneg
      (mul_nonneg (sub_nonneg.2 ht.2) hcQ₀) (mul_nonneg ht.1 (sub_nonneg.2 htr_le)))).add
      (posSemidef_smul_real (posSemidef_le_trace_smul_one (hQ k)) ht.1)
  have hUk_psd (k : Fin K) : (UT k * (UT k)ᴴ).PosSemidef := by
    simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same (UT k)
  let cU : ℝ := ∑ k : Fin K, (UT k * (UT k)ᴴ).trace.re
  have hcU : 0 ≤ cU := Finset.sum_nonneg fun k _ ↦ (re_trace_nonneg_of_posSemidef (hUk_psd k)).1
  have hU_le : ∀ k, ((cU : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
      UT k * (UT k)ᴴ).PosSemidef := fun k ↦ by
    have htr_le : (UT k * (UT k)ᴴ).trace.re ≤ cU :=
      Finset.single_le_sum (f := fun k' ↦ (UT k' * (UT k')ᴴ).trace.re)
        (fun k' _ ↦ (re_trace_nonneg_of_posSemidef (hUk_psd k')).1) (Finset.mem_univ k)
    rw [show (cU : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - UT k * (UT k)ᴴ =
        ((cU - (UT k * (UT k)ᴴ).trace.re : ℝ) : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) +
          (((UT k * (UT k)ᴴ).trace.re : ℂ) • 1 - UT k * (UT k)ᴴ) by
      rw [Complex.ofReal_sub, sub_smul]; abel]
    exact (posSemidef_smul_real Matrix.PosSemidef.one (sub_nonneg.2 htr_le)).add
      (posSemidef_le_trace_smul_one (hUk_psd k))
  let γMax : ℝ := σsq⁻¹ * ∑ k : Fin K, ∑ i : Fin N, (star ((FR k).col i) ⬝ᵥ (FR k).col i).re
  have hγMax_nn : 0 ≤ γMax := mul_nonneg (inv_nonneg.2 hσ.le)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ re_dotProduct_self_nonneg _)
  let cG : ℝ := (∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m) * γMax
  have hcG : 0 ≤ cG := mul_nonneg (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun m _ ↦ hΩ k i m) hγMax_nn
  have hgain_le_cG : ∀ t k m, cdsGain Ω (γF t) k m ≤ cG := fun t k m ↦ by
    rw [cdsGain_def]; refine ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (cdsGammaFixedPoint_le_uniform FR UT hΩ hσ Q t k i) (hΩ k i m)).trans_eq
      (Finset.sum_mul ..).symm).trans (mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (f := fun m' ↦ Ω k i m') (fun m' _ ↦ hΩ k i m')
          (Finset.mem_univ m)).trans (Finset.single_le_sum
        (f := fun k' ↦ ∑ i : Fin N, ∑ m' : Fin (n k'), Ω k' i m')
        (fun k' _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m' _ ↦ hΩ k' i m')
        (Finset.mem_univ k))) hγMax_nn)
  have hQ_quad_nn (k : Fin K) (m : Fin (n k)) :
      0 ≤ (star ((UT k).col m) ⬝ᵥ (Q k *ᵥ (UT k).col m)).re :=
    (hQ k).re_dotProduct_nonneg ((UT k).col m)
  let ψMax : ℝ := B * ∑ k : Fin K, ∑ m : Fin (n k),
    (star ((UT k).col m) ⬝ᵥ (Q k *ᵥ (UT k).col m)).re
  have hψMax_nn : 0 ≤ ψMax := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦ hQ_quad_nn k m)
  have hψ_bound : ∀ t ∈ Set.Icc (0 : ℝ) B, ∀ k m,
      t * (star ((UT k).col m) ⬝ᵥ (Q k *ᵥ (UT k).col m)).re ≤ ψMax := fun t ht k m ↦
    mul_le_mul ht.2
      ((Finset.single_le_sum (f := fun m' ↦ (star ((UT k).col m') ⬝ᵥ (Q k *ᵥ (UT k).col m')).re)
        (fun m' _ ↦ hQ_quad_nn k m') (Finset.mem_univ m)).trans
      (Finset.single_le_sum
        (f := fun k' ↦ ∑ m' : Fin (n k'), (star ((UT k').col m') ⬝ᵥ (Q k' *ᵥ (UT k').col m')).re)
        (fun k' _ ↦ Finset.sum_nonneg fun m' _ ↦ hQ_quad_nn k' m') (Finset.mem_univ k)))
      (hQ_quad_nn k m) (by positivity)
  let M_R : ℝ := (cdsRMat FR Ω σsq (fun _ _ ↦ ψMax)).trace.re
  have hMR_nn : 0 ≤ M_R :=
    (re_trace_nonneg_of_posSemidef (cdsRMat_posSemidef FR hΩ hσ.le fun _ _ ↦ hψMax_nn)).1
  have hR_le_MR : ∀ t ∈ Set.Icc (0 : ℝ) B,
      ((M_R : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - cdsRMat FR Ω σsq (ψF t)).PosSemidef :=
        fun t ht ↦ by
    rw [show (M_R : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - cdsRMat FR Ω σsq (ψF t) =
        ((M_R : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - cdsRMat FR Ω σsq (fun _ _ ↦ ψMax)) +
        (cdsRMat FR Ω σsq (fun _ _ ↦ ψMax) - cdsRMat FR Ω σsq (ψF t)) by abel]
    exact (posSemidef_le_trace_smul_one (cdsRMat_posSemidef FR hΩ hσ.le fun _ _ ↦ hψMax_nn)).add
      (cdsRMat_sub_posSemidef FR hΩ hσ.le fun k m ↦
        (cdsPsiGeneral_smul_cov_le_quad UT hΩ hQ (cdsGammaFixedPoint_nonneg FR UT hΩ hσ _)
          ht.1 k m).trans (hψ_bound t ht k m))
  let M : ℝ := cQ * (cG * cU); have hM_nn : 0 ≤ M := mul_nonneg hcQ (mul_nonneg hcG hcU)
  let ε : ℝ := min (s₀ / 2) (s₀ / (4 * (1 + M))); let K_γ : ℝ := 2 * (1 + M) * (2 / s₀) * γMax
  let K_ψ : ℝ := (2 / s₀ + 2 * (1 + M) * (2 / s₀)) * ψMax
  refine ⟨ε, max K_γ K_ψ, lt_min (by positivity) (by positivity),
    le_trans (by positivity) (le_max_left K_γ K_ψ), fun s hs ↦ ?_⟩
  have hordered : ∀ s₁ s₂ : ℝ, s₀ / 2 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ B → s₂ - s₁ ≤ ε →
      (∀ k i, |γF s₂ k i - γF s₁ k i| ≤ K_γ * (s₂ - s₁)) ∧
      (∀ k m, |ψF s₂ k m - ψF s₁ k m| ≤ K_ψ * (s₂ - s₁)) := by
    intro s₁ s₂ hs₁_low hs₁₂ hs₂B hdiff; have hs₁ : 0 < s₁ := by linarith
    have hratio : s₂ / s₁ ≤ 1 + 1 / (2 * (1 + M)) := by
      rw [show s₂ / s₁ = 1 + (s₂ - s₁) / s₁ by field_simp [hs₁.ne']; ring]
      have h1 := div_le_div₀ (by positivity) (hdiff.trans (min_le_right _ _))
        (by positivity) hs₁_low
      have h2 : (s₀ / (4 * (1 + M))) / (s₀ / 2) = 1 / (2 * (1 + M)) := by
        field_simp [hs₀.ne', (by linarith : (0 : ℝ) < 1 + M).ne']; ring
      linarith
    have hγ_cmp := cdsGammaFixedPoint_smul_ratio_bounds FR UT hΩ hσ hQ hcQ hcU hcG hMR_nn hs₁ hs₁₂
      (hQ_le_cQ s₁ ⟨hs₁.le, hs₁₂.trans hs₂B⟩) hU_le (hgain_le_cG s₁) (hgain_le_cG s₂)
      (hR_le_MR s₁ ⟨hs₁.le, hs₁₂.trans hs₂B⟩) (hR_le_MR s₂ ⟨(lt_of_lt_of_le hs₁ hs₁₂).le, hs₂B⟩)
      hratio
    dsimp only at hγ_cmp; set α := s₂ / s₁; set κ := 1 + 2 * (1 + M) * (α - 1)
    have hα_ge : 1 ≤ α := (one_le_div hs₁).2 hs₁₂
    have hκ_ge : 1 ≤ κ := by
      dsimp only [κ]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * (1 + M)) (sub_nonneg.2 hα_ge)]
    have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge
    have hαm1 : α - 1 ≤ (2 / s₀) * (s₂ - s₁) := by
      rw [show α - 1 = (s₂ - s₁) / s₁ by dsimp only [α]; field_simp [hs₁.ne'], div_eq_mul_inv,
        mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((inv_anti₀ (by positivity) hs₁_low).trans_eq (by field_simp [hs₀.ne'])) (sub_nonneg.2 hs₁₂)
    have hκm1 : κ - 1 ≤ 2 * (1 + M) * (2 / s₀) * (s₂ - s₁) := by
      have := mul_le_mul_of_nonneg_left hαm1 (by positivity : 0 ≤ 2 * (1 + M))
      dsimp only [κ]; linarith
    have h1mκinv := one_sub_inv_le_sub_one hκ_ge
    have hγ₁_nn := cdsGammaFixedPoint_nonneg FR UT hΩ hσ (fun k' ↦ (s₁ : ℂ) • Q k')
    have hγ₂_nn := cdsGammaFixedPoint_nonneg FR UT hΩ hσ (fun k' ↦ (s₂ : ℂ) • Q k')
    refine ⟨fun k i ↦ ?_, fun k m ↦ ?_⟩
    · have hb := hγ_cmp k i
      have hmul : (κ - 1) * γF s₁ k i ≤ K_γ * (s₂ - s₁) := by
        have := mul_le_mul hκm1 (cdsGammaFixedPoint_le_uniform FR UT hΩ hσ Q s₁ k i) (hγ₁_nn k i)
          (by positivity)
        dsimp only [K_γ, γF]; linarith
      rw [abs_le]; exact ⟨by nlinarith [hb.1, hγ₁_nn k i], by linarith [hb.2]⟩
    · have hsc (Q' : ∀ k', Matrix (Fin (n k')) (Fin (n k')) ℂ) (γ : Fin K → Fin N → ℝ)
          (hγ : ∀ k' i, 0 ≤ γ k' i) : κ⁻¹ * cdsPsiGeneral UT Ω Q' γ k m ≤
          cdsPsiGeneral UT Ω Q' (fun k' i ↦ κ * γ k' i) k m := by
        rcases eq_or_lt_of_le hκ_ge with h1 | hlt
        · rw [← h1]; simp
        · exact cdsPsiGeneral_scalable_lower UT hΩ Q' hγ hlt k m
      have hψ₁_nn := cdsPsiFixedPoint_nonneg FR UT hΩ hσ (fun k' ↦ (s₁ : ℂ) • Q k') k m
      have hψ₁_le : ψF s₁ k m ≤ ψMax :=
        (cdsPsiGeneral_smul_cov_le_quad UT hΩ hQ hγ₁_nn hs₁.le k m).trans
          (hψ_bound s₁ ⟨hs₁.le, hs₁₂.trans hs₂B⟩ k m)
      have hψ12_nn := cdsPsiGeneral_nonneg UT hΩ (fun k' ↦ (s₁ : ℂ) • Q k') hγ₂_nn k m
      have hψ12_le : cdsPsiGeneral UT Ω (fun k' ↦ (s₁ : ℂ) • Q k') (γF s₂) k m ≤ ψMax :=
        (cdsPsiGeneral_smul_cov_le_quad UT hΩ hQ hγ₂_nn hs₁.le k m).trans
          (hψ_bound s₁ ⟨hs₁.le, hs₁₂.trans hs₂B⟩ k m)
      have hlow : κ⁻¹ * ψF s₁ k m ≤ ψF s₂ k m := by
        dsimp only [ψF]; rw [cdsPsiFixedPoint_def, cdsPsiFixedPoint_def]
        exact (mul_le_mul_of_nonneg_left
          (cdsPsiGeneral_smul_cov_scale_bounds UT hΩ hQ hγ₁_nn hs₁ hs₁₂ k m).1
          (inv_nonneg.2 hκ_pos.le)).trans ((hsc _ _ hγ₁_nn).trans
            (cdsPsiGeneral_antitone UT hΩ _ hγ₂_nn (fun k' i ↦ (hγ_cmp k' i).2) k m))
      have hhigh1 : ψF s₂ k m ≤
          α * cdsPsiGeneral UT Ω (fun k' ↦ (s₁ : ℂ) • Q k') (γF s₂) k m :=
        (cdsPsiGeneral_smul_cov_scale_bounds UT hΩ hQ hγ₂_nn hs₁ hs₁₂ k m).2
      have hhigh2 : cdsPsiGeneral UT Ω (fun k' ↦ (s₁ : ℂ) • Q k') (γF s₂) k m ≤
          κ * ψF s₁ k m := by
        have h := mul_le_mul_of_nonneg_left
          ((hsc (fun k' ↦ (s₁ : ℂ) • Q k') _ hγ₂_nn).trans
            (cdsPsiGeneral_antitone UT hΩ (fun k' ↦ (s₁ : ℂ) • Q k') hγ₁_nn
              (fun k' i ↦ by
                have h' := mul_le_mul_of_nonneg_left (hγ_cmp k' i).1 hκ_pos.le
                rwa [← mul_assoc, mul_inv_cancel₀ hκ_pos.ne', one_mul] at h') k m)) hκ_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hκ_pos.ne', one_mul] at h
      have hbd : (α - 1 + (κ - 1)) * ψMax ≤ K_ψ * (s₂ - s₁) := by
        have := mul_le_mul_of_nonneg_right (add_le_add hαm1 hκm1) hψMax_nn
        dsimp only [K_ψ]; linarith
      rw [abs_le]; exact ⟨by nlinarith, by nlinarith⟩
  have hε₁ : ε ≤ s₀ / 2 := min_le_left _ _
  rcases le_total s₀ s with hle | hle
  · have h := hordered s₀ s (by linarith) hle (by dsimp only [B]; linarith [(abs_lt.1 hs).2])
      (by linarith [(abs_lt.1 hs).2])
    rw [abs_of_nonneg (sub_nonneg.2 hle)]; exact ⟨fun k i ↦ (h.1 k i).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hle)),
      fun k m ↦ (h.2 k m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 hle))⟩
  · have h := hordered s s₀ (by linarith [(abs_lt.1 hs).1]) hle (by dsimp only [B]; linarith)
      (by linarith [(abs_lt.1 hs).1])
    rw [abs_sub_comm s s₀, abs_of_nonneg (sub_nonneg.2 hle)]
    refine ⟨fun k i ↦ ?_, fun k m ↦ ?_⟩
    · rw [abs_sub_comm]
      exact (h.1 k i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hle))
    · rw [abs_sub_comm]
      exact (h.2 k m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 hle))
end LocalLipschitz

/-! ### 3. Exact `s`-derivative and continuity of `cdsJointDE` -/

private lemma re_trace_rank1Cov_mul_eq {L N : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ)
    (ω : Fin N → ℝ) (B : Matrix (Fin L) (Fin L) ℂ) : (rank1Cov FR ω * B).trace.re =
      ∑ i : Fin N, ω i * (star (FR.col i) ⬝ᵥ (B *ᵥ FR.col i)).re := by
  have htr : (rank1Cov FR ω * B).trace =
      ∑ i : Fin N, (ω i : ℂ) * (star (FR.col i) ⬝ᵥ (B *ᵥ FR.col i)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rank1Cov_apply, dotProduct,
      Matrix.mulVec, Matrix.col_apply, Pi.star_apply, Complex.star_def, Finset.sum_mul,
      Finset.mul_sum]
    refine (Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_comm).trans ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun l₂ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ by ring)
  rw [htr, Complex.re_sum]; exact Finset.sum_congr rfl fun i _ ↦ Complex.re_ofReal_mul _ _

private lemma re_trace_inv_sand_diagonal_eq {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    {s : ℝ} (hs : 0 < s) (k : Fin K) (d : Fin (n k) → ℝ) :
    let S := CFC.sqrt (Q k)
    let γ := cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (s : ℂ) • Q k')
    let ψ := cdsPsiFixedPoint FR UT Ω σsq (fun k' ↦ (s : ℂ) • Q k')
    let A₀ := S * ((s : ℂ) • cdsXiGeneral UT Ω γ k) * S
    ((1 + A₀)⁻¹ *
        (S * (UT k * Matrix.diagonal (fun m ↦ (d m : ℂ)) * (UT k)ᴴ) * S)).trace.re =
      s⁻¹ * ∑ m : Fin (n k), d m * ψ k m := by
  intro S γ ψ A₀
  have hQ_s : ∀ k', ((s : ℂ) • Q k').PosSemidef := fun k' ↦ posSemidef_smul_real (hQ k') hs.le
  have hγ_nn := cdsGammaFixedPoint_nonneg FR UT hΩ hσ (fun k' ↦ (s : ℂ) • Q k')
  set D := Matrix.diagonal (fun m ↦ (d m : ℂ))
  set M := ((s : ℂ) • Q k) * (1 + cdsXiGeneral UT Ω γ k * ((s : ℂ) • Q k))⁻¹
  rw [show ((1 + A₀)⁻¹ * (S * (UT k * D * (UT k)ᴴ) * S)).trace =
      (D * ((UT k)ᴴ * (S * (1 + A₀)⁻¹ * S) * UT k)).trace by
    rw [show (1 + A₀)⁻¹ * (S * (UT k * D * (UT k)ᴴ) * S) =
      ((1 + A₀)⁻¹ * S * UT k) * (D * (UT k)ᴴ * S) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc],
    show S * (1 + A₀)⁻¹ * S = ((s⁻¹ : ℝ) : ℂ) • M by
      dsimp only [M]; rw [push_through_sqrt (hQ k) (cdsXiGeneral_posSemidef UT hΩ hγ_nn k) hs.le,
        smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_smul],
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  congr 1
  simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
    Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (d m * ·) ?_
  have hquad : ((UT k)ᴴ * M * UT k) m m =
      star ((UT k).col m) ⬝ᵥ (M *ᵥ (UT k).col m) := by
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.col_apply, Pi.star_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by ring)
  rw [hquad]
  exact (cdsPsiGeneral_eq_trace UT hΩ hQ_s hγ_nn k m).1.symm

/-- **Exact `s`-derivative of `cdsJointDE` along `t ↦ (t : ℂ) • Q k`**: by stationarity of the
auxiliary variational functional at `(γ*(s), ψ*(s))` together with local Lipschitz stability of the
fixed point, the derivative at every `s > 0` equals
`s⁻¹ * ∑ k, ∑ i, ∑ m, Ω k i m * γ*(s)_{k,i} * ψ*(s)_{k,m}`. -/
theorem hasDerivAt_cdsJointDE_smul {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    {s : ℝ} (hs : 0 < s) : HasDerivAt
      (fun t : ℝ ↦ cdsJointDE FR UT Ω σsq (fun k ↦ (t : ℂ) • Q k))
      (s⁻¹ * ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m *
          cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (s : ℂ) • Q k') k i *
          cdsPsiFixedPoint FR UT Ω σsq (fun k' ↦ (s : ℂ) • Q k') k m)
      s := by
  let S (k : Fin K) := CFC.sqrt (Q k)
  let X := ℝ × (Fin K → Fin N → ℝ) × (∀ k : Fin K, Fin (n k) → ℝ)
  let γStar (t : ℝ) := cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (t : ℂ) • Q k')
  let ψStar (t : ℝ) := cdsPsiFixedPoint FR UT Ω σsq (fun k' ↦ (t : ℂ) • Q k')
  let p (t : ℝ) : X := (t, γStar t, ψStar t); let p₀ : X := p s
  let Afun (k : Fin K) (x : X) := S k * ((x.1 : ℂ) • cdsXiGeneral UT Ω x.2.1 k) * S k
  let Rfun (x : X) := cdsRMat FR Ω σsq x.2.2
  let Φ (x : X) : ℝ := ∑ k : Fin K, Matrix.posLogDet (Afun k x) + Matrix.posLogDet (Rfun x) -
    ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), x.2.1 k i * Ω k i m * x.2.2 k m
  have hΦ_eq (t : ℝ) : Φ (p t) = cdsJointDE FR UT Ω σsq (fun k ↦ (t : ℂ) • Q k) := by
    rw [cdsJointDE_def]; dsimp only [Φ, p, Afun, Rfun, γStar, ψStar]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.posLogDet_def, Matrix.posLogDet_def]; congr 2
    rw [Matrix.mul_assoc (S k), Matrix.det_one_add_mul_comm (S k), Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self (Q k) (hQ k).nonneg, Matrix.smul_mul, Matrix.mul_smul]
  let pr1 : X →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let pr2 : X →L[ℝ] (Fin K → Fin N → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin K → Fin N → ℝ) _).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let pr3 : X →L[ℝ] (∀ k : Fin K, Fin (n k) → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin K → Fin N → ℝ) _).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let xiCLM (k : Fin K) : (Fin K → Fin N → ℝ) →L[ℝ] Matrix (Fin (n k)) (Fin (n k)) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun γ ↦ cdsXiGeneral UT Ω γ k
        map_add' := fun γ₁ γ₂ ↦ by
          simp only [cdsXiGeneral_def, ← Matrix.mul_add, ← Matrix.add_mul]
          congr 2; ext a b; by_cases hab : a = b
          · subst hab; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, cdsGain_def,
              Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add]
          · simp [hab]
        map_smul' := fun r γ ↦ by
          simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
          exact cdsXiGeneral_smul_gamma UT Ω r γ k }
  let sandCLM (k : Fin K) :
      Matrix (Fin (n k)) (Fin (n k)) ℂ →L[ℝ] Matrix (Fin (n k)) (Fin (n k)) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ S k * M * S k
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r M ↦ by
          simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
            Matrix.mul_smul, Matrix.smul_mul] }
  let rCLM : (∀ k : Fin K, Fin (n k) → ℝ) →L[ℝ] Matrix (Fin L) (Fin L) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ψ ↦ cdsRMat FR Ω σsq ψ
        map_add' := fun ψ₁ ψ₂ ↦ cdsRMat_add FR Ω σsq ψ₁ ψ₂
        map_smul' := fun r ψ ↦ by
          simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
          exact cdsRMat_smul FR Ω σsq r ψ }
  have hA_fderiv (k : Fin K) : HasFDerivAt (Afun k)
      ((sandCLM k).comp (s • ((xiCLM k).comp pr2) + pr1.smulRight (xiCLM k (γStar s)))) p₀ := by
    have hsmul : HasFDerivAt (fun x : X ↦ pr1 x • ((xiCLM k).comp pr2) x)
        (pr1 p₀ • ((xiCLM k).comp pr2) + pr1.smulRight (((xiCLM k).comp pr2) p₀)) p₀ :=
      pr1.hasFDerivAt.smul ((xiCLM k).comp pr2).hasFDerivAt
    rw [show Afun k = fun x : X ↦ sandCLM k (pr1 x • ((xiCLM k).comp pr2) x) by
      funext x; ext a b
      change (S k * ((x.1 : ℂ) • cdsXiGeneral UT Ω x.2.1 k) * S k) a b =
        (S k * ((x.1 : ℝ) • cdsXiGeneral UT Ω x.2.1 k) * S k) a b
      simp [Matrix.mul_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]]
    exact (sandCLM k).hasFDerivAt.comp p₀ hsmul
  have hterm1 := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ (hasFDerivAt_posLogDet (by
      dsimp only [Afun, p₀, p]; rw [Matrix.mul_smul, Matrix.smul_mul]
      have hS_h : (S k)ᴴ = S k := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Q k))).1.eq
      exact posSemidef_smul_real (by
        simpa only [hS_h] using (cdsXiGeneral_posSemidef UT hΩ
          (cdsGammaFixedPoint_nonneg FR UT hΩ hσ _) k).mul_mul_conjTranspose_same (S k))
        hs.le)).comp p₀ (hA_fderiv k)
  have hterm2 := (hasFDerivAt_posLogDet
    (cdsRMat_posSemidef FR hΩ hσ.le (cdsPsiFixedPoint_nonneg FR UT hΩ hσ _))).comp p₀
    (rCLM.comp pr3).hasFDerivAt
  let evγ (k : Fin K) (i : Fin N) : X →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.proj (R := ℝ) k)).comp pr2
  let evψ (k : Fin K) (m : Fin (n k)) : X →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) m).comp (ContinuousLinearMap.proj (R := ℝ) k)).comp pr3
  have hterm3 : HasFDerivAt (fun x : X ↦
      ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), x.2.1 k i * Ω k i m * x.2.2 k m)
      (∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
        ((γStar s k i * Ω k i m) • evψ k m + (ψStar s k m * Ω k i m) • evγ k i)) p₀ :=
    HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun m _ ↦
      (((evγ k i).hasFDerivAt.mul_const (Ω k i m)).mul (evψ k m).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun dx ↦ by
          simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [show evγ k i p₀ = γStar s k i from rfl, show evψ k m p₀ = ψStar s k m from rfl]; ring)
  set D : ℝ := s⁻¹ * ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
    Ω k i m * γStar s k i * ψStar s k m
  have hΦ_fderiv : HasFDerivAt Φ (D • pr1) p₀ := by
    refine ((hterm1.add hterm2).sub hterm3).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dt, dγ, dψ⟩ ↦ ?_)
    have h1_eval : ∑ k : Fin K, ((1 + Afun k p₀)⁻¹ *
          sandCLM k (s • xiCLM k dγ + dt • xiCLM k (γStar s))).trace.re =
        dt * D + ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), dγ k i * Ω k i m * ψStar s k m := by
      have hper (k : Fin K) : ((1 + Afun k p₀)⁻¹ *
            sandCLM k (s • xiCLM k dγ + dt • xiCLM k (γStar s))).trace.re =
            dt * (s⁻¹ * ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m * γStar s k i * ψStar s k m) +
            ∑ i : Fin N, ∑ m : Fin (n k), dγ k i * Ω k i m * ψStar s k m := by
        have hdiag : Matrix.diagonal (fun m : Fin (n k) ↦
              ((s * cdsGain Ω dγ k m + dt * cdsGain Ω (γStar s) k m : ℝ) : ℂ)) =
            (s : ℂ) • Matrix.diagonal (fun m : Fin (n k) ↦ (cdsGain Ω dγ k m : ℂ)) +
              (dt : ℂ) • Matrix.diagonal (fun m : Fin (n k) ↦ (cdsGain Ω (γStar s) k m : ℂ)) := by
          ext a b; by_cases hab : a = b <;> simp [hab]
        rw [show s • xiCLM k dγ + dt • xiCLM k (γStar s) =
              UT k * Matrix.diagonal (fun m : Fin (n k) ↦
                ((s * cdsGain Ω dγ k m + dt * cdsGain Ω (γStar s) k m : ℝ) : ℂ)) *
                (UT k)ᴴ by
          change (s : ℝ) • cdsXiGeneral UT Ω dγ k +
            (dt : ℝ) • cdsXiGeneral UT Ω (γStar s) k = _
          simp only [hdiag, cdsXiGeneral_def, RCLike.real_smul_eq_coe_smul (K := ℂ),
            Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]; rfl]
        change ((1 + Afun k p₀)⁻¹ *
          (S k * (UT k * Matrix.diagonal _ * (UT k)ᴴ) * S k)).trace.re = _
        rw [re_trace_inv_sand_diagonal_eq FR UT hΩ hσ hQ hs k]
        simp only [cdsGain_def, add_mul, Finset.sum_mul, Finset.mul_sum, mul_add,
          Finset.sum_add_distrib]
        rw [add_comm]; congr 1
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun m _ ↦ by dsimp only [ψStar]; ring
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun m _ ↦ by dsimp only [ψStar]; field_simp [hs.ne']
      simp_rw [hper, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have h2_eval : ((1 + Rfun p₀)⁻¹ * rCLM dψ).trace.re =
        ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), γStar s k i * Ω k i m * dψ k m := by
      rw [Matrix.trace_mul_comm]; change (cdsRMat FR Ω σsq dψ * (1 + Rfun p₀)⁻¹).trace.re = _
      rw [cdsRMat_def, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [re_trace_rank1Cov_mul_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfp : γStar s k i = σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ
          ((1 + Rfun p₀)⁻¹ *ᵥ (FR k).col i)).re := by
        simpa only [γStar, Rfun, p₀, p, cdsPsiMat_def] using
          cdsGammaFixedPoint_eq FR UT hΩ hσ (fun k' ↦ (s : ℂ) • Q k') k i
      rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [hfp]; ring
    have h3_eval : (∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
        (γStar s k i * Ω k i m * dψ k m + ψStar s k m * Ω k i m * dγ k i)) =
        (∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), γStar s k i * Ω k i m * dψ k m) +
        (∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), dγ k i * Ω k i m * ψStar s k m) := by
      simp_rw [Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun m _ ↦ by ring
    simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_sum, ContinuousLinearMap.coe_comp,
      FunLike.coe_smul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      Function.comp_apply, smul_eq_mul, evγ, evψ, pr1, pr2, pr3, posLogDetFDerivCLM]
    change (∑ k : Fin K,
        ((1 + Afun k p₀)⁻¹ * sandCLM k (s • xiCLM k dγ + dt • xiCLM k (γStar s))).trace.re +
        ((1 + Rfun p₀)⁻¹ * rCLM dψ).trace.re -
        ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
          (γStar s k i * Ω k i m * dψ k m + ψStar s k m * Ω k i m * dγ k i)) = D * dt
    rw [h1_eval, h2_eval, h3_eval]; ring
  obtain ⟨δ, C, hδ_pos, _, hlip⟩ := cdsFixedPoint_local_lipschitz FR UT hΩ hσ hQ hs
  have hp_bigo : (fun t : ℝ ↦ p t - p₀) =O[𝓝 s] (fun t : ℝ ↦ t - s) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨max 1 C, Metric.eventually_nhds_iff.2 ⟨δ, hδ_pos, fun t ht ↦ ?_⟩⟩
    rw [Real.dist_eq] at ht; have hl := hlip t ht
    have hM1 : 0 ≤ max 1 C := le_trans zero_le_one (le_max_left 1 C)
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 C)) (max_le ?_ ?_)
    · exact (pi_norm_le_iff_of_nonneg (mul_nonneg hM1 (norm_nonneg _))).2 fun k ↦
        (pi_norm_le_iff_of_nonneg (mul_nonneg hM1 (norm_nonneg _))).2 fun i ↦
          (hl.1 k i).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (abs_nonneg _))
    · exact (pi_norm_le_iff_of_nonneg (mul_nonneg hM1 (norm_nonneg _))).2 fun k ↦
        (pi_norm_le_iff_of_nonneg (mul_nonneg hM1 (norm_nonneg _))).2 fun m ↦
          (hl.2 k m).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (abs_nonneg _))
  have hp_cont : Tendsto p (𝓝 s) (𝓝 p₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_zero] using (hp_bigo.trans_tendsto (by
      simpa only [id_eq, sub_self] using (tendsto_id (x := 𝓝 s)).sub_const s)).norm
  rw [hasDerivAt_iff_isLittleO]
  refine ((hΦ_fderiv.isLittleO.comp_tendsto hp_cont).trans_isBigO hp_bigo).congr'
    (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  change Φ (p t) - Φ (p s) - D * (t - s) =
    cdsJointDE FR UT Ω σsq (fun k ↦ (t : ℂ) • Q k) -
      cdsJointDE FR UT Ω σsq (fun k ↦ (s : ℂ) • Q k) - (t - s) * D
  rw [hΦ_eq t, hΦ_eq s, mul_comm]

/-- **Continuity of `s ↦ cdsJointDE FR UT Ω σsq (fun k ↦ (s : ℂ) • Q k)` on `[0, ∞)`**. -/
theorem continuousOn_cdsJointDE_smul {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    ContinuousOn (fun s : ℝ ↦
      cdsJointDE FR UT Ω σsq (fun k ↦ (s : ℂ) • Q k)) (Set.Ici 0) := by
  intro s hs; rcases eq_or_lt_of_le (Set.mem_Ici.1 hs) with rfl | hs_pos
  · rw [ContinuousWithinAt, show cdsJointDE FR UT Ω σsq (fun k ↦ ((0 : ℝ) : ℂ) • Q k) = 0
      by rw [show (fun k ↦ ((0 : ℝ) : ℂ) • Q k) = 0 by funext k; simp, cdsJointDE_zero_cov]]
    let γMax : ℝ := σsq⁻¹ * ∑ k : Fin K, ∑ i : Fin N, (star ((FR k).col i) ⬝ᵥ (FR k).col i).re
    let C₁ : ℝ := ∑ k : Fin K,
      ((∑ m : Fin (n k), ∑ i : Fin N, Ω k i m * γMax) *
        (UT k * (UT k)ᴴ).trace.re * (Q k).trace.re)
    let C₂ : ℝ := (cdsRMat FR Ω σsq
      (fun k m ↦ (star ((UT k).col m) ⬝ᵥ (Q k *ᵥ (UT k).col m)).re)).trace.re
    have hupper : ∀ t ∈ Set.Ici (0 : ℝ),
        0 ≤ cdsJointDE FR UT Ω σsq (fun k ↦ (t : ℂ) • Q k) ∧
        cdsJointDE FR UT Ω σsq (fun k ↦ (t : ℂ) • Q k) ≤ t * (C₁ + C₂) := by
      intro t ht
      have ht_nn : 0 ≤ t := Set.mem_Ici.1 ht
      refine ⟨cdsJointDE_nonneg FR UT hΩ hσ fun k ↦ posSemidef_smul_real (hQ k) ht_nn, ?_⟩
      rw [cdsJointDE_def]
      have hγ_nn := cdsGammaFixedPoint_nonneg FR UT hΩ hσ (fun k ↦ (t : ℂ) • Q k)
      have hψ_nn := cdsPsiFixedPoint_nonneg FR UT hΩ hσ (fun k ↦ (t : ℂ) • Q k)
      have hsum3_nn : 0 ≤ ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
          cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (t : ℂ) • Q k') k i * Ω k i m *
            cdsPsiFixedPoint FR UT Ω σsq (fun k' ↦ (t : ℂ) • Q k') k m :=
        Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦
          mul_nonneg (mul_nonneg (hγ_nn k i) (hΩ k i m)) (hψ_nn k m)
      have hsum1_le : ∑ k : Fin K, Matrix.posLogDet (cdsXiGeneral UT Ω
            (cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (t : ℂ) • Q k')) k *
              ((t : ℂ) • Q k)) ≤ t * C₁ := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_; set S := CFC.sqrt (Q k)
        set γt := cdsGammaFixedPoint FR UT Ω σsq (fun k' ↦ (t : ℂ) • Q k')
        set Ξ := cdsXiGeneral UT Ω γt k
        have hsq : S * S = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ k).nonneg
        have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Q k))).1.eq
        have hΞ := cdsXiGeneral_posSemidef UT hΩ hγ_nn k
        have hSΞS : (S * Ξ * S).PosSemidef := by
          simpa only [hS] using hΞ.mul_mul_conjTranspose_same S
        rw [Matrix.posLogDet_def, show (1 + Ξ * ((t : ℂ) • Q k)).det =
          (1 + (t : ℂ) • (S * Ξ * S)).det
          by rw [show Ξ * ((t : ℂ) • Q k) = (((t : ℂ) • Ξ) * S) * S by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hsq],
              Matrix.det_one_add_mul_comm (((t : ℂ) • Ξ) * S) S]
             simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc], ← Matrix.posLogDet_def]
        have h1 := (posSemidef_smul_real hSΞS ht_nn).posLogDet_le_re_trace
        rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
        have htr_le : (S * Ξ * S).trace.re ≤ Ξ.trace.re * (Q k).trace.re := by
          simpa only [hS, hsq] using
            posSemidef_trace_conjTranspose_mul_le (posSemidef_le_trace_smul_one hΞ) S
        have hD_le : (((∑ m : Fin (n k), ∑ i : Fin N, Ω k i m * γMax : ℝ) : ℂ) •
            (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
            Matrix.diagonal (fun m ↦ (cdsGain Ω γt k m : ℂ))).PosSemidef := by
          rw [show ((∑ m : Fin (n k), ∑ i : Fin N, Ω k i m * γMax : ℝ) : ℂ) •
              (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
              Matrix.diagonal (fun m ↦ (cdsGain Ω γt k m : ℂ)) =
              Matrix.diagonal fun m : Fin (n k) ↦
                (((∑ m' : Fin (n k), ∑ i : Fin N, Ω k i m' * γMax) - cdsGain Ω γt k m : ℝ) : ℂ)
              by ext a b; by_cases hab : a = b <;> simp [hab]]
          refine Matrix.posSemidef_diagonal_iff.2 fun m ↦ RCLike.ofReal_nonneg.2 (sub_nonneg.2 ?_)
          rw [cdsGain_def]
          refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (cdsGammaFixedPoint_le_uniform FR UT hΩ hσ Q t k i) (hΩ k i m)).trans ?_
          exact Finset.single_le_sum (f := fun m' ↦ ∑ i : Fin N, Ω k i m' * γMax)
            (fun m' _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΩ k i m') (by
              dsimp only [γMax]; exact mul_nonneg (inv_nonneg.2 hσ.le)
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  re_dotProduct_self_nonneg _))) (Finset.mem_univ m)
        have hXi_tr : Ξ.trace.re ≤
            (∑ m : Fin (n k), ∑ i : Fin N, Ω k i m * γMax) * (UT k * (UT k)ᴴ).trace.re := by
          simpa only [Ξ, cdsXiGeneral_def, Matrix.conjTranspose_conjTranspose] using
            posSemidef_trace_conjTranspose_mul_le hD_le (UT k)ᴴ
        have h2 := mul_le_mul_of_nonneg_left htr_le ht_nn
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXi_tr ht_nn)
          (re_trace_nonneg_of_posSemidef (hQ k)).1
        linarith
      have hR_le : Matrix.posLogDet (cdsRMat FR Ω σsq
          (cdsPsiFixedPoint FR UT Ω σsq (fun k' ↦ (t : ℂ) • Q k'))) ≤ t * C₂ := by
        have h1 := (cdsRMat_posSemidef FR hΩ hσ.le hψ_nn).posLogDet_le_re_trace
        have htr := (re_trace_nonneg_of_posSemidef (cdsRMat_sub_posSemidef FR hΩ hσ.le fun k m ↦
          cdsPsiGeneral_smul_cov_le_quad UT hΩ hQ hγ_nn ht_nn k m)).1
        rw [cdsRMat_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
          Complex.re_ofReal_mul] at htr
        rw [cdsPsiFixedPoint_def] at h1 ⊢; linarith
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [id_eq, zero_mul] using ((continuousWithinAt_id (s := Set.Ici (0 : ℝ))
        (x := (0 : ℝ))).mul_const (C₁ + C₂)).tendsto)
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hupper t ht).1)
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hupper t ht).2)
  · exact (hasDerivAt_cdsJointDE_smul FR UT hΩ hσ hQ hs_pos).continuousAt.continuousWithinAt

end ParameterCalculus

/-! ### 4. Concrete `Fin 2` witness -/

/-- **Concrete `Fin 2` CDS stability witness**: on a symmetric two-user `2 × 2` system with
Hadamard unitary transmit eigenbases `UT` and transmit covariance `Q k = (2 / 3) • I₂`, verifies
unitary transmit-basis invariance `cdsJointDE_eq_unitary_conj` and the exact `s`-derivative
`hasDerivAt_cdsJointDE_smul` at `s = 1` for `UT` (with derivative value `1`). -/
private theorem exists_cdsParameterCalculus_witness :
    Nontrivial (Fin 2) ∧
      let FR : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
      let Ω : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 1]]
      let U : Matrix (Fin 2) (Fin 2) ℂ :=
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]]
      let UT : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ U
      let Q : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ ((2 / 3 : ℝ) : ℂ) • 1
      cdsJointDE FR UT Ω 1 Q = cdsJointDE FR (fun _ ↦ 1) Ω 1 (fun k ↦ (UT k)ᴴ * Q k * UT k) ∧
        HasDerivAt (fun t : ℝ ↦ cdsJointDE FR UT Ω 1 (fun k ↦ (t : ℂ) • Q k)) 1 1 := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set FR : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  set Ω : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 1]]
  set U : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]]
  set UT : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ U
  set Q : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ ((2 / 3 : ℝ) : ℂ) • 1
  have hΩ : ∀ k i m, 0 ≤ Ω k i m := fun k i m ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases m <;> norm_num [Ω]
  have hQ : ∀ k, (Q k).PosSemidef :=
    fun _ ↦ posSemidef_smul_real Matrix.PosSemidef.one (by norm_num)
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2⁻¹ : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun _ ↦ by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [UT, U, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      ring_nf <;> norm_num [hsq2]
  refine ⟨cdsJointDE_eq_unitary_conj FR hUT hΩ zero_lt_one hQ, ?_⟩
  have hUU : ∀ k, UT k * (UT k)ᴴ = 1 := fun k ↦ by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 (hUT k)
  have hQ1 : (fun k' : Fin 2 ↦ ((1 : ℝ) : ℂ) • Q k') = fun k' ↦ UT k' *
      Matrix.diagonal (fun _ : Fin 2 ↦ ((2 / 3 : ℝ) : ℂ)) * (UT k')ᴴ := by
    funext k'
    rw [show Matrix.diagonal (fun _ : Fin 2 ↦ ((2 / 3 : ℝ) : ℂ)) =
        ((2 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
      ext a b; fin_cases a <;> fin_cases b <;> simp,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU k']
    simp [Q]
  have hp : ∀ (_ : Fin 2) (_ : Fin 2), (0 : ℝ) ≤ 2 / 3 := fun _ _ ↦ by norm_num
  have hγ_diag : cdsDiagFixedPoint FR Ω 1 (fun _ _ ↦ 2 / 3) = fun _ _ ↦ 1 / 2 := by
    refine (existsUnique_cdsDiagFixedPoint FR hΩ zero_lt_one hp).unique
      ⟨cdsDiagFixedPoint_nonneg FR hΩ zero_lt_one hp, cdsDiagFixedPoint_eq FR hΩ zero_lt_one hp⟩
      ⟨fun _ _ ↦ by norm_num, fun k i ↦ ?_⟩
    have hR : cdsRMat FR Ω 1 (cdsDiagPsi (fun _ _ ↦ 2 / 3) Ω (fun _ _ ↦ 1 / 2)) = 1 := by
      rw [cdsRMat_def, Fin.sum_univ_two]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [rank1Cov_apply, Ω, FR, cdsDiagPsi_def, Fin.sum_univ_two] <;> norm_num
    rw [show (cdsPsiMat FR Ω 1 (cdsDiagPsi (fun _ _ ↦ 2 / 3) Ω (fun _ _ ↦ 1 / 2)))⁻¹ =
        ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [cdsPsiMat_def, hR]; apply Matrix.inv_eq_right_inv
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num]
    fin_cases k <;> fin_cases i <;> simp [FR, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hval : (1 : ℝ)⁻¹ * ∑ k : Fin 2, ∑ i : Fin 2, ∑ m : Fin 2, Ω k i m *
      cdsGammaFixedPoint FR UT Ω 1 (fun k' ↦ ((1 : ℝ) : ℂ) • Q k') k i *
      cdsPsiFixedPoint FR UT Ω 1 (fun k' ↦ ((1 : ℝ) : ℂ) • Q k') k m = 1 := by
    rw [hQ1, cdsGammaFixedPoint_eq_of_diagonal FR hUT hΩ zero_lt_one hp,
      cdsPsiFixedPoint_eq_of_diagonal FR hUT hΩ zero_lt_one hp, cdsDiagPsiFixedPoint_def, hγ_diag]
    simp [cdsDiagPsi_def, Fin.sum_univ_two, Ω]; norm_num
  simpa only [hval] using hasDerivAt_cdsJointDE_smul FR UT hΩ zero_lt_one hQ zero_lt_one

end PaperLib.InformationTheory

end
