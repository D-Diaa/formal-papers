module

public import PaperLib.InformationTheory.MimoCapacity.Weichselberger
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.InformationTheory.MimoCapacity.Basic
import PaperLib.InformationTheory.MimoCapacity.CdsFixedPoint
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Parameter Continuity and Exact Differentiation for Weichselberger Ergodic Sum-Rates

Establishes exact `s`-parameter continuity on `[0, 1]` and differentiation on `(0, ∞)` along
`s ↦ (s : ℂ) • Q k` for `InformationTheory.ergodicJointSumRate` via dominated convergence and
differentiation under the expectation sign, under standard Lean axioms.

## Main results

* `PaperLib.InformationTheory.continuousOn_ergodicJointSumRate_smul`,
  `PaperLib.InformationTheory.hasDerivAt_ergodicJointSumRate_smul`
  (`\label{thm:mimo-ergodic-smul-deriv}`).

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
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.Operator

namespace PaperLib.InformationTheory

/-! ### 1. Jacobi derivative of `Matrix.posLogDet` -/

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

/-! ### 2. Continuity and exact `s`-parameter calculus for `ergodicJointSumRate` -/

private def weichselbergerRecvMat {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ) (σsq : ℝ)
    (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (sample : WeichselbergerSample K N n) : Matrix (Fin L) (Fin L) ℂ :=
  ((σsq⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, weichselbergerChannel (FR k) 1 (Ωtilde k) (sample k) * Q k *
      (weichselbergerChannel (FR k) 1 (Ωtilde k) (sample k))ᴴ

private lemma hasDerivAt_posLogDet_smul {L : ℕ} {M : Matrix (Fin L) (Fin L) ℂ}
    (hM : M.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u : ℝ ↦ Matrix.posLogDet ((u : ℂ) • M))
      (((1 + (t : ℂ) • M)⁻¹ * M).trace.re) t := by
  have h : HasDerivAt (fun u : ℝ ↦ u • M) ((1 : ℝ) • M) t := (hasDerivAt_id t).smul_const M
  rw [one_smul] at h; exact (hasFDerivAt_posLogDet (posSemidef_smul_real hM ht)).comp_hasDerivAt t
    (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
      (RCLike.real_smul_eq_coe_smul (K := ℂ) u M).symm))

private lemma weichselbergerRecvMat_posSemidef {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k,
      (Q k).PosSemidef)
    (sample : WeichselbergerSample K N n) :
    (weichselbergerRecvMat FR Ωtilde σsq Q sample).PosSemidef :=
  posSemidef_smul_real
    (Matrix.posSemidef_sum Finset.univ fun k _ ↦ (hQ k).mul_mul_conjTranspose_same _)
    (inv_nonneg.2 hσ.le)

private lemma measurable_weichselbergerRecvMat {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    Measurable (weichselbergerRecvMat FR Ωtilde σsq Q) := by
  have hch (k : Fin K) (a : Fin L) (b : Fin (n k)) :
      Measurable fun sample : WeichselbergerSample K N n ↦
        weichselbergerChannel (FR k) 1 (Ωtilde k) (sample k) a b := by
    simp only [weichselbergerChannel_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun m _ ↦
      (measurable_const.mul (measurable_const.mul
        ((Matrix.measurable_apply (i := i) (j := m)).comp (measurable_pi_apply k)))).mul
        measurable_const
  rw [Matrix.measurable_iff]; intro a b
  simp only [weichselbergerRecvMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    Finset.measurable_sum Finset.univ fun x _ ↦
      (Finset.measurable_sum Finset.univ fun y _ ↦ (hch k a y).mul measurable_const).mul
        (continuous_star.measurable.comp (hch k b x)))

private lemma weichselbergerRecvMat_trace_integrable {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hQ : ∀ k, (Q k).PosSemidef) :
    Integrable (fun sample ↦ (weichselbergerRecvMat FR Ωtilde σsq Q sample).trace.re)
      (weichselbergerMeasure K N n) := by
  have hentry (k : Fin K) (i : Fin N) (j : Fin (n k)) :
      Integrable (fun sample : WeichselbergerSample K N n ↦ ‖sample k i j‖ ^ 2)
        (weichselbergerMeasure K N n) := by
    let E : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (Pi.single i (1 : ℂ))
    have hint_vec : Integrable (fun z : Fin N → ℂ ↦ ‖z i‖ ^ 2)
        (ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)) := by
      simp_rw [show ∀ z : Fin N → ℂ, ‖z i‖ ^ 2 = (star z ⬝ᵥ (E *ᵥ z)).re from fun z ↦ by
        rw [show star z ⬝ᵥ (E *ᵥ z) = star (z i) * z i by
          simp [E, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply],
          Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]]
      exact Complex.reCLM.integrable_comp
        (ProbabilityTheory.integrable_dotProduct_mulVec_standardComplexGaussianVector E)
    exact (measurePreserving_eval
      (fun k' ↦ ProbabilityTheory.standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k')))
      k).integrable_comp_of_integrable (MeasurePreserving.integrable_comp_of_integrable
        ⟨measurable_pi_iff.2 fun a ↦ Matrix.measurable_apply (i := a) (j := j),
          (ProbabilityTheory.hasLaw_col_standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))
            j).map_eq⟩ hint_vec)
  have hmeas := Complex.continuous_re.measurable.comp
    (continuous_id.matrix_trace.measurable.comp (measurable_weichselbergerRecvMat FR Ωtilde σsq Q))
  have hbound_int : Integrable (fun sample : WeichselbergerSample K N n ↦ σsq⁻¹ * ∑ k : Fin K,
        (Q k).trace.re * ((∑ l : Fin L, ∑ i : Fin N, ‖FR k l i‖ ^ 2) *
          (∑ i : Fin N, ∑ j : Fin (n k), (Ωtilde k i j) ^ 2 * ‖sample k i j‖ ^ 2)))
      (weichselbergerMeasure K N n) :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        (hentry k i j).const_mul _).const_mul _).const_mul _).const_mul _
  refine hbound_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun sample ↦ ?_)
  rw [Real.norm_of_nonneg (re_trace_nonneg_of_posSemidef
      (weichselbergerRecvMat_posSemidef FR Ωtilde hσ hQ sample)).1, weichselbergerRecvMat,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.trace_sum, Complex.re_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.2 hσ.le)
  set Hk := weichselbergerChannel (FR k) 1 (Ωtilde k) (sample k)
  have h1 : (Hk * Q k * Hkᴴ).trace.re ≤ (Q k).trace.re * (Hk * Hkᴴ).trace.re := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      posSemidef_trace_conjTranspose_mul_le (posSemidef_le_trace_smul_one (hQ k)) Hkᴴ
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (re_trace_nonneg_of_posSemidef (hQ k)).1)
  set W : Matrix (Fin N) (Fin (n k)) ℂ := Matrix.of fun i j ↦ (Ωtilde k i j : ℂ) * sample k i j
  have hHk_eq : Hk = FR k * W := by simp [Hk, W, weichselbergerChannel_def]
  rw [show (Hk * Hkᴴ).trace.re = ∑ l : Fin L, ∑ j : Fin (n k), ‖Hk l j‖ ^ 2 by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]]
  calc ∑ l : Fin L, ∑ j : Fin (n k), ‖Hk l j‖ ^ 2 ≤ ∑ l : Fin L, ∑ j : Fin (n k),
          (∑ i : Fin N, ‖FR k l i‖ ^ 2) * (∑ i : Fin N, ‖W i j‖ ^ 2) :=
        Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [hHk_eq, Matrix.mul_apply]
          exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ (norm_mul _ _).le)) 2).trans
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖FR k l i‖) (fun i ↦ ‖W i j‖))
    _ = (∑ l : Fin L, ∑ i : Fin N, ‖FR k l i‖ ^ 2) *
          (∑ j : Fin (n k), ∑ i : Fin N, ‖W i j‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [W, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, sq_abs]

private lemma ergodicJointSumRate_smul_eq {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (t : ℝ) :
    ergodicJointSumRate FR (fun _ ↦ 1) Ωtilde σsq (fun k ↦ (t : ℂ) • Q k) =
      ∫ sample, Matrix.posLogDet ((t : ℂ) • weichselbergerRecvMat FR Ωtilde σsq Q sample)
        ∂weichselbergerMeasure K N n := by
  rw [ergodicJointSumRate_def]
  refine integral_congr_ae (ae_of_all _ fun sample ↦ congrArg Matrix.posLogDet ?_)
  simp only [weichselbergerRecvMat, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
    smul_comm (t : ℂ), Complex.ofReal_inv]

private lemma integrable_posLogDet_smul_recvMat {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hQ : ∀ k, (Q k).PosSemidef) {t : ℝ} (ht : 0 ≤ t) : Integrable
      (fun sample ↦ Matrix.posLogDet ((t : ℂ) • weichselbergerRecvMat FR Ωtilde σsq Q sample))
      (weichselbergerMeasure K N n) := by
  rw [show (fun sample ↦
        Matrix.posLogDet ((t : ℂ) • weichselbergerRecvMat FR Ωtilde σsq Q sample)) =
      fun sample ↦ Matrix.posLogDet ((σsq⁻¹ : ℂ) • ∑ k : Fin K,
        weichselbergerChannel (FR k) 1 (Ωtilde k) (sample k) * ((t : ℂ) • Q k) *
          (weichselbergerChannel (FR k) 1 (Ωtilde k) (sample k))ᴴ) by
    funext sample; apply congrArg Matrix.posLogDet
    simp only [weichselbergerRecvMat, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
      smul_comm (t : ℂ), Complex.ofReal_inv]]
  exact integrable_posLogDet_weichselberger FR (fun _ ↦ 1) Ωtilde hσ
    (fun k ↦ posSemidef_smul_real (hQ k) ht)

/-- **Continuity of `s ↦ ergodicJointSumRate FR (fun _ ↦ 1) Ωtilde σsq (fun k ↦ (s : ℂ) • Q k)`
on `[0, 1]`**, proved by dominated convergence with the integrable trace bound. -/
theorem continuousOn_ergodicJointSumRate_smul {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    ContinuousOn (fun s : ℝ ↦
      ergodicJointSumRate FR (fun _ ↦ 1) Ωtilde σsq (fun k ↦ (s : ℂ) • Q k)) (Set.Icc 0 1) := by
  simp_rw [ergodicJointSumRate_smul_eq]; refine continuousOn_of_dominated
    (bound := fun sample ↦ (weichselbergerRecvMat FR Ωtilde σsq Q sample).trace.re)
    (fun s hs ↦ (integrable_posLogDet_smul_recvMat FR Ωtilde hσ hQ hs.1).aestronglyMeasurable)
    (fun s hs ↦ ae_of_all _ fun sample ↦ ?_)
    (weichselbergerRecvMat_trace_integrable FR Ωtilde hσ hQ)
    (ae_of_all _ fun sample s hs ↦ (hasDerivAt_posLogDet_smul
      (weichselbergerRecvMat_posSemidef FR Ωtilde hσ hQ sample)
      hs.1).continuousAt.continuousWithinAt)
  have hM := weichselbergerRecvMat_posSemidef FR Ωtilde hσ hQ sample
  have hsM := posSemidef_smul_real hM hs.1; rw [Real.norm_of_nonneg hsM.posLogDet_nonneg]
  have h1 := hsM.posLogDet_le_re_trace
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
  exact h1.trans (mul_le_of_le_one_left (re_trace_nonneg_of_posSemidef hM).1 hs.2)

/-- **Exact `s`-derivative of `ergodicJointSumRate` along `t ↦ (t : ℂ) • Q k`**: for every `s > 0`,
differentiation under the expectation sign holds with exact derivative
`s⁻¹ * E[(1 - (1 + σsq⁻¹ ∑_k H_k (s Q_k) H_kᴴ)⁻¹).trace.re]`. -/
theorem hasDerivAt_ergodicJointSumRate_smul {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    {s : ℝ} (hs : 0 < s) : HasDerivAt
      (fun t : ℝ ↦ ergodicJointSumRate FR (fun _ ↦ 1) Ωtilde σsq (fun k ↦ (t : ℂ) • Q k))
      (s⁻¹ * ∫ H : WeichselbergerSample K N n, (1 - (1 + ((σsq⁻¹ : ℝ) : ℂ) • ∑ k : Fin K,
          weichselbergerChannel (FR k) 1 (Ωtilde k) (H k) * ((s : ℂ) • Q k) *
            (weichselbergerChannel (FR k) 1 (Ωtilde k) (H k))ᴴ)⁻¹).trace.re
        ∂weichselbergerMeasure K N n)
      s := by
  let M := weichselbergerRecvMat FR Ωtilde σsq Q
  have hM_meas : Measurable M := measurable_weichselbergerRecvMat FR Ωtilde σsq Q
  let F' : ℝ → WeichselbergerSample K N n → ℝ :=
    fun t sample ↦ ((1 + (t : ℂ) • M sample)⁻¹ * M sample).trace.re
  have hIoi : Set.Ioi (0 : ℝ) ∈ 𝓝 s := Ioi_mem_nhds hs
  have hF_meas : ∀ᶠ (t : ℝ) in 𝓝 s,
      AEStronglyMeasurable (fun sample ↦ Matrix.posLogDet ((t : ℂ) • M sample))
        (weichselbergerMeasure K N n) := by
    filter_upwards [hIoi] with t ht
    exact (integrable_posLogDet_smul_recvMat FR Ωtilde hσ hQ ht.le).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s) (weichselbergerMeasure K N n) := by
    have hinv_meas : Measurable (fun A : Matrix (Fin L) (Fin L) ℂ ↦ A⁻¹) := by
      rw [Matrix.measurable_iff]; intro a b
      rw [show (fun A : Matrix (Fin L) (Fin L) ℂ ↦ A⁻¹ a b) = fun A ↦ (A.det)⁻¹ *
            (Matrix.of fun r c ↦ if r = b then Pi.single a (1 : ℂ) c else A r c).det by
        funext A; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
          Matrix.adjugate_apply]
        congr 2; ext r c; by_cases hr : r = b <;> simp [hr]]
      refine (measurable_inv.comp continuous_id.matrix_det.measurable).mul
        (continuous_id.matrix_det.measurable.comp (Matrix.measurable_iff.2 fun r c ↦ ?_))
      by_cases hr : r = b <;> simp [hr, measurable_const, Matrix.measurable_apply]
    have h1sM_meas : Measurable (fun sample ↦ (1 : Matrix (Fin L) (Fin L) ℂ) +
        (s : ℂ) • M sample) :=
      Matrix.measurable_iff.2 fun a b ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact measurable_const.add (measurable_const.mul
          ((Matrix.measurable_apply (i := a) (j := b)).comp hM_meas))
    exact (Complex.continuous_re.measurable.comp (continuous_id.matrix_trace.measurable.comp
      (Matrix.measurable_iff.2 fun a b ↦ Finset.measurable_sum Finset.univ fun c _ ↦
        ((Matrix.measurable_apply (i := a) (j := c)).comp (hinv_meas.comp h1sM_meas)).mul
          ((Matrix.measurable_apply (i := c) (j := b)).comp hM_meas)))).aestronglyMeasurable
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hIoi hF_meas
    (integrable_posLogDet_smul_recvMat FR Ωtilde hσ hQ hs.le) hF'_meas
    (ae_of_all _ fun sample t ht ↦ by
      have hMs := weichselbergerRecvMat_posSemidef FR Ωtilde hσ hQ sample
      set S := CFC.sqrt (M sample)
      have hsq : S * S = M sample := CFC.sqrt_mul_sqrt_self (M sample) hMs.nonneg
      have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (M sample))).1.eq
      have hP_pd := Matrix.PosDef.one.add_posSemidef (posSemidef_smul_real hMs ht.le)
      have htr : ((1 + (t : ℂ) • M sample)⁻¹ * M sample).trace =
          (S * (1 + (t : ℂ) • M sample)⁻¹ * S).trace := by
        rw [← hsq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hinv_le : ((1 : ℂ) • 1 - (1 + (t : ℂ) • M sample)⁻¹).PosSemidef := by
        have h := Matrix.PosDef.one.inv_le_inv
          (show (1 : Matrix (Fin L) (Fin L) ℂ) ≤ 1 + (t : ℂ) • M sample by
            rw [Matrix.le_iff]
            simpa only [add_sub_cancel_left] using posSemidef_smul_real hMs ht.le)
        rw [inv_one, Matrix.le_iff] at h; simpa only [one_smul] using h
      rw [Real.norm_of_nonneg (by dsimp only [F']; rw [htr]; exact
        (re_trace_nonneg_of_posSemidef (by
          simpa only [hS] using hP_pd.inv.posSemidef.mul_mul_conjTranspose_same S)).1)]
      simpa only [hS, hsq, one_mul, ← htr] using posSemidef_trace_conjTranspose_mul_le hinv_le S)
    (weichselbergerRecvMat_trace_integrable FR Ωtilde hσ hQ)
    (ae_of_all _ fun sample t ht ↦
      hasDerivAt_posLogDet_smul (weichselbergerRecvMat_posSemidef FR Ωtilde hσ hQ sample)
        ht.le)).2
  have hint_eq : ∫ sample, F' s sample ∂weichselbergerMeasure K N n =
      s⁻¹ * ∫ H : WeichselbergerSample K N n, (1 - (1 + ((σsq⁻¹ : ℝ) : ℂ) • ∑ k : Fin K,
          weichselbergerChannel (FR k) 1 (Ωtilde k) (H k) * ((s : ℂ) • Q k) *
            (weichselbergerChannel (FR k) 1 (Ωtilde k) (H k))ᴴ)⁻¹).trace.re
        ∂weichselbergerMeasure K N n := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun sample ↦ ?_)
    have hP_pd := Matrix.PosDef.one.add_posSemidef
      (posSemidef_smul_real (weichselbergerRecvMat_posSemidef FR Ωtilde hσ hQ sample) hs.le)
    have hident : (1 + (s : ℂ) • M sample)⁻¹ * ((s : ℂ) • M sample) =
        1 - (1 + (s : ℂ) • M sample)⁻¹ := by
      calc (1 + (s : ℂ) • M sample)⁻¹ * ((s : ℂ) • M sample)
          = (1 + (s : ℂ) • M sample)⁻¹ * ((1 + (s : ℂ) • M sample) - 1) := by
            rw [add_sub_cancel_left]
        _ = 1 - (1 + (s : ℂ) • M sample)⁻¹ := by
            rw [Matrix.mul_sub,
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_pd.isUnit),
              Matrix.mul_one]
    have h2 := congrArg Complex.re (show (s : ℂ) * ((1 + (s : ℂ) • M sample)⁻¹ * M sample).trace =
        (1 - (1 + (s : ℂ) • M sample)⁻¹).trace by
      rw [← hident, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])
    rw [Complex.re_ofReal_mul] at h2
    dsimp only [F']
    rw [← inv_mul_cancel_left₀ hs.ne' (((1 + (s : ℂ) • M sample)⁻¹ * M sample).trace.re), h2]
    congr 4
    simp only [M, weichselbergerRecvMat, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
      smul_comm (s : ℂ)]
  simp_rw [ergodicJointSumRate_smul_eq]; rw [← hint_eq]; exact hres

end PaperLib.InformationTheory

end
