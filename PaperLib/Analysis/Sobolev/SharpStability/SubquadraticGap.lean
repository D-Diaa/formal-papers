module

public import PaperLib.Analysis.Sobolev.SharpStability.SubquadraticSecondVar

import PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Subquadratic Nonlinear Coercivity and Local Quantitative Stability (`2n / (n + 2) < p ≤ 2`)

This module establishes nonlinear gradient-excess spectral coercivity, local orthogonal Sobolev
deficit coercivity, and local Figalli–Zhang quantitative gradient stability around
`TauCeti.talentiProfileD1p0` across the subquadratic exponent range `1 < p ≤ 2`
(`2 < sobolevConjugate n p`).

## Main declarations

* `TauCeti.talenti_orthogonality_coercivity_d1p0_of_le_two`:
  nonlinear gradient-excess spectral coercivity for `1 < p ≤ 2` on `(n + 2)`-orthogonal
  perturbations `v ∈ D^{1,p}_0(ℝⁿ)` (`‖v‖ < δ`).
* `TauCeti.exists_local_orthogonal_sobolev_coercivity_of_le_two`:
  sharp `‖v‖ ^ 2` Sobolev deficit lower bound for small `(n + 2)`-orthogonal perturbations `v`
  around `talentiProfileD1p0 n p` (`1 < p ≤ 2`, `2 < p*`).
* `TauCeti.exists_local_talenti_gradient_stability_of_le_two`:
  local Figalli–Zhang quantitative gradient stability around `talentiProfileD1p0 n p`
  (`1 < p ≤ 2`, `2 < p*`): for all `u ∈ D^{1,p}_0(ℝⁿ)` with `‖u - talentiProfileD1p0 n p‖ < δ`,
  there exist `c > 0`, `lam > 0`, and `y₀ : ℝⁿ` such that
  `‖u - talentiBubbleD1p0 n p c lam y₀‖ ^ 2 ≤`
  `C * (S_{n,p}^p * ‖u‖ ^ p - ‖sobolevEmbeddingL u‖ ^ p)`.
* `TauCeti.subquadratic_local_stability_witness`:
  concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` at `p = 3 / 2`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Module Real Set
  TopologicalSpace Topology
open scoped BigOperators ContDiff Convolution Distributions ENNReal Gradient NNReal
  RealInnerProductSpace

namespace TauCeti

/-! ### 1. Subquadratic nonlinear gradient-excess coercivity (`1 < p ≤ 2`, `2 < p*`) -/

section SubquadraticCoercivity

private lemma volume_le_restrict_top_sub' {n : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma integral_talentiGradExcessPt_d1p0_zero {n : ℕ} {p : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∫ y : EuclideanSpace ℝ (Fin n), talentiGradExcessPt p y
      ((((0 : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hae0 : ((0 : Lp E (ENNReal.ofReal p) nu) : E → E) =ᵐ[volume] 0 :=
    ((ae_restrict_iff' MeasurableSet.univ).mp
      (Lp.coeFn_zero E (ENNReal.ofReal p) nu)).mono fun _ hy ↦ hy trivial
  rw [integral_congr_ae (hae0.mono fun y hy ↦ by
    change talentiGradExcessPt p y ((0 : Lp E (ENNReal.ofReal p) nu) y) = 0
    rw [hy, Pi.zero_apply, talentiGradExcessPt_def]
    simp only [add_zero, inner_zero_right, mul_zero, sub_self]), integral_zero]

private lemma talentiLinMass_sobolevEmbeddingL_zero {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    talentiLinMass n p (D1p0.sobolevEmbeddingL
      (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn)
      (0 : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))) = 0 := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp1 hpn⟩
  rw [map_zero, talentiLinMass_def]
  let E := EuclideanSpace ℝ (Fin n)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  let psE : ℝ≥0∞ := ENNReal.ofReal (sobolevConjugate n p)
  have hae0 : ((0 : Lp ℝ psE nu) : E → ℝ) =ᵐ[volume] 0 :=
    ((ae_restrict_iff' MeasurableSet.univ).mp (Lp.coeFn_zero ℝ psE nu)).mono fun _ hy ↦ hy trivial
  change sharpSobolevConst n p ^ (-p) *
      ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * ((0 : Lp ℝ psE nu) y) ^ 2 = 0
  have hzero : (fun y : E ↦ talentiProfile p y ^ (sobolevConjugate n p - 2) *
      ((0 : Lp ℝ psE nu) y) ^ 2) =ᵐ[volume] fun _ : E ↦ (0 : ℝ) :=
    hae0.mono fun y hy ↦ by dsimp only; rw [hy, Pi.zero_apply]; ring
  rw [integral_congr_ae hzero, integral_zero, mul_zero]

private lemma coeFn_d1p0_sobolevEmbeddingL_smul {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (c : ℝ) (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn
    (D1p0.sobolevEmbeddingL hexp (c • v) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun y ↦ c * (D1p0.sobolevEmbeddingL hexp v : EuclideanSpace ℝ (Fin n) → ℝ) y := by
  intro hexp
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp1 hpn⟩
  rw [map_smul]
  have h1 := Lp.coeFn_smul c (D1p0.sobolevEmbeddingL hexp v)
  exact ((ae_restrict_iff' MeasurableSet.univ).mp h1).mono fun y hy ↦ hy trivial

private lemma orthogonality_smul_d1p0 {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (c : ℝ) (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))
    (h1 : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y *
        (D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v :
          EuclideanSpace ℝ (Fin n) → ℝ) y = 0)
    (h2 : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y *
        (D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v :
          EuclideanSpace ℝ (Fin n) → ℝ) y = 0)
    (h3 : ∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y *
        (D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v :
          EuclideanSpace ℝ (Fin n) → ℝ) y = 0) :
    let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn
    let fv := (D1p0.sobolevEmbeddingL hexp (c • v) : EuclideanSpace ℝ (Fin n) → ℝ)
    (∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) ∧
    (∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) ∧
    (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv y = 0) := by
  have hae := coeFn_d1p0_sobolevEmbeddingL_smul hp1 hpn c v
  have hmul : ∀ (wfn : EuclideanSpace ℝ (Fin n) → ℝ),
      (∫ y : EuclideanSpace ℝ (Fin n),
        wfn y * (D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v :
          EuclideanSpace ℝ (Fin n) → ℝ) y = 0) →
      ∫ y : EuclideanSpace ℝ (Fin n),
        wfn y * (D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) (c • v) :
          EuclideanSpace ℝ (Fin n) → ℝ) y = 0 := fun wfn hwfn ↦ by
    have heq : (fun y ↦ wfn y * (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) (c • v) :
        EuclideanSpace ℝ (Fin n) → ℝ) y) =ᵐ[volume]
        fun y ↦ c * (wfn y * (D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v :
          EuclideanSpace ℝ (Fin n) → ℝ) y) :=
      hae.mono fun y hy ↦ by dsimp only; rw [hy]; ring
    rw [integral_congr_ae heq, integral_const_mul, hwfn, mul_zero]
  exact ⟨hmul _ h1, hmul _ h2, fun i ↦ hmul _ (h3 i)⟩

private lemma coeFn_d1p0_smul {n : ℕ} {p : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (c : ℝ) (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    ((c • v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      fun y ↦ c • (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y := by
  let E := EuclideanSpace ℝ (Fin n); let nu := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have h1 := Lp.coeFn_smul c (v : Lp E (ENNReal.ofReal p) nu)
  exact ((ae_restrict_iff' MeasurableSet.univ).mp h1).mono fun y hy ↦ by
    change (((c • v : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p)) :
      Lp E (ENNReal.ofReal p) nu) : E → E) y = _; exact hy trivial

private lemma talentiLinMass_smul_d1p0 {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] (c : ℝ)
    (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn
    talentiLinMass n p (D1p0.sobolevEmbeddingL hexp (c • v)) =
      c ^ 2 * talentiLinMass n p (D1p0.sobolevEmbeddingL hexp v) := by
  intro hexp; have hae := coeFn_d1p0_sobolevEmbeddingL_smul hp1 hpn c v
  rw [talentiLinMass_def, talentiLinMass_def]
  have hint : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) *
        (D1p0.sobolevEmbeddingL hexp (c • v) : EuclideanSpace ℝ (Fin n) → ℝ) y ^ 2 =
      c ^ 2 * ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) *
          (D1p0.sobolevEmbeddingL hexp v : EuclideanSpace ℝ (Fin n) → ℝ) y ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
    dsimp only; rw [hy]; ring
  rw [hint]; ring

private lemma exists_talentiLinMass_le_of_norm_le_one {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (hexp : (ENNReal.ofReal (sobolevConjugate n p))⁻¹ +
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹) :
    ∃ C_M : ℝ, 0 ≤ C_M ∧
      ∀ w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p), ‖w‖ = 1 →
        0 ≤ talentiLinMass n p (D1p0.sobolevEmbeddingL hexp w : EuclideanSpace ℝ (Fin n) → ℝ) ∧
          talentiLinMass n p (D1p0.sobolevEmbeddingL hexp w : EuclideanSpace ℝ (Fin n) → ℝ) ≤
            C_M := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let E := EuclideanSpace ℝ (Fin n); let q_s : ℝ := sobolevConjugate n p
  have hqs2 : 0 < q_s - 2 := sub_pos.mpr hps2
  have hr_pos : 0 < q_s / (q_s - 2) := div_pos (sobolevConjugate_pos hp0 hpn) hqs2
  let Wq : E → ℝ := fun y ↦ talentiProfile p y ^ (q_s - 2)
  have hWq_cont : Continuous Wq :=
    ((contDiff_talentiProfile (n := n) hp1).continuous :
      Continuous (talentiProfile p : E → ℝ)).rpow_const fun _ ↦ Or.inr hqs2.le
  have hWq_mem : MemLp Wq (ENNReal.ofReal (q_s / (q_s - 2))) volume := by
    rw [← integrable_norm_rpow_iff hWq_cont.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr_pos.le]
    refine (integrable_talentiProfile_rpow_sobolevConjugate hp1 hpn).congr (ae_of_all _ fun y ↦ ?_)
    have hV_nn := talentiProfile_nonneg hp1 hpn y
    dsimp only [Wq]; rw [Real.norm_of_nonneg (Real.rpow_nonneg hV_nn _), ← Real.rpow_mul hV_nn,
      mul_div_cancel₀ _ hqs2.ne']
  let emb := D1p0.sobolevEmbeddingL (mu := (volume : Measure E)) (Omega := (⊤ : Opens E)) hexp
  let S_op : ℝ := ‖emb‖
  let C_M : ℝ := sharpSobolevConst n p ^ (-p) *
    ((eLpNorm Wq (ENNReal.ofReal (q_s / (q_s - 2))) volume).toReal * S_op ^ 2)
  have hS_pos : 0 < sharpSobolevConst n p ^ (-p) :=
    Real.rpow_pos_of_pos (sharpSobolevConst_pos hp1 hpn) _
  refine ⟨C_M, by dsimp [C_M]; positivity, fun w hw_norm ↦ ⟨talentiLinMass_nonneg hp1 hpn _, ?_⟩⟩
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q_s) := ⟨one_le_ofReal_sobolevConjugate hp1 hpn⟩
  have hfk_mem : MemLp (emb w : E → ℝ) (ENNReal.ofReal q_s) volume :=
    (Lp.memLp (emb w)).mono_measure volume_le_restrict_top_sub'
  obtain ⟨-, hbound⟩ := integral_mul_sq_le_eLpNorm_mul hps2 hWq_mem hfk_mem
  rw [Real.norm_of_nonneg (integral_nonneg fun y ↦
    mul_nonneg (Real.rpow_nonneg (talentiProfile_nonneg hp1 hpn y) _) (sq_nonneg _))] at hbound
  have hfk_norm : (eLpNorm (emb w : E → ℝ) (ENNReal.ofReal q_s) volume).toReal ≤ S_op := by
    have heq : (eLpNorm (emb w : E → ℝ) (ENNReal.ofReal q_s) volume).toReal = ‖emb w‖ := by
      rw [Lp.norm_def]; exact congrArg ENNReal.toReal (by congr 1; exact Measure.restrict_univ.symm)
    rw [heq]
    exact (emb.le_opNorm w).trans_eq ((congrArg (S_op * ·) hw_norm).trans (mul_one _))
  rw [talentiLinMass_def]
  exact mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hfk_norm 2) ENNReal.toReal_nonneg)) hS_pos.le

private lemma subquadratic_hex_div_alg {δ s nv p cL A B K M_v M_w k_inv : ℝ}
    (hs : 0 < s) (hnv : nv = s) (hpow : cL * s ^ p / s ^ 2 = cL * s ^ (p - 2))
    (hM : M_v = s ^ 2 * M_w)
    (hle : (1 - δ) * s ^ 2 * A + cL * s ^ p * B ≤ K * M_v + k_inv * nv ^ 2) :
    (1 - δ) * A + cL * s ^ (p - 2) * B ≤ K * M_w + k_inv := by
  subst hnv
  have hs2 : nv ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  have hdiv := div_le_div_of_nonneg_right hle (sq_nonneg nv)
  have hL : ((1 - δ) * nv ^ 2 * A + cL * nv ^ p * B) / nv ^ 2 =
      (1 - δ) * A + cL * nv ^ (p - 2) * B := by
    rw [add_div, mul_comm ((1 - δ) * nv ^ 2) A, ← mul_assoc A (1 - δ) (nv ^ 2),
      mul_div_cancel_right₀ _ hs2, mul_div_right_comm, hpow]
    ring
  have hR : (K * M_v + k_inv * nv ^ 2) / nv ^ 2 = K * M_w + k_inv := by
    rw [hM, add_div, show K * (nv ^ 2 * M_w) = (K * M_w) * nv ^ 2 by ring,
      mul_div_cancel_right₀ _ hs2, mul_div_cancel_right₀ _ hs2]
  exact hL ▸ hR ▸ hdiv

private lemma subquadratic_ctot_pos_and_le {p Λ' C_M : ℝ} (hp0 : 0 < p) (hCM : 0 ≤ C_M) :
    ∃ C_tot : ℝ, 0 < C_tot ∧
      ∀ (k : ℕ) {M_k X_k : ℝ}, 0 ≤ M_k → M_k ≤ C_M →
        X_k ≤ (p / 2) * Λ' * M_k + 1 / ((k : ℝ) + 1) → X_k ≤ C_tot := by
  refine ⟨(p / 2) * |Λ'| * C_M + 1, by positivity, fun k {M_k X_k} hMk_nn hMk_le hX ↦ ?_⟩
  refine hX.trans (add_le_add ?_ (div_le_one_of_le₀ (by linarith) (by positivity)))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self Λ') (by positivity))
    hMk_nn).trans (mul_le_mul_of_nonneg_left hMk_le (by positivity))

private lemma subquadratic_L_lim {p δ_gap c_L C_tot : ℝ} {s a b : ℕ → ℝ}
    (hp2_lt : p < 2) (hs_pos : ∀ k, 0 < s k) (hs_lim : Tendsto s atTop (𝓝 0))
    (hδ_lt1 : δ_gap < 1) (hc_L : 0 < c_L)
    (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k)
    (hupper : ∀ k, (1 - δ_gap) * a k + c_L * (s k) ^ (p - 2) * b k ≤ C_tot) :
    Tendsto b atTop (𝓝 0) := by
  have h1 : Tendsto (fun k ↦ (C_tot / c_L) * (s k) ^ (2 - p)) atTop (𝓝 0) := by
    have h2p : 0 < 2 - p := sub_pos.mpr hp2_lt
    have h := (Real.continuous_rpow_const h2p.le).continuousAt.tendsto.comp hs_lim
    rw [Function.comp_def, Real.zero_rpow h2p.ne'] at h
    simpa using h.const_mul (C_tot / c_L)
  refine squeeze_zero hb_nn (fun k ↦ ?_) h1
  have hsec_nonneg : 0 ≤ (1 - δ_gap) * a k := mul_nonneg (sub_nonneg.mpr hδ_lt1.le) (ha_nn k)
  have hle : c_L * (s k) ^ (p - 2) * b k ≤ C_tot := by linarith [hupper k, hsec_nonneg]
  have hsp_pos : 0 < (s k) ^ (p - 2) := Real.rpow_pos_of_pos (hs_pos k) _
  have hinv : ((s k) ^ (p - 2))⁻¹ = (s k) ^ (2 - p) := by
    rw [← Real.rpow_neg (hs_pos k).le]; congr 1; ring
  rw [← hinv, ← div_eq_mul_inv, div_div, mul_comm c_L]
  exact (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (hs_pos k) _) hc_L)).mpr
    (hle.trans_eq' (by ring))

private lemma subquadratic_S_ub {p δ_gap c_L C_tot sk ak bk : ℝ}
    (hδ_lt1 : δ_gap < 1) (hc_L : 0 < c_L) (hsk : 0 < sk) (hbk : 0 ≤ bk)
    (hup : (1 - δ_gap) * ak + c_L * sk ^ (p - 2) * bk ≤ C_tot) :
    ak ≤ C_tot / (1 - δ_gap) := by
  have hle : (1 - δ_gap) * ak ≤ C_tot := by
    linarith [mul_nonneg (mul_nonneg hc_L.le (Real.rpow_nonneg hsk.le (p - 2))) hbk]
  exact (le_div_iff₀ (sub_pos.mpr hδ_lt1)).mpr (hle.trans_eq' (by ring))

private lemma isBounded_range_of_norm_le {X : Type*} [SeminormedAddCommGroup X]
    (f : ℕ → X) (B : ℝ) (hf : ∀ k, ‖f k‖ ≤ B) : Bornology.IsBounded (range f) :=
  isBounded_iff_forall_norm_le.mpr ⟨B, forall_mem_range.mpr hf⟩

private lemma subquadratic_pt_split_ineq {n : ℕ} {p δ_gap η sk : ℝ}
    (hp1 : 1 < p) (hp2_lt : p < 2) (hη_pos : 0 < η) (hsk : 0 < sk)
    {y vy wy : EuclideanSpace ℝ (Fin n)}
    (hvw : vy = sk • wy)
    (hloc : ‖vy‖ ≤ η * ‖gradient (talentiProfile (n := n) p) y‖ →
      ‖gradient (talentiProfile (n := n) p) y‖ ^ p +
        p * ⟪PDE.pLaplaceVec p (gradient (talentiProfile (n := n) p) y), vy⟫ +
        (1 - δ_gap) * PDE.pLaplaceSecondVar p (gradient (talentiProfile (n := n) p) y) vy ≤
        ‖gradient (talentiProfile (n := n) p) y + vy‖ ^ p) :
    (1 - δ_gap) * sk ^ 2 *
        (if ‖vy‖ ≤ η * ‖gradient (talentiProfile (n := n) p) y‖ then
          PDE.pLaplaceSecondVar p (gradient (talentiProfile (n := n) p) y) wy else 0) +
      ((p * (p - 1) / 2) * (1 + η⁻¹) ^ (p - 2)) * sk ^ p *
        (if ¬ (‖vy‖ ≤ η * ‖gradient (talentiProfile (n := n) p) y‖) then ‖wy‖ ^ p else 0) ≤
      talentiGradExcessPt p y vy := by
  by_cases hyS : ‖vy‖ ≤ η * ‖gradient (talentiProfile (n := n) p) y‖
  · simp only [hyS, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
    have hex : (1 - δ_gap) * PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) vy ≤
        talentiGradExcessPt p y vy := by
      rw [talentiGradExcessPt_def]; linarith [hloc hyS]
    have hsec : PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) vy =
        sk ^ 2 * PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) wy := by
      rw [hvw, PDE.pLaplaceSecondVar_smul_right]
    rw [hsec, ← mul_assoc] at hex
    exact hex
  · simp only [hyS, not_false_eq_true, ↓reduceIte, mul_zero, zero_add]
    have hgt : η * ‖gradient (talentiProfile p) y‖ < ‖vy‖ := lt_of_not_ge hyS
    have hv_pos : 0 < ‖vy‖ := lt_of_le_of_lt (mul_nonneg hη_pos.le (norm_nonneg _)) hgt
    have hsum_le : ‖gradient (talentiProfile p) y‖ + ‖vy‖ ≤ (1 + η⁻¹) * ‖vy‖ := by
      have h1 : ‖gradient (talentiProfile p) y‖ < η⁻¹ * ‖vy‖ := by
        rw [lt_inv_mul_iff₀ hη_pos]; linarith
      linarith
    have hrpow_ge : (1 + η⁻¹) ^ (p - 2) * ‖vy‖ ^ (p - 2) ≤
        (‖gradient (talentiProfile p) y‖ + ‖vy‖) ^ (p - 2) := by
      rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
      exact Real.rpow_le_rpow_of_nonpos
        (add_pos_of_nonneg_of_pos (norm_nonneg _) hv_pos) hsum_le (sub_nonpos.mpr hp2_lt.le)
    have hmul_sq : ‖vy‖ ^ (p - 2) * ‖vy‖ ^ 2 = ‖vy‖ ^ p := by
      rw [← Real.rpow_natCast ‖vy‖ 2, ← Real.rpow_add hv_pos]; congr 1; push_cast; ring
    have hsubq' : p * (p - 1) / 2 *
        ((‖gradient (talentiProfile p) y‖ + ‖vy‖) ^ (p - 2) * ‖vy‖ ^ 2) ≤
        talentiGradExcessPt p y vy := by
      rw [talentiGradExcessPt_def]
      linarith [PDE.taylor_subquadratic_le_norm_add_rpow hp1 hp2_lt.le
        (gradient (talentiProfile p) y) vy]
    have hlow_c : (p * (p - 1) / 2) * (1 + η⁻¹) ^ (p - 2) * ‖vy‖ ^ p ≤
        talentiGradExcessPt p y vy := by
      have hstep1 : (p * (p - 1) / 2) * (1 + η⁻¹) ^ (p - 2) * ‖vy‖ ^ p =
          (p * (p - 1) / 2) * (((1 + η⁻¹) ^ (p - 2) * ‖vy‖ ^ (p - 2)) * ‖vy‖ ^ 2) := by
        rw [← hmul_sq]; ring
      have hfac : 0 ≤ p * (p - 1) / 2 := by have : 0 < p - 1 := sub_pos.mpr hp1; positivity
      exact hstep1.le.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrpow_ge (sq_nonneg _)) hfac).trans hsubq')
    have hvw_norm : ‖vy‖ ^ p = sk ^ p * ‖wy‖ ^ p := by
      have hns := congrArg norm hvw
      rw [norm_smul, Real.norm_of_nonneg hsk.le] at hns
      rw [hns, Real.mul_rpow hsk.le (norm_nonneg _)]
    calc (p * (p - 1) / 2) * (1 + η⁻¹) ^ (p - 2) * sk ^ p * ‖wy‖ ^ p
        = (p * (p - 1) / 2) * (1 + η⁻¹) ^ (p - 2) * (sk ^ p * ‖wy‖ ^ p) := by ring
      _ = (p * (p - 1) / 2) * (1 + η⁻¹) ^ (p - 2) * ‖vy‖ ^ p := by rw [hvw_norm]
      _ ≤ talentiGradExcessPt p y vy := hlow_c

private lemma false_of_subquadratic_w0_zero {n : ℕ} {p δ_gap c_L : ℝ}
    (hp1 : 1 < p) (hp2_lt : p < 2) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (hδ_gap_lt1 : δ_gap < 1) (hc_L_pos : 0 < c_L)
    (hae_ne : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ≠ 0)
    (hV_grad_cont : Continuous (gradient (talentiProfile p) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    {s : ℕ → ℝ} {S : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {w : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    {rhs : ℕ → ℝ}
    (hs_pos : ∀ k, 0 < s k) (hS_meas : ∀ k, MeasurableSet (S k)) (hw_norm : ∀ k, ‖w k‖ = 1)
    (hsec_int : ∀ k, Integrable (fun y ↦ (S k).indicator
      (fun y ↦ PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y)) y) volume)
    (hex_bound : ∀ k,
      (1 - δ_gap) * (∫ y in S k,
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y)) +
      c_L * (s k) ^ (p - 2) * ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p ≤ rhs k)
    (hS_nn : ∀ k, 0 ≤ ∫ y in S k,
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y))
    (hL_nn : ∀ k, 0 ≤ ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p)
    (hL_lim : Tendsto (fun k ↦ ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p) atTop (𝓝 0))
    (hrhs_lim : Tendsto rhs atTop (𝓝 0)) : False := by
  let E := EuclideanSpace ℝ (Fin n); have hp0 : 0 < p := zero_lt_one.trans hp1
  have hV_cont : Continuous (fun y : E ↦ |talentiRadialDeriv n p ‖y‖|) :=
    (funext fun y ↦ (norm_gradient_talentiProfile hp1 hpn y).symm) ▸ hV_grad_cont.norm
  have hS_lim : Tendsto (fun k ↦
      ∫ y in S k, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ rhs k / (1 - δ_gap)) atTop (𝓝 0) := by
      simpa using hrhs_lim.div_const (1 - δ_gap)
    refine squeeze_zero hS_nn (fun k ↦ ?_) h1
    have hL_term : 0 ≤ c_L * (s k) ^ (p - 2) * ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p :=
      mul_nonneg (mul_nonneg hc_L_pos.le (Real.rpow_nonneg (hs_pos k).le _)) (hL_nn k)
    have hle : (1 - δ_gap) *
        ∫ y in S k, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y) ≤
        rhs k := by linarith [hex_bound k, hL_term]
    exact (le_div_iff₀ (sub_pos.mpr hδ_gap_lt1)).mpr (hle.trans_eq' (mul_comm _ _))
  let c_spec : ℝ := min 1 (p - 1) * (p / 2)
  have hc_spec_pos : 0 < c_spec := by
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1; dsimp [c_spec]; positivity
  have hSw_int_all (k : ℕ) : IntegrableOn (fun y : E ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖(w k).1 y‖ ^ 2) (S k) volume ∧
      ∫ y in S k, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖(w k).1 y‖ ^ 2 ≤
        c_spec⁻¹ * ∫ y in S k,
          PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y) := by
    have hsec_on : IntegrableOn (fun y : E ↦
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y)) (S k) volume :=
      (integrable_indicator_iff (hS_meas k)).mp (hsec_int k)
    have hmeas_w : AEStronglyMeasurable (fun y : E ↦
        |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖(w k).1 y‖ ^ 2) (volume.restrict (S k)) :=
      ((hV_cont.measurable.pow_const (p - 2)).mul
        ((Lp.stronglyMeasurable (w k).1).measurable.norm.pow_const
          2)).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hmono_ae : ∀ᵐ y ∂(volume.restrict (S k)),
        ‖|talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖(w k).1 y‖ ^ 2‖ ≤
          c_spec⁻¹ * PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y) := by
      filter_upwards [ae_restrict_of_ae hae_ne] with y hy0
      have hne_g : gradient (talentiProfile (n := n) p) y ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_gradient_talentiProfile hp1 hpn y]
        exact abs_ne_zero.mpr (talentiRadialDeriv_neg hp1 hpn (norm_pos_iff.mpr hy0)).ne
      have hle := PDE.mul_norm_rpow_mul_norm_sq_le_pLaplaceSecondVar hp1 hne_g ((w k).1 y)
      rw [norm_gradient_talentiProfile hp1 hpn y] at hle
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))]
      exact (le_inv_mul_iff₀ hc_spec_pos).mpr (by dsimp [c_spec]; linarith)
    have hint1 : IntegrableOn (fun y : E ↦
        |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖(w k).1 y‖ ^ 2) (S k) volume :=
      (hsec_on.const_mul c_spec⁻¹).mono' hmeas_w hmono_ae
    refine ⟨hint1, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono_ae hint1 (hsec_on.const_mul c_spec⁻¹)
      (hmono_ae.mono fun y hy ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hy))
  have hSw_lim : Tendsto (fun k ↦
      ∫ y in S k, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖(w k).1 y‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ setIntegral_nonneg (hS_meas k) fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))
      (fun k ↦ (hSw_int_all k).2) (by simpa using hS_lim.const_mul c_spec⁻¹)
  have h2p_pos : 0 < 2 - p := sub_pos.mpr hp2_lt
  have hconj_2p : (2 / p).HolderConjugate (2 / (2 - p)) := by
    refine Real.holderConjugate_iff.mpr ⟨by rw [lt_div_iff₀ hp0]; linarith, ?_⟩
    rw [inv_div, inv_div]; field_simp [hp0.ne', h2p_pos.ne']; ring
  have hV_p_int : Integrable (fun y : E ↦ |talentiRadialDeriv n p ‖y‖| ^ p) volume := by
    refine (integrable_norm_fderiv_talentiProfile_rpow hp1 hpn).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← norm_gradient_eq_norm_fderiv, norm_gradient_talentiProfile hp1 hpn y]
  let C_V : ℝ := (∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ p) ^ ((2 - p) / 2)
  have hS_p_lim : Tendsto (fun k ↦ ∫ y in S k, ‖(w k).1 y‖ ^ p) atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun k ↦ (∫ y in S k,
        |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖(w k).1 y‖ ^ 2) ^ (p / 2) * C_V)
        atTop (𝓝 0) := by
      have h1 := (Real.continuous_rpow_const (div_pos hp0 two_pos).le).continuousAt.tendsto.comp
        hSw_lim
      rw [Function.comp_def, Real.zero_rpow (div_pos hp0 two_pos).ne'] at h1
      simpa using h1.mul_const C_V
    refine squeeze_zero (fun k ↦ setIntegral_nonneg (hS_meas k) fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) (fun k ↦ ?_) hbound_lim
    let Fk : E → ℝ := fun y ↦ (|talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2) * ‖(w k).1 y‖) ^ p
    let Gk : E → ℝ := fun y ↦ |talentiRadialDeriv n p ‖y‖| ^ (p * (2 - p) / 2)
    have hFk_meas : AEStronglyMeasurable Fk (volume.restrict (S k)) :=
      (((hV_cont.measurable.pow_const ((p - 2) / 2)).mul
        (Lp.stronglyMeasurable (w k).1 |>.measurable.norm)).pow_const p).aestronglyMeasurable
    have hGk_meas : AEStronglyMeasurable Gk (volume.restrict (S k)) :=
      (hV_cont.measurable.pow_const (p * (2 - p) / 2)).aestronglyMeasurable
    have hFk_eq : ∀ᵐ y ∂(volume.restrict (S k)),
        ‖Fk y‖ ^ (2 / p) = |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖(w k).1 y‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae hae_ne] with y hy0
      dsimp only [Fk]
      have hpos : 0 < |talentiRadialDeriv n p ‖y‖| :=
        abs_talentiRadialDeriv_pos hp1 hpn (norm_pos_iff.mpr hy0)
      have hbase_nn : 0 ≤ |talentiRadialDeriv n p ‖y‖| ^ ((p - 2) / 2) * ‖(w k).1 y‖ :=
        mul_nonneg (Real.rpow_nonneg hpos.le _) (norm_nonneg _)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hbase_nn _),
        ← Real.rpow_mul hbase_nn, mul_div_cancel₀ _ hp0.ne',
        Real.mul_rpow (Real.rpow_nonneg hpos.le _) (norm_nonneg _),
        ← Real.rpow_mul hpos.le, show ((p - 2) / 2) * 2 = p - 2 by ring, Real.rpow_two]
    have hGk_eq (y : E) : ‖Gk y‖ ^ (2 / (2 - p)) = |talentiRadialDeriv n p ‖y‖| ^ p := by
      dsimp only [Gk]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _),
        show p * (2 - p) / 2 * (2 / (2 - p)) = p by field_simp [h2p_pos.ne']]
    have hFk_mem : MemLp Fk (ENNReal.ofReal (2 / p)) (volume.restrict (S k)) := by
      have hdp : 0 < 2 / p := div_pos two_pos hp0
      rw [← integrable_norm_rpow_iff hFk_meas (ENNReal.ofReal_pos.mpr hdp).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hdp.le]
      exact (hSw_int_all k).1.congr (Filter.EventuallyEq.symm hFk_eq)
    have hGk_mem : MemLp Gk (ENNReal.ofReal (2 / (2 - p))) (volume.restrict (S k)) := by
      have hdp : 0 < 2 / (2 - p) := div_pos two_pos h2p_pos
      rw [← integrable_norm_rpow_iff hGk_meas (ENNReal.ofReal_pos.mpr hdp).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hdp.le]
      exact hV_p_int.integrableOn.congr (ae_of_all _ fun y ↦ (hGk_eq y).symm)
    have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hconj_2p hFk_mem hGk_mem
    have hlhs_eq : ∫ y in S k, ‖(w k).1 y‖ ^ p = ∫ y in S k, ‖Fk y‖ * ‖Gk y‖ := by
      refine integral_congr_ae (ae_restrict_of_ae (hae_ne.mono fun y hy0 ↦ ?_))
      dsimp only [Fk, Gk]
      have hpos : 0 < |talentiRadialDeriv n p ‖y‖| :=
        abs_talentiRadialDeriv_pos hp1 hpn (norm_pos_iff.mpr hy0)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
        Real.mul_rpow (Real.rpow_nonneg hpos.le _) (norm_nonneg _),
        ← Real.rpow_mul hpos.le, mul_right_comm, ← Real.rpow_add hpos,
        show (p - 2) / 2 * p + p * (2 - p) / 2 = 0 by ring, Real.rpow_zero, one_mul]
    have hr1 : (∫ y in S k, ‖Fk y‖ ^ (2 / p)) ^ (1 / (2 / p)) =
        (∫ y in S k, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖(w k).1 y‖ ^ 2) ^ (p / 2) := by
      rw [one_div_div]; exact congrArg (· ^ (p / 2)) (integral_congr_ae hFk_eq)
    have hr2 : (∫ y in S k, ‖Gk y‖ ^ (2 / (2 - p))) ^ (1 / (2 / (2 - p))) ≤ C_V := by
      rw [one_div_div]
      refine Real.rpow_le_rpow (setIntegral_nonneg (hS_meas k) fun _ _ ↦ by positivity) ?_
        (div_pos h2p_pos two_pos).le
      rw [integral_congr_ae (ae_of_all _ hGk_eq)]
      exact setIntegral_le_integral hV_p_int (ae_of_all _ fun _ ↦ by positivity)
    rw [hlhs_eq]
    exact hhold.trans (by rw [hr1]; exact mul_le_mul_of_nonneg_left hr2 (by positivity))
  have htot_lim : Tendsto (fun k ↦ ∫ y : E, ‖(w k).1 y‖ ^ p) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦ (∫ y in S k, ‖(w k).1 y‖ ^ p) +
        ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p) atTop (𝓝 0) := by simpa using hS_p_lim.add hL_lim
    refine hsum.congr fun k ↦ ?_
    have hw_mem : MemLp ((w k).1 : E → E) (ENNReal.ofReal p) volume :=
      (Lp.memLp (w k).1).mono_measure volume_le_restrict_top_sub'
    have hi := hw_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    exact integral_add_compl (hS_meas k) hi
  have hconst1 : (fun k : ℕ ↦ ∫ y : E, ‖(w k).1 y‖ ^ p) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext k; rw [D1p0.integral_norm_rpow_eq_norm_rpow hp1 (w k), hw_norm k, Real.one_rpow]
  rw [hconst1] at htot_lim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (f := atTop) (x := (1 : ℝ))) htot_lim)

private lemma false_of_subquadratic_w0_ne_zero {n : ℕ} {p Λ' δ_gap c_L M₀ : ℝ}
    (hp0 : 0 < p) (hΛ_pos : 0 < talentiSpectralGap n p) (hδ_gap_lt1 : δ_gap < 1)
    (hΛ'_lt_gap : Λ' < (1 - δ_gap) * talentiSpectralGap n p) (hc_L_pos : 0 < c_L)
    (hM₀_pos : 0 < M₀)
    {Φ : ℕ → Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {Φ₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hΦ_weak : Tendsto (fun k ↦ toWeakSpace ℝ
      (Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (Φ k))
      atTop (𝓝 (toWeakSpace ℝ
        (Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) Φ₀)))
    {s L_seq rhs : ℕ → ℝ}
    (hs_pos : ∀ k, 0 < s k) (hL_nn : ∀ k, 0 ≤ L_seq k)
    (hbound : ∀ k, (1 - δ_gap) * ‖Φ k‖ ^ 2 + c_L * (s k) ^ (p - 2) * L_seq k ≤ rhs k)
    (hrhs_lim : Tendsto rhs atTop (𝓝 ((p / 2) * Λ' * M₀)))
    (hgap₀ : (p / 2) * talentiSpectralGap n p * M₀ ≤ ‖Φ₀‖ ^ 2) : False := by
  let Λ : ℝ := talentiSpectralGap n p
  let B : ℝ := max ((p / 2) * Λ' * M₀ / (1 - δ_gap)) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hnorm_lsc : ‖Φ₀‖ ^ 2 ≤ B := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlim_div : Tendsto (fun k ↦ rhs k / (1 - δ_gap)) atTop
        (𝓝 ((p / 2) * Λ' * M₀ / (1 - δ_gap))) := hrhs_lim.div_const (1 - δ_gap)
    have hev_lt : ∀ᶠ k in atTop, rhs k / (1 - δ_gap) < B + ε :=
      hlim_div.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt (lt_add_of_pos_right B hε)))
    have hev_norm : ∀ᶠ k in atTop, ‖Φ k‖ ≤ Real.sqrt (B + ε) := by
      filter_upwards [hev_lt] with k hk
      refine Real.le_sqrt_of_sq_le ?_
      have hL_term : 0 ≤ c_L * (s k) ^ (p - 2) * L_seq k :=
        mul_nonneg (mul_nonneg hc_L_pos.le (Real.rpow_nonneg (hs_pos k).le _)) (hL_nn k)
      have hle : (1 - δ_gap) * ‖Φ k‖ ^ 2 ≤ rhs k := by linarith [hbound k, hL_term]
      exact ((le_div_iff₀ (sub_pos.mpr hδ_gap_lt1)).mpr (hle.trans_eq' (mul_comm _ _))).trans hk.le
    have hle_sqrt : ‖Φ₀‖ ≤ Real.sqrt (B + ε) :=
      norm_le_of_tendsto_toWeakSpace_of_eventually_le hΦ_weak hev_norm
    calc ‖Φ₀‖ ^ 2 ≤ (Real.sqrt (B + ε)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 2
      _ = B + ε := Real.sq_sqrt (by linarith)
  have hlow_pos : 0 < (p / 2) * Λ * M₀ := mul_pos (mul_pos (half_pos hp0) hΛ_pos) hM₀_pos
  have hB_pos : 0 < B := hlow_pos.trans_le (hgap₀.trans hnorm_lsc)
  have hB_eq : B = (p / 2) * Λ' * M₀ / (1 - δ_gap) := by
    rcases le_total ((p / 2) * Λ' * M₀ / (1 - δ_gap)) 0 with hle | hge
    · exfalso; have hB0 : B = 0 := max_eq_right hle; linarith
    · exact max_eq_left hge
  have hcomp : (p / 2) * Λ * M₀ ≤ (p / 2) * Λ' * M₀ / (1 - δ_gap) :=
    hgap₀.trans (hB_eq ▸ hnorm_lsc)
  have hcomp2 : ((p / 2) * Λ * M₀) * (1 - δ_gap) ≤ (p / 2) * Λ' * M₀ :=
    (le_div_iff₀ (sub_pos.mpr hδ_gap_lt1)).mp hcomp
  have hfac_pos : 0 < (p / 2) * M₀ := mul_pos (half_pos hp0) hM₀_pos
  have hΛ_ineq : (1 - δ_gap) * Λ ≤ Λ' := by nlinarith only [hcomp2, hfac_pos]
  linarith [hΛ'_lt_gap, hΛ_ineq]

private lemma false_of_subquadratic_seq_aux {n : ℕ} {p Λ' δ_gap c_L C_Q : ℝ}
    (hp1 : 1 < p) (hp2_lt : p < 2) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (hΛ_pos : 0 < talentiSpectralGap n p) (hδ_gap_lt1 : δ_gap < 1)
    (hΛ'_lt_gap : Λ' < (1 - δ_gap) * talentiSpectralGap n p) (hc_L_pos : 0 < c_L)
    (hae_ne : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ≠ 0)
    (hV_grad_cont : Continuous (gradient (talentiProfile p) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    {s : ℕ → ℝ} {S : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {w : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hs_pos : ∀ k, 0 < s k) (hS_meas : ∀ k, MeasurableSet (S k)) (hw_norm : ∀ k, ‖w k‖ = 1)
    (hw_orth : ∀ k,
      let fv := (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) (w k) :
        EuclideanSpace ℝ (Fin n) → ℝ)
      (∫ y, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) ∧
      (∫ y, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) ∧
      (∀ i, ∫ y, talentiProfile p y ^ (sobolevConjugate n p - 2) *
        talentiTransMode p i y * fv y = 0))
    (hsec_int : ∀ k, Integrable (fun y ↦ (S k).indicator
      (fun y ↦ PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y)) y) volume)
    (hex_bound : ∀ k,
      (1 - δ_gap) * (∫ y in S k,
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y)) +
      c_L * (s k) ^ (p - 2) * ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p ≤
      (p / 2) * Λ' * talentiLinMass n p (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) (w k)) +
        1 / ((k : ℝ) + 1))
    (hS_nn : ∀ k, 0 ≤ ∫ y in S k,
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y))
    (hL_nn : ∀ k, 0 ≤ ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p)
    (hL_lim : Tendsto (fun k ↦ ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p) atTop (𝓝 0))
    (hS_ub : ∀ k, ∫ y in S k,
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y) ≤ C_Q) : False := by
  let E := EuclideanSpace ℝ (Fin n); have hp0 : 0 < p := zero_lt_one.trans hp1
  have hexp : (ENNReal.ofReal (sobolevConjugate n p))⁻¹ +
      (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ :=
    sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  obtain ⟨w₀, φ, hφ_mono, hw_weak⟩ := D1p0.exists_subseq_tendsto_toWeakSpace
    (ENNReal.one_lt_ofReal.mpr hp1) ENNReal.ofReal_ne_top
    (isBounded_range_of_norm_le w 1 fun k ↦ (hw_norm k).le)
  let ζ : ℕ → E → E := fun k y ↦ (S (φ k)).indicator (w (φ k)).1 y
  have hζ_def (k : ℕ) (y : E) : ζ k y = (S (φ k)).indicator (w (φ k)).1 y := rfl
  have hζ_mem (k : ℕ) : MemLp (ζ k) (ENNReal.ofReal p) volume :=
    ((Lp.memLp (w (φ k)).1).mono_measure volume_le_restrict_top_sub').indicator
      (hS_meas (φ k)).nullMeasurableSet
  have hΦ_mem (k : ℕ) : MemLp (fun y ↦ talentiSecondVarSqrt p y (ζ k y)) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun y ↦ talentiSecondVarSqrt p y (ζ k y)) volume := by
      obtain ⟨g_k, hg_k, hgw⟩ :=
        ((Lp.memLp (w (φ k)).1).mono_measure volume_le_restrict_top_sub').aestronglyMeasurable
      refine (measurable_talentiSecondVarSqrt_comp hp1 hpn
        (hg_k.measurable.indicator (hS_meas (φ k)))).aestronglyMeasurable.congr
        (hgw.symm.mono fun y hy ↦ by
          dsimp only; rw [hζ_def]; by_cases hyS : y ∈ S (φ k) <;> simp [hyS, hy])
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ((hsec_int (φ k)).congr
      (hae_ne.mono fun y hy ↦ ?_))
    dsimp only; rw [hζ_def]; by_cases hyS : y ∈ S (φ k)
    · simp only [indicator_of_mem hyS, norm_sq_talentiSecondVarSqrt hp1 hpn hy]
    · simp [indicator_of_notMem hyS]
  clear_value ζ
  let Φ : ℕ → Lp E 2 volume := fun k ↦ (hΦ_mem k).toLp _
  have hΦ_ae (k : ℕ) : (Φ k : E → E) =ᵐ[volume] fun y ↦ talentiSecondVarSqrt p y (ζ k y) :=
    (hΦ_mem k).coeFn_toLp
  clear_value Φ
  have hΦ_norm_sq (k : ℕ) : ‖Φ k‖ ^ 2 = ∫ y in S (φ k),
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w (φ k)).1 y) := by
    have h1 := Lp.integral_norm_sq_eq_norm_sq (Φ k)
    rw [← h1, ← integral_indicator (hS_meas (φ k))]; refine integral_congr_ae ?_
    filter_upwards [hΦ_ae k, hae_ne] with y hyΦ hy0
    rw [hyΦ, hζ_def]
    by_cases hyS : y ∈ S (φ k)
    · simp only [indicator_of_mem hyS, norm_sq_talentiSecondVarSqrt hp1 hpn hy0]
    · simp [indicator_of_notMem hyS]
  have hΦ_bdd : Bornology.IsBounded (range Φ) := isBounded_range_of_norm_le Φ (Real.sqrt C_Q)
    fun k ↦ Real.le_sqrt_of_sq_le ((hΦ_norm_sq k).symm ▸ hS_ub (φ k))
  have hΦ_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp E 2 volume)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (E := E) (μ := (volume : Measure E))
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
  obtain ⟨Φ₀, ψ, hψ_mono, hΦ_weak⟩ := tendsto_subseq_toWeakSpace_of_isCompact_closure
    (isCompact_closure_toWeakSpace_of_isBounded hΦ_refl hΦ_bdd) (fun k ↦ mem_range_self k)
  have hw_sub_weak : Tendsto (fun k ↦ toWeakSpace ℝ
      (D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p)) (w (φ (ψ k))))
      atTop (𝓝 (toWeakSpace ℝ (D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p)) w₀)) :=
    hw_weak.comp hψ_mono.tendsto_atTop
  have hζ_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E (ENNReal.ofReal p) volume)
      ((hζ_mem (ψ k)).toLp (ζ (ψ k))))
      atTop (𝓝 (toWeakSpace ℝ (Lp E (ENNReal.ofReal p) volume)
        (((Lp.memLp w₀.1).mono_measure volume_le_restrict_top_sub').toLp _))) := by
    let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
    have hnu_one : (volume : Measure E) ≤ (1 : ℝ≥0∞) • nu := by
      rw [one_smul]; exact volume_le_restrict_top_sub'
    let isoP : Lp E (ENNReal.ofReal p) nu →L[ℝ] Lp E (ENNReal.ofReal p) volume :=
      Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hnu_one
    let incl : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p) →L[ℝ]
        Lp E (ENNReal.ofReal p) volume :=
      isoP.comp (d1p0Submodule volume ⊤ (ENNReal.ofReal p)).toSubmodule.subtypeL
    have hincl_ae (u : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p)) :
        (incl u : E → E) =ᵐ[volume] (u.1 : E → E) :=
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hnu_one u.1
    clear_value isoP incl
    let w₀_lp : Lp E (ENNReal.ofReal p) volume :=
      ((Lp.memLp w₀.1).mono_measure volume_le_restrict_top_sub').toLp _
    have hw₀_lp_def : w₀_lp = ((Lp.memLp w₀.1).mono_measure volume_le_restrict_top_sub').toLp _ :=
      rfl
    have hincl_w₀ : incl w₀ = w₀_lp := Lp.ext ((hincl_ae w₀).trans
      ((Lp.memLp w₀.1).mono_measure volume_le_restrict_top_sub').coeFn_toLp.symm)
    clear_value w₀_lp
    have hw_lp_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E (ENNReal.ofReal p) volume)
        (incl (w (φ (ψ k))))) atTop (𝓝 (toWeakSpace ℝ (Lp E (ENNReal.ofReal p) volume) w₀_lp)) := by
      rw [← hincl_w₀, tendsto_toWeakSpace_iff_forall_eval_tendsto]
      exact fun f ↦ (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_sub_weak) (f.comp incl)
    let ζ_lp : ℕ → Lp E (ENNReal.ofReal p) volume := fun k ↦ (hζ_mem (ψ k)).toLp (ζ (ψ k))
    have hζ_lp_def (k : ℕ) : ζ_lp k = (hζ_mem (ψ k)).toLp (ζ (ψ k)) := rfl
    have hζ_lp_ae (k : ℕ) : (ζ_lp k : E → E) =ᵐ[volume] ζ (ψ k) := (hζ_mem (ψ k)).coeFn_toLp
    clear_value ζ_lp
    have hdiff_lim : Tendsto (fun k ↦ ‖ζ_lp k - incl (w (φ (ψ k)))‖) atTop (𝓝 0) := by
      have htail_lim : Tendsto (fun k ↦ (∫ y in (S (φ (ψ k)))ᶜ, ‖(w (φ (ψ k))).1 y‖ ^ p) ^
          (1 / p)) atTop (𝓝 0) := by
        have h1 := (Real.continuous_rpow_const
          (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp
          (hL_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
        rwa [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hp0).ne'] at h1
      refine htail_lim.congr fun k ↦ ?_
      have hdiff_ae : ((ζ_lp k - incl (w (φ (ψ k))) : Lp E (ENNReal.ofReal p) volume) : E → E)
          =ᵐ[volume] fun y ↦ -((S (φ (ψ k)))ᶜ.indicator (w (φ (ψ k))).1 y) := by
        filter_upwards [Lp.coeFn_sub (ζ_lp k) (incl (w (φ (ψ k)))), hζ_lp_ae k,
          hincl_ae (w (φ (ψ k)))] with y hy1 hy2 hy3
        rw [hy1, Pi.sub_apply, hy2, hy3, hζ_def]
        by_cases hyS : y ∈ S (φ (ψ k)) <;> simp [hyS]
      have hp_rpow : ‖ζ_lp k - incl (w (φ (ψ k)))‖ ^ p =
          ∫ y in (S (φ (ψ k)))ᶜ, ‖(w (φ (ψ k))).1 y‖ ^ p := by
        have h1 := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top (ζ_lp k - incl (w (φ (ψ k))))
        rw [ENNReal.toReal_ofReal hp0.le] at h1
        rw [← h1, ← integral_indicator (hS_meas (φ (ψ k))).compl]
        refine integral_congr_ae (hdiff_ae.mono fun y hy ↦ ?_)
        dsimp only; rw [hy]
        by_cases hyS : y ∈ S (φ (ψ k))
        · simp [hyS, Real.zero_rpow hp0.ne']
        · simp [hyS, norm_neg]
      rw [← hp_rpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hdiff_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E (ENNReal.ofReal p) volume)
        (ζ_lp k - incl (w (φ (ψ k))))) atTop (𝓝 0) := by
      have h1 := ((toWeakSpaceCLM ℝ (Lp E (ENNReal.ofReal p) volume)).continuous.tendsto 0).comp
        (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_lim)
      simpa only [Function.comp_def, map_zero, toWeakSpaceCLM_eq_toWeakSpace] using h1
    have hsum : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E (ENNReal.ofReal p) volume)
        ((hζ_mem (ψ k)).toLp (ζ (ψ k))))
        atTop (𝓝 (toWeakSpace ℝ (Lp E (ENNReal.ofReal p) volume) w₀_lp + 0)) :=
      (hw_lp_weak.add hdiff_weak).congr fun k ↦ by
        simp only [← toWeakSpaceCLM_eq_toWeakSpace, ← map_add, add_sub_cancel, hζ_lp_def]
    rwa [add_zero, hw₀_lp_def] at hsum
  have hΦ₀_ae : (Φ₀ : E → E) =ᵐ[volume] fun y ↦ talentiSecondVarSqrt p y (w₀.1 y) :=
    ae_eq_talentiSecondVarSqrt_of_weak_limit hp1 hpn (fun k ↦ hζ_mem (ψ k))
      (fun k ↦ hΦ_ae (ψ k)) hΦ_weak hζ_weak
  have hΦ₀_norm_sq : ‖Φ₀‖ ^ 2 =
      ∫ y : E, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (w₀.1 y) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq Φ₀]
    refine integral_congr_ae ?_
    filter_upwards [hΦ₀_ae, hae_ne] with y hyΦ hy0
    rw [hyΦ, norm_sq_talentiSecondVarSqrt hp1 hpn hy0]
  have hw₀_sec_int : Integrable (fun y : E ↦
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (w₀.1 y)) volume :=
    (Lp.memLp Φ₀).norm.integrable_sq.congr
      ((hΦ₀_ae.and hae_ne).mono fun y ⟨hyΦ, hy0⟩ ↦
        (congrArg (fun z : E ↦ ‖z‖ ^ 2) hyΦ).trans (norm_sq_talentiSecondVarSqrt hp1 hpn hy0 _))
  have hw₀_wint : Integrable (fun y : E ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖w₀.1 y‖ ^ 2) volume := by
    let c_spec : ℝ := min 1 (p - 1) * (p / 2)
    have hc_spec_pos : 0 < c_spec := by
      have hp_sub : 0 < p - 1 := sub_pos.mpr hp1; dsimp [c_spec]; positivity
    have hmeas : AEStronglyMeasurable (fun y : E ↦
        |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖w₀.1 y‖ ^ 2) volume := by
      have hV_cont : Continuous (fun y : E ↦ |talentiRadialDeriv n p ‖y‖|) :=
        (funext fun y ↦ (norm_gradient_talentiProfile hp1 hpn y).symm) ▸ hV_grad_cont.norm
      exact ((hV_cont.measurable.pow_const (p - 2)).mul
        ((Lp.stronglyMeasurable w₀.1).measurable.norm.pow_const 2)).aestronglyMeasurable
    refine (hw₀_sec_int.const_mul c_spec⁻¹).mono' hmeas (hae_ne.mono fun y hy0 ↦ ?_)
    have hne_g : gradient (talentiProfile (n := n) p) y ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_gradient_talentiProfile hp1 hpn y]
      exact abs_ne_zero.mpr (talentiRadialDeriv_neg hp1 hpn (norm_pos_iff.mpr hy0)).ne
    have hle := PDE.mul_norm_rpow_mul_norm_sq_le_pLaplaceSecondVar hp1 hne_g (w₀.1 y)
    rw [norm_gradient_talentiProfile hp1 hpn y] at hle
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))]
    exact (le_inv_mul_iff₀ hc_spec_pos).mpr (by dsimp [c_spec]; linarith)
  have hw₀_orth := orthogonality_of_tendsto_toWeakSpace_d1p0 hp1 hpn hps2 hw_sub_weak
    (fun k ↦ hw_orth (φ (ψ k)))
  have hgap₀ := talenti_secondVar_spectral_gap_d1p0 hp1 hpn hps2 w₀ hw₀_wint hw₀_orth
  have hloc_lp := (D1p0.exists_subseq_local_lp_and_ae_tendsto
    (ENNReal.one_lt_ofReal.mpr hp1) ENNReal.ofReal_ne_top hexp hw_sub_weak).1
  have hmass_lim := tendsto_talentiLinMass_of_local_lp_d1p0 hp1 hp2_lt.le hpn hps2
    (fun k ↦ (hw_norm (φ (ψ k))).le) hloc_lp
  let rhs (k : ℕ) : ℝ := (p / 2) * Λ' *
    talentiLinMass n p (D1p0.sobolevEmbeddingL hexp (w (φ (ψ k)))) + 1 / ((φ (ψ k) : ℝ) + 1)
  have hlim_rhs : Tendsto rhs atTop
      (𝓝 ((p / 2) * Λ' * talentiLinMass n p (D1p0.sobolevEmbeddingL hexp w₀))) := by
    have h1 : Tendsto (fun k ↦ (1 : ℝ) / ((φ (ψ k) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    simpa [rhs] using (hmass_lim.const_mul ((p / 2) * Λ')).add h1
  by_cases hw₀_ne : w₀ = 0
  · subst hw₀_ne
    have hm₀ : talentiLinMass n p (D1p0.sobolevEmbeddingL hexp (0 :
        D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p))) = 0 :=
      talentiLinMass_sobolevEmbeddingL_zero hp1 hpn
    rw [hm₀, mul_zero] at hlim_rhs
    exact false_of_subquadratic_w0_zero hp1 hp2_lt hpn hδ_gap_lt1 hc_L_pos hae_ne hV_grad_cont
      (fun k ↦ hs_pos (φ (ψ k))) (fun k ↦ hS_meas (φ (ψ k))) (fun k ↦ hw_norm (φ (ψ k)))
      (fun k ↦ hsec_int (φ (ψ k))) (fun k ↦ hex_bound (φ (ψ k))) (fun k ↦ hS_nn (φ (ψ k)))
      (fun k ↦ hL_nn (φ (ψ k))) (hL_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop) hlim_rhs
  · exact false_of_subquadratic_w0_ne_zero hp0 hΛ_pos hδ_gap_lt1 hΛ'_lt_gap hc_L_pos
      (integrable_talentiLinMass_pos_of_ne hp1 hpn hps2 hw₀_ne) hΦ_weak
      (fun k ↦ hs_pos (φ (ψ k))) (fun k ↦ hL_nn (φ (ψ k)))
      (fun k ↦ by rw [hΦ_norm_sq (ψ k)]; exact hex_bound (φ (ψ k))) hlim_rhs
      (hgap₀.trans_eq hΦ₀_norm_sq.symm)

private abbrev isTalentiMassOrthD1p0 (n : ℕ) (p : ℝ) (hp1 : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) : Prop :=
  let fv := (D1p0.sobolevEmbeddingL
    (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v :
    EuclideanSpace ℝ (Fin n) → ℝ)
  (∫ y : EuclideanSpace ℝ (Fin n),
    talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) ∧
  (∫ y : EuclideanSpace ℝ (Fin n),
    talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) ∧
  (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
    talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv y = 0)

private lemma talenti_orthogonality_coercivity_d1p0_two {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hp2 : p = 2) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] {Λ' : ℝ} (hΛ' : Λ' < talentiSpectralGap n p) :
    ∃ δ > 0, ∃ c₂ > 0, ∀
      (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      ‖v‖ < δ → isTalentiMassOrthD1p0 n p hp1 hpn v →
      (p / 2) * Λ' * talentiLinMass n p (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v) +
          c₂ * ‖v‖ ^ 2 ≤
        ∫ y : EuclideanSpace ℝ (Fin n), talentiGradExcessPt p y (v.1 y) := by
  subst hp2
  let E := EuclideanSpace ℝ (Fin n)
  have hn1 : 1 ≤ n := by exact_mod_cast two_pos.trans hpn
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hae_ne : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have hΛ_pos : 0 < talentiSpectralGap n 2 := talentiSpectralGap_pos hp1 hpn
  let Λ : ℝ := talentiSpectralGap n 2
  let θ : ℝ := (Λ - max Λ' 0) / (2 * Λ)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr (max_lt hΛ' hΛ_pos)) (by positivity)
  have hθ_lt1 : θ < 1 := by
    dsimp [θ]; rw [div_lt_one (by positivity)]; linarith [le_max_right Λ' 0, hΛ_pos]
  have hΛ'_le : Λ' ≤ (1 - θ) * Λ := by
    have h1 : (1 - θ) * Λ = (Λ + max Λ' 0) / 2 := by
      dsimp [θ]; rw [one_sub_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hΛ_pos.ne']; ring
    rw [h1]; linarith [le_max_left Λ' 0, le_max_right Λ' 0, hΛ']
  refine ⟨1, one_pos, θ, hθ_pos, ?_⟩
  rintro v _ ⟨horthAmp, horthDil, horthTrans⟩
  let fv : E → ℝ := D1p0.sobolevEmbeddingL
    (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v
  have hv_norm_sq : ∫ y : E, ‖(v.1 : E → E) y‖ ^ 2 = ‖v‖ ^ 2 := by
    have hval := D1p0.integral_norm_rpow_eq_norm_rpow hp1 v
    rw [← Real.rpow_two ‖v‖, ← hval]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (Real.rpow_two _).symm)
  have hv_wint : Integrable (fun y : E ↦
      |talentiRadialDeriv n 2 ‖y‖| ^ ((2 : ℝ) - 2) * ‖(v.1 : E → E) y‖ ^ 2) volume := by
    simp only [sub_self, Real.rpow_zero, one_mul]
    have hmem : MemLp (v.1 : E → E) (ENNReal.ofReal 2) volume :=
      (Lp.memLp v.1).mono_measure volume_le_restrict_top_sub'
    have hi := hmem.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal zero_le_two] at hi
    exact hi.congr (ae_of_all _ fun y ↦ by dsimp only; exact Real.rpow_two _)
  have hgap := talenti_secondVar_spectral_gap_d1p0 hp1 hpn hps2 v hv_wint
    ⟨horthAmp, horthDil, horthTrans⟩
  have hsec_eq : ∫ y : E, PDE.pLaplaceSecondVar 2 (gradient (talentiProfile 2) y) (v.1 y) =
      ‖v‖ ^ 2 := by
    rw [← hv_norm_sq]; refine integral_congr_ae (hae_ne.mono fun y hy ↦ ?_)
    have hne : gradient (talentiProfile (n := n) 2) y ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_gradient_talentiProfile hp1 hpn y]
      exact abs_ne_zero.mpr (talentiRadialDeriv_neg hp1 hpn (norm_pos_iff.mpr hy)).ne
    exact PDE.pLaplaceSecondVar_two_of_ne hne (v.1 y)
  have hex_eq : ∫ y : E, talentiGradExcessPt 2 y (v.1 y) = ‖v‖ ^ 2 := by
    rw [← hv_norm_sq]; refine integral_congr_ae (hae_ne.mono fun y hy ↦ ?_)
    have hne : gradient (talentiProfile (n := n) 2) y ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_gradient_talentiProfile hp1 hpn y]
      exact abs_ne_zero.mpr (talentiRadialDeriv_neg hp1 hpn (norm_pos_iff.mpr hy)).ne
    dsimp only; rw [talentiGradExcessPt_def, PDE.norm_add_rpow_two_eq_taylor hne (v.1 y),
      PDE.pLaplaceSecondVar_two_of_ne hne]; ring
  rw [hsec_eq] at hgap; rw [hex_eq]
  have hmass_nn : 0 ≤ talentiLinMass n 2 fv := talentiLinMass_nonneg hp1 hpn _
  calc (2 / 2 : ℝ) * Λ' * talentiLinMass n 2 fv + θ * ‖v‖ ^ 2
      ≤ (2 / 2 : ℝ) * ((1 - θ) * Λ) * talentiLinMass n 2 fv + θ * ‖v‖ ^ 2 := by gcongr
    _ = (1 - θ) * ((2 / 2 : ℝ) * Λ * talentiLinMass n 2 fv) + θ * ‖v‖ ^ 2 := by ring
    _ ≤ (1 - θ) * ‖v‖ ^ 2 + θ * ‖v‖ ^ 2 := by gcongr
    _ = ‖v‖ ^ 2 := by ring

private theorem talenti_orthogonality_coercivity_d1p0_of_le_two_aux {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    {Λ' : ℝ} (hΛ' : Λ' < talentiSpectralGap n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ δ > 0, ∃ c₂ > 0, ∀
      (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      ‖v‖ < δ → isTalentiMassOrthD1p0 n p hp1 hpn v →
      (p / 2) * Λ' * talentiLinMass n p (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v) +
          c₂ * ‖v‖ ^ 2 ≤
        ∫ y : EuclideanSpace ℝ (Fin n), talentiGradExcessPt p y (v.1 y) := by
  rcases eq_or_lt_of_le hp2 with hp2_eq | hp2_lt
  · exact talenti_orthogonality_coercivity_d1p0_two hp1 hp2_eq hpn hps2 hΛ'
  · let E := EuclideanSpace ℝ (Fin n)
    have hp0 : 0 < p := zero_lt_one.trans hp1
    have hn1 : 1 ≤ n := by exact_mod_cast hp0.trans hpn
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    have hae_ne : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    have hΛ_pos : 0 < talentiSpectralGap n p := talentiSpectralGap_pos hp1 hpn
    have hexp : (ENNReal.ofReal (sobolevConjugate n p))⁻¹ +
        (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ :=
      sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
    let Λ : ℝ := talentiSpectralGap n p
    let δ_gap : ℝ := (Λ - max Λ' 0) / (2 * Λ)
    have hδ_gap_pos : 0 < δ_gap := div_pos (sub_pos.mpr (max_lt hΛ' hΛ_pos)) (by positivity)
    have hδ_gap_lt1 : δ_gap < 1 := by
      dsimp [δ_gap]; rw [div_lt_one (by positivity)]; linarith [le_max_right Λ' 0]
    have hΛ'_lt_gap : Λ' < (1 - δ_gap) * Λ := by
      have h1 : (1 - δ_gap) * Λ = (Λ + max Λ' 0) / 2 := by
        dsimp [δ_gap]; rw [one_sub_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hΛ_pos.ne']; ring
      rw [h1]; linarith [le_max_left Λ' 0, le_max_right Λ' 0, hΛ']
    obtain ⟨η, hη_pos, hloc_tay⟩ :=
      PDE.exists_taylor_secondVar_le_norm_add_rpow.{0} hp1 hδ_gap_pos
    by_contra hcon; push Not at hcon
    have hex_seq (k : ℕ) :
        ∃ v : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p),
          ‖v‖ < 1 / ((k : ℝ) + 1) ∧
          (∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y *
            (D1p0.sobolevEmbeddingL hexp v : E → ℝ) y = 0) ∧
          (∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y *
            (D1p0.sobolevEmbeddingL hexp v : E → ℝ) y = 0) ∧
          (∀ i : Fin n, ∫ y : E,
            talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y *
            (D1p0.sobolevEmbeddingL hexp v : E → ℝ) y = 0) ∧
          ∫ y : E, talentiGradExcessPt p y (v.1 y) <
            (p / 2) * Λ' * talentiLinMass n p (D1p0.sobolevEmbeddingL hexp v) +
              (1 / ((k : ℝ) + 1)) * ‖v‖ ^ 2 := by
      obtain ⟨v, hv_norm, horth, hv_lt⟩ :=
        hcon (1 / ((k : ℝ) + 1)) (by positivity) (1 / ((k : ℝ) + 1)) (by positivity)
      rcases horth with ⟨hamp, hdil, htr⟩
      exact ⟨v, hv_norm, hamp, hdil, htr, hv_lt⟩
    choose v hv_norm hv_amp hv_dil hv_tr hv_ineq using hex_seq
    have hv_ne (k : ℕ) : v k ≠ 0 := fun h0 ↦ by
      have hlt := hv_ineq k
      rw [h0, integral_talentiGradExcessPt_d1p0_zero,
        talentiLinMass_sobolevEmbeddingL_zero hp1 hpn, norm_zero] at hlt
      linarith
    let s : ℕ → ℝ := fun k ↦ ‖v k‖
    have hs_def (k : ℕ) : s k = ‖v k‖ := rfl
    have hs_pos (k : ℕ) : 0 < s k := norm_pos_iff.mpr (hv_ne k)
    have hs_lim : Tendsto s atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hs_pos k).le) (fun k ↦ (hv_norm k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    let w : ℕ → D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p) := fun k ↦ (s k)⁻¹ • v k
    have hw_def (k : ℕ) : w k = (s k)⁻¹ • v k := rfl
    have hw_norm (k : ℕ) : ‖w k‖ = 1 := by
      dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos k).le)]
      exact inv_mul_cancel₀ (hs_pos k).ne'
    have hw_orth (k : ℕ) :
        let fv := (D1p0.sobolevEmbeddingL hexp (w k) : E → ℝ)
        (∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) ∧
        (∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) ∧
        (∀ i : Fin n, ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
          talentiTransMode p i y * fv y = 0) :=
      orthogonality_smul_d1p0 hp1 hpn (s k)⁻¹ (v k) (hv_amp k) (hv_dil k) (hv_tr k)
    let S : ℕ → Set E := fun k ↦ {y : E |
      ‖((v k : Lp E (ENNReal.ofReal p) ((volume : Measure E).restrict (⊤ : Opens E))) : E → E) y‖ ≤
        η * ‖gradient (talentiProfile p) y‖}
    have hV_grad_cont : Continuous (gradient (talentiProfile p) : E → E) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((contDiff_talentiProfile (n := n) hp1).continuous_fderiv one_ne_zero)
    have hS_meas (k : ℕ) : MeasurableSet (S k) :=
      measurableSet_le (Lp.stronglyMeasurable _ |>.measurable.norm)
        (measurable_const.mul hV_grad_cont.norm.measurable)
    let c_L : ℝ := (p * (p - 1) / 2) * (1 + η⁻¹) ^ (p - 2)
    have hc_L_pos : 0 < c_L := by have : 0 < p - 1 := sub_pos.mpr hp1; dsimp [c_L]; positivity
    have hw_ae_smul (k : ℕ) : ∀ᵐ y : E ∂volume, (w k).1 y = (s k)⁻¹ • (v k).1 y :=
      coeFn_d1p0_smul (s k)⁻¹ (v k)
    clear_value s w δ_gap
    have hpt_split (k : ℕ) : ∀ᵐ y : E ∂volume,
        (1 - δ_gap) * (s k) ^ 2 *
          ((S k).indicator (fun y ↦ PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y)
            ((w k).1 y)) y) +
        c_L * (s k) ^ p *
          ((S k)ᶜ.indicator (fun y ↦ ‖(w k).1 y‖ ^ p) y) ≤
        talentiGradExcessPt p y ((v k).1 y) := by
      filter_upwards [hae_ne, hw_ae_smul k] with y hy0 hy_smul
      have hne_g : gradient (talentiProfile (n := n) p) y ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_gradient_talentiProfile hp1 hpn y]
        exact abs_ne_zero.mpr (talentiRadialDeriv_neg hp1 hpn (norm_pos_iff.mpr hy0)).ne
      have hvw : (v k).1 y = s k • (w k).1 y := by
        rw [hy_smul, smul_smul, mul_inv_cancel₀ (hs_pos k).ne', one_smul]
      have hsub := subquadratic_pt_split_ineq hp1 hp2_lt hη_pos (hs_pos k) hvw
        (hloc_tay (gradient (talentiProfile p) y) ((v k).1 y) hne_g)
      simpa only [S, indicator, mem_compl_iff, mem_ofPred_eq, c_L] using hsub
    clear_value S c_L
    have hv_p_int (k : ℕ) : Integrable (fun y : E ↦ talentiGradExcessPt p y ((v k).1 y)) volume :=
      (integrable_and_integral_talentiGradExcess_d1p0 hp1 hpn (v k)).1
    clear hcon hv_norm hv_amp hv_dil hv_tr hv_ne hw_ae_smul
    have hsec_int (k : ℕ) : Integrable (fun y : E ↦ (S k).indicator (fun y ↦
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y)) y) volume := by
      have hmeas : AEStronglyMeasurable (fun y : E ↦ (S k).indicator (fun y ↦
          PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y)) y) volume := by
        have hm1 : Measurable (fun y : E ↦ talentiSecondVarSqrt p y ((w k).1 y)) :=
          measurable_talentiSecondVarSqrt_comp hp1 hpn (Lp.stronglyMeasurable _ |>.measurable)
        exact ((hm1.norm.pow_const 2).aestronglyMeasurable.congr (hae_ne.mono fun y hy ↦
          norm_sq_talentiSecondVarSqrt hp1 hpn hy ((w k).1 y))).indicator (hS_meas k)
      have hfac_pos : 0 < (1 - δ_gap) * (s k) ^ 2 :=
        mul_pos (sub_pos.mpr hδ_gap_lt1) (sq_pos_of_pos (hs_pos k))
      refine ((hv_p_int k).const_mul ((1 - δ_gap) * (s k) ^ 2)⁻¹).mono' hmeas ?_
      filter_upwards [hpt_split k] with y hpt
      have hnn_ind : 0 ≤ (S k).indicator (fun y ↦
          PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y)) y :=
        indicator_apply_nonneg fun _ ↦ PDE.pLaplaceSecondVar_nonneg hp1 _ _
      have hnn_L : 0 ≤ c_L * (s k) ^ p * ((S k)ᶜ.indicator (fun y ↦ ‖(w k).1 y‖ ^ p) y) :=
        mul_nonneg (mul_nonneg hc_L_pos.le (Real.rpow_nonneg (hs_pos k).le _))
          (indicator_apply_nonneg fun _ ↦ by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn_ind]
      have hle_pt : (1 - δ_gap) * (s k) ^ 2 *
          (S k).indicator (fun y ↦ PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y)
            ((w k).1 y)) y ≤
          talentiGradExcessPt p y ((v k).1 y) := (le_add_of_nonneg_right hnn_L).trans hpt
      exact (le_inv_mul_iff₀ hfac_pos).mpr hle_pt
    have hint_le_seq (k : ℕ) : ((1 - δ_gap) * (s k) ^ 2) *
          (∫ y in S k, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y)) +
        (c_L * (s k) ^ p) * ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p ≤
        (p / 2) * Λ' * talentiLinMass n p (D1p0.sobolevEmbeddingL hexp (v k)) +
          (1 / ((k : ℝ) + 1)) * ‖v k‖ ^ 2 := by
      have hw_p_int : Integrable (fun y : E ↦ ‖(w k).1 y‖ ^ p) volume := by
        have hm : MemLp ((w k).1 : E → E) (ENNReal.ofReal p) volume :=
          (Lp.memLp (w k).1).mono_measure volume_le_restrict_top_sub'
        have hi := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        rwa [ENNReal.toReal_ofReal hp0.le] at hi
      have hw_ind_int : Integrable ((S k)ᶜ.indicator fun z : E ↦ ‖(w k).1 z‖ ^ p) volume :=
        hw_p_int.indicator (hS_meas k).compl
      let g₁ : E → ℝ := (S k).indicator fun z ↦
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) z) ((w k).1 z)
      let g₂ : E → ℝ := (S k)ᶜ.indicator fun z ↦ ‖(w k).1 z‖ ^ p
      let c₁ : ℝ := (1 - δ_gap) * (s k) ^ 2; let c₂ : ℝ := c_L * (s k) ^ p
      have hf₁ := (hsec_int k).const_mul c₁; have hf₂ := hw_ind_int.const_mul c₂
      have hint_mono := integral_mono_ae (hf₁.add hf₂) (hv_p_int k) (hpt_split k)
      have h1 : (∫ y : E, c₁ * g₁ y) =
          c₁ * ∫ y in S k, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y) :=
        (integral_const_mul (μ := (volume : Measure E)) c₁ g₁).trans
          (congrArg (c₁ * ·) (integral_indicator (μ := (volume : Measure E)) (hS_meas k)))
      have h2 : (∫ y : E, c₂ * g₂ y) = c₂ * ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p :=
        (integral_const_mul (μ := (volume : Measure E)) c₂ g₂).trans
          (congrArg (c₂ * ·) (integral_indicator (μ := (volume : Measure E)) (hS_meas k).compl))
      have hint_sum := (integral_add hf₁ hf₂).trans (congrArg₂ (· + ·) h1 h2)
      exact hint_sum.symm.le.trans (hint_mono.trans (hv_ineq k).le)
    have hex_bound (k : ℕ) :
        (1 - δ_gap) *
          (∫ y in S k, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y)) +
        c_L * (s k) ^ (p - 2) * ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p ≤
        (p / 2) * Λ' * talentiLinMass n p (D1p0.sobolevEmbeddingL hexp (w k)) +
          1 / ((k : ℝ) + 1) := by
      have hsr_eq : c_L * (s k) ^ p / (s k) ^ 2 = c_L * (s k) ^ (p - 2) := by
        rw [mul_div_assoc, ← Real.rpow_natCast (s k) 2, ← Real.rpow_sub (hs_pos k)]; push_cast; rfl
      have hmass_scale : talentiLinMass n p (D1p0.sobolevEmbeddingL hexp (v k)) =
          (s k) ^ 2 * talentiLinMass n p (D1p0.sobolevEmbeddingL hexp (w k)) := by
        have h1 : talentiLinMass n p (D1p0.sobolevEmbeddingL hexp (w k)) =
            ((s k)⁻¹) ^ 2 * talentiLinMass n p (D1p0.sobolevEmbeddingL hexp (v k)) :=
          (congrArg (fun u ↦ talentiLinMass n p (D1p0.sobolevEmbeddingL hexp u))
            (hw_def k)).trans (talentiLinMass_smul_d1p0 hp1 hpn (s k)⁻¹ (v k))
        rw [h1, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (hs_pos k).ne'), one_mul]
      exact subquadratic_hex_div_alg (hs_pos k) (hs_def k).symm hsr_eq hmass_scale (hint_le_seq k)
    clear hv_ineq hpt_split hs_def hv_p_int hw_def hint_le_seq
    obtain ⟨C_M, hCM_nn, hCM_fn⟩ := exists_talentiLinMass_le_of_norm_le_one hp1 hpn hps2 hexp
    obtain ⟨C_tot, hC_tot_pos, hC_tot_le⟩ := subquadratic_ctot_pos_and_le (Λ' := Λ') hp0 hCM_nn
    have hupper (k : ℕ) :
        (1 - δ_gap) *
            (∫ y in S k, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y)) +
          c_L * (s k) ^ (p - 2) * ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p ≤ C_tot :=
      hC_tot_le k (hCM_fn (w k) (hw_norm k)).1 (hCM_fn (w k) (hw_norm k)).2 (hex_bound k)
    have hS_nn (k : ℕ) : 0 ≤
        ∫ y in S k, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y) :=
      setIntegral_nonneg (hS_meas k) fun y _ ↦ PDE.pLaplaceSecondVar_nonneg hp1 _ _
    have hL_nn (k : ℕ) : 0 ≤ ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p :=
      setIntegral_nonneg (hS_meas k).compl fun y _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hL_lim : Tendsto (fun k ↦ ∫ y in (S k)ᶜ, ‖(w k).1 y‖ ^ p) atTop (𝓝 0) :=
      subquadratic_L_lim hp2_lt hs_pos hs_lim hδ_gap_lt1 hc_L_pos hS_nn hL_nn hupper
    have hS_ub (k : ℕ) : ∫ y in S k,
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((w k).1 y) ≤
          C_tot / (1 - δ_gap) :=
      subquadratic_S_ub hδ_gap_lt1 hc_L_pos (hs_pos k) (hL_nn k) (hupper k)
    exact false_of_subquadratic_seq_aux hp1 hp2_lt hpn hps2 hΛ_pos hδ_gap_lt1 hΛ'_lt_gap hc_L_pos
      hae_ne hV_grad_cont hs_pos hS_meas hw_norm hw_orth hsec_int hex_bound hS_nn hL_nn hL_lim
      hS_ub

/-- **Subquadratic nonlinear gradient-excess spectral coercivity** (`1 < p ≤ 2`, `2 < p*`):
for every `Λ' < talentiSpectralGap n p`, there exist `δ > 0` and `c₂ > 0` such that every
`v ∈ D^{1,p}_0(ℝⁿ)` with `‖v‖ < δ` and `(n + 2)`-orthogonal Sobolev embedding satisfies
`(p / 2) * Λ' * talentiLinMass n p fv + c₂ * ‖v‖ ^ 2 ≤ ∫ talentiGradExcessPt p y (v.1 y)`. -/
theorem talenti_orthogonality_coercivity_d1p0_of_le_two {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] {Λ' : ℝ} (hΛ' : Λ' < talentiSpectralGap n p) :
    ∃ δ > 0, ∃ c₂ > 0, ∀
      (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      let fv := (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v :
        EuclideanSpace ℝ (Fin n) → ℝ)
      ‖v‖ < δ →
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) →
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) →
      (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv y = 0) →
      (p / 2) * Λ' * talentiLinMass n p fv + c₂ * ‖v‖ ^ 2 ≤
        ∫ y : EuclideanSpace ℝ (Fin n), talentiGradExcessPt p y (v.1 y) := by
  obtain ⟨δ, hδ, c₂, hc₂, haux⟩ :=
    talenti_orthogonality_coercivity_d1p0_of_le_two_aux hp1 hp2 hpn hps2 hΛ'
  exact ⟨δ, hδ, c₂, hc₂, fun v hv hamp hdil htr ↦ haux v hv ⟨hamp, hdil, htr⟩⟩

end SubquadraticCoercivity

/-! ### 3. Local orthogonal Sobolev deficit and quantitative gradient stability (`1 < p ≤ 2`) -/

section SubquadraticLocalStability

/-- **Subquadratic local orthogonal Sobolev coercivity (`1 < p ≤ 2`, `2 < p*`)**:
there exist `δ > 0` and `c > 0` such that every small `(n + 2)`-orthogonal perturbation
`v ∈ D^{1,p}_0(ℝⁿ)` (`‖v‖ < δ`) satisfies
`c * ‖v‖ ^ 2 ≤ ‖talentiProfileD1p0 n p + v‖ ^ p - S_{n,p}^(-p) * ‖sobolevEmbeddingL (V + v)‖ ^ p`.
-/
theorem exists_local_orthogonal_sobolev_coercivity_of_le_two {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ δ > 0, ∃ c > 0,
      ∀ (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      let fv := (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v :
        EuclideanSpace ℝ (Fin n) → ℝ)
      ‖v‖ < δ →
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) →
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) →
      (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv y = 0) →
      c * ‖v‖ ^ 2 ≤
        ‖talentiProfileD1p0 n p + v‖ ^ p -
          sharpSobolevConst n p ^ (-p) *
            ‖D1p0.sobolevEmbeddingL
              (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn)
              (talentiProfileD1p0 n p + v)‖ ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let q := sobolevConjugate n p
  have hps_pos : 0 < q := sobolevConjugate_pos hp0 hpn
  have hps1 : 0 < q - 1 := by dsimp [q]; linarith
  have hgap := sobolevConjugate_sub_one_lt_talentiSpectralGap hp1 hpn
  let Λ' : ℝ := (q - 1 + talentiSpectralGap n p) / 2
  have hΛ'_lt : Λ' < talentiSpectralGap n p := by dsimp [Λ', q]; linarith
  have hΛ'_gt : q - 1 < Λ' := by dsimp [Λ', q]; linarith
  let ε_rhs : ℝ := (Λ' - (q - 1)) / (2 * (q - 1))
  have hε_rhs_pos : 0 < ε_rhs := div_pos (sub_pos.mpr hΛ'_gt) (by positivity)
  have hε_bound : (1 + ε_rhs) * (q - 1) ≤ Λ' := by
    linarith [show ε_rhs * (q - 1) = (Λ' - (q - 1)) / 2 by dsimp [ε_rhs]; field_simp [hps1.ne']]
  obtain ⟨δ₁, hδ₁, c₂, hc₂, hcoerc⟩ :=
    talenti_orthogonality_coercivity_d1p0_of_le_two hp1 hp2 hpn hps2 hΛ'_lt
  obtain ⟨C_rhs, hC_rhs, hrhs⟩ :=
    exists_sobolev_rhs_upper_bound_d1p0 hp1 hpn hps2 hε_rhs_pos
  have hexp_pos : 0 < q - 2 := sub_pos.mpr hps2
  let δ₂ : ℝ := (c₂ / (2 * C_rhs)) ^ (1 / (q - 2))
  have hδ₂ : 0 < δ₂ := Real.rpow_pos_of_pos (div_pos hc₂ (by positivity)) _
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, c₂ / 2, half_pos hc₂, ?_⟩
  intro v fv hv_norm horthAmp horthDil horthTrans
  have hlin_zero : ∫ y : E, talentiProfile p y ^ (q - 1) * fv y = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans horthAmp
    rw [talentiAmpMode_def, mul_assoc (talentiProfile p y ^ (q - 2)),
      ← mul_assoc (talentiProfile p y ^ (q - 2)),
      ← Real.rpow_add_one (talentiProfile_pos hp1 hpn y).ne']; congr 2; ring
  have hex_id := (integrable_and_integral_talentiGradExcess_d1p0 hp1 hpn v).2
  rw [hlin_zero, mul_zero, sub_zero] at hex_id
  have hlow := hcoerc v (hv_norm.trans_le (min_le_left _ _)) horthAmp horthDil horthTrans
  rw [hex_id] at hlow; have hup := hrhs v horthAmp
  have hmass_cmp : (1 + ε_rhs) * (p / 2) * (q - 1) * talentiLinMass n p fv ≤
      (p / 2) * Λ' * talentiLinMass n p fv := by
    linarith [mul_le_mul_of_nonneg_right hε_bound
      (mul_nonneg (by positivity : (0 : ℝ) ≤ p / 2) (talentiLinMass_nonneg hp1 hpn fv))]
  have htail_le : C_rhs * ‖v‖ ^ q ≤ (c₂ / 2) * ‖v‖ ^ 2 := by
    have hv_q2 : ‖v‖ ^ (q - 2) ≤ c₂ / (2 * C_rhs) := by
      have h1 := Real.rpow_le_rpow (norm_nonneg v)
        (hv_norm.trans_le (min_le_right _ _)).le hexp_pos.le
      dsimp only [δ₂] at h1
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h1
    have hq_split : ‖v‖ ^ q = ‖v‖ ^ (q - 2) * ‖v‖ ^ 2 := by
      rcases eq_or_ne v 0 with rfl | hv0
      · rw [norm_zero, Real.zero_rpow hps_pos.ne', sq, zero_mul, mul_zero]
      · rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hv0)]; congr 1; push_cast
        ring
    have hC_q2 : C_rhs * ‖v‖ ^ (q - 2) ≤ c₂ / 2 := by
      linarith [mul_le_mul_of_nonneg_left hv_q2 hC_rhs.le,
        show C_rhs * (c₂ / (2 * C_rhs)) = c₂ / 2 by field_simp [hC_rhs.ne']]
    rw [hq_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC_q2 (sq_nonneg _)
  linarith

private lemma norm_smul_translate_dilate_d1p0 {n : ℕ} {p c lam : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (y₀ : EuclideanSpace ℝ (Fin n))
    (w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    ‖c • D1p0.translate volume (ENNReal.ofReal p) (-y₀)
      (D1p0.dilate volume (ENNReal.ofReal p) lam hlam w)‖ ^ p = c ^ p * ‖w‖ ^ p := by
  have h : ‖c • D1p0.translate volume (ENNReal.ofReal p) (-y₀)
      (D1p0.dilate volume (ENNReal.ofReal p) lam hlam w)‖ = c * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  rw [h, Real.mul_rpow hc.le (norm_nonneg w)]

private lemma norm_emb_smul_translate_dilate_d1p0 {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hc : 0 < c) (hlam : 0 < lam)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (y₀ : EuclideanSpace ℝ (Fin n))
    (w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
    ‖D1p0.sobolevEmbeddingL hexp
      (c • D1p0.translate volume (ENNReal.ofReal p) (-y₀)
        (D1p0.dilate volume (ENNReal.ofReal p) lam hlam w))‖ ^ p =
      c ^ p * ‖D1p0.sobolevEmbeddingL hexp w‖ ^ p := by
  intro hexp
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  have h : ‖D1p0.sobolevEmbeddingL hexp
      (c • D1p0.translate volume (ENNReal.ofReal p) (-y₀)
        (D1p0.dilate volume (ENNReal.ofReal p) lam hlam w))‖ =
      c * ‖D1p0.sobolevEmbeddingL hexp w‖ := by
    rw [map_smul, D1p0.sobolevEmbeddingL_translate ENNReal.ofReal_ne_top hexp,
      D1p0.sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top hexp hlam,
      norm_smul, Real.norm_of_nonneg hc.le,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  rw [h, Real.mul_rpow hc.le (norm_nonneg _)]

private lemma eq_smul_translate_dilate_add_of_sub_eq {n : ℕ} {p c lam : ℝ}
    (hlam : 0 < lam) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (y₀ : EuclideanSpace ℝ (Fin n))
    (u v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))
    (hrecon : u - talentiBubbleD1p0 n p c lam y₀ =
      c • D1p0.translate volume (ENNReal.ofReal p) (-y₀)
        (D1p0.dilate volume (ENNReal.ofReal p) lam hlam v)) :
    u = c • D1p0.translate volume (ENNReal.ofReal p) (-y₀)
      (D1p0.dilate volume (ENNReal.ofReal p) lam hlam (talentiProfileD1p0 n p + v)) := by
  rw [map_add, map_add, smul_add,
    ← (talentiBubbleD1p0_def n p c lam y₀).trans (dite_eq_left hlam)]
  exact eq_add_of_sub_eq' hrecon

private lemma exists_local_talenti_gradient_stability_aux {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    {δ_orth c_orth : ℝ} (hδ_orth : 0 < δ_orth) (hc_orth : 0 < c_orth)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (horth_coerc : ∀ (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      let fv := (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) v :
        EuclideanSpace ℝ (Fin n) → ℝ)
      ‖v‖ < δ_orth →
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) →
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) →
      (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv y = 0) →
      c_orth * ‖v‖ ^ 2 ≤
        ‖talentiProfileD1p0 n p + v‖ ^ p -
          sharpSobolevConst n p ^ (-p) *
            ‖D1p0.sobolevEmbeddingL
              (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn)
              (talentiProfileD1p0 n p + v)‖ ^ p) :
    ∃ δ > 0, ∃ C > 0,
      ∀ (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      ‖u - talentiProfileD1p0 n p‖ < δ →
      ∃ (c lam : ℝ), 0 < c ∧ 0 < lam ∧ ∃ y₀ : EuclideanSpace ℝ (Fin n),
        ‖u - talentiBubbleD1p0 n p c lam y₀‖ ^ 2 ≤
          C * (sharpSobolevConst n p ^ p * ‖u‖ ^ p -
            ‖D1p0.sobolevEmbeddingL
              (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) u‖ ^
              p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp1 hpn
  let ε_proj : ℝ := min δ_orth (1 / 2)
  have hε_proj : 0 < ε_proj := lt_min hδ_orth (by norm_num)
  obtain ⟨δ_proj, hδ_proj, hproj⟩ :=
    exists_talenti_orthogonal_projection (n := n) hp1 hpn hps2 hε_proj
  let C_stab : ℝ := 4 / (c_orth * sharpSobolevConst n p ^ p * (1 / 2) ^ p)
  have hC_stab_pos : 0 < C_stab := by dsimp [C_stab]; positivity
  refine ⟨δ_proj, hδ_proj, C_stab, hC_stab_pos, fun u hu ↦ ?_⟩
  obtain ⟨c, lam, hc_pos, hlam_pos, y₀, hc_near, -, -, hv_lt, hrecon, hnorm_eq,
    horthAmp, horthDil, horthTrans⟩ := hproj u hu
  let v := talentiRescaledRemainder p c lam y₀ u
  have hv_δ : ‖v‖ < δ_orth := hv_lt.trans_le (min_le_left _ _)
  have hc_near_half : |c - 1| < 1 / 2 := hc_near.trans_le (min_le_right _ _)
  have hc_lo : 1 / 2 < c := by linarith only [(abs_lt.mp hc_near_half).1]
  have hc_hi : c < 2 := by linarith only [(abs_lt.mp hc_near_half).2]
  have hcoerc_v := horth_coerc v hv_δ horthAmp horthDil horthTrans
  have hexp : (ENNReal.ofReal (sobolevConjugate n p))⁻¹ +
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ :=
    sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  let w_sum := talentiProfileD1p0 n p + v
  have hu_eq : u = c • D1p0.translate volume (ENNReal.ofReal p) (-y₀)
      (D1p0.dilate volume (ENNReal.ofReal p) lam hlam_pos w_sum) :=
    eq_smul_translate_dilate_add_of_sub_eq hlam_pos y₀ u v hrecon
  have hcoerc_v' : c_orth * ‖v‖ ^ 2 ≤
      ‖w_sum‖ ^ p - sharpSobolevConst n p ^ (-p) * ‖D1p0.sobolevEmbeddingL hexp w_sum‖ ^ p :=
    hcoerc_v
  have hnorm_eq' : ‖u - talentiBubbleD1p0 n p c lam y₀‖ = c * ‖v‖ := hnorm_eq
  clear hproj horthAmp horthDil horthTrans hcoerc_v hrecon hnorm_eq hv_lt
  clear_value v w_sum
  have hu_norm_p : ‖u‖ ^ p = c ^ p * ‖w_sum‖ ^ p := by
    have h := norm_smul_translate_dilate_d1p0 hc_pos hlam_pos y₀ w_sum
    rwa [← hu_eq] at h
  have hu_emb_norm_p : ‖D1p0.sobolevEmbeddingL hexp u‖ ^ p =
      c ^ p * ‖D1p0.sobolevEmbeddingL hexp w_sum‖ ^ p := by
    have h := norm_emb_smul_translate_dilate_d1p0 hp1 hpn hc_pos hlam_pos y₀ w_sum
    rwa [← hu_eq] at h
  have hS_inv : sharpSobolevConst n p ^ p * sharpSobolevConst n p ^ (-p) = 1 := by
    rw [← Real.rpow_add hS_pos, add_neg_cancel, Real.rpow_zero]
  have halg_def : ∀ (S S' cp A B : ℝ), S * S' = 1 →
      S * (cp * A) - cp * B = S * cp * (A - S' * B) := fun S S' cp A B hSS ↦ by
    linear_combination cp * B * hSS
  have hdef_eq : sharpSobolevConst n p ^ p * ‖u‖ ^ p -
      ‖D1p0.sobolevEmbeddingL hexp u‖ ^ p =
      sharpSobolevConst n p ^ p * c ^ p *
        (‖w_sum‖ ^ p -
          sharpSobolevConst n p ^ (-p) *
            ‖D1p0.sobolevEmbeddingL hexp w_sum‖ ^ p) :=
    (congrArg₂ Sub.sub (congrArg (sharpSobolevConst n p ^ p * ·) hu_norm_p) hu_emb_norm_p).trans
      (halg_def _ _ _ _ _ hS_inv)
  refine ⟨c, lam, hc_pos, hlam_pos, y₀, ?_⟩
  have hcp_lo : (1 / 2 : ℝ) ^ p ≤ c ^ p :=
    Real.rpow_le_rpow (by positivity) hc_lo.le hp0.le
  have hc2_le : c ^ 2 ≤ 4 := by nlinarith only [hc_pos, hc_hi]
  have hdenom_pos : 0 < c_orth * sharpSobolevConst n p ^ p * (1 / 2 : ℝ) ^ p := by positivity
  have halg_stab : ∀ (nv Dv : ℝ), 0 ≤ nv ^ 2 → c_orth * nv ^ 2 ≤ Dv →
      (c * nv) ^ 2 ≤ C_stab * (sharpSobolevConst n p ^ p * c ^ p * Dv) := by
    intro nv Dv hnv2 hco
    rw [mul_pow]
    have hDv_nn : 0 ≤ Dv := (mul_nonneg hc_orth.le hnv2).trans hco
    have hlow1 : c_orth * sharpSobolevConst n p ^ p * (1 / 2 : ℝ) ^ p * nv ^ 2 ≤
        sharpSobolevConst n p ^ p * c ^ p * Dv := by
      calc c_orth * sharpSobolevConst n p ^ p * (1 / 2 : ℝ) ^ p * nv ^ 2
          = sharpSobolevConst n p ^ p * (1 / 2 : ℝ) ^ p * (c_orth * nv ^ 2) := by ring
        _ ≤ sharpSobolevConst n p ^ p * (1 / 2 : ℝ) ^ p * Dv :=
            mul_le_mul_of_nonneg_left hco (by positivity)
        _ ≤ sharpSobolevConst n p ^ p * c ^ p * Dv :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcp_lo (by positivity)) hDv_nn
    calc c ^ 2 * nv ^ 2
        ≤ 4 * nv ^ 2 := mul_le_mul_of_nonneg_right hc2_le hnv2
      _ = C_stab * (c_orth * sharpSobolevConst n p ^ p * (1 / 2 : ℝ) ^ p * nv ^ 2) := by
          dsimp [C_stab]; field_simp [hdenom_pos.ne']
      _ ≤ C_stab * (sharpSobolevConst n p ^ p * c ^ p * Dv) :=
          mul_le_mul_of_nonneg_left hlow1 hC_stab_pos.le
  have h1 := halg_stab ‖v‖ (‖w_sum‖ ^ p - sharpSobolevConst n p ^ (-p) *
    ‖D1p0.sobolevEmbeddingL hexp w_sum‖ ^ p) (sq_nonneg ‖v‖) hcoerc_v'
  rwa [← hnorm_eq', ← hdef_eq] at h1

/-- **Subquadratic local Figalli–Zhang quantitative gradient stability around `talentiProfileD1p0`**
(`1 < p ≤ 2`, `2 < p*`): there exist `δ > 0` and `C > 0` such that for every `u ∈ D^{1,p}_0(ℝⁿ)`
with `‖u - talentiProfileD1p0 n p‖ < δ`, there exist `c > 0`, `lam > 0`, and `y₀ : ℝⁿ` satisfying
`‖u - talentiBubbleD1p0 n p c lam y₀‖ ^ 2 ≤ C * (S_{n,p}^p * ‖u‖ ^ p - ‖sobolevEmbeddingL u‖ ^ p)`.
-/
theorem exists_local_talenti_gradient_stability_of_le_two {n : ℕ} {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p) :
    ∃ δ > 0, ∃ C > 0, ∀ [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
      (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      ‖u - talentiProfileD1p0 n p‖ < δ →
      ∃ (c lam : ℝ), 0 < c ∧ 0 < lam ∧ ∃ y₀ : EuclideanSpace ℝ (Fin n),
        ‖u - talentiBubbleD1p0 n p c lam y₀‖ ^ 2 ≤
          C * (sharpSobolevConst n p ^ p * ‖u‖ ^ p -
            ‖D1p0.sobolevEmbeddingL
              (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp1) hpn) u‖ ^
              p) := by
  let hfact₀ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp1⟩
  obtain ⟨δ_orth, hδ_orth, c_orth, hc_orth, horth_coerc⟩ :=
    @exists_local_orthogonal_sobolev_coercivity_of_le_two n p hp1 hp2 hpn hps2 hfact₀
  obtain ⟨δ, hδ, C, hC, haux⟩ :=
    @exists_local_talenti_gradient_stability_aux n p hp1 hpn hps2 δ_orth c_orth
      hδ_orth hc_orth hfact₀ horth_coerc
  refine ⟨δ, hδ, C, hC, fun {hfact} u hu ↦ ?_⟩
  cases Subsingleton.elim hfact₀ hfact; exact haux u hu

/-- Non-vacuity `[Nontrivial]` witness in dimension `n = 3` at `p = 3 / 2`
(`2 * 3 / (3 + 2) < 3 / 2`, `sobolevConjugate 3 (3 / 2) = 3 > 2`). -/
theorem subquadratic_local_stability_witness :
    ∃ δ > 0, ∃ C > 0,
      ∀ [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2 : ℝ))]
        (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ (ENNReal.ofReal (3 / 2 : ℝ))),
        ‖u - talentiProfileD1p0 3 (3 / 2)‖ < δ →
        ∃ (c lam : ℝ), 0 < c ∧ 0 < lam ∧ ∃ y₀ : EuclideanSpace ℝ (Fin 3),
          ‖u - talentiBubbleD1p0 3 (3 / 2) c lam y₀‖ ^ 2 ≤
            C * (sharpSobolevConst 3 (3 / 2) ^ (3 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ) -
              ‖D1p0.sobolevEmbeddingL
                (sobolevConjugate_inv_add_finrank_inv_of_pos (by norm_num)
                  (by norm_num : (3 / 2 : ℝ) < 3))
                u‖ ^ (3 / 2 : ℝ)) := by
  have hps2 : 2 < sobolevConjugate 3 (3 / 2 : ℝ) := by rw [sobolevConjugate_def]; norm_num
  exact exists_local_talenti_gradient_stability_of_le_two (n := 3) (p := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) hps2

end SubquadraticLocalStability

end TauCeti
