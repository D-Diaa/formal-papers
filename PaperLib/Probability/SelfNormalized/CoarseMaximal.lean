module

public import PaperLib.Probability.SelfNormalized.BoundedSelfNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Coarse Self-Normalized Maximal Bound

Coarse Gaussian tail upper bound for self-normalized partial-sum maxima of i.i.d. centered real
random variables on the moderate-deviation regime
(`ProbabilityTheory.exists_coarse_selfNorm_walkPrefixMax_le`):
proved by deleting increments with `|ξ_i| > t⁻¹`, applying `finPartialSumMax_delete_le`,
factoring the retained conditional law, and invoking `bounded_selfNorm_max_bound`.

## Main declarations

- `ProbabilityTheory.rpow_integral_sq_le_integral_abs_rpow`
- `ProbabilityTheory.comparison_implies_truncKernel_and_sampleSize`
- `ProbabilityTheory.exists_coarse_selfNorm_walkPrefixMax_le`
-/

@[expose] public section

open Finset Filter MeasureTheory PaperLib.Probability Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Comparison regime, Lyapunov lower bound, and binomial MGF helpers -/

section CoarseHelpers

/-- Lyapunov's inequality for `2 < p ≤ 3`: `(∫ X^2)^(p/2) ≤ ∫ |X|^p` on a probability space,
proved via Young's inequality for conjugate exponents `p / 2` and `p / (p - 2)`. -/
theorem rpow_integral_sq_le_integral_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ}
    (hp2 : 2 < p) (hX2 : Integrable (fun ω ↦ (X ω) ^ 2) P)
    (hXp : Integrable (fun ω ↦ |X ω| ^ p) P) :
    (∫ ω, (X ω) ^ 2 ∂P) ^ (p / 2) ≤ ∫ ω, |X ω| ^ p ∂P := by
  set v := ∫ ω, (X ω) ^ 2 ∂P
  have hv_nn : 0 ≤ v := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · rw [← hv0, Real.zero_rpow (by linarith)]
    exact integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p
  · set q := p / 2
    have hq : 1 < q := by dsimp only [q]; linarith
    have hq_conj : q.HolderConjugate (p / (p - 2)) := by
      refine Real.holderConjugate_iff.mpr ⟨hq, ?_⟩
      dsimp only [q]
      field_simp [(by linarith : p ≠ 0), (by linarith : p - 2 ≠ 0)]
      ring
    set c : ℝ := v ^ (1 / 2 : ℝ)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hv_pos _
    have hyoung : ∀ ω, (X ω) ^ 2 * c ^ (p - 2) ≤ (2 / p) * |X ω| ^ p + ((p - 2) / p) * c ^ p := by
      intro ω
      have hy := Real.young_inequality_of_nonneg (sq_nonneg (X ω))
        (Real.rpow_nonneg hc_pos.le (p - 2)) hq_conj
      have h1 : ((X ω) ^ 2) ^ q = |X ω| ^ p := by
        rw [← sq_abs (X ω), ← Real.rpow_natCast |X ω| 2,
          ← Real.rpow_mul (abs_nonneg _)]
        congr 1; dsimp only [q]; ring
      have h2 : (c ^ (p - 2)) ^ (p / (p - 2)) = c ^ p := by
        rw [← Real.rpow_mul hc_pos.le]
        congr 1
        field_simp [(by linarith : p - 2 ≠ 0)]
      rw [h1, h2] at hy
      have hq1 : (|X ω| ^ p) / q = (2 / p) * |X ω| ^ p := by
        dsimp only [q]; field_simp [(by linarith : p ≠ 0)]
      have hq2 : (c ^ p) / (p / (p - 2)) = ((p - 2) / p) * c ^ p := by
        field_simp [(by linarith : p ≠ 0), (by linarith : p - 2 ≠ 0)]
      linarith
    have hint : ∫ ω, (X ω) ^ 2 * c ^ (p - 2) ∂P ≤
        ∫ ω, ((2 / p) * |X ω| ^ p + ((p - 2) / p) * c ^ p) ∂P :=
      integral_mono (hX2.mul_const _) ((hXp.const_mul _).add (integrable_const _)) hyoung
    rw [integral_mul_const, integral_add (hXp.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hint
    have hvc : v * c ^ (p - 2) = v ^ (p / 2) := by
      dsimp only [c]
      rw [← Real.rpow_mul hv_pos.le, ← Real.rpow_one_add' hv_pos.le (by linarith)]
      congr 1; ring
    have hcp : c ^ p = v ^ (p / 2) := by
      dsimp only [c]
      rw [← Real.rpow_mul hv_pos.le]
      congr 1; ring
    rw [hvc, hcp] at hint
    have hp_pos : 0 < p := by linarith
    have hmul : (2 / p) * v ^ (p / 2) ≤ (2 / p) * ∫ ω, |X ω| ^ p ∂P := by
      have : v ^ (p / 2) - ((p - 2) / p) * v ^ (p / 2) = (2 / p) * v ^ (p / 2) := by
        field_simp [hp_pos.ne']; ring
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)

/-- Under the moderate-deviation comparison condition, the normalized increment
`ξ ω = X ω / (σ * √n)` satisfies `n * ∫ F (t * ξ) ≤ 1` and `t ^ 6 ≤ n`. -/
theorem comparison_implies_truncKernel_and_sampleSize {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {n : ℕ} {t : ℝ}
    (hn : 1 ≤ n) (ht : 0 < t)
    (hmeas : AEMeasurable X P)
    (hX2 : Integrable (fun ω ↦ (X ω) ^ 2) P)
    (hvar : 0 < ∫ ω, (X ω) ^ 2 ∂P)
    (hcomp : selfNormTruncScale P X n t ≤ 1 / 16 ∨
      (∃ p ∈ Set.Ioc (2 : ℝ) 3, Integrable (fun ω ↦ |X ω| ^ p) P ∧
        t ≤ (lyapunovRatio P X n p) ^ (-(1 / p)))) :
    let σ := Real.sqrt (∫ ω, (X ω) ^ 2 ∂P)
    let ξ : Ω → ℝ := fun ω ↦ X ω / (σ * Real.sqrt n)
    (n : ℝ) * ∫ ω, selfNormTruncKernel (t * ξ ω) ∂P ≤ 1 ∧ t ^ 6 ≤ (n : ℝ) := by
  intro σ ξ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : 0 < σ * Real.sqrt n := mul_pos hσ_pos (Real.sqrt_pos.mpr hn_pos)
  have hξ_meas : AEMeasurable ξ P := hmeas.div_const _
  have hF_int : ∀ a : ℝ, Integrable (fun ω ↦ selfNormTruncKernel (a * ξ ω)) P := fun a ↦ by
    refine Integrable.mono' (hX2.const_mul (a ^ 2 / (σ * Real.sqrt n) ^ 2))
      (continuous_selfNormTruncKernel.measurable.comp_aemeasurable
        (hξ_meas.const_mul a)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (selfNormTruncKernel_nonneg _)]
    calc selfNormTruncKernel (a * ξ ω) ≤ (a * ξ ω) ^ 2 := selfNormTruncKernel_le_sq _
      _ = a ^ 2 / (σ * Real.sqrt n) ^ 2 * (X ω) ^ 2 := by dsimp only [ξ]; ring
  rcases hcomp with hR | ⟨p, ⟨hp2, hp3⟩, hXp, ht_le⟩
  · -- Branch 1: `R_n(t) ≤ 1 / 16`
    have hkern : (n : ℝ) * ∫ ω, selfNormTruncKernel (t * ξ ω) ∂P ≤ 1 := by
      have hmono : ∫ ω, selfNormTruncKernel (t * ξ ω) ∂P ≤
          ∫ ω, selfNormTruncKernel ((1 + t) * ξ ω) ∂P := by
        refine integral_mono (hF_int t) (hF_int (1 + t)) fun ω ↦ ?_
        rw [← selfNormTruncKernel_abs (t * ξ ω), ← selfNormTruncKernel_abs ((1 + t) * ξ ω),
          abs_mul t (ξ ω), abs_mul (1 + t) (ξ ω),
          abs_of_pos ht, abs_of_pos (by linarith : 0 < 1 + t)]
        exact selfNormTruncKernel_mono_nonneg (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      have hReq : (n : ℝ) * ∫ ω, selfNormTruncKernel ((1 + t) * ξ ω) ∂P =
          selfNormTruncScale P X n t := by
        rw [selfNormTruncScale_def]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [ξ, σ]; congr 1; ring
      have h1 := (mul_le_mul_of_nonneg_left hmono hn_pos.le).trans_eq hReq
      linarith
    have hlow := selfNormTruncScale_sampleSize_lower hmeas hX2 hvar hn ht.le
      (by norm_num : (0 : ℝ) < 1 / 16) (le_refl (1 / 16 : ℝ)) hR
    have ht6 : t ^ 6 ≤ (n : ℝ) := by
      have h1 : t ^ 6 ≤ (1 + t) ^ 6 := pow_le_pow_left₀ ht.le (by linarith) 6
      exact h1.trans hlow.2.le
    exact ⟨hkern, ht6⟩
  · -- Branch 2: `t ≤ β_{n,p}^{-1/p}` for `p ∈ (2, 3]`
    have hp_pos : 0 < p := by linarith
    have hlyap : (∫ ω, (X ω) ^ 2 ∂P) ^ (p / 2) ≤ ∫ ω, |X ω| ^ p ∂P :=
      rpow_integral_sq_le_integral_abs_rpow hp2 hX2 hXp
    have hσp : σ ^ p = (∫ ω, (X ω) ^ 2 ∂P) ^ (p / 2) := by
      dsimp only [σ]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hvar.le]
      congr 1; ring
    have hμp_pos : 0 < ∫ ω, |X ω| ^ p ∂P :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hvar _) hlyap
    have hβ_pos : 0 < lyapunovRatio P X n p := by
      rw [lyapunovRatio_def]
      exact div_pos hμp_pos
        (mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hσ_pos _))
    have hβ_tp : lyapunovRatio P X n p * t ^ p ≤ 1 := by
      have htp : t ^ p ≤ ((lyapunovRatio P X n p) ^ (-(1 / p))) ^ p :=
        Real.rpow_le_rpow ht.le ht_le hp_pos.le
      rw [← Real.rpow_mul hβ_pos.le, show -(1 / p) * p = -1 by field_simp [hp_pos.ne'],
        Real.rpow_neg_one] at htp
      calc lyapunovRatio P X n p * t ^ p
          ≤ lyapunovRatio P X n p * (lyapunovRatio P X n p)⁻¹ :=
            mul_le_mul_of_nonneg_left htp hβ_pos.le
        _ = 1 := mul_inv_cancel₀ hβ_pos.ne'
    have hkern : (n : ℝ) * ∫ ω, selfNormTruncKernel (t * ξ ω) ∂P ≤ 1 := by
      have hpt : ∀ ω, selfNormTruncKernel (t * ξ ω) ≤ (t / (σ * Real.sqrt n)) ^ p * |X ω| ^ p := by
        intro ω
        have h1 := selfNormTruncKernel_le_abs_rpow (z := t * ξ ω) hp2.le hp3
        have h2 : |t * ξ ω| = (t / (σ * Real.sqrt n)) * |X ω| := by
          dsimp only [ξ]
          rw [abs_mul, abs_div, abs_of_pos ht, abs_of_pos hd_pos]; ring
        rw [h2, Real.mul_rpow (by positivity) (abs_nonneg _)] at h1
        exact h1
      have hint := integral_mono (hF_int t) (hXp.const_mul _) hpt
      rw [integral_const_mul] at hint
      have hcalc : (n : ℝ) * ((t / (σ * Real.sqrt n)) ^ p * ∫ ω, |X ω| ^ p ∂P) =
          lyapunovRatio P X n p * t ^ p := by
        rw [lyapunovRatio_def, Real.div_rpow ht.le hd_pos.le,
          Real.mul_rpow hσ_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hn_pos.le]
        have hnp : (n : ℝ) / ((n : ℝ) ^ ((1 / 2 : ℝ) * p)) =
            ((n : ℝ) ^ ((p - 2) / 2))⁻¹ := by
          rw [← Real.rpow_neg hn_pos.le]
          calc (n : ℝ) / (n : ℝ) ^ ((1 / 2 : ℝ) * p)
              = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((1 / 2 : ℝ) * p) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (1 - (1 / 2 : ℝ) * p) := (Real.rpow_sub hn_pos _ _).symm
            _ = (n : ℝ) ^ (-((p - 2) / 2)) := by congr 1; ring
        have h1 : (n : ℝ) * (t ^ p / (σ ^ p * (n : ℝ) ^ ((1 / 2 : ℝ) * p)) *
            ∫ ω, |X ω| ^ p ∂P) =
            ((n : ℝ) / (n : ℝ) ^ ((1 / 2 : ℝ) * p)) * ((∫ ω, |X ω| ^ p ∂P) / σ ^ p) * t ^ p := by
          ring
        rw [h1, hnp]
        field_simp [(Real.rpow_pos_of_pos hn_pos _).ne', (Real.rpow_pos_of_pos hσ_pos _).ne']
        rfl
      exact ((mul_le_mul_of_nonneg_left hint hn_pos.le).trans_eq hcalc).trans hβ_tp
    have hβ_ge : (n : ℝ) ^ (-((p - 2) / 2)) ≤ lyapunovRatio P X n p := by
      rw [lyapunovRatio_def, Real.rpow_neg hn_pos.le, inv_eq_one_div]
      have hratio : 1 ≤ (∫ ω, |X ω| ^ p ∂P) / σ ^ p := by
        rw [one_le_div (Real.rpow_pos_of_pos hσ_pos _), hσp]
        exact hlyap
      calc 1 / (n : ℝ) ^ ((p - 2) / 2)
          ≤ ((∫ ω, |X ω| ^ p ∂P) / σ ^ p) / (n : ℝ) ^ ((p - 2) / 2) :=
            div_le_div_of_nonneg_right hratio (Real.rpow_nonneg hn_pos.le _)
        _ = (∫ ω, |X ω| ^ p ∂P) / ((n : ℝ) ^ ((p - 2) / 2) * σ ^ p) := by
            rw [div_div, mul_comm]
    have ht_le_n : t ≤ (n : ℝ) ^ ((p - 2) / (2 * p)) := by
      have h1 : (lyapunovRatio P X n p) ^ (-(1 / p)) ≤
          ((n : ℝ) ^ (-((p - 2) / 2))) ^ (-(1 / p)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hβ_ge
          (neg_nonpos.mpr (by positivity))
      rw [← Real.rpow_mul hn_pos.le] at h1
      have hexp : -((p - 2) / 2) * -(1 / p) = (p - 2) / (2 * p) := by ring
      rw [hexp] at h1
      exact ht_le.trans h1
    have ht6 : t ^ 6 ≤ (n : ℝ) := by
      have h1 : t ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
        refine ht_le_n.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc t ^ 6 = t ^ (6 : ℝ) := (Real.rpow_natCast t 6).symm
        _ ≤ ((n : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℝ) := Real.rpow_le_rpow ht.le h1 (by norm_num)
        _ = (n : ℝ) ^ ((1 / 6 : ℝ) * 6) := (Real.rpow_mul hn_pos.le _ _).symm
        _ = (n : ℝ) := by norm_num
    exact ⟨hkern, ht6⟩

/-- Binomial MGF upper bound: for `n` independent identically distributed events `{A i}` with
probability `p ≤ 1 / n` and `0 ≤ lam`,
`∫ ω, exp (lam * (Finset.univ.filter (fun i : Fin n ↦ ω ∈ A i)).card) ∂P ≤ exp (exp lam - 1)`. -/
private lemma integral_exp_card_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {ξ : ℕ → Ω → ℝ} {a lam : ℝ}
    (hmeas : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hlam : 0 ≤ lam)
    (hnp : (n : ℝ) * P.real {ω | a < |ξ 0 ω|} ≤ 1) :
    ∫ ω, Real.exp (lam * ((Finset.univ.filter (fun i : Fin n ↦ a < |ξ i.val ω|)).card : ℝ)) ∂P ≤
      Real.exp (Real.exp lam - 1) := by
  let f : Fin n → Ω → ℝ := fun i ω ↦
    if a < |ξ i.val ω| then Real.exp lam else 1
  have hf_meas : ∀ i : Fin n, Measurable (f i) := fun i ↦
    Measurable.ite
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmeas i.val)))
      measurable_const measurable_const
  have hf_ind : iIndepFun f P :=
    (hind.precomp Fin.val_injective).comp (fun _ u ↦ if a < |u| then Real.exp lam else 1)
      (fun _ ↦ Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
        measurable_const measurable_const)
  have hpt : ∀ ω,
      Real.exp (lam * ((Finset.univ.filter (fun i : Fin n ↦ a < |ξ i.val ω|)).card : ℝ)) =
        ∏ i : Fin n, f i ω := fun ω ↦ by
    have hsum : lam * ((Finset.univ.filter (fun i : Fin n ↦ a < |ξ i.val ω|)).card : ℝ) =
        ∑ i : Fin n, if a < |ξ i.val ω| then lam else 0 := by
      simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [f]
    split_ifs <;> simp
  simp_rw [hpt]
  rw [hf_ind.integral_fun_prod_eq_prod_integral (fun i ↦ (hf_meas i).aestronglyMeasurable)]
  have hsingle : ∀ i : Fin n, ∫ ω, f i ω ∂P ≤ Real.exp (P.real {ω | a < |ξ 0 ω|} *
      (Real.exp lam - 1)) := fun i ↦ by
    set S : Set Ω := {ω | a < |ξ i.val ω|}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmeas i.val))
    have hS_prob : P.real S = P.real {ω | a < |ξ 0 ω|} := by
      have hset : MeasurableSet {u : ℝ | a < |u|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have h1 : P.real S = (P.map (ξ i.val)).real {u : ℝ | a < |u|} :=
        (map_measureReal_apply (hmeas i.val) hset).symm
      have h2 : P.real {ω | a < |ξ 0 ω|} = (P.map (ξ 0)).real {u : ℝ | a < |u|} :=
        (map_measureReal_apply (hmeas 0) hset).symm
      rw [h1, h2, (hident i.val).map_eq]
    have hfeq : f i = fun ω ↦ 1 + S.indicator (fun _ ↦ Real.exp lam - 1) ω := by
      ext ω; dsimp only [f, S]; by_cases h : a < |ξ i.val ω| <;> simp [h]
    rw [hfeq, integral_add (integrable_const (1 : ℝ))
        ((integrable_const (Real.exp lam - 1)).indicator hS_meas),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hS_meas, smul_eq_mul,
      hS_prob]
    linarith [Real.add_one_le_exp (P.real {ω | a < |ξ 0 ω|} * (Real.exp lam - 1))]
  have hprod_le : ∏ i : Fin n, ∫ ω, f i ω ∂P ≤
      ∏ _i : Fin n, Real.exp (P.real {ω | a < |ξ 0 ω|} * (Real.exp lam - 1)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun ω ↦ by
      dsimp only [f]; split_ifs <;> positivity) (fun i _ ↦ hsingle i)
  refine hprod_le.trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hexp_ge : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam)
  calc (n : ℝ) * (P.real {ω | a < |ξ 0 ω|} * (Real.exp lam - 1))
      = ((n : ℝ) * P.real {ω | a < |ξ 0 ω|}) * (Real.exp lam - 1) := by ring
    _ ≤ 1 * (Real.exp lam - 1) := mul_le_mul_of_nonneg_right hnp hexp_ge
    _ = Real.exp lam - 1 := one_mul _

/-- Coordinate-level factorization on `Measure.pi (fun _ : Fin n ↦ μ)`: for any index set
`I : Finset (Fin n)` with `k = n - I.card`, the probability of
`{u | u ∘ e ∈ B ∧ ∀ i ∈ I, |u i| > a ∧ ∀ i ∉ I, |u i| ≤ a}`
equals `(Measure.pi μ).real {∀ i ∈ I, |u i| > a ∧ ∀ i ∉ I, |u i| ≤ a}` times
`(Measure.pi μ_cond).real B`, where `μ_cond = q⁻¹ • (μ.restrict {|u| ≤ a})`. -/
private lemma pi_cond_retained_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    {I : Finset (Fin n)} {a : ℝ} (hpos : 0 < μ.real {u : ℝ | |u| ≤ a})
    {B : Set (Fin (n - I.card) → ℝ)} (hB : MeasurableSet B) :
    let hcard : (Finset.univ \ I).card = n - I.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    let e : Fin (n - I.card) ↪o Fin n := (Finset.univ \ I).orderEmbOfFin hcard
    let J_set : Set (Fin n → ℝ) :=
      {u | (∀ i ∈ I, a < |u i|) ∧ (∀ i ∉ I, |u i| ≤ a)}
    let μ_cond : Measure ℝ := (ENNReal.ofReal (μ.real {u : ℝ | |u| ≤ a}))⁻¹ •
      μ.restrict {u : ℝ | |u| ≤ a}
    (Measure.pi (fun _ : Fin n ↦ μ)).real ({u | u ∘ e ∈ B} ∩ J_set) =
      (Measure.pi (fun _ : Fin n ↦ μ)).real J_set *
        (Measure.pi (fun _ : Fin (n - I.card) ↦ μ_cond)).real B := by
  intro hcard e J_set μ_cond
  set A_le : Set ℝ := {u : ℝ | |u| ≤ a}
  set A_gt : Set ℝ := {u : ℝ | a < |u|}
  have hAle_meas : MeasurableSet A_le := measurableSet_le continuous_abs.measurable measurable_const
  have hAgt_meas : MeasurableSet A_gt := measurableSet_lt measurable_const continuous_abs.measurable
  set q : ℝ := μ.real A_le
  have hq_pos : 0 < q := hpos
  have hμA_eq : μ A_le = ENNReal.ofReal q := by
    dsimp only [q]; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ A_le)]
  have hμA_ne0 : μ A_le ≠ 0 := by rw [hμA_eq]; exact (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have : IsProbabilityMeasure μ_cond := by
    refine ⟨?_⟩
    change ((ENNReal.ofReal q)⁻¹ • μ.restrict A_le) Set.univ = 1
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hμA_eq]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
  -- Compute `(Measure.pi μ) J_set` as a product over `Fin n`
  have hJ_eq : J_set = Set.univ.pi (fun i : Fin n ↦ if i ∈ I then A_gt else A_le) := by
    ext u
    simp only [J_set, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · rintro ⟨h1, h2⟩ i
      split_ifs with hi
      · exact h1 i hi
      · exact h2 i hi
    · intro h
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have := h i; simpa [hi, A_gt] using this
      · have := h i; simpa [hi, A_le] using this
  have hJ_meas_val : (Measure.pi (fun _ : Fin n ↦ μ)) J_set =
      (μ A_gt) ^ I.card * (μ A_le) ^ (n - I.card) := by
    rw [hJ_eq, Measure.pi_pi]
    have hsplit : ∏ i : Fin n, μ (if i ∈ I then A_gt else A_le) =
        (∏ i ∈ I, μ A_gt) * (∏ i ∈ Finset.univ \ I, μ A_le) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      · refine Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
    rw [hsplit, Finset.prod_const, Finset.prod_const, hcard]
  -- Split `Fin n → ℝ` into `I` and `Iᶜ` via `iIndepFun.indepFun_finset` on coordinate projections
  let P_pi : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ μ)
  have : IsProbabilityMeasure P_pi := inferInstance
  have hind_coord : iIndepFun (fun (i : Fin n) (u : Fin n → ℝ) ↦ u i) P_pi :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hind_split : IndepFun (fun (u : Fin n → ℝ) (i : I) ↦ u i.val)
      (fun (u : Fin n → ℝ) (i : Fin (n - I.card)) ↦ u (e i)) P_pi := by
    have hdisj : Disjoint I (Finset.univ \ I) := disjoint_sdiff_self_right
    have h1 := hind_coord.indepFun_finset I (Finset.univ \ I) hdisj (fun i ↦ measurable_pi_apply i)
    -- Compose the second factor with the bijection `r ↦ ⟨e r, orderEmbOfFin_mem ...⟩`
    let g : (↥(Finset.univ \ I) → ℝ) → (Fin (n - I.card) → ℝ) :=
      fun v r ↦ v ⟨e r, Finset.orderEmbOfFin_mem (Finset.univ \ I) hcard r⟩
    have hg_meas : Measurable g := Measurable.of_eval fun r ↦ measurable_pi_apply _
    exact h1.comp measurable_id hg_meas
  let S_I : Set (I → ℝ) := {v | ∀ i : I, a < |v i|}
  let S_R : Set (Fin (n - I.card) → ℝ) := B ∩ {w | ∀ r : Fin (n - I.card), |w r| ≤ a}
  have hSI_meas : MeasurableSet S_I := by
    have : S_I = ⋂ i : I, {v : I → ℝ | a < |v i|} := by ext v; simp [S_I]
    rw [this]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))
  have hSR_meas : MeasurableSet S_R := by
    have h1 : {w : Fin (n - I.card) → ℝ | ∀ r, |w r| ≤ a} =
        ⋂ r : Fin (n - I.card), {w | |w r| ≤ a} := by ext w; simp
    refine hB.inter ?_
    rw [h1]
    exact MeasurableSet.iInter fun r ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply r)) measurable_const
  have hlhs_eq : ({u : Fin n → ℝ | u ∘ e ∈ B} ∩ J_set) =
      ((fun u (i : I) ↦ u i.val) ⁻¹' S_I) ∩ ((fun u (r : Fin (n - I.card)) ↦ u (e r)) ⁻¹' S_R) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, S_I, S_R, J_set]
    constructor
    · rintro ⟨huB, h1, h2⟩
      refine ⟨fun i ↦ h1 i.val i.property, huB, fun r ↦ h2 (e r) ?_⟩
      exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ I) hcard r)).2
    · rintro ⟨h1, huB, h2⟩
      refine ⟨huB, fun i hi ↦ h1 ⟨i, hi⟩, fun i hi ↦ ?_⟩
      have hiR : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin (Finset.univ \ I) hcard]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
      obtain ⟨r, rfl⟩ := hiR
      exact h2 r
  have hprod_meas : P_pi ({u | u ∘ e ∈ B} ∩ J_set) =
      P_pi ((fun u (i : I) ↦ u i.val) ⁻¹' S_I) *
        P_pi ((fun u (r : Fin (n - I.card)) ↦ u (e r)) ⁻¹' S_R) := by
    rw [hlhs_eq, hind_split.measure_inter_preimage_eq_mul _ _ hSI_meas hSR_meas]
  -- Evaluate the first factor `P_pi (preimage S_I) = (μ A_gt) ^ I.card`
  have hfac1 : P_pi ((fun u (i : I) ↦ u i.val) ⁻¹' S_I) = (μ A_gt) ^ I.card := by
    have hpre : (fun u : Fin n → ℝ ↦ fun i : I ↦ u i.val) ⁻¹' S_I =
        Set.univ.pi (fun i : Fin n ↦ if i ∈ I then A_gt else Set.univ) := by
      ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_I, Set.mem_univ_pi]
      constructor
      · intro h i; split_ifs with hi
        · exact h ⟨i, hi⟩
        · trivial
      · intro h i
        have := h i.val; simpa [i.property, A_gt] using this
    rw [hpre, Measure.pi_pi]
    have hsplit : ∏ i : Fin n, μ (if i ∈ I then A_gt else Set.univ) =
        (∏ i ∈ I, μ A_gt) * (∏ i ∈ Finset.univ \ I, μ Set.univ) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      · refine Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
    rw [hsplit, Finset.prod_const, Finset.prod_const, measure_univ, one_pow, mul_one]
  -- Evaluate the second factor via pushforward along `e` to `Measure.pi (fun _ : Fin k ↦ μ)`
  have hmap_e : P_pi.map (fun (u : Fin n → ℝ) (r : Fin (n - I.card)) ↦ u (e r)) =
      Measure.pi (fun _ : Fin (n - I.card) ↦ μ) := by
    have hind_e : iIndepFun (fun (r : Fin (n - I.card)) (u : Fin n → ℝ) ↦ u (e r)) P_pi :=
      hind_coord.precomp e.injective
    have h1 := hind_e.map_fun_eq_infinitePi_map (fun r ↦ measurable_pi_apply (e r))
    rw [Measure.infinitePi_eq_pi] at h1
    have hmp : ∀ r : Fin (n - I.card), P_pi.map (fun u : Fin n → ℝ ↦ u (e r)) = μ := fun r ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) (e r)).map_eq
    simpa only [hmp] using h1
  have hfac2 : P_pi ((fun u (r : Fin (n - I.card)) ↦ u (e r)) ⁻¹' S_R) =
      (μ A_le) ^ (n - I.card) * (Measure.pi (fun _ : Fin (n - I.card) ↦ μ_cond)) B := by
    have hpe_meas : Measurable (fun (u : Fin n → ℝ) (r : Fin (n - I.card)) ↦ u (e r)) :=
      Measurable.of_eval fun r ↦ measurable_pi_apply (e r)
    rw [← Measure.map_apply hpe_meas hSR_meas, hmap_e]
    -- `Measure.pi μ_cond = ((μ A_le)⁻¹)^(n - I.card) • (Measure.pi μ).restrict (univ.pi A_le)`
    have hpi_cond : Measure.pi (fun _ : Fin (n - I.card) ↦ μ_cond) =
        ((μ A_le) ^ (n - I.card))⁻¹ •
          (Measure.pi (fun _ : Fin (n - I.card) ↦ μ)).restrict
            (Set.univ.pi fun _ : Fin (n - I.card) ↦ A_le) := by
      refine Measure.pi_eq fun s _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_pi_pi, Measure.pi_pi]
      have hfac : ∀ r : Fin (n - I.card),
          μ_cond (s r) = (μ A_le)⁻¹ * (μ.restrict A_le) (s r) := fun r ↦ by
        change ((ENNReal.ofReal q)⁻¹ • μ.restrict A_le) (s r) = _
        rw [smul_apply, smul_eq_mul, hμA_eq]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ENNReal.inv_pow]
    have hSR_eq : S_R = B ∩ Set.univ.pi (fun _ : Fin (n - I.card) ↦ A_le) := by
      ext w; simp [S_R, A_le]
    rw [hpi_cond, smul_apply, Measure.restrict_apply hB, ← hSR_eq, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (pow_ne_zero _ hμA_ne0) (ENNReal.pow_ne_top (measure_ne_top μ A_le)),
      one_mul]
  -- Combine and convert to `.real`
  have hmeas_eq : P_pi ({u | u ∘ e ∈ B} ∩ J_set) =
      P_pi J_set * (Measure.pi (fun _ : Fin (n - I.card) ↦ μ_cond)) B := by
    rw [hprod_meas, hfac1, hfac2, hJ_meas_val, mul_assoc]
  simp only [Measure.real, P_pi] at hmeas_eq ⊢
  rw [hmeas_eq, ENNReal.toReal_mul]

/-- Per-bad-set slice bound for `exists_coarse_selfNorm_walkPrefixMax_le`. -/
private lemma coarse_good_slice_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {t C2 : ℝ} {ξ : ℕ → Ω → ℝ}
    (hn : 1 ≤ n) (ht8 : 8 ≤ t) (ht6_le_n : t ^ 6 ≤ (n : ℝ))
    (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_ind : iIndepFun ξ P) (hξ_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hC2_pos : 0 < C2)
    (hC2 : ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {k : ℕ}, 1 ≤ k → ∀ {x : ℝ}, 1 ≤ x → ∀ {η : ℕ → Ω' → ℝ},
      iIndepFun η P' → (∀ j, IdentDistrib (η j) (η 0) P' P') →
      (∀ᵐ ω ∂P', |η 0 ω| ≤ x⁻¹) →
      1 / 2 ≤ (k : ℝ) * ∫ ω, η 0 ω ^ 2 ∂P' → (k : ℝ) * ∫ ω, η 0 ω ^ 2 ∂P' ≤ 2 →
      (k : ℝ) * |P'[η 0]| ≤ 2 / x → (k : ℝ) * ∫ ω, |η 0 ω| ^ 3 ∂P' ≤ 2 / x ^ 3 →
      P'.real {ω | x * selfNormScale η k ω ≤ walkPrefixMax η k ω} ≤ C2 * gaussianQ x)
    (hq_pos : 0 < (P.map (ξ 0)).real {u : ℝ | |u| ≤ t⁻¹})
    (hμc_mean : (n : ℝ) *
      |∫ u, u ∂((ENNReal.ofReal ((P.map (ξ 0)).real {u : ℝ | |u| ≤ t⁻¹}))⁻¹ •
        (P.map (ξ 0)).restrict {u : ℝ | |u| ≤ t⁻¹})| ≤ 2 / t)
    (hμc_sq_lo : 1 - t⁻¹ ^ 2 ≤ (n : ℝ) *
      ∫ u, u ^ 2 ∂((ENNReal.ofReal ((P.map (ξ 0)).real {u : ℝ | |u| ≤ t⁻¹}))⁻¹ •
        (P.map (ξ 0)).restrict {u : ℝ | |u| ≤ t⁻¹}))
    (hμc_sq_hi : (n : ℝ) *
      ∫ u, u ^ 2 ∂((ENNReal.ofReal ((P.map (ξ 0)).real {u : ℝ | |u| ≤ t⁻¹}))⁻¹ •
        (P.map (ξ 0)).restrict {u : ℝ | |u| ≤ t⁻¹}) ≤ 2)
    (hμc_cube : (n : ℝ) *
      ∫ u, |u| ^ 3 ∂((ENNReal.ofReal ((P.map (ξ 0)).real {u : ℝ | |u| ≤ t⁻¹}))⁻¹ •
        (P.map (ξ 0)).restrict {u : ℝ | |u| ≤ t⁻¹}) ≤ 2 / t ^ 3)
    {I : Finset (Fin n)} (hI_le : (I.card : ℝ) ≤ t ^ 2 / 2) :
    P.real ({ω | t * selfNormScale ξ n ω ≤ walkPrefixMax ξ n ω} ∩
        {ω | Finset.univ.filter (fun i : Fin n ↦ t⁻¹ < |ξ i.val ω|) = I}) ≤
      C2 * 24 * Real.exp ((I.card : ℝ) / 2) * gaussianQ t *
        P.real {ω | Finset.univ.filter (fun i : Fin n ↦ t⁻¹ < |ξ i.val ω|) = I} := by
  have ht : 0 < t := by linarith only [ht8]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let μ : Measure ℝ := P.map (ξ 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hξ_meas 0).aemeasurable).mpr inferInstance
  set A_le : Set ℝ := {u : ℝ | |u| ≤ t⁻¹}
  have hAle_meas : MeasurableSet A_le := measurableSet_le continuous_abs.measurable measurable_const
  set q : ℝ := μ.real A_le
  let μ_cond : Measure ℝ := (ENNReal.ofReal q)⁻¹ • μ.restrict A_le
  have hμA_eq : μ A_le = ENNReal.ofReal q := by
    dsimp only [q]; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ A_le)]
  have : IsProbabilityMeasure μ_cond := by
    refine ⟨?_⟩
    change ((ENNReal.ofReal q)⁻¹ • μ.restrict A_le) Set.univ = 1
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hμA_eq]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
  have hμc_supp : ∀ᵐ u ∂μ_cond, |u| ≤ t⁻¹ :=
    Measure.ae_smul_measure ((ae_restrict_mem hAle_meas).mono fun _ hu ↦ hu) _
  let π_ξ : Ω → (Fin n → ℝ) := fun ω i ↦ ξ i.val ω
  have hπ_ξ_meas : Measurable π_ξ := Measurable.of_eval fun i ↦ hξ_meas i.val
  have hmap_ξ : P.map π_ξ = Measure.pi (fun _ : Fin n ↦ μ) := by
    have hind_fin : iIndepFun (fun (i : Fin n) ω ↦ ξ i.val ω) P :=
      hξ_ind.precomp Fin.val_injective
    have h1 := hind_fin.map_fun_eq_infinitePi_map (fun (i : Fin n) ↦ hξ_meas i.val)
    rw [Measure.infinitePi_eq_pi] at h1
    refine h1.trans ?_
    congr 1; funext i
    exact (hξ_ident i.val).map_eq
  let P' : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ_cond)
  have : IsProbabilityMeasure P' := inferInstance
  let trunc : ℝ → ℝ := fun u ↦ max (-t⁻¹) (min t⁻¹ u)
  have htrunc_meas : Measurable trunc :=
    measurable_const.max (measurable_const.min measurable_id)
  have htrunc_bd : ∀ u, |trunc u| ≤ t⁻¹ := fun u ↦ by
    dsimp only [trunc]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [inv_pos.mpr ht]) (min_le_left _ _)⟩
  have htrunc_ae : ∀ᵐ u ∂μ_cond, trunc u = u :=
    hμc_supp.mono fun u hu ↦ by
      dsimp only [trunc]
      have ⟨h1, h2⟩ := abs_le.mp hu
      rw [min_eq_right h2, max_eq_right h1]
  let ξ' : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ trunc (ω i)
  have hξ'_meas : ∀ i, Measurable (ξ' i) := fun i ↦ htrunc_meas.comp (measurable_pi_apply i)
  have hξ'_ind : iIndepFun ξ' P' :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ_cond) (X := fun _ u ↦ trunc u) (fun _ ↦ htrunc_meas)
  have hξ'_ident : ∀ i, IdentDistrib (ξ' i) (ξ' 0) P' P' := fun i ↦
    { aemeasurable_fst := (hξ'_meas i).aemeasurable
      aemeasurable_snd := (hξ'_meas 0).aemeasurable
      map_eq := by
        have hcomp : ∀ j, P'.map (ξ' j) = μ_cond.map trunc := fun j ↦ by
          change P'.map (trunc ∘ fun ω : ℕ → ℝ ↦ ω j) = _
          rw [← Measure.map_map htrunc_meas (measurable_pi_apply j),
            (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ_cond) j).map_eq]
        rw [hcomp i, hcomp 0] }
  have hP'_eval0 : P'.map (fun ω : ℕ → ℝ ↦ ω 0) = μ_cond :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ_cond) 0).map_eq
  have hξ'_m1 : ∫ ω, ξ' 0 ω ∂P' = ∫ u, u ∂μ_cond := by
    have hm := integral_map (μ := P') (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := trunc)
      (measurable_pi_apply 0).aemeasurable htrunc_meas.aestronglyMeasurable
    rw [hP'_eval0] at hm
    exact hm.symm.trans (integral_congr_ae htrunc_ae)
  have hξ'_m2 : ∫ ω, (ξ' 0 ω) ^ 2 ∂P' = ∫ u, u ^ 2 ∂μ_cond := by
    have hm := integral_map (μ := P') (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := fun u : ℝ ↦ trunc u ^ 2)
      (measurable_pi_apply 0).aemeasurable (htrunc_meas.pow_const 2).aestronglyMeasurable
    rw [hP'_eval0] at hm
    exact hm.symm.trans (integral_congr_ae (htrunc_ae.mono fun u hu ↦ by dsimp only; rw [hu]))
  have hξ'_m3 : ∫ ω, |ξ' 0 ω| ^ 3 ∂P' = ∫ u, |u| ^ 3 ∂μ_cond := by
    have hm := integral_map (μ := P') (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := fun u : ℝ ↦ |trunc u| ^ 3)
      (measurable_pi_apply 0).aemeasurable
      ((continuous_abs.pow 3).measurable.comp htrunc_meas).aestronglyMeasurable
    rw [hP'_eval0] at hm
    exact hm.symm.trans (integral_congr_ae (htrunc_ae.mono fun u hu ↦ by dsimp only; rw [hu]))
  have ht2_lt_t6 : 4 * (t ^ 2 / 2) ≤ t ^ 6 := by
    have ht2_ge64 : (64 : ℝ) ≤ t ^ 2 := by nlinarith only [ht8]
    have ht4_ge : (2 : ℝ) ≤ t ^ 4 := by nlinarith only [ht2_ge64]
    have hmul : t ^ 2 * 2 ≤ t ^ 2 * t ^ 4 := mul_le_mul_of_nonneg_left ht4_ge (sq_nonneg t)
    linarith only [hmul, show t ^ 2 * t ^ 4 = t ^ 6 by ring]
  have ht_inv_sq_le : 3 / 4 ≤ 1 - t⁻¹ ^ 2 := by
    have htinv : t⁻¹ ≤ 1 / 8 := by rw [inv_le_comm₀ ht (by norm_num)]; linarith only [ht8]
    nlinarith only [htinv, inv_nonneg.mpr ht.le]
  have hI_lt_n : I.card < n := by
    have h1 : (I.card : ℝ) < n := by
      have ht2_pos : (0 : ℝ) < t ^ 2 / 2 := by nlinarith only [ht8]
      linarith only [hI_le, ht2_lt_t6, ht6_le_n, ht2_pos]
    exact_mod_cast h1
  set k : ℕ := n - I.card
  have hk1 : 1 ≤ k := by omega
  have hk_cast : (k : ℝ) = (n : ℝ) - (I.card : ℝ) := Nat.cast_sub hI_lt_n.le
  set y : ℝ := Real.sqrt (t ^ 2 - (I.card : ℝ))
  have hdiff_nn : 0 ≤ t ^ 2 - (I.card : ℝ) := by nlinarith only [hI_le, ht8]
  have hy_sq : y ^ 2 = t ^ 2 - (I.card : ℝ) := Real.sq_sqrt hdiff_nn
  have hy_ge_half : t / 2 ≤ y := by
    rw [Real.le_sqrt (by linarith only [ht]) hdiff_nn]
    nlinarith only [hI_le, ht8]
  have hy_ge2 : 2 ≤ y := by linarith only [hy_ge_half, ht8]
  have hy_le_t : y ≤ t := by
    rw [Real.sqrt_le_left ht.le]
    linarith only [Nat.cast_nonneg (α := ℝ) I.card]
  have hξ'_bd_y : ∀ ω, |ξ' 0 ω| ≤ y⁻¹ := fun ω ↦
    (htrunc_bd (ω 0)).trans (inv_anti₀ (by linarith only [hy_ge2]) hy_le_t)
  have hk_ratio_ge : 3 / 4 ≤ (k : ℝ) / (n : ℝ) := by
    rw [hk_cast, sub_div, div_self hn_pos.ne']
    have h1 : (I.card : ℝ) / (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hn_pos]; linarith only [hI_le, ht2_lt_t6, ht6_le_n]
    linarith only [h1]
  have hξ'_nu_lo : 1 / 2 ≤ (k : ℝ) * ∫ ω, (ξ' 0 ω) ^ 2 ∂P' := by
    rw [hξ'_m2]
    have h2 : (k : ℝ) * ∫ u, u ^ 2 ∂μ_cond =
        ((k : ℝ) / (n : ℝ)) * ((n : ℝ) * ∫ u, u ^ 2 ∂μ_cond) := by
      field_simp [hn_pos.ne']
    rw [h2]
    nlinarith only [hk_ratio_ge, hμc_sq_lo, ht_inv_sq_le]
  have hξ'_nu_hi : (k : ℝ) * ∫ ω, (ξ' 0 ω) ^ 2 ∂P' ≤ 2 := by
    rw [hξ'_m2]
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n I.card
    exact (mul_le_mul_of_nonneg_right hkn (integral_nonneg fun u ↦ sq_nonneg u)).trans hμc_sq_hi
  have hξ'_mean : (k : ℝ) * |∫ ω, ξ' 0 ω ∂P'| ≤ 2 / y := by
    rw [hξ'_m1]
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n I.card
    calc (k : ℝ) * |∫ u, u ∂μ_cond|
        ≤ (n : ℝ) * |∫ u, u ∂μ_cond| := mul_le_mul_of_nonneg_right hkn (abs_nonneg _)
      _ ≤ 2 / t := hμc_mean
      _ ≤ 2 / y := div_le_div_of_nonneg_left (by norm_num) (by linarith only [hy_ge2]) hy_le_t
  have hξ'_cube : (k : ℝ) * ∫ ω, |ξ' 0 ω| ^ 3 ∂P' ≤ 2 / y ^ 3 := by
    rw [hξ'_m3]
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n I.card
    calc (k : ℝ) * ∫ u, |u| ^ 3 ∂μ_cond
        ≤ (n : ℝ) * ∫ u, |u| ^ 3 ∂μ_cond :=
          mul_le_mul_of_nonneg_right hkn (integral_nonneg fun u ↦ by positivity)
      _ ≤ 2 / t ^ 3 := hμc_cube
      _ ≤ 2 / y ^ 3 := div_le_div_of_nonneg_left (by norm_num)
          (pow_pos (by linarith only [hy_ge2]) 3)
          (pow_le_pow_left₀ (by linarith only [hy_ge2]) hy_le_t 3)
  have hbd_sn := hC2 hk1 (by linarith only [hy_ge2] : 1 ≤ y) hξ'_ind hξ'_ident
    (Eventually.of_forall hξ'_bd_y) hξ'_nu_lo hξ'_nu_hi hξ'_mean hξ'_cube
  let hcard : (Finset.univ \ I).card = k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let e : Fin k ↪o Fin n := (Finset.univ \ I).orderEmbOfFin hcard
  let B_ret : Set (Fin k → ℝ) := {w | y * finSelfNormScale w ≤ finPartialSumMax w}
  have hfinV_meas : Measurable (finSelfNormScale (n := k)) := by
    have : finSelfNormScale (n := k) = fun w ↦ Real.sqrt (∑ r : Fin k, (w r) ^ 2) := by
      ext w; exact finSelfNormScale_def w
    rw [this]
    exact Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).pow_const 2)
  have hB_meas : MeasurableSet B_ret :=
    measurableSet_le (measurable_const.mul hfinV_meas) (measurable_finPartialSumMax hk1)
  let J_set : Set (Fin n → ℝ) := {u | (∀ i ∈ I, t⁻¹ < |u i|) ∧ (∀ i ∉ I, |u i| ≤ t⁻¹)}
  have hJ_meas : MeasurableSet J_set := by
    have h1 : J_set = (⋂ i ∈ I, {u : Fin n → ℝ | t⁻¹ < |u i|}) ∩
        (⋂ i ∈ Finset.univ \ I, {u : Fin n → ℝ | |u i| ≤ t⁻¹}) := by
      ext u; simp [J_set]
    rw [h1]
    exact (MeasurableSet.biInter I.countable_toSet fun i _ ↦
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (measurable_pi_apply i))).inter
      (MeasurableSet.biInter (Finset.univ \ I).countable_toSet fun i _ ↦
        measurableSet_le
          (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const)
  let J : Ω → Finset (Fin n) := fun ω ↦ Finset.univ.filter (fun i : Fin n ↦ t⁻¹ < |ξ i.val ω|)
  have hpre_J : {ω | J ω = I} = π_ξ ⁻¹' J_set := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, J, J_set, π_ξ, Finset.ext_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨fun i hi ↦ (h i).mpr hi, fun i hi ↦ not_lt.mp (fun hlt ↦ hi ((h i).mp hlt))⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨fun hlt ↦ by_contra fun hi ↦ not_lt.mpr (h2 i hi) hlt, h1 i⟩
  have hsub_del : {ω | t * selfNormScale ξ n ω ≤ walkPrefixMax ξ n ω} ∩ {ω | J ω = I} ⊆
      π_ξ ⁻¹' ({u | u ∘ e ∈ B_ret} ∩ J_set) := by
    intro ω ⟨hωE, hωJ⟩
    have hmemJ : π_ξ ω ∈ J_set := by rwa [hpre_J] at hωJ
    refine ⟨?_, hmemJ⟩
    have hcross_fin : t * finSelfNormScale (π_ξ ω) ≤ finPartialSumMax (π_ξ ω) := by
      rw [finSelfNormScale_def]
      have hVeq : ∑ i : Fin n, (π_ξ ω i) ^ 2 = selfNormSqSum ξ n ω := by
        rw [selfNormSqSum_def]
        exact Fin.sum_univ_eq_sum_range (fun j ↦ (ξ j ω) ^ 2) n
      rw [hVeq, ← selfNormScale_def, ← walkPrefixMax_eq_finPartialSumMax hn ξ ω]
      exact hωE
    exact finPartialSumMax_delete_le (π_ξ ω) ht.le hI_lt_n
      (by linarith only [hdiff_nn]) hcross_fin
  have hcond_eq := pi_cond_retained_eq (μ := μ) (I := I) (a := t⁻¹) hq_pos hB_meas
  have hprob_J : (Measure.pi (fun _ : Fin n ↦ μ)).real J_set = P.real {ω | J ω = I} := by
    rw [hpre_J, ← hmap_ξ, map_measureReal_apply hπ_ξ_meas hJ_meas]
  have hpre_meas : MeasurableSet ({u : Fin n → ℝ | u ∘ e ∈ B_ret} ∩ J_set) :=
    (hB_meas.preimage (Measurable.of_eval fun r ↦ measurable_pi_apply (e r))).inter hJ_meas
  have hP_le_prod : P.real ({ω | t * selfNormScale ξ n ω ≤ walkPrefixMax ξ n ω} ∩ {ω | J ω = I}) ≤
      P.real {ω | J ω = I} * (Measure.pi (fun _ : Fin k ↦ μ_cond)).real B_ret := by
    calc P.real ({ω | t * selfNormScale ξ n ω ≤ walkPrefixMax ξ n ω} ∩ {ω | J ω = I})
        ≤ P.real (π_ξ ⁻¹' ({u | u ∘ e ∈ B_ret} ∩ J_set)) := measureReal_mono hsub_del
      _ = (Measure.pi (fun _ : Fin n ↦ μ)).real ({u | u ∘ e ∈ B_ret} ∩ J_set) := by
          rw [← hmap_ξ, map_measureReal_apply hπ_ξ_meas hpre_meas]
      _ = P.real {ω | J ω = I} * (Measure.pi (fun _ : Fin k ↦ μ_cond)).real B_ret := by
          rw [hcond_eq, hprob_J]
  have hret_le_P' : (Measure.pi (fun _ : Fin k ↦ μ_cond)).real B_ret ≤
      P'.real {ω | y * selfNormScale ξ' k ω ≤ walkPrefixMax ξ' k ω} := by
    let π' : (ℕ → ℝ) → (Fin k → ℝ) := fun ω r ↦ ω r.val
    have hπ'_meas : Measurable π' := Measurable.of_eval fun r ↦ measurable_pi_apply r.val
    have hmap_π' : P'.map π' = Measure.pi (fun _ : Fin k ↦ μ_cond) :=
      infinitePi_map_fin (ν := μ_cond) k
    rw [← hmap_π', map_measureReal_apply hπ'_meas hB_meas]
    have hae_trunc : ∀ᵐ ω ∂P', ∀ r : Fin k, trunc (ω r.val) = ω r.val := by
      rw [ae_all_iff]
      intro r
      exact (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ μ_cond) r.val).quasiMeasurePreserving.ae htrunc_ae
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    refine hae_trunc.mono fun ω hω hmem ↦ ?_
    change y * selfNormScale ξ' k ω ≤ walkPrefixMax ξ' k ω
    have hVeq : selfNormScale ξ' k ω = finSelfNormScale (π' ω) := by
      rw [selfNormScale_def, finSelfNormScale_def, selfNormSqSum_def]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ by simp only [ξ', π', hω r]
    have hMeq : walkPrefixMax ξ' k ω = finPartialSumMax (π' ω) := by
      rw [walkPrefixMax_eq_finPartialSumMax hk1]
      congr 1; ext r; exact hω r
    rw [hVeq, hMeq]
    exact hmem
  have hQy_le : gaussianQ y ≤ 24 * Real.exp ((I.card : ℝ) / 2) * gaussianQ t := by
    have hrat := gaussianQ_le_ratio_mul_gaussianQ (by linarith only [hy_ge2] : 0 ≤ y) ht.le
    have hdiff : (t ^ 2 - y ^ 2) / 2 = (I.card : ℝ) / 2 := by rw [hy_sq]; ring
    have hfac : (1 + t) / (1 + y) ≤ 2 := by
      rw [div_le_iff₀ (by linarith only [hy_ge2])]; linarith only [hy_ge_half]
    rw [hdiff] at hrat
    calc gaussianQ y
        ≤ 12 * ((1 + t) / (1 + y)) * Real.exp ((I.card : ℝ) / 2) * gaussianQ t := hrat
      _ ≤ 12 * 2 * Real.exp ((I.card : ℝ) / 2) * gaussianQ t := by
          have := gaussianQ_nonneg t; gcongr
      _ = 24 * Real.exp ((I.card : ℝ) / 2) * gaussianQ t := by ring
  calc P.real ({ω | t * selfNormScale ξ n ω ≤ walkPrefixMax ξ n ω} ∩ {ω | J ω = I})
      ≤ P.real {ω | J ω = I} * (Measure.pi (fun _ : Fin k ↦ μ_cond)).real B_ret := hP_le_prod
    _ ≤ P.real {ω | J ω = I} * (C2 * gaussianQ y) :=
        mul_le_mul_of_nonneg_left (hret_le_P'.trans hbd_sn) measureReal_nonneg
    _ ≤ P.real {ω | J ω = I} * (C2 * (24 * Real.exp ((I.card : ℝ) / 2) * gaussianQ t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hQy_le hC2_pos.le) measureReal_nonneg
    _ = C2 * 24 * Real.exp ((I.card : ℝ) / 2) * gaussianQ t * P.real {ω | J ω = I} := by ring

end CoarseHelpers

/-! ### 1. Coarse self-normalized maximal bound (`eq:coarse`) -/

section CoarseMaximal

/-- **Coarse self-normalized maximal bound** (`eq:coarse`).

There exists an absolute constant `C > 0` such that for any probability space `(Ω, P)`, i.i.d.
centered real random variables `X`, sample size `1 ≤ n`, and threshold `0 < t` satisfying the
moderate-deviation comparison condition
`selfNormTruncScale P (X 0) n t ≤ 1 / 16` or
`∃ p ∈ Set.Ioc 2 3, Integrable (|X 0| ^ p) P ∧ t ≤ (lyapunovRatio P (X 0) n p) ^ (-(1 / p))`,
`P.real {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω} ≤ C * gaussianQ t`. -/
theorem exists_coarse_selfNorm_walkPrefixMax_le :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ} {n : ℕ} {t : ℝ},
      1 ≤ n →
      0 < t →
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i, IdentDistrib (X i) (X 0) P P) →
      Integrable (fun ω ↦ (X 0 ω) ^ 2) P →
      ∫ ω, X 0 ω ∂P = 0 →
      0 < ∫ ω, (X 0 ω) ^ 2 ∂P →
      (selfNormTruncScale P (X 0) n t ≤ 1 / 16 ∨
        (∃ p ∈ Set.Ioc (2 : ℝ) 3, Integrable (fun ω ↦ |X 0 ω| ^ p) P ∧
          t ≤ (lyapunovRatio P (X 0) n p) ^ (-(1 / p)))) →
      P.real {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω} ≤ C * gaussianQ t := by
  obtain ⟨C2, hC2_pos, hC2⟩ := bounded_selfNorm_max_bound (D := 2) (by norm_num)
  let C : ℝ := max (gaussianQ 8)⁻¹
    (C2 * 24 * Real.exp (Real.exp (1 / 2) - 1) + 6)
  have hQ8_pos : 0 < gaussianQ 8 := gaussianQ_pos 8
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.mpr hQ8_pos) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro Ω _ P _ X n t hn ht hmeas hind hident hX2 hmean0 hvar hcomp
  -- Case 1: `0 < t < 8`
  by_cases ht8 : t < 8
  · have h1 : P.real {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω} ≤ 1 :=
      measureReal_le_one
    have h2 : (1 : ℝ) ≤ (gaussianQ 8)⁻¹ * gaussianQ t := by
      rw [inv_mul_eq_div, one_le_div hQ8_pos]
      exact antitone_gaussianQ ht8.le
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (gaussianQ_nonneg t)))
  -- Case 2: `8 ≤ t`
  push Not at ht8
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set σ : ℝ := Real.sqrt (∫ ω, (X 0 ω) ^ 2 ∂P)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  set d : ℝ := σ * Real.sqrt n
  have hd_pos : 0 < d := mul_pos hσ_pos (Real.sqrt_pos.mpr hn_pos)
  let ξ : ℕ → Ω → ℝ := fun i ω ↦ X i ω / d
  have hξ_meas : ∀ i, Measurable (ξ i) := fun i ↦ (hmeas i).div_const d
  have hξ_ind : iIndepFun ξ P := hind.comp (fun _ u ↦ u / d) (fun _ ↦ measurable_id.div_const d)
  have hξ_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i ↦
    (hident i).comp (measurable_id.div_const d)
  have hξ_sq_int : Integrable (fun ω ↦ (ξ 0 ω) ^ 2) P := by
    have : (fun ω ↦ (ξ 0 ω) ^ 2) = fun ω ↦ (d ^ 2)⁻¹ * (X 0 ω) ^ 2 := by
      ext ω; dsimp only [ξ]; ring
    rw [this]; exact hX2.const_mul _
  have hξ_int : Integrable (ξ 0) P := by
    have hX0_int : Integrable (X 0) P :=
      (memLp_two_iff_integrable_sq (hmeas 0).aestronglyMeasurable |>.mpr hX2).integrable one_le_two
    exact hX0_int.div_const d
  have hξ_mean0 : ∫ ω, ξ 0 ω ∂P = 0 := by
    change ∫ ω, X 0 ω / d ∂P = 0
    rw [integral_div, hmean0, zero_div]
  have hξ_n_var : (n : ℝ) * ∫ ω, (ξ 0 ω) ^ 2 ∂P = 1 := by
    have h1 : (fun ω ↦ (ξ 0 ω) ^ 2) = fun ω ↦ (d ^ 2)⁻¹ * (X 0 ω) ^ 2 := by
      ext ω; dsimp only [ξ]; ring
    rw [h1, integral_const_mul]
    have hd2 : d ^ 2 = (∫ ω, (X 0 ω) ^ 2 ∂P) * (n : ℝ) := by
      dsimp only [d, σ]
      rw [mul_pow, Real.sq_sqrt hvar.le, Real.sq_sqrt hn_pos.le]
    rw [hd2]
    field_simp [hvar.ne', hn_pos.ne']
  -- Comparison regime gives `n * ∫ F (t * ξ 0) ≤ 1` and `t ^ 6 ≤ n`
  obtain ⟨hF_le, ht6_le_n⟩ := comparison_implies_truncKernel_and_sampleSize hn ht
    (hmeas 0).aemeasurable hX2 hvar hcomp
  have hF_int : Integrable (fun ω ↦ selfNormTruncKernel (t * ξ 0 ω)) P := by
    refine Integrable.mono' (hξ_sq_int.const_mul (t ^ 2))
      (continuous_selfNormTruncKernel.measurable.comp
        (measurable_const.mul (hξ_meas 0))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (selfNormTruncKernel_nonneg _)]
    calc selfNormTruncKernel (t * ξ 0 ω) ≤ (t * ξ 0 ω) ^ 2 := selfNormTruncKernel_le_sq _
      _ = t ^ 2 * (ξ 0 ω) ^ 2 := by ring
  -- Scale invariance of the crossing event: `{t * V_n(X) ≤ M_n(X)} = {t * V_n(ξ) ≤ M_n(ξ)}`
  have hcross_eq : {ω | t * selfNormScale X n ω ≤ walkPrefixMax X n ω} =
      {ω | t * selfNormScale ξ n ω ≤ walkPrefixMax ξ n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hV : selfNormScale ξ n ω = selfNormScale X n ω / d := by
      rw [selfNormScale_def, selfNormScale_def, selfNormSqSum_def, selfNormSqSum_def]
      have h1 : ∑ j ∈ Finset.range n, (ξ j ω) ^ 2 =
          (∑ j ∈ Finset.range n, (X j ω) ^ 2) / d ^ 2 := by
        simp only [ξ, div_pow, Finset.sum_div]
      rw [h1, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq hd_pos.le]
    have hM : walkPrefixMax ξ n ω = walkPrefixMax X n ω / d := by
      have hsum : ∀ k, walkSum ξ k ω = walkSum X k ω / d := fun k ↦ by
        simp only [walkSum_def, ξ, Finset.sum_div]
      refine le_antisymm ?_ ?_
      · rw [walkPrefixMax_le_iff ξ hn]
        intro k hk
        rw [hsum k]
        exact div_le_div_of_nonneg_right
          ((le_walkPrefixMax_iff X hn ω _).mpr ⟨k, hk, le_rfl⟩) hd_pos.le
      · rw [div_le_iff₀ hd_pos, walkPrefixMax_le_iff X hn]
        intro k hk
        rw [← div_le_iff₀ hd_pos, ← hsum k]
        exact (le_walkPrefixMax_iff ξ hn ω _).mpr ⟨k, hk, le_rfl⟩
    rw [hV, hM, ← mul_div_assoc]
    exact ⟨fun h ↦ div_le_div_of_nonneg_right h hd_pos.le, fun h ↦ by
      have := mul_le_mul_of_nonneg_right h hd_pos.le
      rwa [div_mul_cancel₀ _ hd_pos.ne', div_mul_cancel₀ _ hd_pos.ne'] at this⟩
  rw [hcross_eq]
  -- Moment bounds on `ξ 0` from `n * ∫ F (t * ξ 0) ≤ 1`
  set A_le_Ω : Set Ω := {ω | |ξ 0 ω| ≤ t⁻¹}
  set A_gt_Ω : Set Ω := {ω | t⁻¹ < |ξ 0 ω|}
  have hAle_Ω_meas : MeasurableSet A_le_Ω :=
    measurableSet_le (continuous_abs.measurable.comp (hξ_meas 0)) measurable_const
  have hAgt_Ω_meas : MeasurableSet A_gt_Ω :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hξ_meas 0))
  have hnp_le : (n : ℝ) * P.real A_gt_Ω ≤ 1 := by
    have hpt : ∀ ω, A_gt_Ω.indicator (fun _ ↦ (1 : ℝ)) ω ≤ selfNormTruncKernel (t * ξ 0 ω) := by
      intro ω
      by_cases hω : ω ∈ A_gt_Ω
      · rw [Set.indicator_of_mem hω]
        have h1 : 1 ≤ |t * ξ 0 ω| := by
          rw [abs_mul, abs_of_pos ht]
          have hgt : t⁻¹ < |ξ 0 ω| := hω
          have := mul_le_mul_of_nonneg_left hgt.le ht.le
          rwa [mul_inv_cancel₀ ht.ne'] at this
        rw [selfNormTruncKernel_eq_sq_of_one_le_abs h1, ← sq_abs]
        nlinarith
      · rw [Set.indicator_of_notMem hω]
        exact selfNormTruncKernel_nonneg _
    have hint := integral_mono ((integrable_const (1 : ℝ)).indicator hAgt_Ω_meas) hF_int hpt
    rw [integral_indicator_const _ hAgt_Ω_meas, smul_eq_mul, mul_one] at hint
    exact (mul_le_mul_of_nonneg_left hint hn_pos.le).trans hF_le
  have htail_sq : (n : ℝ) * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P ≤ t⁻¹ ^ 2 := by
    have hpt : ∀ ω, A_gt_Ω.indicator (fun ω ↦ (ξ 0 ω) ^ 2) ω ≤
        t⁻¹ ^ 2 * selfNormTruncKernel (t * ξ 0 ω) := by
      intro ω
      by_cases hω : ω ∈ A_gt_Ω
      · rw [Set.indicator_of_mem hω]
        have h1 : 1 ≤ |t * ξ 0 ω| := by
          rw [abs_mul, abs_of_pos ht]
          have := mul_le_mul_of_nonneg_left (le_of_lt hω) ht.le
          rwa [mul_inv_cancel₀ ht.ne'] at this
        rw [selfNormTruncKernel_eq_sq_of_one_le_abs h1]
        have : t⁻¹ ^ 2 * (t * ξ 0 ω) ^ 2 = (ξ 0 ω) ^ 2 := by field_simp [ht.ne']
        linarith
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (sq_nonneg _) (selfNormTruncKernel_nonneg _)
    have hint := integral_mono (hξ_sq_int.indicator hAgt_Ω_meas) (hF_int.const_mul _) hpt
    rw [integral_indicator hAgt_Ω_meas, integral_const_mul] at hint
    calc (n : ℝ) * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P
        ≤ (n : ℝ) * (t⁻¹ ^ 2 * ∫ ω, selfNormTruncKernel (t * ξ 0 ω) ∂P) :=
          mul_le_mul_of_nonneg_left hint hn_pos.le
      _ = t⁻¹ ^ 2 * ((n : ℝ) * ∫ ω, selfNormTruncKernel (t * ξ 0 ω) ∂P) := by ring
      _ ≤ t⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left hF_le (sq_nonneg _)
      _ = t⁻¹ ^ 2 := mul_one _
  have htail_abs : (n : ℝ) * ∫ ω in A_gt_Ω, |ξ 0 ω| ∂P ≤ t⁻¹ := by
    have hpt : ∀ ω, A_gt_Ω.indicator (fun ω ↦ |ξ 0 ω|) ω ≤
        t * A_gt_Ω.indicator (fun ω ↦ (ξ 0 ω) ^ 2) ω := by
      intro ω
      by_cases hω : ω ∈ A_gt_Ω
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, ← sq_abs]
        have h1 : 1 ≤ t * |ξ 0 ω| := by
          have := mul_le_mul_of_nonneg_left (le_of_lt hω) ht.le
          rwa [mul_inv_cancel₀ ht.ne'] at this
        nlinarith [abs_nonneg (ξ 0 ω)]
      · simp [hω]
    have hint := integral_mono (hξ_int.abs.indicator hAgt_Ω_meas)
      ((hξ_sq_int.indicator hAgt_Ω_meas).const_mul t) hpt
    rw [integral_indicator hAgt_Ω_meas, integral_const_mul, integral_indicator hAgt_Ω_meas] at hint
    calc (n : ℝ) * ∫ ω in A_gt_Ω, |ξ 0 ω| ∂P
        ≤ (n : ℝ) * (t * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_left hint hn_pos.le
      _ = t * ((n : ℝ) * ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P) := by ring
      _ ≤ t * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left htail_sq ht.le
      _ = t⁻¹ := by field_simp [ht.ne']
  have hbody_cube : (n : ℝ) * ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P ≤ t⁻¹ ^ 3 := by
    have hbody_int : Integrable (A_le_Ω.indicator fun ω ↦ |ξ 0 ω| ^ 3) P := by
      refine Integrable.of_bound
        (((continuous_abs.pow 3).measurable.comp
          (hξ_meas 0)).indicator hAle_Ω_meas).aestronglyMeasurable
        (t⁻¹ ^ 3) (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ A_le_Ω
      · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 3
      · rw [Set.indicator_of_notMem hω, norm_zero]; positivity
    have hpt : ∀ ω, A_le_Ω.indicator (fun ω ↦ |ξ 0 ω| ^ 3) ω ≤
        t⁻¹ ^ 3 * selfNormTruncKernel (t * ξ 0 ω) := by
      intro ω
      by_cases hω : ω ∈ A_le_Ω
      · rw [Set.indicator_of_mem hω]
        have h1 : |t * ξ 0 ω| ≤ 1 := by
          rw [abs_mul, abs_of_pos ht]
          have := mul_le_mul_of_nonneg_left hω ht.le
          rwa [mul_inv_cancel₀ ht.ne'] at this
        rw [selfNormTruncKernel_eq_abs_cube_of_abs_le_one h1, abs_mul, abs_of_pos ht, mul_pow]
        have : t⁻¹ ^ 3 * (t ^ 3 * |ξ 0 ω| ^ 3) = |ξ 0 ω| ^ 3 := by field_simp [ht.ne']
        linarith
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (by positivity) (selfNormTruncKernel_nonneg _)
    have hint := integral_mono hbody_int (hF_int.const_mul _) hpt
    rw [integral_indicator hAle_Ω_meas, integral_const_mul] at hint
    calc (n : ℝ) * ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P
        ≤ (n : ℝ) * (t⁻¹ ^ 3 * ∫ ω, selfNormTruncKernel (t * ξ 0 ω) ∂P) :=
          mul_le_mul_of_nonneg_left hint hn_pos.le
      _ = t⁻¹ ^ 3 * ((n : ℝ) * ∫ ω, selfNormTruncKernel (t * ξ 0 ω) ∂P) := by ring
      _ ≤ t⁻¹ ^ 3 * 1 := mul_le_mul_of_nonneg_left hF_le (by positivity)
      _ = t⁻¹ ^ 3 := mul_one _
  -- Define random bad-index set `J ω = {i : Fin n | t⁻¹ < |ξ i ω|}` and count `K ω = (J ω).card`
  let J : Ω → Finset (Fin n) := fun ω ↦ Finset.univ.filter (fun i : Fin n ↦ t⁻¹ < |ξ i.val ω|)
  let E : Set Ω := {ω | t * selfNormScale ξ n ω ≤ walkPrefixMax ξ n ω}
  let E_many : Set Ω := {ω | t ^ 2 / 2 < ((J ω).card : ℝ)}
  let I_good : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun I : Finset (Fin n) ↦ (I.card : ℝ) ≤ t ^ 2 / 2)
  have hE_sub : E ⊆ (⋃ I ∈ I_good, E ∩ {ω | J ω = I}) ∪ E_many := fun ω hω ↦ by
    by_cases hcard : ((J ω).card : ℝ) ≤ t ^ 2 / 2
    · left
      exact Set.mem_iUnion₂.mpr ⟨J ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩, hω, rfl⟩
    · exact Or.inr (lt_of_not_ge hcard)
  -- Bound `P.real E_many ≤ 6 * gaussianQ t` via Chernoff with `λ = Real.log (t ^ 2 / 2)`
  have hmany_bound : P.real E_many ≤ 6 * gaussianQ t := by
    set lam : ℝ := Real.log (t ^ 2 / 2)
    have ht2_ge : 32 ≤ t ^ 2 / 2 := by nlinarith
    have hlam_pos : 0 ≤ lam := Real.log_nonneg (by linarith)
    have hlam_ge3 : 3 ≤ lam := by
      rw [show (3 : ℝ) = Real.log (Real.exp 3) from (Real.log_exp 3).symm]
      refine Real.log_le_log (Real.exp_pos 3) ?_
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_nonneg 1) he1 3
        _ ≤ t ^ 2 / 2 := by linarith
    have hexp_lam : Real.exp lam = t ^ 2 / 2 := Real.exp_log (by linarith)
    have hmgf := integral_exp_card_bad_le hξ_meas hξ_ind hξ_ident hlam_pos hnp_le
    rw [hexp_lam] at hmgf
    have hK_meas : Measurable (fun ω ↦ ((J ω).card : ℝ)) := by
      have : (fun ω ↦ ((J ω).card : ℝ)) =
          fun ω ↦ ∑ i : Fin n, if t⁻¹ < |ξ i.val ω| then (1 : ℝ) else 0 := by
        ext ω; simp [J]
      rw [this]
      exact Finset.measurable_sum _ fun i _ ↦
        Measurable.ite (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (hξ_meas i.val))) measurable_const measurable_const
    have hEmany_meas : MeasurableSet E_many := measurableSet_lt measurable_const hK_meas
    have hint_exp : Integrable (fun ω ↦ Real.exp (lam * ((J ω).card : ℝ))) P := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul hK_meas)).aestronglyMeasurable
        (Real.exp (lam * n)) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      have hc : ((J ω).card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_le_univ (J ω)).trans_eq (Fintype.card_fin n)
      exact mul_le_mul_of_nonneg_left hc hlam_pos
    have hmarkov : Real.exp (lam * (t ^ 2 / 2)) * P.real E_many ≤
        ∫ ω, Real.exp (lam * ((J ω).card : ℝ)) ∂P := by
      have hpt : ∀ ω, E_many.indicator (fun _ ↦ Real.exp (lam * (t ^ 2 / 2))) ω ≤
          Real.exp (lam * ((J ω).card : ℝ)) := fun ω ↦ by
        by_cases hω : ω ∈ E_many
        · rw [Set.indicator_of_mem hω]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hlam_pos)
        · rw [Set.indicator_of_notMem hω]; exact Real.exp_nonneg _
      have hint := integral_mono ((integrable_const _).indicator hEmany_meas) hint_exp hpt
      rw [integral_indicator_const _ hEmany_meas, smul_eq_mul, mul_comm] at hint
      exact hint
    have hprob_exp : P.real E_many ≤ Real.exp (-t ^ 2) := by
      have h1 : P.real E_many ≤ Real.exp (t ^ 2 / 2 - 1) / Real.exp (lam * (t ^ 2 / 2)) :=
        (le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hmgf)
      rw [← Real.exp_sub] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have h1t : 1 + t ≤ Real.exp (t ^ 2 / 2) := by
      have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
    have hmills := exp_neg_sq_div_two_div_le_gaussianQ ht.le
    calc P.real E_many ≤ Real.exp (-t ^ 2) := hprob_exp
      _ = Real.exp (-t ^ 2 / 2) / Real.exp (t ^ 2 / 2) := by
          rw [← Real.exp_sub]; congr 1; ring
      _ ≤ Real.exp (-t ^ 2 / 2) / (1 + t) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (by linarith) h1t
      _ ≤ 6 * gaussianQ t := hmills
  -- Bound each good index set `I ∈ I_good` via `pi_cond_retained_eq` & `bounded_selfNorm_max_bound`
  let μ : Measure ℝ := P.map (ξ 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hξ_meas 0).aemeasurable).mpr inferInstance
  set A_le : Set ℝ := {u : ℝ | |u| ≤ t⁻¹}
  have hAle_meas : MeasurableSet A_le := measurableSet_le continuous_abs.measurable measurable_const
  set q : ℝ := μ.real A_le
  have hq_eq : q = P.real A_le_Ω := map_measureReal_apply (hξ_meas 0) hAle_meas
  have hq_ge : 1 / 2 ≤ q := by
    have hcomp_set : A_le_Ω = A_gt_Ωᶜ := by ext ω; simp [A_le_Ω, A_gt_Ω]
    rw [hq_eq, hcomp_set, probReal_compl_eq_one_sub hAgt_Ω_meas]
    have hp_le : P.real A_gt_Ω ≤ 1 / (n : ℝ) := (le_div_iff₀' hn_pos).mpr hnp_le
    have hn_ge2 : (2 : ℝ) ≤ n := by
      have : (2 : ℝ) ≤ t ^ 6 := by
        have h8 : (8 : ℝ) ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ (by norm_num) ht8 6
        linarith only [h8]
      linarith only [this, ht6_le_n]
    have : 1 / (n : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn_ge2
    linarith only [hp_le, this]
  have hq_pos : 0 < q := by linarith only [hq_ge]
  have hq_le1 : q ≤ 1 := measureReal_le_one
  let μ_cond : Measure ℝ := (ENNReal.ofReal q)⁻¹ • μ.restrict A_le
  have hμA_eq : μ A_le = ENNReal.ofReal q := by
    dsimp only [q]; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ A_le)]
  have : IsProbabilityMeasure μ_cond := by
    refine ⟨?_⟩
    change ((ENNReal.ofReal q)⁻¹ • μ.restrict A_le) Set.univ = 1
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hμA_eq]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
  -- Compute moments of `μ_cond`
  have hcond_integral : ∀ {g : ℝ → ℝ}, Measurable g →
      ∫ u, g u ∂μ_cond = q⁻¹ * ∫ ω in A_le_Ω, g (ξ 0 ω) ∂P := fun {g} hg ↦ by
    have hsmul : ∫ u, g u ∂μ_cond = (ENNReal.ofReal q)⁻¹.toReal * ∫ u in A_le, g u ∂μ := by
      simp [μ_cond, integral_smul_measure, smul_eq_mul]
    rw [hsmul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq_pos.le]
    congr 1
    have hset : ∫ u in A_le, g u ∂(P.map (ξ 0)) = ∫ ω in (ξ 0) ⁻¹' A_le, g (ξ 0 ω) ∂P :=
      setIntegral_map hAle_meas hg.aestronglyMeasurable (hξ_meas 0).aemeasurable
    exact hset
  have hμc_supp : ∀ᵐ u ∂μ_cond, |u| ≤ t⁻¹ := by
    have h1 : ∀ᵐ u ∂(μ.restrict A_le), |u| ≤ t⁻¹ :=
      (ae_restrict_mem hAle_meas).mono fun u hu ↦ hu
    exact Measure.ae_smul_measure h1 _
  have hμc_mean : (n : ℝ) * |∫ u, u ∂μ_cond| ≤ 2 / t := by
    rw [hcond_integral (g := fun u ↦ u) measurable_id, abs_mul, abs_of_pos (inv_pos.mpr hq_pos)]
    have hsplit : ∫ ω in A_le_Ω, ξ 0 ω ∂P = -(∫ ω in A_gt_Ω, ξ 0 ω ∂P) := by
      have hdisj : Disjoint A_le_Ω A_gt_Ω :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ not_lt.mpr (show |ξ 0 ω| ≤ t⁻¹ from h1) h2
      have hunion : A_le_Ω ∪ A_gt_Ω = Set.univ := by
        ext ω; simp only [A_le_Ω, A_gt_Ω, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_or_gt _ _
      have hadd := setIntegral_union hdisj hAgt_Ω_meas hξ_int.integrableOn hξ_int.integrableOn
      rw [hunion, setIntegral_univ, hξ_mean0] at hadd
      linarith only [hadd]
    rw [hsplit, abs_neg]
    have habs_le : |∫ ω in A_gt_Ω, ξ 0 ω ∂P| ≤ ∫ ω in A_gt_Ω, |ξ 0 ω| ∂P :=
      abs_integral_le_integral_abs
    have hq_inv : q⁻¹ ≤ 2 := by rw [inv_le_comm₀ hq_pos (by norm_num)]; linarith only [hq_ge]
    calc (n : ℝ) * (q⁻¹ * |∫ ω in A_gt_Ω, ξ 0 ω ∂P|)
        = q⁻¹ * ((n : ℝ) * |∫ ω in A_gt_Ω, ξ 0 ω ∂P|) := by ring
      _ ≤ 2 * ((n : ℝ) * ∫ ω in A_gt_Ω, |ξ 0 ω| ∂P) :=
          mul_le_mul hq_inv (mul_le_mul_of_nonneg_left habs_le hn_pos.le)
            (mul_nonneg hn_pos.le (abs_nonneg _)) (by norm_num)
      _ ≤ 2 * t⁻¹ := mul_le_mul_of_nonneg_left htail_abs (by norm_num)
      _ = 2 / t := by ring
  have hμc_sq_lo : 1 - t⁻¹ ^ 2 ≤ (n : ℝ) * ∫ u, u ^ 2 ∂μ_cond := by
    rw [hcond_integral (g := fun u ↦ u ^ 2) (continuous_pow 2).measurable]
    have hsplit : ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P =
        (∫ ω, (ξ 0 ω) ^ 2 ∂P) - ∫ ω in A_gt_Ω, (ξ 0 ω) ^ 2 ∂P := by
      have hdisj : Disjoint A_le_Ω A_gt_Ω :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ not_lt.mpr (show |ξ 0 ω| ≤ t⁻¹ from h1) h2
      have hunion : A_le_Ω ∪ A_gt_Ω = Set.univ := by
        ext ω; simp only [A_le_Ω, A_gt_Ω, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_or_gt _ _
      have hadd := setIntegral_union hdisj hAgt_Ω_meas hξ_sq_int.integrableOn hξ_sq_int.integrableOn
      rw [hunion, setIntegral_univ] at hadd
      linarith only [hadd]
    have hq_inv_ge : 1 ≤ q⁻¹ := (one_le_inv₀ hq_pos).mpr hq_le1
    have hbody_ge : 1 - t⁻¹ ^ 2 ≤ (n : ℝ) * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P := by
      rw [hsplit, mul_sub, hξ_n_var]
      linarith only [htail_sq]
    have hnn : 0 ≤ (n : ℝ) * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P :=
      mul_nonneg hn_pos.le (integral_nonneg fun ω ↦ sq_nonneg _)
    calc 1 - t⁻¹ ^ 2 ≤ (n : ℝ) * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P := hbody_ge
      _ ≤ q⁻¹ * ((n : ℝ) * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P) := le_mul_of_one_le_left hnn hq_inv_ge
      _ = (n : ℝ) * (q⁻¹ * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P) := by ring
  have hμc_sq_hi : (n : ℝ) * ∫ u, u ^ 2 ∂μ_cond ≤ 2 := by
    rw [hcond_integral (g := fun u ↦ u ^ 2) (continuous_pow 2).measurable]
    have hle : ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P ≤ ∫ ω, (ξ 0 ω) ^ 2 ∂P :=
      setIntegral_le_integral hξ_sq_int (Eventually.of_forall fun ω ↦ sq_nonneg _)
    have hq_inv : q⁻¹ ≤ 2 := by rw [inv_le_comm₀ hq_pos (by norm_num)]; linarith only [hq_ge]
    calc (n : ℝ) * (q⁻¹ * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P)
        = q⁻¹ * ((n : ℝ) * ∫ ω in A_le_Ω, (ξ 0 ω) ^ 2 ∂P) := by ring
      _ ≤ 2 * ((n : ℝ) * ∫ ω, (ξ 0 ω) ^ 2 ∂P) :=
          mul_le_mul hq_inv (mul_le_mul_of_nonneg_left hle hn_pos.le)
            (mul_nonneg hn_pos.le (integral_nonneg fun ω ↦ sq_nonneg _)) (by norm_num)
      _ = 2 := by rw [hξ_n_var, mul_one]
  have hμc_cube : (n : ℝ) * ∫ u, |u| ^ 3 ∂μ_cond ≤ 2 / t ^ 3 := by
    rw [hcond_integral (g := fun u ↦ |u| ^ 3) (continuous_abs.pow 3).measurable]
    have hq_inv : q⁻¹ ≤ 2 := by rw [inv_le_comm₀ hq_pos (by norm_num)]; linarith only [hq_ge]
    calc (n : ℝ) * (q⁻¹ * ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P)
        = q⁻¹ * ((n : ℝ) * ∫ ω in A_le_Ω, |ξ 0 ω| ^ 3 ∂P) := by ring
      _ ≤ 2 * t⁻¹ ^ 3 :=
          mul_le_mul hq_inv hbody_cube
            (mul_nonneg hn_pos.le (integral_nonneg fun ω ↦ by positivity)) (by norm_num)
      _ = 2 / t ^ 3 := by rw [inv_pow]; ring
  -- Bound each `I ∈ I_good` via `coarse_good_slice_bound`
  have hgood_bound : ∀ I ∈ I_good,
      P.real (E ∩ {ω | J ω = I}) ≤
        C2 * 24 * Real.exp ((I.card : ℝ) / 2) * gaussianQ t * P.real {ω | J ω = I} :=
    fun _ hI ↦ coarse_good_slice_bound hn ht8 ht6_le_n hξ_meas hξ_ind hξ_ident hC2_pos hC2
      hq_pos hμc_mean hμc_sq_lo hμc_sq_hi hμc_cube (Finset.mem_filter.mp hI).2
  -- Sum over `I ∈ I_good` and use `∫ exp ((J ω).card / 2) ∂P ≤ exp (exp (1/2) - 1)`
  have hsum_good : P.real (⋃ I ∈ I_good, E ∩ {ω | J ω = I}) ≤
      C2 * 24 * Real.exp (Real.exp (1 / 2) - 1) * gaussianQ t := by
    have h1 : P.real (⋃ I ∈ I_good, E ∩ {ω | J ω = I}) ≤
        ∑ I ∈ I_good, P.real (E ∩ {ω | J ω = I}) := measureReal_biUnion_finset_le _ _
    have h2 : ∑ I ∈ I_good, P.real (E ∩ {ω | J ω = I}) ≤
        C2 * 24 * gaussianQ t *
          ∑ I ∈ I_good, Real.exp ((I.card : ℝ) / 2) * P.real {ω | J ω = I} := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun I hI ↦ ?_
      exact (hgood_bound I hI).trans_eq (by ring)
    have h3 : ∑ I ∈ I_good, Real.exp ((I.card : ℝ) / 2) * P.real {ω | J ω = I} ≤
        ∫ ω, Real.exp ((1 / 2 : ℝ) * ((J ω).card : ℝ)) ∂P := by
      have hJ_meas : ∀ I : Finset (Fin n), MeasurableSet {ω | J ω = I} := fun I ↦ by
        have h1 : {ω | J ω = I} = (⋂ i ∈ I, {ω | t⁻¹ < |ξ i.val ω|}) ∩
            (⋂ i ∈ Finset.univ \ I, {ω | |ξ i.val ω| ≤ t⁻¹}) := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
            Finset.mem_univ, true_and, J, Finset.ext_iff, Finset.mem_filter]
          constructor
          · intro h
            exact ⟨fun i hi ↦ (h i).mpr hi, fun i hi ↦ not_lt.mp (fun hlt ↦ hi ((h i).mp hlt))⟩
          · rintro ⟨h1, h2⟩ i
            exact ⟨fun hlt ↦ by_contra fun hi ↦ not_lt.mpr (h2 i hi) hlt, h1 i⟩
        rw [h1]
        exact (MeasurableSet.biInter I.countable_toSet fun i _ ↦
            measurableSet_lt measurable_const
              (continuous_abs.measurable.comp (hξ_meas i.val))).inter
          (MeasurableSet.biInter (Finset.univ \ I).countable_toSet fun i _ ↦
            measurableSet_le (continuous_abs.measurable.comp (hξ_meas i.val)) measurable_const)
      have hterm : ∀ I : Finset (Fin n),
          Real.exp ((I.card : ℝ) / 2) * P.real {ω | J ω = I} =
            ∫ ω, ({ω | J ω = I}).indicator (fun _ ↦ Real.exp ((I.card : ℝ) / 2)) ω ∂P := fun I ↦ by
        rw [integral_indicator_const _ (hJ_meas I), smul_eq_mul, mul_comm]
      simp_rw [hterm]
      rw [← integral_finsetSum I_good fun I _ ↦
        (integrable_const _).indicator (hJ_meas I)]
      have hint_rhs : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * ((J ω).card : ℝ))) P := by
        have hK_meas : Measurable (fun ω ↦ ((J ω).card : ℝ)) := by
          have : (fun ω ↦ ((J ω).card : ℝ)) =
              fun ω ↦ ∑ i : Fin n, if t⁻¹ < |ξ i.val ω| then (1 : ℝ) else 0 := by
            ext ω; simp [J]
          rw [this]
          exact Finset.measurable_sum _ fun i _ ↦
            Measurable.ite (measurableSet_lt measurable_const
              (continuous_abs.measurable.comp (hξ_meas i.val))) measurable_const measurable_const
        refine Integrable.of_bound
          (Real.continuous_exp.measurable.comp (measurable_const.mul hK_meas)).aestronglyMeasurable
          (Real.exp ((1 / 2 : ℝ) * n)) (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        apply Real.exp_le_exp.mpr
        have hc : ((J ω).card : ℝ) ≤ n := by
          exact_mod_cast (Finset.card_le_univ (J ω)).trans_eq (Fintype.card_fin n)
        linarith only [hc]
      refine integral_mono
        (integrable_finsetSum I_good fun I _ ↦ (integrable_const _).indicator (hJ_meas I))
        hint_rhs fun ω ↦ ?_
      by_cases hmem : J ω ∈ I_good
      · rw [Finset.sum_eq_single (J ω)]
        · simp [div_eq_mul_inv, mul_comm]
        · intro I _ hne; exact Set.indicator_of_notMem (Ne.symm hne) _
        · intro habs; exact absurd hmem habs
      · rw [Finset.sum_eq_zero fun I hI ↦
          Set.indicator_of_notMem (fun (heq : J ω = I) ↦ hmem (heq ▸ hI)) _]
        exact Real.exp_nonneg _
    have hmgf_half := integral_exp_card_bad_le hξ_meas hξ_ind hξ_ident
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hnp_le
    calc P.real (⋃ I ∈ I_good, E ∩ {ω | J ω = I})
        ≤ C2 * 24 * gaussianQ t *
            ∑ I ∈ I_good, Real.exp ((I.card : ℝ) / 2) * P.real {ω | J ω = I} := h1.trans h2
      _ ≤ C2 * 24 * gaussianQ t * Real.exp (Real.exp (1 / 2) - 1) :=
          mul_le_mul_of_nonneg_left (h3.trans hmgf_half) (by have := gaussianQ_nonneg t; positivity)
      _ = C2 * 24 * Real.exp (Real.exp (1 / 2) - 1) * gaussianQ t := by ring
  calc P.real E
      ≤ P.real ((⋃ I ∈ I_good, E ∩ {ω | J ω = I}) ∪ E_many) := measureReal_mono hE_sub
    _ ≤ P.real (⋃ I ∈ I_good, E ∩ {ω | J ω = I}) + P.real E_many := measureReal_union_le _ _
    _ ≤ C2 * 24 * Real.exp (Real.exp (1 / 2) - 1) * gaussianQ t + 6 * gaussianQ t :=
        add_le_add hsum_good hmany_bound
    _ = (C2 * 24 * Real.exp (Real.exp (1 / 2) - 1) + 6) * gaussianQ t := by ring
    _ ≤ C * gaussianQ t := mul_le_mul_of_nonneg_right (le_max_right _ _) (gaussianQ_nonneg t)

end CoarseMaximal

end ProbabilityTheory
