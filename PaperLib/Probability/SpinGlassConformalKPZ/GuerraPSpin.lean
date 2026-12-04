module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraStep

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Mixed $p$-Spin Guerra RSB Upper Bound (Part 1)

Establishes Guerra's finite-volume replica symmetry breaking upper bound for the mixed $p$-spin
model (`pSpinFreeEnergy_le_parisiFunctional_of_convexOn`) whenever the covariance series
`pSpinCovSeries β` is convex on `[-1, 1]`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

section CouplingIdentities

lemma sum_coeffK_mul_eq {N K : ℕ} (hN : 1 ≤ N) (β : ℕ → ℝ) (σ τ : Fin N → Bool) :
    (∑ p : IdxK N K, coeffK N K β σ p * coeffK N K β τ p) =
      (N : ℝ) * pSpinCovSeries (βTrunc K β) (pSpinOverlap σ τ) := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hterm : ∀ (k : Fin K) (idx : Fin (k.1 + 2) → Fin N),
      coeffK N K β σ ⟨k, idx⟩ * coeffK N K β τ ⟨k, idx⟩ =
        ((β (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 1)) *
          ∏ r : Fin (k.1 + 2), (isingSpin (σ (idx r)) * isingSpin (τ (idx r))) := fun k idx ↦ by
    have hrpow : ((N : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) *
        ((N : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) = (N : ℝ) ^ (k.1 + 1) := by
      rw [← sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg N), Nat.cast_ofNat,
        div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    simp only [coeffK_def]
    have hc : (β (k.1 + 2) / (N : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) *
        (β (k.1 + 2) / (N : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) =
        (β (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 1) := by
      rw [div_mul_div_comm, ← sq, hrpow]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, hc]
  rw [Fintype.sum_sigma]
  have hsum_k : ∀ k : Fin K, (∑ idx : Fin (k.1 + 2) → Fin N,
      coeffK N K β σ ⟨k, idx⟩ * coeffK N K β τ ⟨k, idx⟩) =
      (N : ℝ) * ((β (k.1 + 2)) ^ 2 * (pSpinOverlap σ τ) ^ (k.1 + 2)) := fun k ↦ by
    simp_rw [hterm k, ← Finset.mul_sum]
    have hprod : (∑ idx : Fin (k.1 + 2) → Fin N,
        ∏ r : Fin (k.1 + 2), (isingSpin (σ (idx r)) * isingSpin (τ (idx r)))) =
        (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) ^ (k.1 + 2) := by
      rw [← Fintype.prod_sum fun (_ : Fin (k.1 + 2)) (i : Fin N) ↦
        isingSpin (σ i) * isingSpin (τ i)]
      simp
    have hov : (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) =
        (N : ℝ) * pSpinOverlap σ τ := by
      rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
        mul_inv_cancel₀ hN0, one_mul]
      rfl
    rw [hprod, hov, mul_pow, pow_succ']
    field_simp [pow_ne_zero (k.1 + 1) hN0]
    ring
  simp_rw [hsum_k, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ (β (k + 2)) ^ 2 * (pSpinOverlap σ τ) ^ (k + 2)) K]
  congr 1
  rw [pSpinCovSeries_def]
  have hzero : ∀ k ∉ Finset.range K,
      (βTrunc K β (k + 2)) ^ 2 * (pSpinOverlap σ τ) ^ (k + 2) = 0 := fun k hk ↦ by
    have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (tsum_eq_sum hzero).symm
  have hk' : k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
  simp [βTrunc_def, hk']

private lemma pSpinCovDeriv_mono_nonneg {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    pSpinCovDeriv β x ≤ pSpinCovDeriv β y := by
  have hxabs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hxy.trans hy⟩
  have hyabs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.trans hxy], hy⟩
  rw [pSpinCovDeriv_def, pSpinCovDeriv_def]
  refine (hβ.summable_covDeriv hxabs).tsum_le_tsum
    (fun k ↦ ?_) (hβ.summable_covDeriv hyabs)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy (k + 1)) (by positivity)

private lemma pSpinCovTheta_zero (β : ℕ → ℝ) : pSpinCovTheta β 0 = 0 := by
  simp [pSpinCovTheta_def, pSpinCovSeries_def]

private lemma abs_pSpinCovSeries_le_one {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {r : ℝ} (hr : |r| ≤ 1) :
    |pSpinCovSeries β r| ≤ pSpinCovSeries β 1 := by
  rw [pSpinCovSeries_def, pSpinCovSeries_def, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hβ.summable_covSeries hr).norm).trans ?_
  refine (hβ.summable_covSeries hr).norm.tsum_le_tsum (fun k ↦ ?_)
    (hβ.summable_covSeries (by norm_num))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
  simpa only [one_pow, mul_one] using mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (abs_nonneg _) hr)

private lemma abs_pSpinCovDeriv_le_one {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {r : ℝ} (hr : |r| ≤ 1) :
    |pSpinCovDeriv β r| ≤ pSpinCovDeriv β 1 := by
  rw [pSpinCovDeriv_def, pSpinCovDeriv_def, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hβ.summable_covDeriv hr).norm).trans ?_
  refine (hβ.summable_covDeriv hr).norm.tsum_le_tsum (fun k ↦ ?_)
    (hβ.summable_covDeriv (by norm_num))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
    abs_pow]
  simpa only [one_pow, mul_one] using mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (pow_le_one₀ (abs_nonneg _) hr)

end CouplingIdentities

section GuerraKInterpolation

private noncomputable def guerraKA (K : ℕ) (β : ℕ → ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ)
    (t : ℝ) (p : Fin k) : ℝ :=
  Real.sqrt (1 - t) *
    Real.sqrt (pSpinCovDeriv (βTrunc K β) (q p.succ) -
      pSpinCovDeriv (βTrunc K β) (q p.castSucc))

private noncomputable def guerraKA' (K : ℕ) (β : ℕ → ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ)
    (t : ℝ) (p : Fin k) : ℝ :=
  -(2 * Real.sqrt (1 - t))⁻¹ *
    Real.sqrt (pSpinCovDeriv (βTrunc K β) (q p.succ) -
      pSpinCovDeriv (βTrunc K β) (q p.castSucc))

private noncomputable def guerraKF (N K : ℕ) (β : ℕ → ℝ) (h t : ℝ) (x : IdxK N K → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  h * ∑ i : Fin N, isingSpin (σ i) + Real.sqrt t * canonHamiltonianK β σ x

private noncomputable def guerraKF' (N K : ℕ) (β : ℕ → ℝ) (t : ℝ) (x : IdxK N K → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  (2 * Real.sqrt t)⁻¹ * canonHamiltonianK β σ x

private lemma hasDerivAt_guerraKA (K : ℕ) (β : ℕ → ℝ) {k : ℕ} (q : Fin (k + 1) → ℝ)
    (p : Fin k) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s ↦ guerraKA K β q s p) (guerraKA' K β q t p) t := by
  have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by simp)
  have hsq : HasDerivAt (fun s ↦ Real.sqrt (1 - s)) ((2 * Real.sqrt (1 - t))⁻¹ * (-1)) t :=
    ((Real.hasDerivAt_sqrt (sub_pos.mpr ht).ne').comp t h1t).congr_deriv (by ring)
  exact (hsq.mul_const _).congr_deriv (by simp [guerraKA'])

private lemma hasDerivAt_guerraKF (N K : ℕ) (β : ℕ → ℝ) (h : ℝ) (x : IdxK N K → ℝ)
    (σ : Fin N → Bool) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ guerraKF N K β h s x σ) (guerraKF' N K β t x σ) t :=
  (((Real.hasDerivAt_sqrt ht.ne').mul_const _).const_add _).congr_deriv
    (by simp [guerraKF', one_div])

private lemma abs_guerraKA_le {K : ℕ} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {k : ℕ} {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : Fin k) :
    |guerraKA K β q t p| ≤ Real.sqrt (pSpinCovDeriv (βTrunc K β) 1) := by
  have hq_lo : 0 ≤ q p.castSucc := hq0 ▸ hq (Fin.zero_le _)
  have hq_hi : q p.succ ≤ 1 := hq1 ▸ hq (Fin.le_last _)
  have hq_le : q p.castSucc ≤ q p.succ := hq (Fin.castSucc_le_succ p)
  have hd_le : pSpinCovDeriv (βTrunc K β) (q p.succ) -
      pSpinCovDeriv (βTrunc K β) (q p.castSucc) ≤ pSpinCovDeriv (βTrunc K β) 1 := by
    have h1 := pSpinCovDeriv_mono_nonneg (hβ.βTrunc K) hq_lo hq_le hq_hi
    have h2 := pSpinCovDeriv_mono_nonneg (hβ.βTrunc K) (hq_lo.trans hq_le) hq_hi le_rfl
    have h0 : 0 ≤ pSpinCovDeriv (βTrunc K β) (q p.castSucc) := by
      rw [← pSpinCovDeriv_zero_right (βTrunc K β)]
      exact pSpinCovDeriv_mono_nonneg (hβ.βTrunc K) le_rfl hq_lo (hq_le.trans hq_hi)
    linarith
  have hs1 : Real.sqrt (1 - t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [ht.1, ht.2])
  have hs2 : Real.sqrt (pSpinCovDeriv (βTrunc K β) (q p.succ) -
      pSpinCovDeriv (βTrunc K β) (q p.castSucc)) ≤ Real.sqrt (pSpinCovDeriv (βTrunc K β) 1) :=
    Real.sqrt_le_sqrt hd_le
  rw [guerraKA, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hs1).trans hs2

private lemma abs_canonHamiltonianK_le {N K : ℕ} (β : ℕ → ℝ) (σ : Fin N → Bool)
    (x : IdxK N K → ℝ) :
    |canonHamiltonianK β σ x| ≤
      ∑ p : IdxK N K, |coeffK N K β σ p| * |x p| := by
  rw [canonHamiltonianK_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun p _ ↦ abs_mul _ _

private noncomputable def maxCoeffK (N K : ℕ) (β : ℕ → ℝ) (p : IdxK N K) : ℝ :=
  |β (p.1.1 + 2)| / (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)

private lemma abs_coeffK_le (N K : ℕ) (β : ℕ → ℝ) (σ : Fin N → Bool) (p : IdxK N K) :
    |coeffK N K β σ p| ≤ maxCoeffK N K β p := by
  rw [coeffK_def, maxCoeffK, abs_mul, abs_div,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Finset.abs_prod]
  have hprod : (∏ r : Fin (p.1.1 + 2), |isingSpin (σ (p.2 r))|) = 1 := by
    simp [abs_isingSpin]
  rw [hprod, mul_one]

private lemma abs_guerraKF_le {N K : ℕ} (β : ℕ → ℝ) (h : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : IdxK N K → ℝ) (σ : Fin N → Bool) :
    |guerraKF N K β h t x σ| ≤
      |h| * (N : ℝ) + ∑ p : IdxK N K, maxCoeffK N K β p * |x p| := by
  have hsqt : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht.2
  have hmag : |∑ i : Fin N, isingSpin (σ i)| ≤ (N : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])
  have h1 : |h * ∑ i : Fin N, isingSpin (σ i)| ≤ |h| * (N : ℝ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hmag (abs_nonneg _)
  have h2 : |Real.sqrt t * canonHamiltonianK β σ x| ≤
      ∑ p : IdxK N K, maxCoeffK N K β p * |x p| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt t * |canonHamiltonianK β σ x|
        ≤ 1 * |canonHamiltonianK β σ x| :=
          mul_le_mul_of_nonneg_right hsqt (abs_nonneg _)
      _ = |canonHamiltonianK β σ x| := one_mul _
      _ ≤ ∑ p : IdxK N K, |coeffK N K β σ p| * |x p| := abs_canonHamiltonianK_le β σ x
      _ ≤ ∑ p : IdxK N K, maxCoeffK N K β p * |x p| := Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_right (abs_coeffK_le N K β σ p) (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma integrable_eval_absK (N K : ℕ) (p : IdxK N K) :
    Integrable (fun x : IdxK N K → ℝ ↦ |x p|) (canonMeasureK N K) := by
  have hmp := measurePreserving_eval (fun _ : IdxK N K ↦ gaussianReal 0 1) p
  exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma continuousOn_guerraKInt {N K : ℕ} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) {k : ℕ} {m : Fin k → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : IdxK N K → ℝ,
      nestedParisi N k m (guerraKA K β q t) (guerraKF N K β h t x) ∂canonMeasureK N K)
      (Set.Icc 0 1) := by
  set Ma : ℝ := Real.sqrt (pSpinCovDeriv (βTrunc K β) 1)
  obtain ⟨C, _, hC⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm (Real.sqrt_nonneg _)
  let bound : (IdxK N K → ℝ) → ℝ := fun x ↦
    (N : ℝ) * Real.log 2 + (|h| * (N : ℝ) + ∑ p : IdxK N K, maxCoeffK N K β p * |x p|) + C
  have hint_bound : Integrable bound (canonMeasureK N K) :=
    ((integrable_const _).add ((integrable_const _).add
      (integrable_finsetSum Finset.univ fun p _ ↦
        (integrable_eval_absK N K p).const_mul _))).add (integrable_const _)
  have hcont_t (x : IdxK N K → ℝ) : Continuous (fun t : ℝ ↦
      nestedParisi N k m (guerraKA K β q t) (guerraKF N K β h t x)) :=
    (continuous_nestedParisi hm).comp ((continuous_pi fun p ↦
      ((continuous_const.sub continuous_id).sqrt).mul_const _).prodMk
      (continuous_pi fun σ ↦ continuous_const.add ((continuous_id.sqrt).mul_const _)))
  have hcont_x (t : ℝ) : Continuous (fun x : IdxK N K → ℝ ↦
      nestedParisi N k m (guerraKA K β q t) (guerraKF N K β h t x)) :=
    (continuous_nestedParisi hm).comp (continuous_const.prodMk (by
      change Continuous fun (x : IdxK N K → ℝ) (σ : Fin N → Bool) ↦
        h * ∑ i : Fin N, isingSpin (σ i) + Real.sqrt t * ∑ p : IdxK N K, coeffK N K β σ p * x p
      fun_prop))
  refine continuousOn_of_dominated (μ := canonMeasureK N K)
    (F := fun t x ↦ nestedParisi N k m (guerraKA K β q t) (guerraKF N K β h t x))
    (bound := bound) (fun t _ ↦ (hcont_x t).aestronglyMeasurable)
    (fun t ht ↦ ae_of_all _ fun x ↦ ?_) hint_bound (ae_of_all _ fun x ↦ (hcont_t x).continuousOn)
  have ha_bnd : ‖guerraKA K β q t‖ ≤ Ma :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun p ↦ by
      rw [Real.norm_eq_abs]; exact abs_guerraKA_le hβ hq hq0 hq1 ht p
  have hdiff := hC (guerraKA K β q t) (guerraKF N K β h t x) ha_bnd
  have hlse : |Finset.univ.logSumExp (guerraKF N K β h t x)| ≤
      (N : ℝ) * Real.log 2 + (|h| * (N : ℝ) + ∑ p : IdxK N K, maxCoeffK N K β p * |x p|) := by
    have h0 := abs_logSumExp_sub_le Finset.univ_nonempty (f := guerraKF N K β h t x) (g := 0)
      (C := |h| * (N : ℝ) + ∑ p : IdxK N K, maxCoeffK N K β p * |x p|)
      fun σ _ ↦ by simpa [sub_zero] using abs_guerraKF_le β h ht x σ
    have hzero : Finset.univ.logSumExp (0 : (Fin N → Bool) → ℝ) = (N : ℝ) * Real.log 2 := by
      simp [Finset.logSumExp_def]
    rw [hzero] at h0
    have hnn : 0 ≤ (N : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    linarith [abs_sub_abs_le_abs_sub (Finset.univ.logSumExp (guerraKF N K β h t x))
      ((N : ℝ) * Real.log 2), abs_of_nonneg hnn]
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub
    (nestedParisi N k m (guerraKA K β q t) (guerraKF N K β h t x))
    (Finset.univ.logSumExp (guerraKF N K β h t x))]

private lemma hasDerivAt_guerraKInt {N K : ℕ} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) {k : ℕ} {m : Fin k → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ ∫ x : IdxK N K → ℝ,
      nestedParisi N k m (guerraKA K β q s) (guerraKF N K β h s x) ∂canonMeasureK N K)
      (∫ x : IdxK N K → ℝ,
        (nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (guerraKF' N K β t x) +
          ∑ p : Fin k, guerraKA' K β q t p *
            zDerivTerm N k m (guerraKA K β q t) (guerraKF N K β h t x) p)
        ∂canonMeasureK N K) t := by
  let μ : Measure (IdxK N K → ℝ) := canonMeasureK N K
  let η : ℝ := (min t (1 - t)) / 2
  have hη : 0 < η := by
    have : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    dsimp only [η]; linarith
  have hball_Ioo : ∀ s ∈ Metric.ball t η, s ∈ Set.Ioo (0 : ℝ) 1 := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hη1 : η ≤ t / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    have hη2 : η ≤ (1 - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    constructor <;> linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
  have hs_lo : ∀ s ∈ Metric.ball t η, t / 2 ≤ s ∧ (1 - t) / 2 ≤ 1 - s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hη1 : η ≤ t / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    have hη2 : η ≤ (1 - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    constructor <;> linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
  set Ma : ℝ := Real.sqrt (pSpinCovDeriv (βTrunc K β) 1)
  set Ca' : ℝ := (2 * Real.sqrt ((1 - t) / 2))⁻¹ * Ma
  have hCa'0 : 0 ≤ Ca' := by positivity
  have ha'_bnd : ∀ s ∈ Metric.ball t η, ∀ p : Fin k, |guerraKA' K β q s p| ≤ Ca' := fun s hs p ↦ by
    have h1s : (1 - t) / 2 ≤ 1 - s := (hs_lo s hs).2
    have hq_lo : 0 ≤ q p.castSucc := hq0 ▸ hq (Fin.zero_le _)
    have hq_hi : q p.succ ≤ 1 := hq1 ▸ hq (Fin.le_last _)
    have hq_le : q p.castSucc ≤ q p.succ := hq (Fin.castSucc_le_succ p)
    have hd_le : pSpinCovDeriv (βTrunc K β) (q p.succ) -
        pSpinCovDeriv (βTrunc K β) (q p.castSucc) ≤ pSpinCovDeriv (βTrunc K β) 1 := by
      have h1 := pSpinCovDeriv_mono_nonneg (hβ.βTrunc K) hq_lo hq_le hq_hi
      have h2 := pSpinCovDeriv_mono_nonneg (hβ.βTrunc K) (hq_lo.trans hq_le) hq_hi le_rfl
      have h0 : 0 ≤ pSpinCovDeriv (βTrunc K β) (q p.castSucc) := by
        rw [← pSpinCovDeriv_zero_right (βTrunc K β)]
        exact pSpinCovDeriv_mono_nonneg (hβ.βTrunc K) le_rfl hq_lo (hq_le.trans hq_hi)
      linarith
    have hsq2 : Real.sqrt (pSpinCovDeriv (βTrunc K β) (q p.succ) -
        pSpinCovDeriv (βTrunc K β) (q p.castSucc)) ≤ Ma := Real.sqrt_le_sqrt hd_le
    have hinv : (2 * Real.sqrt (1 - s))⁻¹ ≤ (2 * Real.sqrt ((1 - t) / 2))⁻¹ :=
      inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [ht.2]))) (by gcongr)
    rw [guerraKA', neg_mul, abs_neg, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le (Real.sqrt_nonneg _))),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hinv hsq2 (Real.sqrt_nonneg _) (by positivity)
  set C_t : ℝ := (2 * Real.sqrt (t / 2))⁻¹
  have hC_t0 : 0 ≤ C_t := by positivity
  have hF'_bnd (x : IdxK N K → ℝ) :
      ∀ s ∈ Metric.ball t η, ∀ σ : Fin N → Bool,
        |guerraKF' N K β s x σ| ≤ C_t * ∑ p : IdxK N K, maxCoeffK N K β p * |x p| :=
    fun s hs σ ↦ by
      have hts : t / 2 ≤ s := (hs_lo s hs).1
      have hinv : (2 * Real.sqrt s)⁻¹ ≤ C_t :=
        inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [ht.1]))) (by gcongr)
      rw [guerraKF', abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le
        (Real.sqrt_nonneg _)))]
      exact mul_le_mul hinv ((abs_canonHamiltonianK_le β σ x).trans
        (Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_right (abs_coeffK_le N K β σ p) (abs_nonneg _)))
        (abs_nonneg _) hC_t0
  have h_diff_pt : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t η,
      HasDerivAt (fun u ↦ nestedParisi N k m (guerraKA K β q u) (guerraKF N K β h u x))
        (nestedExpect N k m (guerraKA K β q s) (guerraKF N K β h s x) (guerraKF' N K β s x) +
          ∑ p : Fin k, guerraKA' K β q s p *
            zDerivTerm N k m (guerraKA K β q s) (guerraKF N K β h s x) p) s := by
    refine ae_of_all _ fun x ↦
      hasDerivAt_nestedParisi_comp hm hη
        (fun p u hu ↦ hasDerivAt_guerraKA K β q p (hball_Ioo u hu).2)
        (fun σ u hu ↦ hasDerivAt_guerraKF N K β h x σ (hball_Ioo u hu).1)
        ⟨Ca', ha'_bnd⟩ ⟨C_t * ∑ p : IdxK N K, maxCoeffK N K β p * |x p|, hF'_bnd x⟩
  let bound : (IdxK N K → ℝ) → ℝ := fun x ↦
    C_t * (∑ p : IdxK N K, maxCoeffK N K β p * |x p|) +
      ∑ _p : Fin k, Ca' * (Ma * (N : ℝ) * (1 + ∑ c : Fin (k + 1), |parisiDeltaM k m c|))
  have h_bound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t η,
      ‖nestedExpect N k m (guerraKA K β q s) (guerraKF N K β h s x) (guerraKF' N K β s x) +
          ∑ p : Fin k, guerraKA' K β q s p *
            zDerivTerm N k m (guerraKA K β q s) (guerraKF N K β h s x) p‖ ≤ bound x := by
    refine ae_of_all _ fun x s hs ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |nestedExpect N k m (guerraKA K β q s) (guerraKF N K β h s x)
        (guerraKF' N K β s x)| ≤ C_t * ∑ p : IdxK N K, maxCoeffK N K β p * |x p| :=
      (abs_nestedExpect_le hm _ _ _).trans ((pi_norm_le_iff_of_nonneg (mul_nonneg hC_t0
        (Finset.sum_nonneg fun p _ ↦ mul_nonneg (by simp only [maxCoeffK]; positivity)
          (abs_nonneg _)))).mpr
        fun σ ↦ by rw [Real.norm_eq_abs]; exact hF'_bnd x s hs σ)
    have h2 : |∑ p : Fin k, guerraKA' K β q s p *
        zDerivTerm N k m (guerraKA K β q s) (guerraKF N K β h s x) p| ≤
        ∑ _p : Fin k, Ca' * (Ma * (N : ℝ) * (1 + ∑ c : Fin (k + 1), |parisiDeltaM k m c|)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul]
      have hsIcc := hball_Ioo s hs
      refine mul_le_mul (ha'_bnd s hs p) ((abs_zDerivTerm_le hm _ _ p).trans ?_)
        (abs_nonneg _) hCa'0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (abs_guerraKA_le hβ hq hq0 hq1 ⟨hsIcc.1.le, hsIcc.2.le⟩ p) (Nat.cast_nonneg N))
        (by positivity)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have h_bound_int : Integrable bound μ :=
    ((integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_eval_absK N K p).const_mul _).const_mul C_t).add (integrable_const _)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦
      nestedParisi N k m (guerraKA K β q s) (guerraKF N K β h s x)) μ := by
    refine Eventually.of_forall fun s ↦ ((continuous_nestedParisi hm).comp
      (continuous_const.prodMk (by
        change Continuous fun (x : IdxK N K → ℝ) (σ : Fin N → Bool) ↦
          h * ∑ i : Fin N, isingSpin (σ i) + Real.sqrt s * ∑ p : IdxK N K, coeffK N K β σ p * x p
        fun_prop))).aestronglyMeasurable
  have hF_int : Integrable (fun x ↦
      nestedParisi N k m (guerraKA K β q t) (guerraKF N K β h t x)) μ := by
    obtain ⟨C, _, hC⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm (Real.sqrt_nonneg _)
    let dom : (IdxK N K → ℝ) → ℝ := fun x ↦
      (N : ℝ) * Real.log 2 + (|h| * (N : ℝ) + ∑ p : IdxK N K, maxCoeffK N K β p * |x p|) + C
    have hint_dom : Integrable dom μ :=
      ((integrable_const _).add ((integrable_const _).add
        (integrable_finsetSum Finset.univ fun p _ ↦
          (integrable_eval_absK N K p).const_mul _))).add (integrable_const _)
    refine hint_dom.mono' ((continuous_nestedParisi hm).comp (continuous_const.prodMk (by
      change Continuous fun (x : IdxK N K → ℝ) (σ : Fin N → Bool) ↦
        h * ∑ i : Fin N, isingSpin (σ i) + Real.sqrt t * ∑ p : IdxK N K, coeffK N K β σ p * x p
      fun_prop))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have ha_bnd : ‖guerraKA K β q t‖ ≤ Ma :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun p ↦ by
        rw [Real.norm_eq_abs]; exact abs_guerraKA_le hβ hq hq0 hq1 ⟨ht.1.le, ht.2.le⟩ p
    have hdiff := hC (guerraKA K β q t) (guerraKF N K β h t x) ha_bnd
    have hlse : |Finset.univ.logSumExp (guerraKF N K β h t x)| ≤
        (N : ℝ) * Real.log 2 + (|h| * (N : ℝ) + ∑ p : IdxK N K, maxCoeffK N K β p * |x p|) := by
      have h0 := abs_logSumExp_sub_le Finset.univ_nonempty (f := guerraKF N K β h t x) (g := 0)
        (C := |h| * (N : ℝ) + ∑ p : IdxK N K, maxCoeffK N K β p * |x p|)
        fun σ _ ↦ by simpa [sub_zero] using abs_guerraKF_le β h ⟨ht.1.le, ht.2.le⟩ x σ
      have hzero : Finset.univ.logSumExp (0 : (Fin N → Bool) → ℝ) = (N : ℝ) * Real.log 2 := by
        simp [Finset.logSumExp_def]
      rw [hzero] at h0
      have hnn : 0 ≤ (N : ℝ) * Real.log 2 :=
        mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      linarith [abs_sub_abs_le_abs_sub (Finset.univ.logSumExp (guerraKF N K β h t x))
        ((N : ℝ) * Real.log 2), abs_of_nonneg hnn]
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub
      (nestedParisi N k m (guerraKA K β q t) (guerraKF N K β h t x))
      (Finset.univ.logSumExp (guerraKF N K β h t x))]
  have hF'_meas : AEStronglyMeasurable (fun x ↦
      nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (guerraKF' N K β t x) +
        ∑ p : Fin k, guerraKA' K β q t p *
          zDerivTerm N k m (guerraKA K β q t) (guerraKF N K β h t x) p) μ := by
    have hF_x : Continuous (fun x : IdxK N K → ℝ ↦ guerraKF N K β h t x) := by
      change Continuous fun (x : IdxK N K → ℝ) (σ : Fin N → Bool) ↦
        h * ∑ i : Fin N, isingSpin (σ i) + Real.sqrt t * ∑ p : IdxK N K, coeffK N K β σ p * x p
      fun_prop
    have h1 : Continuous (fun x : IdxK N K → ℝ ↦
        nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (guerraKF' N K β t x)) := by
      have heq : (fun x : IdxK N K → ℝ ↦
          nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (guerraKF' N K β t x)) =
          fun x ↦ ∑ p : IdxK N K, ((2 * Real.sqrt t)⁻¹ * x p) *
            nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x)
              (fun σ ↦ coeffK N K β σ p) := by
        ext x
        have heqF' : guerraKF' N K β t x = fun σ ↦
            ∑ p : IdxK N K, ((2 * Real.sqrt t)⁻¹ * x p) * coeffK N K β σ p := by
          ext σ; simp only [guerraKF', canonHamiltonianK_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        rw [heqF', nestedExpect_finsetSum hm]
        exact Finset.sum_congr rfl fun p _ ↦ nestedExpect_smul hm _ _ _ _
      rw [heq]
      refine continuous_finsetSum Finset.univ fun p _ ↦
        (continuous_const.mul (continuous_apply p)).mul
          ((continuous_nestedExpect hm _).comp (continuous_const.prodMk hF_x))
    have h2 : Continuous (fun x : IdxK N K → ℝ ↦ ∑ p : Fin k, guerraKA' K β q t p *
        zDerivTerm N k m (guerraKA K β q t) (guerraKF N K β h t x) p) :=
      continuous_finsetSum Finset.univ fun p _ ↦ continuous_const.mul
        ((continuous_zDerivTerm hm p).comp (continuous_const.prodMk hF_x))
    exact (h1.add h2).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη))
    hF_meas hF_int hF'_meas h_bound h_bound_int h_diff_pt).2

private lemma guerraK_ibp_coord {N K : ℕ} (β : ℕ → ℝ) (h : ℝ) {k : ℕ} {m : Fin k → ℝ}
    (hm : ∀ i, 0 < m i) (q : Fin (k + 1) → ℝ) {t : ℝ} (p : IdxK N K) :
    (∫ x : IdxK N K → ℝ, x p * nestedExpect N k m (guerraKA K β q t)
        (guerraKF N K β h t x) (fun σ ↦ coeffK N K β σ p) ∂canonMeasureK N K) =
      Real.sqrt t * ∫ x : IdxK N K → ℝ,
        (nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x)
            (fun σ ↦ coeffK N K β σ p * coeffK N K β σ p) -
          ∑ c : Fin (k + 1), parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
              (fun σ τ ↦ coeffK N K β σ p * coeffK N K β τ p)) ∂canonMeasureK N K := by
  let μ : Measure (IdxK N K → ℝ) := canonMeasureK N K
  let v : (Fin N → Bool) → ℝ := fun σ ↦ coeffK N K β σ p
  let Mv : ℝ := maxCoeffK N K β p
  have hv_bnd : ∀ σ, |v σ| ≤ Mv := fun σ ↦ abs_coeffK_le N K β σ p
  have hMv : 0 ≤ Mv := by simp only [Mv, maxCoeffK]; positivity
  let lamF : ℝ := Real.sqrt t
  have hF_upd (x : IdxK N K → ℝ) (y : ℝ) :
      guerraKF N K β h t (Function.update x p y) =
        fun σ ↦ guerraKF N K β h t (Function.update x p 0) σ + (lamF * y) * v σ := by
    ext σ
    simp only [guerraKF, canonHamiltonianK_def, lamF, v]
    have hsum : (∑ q' : IdxK N K, coeffK N K β σ q' * Function.update x p y q') =
        (∑ q' : IdxK N K, coeffK N K β σ q' * Function.update x p 0 q') +
          y * coeffK N K β σ p := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
      simp only [Function.update_self, mul_zero, zero_add]
      have hcongr : ∑ q' ∈ Finset.univ.erase p,
          coeffK N K β σ q' * Function.update x p y q' =
          ∑ q' ∈ Finset.univ.erase p, coeffK N K β σ q' * Function.update x p 0 q' :=
        Finset.sum_congr rfl fun q' hq' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hq'),
            Function.update_of_ne (Finset.ne_of_mem_erase hq')]
      rw [hcongr]; ring
    rw [hsum]; ring
  have hslice_deriv (x : IdxK N K → ℝ) (y : ℝ) :
      HasDerivAt (fun s : ℝ ↦ nestedExpect N k m (guerraKA K β q t)
        (guerraKF N K β h t (Function.update x p s)) v)
        (lamF * (nestedExpect N k m (guerraKA K β q t)
            (guerraKF N K β h t (Function.update x p y)) (fun σ ↦ v σ * v σ) -
          ∑ c : Fin (k + 1), parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t)
              (guerraKF N K β h t (Function.update x p y)) (fun σ τ ↦ v σ * v τ))) y := by
    have heq : (fun s : ℝ ↦ nestedExpect N k m (guerraKA K β q t)
        (guerraKF N K β h t (Function.update x p s)) v) =
        fun s ↦ nestedExpect N k m (guerraKA K β q t)
          (fun σ ↦ guerraKF N K β h t (Function.update x p 0) σ + (lamF * s) * v σ) v := by
      ext s; rw [hF_upd x s]
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ ↦ lamF * s) lamF y := by
      simpa using (hasDerivAt_id y).const_mul lamF
    have hcomp := (hasDerivAt_nestedExpect_add_smul hm (guerraKA K β q t)
      (guerraKF N K β h t (Function.update x p 0)) v v (lamF * y)).comp y hlin
    refine hcomp.congr_deriv ?_
    rw [← hF_upd x y, mul_comm _ lamF]
  have hF_x_cont : Continuous (fun x : IdxK N K → ℝ ↦ guerraKF N K β h t x) := by
    change Continuous fun (x : IdxK N K → ℝ) (σ : Fin N → Bool) ↦
      h * ∑ i : Fin N, isingSpin (σ i) + Real.sqrt t * ∑ q' : IdxK N K, coeffK N K β σ q' * x q'
    fun_prop
  have hL_cont : Continuous (fun x : IdxK N K → ℝ ↦
      x p * nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) v) :=
    (continuous_apply p).mul
      ((continuous_nestedExpect hm v).comp (continuous_const.prodMk hF_x_cont))
  have hR_cont : Continuous (fun x : IdxK N K → ℝ ↦
      nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (fun σ ↦ v σ * v σ) -
        ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
            (fun σ τ ↦ v σ * v τ)) :=
    ((continuous_nestedExpect hm _).comp (continuous_const.prodMk hF_x_cont)).sub
      (continuous_finsetSum Finset.univ fun c _ ↦
        continuous_const.mul ((continuous_nestedExpect2 hm _).comp
          (continuous_const.prodMk hF_x_cont)))
  have hint_xp : Integrable (fun x : IdxK N K → ℝ ↦ |x p|) μ := integrable_eval_absK N K p
  have hL_int : Integrable (fun x : IdxK N K → ℝ ↦
      x p * nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) v) μ := by
    refine (hint_xp.const_mul Mv).mono' hL_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hv1 : ‖v‖ ≤ Mv := (pi_norm_le_iff_of_nonneg hMv).mpr fun σ ↦ by
      rw [Real.norm_eq_abs]; exact hv_bnd σ
    rw [Real.norm_eq_abs, abs_mul, mul_comm Mv]
    exact mul_le_mul_of_nonneg_left ((abs_nestedExpect_le hm _ _ _).trans hv1) (abs_nonneg _)
  have hR_bnd (x : IdxK N K → ℝ) :
      |nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (fun σ ↦ v σ * v σ) -
          ∑ c : Fin (k + 1), parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
              (fun σ τ ↦ v σ * v τ)| ≤
        Mv ^ 2 * (1 + ∑ c : Fin (k + 1), |parisiDeltaM k m c|) := by
    have hv2 : ∀ σ τ, |v σ * v τ| ≤ Mv ^ 2 := fun σ τ ↦ by
      rw [abs_mul, sq]; exact mul_le_mul (hv_bnd σ) (hv_bnd τ) (abs_nonneg _) hMv
    have hA : |nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x)
        (fun σ ↦ v σ * v σ)| ≤ Mv ^ 2 :=
      (abs_nestedExpect_le hm _ _ _).trans ((pi_norm_le_iff_of_nonneg (sq_nonneg Mv)).mpr
        fun σ ↦ by rw [Real.norm_eq_abs]; exact hv2 σ σ)
    have hB : |∑ c : Fin (k + 1), parisiDeltaM k m c *
        nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ v σ * v τ)| ≤ (∑ c : Fin (k + 1), |parisiDeltaM k m c|) * Mv ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_nestedExpect2_le hm _ _ _).trans
        ((pi_norm_le_iff_of_nonneg (sq_nonneg Mv)).mpr fun σ ↦
          (pi_norm_le_iff_of_nonneg (sq_nonneg Mv)).mpr fun τ ↦ by
            rw [Real.norm_eq_abs]; exact hv2 σ τ)) (abs_nonneg _)
    calc |nestedExpect N k m _ _ _ - ∑ c : Fin (k + 1), _|
        ≤ |nestedExpect N k m _ _ _| + |∑ c : Fin (k + 1), _| := abs_sub _ _
      _ ≤ Mv ^ 2 + (∑ c : Fin (k + 1), |parisiDeltaM k m c|) * Mv ^ 2 := add_le_add hA hB
      _ = Mv ^ 2 * (1 + ∑ c : Fin (k + 1), |parisiDeltaM k m c|) := by ring
  have hR_int : Integrable (fun x : IdxK N K → ℝ ↦
      nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (fun σ ↦ v σ * v σ) -
        ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
            (fun σ τ ↦ v σ * v τ)) μ :=
    Integrable.of_bound hR_cont.aestronglyMeasurable
      (Mv ^ 2 * (1 + ∑ c, |parisiDeltaM k m c|)) (ae_of_all _ hR_bnd)
  have hslice_ibp (x : IdxK N K → ℝ) :
      (∫ y : ℝ, y * nestedExpect N k m (guerraKA K β q t)
          (guerraKF N K β h t (Function.update x p y)) v ∂gaussianReal 0 1) =
        lamF * ∫ y : ℝ, (nestedExpect N k m (guerraKA K β q t)
            (guerraKF N K β h t (Function.update x p y)) (fun σ ↦ v σ * v σ) -
          ∑ c : Fin (k + 1), parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t)
              (guerraKF N K β h t (Function.update x p y)) (fun σ τ ↦ v σ * v τ))
          ∂gaussianReal 0 1 := by
    have hdiff : Differentiable ℝ (fun y ↦ nestedExpect N k m (guerraKA K β q t)
        (guerraKF N K β h t (Function.update x p y)) v) :=
      fun y ↦ (hslice_deriv x y).differentiableAt
    have hder : deriv (fun y ↦ nestedExpect N k m (guerraKA K β q t)
        (guerraKF N K β h t (Function.update x p y)) v) = fun y ↦
        lamF * (nestedExpect N k m (guerraKA K β q t)
            (guerraKF N K β h t (Function.update x p y)) (fun σ ↦ v σ * v σ) -
          ∑ c : Fin (k + 1), parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t)
              (guerraKF N K β h t (Function.update x p y)) (fun σ τ ↦ v σ * v τ)) :=
      funext fun y ↦ (hslice_deriv x y).deriv
    have hupd_cont : Continuous (fun y : ℝ ↦ Function.update x p y) :=
      (@continuous_update _ (fun _ : IdxK N K ↦ ℝ) _ _ p).comp
        (continuous_const.prodMk continuous_id)
    have hyf_cont : Continuous (fun y : ℝ ↦ y * nestedExpect N k m (guerraKA K β q t)
        (guerraKF N K β h t (Function.update x p y)) v) :=
      continuous_id.mul ((continuous_nestedExpect hm v).comp (continuous_const.prodMk
        (hF_x_cont.comp hupd_cont)))
    have hyf_int : Integrable (fun y : ℝ ↦ y * nestedExpect N k m (guerraKA K β q t)
        (guerraKF N K β h t (Function.update x p y)) v) (gaussianReal 0 1) := by
      refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul Mv).mono'
        hyf_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      have hv1 : ‖v‖ ≤ Mv := (pi_norm_le_iff_of_nonneg hMv).mpr fun σ ↦ by
        rw [Real.norm_eq_abs]; exact hv_bnd σ
      rw [Real.norm_eq_abs, abs_mul, mul_comm Mv]
      exact mul_le_mul_of_nonneg_left ((abs_nestedExpect_le hm _ _ _).trans hv1) (abs_nonneg _)
    have hdy_cont : Continuous (fun y : ℝ ↦
        nestedExpect N k m (guerraKA K β q t)
          (guerraKF N K β h t (Function.update x p y)) (fun σ ↦ v σ * v σ) -
        ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraKA K β q t)
            (guerraKF N K β h t (Function.update x p y)) (fun σ τ ↦ v σ * v τ)) :=
      hR_cont.comp hupd_cont
    have hdy_int : Integrable (deriv (fun y ↦ nestedExpect N k m (guerraKA K β q t)
        (guerraKF N K β h t (Function.update x p y)) v)) (gaussianReal 0 1) := by
      rw [hder]
      exact (Integrable.of_bound hdy_cont.aestronglyMeasurable
        (Mv ^ 2 * (1 + ∑ c, |parisiDeltaM k m c|)) (ae_of_all _ fun y ↦ hR_bnd _)).const_mul lamF
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
      (fun y ↦ nestedExpect N k m (guerraKA K β q t)
        (guerraKF N K β h t (Function.update x p y)) v) hdiff hyf_int hdy_int
    rw [hibp, hder, integral_const_mul]
  calc ∫ x : IdxK N K → ℝ, x p * nestedExpect N k m (guerraKA K β q t)
        (guerraKF N K β h t x) v ∂μ
      = ∫ x, ∫ y, Function.update x p y p * nestedExpect N k m (guerraKA K β q t)
          (guerraKF N K β h t (Function.update x p y)) v ∂gaussianReal 0 1 ∂μ :=
        (TauCeti.integral_integral_update_pi (fun _ ↦ gaussianReal 0 1) p hL_int).symm
    _ = ∫ x, lamF * ∫ y, (nestedExpect N k m (guerraKA K β q t)
            (guerraKF N K β h t (Function.update x p y)) (fun σ ↦ v σ * v σ) -
          ∑ c : Fin (k + 1), parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t)
              (guerraKF N K β h t (Function.update x p y)) (fun σ τ ↦ v σ * v τ))
          ∂gaussianReal 0 1 ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Function.update_self]; exact hslice_ibp x
    _ = lamF * ∫ x, ∫ y, (nestedExpect N k m (guerraKA K β q t)
            (guerraKF N K β h t (Function.update x p y)) (fun σ ↦ v σ * v σ) -
          ∑ c : Fin (k + 1), parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t)
              (guerraKF N K β h t (Function.update x p y)) (fun σ τ ↦ v σ * v τ))
          ∂gaussianReal 0 1 ∂μ := integral_const_mul _ _
    _ = lamF * ∫ x, (nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x)
            (fun σ ↦ v σ * v σ) -
          ∑ c : Fin (k + 1), parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
              (fun σ τ ↦ v σ * v τ)) ∂μ := by
        congr 1; exact TauCeti.integral_integral_update_pi (fun _ ↦ gaussianReal 0 1) p hR_int

private lemma sum_ite_lt_succ_sub_castSucc' {k : ℕ} (f : Fin (k + 1) → ℝ) (c : Fin (k + 1)) :
    ∑ p : Fin k, (if (p : ℕ) < (c : ℕ) then f p.succ - f p.castSucc else 0) = f c - f 0 := by
  refine Fin.induction (by simp) (fun j ih ↦ ?_) c
  have hsplit : ∀ p : Fin k,
      (if (p : ℕ) < (j.succ : ℕ) then f p.succ - f p.castSucc else 0) =
        (if (p : ℕ) < (j.castSucc : ℕ) then f p.succ - f p.castSucc else 0) +
          (if p = j then f j.succ - f j.castSucc else 0) := fun p ↦ by
    have hj_lt : (p : ℕ) < (j : ℕ) + 1 ↔ (p : ℕ) < (j : ℕ) ∨ p = j := by
      rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
    by_cases h1 : (p : ℕ) < (j : ℕ)
    · have hne : p ≠ j := fun h ↦ absurd (congrArg Fin.val h) h1.ne
      simp [h1, Nat.lt_succ_of_lt h1, hne]
    · by_cases h2 : p = j
      · subst h2; simp
      · have hnot : ¬ (p : ℕ) < (j : ℕ) + 1 := fun h ↦ by
          rcases hj_lt.mp h with hlt | heq <;> contradiction
        simp [h1, h2, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma nestedExpect2_finsetSum' {ι : Type*} {N r c : ℕ}
    {m : Fin r → ℝ} (hm : ∀ i, 0 < m i) (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ)
    (s : Finset ι) (Φ₂ : ι → (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    nestedExpect2 N r c m a F (fun σ τ ↦ ∑ i ∈ s, Φ₂ i σ τ) =
      ∑ i ∈ s, nestedExpect2 N r c m a F (Φ₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using nestedExpect2_smul_right hm a F (fun _ _ ↦ 0) 0
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [nestedExpect2_add hm, ih]

private lemma guerraK_deriv_le {N K : ℕ} (hN : 1 ≤ N) {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (pSpinCovSeries β))
    (h : ℝ) {k : ℕ} (hk : 1 ≤ k) {m : Fin k → ℝ} (hm : ∀ i, 0 < m i)
    (hm_mono : Monotone m) (hm1 : ∀ i, m i ≤ 1)
    {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (N : ℝ)⁻¹ * (∫ x : IdxK N K → ℝ,
        (nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (guerraKF' N K β t x) +
          ∑ p : Fin k, guerraKA' K β q t p *
            zDerivTerm N k m (guerraKA K β q t) (guerraKF N K β h t x) p) ∂canonMeasureK N K) +
      (1 / 2 : ℝ) * ∑ i : Fin k, m i *
        (pSpinCovTheta (βTrunc K β) (q i.succ) - pSpinCovTheta (βTrunc K β) (q i.castSucc)) ≤
      pSpinCovSeries (βTail K β) 1 + pSpinCovDeriv (βTail K β) 1 := by
  let μ : Measure (IdxK N K → ℝ) := canonMeasureK N K
  let βK := βTrunc K β
  let βT := βTail K β
  let ξK := pSpinCovSeries βK
  let ξ'K := pSpinCovDeriv βK
  let θK := pSpinCovTheta βK
  have hβK : IsAdmissiblePSpinWeights βK := hβ.βTrunc K
  have hβT : IsAdmissiblePSpinWeights βT := hβ.βTail K
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have ht_pos : 0 < t := ht.1
  have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
  have hF_cont : Continuous (fun x : IdxK N K → ℝ ↦ guerraKF N K β h t x) := by
    change Continuous fun (x : IdxK N K → ℝ) (σ : Fin N → Bool) ↦
      h * ∑ i : Fin N, isingSpin (σ i) + Real.sqrt t * ∑ p : IdxK N K, coeffK N K β σ p * x p
    fun_prop
  have hF'lin (x : IdxK N K → ℝ) :
      nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (guerraKF' N K β t x) =
        ∑ p : IdxK N K, (2 * Real.sqrt t)⁻¹ * (x p *
          nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x)
            (fun σ ↦ coeffK N K β σ p)) := by
    have heq : guerraKF' N K β t x = fun σ ↦
        ∑ p : IdxK N K, ((2 * Real.sqrt t)⁻¹ * x p) * coeffK N K β σ p := by
      ext σ; simp only [guerraKF', canonHamiltonianK_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [heq, nestedExpect_finsetSum hm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [nestedExpect_smul hm]; ring
  have hint1 : Integrable (fun x : IdxK N K → ℝ ↦
      nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (guerraKF' N K β t x)) μ := by
    simp_rw [hF'lin]
    refine integrable_finsetSum Finset.univ fun p _ ↦ Integrable.const_mul ?_ _
    refine ((integrable_eval_absK N K p).const_mul (maxCoeffK N K β p)).mono'
      (((continuous_apply p).mul ((continuous_nestedExpect hm _).comp
        (continuous_const.prodMk hF_cont))).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hv1 : ‖fun σ ↦ coeffK N K β σ p‖ ≤ maxCoeffK N K β p :=
      (pi_norm_le_iff_of_nonneg (by simp only [maxCoeffK]; positivity)).mpr fun σ ↦ by
        rw [Real.norm_eq_abs]; exact abs_coeffK_le N K β σ p
    rw [Real.norm_eq_abs, abs_mul, mul_comm (maxCoeffK N K β p)]
    exact mul_le_mul_of_nonneg_left ((abs_nestedExpect_le hm _ _ _).trans hv1) (abs_nonneg _)
  have hint2 : Integrable (fun x : IdxK N K → ℝ ↦ ∑ p : Fin k, guerraKA' K β q t p *
      zDerivTerm N k m (guerraKA K β q t) (guerraKF N K β h t x) p) μ :=
    integrable_finsetSum Finset.univ fun p _ ↦ Integrable.const_mul
      (Integrable.of_bound ((continuous_zDerivTerm hm p).comp
        (continuous_const.prodMk hF_cont)).aestronglyMeasurable
        (Real.sqrt (ξ'K 1) * (N : ℝ) * (1 + ∑ c : Fin (k + 1), |parisiDeltaM k m c|))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_zDerivTerm_le hm _ _ p).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (abs_guerraKA_le hβ hq hq0 hq1 ⟨ht.1.le, ht.2.le⟩ p) (Nat.cast_nonneg N))
              (by positivity)))) _
  have hint_exp2 (c : Fin (k + 1)) (χ : (Fin N → Bool) → (Fin N → Bool) → ℝ)
      {Mχ : ℝ} (hMχ : 0 ≤ Mχ) (hχ : ∀ σ τ, |χ σ τ| ≤ Mχ) :
      Integrable (fun x : IdxK N K → ℝ ↦
        nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x) χ) μ :=
    Integrable.of_bound ((continuous_nestedExpect2 hm χ).comp
      (continuous_const.prodMk hF_cont)).aestronglyMeasurable Mχ (ae_of_all _ fun x ↦
      (abs_nestedExpect2_le hm _ _ _).trans ((pi_norm_le_iff_of_nonneg hMχ).mpr fun σ ↦
        (pi_norm_le_iff_of_nonneg hMχ).mpr fun τ ↦ by rw [Real.norm_eq_abs]; exact hχ σ τ))
  have hterm1 : ∫ x : IdxK N K → ℝ,
      nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (guerraKF' N K β t x) ∂μ =
      (1 / 2 : ℝ) * (N : ℝ) * (ξK 1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
        ∫ x : IdxK N K → ℝ, nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ ξK (pSpinOverlap σ τ)) ∂μ) := by
    simp_rw [hF'lin]
    rw [integral_finsetSum Finset.univ fun p _ ↦ by
      refine Integrable.const_mul ?_ _
      refine ((integrable_eval_absK N K p).const_mul (maxCoeffK N K β p)).mono'
        (((continuous_apply p).mul ((continuous_nestedExpect hm _).comp
          (continuous_const.prodMk hF_cont))).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      have hv1 : ‖fun σ ↦ coeffK N K β σ p‖ ≤ maxCoeffK N K β p :=
        (pi_norm_le_iff_of_nonneg (by simp only [maxCoeffK]; positivity)).mpr fun σ ↦ by
          rw [Real.norm_eq_abs]; exact abs_coeffK_le N K β σ p
      rw [Real.norm_eq_abs, abs_mul, mul_comm (maxCoeffK N K β p)]
      exact mul_le_mul_of_nonneg_left ((abs_nestedExpect_le hm _ _ _).trans hv1) (abs_nonneg _)]
    simp_rw [integral_const_mul]
    rw [Finset.sum_congr rfl fun p _ ↦
      congrArg ((2 * Real.sqrt t)⁻¹ * ·) (guerraK_ibp_coord β h hm q p)]
    have hcoeff : (2 * Real.sqrt t)⁻¹ * Real.sqrt t = 1 / 2 := by
      field_simp [hsqt_ne]
    rw [Finset.sum_congr rfl fun p _ ↦ by rw [← mul_assoc, hcoeff], ← Finset.mul_sum]
    have hsum_int : ∑ p : IdxK N K, ∫ x : IdxK N K → ℝ,
        (nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x)
            (fun σ ↦ coeffK N K β σ p * coeffK N K β σ p) -
          ∑ c : Fin (k + 1), parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
              (fun σ τ ↦ coeffK N K β σ p * coeffK N K β τ p)) ∂μ =
        ∫ x : IdxK N K → ℝ, ∑ p : IdxK N K,
          (nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x)
              (fun σ ↦ coeffK N K β σ p * coeffK N K β σ p) -
            ∑ c : Fin (k + 1), parisiDeltaM k m c *
              nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
                (fun σ τ ↦ coeffK N K β σ p * coeffK N K β τ p)) ∂μ := by
      refine (integral_finsetSum Finset.univ fun p _ ↦ ?_).symm
      have hi1 : Integrable (fun x ↦ nestedExpect N k m (guerraKA K β q t)
          (guerraKF N K β h t x) (fun σ ↦ coeffK N K β σ p * coeffK N K β σ p)) μ :=
        Integrable.of_bound ((continuous_nestedExpect hm _).comp
          (continuous_const.prodMk hF_cont)).aestronglyMeasurable (maxCoeffK N K β p ^ 2)
          (ae_of_all _ fun x ↦ (abs_nestedExpect_le hm _ _ _).trans
            ((pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun σ ↦ by
              rw [Real.norm_eq_abs, abs_mul, sq]
              exact mul_le_mul (abs_coeffK_le N K β σ p) (abs_coeffK_le N K β σ p)
                (abs_nonneg _) (by simp only [maxCoeffK]; positivity)))
      have hi2 : Integrable (fun x ↦ ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
            (fun σ τ ↦ coeffK N K β σ p * coeffK N K β τ p)) μ :=
        integrable_finsetSum Finset.univ fun c _ ↦ (hint_exp2 c _ (sq_nonneg (maxCoeffK N K β p))
          fun σ τ ↦ by
            rw [abs_mul, sq]
            exact mul_le_mul (abs_coeffK_le N K β σ p) (abs_coeffK_le N K β τ p)
              (abs_nonneg _) (by simp only [maxCoeffK]; positivity)).const_mul _
      exact hi1.sub hi2
    rw [hsum_int]
    have hpoint (x : IdxK N K → ℝ) :
        ∑ p : IdxK N K, (nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x)
            (fun σ ↦ coeffK N K β σ p * coeffK N K β σ p) -
          ∑ c : Fin (k + 1), parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
              (fun σ τ ↦ coeffK N K β σ p * coeffK N K β τ p)) =
        (N : ℝ) * (ξK 1 - ∑ c : Fin (k + 1), parisiDeltaM k m c *
          nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
            (fun σ τ ↦ ξK (pSpinOverlap σ τ))) := by
      rw [Finset.sum_sub_distrib, ← nestedExpect_finsetSum hm]
      have hsq : (fun σ : Fin N → Bool ↦ ∑ p : IdxK N K, coeffK N K β σ p * coeffK N K β σ p) =
          fun _ ↦ (N : ℝ) * ξK 1 := by
        ext σ; rw [sum_coeffK_mul_eq hN β σ σ, pSpinOverlap_self hN σ]
      rw [hsq, nestedExpect_const hm, Finset.sum_comm]
      have hswap (c : Fin (k + 1)) :
          ∑ p : IdxK N K, parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
              (fun σ τ ↦ coeffK N K β σ p * coeffK N K β τ p) =
          (N : ℝ) * (parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
              (fun σ τ ↦ ξK (pSpinOverlap σ τ))) := by
        rw [← Finset.mul_sum, ← nestedExpect2_finsetSum' hm]
        have hov : (fun σ τ : Fin N → Bool ↦
            ∑ p : IdxK N K, coeffK N K β σ p * coeffK N K β τ p) =
            fun σ τ ↦ (N : ℝ) * ξK (pSpinOverlap σ τ) := by
          ext σ τ; exact sum_coeffK_mul_eq hN β σ τ
        rw [hov, nestedExpect2_smul_right hm]; ring
      simp_rw [hswap, ← Finset.mul_sum]; ring
    simp_rw [hpoint, integral_const_mul]
    have hint_sum : Integrable (fun x ↦ ∑ c : Fin (k + 1), parisiDeltaM k m c *
        nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ ξK (pSpinOverlap σ τ))) μ :=
      integrable_finsetSum Finset.univ fun c _ ↦
        (hint_exp2 c _ (pSpinCovSeries_one_nonneg βK) fun σ τ ↦
          abs_pSpinCovSeries_le_one hβK (abs_pSpinOverlap_le_one σ τ)).const_mul _
    rw [integral_sub (integrable_const _) hint_sum, integral_const, probReal_univ, one_smul,
      integral_finsetSum Finset.univ fun c _ ↦
        (hint_exp2 c _ (pSpinCovSeries_one_nonneg βK) fun σ τ ↦
          abs_pSpinCovSeries_le_one hβK (abs_pSpinOverlap_le_one σ τ)).const_mul _]
    simp_rw [integral_const_mul]; ring
  have hterm2 : ∫ x : IdxK N K → ℝ, ∑ p : Fin k, guerraKA' K β q t p *
      zDerivTerm N k m (guerraKA K β q t) (guerraKF N K β h t x) p ∂μ =
      -(1 / 2 : ℝ) * (N : ℝ) * (ξ'K 1 - ∑ c : Fin (k + 1), parisiDeltaM k m c * ξ'K (q c) *
        ∫ x : IdxK N K → ℝ, nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ pSpinOverlap σ τ) ∂μ) := by
    have hpt (x : IdxK N K → ℝ) :
        ∑ p : Fin k, guerraKA' K β q t p *
          zDerivTerm N k m (guerraKA K β q t) (guerraKF N K β h t x) p =
        -(1 / 2 : ℝ) * (N : ℝ) * (ξ'K 1 - ∑ c : Fin (k + 1), parisiDeltaM k m c * ξ'K (q c) *
          nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
            (fun σ τ ↦ pSpinOverlap σ τ)) := by
      have haa' (p : Fin k) : guerraKA' K β q t p * guerraKA K β q t p =
          -(1 / 2 : ℝ) * (ξ'K (q p.succ) - ξ'K (q p.castSucc)) := by
        rw [guerraKA', guerraKA]
        have hq_lo : 0 ≤ q p.castSucc := hq0 ▸ hq (Fin.zero_le _)
        have hq_hi : q p.succ ≤ 1 := hq1 ▸ hq (Fin.le_last _)
        have hq_le : q p.castSucc ≤ q p.succ := hq (Fin.castSucc_le_succ p)
        have hd_nn : 0 ≤ ξ'K (q p.succ) - ξ'K (q p.castSucc) :=
          sub_nonneg.mpr (pSpinCovDeriv_mono_nonneg hβK hq_lo hq_le hq_hi)
        have hsq1 : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
        calc (-(2 * Real.sqrt (1 - t))⁻¹ * Real.sqrt (ξ'K (q p.succ) - ξ'K (q p.castSucc))) *
              (Real.sqrt (1 - t) * Real.sqrt (ξ'K (q p.succ) - ξ'K (q p.castSucc)))
            = -(1 / 2 : ℝ) * (Real.sqrt (1 - t) * (Real.sqrt (1 - t))⁻¹) *
                (Real.sqrt (ξ'K (q p.succ) - ξ'K (q p.castSucc)) *
                  Real.sqrt (ξ'K (q p.succ) - ξ'K (q p.castSucc))) := by ring
          _ = -(1 / 2 : ℝ) * 1 * (ξ'K (q p.succ) - ξ'K (q p.castSucc)) := by
              rw [mul_inv_cancel₀ hsq1, Real.mul_self_sqrt hd_nn]
          _ = _ := by ring
      have hz (p : Fin k) : guerraKA' K β q t p *
          zDerivTerm N k m (guerraKA K β q t) (guerraKF N K β h t x) p =
          -(1 / 2 : ℝ) * (N : ℝ) * ((ξ'K (q p.succ) - ξ'K (q p.castSucc)) *
            (1 - ∑ c : Fin (k + 1), if (p : ℕ) < (c : ℕ) then parisiDeltaM k m c *
              nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
                (fun σ τ ↦ pSpinOverlap σ τ) else 0)) := by
        rw [zDerivTerm_eq hm, ← mul_assoc, haa' p]
        have hsum_i : (∑ i : Fin N, (1 - ∑ c : Fin (k + 1),
            if (p : ℕ) < (c : ℕ) then parisiDeltaM k m c *
              nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
                (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0)) =
            (N : ℝ) * (1 - ∑ c : Fin (k + 1),
              if (p : ℕ) < (c : ℕ) then parisiDeltaM k m c *
                nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
                  (fun σ τ ↦ pSpinOverlap σ τ) else 0) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Finset.sum_comm, mul_sub, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hpc : (p : ℕ) < (c : ℕ)
          · simp only [hpc, ↓reduceIte, ← Finset.mul_sum, ← nestedExpect2_finsetSum' hm]
            have hrov : (fun σ τ : Fin N → Bool ↦
                ∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) =
                fun σ τ ↦ (N : ℝ) * pSpinOverlap σ τ := by
              ext σ τ; rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin,
                ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]; rfl
            rw [hrov, nestedExpect2_smul_right hm]; ring
          · simp [hpc]
        rw [hsum_i]; ring
      simp_rw [hz, ← Finset.mul_sum]
      congr 1
      have hsub : ∑ p : Fin k, (ξ'K (q p.succ) - ξ'K (q p.castSucc)) *
          (1 - ∑ c : Fin (k + 1), if (p : ℕ) < (c : ℕ) then parisiDeltaM k m c *
            nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
              (fun σ τ ↦ pSpinOverlap σ τ) else 0) =
          (∑ p : Fin k, (ξ'K (q p.succ) - ξ'K (q p.castSucc))) - ∑ c : Fin (k + 1),
            (∑ p : Fin k, if (p : ℕ) < (c : ℕ) then
                ξ'K (q p.succ) - ξ'K (q p.castSucc) else 0) *
              (parisiDeltaM k m c * nestedExpect2 N k c m (guerraKA K β q t)
                (guerraKF N K β h t x) (fun σ τ ↦ pSpinOverlap σ τ)) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> ring
      rw [hsub]
      have htel : ∑ p : Fin k, (ξ'K (q p.succ) - ξ'K (q p.castSucc)) = ξ'K 1 := by
        have hsum_t := sum_ite_lt_succ_sub_castSucc' (fun c ↦ ξ'K (q c)) (Fin.last k)
        have hall : ∀ p : Fin k, (p : ℕ) < (Fin.last k : ℕ) := fun p ↦ p.isLt
        dsimp only [ξ'K] at hsum_t ⊢
        simpa only [hall, ↓reduceIte, hq0, hq1, pSpinCovDeriv_zero_right, sub_zero] using hsum_t
      rw [htel]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hqct := sum_ite_lt_succ_sub_castSucc' (fun c ↦ ξ'K (q c)) c
      dsimp only [ξ'K] at hqct
      rw [hq0, pSpinCovDeriv_zero_right, sub_zero] at hqct
      change _ = parisiDeltaM k m c * ξ'K (q c) * _
      rw [hqct]; ring
    simp_rw [hpt, integral_const_mul]
    rw [integral_sub (integrable_const _) (integrable_finsetSum Finset.univ fun c _ ↦
      (hint_exp2 c _ zero_le_one fun σ τ ↦ abs_pSpinOverlap_le_one σ τ).const_mul _),
      integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ fun c _ ↦
      (hint_exp2 c _ zero_le_one fun σ τ ↦ abs_pSpinOverlap_le_one σ τ).const_mul _]
    simp_rw [integral_const_mul]
  have htheta_sum := sum_parisiDeltaM_mul_sub_theta hk m hq0 hq1 (pSpinCovTheta_zero βK)
  have hsum_dm : ∑ c : Fin (k + 1), parisiDeltaM k m c = 1 := sum_parisiDeltaM_eq_one k m
  have hcomb (c : Fin (k + 1)) :
      (∫ x : IdxK N K → ℝ, nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
        (fun σ τ ↦ ξK (pSpinOverlap σ τ) - ξK (q c) - ξ'K (q c) * (pSpinOverlap σ τ - q c)) ∂μ) =
      (∫ x, nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
        (fun σ τ ↦ ξK (pSpinOverlap σ τ)) ∂μ) -
      ξ'K (q c) * (∫ x, nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
        (fun σ τ ↦ pSpinOverlap σ τ) ∂μ) + (q c * ξ'K (q c) - ξK (q c)) := by
    have hpt (x : IdxK N K → ℝ) :
        nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ ξK (pSpinOverlap σ τ) - ξK (q c) - ξ'K (q c) * (pSpinOverlap σ τ - q c)) =
        (nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ ξK (pSpinOverlap σ τ)) -
        ξ'K (q c) * nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ pSpinOverlap σ τ)) + (q c * ξ'K (q c) - ξK (q c)) := by
      have hexp : (fun σ τ : Fin N → Bool ↦
          ξK (pSpinOverlap σ τ) - ξK (q c) - ξ'K (q c) * (pSpinOverlap σ τ - q c)) =
          fun σ τ ↦ (ξK (pSpinOverlap σ τ) + (-ξ'K (q c)) * pSpinOverlap σ τ) +
            (q c * ξ'K (q c) - ξK (q c)) := by ext σ τ; ring
      rw [hexp, nestedExpect2_add hm, nestedExpect2_add hm, nestedExpect2_smul_right hm,
        nestedExpect2_const hm]
      ring
    have hi_a := hint_exp2 c (fun σ τ ↦ ξK (pSpinOverlap σ τ)) (pSpinCovSeries_one_nonneg βK)
      fun σ τ ↦ abs_pSpinCovSeries_le_one hβK (abs_pSpinOverlap_le_one σ τ)
    have hi_b := hint_exp2 c (fun σ τ ↦ pSpinOverlap σ τ) zero_le_one
      fun σ τ ↦ abs_pSpinOverlap_le_one σ τ
    have hi_b' := hi_b.const_mul (ξ'K (q c))
    have hadd := integral_add
      (f := fun x ↦
        nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ ξK (pSpinOverlap σ τ)) -
        ξ'K (q c) * nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ pSpinOverlap σ τ))
      (g := fun _ ↦ q c * ξ'K (q c) - ξK (q c))
      (hi_a.sub hi_b') (integrable_const (q c * ξ'K (q c) - ξK (q c)))
    rw [integral_sub hi_a hi_b', integral_const_mul, integral_const, probReal_univ, one_smul]
      at hadd
    exact (integral_congr_ae (ae_of_all _ hpt)).trans hadd
  have hid :
      (N : ℝ)⁻¹ * (∫ x : IdxK N K → ℝ,
          (nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (guerraKF' N K β t x) +
            ∑ p : Fin k, guerraKA' K β q t p *
              zDerivTerm N k m (guerraKA K β q t) (guerraKF N K β h t x) p) ∂μ) +
        (1 / 2 : ℝ) * ∑ i : Fin k, m i * (θK (q i.succ) - θK (q i.castSucc)) =
      -(1 / 2 : ℝ) * ∑ c : Fin (k + 1), parisiDeltaM k m c *
        ∫ x : IdxK N K → ℝ, nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ ξK (pSpinOverlap σ τ) - ξK (q c) - ξ'K (q c) * (pSpinOverlap σ τ - q c))
          ∂μ := by
    dsimp only [θK]
    rw [integral_add hint1 hint2, hterm1, hterm2, ← htheta_sum]
    simp_rw [hcomb, pSpinCovTheta_def, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_dm, one_mul]
    have hmul_c : ∀ c : Fin (k + 1), parisiDeltaM k m c * (ξ'K (q c) *
        ∫ x, nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ pSpinOverlap σ τ) ∂μ) =
        parisiDeltaM k m c * ξ'K (q c) *
          ∫ x, nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
            (fun σ τ ↦ pSpinOverlap σ τ) ∂μ := fun _ ↦ by ring
    simp_rw [hmul_c]
    field_simp [hN_ne]
    ring
  rw [hid]
  have hpt_le (c : Fin (k + 1)) (x : IdxK N K → ℝ) :
      -(2 * (pSpinCovSeries βT 1 + pSpinCovDeriv βT 1)) ≤
        nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ ξK (pSpinOverlap σ τ) - ξK (q c) - ξ'K (q c) * (pSpinOverlap σ τ - q c)) := by
    have hqc_Icc : q c ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0 ▸ hq (Fin.zero_le _), hq1 ▸ hq (Fin.le_last _)⟩
    have hqc_abs : |q c| ≤ 1 := abs_le.mpr ⟨by linarith [hqc_Icc.1], hqc_Icc.2⟩
    have hlow : ∀ σ τ : Fin N → Bool, -(2 * (pSpinCovSeries βT 1 + pSpinCovDeriv βT 1)) ≤
        ξK (pSpinOverlap σ τ) - ξK (q c) - ξ'K (q c) * (pSpinOverlap σ τ - q c) := fun σ τ ↦ by
      have hrIcc := pSpinOverlap_mem_Icc σ τ
      have hrabs := abs_pSpinOverlap_le_one σ τ
      have hconv_term := convexOn_pSpinCovSeries_sub_tangent_nonneg hβ hconv hqc_Icc hrIcc
      have hs1 := pSpinCovSeries_βTrunc_add_βTail hβ K hrabs
      have hs2 := pSpinCovSeries_βTrunc_add_βTail hβ K hqc_abs
      have hs3 := pSpinCovDeriv_βTrunc_add_βTail hβ K hqc_abs
      have ht1 : |pSpinCovSeries βT (pSpinOverlap σ τ)| ≤ pSpinCovSeries βT 1 :=
        abs_pSpinCovSeries_le_one hβT hrabs
      have ht2 : |pSpinCovSeries βT (q c)| ≤ pSpinCovSeries βT 1 :=
        abs_pSpinCovSeries_le_one hβT hqc_abs
      have ht3 : |pSpinCovDeriv βT (q c)| ≤ pSpinCovDeriv βT 1 :=
        abs_pSpinCovDeriv_le_one hβT hqc_abs
      have hrdiff : |pSpinOverlap σ τ - q c| ≤ 2 := by
        linarith [abs_sub (pSpinOverlap σ τ) (q c)]
      have hprod : |pSpinCovDeriv βT (q c) * (pSpinOverlap σ τ - q c)| ≤
          2 * pSpinCovDeriv βT 1 := by
        rw [abs_mul]
        calc |pSpinCovDeriv βT (q c)| * |pSpinOverlap σ τ - q c|
            ≤ pSpinCovDeriv βT 1 * 2 :=
              mul_le_mul ht3 hrdiff (abs_nonneg _) (pSpinCovDeriv_βTail_one_nonneg K β)
          _ = 2 * pSpinCovDeriv βT 1 := by ring
      have heq_split : ξK (pSpinOverlap σ τ) - ξK (q c) - ξ'K (q c) * (pSpinOverlap σ τ - q c) =
          (pSpinCovSeries β (pSpinOverlap σ τ) - pSpinCovSeries β (q c) -
            pSpinCovDeriv β (q c) * (pSpinOverlap σ τ - q c)) -
          (pSpinCovSeries βT (pSpinOverlap σ τ) - pSpinCovSeries βT (q c) -
            pSpinCovDeriv βT (q c) * (pSpinOverlap σ τ - q c)) := by
        dsimp only [ξK, ξ'K, βK, βT]
        linear_combination hs1 - hs2 - (pSpinOverlap σ τ - q c) * hs3
      rw [heq_split]
      linarith [(abs_le.mp ht1).2, (abs_le.mp ht2).1, (abs_le.mp hprod).1]
    have hnn := nestedExpect2_nonneg (N := N) (r := k) (c := c) hm (guerraKA K β q t)
      (guerraKF N K β h t x) (Φ₂ := fun σ τ ↦
        (ξK (pSpinOverlap σ τ) - ξK (q c) - ξ'K (q c) * (pSpinOverlap σ τ - q c)) +
          2 * (pSpinCovSeries βT 1 + pSpinCovDeriv βT 1))
      fun σ τ ↦ by linarith [hlow σ τ]
    rw [nestedExpect2_add hm, nestedExpect2_const hm] at hnn
    linarith
  have hint_le (c : Fin (k + 1)) :
      -(2 * (pSpinCovSeries βT 1 + pSpinCovDeriv βT 1)) ≤
        ∫ x : IdxK N K → ℝ, nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ ξK (pSpinOverlap σ τ) - ξK (q c) - ξ'K (q c) * (pSpinOverlap σ τ - q c))
          ∂μ := by
    have hi : Integrable (fun x ↦ nestedExpect2 N k c m (guerraKA K β q t)
        (guerraKF N K β h t x) (fun σ τ ↦ ξK (pSpinOverlap σ τ) - ξK (q c) -
          ξ'K (q c) * (pSpinOverlap σ τ - q c))) μ := by
      let M := pSpinCovSeries βK 1 + pSpinCovSeries βK 1 + 2 * pSpinCovDeriv βK 1
      have hM : 0 ≤ M := by
        have h1 := pSpinCovSeries_one_nonneg βK
        have h2 : 0 ≤ pSpinCovDeriv βK 1 := by
          rw [pSpinCovDeriv_def]; exact tsum_nonneg fun _ ↦ by positivity
        positivity
      refine hint_exp2 c _ hM fun σ τ ↦ ?_
      have hrabs := abs_pSpinOverlap_le_one σ τ
      have hqc_abs : |q c| ≤ 1 := abs_le.mpr
        ⟨by linarith [hq0 ▸ hq (Fin.zero_le c)], hq1 ▸ hq (Fin.le_last c)⟩
      have h1 := abs_pSpinCovSeries_le_one hβK hrabs
      have h2 := abs_pSpinCovSeries_le_one hβK hqc_abs
      have h3 := abs_pSpinCovDeriv_le_one hβK hqc_abs
      have h4 : |pSpinOverlap σ τ - q c| ≤ 2 := by linarith [abs_sub (pSpinOverlap σ τ) (q c)]
      have h0 : 0 ≤ pSpinCovDeriv βK 1 := by
        rw [pSpinCovDeriv_def]; exact tsum_nonneg fun _ ↦ by positivity
      calc |ξK (pSpinOverlap σ τ) - ξK (q c) - ξ'K (q c) * (pSpinOverlap σ τ - q c)|
          ≤ |ξK (pSpinOverlap σ τ)| + |ξK (q c)| + |ξ'K (q c)| * |pSpinOverlap σ τ - q c| := by
            have := abs_sub (ξK (pSpinOverlap σ τ) - ξK (q c))
              (ξ'K (q c) * (pSpinOverlap σ τ - q c))
            have := abs_sub (ξK (pSpinOverlap σ τ)) (ξK (q c))
            rw [abs_mul] at *; linarith
        _ ≤ pSpinCovSeries βK 1 + pSpinCovSeries βK 1 + pSpinCovDeriv βK 1 * 2 := by
            gcongr
        _ = M := by ring
    have hc : -(2 * (pSpinCovSeries βT 1 + pSpinCovDeriv βT 1)) =
        ∫ _ : IdxK N K → ℝ, -(2 * (pSpinCovSeries βT 1 + pSpinCovDeriv βT 1)) ∂μ := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hc]
    exact integral_mono (integrable_const _) hi (hpt_le c)
  have hsum_ge : -(2 * (pSpinCovSeries βT 1 + pSpinCovDeriv βT 1)) ≤
      ∑ c : Fin (k + 1), parisiDeltaM k m c *
        ∫ x : IdxK N K → ℝ, nestedExpect2 N k c m (guerraKA K β q t) (guerraKF N K β h t x)
          (fun σ τ ↦ ξK (pSpinOverlap σ τ) - ξK (q c) - ξ'K (q c) * (pSpinOverlap σ τ - q c))
          ∂μ := by
    have hle := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hint_le c)
        (parisiDeltaM_nonneg hm_mono (fun i ↦ ⟨(hm i).le, hm1 i⟩) c)
    simp_rw [← Finset.sum_mul, hsum_dm, one_mul] at hle
    exact hle
  linarith

private lemma canonFreeEnergyK_le_stepOpCascade_add {N K : ℕ} (hN : 1 ≤ N) {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (pSpinCovSeries β))
    (h : ℝ) {k : ℕ} (hk : 1 ≤ k) {m : Fin k → ℝ} (hm : ∀ i, 0 < m i)
    (hm_mono : Monotone m) (hm1 : ∀ i, m i ≤ 1)
    {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1) :
    canonFreeEnergyK N K β h ≤
      stepOpCascade k m (fun p ↦ pSpinCovDeriv (βTrunc K β) (q p.succ) -
        pSpinCovDeriv (βTrunc K β) (q p.castSucc)) h -
      (1 / 2 : ℝ) * ∑ i : Fin k, m i *
        (pSpinCovTheta (βTrunc K β) (q i.succ) - pSpinCovTheta (βTrunc K β) (q i.castSucc)) +
      (pSpinCovSeries (βTail K β) 1 + pSpinCovDeriv (βTail K β) 1) := by
  let μ : Measure (IdxK N K → ℝ) := canonMeasureK N K
  let C_tail : ℝ := pSpinCovSeries (βTail K β) 1 + pSpinCovDeriv (βTail K β) 1
  let Φ : ℝ → ℝ := fun t ↦
    (N : ℝ)⁻¹ * (∫ x : IdxK N K → ℝ,
      nestedParisi N k m (guerraKA K β q t) (guerraKF N K β h t x) ∂μ) -
      (1 - t) * (1 / 2 : ℝ) * ∑ i : Fin k, m i *
        (pSpinCovTheta (βTrunc K β) (q i.succ) - pSpinCovTheta (βTrunc K β) (q i.castSucc)) -
      t * C_tail
  have hcont : ContinuousOn Φ (Set.Icc 0 1) :=
    (((continuousOn_guerraKInt hβ h hm hq hq0 hq1).const_mul (N : ℝ)⁻¹).sub
      ((((continuous_const.sub continuous_id).mul continuous_const).mul
        continuous_const).continuousOn)).sub ((continuous_id.mul continuous_const).continuousOn)
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivAt Φ
        ((N : ℝ)⁻¹ * (∫ x : IdxK N K → ℝ,
          (nestedExpect N k m (guerraKA K β q t) (guerraKF N K β h t x) (guerraKF' N K β t x) +
            ∑ p : Fin k, guerraKA' K β q t p *
              zDerivTerm N k m (guerraKA K β q t) (guerraKF N K β h t x) p) ∂μ) +
          (1 / 2 : ℝ) * ∑ i : Fin k, m i *
            (pSpinCovTheta (βTrunc K β) (q i.succ) - pSpinCovTheta (βTrunc K β) (q i.castSucc)) -
          C_tail) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have h1 := (hasDerivAt_guerraKInt (N := N) (K := K) hβ h hm hq hq0 hq1 ht).const_mul (N : ℝ)⁻¹
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * (1 / 2 : ℝ) *
        ∑ i : Fin k, m i *
          (pSpinCovTheta (βTrunc K β) (q i.succ) - pSpinCovTheta (βTrunc K β) (q i.castSucc)))
        (-(1 / 2 : ℝ) * ∑ i : Fin k, m i *
          (pSpinCovTheta (βTrunc K β) (q i.succ) - pSpinCovTheta (βTrunc K β) (q i.castSucc)))
        t := by
      have hs := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (1 / 2 : ℝ)
      exact (hs.mul_const _).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ s * C_tail) C_tail t := by
      simpa using (hasDerivAt_id t).mul_const C_tail
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hanti : AntitoneOn Φ (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hderiv t ht).deriv]
        rw [interior_Icc] at ht
        linarith [guerraK_deriv_le (K := K) hN hβ hconv h hk hm hm_mono hm1 hq hq0 hq1 ht]
  have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hΦ1 : Φ 1 = canonFreeEnergyK N K β h - C_tail := by
    have ha1 : guerraKA K β q 1 = 0 := by ext p; simp [guerraKA]
    have hF1 : ∀ x, guerraKF N K β h 1 x = fun σ ↦
        canonHamiltonianK β σ x + h * ∑ i : Fin N, isingSpin (σ i) := fun x ↦ by
      ext σ; simp [guerraKF]; ring
    simp only [Φ, ha1, sub_self, zero_mul, sub_zero, one_mul]
    congr 1
    rw [canonFreeEnergyK_def]
    simp only [canonRandomFreeEnergyK_def, one_div, integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hF1 x, nestedParisi_zero_coupling hm, Finset.logSumExp_def]
    rfl
  have hΦ0 : Φ 0 = stepOpCascade k m (fun p ↦ pSpinCovDeriv (βTrunc K β) (q p.succ) -
      pSpinCovDeriv (βTrunc K β) (q p.castSucc)) h -
      (1 / 2 : ℝ) * ∑ i : Fin k, m i *
        (pSpinCovTheta (βTrunc K β) (q i.succ) - pSpinCovTheta (βTrunc K β) (q i.castSucc)) := by
    have ha0 : guerraKA K β q 0 = fun p ↦ Real.sqrt (pSpinCovDeriv (βTrunc K β) (q p.succ) -
        pSpinCovDeriv (βTrunc K β) (q p.castSucc)) := by ext p; simp [guerraKA]
    have hF0 : ∀ x, guerraKF N K β h 0 x = fun σ ↦ ∑ i : Fin N, h * isingSpin (σ i) := fun x ↦ by
      ext σ; simp [guerraKF, Finset.mul_sum]
    have hsep : ∀ x, nestedParisi N k m (guerraKA K β q 0) (guerraKF N K β h 0 x) =
        ∑ _i : Fin N, stepOpCascade k m (fun p ↦ pSpinCovDeriv (βTrunc K β) (q p.succ) -
          pSpinCovDeriv (βTrunc K β) (q p.castSucc)) h := fun x ↦ by
      rw [ha0, hF0 x]
      exact nestedParisi_stepOpCascade_separable hm _ _
    simp_rw [Φ, hsep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      integral_const, probReal_univ, one_smul, sub_zero, one_mul, zero_mul, sub_zero]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : N ≠ 0)), one_mul]
  rw [hΦ1, hΦ0] at hle
  linarith

end GuerraKInterpolation

section PartOneTheorem

theorem canonFreeEnergyK_le_parisiFunctional_add {N K : ℕ} (hN : 1 ≤ N) {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (pSpinCovSeries β))
    (h : ℝ) (ζ : ParisiMeasure) :
    canonFreeEnergyK N K β h ≤
      parisiFunctional (βTrunc K β) h ζ +
        (pSpinCovSeries (βTail K β) 1 + pSpinCovDeriv (βTail K β) 1) := by
  let βK := βTrunc K β
  let C_tail : ℝ := pSpinCovSeries (βTail K β) 1 + pSpinCovDeriv (βTail K β) 1
  have hdy_le (n : ℕ) : canonFreeEnergyK N K β h ≤
      parisiDyadicInit βK ζ n h -
        (1 / 2 : ℝ) * ∑ p : Fin (2 ^ n), parisiCDF ζ ((p : ℝ) / (2 : ℝ) ^ n) *
          (pSpinCovTheta βK (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovTheta βK ((p : ℝ) / (2 : ℝ) ^ n)) + C_tail := by
    let k := 2 ^ n
    have hk : 1 ≤ k := Nat.one_le_two_pow
    let q : Fin (k + 1) → ℝ := fun j ↦ (j : ℝ) / (2 : ℝ) ^ n
    have hq : Monotone q := fun a b hab ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hab) (by positivity)
    have hq0 : q 0 = 0 := by simp [q]
    have hq1 : q (Fin.last k) = 1 := by simp [q, k]
    let v : Fin k → ℝ := fun p ↦
      pSpinCovDeriv βK (q p.succ) - pSpinCovDeriv βK (q p.castSucc)
    have hv : ∀ p : Fin k, 0 ≤ v p := fun p ↦ sub_nonneg.mpr
      (pSpinCovDeriv_mono_nonneg (hβ.βTrunc K) (by simp only [q]; positivity)
        (hq (Fin.castSucc_le_succ p)) (by
          dsimp only [q]; rw [div_le_one (by positivity)]
          exact_mod_cast (Fin.isLt p)))
    let m0 : Fin k → ℝ := fun p ↦ parisiCDF ζ (q p.castSucc)
    have hm0_mono : Monotone m0 := fun a b hab ↦
      parisiCDF_mono ζ (hq (Fin.castSucc_le_castSucc_iff.mpr hab))
    have hm0_nn : ∀ p, 0 ≤ m0 p := fun p ↦ parisiCDF_nonneg ζ _
    have hm0_le : ∀ p, m0 p ≤ 1 := fun p ↦ parisiCDF_le_one ζ _
    let m_r : ℕ → Fin k → ℝ := fun r p ↦ max (m0 p) (1 / ((r : ℝ) + 2))
    have hle_r (r : ℕ) : canonFreeEnergyK N K β h ≤
        stepOpCascade k (m_r r) v h - (1 / 2 : ℝ) * ∑ p : Fin k, m_r r p *
          (pSpinCovTheta βK (q p.succ) - pSpinCovTheta βK (q p.castSucc)) + C_tail :=
      canonFreeEnergyK_le_stepOpCascade_add hN hβ hconv h hk
        (fun p ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _))
        (fun _ _ hij ↦ max_le_max (hm0_mono hij) le_rfl)
        (fun p ↦ max_le (hm0_le p) (div_le_one_of_le₀
          (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith) (by positivity)))
        hq hq0 hq1
    have hmr_lim (p : Fin k) : Tendsto (fun r : ℕ ↦ m_r r p) atTop (𝓝 (m0 p)) := by
      have h0 : Tendsto (fun r : ℕ ↦ (1 : ℝ) / ((r : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [m_r, max_eq_left (hm0_nn p)] using (tendsto_const_nhds (x := m0 p)).max h0
    have hcas_lim : Tendsto (fun r : ℕ ↦ stepOpCascade k (m_r r) v h) atTop
        (𝓝 (stepOpCascade k m0 v h)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let S : ℝ := 1 + ∑ p : Fin k, v p / 2
      have hS : 0 < S := by
        have hsum_nn : 0 ≤ ∑ p : Fin k, v p / 2 := Finset.sum_nonneg fun p _ ↦ by linarith [hv p]
        linarith
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_all.mpr fun p ↦
        eventually_atTop.mpr (Metric.tendsto_atTop.mp (hmr_lim p) (ε / S) (div_pos hε hS)))
      refine ⟨N₀, fun r hr ↦ ?_⟩
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hdiv1 : (1 : ℝ) / ((r : ℝ) + 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by linarith)
      have hbd := abs_stepOpCascade_m_sub_le k v
        (fun _ _ hij ↦ max_le_max (hm0_mono hij) le_rfl)
        (fun p ↦ le_trans (div_nonneg zero_le_one (by linarith)) (le_max_right _ _))
        (fun p ↦ max_le (hm0_le p) hdiv1)
        hm0_mono hm0_nn hm0_le hv h
      rw [Real.dist_eq]
      refine hbd.trans_lt ?_
      have hlt : ∑ p : Fin k, (v p / 2) * |m_r r p - m0 p| ≤
          ∑ p : Fin k, (v p / 2) * (ε / S) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq] using (hN₀ r hr p).le) (by linarith [hv p])
      rw [← Finset.sum_mul] at hlt
      have hltS : (∑ p : Fin k, v p / 2) * (ε / S) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hS]
        nlinarith [show ∑ p : Fin k, v p / 2 < S by dsimp only [S]; linarith]
      exact hlt.trans_lt hltS
    have hth_lim : Tendsto (fun r : ℕ ↦ ∑ p : Fin k, m_r r p *
        (pSpinCovTheta βK (q p.succ) - pSpinCovTheta βK (q p.castSucc))) atTop
        (𝓝 (∑ p : Fin k, m0 p *
          (pSpinCovTheta βK (q p.succ) - pSpinCovTheta βK (q p.castSucc)))) :=
      tendsto_finsetSum Finset.univ fun p _ ↦ (hmr_lim p).mul tendsto_const_nhds
    have hlim := ge_of_tendsto ((hcas_lim.sub (tendsto_const_nhds.mul hth_lim)).add
      tendsto_const_nhds) (Eventually.of_forall hle_r)
    have hm0_eq : m0 = fun p : Fin k ↦ parisiCDF ζ ((p : ℝ) / (2 : ℝ) ^ n) := by
      ext p; simp [m0, q]
    have hv_eq : v = fun p : Fin k ↦
        pSpinCovDeriv βK (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv βK ((p : ℝ) / (2 : ℝ) ^ n) := by
      ext p; simp [v, q]
    have hstep_eq : stepOpCascade k m0 v h = parisiDyadicInit βK ζ n h := by
      rw [hm0_eq, hv_eq]
      exact stepOpCascade_dyadicInit βK ζ n h
    have hth_eq : (∑ p : Fin k, m0 p *
        (pSpinCovTheta βK (q p.succ) - pSpinCovTheta βK (q p.castSucc))) =
        ∑ p : Fin (2 ^ n), parisiCDF ζ ((p : ℝ) / (2 : ℝ) ^ n) *
          (pSpinCovTheta βK (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovTheta βK ((p : ℝ) / (2 : ℝ) ^ n)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [m0, q]
    rwa [hstep_eq, hth_eq] at hlim
  have hinit_lim := tendsto_parisiDyadicInit (hβ.βTrunc K) ζ h
  have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ p : Fin (2 ^ n), parisiCDF ζ ((p : ℝ) / (2 : ℝ) ^ n) *
      (pSpinCovTheta βK (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovTheta βK ((p : ℝ) / (2 : ℝ) ^ n))) atTop
      (𝓝 (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv βK t * parisiCDF ζ t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp2 : Tendsto (fun n : ℕ ↦ pSpinCovSecondDeriv βK 1 / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hp2 ε hε
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hbd := abs_integral_parisiCDF_sub_dyadicSum_le (hβ.βTrunc K) ζ n
    have hlt := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (pSpinCovSecondDeriv_nonneg (β := βK) zero_le_one) (by positivity))] at hlt
    rw [Real.dist_eq, abs_sub_comm]
    exact hbd.trans_lt hlt
  have hfun_lim : Tendsto (fun n : ℕ ↦ parisiDyadicInit βK ζ n h -
      (1 / 2 : ℝ) * ∑ p : Fin (2 ^ n), parisiCDF ζ ((p : ℝ) / (2 : ℝ) ^ n) *
        (pSpinCovTheta βK (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovTheta βK ((p : ℝ) / (2 : ℝ) ^ n)) + C_tail) atTop
      (𝓝 (parisiFunctional βK h ζ + C_tail)) := by
    rw [parisiFunctional_def]
    exact (hinit_lim.sub (tendsto_const_nhds.mul hsum_lim)).add tendsto_const_nhds
  exact ge_of_tendsto hfun_lim (Eventually.of_forall hdy_le)

private lemma integrable_log_pSpinPartition_aux {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    Integrable (fun ω ↦ Real.log (pSpinPartition β g h ω)) P := by
  have := hdis.1
  have haeZ : AEMeasurable (pSpinPartition β g h) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
      Real.measurable_exp.comp_aemeasurable
        ((hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable.add_const _)
  have hintτ : ∀ τ : Fin N → Bool, Integrable (pSpinHamiltonian β g τ) P := fun τ ↦ by
    have hl := hasLaw_pSpinHamiltonian hβ hdis τ
    have hm := memLp_id_gaussianReal 2 (μ := 0) (v := ((N : ℝ) * pSpinCovSeries β 1).toNNReal)
    rw [← hl.map_eq] at hm
    exact (hm.comp_of_map hl.aemeasurable).integrable one_le_two
  have hdom : Integrable (fun ω ↦ (N : ℝ) * Real.log 2 + |h| * (N : ℝ) +
      ∑ τ : Fin N → Bool, |pSpinHamiltonian β g τ ω|) P :=
    (integrable_const _).add <| integrable_finsetSum Finset.univ fun τ _ ↦ (hintτ τ).norm
  refine hdom.mono' (Real.measurable_log.comp_aemeasurable haeZ).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hmag : ∀ σ : Fin N → Bool,
      |h * ∑ i : Fin N, isingSpin (σ i)| ≤ |h| * (N : ℝ) := fun σ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])) (abs_nonneg _)
  have hHle : ∀ σ : Fin N → Bool,
      |pSpinHamiltonian β g σ ω| ≤
        ∑ τ : Fin N → Bool, |pSpinHamiltonian β g τ ω| := fun σ ↦
    Finset.single_le_sum (f := fun τ ↦ |pSpinHamiltonian β g τ ω|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
  refine ⟨?_, ?_⟩
  · let σ₀ : Fin N → Bool := fun _ ↦ true
    have hlow : pSpinHamiltonian β g σ₀ ω + h * ∑ i : Fin N, isingSpin (σ₀ i) ≤
        Real.log (pSpinPartition β g h ω) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (f := fun σ ↦ Real.exp (pSpinHamiltonian β g σ ω +
          h * ∑ i : Fin N, isingSpin (σ i)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)))
    have hlog2 : 0 ≤ (N : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg one_le_two)
    linarith [neg_abs_le (pSpinHamiltonian β g σ₀ ω),
      neg_abs_le (h * ∑ i : Fin N, isingSpin (σ₀ i)), hmag σ₀, hHle σ₀]
  · have hupZ : pSpinPartition β g h ω ≤
        (2 : ℝ) ^ N * Real.exp (|h| * (N : ℝ) + ∑ τ, |pSpinHamiltonian β g τ ω|) := by
      refine (Finset.sum_le_sum (g := fun _ ↦
        Real.exp (|h| * (N : ℝ) + ∑ τ, |pSpinHamiltonian β g τ ω|)) fun σ _ ↦
        Real.exp_le_exp.mpr ?_).trans_eq ?_
      · linarith [le_abs_self (pSpinHamiltonian β g σ ω),
          le_abs_self (h * ∑ i : Fin N, isingSpin (σ i)), hmag σ, hHle σ]
      · simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
    have hup := (Real.log_le_log (pSpinPartition_pos β g h ω) hupZ).trans_eq
      ((Real.log_mul (by positivity) (Real.exp_pos _).ne').trans
        (by rw [Real.log_pow, Real.log_exp]))
    linarith

/-- **Part 1 of `mixed_pSpin_parisi_formula`**: Guerra's finite-volume RSB upper bound whenever
`pSpinCovSeries β` is convex on `[-1, 1]`. -/
theorem pSpinFreeEnergy_le_parisiFunctional_of_convexOn {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ)
    (hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (pSpinCovSeries β))
    {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (g : PSpinCouplingIndex N → Ω → ℝ) (hdis : IsStandardGaussianDisorder P g)
    (ζ : ParisiMeasure) :
    pSpinFreeEnergy P β g h ≤ parisiFunctional β h ζ := by
  have := hdis.1
  have hle_K : ∀ᶠ K : ℕ in atTop, pSpinFreeEnergy P β g h ≤
      parisiFunctional β h ζ +
        (2 * Real.sqrt (pSpinCovSeries (βTail K β) 1 * Real.log 2) +
          (2 * pSpinCovDeriv (βTail K β) 1 + (1 / 2) * pSpinCovTheta (βTail K β) 1) +
          (pSpinCovSeries (βTail K β) 1 + pSpinCovDeriv (βTail K β) 1)) := by
    filter_upwards [(tendsto_pSpinCovDeriv_βTail_one hβ).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with K hsmall
    have hfe_diff : |pSpinFreeEnergy P β g h - canonFreeEnergyK N K β h| ≤
        2 * Real.sqrt (pSpinCovSeries (βTail K β) 1 * Real.log 2) := by
      have hi1 : Integrable (pSpinRandomFreeEnergy β g h) P :=
        (integrable_log_pSpinPartition_aux hβ hdis h).const_mul _
      have hi2 : Integrable (pSpinRandomFreeEnergy (βTrunc K β) g h) P :=
        (integrable_log_pSpinPartition_aux (hβ.βTrunc K) hdis h).const_mul _
      rw [← pSpinFreeEnergy_βTrunc_eq_canon (P := P) β hdis h,
        ← integral_pSpinRandomFreeEnergy P β g h,
        ← integral_pSpinRandomFreeEnergy P (βTrunc K β) g h,
        ← integral_sub hi1 hi2]
      have hint_abs := integral_abs_pSpinRandomFreeEnergy_sub_βTrunc_le' (K := K) hN hβ hdis h
      exact (abs_integral_le_integral_abs).trans (by
        simpa [Real.norm_eq_abs] using (integral_mono (hi1.sub hi2).abs
          (hi1.sub hi2).abs fun _ ↦ le_rfl).trans hint_abs)
    have hpf_diff := abs_parisiFunctional_βTrunc_sub_le hβ h ζ K hsmall
    have hcan := canonFreeEnergyK_le_parisiFunctional_add hN hβ hconv h ζ (K := K)
    linarith [(abs_le.mp hfe_diff).2, (abs_le.mp hpf_diff).1]
  have htheta : Tendsto (fun K : ℕ ↦ pSpinCovTheta (βTail K β) 1) atTop (𝓝 0) := by
    have heq : (fun K : ℕ ↦ pSpinCovTheta (βTail K β) 1) =
        fun K ↦ pSpinCovDeriv (βTail K β) 1 - pSpinCovSeries (βTail K β) 1 := by
      ext K; simp [pSpinCovTheta_def]
    rw [heq]
    simpa [sub_self] using (tendsto_pSpinCovDeriv_βTail_one hβ).sub
      (tendsto_pSpinCovSeries_βTail_one hβ)
  have hlim_err : Tendsto (fun K : ℕ ↦
      2 * Real.sqrt (pSpinCovSeries (βTail K β) 1 * Real.log 2) +
        (2 * pSpinCovDeriv (βTail K β) 1 + (1 / 2) * pSpinCovTheta (βTail K β) 1) +
        (pSpinCovSeries (βTail K β) 1 + pSpinCovDeriv (βTail K β) 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦
        2 * Real.sqrt (pSpinCovSeries (βTail K β) 1 * Real.log 2)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero, mul_zero] using
        ((tendsto_pSpinCovSeries_βTail_one hβ).mul_const (Real.log 2)).sqrt.const_mul 2
    have h2 : Tendsto (fun K : ℕ ↦
        2 * pSpinCovDeriv (βTail K β) 1 + (1 / 2 : ℝ) * pSpinCovTheta (βTail K β) 1)
        atTop (𝓝 0) := by
      simpa [one_div] using ((tendsto_pSpinCovDeriv_βTail_one hβ).const_mul 2).add
        (htheta.const_mul (1 / 2 : ℝ))
    have h3 : Tendsto (fun K : ℕ ↦
        pSpinCovSeries (βTail K β) 1 + pSpinCovDeriv (βTail K β) 1) atTop (𝓝 0) := by
      simpa using (tendsto_pSpinCovSeries_βTail_one hβ).add (tendsto_pSpinCovDeriv_βTail_one hβ)
    simpa using (h1.add h2).add h3
  exact ge_of_tendsto (by simpa using tendsto_const_nhds.add hlim_err) hle_K

end PartOneTheorem

end ProbabilityTheory
