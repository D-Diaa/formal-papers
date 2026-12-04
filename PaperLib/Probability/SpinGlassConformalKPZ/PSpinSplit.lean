module

public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinModel
public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinMatrix
public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedSplit

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Truncated Mixed $p$-Spin Cavity Splitting and Overlap Bridge

Splits the quenched log-partition increment `log Z_{N,m+1} - log Z_{N,m}` for truncated mixed
$p$-spin models via Gaussian comparison, compares finite-volume cavity `Z` and `Y` fields to
`N`-spin limiting fields, and applies `abs_integral_pspinCavityPolyMap_sub_cavity_le` to bound
expected `pspinCavityPolyMap` under `pspinExtOverlapLawAt`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace Polynomial

namespace ProbabilityTheory

section EffTempAndCanonBounds

/-- Effective base inverse-temperature profile for cavity splitting at volume `M` to `M + 1`. -/
noncomputable def pspinBaseEffTemp (M : ℕ) (β : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p < 2 then β p else β p * Real.sqrt (((M : ℝ) / ((M : ℝ) + 1)) ^ (p - 1))

lemma pspinBaseEffTemp_def (M : ℕ) (β : ℕ → ℝ) (p : ℕ) :
    pspinBaseEffTemp M β p =
      if p < 2 then β p else β p * Real.sqrt (((M : ℝ) / ((M : ℝ) + 1)) ^ (p - 1)) := rfl

lemma pspinBaseEffTemp_sq (M : ℕ) (β : ℕ → ℝ) (k : ℕ) :
    (pspinBaseEffTemp M β (k + 2)) ^ 2 =
      (β (k + 2)) ^ 2 * ((M : ℝ) / ((M : ℝ) + 1)) ^ (k + 1) := by
  have hk : ¬ k + 2 < 2 := by omega
  have hbase : 0 ≤ ((M : ℝ) / ((M : ℝ) + 1)) ^ (k + 1) := by positivity
  rw [pspinBaseEffTemp_def]
  simp only [hk, ↓reduceIte]
  rw [show k + 2 - 1 = k + 1 by omega, mul_pow, Real.sq_sqrt hbase]

lemma pSpinCovSeries_pspinBaseEffTemp_le (M K : ℕ) (β : ℕ → ℝ) :
    pSpinCovSeries (βTrunc K (pspinBaseEffTemp M β)) 1 ≤ pSpinCovSeries (βTrunc K β) 1 := by
  rw [pSpinCovSeries_one, pSpinCovSeries_one]
  have hzero1 : ∀ k ∉ Finset.range K,
      (βTrunc K (pspinBaseEffTemp M β) (k + 2)) ^ 2 = 0 := fun k hk ↦ by
    have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']
  have hzero2 : ∀ k ∉ Finset.range K, (βTrunc K β (k + 2)) ^ 2 = 0 := fun k hk ↦ by
    have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
    simp [βTrunc_def, hk']
  rw [tsum_eq_sum hzero1, tsum_eq_sum hzero2]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' : k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
  simp only [βTrunc_def, hk', ↓reduceIte, pspinBaseEffTemp_sq]
  have hc_le : ((M : ℝ) / ((M : ℝ) + 1)) ^ (k + 1) ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    exact (div_le_one (by positivity)).mpr (by linarith)
  exact mul_le_of_le_one_right (sq_nonneg _) hc_le

lemma abs_integral_log_canonPartitionK_succ_sub_le (M K : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    |(∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (M + 1) K) -
      (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK M K)| ≤
      Real.log (2 * Real.cosh h) +
        (2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1) := by
  have hlog_cosh_nn : 0 ≤ Real.log (2 * Real.cosh h) :=
    Real.log_nonneg (by linarith [Real.one_le_cosh h])
  have hcov_diff_nn :
      0 ≤ 2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1 := by
    have h1 : 0 ≤ pSpinCovDeriv (βTrunc K β) 1 := by
      rw [pSpinCovDeriv_def]; exact tsum_nonneg fun k ↦ by positivity
    linarith [pSpinCovSeries_one_nonneg (βTrunc K β)]
  have hderiv_sum :
      (∑ k : Fin K, ((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2) =
        pSpinCovDeriv (βTrunc K β) 1 := by
    rw [pSpinCovDeriv_def]
    have hzero : ∀ k ∉ Finset.range K,
        ((k + 2 : ℕ) : ℝ) * (βTrunc K β (k + 2)) ^ 2 * (1 : ℝ) ^ (k + 1) = 0 := fun k hk ↦ by
      have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
      simp [βTrunc_def, hk']
    rw [tsum_eq_sum hzero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk' : k.1 + 2 < K + 2 := by omega
    simp [βTrunc_def, hk']
  have hser_sum :
      (∑ k : Fin K, (β (k.1 + 2)) ^ 2) = pSpinCovSeries (βTrunc K β) 1 := by
    rw [pSpinCovSeries_one]
    have hzero : ∀ k ∉ Finset.range K, (βTrunc K β (k + 2)) ^ 2 = 0 := fun k hk ↦ by
      have hk' : ¬ k + 2 < K + 2 := by rw [Finset.mem_range] at hk; omega
      simp [βTrunc_def, hk']
    rw [tsum_eq_sum hzero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk' : k.1 + 2 < K + 2 := by omega
    simp [βTrunc_def, hk']
  let S := (Fin M → Bool) × Bool
  let b0 (p : S) : ℝ := h * ∑ i : Fin M, isingSpin (p.1 i) + h * isingSpin p.2
  let A1 (p : S) (q : IdxK (M + 1) K) : ℝ :=
    coeffK (M + 1) K β (Fin.snoc (α := fun _ ↦ Bool) p.1 p.2) q
  let A2 (p : S) (q : IdxK M K) : ℝ := coeffK M K β p.1 q
  let X1 (x : IdxK (M + 1) K → ℝ) (p : S) : ℝ := ∑ q, A1 p q * x q
  let X2 (x : IdxK M K → ℝ) (p : S) : ℝ := ∑ q, A2 p q * x q
  have hX1_eq (x : IdxK (M + 1) K → ℝ) (p : S) :
      X1 x p = canonHamiltonianK β (Fin.snoc p.1 p.2) x := by
    simp only [X1, A1, canonHamiltonianK_def]
  have hX2_eq (x : IdxK M K → ℝ) (p : S) :
      X2 x p = canonHamiltonianK β p.1 x := by
    simp only [X2, A2, canonHamiltonianK_def]
  have hZ1 (x : IdxK (M + 1) K → ℝ) :
      Real.log (canonPartitionK β h x) = Real.log (∑ p : S, Real.exp (b0 p + X1 x p)) := by
    congr 1
    rw [canonPartitionK_def, ← (snocEquiv M).sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [snocEquiv_apply, hX1_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_add]
    congr 1; dsimp only [b0]; ring
  have hZ2 (x : IdxK M K → ℝ) :
      Real.log (2 * Real.cosh h) + Real.log (canonPartitionK β h x) =
        Real.log (∑ p : S, Real.exp (b0 p + X2 x p)) := by
    have hsum : ∑ p : S, Real.exp (b0 p + X2 x p) =
        (2 * Real.cosh h) * canonPartitionK β h x := by
      rw [Fintype.sum_prod_type, canonPartitionK_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hexp (b : Bool) :
          Real.exp (b0 (τ, b) + X2 x (τ, b)) =
            Real.exp (canonHamiltonianK β τ x + h * ∑ i : Fin M, isingSpin (τ i)) *
              Real.exp (h * isingSpin b) := by
        rw [← Real.exp_add, hX2_eq x (τ, b)]; congr 1; dsimp only [b0]; ring
      simp_rw [hexp, ← Finset.mul_sum, Fintype.sum_bool, isingSpin_true, isingSpin_false,
        mul_one, mul_neg, mul_one, Real.cosh_eq]
      ring
    rw [hsum, Real.log_mul (by positivity) (canonPartitionK_pos β h x).ne']
  have hcov1 (p₁ p₂ : S) :
      cov[fun x ↦ X1 x p₁, fun x ↦ X1 x p₂; canonMeasureK (M + 1) K] =
        ∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((M : ℝ) + 1) *
          (siteOverlap Finset.univ (isingSpin ∘ Fin.snoc p₁.1 p₁.2)
            (isingSpin ∘ Fin.snoc p₂.1 p₂.2)) ^ (k.1 + 2) := by
    rw [canonMeasureK_def, cov_linComb_pi A1 p₁ p₂]
    simp_rw [A1, coeffK_def, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hprod_eq (α : Fin (k.1 + 2) → Fin (M + 1)) :
        (β (k.1 + 2) / ((M + 1 : ℕ) : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2) *
          ∏ r : Fin (k.1 + 2), isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₁.1 p₁.2 (α r))) *
        (β (k.1 + 2) / ((M + 1 : ℕ) : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2) *
          ∏ r : Fin (k.1 + 2), isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₂.1 p₂.2 (α r))) =
          ((β (k.1 + 2)) ^ 2 / ((M + 1 : ℕ) : ℝ) ^ (k.1 + 1)) *
            ∏ r : Fin (k.1 + 2),
              isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₁.1 p₁.2 (α r)) *
                isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₂.1 p₂.2 (α r)) := by
      have hr : (((M + 1 : ℕ) : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 =
          ((M + 1 : ℕ) : ℝ) ^ (k.1 + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm1pos.le, Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      calc _ = (β (k.1 + 2)) ^ 2 / (((M + 1 : ℕ) : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 *
              ((∏ r : Fin (k.1 + 2), isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₁.1 p₁.2 (α r))) *
                (∏ r : Fin (k.1 + 2),
                  isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₂.1 p₂.2 (α r)))) := by ring
        _ = _ := by rw [hr, ← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl fun α _ ↦ hprod_eq α, ← Finset.mul_sum,
      ← Fintype.sum_pow (f := fun i ↦
        isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₁.1 p₁.2 i) *
          isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₂.1 p₂.2 i)),
      siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply, mul_pow, inv_pow]
    have hne : ((M + 1 : ℕ) : ℝ) ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ hm1pos.ne'
    push_cast
    field_simp [hm1pos.ne', hne]
    ring
  have hcov2 (p₁ p₂ : S) :
      cov[fun x ↦ X2 x p₁, fun x ↦ X2 x p₂; canonMeasureK M K] =
        ∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (M : ℝ) *
          (siteOverlap Finset.univ (isingSpin ∘ p₁.1) (isingSpin ∘ p₂.1)) ^ (k.1 + 2) := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [X2, A2, coeffK_def]
    · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      rw [canonMeasureK_def, cov_linComb_pi A2 p₁ p₂]
      simp_rw [A2, coeffK_def, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hprod_eq (α : Fin (k.1 + 2) → Fin M) :
          (β (k.1 + 2) / (M : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2) *
            ∏ r : Fin (k.1 + 2), isingSpin (p₁.1 (α r))) *
          (β (k.1 + 2) / (M : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2) *
            ∏ r : Fin (k.1 + 2), isingSpin (p₂.1 (α r))) =
            ((β (k.1 + 2)) ^ 2 / (M : ℝ) ^ (k.1 + 1)) *
              ∏ r : Fin (k.1 + 2), isingSpin (p₁.1 (α r)) * isingSpin (p₂.1 (α r)) := by
        have hr : ((M : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 = (M : ℝ) ^ (k.1 + 1) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hMpos.le, Nat.cast_ofNat,
            div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
        calc _ = (β (k.1 + 2)) ^ 2 / ((M : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 *
                ((∏ r : Fin (k.1 + 2), isingSpin (p₁.1 (α r))) *
                  (∏ r : Fin (k.1 + 2), isingSpin (p₂.1 (α r)))) := by ring
          _ = _ := by rw [hr, ← Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl fun α _ ↦ hprod_eq α, ← Finset.mul_sum,
        ← Fintype.sum_pow (f := fun i ↦ isingSpin (p₁.1 i) * isingSpin (p₂.1 i)),
        siteOverlap_def, Finset.card_univ, Fintype.card_fin]
      simp only [Function.comp_apply, mul_pow, inv_pow]
      have hpow : (M : ℝ) ^ (k.1 + 2) = (M : ℝ) * (M : ℝ) ^ (k.1 + 1) := by ring
      rw [hpow, mul_inv]
      have hne : (M : ℝ) ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ hMpos.ne'
      field_simp [hMpos.ne', hne]
  have hΔ (p₁ p₂ : S) :
      |cov[fun x ↦ X1 x p₁, fun x ↦ X1 x p₂; canonMeasureK (M + 1) K] -
        cov[fun x ↦ X2 x p₁, fun x ↦ X2 x p₂; canonMeasureK M K]| ≤
        2 * pSpinCovDeriv (βTrunc K β) 1 + pSpinCovSeries (βTrunc K β) 1 := by
    rw [hcov1 p₁ p₂, hcov2 p₁ p₂, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← hderiv_sum, ← hser_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    set R1 : ℝ := siteOverlap Finset.univ
      (isingSpin ∘ Fin.snoc p₁.1 p₁.2) (isingSpin ∘ Fin.snoc p₂.1 p₂.2)
    set R2 : ℝ := siteOverlap Finset.univ (isingSpin ∘ p₁.1) (isingSpin ∘ p₂.1)
    have hR1 : |R1| ≤ 1 := abs_le.mpr (siteOverlap_ising_mem_Icc _ _)
    have hR2 : |R2| ≤ 1 := abs_le.mpr (siteOverlap_ising_mem_Icc _ _)
    have hid :
        (β (k.1 + 2)) ^ 2 * ((M : ℝ) + 1) * R1 ^ (k.1 + 2) -
          (β (k.1 + 2)) ^ 2 * (M : ℝ) * R2 ^ (k.1 + 2) =
          (β (k.1 + 2)) ^ 2 * (((M : ℝ) + 1) * R1 ^ (k.1 + 2) - (M : ℝ) * R2 ^ (k.1 + 2)) := by
      ring
    rw [hid, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hterm_le : |((M : ℝ) + 1) * R1 ^ (k.1 + 2) - (M : ℝ) * R2 ^ (k.1 + 2)| ≤
        2 * ((k.1 + 2 : ℕ) : ℝ) + 1 := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, sub_zero, abs_pow]
        have h1 : |R1| ^ (k.1 + 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) hR1
        linarith [Nat.cast_nonneg (α := ℝ) (k.1 + 2)]
      · have hsplit :
            ((M : ℝ) + 1) * R1 ^ (k.1 + 2) - (M : ℝ) * R2 ^ (k.1 + 2) =
              R1 ^ (k.1 + 2) + (M : ℝ) * (R1 ^ (k.1 + 2) - R2 ^ (k.1 + 2)) := by ring
        have hR_diff : |R1 - R2| ≤ 2 / ((M : ℝ) + 1) := by
          have hR1_eq : R1 = (((M : ℝ) * R2 + isingSpin p₁.2 * isingSpin p₂.2) /
              ((M : ℝ) + 1)) := by
            dsimp only [R1, R2]
            rw [siteOverlap_def, siteOverlap_def, Finset.card_univ, Finset.card_univ,
              Fintype.card_fin, Fintype.card_fin]
            simp only [Function.comp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
              Fin.snoc_last]
            have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
            push_cast
            field_simp [hMne]
          have hsub : R1 - R2 =
              (isingSpin p₁.2 * isingSpin p₂.2 - R2) / ((M : ℝ) + 1) := by
            rw [hR1_eq]; field_simp; ring
          rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have he : |isingSpin p₁.2 * isingSpin p₂.2| = 1 := by simp [abs_mul, abs_isingSpin]
          exact (abs_sub _ _).trans (by linarith)
        have hpow_diff : |R1 ^ (k.1 + 2) - R2 ^ (k.1 + 2)| ≤
            ((k.1 + 2 : ℕ) : ℝ) * |R1 - R2| := by
          have hfactor : R1 ^ (k.1 + 2) - R2 ^ (k.1 + 2) =
              (R1 - R2) * ∑ j ∈ Finset.range (k.1 + 2), R1 ^ j * R2 ^ (k.1 + 2 - 1 - j) := by
            rw [mul_comm, geom_sum₂_mul]
          rw [hfactor, abs_mul]
          have hgs : |∑ j ∈ Finset.range (k.1 + 2), R1 ^ j * R2 ^ (k.1 + 2 - 1 - j)| ≤
              ((k.1 + 2 : ℕ) : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ j ∈ Finset.range (k.1 + 2), |R1 ^ j * R2 ^ (k.1 + 2 - 1 - j)|
                ≤ ∑ _j ∈ Finset.range (k.1 + 2), (1 : ℝ) := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  rw [abs_mul, abs_pow, abs_pow]
                  calc |R1| ^ j * |R2| ^ (k.1 + 2 - 1 - j)
                      ≤ 1 * 1 := by
                        gcongr
                        · exact pow_le_one₀ (abs_nonneg _) hR1
                        · exact pow_le_one₀ (abs_nonneg _) hR2
                    _ = 1 := mul_one 1
              _ = ((k.1 + 2 : ℕ) : ℝ) := by simp
          calc |R1 - R2| * |∑ j ∈ Finset.range (k.1 + 2), R1 ^ j * R2 ^ (k.1 + 2 - 1 - j)|
              ≤ |R1 - R2| * ((k.1 + 2 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hgs (abs_nonneg _)
            _ = ((k.1 + 2 : ℕ) : ℝ) * |R1 - R2| := mul_comm _ _
        have hM_mul : (M : ℝ) * |R1 ^ (k.1 + 2) - R2 ^ (k.1 + 2)| ≤
            2 * ((k.1 + 2 : ℕ) : ℝ) := by
          calc (M : ℝ) * |R1 ^ (k.1 + 2) - R2 ^ (k.1 + 2)|
              ≤ (M : ℝ) * (((k.1 + 2 : ℕ) : ℝ) * (2 / ((M : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left
                  (hpow_diff.trans (mul_le_mul_of_nonneg_left hR_diff (by positivity)))
                  (Nat.cast_nonneg _)
            _ = 2 * ((k.1 + 2 : ℕ) : ℝ) * ((M : ℝ) / ((M : ℝ) + 1)) := by ring
            _ ≤ 2 * ((k.1 + 2 : ℕ) : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
                  (by positivity)
            _ = 2 * ((k.1 + 2 : ℕ) : ℝ) := mul_one _
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        rw [abs_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg M : 0 ≤ (M : ℝ))]
        have hR1_pow : |R1| ^ (k.1 + 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) hR1
        linarith
    calc (β (k.1 + 2)) ^ 2 * |((M : ℝ) + 1) * R1 ^ (k.1 + 2) - (M : ℝ) * R2 ^ (k.1 + 2)|
        ≤ (β (k.1 + 2)) ^ 2 * (2 * ((k.1 + 2 : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hterm_le (sq_nonneg _)
      _ = 2 * (((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2) + (β (k.1 + 2)) ^ 2 := by ring
  have hcomp := abs_integral_logSumExp_sub_le b0
    (hasGaussianLaw_linComb_pi A1) (integral_linComb_pi A1)
    (hasGaussianLaw_linComb_pi A2) (integral_linComb_pi A2) hΔ
  have hI1 :
      (∫ x, Real.log (∑ p : S, Real.exp (b0 p + X1 x p)) ∂canonMeasureK (M + 1) K) =
        ∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (M + 1) K :=
    integral_congr_ae (.of_forall fun x ↦ (hZ1 x).symm)
  have hI2 :
      (∫ x, Real.log (∑ p : S, Real.exp (b0 p + X2 x p)) ∂canonMeasureK M K) =
        ∫ x, (Real.log (2 * Real.cosh h) + Real.log (canonPartitionK β h x))
          ∂canonMeasureK M K :=
    integral_congr_ae (.of_forall fun x ↦ (hZ2 x).symm)
  change |(∫ x, Real.log (∑ p : S, Real.exp (b0 p + X1 x p)) ∂canonMeasureK (M + 1) K) -
      (∫ x, Real.log (∑ p : S, Real.exp (b0 p + X2 x p)) ∂canonMeasureK M K)| ≤ _ at hcomp
  rw [hI1, hI2] at hcomp
  have hint_logM :
      Integrable (fun x : IdxK M K → ℝ ↦ Real.log (canonPartitionK β h x))
        (canonMeasureK M K) := by
    let bM (τ : Fin M → Bool) : ℝ := h * ∑ i : Fin M, isingSpin (τ i)
    let AM (τ : Fin M → Bool) (q : IdxK M K) : ℝ := coeffK M K β τ q
    have heq : (fun x : IdxK M K → ℝ ↦ Real.log (canonPartitionK β h x)) =
        fun x ↦ Real.log (∑ τ : Fin M → Bool, Real.exp (bM τ + ∑ q, AM τ q * x q)) := by
      ext x
      dsimp only [bM, AM]
      simp_rw [canonPartitionK_def, canonHamiltonianK_def, add_comm]
    rw [heq, canonMeasureK_def]
    exact integrable_log_sum_exp_of_hasGaussianLaw bM (hasGaussianLaw_linComb_pi AM)
  have hshift :
      (∫ x, (Real.log (2 * Real.cosh h) + Real.log (canonPartitionK β h x))
        ∂canonMeasureK M K) =
        Real.log (2 * Real.cosh h) +
          ∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK M K := by
    rw [integral_add (integrable_const _) hint_logM, integral_const, probReal_univ, one_smul]
  rw [hshift] at hcomp
  have htri :
      |(∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (M + 1) K) -
        (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK M K)| ≤
        |(∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (M + 1) K) -
          (Real.log (2 * Real.cosh h) +
            ∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK M K)| +
        |Real.log (2 * Real.cosh h)| := by
    have hid :
        (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (M + 1) K) -
          (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK M K) =
        ((∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (M + 1) K) -
          (Real.log (2 * Real.cosh h) +
            ∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK M K)) +
          Real.log (2 * Real.cosh h) := by ring
    rw [hid]
    exact abs_add_le _ _
  rw [abs_of_nonneg hlog_cosh_nn] at htri
  linarith

lemma abs_integral_log_pspinExtPartition_sub_canon_le {N : ℕ} (hN : 1 ≤ N) (m K : ℕ)
    (β : ℕ → ℝ) (h : ℝ) (u : Fin N → ℝ) (hu : ∀ i, |u i| ≤ 3) :
    |(∫ q, Real.log (pspinExtPartition N m K β (fun _ : Unit ↦ (1 : ℝ))
          (fun σ _ ↦ h * ∑ i : Fin (N + m), isingSpin (σ i)) (pertScale N) u q.1 q.2)
        ∂pspinExtXZMeasure N m K) -
      (∫ x, Real.log (canonPartitionK β h x) ∂canonMeasureK (N + m) K)| ≤
      3 * (pertScale N) ^ 2 := by
  let S := Fin (N + m) → Bool
  let b0 (σ : S) : ℝ := h * ∑ i : Fin (N + m), isingSpin (σ i)
  let A_can (σ : S) (p : IdxK (N + m) K) : ℝ := coeffK (N + m) K β σ p
  let A_pert (σ : S) (idx : PertSpinIdx N N) : ℝ :=
    pertScale N * pertWeight idx.1.1 * u idx.1 *
      (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
      ∏ j : Fin (idx.1.1 + 1), isingSpin (pertExtSpinRestr σ (idx.2 j))
  have hX_can_gauss : HasGaussianLaw (fun x σ ↦ ∑ p, A_can σ p * x p)
      (canonMeasureK (N + m) K) := hasGaussianLaw_linComb_pi A_can
  have hX_can_mean (σ : S) : ∫ x, (∑ p, A_can σ p * x p) ∂canonMeasureK (N + m) K = 0 :=
    integral_linComb_pi A_can σ
  have hX_pert_gauss : HasGaussianLaw (fun z σ ↦ ∑ idx, A_pert σ idx * z idx)
      (pertCouplingMeasure N N) := by
    rw [pertCouplingMeasure_def]; exact hasGaussianLaw_linComb_pi A_pert
  have hX_pert_mean (σ : S) :
      ∫ z, (∑ idx, A_pert σ idx * z idx) ∂pertCouplingMeasure N N = 0 := by
    rw [pertCouplingMeasure_def]; exact integral_linComb_pi A_pert σ
  have hsum_gauss := hasGaussianLaw_prod_add hX_can_gauss hX_pert_gauss
  have hsum_mean (σ : S) :
      ∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
        ((∑ p, A_can σ p * q.1 p) + (∑ idx, A_pert σ idx * q.2 idx))
        ∂pspinExtXZMeasure N m K = 0 :=
    integral_prod_add_eq_zero hX_can_gauss hX_can_mean hX_pert_gauss hX_pert_mean σ
  have hcov_diff (σ₁ σ₂ : S) :
      |cov[fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
            (∑ p, A_can σ₁ p * q.1 p) + (∑ idx, A_pert σ₁ idx * q.2 idx),
          fun q ↦ (∑ p, A_can σ₂ p * q.1 p) + (∑ idx, A_pert σ₂ idx * q.2 idx);
          pspinExtXZMeasure N m K] -
        cov[fun x ↦ ∑ p, A_can σ₁ p * x p, fun x ↦ ∑ p, A_can σ₂ p * x p;
          canonMeasureK (N + m) K]| ≤ 3 * (pertScale N) ^ 2 := by
    rw [pspinExtXZMeasure_def, cov_prod_add hX_can_gauss hX_pert_gauss, add_sub_cancel_left]
    rw [pertCouplingMeasure_def, cov_linComb_pi A_pert σ₁ σ₂]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fintype.sum_sigma]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hterm (p : Fin N) (α : Fin (p.1 + 1) → Fin N) :
        |A_pert σ₁ ⟨p, α⟩ * A_pert σ₂ ⟨p, α⟩| ≤
          pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 * ((N : ℝ) ^ (p.1 + 1))⁻¹ := by
      have hsc_nn : 0 ≤ pertScale N * pertWeight p.1 * 3 * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ :=
        mul_nonneg (mul_nonneg (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1))
          (by norm_num)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have habs (σ : S) : |A_pert σ ⟨p, α⟩| ≤
          pertScale N * pertWeight p.1 * 3 * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ := by
        dsimp only [A_pert]
        have hp : |∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ (α j))| = 1 := by
          rw [Finset.abs_prod]; simp [abs_isingSpin]
        rw [abs_mul, hp, mul_one, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (pertScale_nonneg N), abs_of_nonneg (pertWeight_nonneg p.1),
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hu p)
            (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1)))
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      rw [abs_mul]
      calc |A_pert σ₁ ⟨p, α⟩| * |A_pert σ₂ ⟨p, α⟩|
          ≤ (pertScale N * pertWeight p.1 * 3 * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹) *
            (pertScale N * pertWeight p.1 * 3 * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹) :=
            mul_le_mul (habs σ₁) (habs σ₂) (abs_nonneg _) hsc_nn
        _ = pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 *
              ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ ^ 2) := by ring
        _ = pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 * ((N : ℝ) ^ (p.1 + 1))⁻¹ := by
            rw [inv_pow, Real.sq_sqrt (pow_nonneg hNpos.le _)]
    have hp_sum (p : Fin N) :
        ∑ α : Fin (p.1 + 1) → Fin N, |A_pert σ₁ ⟨p, α⟩ * A_pert σ₂ ⟨p, α⟩| ≤
          9 * pertScale N ^ 2 * pertWeight p.1 ^ 2 := by
      calc ∑ α : Fin (p.1 + 1) → Fin N, |A_pert σ₁ ⟨p, α⟩ * A_pert σ₂ ⟨p, α⟩|
          ≤ ∑ _α : Fin (p.1 + 1) → Fin N,
              pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 * ((N : ℝ) ^ (p.1 + 1))⁻¹ :=
            Finset.sum_le_sum fun α _ ↦ hterm p α
        _ = (N : ℝ) ^ (p.1 + 1) *
              (pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 * ((N : ℝ) ^ (p.1 + 1))⁻¹) := by simp
        _ = 9 * pertScale N ^ 2 * pertWeight p.1 ^ 2 := by
            have hpow : (N : ℝ) ^ (p.1 + 1) ≠ 0 := pow_ne_zero _ hNpos.ne'
            field_simp [hpow]
    calc ∑ p : Fin N, ∑ α : Fin (p.1 + 1) → Fin N, |A_pert σ₁ ⟨p, α⟩ * A_pert σ₂ ⟨p, α⟩|
        ≤ ∑ p : Fin N, 9 * pertScale N ^ 2 * pertWeight p.1 ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ hp_sum p
      _ = 9 * pertScale N ^ 2 * ∑ p : Fin N, pertWeight p.1 ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 9 * pertScale N ^ 2 * (1 / 3) :=
          mul_le_mul_of_nonneg_left (sum_pertWeight_sq_le N) (by positivity)
      _ = 3 * pertScale N ^ 2 := by ring
  have hcomp := abs_integral_logSumExp_sub_le b0 hsum_gauss hsum_mean
    hX_can_gauss hX_can_mean hcov_diff
  have h1_eq (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
      Real.log (∑ σ : S, Real.exp (b0 σ + ((∑ p, A_can σ p * q.1 p) +
        (∑ idx, A_pert σ idx * q.2 idx)))) =
      Real.log (pspinExtPartition N m K β (fun _ : Unit ↦ (1 : ℝ))
        (fun σ _ ↦ h * ∑ i : Fin (N + m), isingSpin (σ i)) (pertScale N) u q.1 q.2) := by
    congr 1
    rw [pspinExtPartition_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Fintype.sum_unique, one_mul]
    congr 1
    have hpert : pertHamiltonian (pertScale N) u q.2 (pertExtSpinRestr σ) =
        ∑ idx : PertSpinIdx N N, A_pert σ idx * q.2 idx := by
      rw [Fintype.sum_sigma, pertHamiltonian_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [pertTermField_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp only [A_pert]; ring
    rw [canonHamiltonianK_def, hpert]
    dsimp only [A_can, b0]; ring
  have h2_eq (x : IdxK (N + m) K → ℝ) :
      Real.log (∑ σ : S, Real.exp (b0 σ + ∑ p, A_can σ p * x p)) =
        Real.log (canonPartitionK β h x) := by
    congr 1
    rw [canonPartitionK_def]
    refine Finset.sum_congr rfl fun σ _ ↦ congr_arg Real.exp ?_
    dsimp only [b0, A_can]
    rw [canonHamiltonianK_def]
    ring
  change |∫ q, _ ∂pspinExtXZMeasure N m K - ∫ x, _ ∂canonMeasureK (N + m) K| ≤ _ at hcomp
  simpa only [h1_eq, h2_eq] using hcomp

end EffTempAndCanonBounds

section PSpinCavityFields

/-- Index type for mixed $p$-spin `Z` cavity fields at size `(M, K)`. -/
abbrev IdxZK (M K : ℕ) : Type := Σ k : Fin K, (Fin (k.1 + 1) → Fin M)

/-- Standard Gaussian measure on `IdxZK M K → ℝ` for the mixed $p$-spin cavity `Z` field. -/
noncomputable def pspinCavityZMeasure (M K : ℕ) : Measure (IdxZK M K → ℝ) :=
  Measure.pi fun _ : IdxZK M K ↦ gaussianReal 0 1

lemma pspinCavityZMeasure_def (M K : ℕ) :
    pspinCavityZMeasure M K = Measure.pi fun _ : IdxZK M K ↦ gaussianReal 0 1 := rfl

instance instIsProbabilityMeasurePSpinCavityZMeasure (M K : ℕ) :
    IsProbabilityMeasure (pspinCavityZMeasure M K) := by
  unfold pspinCavityZMeasure; infer_instance

lemma pspinCavityZMeasure_univ (M K : ℕ) :
    (pspinCavityZMeasure M K) Set.univ = 1 := measure_univ

/-- Mixed $p$-spin `Z` cavity Gaussian field on `Fin M → Bool` with variance matching
`pspinCoeffZ β K k * (M / (M + 1)) ^ (k + 1)`. -/
noncomputable def pspinCavityZ (M K : ℕ) (β : ℕ → ℝ) (rc : IdxZK M K → ℝ)
    (τ : Fin M → Bool) : ℝ :=
  ∑ p : IdxZK M K,
    Real.sqrt (((p.1.1 + 2 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 *
      ((M : ℝ) / ((M : ℝ) + 1)) ^ (p.1.1 + 1) / (M : ℝ) ^ (p.1.1 + 1)) *
      (∏ r : Fin (p.1.1 + 1), isingSpin (τ (p.2 r))) * rc p

lemma pspinCavityZ_def (M K : ℕ) (β : ℕ → ℝ) (rc : IdxZK M K → ℝ) (τ : Fin M → Bool) :
    pspinCavityZ M K β rc τ =
      ∑ p : IdxZK M K,
        Real.sqrt (((p.1.1 + 2 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 *
          ((M : ℝ) / ((M : ℝ) + 1)) ^ (p.1.1 + 1) / (M : ℝ) ^ (p.1.1 + 1)) *
          (∏ r : Fin (p.1.1 + 1), isingSpin (τ (p.2 r))) * rc p := rfl

@[simp] lemma pspinCavityZ_zero (M K : ℕ) (β : ℕ → ℝ) (τ : Fin M → Bool) :
    pspinCavityZ M K β 0 τ = 0 := by
  simp [pspinCavityZ]

/-- Limiting `N`-spin mixed $p$-spin `Z` cavity Gaussian field with covariance
`pSpinCovDeriv (βTrunc K β) (R_N(σ₁, σ₂))`. -/
noncomputable def pspinLimZ (N K : ℕ) (β : ℕ → ℝ) (rc' : IdxZK N K → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  ∑ p : IdxZK N K,
    Real.sqrt (((p.1.1 + 2 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 1)) *
      (∏ r : Fin (p.1.1 + 1), isingSpin (σ (p.2 r))) * rc' p

lemma pspinLimZ_def (N K : ℕ) (β : ℕ → ℝ) (rc' : IdxZK N K → ℝ) (σ : Fin N → Bool) :
    pspinLimZ N K β rc' σ =
      ∑ p : IdxZK N K,
        Real.sqrt (((p.1.1 + 2 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 1)) *
          (∏ r : Fin (p.1.1 + 1), isingSpin (σ (p.2 r))) * rc' p := rfl

/-- Mixed $p$-spin `Y` cavity Gaussian field on `Fin M → Bool` with variance matching the exact
covariance discrepancy `β_{k+2}^2 * M * (1 - (M / (M + 1))^(k+1)) * R_M^(k+2)`. -/
noncomputable def pspinCavityY (M K : ℕ) (β : ℕ → ℝ) (y : IdxK M K → ℝ)
    (τ : Fin M → Bool) : ℝ :=
  ∑ p : IdxK M K,
    Real.sqrt ((β (p.1.1 + 2)) ^ 2 *
      (∑ j ∈ Finset.range (p.1.1 + 1), ((M : ℝ) / ((M : ℝ) + 1)) ^ (j + 1)) /
      (M : ℝ) ^ (p.1.1 + 2)) *
      (∏ r : Fin (p.1.1 + 2), isingSpin (τ (p.2 r))) * y p

lemma pspinCavityY_def (M K : ℕ) (β : ℕ → ℝ) (y : IdxK M K → ℝ) (τ : Fin M → Bool) :
    pspinCavityY M K β y τ =
      ∑ p : IdxK M K,
        Real.sqrt ((β (p.1.1 + 2)) ^ 2 *
          (∑ j ∈ Finset.range (p.1.1 + 1), ((M : ℝ) / ((M : ℝ) + 1)) ^ (j + 1)) /
          (M : ℝ) ^ (p.1.1 + 2)) *
          (∏ r : Fin (p.1.1 + 2), isingSpin (τ (p.2 r))) * y p := rfl

/-- Limiting `N`-spin mixed $p$-spin `Y` cavity Gaussian field with covariance
`pSpinCovTheta (βTrunc K β) (R_N(σ₁, σ₂))`. -/
noncomputable def pspinLimY (N K : ℕ) (β : ℕ → ℝ) (y' : IdxK N K → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  ∑ p : IdxK N K,
    Real.sqrt (((p.1.1 + 1 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 2)) *
      (∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r))) * y' p

lemma pspinLimY_def (N K : ℕ) (β : ℕ → ℝ) (y' : IdxK N K → ℝ) (σ : Fin N → Bool) :
    pspinLimY N K β y' σ =
      ∑ p : IdxK N K,
        Real.sqrt (((p.1.1 + 1 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 2)) *
          (∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r))) * y' p := rfl

lemma hasGaussianLaw_pspinCavityZ (M K : ℕ) (β : ℕ → ℝ) :
    HasGaussianLaw (pspinCavityZ M K β) (pspinCavityZMeasure M K) := by
  let A (τ : Fin M → Bool) (p : IdxZK M K) : ℝ :=
    Real.sqrt (((p.1.1 + 2 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 *
      ((M : ℝ) / ((M : ℝ) + 1)) ^ (p.1.1 + 1) / (M : ℝ) ^ (p.1.1 + 1)) *
      (∏ r : Fin (p.1.1 + 1), isingSpin (τ (p.2 r)))
  have heq : pspinCavityZ M K β = fun rc τ ↦ ∑ p : IdxZK M K, A τ p * rc p := rfl
  rw [heq, pspinCavityZMeasure]
  exact hasGaussianLaw_linComb_pi A

lemma integral_pspinCavityZ (M K : ℕ) (β : ℕ → ℝ) (τ : Fin M → Bool) :
    ∫ rc, pspinCavityZ M K β rc τ ∂pspinCavityZMeasure M K = 0 := by
  let A (τ' : Fin M → Bool) (p : IdxZK M K) : ℝ :=
    Real.sqrt (((p.1.1 + 2 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 *
      ((M : ℝ) / ((M : ℝ) + 1)) ^ (p.1.1 + 1) / (M : ℝ) ^ (p.1.1 + 1)) *
      (∏ r : Fin (p.1.1 + 1), isingSpin (τ' (p.2 r)))
  have heq : (fun rc ↦ pspinCavityZ M K β rc τ) = fun rc ↦ ∑ p, A τ p * rc p := rfl
  rw [heq, pspinCavityZMeasure]
  exact integral_linComb_pi A τ

lemma cov_pspinCavityZ {M : ℕ} (hM : 1 ≤ M) (K : ℕ) (β : ℕ → ℝ) (τ₁ τ₂ : Fin M → Bool) :
    cov[fun rc ↦ pspinCavityZ M K β rc τ₁, fun rc ↦ pspinCavityZ M K β rc τ₂;
      pspinCavityZMeasure M K] =
      ∑ k : Fin K, ((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 *
        ((M : ℝ) / ((M : ℝ) + 1)) ^ (k.1 + 1) *
        (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ (k.1 + 1) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let A (τ : Fin M → Bool) (p : IdxZK M K) : ℝ :=
    Real.sqrt (((p.1.1 + 2 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 *
      ((M : ℝ) / ((M : ℝ) + 1)) ^ (p.1.1 + 1) / (M : ℝ) ^ (p.1.1 + 1)) *
      (∏ r : Fin (p.1.1 + 1), isingSpin (τ (p.2 r)))
  have heq (τ : Fin M → Bool) : (fun rc ↦ pspinCavityZ M K β rc τ) = fun rc ↦ ∑ p, A τ p * rc p :=
    rfl
  rw [heq τ₁, heq τ₂, pspinCavityZMeasure, cov_linComb_pi A τ₁ τ₂, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm (α : Fin (k.1 + 1) → Fin M) :
      A τ₁ ⟨k, α⟩ * A τ₂ ⟨k, α⟩ =
        (((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 *
          ((M : ℝ) / ((M : ℝ) + 1)) ^ (k.1 + 1) / (M : ℝ) ^ (k.1 + 1)) *
          ∏ r : Fin (k.1 + 1), isingSpin (τ₁ (α r)) * isingSpin (τ₂ (α r)) := by
    dsimp only [A]
    have hnn : 0 ≤ ((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 *
        ((M : ℝ) / ((M : ℝ) + 1)) ^ (k.1 + 1) / (M : ℝ) ^ (k.1 + 1) := by positivity
    calc _ = (Real.sqrt _ * Real.sqrt _) *
            ((∏ r : Fin (k.1 + 1), isingSpin (τ₁ (α r))) *
              (∏ r : Fin (k.1 + 1), isingSpin (τ₂ (α r)))) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hnn, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← Finset.mul_sum,
    ← Fintype.sum_pow (f := fun i ↦ isingSpin (τ₁ i) * isingSpin (τ₂ i)),
    siteOverlap_def, Finset.card_univ, Fintype.card_fin]
  simp only [Function.comp_apply, mul_pow, inv_pow]
  have hne : (M : ℝ) ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ hMpos.ne'
  field_simp [hne]

lemma hasGaussianLaw_pspinLimZ (N K : ℕ) (β : ℕ → ℝ) :
    HasGaussianLaw (pspinLimZ N K β) (pspinCavityZMeasure N K) := by
  let A (σ : Fin N → Bool) (p : IdxZK N K) : ℝ :=
    Real.sqrt (((p.1.1 + 2 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 1)) *
      (∏ r : Fin (p.1.1 + 1), isingSpin (σ (p.2 r)))
  have heq : pspinLimZ N K β = fun rc σ ↦ ∑ p, A σ p * rc p := rfl
  rw [heq, pspinCavityZMeasure]
  exact hasGaussianLaw_linComb_pi A

lemma integral_pspinLimZ (N K : ℕ) (β : ℕ → ℝ) (σ : Fin N → Bool) :
    ∫ rc, pspinLimZ N K β rc σ ∂pspinCavityZMeasure N K = 0 := by
  let A (σ' : Fin N → Bool) (p : IdxZK N K) : ℝ :=
    Real.sqrt (((p.1.1 + 2 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 1)) *
      (∏ r : Fin (p.1.1 + 1), isingSpin (σ' (p.2 r)))
  have heq : (fun rc ↦ pspinLimZ N K β rc σ) = fun rc ↦ ∑ p, A σ p * rc p := rfl
  rw [heq, pspinCavityZMeasure]
  exact integral_linComb_pi A σ

lemma cov_pspinLimZ {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (β : ℕ → ℝ) (σ₁ σ₂ : Fin N → Bool) :
    cov[fun rc ↦ pspinLimZ N K β rc σ₁, fun rc ↦ pspinLimZ N K β rc σ₂;
      pspinCavityZMeasure N K] =
      ∑ k : Fin K, pspinCoeffZ β K k *
        (siteOverlap Finset.univ (isingSpin ∘ σ₁) (isingSpin ∘ σ₂)) ^ (k.1 + 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let A (σ : Fin N → Bool) (p : IdxZK N K) : ℝ :=
    Real.sqrt (((p.1.1 + 2 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 1)) *
      (∏ r : Fin (p.1.1 + 1), isingSpin (σ (p.2 r)))
  have heq (σ : Fin N → Bool) : (fun rc ↦ pspinLimZ N K β rc σ) = fun rc ↦ ∑ p, A σ p * rc p := rfl
  rw [heq σ₁, heq σ₂, pspinCavityZMeasure, cov_linComb_pi A σ₁ σ₂, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm (α : Fin (k.1 + 1) → Fin N) :
      A σ₁ ⟨k, α⟩ * A σ₂ ⟨k, α⟩ =
        (((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 1)) *
          ∏ r : Fin (k.1 + 1), isingSpin (σ₁ (α r)) * isingSpin (σ₂ (α r)) := by
    dsimp only [A]
    have hnn : 0 ≤ ((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 1) := by positivity
    calc _ = (Real.sqrt _ * Real.sqrt _) *
            ((∏ r : Fin (k.1 + 1), isingSpin (σ₁ (α r))) *
              (∏ r : Fin (k.1 + 1), isingSpin (σ₂ (α r)))) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hnn, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← Finset.mul_sum,
    ← Fintype.sum_pow (f := fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i)),
    siteOverlap_def, Finset.card_univ, Fintype.card_fin]
  simp only [Function.comp_apply, mul_pow, inv_pow, pspinCoeffZ_def]
  have hne : (N : ℝ) ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ hNpos.ne'
  field_simp [hne]

lemma hasGaussianLaw_pspinCavityY (M K : ℕ) (β : ℕ → ℝ) :
    HasGaussianLaw (pspinCavityY M K β) (canonMeasureK M K) := by
  let A (τ : Fin M → Bool) (p : IdxK M K) : ℝ :=
    Real.sqrt ((β (p.1.1 + 2)) ^ 2 *
      (∑ j ∈ Finset.range (p.1.1 + 1), ((M : ℝ) / ((M : ℝ) + 1)) ^ (j + 1)) /
      (M : ℝ) ^ (p.1.1 + 2)) *
      (∏ r : Fin (p.1.1 + 2), isingSpin (τ (p.2 r)))
  have heq : pspinCavityY M K β = fun y τ ↦ ∑ p, A τ p * y p := rfl
  rw [heq, canonMeasureK_def]
  exact hasGaussianLaw_linComb_pi A

lemma integral_pspinCavityY (M K : ℕ) (β : ℕ → ℝ) (τ : Fin M → Bool) :
    ∫ y, pspinCavityY M K β y τ ∂canonMeasureK M K = 0 := by
  let A (τ' : Fin M → Bool) (p : IdxK M K) : ℝ :=
    Real.sqrt ((β (p.1.1 + 2)) ^ 2 *
      (∑ j ∈ Finset.range (p.1.1 + 1), ((M : ℝ) / ((M : ℝ) + 1)) ^ (j + 1)) /
      (M : ℝ) ^ (p.1.1 + 2)) *
      (∏ r : Fin (p.1.1 + 2), isingSpin (τ' (p.2 r)))
  have heq : (fun y ↦ pspinCavityY M K β y τ) = fun y ↦ ∑ p, A τ p * y p := rfl
  rw [heq, canonMeasureK_def]
  exact integral_linComb_pi A τ

lemma cov_pspinCavityY {M : ℕ} (hM : 1 ≤ M) (K : ℕ) (β : ℕ → ℝ) (τ₁ τ₂ : Fin M → Bool) :
    cov[fun y ↦ pspinCavityY M K β y τ₁, fun y ↦ pspinCavityY M K β y τ₂;
      canonMeasureK M K] =
      ∑ k : Fin K, (β (k.1 + 2)) ^ 2 *
        (∑ j ∈ Finset.range (k.1 + 1), ((M : ℝ) / ((M : ℝ) + 1)) ^ (j + 1)) *
        (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ (k.1 + 2) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let A (τ : Fin M → Bool) (p : IdxK M K) : ℝ :=
    Real.sqrt ((β (p.1.1 + 2)) ^ 2 *
      (∑ j ∈ Finset.range (p.1.1 + 1), ((M : ℝ) / ((M : ℝ) + 1)) ^ (j + 1)) /
      (M : ℝ) ^ (p.1.1 + 2)) *
      (∏ r : Fin (p.1.1 + 2), isingSpin (τ (p.2 r)))
  have heq (τ : Fin M → Bool) : (fun y ↦ pspinCavityY M K β y τ) = fun y ↦ ∑ p, A τ p * y p := rfl
  rw [heq τ₁, heq τ₂, canonMeasureK_def, cov_linComb_pi A τ₁ τ₂, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm (α : Fin (k.1 + 2) → Fin M) :
      A τ₁ ⟨k, α⟩ * A τ₂ ⟨k, α⟩ =
        ((β (k.1 + 2)) ^ 2 *
          (∑ j ∈ Finset.range (k.1 + 1), ((M : ℝ) / ((M : ℝ) + 1)) ^ (j + 1)) /
          (M : ℝ) ^ (k.1 + 2)) *
          ∏ r : Fin (k.1 + 2), isingSpin (τ₁ (α r)) * isingSpin (τ₂ (α r)) := by
    dsimp only [A]
    have hnn : 0 ≤ (β (k.1 + 2)) ^ 2 *
        (∑ j ∈ Finset.range (k.1 + 1), ((M : ℝ) / ((M : ℝ) + 1)) ^ (j + 1)) /
        (M : ℝ) ^ (k.1 + 2) := by positivity
    calc _ = (Real.sqrt _ * Real.sqrt _) *
            ((∏ r : Fin (k.1 + 2), isingSpin (τ₁ (α r))) *
              (∏ r : Fin (k.1 + 2), isingSpin (τ₂ (α r)))) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hnn, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← Finset.mul_sum,
    ← Fintype.sum_pow (f := fun i ↦ isingSpin (τ₁ i) * isingSpin (τ₂ i)),
    siteOverlap_def, Finset.card_univ, Fintype.card_fin]
  simp only [Function.comp_apply, mul_pow, inv_pow]
  have hne : (M : ℝ) ^ (k.1 + 2) ≠ 0 := pow_ne_zero _ hMpos.ne'
  field_simp [hne]

lemma hasGaussianLaw_pspinLimY (N K : ℕ) (β : ℕ → ℝ) :
    HasGaussianLaw (pspinLimY N K β) (canonMeasureK N K) := by
  let A (σ : Fin N → Bool) (p : IdxK N K) : ℝ :=
    Real.sqrt (((p.1.1 + 1 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 2)) *
      (∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r)))
  have heq : pspinLimY N K β = fun y σ ↦ ∑ p, A σ p * y p := rfl
  rw [heq, canonMeasureK_def]
  exact hasGaussianLaw_linComb_pi A

lemma integral_pspinLimY (N K : ℕ) (β : ℕ → ℝ) (σ : Fin N → Bool) :
    ∫ y, pspinLimY N K β y σ ∂canonMeasureK N K = 0 := by
  let A (σ' : Fin N → Bool) (p : IdxK N K) : ℝ :=
    Real.sqrt (((p.1.1 + 1 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 2)) *
      (∏ r : Fin (p.1.1 + 2), isingSpin (σ' (p.2 r)))
  have heq : (fun y ↦ pspinLimY N K β y σ) = fun y ↦ ∑ p, A σ p * y p := rfl
  rw [heq, canonMeasureK_def]
  exact integral_linComb_pi A σ

lemma cov_pspinLimY {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (β : ℕ → ℝ) (σ₁ σ₂ : Fin N → Bool) :
    cov[fun y ↦ pspinLimY N K β y σ₁, fun y ↦ pspinLimY N K β y σ₂; canonMeasureK N K] =
      ∑ k : Fin K, pspinCoeffY β K k *
        (siteOverlap Finset.univ (isingSpin ∘ σ₁) (isingSpin ∘ σ₂)) ^ (k.1 + 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let A (σ : Fin N → Bool) (p : IdxK N K) : ℝ :=
    Real.sqrt (((p.1.1 + 1 : ℕ) : ℝ) * (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 2)) *
      (∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r)))
  have heq (σ : Fin N → Bool) : (fun y ↦ pspinLimY N K β y σ) = fun y ↦ ∑ p, A σ p * y p := rfl
  rw [heq σ₁, heq σ₂, canonMeasureK_def, cov_linComb_pi A σ₁ σ₂, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm (α : Fin (k.1 + 2) → Fin N) :
      A σ₁ ⟨k, α⟩ * A σ₂ ⟨k, α⟩ =
        (((k.1 + 1 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 2)) *
          ∏ r : Fin (k.1 + 2), isingSpin (σ₁ (α r)) * isingSpin (σ₂ (α r)) := by
    dsimp only [A]
    have hnn : 0 ≤ ((k.1 + 1 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 2) := by positivity
    calc _ = (Real.sqrt _ * Real.sqrt _) *
            ((∏ r : Fin (k.1 + 2), isingSpin (σ₁ (α r))) *
              (∏ r : Fin (k.1 + 2), isingSpin (σ₂ (α r)))) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hnn, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← Finset.mul_sum,
    ← Fintype.sum_pow (f := fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i)),
    siteOverlap_def, Finset.card_univ, Fintype.card_fin]
  simp only [Function.comp_apply, mul_pow, inv_pow, pspinCoeffY_def]
  have hne : (N : ℝ) ^ (k.1 + 2) ≠ 0 := pow_ne_zero _ hNpos.ne'
  field_simp [hne]

private lemma abs_siteOverlap_split_pow_le {N : ℕ} (hN : 1 ≤ N) (m d : ℕ)
    (τ₁ τ₂ : Fin (N + m) → Bool) :
    |(siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ d -
      (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr τ₁)
        (isingSpin ∘ pertExtSpinRestr τ₂)) ^ d| ≤
      (d : ℝ) * (2 * (m : ℝ) / (N : ℝ)) := by
  let M : ℕ := N + m
  let RM : ℝ := siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)
  let RN : ℝ := siteOverlap Finset.univ
    (isingSpin ∘ pertExtSpinRestr τ₁) (isingSpin ∘ pertExtSpinRestr τ₂)
  have hRM : |RM| ≤ 1 := abs_le.mpr (siteOverlap_ising_mem_Icc _ _)
  have hRN : |RN| ≤ 1 := abs_le.mpr (siteOverlap_ising_mem_Icc _ _)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (le_trans hN (Nat.le_add_right N m))
  have hR_diff : |RM - RN| ≤ 2 * (m : ℝ) / (N : ℝ) := by
    let Um : ℝ := ∑ j : Fin m, isingSpin (τ₁ (Fin.natAdd N j)) * isingSpin (τ₂ (Fin.natAdd N j))
    have hUm : |Um| ≤ (m : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul, abs_isingSpin])
    have hRM_eq : RM = ((M : ℝ))⁻¹ * ((N : ℝ) * RN + Um) := by
      dsimp only [RM, RN, Um]
      rw [siteOverlap_def, siteOverlap_def, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      simp only [Function.comp_apply]
      rw [sum_isingSpin_split τ₁ τ₂]
      congr 1; field_simp [hNpos.ne']
    have hsub : RM - RN = (Um - (m : ℝ) * RN) / (M : ℝ) := by
      rw [hRM_eq]
      have hMN : (M : ℝ) = (N : ℝ) + (m : ℝ) := by push_cast [M]; rfl
      rw [hMN]
      have hpos : (N : ℝ) + (m : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hNpos (Nat.cast_nonneg m)).ne'
      field_simp [hpos]; ring
    rw [hsub, abs_div, abs_of_pos hMpos]
    have hnum : |Um - (m : ℝ) * RN| ≤ 2 * (m : ℝ) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
      linarith [mul_le_mul_of_nonneg_left hRN (Nat.cast_nonneg (α := ℝ) m)]
    exact div_le_div₀ (by positivity) hnum hNpos (Nat.cast_le.mpr (Nat.le_add_right N m))
  have hfac : RM ^ d - RN ^ d =
      (RM - RN) * ∑ j ∈ Finset.range d, RM ^ j * RN ^ (d - 1 - j) := by
    rw [mul_comm, geom_sum₂_mul]
  change |RM ^ d - RN ^ d| ≤ _
  rw [hfac, abs_mul]
  have hgs : |∑ j ∈ Finset.range d, RM ^ j * RN ^ (d - 1 - j)| ≤ (d : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range d, |RM ^ j * RN ^ (d - 1 - j)|
        ≤ ∑ _j ∈ Finset.range d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_pow, abs_pow]
          calc |RM| ^ j * |RN| ^ (d - 1 - j)
              ≤ 1 * 1 := by
                gcongr
                · exact pow_le_one₀ (abs_nonneg _) hRM
                · exact pow_le_one₀ (abs_nonneg _) hRN
            _ = 1 := mul_one 1
      _ = (d : ℝ) := by simp
  calc |RM - RN| * |∑ j ∈ Finset.range d, RM ^ j * RN ^ (d - 1 - j)|
      ≤ (2 * (m : ℝ) / (N : ℝ)) * (d : ℝ) := mul_le_mul hR_diff hgs (abs_nonneg _) (by positivity)
    _ = (d : ℝ) * (2 * (m : ℝ) / (N : ℝ)) := mul_comm _ _

lemma abs_cov_pspinCavityZ_sub_pspinLimZ_le {N : ℕ} (hN : 1 ≤ N) (m K : ℕ) (β : ℕ → ℝ)
    (τ₁ τ₂ : Fin (N + m) → Bool) :
    |cov[fun rc ↦ pspinCavityZ (N + m) K β rc τ₁,
        fun rc ↦ pspinCavityZ (N + m) K β rc τ₂; pspinCavityZMeasure (N + m) K] -
      cov[fun rc' ↦ pspinLimZ N K β rc' (pertExtSpinRestr τ₁),
        fun rc' ↦ pspinLimZ N K β rc' (pertExtSpinRestr τ₂); pspinCavityZMeasure N K]| ≤
      (∑ k : Fin K, pspinCoeffZ β K k * ((2 * (k.1 + 1) : ℕ) : ℝ)) *
        (((m : ℝ) + 1) / (N : ℝ)) := by
  have hM : 1 ≤ N + m := le_trans hN (Nat.le_add_right N m)
  rw [cov_pspinCavityZ hM K β τ₁ τ₂, cov_pspinLimZ hN K β _ _, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let M : ℕ := N + m
  let c : ℝ := (M : ℝ) / ((M : ℝ) + 1)
  let RM : ℝ := siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)
  let RN : ℝ := siteOverlap Finset.univ
    (isingSpin ∘ pertExtSpinRestr τ₁) (isingSpin ∘ pertExtSpinRestr τ₂)
  have hRM : |RM| ≤ 1 := abs_le.mpr (siteOverlap_ising_mem_Icc _ _)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc_nn : 0 ≤ c := by positivity
  have hc_le : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc_pow : 1 - c ^ (k.1 + 1) ≤ ((k.1 + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) := by
    have hsum : 1 - c ^ (k.1 + 1) = (1 - c) * ∑ j ∈ Finset.range (k.1 + 1), c ^ j := by
      have := geom_sum_mul_neg c (k.1 + 1)
      linarith
    have hc1 : 1 - c = 1 / ((M : ℝ) + 1) := by dsimp only [c]; field_simp; ring
    have hgs : ∑ j ∈ Finset.range (k.1 + 1), c ^ j ≤ (k.1 + 1 : ℕ) :=
      (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hc_nn hc_le).trans_eq (by simp)
    rw [hsum, hc1]
    calc (1 / ((M : ℝ) + 1)) * ∑ j ∈ Finset.range (k.1 + 1), c ^ j
        ≤ (1 / ((M : ℝ) + 1)) * (k.1 + 1 : ℕ) := by gcongr
      _ = ((k.1 + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) := by ring
  have hc_abs : |c ^ (k.1 + 1) - 1| ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hc_nn hc_le))]
    refine hc_pow.trans (div_le_div_of_nonneg_left (by positivity) hNpos ?_)
    have : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.le_add_right N m)
    linarith
  have hpow_diff : |RM ^ (k.1 + 1) - RN ^ (k.1 + 1)| ≤
      ((k.1 + 1 : ℕ) : ℝ) * (2 * (m : ℝ) / (N : ℝ)) :=
    abs_siteOverlap_split_pow_le hN m (k.1 + 1) τ₁ τ₂
  change |((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 * c ^ (k.1 + 1) * RM ^ (k.1 + 1) -
      pspinCoeffZ β K k * RN ^ (k.1 + 1)| ≤ _
  have hid :
      ((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 * c ^ (k.1 + 1) * RM ^ (k.1 + 1) -
        pspinCoeffZ β K k * RN ^ (k.1 + 1) =
        pspinCoeffZ β K k *
          ((c ^ (k.1 + 1) - 1) * RM ^ (k.1 + 1) + (RM ^ (k.1 + 1) - RN ^ (k.1 + 1))) := by
    rw [pspinCoeffZ_def]; ring
  rw [hid, abs_mul, abs_of_nonneg (pspinCoeffZ_nonneg β K k), mul_assoc (pspinCoeffZ β K k)]
  refine mul_le_mul_of_nonneg_left ?_ (pspinCoeffZ_nonneg β K k)
  calc |(c ^ (k.1 + 1) - 1) * RM ^ (k.1 + 1) + (RM ^ (k.1 + 1) - RN ^ (k.1 + 1))|
      ≤ |c ^ (k.1 + 1) - 1| * |RM| ^ (k.1 + 1) + |RM ^ (k.1 + 1) - RN ^ (k.1 + 1)| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_pow]
    _ ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) * 1 +
          ((k.1 + 1 : ℕ) : ℝ) * (2 * (m : ℝ) / (N : ℝ)) := by
        gcongr
        exact pow_le_one₀ (abs_nonneg _) hRM
    _ ≤ ((2 * (k.1 + 1) : ℕ) : ℝ) * (((m : ℝ) + 1) / (N : ℝ)) := by
        push_cast
        have hnum : ((k.1 : ℝ) + 1) * (2 * (m : ℝ) + 1) ≤
            2 * ((k.1 : ℝ) + 1) * ((m : ℝ) + 1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k.1, Nat.cast_nonneg (α := ℝ) m]
        calc ((k.1 : ℝ) + 1) / (N : ℝ) * 1 +
              ((k.1 : ℝ) + 1) * (2 * (m : ℝ) / (N : ℝ))
            = ((k.1 : ℝ) + 1) * (2 * (m : ℝ) + 1) / (N : ℝ) := by ring
          _ ≤ (2 * ((k.1 : ℝ) + 1) * ((m : ℝ) + 1)) / (N : ℝ) :=
              div_le_div_of_nonneg_right hnum hNpos.le
          _ = _ := by ring

lemma abs_cov_pspinCavityY_sub_pspinLimY_le {N : ℕ} (hN : 1 ≤ N) (m K : ℕ) (β : ℕ → ℝ)
    (τ₁ τ₂ : Fin (N + m) → Bool) :
    |cov[fun y ↦ pspinCavityY (N + m) K β y τ₁,
        fun y ↦ pspinCavityY (N + m) K β y τ₂; canonMeasureK (N + m) K] -
      cov[fun y' ↦ pspinLimY N K β y' (pertExtSpinRestr τ₁),
        fun y' ↦ pspinLimY N K β y' (pertExtSpinRestr τ₂); canonMeasureK N K]| ≤
      (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ)) *
        (((m : ℝ) + 1) / (N : ℝ)) := by
  have hM : 1 ≤ N + m := le_trans hN (Nat.le_add_right N m)
  rw [cov_pspinCavityY hM K β τ₁ τ₂, cov_pspinLimY hN K β _ _, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let M : ℕ := N + m
  let c : ℝ := (M : ℝ) / ((M : ℝ) + 1)
  let S_c : ℝ := ∑ j ∈ Finset.range (k.1 + 1), c ^ (j + 1)
  let RM : ℝ := siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)
  let RN : ℝ := siteOverlap Finset.univ
    (isingSpin ∘ pertExtSpinRestr τ₁) (isingSpin ∘ pertExtSpinRestr τ₂)
  have hRM : |RM| ≤ 1 := abs_le.mpr (siteOverlap_ising_mem_Icc _ _)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc_nn : 0 ≤ c := by positivity
  have hc_le : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc_pow (j : ℕ) : 1 - c ^ (j + 1) ≤ ((j + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) := by
    have hsum : 1 - c ^ (j + 1) = (1 - c) * ∑ t ∈ Finset.range (j + 1), c ^ t := by
      have := geom_sum_mul_neg c (j + 1)
      linarith
    have hc1 : 1 - c = 1 / ((M : ℝ) + 1) := by dsimp only [c]; field_simp; ring
    have hgs : ∑ t ∈ Finset.range (j + 1), c ^ t ≤ (j + 1 : ℕ) :=
      (Finset.sum_le_sum fun t _ ↦ pow_le_one₀ hc_nn hc_le).trans_eq (by simp)
    rw [hsum, hc1]
    calc (1 / ((M : ℝ) + 1)) * ∑ t ∈ Finset.range (j + 1), c ^ t
        ≤ (1 / ((M : ℝ) + 1)) * (j + 1 : ℕ) := by gcongr
      _ = ((j + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) := by ring
  have hSc_le : S_c ≤ ((k.1 + 1 : ℕ) : ℝ) := by
    dsimp only [S_c]
    exact (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hc_nn hc_le).trans_eq (by simp)
  have hSc_diff : |S_c - ((k.1 + 1 : ℕ) : ℝ)| ≤
      ((k.1 + 1 : ℕ) : ℝ) ^ 2 / ((M : ℝ) + 1) := by
    have hdiff : ((k.1 + 1 : ℕ) : ℝ) - S_c =
        ∑ j ∈ Finset.range (k.1 + 1), (1 - c ^ (j + 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hSc_le), hdiff]
    calc ∑ j ∈ Finset.range (k.1 + 1), (1 - c ^ (j + 1))
        ≤ ∑ j ∈ Finset.range (k.1 + 1), ((j + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) :=
          Finset.sum_le_sum fun j _ ↦ hc_pow j
      _ ≤ ∑ _j ∈ Finset.range (k.1 + 1), ((k.1 + 1 : ℕ) : ℝ) / ((M : ℝ) + 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj' : j < k.1 + 1 := Finset.mem_range.mp hj
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : j + 1 ≤ k.1 + 1)
      _ = ((k.1 + 1 : ℕ) : ℝ) ^ 2 / ((M : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hpow_diff : |RM ^ (k.1 + 2) - RN ^ (k.1 + 2)| ≤
      ((k.1 + 2 : ℕ) : ℝ) * (2 * (m : ℝ) / (N : ℝ)) :=
    abs_siteOverlap_split_pow_le hN m (k.1 + 2) τ₁ τ₂
  change |(β (k.1 + 2)) ^ 2 * S_c * RM ^ (k.1 + 2) - pspinCoeffY β K k * RN ^ (k.1 + 2)| ≤ _
  have hid :
      (β (k.1 + 2)) ^ 2 * S_c * RM ^ (k.1 + 2) - pspinCoeffY β K k * RN ^ (k.1 + 2) =
        (β (k.1 + 2)) ^ 2 * ((S_c - ((k.1 + 1 : ℕ) : ℝ)) * RM ^ (k.1 + 2) +
          ((k.1 + 1 : ℕ) : ℝ) * (RM ^ (k.1 + 2) - RN ^ (k.1 + 2))) := by
    rw [pspinCoeffY_def]; ring
  rw [hid, abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc ((β (k.1 + 2)) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hterm1 : |S_c - ((k.1 + 1 : ℕ) : ℝ)| * |RM| ^ (k.1 + 2) ≤
      ((k.1 + 1 : ℕ) : ℝ) ^ 2 / (N : ℝ) * 1 := by
    refine mul_le_mul ?_ (pow_le_one₀ (abs_nonneg _) hRM) (pow_nonneg (abs_nonneg _) _)
      (by positivity)
    exact hSc_diff.trans (div_le_div_of_nonneg_left (by positivity) hNpos
      (by have : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.le_add_right N m); linarith))
  have hterm2 : ((k.1 + 1 : ℕ) : ℝ) * |RM ^ (k.1 + 2) - RN ^ (k.1 + 2)| ≤
      ((k.1 + 1 : ℕ) : ℝ) * (((k.1 + 2 : ℕ) : ℝ) * (2 * (m : ℝ) / (N : ℝ))) :=
    mul_le_mul_of_nonneg_left hpow_diff (by positivity)
  calc |(S_c - ((k.1 + 1 : ℕ) : ℝ)) * RM ^ (k.1 + 2) +
          ((k.1 + 1 : ℕ) : ℝ) * (RM ^ (k.1 + 2) - RN ^ (k.1 + 2))|
      ≤ |S_c - ((k.1 + 1 : ℕ) : ℝ)| * |RM| ^ (k.1 + 2) +
          ((k.1 + 1 : ℕ) : ℝ) * |RM ^ (k.1 + 2) - RN ^ (k.1 + 2)| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_pow]
        · rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ((k.1 + 1 : ℕ) : ℝ) ^ 2 / (N : ℝ) * 1 +
          ((k.1 + 1 : ℕ) : ℝ) * (((k.1 + 2 : ℕ) : ℝ) * (2 * (m : ℝ) / (N : ℝ))) :=
        add_le_add hterm1 hterm2
    _ ≤ ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ) * (((m : ℝ) + 1) / (N : ℝ)) := by
        push_cast
        have hk12 : ((k.1 : ℝ) + 1) ^ 2 ≤ 2 * ((k.1 : ℝ) + 1) * ((k.1 : ℝ) + 2) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k.1]
        calc ((k.1 : ℝ) + 1) ^ 2 / (N : ℝ) * 1 +
              ((k.1 : ℝ) + 1) * (((k.1 : ℝ) + 2) * (2 * (m : ℝ) / (N : ℝ)))
            ≤ (2 * ((k.1 : ℝ) + 1) * ((k.1 : ℝ) + 2)) / (N : ℝ) +
                (2 * ((k.1 : ℝ) + 1) * ((k.1 : ℝ) + 2) * (m : ℝ)) / (N : ℝ) := by
              refine add_le_add (by rw [mul_one]; exact div_le_div_of_nonneg_right hk12 hNpos.le) ?_
              exact le_of_eq (by ring)
          _ = (2 * ((k.1 : ℝ) + 1) * ((k.1 : ℝ) + 2)) * (((m : ℝ) + 1) / (N : ℝ)) := by
              rw [← add_div]; ring

end PSpinCavityFields

end ProbabilityTheory

