module

public import PaperLib.Probability.SpinGlassConformalKPZ.MixedCavitySplit

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Truncated Mixed $p$-Spin Partition Bounds, One-Step Cavity Comparison, and Block Telescoping

Extends `MixedCavitySplit` with:
1. Global truncated log-partition increment bounds `abs_integral_log_truncPartition_succ_sub_le`
   and `abs_pSpinFreeEnergy_trunc_le`.
2. Joint extended perturbation measure `mixedExtJointMeasure` and sandwich comparison
   `pertExt_sub_mixed_bounds` (`[0, (2/3) * pertScale N ^ 2]`).
3. One-step mixed-$p$-spin cavity polynomial comparison
   `integral_mixedCavityPolyMap_mixedExtOverlapLawAt_le` and mesoscopic block telescoping
   `sum_integral_mixedCavityPolyMap_block_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace Polynomial

namespace ProbabilityTheory

section TruncPartitionBounds

/-- Unperturbed truncated mixed $p$-spin partition function on `K` Ising spins. -/
noncomputable def truncPartition (K M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (g : TruncCouplingIdx K M → ℝ) : ℝ :=
  ∑ τ : Fin K → Bool,
    Real.exp (truncPSpinHam K M β g τ + h * ∑ i : Fin K, isingSpin (τ i))

lemma truncPartition_def (K M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (g : TruncCouplingIdx K M → ℝ) :
    truncPartition K M β h g = ∑ τ : Fin K → Bool,
      Real.exp (truncPSpinHam K M β g τ + h * ∑ i : Fin K, isingSpin (τ i)) := rfl

lemma truncPartition_pos (K M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (g : TruncCouplingIdx K M → ℝ) : 0 < truncPartition K M β h g :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

@[simp]
lemma truncPartition_zero (M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (g : TruncCouplingIdx 0 M → ℝ) : truncPartition 0 M β h g = 1 := by
  rw [truncPartition_def, Fintype.sum_subsingleton _ (default : Fin 0 → Bool)]
  have hham : truncPSpinHam 0 M β g default = 0 := by
    rw [truncPSpinHam_def]
    exact Finset.sum_eq_zero fun p _ ↦ Fin.elim0 (p.2 0)
  rw [hham, zero_add]
  simp

lemma integrable_log_truncPartition (K M : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    Integrable (fun g : TruncCouplingIdx K M → ℝ ↦ Real.log (truncPartition K M β h g))
      (truncCouplingMeasure K M) := by
  let b (τ : Fin K → Bool) : ℝ := h * ∑ i : Fin K, isingSpin (τ i)
  let A (τ : Fin K → Bool) (p : TruncCouplingIdx K M) : ℝ :=
    (β (p.1.1 + 2) / (K : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 2), isingSpin (τ (p.2 r))
  have heq (g : TruncCouplingIdx K M → ℝ) :
      Real.log (truncPartition K M β h g) =
        Real.log (∑ τ : Fin K → Bool, Real.exp (b τ + ∑ p, A τ p * g p)) := by
    congr 1
    rw [truncPartition_def]
    refine Finset.sum_congr rfl fun τ _ ↦ congrArg Real.exp ?_
    have hS : truncPSpinHam K M β g τ = ∑ p, A τ p * g p := by
      rw [truncPSpinHam_def]
      exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [A]; ring
    dsimp only [b]; rw [hS]; ring
  simp_rw [heq, truncCouplingMeasure_def]
  exact integrable_log_sum_exp_of_hasGaussianLaw b (hasGaussianLaw_linComb_pi A)

private lemma sum_exp_isingSpin_one (h : ℝ) :
    ∑ τ : Fin 1 → Bool, Real.exp (h * ∑ i : Fin 1, isingSpin (τ i)) = 2 * Real.cosh h := by
  let e1 : (Fin 1 → Bool) ≃ Bool :=
    ⟨fun σ ↦ σ 0, fun b _ ↦ b,
      fun σ ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e1 _ (fun b ↦ Real.exp (h * isingSpin b))
    fun σ ↦ by simp [e1], Fintype.sum_bool,
    isingSpin_true, isingSpin_false, mul_one, mul_neg, mul_one, Real.cosh_eq]
  ring

private lemma sum_isingSpin_snoc' {K : ℕ} (τ : Fin K → Bool) (b : Bool) :
    ∑ i : Fin (K + 1), isingSpin (Fin.snoc (α := fun _ ↦ Bool) τ b i) =
      (∑ i : Fin K, isingSpin (τ i)) + isingSpin b := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma abs_integral_log_truncPartition_succ_sub_le (K M : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    |(∫ g, Real.log (truncPartition (K + 1) M β h g) ∂truncCouplingMeasure (K + 1) M) -
      (∫ g, Real.log (truncPartition K M β h g) ∂truncCouplingMeasure K M)| ≤
      Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1 := by
  have hlog_cosh_nn : 0 ≤ Real.log (2 * Real.cosh h) :=
    Real.log_nonneg (by linarith [Real.one_le_cosh h])
  have hvZ_nn : 0 ≤ pSpinCovDeriv (pSpinTruncWeights M β) 1 := by
    rw [pSpinCovDeriv_trunc_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h0 : (∫ g, Real.log (truncPartition 0 M β h g) ∂truncCouplingMeasure 0 M) = 0 := by
      simp
    let b0 (τ : Fin 1 → Bool) : ℝ := h * ∑ i : Fin 1, isingSpin (τ i)
    let Y0 : (Fin 0 → ℝ) → (Fin 1 → Bool) → ℝ := fun _ _ ↦ 0
    have hY0_gauss : HasGaussianLaw Y0 (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1) :=
      hasGaussianLaw_linComb_pi (fun _ _ ↦ 0)
    have hEY0 (τ : Fin 1 → Bool) :
        ∫ x : Fin 0 → ℝ, Y0 x τ ∂(Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1) = 0 := by
      simp [Y0]
    have hcov_diff (τ₁ τ₂ : Fin 1 → Bool) :
        |cov[fun g ↦ truncPSpinHam 1 M β g τ₁, fun g ↦ truncPSpinHam 1 M β g τ₂;
            truncCouplingMeasure 1 M] -
          cov[fun x ↦ Y0 x τ₁, fun x ↦ Y0 x τ₂;
            Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1]| ≤
          3 * pSpinCovDeriv (pSpinTruncWeights M β) 1 := by
      have hcov0 : cov[fun x ↦ Y0 x τ₁, fun x ↦ Y0 x τ₂;
          Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1] = 0 := by
        simp [Y0]
      rw [hcov0, sub_zero, cov_truncPSpinHam (by decide : 1 ≤ 1) M β τ₁ τ₂]
      have hsum_le :
          |∑ j : Fin M, (β (j.1 + 2)) ^ 2 * ((1 : ℕ) : ℝ) *
              (pSpinOverlap τ₁ τ₂) ^ (j.1 + 2)| ≤
            ∑ j : Fin M, ((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        have hR : |pSpinOverlap τ₁ τ₂| ≤ 1 := abs_pSpinOverlap_le_one τ₁ τ₂
        have hpow : |(pSpinOverlap τ₁ τ₂) ^ (j.1 + 2)| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hR
        rw [Nat.cast_one, mul_one, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc (β (j.1 + 2)) ^ 2 * |(pSpinOverlap τ₁ τ₂) ^ (j.1 + 2)|
            ≤ (β (j.1 + 2)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
          _ ≤ ((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 := by
              rw [mul_one]
              exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) j.1])
      have hv_eq : pSpinCovDeriv (pSpinTruncWeights M β) 1 =
          ∑ j : Fin M, ((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 := by
        rw [pSpinCovDeriv_trunc_eq_sum]
        simp
      linarith
    have hcomp := abs_integral_logSumExp_sub_le b0
      (hasGaussianLaw_truncPSpinHam 1 M β) (integral_truncPSpinHam 1 M β)
      hY0_gauss hEY0 hcov_diff
    have h1_eq :
        (∫ g, Real.log (∑ τ : Fin 1 → Bool, Real.exp (b0 τ + truncPSpinHam 1 M β g τ))
            ∂truncCouplingMeasure 1 M) =
          ∫ g, Real.log (truncPartition 1 M β h g) ∂truncCouplingMeasure 1 M := by
      refine integral_congr_ae (.of_forall fun g ↦ congrArg Real.log ?_)
      rw [truncPartition_def]
      refine Finset.sum_congr rfl fun τ _ ↦ congrArg Real.exp ?_
      dsimp only [b0]; ring
    have hsum1 :
        ∑ τ : Fin 1 → Bool, Real.exp (b0 τ + Y0 default τ) = 2 * Real.cosh h := by
      simp_rw [Y0, add_zero]
      exact sum_exp_isingSpin_one h
    have h2_eq :
        (∫ x : Fin 0 → ℝ, Real.log (∑ τ : Fin 1 → Bool, Real.exp (b0 τ + Y0 x τ))
            ∂(Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1)) =
          Real.log (2 * Real.cosh h) := by
      have hpt : ∀ x : Fin 0 → ℝ,
          Real.log (∑ τ : Fin 1 → Bool, Real.exp (b0 τ + Y0 x τ)) =
            Real.log (2 * Real.cosh h) := fun x ↦ by
        rw [show x = default from Subsingleton.elim x default, hsum1]
      simp_rw [hpt, integral_const, probReal_univ, one_smul]
    rw [h1_eq, h2_eq] at hcomp
    rw [h0, sub_zero]
    have htri :
        |∫ g, Real.log (truncPartition 1 M β h g) ∂truncCouplingMeasure 1 M| ≤
          |(∫ g, Real.log (truncPartition 1 M β h g) ∂truncCouplingMeasure 1 M) -
            Real.log (2 * Real.cosh h)| + |Real.log (2 * Real.cosh h)| := by
      calc |∫ g, Real.log (truncPartition 1 M β h g) ∂truncCouplingMeasure 1 M|
          = |((∫ g, Real.log (truncPartition 1 M β h g) ∂truncCouplingMeasure 1 M) -
              Real.log (2 * Real.cosh h)) + Real.log (2 * Real.cosh h)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg hlog_cosh_nn] at htri
    linarith
  · let S := (Fin K → Bool) × Bool
    let b0 (p : S) : ℝ := h * ∑ i : Fin K, isingSpin (p.1 i) + h * isingSpin p.2
    let X1 (g : TruncCouplingIdx (K + 1) M → ℝ) (p : S) : ℝ :=
      truncPSpinHam (K + 1) M β g (Fin.snoc p.1 p.2)
    let X2 (g : TruncCouplingIdx K M → ℝ) (p : S) : ℝ :=
      truncPSpinHam K M β g p.1
    let L1 : ((Fin (K + 1) → Bool) → ℝ) →L[ℝ] (S → ℝ) :=
      { toFun f p := f (Fin.snoc p.1 p.2)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := continuous_pi fun p : S ↦
          @continuous_apply (Fin (K + 1) → Bool) (fun _ ↦ ℝ) _ (Fin.snoc p.1 p.2) }
    let L2 : ((Fin K → Bool) → ℝ) →L[ℝ] (S → ℝ) :=
      { toFun f p := f p.1
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := continuous_pi fun p ↦ continuous_apply p.1 }
    have hX1_gauss : HasGaussianLaw X1 (truncCouplingMeasure (K + 1) M) :=
      (hasGaussianLaw_truncPSpinHam (K + 1) M β).map_fun L1
    have hX2_gauss : HasGaussianLaw X2 (truncCouplingMeasure K M) :=
      (hasGaussianLaw_truncPSpinHam K M β).map_fun L2
    have hEX1 (p : S) : ∫ g, X1 g p ∂truncCouplingMeasure (K + 1) M = 0 :=
      integral_truncPSpinHam (K + 1) M β (Fin.snoc p.1 p.2)
    have hEX2 (p : S) : ∫ g, X2 g p ∂truncCouplingMeasure K M = 0 :=
      integral_truncPSpinHam K M β p.1
    have hZ1 (g : TruncCouplingIdx (K + 1) M → ℝ) :
        Real.log (truncPartition (K + 1) M β h g) =
          Real.log (∑ p : S, Real.exp (b0 p + X1 g p)) := by
      congr 1
      rw [truncPartition_def, ← (snocEquiv K).sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [snocEquiv_apply, sum_isingSpin_snoc', mul_add]
      congr 1; dsimp only [X1, b0]; ring
    have hZ2 (g : TruncCouplingIdx K M → ℝ) :
        Real.log (2 * Real.cosh h) + Real.log (truncPartition K M β h g) =
          Real.log (∑ p : S, Real.exp (b0 p + X2 g p)) := by
      have hsum :
          ∑ p : S, Real.exp (b0 p + X2 g p) =
            (2 * Real.cosh h) * truncPartition K M β h g := by
        rw [Fintype.sum_prod_type, truncPartition_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have hexp (b : Bool) :
            Real.exp (b0 (τ, b) + X2 g (τ, b)) =
              Real.exp (truncPSpinHam K M β g τ + h * ∑ i : Fin K, isingSpin (τ i)) *
                Real.exp (h * isingSpin b) := by
          rw [← Real.exp_add]
          congr 1; dsimp only [b0, X2]; ring
        simp_rw [hexp, ← Finset.mul_sum, Fintype.sum_bool, isingSpin_true, isingSpin_false,
          mul_one, mul_neg, mul_one, Real.cosh_eq]
        ring
      rw [hsum, Real.log_mul (by positivity) (truncPartition_pos K M β h g).ne']
    have hcov_diff (p₁ p₂ : S) :
        |cov[fun g ↦ X1 g p₁, fun g ↦ X1 g p₂; truncCouplingMeasure (K + 1) M] -
          cov[fun g ↦ X2 g p₁, fun g ↦ X2 g p₂; truncCouplingMeasure K M]| ≤
          3 * pSpinCovDeriv (pSpinTruncWeights M β) 1 := by
      dsimp only [X1, X2]
      rw [cov_truncPSpinHam (by omega : 1 ≤ K + 1) M β (Fin.snoc p₁.1 p₁.2)
          (Fin.snoc p₂.1 p₂.2),
        cov_truncPSpinHam hK M β p₁.1 p₂.1,
        ← Finset.sum_sub_distrib, pSpinCovDeriv_trunc_eq_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let RK : ℝ := pSpinOverlap p₁.1 p₂.1
      let x₁ : ℝ := pSpinOverlap (Fin.snoc p₁.1 p₁.2) (Fin.snoc p₂.1 p₂.2)
      let c : ℝ := isingSpin p₁.2 * isingSpin p₂.2
      have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hRK_abs : |RK| ≤ 1 := abs_pSpinOverlap_le_one p₁.1 p₂.1
      have hx1_abs : |x₁| ≤ 1 := abs_pSpinOverlap_le_one _ _
      have hc_abs : |c| = 1 := by
        dsimp only [c]; rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
      have hx1_eq : x₁ = ((K : ℝ) * RK + c) / ((K : ℝ) + 1) := by
        dsimp only [x₁, RK, c]
        rw [pSpinOverlap_def, siteOverlap_def, pSpinOverlap_def, siteOverlap_def,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
        simp only [Function.comp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        field_simp [hKpos.ne', hK1pos.ne']
        push_cast; ring
      have hx1_RK : |x₁ - RK| ≤ 2 / ((K : ℝ) + 1) := by
        have hid : x₁ - RK = (c - RK) / ((K : ℝ) + 1) := by
          rw [hx1_eq]; field_simp [hK1pos.ne']; ring
        rw [hid, abs_div, abs_of_pos hK1pos]
        exact div_le_div_of_nonneg_right ((abs_sub c RK).trans (by linarith)) hK1pos.le
      have hpow_diff_aux : ∀ n : ℕ, |x₁ ^ n - RK ^ n| ≤ (n : ℝ) * |x₁ - RK| := by
        intro n; induction n with
        | zero => simp
        | succ k ih =>
          have hid : x₁ ^ (k + 1) - RK ^ (k + 1) =
              x₁ * (x₁ ^ k - RK ^ k) + (x₁ - RK) * RK ^ k := by ring
          have hrk : |RK ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hRK_abs
          calc |x₁ ^ (k + 1) - RK ^ (k + 1)|
              ≤ |x₁| * |x₁ ^ k - RK ^ k| + |x₁ - RK| * |RK ^ k| := by
                rw [hid]; exact (abs_add_le (x₁ * (x₁ ^ k - RK ^ k)) ((x₁ - RK) * RK ^ k)).trans
                  (by rw [abs_mul, abs_mul])
            _ ≤ 1 * ((k : ℝ) * |x₁ - RK|) + |x₁ - RK| * 1 :=
                add_le_add (mul_le_mul hx1_abs ih (abs_nonneg _) zero_le_one)
                  (mul_le_mul_of_nonneg_left hrk (abs_nonneg _))
            _ = ((k + 1 : ℕ) : ℝ) * |x₁ - RK| := by push_cast; ring
      have hpow_diff : |x₁ ^ (j.1 + 2) - RK ^ (j.1 + 2)| ≤
          ((j.1 : ℝ) + 2) * (2 / ((K : ℝ) + 1)) :=
        ((hpow_diff_aux (j.1 + 2)).trans
          (mul_le_mul_of_nonneg_left hx1_RK (Nat.cast_nonneg _))).trans_eq (by push_cast; ring)
      have hRK_pow : |RK ^ (j.1 + 2)| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hRK_abs
      have hfac :
          (β (j.1 + 2)) ^ 2 * ((K + 1 : ℕ) : ℝ) * x₁ ^ (j.1 + 2) -
            (β (j.1 + 2)) ^ 2 * (K : ℝ) * RK ^ (j.1 + 2) =
            (β (j.1 + 2)) ^ 2 *
              (((K : ℝ) + 1) * (x₁ ^ (j.1 + 2) - RK ^ (j.1 + 2)) + RK ^ (j.1 + 2)) := by
        push_cast; ring
      rw [one_pow, mul_one, show ((j.1 + 2 : ℕ) : ℝ) = (j.1 : ℝ) + 2 by push_cast; rfl]
      change |(β (j.1 + 2)) ^ 2 * ((K + 1 : ℕ) : ℝ) * x₁ ^ (j.1 + 2) -
          (β (j.1 + 2)) ^ 2 * (K : ℝ) * RK ^ (j.1 + 2)| ≤
        3 * (((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2)
      rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hinner :
          |((K : ℝ) + 1) * (x₁ ^ (j.1 + 2) - RK ^ (j.1 + 2)) + RK ^ (j.1 + 2)| ≤
            3 * ((j.1 : ℝ) + 2) := by
        calc |((K : ℝ) + 1) * (x₁ ^ (j.1 + 2) - RK ^ (j.1 + 2)) + RK ^ (j.1 + 2)|
            ≤ |((K : ℝ) + 1) * (x₁ ^ (j.1 + 2) - RK ^ (j.1 + 2))| + |RK ^ (j.1 + 2)| :=
              abs_add_le _ _
          _ = ((K : ℝ) + 1) * |x₁ ^ (j.1 + 2) - RK ^ (j.1 + 2)| + |RK ^ (j.1 + 2)| := by
              rw [abs_mul, abs_of_pos hK1pos]
          _ ≤ ((K : ℝ) + 1) * (((j.1 : ℝ) + 2) * (2 / ((K : ℝ) + 1))) + 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hpow_diff hK1pos.le) hRK_pow
          _ = 2 * ((j.1 : ℝ) + 2) + 1 := by field_simp [hK1pos.ne']
          _ ≤ 3 * ((j.1 : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) j.1]
      calc (β (j.1 + 2)) ^ 2 *
            |((K : ℝ) + 1) * (x₁ ^ (j.1 + 2) - RK ^ (j.1 + 2)) + RK ^ (j.1 + 2)|
          ≤ (β (j.1 + 2)) ^ 2 * (3 * ((j.1 : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
        _ = 3 * (((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2) := by ring
    have hcomp := abs_integral_logSumExp_sub_le b0 hX1_gauss hEX1 hX2_gauss hEX2 hcov_diff
    have hI1 :
        (∫ g, Real.log (∑ p : S, Real.exp (b0 p + X1 g p)) ∂truncCouplingMeasure (K + 1) M) =
          ∫ g, Real.log (truncPartition (K + 1) M β h g) ∂truncCouplingMeasure (K + 1) M :=
      integral_congr_ae (.of_forall fun g ↦ (hZ1 g).symm)
    have hI2 :
        (∫ g, Real.log (∑ p : S, Real.exp (b0 p + X2 g p)) ∂truncCouplingMeasure K M) =
          Real.log (2 * Real.cosh h) +
            ∫ g, Real.log (truncPartition K M β h g) ∂truncCouplingMeasure K M := by
      rw [integral_congr_ae (.of_forall fun g ↦ (hZ2 g).symm),
        integral_add (integrable_const _) (integrable_log_truncPartition K M β h),
        integral_const, probReal_univ, one_smul]
    change |(∫ g, Real.log (∑ p : S, Real.exp (b0 p + X1 g p))
          ∂truncCouplingMeasure (K + 1) M) -
        (∫ g, Real.log (∑ p : S, Real.exp (b0 p + X2 g p)) ∂truncCouplingMeasure K M)| ≤
      3 * pSpinCovDeriv (pSpinTruncWeights M β) 1 at hcomp
    rw [hI1, hI2] at hcomp
    have htri :
        |(∫ g, Real.log (truncPartition (K + 1) M β h g) ∂truncCouplingMeasure (K + 1) M) -
          (∫ g, Real.log (truncPartition K M β h g) ∂truncCouplingMeasure K M)| ≤
          |(∫ g, Real.log (truncPartition (K + 1) M β h g) ∂truncCouplingMeasure (K + 1) M) -
            (Real.log (2 * Real.cosh h) +
              ∫ g, Real.log (truncPartition K M β h g) ∂truncCouplingMeasure K M)| +
          |Real.log (2 * Real.cosh h)| := by
      have hid :
          (∫ g, Real.log (truncPartition (K + 1) M β h g) ∂truncCouplingMeasure (K + 1) M) -
            (∫ g, Real.log (truncPartition K M β h g) ∂truncCouplingMeasure K M) =
          ((∫ g, Real.log (truncPartition (K + 1) M β h g) ∂truncCouplingMeasure (K + 1) M) -
            (Real.log (2 * Real.cosh h) +
              ∫ g, Real.log (truncPartition K M β h g) ∂truncCouplingMeasure K M)) +
            Real.log (2 * Real.cosh h) := by ring
      rw [hid]
      exact abs_add_le _ _
    rw [abs_of_nonneg hlog_cosh_nn] at htri
    linarith

lemma abs_integral_log_truncPartition_le (K M : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    |∫ g, Real.log (truncPartition K M β h g) ∂truncCouplingMeasure K M| ≤
      (K : ℝ) * (Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    let S (n : ℕ) : ℝ := ∫ g, Real.log (truncPartition n M β h g) ∂truncCouplingMeasure n M
    have hstep := abs_integral_log_truncPartition_succ_sub_le K M β h
    change |S (K + 1) - S K| ≤
      Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1 at hstep
    calc |S (K + 1)| = |(S (K + 1) - S K) + S K| := by ring_nf
      _ ≤ |S (K + 1) - S K| + |S K| := abs_add_le _ _
      _ ≤ (Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1) +
          (K : ℝ) * (Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1) :=
          add_le_add hstep ih
      _ = ((K + 1 : ℕ) : ℝ) *
          (Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1) := by
          push_cast; ring

lemma abs_integral_log_truncPartition_sub_le (M : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    ∀ m n : ℕ, m ≤ n →
      |(∫ g, Real.log (truncPartition n M β h g) ∂truncCouplingMeasure n M) -
        (∫ g, Real.log (truncPartition m M β h g) ∂truncCouplingMeasure m M)| ≤
        ((n - m : ℕ) : ℝ) *
          (Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1)
  | m, n, hmn => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hsub : m + d - m = d := by omega
    rw [hsub]
    clear hmn hsub
    induction d with
    | zero => simp
    | succ d ih =>
      let S (k : ℕ) : ℝ := ∫ g, Real.log (truncPartition k M β h g) ∂truncCouplingMeasure k M
      have hstep := abs_integral_log_truncPartition_succ_sub_le (m + d) M β h
      change |S (m + d + 1) - S (m + d)| ≤
        Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1 at hstep
      calc |S (m + (d + 1)) - S m|
          = |(S (m + d + 1) - S (m + d)) + (S (m + d) - S m)| := by
              rw [Nat.add_assoc]; ring_nf
        _ ≤ |S (m + d + 1) - S (m + d)| + |S (m + d) - S m| := abs_add_le _ _
        _ ≤ (Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1) +
            (d : ℝ) * (Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1) :=
            add_le_add hstep ih
        _ = ((d + 1 : ℕ) : ℝ) *
            (Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1) := by
            push_cast; ring

lemma abs_pSpinFreeEnergy_trunc_le {K : ℕ} (hK : 1 ≤ K) (M : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    |pSpinFreeEnergy (Measure.infinitePi fun _ : PSpinCouplingIndex K ↦ gaussianReal 0 1)
        (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h| ≤
      Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have heq := integral_trunc_log_partition_eq hK M β h
  have hF :
      pSpinFreeEnergy (Measure.infinitePi fun _ : PSpinCouplingIndex K ↦ gaussianReal 0 1)
          (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h =
        (K : ℝ)⁻¹ * ∫ g, Real.log (truncPartition K M β h g) ∂truncCouplingMeasure K M := by
    have heq' :
        (∫ g, Real.log (truncPartition K M β h g) ∂truncCouplingMeasure K M) =
          (K : ℝ) * pSpinFreeEnergy
            (Measure.infinitePi fun _ : PSpinCouplingIndex K ↦ gaussianReal 0 1)
            (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h := heq
    rw [heq', ← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]
  rw [hF, abs_mul, abs_of_nonneg (inv_nonneg.mpr hKpos.le)]
  calc (K : ℝ)⁻¹ * |∫ g, Real.log (truncPartition K M β h g) ∂truncCouplingMeasure K M|
      ≤ (K : ℝ)⁻¹ * ((K : ℝ) *
          (Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1)) :=
        mul_le_mul_of_nonneg_left (abs_integral_log_truncPartition_le K M β h) (by positivity)
    _ = Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1 := by
        rw [← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]

end TruncPartitionBounds

section MixedExtendedMeasures

/-- Product disorder measure `(truncCouplingMeasure (N + m) M).prod (pertCouplingMeasure N N)`. -/
noncomputable def mixedExtGZMeasure (N m M : ℕ) :
    Measure ((TruncCouplingIdx (N + m) M → ℝ) × (PertSpinIdx N N → ℝ)) :=
  (truncCouplingMeasure (N + m) M).prod (pertCouplingMeasure N N)

instance instIsProbabilityMeasureMixedExtGZMeasure (N m M : ℕ) :
    IsProbabilityMeasure (mixedExtGZMeasure N m M) := by
  rw [mixedExtGZMeasure]; infer_instance

/-- Joint disorder-and-perturbation-parameter measure on `(g, (z, u))`. -/
noncomputable def mixedExtJointMeasure (N m M : ℕ) :
    Measure ((TruncCouplingIdx (N + m) M → ℝ) × ((PertSpinIdx N N → ℝ) × (Fin N → ℝ))) :=
  (truncCouplingMeasure (N + m) M).prod ((pertCouplingMeasure N N).prod (pertParamMeasure N))

instance instIsProbabilityMeasureMixedExtJointMeasure (N m M : ℕ) :
    IsProbabilityMeasure (mixedExtJointMeasure N m M) := by
  rw [mixedExtJointMeasure]; infer_instance

lemma mixedExtOverlapLawAt_unitPsdOverlapCone_eq_one {N : ℕ} (hN : 1 ≤ N)
    (m M : ℕ) (β : ℕ → ℝ) (h : ℝ) (u : Fin N → ℝ) :
    (mixedExtOverlapLawAt N m M β h u : Measure OverlapArray) unitPsdOverlapCone = 1 :=
  genPertOverlapLawAt_unitPsdOverlapCone_eq_one hN (truncCouplingMeasure (N + m) M)
    (mixedExtH0 N m M β h) (measurable_mixedExtH0 N m M β h) pertExtSpinRestr u

lemma isReplicaOverlapLaw_mixedExtOverlapLawAt (N m M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (u : Fin N → ℝ) : IsReplicaOverlapLaw (mixedExtOverlapLawAt N m M β h u) :=
  isReplicaOverlapLaw_genPertOverlapLawAt N (truncCouplingMeasure (N + m) M)
    (mixedExtH0 N m M β h) (measurable_mixedExtH0 N m M β h) pertExtSpinRestr u

lemma continuous_mixedExtOverlapLawAt (N m M : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    Continuous (mixedExtOverlapLawAt N m M β h) :=
  continuous_genPertOverlapLawAt N (truncCouplingMeasure (N + m) M)
    (mixedExtH0 N m M β h) (measurable_mixedExtH0 N m M β h) pertExtSpinRestr

lemma integrable_log_mixedGenPert_joint (N m M : ℕ) (β : ℕ → ℝ) (h s : ℝ) :
    Integrable (fun ω :
        (TruncCouplingIdx (N + m) M → ℝ) × ((PertSpinIdx N N → ℝ) × (Fin N → ℝ)) ↦
      Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr s ω.2.2 ω.1 ω.2.1))
      (mixedExtJointMeasure N m M) := by
  let K : ℕ := N + m
  have hcont : Continuous (fun ω :
      (TruncCouplingIdx K M → ℝ) × ((PertSpinIdx N N → ℝ) × (Fin N → ℝ)) ↦
      Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr s ω.2.2 ω.1 ω.2.1)) := by
    refine Continuous.log ?_ fun ω ↦
      (genPertPartition_pos (mixedExtH0 N m M β h) pertExtSpinRestr s ω.2.2 ω.1 ω.2.1).ne'
    refine continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp ?_
    have h1 : Continuous (fun ω :
        (TruncCouplingIdx K M → ℝ) × ((PertSpinIdx N N → ℝ) × (Fin N → ℝ)) ↦
        mixedExtH0 N m M β h ω.1 σ) :=
      (continuous_mixedExtH0 N m M β h σ).comp continuous_fst
    have h2 : Continuous (fun ω :
        (TruncCouplingIdx K M → ℝ) × ((PertSpinIdx N N → ℝ) × (Fin N → ℝ)) ↦
        pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)) := by
      simp_rw [pertHamiltonian_def]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        (continuous_const.mul ((continuous_apply p).comp
          (continuous_snd.comp continuous_snd))).mul
          ((continuous_pertTermField p (pertExtSpinRestr σ)).comp
            (continuous_fst.comp continuous_snd)))
    exact h1.add h2
  let C (ω : (TruncCouplingIdx K M → ℝ) × ((PertSpinIdx N N → ℝ) × (Fin N → ℝ))) : ℝ :=
    ∑ p : TruncCouplingIdx K M,
        |β (p.1.1 + 2) / (K : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)| * |ω.1 p| +
      |h| * (K : ℝ) +
      |s| * ∑ p : Fin N, pertWeight p.1 * 2 *
        ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
          ∑ α : Fin (p.1 + 1) → Fin N, |ω.2.1 ⟨p, α⟩|)
  have hg_int (p : TruncCouplingIdx K M) :
      Integrable (fun ω :
          (TruncCouplingIdx K M → ℝ) × ((PertSpinIdx N N → ℝ) × (Fin N → ℝ)) ↦ |ω.1 p|)
        (mixedExtJointMeasure N m M) := by
    have hmp := measurePreserving_eval (fun _ : TruncCouplingIdx K M ↦ gaussianReal 0 1) p
    have h1 :
        Integrable (fun g : TruncCouplingIdx K M → ℝ ↦ |g p|) (truncCouplingMeasure K M) :=
      (hmp.integrable_comp_of_integrable
        ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two)).abs
    exact h1.comp_fst ((pertCouplingMeasure N N).prod (pertParamMeasure N))
  have hz_int (idx : PertSpinIdx N N) :
      Integrable (fun ω :
          (TruncCouplingIdx K M → ℝ) × ((PertSpinIdx N N → ℝ) × (Fin N → ℝ)) ↦ |ω.2.1 idx|)
        (mixedExtJointMeasure N m M) := by
    have hmp := measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) idx
    have h1 : Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z idx|) (pertCouplingMeasure N N) :=
      (hmp.integrable_comp_of_integrable
        ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two)).abs
    exact (h1.comp_fst (pertParamMeasure N)).comp_snd (truncCouplingMeasure K M)
  have hdom : Integrable (fun ω ↦ (K : ℝ) * Real.log 2 + C ω) (mixedExtJointMeasure N m M) := by
    refine (integrable_const _).add (((integrable_finsetSum Finset.univ fun p _ ↦
      (hg_int p).const_mul _).add (integrable_const _)).add ?_)
    exact (integrable_finsetSum Finset.univ fun p _ ↦
      ((integrable_finsetSum Finset.univ fun α _ ↦
        hz_int ⟨p, α⟩).const_mul _).const_mul _).const_mul _
  have hae_u : ∀ᵐ ω ∂mixedExtJointMeasure N m M, ∀ p : Fin N, ω.2.2 p ∈ Set.Icc (1 : ℝ) 2 := by
    have h1 : ∀ᵐ q : (PertSpinIdx N N → ℝ) × (Fin N → ℝ)
        ∂((pertCouplingMeasure N N).prod (pertParamMeasure N)),
        ∀ p : Fin N, q.2 p ∈ Set.Icc (1 : ℝ) 2 :=
      TauCeti.ae_of_ae_snd (ae_pertParamMeasure_mem N)
    exact TauCeti.ae_of_ae_snd (μ := truncCouplingMeasure K M) h1
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hae_u] with ω hu
  have hterm (σ : Fin K → Bool) :
      |mixedExtH0 N m M β h ω.1 σ + pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)| ≤
        C ω := by
    have hH : |truncPSpinHam K M β ω.1 σ| ≤
        ∑ p : TruncCouplingIdx K M,
          |β (p.1.1 + 2) / (K : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)| * |ω.1 p| := by
      rw [truncPSpinHam_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
      rw [abs_mul, abs_mul, Finset.abs_prod]
      simp [abs_isingSpin]
    have hmag : |h * ∑ i : Fin K, isingSpin (σ i)| ≤ |h| * (K : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])) (abs_nonneg _)
    have hpert : |pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)| ≤
        |s| * ∑ p : Fin N, pertWeight p.1 * 2 *
          ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            ∑ α : Fin (p.1 + 1) → Fin N, |ω.2.1 ⟨p, α⟩|) := by
      rw [pertHamiltonian_def, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pertWeight_nonneg p.1),
        abs_of_nonneg (by linarith [(hu p).1])]
      have hp_abs : |pertTermField p ω.2.1 (pertExtSpinRestr σ)| ≤
          (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            ∑ α : Fin (p.1 + 1) → Fin N, |ω.2.1 ⟨p, α⟩| := by
        rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]; simp [abs_isingSpin]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hu p).2 (pertWeight_nonneg p.1))
        hp_abs (abs_nonneg _) (mul_nonneg (pertWeight_nonneg p.1) (by norm_num))
    calc |mixedExtH0 N m M β h ω.1 σ + pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)|
        ≤ |truncPSpinHam K M β ω.1 σ| + |h * ∑ i : Fin K, isingSpin (σ i)| +
            |pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ C ω := add_le_add (add_le_add hH hmag) hpert
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlo : Real.exp (-C ω) ≤
        genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr s ω.2.2 ω.1 ω.2.1 := by
      rw [genPertPartition_def]
      exact (Real.exp_le_exp.mpr (neg_le_of_abs_le (hterm (fun _ ↦ true)))).trans
        (Finset.single_le_sum
          (f := fun σ ↦ Real.exp
            (mixedExtH0 N m M β h ω.1 σ + pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ _))
    have h1 := Real.log_le_log (Real.exp_pos (-C ω)) hlo
    rw [Real.log_exp] at h1
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  · have hup :
        genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr s ω.2.2 ω.1 ω.2.1 ≤
          (2 : ℝ) ^ K * Real.exp (C ω) := by
      rw [genPertPartition_def]
      exact (Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hterm σ))).trans_eq (by simp)
    exact (Real.log_le_log (genPertPartition_pos _ _ _ _ _ _) hup).trans_eq
      (by rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp])

theorem pertExt_sub_mixed_bounds {N : ℕ} (hN : 1 ≤ N) (m M : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    0 ≤ (∫ ω, Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
            (pertScale N) ω.2.2 ω.1 ω.2.1) ∂mixedExtJointMeasure N m M) -
          (∫ g, Real.log (truncPartition (N + m) M β h g) ∂truncCouplingMeasure (N + m) M) ∧
      (∫ ω, Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
            (pertScale N) ω.2.2 ω.1 ω.2.1) ∂mixedExtJointMeasure N m M) -
          (∫ g, Real.log (truncPartition (N + m) M β h g) ∂truncCouplingMeasure (N + m) M) ≤
        2 / 3 * (pertScale N) ^ 2 := by
  have hint_J := integrable_log_mixedGenPert_joint N m M β h (pertScale N)
  have hint_tr := integrable_log_truncPartition (N + m) M β h
  have hae_g_int : ∀ᵐ g ∂truncCouplingMeasure (N + m) M,
      Integrable (fun p : (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ↦
        Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
          (pertScale N) p.2 g p.1))
        ((pertCouplingMeasure N N).prod (pertParamMeasure N)) :=
    (integrable_prod_iff hint_J.aestronglyMeasurable).mp hint_J |>.1
  let Fg (g : TruncCouplingIdx (N + m) M → ℝ) : ℝ :=
    ∫ p : (PertSpinIdx N N → ℝ) × (Fin N → ℝ),
      Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
        (pertScale N) p.2 g p.1)
      ∂((pertCouplingMeasure N N).prod (pertParamMeasure N))
  have hint_Fg : Integrable Fg (truncCouplingMeasure (N + m) M) := hint_J.integral_prod_left
  have hJ_eq :
      (∫ ω, Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
            (pertScale N) ω.2.2 ω.1 ω.2.1) ∂mixedExtJointMeasure N m M) =
        ∫ g, Fg g ∂truncCouplingMeasure (N + m) M := by
    dsimp only [mixedExtJointMeasure, Fg]
    exact integral_prod _ hint_J
  have hFg_ae : ∀ᵐ g ∂truncCouplingMeasure (N + m) M,
      Real.log (truncPartition (N + m) M β h g) ≤ Fg g ∧
        Fg g ≤ Real.log (truncPartition (N + m) M β h g) + 2 / 3 * (pertScale N) ^ 2 := by
    filter_upwards [hae_g_int] with g hg_int
    have hFg_symm : Fg g = ∫ u, ∫ z,
        Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
          (pertScale N) u g z) ∂pertCouplingMeasure N N ∂pertParamMeasure N := by
      dsimp only [Fg]
      exact integral_prod_symm _ hg_int
    have hint_u : Integrable (fun u : Fin N → ℝ ↦
        ∫ z, Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
            (pertScale N) u g z) ∂pertCouplingMeasure N N)
        (pertParamMeasure N) := by
      let swapf : (Fin N → ℝ) × (PertSpinIdx N N → ℝ) → ℝ := fun q ↦
        Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
          (pertScale N) q.1 g q.2)
      have hswap : Integrable swapf ((pertParamMeasure N).prod (pertCouplingMeasure N N)) :=
        ((Measure.measurePreserving_swap).integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding).mp hg_int
      exact hswap.integral_prod_left
    have hae_u : ∀ᵐ u ∂pertParamMeasure N,
        Real.log (truncPartition (N + m) M β h g) ≤
          (∫ z, Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
              (pertScale N) u g z) ∂pertCouplingMeasure N N) ∧
        (∫ z, Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
              (pertScale N) u g z) ∂pertCouplingMeasure N N) ≤
          Real.log (truncPartition (N + m) M β h g) + 2 / 3 * (pertScale N) ^ 2 := by
      filter_upwards [ae_pertParamMeasure_mem N] with u hu
      have hbnd := integral_log_sum_exp_add_pert_bounds hN
        (fun τ : Fin (N + m) → Bool ↦ mixedExtH0 N m M β h g τ)
        pertExtSpinRestr (pertScale N) hu
      have hlog_eq :
          Real.log (∑ σ : Fin (N + m) → Bool, Real.exp (mixedExtH0 N m M β h g σ)) =
            Real.log (truncPartition (N + m) M β h g) := by
        congr 1
      have hz_eq :
          (∫ z, Real.log (∑ σ : Fin (N + m) → Bool,
              Real.exp (mixedExtH0 N m M β h g σ +
                pertHamiltonian (pertScale N) u z (pertExtSpinRestr σ)))
              ∂pertCouplingMeasure N N) =
            ∫ z, Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
                (pertScale N) u g z) ∂pertCouplingMeasure N N := by
        refine integral_congr_ae (.of_forall fun z ↦ congrArg Real.log ?_)
        rw [genPertPartition_def]
      rw [hlog_eq, hz_eq] at hbnd
      exact ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩
    rw [hFg_symm]
    constructor
    · have hm := integral_mono_ae (integrable_const _) hint_u (hae_u.mono fun _ h ↦ h.1)
      simpa only [integral_const, probReal_univ, one_smul] using hm
    · have hm := integral_mono_ae hint_u (integrable_const _) (hae_u.mono fun _ h ↦ h.2)
      simpa only [integral_const, probReal_univ, one_smul] using hm
  have hlo : (∫ g, Real.log (truncPartition (N + m) M β h g) ∂truncCouplingMeasure (N + m) M) ≤
      ∫ g, Fg g ∂truncCouplingMeasure (N + m) M :=
    integral_mono_ae hint_tr hint_Fg (hFg_ae.mono fun _ h ↦ h.1)
  have hhi : (∫ g, Fg g ∂truncCouplingMeasure (N + m) M) ≤
      (∫ g, Real.log (truncPartition (N + m) M β h g) ∂truncCouplingMeasure (N + m) M) +
        2 / 3 * (pertScale N) ^ 2 := by
    have hm := integral_mono_ae hint_Fg (hint_tr.add (integrable_const _))
      (hFg_ae.mono fun _ h ↦ h.2)
    have hadd :
        (∫ g, Real.log (truncPartition (N + m) M β h g) + 2 / 3 * (pertScale N) ^ 2
            ∂truncCouplingMeasure (N + m) M) =
          (∫ g, Real.log (truncPartition (N + m) M β h g) ∂truncCouplingMeasure (N + m) M) +
            2 / 3 * (pertScale N) ^ 2 := by
      rw [integral_add hint_tr (integrable_const _), integral_const, probReal_univ, one_smul]
    exact hm.trans_eq hadd
  rw [hJ_eq]
  exact ⟨sub_nonneg.mpr hlo, sub_le_iff_le_add'.mpr hhi⟩

end MixedExtendedMeasures

section MixedOneStepCavity

private lemma cov_prod_fst {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X Y : Ω₁ → ℝ} (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₁) :
    cov[fun ω : Ω₁ × Ω₂ ↦ X ω.1, fun ω : Ω₁ × Ω₂ ↦ Y ω.1; P₁.prod P₂] =
      cov[X, Y; P₁] := by
  have hX' : AEStronglyMeasurable X ((P₁.prod P₂).map Prod.fst) := by
    rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]; exact hX.aestronglyMeasurable
  have hY' : AEStronglyMeasurable Y ((P₁.prod P₂).map Prod.fst) := by
    rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]; exact hY.aestronglyMeasurable
  rw [← covariance_map_fun hX' hY' measurable_fst.aemeasurable,
    (measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]

private lemma cov_prod_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X Y : Ω₂ → ℝ} (hX : AEMeasurable X P₂) (hY : AEMeasurable Y P₂) :
    cov[fun ω : Ω₁ × Ω₂ ↦ X ω.2, fun ω : Ω₁ × Ω₂ ↦ Y ω.2; P₁.prod P₂] =
      cov[X, Y; P₂] := by
  have hX' : AEStronglyMeasurable X ((P₁.prod P₂).map Prod.snd) := by
    rw [(measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]; exact hX.aestronglyMeasurable
  have hY' : AEStronglyMeasurable Y ((P₁.prod P₂).map Prod.snd) := by
    rw [(measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]; exact hY.aestronglyMeasurable
  rw [← covariance_map_fun hX' hY' measurable_snd.aemeasurable,
    (measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]

private lemma continuous_genPertWeight_gz {N m M : ℕ} (β : ℕ → ℝ) (h s : ℝ)
    (u : Fin N → ℝ) (τ : Fin (N + m) → Bool) :
    Continuous (fun q : (TruncCouplingIdx (N + m) M → ℝ) × (PertSpinIdx N N → ℝ) ↦
      genPertWeight (mixedExtH0 N m M β h) pertExtSpinRestr s u q.1 q.2 τ) := by
  have hnum : Continuous (fun q : (TruncCouplingIdx (N + m) M → ℝ) × (PertSpinIdx N N → ℝ) ↦
      Real.exp (mixedExtH0 N m M β h q.1 τ +
        pertHamiltonian s u q.2 (pertExtSpinRestr τ))) := by
    refine Real.continuous_exp.comp
      (((continuous_mixedExtH0 N m M β h τ).comp continuous_fst).add ?_)
    simp_rw [pertHamiltonian_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      continuous_const.mul ((continuous_pertTermField p (pertExtSpinRestr τ)).comp
        continuous_snd))
  have hden : Continuous (fun q : (TruncCouplingIdx (N + m) M → ℝ) × (PertSpinIdx N N → ℝ) ↦
      genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr s u q.1 q.2) := by
    rw [show genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr s u =
        fun g z ↦ ∑ σ : Fin (N + m) → Bool, Real.exp (mixedExtH0 N m M β h g σ +
          pertHamiltonian s u z (pertExtSpinRestr σ)) by rfl]
    refine continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp
      (((continuous_mixedExtH0 N m M β h σ).comp continuous_fst).add ?_)
    simp_rw [pertHamiltonian_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      continuous_const.mul ((continuous_pertTermField p (pertExtSpinRestr σ)).comp
        continuous_snd))
  exact hnum.div hden fun q ↦
    (genPertPartition_pos (mixedExtH0 N m M β h) pertExtSpinRestr s u q.1 q.2).ne'

/-- **One-step mixed-$p$-spin cavity polynomial upper bound** for `mixedExtOverlapLawAt`:
at effective truncated weights `effTruncWeights (N + m) β`, the expectation of
`mixedCavityPolyMap M β h L Pz Py` is bounded above by the `(g, z)`-annealed log-partition
increment plus `4 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * (m + 1) / N` and the
polynomial/Gaussian-tail truncation error. -/
theorem integral_mixedCavityPolyMap_mixedExtOverlapLawAt_le
    {N : ℕ} (hN : 1 ≤ N) (m M : ℕ) (β : ℕ → ℝ) (h : ℝ) (u : Fin N → ℝ)
    {L : ℝ} (hL : 0 ≤ L) {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ x ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval x - Real.log x| < εz)
    (hPy : ∀ x ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval x - Real.log x| < εy) :
    let vZ := pSpinCovDeriv (pSpinTruncWeights M β) 1
    let vY := pSpinCovTheta (pSpinTruncWeights M β) 1
    (∫ Q, mixedCavityPolyMap M β h L Pz Py Q
        ∂(mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h u : Measure OverlapArray)) ≤
      ((∫ q, Real.log (genPertPartition (mixedExtH0 N (m + 1) M β h) pertExtSpinRestr
            (pertScale N) u q.1 q.2) ∂mixedExtGZMeasure N (m + 1) M) -
        ∫ q, Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
            (pertScale N) u q.1 q.2) ∂mixedExtGZMeasure N m M) +
        (4 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) +
          (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
            8 * Real.exp (-L / 2 + 9 / 2 * vY))) := by
  dsimp only
  let K : ℕ := N + m
  let β_eff : ℕ → ℝ := effTruncWeights K β
  let Q := (TruncCouplingIdx K M → ℝ) × (PertSpinIdx N N → ℝ)
  let P : Measure Q := mixedExtGZMeasure N m M
  let P' : Measure ((MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ)) :=
    (mixedLimZMeasure N M).prod (truncCouplingMeasure N M)
  let e : (Fin K → Bool) → Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    fun τ ↦ pertSpinBallVec N (pertExtSpinRestr τ)
  let w : Q → (Fin K → Bool) → ℝ :=
    fun q τ ↦ genPertWeight (mixedExtH0 N m M β_eff h) pertExtSpinRestr (pertScale N) u q.1 q.2 τ
  let Z_lim : ((MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ)) → (Fin K → Bool) → ℝ :=
    fun ω' τ ↦ mixedLimZ N M β ω'.1 (pertExtSpinRestr τ)
  let Y_lim : ((MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ)) → (Fin K → Bool) → ℝ :=
    fun ω' τ ↦ mixedLimY N M β ω'.2 (pertExtSpinRestr τ)
  have hw_nn (q : Q) (τ : Fin K → Bool) : 0 ≤ w q τ :=
    genPertWeight_nonneg _ _ _ _ _ _ _
  have hw_sum (q : Q) : ∑ τ : Fin K → Bool, w q τ = 1 :=
    sum_genPertWeight _ _ _ _ _ _
  have hw_meas (τ : Fin K → Bool) : Measurable (fun q : Q ↦ w q τ) :=
    (continuous_genPertWeight_gz β_eff h (pertScale N) u τ).measurable
  have hG_eq (q : Q) :
      (genPertGibbsMeasure (mixedExtH0 N m M β_eff h) pertExtSpinRestr (pertScale N) u q.1 q.2 :
          Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) =
        ∑ τ : Fin K → Bool, ENNReal.ofReal (w q τ) • Measure.dirac (e τ) :=
    genPertGibbsMeasure_toMeasure_eq _ _ _ _ _ _
  have hZ_lim_cont (τ : Fin K → Bool) :
      Continuous (fun ω' : (MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ) ↦ Z_lim ω' τ) := by
    change Continuous fun ω' : (MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ) ↦
      mixedLimZ N M β ω'.1 (pertExtSpinRestr τ)
    exact continuous_finsetSum Finset.univ fun p _ ↦
      (continuous_const.mul ((continuous_apply p).comp continuous_fst)).mul continuous_const
  have hY_lim_cont (τ : Fin K → Bool) :
      Continuous (fun ω' : (MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ) ↦ Y_lim ω' τ) := by
    change Continuous fun ω' : (MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ) ↦
      mixedLimY N M β ω'.2 (pertExtSpinRestr τ)
    exact continuous_finsetSum Finset.univ fun p _ ↦
      (continuous_const.mul ((continuous_apply p).comp continuous_snd)).mul continuous_const
  let L_restr : ((Fin N → Bool) → ℝ) →L[ℝ] ((Fin K → Bool) → ℝ) :=
    { toFun f τ := f (pertExtSpinRestr τ)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := continuous_pi fun τ ↦ continuous_apply (pertExtSpinRestr τ) }
  have hZ_lim_gauss : HasGaussianLaw Z_lim P' :=
    hasGaussianLaw_prod_fst ((hasGaussianLaw_mixedLimZ N M β).map_fun L_restr)
  have hY_lim_gauss : HasGaussianLaw Y_lim P' :=
    hasGaussianLaw_prod_snd ((hasGaussianLaw_mixedLimY N M β).map_fun L_restr)
  have hEZ_lim (τ : Fin K → Bool) : ∫ ω', Z_lim ω' τ ∂P' = 0 := by
    rw [integral_prod_symm _ ((hZ_lim_gauss.eval τ).integrable)]
    simp only [integral_const, probReal_univ, one_smul]
    exact integral_mixedLimZ N M β (pertExtSpinRestr τ)
  have hEY_lim (τ : Fin K → Bool) : ∫ ω', Y_lim ω' τ ∂P' = 0 := by
    rw [integral_prod _ ((hY_lim_gauss.eval τ).integrable)]
    simp only [integral_const, probReal_univ, one_smul]
    exact integral_mixedLimY N M β (pertExtSpinRestr τ)
  have hcovZ_lim (τ₁ τ₂ : Fin K → Bool) :
      cov[fun ω' ↦ Z_lim ω' τ₁, fun ω' ↦ Z_lim ω' τ₂; P'] =
        pSpinCovDeriv (pSpinTruncWeights M β)
          ⟪(e τ₁ : EuclideanSpace ℝ (Fin N)), (e τ₂ : EuclideanSpace ℝ (Fin N))⟫_ℝ := by
    dsimp only [Z_lim, P']
    rw [cov_prod_fst ((hasGaussianLaw_mixedLimZ N M β).eval (pertExtSpinRestr τ₁)).aemeasurable
        ((hasGaussianLaw_mixedLimZ N M β).eval (pertExtSpinRestr τ₂)).aemeasurable,
      cov_mixedLimZ hN M β (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂),
      inner_pertSpinBallVec hN (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂), pSpinOverlap_def]
  have hcovY_lim (τ₁ τ₂ : Fin K → Bool) :
      cov[fun ω' ↦ Y_lim ω' τ₁, fun ω' ↦ Y_lim ω' τ₂; P'] =
        pSpinCovTheta (pSpinTruncWeights M β)
          ⟪(e τ₁ : EuclideanSpace ℝ (Fin N)), (e τ₂ : EuclideanSpace ℝ (Fin N))⟫_ℝ := by
    dsimp only [Y_lim, P']
    rw [cov_prod_snd ((hasGaussianLaw_mixedLimY N M β).eval (pertExtSpinRestr τ₁)).aemeasurable
        ((hasGaussianLaw_mixedLimY N M β).eval (pertExtSpinRestr τ₂)).aemeasurable,
      cov_mixedLimY hN M β (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂),
      inner_pertSpinBallVec hN (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂), pSpinOverlap_def]
  have hbridge := abs_integral_mixedCavityPolyMap_sub_cavity_le P
    (fun q : Q ↦
      genPertGibbsMeasure (mixedExtH0 N m M β_eff h) pertExtSpinRestr (pertScale N) u q.1 q.2)
    (measurable_genPertGibbsMeasureAt (mixedExtH0 N m M β_eff h)
      (measurable_mixedExtH0 N m M β_eff h) pertExtSpinRestr (pertScale N) u)
    e w hw_nn hw_sum hw_meas hG_eq M β h hL hPz hPy
    (fun τ ↦ (hZ_lim_cont τ).measurable) hZ_lim_gauss hEZ_lim hcovZ_lim
    (fun τ ↦ (hY_lim_cont τ).measurable) hY_lim_gauss hEY_lim hcovY_lim
  have hlaw_eq :
      gibbsOverlapLaw P (fun q : Q ↦
          genPertGibbsMeasure (mixedExtH0 N m M β_eff h) pertExtSpinRestr (pertScale N) u q.1 q.2)
          (measurable_genPertGibbsMeasureAt (mixedExtH0 N m M β_eff h)
            (measurable_mixedExtH0 N m M β_eff h) pertExtSpinRestr (pertScale N) u) =
        mixedExtOverlapLawAt N m M β_eff h u := rfl
  rw [hlaw_eq] at hbridge
  let BZ (q : Q) : ℝ := ∫ ω',
    Real.log (∑ τ : Fin K → Bool, w q τ * (2 * Real.cosh (Z_lim ω' τ + h))) ∂P'
  let BY (q : Q) : ℝ := ∫ ω',
    Real.log (∑ τ : Fin K → Bool, w q τ * Real.exp (Y_lim ω' τ)) ∂P'
  have hfBZ_int : Integrable (fun p :
      Q × ((MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ)) ↦
      Real.log (∑ τ : Fin K → Bool, w p.1 τ * (2 * Real.cosh (Z_lim p.2 τ + h))))
      (P.prod P') := by
    have hcont : Continuous (fun p :
        Q × ((MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ)) ↦
        Real.log (∑ τ : Fin K → Bool, w p.1 τ * (2 * Real.cosh (Z_lim p.2 τ + h)))) :=
      Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
        ((continuous_genPertWeight_gz β_eff h (pertScale N) u τ).comp continuous_fst).mul
          (continuous_const.mul (Real.continuous_cosh.comp
            (((hZ_lim_cont τ).comp continuous_snd).add continuous_const))))
        fun p ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos
          (div_pos (Real.exp_pos _)
            (genPertPartition_pos (mixedExtH0 N m M β_eff h) pertExtSpinRestr
              (pertScale N) u p.1.1 p.1.2))
          (by linarith [Real.one_le_cosh (Z_lim p.2 τ + h)])) Finset.univ_nonempty).ne'
    have hdom : Integrable (fun p :
        Q × ((MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ)) ↦
        Real.log 2 + |h| + ∑ τ : Fin K → Bool, |Z_lim p.2 τ|) (P.prod P') :=
      (integrable_const _).add (integrable_finsetSum Finset.univ fun τ _ ↦
        ((hZ_lim_gauss.eval τ).integrable.norm.comp_snd P))
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_sum_mul_two_cosh_le' (hw_nn p.1) (hw_sum p.1) h (Z_lim p.2)
  have hfBY_int : Integrable (fun p :
      Q × ((MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ)) ↦
      Real.log (∑ τ : Fin K → Bool, w p.1 τ * Real.exp (Y_lim p.2 τ))) (P.prod P') := by
    have hcont : Continuous (fun p :
        Q × ((MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ)) ↦
        Real.log (∑ τ : Fin K → Bool, w p.1 τ * Real.exp (Y_lim p.2 τ))) :=
      Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
        ((continuous_genPertWeight_gz β_eff h (pertScale N) u τ).comp continuous_fst).mul
          (Real.continuous_exp.comp ((hY_lim_cont τ).comp continuous_snd)))
        fun p ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos
          (div_pos (Real.exp_pos _)
            (genPertPartition_pos (mixedExtH0 N m M β_eff h) pertExtSpinRestr
              (pertScale N) u p.1.1 p.1.2))
          (Real.exp_pos _)) Finset.univ_nonempty).ne'
    have hdom : Integrable (fun p :
        Q × ((MixedLimZIdx N M → ℝ) × (TruncCouplingIdx N M → ℝ)) ↦
        ∑ τ : Fin K → Bool, |Y_lim p.2 τ|) (P.prod P') :=
      integrable_finsetSum Finset.univ fun τ _ ↦
        ((hY_lim_gauss.eval τ).integrable.norm.comp_snd P)
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_sum_mul_exp_le' (hw_nn p.1) (hw_sum p.1) (Y_lim p.2)
  have hBZ_int : Integrable BZ P := hfBZ_int.integral_prod_left
  have hBY_int : Integrable BY P := hfBY_int.integral_prod_left
  have hae_BZ := ((integrable_prod_iff' hBZ_int.aestronglyMeasurable).mp hBZ_int).1
  have hae_BY := ((integrable_prod_iff' hBY_int.aestronglyMeasurable).mp hBY_int).1
  let Z1 (z : PertSpinIdx N N → ℝ) : ℝ :=
    ∫ g, Real.log (genPertPartition (mixedExtH0 N (m + 1) M β h) pertExtSpinRestr
      (pertScale N) u g z) ∂truncCouplingMeasure (N + (m + 1)) M
  let Z0 (z : PertSpinIdx N N → ℝ) : ℝ :=
    ∫ g, Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
      (pertScale N) u g z) ∂truncCouplingMeasure K M
  let Zeff (z : PertSpinIdx N N → ℝ) : ℝ :=
    ∫ g', Real.log (genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
      (pertScale N) u g' z) ∂truncCouplingMeasure K M
  have hz_succ_cmp (z : PertSpinIdx N N → ℝ) :
      |Z1 z - (Zeff z + ∫ g', BZ (g', z) ∂truncCouplingMeasure K M)| ≤
        2 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) := by
    let SZ := (Fin K → Bool) × Bool
    let bZ (p : SZ) : ℝ :=
      h * ∑ i : Fin K, isingSpin (p.1 i) + h * isingSpin p.2 +
        pertHamiltonian (pertScale N) u z (pertExtSpinRestr p.1)
    let XZ (g : TruncCouplingIdx (K + 1) M → ℝ) (p : SZ) : ℝ :=
      truncPSpinHam (K + 1) M β g (Fin.snoc p.1 p.2)
    let LZ : ((Fin (K + 1) → Bool) → ℝ) →L[ℝ] (SZ → ℝ) :=
      { toFun f p := f (Fin.snoc p.1 p.2)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := continuous_pi fun p : SZ ↦
          @continuous_apply (Fin (K + 1) → Bool) (fun _ ↦ ℝ) _ (Fin.snoc p.1 p.2) }
    have hXZ_gauss : HasGaussianLaw XZ (truncCouplingMeasure (K + 1) M) :=
      (hasGaussianLaw_truncPSpinHam (K + 1) M β).map_fun LZ
    have hEXZ (p : SZ) : ∫ g, XZ g p ∂truncCouplingMeasure (K + 1) M = 0 :=
      integral_truncPSpinHam (K + 1) M β (Fin.snoc p.1 p.2)
    let PZ : Measure ((TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ)) :=
      (truncCouplingMeasure K M).prod (mixedLimZMeasure N M)
    let YZ (ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ)) (p : SZ) : ℝ :=
      truncPSpinHam K M β_eff ω.1 p.1 +
        isingSpin p.2 * mixedLimZ N M β ω.2 (pertExtSpinRestr p.1)
    let L_left : ((Fin K → Bool) → ℝ) →L[ℝ] (SZ → ℝ) :=
      { toFun f p := f p.1
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := continuous_pi fun p ↦ continuous_apply p.1 }
    let L_right : ((Fin N → Bool) → ℝ) →L[ℝ] (SZ → ℝ) :=
      { toFun f p := isingSpin p.2 * f (pertExtSpinRestr p.1)
        map_add' _ _ := by ext p; simp [mul_add]
        map_smul' c f := by ext p; simp; ring
        cont := continuous_pi fun p ↦
          continuous_const.mul (continuous_apply (pertExtSpinRestr p.1)) }
    have hYZ_gauss : HasGaussianLaw YZ PZ :=
      hasGaussianLaw_prod_add ((hasGaussianLaw_truncPSpinHam K M β_eff).map_fun L_left)
        ((hasGaussianLaw_mixedLimZ N M β).map_fun L_right)
    have hEYZ (p : SZ) : ∫ ω, YZ ω p ∂PZ = 0 := by
      change ∫ ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ),
        (truncPSpinHam K M β_eff ω.1 p.1 +
          isingSpin p.2 * mixedLimZ N M β ω.2 (pertExtSpinRestr p.1)) ∂PZ = 0
      have hi1 : Integrable (fun ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ) ↦
          truncPSpinHam K M β_eff ω.1 p.1) PZ :=
        ((hasGaussianLaw_truncPSpinHam K M β_eff).eval p.1).integrable.comp_fst
          (mixedLimZMeasure N M)
      have hi2 : Integrable (fun ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ) ↦
          isingSpin p.2 * mixedLimZ N M β ω.2 (pertExtSpinRestr p.1)) PZ :=
        (((hasGaussianLaw_mixedLimZ N M β).eval
          (pertExtSpinRestr p.1)).integrable.const_mul _).comp_snd (truncCouplingMeasure K M)
      rw [integral_add hi1 hi2]
      have hI1 : (∫ ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ),
          truncPSpinHam K M β_eff ω.1 p.1 ∂PZ) = 0 := by
        rw [integral_prod _ hi1]
        simp [integral_truncPSpinHam]
      have hI2 : (∫ ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ),
          isingSpin p.2 * mixedLimZ N M β ω.2 (pertExtSpinRestr p.1) ∂PZ) = 0 := by
        rw [integral_prod_symm _ hi2]
        simp [integral_const, probReal_univ, integral_const_mul, integral_mixedLimZ]
      rw [hI1, hI2, add_zero]
    have hcov_diff (p₁ p₂ : SZ) :
        |cov[fun g ↦ XZ g p₁, fun g ↦ XZ g p₂; truncCouplingMeasure (K + 1) M] -
          cov[fun ω ↦ YZ ω p₁, fun ω ↦ YZ ω p₂; PZ]| ≤
          2 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) := by
      have h1 :
          cov[fun ω ↦ YZ ω p₁, fun ω ↦ YZ ω p₂; PZ] =
            cov[fun g' ↦ truncPSpinHam K M β_eff g' p₁.1,
              fun g' ↦ truncPSpinHam K M β_eff g' p₂.1; truncCouplingMeasure K M] +
            (isingSpin p₁.2 * isingSpin p₂.2) *
              cov[fun rc ↦ mixedLimZ N M β rc (pertExtSpinRestr p₁.1),
                fun rc ↦ mixedLimZ N M β rc (pertExtSpinRestr p₂.1); mixedLimZMeasure N M] := by
        have hYZ1 : (fun ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ) ↦ YZ ω p₁) =
            fun ω ↦ L_left (truncPSpinHam K M β_eff ω.1) p₁ +
              L_right (mixedLimZ N M β ω.2) p₁ := rfl
        have hYZ2 : (fun ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ) ↦ YZ ω p₂) =
            fun ω ↦ L_left (truncPSpinHam K M β_eff ω.1) p₂ +
              L_right (mixedLimZ N M β ω.2) p₂ := rfl
        rw [hYZ1, hYZ2, cov_prod_add
          ((hasGaussianLaw_truncPSpinHam K M β_eff).map_fun L_left)
          ((hasGaussianLaw_mixedLimZ N M β).map_fun L_right) p₁ p₂]
        simp_rw [L_left, L_right, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          covariance_const_mul_left, covariance_const_mul_right]
        ring
      rw [h1]
      exact abs_cov_succ_sub_le hN m M β p₁ p₂
    have hcomp := abs_integral_logSumExp_sub_le bZ hXZ_gauss hEXZ hYZ_gauss hEYZ hcov_diff
    have hI1 :
        (∫ g, Real.log (∑ p : SZ, Real.exp (bZ p + XZ g p))
            ∂truncCouplingMeasure (K + 1) M) = Z1 z := by
      dsimp only [Z1]
      refine integral_congr_ae (.of_forall fun g ↦ congrArg Real.log ?_)
      rw [genPertPartition_def]
      refine Fintype.sum_equiv (snocEquiv K) _ _ fun p ↦ congrArg Real.exp ?_
      rw [snocEquiv_apply, mixedExtH0_def]
      erw [sum_isingSpin_snoc', pertExtSpinRestr_snoc]
      dsimp only [bZ, XZ]
      change _ = truncPSpinHam (K + 1) M β g (Fin.snoc p.1 p.2) +
        h * (∑ i : Fin K, isingSpin (p.1 i) + isingSpin p.2) +
        pertHamiltonian (pertScale N) u z (pertExtSpinRestr p.1)
      ring
    have hsplit_pt (ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ)) :
        Real.log (∑ p : SZ, Real.exp (bZ p + YZ ω p)) =
          Real.log (genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
            (pertScale N) u ω.1 z) +
          Real.log (∑ τ : Fin K → Bool, w (ω.1, z) τ *
            (2 * Real.cosh (mixedLimZ N M β ω.2 (pertExtSpinRestr τ) + h))) := by
      have hw_pos (τ : Fin K → Bool) : 0 < w (ω.1, z) τ :=
        div_pos (Real.exp_pos _)
          (genPertPartition_pos (mixedExtH0 N m M β_eff h) pertExtSpinRestr
            (pertScale N) u ω.1 z)
      have hsum :
          ∑ p : SZ, Real.exp (bZ p + YZ ω p) =
            genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
              (pertScale N) u ω.1 z *
              ∑ τ : Fin K → Bool, w (ω.1, z) τ *
                (2 * Real.cosh (mixedLimZ N M β ω.2 (pertExtSpinRestr τ) + h)) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have hZ_ne := (genPertPartition_pos (mixedExtH0 N m M β_eff h) pertExtSpinRestr
          (pertScale N) u ω.1 z).ne'
        have hexp (b : Bool) :
            Real.exp (bZ (τ, b) + YZ ω (τ, b)) =
              genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
                (pertScale N) u ω.1 z * w (ω.1, z) τ *
                Real.exp (isingSpin b * (mixedLimZ N M β ω.2 (pertExtSpinRestr τ) + h)) := by
          have hwe :
              genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
                  (pertScale N) u ω.1 z * w (ω.1, z) τ =
                Real.exp (mixedExtH0 N m M β_eff h ω.1 τ +
                  pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)) := by
            dsimp only [w]; rw [genPertWeight_def]
            exact mul_div_cancel₀ _ hZ_ne
          rw [hwe, ← Real.exp_add]
          congr 1; dsimp only [bZ, YZ]; rw [mixedExtH0_def]; ring
        simp_rw [hexp, mul_assoc, ← Finset.mul_sum, Fintype.sum_bool, isingSpin_true,
          isingSpin_false, one_mul, neg_one_mul, Real.cosh_eq]
        ring
      have hZ_pos := genPertPartition_pos (mixedExtH0 N m M β_eff h) pertExtSpinRestr
        (pertScale N) u ω.1 z
      have hC_pos : 0 < ∑ τ : Fin K → Bool, w (ω.1, z) τ *
          (2 * Real.cosh (mixedLimZ N M β ω.2 (pertExtSpinRestr τ) + h)) :=
        Finset.sum_pos (fun τ _ ↦ mul_pos (hw_pos τ)
          (by linarith [Real.one_le_cosh (mixedLimZ N M β ω.2 (pertExtSpinRestr τ) + h)]))
          Finset.univ_nonempty
      rw [hsum, Real.log_mul hZ_pos.ne' hC_pos.ne']
    have hint_Z : Integrable (fun ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ) ↦
        Real.log (genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
          (pertScale N) u ω.1 z)) PZ :=
      (integrable_log_mixedGenPert_g N m M β_eff h (pertScale N) u z).comp_fst
        (mixedLimZMeasure N M)
    have hint_YZ := integrable_log_sum_exp_of_hasGaussianLaw bZ hYZ_gauss
    have hint_C : Integrable (fun ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ) ↦
        Real.log (∑ τ : Fin K → Bool, w (ω.1, z) τ *
          (2 * Real.cosh (mixedLimZ N M β ω.2 (pertExtSpinRestr τ) + h)))) PZ := by
      have heq_sub :
          (fun ω : (TruncCouplingIdx K M → ℝ) × (MixedLimZIdx N M → ℝ) ↦
            Real.log (∑ τ : Fin K → Bool, w (ω.1, z) τ *
              (2 * Real.cosh (mixedLimZ N M β ω.2 (pertExtSpinRestr τ) + h)))) =
            fun ω ↦ Real.log (∑ p : SZ, Real.exp (bZ p + YZ ω p)) -
              Real.log (genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
                (pertScale N) u ω.1 z) := by
        ext ω; linarith [hsplit_pt ω]
      rw [heq_sub]
      exact hint_YZ.sub hint_Z
    have hI2 :
        (∫ ω, Real.log (∑ p : SZ, Real.exp (bZ p + YZ ω p)) ∂PZ) =
          Zeff z + ∫ g', BZ (g', z) ∂truncCouplingMeasure K M := by
      rw [integral_congr_ae (.of_forall hsplit_pt), integral_add hint_Z hint_C]
      have hZ_eq :
          (∫ ω, Real.log (genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
              (pertScale N) u ω.1 z) ∂PZ) = Zeff z := by
        rw [integral_prod _ hint_Z]; simp [Zeff, integral_const, probReal_univ]
      have hC_eq :
          (∫ ω, Real.log (∑ τ : Fin K → Bool, w (ω.1, z) τ *
              (2 * Real.cosh (mixedLimZ N M β ω.2 (pertExtSpinRestr τ) + h))) ∂PZ) =
            ∫ g', BZ (g', z) ∂truncCouplingMeasure K M := by
        rw [integral_prod _ hint_C]
        refine integral_congr_ae (.of_forall fun g' ↦ ?_)
        dsimp only [BZ, P', Z_lim]
        symm
        refine (integral_prod _ (by
          have hint_rc : Integrable (fun rc : MixedLimZIdx N M → ℝ ↦
              Real.log (∑ τ : Fin K → Bool, w (g', z) τ *
                (2 * Real.cosh (mixedLimZ N M β rc (pertExtSpinRestr τ) + h))))
              (mixedLimZMeasure N M) := by
            have hc : Continuous (fun rc : MixedLimZIdx N M → ℝ ↦
                Real.log (∑ τ : Fin K → Bool, w (g', z) τ *
                  (2 * Real.cosh (mixedLimZ N M β rc (pertExtSpinRestr τ) + h)))) :=
              Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
                continuous_const.mul (continuous_const.mul (Real.continuous_cosh.comp
                  ((continuous_finsetSum Finset.univ fun p _ ↦
                    (continuous_const.mul (continuous_apply p)).mul continuous_const).add
                    continuous_const))))
                fun rc ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos
                  (div_pos (Real.exp_pos _)
                    (genPertPartition_pos _ _ _ _ _ _))
                  (by linarith [(Real.one_le_cosh
                    (mixedLimZ N M β rc (pertExtSpinRestr τ) + h))])) Finset.univ_nonempty).ne'
            have hd : Integrable (fun rc : MixedLimZIdx N M → ℝ ↦
                Real.log 2 + |h| + ∑ τ : Fin K → Bool,
                  |mixedLimZ N M β rc (pertExtSpinRestr τ)|) (mixedLimZMeasure N M) :=
              (integrable_const _).add (integrable_finsetSum Finset.univ fun τ _ ↦
                ((hasGaussianLaw_mixedLimZ N M β).eval (pertExtSpinRestr τ)).integrable.norm)
            exact hd.mono' hc.aestronglyMeasurable (.of_forall fun rc ↦ by
              rw [Real.norm_eq_abs]
              exact abs_log_sum_mul_two_cosh_le' (hw_nn (g', z)) (hw_sum (g', z)) h _)
          exact hint_rc.comp_fst (truncCouplingMeasure N M))).trans ?_
        simp [integral_const, probReal_univ]
      rw [hZ_eq, hC_eq]
    rw [hI1, hI2] at hcomp
    exact hcomp
  have hz_curr_cmp (z : PertSpinIdx N N → ℝ) :
      |Z0 z - (Zeff z + ∫ g', BY (g', z) ∂truncCouplingMeasure K M)| ≤
        2 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) := by
    let SY := Fin K → Bool
    let bY (τ : SY) : ℝ :=
      h * ∑ i : Fin K, isingSpin (τ i) + pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)
    let XY (g : TruncCouplingIdx K M → ℝ) (τ : SY) : ℝ := truncPSpinHam K M β g τ
    have hXY_gauss : HasGaussianLaw XY (truncCouplingMeasure K M) :=
      hasGaussianLaw_truncPSpinHam K M β
    have hEXY (τ : SY) : ∫ g, XY g τ ∂truncCouplingMeasure K M = 0 :=
      integral_truncPSpinHam K M β τ
    let PY : Measure ((TruncCouplingIdx K M → ℝ) × (TruncCouplingIdx N M → ℝ)) :=
      (truncCouplingMeasure K M).prod (truncCouplingMeasure N M)
    let YY (ω : (TruncCouplingIdx K M → ℝ) × (TruncCouplingIdx N M → ℝ)) (τ : SY) : ℝ :=
      truncPSpinHam K M β_eff ω.1 τ + mixedLimY N M β ω.2 (pertExtSpinRestr τ)
    let L_id : ((Fin K → Bool) → ℝ) →L[ℝ] (SY → ℝ) := ContinuousLinearMap.id ℝ (SY → ℝ)
    let L_restr' : ((Fin N → Bool) → ℝ) →L[ℝ] (SY → ℝ) := L_restr
    have hYY_gauss : HasGaussianLaw YY PY :=
      hasGaussianLaw_prod_add ((hasGaussianLaw_truncPSpinHam K M β_eff).map_fun L_id)
        ((hasGaussianLaw_mixedLimY N M β).map_fun L_restr')
    have hEYY (τ : SY) : ∫ ω, YY ω τ ∂PY = 0 := by
      have hi1 : Integrable (fun ω : (TruncCouplingIdx K M → ℝ) × (TruncCouplingIdx N M → ℝ) ↦
          truncPSpinHam K M β_eff ω.1 τ) PY :=
        ((hasGaussianLaw_truncPSpinHam K M β_eff).eval τ).integrable.comp_fst
          (truncCouplingMeasure N M)
      have hi2 : Integrable (fun ω : (TruncCouplingIdx K M → ℝ) × (TruncCouplingIdx N M → ℝ) ↦
          mixedLimY N M β ω.2 (pertExtSpinRestr τ)) PY :=
        ((hasGaussianLaw_mixedLimY N M β).eval
          (pertExtSpinRestr τ)).integrable.comp_snd (truncCouplingMeasure K M)
      rw [integral_add hi1 hi2, integral_prod _ hi1, integral_prod_symm _ hi2]
      simp [integral_truncPSpinHam, integral_mixedLimY]
    have hcov_diff (τ₁ τ₂ : SY) :
        |cov[fun g ↦ XY g τ₁, fun g ↦ XY g τ₂; truncCouplingMeasure K M] -
          cov[fun ω ↦ YY ω τ₁, fun ω ↦ YY ω τ₂; PY]| ≤
          2 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) := by
      have h1 :
          cov[fun ω ↦ YY ω τ₁, fun ω ↦ YY ω τ₂; PY] =
            cov[fun g' ↦ truncPSpinHam K M β_eff g' τ₁,
              fun g' ↦ truncPSpinHam K M β_eff g' τ₂; truncCouplingMeasure K M] +
            cov[fun y ↦ mixedLimY N M β y (pertExtSpinRestr τ₁),
              fun y ↦ mixedLimY N M β y (pertExtSpinRestr τ₂); truncCouplingMeasure N M] :=
        cov_prod_add ((hasGaussianLaw_truncPSpinHam K M β_eff).map_fun L_id)
          ((hasGaussianLaw_mixedLimY N M β).map_fun L_restr') τ₁ τ₂
      rw [h1]
      exact abs_cov_curr_sub_le hN m M β τ₁ τ₂
    have hcomp := abs_integral_logSumExp_sub_le bY hXY_gauss hEXY hYY_gauss hEYY hcov_diff
    have hI1 :
        (∫ g, Real.log (∑ τ : SY, Real.exp (bY τ + XY g τ)) ∂truncCouplingMeasure K M) =
          Z0 z := by
      dsimp only [Z0]
      refine integral_congr_ae (.of_forall fun g ↦ congrArg Real.log ?_)
      rw [genPertPartition_def]
      refine Finset.sum_congr rfl fun τ _ ↦ congrArg Real.exp ?_
      dsimp only [bY, XY]; rw [mixedExtH0_def]; ring
    have hsplit_pt (ω : (TruncCouplingIdx K M → ℝ) × (TruncCouplingIdx N M → ℝ)) :
        Real.log (∑ τ : SY, Real.exp (bY τ + YY ω τ)) =
          Real.log (genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
            (pertScale N) u ω.1 z) +
          Real.log (∑ τ : SY, w (ω.1, z) τ *
            Real.exp (mixedLimY N M β ω.2 (pertExtSpinRestr τ))) := by
      have hw_pos (τ : SY) : 0 < w (ω.1, z) τ :=
        div_pos (Real.exp_pos _)
          (genPertPartition_pos (mixedExtH0 N m M β_eff h) pertExtSpinRestr
            (pertScale N) u ω.1 z)
      have hsum :
          ∑ τ : SY, Real.exp (bY τ + YY ω τ) =
            genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
              (pertScale N) u ω.1 z *
              ∑ τ : SY, w (ω.1, z) τ * Real.exp (mixedLimY N M β ω.2 (pertExtSpinRestr τ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have hZ_ne := (genPertPartition_pos (mixedExtH0 N m M β_eff h) pertExtSpinRestr
          (pertScale N) u ω.1 z).ne'
        have hwe : genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
            (pertScale N) u ω.1 z * w (ω.1, z) τ =
            Real.exp (mixedExtH0 N m M β_eff h ω.1 τ +
              pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)) := by
          dsimp only [w]; rw [genPertWeight_def]
          exact mul_div_cancel₀ _ hZ_ne
        rw [← mul_assoc, hwe, ← Real.exp_add]
        congr 1; dsimp only [bY, YY]; rw [mixedExtH0_def]; ring
      have hZ_pos := genPertPartition_pos (mixedExtH0 N m M β_eff h) pertExtSpinRestr
        (pertScale N) u ω.1 z
      have hC_pos : 0 < ∑ τ : SY, w (ω.1, z) τ *
          Real.exp (mixedLimY N M β ω.2 (pertExtSpinRestr τ)) :=
        Finset.sum_pos (fun τ _ ↦ mul_pos (hw_pos τ) (Real.exp_pos _)) Finset.univ_nonempty
      rw [hsum, Real.log_mul hZ_pos.ne' hC_pos.ne']
    have hint_Z : Integrable (fun ω : (TruncCouplingIdx K M → ℝ) × (TruncCouplingIdx N M → ℝ) ↦
        Real.log (genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
          (pertScale N) u ω.1 z)) PY :=
      (integrable_log_mixedGenPert_g N m M β_eff h (pertScale N) u z).comp_fst
        (truncCouplingMeasure N M)
    have hint_YY := integrable_log_sum_exp_of_hasGaussianLaw bY hYY_gauss
    have hint_C : Integrable (fun ω : (TruncCouplingIdx K M → ℝ) × (TruncCouplingIdx N M → ℝ) ↦
        Real.log (∑ τ : SY, w (ω.1, z) τ *
          Real.exp (mixedLimY N M β ω.2 (pertExtSpinRestr τ)))) PY := by
      have heq_sub :
          (fun ω : (TruncCouplingIdx K M → ℝ) × (TruncCouplingIdx N M → ℝ) ↦
            Real.log (∑ τ : SY, w (ω.1, z) τ *
              Real.exp (mixedLimY N M β ω.2 (pertExtSpinRestr τ)))) =
            fun ω ↦ Real.log (∑ τ : SY, Real.exp (bY τ + YY ω τ)) -
              Real.log (genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
                (pertScale N) u ω.1 z) := by
        ext ω; linarith [hsplit_pt ω]
      rw [heq_sub]
      exact hint_YY.sub hint_Z
    have hI2 :
        (∫ ω, Real.log (∑ τ : SY, Real.exp (bY τ + YY ω τ)) ∂PY) =
          Zeff z + ∫ g', BY (g', z) ∂truncCouplingMeasure K M := by
      rw [integral_congr_ae (.of_forall hsplit_pt), integral_add hint_Z hint_C]
      have hZ_eq :
          (∫ ω, Real.log (genPertPartition (mixedExtH0 N m M β_eff h) pertExtSpinRestr
              (pertScale N) u ω.1 z) ∂PY) = Zeff z := by
        rw [integral_prod _ hint_Z]; simp [Zeff, integral_const, probReal_univ]
      have hC_eq :
          (∫ ω, Real.log (∑ τ : SY, w (ω.1, z) τ *
              Real.exp (mixedLimY N M β ω.2 (pertExtSpinRestr τ))) ∂PY) =
            ∫ g', BY (g', z) ∂truncCouplingMeasure K M := by
        rw [integral_prod _ hint_C]
        refine integral_congr_ae (.of_forall fun g' ↦ ?_)
        dsimp only [BY, P', Y_lim]
        symm
        refine (integral_prod_symm _ (by
          have hint_y : Integrable (fun y : TruncCouplingIdx N M → ℝ ↦
              Real.log (∑ τ : SY, w (g', z) τ *
                Real.exp (mixedLimY N M β y (pertExtSpinRestr τ))))
              (truncCouplingMeasure N M) := by
            have hc : Continuous (fun y : TruncCouplingIdx N M → ℝ ↦
                Real.log (∑ τ : SY, w (g', z) τ *
                  Real.exp (mixedLimY N M β y (pertExtSpinRestr τ)))) :=
              Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
                continuous_const.mul (Real.continuous_exp.comp
                  (continuous_finsetSum Finset.univ fun p _ ↦
                    (continuous_const.mul (continuous_apply p)).mul continuous_const)))
                fun y ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos
                  (div_pos (Real.exp_pos _) (genPertPartition_pos _ _ _ _ _ _))
                  (Real.exp_pos _)) Finset.univ_nonempty).ne'
            have hd : Integrable (fun y : TruncCouplingIdx N M → ℝ ↦
                ∑ τ : SY, |mixedLimY N M β y (pertExtSpinRestr τ)|)
                (truncCouplingMeasure N M) :=
              integrable_finsetSum Finset.univ fun τ _ ↦
                ((hasGaussianLaw_mixedLimY N M β).eval (pertExtSpinRestr τ)).integrable.norm
            exact hd.mono' hc.aestronglyMeasurable (.of_forall fun y ↦ by
              rw [Real.norm_eq_abs]
              exact abs_log_sum_mul_exp_le' (hw_nn (g', z)) (hw_sum (g', z)) _)
          exact hint_y.comp_snd (mixedLimZMeasure N M))).trans ?_
        simp [integral_const, probReal_univ]; rfl
      rw [hZ_eq, hC_eq]
    rw [hI1, hI2] at hcomp
    exact hcomp
  have hint_succ_gz := integrable_log_mixedGenPert_gz N (m + 1) M β h (pertScale N) u
  have hint_curr_gz := integrable_log_mixedGenPert_gz N m M β h (pertScale N) u
  have hint_Z1 : Integrable Z1 (pertCouplingMeasure N N) := hint_succ_gz.integral_prod_right
  have hint_Z0 : Integrable Z0 (pertCouplingMeasure N N) := hint_curr_gz.integral_prod_right
  have hint_BZ_z : Integrable (fun z ↦ ∫ g', BZ (g', z) ∂truncCouplingMeasure K M)
      (pertCouplingMeasure N N) := hBZ_int.integral_prod_right
  have hint_BY_z : Integrable (fun z ↦ ∫ g', BY (g', z) ∂truncCouplingMeasure K M)
      (pertCouplingMeasure N N) := hBY_int.integral_prod_right
  have hcomp_pt (z : PertSpinIdx N N → ℝ) :
      (∫ g', BZ (g', z) ∂truncCouplingMeasure K M) -
        (∫ g', BY (g', z) ∂truncCouplingMeasure K M) ≤
        (Z1 z - Z0 z) +
          4 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) := by
    have h1 := (abs_le.mp (hz_succ_cmp z)).1
    have h2 := (abs_le.mp (hz_curr_cmp z)).2
    have h4 : 4 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) =
        2 * (2 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ)) := by
      ring
    linarith
  have hcomp_z :
      (∫ q, (BZ q - BY q) ∂P) ≤
        ((∫ q, Real.log (genPertPartition (mixedExtH0 N (m + 1) M β h) pertExtSpinRestr
              (pertScale N) u q.1 q.2) ∂mixedExtGZMeasure N (m + 1) M) -
          ∫ q, Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
              (pertScale N) u q.1 q.2) ∂mixedExtGZMeasure N m M) +
          4 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) := by
    have h1 : (∫ q, Real.log (genPertPartition (mixedExtH0 N (m + 1) M β h) pertExtSpinRestr
          (pertScale N) u q.1 q.2) ∂mixedExtGZMeasure N (m + 1) M) =
        ∫ z, Z1 z ∂pertCouplingMeasure N N := integral_prod_symm _ hint_succ_gz
    have h2 : (∫ q, Real.log (genPertPartition (mixedExtH0 N m M β h) pertExtSpinRestr
          (pertScale N) u q.1 q.2) ∂mixedExtGZMeasure N m M) =
        ∫ z, Z0 z ∂pertCouplingMeasure N N := integral_prod_symm _ hint_curr_gz
    have hB : (∫ q, (BZ q - BY q) ∂P) =
        ∫ z, ((∫ g', BZ (g', z) ∂truncCouplingMeasure K M) -
          (∫ g', BY (g', z) ∂truncCouplingMeasure K M)) ∂pertCouplingMeasure N N := by
      refine (integral_prod_symm (fun q : Q ↦ BZ q - BY q) (hBZ_int.sub hBY_int)).trans
        (integral_congr_ae ?_)
      filter_upwards [hae_BZ, hae_BY] with z hzZ hzY
      exact integral_sub hzZ hzY
    rw [h1, h2, hB]
    have hm :
        (∫ z, ((∫ g', BZ (g', z) ∂truncCouplingMeasure K M) -
            (∫ g', BY (g', z) ∂truncCouplingMeasure K M)) ∂pertCouplingMeasure N N) ≤
          ∫ z, ((Z1 z - Z0 z) +
            4 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ))
            ∂pertCouplingMeasure N N :=
      integral_mono (hint_BZ_z.sub hint_BY_z)
        ((hint_Z1.sub hint_Z0).add (integrable_const _)) hcomp_pt
    have hadd_eq :
        (∫ z, ((Z1 z - Z0 z) +
            4 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ))
            ∂pertCouplingMeasure N N) =
          (∫ z, (Z1 z - Z0 z) ∂pertCouplingMeasure N N) +
            4 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) := by
      have hadd := integral_add (hint_Z1.sub hint_Z0)
        (integrable_const
          (4 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ)))
        (μ := pertCouplingMeasure N N)
      simpa [integral_const, probReal_univ] using hadd
    have hsub_eq : (∫ z, (Z1 z - Z0 z) ∂pertCouplingMeasure N N) =
        (∫ z, Z1 z ∂pertCouplingMeasure N N) - (∫ z, Z0 z ∂pertCouplingMeasure N N) :=
      integral_sub hint_Z1 hint_Z0
    exact hm.trans_eq (by rw [hadd_eq, hsub_eq])
  have hB_le :
      (∫ Q, mixedCavityPolyMap M β h L Pz Py Q
          ∂(mixedExtOverlapLawAt N m M β_eff h u : Measure OverlapArray)) ≤
        (∫ q, (BZ q - BY q) ∂P) +
          (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * pSpinCovDeriv (pSpinTruncWeights M β) 1) +
            8 * Real.exp (-L / 2 + 9 / 2 * pSpinCovTheta (pSpinTruncWeights M β) 1)) := by
    dsimp only at hbridge
    have h1 := (abs_le.mp hbridge).2
    have hB_eq :
        ∫ q, (BZ q - BY q) ∂P =
          (∫ q, BZ q ∂P) - ∫ q, BY q ∂P := integral_sub hBZ_int hBY_int
    change _ ≤ _ at h1
    linarith
  linarith

private lemma integral_u_integral_gz_log_mixedGenPert (N k M : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    Integrable (fun u : Fin N → ℝ ↦
        ∫ q, Real.log (genPertPartition (mixedExtH0 N k M β h) pertExtSpinRestr
          (pertScale N) u q.1 q.2) ∂mixedExtGZMeasure N k M) (pertParamMeasure N) ∧
      (∫ u, (∫ q, Real.log (genPertPartition (mixedExtH0 N k M β h) pertExtSpinRestr
          (pertScale N) u q.1 q.2) ∂mixedExtGZMeasure N k M) ∂pertParamMeasure N) =
        ∫ ω, Real.log (genPertPartition (mixedExtH0 N k M β h) pertExtSpinRestr
          (pertScale N) ω.2.2 ω.1 ω.2.1) ∂mixedExtJointMeasure N k M := by
  have hint_J := integrable_log_mixedGenPert_joint N k M β h (pertScale N)
  have hmp := measurePreserving_prodAssoc
    (truncCouplingMeasure (N + k) M) (pertCouplingMeasure N N) (pertParamMeasure N)
  let f : ((TruncCouplingIdx (N + k) M → ℝ) × (PertSpinIdx N N → ℝ)) × (Fin N → ℝ) → ℝ :=
    fun qu ↦ Real.log (genPertPartition (mixedExtH0 N k M β h) pertExtSpinRestr
      (pertScale N) qu.2 qu.1.1 qu.1.2)
  have hint_qu : Integrable f ((mixedExtGZMeasure N k M).prod (pertParamMeasure N)) :=
    hmp.integrable_comp_of_integrable hint_J
  refine ⟨hint_qu.integral_prod_right, ?_⟩
  rw [← integral_prod_symm f hint_qu]
  exact (hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding
    (fun ω ↦ Real.log (genPertPartition (mixedExtH0 N k M β h) pertExtSpinRestr
      (pertScale N) ω.2.2 ω.1 ω.2.1)))

private lemma integrable_u_integral_mixedCavityPolyMap (N m M : ℕ) (β : ℕ → ℝ) (h L : ℝ)
    (Pz Py : ℝ[X]) :
    Integrable (fun u : Fin N → ℝ ↦
      ∫ Q, mixedCavityPolyMap M β h L Pz Py Q
        ∂(mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h u : Measure OverlapArray))
      (pertParamMeasure N) := by
  have hcont : Continuous (fun u : Fin N → ℝ ↦
      ∫ Q, mixedCavityPolyMap M β h L Pz Py Q
        ∂(mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h u : Measure OverlapArray)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (mixedCavityPolyMap M β h L Pz Py)).comp
      (continuous_mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h)
  refine Integrable.of_bound hcont.aestronglyMeasurable (cavityPolyBound h L Pz Py)
    (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  have hint_Q : Integrable (fun Q ↦ mixedCavityPolyMap M β h L Pz Py Q)
      (mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h u : Measure OverlapArray) :=
    (mixedCavityPolyMap M β h L Pz Py).integrable _
  calc |∫ Q, mixedCavityPolyMap M β h L Pz Py Q
          ∂(mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h u : Measure OverlapArray)|
      ≤ ∫ Q, |mixedCavityPolyMap M β h L Pz Py Q|
          ∂(mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h u : Measure OverlapArray) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun Q ↦ mixedCavityPolyMap M β h L Pz Py Q)
          (μ := (mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h u : Measure OverlapArray))
    _ ≤ ∫ _Q, cavityPolyBound h L Pz Py
          ∂(mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h u : Measure OverlapArray) :=
        integral_mono hint_Q.abs (integrable_const _)
          (fun Q ↦ abs_mixedCavityPolyMap_le M β h L Pz Py Q)
    _ = cavityPolyBound h L Pz Py := by simp [integral_const, probReal_univ]

/-- Mesoscopic block telescoping bound for `mixedCavityPolyMap` averaged over `m < cavStepSize N`
and uniform perturbation parameters `u`. -/
lemma sum_integral_mixedCavityPolyMap_block_le {N : ℕ} (hN : 1 ≤ N)
    (hM : 1 ≤ cavStepSize N) (M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {L : ℝ} (hL : 0 ≤ L) {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ u ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval u - Real.log u| < εz)
    (hPy : ∀ u ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval u - Real.log u| < εy) :
    let vZ := pSpinCovDeriv (pSpinTruncWeights M β) 1
    let vY := pSpinCovTheta (pSpinTruncWeights M β) 1
    let ξ2 := pSpinCovSecondDeriv (pSpinTruncWeights M β) 1
    (∑ m ∈ Finset.range (cavStepSize N),
      ∫ u, (∫ Q, mixedCavityPolyMap M β h L Pz Py Q
          ∂(mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h u : Measure OverlapArray))
        ∂pertParamMeasure N) ≤
      ((∫ g, Real.log (truncPartition (N + cavStepSize N) M β h g)
          ∂truncCouplingMeasure (N + cavStepSize N) M) -
        (∫ g, Real.log (truncPartition N M β h g) ∂truncCouplingMeasure N M)) +
      (cavStepSize N : ℝ) *
        (2 / 3 * ((pertScale N) ^ 2 / (cavStepSize N : ℝ)) +
          4 * ξ2 * ((cavStepSize N : ℝ) / (N : ℝ)) +
          (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
            8 * Real.exp (-L / 2 + 9 / 2 * vY))) := by
  dsimp only
  let vZ := pSpinCovDeriv (pSpinTruncWeights M β) 1
  let vY := pSpinCovTheta (pSpinTruncWeights M β) 1
  let ξ2 := pSpinCovSecondDeriv (pSpinTruncWeights M β) 1
  have hξ2_nn : 0 ≤ ξ2 := by
    dsimp only [ξ2]; rw [pSpinCovSecondDeriv_trunc_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  let err : ℝ := εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
    8 * Real.exp (-L / 2 + 9 / 2 * vY)
  let F (k : ℕ) : ℝ :=
    ∫ ω, Real.log (genPertPartition (mixedExtH0 N k M β h) pertExtSpinRestr
      (pertScale N) ω.2.2 ω.1 ω.2.1) ∂mixedExtJointMeasure N k M
  have hstep (m : ℕ) (hm : m ∈ Finset.range (cavStepSize N)) :
      (∫ u, (∫ Q, mixedCavityPolyMap M β h L Pz Py Q
          ∂(mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h u : Measure OverlapArray))
        ∂pertParamMeasure N) ≤
        (F (m + 1) - F m) + (4 * ξ2 * ((cavStepSize N : ℝ) / (N : ℝ)) + err) := by
    obtain ⟨hint1, heq1⟩ := integral_u_integral_gz_log_mixedGenPert N (m + 1) M β h
    obtain ⟨hint0, heq0⟩ := integral_u_integral_gz_log_mixedGenPert N m M β h
    let f1 (u : Fin N → ℝ) := ∫ q, Real.log (genPertPartition (mixedExtH0 N (m + 1) M β h)
      pertExtSpinRestr (pertScale N) u q.1 q.2) ∂mixedExtGZMeasure N (m + 1) M
    let f0 (u : Fin N → ℝ) := ∫ q, Real.log (genPertPartition (mixedExtH0 N m M β h)
      pertExtSpinRestr (pertScale N) u q.1 q.2) ∂mixedExtGZMeasure N m M
    let c : ℝ := 4 * ξ2 * ((m : ℝ) + 1) / (N : ℝ) + err
    have hmono :
        (∫ u, (∫ Q, mixedCavityPolyMap M β h L Pz Py Q
            ∂(mixedExtOverlapLawAt N m M (effTruncWeights (N + m) β) h u : Measure OverlapArray))
          ∂pertParamMeasure N) ≤ ∫ u, (f1 u - f0 u) + c ∂pertParamMeasure N :=
      integral_mono (integrable_u_integral_mixedCavityPolyMap N m M β h L Pz Py)
        ((hint1.sub hint0).add (integrable_const c))
        (fun u ↦ integral_mixedCavityPolyMap_mixedExtOverlapLawAt_le hN m M β h u hL hPz hPy)
    have hadd_eq : (∫ u, ((f1 u - f0 u) + c) ∂pertParamMeasure N) =
        (∫ u, (f1 u - f0 u) ∂pertParamMeasure N) + c := by
      simpa [integral_const, probReal_univ] using
        integral_add (hint1.sub hint0) (integrable_const c) (μ := pertParamMeasure N)
    have hsub_eq : (∫ u, (f1 u - f0 u) ∂pertParamMeasure N) =
        (∫ u, f1 u ∂pertParamMeasure N) - (∫ u, f0 u ∂pertParamMeasure N) :=
      integral_sub hint1 hint0
    have hm_le : (m : ℝ) + 1 ≤ (cavStepSize N : ℝ) := by
      exact_mod_cast (Finset.mem_range.mp hm : m + 1 ≤ cavStepSize N)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have herr_step : 4 * ξ2 * ((m : ℝ) + 1) / (N : ℝ) ≤
        4 * ξ2 * ((cavStepSize N : ℝ) / (N : ℝ)) := by rw [mul_div_assoc]; gcongr
    have hmono' := hmono.trans_eq (by rw [hadd_eq, hsub_eq, heq1, heq0])
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_range_sub F (cavStepSize N), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hpertM : 0 ≤ F (cavStepSize N) -
      (∫ g, Real.log (truncPartition (N + cavStepSize N) M β h g)
        ∂truncCouplingMeasure (N + cavStepSize N) M) ∧
      F (cavStepSize N) -
      (∫ g, Real.log (truncPartition (N + cavStepSize N) M β h g)
        ∂truncCouplingMeasure (N + cavStepSize N) M) ≤ 2 / 3 * (pertScale N) ^ 2 :=
    pertExt_sub_mixed_bounds hN (cavStepSize N) M β h
  have hpert0 : 0 ≤ F 0 - (∫ g, Real.log (truncPartition N M β h g) ∂truncCouplingMeasure N M) ∧
      F 0 - (∫ g, Real.log (truncPartition N M β h g) ∂truncCouplingMeasure N M) ≤
        2 / 3 * (pertScale N) ^ 2 := by
    simpa only [F, Nat.add_zero] using pertExt_sub_mixed_bounds hN 0 M β h
  have hMpos : (0 : ℝ) < (cavStepSize N : ℝ) := Nat.cast_pos.mpr hM
  have hscale_eq : (cavStepSize N : ℝ) * (2 / 3 * ((pertScale N) ^ 2 / (cavStepSize N : ℝ))) =
      2 / 3 * (pertScale N) ^ 2 := by field_simp [hMpos.ne']
  linarith
end MixedOneStepCavity
end ProbabilityTheory
