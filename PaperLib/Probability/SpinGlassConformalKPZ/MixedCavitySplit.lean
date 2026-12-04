module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraPoincare
public import PaperLib.Probability.SpinGlassConformalKPZ.MixedCavityEval
public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedSplit

import PaperLib.Probability.SpinGlassConformalKPZ.MixedParisiUpper
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Truncated Mixed $p$-Spin Cavity Splitting and Uniform Poincaré Bound

Constructs the truncated mixed $p$-spin extended perturbed system
`(mixedExtH0, truncCouplingMeasure)` on `Fin (N + m) → Bool`, establishes:
1. Exact identification of the unperturbed annealed log-partition with `pSpinFreeEnergy` at
   truncated weights `pSpinTruncWeights M β`.
2. Uniform Gaussian–Poincaré variance bound `variance_mixedGenPert_le` (independent of `N`,
   `m ≤ N`, and `|u r| ≤ 3`).
3. One-step Gaussian covariance comparison (`abs_cov_succ_sub_le`, `abs_cov_curr_sub_le`)
   comparing `(N + m + 1)` and `(N + m)` to the $N$-spin limiting cavity fields
   `mixedLimZ` and `mixedLimY`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace Polynomial

namespace ProbabilityTheory

section TruncatedDisorderAndFields

/-- Standard Gaussian product measure on truncated couplings `TruncCouplingIdx N M → ℝ`. -/
noncomputable def truncCouplingMeasure (N M : ℕ) : Measure (TruncCouplingIdx N M → ℝ) :=
  Measure.pi fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1

lemma truncCouplingMeasure_def (N M : ℕ) :
    truncCouplingMeasure N M = Measure.pi fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1 := rfl

instance instIsProbabilityMeasureTruncCouplingMeasure (N M : ℕ) :
    IsProbabilityMeasure (truncCouplingMeasure N M) := by
  rw [truncCouplingMeasure_def]
  infer_instance

/-- Truncated mixed $p$-spin Hamiltonian up to order `M + 1` at weights `β` on `Fin K → Bool`. -/
noncomputable def truncPSpinHam (K M : ℕ) (β : ℕ → ℝ) (g : TruncCouplingIdx K M → ℝ)
    (τ : Fin K → Bool) : ℝ :=
  ∑ p : TruncCouplingIdx K M,
    (β (p.1.1 + 2) / (K : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) * g p *
      ∏ r : Fin (p.1.1 + 2), isingSpin (τ (p.2 r))

lemma truncPSpinHam_def (K M : ℕ) (β : ℕ → ℝ) (g : TruncCouplingIdx K M → ℝ)
    (τ : Fin K → Bool) :
    truncPSpinHam K M β g τ = ∑ p : TruncCouplingIdx K M,
      (β (p.1.1 + 2) / (K : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) * g p *
        ∏ r : Fin (p.1.1 + 2), isingSpin (τ (p.2 r)) := rfl

/-- Rescaled effective weights `β_p * (K / (K + 1))^((p - 1) / 2)` for the one-step cavity
splitting from size `K + 1` to `K`. -/
noncomputable def effTruncWeights (K : ℕ) (β : ℕ → ℝ) (p : ℕ) : ℝ :=
  β p * ((K : ℝ) / ((K : ℝ) + 1)) ^ (((p - 1 : ℕ) : ℝ) / 2)

lemma effTruncWeights_sq_eq (K : ℕ) (β : ℕ → ℝ) (j : ℕ) :
    (effTruncWeights K β (j + 2)) ^ 2 =
      (β (j + 2)) ^ 2 * ((K : ℝ) / ((K : ℝ) + 1)) ^ (j + 1) := by
  dsimp only [effTruncWeights]
  rw [mul_pow, show j + 2 - 1 = j + 1 by omega]
  have hnonneg : 0 ≤ (K : ℝ) / ((K : ℝ) + 1) := by positivity
  rw [← Real.rpow_natCast (((K : ℝ) / ((K : ℝ) + 1)) ^ _) 2, ← Real.rpow_mul hnonneg]
  have hexp : (((j + 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = ((j + 1 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]

lemma effTruncWeights_sq_le (K : ℕ) (β : ℕ → ℝ) (p : ℕ) :
    (effTruncWeights K β p) ^ 2 ≤ (β p) ^ 2 := by
  dsimp only [effTruncWeights]
  rw [mul_pow]
  have hnonneg : 0 ≤ (K : ℝ) / ((K : ℝ) + 1) := by positivity
  have hle1 : (K : ℝ) / ((K : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hrpow_le1 : ((K : ℝ) / ((K : ℝ) + 1)) ^ (((p - 1 : ℕ) : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one hnonneg hle1 (by positivity)
  have hsq_le1 : (((K : ℝ) / ((K : ℝ) + 1)) ^ (((p - 1 : ℕ) : ℝ) / 2)) ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr
      ⟨by linarith [Real.rpow_nonneg hnonneg (((p - 1 : ℕ) : ℝ) / 2)], hrpow_le1⟩)
  exact mul_le_of_le_one_right (sq_nonneg _) hsq_le1

/-- Base Hamiltonian `truncPSpinHam (N + m) M β g τ + h ∑_i τ_i` on `(N + m)` Ising spins. -/
noncomputable def mixedExtH0 (N m M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (g : TruncCouplingIdx (N + m) M → ℝ) (τ : Fin (N + m) → Bool) : ℝ :=
  truncPSpinHam (N + m) M β g τ + h * ∑ i : Fin (N + m), isingSpin (τ i)

lemma mixedExtH0_def (N m M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (g : TruncCouplingIdx (N + m) M → ℝ) (τ : Fin (N + m) → Bool) :
    mixedExtH0 N m M β h g τ =
      truncPSpinHam (N + m) M β g τ + h * ∑ i : Fin (N + m), isingSpin (τ i) := rfl

lemma continuous_mixedExtH0 (N m M : ℕ) (β : ℕ → ℝ) (h : ℝ) (τ : Fin (N + m) → Bool) :
    Continuous (fun g : TruncCouplingIdx (N + m) M → ℝ ↦ mixedExtH0 N m M β h g τ) := by
  refine (continuous_finsetSum Finset.univ fun p _ ↦ ?_).add continuous_const
  exact (continuous_const.mul (continuous_apply p)).mul continuous_const

lemma measurable_mixedExtH0 (N m M : ℕ) (β : ℕ → ℝ) (h : ℝ) (τ : Fin (N + m) → Bool) :
    Measurable (fun g : TruncCouplingIdx (N + m) M → ℝ ↦ mixedExtH0 N m M β h g τ) :=
  (continuous_mixedExtH0 N m M β h τ).measurable

/-- Generalized perturbed overlap law for the truncated mixed $p$-spin model on
`N + m` spins. -/
noncomputable def mixedExtOverlapLawAt (N m M : ℕ) (β : ℕ → ℝ) (h : ℝ) (u : Fin N → ℝ) :
    ProbabilityMeasure OverlapArray :=
  genPertOverlapLawAt N (truncCouplingMeasure (N + m) M) (mixedExtH0 N m M β h)
    (measurable_mixedExtH0 N m M β h) pertExtSpinRestr u

@[simp] lemma effTruncWeights_zero_add_two (β : ℕ → ℝ) (k : ℕ) :
    effTruncWeights 0 β (k + 2) = 0 := by
  dsimp only [effTruncWeights]
  rw [Nat.cast_zero, zero_div, show k + 2 - 1 = k + 1 by omega,
    Real.zero_rpow (by positivity), mul_zero]

lemma hasGaussianLaw_truncPSpinHam (K M : ℕ) (β : ℕ → ℝ) :
    HasGaussianLaw (truncPSpinHam K M β) (truncCouplingMeasure K M) := by
  let A (τ : Fin K → Bool) (p : TruncCouplingIdx K M) : ℝ :=
    (β (p.1.1 + 2) / (K : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 2), isingSpin (τ (p.2 r))
  have heq : truncPSpinHam K M β = fun g τ ↦ ∑ p : TruncCouplingIdx K M, A τ p * g p := by
    ext g τ
    simp only [truncPSpinHam_def, A]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [heq, truncCouplingMeasure_def]
  exact hasGaussianLaw_linComb_pi A

lemma integral_truncPSpinHam (K M : ℕ) (β : ℕ → ℝ) (τ : Fin K → Bool) :
    ∫ g, truncPSpinHam K M β g τ ∂truncCouplingMeasure K M = 0 := by
  let A (τ' : Fin K → Bool) (p : TruncCouplingIdx K M) : ℝ :=
    (β (p.1.1 + 2) / (K : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 2), isingSpin (τ' (p.2 r))
  have heq : (fun g ↦ truncPSpinHam K M β g τ) = fun g ↦ ∑ p, A τ p * g p := by
    ext g; simp only [truncPSpinHam_def, A]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [heq, truncCouplingMeasure_def]
  exact integral_linComb_pi A τ

private lemma sum_fun_prod_ising_eq {K d : ℕ} (τ₁ τ₂ : Fin K → Bool) :
    (∑ idx : Fin d → Fin K,
        ∏ r : Fin d, isingSpin (τ₁ (idx r)) * isingSpin (τ₂ (idx r))) =
      (∑ i : Fin K, isingSpin (τ₁ i) * isingSpin (τ₂ i)) ^ d := by
  have heq := Fintype.prod_sum
    (fun (_ : Fin d) (i : Fin K) ↦ isingSpin (τ₁ i) * isingSpin (τ₂ i))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using heq.symm

lemma cov_truncPSpinHam {K : ℕ} (hK : 1 ≤ K) (M : ℕ) (β : ℕ → ℝ)
    (τ₁ τ₂ : Fin K → Bool) :
    cov[fun g ↦ truncPSpinHam K M β g τ₁, fun g ↦ truncPSpinHam K M β g τ₂;
      truncCouplingMeasure K M] =
      ∑ j : Fin M, (β (j.1 + 2)) ^ 2 * (K : ℝ) * (pSpinOverlap τ₁ τ₂) ^ (j.1 + 2) := by
  let A (τ' : Fin K → Bool) (p : TruncCouplingIdx K M) : ℝ :=
    (β (p.1.1 + 2) / (K : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 2), isingSpin (τ' (p.2 r))
  have heq (τ' : Fin K → Bool) :
      (fun g ↦ truncPSpinHam K M β g τ') = fun g ↦ ∑ p, A τ' p * g p := by
    ext g; simp only [truncPSpinHam_def, A]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [heq τ₁, heq τ₂, truncCouplingMeasure_def, cov_linComb_pi A τ₁ τ₂, Fintype.sum_sigma]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm (idx : Fin (j.1 + 2) → Fin K) :
      A τ₁ ⟨j, idx⟩ * A τ₂ ⟨j, idx⟩ =
        ((β (j.1 + 2)) ^ 2 / (K : ℝ) ^ (j.1 + 1)) *
          ∏ r : Fin (j.1 + 2), isingSpin (τ₁ (idx r)) * isingSpin (τ₂ (idx r)) := by
    dsimp only [A]
    have hpow :
        (K : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) * (K : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) =
          (K : ℝ) ^ (j.1 + 1) := by
      rw [← Real.rpow_add hKpos,
        show ((j.1 + 1 : ℕ) : ℝ) / 2 + ((j.1 + 1 : ℕ) : ℝ) / 2 = ((j.1 + 1 : ℕ) : ℝ) by ring,
        Real.rpow_natCast]
    calc ((β (j.1 + 2) / (K : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
            ∏ r, isingSpin (τ₁ (idx r))) *
          ((β (j.1 + 2) / (K : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
            ∏ r, isingSpin (τ₂ (idx r)))
        = (β (j.1 + 2)) ^ 2 /
            ((K : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) *
              (K : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
            ((∏ r, isingSpin (τ₁ (idx r))) * ∏ r, isingSpin (τ₂ (idx r))) := by ring
      _ = ((β (j.1 + 2)) ^ 2 / (K : ℝ) ^ (j.1 + 1)) *
            ∏ r, isingSpin (τ₁ (idx r)) * isingSpin (τ₂ (idx r)) := by
          rw [hpow, ← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Finset.mul_sum, sum_fun_prod_ising_eq]
  have hU_eq : (∑ i : Fin K, isingSpin (τ₁ i) * isingSpin (τ₂ i)) =
      (K : ℝ) * pSpinOverlap τ₁ τ₂ := by
    rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply]
    field_simp [hKpos.ne']
  rw [hU_eq, mul_pow, pow_succ (K : ℝ) (j.1 + 1)]
  field_simp [hKpos.ne']

/-- Index set for the limiting $N$-spin cavity field `mixedLimZ`. -/
abbrev MixedLimZIdx (N M : ℕ) : Type := Σ j : Fin M, (Fin (j.1 + 1) → Fin N)

/-- Standard Gaussian measure for `mixedLimZ`. -/
noncomputable def mixedLimZMeasure (N M : ℕ) : Measure (MixedLimZIdx N M → ℝ) :=
  Measure.pi fun _ : MixedLimZIdx N M ↦ gaussianReal 0 1

lemma mixedLimZMeasure_def (N M : ℕ) :
    mixedLimZMeasure N M = Measure.pi fun _ : MixedLimZIdx N M ↦ gaussianReal 0 1 := rfl

instance instIsProbabilityMeasureMixedLimZMeasure (N M : ℕ) :
    IsProbabilityMeasure (mixedLimZMeasure N M) := by
  rw [mixedLimZMeasure_def]
  infer_instance

/-- Limiting $N$-spin cavity Z Gaussian field with covariance
`pSpinCovDeriv (pSpinTruncWeights M β) R_N`. -/
noncomputable def mixedLimZ (N M : ℕ) (β : ℕ → ℝ) (rc : MixedLimZIdx N M → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  ∑ p : MixedLimZIdx N M,
    (Real.sqrt ((p.1.1 : ℝ) + 2) * β (p.1.1 + 2) /
      (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) * rc p *
      ∏ r : Fin (p.1.1 + 1), isingSpin (σ (p.2 r))

/-- Limiting $N$-spin cavity Y Gaussian field with covariance
`pSpinCovTheta (pSpinTruncWeights M β) R_N`. -/
noncomputable def mixedLimY (N M : ℕ) (β : ℕ → ℝ) (y : TruncCouplingIdx N M → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  ∑ p : TruncCouplingIdx N M,
    (Real.sqrt ((p.1.1 : ℝ) + 1) * β (p.1.1 + 2) /
      (N : ℝ) ^ (((p.1.1 + 2 : ℕ) : ℝ) / 2)) * y p *
      ∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r))

lemma hasGaussianLaw_mixedLimZ (N M : ℕ) (β : ℕ → ℝ) :
    HasGaussianLaw (mixedLimZ N M β) (mixedLimZMeasure N M) := by
  let A (σ : Fin N → Bool) (p : MixedLimZIdx N M) : ℝ :=
    (Real.sqrt ((p.1.1 : ℝ) + 2) * β (p.1.1 + 2) /
      (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 1), isingSpin (σ (p.2 r))
  have heq : mixedLimZ N M β = fun rc σ ↦ ∑ p, A σ p * rc p := by
    ext rc σ; simp only [mixedLimZ, A]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [heq, mixedLimZMeasure_def]
  exact hasGaussianLaw_linComb_pi A

lemma integral_mixedLimZ (N M : ℕ) (β : ℕ → ℝ) (σ : Fin N → Bool) :
    ∫ rc, mixedLimZ N M β rc σ ∂mixedLimZMeasure N M = 0 := by
  let A (σ' : Fin N → Bool) (p : MixedLimZIdx N M) : ℝ :=
    (Real.sqrt ((p.1.1 : ℝ) + 2) * β (p.1.1 + 2) /
      (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 1), isingSpin (σ' (p.2 r))
  have heq : (fun rc ↦ mixedLimZ N M β rc σ) = fun rc ↦ ∑ p, A σ p * rc p := by
    ext rc; simp only [mixedLimZ, A]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [heq, mixedLimZMeasure_def]
  exact integral_linComb_pi A σ

lemma cov_mixedLimZ {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (β : ℕ → ℝ)
    (σ₁ σ₂ : Fin N → Bool) :
    cov[fun rc ↦ mixedLimZ N M β rc σ₁, fun rc ↦ mixedLimZ N M β rc σ₂;
      mixedLimZMeasure N M] =
      pSpinCovDeriv (pSpinTruncWeights M β) (pSpinOverlap σ₁ σ₂) := by
  let A (σ' : Fin N → Bool) (p : MixedLimZIdx N M) : ℝ :=
    (Real.sqrt ((p.1.1 : ℝ) + 2) * β (p.1.1 + 2) /
      (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 1), isingSpin (σ' (p.2 r))
  have heq (σ' : Fin N → Bool) :
      (fun rc ↦ mixedLimZ N M β rc σ') = fun rc ↦ ∑ p, A σ' p * rc p := by
    ext rc; simp only [mixedLimZ, A]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [heq σ₁, heq σ₂, mixedLimZMeasure_def, cov_linComb_pi A σ₁ σ₂, Fintype.sum_sigma,
    pSpinCovDeriv_trunc_eq_sum]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm (idx : Fin (j.1 + 1) → Fin N) :
      A σ₁ ⟨j, idx⟩ * A σ₂ ⟨j, idx⟩ =
        (((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 / (N : ℝ) ^ (j.1 + 1)) *
          ∏ r : Fin (j.1 + 1), isingSpin (σ₁ (idx r)) * isingSpin (σ₂ (idx r)) := by
    dsimp only [A]
    have hpow :
        (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) * (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) =
          (N : ℝ) ^ (j.1 + 1) := by
      rw [← Real.rpow_add hNpos,
        show ((j.1 + 1 : ℕ) : ℝ) / 2 + ((j.1 + 1 : ℕ) : ℝ) / 2 = ((j.1 + 1 : ℕ) : ℝ) by ring,
        Real.rpow_natCast]
    have hsq : Real.sqrt ((j.1 : ℝ) + 2) * Real.sqrt ((j.1 : ℝ) + 2) = (j.1 : ℝ) + 2 :=
      Real.mul_self_sqrt (by positivity)
    calc ((Real.sqrt ((j.1 : ℝ) + 2) * β (j.1 + 2) /
            (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
            ∏ r, isingSpin (σ₁ (idx r))) *
          ((Real.sqrt ((j.1 : ℝ) + 2) * β (j.1 + 2) /
            (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
            ∏ r, isingSpin (σ₂ (idx r)))
        = ((Real.sqrt ((j.1 : ℝ) + 2) * Real.sqrt ((j.1 : ℝ) + 2)) * (β (j.1 + 2)) ^ 2 /
            ((N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) *
              (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2))) *
            ((∏ r, isingSpin (σ₁ (idx r))) * ∏ r, isingSpin (σ₂ (idx r))) := by ring
      _ = (((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 / (N : ℝ) ^ (j.1 + 1)) *
            ∏ r, isingSpin (σ₁ (idx r)) * isingSpin (σ₂ (idx r)) := by
          rw [hpow, hsq, ← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Finset.mul_sum, sum_fun_prod_ising_eq]
  have hU_eq : (∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) =
      (N : ℝ) * pSpinOverlap σ₁ σ₂ := by
    rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply]
    field_simp [hNpos.ne']
  rw [hU_eq, mul_pow]
  field_simp [hNpos.ne']
  push_cast
  ring

lemma hasGaussianLaw_mixedLimY (N M : ℕ) (β : ℕ → ℝ) :
    HasGaussianLaw (mixedLimY N M β) (truncCouplingMeasure N M) := by
  let A (σ : Fin N → Bool) (p : TruncCouplingIdx N M) : ℝ :=
    (Real.sqrt ((p.1.1 : ℝ) + 1) * β (p.1.1 + 2) /
      (N : ℝ) ^ (((p.1.1 + 2 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r))
  have heq : mixedLimY N M β = fun y σ ↦ ∑ p, A σ p * y p := by
    ext y σ; simp only [mixedLimY, A]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [heq, truncCouplingMeasure_def]
  exact hasGaussianLaw_linComb_pi A

lemma integral_mixedLimY (N M : ℕ) (β : ℕ → ℝ) (σ : Fin N → Bool) :
    ∫ y, mixedLimY N M β y σ ∂truncCouplingMeasure N M = 0 := by
  let A (σ' : Fin N → Bool) (p : TruncCouplingIdx N M) : ℝ :=
    (Real.sqrt ((p.1.1 : ℝ) + 1) * β (p.1.1 + 2) /
      (N : ℝ) ^ (((p.1.1 + 2 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 2), isingSpin (σ' (p.2 r))
  have heq : (fun y ↦ mixedLimY N M β y σ) = fun y ↦ ∑ p, A σ p * y p := by
    ext y; simp only [mixedLimY, A]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [heq, truncCouplingMeasure_def]
  exact integral_linComb_pi A σ

lemma cov_mixedLimY {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (β : ℕ → ℝ)
    (σ₁ σ₂ : Fin N → Bool) :
    cov[fun y ↦ mixedLimY N M β y σ₁, fun y ↦ mixedLimY N M β y σ₂;
      truncCouplingMeasure N M] =
      pSpinCovTheta (pSpinTruncWeights M β) (pSpinOverlap σ₁ σ₂) := by
  let A (σ' : Fin N → Bool) (p : TruncCouplingIdx N M) : ℝ :=
    (Real.sqrt ((p.1.1 : ℝ) + 1) * β (p.1.1 + 2) /
      (N : ℝ) ^ (((p.1.1 + 2 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 2), isingSpin (σ' (p.2 r))
  have heq (σ' : Fin N → Bool) :
      (fun y ↦ mixedLimY N M β y σ') = fun y ↦ ∑ p, A σ' p * y p := by
    ext y; simp only [mixedLimY, A]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [heq σ₁, heq σ₂, truncCouplingMeasure_def, cov_linComb_pi A σ₁ σ₂, Fintype.sum_sigma,
    pSpinCovTheta_trunc_eq_sum]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm (idx : Fin (j.1 + 2) → Fin N) :
      A σ₁ ⟨j, idx⟩ * A σ₂ ⟨j, idx⟩ =
        (((j.1 : ℝ) + 1) * (β (j.1 + 2)) ^ 2 / (N : ℝ) ^ (j.1 + 2)) *
          ∏ r : Fin (j.1 + 2), isingSpin (σ₁ (idx r)) * isingSpin (σ₂ (idx r)) := by
    dsimp only [A]
    have hpow :
        (N : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) * (N : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) =
          (N : ℝ) ^ (j.1 + 2) := by
      rw [← Real.rpow_add hNpos,
        show ((j.1 + 2 : ℕ) : ℝ) / 2 + ((j.1 + 2 : ℕ) : ℝ) / 2 = ((j.1 + 2 : ℕ) : ℝ) by ring,
        Real.rpow_natCast]
    have hsq : Real.sqrt ((j.1 : ℝ) + 1) * Real.sqrt ((j.1 : ℝ) + 1) = (j.1 : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    calc ((Real.sqrt ((j.1 : ℝ) + 1) * β (j.1 + 2) /
            (N : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2)) *
            ∏ r, isingSpin (σ₁ (idx r))) *
          ((Real.sqrt ((j.1 : ℝ) + 1) * β (j.1 + 2) /
            (N : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2)) *
            ∏ r, isingSpin (σ₂ (idx r)))
        = ((Real.sqrt ((j.1 : ℝ) + 1) * Real.sqrt ((j.1 : ℝ) + 1)) * (β (j.1 + 2)) ^ 2 /
            ((N : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) *
              (N : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))) *
            ((∏ r, isingSpin (σ₁ (idx r))) * ∏ r, isingSpin (σ₂ (idx r))) := by ring
      _ = (((j.1 : ℝ) + 1) * (β (j.1 + 2)) ^ 2 / (N : ℝ) ^ (j.1 + 2)) *
            ∏ r, isingSpin (σ₁ (idx r)) * isingSpin (σ₂ (idx r)) := by
          rw [hpow, hsq, ← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Finset.mul_sum, sum_fun_prod_ising_eq]
  have hU_eq : (∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)) =
      (N : ℝ) * pSpinOverlap σ₁ σ₂ := by
    rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply]
    field_simp [hNpos.ne']
  rw [hU_eq, mul_pow]
  field_simp [hNpos.ne']
  push_cast
  ring

end TruncatedDisorderAndFields

section TruncatedPartitionAndPoincare

/-- Annealed truncated log-partition at size `K ≥ 1` equals `K * pSpinFreeEnergy` at
truncated weights `pSpinTruncWeights M β`. -/
theorem integral_trunc_log_partition_eq {K : ℕ} (hK : 1 ≤ K) (M : ℕ) (β : ℕ → ℝ)
    (h : ℝ) :
    (∫ g : TruncCouplingIdx K M → ℝ,
        Real.log (∑ τ : Fin K → Bool,
          Real.exp (truncPSpinHam K M β g τ + h * ∑ i : Fin K, isingSpin (τ i)))
        ∂truncCouplingMeasure K M) =
      (K : ℝ) * pSpinFreeEnergy
        (Measure.infinitePi fun _ : PSpinCouplingIndex K ↦ gaussianReal 0 1)
        (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h := by
  let P_inf := Measure.infinitePi (fun _ : PSpinCouplingIndex K ↦ gaussianReal 0 1)
  let g_inf : PSpinCouplingIndex K → (PSpinCouplingIndex K → ℝ) → ℝ := fun idx ω ↦ ω idx
  let Zspin (g : TruncCouplingIdx K M → ℝ) : ℝ :=
    ∑ τ : Fin K → Bool,
      Real.exp (truncPSpinHam K M β g τ + h * ∑ i : Fin K, isingSpin (τ i))
  let proj : (PSpinCouplingIndex K → ℝ) → (TruncCouplingIdx K M → ℝ) :=
    fun ω p ↦ ω ⟨p.1.1, p.2⟩
  have hm_proj : Measurable proj :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (⟨p.1.1, p.2⟩ : PSpinCouplingIndex K)
  have hm_log : Measurable (fun g ↦ Real.log (Zspin g)) :=
    Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun τ _ ↦
      Real.continuous_exp.measurable.comp ((Finset.measurable_sum Finset.univ fun p _ ↦
        (measurable_const.mul (measurable_pi_apply p)).mul measurable_const).add
          measurable_const))
  have hproj : P_inf.map proj = truncCouplingMeasure K M := map_truncCoupling_eq_pi' K M
  have hcomp : ∫ g, Real.log (Zspin g) ∂truncCouplingMeasure K M =
      ∫ ω : PSpinCouplingIndex K → ℝ, Real.log (Zspin (proj ω)) ∂P_inf := by
    rw [← hproj, integral_map hm_proj.aemeasurable (hproj.symm ▸ hm_log.aestronglyMeasurable)]
  rw [hcomp, pSpinFreeEnergy_def]
  have hK0 : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  rw [← mul_assoc, mul_one_div, div_self hK0, one_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ congrArg Real.log ?_)
  dsimp only [Zspin]; rw [pSpinPartition_def]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg Real.exp ?_
  rw [pSpinHamiltonian_pSpinTruncWeights_eq_partialSum, pSpinPartialSum_def]
  have hsum_split :
      truncPSpinHam K M β (proj ω) τ = ∑ j ∈ Finset.range M, pSpinTerm β g_inf j τ ω := by
    rw [truncPSpinHam_def, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pSpinTerm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ by simp only [proj, g_inf]; ring
  rw [hsum_split]

/-- Uniform Gaussian–Poincaré variance bound for `genPertPartition (mixedExtH0 N m M β' h)`
whenever `m ≤ N`, `∀ j : Fin M, (β' (j.1 + 2))^2 ≤ (β (j.1 + 2))^2`, and `∀ r, |u r| ≤ 3`. -/
theorem variance_mixedGenPert_le {N m : ℕ} (hN : 1 ≤ N) (hmN : m ≤ N) (M : ℕ)
    {β β' : ℕ → ℝ} (hβ' : ∀ j : Fin M, (β' (j.1 + 2)) ^ 2 ≤ (β (j.1 + 2)) ^ 2)
    (h : ℝ) (u : Fin N → ℝ) (hu : ∀ r : Fin N, |u r| ≤ 3) :
    let P₀ := truncCouplingMeasure (N + m) M
    let H₀ := mixedExtH0 N m M β' h
    MemLp (fun q : (TruncCouplingIdx (N + m) M → ℝ) × (PertSpinIdx N N → ℝ) ↦
        Real.log (genPertPartition H₀ pertExtSpinRestr (pertScale N) u q.1 q.2))
      2 (P₀.prod (pertCouplingMeasure N N)) ∧
    variance (fun q : (TruncCouplingIdx (N + m) M → ℝ) × (PertSpinIdx N N → ℝ) ↦
        Real.log (genPertPartition H₀ pertExtSpinRestr (pertScale N) u q.1 q.2))
      (P₀.prod (pertCouplingMeasure N N)) ≤
      (2 * pSpinCovSeries (pSpinTruncWeights M β) 1 + 3) * (N : ℝ) := by
  let K : ℕ := N + m
  let FullIdx := TruncCouplingIdx K M ⊕ PertSpinIdx N N
  let P₀ := truncCouplingMeasure K M
  let Pfull : Measure (FullIdx → ℝ) := Measure.pi fun _ : FullIdx ↦ gaussianReal 0 1
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : FullIdx ↦ ℝ)
  have hmp : MeasurePreserving e Pfull (P₀.prod (pertCouplingMeasure N N)) := by
    rw [show P₀ = Measure.pi fun _ : TruncCouplingIdx K M ↦ gaussianReal 0 1 from rfl,
      pertCouplingMeasure_def]
    exact measurePreserving_sumPiEquivProdPi (fun _ : FullIdx ↦ gaussianReal 0 1)
  have hK : 1 ≤ K := le_trans hN (Nat.le_add_right N m)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let b (τ : Fin K → Bool) : ℝ := h * ∑ i : Fin K, isingSpin (τ i)
  let c (p : FullIdx) (τ : Fin K → Bool) : ℝ :=
    match p with
    | Sum.inl pJ =>
        (β' (pJ.1.1 + 2) / (K : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
          ∏ r : Fin (pJ.1.1 + 2), isingSpin (τ (pJ.2 r))
    | Sum.inr pPert =>
        pertScale N * pertWeight pPert.1.1 * u pPert.1 *
          (Real.sqrt ((N : ℝ) ^ (pPert.1.1 + 1)))⁻¹ *
          ∏ j : Fin (pPert.1.1 + 1), isingSpin (pertExtSpinRestr τ (pPert.2 j))
  let Φ (g : FullIdx → ℝ) : ℝ :=
    Real.log (∑ τ : Fin K → Bool, Real.exp (b τ + ∑ p : FullIdx, g p * c p τ))
  have hrew (g : FullIdx → ℝ) :
      Real.log (genPertPartition (mixedExtH0 N m M β' h) pertExtSpinRestr (pertScale N) u
        (e g).1 (e g).2) = Φ g := by
    rw [genPertPartition_def]
    dsimp only [Φ]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ congrArg Real.exp ?_
    rw [mixedExtH0_def]
    dsimp only [truncPSpinHam]
    have hpert :
        pertHamiltonian (pertScale N) u (e g).2 (pertExtSpinRestr τ) =
          ∑ pPert : PertSpinIdx N N, g (Sum.inr pPert) * c (Sum.inr pPert) τ := by
      have hsig :
          (∑ pPert : PertSpinIdx N N, g (Sum.inr pPert) * c (Sum.inr pPert) τ) =
            ∑ p : Fin N, ∑ α : Fin (p.1 + 1) → Fin N,
              g (Sum.inr ⟨p, α⟩) * c (Sum.inr ⟨p, α⟩) τ :=
        Fintype.sum_sigma (fun pPert : PertSpinIdx N N ↦ g (Sum.inr pPert) * c (Sum.inr pPert) τ)
      rw [pertHamiltonian_def, Finset.mul_sum, hsig]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [pertTermField_def]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hg2 : (e g).2 ⟨p, α⟩ = g (Sum.inr ⟨p, α⟩) := rfl
      rw [hg2]
      dsimp only [c]
      ring
    have hsum :
        (∑ p : FullIdx, g p * c p τ) =
          (∑ pJ : TruncCouplingIdx K M, g (Sum.inl pJ) * c (Sum.inl pJ) τ) +
            ∑ pPert : PertSpinIdx N N, g (Sum.inr pPert) * c (Sum.inr pPert) τ :=
      Fintype.sum_sum_type _
    have htr :
        (∑ pJ : TruncCouplingIdx K M,
            (β' (pJ.1.1 + 2) / (K : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
              (e g).1 pJ * ∏ r : Fin (pJ.1.1 + 2), isingSpin (τ (pJ.2 r))) =
          ∑ pJ : TruncCouplingIdx K M, g (Sum.inl pJ) * c (Sum.inl pJ) τ := by
      refine Finset.sum_congr rfl fun pJ _ ↦ ?_
      have hg1 : (e g).1 pJ = g (Sum.inl pJ) := rfl
      rw [hg1]
      dsimp only [c]
      ring
    rw [hsum, htr, hpert]
    dsimp only [b]
    ring
  have hbd : ∀ w : (Fin K → Bool) → ℝ, (∀ τ, 0 ≤ w τ) → ∑ τ, w τ = 1 →
      ∑ p : FullIdx, (∑ τ, w τ * c p τ) ^ 2 ≤
        (2 * pSpinCovSeries (pSpinTruncWeights M β) 1 + 3) * (N : ℝ) := by
    intro w hw_nn hw_sum
    rw [Fintype.sum_sum_type]
    have hBulk :
        (∑ pJ : TruncCouplingIdx K M, (∑ τ, w τ * c (Sum.inl pJ) τ) ^ 2) ≤
          2 * pSpinCovSeries (pSpinTruncWeights M β) 1 * (N : ℝ) := by
      have hterm (pJ : TruncCouplingIdx K M) :
          (∑ τ, w τ * c (Sum.inl pJ) τ) ^ 2 ≤
            (β' (pJ.1.1 + 2)) ^ 2 / (K : ℝ) ^ (pJ.1.1 + 1) := by
        have hpt (τ : Fin K → Bool) :
            |c (Sum.inl pJ) τ| ≤
              |β' (pJ.1.1 + 2)| / (K : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2) := by
          dsimp only [c]
          rw [abs_mul, Finset.abs_prod]
          have hprod1 : (∏ r : Fin (pJ.1.1 + 2), |isingSpin (τ (pJ.2 r))|) = 1 := by
            simp [abs_isingSpin]
          rw [hprod1, mul_one, abs_div, abs_of_nonneg (Real.rpow_nonneg hKpos.le _)]
        have hsum_abs :
            |∑ τ, w τ * c (Sum.inl pJ) τ| ≤
              |β' (pJ.1.1 + 2)| / (K : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2) := by
          calc |∑ τ, w τ * c (Sum.inl pJ) τ|
              ≤ ∑ τ, w τ * |c (Sum.inl pJ) τ| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun τ _ ↦ by
                  rw [abs_mul, abs_of_nonneg (hw_nn τ)])
            _ ≤ ∑ τ, w τ * (|β' (pJ.1.1 + 2)| / (K : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) :=
                Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hpt τ) (hw_nn τ)
            _ = _ := by rw [← Finset.sum_mul, hw_sum, one_mul]
        have hsq := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2)
        refine hsq.trans_eq ?_
        rw [div_pow, sq_abs, ← Real.rpow_natCast ((K : ℝ) ^ _) 2, ← Real.rpow_mul hKpos.le]
        have hexp : (((pJ.1.1 + 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = ((pJ.1.1 + 1 : ℕ) : ℝ) := by
          norm_num
        rw [hexp, Real.rpow_natCast]
      have hK_le_nat : K ≤ 2 * N := by dsimp only [K]; omega
      have hK_le : (K : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hK_le_nat
      calc ∑ pJ : TruncCouplingIdx K M, (∑ τ, w τ * c (Sum.inl pJ) τ) ^ 2
          ≤ ∑ pJ : TruncCouplingIdx K M, (β' (pJ.1.1 + 2)) ^ 2 / (K : ℝ) ^ (pJ.1.1 + 1) :=
            Finset.sum_le_sum fun pJ _ ↦ hterm pJ
        _ = ∑ j : Fin M, ∑ _idx : Fin (j.1 + 2) → Fin K,
              (β' (j.1 + 2)) ^ 2 / (K : ℝ) ^ (j.1 + 1) := Fintype.sum_sigma _
        _ = ∑ j : Fin M, (K : ℝ) * (β' (j.1 + 2)) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
              Fintype.card_fin, Nat.cast_pow, pow_succ (K : ℝ) (j.1 + 1)]
            field_simp [hKpos.ne']
        _ ≤ ∑ j : Fin M, (2 * (N : ℝ)) * (β (j.1 + 2)) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul hK_le (hβ' j) (sq_nonneg _) (by positivity)
        _ = 2 * (∑ j : Fin M, (β (j.1 + 2)) ^ 2) * (N : ℝ) := by
            rw [← Finset.mul_sum]; ring
        _ = 2 * pSpinCovSeries (pSpinTruncWeights M β) 1 * (N : ℝ) := by
            rw [pSpinCovSeries_pSpinTruncWeights_eq, ← Fin.sum_univ_eq_sum_range]
            simp
    have hPert :
        (∑ pPert : PertSpinIdx N N, (∑ τ, w τ * c (Sum.inr pPert) τ) ^ 2) ≤ 3 * (N : ℝ) := by
      have hterm (pPert : PertSpinIdx N N) :
          (∑ τ, w τ * c (Sum.inr pPert) τ) ^ 2 ≤
            pertScale N ^ 2 * pertWeight pPert.1.1 ^ 2 * 9 *
              ((N : ℝ) ^ (pPert.1.1 + 1))⁻¹ := by
        have hpt (τ : Fin K → Bool) :
            |c (Sum.inr pPert) τ| ≤
              pertScale N * pertWeight pPert.1.1 * 3 *
                (Real.sqrt ((N : ℝ) ^ (pPert.1.1 + 1)))⁻¹ := by
          dsimp only [c]
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (pertScale_nonneg N), abs_of_nonneg (pertWeight_nonneg _),
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Finset.abs_prod]
          have hprod1 :
              (∏ j : Fin (pPert.1.1 + 1),
                |isingSpin (pertExtSpinRestr τ (pPert.2 j))|) = 1 := by
            simp [abs_isingSpin]
          rw [hprod1, mul_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hu pPert.1)
              (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg _)))
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
        have hsum_abs :
            |∑ τ, w τ * c (Sum.inr pPert) τ| ≤
              pertScale N * pertWeight pPert.1.1 * 3 *
                (Real.sqrt ((N : ℝ) ^ (pPert.1.1 + 1)))⁻¹ := by
          calc |∑ τ, w τ * c (Sum.inr pPert) τ|
              ≤ ∑ τ, w τ * |c (Sum.inr pPert) τ| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun τ _ ↦ by
                  rw [abs_mul, abs_of_nonneg (hw_nn τ)])
            _ ≤ ∑ τ, w τ * (pertScale N * pertWeight pPert.1.1 * 3 *
                (Real.sqrt ((N : ℝ) ^ (pPert.1.1 + 1)))⁻¹) :=
                Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hpt τ) (hw_nn τ)
            _ = _ := by rw [← Finset.sum_mul, hw_sum, one_mul]
        have hsq := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2)
        refine hsq.trans_eq ?_
        rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (pow_nonneg hNpos.le _)]
        ring
      have hsN : pertScale N ^ 2 ≤ (N : ℝ) := by
        rw [show pertScale N = (N : ℝ) ^ ((3 : ℝ) / 8) from rfl,
          ← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 8)) 2, Nat.cast_ofNat,
          ← Real.rpow_mul hNpos.le]
        have hle1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        simpa using Real.rpow_le_rpow_of_exponent_le hle1 (by norm_num : (3 : ℝ) / 8 * 2 ≤ 1)
      calc ∑ pPert : PertSpinIdx N N, (∑ τ, w τ * c (Sum.inr pPert) τ) ^ 2
          ≤ ∑ pPert : PertSpinIdx N N,
              pertScale N ^ 2 * pertWeight pPert.1.1 ^ 2 * 9 *
                ((N : ℝ) ^ (pPert.1.1 + 1))⁻¹ :=
            Finset.sum_le_sum fun pPert _ ↦ hterm pPert
        _ = ∑ p : Fin N, ∑ _α : Fin (p.1 + 1) → Fin N,
              pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 * ((N : ℝ) ^ (p.1 + 1))⁻¹ :=
            Fintype.sum_sigma _
        _ = ∑ p : Fin N, pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
              Fintype.card_fin, Nat.cast_pow]
            field_simp [(pow_pos hNpos _).ne']
        _ = 9 * pertScale N ^ 2 * ∑ p : Fin N, pertWeight p.1 ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ ≤ 9 * pertScale N ^ 2 * (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_pertWeight_sq_le N) (by positivity)
        _ = 3 * pertScale N ^ 2 := by ring
        _ ≤ 3 * (N : ℝ) := by linarith
    linarith
  obtain ⟨hmem_Φ, hvar_Φ⟩ :=
    @variance_logSumExp_linear_le_fderiv_sum _ _ _ _ ⟨fun _ ↦ false⟩ b c
      ((2 * pSpinCovSeries (pSpinTruncWeights M β) 1 + 3) * (N : ℝ)) hbd
  have hm_g :
      Measurable (fun q : (TruncCouplingIdx K M → ℝ) × (PertSpinIdx N N → ℝ) ↦
        Real.log (genPertPartition (mixedExtH0 N m M β' h) pertExtSpinRestr
          (pertScale N) u q.1 q.2)) := by
    refine Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun τ _ ↦
      Real.continuous_exp.measurable.comp ?_)
    have hm1 :
        Measurable (fun q : (TruncCouplingIdx (N + m) M → ℝ) × (PertSpinIdx N N → ℝ) ↦
          mixedExtH0 N m M β' h q.1 τ) :=
      (measurable_mixedExtH0 N m M β' h τ).comp measurable_fst
    have hc2 : Continuous (fun z : PertSpinIdx N N → ℝ ↦
        pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)) := by
      simp_rw [pertHamiltonian_def]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul (continuous_pertTermField p (pertExtSpinRestr τ)))
    exact hm1.add (hc2.measurable.comp measurable_snd)
  have hmap_eq : P₀.prod (pertCouplingMeasure N N) = Pfull.map e := by
    change P₀.prod (Measure.pi fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) = Pfull.map e
    exact hmp.map_eq.symm
  have heq_comp :
      (fun q : (TruncCouplingIdx K M → ℝ) × (PertSpinIdx N N → ℝ) ↦
          Real.log (genPertPartition (mixedExtH0 N m M β' h) pertExtSpinRestr
            (pertScale N) u q.1 q.2)) ∘
        e = Φ := funext hrew
  have hmem_prod :
      MemLp (fun q : (TruncCouplingIdx K M → ℝ) × (PertSpinIdx N N → ℝ) ↦
          Real.log (genPertPartition (mixedExtH0 N m M β' h) pertExtSpinRestr
            (pertScale N) u q.1 q.2))
        2 (P₀.prod (pertCouplingMeasure N N)) := by
    rw [hmap_eq, memLp_map_measure_iff
      (hmap_eq ▸ hm_g.aestronglyMeasurable) hmp.measurable.aemeasurable, heq_comp]
    exact hmem_Φ
  refine ⟨hmem_prod, ?_⟩
  rw [hmap_eq, variance_map (hmap_eq ▸ hm_g.aemeasurable) hmp.measurable.aemeasurable,
    heq_comp]
  exact hvar_Φ

end TruncatedPartitionAndPoincare

section OneStepMixedCavity

private lemma abs_pow_sub_pow_le_of_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ∀ k : ℕ, |a ^ k - b ^ k| ≤ (k : ℝ) * |a - b|
  | 0 => by simp
  | k + 1 => by
    have hih := abs_pow_sub_pow_le_of_le_one ha hb k
    have hid : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    have ha_k : |a ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
    have hb_k : |b ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb
    rw [hid]
    calc |a * (a ^ k - b ^ k) + (a - b) * b ^ k|
        ≤ |a * (a ^ k - b ^ k)| + |(a - b) * b ^ k| := abs_add_le _ _
      _ = |a| * |a ^ k - b ^ k| + |a - b| * |b ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((k : ℝ) * |a - b|) + |a - b| * 1 :=
          add_le_add (mul_le_mul ha hih (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hb_k (abs_nonneg _))
      _ = ((k + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

private lemma abs_pow_mul_pow_sub_pow_le {a b y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hy : |y| ≤ 1) {δ : ℝ} (hay : |a - y| ≤ δ) (hby : |b - y| ≤ δ) (r s : ℕ) :
    |a ^ r * b ^ s - y ^ (r + s)| ≤ ((r + s : ℕ) : ℝ) * δ := by
  have h1 : |a ^ r - y ^ r| ≤ (r : ℝ) * δ :=
    (abs_pow_sub_pow_le_of_le_one ha hy r).trans (mul_le_mul_of_nonneg_left hay (Nat.cast_nonneg _))
  have h2 : |b ^ s - y ^ s| ≤ (s : ℝ) * δ :=
    (abs_pow_sub_pow_le_of_le_one hb hy s).trans (mul_le_mul_of_nonneg_left hby (Nat.cast_nonneg _))
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hay
  have hrδ0 : 0 ≤ (r : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0
  have hb_s : |b ^ s| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb
  have hy_r : |y ^ r| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy
  have hid :
      a ^ r * b ^ s - y ^ (r + s) = (a ^ r - y ^ r) * b ^ s + y ^ r * (b ^ s - y ^ s) := by
    rw [pow_add]; ring
  rw [hid]
  calc |(a ^ r - y ^ r) * b ^ s + y ^ r * (b ^ s - y ^ s)|
      ≤ |(a ^ r - y ^ r) * b ^ s| + |y ^ r * (b ^ s - y ^ s)| := abs_add_le _ _
    _ = |a ^ r - y ^ r| * |b ^ s| + |y ^ r| * |b ^ s - y ^ s| := by rw [abs_mul, abs_mul]
    _ ≤ ((r : ℝ) * δ) * 1 + 1 * ((s : ℝ) * δ) :=
        add_le_add (mul_le_mul h1 hb_s (abs_nonneg _) hrδ0)
          (mul_le_mul hy_r h2 (abs_nonneg _) zero_le_one)
    _ = ((r + s : ℕ) : ℝ) * δ := by push_cast; ring

private lemma abs_R_ext_sub_R_restr_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (τ₁ τ₂ : Fin (N + m) → Bool) :
    |pSpinOverlap τ₁ τ₂ - pSpinOverlap (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂)| ≤
      2 * (m : ℝ) / (N : ℝ) := by
  let K : ℕ := N + m
  have hK : 1 ≤ K := le_trans hN (Nat.le_add_right N m)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let UN : ℝ :=
    ∑ i : Fin N, isingSpin (pertExtSpinRestr τ₁ i) * isingSpin (pertExtSpinRestr τ₂ i)
  let Um : ℝ :=
    ∑ j : Fin m, isingSpin (τ₁ (Fin.natAdd N j)) * isingSpin (τ₂ (Fin.natAdd N j))
  let RK : ℝ := pSpinOverlap τ₁ τ₂
  let RN : ℝ := pSpinOverlap (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂)
  have hsplit : (∑ i : Fin K, isingSpin (τ₁ i) * isingSpin (τ₂ i)) = UN + Um :=
    Fin.sum_univ_add (fun i : Fin K ↦ isingSpin (τ₁ i) * isingSpin (τ₂ i))
  have hRN_eq : RN = (N : ℝ)⁻¹ * UN := by
    dsimp only [RN]
    rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    rfl
  have hRK_eq : RK = (K : ℝ)⁻¹ * ((N : ℝ) * RN + Um) := by
    dsimp only [RK]
    rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply]
    rw [hsplit, hRN_eq, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  have hUm_abs : |Um| ≤ (m : ℝ) := by
    calc |Um| ≤
          ∑ j : Fin m,
            |isingSpin (τ₁ (Fin.natAdd N j)) * isingSpin (τ₂ (Fin.natAdd N j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = (m : ℝ) := by simp [abs_mul, abs_isingSpin]
  have hRN_abs : |RN| ≤ 1 := abs_pSpinOverlap_le_one _ _
  have hid : RK - RN = (Um - (m : ℝ) * RN) / (K : ℝ) := by
    rw [hRK_eq]
    have hKNm : (K : ℝ) = (N : ℝ) + (m : ℝ) := by dsimp only [K]; push_cast; ring
    rw [hKNm]
    field_simp [hKpos.ne', show (N : ℝ) + (m : ℝ) ≠ 0 by positivity]
    ring
  rw [hid, abs_div, abs_of_pos hKpos]
  have hnum : |Um - (m : ℝ) * RN| ≤ 2 * (m : ℝ) := by
    have hm_abs : |(m : ℝ) * RN| = (m : ℝ) * |RN| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    calc |Um - (m : ℝ) * RN| ≤ |Um| + |(m : ℝ) * RN| := abs_sub _ _
      _ = |Um| + (m : ℝ) * |RN| := by rw [hm_abs]
      _ ≤ (m : ℝ) + (m : ℝ) * 1 := add_le_add hUm_abs
          (mul_le_mul_of_nonneg_left hRN_abs (Nat.cast_nonneg m))
      _ = 2 * (m : ℝ) := by ring
  have hNK : (N : ℝ) ≤ (K : ℝ) := by dsimp only [K]; exact_mod_cast Nat.le_add_right N m
  exact div_le_div₀ (by positivity) hnum hNpos hNK

private lemma sub_mul_sum_range_pow (x y : ℝ) (n : ℕ) :
    (x - y) * ∑ r ∈ Finset.range (n + 1), x ^ r * y ^ (n - r) = x ^ (n + 1) - y ^ (n + 1) := by
  have hterm (r : ℕ) (hr : r ∈ Finset.range (n + 1)) :
      (x - y) * (x ^ r * y ^ (n - r)) =
        x ^ (r + 1) * y ^ (n + 1 - (r + 1)) - x ^ r * y ^ (n + 1 - r) := by
    have hr_le : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have h1 : n + 1 - (r + 1) = n - r := by omega
    have h2 : n + 1 - r = (n - r) + 1 := by omega
    rw [h1, h2, pow_succ x r, pow_succ y (n - r)]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm,
    Finset.sum_range_sub (fun r ↦ x ^ r * y ^ (n + 1 - r)) (n + 1)]
  simp

/-- Covariance comparison bound for the `(K + 1)`-spin truncated Hamiltonian versus the
effective `K`-spin Hamiltonian plus the `N`-spin limiting cavity Z field `mixedLimZ`. -/
lemma abs_cov_succ_sub_le {N : ℕ} (hN : 1 ≤ N) (m M : ℕ) (β : ℕ → ℝ)
    (p₁ p₂ : (Fin (N + m) → Bool) × Bool) :
    |cov[fun g ↦ truncPSpinHam (N + m + 1) M β g (Fin.snoc p₁.1 p₁.2),
        fun g ↦ truncPSpinHam (N + m + 1) M β g (Fin.snoc p₂.1 p₂.2);
        truncCouplingMeasure (N + m + 1) M] -
      (cov[fun g' ↦ truncPSpinHam (N + m) M (effTruncWeights (N + m) β) g' p₁.1,
          fun g' ↦ truncPSpinHam (N + m) M (effTruncWeights (N + m) β) g' p₂.1;
          truncCouplingMeasure (N + m) M] +
        (isingSpin p₁.2 * isingSpin p₂.2) *
          cov[fun rc ↦ mixedLimZ N M β rc (pertExtSpinRestr p₁.1),
            fun rc ↦ mixedLimZ N M β rc (pertExtSpinRestr p₂.1); mixedLimZMeasure N M])| ≤
      2 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) := by
  have hK : 1 ≤ N + m := le_trans hN (Nat.le_add_right N m)
  rw [cov_truncPSpinHam (by omega : 1 ≤ N + m + 1) M β (Fin.snoc p₁.1 p₁.2) (Fin.snoc p₂.1 p₂.2),
    cov_truncPSpinHam hK M (effTruncWeights (N + m) β) p₁.1 p₂.1,
    cov_mixedLimZ hN M β (pertExtSpinRestr p₁.1) (pertExtSpinRestr p₂.1),
    pSpinCovDeriv_trunc_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  let K : ℕ := N + m
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let U : ℝ := ∑ i : Fin K, isingSpin (p₁.1 i) * isingSpin (p₂.1 i)
  let c : ℝ := isingSpin p₁.2 * isingSpin p₂.2
  let RN : ℝ := pSpinOverlap (pertExtSpinRestr p₁.1) (pertExtSpinRestr p₂.1)
  let RK : ℝ := pSpinOverlap p₁.1 p₂.1
  let x₁ : ℝ := (U + c) / ((K : ℝ) + 1)
  let x₂ : ℝ := U / ((K : ℝ) + 1)
  have hU_eq : U = (K : ℝ) * RK := by
    dsimp only [U, RK]
    rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply]
    change (∑ i : Fin K, isingSpin (p₁.1 i) * isingSpin (p₂.1 i)) =
      (K : ℝ) * ((K : ℝ)⁻¹ * ∑ i : Fin K, isingSpin (p₁.1 i) * isingSpin (p₂.1 i))
    field_simp [hKpos.ne']
  have hsnoc : pSpinOverlap (Fin.snoc p₁.1 p₁.2) (Fin.snoc p₂.1 p₂.2) = x₁ := by
    dsimp only [K, U, c, x₁]
    rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    push_cast
    ring
  have hRK_eq : RK = x₂ * (((K : ℝ) + 1) / (K : ℝ)) := by
    dsimp only [x₂]; rw [hU_eq]; field_simp [hKpos.ne', hK1pos.ne']
  have hRK_abs : |RK| ≤ 1 := abs_pSpinOverlap_le_one p₁.1 p₂.1
  have hRN_abs : |RN| ≤ 1 := abs_pSpinOverlap_le_one _ _
  have hc_abs : |c| = 1 := by dsimp only [c]; rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
  have hU_abs : |U| ≤ (K : ℝ) := by
    rw [hU_eq, abs_mul, abs_of_pos hKpos]
    exact mul_le_of_le_one_right hKpos.le hRK_abs
  have hx1_abs : |x₁| ≤ 1 := by
    dsimp only [x₁]
    rw [abs_div, abs_of_pos hK1pos]
    exact div_le_one_of_le₀ ((abs_add_le U c).trans (by linarith)) hK1pos.le
  have hx2_abs : |x₂| ≤ 1 := by
    dsimp only [x₂]
    rw [abs_div, abs_of_pos hK1pos]
    exact div_le_one_of_le₀ (by linarith) hK1pos.le
  have hRN_diff := abs_R_ext_sub_R_restr_le hN m p₁.1 p₂.1
  change |RK - RN| ≤ 2 * (m : ℝ) / (N : ℝ) at hRN_diff
  have hx1_RK : |x₁ - RK| ≤ 2 / (N : ℝ) := by
    have hid : x₁ - RK = (c - RK) / ((K : ℝ) + 1) := by
      dsimp only [x₁]; rw [hU_eq]; field_simp [hK1pos.ne']; ring
    rw [hid, abs_div, abs_of_pos hK1pos]
    have hnum : |c - RK| ≤ 2 := (abs_sub c RK).trans (by linarith)
    have hNK1 : (N : ℝ) ≤ (K : ℝ) + 1 := by dsimp only [K]; push_cast; linarith
    exact div_le_div₀ zero_le_two hnum hNpos hNK1
  have hx2_RK : |x₂ - RK| ≤ 1 / (N : ℝ) := by
    have hid : x₂ - RK = (-RK) / ((K : ℝ) + 1) := by
      dsimp only [x₂]; rw [hU_eq]; field_simp [hK1pos.ne']; ring
    rw [hid, abs_div, abs_neg, abs_of_pos hK1pos]
    have hNK1 : (N : ℝ) ≤ (K : ℝ) + 1 := by dsimp only [K]; push_cast; linarith
    exact div_le_div₀ zero_le_one hRK_abs hNpos hNK1
  have hx1_RN : |x₁ - RN| ≤ 2 * ((m : ℝ) + 1) / (N : ℝ) := by
    calc |x₁ - RN| ≤ |x₁ - RK| + |RK - RN| := abs_sub_le _ _ _
      _ ≤ 2 / (N : ℝ) + 2 * (m : ℝ) / (N : ℝ) := add_le_add hx1_RK hRN_diff
      _ = 2 * ((m : ℝ) + 1) / (N : ℝ) := by ring
  have hx2_RN : |x₂ - RN| ≤ 2 * ((m : ℝ) + 1) / (N : ℝ) := by
    calc |x₂ - RN| ≤ |x₂ - RK| + |RK - RN| := abs_sub_le _ _ _
      _ ≤ 1 / (N : ℝ) + 2 * (m : ℝ) / (N : ℝ) := add_le_add hx2_RK hRN_diff
      _ ≤ 2 * ((m : ℝ) + 1) / (N : ℝ) := by
          rw [← add_div, div_le_div_iff_of_pos_right hNpos]; linarith
  have hterm (j : Fin M) :
      |(β (j.1 + 2)) ^ 2 * ((K : ℝ) + 1) * x₁ ^ (j.1 + 2) -
        ((effTruncWeights K β (j.1 + 2)) ^ 2 * (K : ℝ) * RK ^ (j.1 + 2) +
          c * (((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 * RN ^ (j.1 + 1)))| ≤
        2 * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1) * (β (j.1 + 2)) ^ 2 *
          ((m : ℝ) + 1) / (N : ℝ) := by
    rw [effTruncWeights_sq_eq]
    have heff_eq :
        (β (j.1 + 2)) ^ 2 * ((K : ℝ) / ((K : ℝ) + 1)) ^ (j.1 + 1) * (K : ℝ) *
            RK ^ (j.1 + 2) =
          (β (j.1 + 2)) ^ 2 * ((K : ℝ) + 1) * x₂ ^ (j.1 + 2) := by
      have hRK2 : RK = (K : ℝ)⁻¹ * U := by rw [hU_eq]; field_simp [hKpos.ne']
      rw [hRK2, div_pow, mul_pow, inv_pow]
      dsimp only [x₂]
      rw [div_pow, pow_succ ((K : ℝ) + 1) (j.1 + 1), pow_succ (K : ℝ) (j.1 + 1)]
      field_simp [hKpos.ne', hK1pos.ne']
    rw [heff_eq]
    have hpow_diff : x₁ ^ (j.1 + 2) - x₂ ^ (j.1 + 2) =
        (x₁ - x₂) * ∑ r ∈ Finset.range (j.1 + 2), x₁ ^ r * x₂ ^ (j.1 + 1 - r) :=
      (sub_mul_sum_range_pow x₁ x₂ (j.1 + 1)).symm
    have hx12 : ((K : ℝ) + 1) * (x₁ - x₂) = c := by
      dsimp only [x₁, x₂]; field_simp [hK1pos.ne']; ring
    have hsum_c :
        (β (j.1 + 2)) ^ 2 * ((K : ℝ) + 1) *
            ((x₁ - x₂) * ∑ r ∈ Finset.range (j.1 + 2), x₁ ^ r * x₂ ^ (j.1 + 1 - r)) =
          (β (j.1 + 2)) ^ 2 * c *
            ∑ r ∈ Finset.range (j.1 + 2), x₁ ^ r * x₂ ^ (j.1 + 1 - r) := by
      rw [show (β (j.1 + 2)) ^ 2 * ((K : ℝ) + 1) *
            ((x₁ - x₂) * ∑ r ∈ Finset.range (j.1 + 2), x₁ ^ r * x₂ ^ (j.1 + 1 - r)) =
          (β (j.1 + 2)) ^ 2 * (((K : ℝ) + 1) * (x₁ - x₂)) *
            ∑ r ∈ Finset.range (j.1 + 2), x₁ ^ r * x₂ ^ (j.1 + 1 - r) by ring, hx12]
    have hsum_RN :
        c * (((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 * RN ^ (j.1 + 1)) =
          (β (j.1 + 2)) ^ 2 * c * ∑ _r ∈ Finset.range (j.1 + 2), RN ^ (j.1 + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    have hfac :
        (β (j.1 + 2)) ^ 2 * ((K : ℝ) + 1) * x₁ ^ (j.1 + 2) -
          ((β (j.1 + 2)) ^ 2 * ((K : ℝ) + 1) * x₂ ^ (j.1 + 2) +
            c * (((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 * RN ^ (j.1 + 1))) =
          (β (j.1 + 2)) ^ 2 * c *
            ∑ r ∈ Finset.range (j.1 + 2), (x₁ ^ r * x₂ ^ (j.1 + 1 - r) - RN ^ (j.1 + 1)) := by
      calc (β (j.1 + 2)) ^ 2 * ((K : ℝ) + 1) * x₁ ^ (j.1 + 2) -
            ((β (j.1 + 2)) ^ 2 * ((K : ℝ) + 1) * x₂ ^ (j.1 + 2) +
              c * (((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 * RN ^ (j.1 + 1)))
          = (β (j.1 + 2)) ^ 2 * ((K : ℝ) + 1) * (x₁ ^ (j.1 + 2) - x₂ ^ (j.1 + 2)) -
              c * (((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 * RN ^ (j.1 + 1)) := by ring
        _ = (β (j.1 + 2)) ^ 2 * c *
              ∑ r ∈ Finset.range (j.1 + 2), x₁ ^ r * x₂ ^ (j.1 + 1 - r) -
            (β (j.1 + 2)) ^ 2 * c * ∑ _r ∈ Finset.range (j.1 + 2), RN ^ (j.1 + 1) := by
            rw [hpow_diff, hsum_c, hsum_RN]
        _ = (β (j.1 + 2)) ^ 2 * c *
              ∑ r ∈ Finset.range (j.1 + 2),
                (x₁ ^ r * x₂ ^ (j.1 + 1 - r) - RN ^ (j.1 + 1)) := by
            rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), hc_abs, mul_one]
    have hsum_le :
        |∑ r ∈ Finset.range (j.1 + 2), (x₁ ^ r * x₂ ^ (j.1 + 1 - r) - RN ^ (j.1 + 1))| ≤
          ((j.1 : ℝ) + 2) * (((j.1 : ℝ) + 1) * (2 * ((m : ℝ) + 1) / (N : ℝ))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_r : ∀ r ∈ Finset.range (j.1 + 2),
          |x₁ ^ r * x₂ ^ (j.1 + 1 - r) - RN ^ (j.1 + 1)| ≤
            ((j.1 : ℝ) + 1) * (2 * ((m : ℝ) + 1) / (N : ℝ)) := fun r hr ↦ by
        have hr_le : r ≤ j.1 + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        have hadd : r + (j.1 + 1 - r) = j.1 + 1 := Nat.add_sub_cancel' hr_le
        have h0 :=
          abs_pow_mul_pow_sub_pow_le hx1_abs hx2_abs hRN_abs hx1_RN hx2_RN r (j.1 + 1 - r)
        rwa [hadd, Nat.cast_add, Nat.cast_one] at h0
      exact (Finset.sum_le_sum hterm_r).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring)
    calc (β (j.1 + 2)) ^ 2 *
          |∑ r ∈ Finset.range (j.1 + 2), (x₁ ^ r * x₂ ^ (j.1 + 1 - r) - RN ^ (j.1 + 1))|
        ≤ (β (j.1 + 2)) ^ 2 *
            (((j.1 : ℝ) + 2) * (((j.1 : ℝ) + 1) * (2 * ((m : ℝ) + 1) / (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = 2 * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1) * (β (j.1 + 2)) ^ 2 *
            ((m : ℝ) + 1) / (N : ℝ) := by
          ring
  have hsum_terms :
      (∑ j : Fin M,
        |(β (j.1 + 2)) ^ 2 * ((K : ℝ) + 1) *
            (pSpinOverlap (Fin.snoc p₁.1 p₁.2) (Fin.snoc p₂.1 p₂.2)) ^ (j.1 + 2) -
          ((effTruncWeights K β (j.1 + 2)) ^ 2 * (K : ℝ) *
              (pSpinOverlap p₁.1 p₂.1) ^ (j.1 + 2) +
            c * (((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 * RN ^ (j.1 + 1)))|) ≤
        2 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) := by
    have hsum_le :
        (∑ j : Fin M,
          |(β (j.1 + 2)) ^ 2 * ((K : ℝ) + 1) *
              (pSpinOverlap (Fin.snoc p₁.1 p₁.2) (Fin.snoc p₂.1 p₂.2)) ^ (j.1 + 2) -
            ((effTruncWeights K β (j.1 + 2)) ^ 2 * (K : ℝ) *
                (pSpinOverlap p₁.1 p₂.1) ^ (j.1 + 2) +
              c * (((j.1 : ℝ) + 2) * (β (j.1 + 2)) ^ 2 * RN ^ (j.1 + 1)))|) ≤
          ∑ j : Fin M, 2 * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1) * (β (j.1 + 2)) ^ 2 *
            ((m : ℝ) + 1) / (N : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ by
        have hj := hterm j
        simpa only [hsnoc] using hj
    refine hsum_le.trans_eq ?_
    simp_rw [pSpinCovSecondDeriv_trunc_eq_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  refine le_trans ?_ hsum_terms
  refine Finset.sum_le_sum fun j _ ↦ le_of_eq (congrArg abs ?_)
  dsimp only [K, RK, RN, c]
  push_cast
  ring

/-- Covariance comparison bound for the `K`-spin truncated Hamiltonian versus the
effective `K`-spin Hamiltonian plus the `N`-spin limiting cavity Y field `mixedLimY`. -/
lemma abs_cov_curr_sub_le {N : ℕ} (hN : 1 ≤ N) (m M : ℕ) (β : ℕ → ℝ)
    (τ₁ τ₂ : Fin (N + m) → Bool) :
    |cov[fun g ↦ truncPSpinHam (N + m) M β g τ₁, fun g ↦ truncPSpinHam (N + m) M β g τ₂;
        truncCouplingMeasure (N + m) M] -
      (cov[fun g' ↦ truncPSpinHam (N + m) M (effTruncWeights (N + m) β) g' τ₁,
          fun g' ↦ truncPSpinHam (N + m) M (effTruncWeights (N + m) β) g' τ₂;
          truncCouplingMeasure (N + m) M] +
        cov[fun y ↦ mixedLimY N M β y (pertExtSpinRestr τ₁),
          fun y ↦ mixedLimY N M β y (pertExtSpinRestr τ₂); truncCouplingMeasure N M])| ≤
      2 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) := by
  have hK : 1 ≤ N + m := le_trans hN (Nat.le_add_right N m)
  rw [cov_truncPSpinHam hK M β τ₁ τ₂,
    cov_truncPSpinHam hK M (effTruncWeights (N + m) β) τ₁ τ₂,
    cov_mixedLimY hN M β (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂),
    pSpinCovTheta_trunc_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  let K : ℕ := N + m
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let RK : ℝ := pSpinOverlap τ₁ τ₂
  let RN : ℝ := pSpinOverlap (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂)
  have hRK_abs : |RK| ≤ 1 := abs_pSpinOverlap_le_one τ₁ τ₂
  have hRN_abs : |RN| ≤ 1 := abs_pSpinOverlap_le_one _ _
  have hR_diff := abs_R_ext_sub_R_restr_le hN m τ₁ τ₂
  change |RK - RN| ≤ 2 * (m : ℝ) / (N : ℝ) at hR_diff
  let q : ℝ := (K : ℝ) / ((K : ℝ) + 1)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := div_le_one_of_le₀ (by linarith) hK1pos.le
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
  have hq_diff : |1 - q| = 1 / ((K : ℝ) + 1) := by
    have h1q : 1 - q = 1 / ((K : ℝ) + 1) := by dsimp only [q]; field_simp [hK1pos.ne']; ring
    rw [h1q, abs_of_pos (div_pos one_pos hK1pos)]
  have hterm (j : Fin M) :
      |(β (j.1 + 2)) ^ 2 * (K : ℝ) * RK ^ (j.1 + 2) -
        ((effTruncWeights K β (j.1 + 2)) ^ 2 * (K : ℝ) * RK ^ (j.1 + 2) +
          ((j.1 : ℝ) + 1) * (β (j.1 + 2)) ^ 2 * RN ^ (j.1 + 2))| ≤
        2 * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1) * (β (j.1 + 2)) ^ 2 *
          ((m : ℝ) + 1) / (N : ℝ) := by
    rw [effTruncWeights_sq_eq]
    change |(β (j.1 + 2)) ^ 2 * (K : ℝ) * RK ^ (j.1 + 2) -
        ((β (j.1 + 2)) ^ 2 * q ^ (j.1 + 1) * (K : ℝ) * RK ^ (j.1 + 2) +
          ((j.1 : ℝ) + 1) * (β (j.1 + 2)) ^ 2 * RN ^ (j.1 + 2))| ≤ _
    have hK_geom : (K : ℝ) * (1 - q ^ (j.1 + 1)) =
        ∑ r ∈ Finset.range (j.1 + 1), q ^ (r + 1) := by
      have hgeom := sub_mul_sum_range_pow 1 q j.1
      simp only [one_pow, one_mul] at hgeom
      have hsum_q : (∑ r ∈ Finset.range (j.1 + 1), q ^ (j.1 - r)) =
          ∑ r ∈ Finset.range (j.1 + 1), q ^ r := by
        rw [← Finset.sum_range_reflect (fun r ↦ q ^ r) (j.1 + 1)]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [Nat.add_sub_cancel]
      have h1q_mul : (K : ℝ) * (1 - q) = q := by dsimp only [q]; field_simp [hK1pos.ne']; ring
      calc (K : ℝ) * (1 - q ^ (j.1 + 1))
          = (K : ℝ) * ((1 - q) * ∑ r ∈ Finset.range (j.1 + 1), q ^ (j.1 - r)) := by
            rw [← hgeom]
        _ = ((K : ℝ) * (1 - q)) * ∑ r ∈ Finset.range (j.1 + 1), q ^ r := by rw [hsum_q]; ring
        _ = q * ∑ r ∈ Finset.range (j.1 + 1), q ^ r := by rw [h1q_mul]
        _ = ∑ r ∈ Finset.range (j.1 + 1), q ^ (r + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ']
    have hcoeff_diff :
        |(K : ℝ) * (1 - q ^ (j.1 + 1)) - ((j.1 : ℝ) + 1)| ≤
          ((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2) / (N : ℝ) := by
      rw [hK_geom]
      have hid : (∑ r ∈ Finset.range (j.1 + 1), q ^ (r + 1)) - ((j.1 : ℝ) + 1) =
          ∑ r ∈ Finset.range (j.1 + 1), (q ^ (r + 1) - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      rw [hid]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have htr : ∀ r ∈ Finset.range (j.1 + 1),
          |q ^ (r + 1) - 1| ≤ ((j.1 : ℝ) + 2) / (N : ℝ) := fun r hr ↦ by
        have h1 := abs_pow_sub_pow_le_of_le_one hq_abs (by norm_num : |(1 : ℝ)| ≤ 1) (r + 1)
        rw [one_pow, abs_sub_comm q 1, hq_diff] at h1
        have hr_lt : r < j.1 + 1 := Finset.mem_range.mp hr
        have hr_le : ((r + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) + 2 := by
          exact_mod_cast (by omega : r + 1 ≤ j.1 + 2)
        have hNK1 : (N : ℝ) ≤ (K : ℝ) + 1 := by dsimp only [K]; push_cast; linarith
        calc |q ^ (r + 1) - 1|
            ≤ ((r + 1 : ℕ) : ℝ) * (1 / ((K : ℝ) + 1)) := h1
          _ ≤ ((j.1 : ℝ) + 2) * (1 / (N : ℝ)) :=
              mul_le_mul hr_le (div_le_div_of_nonneg_left zero_le_one hNpos hNK1)
                (by positivity) (by positivity)
          _ = ((j.1 : ℝ) + 2) / (N : ℝ) := by ring
      exact (Finset.sum_le_sum htr).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring)
    have hpow_R : |RK ^ (j.1 + 2) - RN ^ (j.1 + 2)| ≤
        ((j.1 : ℝ) + 2) * (2 * (m : ℝ) / (N : ℝ)) := by
      have h1 := abs_pow_sub_pow_le_of_le_one hRK_abs hRN_abs (j.1 + 2)
      refine h1.trans (mul_le_mul_of_nonneg_left hR_diff (Nat.cast_nonneg _)) |>.trans_eq ?_
      push_cast; ring
    have hfac :
        (β (j.1 + 2)) ^ 2 * (K : ℝ) * RK ^ (j.1 + 2) -
          ((β (j.1 + 2)) ^ 2 * q ^ (j.1 + 1) * (K : ℝ) * RK ^ (j.1 + 2) +
            ((j.1 : ℝ) + 1) * (β (j.1 + 2)) ^ 2 * RN ^ (j.1 + 2)) =
          (β (j.1 + 2)) ^ 2 *
            (((K : ℝ) * (1 - q ^ (j.1 + 1)) - ((j.1 : ℝ) + 1)) * RK ^ (j.1 + 2) +
              ((j.1 : ℝ) + 1) * (RK ^ (j.1 + 2) - RN ^ (j.1 + 2))) := by
      ring
    rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hRK_pow : |RK ^ (j.1 + 2)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hRK_abs
    have hinner :
        |((K : ℝ) * (1 - q ^ (j.1 + 1)) - ((j.1 : ℝ) + 1)) * RK ^ (j.1 + 2) +
            ((j.1 : ℝ) + 1) * (RK ^ (j.1 + 2) - RN ^ (j.1 + 2))| ≤
          2 * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1) * ((m : ℝ) + 1) / (N : ℝ) := by
      calc |((K : ℝ) * (1 - q ^ (j.1 + 1)) - ((j.1 : ℝ) + 1)) * RK ^ (j.1 + 2) +
              ((j.1 : ℝ) + 1) * (RK ^ (j.1 + 2) - RN ^ (j.1 + 2))|
          ≤ |((K : ℝ) * (1 - q ^ (j.1 + 1)) - ((j.1 : ℝ) + 1)) * RK ^ (j.1 + 2)| +
              |((j.1 : ℝ) + 1) * (RK ^ (j.1 + 2) - RN ^ (j.1 + 2))| := abs_add_le _ _
        _ = |(K : ℝ) * (1 - q ^ (j.1 + 1)) - ((j.1 : ℝ) + 1)| * |RK ^ (j.1 + 2)| +
              ((j.1 : ℝ) + 1) * |RK ^ (j.1 + 2) - RN ^ (j.1 + 2)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j.1 : ℝ) + 1)]
        _ ≤ (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2) / (N : ℝ)) * 1 +
              ((j.1 : ℝ) + 1) * (((j.1 : ℝ) + 2) * (2 * (m : ℝ) / (N : ℝ))) :=
            add_le_add (mul_le_mul hcoeff_diff hRK_pow (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left hpow_R (by positivity))
        _ ≤ 2 * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1) * ((m : ℝ) + 1) / (N : ℝ) := by
            rw [mul_one, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
              div_le_div_iff_of_pos_right hNpos]
            nlinarith [show (0 : ℝ) ≤ ((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2) by positivity]
    calc (β (j.1 + 2)) ^ 2 *
          |((K : ℝ) * (1 - q ^ (j.1 + 1)) - ((j.1 : ℝ) + 1)) * RK ^ (j.1 + 2) +
            ((j.1 : ℝ) + 1) * (RK ^ (j.1 + 2) - RN ^ (j.1 + 2))|
        ≤ (β (j.1 + 2)) ^ 2 *
            (2 * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1) * ((m : ℝ) + 1) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
      _ = 2 * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1) * (β (j.1 + 2)) ^ 2 *
            ((m : ℝ) + 1) / (N : ℝ) := by
          ring
  have hsum_terms :
      (∑ j : Fin M,
        |(β (j.1 + 2)) ^ 2 * (K : ℝ) * RK ^ (j.1 + 2) -
          ((effTruncWeights K β (j.1 + 2)) ^ 2 * (K : ℝ) * RK ^ (j.1 + 2) +
            ((j.1 : ℝ) + 1) * (β (j.1 + 2)) ^ 2 * RN ^ (j.1 + 2))|) ≤
        2 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 * ((m : ℝ) + 1) / (N : ℝ) := by
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    simp_rw [pSpinCovSecondDeriv_trunc_eq_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  refine le_trans ?_ hsum_terms
  refine Finset.sum_le_sum fun j _ ↦ le_of_eq (congrArg abs ?_)
  dsimp only [K, RK, RN]
  push_cast
  ring

lemma abs_log_sum_mul_two_cosh_le' {S : Type*} [Fintype S]
    {w : S → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : S, w s = 1)
    (h : ℝ) (z : S → ℝ) :
    |Real.log (∑ s : S, w s * (2 * Real.cosh (z s + h)))| ≤
      Real.log 2 + |h| + ∑ s : S, |z s| := by
  set C : ℝ := |h| + ∑ s : S, |z s|
  have hlow_pt (s : S) : 2 ≤ 2 * Real.cosh (z s + h) := by
    linarith [Real.one_le_cosh (z s + h)]
  have hup_pt (s : S) : 2 * Real.cosh (z s + h) ≤ 2 * Real.exp C := by
    have hz_le : |z s| ≤ ∑ τ : S, |z τ| :=
      Finset.single_le_sum (fun τ _ ↦ abs_nonneg (z τ)) (Finset.mem_univ s)
    have h1 : z s + h ≤ C := by linarith [le_abs_self (z s), le_abs_self h]
    have h2 : -(z s + h) ≤ C := by linarith [neg_le_abs (z s), neg_le_abs h]
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
  have hlow : 2 ≤ ∑ s : S, w s * (2 * Real.cosh (z s + h)) := by
    calc (2 : ℝ) = ∑ s : S, w s * 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hlow_pt s) (hw_nn s)
  have hup : ∑ s : S, w s * (2 * Real.cosh (z s + h)) ≤ 2 * Real.exp C := by
    calc _ ≤ ∑ s : S, w s * (2 * Real.exp C) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hup_pt s) (hw_nn s)
      _ = 2 * Real.exp C := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hlog_lo : 0 ≤ Real.log (∑ s : S, w s * (2 * Real.cosh (z s + h))) :=
    Real.log_nonneg (by linarith)
  have hlog_hi : Real.log (∑ s : S, w s * (2 * Real.cosh (z s + h))) ≤ Real.log 2 + C := by
    have h1 := Real.log_le_log (by linarith) hup
    rwa [Real.log_mul two_ne_zero (Real.exp_ne_zero C), Real.log_exp] at h1
  rw [abs_of_nonneg hlog_lo]
  dsimp only [C] at hlog_hi
  linarith

lemma abs_log_sum_mul_exp_le' {S : Type*} [Fintype S]
    {w : S → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : S, w s = 1) (y : S → ℝ) :
    |Real.log (∑ s : S, w s * Real.exp (y s))| ≤ ∑ s : S, |y s| := by
  set C : ℝ := ∑ s : S, |y s|
  have hlow_pt (s : S) : Real.exp (-C) ≤ Real.exp (y s) := by
    have hle : -C ≤ y s := by
      have hmem := Finset.single_le_sum (fun τ _ ↦ abs_nonneg (y τ)) (Finset.mem_univ s)
      linarith [neg_abs_le (y s)]
    exact Real.exp_le_exp.mpr hle
  have hup_pt (s : S) : Real.exp (y s) ≤ Real.exp C :=
    Real.exp_le_exp.mpr ((le_abs_self (y s)).trans
      (Finset.single_le_sum (fun τ _ ↦ abs_nonneg (y τ)) (Finset.mem_univ s)))
  have hlow : Real.exp (-C) ≤ ∑ s : S, w s * Real.exp (y s) := by
    calc Real.exp (-C) = ∑ s : S, w s * Real.exp (-C) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hlow_pt s) (hw_nn s)
  have hup : ∑ s : S, w s * Real.exp (y s) ≤ Real.exp C := by
    calc _ ≤ ∑ s : S, w s * Real.exp C :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hup_pt s) (hw_nn s)
      _ = Real.exp C := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hsum_pos : 0 < ∑ s : S, w s * Real.exp (y s) := lt_of_lt_of_le (Real.exp_pos _) hlow
  have h1 := Real.log_le_log (Real.exp_pos _) hlow
  have h2 := Real.log_le_log hsum_pos hup
  rw [Real.log_exp] at h1 h2
  exact abs_le.mpr ⟨h1, h2⟩

lemma integrable_log_mixedGenPert_g (N m M : ℕ) (β' : ℕ → ℝ) (h s : ℝ)
    (u : Fin N → ℝ) (z : PertSpinIdx N N → ℝ) :
    Integrable (fun g : TruncCouplingIdx (N + m) M → ℝ ↦
      Real.log (genPertPartition (mixedExtH0 N m M β' h) pertExtSpinRestr s u g z))
      (truncCouplingMeasure (N + m) M) := by
  let b (τ : Fin (N + m) → Bool) : ℝ :=
    h * ∑ i : Fin (N + m), isingSpin (τ i) + pertHamiltonian s u z (pertExtSpinRestr τ)
  let A (τ : Fin (N + m) → Bool) (p : TruncCouplingIdx (N + m) M) : ℝ :=
    (β' (p.1.1 + 2) / ((N + m : ℕ) : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 2), isingSpin (τ (p.2 r))
  have heq (g : TruncCouplingIdx (N + m) M → ℝ) :
      Real.log (genPertPartition (mixedExtH0 N m M β' h) pertExtSpinRestr s u g z) =
        Real.log (∑ τ : Fin (N + m) → Bool, Real.exp (b τ + ∑ p, A τ p * g p)) := by
    congr 1
    rw [genPertPartition_def]
    refine Finset.sum_congr rfl fun τ _ ↦ congrArg Real.exp ?_
    have hS : truncPSpinHam (N + m) M β' g τ = ∑ p, A τ p * g p := by
      rw [truncPSpinHam_def]
      exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [A]; ring
    dsimp only [mixedExtH0, b]; rw [hS]; ring
  simp_rw [heq, truncCouplingMeasure_def]
  exact integrable_log_sum_exp_of_hasGaussianLaw b (hasGaussianLaw_linComb_pi A)

lemma integrable_log_mixedGenPert_gz (N m M : ℕ) (β' : ℕ → ℝ) (h s : ℝ)
    (u : Fin N → ℝ) :
    Integrable (fun q : (TruncCouplingIdx (N + m) M → ℝ) × (PertSpinIdx N N → ℝ) ↦
      Real.log (genPertPartition (mixedExtH0 N m M β' h) pertExtSpinRestr s u q.1 q.2))
      ((truncCouplingMeasure (N + m) M).prod (pertCouplingMeasure N N)) := by
  let K : ℕ := N + m
  have hcont : Continuous (fun q : (TruncCouplingIdx K M → ℝ) × (PertSpinIdx N N → ℝ) ↦
      Real.log (genPertPartition (mixedExtH0 N m M β' h) pertExtSpinRestr s u q.1 q.2)) := by
    refine Continuous.log ?_ fun q ↦
      (genPertPartition_pos (mixedExtH0 N m M β' h) pertExtSpinRestr s u q.1 q.2).ne'
    refine continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp ?_
    have h1 : Continuous (fun q : (TruncCouplingIdx K M → ℝ) × (PertSpinIdx N N → ℝ) ↦
        mixedExtH0 N m M β' h q.1 σ) :=
      (continuous_mixedExtH0 N m M β' h σ).comp continuous_fst
    have h2 : Continuous (fun q : (TruncCouplingIdx K M → ℝ) × (PertSpinIdx N N → ℝ) ↦
        pertHamiltonian s u q.2 (pertExtSpinRestr σ)) := by
      simp_rw [pertHamiltonian_def]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul ((continuous_pertTermField p (pertExtSpinRestr σ)).comp
          continuous_snd))
    exact h1.add h2
  let C (q : (TruncCouplingIdx K M → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
    ∑ p : TruncCouplingIdx K M,
        |β' (p.1.1 + 2) / (K : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)| * |q.1 p| +
      |h| * (K : ℝ) +
      |s| * ∑ p : Fin N, pertWeight p.1 * |u p| *
        ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
          ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|)
  have hg_int (p : TruncCouplingIdx K M) :
      Integrable (fun q : (TruncCouplingIdx K M → ℝ) × (PertSpinIdx N N → ℝ) ↦ |q.1 p|)
        ((truncCouplingMeasure K M).prod (pertCouplingMeasure N N)) := by
    have hmp := measurePreserving_eval (fun _ : TruncCouplingIdx K M ↦ gaussianReal 0 1) p
    have h1 :
        Integrable (fun g : TruncCouplingIdx K M → ℝ ↦ |g p|) (truncCouplingMeasure K M) :=
      (hmp.integrable_comp_of_integrable
        ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two)).abs
    exact h1.comp_fst (pertCouplingMeasure N N)
  have hz_int (idx : PertSpinIdx N N) :
      Integrable (fun q : (TruncCouplingIdx K M → ℝ) × (PertSpinIdx N N → ℝ) ↦ |q.2 idx|)
        ((truncCouplingMeasure K M).prod (pertCouplingMeasure N N)) := by
    have hmp := measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) idx
    have h1 : Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z idx|) (pertCouplingMeasure N N) :=
      (hmp.integrable_comp_of_integrable
        ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two)).abs
    exact h1.comp_snd (truncCouplingMeasure K M)
  have hdom : Integrable (fun q ↦ (K : ℝ) * Real.log 2 + C q)
      ((truncCouplingMeasure K M).prod (pertCouplingMeasure N N)) := by
    refine (integrable_const _).add (((integrable_finsetSum Finset.univ fun p _ ↦
      (hg_int p).const_mul _).add (integrable_const _)).add ?_)
    exact (integrable_finsetSum Finset.univ fun p _ ↦
      ((integrable_finsetSum Finset.univ fun α _ ↦
        hz_int ⟨p, α⟩).const_mul _).const_mul _).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
  have hterm (σ : Fin K → Bool) :
      |mixedExtH0 N m M β' h q.1 σ + pertHamiltonian s u q.2 (pertExtSpinRestr σ)| ≤ C q := by
    have hH : |truncPSpinHam K M β' q.1 σ| ≤
        ∑ p : TruncCouplingIdx K M,
          |β' (p.1.1 + 2) / (K : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)| * |q.1 p| := by
      rw [truncPSpinHam_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
      rw [abs_mul, abs_mul, Finset.abs_prod]
      simp [abs_isingSpin]
    have hmag : |h * ∑ i : Fin K, isingSpin (σ i)| ≤ |h| * (K : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])) (abs_nonneg _)
    have hpert : |pertHamiltonian s u q.2 (pertExtSpinRestr σ)| ≤
        |s| * ∑ p : Fin N, pertWeight p.1 * |u p| *
          ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) := by
      rw [pertHamiltonian_def, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pertWeight_nonneg p.1)]
      have hp_abs : |pertTermField p q.2 (pertExtSpinRestr σ)| ≤
          (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩| := by
        rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]; simp [abs_isingSpin]
      exact mul_le_mul_of_nonneg_left hp_abs (mul_nonneg (pertWeight_nonneg p.1) (abs_nonneg _))
    calc |mixedExtH0 N m M β' h q.1 σ + pertHamiltonian s u q.2 (pertExtSpinRestr σ)|
        ≤ |truncPSpinHam K M β' q.1 σ| + |h * ∑ i : Fin K, isingSpin (σ i)| +
            |pertHamiltonian s u q.2 (pertExtSpinRestr σ)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ C q := add_le_add (add_le_add hH hmag) hpert
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlo : Real.exp (-C q) ≤
        genPertPartition (mixedExtH0 N m M β' h) pertExtSpinRestr s u q.1 q.2 := by
      rw [genPertPartition_def]
      exact (Real.exp_le_exp.mpr (neg_le_of_abs_le (hterm (fun _ ↦ true)))).trans
        (Finset.single_le_sum
          (f := fun σ ↦ Real.exp
            (mixedExtH0 N m M β' h q.1 σ + pertHamiltonian s u q.2 (pertExtSpinRestr σ)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ _))
    have h1 := Real.log_le_log (Real.exp_pos (-C q)) hlo
    rw [Real.log_exp] at h1
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  · have hup :
        genPertPartition (mixedExtH0 N m M β' h) pertExtSpinRestr s u q.1 q.2 ≤
          (2 : ℝ) ^ K * Real.exp (C q) := by
      rw [genPertPartition_def]
      exact (Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hterm σ))).trans_eq (by simp)
    exact (Real.log_le_log (genPertPartition_pos _ _ _ _ _ _) hup).trans_eq
      (by rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp])

end OneStepMixedCavity

end ProbabilityTheory
