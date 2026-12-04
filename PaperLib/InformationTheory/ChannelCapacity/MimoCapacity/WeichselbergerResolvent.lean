module

public import PaperLib.InformationTheory.MimoCapacity.ComplexGaussianStein
public import PaperLib.InformationTheory.MimoCapacity.Weichselberger
public import Mathlib.Topology.Defs.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.InformationTheory.MimoCapacity.ResolventCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Topology.Instances.Matrix

/-!
# Weichselberger MIMO Channel Resolvents, Woodbury Identities, and Complex Gaussian Stein IBP

This module develops the resolvent and dual resolvent calculus for multi-user Weichselberger MIMO
multiple-access channels (in the transmit eigenbasis `U_T = 1`), establishing Loewner and
quadratic-form bounds, leave-one-user-out Woodbury identities, pointwise bounds and continuity for
the random channel parameters `γ` and `ψ`, and complex Gaussian Stein integration-by-parts
identities on `InformationTheory.complexGaussianRealPi`.

## Main definitions

* `PaperLib.InformationTheory.weichselbergerHadamard`: Hadamard-weighted complex channel matrix
  `Ωtilde ⊙ H`.
* `PaperLib.InformationTheory.weichselbergerGram`: normalized received Gram matrix
  `σsq⁻¹ • ∑ k, F_k G_k Q_k G_kᴴ F_kᴴ`.
* `PaperLib.InformationTheory.weichselbergerRes`: receive-side resolvent `(1 + Gram)⁻¹`.
* `PaperLib.InformationTheory.weichselbergerLeaveOneGram`: leave-one-user-out receive matrix
  `1 + σsq⁻¹ • ∑ k' ≠ k, F_{k'} G_{k'} Q_{k'} G_{k'}ᴴ F_{k'}ᴴ`.
* `PaperLib.InformationTheory.weichselbergerDualRes`: transmit-side dual resolvent
  `(1 + σsq⁻¹ • B_kᴴ W_k⁻¹ B_k)⁻¹`.
* `PaperLib.InformationTheory.weichselbergerGamma`: random receive-side quadratic form `γ_{k,i}(H)`.
* `PaperLib.InformationTheory.weichselbergerPsi`: random transmit-side observable `ψ_{k,m}(H)`.

## Main results

* **Loewner and quadratic-form helpers**:
  `PaperLib.InformationTheory.re_dotProduct_conjTranspose_mul_le`,
  `PaperLib.InformationTheory.posSemidef_mul_conjTranspose_le_of_conjTranspose_mul_le`,
  `PaperLib.InformationTheory.posSemidef_mul_self_le_self_of_le_one`, and
  `PaperLib.InformationTheory.posSemidef_one_add_inv_mul_mul_inv_le`.
* **Positivity, Woodbury identities, bounds, and continuity**:
  `PaperLib.InformationTheory.weichselbergerGram_posSemidef`,
  `PaperLib.InformationTheory.weichselbergerRes_posDef`,
  `PaperLib.InformationTheory.weichselbergerRes_le_one`,
  `PaperLib.InformationTheory.weichselbergerLeaveOneGram_posDef`,
  `PaperLib.InformationTheory.weichselbergerLeaveOneGram_inv_le_one`,
  `PaperLib.InformationTheory.weichselbergerDualRes_posDef`,
  `PaperLib.InformationTheory.weichselbergerDualRes_le_one`,
  `PaperLib.InformationTheory.weichselbergerRes_eq_woodbury`,
  `PaperLib.InformationTheory.weichselbergerDualRes_eq_sub_res`,
  `PaperLib.InformationTheory.weichselbergerPsi_eq_sub_res`,
  `PaperLib.InformationTheory.weichselbergerGamma_nonneg`,
  `PaperLib.InformationTheory.weichselbergerGamma_le_col_norm_sq`,
  `PaperLib.InformationTheory.weichselbergerGamma_le`,
  `PaperLib.InformationTheory.weichselbergerPsi_nonneg`,
  `PaperLib.InformationTheory.weichselbergerPsi_le`,
  `PaperLib.InformationTheory.continuous_weichselbergerGram`,
  `PaperLib.InformationTheory.continuous_weichselbergerRes`,
  `PaperLib.InformationTheory.continuous_weichselbergerLeaveOneGram`,
  `PaperLib.InformationTheory.continuous_weichselbergerDualRes`,
  `PaperLib.InformationTheory.continuous_weichselbergerGamma`, and
  `PaperLib.InformationTheory.continuous_weichselbergerPsi`.
* **Complex Gaussian Stein identities**:
  `PaperLib.InformationTheory.integral_realPairToComplex_mul_eq` and
  `PaperLib.InformationTheory.integral_star_realPairToComplex_mul_eq`.

## References

* R. Couillet, M. Debbah, and J. W. Silverstein, *A deterministic equivalent for the analysis of
  correlated MIMO multiple access channels*, IEEE Trans. Inf. Theory 57(6) (2011), 3493–3514.
* A.-A. Lu, X. Gao, and C. Xiao, *Free deterministic equivalents for the analysis of MIMO multiple
  access channel for arbitrary antenna configurations*, IEEE Trans. Inf. Theory 62(8) (2016),
  4604–4629.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace PaperLib.InformationTheory

/-! ### 1. Loewner and quadratic-form helpers -/

private lemma star_dotProduct_self_re_eq_sum_norm_sq {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma star_dotProduct_self_re_nonneg {n : Type*} [Fintype n] (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self_re_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

private lemma star_dotProduct_self_re_pos {n : Type*} [Fintype n] {v : n → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self_re_eq_sum_norm_sq]
  have hne : ∃ i, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i, hi⟩ := hne
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩

private lemma norm_star_dotProduct_sq_le {n : Type*} [Fintype n] (x w : n → ℂ) :
    ‖star x ⬝ᵥ w‖ ^ 2 ≤ (star x ⬝ᵥ x).re * (star w ⬝ᵥ w).re := by
  rw [star_dotProduct_self_re_eq_sum_norm_sq, star_dotProduct_self_re_eq_sum_norm_sq]
  have h1 : ‖star x ⬝ᵥ w‖ ≤ ∑ i, ‖x i‖ * ‖w i‖ := by
    calc ‖star x ⬝ᵥ w‖
        = ‖∑ i, star (x i) * w i‖ := rfl
      _ ≤ ∑ i, ‖star (x i) * w i‖ := norm_sum_le _ _
      _ = ∑ i, ‖x i‖ * ‖w i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖x i‖) (fun i ↦ ‖w i‖))

private lemma posSemidef_one_sub_inv_one_add {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) :
    ((1 : Matrix m m ℂ) - (1 + M)⁻¹).PosSemidef := by
  have hdiff : ((1 + M) - (1 : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := by
    simpa only [one_smul, add_sub_cancel_left] using hM
  simpa only [inv_one, Complex.ofReal_one, one_smul] using
    posSemidef_sub_smul_one_of_inv_le (Matrix.PosDef.one.add_posSemidef hM) zero_lt_one hdiff

private lemma continuous_finset_sum_helper {X ι M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_matrix_mul_rect' {X : Type*} [TopologicalSpace X]
    {l m n : Type*} [Fintype m]
    {A : X → Matrix l m ℂ} {B : X → Matrix m n ℂ}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x ↦ A x * B x) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum_helper Finset.univ fun k _ ↦
    ((continuous_apply k).comp ((continuous_apply i).comp hA)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hB))

/-- If `Aᴴ * A ≼ c² • 1`, then `‖A v‖₂² ≤ c² ‖v‖₂²` for every vector `v`. -/
theorem re_dotProduct_conjTranspose_mul_le {L N : ℕ}
    {A : Matrix (Fin L) (Fin N) ℂ} {c : ℝ}
    (hA : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - Aᴴ * A).PosSemidef)
    (v : Fin N → ℂ) :
    (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ c ^ 2 * (star v ⬝ᵥ v).re := by
  have hq := hA.re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ ((((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - Aᴴ * A) *ᵥ v)).re
    at hq
  have hdot : star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    hdot, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hq
  linarith

/-- If `Aᴴ * A ≼ c² • 1` with `0 ≤ c`, then also `A * Aᴴ ≼ c² • 1`. -/
theorem posSemidef_mul_conjTranspose_le_of_conjTranspose_mul_le {L N : ℕ}
    {A : Matrix (Fin L) (Fin N) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hA : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - Aᴴ * A).PosSemidef) :
    (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - A * Aᴴ).PosSemidef := by
  have hc2 : 0 ≤ c ^ 2 := by rw [sq]; exact mul_nonneg hc hc
  have hHerm : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - A * Aᴴ).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x ↦ ?_⟩
  set y : Fin N → ℂ := Aᴴ *ᵥ x
  have hdot : star x ⬝ᵥ ((A * Aᴴ) *ᵥ x) = star y ⬝ᵥ y := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hst : star y = star x ᵥ* A := by
      simpa only [y, Matrix.conjTranspose_conjTranspose] using Matrix.star_mulVec Aᴴ x
    rw [hst]
  have him : 0 = (star x ⬝ᵥ
      ((((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - A * Aᴴ) *ᵥ x)).im := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      hdot, Complex.sub_im, smul_eq_mul, Complex.im_ofReal_mul]
    have him_self : ∀ {m : ℕ} (v : Fin m → ℂ), (star v ⬝ᵥ v).im = 0 := fun v ↦ by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
    rw [him_self x, him_self y, mul_zero, sub_zero]
  rw [Complex.nonneg_iff]
  refine ⟨?_, him⟩
  have hquad :
      (star x ⬝ᵥ ((((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - A * Aᴴ) *ᵥ x)).re =
        c ^ 2 * (star x ⬝ᵥ x).re - (star y ⬝ᵥ y).re := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      hdot, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hquad]
  by_cases hy : y = 0
  · simp only [hy, star_zero, dotProduct_zero, Complex.zero_re, sub_zero]
    exact mul_nonneg hc2 (star_dotProduct_self_re_nonneg x)
  · have hy_pos : 0 < (star y ⬝ᵥ y).re := star_dotProduct_self_re_pos hy
    have hy_eq : star y ⬝ᵥ y = star x ⬝ᵥ (A *ᵥ y) := by
      have hst : star y = star x ᵥ* A := by
        simpa only [y, Matrix.conjTranspose_conjTranspose] using Matrix.star_mulVec Aᴴ x
      rw [hst, ← Matrix.dotProduct_mulVec]
    have hre_le_norm : (star y ⬝ᵥ y).re ≤ ‖star y ⬝ᵥ y‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hcs := norm_star_dotProduct_sq_le x (A *ᵥ y)
    have hAy := re_dotProduct_conjTranspose_mul_le hA y
    have hsq : ((star y ⬝ᵥ y).re) ^ 2 ≤ (star x ⬝ᵥ x).re * (c ^ 2 * (star y ⬝ᵥ y).re) := by
      calc ((star y ⬝ᵥ y).re) ^ 2
          ≤ ‖star y ⬝ᵥ y‖ ^ 2 := pow_le_pow_left₀ hy_pos.le hre_le_norm 2
        _ = ‖star x ⬝ᵥ (A *ᵥ y)‖ ^ 2 := by rw [hy_eq]
        _ ≤ (star x ⬝ᵥ x).re * (star (A *ᵥ y) ⬝ᵥ (A *ᵥ y)).re := hcs
        _ ≤ (star x ⬝ᵥ x).re * (c ^ 2 * (star y ⬝ᵥ y).re) :=
            mul_le_mul_of_nonneg_left hAy (star_dotProduct_self_re_nonneg x)
    have hle : (star y ⬝ᵥ y).re ≤ c ^ 2 * (star x ⬝ᵥ x).re := by nlinarith
    linarith

/-- If `0 ≼ A ≼ 1`, then `A - A² ≽ 0`. -/
theorem posSemidef_mul_self_le_self_of_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) (hA1 : (1 - A).PosSemidef) :
    (A - A * A).PosSemidef := by
  set S : Matrix m m ℂ := CFC.sqrt A
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have heq : A - A * A = S * (1 - A) * S := by
    calc A - A * A
        = S * S - (S * S) * (S * S) := by rw [hsq]
      _ = S * S - S * (S * S) * S := by simp only [Matrix.mul_assoc]
      _ = S * S - S * A * S := by rw [hsq]
      _ = S * (1 - A) * S := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [heq]
  simpa only [hS] using hA1.mul_mul_conjTranspose_same S

/-- For any positive-semidefinite matrix `M`, `(1 + M)⁻¹ - (1 + M)⁻¹ * M * (1 + M)⁻¹ ≽ 0`. -/
theorem posSemidef_one_add_inv_mul_mul_inv_le {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) :
    ((1 + M)⁻¹ - (1 + M)⁻¹ * M * (1 + M)⁻¹).PosSemidef := by
  have h1M : (1 + M).PosDef := Matrix.PosDef.one.add_posSemidef hM
  have hinv_mul : (1 + M)⁻¹ * (1 + M) = 1 :=
    Matrix.nonsing_inv_mul (1 + M) ((Matrix.isUnit_iff_isUnit_det _).mp h1M.isUnit)
  have hM_mul : (1 + M)⁻¹ * M = 1 - (1 + M)⁻¹ := by
    have h : (1 + M)⁻¹ * (1 + M) = (1 + M)⁻¹ + (1 + M)⁻¹ * M := by
      rw [Matrix.mul_add, Matrix.mul_one]
    rw [hinv_mul] at h
    exact eq_sub_of_add_eq' h.symm
  have heq : (1 + M)⁻¹ - (1 + M)⁻¹ * M * (1 + M)⁻¹ = (1 + M)⁻¹ * (1 + M)⁻¹ := by
    rw [hM_mul, Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
  rw [heq]
  have hHerm : ((1 + M)⁻¹)ᴴ = (1 + M)⁻¹ := h1M.inv.isHermitian.eq
  have hpsd := Matrix.posSemidef_self_mul_conjTranspose (1 + M)⁻¹
  rwa [hHerm] at hpsd

/-! ### 2. Weichselberger resolvent and dual resolvent definitions (`U_T = 1`) -/

/-- Entrywise Hadamard product `Ωtilde ⊙ H` of a real coupling matrix `Ωtilde` and a complex
channel matrix `H`. -/
def weichselbergerHadamard {N nk : ℕ} (Ωtilde : Matrix (Fin N) (Fin nk) ℝ)
    (H : Matrix (Fin N) (Fin nk) ℂ) : Matrix (Fin N) (Fin nk) ℂ :=
  Matrix.of fun i m ↦ (Ωtilde i m : ℂ) * H i m

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.weichselbergerHadamard`. -/
theorem weichselbergerHadamard_def {N nk : ℕ} (Ωtilde : Matrix (Fin N) (Fin nk) ℝ)
    (H : Matrix (Fin N) (Fin nk) ℂ) :
    weichselbergerHadamard Ωtilde H = Matrix.of fun i m ↦ (Ωtilde i m : ℂ) * H i m := by
  rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.weichselbergerHadamard`. -/
@[simp]
theorem weichselbergerHadamard_apply {N nk : ℕ} (Ωtilde : Matrix (Fin N) (Fin nk) ℝ)
    (H : Matrix (Fin N) (Fin nk) ℂ) (i : Fin N) (m : Fin nk) :
    weichselbergerHadamard Ωtilde H i m = (Ωtilde i m : ℂ) * H i m := by
  rfl

/-- At `U_T = 1`, `InformationTheory.weichselbergerChannel` factors as
`FR * weichselbergerHadamard Ωtilde H`. -/
theorem weichselbergerChannel_one_eq {L N nk : ℕ} (FR : Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : Matrix (Fin N) (Fin nk) ℝ) (H : Matrix (Fin N) (Fin nk) ℂ) :
    weichselbergerChannel FR 1 Ωtilde H = FR * weichselbergerHadamard Ωtilde H := by
  simp [weichselbergerChannel_def, weichselbergerHadamard_def]

/-- Total received signal-to-noise Gram matrix for a `K`-user Weichselberger MIMO channel at
`U_T = 1`. -/
def weichselbergerGram {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) : Matrix (Fin L) (Fin L) ℂ :=
  ((σsq⁻¹ : ℝ) : ℂ) • ∑ k : Fin K,
    FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k *
      (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.weichselbergerGram`. -/
theorem weichselbergerGram_def {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) :
    weichselbergerGram FR Ωtilde σsq Q H =
      ((σsq⁻¹ : ℝ) : ℂ) • ∑ k : Fin K,
        FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k *
          (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ := by
  rfl

/-- Receive-side resolvent `(1 + weichselbergerGram FR Ωtilde σsq Q H)⁻¹`. -/
def weichselbergerRes {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) : Matrix (Fin L) (Fin L) ℂ :=
  (1 + weichselbergerGram FR Ωtilde σsq Q H)⁻¹

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.weichselbergerRes`. -/
theorem weichselbergerRes_def {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) :
    weichselbergerRes FR Ωtilde σsq Q H =
      (1 + weichselbergerGram FR Ωtilde σsq Q H)⁻¹ := by
  rfl

/-- Leave-one-user-out receive-side interference-plus-noise covariance matrix omitting user `k`. -/
def weichselbergerLeaveOneGram {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) (k : Fin K) : Matrix (Fin L) (Fin L) ℂ :=
  1 + ((σsq⁻¹ : ℝ) : ℂ) • ∑ k' ∈ Finset.univ.erase k,
    FR k' * weichselbergerHadamard (Ωtilde k') (H k') * Q k' *
      (weichselbergerHadamard (Ωtilde k') (H k'))ᴴ * (FR k')ᴴ

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.weichselbergerLeaveOneGram`. -/
theorem weichselbergerLeaveOneGram_def {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    weichselbergerLeaveOneGram FR Ωtilde σsq Q H k =
      1 + ((σsq⁻¹ : ℝ) : ℂ) • ∑ k' ∈ Finset.univ.erase k,
        FR k' * weichselbergerHadamard (Ωtilde k') (H k') * Q k' *
          (weichselbergerHadamard (Ωtilde k') (H k'))ᴴ * (FR k')ᴴ := by
  rfl

/-- Transmit-side dual resolvent for user `k` built from `CFC.sqrt (Q k)` and the inverse of
`weichselbergerLeaveOneGram`. -/
def weichselbergerDualRes {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    Matrix (Fin (n k)) (Fin (n k)) ℂ :=
  let S := CFC.sqrt (Q k)
  let G := weichselbergerHadamard (Ωtilde k) (H k)
  (1 + ((σsq⁻¹ : ℝ) : ℂ) • (S * Gᴴ * (FR k)ᴴ *
    (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹ * FR k * G * S))⁻¹

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.weichselbergerDualRes`. -/
theorem weichselbergerDualRes_def {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    weichselbergerDualRes FR Ωtilde σsq Q H k =
      let S := CFC.sqrt (Q k)
      let G := weichselbergerHadamard (Ωtilde k) (H k)
      (1 + ((σsq⁻¹ : ℝ) : ℂ) • (S * Gᴴ * (FR k)ᴴ *
        (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹ * FR k * G * S))⁻¹ := by
  rfl

/-- Receive-side random quadratic form `γ_{k,i}(H) = σ⁻² f_{k,i}ᴴ R(H) f_{k,i}`. -/
def weichselbergerGamma {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) (k : Fin K) (i : Fin N) : ℝ :=
  σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ
    (weichselbergerRes FR Ωtilde σsq Q H *ᵥ (FR k).col i)).re

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.weichselbergerGamma`. -/
theorem weichselbergerGamma_def {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) (k : Fin K) (i : Fin N) :
    weichselbergerGamma FR Ωtilde σsq Q H k i =
      σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ
        (weichselbergerRes FR Ωtilde σsq Q H *ᵥ (FR k).col i)).re := by
  rfl

/-- Transmit-side random diagonal observable
`ψ_{k,m}(H) = Re((Q_k^{1/2} D_k(H) Q_k^{1/2})_{m,m})`. -/
def weichselbergerPsi {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) (k : Fin K) (m : Fin (n k)) : ℝ :=
  ((CFC.sqrt (Q k) * weichselbergerDualRes FR Ωtilde σsq Q H k * CFC.sqrt (Q k)) m m).re

/-- Definitional unfolding lemma for `PaperLib.InformationTheory.weichselbergerPsi`. -/
theorem weichselbergerPsi_def {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) (k : Fin K) (m : Fin (n k)) :
    weichselbergerPsi FR Ωtilde σsq Q H k m =
      ((CFC.sqrt (Q k) * weichselbergerDualRes FR Ωtilde σsq Q H k *
        CFC.sqrt (Q k)) m m).re := by
  rfl

/-! ### 3. Positivity, Woodbury identities, pointwise bounds, and continuity -/

private lemma weichselberger_term_posSemidef {L N nk : ℕ}
    (FRk : Matrix (Fin L) (Fin N) ℂ) (Ωtildek : Matrix (Fin N) (Fin nk) ℝ)
    {Qk : Matrix (Fin nk) (Fin nk) ℂ} (hQk : Qk.PosSemidef)
    (Hk : Matrix (Fin N) (Fin nk) ℂ) :
    (FRk * weichselbergerHadamard Ωtildek Hk * Qk *
      (weichselbergerHadamard Ωtildek Hk)ᴴ * FRkᴴ).PosSemidef := by
  have heq : FRk * weichselbergerHadamard Ωtildek Hk * Qk *
      (weichselbergerHadamard Ωtildek Hk)ᴴ * FRkᴴ =
      (FRk * weichselbergerHadamard Ωtildek Hk) * Qk *
        (FRk * weichselbergerHadamard Ωtildek Hk)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq]
  exact hQk.mul_mul_conjTranspose_same _

/-- Positive semidefiniteness of `PaperLib.InformationTheory.weichselbergerGram`. -/
theorem weichselbergerGram_posSemidef {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) :
    (weichselbergerGram FR Ωtilde σsq Q H).PosSemidef := by
  rw [weichselbergerGram_def]
  exact posSemidef_smul_real
    (Matrix.posSemidef_sum Finset.univ fun k _ ↦
      weichselberger_term_posSemidef (FR k) (Ωtilde k) (hQ k) (H k))
    (inv_nonneg.2 hσ)

/-- Positive definiteness of `PaperLib.InformationTheory.weichselbergerRes`. -/
theorem weichselbergerRes_posDef {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) :
    (weichselbergerRes FR Ωtilde σsq Q H).PosDef := by
  rw [weichselbergerRes_def]
  exact (Matrix.PosDef.one.add_posSemidef
    (weichselbergerGram_posSemidef FR Ωtilde hσ hQ H)).inv

/-- Loewner upper bound `weichselbergerRes ≼ 1`. -/
theorem weichselbergerRes_le_one {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) :
    ((1 : Matrix (Fin L) (Fin L) ℂ) - weichselbergerRes FR Ωtilde σsq Q H).PosSemidef := by
  rw [weichselbergerRes_def]
  exact posSemidef_one_sub_inv_one_add (weichselbergerGram_posSemidef FR Ωtilde hσ hQ H)

/-- Positive definiteness of `PaperLib.InformationTheory.weichselbergerLeaveOneGram`. -/
theorem weichselbergerLeaveOneGram_posDef {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k).PosDef := by
  rw [weichselbergerLeaveOneGram_def]
  exact Matrix.PosDef.one.add_posSemidef (posSemidef_smul_real
    (Matrix.posSemidef_sum (Finset.univ.erase k) fun k' _ ↦
      weichselberger_term_posSemidef (FR k') (Ωtilde k') (hQ k') (H k'))
    (inv_nonneg.2 hσ))

/-- Loewner upper bound `(weichselbergerLeaveOneGram ... k)⁻¹ ≼ 1`. -/
theorem weichselbergerLeaveOneGram_inv_le_one {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    ((1 : Matrix (Fin L) (Fin L) ℂ) -
      (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹).PosSemidef := by
  rw [weichselbergerLeaveOneGram_def]
  exact posSemidef_one_sub_inv_one_add (posSemidef_smul_real
    (Matrix.posSemidef_sum (Finset.univ.erase k) fun k' _ ↦
      weichselberger_term_posSemidef (FR k') (Ωtilde k') (hQ k') (H k'))
    (inv_nonneg.2 hσ))

private lemma weichselbergerDualCore_eq_conj {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    let S := CFC.sqrt (Q k)
    let G := weichselbergerHadamard (Ωtilde k) (H k)
    let B := FR k * G * S
    S * Gᴴ * (FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹ * FR k * G * S =
      Bᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹ * B := by
  intro S G B
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
  simp only [B, Matrix.conjTranspose_mul, hS, Matrix.mul_assoc]

private lemma weichselbergerDualCore_posSemidef {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    (((σsq⁻¹ : ℝ) : ℂ) • (CFC.sqrt (Q k) * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ *
      (FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹ * FR k *
      weichselbergerHadamard (Ωtilde k) (H k) * CFC.sqrt (Q k))).PosSemidef := by
  rw [weichselbergerDualCore_eq_conj FR Ωtilde σsq Q H k]
  have hW := (weichselbergerLeaveOneGram_posDef FR Ωtilde hσ hQ H k).inv.posSemidef
  exact posSemidef_smul_real (hW.conjTranspose_mul_mul_same _) (inv_nonneg.2 hσ)

/-- Positive definiteness of `PaperLib.InformationTheory.weichselbergerDualRes`. -/
theorem weichselbergerDualRes_posDef {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    (weichselbergerDualRes FR Ωtilde σsq Q H k).PosDef := by
  rw [weichselbergerDualRes_def]
  exact (Matrix.PosDef.one.add_posSemidef
    (weichselbergerDualCore_posSemidef FR Ωtilde hσ hQ H k)).inv

/-- Loewner upper bound `weichselbergerDualRes ... k ≼ 1`. -/
theorem weichselbergerDualRes_le_one {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
      weichselbergerDualRes FR Ωtilde σsq Q H k).PosSemidef := by
  rw [weichselbergerDualRes_def]
  exact posSemidef_one_sub_inv_one_add (weichselbergerDualCore_posSemidef FR Ωtilde hσ hQ H k)

/-- **Woodbury identity W2**: expressing the full receive resolvent as a low-rank perturbation of
the leave-one-user-out inverse `(weichselbergerLeaveOneGram ... k)⁻¹` via the dual resolvent. -/
theorem weichselbergerRes_eq_woodbury {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k', (Q k').PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    let S := CFC.sqrt (Q k)
    let B := FR k * weichselbergerHadamard (Ωtilde k) (H k) * S
    let Winv := (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹
    Winv - ((σsq⁻¹ : ℝ) : ℂ) •
        (Winv * B * weichselbergerDualRes FR Ωtilde σsq Q H k * Bᴴ * Winv) =
      weichselbergerRes FR Ωtilde σsq Q H := by
  intro S B Winv
  set c : ℂ := ((σsq⁻¹ : ℝ) : ℂ)
  set G := weichselbergerHadamard (Ωtilde k) (H k)
  set W := weichselbergerLeaveOneGram FR Ωtilde σsq Q H k
  set D := weichselbergerDualRes FR Ωtilde σsq Q H k
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
  have hSsq : S * S = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ k).nonneg
  have hsplit : 1 + weichselbergerGram FR Ωtilde σsq Q H = W + c • (B * Bᴴ) := by
    rw [weichselbergerGram_def, show W = 1 + c • ∑ k' ∈ Finset.univ.erase k,
        FR k' * weichselbergerHadamard (Ωtilde k') (H k') * Q k' *
          (weichselbergerHadamard (Ωtilde k') (H k'))ᴴ * (FR k')ᴴ from
      weichselbergerLeaveOneGram_def FR Ωtilde σsq Q H k,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), smul_add]
    have hterm : FR k * G * Q k * Gᴴ * (FR k)ᴴ = B * Bᴴ := by
      rw [← hSsq]
      simp only [B, G, Matrix.conjTranspose_mul, hS, Matrix.mul_assoc]
    rw [hterm]
    abel
  have hW_pd : W.PosDef := weichselbergerLeaveOneGram_posDef FR Ωtilde hσ.le hQ H k
  have hW_mul : W * Winv = 1 :=
    Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hW_pd.isUnit)
  have hcore_eq : S * Gᴴ * (FR k)ᴴ * Winv * FR k * G * S = Bᴴ * Winv * B :=
    weichselbergerDualCore_eq_conj FR Ωtilde σsq Q H k
  have hX_pd : (1 + c • (Bᴴ * Winv * B)).PosDef := by
    rw [← hcore_eq]
    exact Matrix.PosDef.one.add_posSemidef
      (weichselbergerDualCore_posSemidef FR Ωtilde hσ.le hQ H k)
  have hD_eq : D = (1 + c • (Bᴴ * Winv * B))⁻¹ := by
    rw [show D = (1 + c • (S * Gᴴ * (FR k)ᴴ * Winv * FR k * G * S))⁻¹ from
      weichselbergerDualRes_def FR Ωtilde σsq Q H k, hcore_eq]
  have hXD : (1 + c • (Bᴴ * Winv * B)) * D = 1 := by
    rw [hD_eq]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX_pd.isUnit)
  have hG_pd : (1 + weichselbergerGram FR Ωtilde σsq Q H).PosDef :=
    Matrix.PosDef.one.add_posSemidef (weichselbergerGram_posSemidef FR Ωtilde hσ.le hQ H)
  have hprod : (1 + weichselbergerGram FR Ωtilde σsq Q H) *
      (Winv - c • (Winv * B * D * Bᴴ * Winv)) = 1 := by
    rw [hsplit]
    have hW_cancel : W * (Winv * B * D * Bᴴ * Winv) = B * D * Bᴴ * Winv := by
      calc W * (Winv * B * D * Bᴴ * Winv)
          = (W * Winv) * (B * D * Bᴴ * Winv) := by simp only [Matrix.mul_assoc]
        _ = B * D * Bᴴ * Winv := by rw [hW_mul, Matrix.one_mul]
    have hstep1 :
        (W + c • (B * Bᴴ)) * (Winv - c • (Winv * B * D * Bᴴ * Winv)) =
          1 + c • (B * Bᴴ * Winv) -
            c • (B * D * Bᴴ * Winv + B * (c • (Bᴴ * Winv * B)) * D * Bᴴ * Winv) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, hW_mul, hW_cancel]
      have hterm2 :
          c • c • (B * Bᴴ * (Winv * B * D * Bᴴ * Winv)) =
            c • (B * (c • (Bᴴ * Winv * B)) * D * Bᴴ * Winv) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [hterm2, smul_add]
      abel
    rw [hstep1]
    have hfactor :
        B * D * Bᴴ * Winv + B * (c • (Bᴴ * Winv * B)) * D * Bᴴ * Winv =
          B * ((1 + c • (Bᴴ * Winv * B)) * D) * Bᴴ * Winv := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
    rw [hfactor, hXD, Matrix.mul_one]
    abel
  have hres_inv : weichselbergerRes FR Ωtilde σsq Q H *
      (1 + weichselbergerGram FR Ωtilde σsq Q H) = 1 := by
    rw [weichselbergerRes_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit)
  calc Winv - c • (Winv * B * D * Bᴴ * Winv)
      = 1 * (Winv - c • (Winv * B * D * Bᴴ * Winv)) := (Matrix.one_mul _).symm
    _ = (weichselbergerRes FR Ωtilde σsq Q H * (1 + weichselbergerGram FR Ωtilde σsq Q H)) *
          (Winv - c • (Winv * B * D * Bᴴ * Winv)) := by rw [hres_inv]
    _ = weichselbergerRes FR Ωtilde σsq Q H *
          ((1 + weichselbergerGram FR Ωtilde σsq Q H) *
            (Winv - c • (Winv * B * D * Bᴴ * Winv))) := by rw [Matrix.mul_assoc]
    _ = weichselbergerRes FR Ωtilde σsq Q H := by rw [hprod, Matrix.mul_one]

/-- **Woodbury identity W1**: relating the user-`k` dual resolvent sandwich
`Q_k^{1/2} D_k(H) Q_k^{1/2}` directly to the full receive resolvent `R(H)`. -/
theorem weichselbergerDualRes_eq_sub_res {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k', (Q k').PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    let S := CFC.sqrt (Q k)
    let G := weichselbergerHadamard (Ωtilde k) (H k)
    Q k - ((σsq⁻¹ : ℝ) : ℂ) •
        (Q k * Gᴴ * (FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q H * FR k * G * Q k) =
      S * weichselbergerDualRes FR Ωtilde σsq Q H k * S := by
  intro S G
  set c : ℂ := ((σsq⁻¹ : ℝ) : ℂ)
  set B := FR k * G * S
  set Winv := (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹
  set D := weichselbergerDualRes FR Ωtilde σsq Q H k
  set X := c • (Bᴴ * Winv * B)
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
  have hSsq : S * S = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ k).nonneg
  have hcore_eq : S * Gᴴ * (FR k)ᴴ * Winv * FR k * G * S = Bᴴ * Winv * B :=
    weichselbergerDualCore_eq_conj FR Ωtilde σsq Q H k
  have hX_pd : (1 + X).PosDef := by
    change (1 + c • (Bᴴ * Winv * B)).PosDef
    rw [← hcore_eq]
    exact Matrix.PosDef.one.add_posSemidef
      (weichselbergerDualCore_posSemidef FR Ωtilde hσ.le hQ H k)
  have hD_eq : D = (1 + X)⁻¹ := by
    rw [show D = (1 + c • (S * Gᴴ * (FR k)ᴴ * Winv * FR k * G * S))⁻¹ from
      weichselbergerDualRes_def FR Ωtilde σsq Q H k, hcore_eq]
  have hDX : D * (1 + X) = 1 := by
    rw [hD_eq]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hX_pd.isUnit)
  have hXD : (1 + X) * D = 1 := by
    rw [hD_eq]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX_pd.isUnit)
  have h1_sub_DX : 1 - D * X = D := by
    rw [Matrix.mul_add, Matrix.mul_one] at hDX
    exact sub_eq_of_eq_add hDX.symm
  have hXD_sub : X * D = 1 - D := by
    rw [Matrix.add_mul, Matrix.one_mul] at hXD
    exact eq_sub_of_add_eq' hXD
  have hW2 : weichselbergerRes FR Ωtilde σsq Q H = Winv - c • (Winv * B * D * Bᴴ * Winv) :=
    (weichselbergerRes_eq_woodbury FR Ωtilde hσ hQ H k).symm
  have hinner : 1 - c • (Bᴴ * weichselbergerRes FR Ωtilde σsq Q H * B) = D := by
    have hBRB : c • (Bᴴ * weichselbergerRes FR Ωtilde σsq Q H * B) = X - X * D * X := by
      rw [hW2]
      simp only [X, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_sub, smul_smul, Matrix.mul_assoc]
    have hX_simp : X - X * D * X = 1 - D := by
      calc X - X * D * X
          = X * (1 - D * X) := by
              rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = X * D := by rw [h1_sub_DX]
        _ = 1 - D := hXD_sub
    rw [hBRB, hX_simp, sub_sub_cancel]
  calc Q k - c • (Q k * Gᴴ * (FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q H * FR k * G * Q k)
      = S * S - c • (S * (Bᴴ * weichselbergerRes FR Ωtilde σsq Q H * B) * S) := by
          rw [← hSsq]
          simp only [B, Matrix.conjTranspose_mul, hS, Matrix.mul_assoc]
    _ = S * (1 - c • (Bᴴ * weichselbergerRes FR Ωtilde σsq Q H * B)) * S := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    _ = S * D * S := by rw [hinner]

/-- Diagonal consequence of Woodbury identity W1 expressing `weichselbergerPsi` in terms of the
full receive resolvent `weichselbergerRes`. -/
theorem weichselbergerPsi_eq_sub_res {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k', (Q k').PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (m : Fin (n k)) :
    let G := weichselbergerHadamard (Ωtilde k) (H k)
    weichselbergerPsi FR Ωtilde σsq Q H k m =
      ((Q k - ((σsq⁻¹ : ℝ) : ℂ) •
        (Q k * Gᴴ * (FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q H * FR k * G * Q k)) m m).re := by
  rw [weichselbergerPsi_def]
  exact congrArg (fun M : Matrix (Fin (n k)) (Fin (n k)) ℂ ↦ (M m m).re)
    (weichselbergerDualRes_eq_sub_res FR Ωtilde hσ hQ H k).symm

/-- Nonnegativity of `PaperLib.InformationTheory.weichselbergerGamma`. -/
theorem weichselbergerGamma_nonneg {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (i : Fin N) :
    0 ≤ weichselbergerGamma FR Ωtilde σsq Q H k i := by
  rw [weichselbergerGamma_def]
  exact mul_nonneg (inv_nonneg.2 hσ)
    ((weichselbergerRes_posDef FR Ωtilde hσ hQ H).posSemidef.re_dotProduct_nonneg _)

/-- Pointwise upper bound on `weichselbergerGamma` by `σsq⁻¹ * ‖(FR k).col i‖₂²`. -/
theorem weichselbergerGamma_le_col_norm_sq {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (i : Fin N) :
    weichselbergerGamma FR Ωtilde σsq Q H k i ≤
      σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re := by
  rw [weichselbergerGamma_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hσ)
  have hq := (weichselbergerRes_le_one FR Ωtilde hσ hQ H).re_dotProduct_nonneg ((FR k).col i)
  change 0 ≤ (star ((FR k).col i) ⬝ᵥ
    (((1 : Matrix (Fin L) (Fin L) ℂ) - weichselbergerRes FR Ωtilde σsq Q H) *ᵥ
      (FR k).col i)).re at hq
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at hq
  linarith

/-- Pointwise upper bound `weichselbergerGamma ≤ σsq⁻¹ * cF ^ 2` whenever
`(FR k)ᴴ * FR k ≼ cF² • 1`. -/
theorem weichselbergerGamma_le {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (i : Fin N) {cF : ℝ}
    (hFR : (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - (FR k)ᴴ * FR k).PosSemidef) :
    weichselbergerGamma FR Ωtilde σsq Q H k i ≤ σsq⁻¹ * cF ^ 2 := by
  refine (weichselbergerGamma_le_col_norm_sq FR Ωtilde hσ hQ H k i).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hσ)
  have hcol : FR k *ᵥ (Pi.single i (1 : ℂ)) = (FR k).col i := by
    ext l
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
  have hnorm1 : (star (Pi.single i (1 : ℂ) : Fin N → ℂ) ⬝ᵥ Pi.single i (1 : ℂ)).re = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hbd := re_dotProduct_conjTranspose_mul_le hFR (Pi.single i (1 : ℂ))
  rwa [hcol, hnorm1, mul_one] at hbd

/-- Nonnegativity of `PaperLib.InformationTheory.weichselbergerPsi`. -/
theorem weichselbergerPsi_nonneg {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (m : Fin (n k)) :
    0 ≤ weichselbergerPsi FR Ωtilde σsq Q H k m := by
  rw [weichselbergerPsi_def]
  set S := CFC.sqrt (Q k)
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
  have hpsd : (S * weichselbergerDualRes FR Ωtilde σsq Q H k * S).PosSemidef := by
    simpa only [hS] using
      (weichselbergerDualRes_posDef FR Ωtilde hσ hQ H k).posSemidef.mul_mul_conjTranspose_same S
  exact (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := m))).1

/-- Pointwise upper bound `weichselbergerPsi ≤ cQ` whenever `Q k ≼ cQ • 1`. -/
theorem weichselbergerPsi_le {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (m : Fin (n k)) {cQ : ℝ}
    (hQle : ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef) :
    weichselbergerPsi FR Ωtilde σsq Q H k m ≤ cQ := by
  rw [weichselbergerPsi_def]
  set S := CFC.sqrt (Q k)
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
  have hSsq : S * S = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ k).nonneg
  have h1D : (Q k - S * weichselbergerDualRes FR Ωtilde σsq Q H k * S).PosSemidef := by
    have hconj : (S * (1 - weichselbergerDualRes FR Ωtilde σsq Q H k) * S).PosSemidef := by
      simpa only [hS] using
        (weichselbergerDualRes_le_one FR Ωtilde hσ hQ H k).mul_mul_conjTranspose_same S
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSsq] using hconj
  have hsum : ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
      S * weichselbergerDualRes FR Ωtilde σsq Q H k * S).PosSemidef := by
    have heq : (cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
        S * weichselbergerDualRes FR Ωtilde σsq Q H k * S =
        ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k) +
          (Q k - S * weichselbergerDualRes FR Ωtilde σsq Q H k * S) := by abel
    rw [heq]
    exact hQle.add h1D
  have hdiag := (Complex.nonneg_iff.mp (hsum.diag_nonneg (i := m))).1
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.sub_re, Complex.ofReal_re] at hdiag
  linarith

private lemma continuous_weichselbergerHadamard {K N : ℕ} {n : Fin K → ℕ}
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (k : Fin K) :
    Continuous (fun H : WeichselbergerSample K N n ↦
      weichselbergerHadamard (Ωtilde k) (H k)) := by
  refine continuous_matrix fun i m ↦ ?_
  simp only [weichselbergerHadamard_apply]
  exact continuous_const.mul
    ((continuous_apply m).comp ((continuous_apply i).comp (continuous_apply k)))

private lemma continuous_weichselbergerHadamard_conjTranspose {K N : ℕ} {n : Fin K → ℕ}
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (k : Fin K) :
    Continuous (fun H : WeichselbergerSample K N n ↦
      (weichselbergerHadamard (Ωtilde k) (H k))ᴴ) := by
  refine continuous_matrix fun m i ↦ ?_
  simp only [Matrix.conjTranspose_apply, weichselbergerHadamard_apply]
  exact continuous_star.comp (continuous_const.mul
    ((continuous_apply m).comp ((continuous_apply i).comp (continuous_apply k))))

private lemma continuous_weichselbergerTerm {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (k : Fin K) :
    Continuous (fun H : WeichselbergerSample K N n ↦
      FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k *
        (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ) := by
  have h1 := continuous_matrix_mul_rect' (continuous_const (y := FR k))
    (continuous_weichselbergerHadamard Ωtilde k)
  have h2 := continuous_matrix_mul_rect' h1 (continuous_const (y := Q k))
  have h3 := continuous_matrix_mul_rect' h2
    (continuous_weichselbergerHadamard_conjTranspose Ωtilde k)
  exact continuous_matrix_mul_rect' h3 (continuous_const (y := (FR k)ᴴ))

/-- Continuity of `H ↦ weichselbergerGram FR Ωtilde σsq Q H`. -/
theorem continuous_weichselbergerGram {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    Continuous (weichselbergerGram FR Ωtilde σsq Q) := by
  rw [show weichselbergerGram FR Ωtilde σsq Q = fun H ↦
      ((σsq⁻¹ : ℝ) : ℂ) • ∑ k : Fin K,
        FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k *
          (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ from
    funext (weichselbergerGram_def FR Ωtilde σsq Q)]
  exact (continuous_finset_sum_helper Finset.univ fun k _ ↦
    continuous_weichselbergerTerm FR Ωtilde Q k).const_smul ((σsq⁻¹ : ℝ) : ℂ)

/-- Continuity of `H ↦ weichselbergerRes FR Ωtilde σsq Q H`. -/
theorem continuous_weichselbergerRes {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    Continuous (weichselbergerRes FR Ωtilde σsq Q) := by
  rw [show weichselbergerRes FR Ωtilde σsq Q = fun H ↦
      (1 + weichselbergerGram FR Ωtilde σsq Q H)⁻¹ from
    funext (weichselbergerRes_def FR Ωtilde σsq Q)]
  refine continuous_iff_continuousAt.2 fun H ↦ ?_
  have hpd : (1 + weichselbergerGram FR Ωtilde σsq Q H).PosDef :=
    Matrix.PosDef.one.add_posSemidef (weichselbergerGram_posSemidef FR Ωtilde hσ hQ H)
  exact (continuous_const.add
    (continuous_weichselbergerGram FR Ωtilde σsq Q)).continuousAt.matrix_inv hpd.det_pos.ne'

/-- Continuity of `H ↦ weichselbergerLeaveOneGram FR Ωtilde σsq Q H k`. -/
theorem continuous_weichselbergerLeaveOneGram {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (k : Fin K) :
    Continuous (fun H ↦ weichselbergerLeaveOneGram FR Ωtilde σsq Q H k) := by
  rw [show (fun H ↦ weichselbergerLeaveOneGram FR Ωtilde σsq Q H k) = fun H ↦
      1 + ((σsq⁻¹ : ℝ) : ℂ) • ∑ k' ∈ Finset.univ.erase k,
        FR k' * weichselbergerHadamard (Ωtilde k') (H k') * Q k' *
          (weichselbergerHadamard (Ωtilde k') (H k'))ᴴ * (FR k')ᴴ from
    funext fun H ↦ weichselbergerLeaveOneGram_def FR Ωtilde σsq Q H k]
  exact continuous_const.add ((continuous_finset_sum_helper (Finset.univ.erase k) fun k' _ ↦
    continuous_weichselbergerTerm FR Ωtilde Q k').const_smul ((σsq⁻¹ : ℝ) : ℂ))

/-- Continuity of `H ↦ weichselbergerDualRes FR Ωtilde σsq Q H k`. -/
theorem continuous_weichselbergerDualRes {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) (k : Fin K) :
    Continuous (fun H ↦ weichselbergerDualRes FR Ωtilde σsq Q H k) := by
  rw [show (fun H ↦ weichselbergerDualRes FR Ωtilde σsq Q H k) = fun H ↦
      (1 + ((σsq⁻¹ : ℝ) : ℂ) • (CFC.sqrt (Q k) * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ *
        (FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹ * FR k *
        weichselbergerHadamard (Ωtilde k) (H k) * CFC.sqrt (Q k)))⁻¹ from
    funext fun H ↦ weichselbergerDualRes_def FR Ωtilde σsq Q H k]
  have hWinv : Continuous (fun H ↦ (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹) :=
    continuous_iff_continuousAt.2 fun H ↦
      (continuous_weichselbergerLeaveOneGram FR Ωtilde σsq Q k).continuousAt.matrix_inv
        (weichselbergerLeaveOneGram_posDef FR Ωtilde hσ hQ H k).det_pos.ne'
  have h1 := continuous_matrix_mul_rect' (continuous_const (y := CFC.sqrt (Q k)))
    (continuous_weichselbergerHadamard_conjTranspose Ωtilde k)
  have h2 := continuous_matrix_mul_rect' h1 (continuous_const (y := (FR k)ᴴ))
  have h3 := continuous_matrix_mul_rect' h2 hWinv
  have h4 := continuous_matrix_mul_rect' h3 (continuous_const (y := FR k))
  have h5 := continuous_matrix_mul_rect' h4 (continuous_weichselbergerHadamard Ωtilde k)
  have h6 := continuous_matrix_mul_rect' h5 (continuous_const (y := CFC.sqrt (Q k)))
  have hinner : Continuous (fun H : WeichselbergerSample K N n ↦
      1 + ((σsq⁻¹ : ℝ) : ℂ) • (CFC.sqrt (Q k) * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ *
        (FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹ * FR k *
        weichselbergerHadamard (Ωtilde k) (H k) * CFC.sqrt (Q k))) :=
    continuous_const.add (h6.const_smul ((σsq⁻¹ : ℝ) : ℂ))
  refine continuous_iff_continuousAt.2 fun H ↦ hinner.continuousAt.matrix_inv ?_
  exact (Matrix.PosDef.one.add_posSemidef
    (weichselbergerDualCore_posSemidef FR Ωtilde hσ hQ H k)).det_pos.ne'

/-- Continuity of `H ↦ weichselbergerGamma FR Ωtilde σsq Q H k i`. -/
theorem continuous_weichselbergerGamma {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (k : Fin K) (i : Fin N) :
    Continuous (fun H ↦ weichselbergerGamma FR Ωtilde σsq Q H k i) := by
  rw [show (fun H ↦ weichselbergerGamma FR Ωtilde σsq Q H k i) = fun H ↦
      σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ
        (weichselbergerRes FR Ωtilde σsq Q H *ᵥ (FR k).col i)).re from
    funext fun H ↦ weichselbergerGamma_def FR Ωtilde σsq Q H k i]
  have hR := continuous_weichselbergerRes FR Ωtilde hσ hQ
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finset_sum_helper Finset.univ fun l _ ↦ continuous_const.mul ?_
  refine continuous_finset_sum_helper Finset.univ fun j _ ↦ ?_
  exact ((continuous_apply j).comp ((continuous_apply l).comp hR)).mul continuous_const

/-- Continuity of `H ↦ weichselbergerPsi FR Ωtilde σsq Q H k m`. -/
theorem continuous_weichselbergerPsi {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    (k : Fin K) (m : Fin (n k)) :
    Continuous (fun H ↦ weichselbergerPsi FR Ωtilde σsq Q H k m) := by
  rw [show (fun H ↦ weichselbergerPsi FR Ωtilde σsq Q H k m) = fun H ↦
      ((CFC.sqrt (Q k) * weichselbergerDualRes FR Ωtilde σsq Q H k * CFC.sqrt (Q k)) m m).re from
    funext fun H ↦ weichselbergerPsi_def FR Ωtilde σsq Q H k m]
  have hD := continuous_weichselbergerDualRes FR Ωtilde hσ hQ k
  have hM : Continuous (fun H ↦
      CFC.sqrt (Q k) * weichselbergerDualRes FR Ωtilde σsq Q H k * CFC.sqrt (Q k)) :=
    continuous_matrix_mul_rect'
      (continuous_matrix_mul_rect' (continuous_const (y := CFC.sqrt (Q k))) hD)
      (continuous_const (y := CFC.sqrt (Q k)))
  exact Complex.continuous_re.comp ((continuous_apply m).comp ((continuous_apply m).comp hM))

/-! ### 4. Complex Gaussian Stein's identities on `complexGaussianRealPi` -/

private lemma hasDerivAt_update_pi {α : Type*} [Finite α] [DecidableEq α]
    (x : α → ℝ) (p : α) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Function.update x p t) (Pi.single p (1 : ℝ)) y := by
  let _ : Fintype α := Fintype.ofFinite α
  have heq : (fun t : ℝ ↦ Function.update x p t) =
      fun t : ℝ ↦ Function.update x p 0 + t • (Pi.single p (1 : ℝ) : α → ℝ) := by
    funext t
    ext q
    by_cases hqp : q = p <;> simp [hqp]
  rw [heq]
  have h := ((hasDerivAt_id y).smul_const (Pi.single p (1 : ℝ) : α → ℝ)).const_add
    (Function.update x p 0)
  simpa only [id_eq, one_smul] using h

private lemma stronglyMeasurable_fderiv_single {α : Type*} [Finite α] [DecidableEq α]
    {f : (α → ℝ) → ℂ} (hf : Differentiable ℝ f) (p : α) :
    StronglyMeasurable (fun x : α → ℝ ↦ fderiv ℝ f x (Pi.single p (1 : ℝ))) := by
  let _ : Fintype α := Fintype.ofFinite α
  let e : α → ℝ := Pi.single p (1 : ℝ)
  let g : ℕ → (α → ℝ) → ℂ := fun n x ↦
    ((n + 1 : ℕ) : ℝ) • (f (x + (((n + 1 : ℕ) : ℝ)⁻¹) • e) - f x)
  have hg_sm : ∀ n, StronglyMeasurable (g n) := fun n ↦ by
    refine Continuous.stronglyMeasurable ?_
    exact ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      hf.continuous).const_smul ((n + 1 : ℕ) : ℝ)
  refine stronglyMeasurable_of_tendsto Filter.atTop hg_sm (tendsto_pi_nhds.2 fun x ↦ ?_)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    simpa only [id_eq, one_smul] using h
  have hf_at : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using (hf x).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • e)) (fderiv ℝ f x e) 0 :=
    hf_at.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hcomp
  have ht_tend : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) Filter.atTop
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
    exact inv_ne_zero hpos.ne'
  have hlim := hslope.comp ht_tend
  simpa only [g, Function.comp_def, inv_inv, zero_add, zero_smul, add_zero] using hlim

private lemma integrable_coord_mul_pi {α : Type*} [Fintype α]
    {f : (α → ℝ) → ℂ} (hf : Differentiable ℝ f) (hbf : ∃ A : ℝ, ∀ x, ‖f x‖ ≤ A) (p : α) :
    Integrable (fun x : α → ℝ ↦ (x p : ℂ) * f x)
      (Measure.pi fun _ : α ↦ ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨A, hA⟩ := hbf
  let μ := Measure.pi fun _ : α ↦ ProbabilityTheory.gaussianReal 0 1
  have hmp : MeasurePreserving (fun x : α → ℝ ↦ x p) μ (ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : α ↦ ProbabilityTheory.gaussianReal 0 1) p
  have habs : Integrable (fun x : α → ℝ ↦ |x p|) μ :=
    hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  have hsm : StronglyMeasurable (fun x : α → ℝ ↦ (x p : ℂ) * f x) :=
    ((Complex.continuous_ofReal.comp (continuous_apply p)).mul hf.continuous).stronglyMeasurable
  refine (habs.mul_const (max A 0)).mono' hsm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hA x).trans (le_max_left A 0)) (abs_nonneg _)

private lemma integrable_fderiv_single_pi {α : Type*} [Fintype α] [DecidableEq α]
    {f : (α → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (hbd : ∃ B : ℝ, ∀ x q, ‖fderiv ℝ f x (Pi.single q 1)‖ ≤ B) (p : α) :
    Integrable (fun x : α → ℝ ↦ fderiv ℝ f x (Pi.single p 1))
      (Measure.pi fun _ : α ↦ ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨B, hB⟩ := hbd
  exact Integrable.of_bound (stronglyMeasurable_fderiv_single hf p).aestronglyMeasurable B
    (ae_of_all _ fun x ↦ hB x p)

private lemma integral_coord_mul_eq_integral_fderiv_pi {α : Type*} [Fintype α] [DecidableEq α]
    {f : (α → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (hbf : ∃ A : ℝ, ∀ x, ‖f x‖ ≤ A)
    (hbd : ∃ B : ℝ, ∀ x q, ‖fderiv ℝ f x (Pi.single q 1)‖ ≤ B) (p : α) :
    ∫ x, (x p : ℂ) * f x ∂(Measure.pi fun _ : α ↦ ProbabilityTheory.gaussianReal 0 1) =
      ∫ x, fderiv ℝ f x (Pi.single p 1)
        ∂(Measure.pi fun _ : α ↦ ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨A, hA⟩ := hbf
  obtain ⟨B, hB⟩ := hbd
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have h1 := TauCeti.integral_integral_update_pi (fun _ : α ↦ γ) p
    (integrable_coord_mul_pi hf ⟨A, hA⟩ p)
  have h2 := TauCeti.integral_integral_update_pi (fun _ : α ↦ γ) p
    (integrable_fderiv_single_pi hf ⟨B, hB⟩ p)
  rw [← h1, ← h2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  let g : ℝ → ℂ := fun y ↦ f (Function.update x p y)
  have hg_hasDeriv : ∀ y : ℝ, HasDerivAt g (fderiv ℝ f (Function.update x p y) (Pi.single p 1)) y :=
    fun y ↦ (hf (Function.update x p y)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_update_pi x p y)
  have hg_diff : Differentiable ℝ g := fun y ↦ (hg_hasDeriv y).differentiableAt
  have hg_deriv : ∀ y : ℝ, deriv g y = fderiv ℝ f (Function.update x p y) (Pi.single p 1) :=
    fun y ↦ (hg_hasDeriv y).deriv
  have hxg : Integrable (fun y : ℝ ↦ (y - 0) • g y) γ := by
    have hsm : StronglyMeasurable (fun y : ℝ ↦ (y - 0) • g y) :=
      ((continuous_id.sub continuous_const).smul hg_diff.continuous).stronglyMeasurable
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).mul_const (max A 0)).mono'
      hsm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [sub_zero, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hA _).trans (le_max_left A 0)) (abs_nonneg y)
  have hdg : Integrable (deriv g) γ := by
    have hupd_meas : Measurable (fun y : ℝ ↦ Function.update x p y) := by
      rw [measurable_pi_iff]
      intro q
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self]
        exact measurable_id
      · simp only [Function.update_of_ne hqp]
        exact measurable_const
    have hsm : StronglyMeasurable (deriv g) := by
      rw [show deriv g = fun y ↦ fderiv ℝ f (Function.update x p y) (Pi.single p 1) from
        funext hg_deriv]
      exact (stronglyMeasurable_fderiv_single hf p).comp_measurable hupd_meas
    exact Integrable.of_bound hsm.aestronglyMeasurable B (ae_of_all _ fun y ↦ by
      rw [hg_deriv y]; exact hB _ p)
  have hstein := TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
    0 1 g hg_diff hxg hdg
  simp only [sub_zero, NNReal.coe_one, one_smul, Complex.real_smul, g, hg_deriv] at hstein
  simpa only [Function.update_self] using hstein

/-- **Complex Gaussian Stein identity (holomorphic coordinate)**: for any differentiable bounded
`f : (ι × Bool → ℝ) → ℂ` with bounded coordinate derivatives,
`𝔼[z_i f(x)] = (√2)⁻¹ 𝔼[(∂_{i,false} f + i ∂_{i,true} f)(x)]` under `complexGaussianRealPi ι`. -/
theorem integral_realPairToComplex_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι × Bool → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (hbf : ∃ A : ℝ, ∀ x, ‖f x‖ ≤ A)
    (hbd : ∃ B : ℝ, ∀ x p, ‖fderiv ℝ f x (Pi.single p 1)‖ ≤ B) (i : ι) :
    ∫ x, realPairToComplex x i * f x ∂complexGaussianRealPi ι =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        ∫ x, (fderiv ℝ f x (Pi.single (i, false) 1) +
          Complex.I * fderiv ℝ f x (Pi.single (i, true) 1)) ∂complexGaussianRealPi ι := by
  rw [complexGaussianRealPi_def]
  have hpoint : ∀ x : ι × Bool → ℝ,
      realPairToComplex x i * f x =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
          ((x (i, false) : ℂ) * f x + Complex.I * ((x (i, true) : ℂ) * f x)) := fun x ↦ by
    rw [realPairToComplex_apply, div_eq_inv_mul]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  congr 1
  have hif := integrable_coord_mul_pi hf hbf (i, false)
  have hit := integrable_coord_mul_pi hf hbf (i, true)
  have hdf := integrable_fderiv_single_pi hf hbd (i, false)
  have hdt := integrable_fderiv_single_pi hf hbd (i, true)
  rw [integral_add hif (hit.const_mul Complex.I),
    integral_add hdf (hdt.const_mul Complex.I),
    integral_const_mul, integral_const_mul,
    integral_coord_mul_eq_integral_fderiv_pi hf hbf hbd (i, false),
    integral_coord_mul_eq_integral_fderiv_pi hf hbf hbd (i, true)]

/-- **Complex Gaussian Stein identity (conjugate coordinate)**: for any differentiable bounded
`f : (ι × Bool → ℝ) → ℂ` with bounded coordinate derivatives,
`𝔼[z̄_i f(x)] = (√2)⁻¹ 𝔼[(∂_{i,false} f - i ∂_{i,true} f)(x)]` under `complexGaussianRealPi ι`. -/
theorem integral_star_realPairToComplex_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι × Bool → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (hbf : ∃ A : ℝ, ∀ x, ‖f x‖ ≤ A)
    (hbd : ∃ B : ℝ, ∀ x p, ‖fderiv ℝ f x (Pi.single p 1)‖ ≤ B) (i : ι) :
    ∫ x, star (realPairToComplex x i) * f x ∂complexGaussianRealPi ι =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        ∫ x, (fderiv ℝ f x (Pi.single (i, false) 1) -
          Complex.I * fderiv ℝ f x (Pi.single (i, true) 1)) ∂complexGaussianRealPi ι := by
  rw [complexGaussianRealPi_def]
  have hpoint : ∀ x : ι × Bool → ℝ,
      star (realPairToComplex x i) * f x =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
          ((x (i, false) : ℂ) * f x - Complex.I * ((x (i, true) : ℂ) * f x)) := fun x ↦ by
    rw [realPairToComplex_apply, Complex.star_def, map_div₀, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
      div_eq_inv_mul]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  congr 1
  have hif := integrable_coord_mul_pi hf hbf (i, false)
  have hit := integrable_coord_mul_pi hf hbf (i, true)
  have hdf := integrable_fderiv_single_pi hf hbd (i, false)
  have hdt := integrable_fderiv_single_pi hf hbd (i, true)
  rw [integral_sub hif (hit.const_mul Complex.I),
    integral_sub hdf (hdt.const_mul Complex.I),
    integral_const_mul, integral_const_mul,
    integral_coord_mul_eq_integral_fderiv_pi hf hbf hbd (i, false),
    integral_coord_mul_eq_integral_fderiv_pi hf hbf hbd (i, true)]

/-! ### 5. Concrete `Fin 2` witness -/

/-- Concrete `Fin 2` witness (`K = 1, L = N = n = 2`) verifying `weichselbergerRes`,
`weichselbergerDualRes`, Woodbury identities W1 and W2, and pointwise bounds on
`weichselbergerGamma` and `weichselbergerPsi`. -/
private theorem exists_weichselbergerResolvent_witness :
    Nontrivial (Fin 2) ∧
      let FR : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
      let Ωtilde : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ :=
        fun _ ↦ Matrix.of ![![1, 2], ![2, 1]]
      let Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ :=
        fun _ ↦ Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
      let H : WeichselbergerSample 1 2 (fun _ ↦ 2) :=
        fun _ ↦ Matrix.of ![![1, Complex.I], ![0, 1]]
      let S := CFC.sqrt (Q 0)
      let G := weichselbergerHadamard (Ωtilde 0) (H 0)
      let B := FR 0 * G * S
      let Winv := (weichselbergerLeaveOneGram FR Ωtilde 1 Q H 0)⁻¹
      (weichselbergerRes FR Ωtilde 1 Q H).PosDef ∧
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - weichselbergerRes FR Ωtilde 1 Q H).PosSemidef ∧
        (weichselbergerDualRes FR Ωtilde 1 Q H 0).PosDef ∧
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - weichselbergerDualRes FR Ωtilde 1 Q H 0).PosSemidef ∧
        Q 0 - ((1⁻¹ : ℝ) : ℂ) •
            (Q 0 * Gᴴ * (FR 0)ᴴ * weichselbergerRes FR Ωtilde 1 Q H * FR 0 * G * Q 0) =
          S * weichselbergerDualRes FR Ωtilde 1 Q H 0 * S ∧
        Winv - ((1⁻¹ : ℝ) : ℂ) •
            (Winv * B * weichselbergerDualRes FR Ωtilde 1 Q H 0 * Bᴴ * Winv) =
          weichselbergerRes FR Ωtilde 1 Q H ∧
        (∀ i : Fin 2, 0 ≤ weichselbergerGamma FR Ωtilde 1 Q H 0 i ∧
          weichselbergerGamma FR Ωtilde 1 Q H 0 i ≤ 1⁻¹ * (1 : ℝ) ^ 2) ∧
        (∀ m : Fin 2, 0 ≤ weichselbergerPsi FR Ωtilde 1 Q H 0 m ∧
          weichselbergerPsi FR Ωtilde 1 Q H 0 m ≤ 3) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  let FR : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let Ωtilde : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of ![![1, 2], ![2, 1]]
  let Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
  let H : WeichselbergerSample 1 2 (fun _ ↦ 2) :=
    fun _ ↦ Matrix.of ![![1, Complex.I], ![0, 1]]
  have hQ : ∀ k : Fin 1, (Q k).PosSemidef := fun k ↦ by
    set U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![Complex.I, 0]]
    have hU : Q k = U * Uᴴ := by
      ext i j
      fin_cases i <;> fin_cases j
      all_goals simp [Q, U, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    exact hU ▸ Matrix.posSemidef_self_mul_conjTranspose U
  have hQle : ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Q 0).PosSemidef := by
    set V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![-Complex.I, 1]]
    have hV : (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Q 0 = V * Vᴴ := by
      ext i j
      fin_cases i <;> fin_cases j
      all_goals simp [Q, V, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals ring
    exact hV ▸ Matrix.posSemidef_self_mul_conjTranspose V
  have hFR :
      ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (FR 0)ᴴ * FR 0).PosSemidef := by
    simp only [FR, one_pow, Complex.ofReal_one, one_smul, Matrix.conjTranspose_one, Matrix.mul_one,
      sub_self]
    exact Matrix.PosSemidef.zero
  refine ⟨weichselbergerRes_posDef FR Ωtilde zero_le_one hQ H,
    weichselbergerRes_le_one FR Ωtilde zero_le_one hQ H,
    weichselbergerDualRes_posDef FR Ωtilde zero_le_one hQ H 0,
    weichselbergerDualRes_le_one FR Ωtilde zero_le_one hQ H 0,
    weichselbergerDualRes_eq_sub_res FR Ωtilde zero_lt_one hQ H 0,
    weichselbergerRes_eq_woodbury FR Ωtilde zero_lt_one hQ H 0,
    fun i ↦ ⟨weichselbergerGamma_nonneg FR Ωtilde zero_le_one hQ H 0 i,
      weichselbergerGamma_le FR Ωtilde zero_le_one hQ H 0 i hFR⟩,
    fun m ↦ ⟨weichselbergerPsi_nonneg FR Ωtilde zero_le_one hQ H 0 m,
      weichselbergerPsi_le FR Ωtilde zero_le_one hQ H 0 m hQle⟩⟩

end PaperLib.InformationTheory
