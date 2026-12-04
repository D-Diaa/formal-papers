module

public import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerResolvent
public import PaperLib.InformationTheory.MimoCapacity.DeterministicEquivalent

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.CdsStability
import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerConcentration
import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerDualStein
import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerStein
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosDef

/-!
# Quantitative $O(N^{-1/2})$ Stein Approximation Bounds for Weichselberger MIMO Resolvents

Combining the $O(1/N)$ Gaussian Poincaré variance bounds (`WeichselbergerConcentration`) with the
exact receive-side and dual-side complex Gaussian Stein identities (`WeichselbergerStein`,
`WeichselbergerDualStein`), this module proves the entrywise receive-side Stein resolvent identity
and quantitative $O(N^{-1/2})$ approximation bounds for the mean random resolvent observables
`𝔼[γ(H)]` and `𝔼[ψ(H)]`. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.InformationTheory.integral_one_sub_weichselbergerRes_apply`: entrywise receive-side
  complex
  Gaussian Stein identity for `1 - weichselbergerRes`
  (`\label{lem:mimo-stein-approx-entrywise}`).
* `PaperLib.InformationTheory.abs_mean_weichselbergerGamma_sub_inv_le`: quantitative receive-side
  Stein
  approximation error (`\label{thm:mimo-stein-approx-gamma}`).
* `PaperLib.InformationTheory.abs_mean_weichselbergerPsi_sub_cdsPsiGeneral_le`: quantitative
  transmit-side
  dual Stein approximation error (`\label{thm:mimo-stein-approx-psi}`).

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

/-! ### 1. Private integration, Cauchy–Schwarz, and Loewner helpers -/

private lemma continuous_finset_sum_a {X ι M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_a {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_a {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_a s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) :
    ∫ x, f x ∂μ ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
  set m := ∫ x, f x ∂μ
  have h0 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ x, (f x - m) ^ 2 = (f x) ^ 2 - 2 * m * f x + m ^ 2 := fun _ ↦ by ring
  simp_rw [hexp] at h0
  have hf2_sub : Integrable (fun x ↦ (f x) ^ 2 - 2 * m * f x) μ := hf2.sub (hf.const_mul (2 * m))
  rw [integral_add hf2_sub (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const] at h0
  simp only [probReal_univ, one_smul] at h0
  have hsq : m ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by linarith
  exact (le_abs_self m).trans ((Real.sqrt_sq_eq_abs m).symm ▸ Real.sqrt_le_sqrt hsq)

private lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ; set B := ∫ x, f x * g x ∂μ; set C := ∫ x, (g x) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have h0 : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ x, (t * f x + g x) ^ 2 = t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x) + (g x) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp] at h0
    have hadd1 : Integrable (fun x ↦ t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    rw [integral_add hadd1 hg2, integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  have hB2 : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hB0 : B = 0 := by
        by_contra hne
        have h := hquad (-(C + 1) / (2 * B))
        rw [← hA0, mul_zero, zero_add] at h
        have hc : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
        linarith
      rw [hB0, ← hA0]; norm_num
    · have h := hquad (-B / A)
      have heq : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [heq, div_nonneg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt hB2

private lemma star_dotProduct_self_re_eq_sum_norm_sq {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma star_dotProduct_self_re_nonneg {n : Type*} [Fintype n] (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self_re_eq_sum_norm_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma re_dotProduct_le_of_posSemidef_sub {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hAB : (B - A).PosSemidef) (v : m → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  have hq : 0 ≤ (star v ⬝ᵥ ((B - A) *ᵥ v)).re := hAB.re_dotProduct_nonneg v
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hq; linarith

private lemma norm_entry_le_one_of_posSemidef {m : Type*} [Finite m] [DecidableEq m]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (hR1 : (1 - R).PosSemidef) (a b : m) :
    ‖R a b‖ ≤ 1 := by
  have : Fintype m := Fintype.ofFinite m
  set S : Matrix m m ℂ := CFC.sqrt R
  have hsq : S * S = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  have hdot : ∀ u v : m → ℂ, star u ⬝ᵥ (R *ᵥ v) = star (S *ᵥ u) ⬝ᵥ (S *ᵥ v) := fun u v ↦ by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hS, hsq]
  have hcs (u v : m → ℂ) : ‖star u ⬝ᵥ (R *ᵥ v)‖ ^ 2 ≤
      (star u ⬝ᵥ (R *ᵥ u)).re * (star v ⬝ᵥ (R *ᵥ v)).re := by
    rw [hdot u v, hdot u u, hdot v v, star_dotProduct_self_re_eq_sum_norm_sq,
      star_dotProduct_self_re_eq_sum_norm_sq]
    have h1 : ‖star (S *ᵥ u) ⬝ᵥ (S *ᵥ v)‖ ≤ ∑ i, ‖(S *ᵥ u) i‖ * ‖(S *ᵥ v) i‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.star_apply, norm_mul, norm_star])
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖(S *ᵥ u) i‖) (fun i ↦ ‖(S *ᵥ v) i‖))
  have hle1 (c : m) : (star (Pi.single c (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single c (1 : ℂ))).re ≤ 1 := by
    simpa [dotProduct, Matrix.one_mulVec, Pi.single_apply] using
      re_dotProduct_le_of_posSemidef_sub hR1 (Pi.single c (1 : ℂ))
  have hab : R a b = star (Pi.single a (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single b (1 : ℂ)) := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hab]
  have hsq1 : ‖star (Pi.single a (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single b (1 : ℂ))‖ ^ 2 ≤ 1 :=
    (hcs _ _).trans ((mul_le_mul (hle1 a) (hle1 b)
      (hR.re_dotProduct_nonneg _) zero_le_one).trans_eq (one_mul 1))
  nlinarith [norm_nonneg (star (Pi.single a (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single b (1 : ℂ)))]

private lemma quad_inv_ge_of_le_smul {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hMc : ((c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - M).PosSemidef) (v : Fin m → ℂ) :
    (1 + c)⁻¹ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((1 + M)⁻¹ *ᵥ v)).re := by
  have h1c : 0 < 1 + c := by linarith
  have hle : (1 : Matrix (Fin m) (Fin m) ℂ) + M ≤ ((1 + c : ℝ) : ℂ) • 1 := by
    rw [Matrix.le_iff, show ((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - (1 + M) =
        (c : ℂ) • 1 - M by
      ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one]; by_cases hab : a = b <;> simp [hab]]
    exact hMc
  have hinv := (Matrix.PosDef.one.add_posSemidef hM).inv_le_inv hle
  have hsmul_inv : (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ =
      (((1 + c)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    have : Invertible ((1 + c : ℝ) : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.2 h1c.ne')
    rw [Matrix.inv_smul (1 : Matrix (Fin m) (Fin m) ℂ) ((1 + c : ℝ) : ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp Matrix.PosDef.one.isUnit),
      invOf_eq_inv, Complex.ofReal_inv, inv_one]
  rw [hsmul_inv, Matrix.le_iff] at hinv
  have hq := re_dotProduct_le_of_posSemidef_sub hinv v
  simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul] using hq

private lemma posSemidef_one_sub_one_add_inv {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.PosSemidef) : ((1 : Matrix (Fin m) (Fin m) ℂ) - (1 + M)⁻¹).PosSemidef := by
  have h := Matrix.PosDef.one.inv_le_inv (show (1 : Matrix (Fin m) (Fin m) ℂ) ≤ 1 + M by
    rw [Matrix.le_iff]; simpa only [add_sub_cancel_left] using hM)
  rwa [inv_one, Matrix.le_iff] at h

private lemma quad_inv_le_scale_a {L : ℕ} {R₁ R₂ : Matrix (Fin L) (Fin L) ℂ}
    (hR₁ : R₁.PosSemidef) {c : ℝ} (hc : 1 ≤ c)
    (hR : (R₂ - ((c⁻¹ : ℝ) : ℂ) • R₁).PosSemidef) (v : Fin L → ℂ) :
    (star v ⬝ᵥ ((1 + R₂)⁻¹ *ᵥ v)).re ≤ c * (star v ⬝ᵥ ((1 + R₁)⁻¹ *ᵥ v)).re := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hinv := ((Matrix.PosDef.one.add_posSemidef hR₁).smul
    (RCLike.ofReal_pos.2 (inv_pos.2 hc_pos))).inv_le_inv
      (show ((c⁻¹ : ℝ) : ℂ) • (1 + R₁) ≤ 1 + R₂ by
        rw [Matrix.le_iff, show (1 + R₂) - ((c⁻¹ : ℝ) : ℂ) • (1 + R₁) =
            (((1 - c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) +
              (R₂ - ((c⁻¹ : ℝ) : ℂ) • R₁) by
          rw [smul_add]; ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
          by_cases hab : a = b <;> simp [hab]; ring]
        exact (posSemidef_smul_real Matrix.PosSemidef.one
          (sub_nonneg.2 (inv_le_one_of_one_le₀ hc))).add hR)
  have : Invertible ((c⁻¹ : ℝ) : ℂ) :=
    invertibleOfNonzero (Complex.ofReal_ne_zero.2 (inv_pos.2 hc_pos).ne')
  change (1 + R₂)⁻¹ ≤ (((c⁻¹ : ℝ) : ℂ) • (1 + R₁))⁻¹ at hinv
  rw [Matrix.inv_smul (1 + R₁) ((c⁻¹ : ℝ) : ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef hR₁).isUnit),
    invOf_eq_inv, ← Complex.ofReal_inv, inv_inv, Matrix.le_iff] at hinv
  simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] using
    re_dotProduct_le_of_posSemidef_sub hinv v

private lemma cdsRMat_le_smul_one {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (_hΩ_nn : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) (hN_pos : 1 ≤ N)
    {cDim : ℝ} (hcDim : 0 ≤ cDim) (hn_le : ∀ k, (n k : ℝ) ≤ cDim * (N : ℝ))
    {cF : ℝ} (hcF : 0 ≤ cF)
    (hFR_le : ∀ k, (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (FR k)ᴴ * FR k).PosSemidef)
    {cΩ : ℝ} (hcΩ : 0 ≤ cΩ) (hΩ_le : ∀ k i m, (N : ℝ) * Ω k i m ≤ cΩ)
    {cQ : ℝ} (hcQ : 0 ≤ cQ)
    {ψ : ∀ k, Fin (n k) → ℝ} (hψ_nn : ∀ k m, 0 ≤ ψ k m) (hψ_le : ∀ k m, ψ k m ≤ cQ) :
    ((((σsq⁻¹ * (K : ℝ) * cDim * cΩ * cQ * cF ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin L) (Fin L) ℂ)) - cdsRMat FR Ω σsq ψ).PosSemidef := by
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have hrow : ∀ (k : Fin K) (i : Fin N),
      ∑ m : Fin (n k), Ω k i m * ψ k m ≤ cDim * cΩ * cQ := fun k i ↦ by
    calc ∑ m : Fin (n k), Ω k i m * ψ k m
        ≤ ∑ _m : Fin (n k), (cΩ / (N : ℝ)) * cQ := Finset.sum_le_sum fun m _ ↦
          mul_le_mul ((le_div_iff₀' hN_posR).2 (hΩ_le k i m)) (hψ_le k m)
            (hψ_nn k m) (div_nonneg hcΩ hN_posR.le)
      _ = (n k : ℝ) * (cΩ / (N : ℝ) * cQ) := by simp [nsmul_eq_mul]
      _ ≤ (cDim * (N : ℝ)) * (cΩ / (N : ℝ) * cQ) :=
          mul_le_mul_of_nonneg_right (hn_le k) (by positivity)
      _ = cDim * cΩ * cQ := by field_simp [hN_posR.ne']
  have hterm : ∀ k : Fin K,
      ((((cDim * cΩ * cQ * cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) -
        rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m)).PosSemidef := fun k ↦ by
    have hdiag : ((((cDim * cΩ * cQ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) -
        Matrix.diagonal fun i : Fin N ↦
          ((∑ m : Fin (n k), Ω k i m * ψ k m : ℝ) : ℂ)).PosSemidef := by
      rw [show (((cDim * cΩ * cQ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) -
          Matrix.diagonal (fun i : Fin N ↦ ((∑ m : Fin (n k), Ω k i m * ψ k m : ℝ) : ℂ)) =
          Matrix.diagonal fun i : Fin N ↦
            ((cDim * cΩ * cQ - ∑ m : Fin (n k), Ω k i m * ψ k m : ℝ) : ℂ) by
        ext a b; by_cases hab : a = b <;> simp [hab]]
      exact Matrix.posSemidef_diagonal_iff.2 fun i ↦
        RCLike.ofReal_nonneg.2 (sub_nonneg.2 (hrow k i))
    have h1 : (((cDim * cΩ * cQ : ℝ) : ℂ) • (FR k * (FR k)ᴴ) -
        rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m)).PosSemidef := by
      have heq : ((cDim * cΩ * cQ : ℝ) : ℂ) • (FR k * (FR k)ᴴ) -
          rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m) =
          FR k * ((((cDim * cΩ * cQ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) -
            Matrix.diagonal fun i : Fin N ↦
              ((∑ m : Fin (n k), Ω k i m * ψ k m : ℝ) : ℂ)) * (FR k)ᴴ := by
        rw [rank1Cov_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one]
      rw [heq]; exact hdiag.mul_mul_conjTranspose_same (FR k)
    have h2 : (((cDim * cΩ * cQ * cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) -
        ((cDim * cΩ * cQ : ℝ) : ℂ) • (FR k * (FR k)ᴴ)).PosSemidef := by
      have hFF := posSemidef_mul_conjTranspose_le_of_conjTranspose_mul_le hcF (hFR_le k)
      have heq : ((cDim * cΩ * cQ * cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) -
          ((cDim * cΩ * cQ : ℝ) : ℂ) • (FR k * (FR k)ᴴ) =
          ((cDim * cΩ * cQ : ℝ) : ℂ) •
            ((((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) - FR k * (FR k)ᴴ) := by
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
      rw [heq]; exact posSemidef_smul_real hFF (by positivity)
    rw [show (((cDim * cΩ * cQ * cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) -
        rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m) =
        ((((cDim * cΩ * cQ * cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) -
          ((cDim * cΩ * cQ : ℝ) : ℂ) • (FR k * (FR k)ᴴ)) +
        (((cDim * cΩ * cQ : ℝ) : ℂ) • (FR k * (FR k)ᴴ) -
          rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m)) by abel]
    exact h2.add h1
  have hsum : (((((K : ℝ) * (cDim * cΩ * cQ * cF ^ 2) : ℝ) : ℂ) •
      (1 : Matrix (Fin L) (Fin L) ℂ)) -
      ∑ k : Fin K, rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m)).PosSemidef := by
    have heq : ((((K : ℝ) * (cDim * cΩ * cQ * cF ^ 2) : ℝ) : ℂ) •
        (1 : Matrix (Fin L) (Fin L) ℂ)) -
        ∑ k : Fin K, rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m) =
        ∑ k : Fin K, ((((cDim * cΩ * cQ * cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) -
          rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [heq]; exact Matrix.posSemidef_sum Finset.univ fun k _ ↦ hterm k
  rw [cdsRMat_def, show (((σsq⁻¹ * (K : ℝ) * cDim * cΩ * cQ * cF ^ 2 : ℝ) : ℂ) •
      (1 : Matrix (Fin L) (Fin L) ℂ)) -
      ((σsq⁻¹ : ℝ) : ℂ) • ∑ k : Fin K,
        rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m) =
      ((σsq⁻¹ : ℝ) : ℂ) •
        (((((K : ℝ) * (cDim * cΩ * cQ * cF ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) -
          ∑ k : Fin K, rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m)) by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
    congr 2; exact congrArg Complex.ofReal (by ring)]
  exact posSemidef_smul_real hsum (inv_nonneg.2 hσ.le)

private lemma cdsGain_le_of_gamma_le {K N : ℕ} {n : Fin K → ℕ}
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (_hΩ_nn : ∀ k i m, 0 ≤ Ω k i m)
    (hN_pos : 1 ≤ N) {cΩ : ℝ} (hcΩ : 0 ≤ cΩ) (hΩ_le : ∀ k i m, (N : ℝ) * Ω k i m ≤ cΩ)
    {γ : Fin K → Fin N → ℝ} {cγ : ℝ} (hγ_nn : ∀ k i, 0 ≤ γ k i) (hγ_le : ∀ k i, γ k i ≤ cγ)
    (k : Fin K) (m : Fin (n k)) :
    cdsGain Ω γ k m ≤ cΩ * cγ := by
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  rw [cdsGain_def]
  calc ∑ i : Fin N, Ω k i m * γ k i
      ≤ ∑ _i : Fin N, (cΩ / (N : ℝ)) * cγ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul ((le_div_iff₀' hN_posR).2 (hΩ_le k i m)) (hγ_le k i) (hγ_nn k i)
          (div_nonneg hcΩ hN_posR.le)
    _ = (N : ℝ) * (cΩ / (N : ℝ) * cγ) := by simp [nsmul_eq_mul]
    _ = cΩ * cγ := by field_simp [hN_posR.ne']

/-! ### 2. Entrywise receive-side Stein identity (isolating `L2Operator`) -/

section ReceiveSteinEntry
open scoped Matrix.Norms.L2Operator

private def entryCLM {m : Type*} [Fintype m] [DecidableEq m] (a b : m) :
    Matrix m m ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ (Matrix.norm_apply_le_l2_opNorm M a b).trans_eq (one_mul _).symm)

private lemma integrable_matrix_of_entry_bound_a {α m : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [Fintype m] [DecidableEq m] {F : α → Matrix m m ℂ} (hcont : Continuous F)
    (hbd : ∃ C : ℝ, ∀ x a b, ‖F x a b‖ ≤ C) : Integrable F μ := by
  obtain ⟨C, hC⟩ := hbd
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (∑ a : m, ∑ b : m, max C 0 * ‖(Matrix.single a b (1 : ℂ) : Matrix m m ℂ)‖)
    (ae_of_all _ fun x ↦ ?_)
  have hsum : F x = ∑ a : m, ∑ b : m, (F x a b) • (Matrix.single a b (1 : ℂ) : Matrix m m ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  conv_lhs => rw [hsum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ ↦ (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hC x a b).trans (le_max_left C 0)) (norm_nonneg _))))

/-- Entrywise receive-side complex Gaussian Stein identity for `1 - weichselbergerRes`. -/
theorem integral_one_sub_weichselbergerRes_apply {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) {σsq : ℝ} (hσ : 0 < σsq)
    (hQ_psd : ∀ k, (Q k).PosSemidef) (a b : Fin L) :
    let Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ :=
      fun k ↦ Matrix.of fun i m ↦ (Ωtilde k i m) ^ 2
    ∫ H, ((1 : Matrix (Fin L) (Fin L) ℂ) - weichselbergerRes FR Ωtilde σsq Q H) a b
        ∂weichselbergerMeasure K N n =
      ∫ H, (cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Q H) *
        weichselbergerRes FR Ωtilde σsq Q H) a b ∂weichselbergerMeasure K N n := by
  intro Ω
  have hR_bd : ∀ H p q, ‖weichselbergerRes FR Ωtilde σsq Q H p q‖ ≤ 1 := fun H p q ↦
    norm_entry_le_one_of_posSemidef
      (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd H).posSemidef
      (weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd H) p q
  have hcont_lhs : Continuous (fun H : WeichselbergerSample K N n ↦
      (1 : Matrix (Fin L) (Fin L) ℂ) - weichselbergerRes FR Ωtilde σsq Q H) :=
    continuous_const.sub (continuous_weichselbergerRes FR Ωtilde hσ.le hQ_psd)
  have hint_lhs : Integrable (fun H : WeichselbergerSample K N n ↦
      (1 : Matrix (Fin L) (Fin L) ℂ) - weichselbergerRes FR Ωtilde σsq Q H)
      (weichselbergerMeasure K N n) :=
    integrable_matrix_of_entry_bound_a hcont_lhs ⟨2, fun H p q ↦
      (norm_sub_le _ _).trans <| by
        have h1 : ‖(1 : Matrix (Fin L) (Fin L) ℂ) p q‖ ≤ 1 := by
          by_cases hpq : p = q <;> simp [Matrix.one_apply, hpq]
        linarith [hR_bd H p q]⟩
  have hcont_rhs : Continuous (fun H : WeichselbergerSample K N n ↦
      cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Q H) *
        weichselbergerRes FR Ωtilde σsq Q H) := by
    refine Continuous.matrix_mul (continuous_matrix fun p q ↦ ?_)
      (continuous_weichselbergerRes FR Ωtilde hσ.le hQ_psd)
    simp only [cdsRMat_def, Matrix.smul_apply, Matrix.sum_apply, rank1Cov_apply, smul_eq_mul]
    exact continuous_const.mul (continuous_finset_sum_a Finset.univ fun k _ ↦
      continuous_finset_sum_a Finset.univ fun i _ ↦
        ((Complex.continuous_ofReal.comp (continuous_finset_sum_a Finset.univ fun m _ ↦
          continuous_const.mul (continuous_weichselbergerPsi FR Ωtilde hσ.le hQ_psd k m))).mul
          continuous_const).mul continuous_const)
  have hint_rhs : Integrable (fun H : WeichselbergerSample K N n ↦
      cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Q H) *
        weichselbergerRes FR Ωtilde σsq Q H) (weichselbergerMeasure K N n) := by
    refine integrable_matrix_of_entry_bound_a hcont_rhs
      ⟨∑ l : Fin L, σsq⁻¹ * ∑ k : Fin K, ∑ i : Fin N,
        (∑ m : Fin (n k), Ω k i m * max (Q k m m).re 0) *
          (∑ a' : Fin L, ‖FR k a' i‖) * ‖FR k l i‖, fun H p q ↦ ?_⟩
    rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hR_bd H l q) (norm_nonneg _)).trans ?_
    rw [mul_one, cdsRMat_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hσ.le)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
      (inv_nonneg.2 hσ.le)
    rw [rank1Cov_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hΩ_nn : ∀ m : Fin (n k), 0 ≤ Ω k i m := fun m ↦ sq_nonneg (Ωtilde k i m)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
      abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hΩ_nn m)
        (weichselbergerPsi_nonneg FR Ωtilde hσ.le hQ_psd H k m))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
        ((weichselbergerPsi_le_diag_re FR Ωtilde hσ hQ_psd H k m).trans (le_max_left _ 0))
          (hΩ_nn m))
      (Finset.single_le_sum (f := fun a' ↦ ‖FR k a' i‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ p))
      (norm_nonneg _) (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hΩ_nn m) (le_max_right _ _)))
      (norm_nonneg _)
  have heq := congrArg (entryCLM a b) (integral_one_sub_weichselbergerRes_eq FR Ωtilde Q hσ hQ_psd)
  rw [← (entryCLM a b).integral_comp_comm hint_lhs,
    ← (entryCLM a b).integral_comp_comm hint_rhs] at heq
  exact heq

end ReceiveSteinEntry

/-! ### 3. Quantitative receive-side and transmit-side Stein approximation bounds -/

private lemma opensMeasurableSpace_weichselbergerSample {K N : ℕ} {n : Fin K → ℕ} :
    OpensMeasurableSpace (WeichselbergerSample K N n) := by
  have : ∀ k', SecondCountableTopology (Matrix (Fin N) (Fin (n k')) ℂ) := fun k' ↦
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
      (X := fun _ : Fin N ↦ Fin (n k') → ℂ)
  have : ∀ k', OpensMeasurableSpace (Matrix (Fin N) (Fin (n k')) ℂ) := fun k' ↦
    Pi.opensMeasurableSpace (X := fun _ : Fin N ↦ Fin (n k') → ℂ)
  exact Pi.opensMeasurableSpace

private lemma integrable_weichselbergerRes_entry {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) {σsq : ℝ} (hσ : 0 ≤ σsq)
    (hQ_psd : ∀ k, (Q k).PosSemidef) (a b : Fin L) :
    Integrable (fun H ↦ weichselbergerRes FR Ωtilde σsq Q H a b)
      (weichselbergerMeasure K N n) := by
  have := opensMeasurableSpace_weichselbergerSample (K := K) (N := N) (n := n)
  exact Integrable.of_bound
    (((continuous_apply b).comp ((continuous_apply a).comp
      (continuous_weichselbergerRes FR Ωtilde hσ hQ_psd))).aestronglyMeasurable) 1
    (ae_of_all _ fun H ↦ norm_entry_le_one_of_posSemidef
      (weichselbergerRes_posDef FR Ωtilde hσ hQ_psd H).posSemidef
      (weichselbergerRes_le_one FR Ωtilde hσ hQ_psd H) a b)

private lemma integrable_weichselbergerDualRes_entry {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) {σsq : ℝ} (hσ : 0 ≤ σsq)
    (hQ_psd : ∀ k, (Q k).PosSemidef) (k : Fin K) (p q : Fin (n k)) :
    Integrable (fun H ↦ weichselbergerDualRes FR Ωtilde σsq Q H k p q)
      (weichselbergerMeasure K N n) := by
  have := opensMeasurableSpace_weichselbergerSample (K := K) (N := N) (n := n)
  exact Integrable.of_bound
    (((continuous_apply q).comp ((continuous_apply p).comp
      (continuous_weichselbergerDualRes FR Ωtilde hσ hQ_psd k))).aestronglyMeasurable) 1
    (ae_of_all _ fun H ↦ norm_entry_le_one_of_posSemidef
      (weichselbergerDualRes_posDef FR Ωtilde hσ hQ_psd H k).posSemidef
      (weichselbergerDualRes_le_one FR Ωtilde hσ hQ_psd H k) p q)

private lemma integrable_weichselbergerGamma_a {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) {σsq : ℝ} (hσ : 0 ≤ σsq)
    (hQ_psd : ∀ k, (Q k).PosSemidef) (k : Fin K) (i : Fin N) :
    Integrable (fun H ↦ weichselbergerGamma FR Ωtilde σsq Q H k i)
      (weichselbergerMeasure K N n) := by
  have := opensMeasurableSpace_weichselbergerSample (K := K) (N := N) (n := n)
  exact Integrable.of_bound
    (continuous_weichselbergerGamma FR Ωtilde hσ hQ_psd k i).aestronglyMeasurable
    (σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re)
    (ae_of_all _ fun H ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (weichselbergerGamma_nonneg FR Ωtilde hσ hQ_psd H k i)]
      exact weichselbergerGamma_le_col_norm_sq FR Ωtilde hσ hQ_psd H k i)

private lemma integrable_weichselbergerPsi_a {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) {σsq : ℝ} (hσ : 0 < σsq)
    (hQ_psd : ∀ k, (Q k).PosSemidef) (k : Fin K) (m : Fin (n k)) :
    Integrable (fun H ↦ weichselbergerPsi FR Ωtilde σsq Q H k m)
      (weichselbergerMeasure K N n) := by
  have := opensMeasurableSpace_weichselbergerSample (K := K) (N := N) (n := n)
  exact Integrable.of_bound
    (continuous_weichselbergerPsi FR Ωtilde hσ.le hQ_psd k m).aestronglyMeasurable
    (Q k m m).re
    (ae_of_all _ fun H ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (weichselbergerPsi_nonneg FR Ωtilde hσ.le hQ_psd H k m)]
      exact weichselbergerPsi_le_diag_re FR Ωtilde hσ hQ_psd H k m)

/-- **Quantitative receive-side Stein approximation bound**: comparing the mean observable
`γBar k i = 𝔼[weichselbergerGamma ... k i]` to `σsq⁻¹ * (f_{k,i}ᴴ (1 + cdsRMat(ψBar))⁻¹ f_{k,i}).re`
yields an explicit `O(N^{-1/2})` error proportional to `‖f_{k,i}‖²`. -/
theorem abs_mean_weichselbergerGamma_sub_inv_le
    {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (hN_pos : 1 ≤ N)
    {cDim : ℝ} (hcDim : 0 ≤ cDim) (hn_le : ∀ k, (n k : ℝ) ≤ cDim * (N : ℝ))
    {cF : ℝ} (hcF : 0 ≤ cF)
    (hFR_le : ∀ k, (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (FR k)ᴴ * FR k).PosSemidef)
    {cΩ : ℝ} (hcΩ : 0 ≤ cΩ) (hΩ_le : ∀ k i m, (N : ℝ) * (Ωtilde k i m) ^ 2 ≤ cΩ)
    {cQ : ℝ} (hcQ : 0 ≤ cQ) (hQ_psd : ∀ k, (Q k).PosSemidef)
    (hQ_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef)
    (k : Fin K) (i : Fin N) :
    let μ := weichselbergerMeasure K N n
    let Ω : ∀ k', Matrix (Fin N) (Fin (n k')) ℝ :=
      fun k' ↦ Matrix.of fun i' m' ↦ (Ωtilde k' i' m') ^ 2
    let γBar : ℝ := ∫ H, weichselbergerGamma FR Ωtilde σsq Q H k i ∂μ
    let ψBar : ∀ k', Fin (n k') → ℝ :=
      fun k' m' ↦ ∫ H, weichselbergerPsi FR Ωtilde σsq Q H k' m' ∂μ
    let P : Matrix (Fin L) (Fin L) ℂ := 1 + cdsRMat FR Ω σsq ψBar
    let u : Fin L → ℂ := (FR k).col i
    |γBar - σsq⁻¹ * (star u ⬝ᵥ (P⁻¹ *ᵥ u)).re| ≤
      σsq⁻¹ * (σsq⁻¹ * (K : ℝ) * cF ^ 2 * cDim * cΩ *
        Real.sqrt (2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * cQ ^ 3 / (N : ℝ))) *
          (star u ⬝ᵥ u).re := by
  intro μ Ω γBar ψBar P u
  have := opensMeasurableSpace_weichselbergerSample (K := K) (N := N) (n := n)
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have hΩ_nn : ∀ k' i' m', 0 ≤ Ω k' i' m' := fun _ _ _ ↦ sq_nonneg _
  have hψBar_nn : ∀ k' m', 0 ≤ ψBar k' m' := fun k' m' ↦
    integral_nonneg fun H ↦ weichselbergerPsi_nonneg FR Ωtilde hσ.le hQ_psd H k' m'
  have hRdet_psd : (cdsRMat FR Ω σsq ψBar).PosSemidef := cdsRMat_posSemidef FR hΩ_nn hσ.le hψBar_nn
  have hP_pd : P.PosDef := Matrix.PosDef.one.add_posSemidef hRdet_psd
  have hPinv_psd : P⁻¹.PosSemidef := hP_pd.inv.posSemidef
  have hPinv_le1 : ((1 : Matrix (Fin L) (Fin L) ℂ) - P⁻¹).PosSemidef :=
    posSemidef_one_sub_one_add_inv hRdet_psd
  let RBar : Matrix (Fin L) (Fin L) ℂ :=
    Matrix.of fun a b ↦ ∫ H, weichselbergerRes FR Ωtilde σsq Q H a b ∂μ
  let Δ : ∀ k', Fin N → WeichselbergerSample K N n → ℝ := fun k' i' H ↦
    ∑ m' : Fin (n k'), Ω k' i' m' * (weichselbergerPsi FR Ωtilde σsq Q H k' m' - ψBar k' m')
  let dPsi : WeichselbergerSample K N n → ∀ k', Fin (n k') → ℝ :=
    fun H k' m' ↦ weichselbergerPsi FR Ωtilde σsq Q H k' m' - ψBar k' m'
  have hψ_bd : ∀ k' m' H, |weichselbergerPsi FR Ωtilde σsq Q H k' m' - ψBar k' m'| ≤ cQ :=
    fun k' m' H ↦ by
      have h1 := weichselbergerPsi_nonneg FR Ωtilde hσ.le hQ_psd H k' m'
      have h2 := weichselbergerPsi_le FR Ωtilde hσ.le hQ_psd H k' m' (hQ_le k')
      have h3 := hψBar_nn k' m'
      have h4 : ψBar k' m' ≤ cQ := by
        simpa using integral_mono (integrable_weichselbergerPsi_a FR Ωtilde Q hσ hQ_psd k' m')
          (integrable_const cQ) fun H' ↦ weichselbergerPsi_le FR Ωtilde hσ.le hQ_psd H' k' m'
            (hQ_le k')
      rw [abs_le]; constructor <;> linarith
  have hΔ_cont : ∀ k' i', Continuous (Δ k' i') := fun k' i' ↦
    continuous_finset_sum_a Finset.univ fun m' _ ↦
      continuous_const.mul ((continuous_weichselbergerPsi FR Ωtilde hσ.le hQ_psd k' m').sub
        continuous_const)
  have hΔ_bd : ∀ k' i' H, |Δ k' i' H| ≤ cDim * cΩ * cQ := fun k' i' H ↦ by
    calc |Δ k' i' H|
        ≤ ∑ m' : Fin (n k'), |Ω k' i' m' * (weichselbergerPsi FR Ωtilde σsq Q H k' m' - ψBar k' m')|
          := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m' : Fin (n k'), (cΩ / (N : ℝ)) * cQ := Finset.sum_le_sum fun m' _ ↦ by
          rw [abs_mul, abs_of_nonneg (hΩ_nn k' i' m')]
          exact mul_le_mul ((le_div_iff₀' hN_posR).2 (hΩ_le k' i' m')) (hψ_bd k' m' H)
            (abs_nonneg _) (div_nonneg hcΩ hN_posR.le)
      _ = (n k' : ℝ) * (cΩ / (N : ℝ) * cQ) := by simp [nsmul_eq_mul]
      _ ≤ (cDim * (N : ℝ)) * (cΩ / (N : ℝ) * cQ) :=
          mul_le_mul_of_nonneg_right (hn_le k') (by positivity)
      _ = cDim * cΩ * cQ := by field_simp [hN_posR.ne']
  have hR_bd : ∀ H a b, ‖weichselbergerRes FR Ωtilde σsq Q H a b‖ ≤ 1 := fun H a b ↦
    norm_entry_le_one_of_posSemidef
      (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd H).posSemidef
      (weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd H) a b
  have hint_E_entry : ∀ a b : Fin L, Integrable
      (fun H ↦ (cdsRMat FR Ω σsq (dPsi H) * weichselbergerRes FR Ωtilde σsq Q H) a b) μ :=
    fun a b ↦ by
      have hcont : Continuous (fun H ↦
          (cdsRMat FR Ω σsq (dPsi H) * weichselbergerRes FR Ωtilde σsq Q H) a b) := by
        simp only [Matrix.mul_apply, cdsRMat_def, Matrix.smul_apply, Matrix.sum_apply,
          rank1Cov_apply, smul_eq_mul]
        exact continuous_finset_sum_a Finset.univ fun l _ ↦
          (continuous_const.mul (continuous_finset_sum_a Finset.univ fun k' _ ↦
            continuous_finset_sum_a Finset.univ fun i' _ ↦
              ((Complex.continuous_ofReal.comp (hΔ_cont k' i')).mul continuous_const).mul
                continuous_const)).mul ((continuous_apply b).comp ((continuous_apply l).comp
                  (continuous_weichselbergerRes FR Ωtilde hσ.le hQ_psd)))
      refine Integrable.of_bound hcont.aestronglyMeasurable
        (∑ l : Fin L, σsq⁻¹ * ∑ k' : Fin K, ∑ i' : Fin N,
          (cDim * cΩ * cQ) * ‖FR k' a i'‖ * ‖FR k' l i'‖) (ae_of_all _ fun H ↦ ?_)
      rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hR_bd H l b) (norm_nonneg _)).trans ?_
      rw [mul_one, cdsRMat_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hσ.le)]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k' _ ↦ ?_))
        (inv_nonneg.2 hσ.le)
      rw [rank1Cov_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hΔ_bd k' i' H) (norm_nonneg _))
        (norm_nonneg _)
  let E_R : Matrix (Fin L) (Fin L) ℂ := Matrix.of fun a b ↦
    ∫ H, (cdsRMat FR Ω σsq (dPsi H) * weichselbergerRes FR Ωtilde σsq Q H) a b ∂μ
  have hPR : P * RBar = 1 - E_R := by
    ext a b
    have hst := integral_one_sub_weichselbergerRes_apply FR Ωtilde Q hσ hQ_psd a b
    have hsplit : ∀ H, (cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Q H) *
        weichselbergerRes FR Ωtilde σsq Q H) a b =
        (cdsRMat FR Ω σsq ψBar * weichselbergerRes FR Ωtilde σsq Q H) a b +
          (cdsRMat FR Ω σsq (dPsi H) * weichselbergerRes FR Ωtilde σsq Q H) a b := fun H ↦ by
      have hadd := cdsRMat_add FR Ω σsq ψBar (dPsi H)
      have hfun : (fun k' m' ↦ ψBar k' m' + dPsi H k' m') =
          weichselbergerPsi FR Ωtilde σsq Q H := by
        funext k' m'; dsimp only [dPsi]; ring
      rw [hfun] at hadd; rw [hadd, Matrix.add_mul, Matrix.add_apply]
    have hint_det : Integrable (fun H ↦
        (cdsRMat FR Ω σsq ψBar * weichselbergerRes FR Ωtilde σsq Q H) a b) μ := by
      simp only [Matrix.mul_apply]
      exact integrable_finset_sum_a Finset.univ fun l _ ↦
        (integrable_weichselbergerRes_entry FR Ωtilde Q hσ.le hQ_psd l b).const_mul _
    have hdet_int : ∫ H, (cdsRMat FR Ω σsq ψBar * weichselbergerRes FR Ωtilde σsq Q H) a b ∂μ =
        (cdsRMat FR Ω σsq ψBar * RBar) a b := by
      simp only [Matrix.mul_apply]
      rw [integral_finset_sum_a Finset.univ fun l _ ↦
        (integrable_weichselbergerRes_entry FR Ωtilde Q hσ.le hQ_psd l b).const_mul _]
      refine Finset.sum_congr rfl fun l _ ↦ by
        rw [integral_const_mul]; rfl
    have hlhs_int : ∫ H, ((1 : Matrix (Fin L) (Fin L) ℂ) -
        weichselbergerRes FR Ωtilde σsq Q H) a b ∂μ =
          (1 : Matrix (Fin L) (Fin L) ℂ) a b - RBar a b := by
      simp only [Matrix.sub_apply]
      rw [integral_sub (integrable_const _)
        (integrable_weichselbergerRes_entry FR Ωtilde Q hσ.le hQ_psd a b), integral_const]
      simp [RBar, μ]
    dsimp only at hst
    rw [hlhs_int, integral_congr_ae (ae_of_all _ hsplit),
      integral_add hint_det (hint_E_entry a b), hdet_int] at hst
    simp only [P, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.sub_apply, E_R,
      Matrix.of_apply]
    linear_combination -hst
  have hRBar_sub : RBar - P⁻¹ = -(P⁻¹ * E_R) := by
    have hmul : P⁻¹ * (P * RBar) = P⁻¹ * (1 - E_R) := congrArg (P⁻¹ * ·) hPR
    rw [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_pd.isUnit),
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one] at hmul
    rw [hmul]; abel
  have hγBar_eq : γBar = σsq⁻¹ * (star u ⬝ᵥ (RBar *ᵥ u)).re := by
    dsimp only [γBar]; simp_rw [weichselbergerGamma_def]
    rw [integral_const_mul]; congr 1
    have hint_q : Integrable (fun H ↦ star u ⬝ᵥ (weichselbergerRes FR Ωtilde σsq Q H *ᵥ u)) μ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact integrable_finset_sum_a Finset.univ fun a _ ↦
        integrable_finset_sum_a Finset.univ fun b _ ↦
          ((integrable_weichselbergerRes_entry FR Ωtilde Q hσ.le hQ_psd a b).mul_const
            _).const_mul _
    change ∫ H, Complex.reCLM _ ∂μ = Complex.reCLM _
    rw [Complex.reCLM.integral_comp_comm hint_q]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [integral_finset_sum_a Finset.univ fun a _ ↦
      integrable_finset_sum_a Finset.univ fun b _ ↦
        ((integrable_weichselbergerRes_entry FR Ωtilde Q hσ.le hQ_psd a b).mul_const _).const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finset_sum_a Finset.univ fun b _ ↦
      ((integrable_weichselbergerRes_entry FR Ωtilde Q hσ.le hQ_psd a b).mul_const _).const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ by
      rw [integral_const_mul, integral_mul_const]; rfl
  have hquad_err : star u ⬝ᵥ ((RBar - P⁻¹) *ᵥ u) =
      -∫ H, star u ⬝ᵥ ((P⁻¹ * cdsRMat FR Ω σsq (dPsi H) *
        weichselbergerRes FR Ωtilde σsq Q H) *ᵥ u) ∂μ := by
    rw [hRBar_sub, Matrix.neg_mulVec, dotProduct_neg]; congr 1
    have hassoc : ∀ H, P⁻¹ * cdsRMat FR Ω σsq (dPsi H) * weichselbergerRes FR Ωtilde σsq Q H =
        P⁻¹ * (cdsRMat FR Ω σsq (dPsi H) * weichselbergerRes FR Ωtilde σsq Q H) := fun _ ↦
      Matrix.mul_assoc _ _ _
    simp_rw [hassoc]
    have hexp_lhs : star u ⬝ᵥ ((P⁻¹ * E_R) *ᵥ u) =
        ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L, star (u a) * ((P⁻¹ a c * E_R c b) * u b) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
        Pi.star_apply]
    have hexp_rhs : ∀ H, star u ⬝ᵥ ((P⁻¹ * (cdsRMat FR Ω σsq (dPsi H) *
          weichselbergerRes FR Ωtilde σsq Q H)) *ᵥ u) =
        ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L,
          star (u a) * ((P⁻¹ a c * (cdsRMat FR Ω σsq (dPsi H) *
            weichselbergerRes FR Ωtilde σsq Q H) c b) * u b) := fun H ↦ by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [hexp_lhs]; simp_rw [hexp_rhs]
    have hint_t : ∀ (a b c : Fin L), Integrable (fun H ↦
        star (u a) * ((P⁻¹ a c *
          (cdsRMat FR Ω σsq (dPsi H) * weichselbergerRes FR Ωtilde σsq Q H) c b) * u b)) μ :=
      fun a b c ↦ (((hint_E_entry c b).const_mul _).mul_const _).const_mul _
    rw [integral_finset_sum_a Finset.univ fun a _ ↦
        integrable_finset_sum_a Finset.univ fun b _ ↦
          integrable_finset_sum_a Finset.univ fun c _ ↦ hint_t a b c]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finset_sum_a Finset.univ fun b _ ↦
        integrable_finset_sum_a Finset.univ fun c _ ↦ hint_t a b c]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finset_sum_a Finset.univ fun c _ ↦ hint_t a b c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_const_mul, integral_mul_const, integral_const_mul]; rfl
  have hdiff_eq : γBar - σsq⁻¹ * (star u ⬝ᵥ (P⁻¹ *ᵥ u)).re =
      σsq⁻¹ * (star u ⬝ᵥ ((RBar - P⁻¹) *ᵥ u)).re := by
    rw [hγBar_eq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.2 hσ.le), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hσ.le)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hquad_err, norm_neg]
  refine (norm_integral_le_integral_norm _).trans ?_
  · let term : Fin K → WeichselbergerSample K N n → ℝ := fun k' H ↦
      σsq⁻¹ * cF * Real.sqrt ((star u ⬝ᵥ u).re) *
        Real.sqrt (∑ i' : Fin N, (Δ k' i' H) ^ 2 * ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2)
    have hpt : ∀ H, ‖star u ⬝ᵥ ((P⁻¹ * cdsRMat FR Ω σsq (dPsi H) *
        weichselbergerRes FR Ωtilde σsq Q H) *ᵥ u)‖ ≤ ∑ k' : Fin K, term k' H := fun H ↦ by
      set R := weichselbergerRes FR Ωtilde σsq Q H
      have hexp : star u ⬝ᵥ ((P⁻¹ * cdsRMat FR Ω σsq (dPsi H) * R) *ᵥ u) =
          ((σsq⁻¹ : ℝ) : ℂ) * ∑ k' : Fin K, ∑ i' : Fin N, (Δ k' i' H : ℂ) *
            (star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')) * (star ((FR k').col i') ⬝ᵥ (R *ᵥ u)) := by
        rw [cdsRMat_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul]
        congr 1
        rw [Matrix.mul_sum, Finset.sum_mul, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        have hrc : rank1Cov (FR k') (fun i' ↦ Δ k' i' H) =
            ∑ i' : Fin N, (Δ k' i' H : ℂ) •
              Matrix.vecMulVec ((FR k').col i') (star ((FR k').col i')) := by
          ext a b; simp [rank1Cov_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Δ, mul_assoc]
        rw [hrc, Matrix.mul_sum, Finset.sum_mul, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hmv : Matrix.vecMulVec ((FR k').col i') (star ((FR k').col i')) *ᵥ (R *ᵥ u) =
            (star ((FR k').col i') ⬝ᵥ (R *ᵥ u)) • (FR k').col i' := by
          ext p; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmv,
          Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
      rw [hexp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hσ.le)]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hσ.le)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k' _ ↦ ?_
      have hcs_i : ‖∑ i' : Fin N, (Δ k' i' H : ℂ) * (star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')) *
          (star ((FR k').col i') ⬝ᵥ (R *ᵥ u))‖ ≤
          Real.sqrt (∑ i' : Fin N, (Δ k' i' H) ^ 2 * ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2) *
            Real.sqrt (∑ i' : Fin N, ‖star ((FR k').col i') ⬝ᵥ (R *ᵥ u)‖ ^ 2) := by
        have h1 : ‖∑ i' : Fin N, (Δ k' i' H : ℂ) * (star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')) *
            (star ((FR k').col i') ⬝ᵥ (R *ᵥ u))‖ ≤
            ∑ i' : Fin N, (|Δ k' i' H| * ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖) *
              ‖star ((FR k').col i') ⬝ᵥ (R *ᵥ u)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i' _ ↦ by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs])
        have hsq := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i' ↦ |Δ k' i' H| * ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖)
            (fun i' ↦ ‖star ((FR k').col i') ⬝ᵥ (R *ᵥ u)‖))
        simp_rw [mul_pow, sq_abs] at hsq
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
      have hR_sum : ∑ i' : Fin N, ‖star ((FR k').col i') ⬝ᵥ (R *ᵥ u)‖ ^ 2 ≤
          cF ^ 2 * (star u ⬝ᵥ u).re := by
        have hsym : ∀ i' : Fin N, ‖star ((FR k').col i') ⬝ᵥ (R *ᵥ u)‖ ^ 2 =
            ‖star u ⬝ᵥ (R *ᵥ (FR k').col i')‖ ^ 2 := fun i' ↦ by
          have hRh : Rᴴ = R := (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd H).isHermitian.eq
          have hc : star (star ((FR k').col i') ⬝ᵥ (R *ᵥ u)) = star u ⬝ᵥ (R *ᵥ (FR k').col i') := by
            calc star (star ((FR k').col i') ⬝ᵥ (R *ᵥ u))
                = star (R *ᵥ u) ⬝ᵥ (FR k').col i' := by simp [dotProduct, mul_comm]
              _ = star u ⬝ᵥ (R *ᵥ (FR k').col i') := by
                rw [Matrix.star_mulVec, hRh, ← Matrix.dotProduct_mulVec]
          rw [← hc, norm_star]
        simp_rw [hsym]
        exact (sum_col_norm_sq_res_le (FR k') hcF (hFR_le k')
          (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd H).posSemidef
          (weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd H) u).trans
          (mul_le_mul_of_nonneg_left (by
            simpa only [Matrix.one_mulVec] using
              re_dotProduct_le_of_posSemidef_sub
                (weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd H) u) (sq_nonneg cF))
      have hsqrt_R : Real.sqrt (∑ i' : Fin N, ‖star ((FR k').col i') ⬝ᵥ (R *ᵥ u)‖ ^ 2) ≤
          cF * Real.sqrt ((star u ⬝ᵥ u).re) := by
        rw [← Real.sqrt_sq hcF, ← Real.sqrt_mul (sq_nonneg cF)]
        exact Real.sqrt_le_sqrt hR_sum
      dsimp only [term]
      have h3 := hcs_i.trans (mul_le_mul_of_nonneg_left hsqrt_R (Real.sqrt_nonneg _))
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hσ.le)
      exact h4.trans_eq (by ring)
    have hint_lhs_n : Integrable (fun H ↦ ‖star u ⬝ᵥ ((P⁻¹ * cdsRMat FR Ω σsq (dPsi H) *
        weichselbergerRes FR Ωtilde σsq Q H) *ᵥ u)‖) μ := by
      have hcont_c : Continuous (fun H ↦ star u ⬝ᵥ ((P⁻¹ * cdsRMat FR Ω σsq (dPsi H) *
          weichselbergerRes FR Ωtilde σsq Q H) *ᵥ u)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, cdsRMat_def, Matrix.smul_apply,
          Matrix.sum_apply, rank1Cov_apply, smul_eq_mul]
        exact continuous_finset_sum_a Finset.univ fun a _ ↦
          continuous_const.mul (continuous_finset_sum_a Finset.univ fun b _ ↦
            (continuous_finset_sum_a Finset.univ fun c _ ↦
              (continuous_finset_sum_a Finset.univ fun d _ ↦
                continuous_const.mul (continuous_const.mul (continuous_finset_sum_a Finset.univ
                  fun k' _ ↦ continuous_finset_sum_a Finset.univ fun i' _ ↦
                    ((Complex.continuous_ofReal.comp (hΔ_cont k' i')).mul continuous_const).mul
                      continuous_const))).mul ((continuous_apply b).comp ((continuous_apply c).comp
                        (continuous_weichselbergerRes FR Ωtilde hσ.le hQ_psd)))).mul
              continuous_const)
      refine Integrable.of_bound hcont_c.norm.aestronglyMeasurable
        (∑ k' : Fin K, σsq⁻¹ * cF * Real.sqrt ((star u ⬝ᵥ u).re) *
          Real.sqrt (∑ i' : Fin N, (cDim * cΩ * cQ) ^ 2 *
            ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2)) (ae_of_all _ fun H ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (hpt H).trans (Finset.sum_le_sum fun k' _ ↦ ?_)
      dsimp only [term]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i' _ ↦ ?_))
        (by positivity)
      exact mul_le_mul_of_nonneg_right
        (by rw [← sq_abs (Δ k' i' H)]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd k' i' H) 2)
        (sq_nonneg _)
    have hΔsq_int : ∀ (k' : Fin K) (i' : Fin N), Integrable (fun H ↦ (Δ k' i' H) ^ 2) μ :=
      fun k' i' ↦ Integrable.of_bound ((continuous_pow 2).comp (hΔ_cont k' i')).aestronglyMeasurable
        ((cDim * cΩ * cQ) ^ 2) (ae_of_all _ fun H ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (Δ k' i' H)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd k' i' H) 2)
    have hint_term : ∀ k' : Fin K, Integrable (term k') μ := fun k' ↦ by
      refine Integrable.const_mul (Integrable.of_bound ?_ (Real.sqrt (∑ i' : Fin N,
        (cDim * cΩ * cQ) ^ 2 * ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2))
        (ae_of_all _ fun H ↦ ?_)) _
      · exact (Real.continuous_sqrt.comp (continuous_finset_sum_a Finset.univ fun i' _ ↦
          ((continuous_pow 2).comp (hΔ_cont k' i')).mul continuous_const)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i' _ ↦ mul_le_mul_of_nonneg_right ?_
          (sq_nonneg _))
        rw [← sq_abs (Δ k' i' H)]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd k' i' H) 2
    have hstep1 := (integral_mono hint_lhs_n (integrable_finset_sum_a Finset.univ fun k' _ ↦
      hint_term k') hpt).trans_eq (integral_finset_sum_a Finset.univ fun k' _ ↦ hint_term k')
    refine hstep1.trans ?_
    set Vψ := 2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * cQ ^ 3 / (N : ℝ)
    have hVψ_nn : 0 ≤ Vψ := by dsimp only [Vψ]; positivity
    have hper : ∀ k' : Fin K, ∫ H, term k' H ∂μ ≤
        σsq⁻¹ * cF ^ 2 * cDim * cΩ * Real.sqrt Vψ * (star u ⬝ᵥ u).re := fun k' ↦ by
      dsimp only [term]
      rw [integral_const_mul]
      have hsq_int : Integrable (fun H ↦ ∑ i' : Fin N,
          (Δ k' i' H) ^ 2 * ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2) μ :=
        integrable_finset_sum_a Finset.univ fun i' _ ↦ (hΔsq_int k' i').mul_const _
      have hjens : ∫ H, Real.sqrt (∑ i' : Fin N, (Δ k' i' H) ^ 2 *
          ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2) ∂μ ≤
          Real.sqrt (∫ H, ∑ i' : Fin N, (Δ k' i' H) ^ 2 *
            ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2 ∂μ) := by
        have hf_int : Integrable (fun H ↦ Real.sqrt (∑ i' : Fin N, (Δ k' i' H) ^ 2 *
            ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2)) μ :=
          Integrable.of_bound
            (Real.continuous_sqrt.comp (continuous_finset_sum_a Finset.univ fun i' _ ↦
              ((continuous_pow 2).comp (hΔ_cont k' i')).mul continuous_const)).aestronglyMeasurable
            (Real.sqrt (∑ i' : Fin N, (cDim * cΩ * cQ) ^ 2 *
              ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2))
            (ae_of_all _ fun H ↦ by
              rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
              refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i' _ ↦ mul_le_mul_of_nonneg_right ?_
                (sq_nonneg _))
              rw [← sq_abs (Δ k' i' H)]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd k' i' H) 2)
        have hsq_eq : (fun H ↦ (Real.sqrt (∑ i' : Fin N, (Δ k' i' H) ^ 2 *
            ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2)) ^ 2) =
            fun H ↦ ∑ i' : Fin N, (Δ k' i' H) ^ 2 * ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2 :=
          funext fun H ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)
        have h := integral_le_sqrt_integral_sq hf_int (hsq_eq.symm ▸ hsq_int)
        rwa [hsq_eq] at h
      have hΔ2_le : ∀ i' : Fin N, ∫ H, (Δ k' i' H) ^ 2 ∂μ ≤ (cDim * cΩ) ^ 2 * Vψ := fun i' ↦ by
        have hpt2 : ∀ H, (Δ k' i' H) ^ 2 ≤ (∑ m' : Fin (n k'), Ω k' i' m') *
            ∑ m' : Fin (n k'), Ω k' i' m' *
              (weichselbergerPsi FR Ωtilde σsq Q H k' m' - ψBar k' m') ^ 2 := fun H ↦ by
          have heq : Δ k' i' H = ∑ m' : Fin (n k'), Real.sqrt (Ω k' i' m') *
              (Real.sqrt (Ω k' i' m') *
                (weichselbergerPsi FR Ωtilde σsq Q H k' m' - ψBar k' m')) :=
            Finset.sum_congr rfl fun m' _ ↦ by
              rw [← mul_assoc, Real.mul_self_sqrt (hΩ_nn k' i' m')]
          rw [heq]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun m' : Fin (n k') ↦ Real.sqrt (Ω k' i' m'))
            (fun m' : Fin (n k') ↦ Real.sqrt (Ω k' i' m') *
              (weichselbergerPsi FR Ωtilde σsq Q H k' m' - ψBar k' m'))
          refine hcs.trans_eq ?_
          congr 1
          · exact Finset.sum_congr rfl fun m' _ ↦ Real.sq_sqrt (hΩ_nn k' i' m')
          · exact Finset.sum_congr rfl fun m' _ ↦ by rw [mul_pow, Real.sq_sqrt (hΩ_nn k' i' m')]
        have hvar_int : ∀ m' : Fin (n k'), Integrable (fun H ↦ Ω k' i' m' *
            (weichselbergerPsi FR Ωtilde σsq Q H k' m' - ψBar k' m') ^ 2) μ := fun m' ↦
          Integrable.const_mul (Integrable.of_bound
            ((continuous_pow 2).comp
              ((continuous_weichselbergerPsi FR Ωtilde hσ.le hQ_psd k' m').sub
              continuous_const)).aestronglyMeasurable (cQ ^ 2)
            (ae_of_all _ fun H ↦ by
              dsimp only [Function.comp_apply, Pi.sub_apply]
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bd k' m' H) 2)) _
        have hω_sum : ∑ m' : Fin (n k'), Ω k' i' m' ≤ cDim * cΩ := by
          calc ∑ m' : Fin (n k'), Ω k' i' m'
              ≤ ∑ _m' : Fin (n k'), cΩ / (N : ℝ) := Finset.sum_le_sum fun m' _ ↦
                (le_div_iff₀' hN_posR).2 (hΩ_le k' i' m')
            _ = (n k' : ℝ) * (cΩ / (N : ℝ)) := by simp [nsmul_eq_mul]
            _ ≤ (cDim * (N : ℝ)) * (cΩ / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right (hn_le k') (div_nonneg hcΩ hN_posR.le)
            _ = cDim * cΩ := by field_simp [hN_posR.ne']
        calc ∫ H, (Δ k' i' H) ^ 2 ∂μ
            ≤ ∫ H, (∑ m' : Fin (n k'), Ω k' i' m') *
                ∑ m' : Fin (n k'), Ω k' i' m' *
                  (weichselbergerPsi FR Ωtilde σsq Q H k' m' - ψBar k' m') ^ 2 ∂μ :=
              integral_mono (hΔsq_int k' i') ((integrable_finset_sum_a Finset.univ fun m' _ ↦
                hvar_int m').const_mul _) hpt2
          _ = (∑ m' : Fin (n k'), Ω k' i' m') *
                ∑ m' : Fin (n k'), Ω k' i' m' *
                  ProbabilityTheory.variance
                    (fun H ↦ weichselbergerPsi FR Ωtilde σsq Q H k' m') μ := by
              rw [integral_const_mul, integral_finset_sum_a Finset.univ fun m' _ ↦ hvar_int m']
              congr 1; refine Finset.sum_congr rfl fun m' _ ↦ ?_
              rw [integral_const_mul, ProbabilityTheory.variance_eq_integral
                (continuous_weichselbergerPsi FR Ωtilde hσ.le hQ_psd k' m').aemeasurable]
          _ ≤ (∑ m' : Fin (n k'), Ω k' i' m') * ((∑ m' : Fin (n k'), Ω k' i' m') * Vψ) := by
              refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun m' _ ↦ hΩ_nn k' i' m')
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun m' _ ↦ mul_le_mul_of_nonneg_left
                (variance_weichselbergerPsi_le FR Ωtilde Q hσ hN_pos hcF hFR_le hcΩ hΩ_le hcQ
                  hQ_psd hQ_le k' m') (hΩ_nn k' i' m')
          _ ≤ (cDim * cΩ) * ((cDim * cΩ) * Vψ) :=
              mul_le_mul hω_sum (mul_le_mul_of_nonneg_right hω_sum hVψ_nn)
                (mul_nonneg (Finset.sum_nonneg fun m' _ ↦ hΩ_nn k' i' m') hVψ_nn)
                (mul_nonneg hcDim hcΩ)
          _ = (cDim * cΩ) ^ 2 * Vψ := by ring
      have hPinv_sum : ∑ i' : Fin N, ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2 ≤
          cF ^ 2 * (star u ⬝ᵥ u).re :=
        (sum_col_norm_sq_res_le (FR k') hcF (hFR_le k') hPinv_psd hPinv_le1 u).trans
          (mul_le_mul_of_nonneg_left (by
            simpa only [Matrix.one_mulVec] using re_dotProduct_le_of_posSemidef_sub hPinv_le1 u)
            (sq_nonneg cF))
      have hint_sum_le : ∫ H, ∑ i' : Fin N, (Δ k' i' H) ^ 2 *
          ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2 ∂μ ≤
          (cDim * cΩ) ^ 2 * Vψ * (cF ^ 2 * (star u ⬝ᵥ u).re) := by
        rw [integral_finset_sum_a Finset.univ fun i' _ ↦ (hΔsq_int k' i').mul_const _]
        calc ∑ i' : Fin N, ∫ H, (Δ k' i' H) ^ 2 * ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2 ∂μ
            = ∑ i' : Fin N, (∫ H, (Δ k' i' H) ^ 2 ∂μ) * ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2 :=
              Finset.sum_congr rfl fun i' _ ↦ integral_mul_const _ _
          _ ≤ ∑ i' : Fin N, ((cDim * cΩ) ^ 2 * Vψ) * ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2 :=
              Finset.sum_le_sum fun i' _ ↦ mul_le_mul_of_nonneg_right (hΔ2_le i') (sq_nonneg _)
          _ = (cDim * cΩ) ^ 2 * Vψ * ∑ i' : Fin N, ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2 := by
              rw [← Finset.mul_sum]
          _ ≤ (cDim * cΩ) ^ 2 * Vψ * (cF ^ 2 * (star u ⬝ᵥ u).re) :=
              mul_le_mul_of_nonneg_left hPinv_sum (mul_nonneg (sq_nonneg _) hVψ_nn)
      have hsqrt_le : Real.sqrt (∫ H, ∑ i' : Fin N, (Δ k' i' H) ^ 2 *
          ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2 ∂μ) ≤
          cDim * cΩ * Real.sqrt Vψ * (cF * Real.sqrt ((star u ⬝ᵥ u).re)) := by
        refine (Real.sqrt_le_sqrt hint_sum_le).trans_eq ?_
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) hVψ_nn), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (mul_nonneg hcDim hcΩ), Real.sqrt_mul (sq_nonneg cF), Real.sqrt_sq hcF]
      calc σsq⁻¹ * cF * Real.sqrt ((star u ⬝ᵥ u).re) *
            ∫ H, Real.sqrt (∑ i' : Fin N, (Δ k' i' H) ^ 2 *
              ‖star u ⬝ᵥ (P⁻¹ *ᵥ (FR k').col i')‖ ^ 2) ∂μ
          ≤ σsq⁻¹ * cF * Real.sqrt ((star u ⬝ᵥ u).re) *
              (cDim * cΩ * Real.sqrt Vψ * (cF * Real.sqrt ((star u ⬝ᵥ u).re))) :=
            mul_le_mul_of_nonneg_left (hjens.trans hsqrt_le) (by positivity)
        _ = σsq⁻¹ * cF ^ 2 * cDim * cΩ * Real.sqrt Vψ *
              (Real.sqrt ((star u ⬝ᵥ u).re) * Real.sqrt ((star u ⬝ᵥ u).re)) := by ring
        _ = σsq⁻¹ * cF ^ 2 * cDim * cΩ * Real.sqrt Vψ * (star u ⬝ᵥ u).re := by
            rw [Real.mul_self_sqrt (star_dotProduct_self_re_nonneg u)]
    refine (Finset.sum_le_sum fun k' _ ↦ hper k').trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Quantitative transmit-side dual Stein approximation bound**: comparing the mean observable
`ψBar k m = 𝔼[weichselbergerPsi ... k m]` to `cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m` yields an
explicit `O(N^{-1/2})` error proportional to `(Q k m m).re`. -/
theorem abs_mean_weichselbergerPsi_sub_cdsPsiGeneral_le
    {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (hN_pos : 1 ≤ N)
    {cF : ℝ} (hcF : 0 ≤ cF)
    (hFR_le : ∀ k, (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (FR k)ᴴ * FR k).PosSemidef)
    {cΩ : ℝ} (hcΩ : 0 ≤ cΩ) (hΩ_le : ∀ k i m, (N : ℝ) * (Ωtilde k i m) ^ 2 ≤ cΩ)
    {cQ : ℝ} (hcQ : 0 ≤ cQ) (hQ_psd : ∀ k, (Q k).PosSemidef)
    (hQ_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef)
    (k : Fin K) (m : Fin (n k)) :
    let μ := weichselbergerMeasure K N n
    let Ω : ∀ k', Matrix (Fin N) (Fin (n k')) ℝ :=
      fun k' ↦ Matrix.of fun i' m' ↦ (Ωtilde k' i' m') ^ 2
    let γBar : Fin K → Fin N → ℝ :=
      fun k' i' ↦ ∫ H, weichselbergerGamma FR Ωtilde σsq Q H k' i' ∂μ
    let ψBar : ℝ := ∫ H, weichselbergerPsi FR Ωtilde σsq Q H k m ∂μ
    |ψBar - cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m| ≤
      cQ * cΩ * Real.sqrt (2 * (K : ℝ) * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * cQ / (N : ℝ)) *
        (Q k m m).re := by
  intro μ Ω γBar ψBar
  have := opensMeasurableSpace_weichselbergerSample (K := K) (N := N) (n := n)
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have hΩ_nn : ∀ k' i' m', 0 ≤ Ω k' i' m' := fun _ _ _ ↦ sq_nonneg _
  set S : Matrix (Fin (n k)) (Fin (n k)) ℂ := CFC.sqrt (Q k)
  have hS_sq : S * S = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ_psd k).nonneg
  have hS_h : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
  have hγBar_nn : ∀ k' i', 0 ≤ γBar k' i' := fun k' i' ↦
    integral_nonneg fun H ↦ weichselbergerGamma_nonneg FR Ωtilde hσ.le hQ_psd H k' i'
  set ΞBar := cdsXiGeneral (fun _ ↦ 1) Ω γBar k
  set A : Matrix (Fin (n k)) (Fin (n k)) ℂ := 1 + S * ΞBar * S
  have hSΞS_psd : (S * ΞBar * S).PosSemidef := by
    simpa only [hS_h] using
      (cdsXiGeneral_posSemidef (fun _ ↦ 1) hΩ_nn hγBar_nn k).mul_mul_conjTranspose_same S
  have hA_pd : A.PosDef := Matrix.PosDef.one.add_posSemidef hSΞS_psd
  have hAinv_psd : A⁻¹.PosSemidef := hA_pd.inv.posSemidef
  have hAinv_le1 : ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - A⁻¹).PosSemidef :=
    posSemidef_one_sub_one_add_inv hSΞS_psd
  set w : Fin (n k) → ℂ := S *ᵥ Pi.single m (1 : ℂ)
  have hw_norm : (star w ⬝ᵥ w).re = (Q k m m).re := by
    rw [show star w ⬝ᵥ w = star (Pi.single m (1 : ℂ)) ⬝ᵥ (Q k *ᵥ Pi.single m (1 : ℂ)) by
      dsimp only [w]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hS_h, hS_sq]]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  let DBar : Matrix (Fin (n k)) (Fin (n k)) ℂ :=
    Matrix.of fun p q ↦ ∫ H, weichselbergerDualRes FR Ωtilde σsq Q H k p q ∂μ
  let δ : Fin (n k) → WeichselbergerSample K N n → ℝ := fun j H ↦
    ∑ i' : Fin N, Ω k i' j * (weichselbergerGamma FR Ωtilde σsq Q H k i' - γBar k i')
  let dGamma : WeichselbergerSample K N n → Fin K → Fin N → ℝ :=
    fun H k' i' ↦ weichselbergerGamma FR Ωtilde σsq Q H k' i' - γBar k' i'
  have hγ_bd : ∀ k' i' H, |weichselbergerGamma FR Ωtilde σsq Q H k' i' - γBar k' i'| ≤
      σsq⁻¹ * cF ^ 2 := fun k' i' H ↦ by
    have h1 := weichselbergerGamma_nonneg FR Ωtilde hσ.le hQ_psd H k' i'
    have h2 := weichselbergerGamma_le FR Ωtilde hσ.le hQ_psd H k' i' (hFR_le k')
    have h3 := hγBar_nn k' i'
    have h4 : γBar k' i' ≤ σsq⁻¹ * cF ^ 2 := by
      simpa using integral_mono (integrable_weichselbergerGamma_a FR Ωtilde Q hσ.le hQ_psd k' i')
        (integrable_const (σsq⁻¹ * cF ^ 2)) fun H' ↦
          weichselbergerGamma_le FR Ωtilde hσ.le hQ_psd H' k' i' (hFR_le k')
    rw [abs_le]; constructor <;> linarith
  have hδ_cont : ∀ j : Fin (n k), Continuous (δ j) := fun j ↦
    continuous_finset_sum_a Finset.univ fun i' _ ↦
      continuous_const.mul ((continuous_weichselbergerGamma FR Ωtilde hσ.le hQ_psd k i').sub
        continuous_const)
  have hδ_bd : ∀ j H, |δ j H| ≤ cΩ * (σsq⁻¹ * cF ^ 2) := fun j H ↦ by
    calc |δ j H|
        ≤ ∑ i' : Fin N, |Ω k i' j * (weichselbergerGamma FR Ωtilde σsq Q H k i' - γBar k i')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i' : Fin N, (cΩ / (N : ℝ)) * (σsq⁻¹ * cF ^ 2) := Finset.sum_le_sum fun i' _ ↦ by
          rw [abs_mul, abs_of_nonneg (hΩ_nn k i' j)]
          exact mul_le_mul ((le_div_iff₀' hN_posR).2 (hΩ_le k i' j)) (hγ_bd k i' H)
            (abs_nonneg _) (div_nonneg hcΩ hN_posR.le)
      _ = (N : ℝ) * (cΩ / (N : ℝ) * (σsq⁻¹ * cF ^ 2)) := by simp [nsmul_eq_mul]
      _ = cΩ * (σsq⁻¹ * cF ^ 2) := by field_simp [hN_posR.ne']
  have hS_xi_add : ∀ H, cdsXiGeneral (fun _ ↦ 1) Ω (weichselbergerGamma FR Ωtilde σsq Q H) k =
      ΞBar + cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k := fun H ↦ by
    simp only [ΞBar, cdsXiGeneral_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext a b; by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, cdsGain_def, dGamma,
        ← Complex.ofReal_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i' _ ↦ by ring
    · simp [hab]
  have hS_dXi : ∀ H (a b : Fin (n k)),
      (S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S) a b =
        ∑ j : Fin (n k), S a j * (δ j H : ℂ) * S j b := fun H a b ↦ by
    rw [cdsXiGeneral_def, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, cdsGain_apply, δ, dGamma]
  have hD_bd : ∀ H p q, ‖weichselbergerDualRes FR Ωtilde σsq Q H k p q‖ ≤ 1 := fun H p q ↦
    norm_entry_le_one_of_posSemidef
      (weichselbergerDualRes_posDef FR Ωtilde hσ.le hQ_psd H k).posSemidef
      (weichselbergerDualRes_le_one FR Ωtilde hσ.le hQ_psd H k) p q
  have hint_E_entry : ∀ p q : Fin (n k), Integrable (fun H ↦
      (S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
        weichselbergerDualRes FR Ωtilde σsq Q H k) p q) μ := fun p q ↦ by
    have hcont : Continuous (fun H ↦
        (S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
          weichselbergerDualRes FR Ωtilde σsq Q H k) p q) := by
      simp only [Matrix.mul_apply, hS_dXi]
      exact continuous_finset_sum_a Finset.univ fun r _ ↦
        (continuous_finset_sum_a Finset.univ fun j _ ↦
          (continuous_const.mul (Complex.continuous_ofReal.comp (hδ_cont j))).mul
            continuous_const).mul ((continuous_apply q).comp ((continuous_apply r).comp
              (continuous_weichselbergerDualRes FR Ωtilde hσ.le hQ_psd k)))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (∑ r : Fin (n k), ∑ j : Fin (n k), ‖S p j‖ * (cΩ * (σsq⁻¹ * cF ^ 2)) * ‖S j r‖)
      (ae_of_all _ fun H ↦ ?_)
    rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hD_bd H r q) (norm_nonneg _)).trans ?_
    rw [mul_one, hS_dXi]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hδ_bd j H) (norm_nonneg _))
      (norm_nonneg _)
  let E_D : Matrix (Fin (n k)) (Fin (n k)) ℂ := Matrix.of fun p q ↦
    ∫ H, (S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
      weichselbergerDualRes FR Ωtilde σsq Q H k) p q ∂μ
  have hAD : A * DBar = 1 - E_D := by
    ext p q
    have hst := integral_one_sub_weichselbergerDualRes_apply FR Ωtilde Q hσ hQ_psd k p q
    have hsplit : ∀ H, (S * cdsXiGeneral (fun _ ↦ 1) Ω
        (weichselbergerGamma FR Ωtilde σsq Q H) k * S *
        weichselbergerDualRes FR Ωtilde σsq Q H k) p q =
        (S * ΞBar * S * weichselbergerDualRes FR Ωtilde σsq Q H k) p q +
          (S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
            weichselbergerDualRes FR Ωtilde σsq Q H k) p q := fun H ↦ by
      rw [hS_xi_add H, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_apply]
    have hint_det : Integrable (fun H ↦
        (S * ΞBar * S * weichselbergerDualRes FR Ωtilde σsq Q H k) p q) μ := by
      simp only [Matrix.mul_apply]
      exact integrable_finset_sum_a Finset.univ fun r _ ↦
        (integrable_weichselbergerDualRes_entry FR Ωtilde Q hσ.le hQ_psd k r q).const_mul _
    have hdet_int : ∫ H, (S * ΞBar * S * weichselbergerDualRes FR Ωtilde σsq Q H k) p q ∂μ =
        (S * ΞBar * S * DBar) p q := by
      simp only [Matrix.mul_apply]
      rw [integral_finset_sum_a Finset.univ fun r _ ↦
        (integrable_weichselbergerDualRes_entry FR Ωtilde Q hσ.le hQ_psd k r q).const_mul _]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [integral_const_mul]; rfl
    have hlhs_int : ∫ H, ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
        weichselbergerDualRes FR Ωtilde σsq Q H k) p q ∂μ =
        (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) p q - DBar p q := by
      simp only [Matrix.sub_apply]
      rw [integral_sub (integrable_const _)
        (integrable_weichselbergerDualRes_entry FR Ωtilde Q hσ.le hQ_psd k p q), integral_const]
      simp [DBar, μ]
    dsimp only at hst
    rw [hlhs_int, integral_congr_ae (ae_of_all _ hsplit),
      integral_add hint_det (hint_E_entry p q), hdet_int] at hst
    simp only [A, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.sub_apply, E_D,
      Matrix.of_apply]
    linear_combination -hst
  have hDBar_sub : DBar - A⁻¹ = -(A⁻¹ * E_D) := by
    have hmul : A⁻¹ * (A * DBar) = A⁻¹ * (1 - E_D) := congrArg (A⁻¹ * ·) hAD
    rw [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_pd.isUnit),
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one] at hmul
    rw [hmul]; abel
  have hψBar_eq : ψBar = (star w ⬝ᵥ (DBar *ᵥ w)).re := by
    dsimp only [ψBar]; simp_rw [weichselbergerPsi_def]
    have hquad_H : ∀ H, ((CFC.sqrt (Q k) * weichselbergerDualRes FR Ωtilde σsq Q H k *
        CFC.sqrt (Q k)) m m) =
        star w ⬝ᵥ (weichselbergerDualRes FR Ωtilde σsq Q H k *ᵥ w) := fun H ↦ by
      change (S * weichselbergerDualRes FR Ωtilde σsq Q H k * S) m m = _
      have h1 : (S * weichselbergerDualRes FR Ωtilde σsq Q H k * S) m m =
          star (Pi.single m (1 : ℂ)) ⬝ᵥ
            ((S * weichselbergerDualRes FR Ωtilde σsq Q H k * S) *ᵥ Pi.single m (1 : ℂ)) := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hst : star (Pi.single m (1 : ℂ)) ᵥ* S = star w := by
        dsimp only [w]; rw [Matrix.star_mulVec, hS_h]
      rw [hst]
    simp_rw [hquad_H]
    have hint_q : Integrable (fun H ↦
        star w ⬝ᵥ (weichselbergerDualRes FR Ωtilde σsq Q H k *ᵥ w)) μ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact integrable_finset_sum_a Finset.univ fun p _ ↦
        integrable_finset_sum_a Finset.univ fun q _ ↦
          ((integrable_weichselbergerDualRes_entry FR Ωtilde Q hσ.le hQ_psd k p q).mul_const
            _).const_mul _
    change ∫ H, Complex.reCLM _ ∂μ = Complex.reCLM _
    rw [Complex.reCLM.integral_comp_comm hint_q]; congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [integral_finset_sum_a Finset.univ fun p _ ↦
      integrable_finset_sum_a Finset.univ fun q _ ↦
        ((integrable_weichselbergerDualRes_entry FR Ωtilde Q hσ.le hQ_psd k p q).mul_const
          _).const_mul _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finset_sum_a Finset.univ fun q _ ↦
      ((integrable_weichselbergerDualRes_entry FR Ωtilde Q hσ.le hQ_psd k p q).mul_const
        _).const_mul _]
    refine Finset.sum_congr rfl fun q _ ↦ by
      rw [integral_const_mul, integral_mul_const]; rfl
  have hψGen_eq : cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m = (star w ⬝ᵥ (A⁻¹ *ᵥ w)).re := by
    rw [cdsPsiGeneral_def]
    have hcol : (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ).col m = Pi.single m (1 : ℂ) := by
      ext r; simp [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hcol]
  have hquad_err : star w ⬝ᵥ ((DBar - A⁻¹) *ᵥ w) =
      -∫ H, star w ⬝ᵥ ((A⁻¹ * S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
        weichselbergerDualRes FR Ωtilde σsq Q H k) *ᵥ w) ∂μ := by
    rw [hDBar_sub, Matrix.neg_mulVec, dotProduct_neg]; congr 1
    have hassoc : ∀ H, A⁻¹ * S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
        weichselbergerDualRes FR Ωtilde σsq Q H k =
        A⁻¹ * (S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
          weichselbergerDualRes FR Ωtilde σsq Q H k) := fun _ ↦ by
      simp only [Matrix.mul_assoc]
    simp_rw [hassoc]
    have hexp_lhs : star w ⬝ᵥ ((A⁻¹ * E_D) *ᵥ w) =
        ∑ a : Fin (n k), ∑ b : Fin (n k), ∑ c : Fin (n k),
          star (w a) * ((A⁻¹ a c * E_D c b) * w b) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
        Pi.star_apply]
    have hexp_rhs : ∀ H, star w ⬝ᵥ ((A⁻¹ * (S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
          weichselbergerDualRes FR Ωtilde σsq Q H k)) *ᵥ w) =
        ∑ a : Fin (n k), ∑ b : Fin (n k), ∑ c : Fin (n k),
          star (w a) * ((A⁻¹ a c * (S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
            weichselbergerDualRes FR Ωtilde σsq Q H k) c b) * w b) := fun H ↦ by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [hexp_lhs]; simp_rw [hexp_rhs]
    have hint_t : ∀ (a b c : Fin (n k)), Integrable (fun H ↦
        star (w a) * ((A⁻¹ a c *
          (S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
            weichselbergerDualRes FR Ωtilde σsq Q H k) c b) * w b)) μ :=
      fun a b c ↦ (((hint_E_entry c b).const_mul _).mul_const _).const_mul _
    rw [integral_finset_sum_a Finset.univ fun a _ ↦
        integrable_finset_sum_a Finset.univ fun b _ ↦
          integrable_finset_sum_a Finset.univ fun c _ ↦ hint_t a b c]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finset_sum_a Finset.univ fun b _ ↦
        integrable_finset_sum_a Finset.univ fun c _ ↦ hint_t a b c]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finset_sum_a Finset.univ fun c _ ↦ hint_t a b c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_const_mul, integral_mul_const, integral_const_mul]; rfl
  rw [hψBar_eq, hψGen_eq, show (star w ⬝ᵥ (DBar *ᵥ w)).re - (star w ⬝ᵥ (A⁻¹ *ᵥ w)).re =
      (star w ⬝ᵥ ((DBar - A⁻¹) *ᵥ w)).re by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hquad_err, norm_neg]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hSA_sum : ∑ j : Fin (n k), ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2 ≤ cQ * (star w ⬝ᵥ w).re := by
    rw [← star_dotProduct_self_re_eq_sum_norm_sq,
      show star ((S * A⁻¹) *ᵥ w) ⬝ᵥ ((S * A⁻¹) *ᵥ w) =
        star (A⁻¹ *ᵥ w) ⬝ᵥ (Q k *ᵥ (A⁻¹ *ᵥ w)) by
      rw [← Matrix.mulVec_mulVec w S A⁻¹, Matrix.star_mulVec (M := S) (v := A⁻¹ *ᵥ w),
        ← Matrix.dotProduct_mulVec, hS_h, Matrix.mulVec_mulVec (A⁻¹ *ᵥ w) S S, hS_sq]]
    have h1 := re_dotProduct_le_of_posSemidef_sub (hQ_le k) (A⁻¹ *ᵥ w)
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hcQ)
    rw [show star (A⁻¹ *ᵥ w) ⬝ᵥ (A⁻¹ *ᵥ w) = star w ⬝ᵥ ((A⁻¹ * A⁻¹) *ᵥ w) by
      rw [Matrix.star_mulVec (M := A⁻¹) (v := w), ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hA_pd.inv.isHermitian.eq]]
    exact (re_dotProduct_le_of_posSemidef_sub
      (posSemidef_mul_self_le_self_of_le_one hAinv_psd hAinv_le1) w).trans
      (by simpa only [Matrix.one_mulVec] using re_dotProduct_le_of_posSemidef_sub hAinv_le1 w)
  have hSD_sum : ∀ H, ∑ j : Fin (n k),
      ‖((S * weichselbergerDualRes FR Ωtilde σsq Q H k) *ᵥ w) j‖ ^ 2 ≤
        cQ * (star w ⬝ᵥ w).re := fun H ↦ by
    set D := weichselbergerDualRes FR Ωtilde σsq Q H k
    have hD_psd := (weichselbergerDualRes_posDef FR Ωtilde hσ.le hQ_psd H k).posSemidef
    have hD_le1 := weichselbergerDualRes_le_one FR Ωtilde hσ.le hQ_psd H k
    rw [← star_dotProduct_self_re_eq_sum_norm_sq,
      show star ((S * D) *ᵥ w) ⬝ᵥ ((S * D) *ᵥ w) = star (D *ᵥ w) ⬝ᵥ (Q k *ᵥ (D *ᵥ w)) by
      rw [← Matrix.mulVec_mulVec w S D, Matrix.star_mulVec (M := S) (v := D *ᵥ w),
        ← Matrix.dotProduct_mulVec, hS_h, Matrix.mulVec_mulVec (D *ᵥ w) S S, hS_sq]]
    have h1 := re_dotProduct_le_of_posSemidef_sub (hQ_le k) (D *ᵥ w)
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hcQ)
    rw [show star (D *ᵥ w) ⬝ᵥ (D *ᵥ w) = star w ⬝ᵥ ((D * D) *ᵥ w) by
      rw [Matrix.star_mulVec (M := D) (v := w), ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hD_psd.isHermitian.eq]]
    exact (re_dotProduct_le_of_posSemidef_sub (posSemidef_mul_self_le_self_of_le_one hD_psd hD_le1)
      w).trans (by simpa only [Matrix.one_mulVec] using re_dotProduct_le_of_posSemidef_sub hD_le1 w)
  have hpt : ∀ H, ‖star w ⬝ᵥ ((A⁻¹ * S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
      weichselbergerDualRes FR Ωtilde σsq Q H k) *ᵥ w)‖ ≤
      Real.sqrt (cQ * (star w ⬝ᵥ w).re) *
        Real.sqrt (∑ j : Fin (n k), (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2) := fun H ↦ by
    set D := weichselbergerDualRes FR Ωtilde σsq Q H k
    have hexp : star w ⬝ᵥ ((A⁻¹ * S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S * D) *ᵥ w) =
        ∑ j : Fin (n k), (δ j H : ℂ) * star (((S * A⁻¹) *ᵥ w) j) * (((S * D) *ᵥ w) j) := by
      have h1 : star w ⬝ᵥ ((A⁻¹ * S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S * D) *ᵥ w) =
          star ((S * A⁻¹) *ᵥ w) ⬝ᵥ
            (cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k *ᵥ ((S * D) *ᵥ w)) := by
        have hst : star w ᵥ* (A⁻¹ * S) = star ((S * A⁻¹) *ᵥ w) := by
          rw [Matrix.star_mulVec (M := S * A⁻¹) (v := w), Matrix.conjTranspose_mul, hS_h,
            hA_pd.inv.isHermitian.eq]
        rw [show A⁻¹ * S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S * D =
            (A⁻¹ * S) * (cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * (S * D)) by
          simp only [Matrix.mul_assoc],
          ← Matrix.mulVec_mulVec w (A⁻¹ * S), Matrix.dotProduct_mulVec, hst,
          ← Matrix.mulVec_mulVec w (cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k)]
      rw [h1, cdsXiGeneral_def, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, cdsGain_apply, δ, dGamma]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp]
    have h1 : ‖∑ j : Fin (n k), (δ j H : ℂ) * star (((S * A⁻¹) *ᵥ w) j) * (((S * D) *ᵥ w) j)‖ ≤
        ∑ j : Fin (n k), (|δ j H| * ‖((S * A⁻¹) *ᵥ w) j‖) * ‖((S * D) *ᵥ w) j‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star])
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ |δ j H| * ‖((S * A⁻¹) *ᵥ w) j‖) (fun j ↦ ‖((S * D) *ᵥ w) j‖))
    simp_rw [mul_pow, sq_abs] at hsq
    have hcs : ‖∑ j : Fin (n k), (δ j H : ℂ) * star (((S * A⁻¹) *ᵥ w) j) * (((S * D) *ᵥ w) j)‖ ≤
        Real.sqrt (∑ j : Fin (n k), (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2) *
          Real.sqrt (∑ j : Fin (n k), ‖((S * D) *ᵥ w) j‖ ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    exact hcs.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hSD_sum H))
      (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  have hint_lhs_n : Integrable (fun H ↦ ‖star w ⬝ᵥ
      ((A⁻¹ * S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
        weichselbergerDualRes FR Ωtilde σsq Q H k) *ᵥ w)‖) μ := by
    have hXi_c : Continuous (fun H ↦ cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k) := by
      refine continuous_matrix fun d e ↦ ?_
      have hdiag : ∀ H, cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k d e =
          if d = e then (δ d H : ℂ) else 0 := fun H ↦ by
        simp only [cdsXiGeneral_def, Matrix.one_mul, Matrix.conjTranspose_one,
          Matrix.mul_one, Matrix.diagonal_apply, cdsGain_apply, δ, dGamma]
      simp_rw [hdiag]
      by_cases hde : d = e
      · simp only [hde, ↓reduceIte]; exact Complex.continuous_ofReal.comp (hδ_cont e)
      · simp only [hde, ↓reduceIte]; exact continuous_const
    have hM_c : Continuous (fun H ↦ A⁻¹ * S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
        weichselbergerDualRes FR Ωtilde σsq Q H k) :=
      (((continuous_const.matrix_mul hXi_c).matrix_mul continuous_const).matrix_mul
        (continuous_weichselbergerDualRes FR Ωtilde hσ.le hQ_psd k))
    have hcont : Continuous (fun H ↦ star w ⬝ᵥ
        ((A⁻¹ * S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
          weichselbergerDualRes FR Ωtilde σsq Q H k) *ᵥ w)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finset_sum_a Finset.univ fun a _ ↦
        continuous_const.mul (continuous_finset_sum_a Finset.univ fun b _ ↦
          ((continuous_apply b).comp ((continuous_apply a).comp hM_c)).mul continuous_const)
    refine Integrable.of_bound hcont.norm.aestronglyMeasurable
      (Real.sqrt (cQ * (star w ⬝ᵥ w).re) *
        Real.sqrt (∑ j : Fin (n k), (cΩ * (σsq⁻¹ * cF ^ 2)) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2))
      (ae_of_all _ fun H ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (hpt H).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (by
        rw [← sq_abs (δ j H)]; exact pow_le_pow_left₀ (abs_nonneg _) (hδ_bd j H) 2)
        (sq_nonneg _))) (Real.sqrt_nonneg _))
  have hδsq_int : ∀ j : Fin (n k), Integrable (fun H ↦ (δ j H) ^ 2) μ := fun j ↦
    Integrable.of_bound ((continuous_pow 2).comp (hδ_cont j)).aestronglyMeasurable
      ((cΩ * (σsq⁻¹ * cF ^ 2)) ^ 2) (ae_of_all _ fun H ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (δ j H)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hδ_bd j H) 2)
  have hf_int : Integrable (fun H ↦ Real.sqrt (∑ j : Fin (n k),
      (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2)) μ :=
    Integrable.of_bound
      (Real.continuous_sqrt.comp (continuous_finset_sum_a Finset.univ fun j _ ↦
        ((continuous_pow 2).comp (hδ_cont j)).mul continuous_const)).aestronglyMeasurable
      (Real.sqrt (∑ j : Fin (n k), (cΩ * (σsq⁻¹ * cF ^ 2)) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2))
      (ae_of_all _ fun H ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_
          (sq_nonneg _))
        rw [← sq_abs (δ j H)]; exact pow_le_pow_left₀ (abs_nonneg _) (hδ_bd j H) 2)
  have hsq_int : Integrable (fun H ↦ ∑ j : Fin (n k),
      (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2) μ :=
    integrable_finset_sum_a Finset.univ fun j _ ↦ (hδsq_int j).mul_const _
  set Vγ := 2 * (K : ℝ) * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * cQ / (N : ℝ)
  have hVγ_nn : 0 ≤ Vγ := by dsimp only [Vγ]; positivity
  have hδ2_le : ∀ j : Fin (n k), ∫ H, (δ j H) ^ 2 ∂μ ≤ cΩ ^ 2 * Vγ := fun j ↦ by
    have hpt2 : ∀ H, (δ j H) ^ 2 ≤ (∑ i' : Fin N, Ω k i' j) *
        ∑ i' : Fin N, Ω k i' j *
          (weichselbergerGamma FR Ωtilde σsq Q H k i' - γBar k i') ^ 2 := fun H ↦ by
      have heq : δ j H = ∑ i' : Fin N, Real.sqrt (Ω k i' j) *
          (Real.sqrt (Ω k i' j) * (weichselbergerGamma FR Ωtilde σsq Q H k i' - γBar k i')) :=
        Finset.sum_congr rfl fun i' _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hΩ_nn k i' j)]
      rw [heq]
      refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i' : Fin N ↦ Real.sqrt (Ω k i' j))
        (fun i' : Fin N ↦ Real.sqrt (Ω k i' j) *
          (weichselbergerGamma FR Ωtilde σsq Q H k i' - γBar k i'))).trans_eq ?_
      congr 1
      · exact Finset.sum_congr rfl fun i' _ ↦ Real.sq_sqrt (hΩ_nn k i' j)
      · exact Finset.sum_congr rfl fun i' _ ↦ by rw [mul_pow, Real.sq_sqrt (hΩ_nn k i' j)]
    have hvar_int : ∀ i' : Fin N, Integrable (fun H ↦ Ω k i' j *
        (weichselbergerGamma FR Ωtilde σsq Q H k i' - γBar k i') ^ 2) μ := fun i' ↦
      Integrable.const_mul (Integrable.of_bound
        ((continuous_pow 2).comp ((continuous_weichselbergerGamma FR Ωtilde hσ.le hQ_psd k i').sub
          continuous_const)).aestronglyMeasurable ((σsq⁻¹ * cF ^ 2) ^ 2)
        (ae_of_all _ fun H ↦ by
          dsimp only [Function.comp_apply, Pi.sub_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hγ_bd k i' H) 2)) _
    have hω_sum : ∑ i' : Fin N, Ω k i' j ≤ cΩ := by
      calc ∑ i' : Fin N, Ω k i' j
          ≤ ∑ _i' : Fin N, cΩ / (N : ℝ) := Finset.sum_le_sum fun i' _ ↦
            (le_div_iff₀' hN_posR).2 (hΩ_le k i' j)
        _ = (N : ℝ) * (cΩ / (N : ℝ)) := by simp [nsmul_eq_mul]
        _ = cΩ := by field_simp [hN_posR.ne']
    calc ∫ H, (δ j H) ^ 2 ∂μ
        ≤ ∫ H, (∑ i' : Fin N, Ω k i' j) * ∑ i' : Fin N, Ω k i' j *
            (weichselbergerGamma FR Ωtilde σsq Q H k i' - γBar k i') ^ 2 ∂μ :=
          integral_mono (hδsq_int j) ((integrable_finset_sum_a Finset.univ fun i' _ ↦
            hvar_int i').const_mul _) hpt2
      _ = (∑ i' : Fin N, Ω k i' j) * ∑ i' : Fin N, Ω k i' j *
            ProbabilityTheory.variance (fun H ↦ weichselbergerGamma FR Ωtilde σsq Q H k i') μ := by
          rw [integral_const_mul, integral_finset_sum_a Finset.univ fun i' _ ↦ hvar_int i']
          congr 1; refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [integral_const_mul, ProbabilityTheory.variance_eq_integral
            (continuous_weichselbergerGamma FR Ωtilde hσ.le hQ_psd k i').aemeasurable]
      _ ≤ (∑ i' : Fin N, Ω k i' j) * ((∑ i' : Fin N, Ω k i' j) * Vγ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i' _ ↦ hΩ_nn k i' j)
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i' _ ↦ mul_le_mul_of_nonneg_left
            (variance_weichselbergerGamma_le FR Ωtilde Q hσ hN_pos hcF hFR_le hcΩ hΩ_le hcQ
              hQ_psd hQ_le k i') (hΩ_nn k i' j)
      _ ≤ cΩ * (cΩ * Vγ) := mul_le_mul hω_sum (mul_le_mul_of_nonneg_right hω_sum hVγ_nn)
          (mul_nonneg (Finset.sum_nonneg fun i' _ ↦ hΩ_nn k i' j) hVγ_nn) hcΩ
      _ = cΩ ^ 2 * Vγ := by ring
  have hint_sum_le : ∫ H, ∑ j : Fin (n k), (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2 ∂μ ≤
      cΩ ^ 2 * Vγ * (cQ * (star w ⬝ᵥ w).re) := by
    rw [integral_finset_sum_a Finset.univ fun j _ ↦ (hδsq_int j).mul_const _]
    calc ∑ j : Fin (n k), ∫ H, (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2 ∂μ
        = ∑ j : Fin (n k), (∫ H, (δ j H) ^ 2 ∂μ) * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
      _ ≤ ∑ j : Fin (n k), (cΩ ^ 2 * Vγ) * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hδ2_le j) (sq_nonneg _)
      _ = cΩ ^ 2 * Vγ * ∑ j : Fin (n k), ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ cΩ ^ 2 * Vγ * (cQ * (star w ⬝ᵥ w).re) :=
          mul_le_mul_of_nonneg_left hSA_sum (mul_nonneg (sq_nonneg cΩ) hVγ_nn)
  have hjens : ∫ H, Real.sqrt (∑ j : Fin (n k), (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2) ∂μ ≤
      Real.sqrt (∫ H, ∑ j : Fin (n k), (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2 ∂μ) := by
    have hsq_eq :
        (fun H ↦ (Real.sqrt (∑ j : Fin (n k), (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2)) ^ 2) =
        fun H ↦ ∑ j : Fin (n k), (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2 :=
      funext fun H ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have h := integral_le_sqrt_integral_sq hf_int (hsq_eq.symm ▸ hsq_int)
    rwa [hsq_eq] at h
  calc ∫ H, ‖star w ⬝ᵥ ((A⁻¹ * S * cdsXiGeneral (fun _ ↦ 1) Ω (dGamma H) k * S *
          weichselbergerDualRes FR Ωtilde σsq Q H k) *ᵥ w)‖ ∂μ
      ≤ ∫ H, Real.sqrt (cQ * (star w ⬝ᵥ w).re) *
          Real.sqrt (∑ j : Fin (n k), (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2) ∂μ :=
        integral_mono hint_lhs_n (hf_int.const_mul _) hpt
    _ = Real.sqrt (cQ * (star w ⬝ᵥ w).re) *
          ∫ H, Real.sqrt (∑ j : Fin (n k), (δ j H) ^ 2 * ‖((S * A⁻¹) *ᵥ w) j‖ ^ 2) ∂μ :=
        integral_const_mul _ _
    _ ≤ Real.sqrt (cQ * (star w ⬝ᵥ w).re) *
          Real.sqrt (cΩ ^ 2 * Vγ * (cQ * (star w ⬝ᵥ w).re)) :=
        mul_le_mul_of_nonneg_left (hjens.trans (Real.sqrt_le_sqrt hint_sum_le)) (Real.sqrt_nonneg _)
    _ = cQ * cΩ * Real.sqrt Vγ * (Q k m m).re := by
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg cΩ) hVγ_nn) (cQ * (star w ⬝ᵥ w).re),
          Real.sqrt_mul (sq_nonneg cΩ) Vγ, Real.sqrt_sq hcΩ, ← hw_norm]
        have hnn : 0 ≤ cQ * (star w ⬝ᵥ w).re := mul_nonneg hcQ (star_dotProduct_self_re_nonneg w)
        calc Real.sqrt (cQ * (star w ⬝ᵥ w).re) *
              (cΩ * Real.sqrt Vγ * Real.sqrt (cQ * (star w ⬝ᵥ w).re))
            = cΩ * Real.sqrt Vγ *
                (Real.sqrt (cQ * (star w ⬝ᵥ w).re) * Real.sqrt (cQ * (star w ⬝ᵥ w).re)) := by ring
          _ = cΩ * Real.sqrt Vγ * (cQ * (star w ⬝ᵥ w).re) := by rw [Real.mul_self_sqrt hnn]
          _ = cQ * cΩ * Real.sqrt Vγ * (star w ⬝ᵥ w).re := by ring


end PaperLib.InformationTheory

end
