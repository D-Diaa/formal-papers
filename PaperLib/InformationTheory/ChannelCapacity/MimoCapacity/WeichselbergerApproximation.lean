module

public import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.CdsStability
public import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerResolvent

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerConcentration
import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerSteinApprox
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosDef

/-!
# Quantitative $O(N^{-1/2})$ Fixed-Point and Derivative Approximation for Weichselberger MIMO
Channels

Combining the quantitative receive-side and dual-side Stein approximation bounds
(`WeichselbergerSteinApprox`) with Thompson multiplicative fixed-point contraction (`CdsStability`)
and Gaussian Poincaré concentration (`WeichselbergerConcentration`), this module proves
$O(N^{-1/2})$ convergence of `𝔼[γ(H)]` and `𝔼[ψ(H)]` to the Couillet–Debbah–Silverstein (CDS) fixed
point `(γ*, ψ*)`, together with a uniform $O(N^{-1/2})$ bound on the `s`-parameter derivative
discrepancy along `s ↦ (s : ℂ) • Q k` for `s ∈ (0, 1]`. All results are proved under standard Lean
axioms.

## Main results

* `PaperLib.InformationTheory.weichselberger_mean_fixedPoint_approx`: $O(N^{-1/2})$ convergence of
  `𝔼[γ(H)]` and `𝔼[ψ(H)]` to `cdsGammaFixedPoint` and `cdsPsiFixedPoint`
  (`\label{thm:mimo-weichselberger-fp-approx}`).
* `PaperLib.InformationTheory.abs_weichselberger_deriv_discrepancy_le`: uniform $O(N^{-1/2})$ bound
  on the
  per-antenna `s`-derivative discrepancy along `s ∈ (0, 1]`
  (`\label{thm:mimo-weichselberger-deriv-discrepancy}`).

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

/-! ### 4. Thompson fixed-point approximation and uniform `s`-derivative discrepancy bound -/

private lemma cdsPsiFixedPoint_le_diag_re
    {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ_nn : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ_psd : ∀ k, (Q k).PosSemidef)
    (k : Fin K) (m : Fin (n k)) :
    cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Q k m ≤ (Q k m m).re := by
  rw [cdsPsiFixedPoint_def, cdsPsiGeneral_def]
  set S := CFC.sqrt (Q k)
  have hS_sq : S * S = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ_psd k).nonneg
  have hS_h : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
  set w := S *ᵥ (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ).col m
  have hle1 := posSemidef_one_sub_one_add_inv (by
    simpa only [hS_h] using (cdsXiGeneral_posSemidef (fun _ ↦ 1) hΩ_nn
      (cdsGammaFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q) k).mul_mul_conjTranspose_same S)
  have h1 : (star w ⬝ᵥ ((1 + S * cdsXiGeneral (fun _ ↦ 1) Ω
      (cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q) k * S)⁻¹ *ᵥ w)).re ≤ (star w ⬝ᵥ w).re := by
    simpa only [Matrix.one_mulVec] using re_dotProduct_le_of_posSemidef_sub hle1 w
  have hw : (star w ⬝ᵥ w).re = (Q k m m).re := by
    have hcol : (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ).col m = Pi.single m (1 : ℂ) := by
      ext r; simp [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [show star w ⬝ᵥ w = star (Pi.single m (1 : ℂ)) ⬝ᵥ (Q k *ᵥ Pi.single m (1 : ℂ)) by
      dsimp only [w]; rw [hcol, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hS_h, hS_sq]]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  linarith

private lemma weichselberger_abs_bounds_of_mul_bds
    {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ_nn : ∀ k i m, 0 ≤ Ω k i m)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {σsq cF M_A ε₁ ε₂ αInf : ℝ} (hσ : 0 < σsq) (hMA_nn : 0 ≤ M_A)
    (hε1_nn : 0 ≤ ε₁) (hε2_nn : 0 ≤ ε₂)
    (hQ_psd : ∀ k, (Q k).PosSemidef)
    (γBar : Fin K → Fin N → ℝ) (ψBar : ∀ k, Fin (n k) → ℝ)
    (hγBar_nn : ∀ k i, 0 ≤ γBar k i)
    (hγStar_le_cF : ∀ k i, cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q k i ≤ σsq⁻¹ * cF ^ 2)
    (hψ_vs_gen : ∀ k m,
      |ψBar k m - cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m| ≤
        ε₂ * cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m)
    (hαInf_ge : 1 ≤ αInf) (hαInf_le2 : αInf ≤ 2)
    (hαInf_sub : αInf - 1 ≤ 8 * (1 + M_A) * (ε₁ + ε₂))
    (hmul_bds : ∀ p : Fin K × Fin N,
      αInf⁻¹ * cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q p.1 p.2 ≤ γBar p.1 p.2 ∧
        γBar p.1 p.2 ≤ αInf * cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q p.1 p.2) :
    (∀ (k : Fin K) (i : Fin N),
      |γBar k i - cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q k i| ≤
        8 * (1 + M_A) * (ε₁ + ε₂) * (σsq⁻¹ * cF ^ 2)) ∧
    (∀ (k : Fin K) (m : Fin (n k)),
      |ψBar k m - cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Q k m| ≤
        (8 * (1 + M_A) * (ε₁ + ε₂) + 2 * ε₂) * (Q k m m).re) := by
  let γStar : Fin K → Fin N → ℝ := cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q
  let ψStar : ∀ k, Fin (n k) → ℝ := cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Q
  have habs_of_mul {α x y : ℝ} (hα : 1 ≤ α) (hx : 0 ≤ x)
      (hlo : α⁻¹ * x ≤ y) (hhi : y ≤ α * x) : |y - x| ≤ (α - 1) * x := by
    have h1 : 1 - α⁻¹ ≤ α - 1 := by
      have hαp : 0 < α := lt_of_lt_of_le zero_lt_one hα
      have heq : (α - 1) - (1 - α⁻¹) = (α - 1) ^ 2 / α := by field_simp [hαp.ne']
      linarith [div_nonneg (sq_nonneg (α - 1)) hαp.le]
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨fun k i ↦ ?_, fun k m ↦ ?_⟩
  · have h := habs_of_mul hαInf_ge (cdsGammaFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q k i)
      (hmul_bds (k, i)).1 (hmul_bds (k, i)).2
    exact h.trans (mul_le_mul hαInf_sub (hγStar_le_cF k i)
      (cdsGammaFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q k i) (by positivity))
  · have hψ_tri : |ψBar k m - ψStar k m| ≤
        |ψBar k m - cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m| +
          |cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m - ψStar k m| := by
      simpa only [sub_add_sub_cancel] using abs_add_le
        (ψBar k m - cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m)
        (cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m - ψStar k m)
    have hgen_mul : αInf⁻¹ * ψStar k m ≤ cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m ∧
        cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m ≤ αInf * ψStar k m := by
      by_cases hα1 : αInf = 1
      · have hγeq : γBar = γStar := funext fun k' ↦ funext fun i' ↦ by
          have hb : αInf⁻¹ * γStar k' i' ≤ γBar k' i' ∧ γBar k' i' ≤ αInf * γStar k' i' :=
            hmul_bds (k', i')
          rw [hα1, inv_one, one_mul] at hb
          exact le_antisymm hb.2 hb.1
        rw [hα1, inv_one, one_mul, hγeq]
        exact ⟨le_rfl, le_rfl⟩
      · have hα_gt : 1 < αInf := lt_of_le_of_ne hαInf_ge (Ne.symm hα1)
        refine ⟨?_, ?_⟩
        · calc αInf⁻¹ * ψStar k m
              ≤ cdsPsiGeneral (fun _ ↦ 1) Ω Q (fun k' i' ↦ αInf * γStar k' i') k m :=
                cdsPsiGeneral_scalable_lower (fun _ ↦ 1) hΩ_nn Q
                  (cdsGammaFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q) hα_gt k m
            _ ≤ cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m :=
                cdsPsiGeneral_antitone (fun _ ↦ 1) hΩ_nn Q hγBar_nn
                  (fun k' i' ↦ (hmul_bds (k', i')).2) k m
        · have h1 : αInf⁻¹ * cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m ≤ ψStar k m :=
            (cdsPsiGeneral_scalable_lower (fun _ ↦ 1) hΩ_nn Q hγBar_nn hα_gt k m).trans
              (cdsPsiGeneral_antitone (fun _ ↦ 1) hΩ_nn Q
                (cdsGammaFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q) (fun k' i' ↦ by
                  have hm := mul_le_mul_of_nonneg_left (hmul_bds (k', i')).1
                    (lt_of_lt_of_le zero_lt_one hαInf_ge).le
                  rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at hm) k m)
          have hm := mul_le_mul_of_nonneg_left h1 (lt_of_lt_of_le zero_lt_one hαInf_ge).le
          rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at hm
    have hterm2 := habs_of_mul hαInf_ge (cdsPsiFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q k m)
      hgen_mul.1 hgen_mul.2
    have hterm1 : |ψBar k m - cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m| ≤
        (2 * ε₂) * ψStar k m :=
      (hψ_vs_gen k m).trans ((mul_le_mul_of_nonneg_left hgen_mul.2 hε2_nn).trans (by
        have hnn : 0 ≤ ψStar k m := cdsPsiFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q k m
        nlinarith [mul_nonneg hε2_nn hnn]))
    have hsum : |ψBar k m - ψStar k m| ≤ ((αInf - 1) + 2 * ε₂) * ψStar k m := by linarith
    exact hsum.trans (mul_le_mul (by linarith)
      (cdsPsiFixedPoint_le_diag_re FR hΩ_nn hσ hQ_psd k m)
      (cdsPsiFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q k m) (by positivity))

private lemma weichselberger_mean_fixedPoint_of_mul_approx
    {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ_nn : ∀ k i m, 0 ≤ Ω k i m)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (hN_pos : 1 ≤ N)
    {cDim : ℝ} (hcDim : 0 ≤ cDim) (hn_le : ∀ k, (n k : ℝ) ≤ cDim * (N : ℝ))
    {cF : ℝ} (hcF : 0 ≤ cF)
    (hFR_le : ∀ k, (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (FR k)ᴴ * FR k).PosSemidef)
    {cΩ : ℝ} (hcΩ : 0 ≤ cΩ) (hΩ_le : ∀ k i m, (N : ℝ) * Ω k i m ≤ cΩ)
    {cQ : ℝ} (hcQ : 0 ≤ cQ) (hQ_psd : ∀ k, (Q k).PosSemidef)
    (hQ_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef)
    {M_R M_A ε₁ ε₂ : ℝ} (hMR_eq : M_R = σsq⁻¹ * (K : ℝ) * cDim * cΩ * cQ * cF ^ 2)
    (hMA_eq : M_A = cQ * cΩ * σsq⁻¹ * cF ^ 2)
    (hε1_nn : 0 ≤ ε₁) (hε2_nn : 0 ≤ ε₂)
    (h4ε : 4 * (ε₁ + ε₂) ≤ min (1 / 2) ((2 * (1 + M_A))⁻¹))
    (γBar : Fin K → Fin N → ℝ) (ψBar : ∀ k, Fin (n k) → ℝ)
    (hγBar_nn : ∀ k i, 0 ≤ γBar k i)
    (hγBar_le_cF : ∀ k i, γBar k i ≤ σsq⁻¹ * cF ^ 2)
    (hγBar_le_col : ∀ k i, γBar k i ≤ σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re)
    (hψBar_nn : ∀ k m, 0 ≤ ψBar k m)
    (hP_low : ∀ k i, σsq⁻¹ * (1 + M_R)⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re ≤
      σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ
        (((1 : Matrix (Fin L) (Fin L) ℂ) + cdsRMat FR Ω σsq ψBar)⁻¹ *ᵥ (FR k).col i)).re)
    (hγ_vs_P : ∀ k i,
      let q := σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ
        (((1 : Matrix (Fin L) (Fin L) ℂ) + cdsRMat FR Ω σsq ψBar)⁻¹ *ᵥ (FR k).col i)).re
      (1 + 2 * ε₁)⁻¹ * q ≤ γBar k i ∧ γBar k i ≤ (1 + 2 * ε₁) * q)
    (hψ_vs_gen : ∀ k m,
      |ψBar k m - cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m| ≤
        ε₂ * cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m) :
    (∀ (k : Fin K) (i : Fin N),
      |γBar k i - cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q k i| ≤
        8 * (1 + M_A) * (ε₁ + ε₂) * (σsq⁻¹ * cF ^ 2)) ∧
    (∀ (k : Fin K) (m : Fin (n k)),
      |ψBar k m - cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Q k m| ≤
        (8 * (1 + M_A) * (ε₁ + ε₂) + 2 * ε₂) * (Q k m m).re) := by
  have hMR_nn : 0 ≤ M_R := by rw [hMR_eq]; positivity
  have hMA_nn : 0 ≤ M_A := by rw [hMA_eq]; positivity
  have hε1_le : ε₁ ≤ 1 / 2 := by linarith [h4ε.trans (min_le_left _ _)]
  have hε2_le : ε₂ ≤ 1 / 2 := by linarith [h4ε.trans (min_le_left _ _)]
  let ρ₁ : ℝ := 1 + 2 * ε₁
  let ρ₂ : ℝ := 1 + 2 * ε₂
  let ρ : ℝ := ρ₁ * ρ₂
  have hρ1_ge : 1 ≤ ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ2_ge : 1 ≤ ρ₂ := by dsimp only [ρ₂]; linarith
  have hρ_ge : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le hρ1_ge hρ2_ge
  have hρ1_pos : 0 < ρ₁ := zero_lt_one.trans_le hρ1_ge
  have hρ2_pos : 0 < ρ₂ := zero_lt_one.trans_le hρ2_ge
  have hinv_sub (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) : (1 + 2 * ε)⁻¹ ≤ 1 - ε := by
    rw [inv_le_iff_one_le_mul₀' (by linarith)]
    nlinarith [mul_nonneg h0 (show 0 ≤ 1 - 2 * ε by linarith)]
  have hψ_mul : ∀ k m, ρ₂⁻¹ * cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m ≤ ψBar k m ∧
      ψBar k m ≤ ρ₂ * cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m := fun k m ↦ by
    have hnn := cdsPsiGeneral_nonneg (fun _ ↦ 1) hΩ_nn Q hγBar_nn k m
    have habs := hψ_vs_gen k m; rw [abs_le] at habs
    have hlo : ρ₂⁻¹ * cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m ≤
        (1 - ε₂) * cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m :=
      mul_le_mul_of_nonneg_right (hinv_sub ε₂ hε2_nn hε2_le) hnn
    constructor <;> dsimp only [ρ₂] at * <;> nlinarith
  have hP_vs_T : ∀ k i,
      let q := σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ
        (((1 : Matrix (Fin L) (Fin L) ℂ) + cdsRMat FR Ω σsq ψBar)⁻¹ *ᵥ (FR k).col i)).re
      ρ₂⁻¹ * cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γBar k i ≤ q ∧
        q ≤ ρ₂ * cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γBar k i := fun k i ↦ by
    intro q
    have hR1 : (cdsRMat FR Ω σsq ψBar -
        ((ρ₂⁻¹ : ℝ) : ℂ) • cdsRMat FR Ω σsq (cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar)).PosSemidef := by
      rw [← cdsRMat_smul]
      exact cdsRMat_sub_posSemidef FR hΩ_nn hσ.le fun k' m' ↦ (hψ_mul k' m').1
    have hR2 : (cdsRMat FR Ω σsq (cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar) -
        ((ρ₂⁻¹ : ℝ) : ℂ) • cdsRMat FR Ω σsq ψBar).PosSemidef := by
      rw [← cdsRMat_smul]
      exact cdsRMat_sub_posSemidef FR hΩ_nn hσ.le fun k' m' ↦ by
        have h := mul_le_mul_of_nonneg_left (hψ_mul k' m').2 (inv_nonneg.2 hρ2_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hρ2_pos.ne', one_mul] at h
    have hup := quad_inv_le_scale_a
      (cdsRMat_posSemidef FR hΩ_nn hσ.le (cdsPsiGeneral_nonneg (fun _ ↦ 1) hΩ_nn Q hγBar_nn))
      hρ2_ge hR1 ((FR k).col i)
    have hlo := quad_inv_le_scale_a (cdsRMat_posSemidef FR hΩ_nn hσ.le hψBar_nn) hρ2_ge hR2
      ((FR k).col i)
    rw [cdsGammaStep_def, cdsPsiMat_def]
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left hlo (inv_nonneg.2 hσ.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hρ2_pos.le)
      have hcancel : ρ₂⁻¹ * (σsq⁻¹ * (ρ₂ * (star ((FR k).col i) ⬝ᵥ
          ((1 + cdsRMat FR Ω σsq ψBar)⁻¹ *ᵥ (FR k).col i)).re)) = q := by
        dsimp only [q]; field_simp [hρ2_pos.ne']
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hup (inv_nonneg.2 hσ.le); dsimp only [q]; linarith
  have happrox : ∀ p : Fin K × Fin N,
      ρ⁻¹ * cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γBar p.1 p.2 ≤ γBar p.1 p.2 ∧
        γBar p.1 p.2 ≤ ρ * cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γBar p.1 p.2 := fun ⟨k, i⟩ ↦ by
    have h1 := hγ_vs_P k i; have h2 := hP_vs_T k i
    refine ⟨?_, ?_⟩
    · rw [show ρ⁻¹ = ρ₁⁻¹ * ρ₂⁻¹ by dsimp only [ρ]; rw [mul_inv]]
      calc ρ₁⁻¹ * ρ₂⁻¹ * cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γBar k i
          = ρ₁⁻¹ * (ρ₂⁻¹ * cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γBar k i) := by ring
        _ ≤ ρ₁⁻¹ * _ := mul_le_mul_of_nonneg_left h2.1 (inv_nonneg.2 hρ1_pos.le)
        _ ≤ γBar k i := h1.1
    · calc γBar k i ≤ ρ₁ * _ := h1.2
        _ ≤ ρ₁ * (ρ₂ * cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γBar k i) :=
            mul_le_mul_of_nonneg_left h2.2 hρ1_pos.le
        _ = ρ * cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γBar k i := by dsimp only [ρ]; ring
  let θ : ℝ := M_A / (1 + M_A)
  have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ_lt : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hρ_sub : ρ - 1 ≤ 4 * (ε₁ + ε₂) := by dsimp only [ρ, ρ₁, ρ₂]; nlinarith
  have h1mθ : 1 - θ = (1 + M_A)⁻¹ := by
    dsimp only [θ]; field_simp [show 1 + M_A ≠ 0 by linarith]; ring
  have h1mρθ : (2 * (1 + M_A))⁻¹ ≤ 1 - ρ * θ := by
    have hle : ρ - 1 ≤ (2 * (1 + M_A))⁻¹ := hρ_sub.trans (h4ε.trans (min_le_right _ _))
    have h1 : ρ * θ = θ + (ρ - 1) * θ := by ring
    have h2 : (ρ - 1) * θ ≤ (ρ - 1) * 1 := mul_le_mul_of_nonneg_left hθ_lt.le (sub_nonneg.2 hρ_ge)
    have h3 : (2 * (1 + M_A))⁻¹ = (1 + M_A)⁻¹ / 2 := by
      field_simp [show 1 + M_A ≠ 0 by linarith]
    linarith
  have hρθ : ρ * θ < 1 := by
    have hpos : (0 : ℝ) < (2 * (1 + M_A))⁻¹ := inv_pos.2 (by linarith)
    linarith
  let γStar : Fin K → Fin N → ℝ := cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q
  let ψStar : ∀ k, Fin (n k) → ℝ := cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Q
  have hψStar_le : ∀ k m, ψStar k m ≤ cQ := fun k m ↦ by
    have h1 := cdsPsiFixedPoint_le_diag_re FR hΩ_nn hσ hQ_psd k m
    have hdiag := (Complex.nonneg_iff.mp ((hQ_le k).diag_nonneg (i := m))).1
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.sub_re, Complex.ofReal_re] at hdiag
    linarith
  have hγStar_bds := cdsGammaFixedPoint_bounds FR hΩ_nn hσ hMR_nn (by
    rw [hMR_eq]
    exact cdsRMat_le_smul_one FR hΩ_nn hσ hN_pos hcDim hn_le hcF hFR_le hcΩ hΩ_le hcQ
      (cdsPsiFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q) hψStar_le)
  have hγStar_le_cF : ∀ k i, γStar k i ≤ σsq⁻¹ * cF ^ 2 := fun k i ↦
    (hγStar_bds k i).2.trans (mul_le_mul_of_nonneg_left (by
      have hcol : (star ((FR k).col i) ⬝ᵥ (FR k).col i).re = (((FR k)ᴴ * FR k) i i).re := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct]
      have hdiag := (Complex.nonneg_iff.mp ((hFR_le k).diag_nonneg (i := i))).1
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Complex.sub_re, Complex.ofReal_re] at hdiag; linarith) (inv_nonneg.2 hσ.le))
  let T : (Fin K × Fin N → ℝ) → (Fin K × Fin N → ℝ) :=
    fun x p ↦ cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q (fun k i ↦ x (k, i)) p.1 p.2
  have hfp : T (fun p ↦ γStar p.1 p.2) = fun p ↦ γStar p.1 p.2 := by
    funext ⟨k, i⟩; dsimp only [T, γStar]
    rw [cdsGammaStep_def, ← cdsPsiFixedPoint_def, ← cdsGammaFixedPoint_eq FR (fun _ ↦ 1) hΩ_nn hσ Q]
  have h1MR_ge1 : 1 ≤ 1 + M_R := le_add_of_nonneg_right hMR_nn
  have h1MR_pos : 0 < 1 + M_R := zero_lt_one.trans_le h1MR_ge1
  have hinit : 1 ≤ ρ₁ * (1 + M_R) ∧ ∀ p : Fin K × Fin N,
      γBar p.1 p.2 ≤ ρ₁ * (1 + M_R) * γStar p.1 p.2 ∧
        γStar p.1 p.2 ≤ ρ₁ * (1 + M_R) * γBar p.1 p.2 := by
    refine ⟨one_le_mul_of_one_le_of_one_le hρ1_ge h1MR_ge1, fun ⟨k, i⟩ ↦ ⟨?_, ?_⟩⟩
    · have h1 := hγBar_le_col k i
      have h2 := (hγStar_bds k i).1
      have h3 : σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re ≤ (1 + M_R) * γStar k i := by
        have hm := mul_le_mul_of_nonneg_left h2 h1MR_pos.le
        have hc : (1 + M_R) * (σsq⁻¹ * (1 + M_R)⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re) =
            σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re := by
          field_simp [h1MR_pos.ne']
        exact hc ▸ hm
      have hnn : 0 ≤ (1 + M_R) * γStar k i :=
        mul_nonneg h1MR_pos.le (cdsGammaFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q k i)
      exact h1.trans (h3.trans ((le_mul_of_one_le_left hnn hρ1_ge).trans_eq (mul_assoc _ _ _).symm))
    · have h1 := (hγStar_bds k i).2
      have h2 := (hγ_vs_P k i).1
      have h3 := hP_low k i
      have h4 : ρ₁⁻¹ * (σsq⁻¹ * (1 + M_R)⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re) ≤
          γBar k i := (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hρ1_pos.le)).trans h2
      have hm := mul_le_mul_of_nonneg_left h4 (mul_nonneg hρ1_pos.le h1MR_pos.le)
      have hc : ρ₁ * (1 + M_R) * (ρ₁⁻¹ * (σsq⁻¹ * (1 + M_R)⁻¹ *
          (star ((FR k).col i) ⬝ᵥ (FR k).col i).re)) =
          σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re := by
        field_simp [hρ1_pos.ne', h1MR_pos.ne']
      exact h1.trans (hc ▸ hm)
  have hM_eq : cQ * (cΩ * (σsq⁻¹ * cF ^ 2)) = M_A := by rw [hMA_eq]; ring
  have hG_nn : 0 ≤ cΩ * (σsq⁻¹ * cF ^ 2) :=
    mul_nonneg hcΩ (mul_nonneg (inv_nonneg.2 hσ.le) (sq_nonneg cF))
  have hmul_bds := mul_contraction_fixedPoint_bounds (T := T)
    (γStar := fun p ↦ γStar p.1 p.2) (γBar := fun p ↦ γBar p.1 p.2) (θ := θ) (ρ := ρ)
    (α₀ := ρ₁ * (1 + M_R))
    (fun x y hx _ hxy ⟨k, i⟩ ↦ cdsGammaStep_mono FR hΩ_nn hσ (fun k' i' ↦ hx (k', i'))
      (fun k' i' ↦ hxy (k', i')) k i)
    (fun ⟨k, i⟩ ↦ cdsGammaFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q k i)
    (fun ⟨k, i⟩ ↦ hγBar_nn k i) hfp hθ_nn hρ_ge hρθ happrox hinit
    (fun c hc ⟨k, i⟩ ↦ by
      have h := cdsGammaStep_scale_le FR hΩ_nn hσ hQ_psd hcQ hQ_le
        (cdsGammaFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q) hG_nn
        (fun k' m' ↦ cdsGain_le_of_gamma_le hΩ_nn hN_pos hcΩ hΩ_le
          (cdsGammaFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Q) hγStar_le_cF k' m') hc k i
      rwa [hM_eq] at h)
    (fun c hc ⟨k, i⟩ ↦ by
      have h := cdsGammaStep_scale_le FR hΩ_nn hσ hQ_psd hcQ hQ_le hγBar_nn hG_nn
        (fun k' m' ↦ cdsGain_le_of_gamma_le hΩ_nn hN_pos hcΩ hΩ_le hγBar_nn hγBar_le_cF k' m')
        hc k i
      rwa [hM_eq] at h)
  let αInf : ℝ := 1 + (ρ - 1) / (1 - ρ * θ)
  have hαInf_sub : αInf - 1 ≤ 8 * (1 + M_A) * (ε₁ + ε₂) := by
    have h1 : αInf - 1 = (ρ - 1) / (1 - ρ * θ) := by dsimp only [αInf]; ring
    rw [h1]
    have h2 : (ρ - 1) / (1 - ρ * θ) ≤ (4 * (ε₁ + ε₂)) / (2 * (1 + M_A))⁻¹ :=
      div_le_div₀ (by positivity) hρ_sub (inv_pos.2 (by linarith)) h1mρθ
    refine h2.trans_eq ?_
    field_simp [show 1 + M_A ≠ 0 by linarith]; ring
  have hαInf_ge : 1 ≤ αInf := by
    dsimp only [αInf]; linarith [div_nonneg (sub_nonneg.2 hρ_ge) (sub_pos.2 hρθ).le]
  have hαInf_le2 : αInf ≤ 2 := by
    have h := h4ε.trans (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * (1 + M_A) by linarith)
    rw [mul_inv_cancel₀ (by linarith)] at hm
    linarith [show 2 * (1 + M_A) * (4 * (ε₁ + ε₂)) = 8 * (1 + M_A) * (ε₁ + ε₂) by ring]
  exact weichselberger_abs_bounds_of_mul_bds FR hΩ_nn Q hσ hMA_nn hε1_nn hε2_nn hQ_psd γBar ψBar
    hγBar_nn hγStar_le_cF hψ_vs_gen hαInf_ge hαInf_le2 hαInf_sub hmul_bds

/-- **Quantitative $O(N^{-1/2})$ fixed-point approximation for mean Weichselberger observables**:
once `4 * (C₁ + C₂) / √N ≤ min (1 / 2) ((2 * (1 + M_A))⁻¹)`, the expectations `𝔼[γ(H)]` and
`𝔼[ψ(H)]` approximate `cdsGammaFixedPoint` and `cdsPsiFixedPoint` at rate `O(N^{-1/2})`. -/
theorem weichselberger_mean_fixedPoint_approx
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
    (hQ_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef) :
    let μ := weichselbergerMeasure K N n
    let Ω : ∀ k', Matrix (Fin N) (Fin (n k')) ℝ :=
      fun k' ↦ Matrix.of fun i' m' ↦ (Ωtilde k' i' m') ^ 2
    let M_R : ℝ := σsq⁻¹ * (K : ℝ) * cDim * cΩ * cQ * cF ^ 2
    let M_A : ℝ := cQ * cΩ * σsq⁻¹ * cF ^ 2
    let C₁ : ℝ := (1 + M_R) * σsq⁻¹ * (K : ℝ) * cF ^ 2 * cDim * cΩ *
      Real.sqrt (2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * cQ ^ 3)
    let C₂ : ℝ := (1 + M_A) * cQ * cΩ *
      Real.sqrt (2 * (K : ℝ) * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * cQ)
    4 * (C₁ + C₂) / Real.sqrt (N : ℝ) ≤ min (1 / 2) ((2 * (1 + M_A))⁻¹) →
      (∀ (k : Fin K) (i : Fin N),
        |(∫ H, weichselbergerGamma FR Ωtilde σsq Q H k i ∂μ) -
            cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q k i| ≤
          (8 * (1 + M_A) * (C₁ + C₂) / Real.sqrt (N : ℝ)) * (σsq⁻¹ * cF ^ 2)) ∧
      (∀ (k : Fin K) (m : Fin (n k)),
        |(∫ H, weichselbergerPsi FR Ωtilde σsq Q H k m ∂μ) -
            cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Q k m| ≤
          ((8 * (1 + M_A) * (C₁ + C₂) + 2 * C₂) / Real.sqrt (N : ℝ)) * (Q k m m).re) := by
  intro μ Ω M_R M_A C₁ C₂ hthresh
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN_posR
  have hΩ_nn : ∀ k i m, 0 ≤ Ω k i m := fun _ _ _ ↦ sq_nonneg _
  have hMR_nn : 0 ≤ M_R := by positivity
  have hMA_nn : 0 ≤ M_A := by positivity
  have hC1_nn : 0 ≤ C₁ := by positivity
  have hC2_nn : 0 ≤ C₂ := by positivity
  let γBar : Fin K → Fin N → ℝ := fun k i ↦ ∫ H, weichselbergerGamma FR Ωtilde σsq Q H k i ∂μ
  let ψBar : ∀ k, Fin (n k) → ℝ := fun k m ↦ ∫ H, weichselbergerPsi FR Ωtilde σsq Q H k m ∂μ
  have hγBar_nn : ∀ k i, 0 ≤ γBar k i := fun k i ↦
    integral_nonneg fun H ↦ weichselbergerGamma_nonneg FR Ωtilde hσ.le hQ_psd H k i
  have hγBar_le_cF : ∀ k i, γBar k i ≤ σsq⁻¹ * cF ^ 2 := fun k i ↦ by
    simpa using integral_mono (integrable_weichselbergerGamma_a FR Ωtilde Q hσ.le hQ_psd k i)
      (integrable_const (σsq⁻¹ * cF ^ 2)) fun H ↦
        weichselbergerGamma_le FR Ωtilde hσ.le hQ_psd H k i (hFR_le k)
  have hγBar_le_col : ∀ k i, γBar k i ≤ σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re :=
    fun k i ↦ by
      simpa using integral_mono (integrable_weichselbergerGamma_a FR Ωtilde Q hσ.le hQ_psd k i)
        (integrable_const _) fun H ↦ weichselbergerGamma_le_col_norm_sq FR Ωtilde hσ.le hQ_psd H k i
  have hψBar_nn : ∀ k m, 0 ≤ ψBar k m := fun k m ↦
    integral_nonneg fun H ↦ weichselbergerPsi_nonneg FR Ωtilde hσ.le hQ_psd H k m
  have hψBar_le : ∀ k m, ψBar k m ≤ cQ := fun k m ↦ by
    simpa using integral_mono (integrable_weichselbergerPsi_a FR Ωtilde Q hσ hQ_psd k m)
      (integrable_const cQ) fun H ↦ weichselbergerPsi_le FR Ωtilde hσ.le hQ_psd H k m (hQ_le k)
  let ε₁ : ℝ := C₁ / Real.sqrt (N : ℝ)
  let ε₂ : ℝ := C₂ / Real.sqrt (N : ℝ)
  have hε1_nn : 0 ≤ ε₁ := div_nonneg hC1_nn hsqN_pos.le
  have hε2_nn : 0 ≤ ε₂ := div_nonneg hC2_nn hsqN_pos.le
  have h4ε : 4 * (ε₁ + ε₂) ≤ min (1 / 2) ((2 * (1 + M_A))⁻¹) := by
    simpa only [ε₁, ε₂, ← add_div, mul_div_assoc] using hthresh
  have hε1_le : ε₁ ≤ 1 / 2 := by linarith [h4ε.trans (min_le_left _ _)]
  have hRbar_le : ((M_R : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) -
      cdsRMat FR Ω σsq ψBar).PosSemidef :=
    cdsRMat_le_smul_one FR hΩ_nn hσ hN_pos hcDim hn_le hcF hFR_le hcΩ hΩ_le hcQ hψBar_nn hψBar_le
  have hP_low : ∀ k i, σsq⁻¹ * (1 + M_R)⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re ≤
      σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ
        (((1 : Matrix (Fin L) (Fin L) ℂ) + cdsRMat FR Ω σsq ψBar)⁻¹ *ᵥ (FR k).col i)).re :=
    fun k i ↦ by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (quad_inv_ge_of_le_smul
        (cdsRMat_posSemidef FR hΩ_nn hσ.le hψBar_nn) hMR_nn hRbar_le _) (inv_nonneg.2 hσ.le)
  have hγ_vs_P : ∀ k i,
      let q := σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ
        (((1 : Matrix (Fin L) (Fin L) ℂ) + cdsRMat FR Ω σsq ψBar)⁻¹ *ᵥ (FR k).col i)).re
      (1 + 2 * ε₁)⁻¹ * q ≤ γBar k i ∧ γBar k i ≤ (1 + 2 * ε₁) * q := fun k i ↦ by
    intro q
    have hq_nn : 0 ≤ q := mul_nonneg (inv_nonneg.2 hσ.le)
      ((Matrix.PosDef.one.add_posSemidef
        (cdsRMat_posSemidef FR hΩ_nn hσ.le hψBar_nn)).inv.posSemidef.re_dotProduct_nonneg _)
    have herr := abs_mean_weichselbergerGamma_sub_inv_le FR Ωtilde Q hσ hN_pos hcDim hn_le hcF
      hFR_le hcΩ hΩ_le hcQ hQ_psd hQ_le k i
    have hmul_ε : σsq⁻¹ * (σsq⁻¹ * (K : ℝ) * cF ^ 2 * cDim * cΩ *
        Real.sqrt (2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * cQ ^ 3 / (N : ℝ))) *
          (star ((FR k).col i) ⬝ᵥ (FR k).col i).re ≤ ε₁ * q := by
      have h1MR : 0 < 1 + M_R := by linarith
      have hdiv : Real.sqrt (2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * cQ ^ 3 / (N : ℝ)) =
          Real.sqrt (2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * cQ ^ 3) / Real.sqrt (N : ℝ) :=
        Real.sqrt_div (by positivity) (N : ℝ)
      rw [hdiv]
      have hcoef : σsq⁻¹ * (σsq⁻¹ * (K : ℝ) * cF ^ 2 * cDim * cΩ *
          (Real.sqrt (2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * cQ ^ 3) / Real.sqrt (N : ℝ))) =
          ε₁ * (σsq⁻¹ * (1 + M_R)⁻¹) := by
        dsimp only [ε₁, C₁]; field_simp [h1MR.ne', hsqN_pos.ne']
      rw [hcoef, mul_assoc]; exact mul_le_mul_of_nonneg_left (hP_low k i) hε1_nn
    have habs : |γBar k i - q| ≤ ε₁ * q := herr.trans hmul_ε
    rw [abs_le] at habs
    have hinv : (1 + 2 * ε₁)⁻¹ ≤ 1 - ε₁ := by
      rw [inv_le_iff_one_le_mul₀' (by linarith)]
      nlinarith [mul_nonneg hε1_nn (show 0 ≤ 1 - 2 * ε₁ by linarith)]
    have hlo : (1 + 2 * ε₁)⁻¹ * q ≤ (1 - ε₁) * q := mul_le_mul_of_nonneg_right hinv hq_nn
    constructor <;> nlinarith
  have hψ_vs_gen : ∀ k m,
      |ψBar k m - cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m| ≤
        ε₂ * cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m := fun k m ↦ by
    have herr := abs_mean_weichselbergerPsi_sub_cdsPsiGeneral_le FR Ωtilde Q hσ hN_pos hcF hFR_le
      hcΩ hΩ_le hcQ hQ_psd hQ_le k m
    set S := CFC.sqrt (Q k)
    have hS_sq : S * S = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ_psd k).nonneg
    have hS_h : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
    set Ξ := cdsXiGeneral (fun _ ↦ 1) Ω γBar k
    have hA_le : ((M_A : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - S * Ξ * S).PosSemidef := by
      have hΞ_le : (((cΩ * (σsq⁻¹ * cF ^ 2) : ℝ) : ℂ) •
          (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Ξ).PosSemidef := by
        rw [show (((cΩ * (σsq⁻¹ * cF ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ)) - Ξ =
            Matrix.diagonal fun j : Fin (n k) ↦
              ((cΩ * (σsq⁻¹ * cF ^ 2) - cdsGain Ω γBar k j : ℝ) : ℂ) by
          simp only [Ξ, cdsXiGeneral_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
          ext a b; by_cases hab : a = b <;> simp [hab]]
        exact Matrix.posSemidef_diagonal_iff.2 fun j ↦ RCLike.ofReal_nonneg.2 (sub_nonneg.2
          (cdsGain_le_of_gamma_le hΩ_nn hN_pos hcΩ hΩ_le hγBar_nn hγBar_le_cF k j))
      rw [show (M_A : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - S * Ξ * S =
          ((cΩ * (σsq⁻¹ * cF ^ 2) : ℝ) : ℂ) •
              ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k) +
            S * ((((cΩ * (σsq⁻¹ * cF ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ)) - Ξ) *
              S by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS_sq,
          smul_sub, smul_smul, show (M_A : ℂ) = ((cΩ * (σsq⁻¹ * cF ^ 2) : ℝ) : ℂ) * (cQ : ℂ) by
            dsimp only [M_A]; push_cast; ring]; abel]
      exact (posSemidef_smul_real (hQ_le k) (by positivity)).add
        (by simpa only [hS_h] using hΞ_le.mul_mul_conjTranspose_same S)
    have hψ_low : (1 + M_A)⁻¹ * (Q k m m).re ≤ cdsPsiGeneral (fun _ ↦ 1) Ω Q γBar k m := by
      rw [cdsPsiGeneral_def]
      set w := S *ᵥ (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ).col m
      have hw : (star w ⬝ᵥ w).re = (Q k m m).re := by
        have hcol : (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ).col m = Pi.single m (1 : ℂ) := by
          ext r; simp [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
        rw [show star w ⬝ᵥ w = star (Pi.single m (1 : ℂ)) ⬝ᵥ (Q k *ᵥ Pi.single m (1 : ℂ)) by
          dsimp only [w]; rw [hcol, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, hS_h, hS_sq]]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hw]
      exact quad_inv_ge_of_le_smul (by
        simpa only [hS_h] using
          (cdsXiGeneral_posSemidef (fun _ ↦ 1) hΩ_nn hγBar_nn k).mul_mul_conjTranspose_same S)
        hMA_nn hA_le w
    refine herr.trans ?_
    have h1MA : 0 < 1 + M_A := by linarith
    have hdiv : Real.sqrt (2 * (K : ℝ) * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * cQ / (N : ℝ)) =
        Real.sqrt (2 * (K : ℝ) * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * cQ) / Real.sqrt (N : ℝ) :=
      Real.sqrt_div (by positivity) (N : ℝ)
    rw [hdiv, show cQ * cΩ * (Real.sqrt (2 * (K : ℝ) * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * cQ) /
        Real.sqrt (N : ℝ)) = ε₂ * (1 + M_A)⁻¹ by
      dsimp only [ε₂, C₂]; field_simp [h1MA.ne', hsqN_pos.ne'], mul_assoc]
    exact mul_le_mul_of_nonneg_left hψ_low hε2_nn
  have hcore := weichselberger_mean_fixedPoint_of_mul_approx FR hΩ_nn Q hσ hN_pos hcDim hn_le hcF
    hFR_le hcΩ hΩ_le hcQ hQ_psd hQ_le rfl rfl hε1_nn hε2_nn h4ε γBar ψBar hγBar_nn hγBar_le_cF
    hγBar_le_col hψBar_nn hP_low hγ_vs_P hψ_vs_gen
  refine ⟨fun k i ↦ (hcore.1 k i).trans_eq ?_, fun k m ↦ (hcore.2 k m).trans_eq ?_⟩
  · dsimp only [ε₁, ε₂]; ring
  · dsimp only [ε₁, ε₂]; ring

/-- **Uniform $O(N^{-1/2})$ bound on the per-antenna `s`-derivative discrepancy**: for every
`s ∈ (0, 1]`, the normalized difference between the `s`-derivative of `ergodicJointSumRate` and the
`s`-derivative of `cdsJointDE` along `s ↦ (s : ℂ) • Q k` is uniformly bounded by `C / √N` with a
constant `C` depending solely on `(K, σsq, cDim, cF, cΩ, cQ)`. -/
theorem abs_weichselberger_deriv_discrepancy_le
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
    {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 1) :
    let μ := weichselbergerMeasure K N n
    let Ω : ∀ k', Matrix (Fin N) (Fin (n k')) ℝ :=
      fun k' ↦ Matrix.of fun i' m' ↦ (Ωtilde k' i' m') ^ 2
    let Qs : ∀ k', Matrix (Fin (n k')) (Fin (n k')) ℂ := fun k' ↦ (s : ℂ) • Q k'
    let M_R : ℝ := σsq⁻¹ * (K : ℝ) * cDim * cΩ * cQ * cF ^ 2
    let M_A : ℝ := cQ * cΩ * σsq⁻¹ * cF ^ 2
    let C₁ : ℝ := (1 + M_R) * σsq⁻¹ * (K : ℝ) * cF ^ 2 * cDim * cΩ *
      Real.sqrt (2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * cQ ^ 3)
    let C₂ : ℝ := (1 + M_A) * cQ * cΩ *
      Real.sqrt (2 * (K : ℝ) * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * cQ)
    let C_tot : ℝ := (K : ℝ) * cDim * cΩ * (2 * (K : ℝ) * σsq⁻¹ ^ 2 * cΩ * cF ^ 4 * cQ ^ 2 +
      σsq⁻¹ * cF ^ 2 * cQ * (16 * (1 + M_A) * (C₁ + C₂) + 2 * C₂))
    4 * (C₁ + C₂) / Real.sqrt (N : ℝ) ≤ min (1 / 2) ((2 * (1 + M_A))⁻¹) →
      |(N : ℝ)⁻¹ *
        (s⁻¹ * (∫ H, ((1 : Matrix (Fin L) (Fin L) ℂ) -
            weichselbergerRes FR Ωtilde σsq Qs H).trace.re ∂μ) -
          s⁻¹ * ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m *
            cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k i *
            cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k m)| ≤
        C_tot / Real.sqrt (N : ℝ) := by
  intro μ Ω Qs M_R M_A C₁ C₂ C_tot hthresh
  have := opensMeasurableSpace_weichselbergerSample (K := K) (N := N) (n := n)
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN_posR
  have hsqN_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt zero_le_one hN_posR.le]; exact_mod_cast hN_pos
  have hΩ_nn : ∀ k i m, 0 ≤ Ω k i m := fun _ _ _ ↦ sq_nonneg _
  have hQs_psd : ∀ k, (Qs k).PosSemidef := fun k ↦ posSemidef_smul_real (hQ_psd k) hs_pos.le
  have hQs_le_s : ∀ k, (((s * cQ : ℝ) : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
      Qs k).PosSemidef := fun k ↦ by
    rw [show (((s * cQ : ℝ) : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ)) - Qs k =
        (s : ℂ) • ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k) by
      dsimp only [Qs]; rw [smul_sub, smul_smul, Complex.ofReal_mul]]
    exact posSemidef_smul_real (hQ_le k) hs_pos.le
  have hQs_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Qs k).PosSemidef :=
    fun k ↦ by
      rw [show (cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Qs k =
          (((1 - s) * cQ : ℝ) : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) +
            (((s * cQ : ℝ) : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Qs k) by
        rw [← add_sub_assoc, ← add_smul, ← Complex.ofReal_add]; congr 2; push_cast; ring]
      exact (posSemidef_smul_real Matrix.PosSemidef.one (by nlinarith)).add (hQs_le_s k)
  have hfp := weichselberger_mean_fixedPoint_approx FR Ωtilde Qs hσ hN_pos hcDim hn_le hcF hFR_le
    hcΩ hΩ_le hcQ hQs_psd hQs_le hthresh
  have htr_stein : ∫ H, ((1 : Matrix (Fin L) (Fin L) ℂ) -
      weichselbergerRes FR Ωtilde σsq Qs H).trace.re ∂μ =
      ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m *
        ∫ H, weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m ∂μ := by
    have hdiag_lhs : ∀ a : Fin L, Integrable (fun H ↦
        ((1 : Matrix (Fin L) (Fin L) ℂ) - weichselbergerRes FR Ωtilde σsq Qs H) a a) μ :=
      fun a ↦ (integrable_const _).sub
        (integrable_weichselbergerRes_entry FR Ωtilde Qs hσ.le hQs_psd a a)
    have htr_re : ∫ H, ((1 : Matrix (Fin L) (Fin L) ℂ) -
        weichselbergerRes FR Ωtilde σsq Qs H).trace.re ∂μ =
        (∑ a : Fin L, ∫ H, ((1 : Matrix (Fin L) (Fin L) ℂ) -
          weichselbergerRes FR Ωtilde σsq Qs H) a a ∂μ).re := by
      have hint_tr : Integrable (fun H ↦ ((1 : Matrix (Fin L) (Fin L) ℂ) -
          weichselbergerRes FR Ωtilde σsq Qs H).trace) μ := by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact integrable_finset_sum_a Finset.univ fun a _ ↦ hdiag_lhs a
      change ∫ H, Complex.reCLM _ ∂μ = Complex.reCLM _
      rw [Complex.reCLM.integral_comp_comm hint_tr]
      congr 1; simp only [Matrix.trace, Matrix.diag_apply]
      exact integral_finset_sum_a Finset.univ fun a _ ↦ hdiag_lhs a
    have htr_rhs : (∑ a : Fin L, ∫ H, (cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Qs H) *
        weichselbergerRes FR Ωtilde σsq Qs H) a a ∂μ).re =
        ∫ H, (cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Qs H) *
          weichselbergerRes FR Ωtilde σsq Qs H).trace.re ∂μ := by
      have hdiag_rhs : ∀ a : Fin L, Integrable (fun H ↦
          (cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Qs H) *
            weichselbergerRes FR Ωtilde σsq Qs H) a a) μ := fun a ↦ by
        have hcont : Continuous (fun H ↦ (cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Qs H) *
            weichselbergerRes FR Ωtilde σsq Qs H) a a) := by
          simp only [Matrix.mul_apply, cdsRMat_def, Matrix.smul_apply, Matrix.sum_apply,
            rank1Cov_apply, smul_eq_mul]
          exact continuous_finset_sum_a Finset.univ fun l _ ↦
            (continuous_const.mul (continuous_finset_sum_a Finset.univ fun k _ ↦
              continuous_finset_sum_a Finset.univ fun i _ ↦
                ((Complex.continuous_ofReal.comp (continuous_finset_sum_a Finset.univ fun m _ ↦
                  continuous_const.mul
                    (continuous_weichselbergerPsi FR Ωtilde hσ.le hQs_psd k m))).mul
                  continuous_const).mul continuous_const)).mul
              ((continuous_apply a).comp ((continuous_apply l).comp
                (continuous_weichselbergerRes FR Ωtilde hσ.le hQs_psd)))
        refine Integrable.of_bound hcont.aestronglyMeasurable
          (∑ l : Fin L, σsq⁻¹ * ∑ k : Fin K, ∑ i : Fin N,
            (∑ m : Fin (n k), Ω k i m * cQ) * ‖FR k a i‖ * ‖FR k l i‖) (ae_of_all _ fun H ↦ ?_)
        rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (norm_entry_le_one_of_posSemidef
          (weichselbergerRes_posDef FR Ωtilde hσ.le hQs_psd H).posSemidef
          (weichselbergerRes_le_one FR Ωtilde hσ.le hQs_psd H) l a) (norm_nonneg _)).trans ?_
        rw [mul_one, cdsRMat_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hσ.le)]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
          (inv_nonneg.2 hσ.le)
        rw [rank1Cov_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
          abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hΩ_nn k i m)
            (weichselbergerPsi_nonneg FR Ωtilde hσ.le hQs_psd H k m))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (weichselbergerPsi_le FR Ωtilde hσ.le hQs_psd H k m (hQs_le k)) (hΩ_nn k i m))
          (norm_nonneg _)) (norm_nonneg _)
      have hint_tr : Integrable (fun H ↦
          (cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Qs H) *
            weichselbergerRes FR Ωtilde σsq Qs H).trace) μ := by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact integrable_finset_sum_a Finset.univ fun a _ ↦ hdiag_rhs a
      change Complex.reCLM _ = ∫ H, Complex.reCLM _ ∂μ
      rw [Complex.reCLM.integral_comp_comm hint_tr]; congr 1
      simp only [Matrix.trace, Matrix.diag_apply]
      exact (integral_finset_sum_a Finset.univ fun a _ ↦ hdiag_rhs a).symm
    have hpt_tr : ∀ H, (cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Qs H) *
        weichselbergerRes FR Ωtilde σsq Qs H).trace.re =
        ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m *
          (weichselbergerGamma FR Ωtilde σsq Qs H k i *
            weichselbergerPsi FR Ωtilde σsq Qs H k m) := fun H ↦ by
      rw [cdsRMat_def, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrc_tr : (rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m *
            weichselbergerPsi FR Ωtilde σsq Qs H k m) *
          weichselbergerRes FR Ωtilde σsq Qs H).trace.re =
          ∑ i : Fin N, (∑ m : Fin (n k), Ω k i m * weichselbergerPsi FR Ωtilde σsq Qs H k m) *
            (star ((FR k).col i) ⬝ᵥ (weichselbergerRes FR Ωtilde σsq Qs H *ᵥ (FR k).col i)).re := by
        have htr_c : (rank1Cov (FR k) (fun i ↦ ∑ m : Fin (n k), Ω k i m *
              weichselbergerPsi FR Ωtilde σsq Qs H k m) *
            weichselbergerRes FR Ωtilde σsq Qs H).trace =
            ∑ i : Fin N, ((∑ m : Fin (n k), Ω k i m *
              weichselbergerPsi FR Ωtilde σsq Qs H k m : ℝ) : ℂ) *
              (star ((FR k).col i) ⬝ᵥ (weichselbergerRes FR Ωtilde σsq Qs H *ᵥ (FR k).col i)) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rank1Cov_apply,
            dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.col_apply, Complex.star_def,
            Finset.sum_mul, Finset.mul_sum]
          calc ∑ a : Fin L, ∑ l : Fin L, ∑ i : Fin N,
                ((∑ m : Fin (n k), Ω k i m *
                  weichselbergerPsi FR Ωtilde σsq Qs H k m : ℝ) : ℂ) *
                  FR k a i * (starRingEnd ℂ) (FR k l i) *
                  weichselbergerRes FR Ωtilde σsq Qs H l a
              = ∑ a : Fin L, ∑ i : Fin N, ∑ l : Fin L,
                ((∑ m : Fin (n k), Ω k i m *
                  weichselbergerPsi FR Ωtilde σsq Qs H k m : ℝ) : ℂ) *
                  FR k a i * (starRingEnd ℂ) (FR k l i) *
                  weichselbergerRes FR Ωtilde σsq Qs H l a :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ i : Fin N, ∑ a : Fin L, ∑ l : Fin L,
                ((∑ m : Fin (n k), Ω k i m *
                  weichselbergerPsi FR Ωtilde σsq Qs H k m : ℝ) : ℂ) *
                  FR k a i * (starRingEnd ℂ) (FR k l i) *
                  weichselbergerRes FR Ωtilde σsq Qs H l a := Finset.sum_comm
            _ = ∑ i : Fin N, ∑ l : Fin L, ∑ a : Fin L,
                ((∑ m : Fin (n k), Ω k i m *
                  weichselbergerPsi FR Ωtilde σsq Qs H k m : ℝ) : ℂ) *
                  ((starRingEnd ℂ) (FR k l i) *
                    (weichselbergerRes FR Ωtilde σsq Qs H l a * FR k a i)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
        rw [htr_c, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Complex.re_ofReal_mul _ _
      rw [hrc_tr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [weichselbergerGamma_def, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hint_gp : ∀ (k : Fin K) (i : Fin N) (m : Fin (n k)), Integrable (fun H ↦
        Ω k i m * (weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m)) μ := fun k i m ↦
      Integrable.const_mul (Integrable.of_bound
        ((continuous_weichselbergerGamma FR Ωtilde hσ.le hQs_psd k i).mul
          (continuous_weichselbergerPsi FR Ωtilde hσ.le hQs_psd k m)).aestronglyMeasurable
        (σsq⁻¹ * cF ^ 2 * cQ) (ae_of_all _ fun H ↦ by
          dsimp only [Pi.mul_apply]
          rw [Real.norm_of_nonneg (mul_nonneg
            (weichselbergerGamma_nonneg FR Ωtilde hσ.le hQs_psd H k i)
            (weichselbergerPsi_nonneg FR Ωtilde hσ.le hQs_psd H k m))]
          exact mul_le_mul (weichselbergerGamma_le FR Ωtilde hσ.le hQs_psd H k i (hFR_le k))
            (weichselbergerPsi_le FR Ωtilde hσ.le hQs_psd H k m (hQs_le k))
            (weichselbergerPsi_nonneg FR Ωtilde hσ.le hQs_psd H k m) (by positivity))) _
    rw [htr_re]
    have hsteins : (∑ a : Fin L, ∫ H, ((1 : Matrix (Fin L) (Fin L) ℂ) -
        weichselbergerRes FR Ωtilde σsq Qs H) a a ∂μ) =
        ∑ a : Fin L, ∫ H, (cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Qs H) *
          weichselbergerRes FR Ωtilde σsq Qs H) a a ∂μ :=
      Finset.sum_congr rfl fun a _ ↦
        integral_one_sub_weichselbergerRes_apply FR Ωtilde Qs hσ hQs_psd a a
    rw [hsteins, htr_rhs, integral_congr_ae (ae_of_all _ hpt_tr),
      integral_finset_sum_a Finset.univ fun k _ ↦
        integrable_finset_sum_a Finset.univ fun i _ ↦
          integrable_finset_sum_a Finset.univ fun m _ ↦ hint_gp k i m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finset_sum_a Finset.univ fun i _ ↦
        integrable_finset_sum_a Finset.univ fun m _ ↦ hint_gp k i m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_a Finset.univ fun m _ ↦ hint_gp k i m]
    exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
  rw [htr_stein, ← mul_sub, ← Finset.sum_sub_distrib]
  have hterm_bd : ∀ (k : Fin K) (i : Fin N) (m : Fin (n k)),
      |∫ H, weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m ∂μ -
        cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k i *
          cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k m| ≤
        s * (2 * (K : ℝ) * σsq⁻¹ ^ 2 * cΩ * cF ^ 4 * cQ ^ 2 / Real.sqrt (N : ℝ) +
          σsq⁻¹ * cF ^ 2 * cQ *
            ((16 * (1 + M_A) * (C₁ + C₂) + 2 * C₂) / Real.sqrt (N : ℝ))) := fun k i m ↦ by
    set γB := ∫ H, weichselbergerGamma FR Ωtilde σsq Qs H k i ∂μ
    set ψB := ∫ H, weichselbergerPsi FR Ωtilde σsq Qs H k m ∂μ
    set γS := cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k i
    set ψS := cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k m
    have hcov_id : ∫ H, weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m ∂μ - γB * ψB =
        ∫ H, (weichselbergerGamma FR Ωtilde σsq Qs H k i - γB) *
          (weichselbergerPsi FR Ωtilde σsq Qs H k m - ψB) ∂μ := by
      have hg_int := integrable_weichselbergerGamma_a FR Ωtilde Qs hσ.le hQs_psd k i
      have hp_int := integrable_weichselbergerPsi_a FR Ωtilde Qs hσ hQs_psd k m
      have hgp_int : Integrable (fun H ↦ weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m) μ :=
        Integrable.of_bound
          ((continuous_weichselbergerGamma FR Ωtilde hσ.le hQs_psd k i).mul
            (continuous_weichselbergerPsi FR Ωtilde hσ.le hQs_psd k m)).aestronglyMeasurable
          (σsq⁻¹ * cF ^ 2 * cQ) (ae_of_all _ fun H ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg
              (weichselbergerGamma_nonneg FR Ωtilde hσ.le hQs_psd H k i)
              (weichselbergerPsi_nonneg FR Ωtilde hσ.le hQs_psd H k m))]
            exact mul_le_mul (weichselbergerGamma_le FR Ωtilde hσ.le hQs_psd H k i (hFR_le k))
              (weichselbergerPsi_le FR Ωtilde hσ.le hQs_psd H k m (hQs_le k))
              (weichselbergerPsi_nonneg FR Ωtilde hσ.le hQs_psd H k m) (by positivity))
      have hexp : ∀ H, (weichselbergerGamma FR Ωtilde σsq Qs H k i - γB) *
          (weichselbergerPsi FR Ωtilde σsq Qs H k m - ψB) =
          weichselbergerGamma FR Ωtilde σsq Qs H k i * weichselbergerPsi FR Ωtilde σsq Qs H k m -
            ψB * weichselbergerGamma FR Ωtilde σsq Qs H k i -
            γB * weichselbergerPsi FR Ωtilde σsq Qs H k m + γB * ψB := fun _ ↦ by ring
      simp_rw [hexp]
      have hsub1 : Integrable (fun H ↦ weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m -
          ψB * weichselbergerGamma FR Ωtilde σsq Qs H k i) μ :=
        hgp_int.sub (hg_int.const_mul ψB)
      have hsub2 : Integrable (fun H ↦ weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m -
          ψB * weichselbergerGamma FR Ωtilde σsq Qs H k i -
          γB * weichselbergerPsi FR Ωtilde σsq Qs H k m) μ :=
        hsub1.sub (hp_int.const_mul γB)
      rw [integral_add hsub2 (integrable_const _), integral_sub hsub1 (hp_int.const_mul γB),
        integral_sub hgp_int (hg_int.const_mul ψB), integral_const_mul, integral_const_mul,
        integral_const]
      simp only [probReal_univ, one_smul]; change _ = _ - ψB * γB - γB * ψB + γB * ψB; ring
    have hcov_bd : |∫ H, weichselbergerGamma FR Ωtilde σsq Qs H k i *
        weichselbergerPsi FR Ωtilde σsq Qs H k m ∂μ - γB * ψB| ≤
        s * (2 * (K : ℝ) * σsq⁻¹ ^ 2 * cΩ * cF ^ 4 * cQ ^ 2 / Real.sqrt (N : ℝ)) := by
      rw [hcov_id]
      have hvg := variance_weichselbergerGamma_le FR Ωtilde Qs hσ hN_pos hcF hFR_le hcΩ hΩ_le
        (mul_nonneg hs_pos.le hcQ) hQs_psd hQs_le_s k i
      have hvp := variance_weichselbergerPsi_le FR Ωtilde Qs hσ hN_pos hcF hFR_le hcΩ hΩ_le
        (mul_nonneg hs_pos.le hcQ) hQs_psd hQs_le_s k m
      have hγB_nn : 0 ≤ γB := integral_nonneg fun H' ↦
        weichselbergerGamma_nonneg FR Ωtilde hσ.le hQs_psd H' k i
      have hγB_le : γB ≤ σsq⁻¹ * cF ^ 2 := by
        simpa using integral_mono
          (integrable_weichselbergerGamma_a FR Ωtilde Qs hσ.le hQs_psd k i)
          (integrable_const _) fun H' ↦
            weichselbergerGamma_le FR Ωtilde hσ.le hQs_psd H' k i (hFR_le k)
      have hψB_nn' : 0 ≤ ψB := integral_nonneg fun H' ↦
        weichselbergerPsi_nonneg FR Ωtilde hσ.le hQs_psd H' k m
      have hψB_le' : ψB ≤ cQ := by
        simpa using integral_mono
          (integrable_weichselbergerPsi_a FR Ωtilde Qs hσ hQs_psd k m)
          (integrable_const _) fun H' ↦
            weichselbergerPsi_le FR Ωtilde hσ.le hQs_psd H' k m (hQs_le k)
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt (μ := μ)
        (f := fun H ↦ weichselbergerGamma FR Ωtilde σsq Qs H k i - γB)
        (g := fun H ↦ weichselbergerPsi FR Ωtilde σsq Qs H k m - ψB)
        (Integrable.of_bound ((continuous_pow 2).comp
          ((continuous_weichselbergerGamma FR Ωtilde hσ.le hQs_psd k i).sub
          (continuous_const (y := γB)))).aestronglyMeasurable ((σsq⁻¹ * cF ^ 2) ^ 2)
          (ae_of_all _ fun H ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            have h1 := weichselbergerGamma_nonneg FR Ωtilde hσ.le hQs_psd H k i
            have h2 := weichselbergerGamma_le FR Ωtilde hσ.le hQs_psd H k i (hFR_le k)
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2))
        (Integrable.of_bound ((continuous_pow 2).comp
          ((continuous_weichselbergerPsi FR Ωtilde hσ.le hQs_psd k m).sub
          (continuous_const (y := ψB)))).aestronglyMeasurable (cQ ^ 2)
          (ae_of_all _ fun H ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            have h1 := weichselbergerPsi_nonneg FR Ωtilde hσ.le hQs_psd H k m
            have h2 := weichselbergerPsi_le FR Ωtilde hσ.le hQs_psd H k m (hQs_le k)
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2))
        (Integrable.of_bound (((continuous_weichselbergerGamma FR Ωtilde hσ.le hQs_psd k i).sub
          (continuous_const (y := γB))).mul
            ((continuous_weichselbergerPsi FR Ωtilde hσ.le hQs_psd k m).sub
            (continuous_const (y := ψB)))).aestronglyMeasurable (σsq⁻¹ * cF ^ 2 * cQ)
          (ae_of_all _ fun H ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := weichselbergerGamma_nonneg FR Ωtilde hσ.le hQs_psd H k i
            have h2 := weichselbergerGamma_le FR Ωtilde hσ.le hQs_psd H k i (hFR_le k)
            have h5 := weichselbergerPsi_nonneg FR Ωtilde hσ.le hQs_psd H k m
            have h6 := weichselbergerPsi_le FR Ωtilde hσ.le hQs_psd H k m (hQs_le k)
            exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩)
              (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)))
      rw [← ProbabilityTheory.variance_eq_integral
          (continuous_weichselbergerGamma FR Ωtilde hσ.le hQs_psd k i).aemeasurable,
        ← ProbabilityTheory.variance_eq_integral
          (continuous_weichselbergerPsi FR Ωtilde hσ.le hQs_psd k m).aemeasurable] at hcs
      have htail : Real.sqrt (2 * (K : ℝ) * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * (s * cQ) / (N : ℝ)) *
          Real.sqrt (2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * (s * cQ) ^ 3 / (N : ℝ)) ≤
          s * (2 * (K : ℝ) * σsq⁻¹ ^ 2 * cΩ * cF ^ 4 * cQ ^ 2 / Real.sqrt (N : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity),
          show (2 * (K : ℝ) * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * (s * cQ) / (N : ℝ)) *
              (2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * (s * cQ) ^ 3 / (N : ℝ)) =
              (s ^ 2 * (2 * (K : ℝ) * σsq⁻¹ ^ 2 * cΩ * cF ^ 4 * cQ ^ 2 / (N : ℝ))) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
        have hle_N : (N : ℝ)⁻¹ ≤ (Real.sqrt (N : ℝ))⁻¹ :=
          inv_anti₀ hsqN_pos
            ((le_mul_of_one_le_right hsqN_pos.le hsqN_ge1).trans_eq (Real.mul_self_sqrt hN_posR.le))
        have hss : s ^ 2 ≤ s := by nlinarith
        calc s ^ 2 * (2 * (K : ℝ) * σsq⁻¹ ^ 2 * cΩ * cF ^ 4 * cQ ^ 2 / (N : ℝ))
            ≤ s * (2 * (K : ℝ) * σsq⁻¹ ^ 2 * cΩ * cF ^ 4 * cQ ^ 2 / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hss (by positivity)
          _ ≤ s * (2 * (K : ℝ) * σsq⁻¹ ^ 2 * cΩ * cF ^ 4 * cQ ^ 2 / Real.sqrt (N : ℝ)) := by
              simp only [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hle_N (by positivity)) hs_pos.le
      exact hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hvg) (Real.sqrt_le_sqrt hvp)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans htail)
    have hψB_le : ψB ≤ s * cQ := by
      simpa using integral_mono (integrable_weichselbergerPsi_a FR Ωtilde Qs hσ hQs_psd k m)
        (integrable_const (s * cQ)) fun H ↦
          weichselbergerPsi_le FR Ωtilde hσ.le hQs_psd H k m (hQs_le_s k)
    have hψB_nn : 0 ≤ ψB := integral_nonneg fun H ↦
      weichselbergerPsi_nonneg FR Ωtilde hσ.le hQs_psd H k m
    have hγS_nn : 0 ≤ γS := cdsGammaFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Qs k i
    have hγS_le : γS ≤ σsq⁻¹ * cF ^ 2 := by
      have h1 : γS = σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ
          ((1 + cdsRMat FR Ω σsq (cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Qs))⁻¹ *ᵥ
            (FR k).col i)).re := by
        simpa only [cdsPsiMat_def] using cdsGammaFixedPoint_eq FR (fun _ ↦ 1) hΩ_nn hσ Qs k i
      rw [h1]
      have hle1 := posSemidef_one_sub_one_add_inv
        (cdsRMat_posSemidef FR hΩ_nn hσ.le (cdsPsiFixedPoint_nonneg FR (fun _ ↦ 1) hΩ_nn hσ Qs))
      have hq : (star ((FR k).col i) ⬝ᵥ ((1 + cdsRMat FR Ω σsq
          (cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Qs))⁻¹ *ᵥ (FR k).col i)).re ≤
          (star ((FR k).col i) ⬝ᵥ (FR k).col i).re := by
        simpa only [Matrix.one_mulVec] using re_dotProduct_le_of_posSemidef_sub hle1 _
      have hcol : (star ((FR k).col i) ⬝ᵥ (FR k).col i).re ≤ cF ^ 2 := by
        have hdiag := (Complex.nonneg_iff.mp ((hFR_le k).diag_nonneg (i := i))).1
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Complex.sub_re, Complex.ofReal_re] at hdiag
        have heq : (star ((FR k).col i) ⬝ᵥ (FR k).col i).re = (((FR k)ᴴ * FR k) i i).re := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct]
        linarith
      exact mul_le_mul_of_nonneg_left (hq.trans hcol) (inv_nonneg.2 hσ.le)
    have hQs_mm : (Qs k m m).re ≤ s * cQ := by
      have hdiag := (Complex.nonneg_iff.mp ((hQs_le_s k).diag_nonneg (i := m))).1
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Complex.sub_re, Complex.ofReal_re] at hdiag; linarith
    have hsplit : ∫ H, weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m ∂μ - γS * ψS =
        (∫ H, weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m ∂μ - γB * ψB) +
          ((γB - γS) * ψB + γS * (ψB - ψS)) := by ring
    rw [hsplit]
    have h2 : |γB - γS| * ψB ≤
        (8 * (1 + M_A) * (C₁ + C₂) / Real.sqrt (N : ℝ)) * (σsq⁻¹ * cF ^ 2) * (s * cQ) :=
      mul_le_mul (hfp.1 k i) hψB_le hψB_nn (by positivity)
    have h3 : γS * |ψB - ψS| ≤
        (σsq⁻¹ * cF ^ 2) *
          (((8 * (1 + M_A) * (C₁ + C₂) + 2 * C₂) / Real.sqrt (N : ℝ)) * (s * cQ)) :=
      mul_le_mul hγS_le ((hfp.2 k m).trans
        (mul_le_mul_of_nonneg_left hQs_mm (by positivity))) (abs_nonneg _) (by positivity)
    have hcomb : (8 * (1 + M_A) * (C₁ + C₂) / Real.sqrt (N : ℝ)) * (σsq⁻¹ * cF ^ 2) * (s * cQ) +
        (σsq⁻¹ * cF ^ 2) *
          (((8 * (1 + M_A) * (C₁ + C₂) + 2 * C₂) / Real.sqrt (N : ℝ)) * (s * cQ)) =
        s * (σsq⁻¹ * cF ^ 2 * cQ *
          ((16 * (1 + M_A) * (C₁ + C₂) + 2 * C₂) / Real.sqrt (N : ℝ))) := by ring
    have h4 : |(γB - γS) * ψB + γS * (ψB - ψS)| ≤
        s * (σsq⁻¹ * cF ^ 2 * cQ *
          ((16 * (1 + M_A) * (C₁ + C₂) + 2 * C₂) / Real.sqrt (N : ℝ))) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hψB_nn, abs_of_nonneg hγS_nn]
      exact (add_le_add h2 h3).trans_eq hcomb
    exact ((abs_add_le _ _).trans (add_le_add hcov_bd h4)).trans_eq (by ring)
  have hsum_ω : (N : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m ≤
      (K : ℝ) * cDim * cΩ := by
    have hper_k : ∀ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m ≤ cDim * cΩ * (N : ℝ) :=
      fun k ↦ by
        calc ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m
            ≤ ∑ _i : Fin N, ∑ _m : Fin (n k), (cΩ / (N : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun m _ ↦
                (le_div_iff₀' hN_posR).2 (hΩ_le k i m)
          _ = (n k : ℝ) * cΩ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hN_posR.ne']
          _ ≤ (cDim * (N : ℝ)) * cΩ := mul_le_mul_of_nonneg_right (hn_le k) hcΩ
          _ = cDim * cΩ * (N : ℝ) := by ring
    have hall : ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m ≤
        (K : ℝ) * (cDim * cΩ * (N : ℝ)) :=
      (Finset.sum_le_sum fun k _ ↦ hper_k k).trans_eq (by simp [nsmul_eq_mul])
    calc (N : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m
        ≤ (N : ℝ)⁻¹ * ((K : ℝ) * (cDim * cΩ * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hall (inv_nonneg.2 hN_posR.le)
      _ = (K : ℝ) * cDim * cΩ := by field_simp [hN_posR.ne']
  set B : ℝ := 2 * (K : ℝ) * σsq⁻¹ ^ 2 * cΩ * cF ^ 4 * cQ ^ 2 / Real.sqrt (N : ℝ) +
    σsq⁻¹ * cF ^ 2 * cQ * ((16 * (1 + M_A) * (C₁ + C₂) + 2 * C₂) / Real.sqrt (N : ℝ))
  have hB_nn : 0 ≤ B := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hN_posR.le),
    abs_of_nonneg (inv_nonneg.2 hs_pos.le)]
  have hsum_abs : |∑ k : Fin K, (∑ i : Fin N, ∑ m : Fin (n k), Ω k i m *
        ∫ H, weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m ∂μ -
      ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m *
        cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k i *
        cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k m)| ≤
      (∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m) * (s * B) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [show Ω k i m * ∫ H, weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m ∂μ -
        Ω k i m * cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k i *
          cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k m =
        Ω k i m * (∫ H, weichselbergerGamma FR Ωtilde σsq Qs H k i *
          weichselbergerPsi FR Ωtilde σsq Qs H k m ∂μ -
          cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k i *
            cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Qs k m) by ring,
      abs_mul, abs_of_nonneg (hΩ_nn k i m)]
    exact mul_le_mul_of_nonneg_left (hterm_bd k i m) (hΩ_nn k i m)
  calc (N : ℝ)⁻¹ * (s⁻¹ * |∑ k : Fin K, _|)
      ≤ (N : ℝ)⁻¹ * (s⁻¹ * ((∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m) * (s * B))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.2 hs_pos.le))
          (inv_nonneg.2 hN_posR.le)
    _ = ((N : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), Ω k i m) * B := by
        field_simp [hs_pos.ne']
    _ ≤ ((K : ℝ) * cDim * cΩ) * B := mul_le_mul_of_nonneg_right hsum_ω hB_nn
    _ = C_tot / Real.sqrt (N : ℝ) := by dsimp only [B, C_tot]; ring

end PaperLib.InformationTheory

end
