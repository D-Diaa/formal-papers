module

public import PaperLib.InformationTheory.MimoCapacity.DeterministicEquivalent

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Stability and Thompson Multiplicative Contraction for CDS Deterministic Equivalents

Unitary transmit-basis reduction (`UT = 1`), algebraic linearity and monotonicity of `cdsRMat` and
`cdsXiGeneral`, abstract Thompson multiplicative fixed-point contraction, and quantitative scaling
contraction for the general-PSD Couillet–Debbah–Silverstein (CDS) fixed-point operator, under
standard Lean axioms.

## Main results

* `PaperLib.InformationTheory.cdsRMat_add`, `PaperLib.InformationTheory.cdsRMat_smul`,
  `PaperLib.InformationTheory.cdsRMat_sub_posSemidef`,
  `PaperLib.InformationTheory.cdsXiGeneral_smul_gamma`
  (`\label{lem:mimo-cds-linearity}`).
* `PaperLib.InformationTheory.ergodicJointSumRate_eq_unitary_conj`,
  `PaperLib.InformationTheory.cdsJointDE_eq_unitary_conj` (`\label{thm:mimo-unitary-reduction}`).
* `PaperLib.InformationTheory.mul_contraction_fixedPoint_bounds`,
  `PaperLib.InformationTheory.cdsGammaStep_mono`,
  `PaperLib.InformationTheory.cdsPsiGeneral_scale_ge`,
  `PaperLib.InformationTheory.cdsGammaStep_scale_le`,
  `PaperLib.InformationTheory.cdsGammaFixedPoint_bounds`
  (`\label{thm:mimo-thompson-contraction}`).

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
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace PaperLib.InformationTheory

/-! ### 1. Private algebraic and Loewner helper lemmas -/

private lemma posLogDet_unitary_conj {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.posLogDet (U * M * Uᴴ) = Matrix.posLogDet M := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 hU
  rw [Matrix.posLogDet_def, Matrix.posLogDet_def,
    show (1 : Matrix (Fin m) (Fin m) ℂ) + U * M * Uᴴ = U * (1 + M) * Uᴴ by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU],
    Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU, Matrix.det_one, one_mul]

private lemma inv_real_smul_posDef {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : P.PosDef) {c : ℝ} (hc : 0 < c) : ((c : ℂ) • P)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • P⁻¹ := by
  have : Invertible (c : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.2 hc.ne')
  rw [Matrix.inv_smul P (c : ℂ) ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit),
    invOf_eq_inv, Complex.ofReal_inv]

private lemma quad_le_of_le {L : ℕ} {A B : Matrix (Fin L) (Fin L) ℂ}
    (h : A ≤ B) (v : Fin L → ℂ) : (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  have hq := (Matrix.le_iff.1 h).re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ ((B - A) *ᵥ v)).re at hq
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hq; linarith

private lemma quad_inv_le_of_le {L : ℕ} {R₁ R₂ : Matrix (Fin L) (Fin L) ℂ}
    (hR₁ : R₁.PosSemidef) (hR₁₂ : (R₂ - R₁).PosSemidef) (v : Fin L → ℂ) :
    (star v ⬝ᵥ ((1 + R₂)⁻¹ *ᵥ v)).re ≤ (star v ⬝ᵥ ((1 + R₁)⁻¹ *ᵥ v)).re :=
  quad_le_of_le ((Matrix.PosDef.one.add_posSemidef hR₁).inv_le_inv (by
    rw [Matrix.le_iff]; simpa only [add_sub_add_left_eq_sub] using hR₁₂)) v

private lemma quad_inv_le_self {L : ℕ} {R : Matrix (Fin L) (Fin L) ℂ}
    (hR : R.PosSemidef) (v : Fin L → ℂ) :
    (star v ⬝ᵥ ((1 + R)⁻¹ *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  simpa only [add_zero, inv_one, Matrix.one_mulVec] using
    quad_inv_le_of_le Matrix.PosSemidef.zero (by simpa only [sub_zero] using hR) v

private lemma quad_inv_le_scale {L : ℕ} {R₁ R₂ : Matrix (Fin L) (Fin L) ℂ}
    (hR₁ : R₁.PosSemidef) {c : ℝ} (hc : 1 ≤ c)
    (hR : (R₂ - ((c⁻¹ : ℝ) : ℂ) • R₁).PosSemidef) (v : Fin L → ℂ) :
    (star v ⬝ᵥ ((1 + R₂)⁻¹ *ᵥ v)).re ≤ c * (star v ⬝ᵥ ((1 + R₁)⁻¹ *ᵥ v)).re := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hinv := ((Matrix.PosDef.one.add_posSemidef hR₁).smul
    (RCLike.ofReal_pos.2 (inv_pos.2 hc_pos))).inv_le_inv
      (show ((c⁻¹ : ℝ) : ℂ) • (1 + R₁) ≤ 1 + R₂ by
        rw [Matrix.le_iff, show (1 + R₂) - ((c⁻¹ : ℝ) : ℂ) • (1 + R₁) =
            (((1 - c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) + (R₂ - ((c⁻¹ : ℝ) : ℂ) • R₁) by
          rw [smul_add]; ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
          by_cases hab : a = b <;> simp [hab]; ring]
        exact (posSemidef_smul_real Matrix.PosSemidef.one
          (sub_nonneg.2 (inv_le_one_of_one_le₀ hc))).add hR)
  change (1 + R₂)⁻¹ ≤ (((c⁻¹ : ℝ) : ℂ) • (1 + R₁))⁻¹ at hinv
  rw [inv_real_smul_posDef (Matrix.PosDef.one.add_posSemidef hR₁) (inv_pos.2 hc_pos),
    inv_inv] at hinv
  simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] using
    quad_le_of_le hinv v

/-- Additivity of `cdsRMat` in the transmit-side parameter `ψ`. -/
theorem cdsRMat_add {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (σsq : ℝ)
    (ψ₁ ψ₂ : ∀ k, Fin (n k) → ℝ) : cdsRMat F Ω σsq (fun k m ↦ ψ₁ k m + ψ₂ k m) =
      cdsRMat F Ω σsq ψ₁ + cdsRMat F Ω σsq ψ₂ := by
  simp only [cdsRMat_def, ← smul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ext i j
  simp only [Matrix.add_apply, rank1Cov_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show ∑ m : Fin (n k), Ω k t m * (ψ₁ k m + ψ₂ k m) =
      (∑ m : Fin (n k), Ω k t m * ψ₁ k m) + ∑ m : Fin (n k), Ω k t m * ψ₂ k m by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring]
  push_cast; ring

/-- Scalar homogeneity of `cdsRMat` in the transmit-side parameter `ψ`. -/
theorem cdsRMat_smul {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq r : ℝ) (ψ : ∀ k, Fin (n k) → ℝ) :
    cdsRMat F Ω σsq (fun k m ↦ r * ψ k m) = (r : ℂ) • cdsRMat F Ω σsq ψ := by
  rw [cdsRMat_def, cdsRMat_def, smul_comm (r : ℂ) ((σsq⁻¹ : ℝ) : ℂ)]
  congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ext i j
  simp only [Matrix.smul_apply, rank1Cov_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← show r * ∑ m : Fin (n k), Ω k t m * ψ k m = ∑ m : Fin (n k), Ω k t m * (r * ψ k m) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring]
  push_cast; ring

/-- Loewner monotonicity of `cdsRMat` in the transmit-side parameter `ψ`. -/
theorem cdsRMat_sub_posSemidef {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 ≤ σsq)
    {ψ₁ ψ₂ : ∀ k, Fin (n k) → ℝ} (hψ : ∀ k m, ψ₂ k m ≤ ψ₁ k m) :
    (cdsRMat F Ω σsq ψ₁ - cdsRMat F Ω σsq ψ₂).PosSemidef := by
  rw [show cdsRMat F Ω σsq ψ₁ - cdsRMat F Ω σsq ψ₂ =
      cdsRMat F Ω σsq (fun k m ↦ ψ₁ k m - ψ₂ k m) from sub_eq_of_eq_add (by
        simpa only [sub_add_cancel] using cdsRMat_add F Ω σsq (fun k m ↦ ψ₁ k m - ψ₂ k m) ψ₂)]
  exact cdsRMat_posSemidef F hΩ hσ fun k m ↦ sub_nonneg.2 (hψ k m)

/-- Scalar homogeneity of `cdsXiGeneral` in `γ`. -/
theorem cdsXiGeneral_smul_gamma {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (r : ℝ) (γ : Fin K → Fin N → ℝ) (k : Fin K) :
    cdsXiGeneral UT Ω (fun k' i ↦ r * γ k' i) k = (r : ℂ) • cdsXiGeneral UT Ω γ k := by
  rw [cdsXiGeneral_def, cdsXiGeneral_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      cdsGain_smul, Complex.ofReal_mul]
  · simp [hij]

/-! ### 2. Unitary transmit-basis reduction (`UT = 1`) -/

/-- **Unitary transmit-basis invariance of `ergodicJointSumRate`**: absorbing the transmit
eigenbasis `UT k` into the transmit covariance via `Q k ↦ (UT k)ᴴ * Q k * UT k` reduces `UT` to `1`
pointwise across all channel realizations. -/
theorem ergodicJointSumRate_eq_unitary_conj {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    ergodicJointSumRate FR UT Ωtilde σsq Q =
      ergodicJointSumRate FR (fun _ ↦ 1) Ωtilde σsq (fun k ↦ (UT k)ᴴ * Q k * UT k) := by
  rw [ergodicJointSumRate_def, ergodicJointSumRate_def]
  refine integral_congr_ae (ae_of_all _ fun sample ↦ congrArg Matrix.posLogDet
    (congrArg ((σsq⁻¹ : ℂ) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)))
  rw [show weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) =
      weichselbergerChannel (FR k) 1 (Ωtilde k) (sample k) * (UT k)ᴴ by
    simp only [weichselbergerChannel_def, Matrix.conjTranspose_one, Matrix.mul_one],
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

private lemma cdsPsiGeneral_eq_unitary_conj {K N : ℕ} {n : Fin K → ℕ}
    {UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Ω : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    {γ : Fin K → Fin N → ℝ} (hγ : ∀ k i, 0 ≤ γ k i) : cdsPsiGeneral UT Ω Q γ =
      cdsPsiGeneral (fun _ ↦ 1) Ω (fun k ↦ (UT k)ᴴ * Q k * UT k) γ := by
  funext k m
  set Q' : ∀ k' : Fin K, Matrix (Fin (n k')) (Fin (n k')) ℂ := fun k' ↦ (UT k')ᴴ * Q k' * UT k'
  have hQ' : ∀ k', (Q' k').PosSemidef := fun k' ↦ (hQ k').conjTranspose_mul_mul_same (UT k')
  have hUU1 : (UT k)ᴴ * UT k = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 (hUT k)
  have hUU2 : UT k * (UT k)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 (hUT k)
  set D := cdsXiGeneral (fun _ ↦ 1) Ω γ k
  have hDQ'_unit : IsUnit (1 + D * Q' k) := by
    set S' := CFC.sqrt (Q' k)
    have hS'_h : S'ᴴ = S' := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Q' k))).1.eq
    have hSDS : (S' * D * S').PosSemidef := by
      simpa only [D, hS'_h] using
        (cdsXiGeneral_posSemidef (fun _ ↦ 1) hΩ hγ k).mul_mul_conjTranspose_same S'
    rw [← CFC.sqrt_mul_sqrt_self (Q' k) (hQ' k).nonneg, ← Matrix.mul_assoc,
      Matrix.isUnit_iff_isUnit_det, Matrix.det_one_add_mul_comm (D * S') S',
      ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mul_assoc]
    exact (Matrix.PosDef.one.add_posSemidef hSDS).isUnit
  have hinv_eq : (1 + cdsXiGeneral UT Ω γ k * Q k)⁻¹ = UT k * (1 + D * Q' k)⁻¹ * (UT k)ᴴ := by
    rw [show 1 + cdsXiGeneral UT Ω γ k * Q k = UT k * (1 + D * Q' k) * (UT k)ᴴ by
      rw [show cdsXiGeneral UT Ω γ k = UT k * D * (UT k)ᴴ by simp [D, cdsXiGeneral_def],
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU2]
      simp only [Q', Matrix.mul_assoc, hUU2, Matrix.mul_one]]
    refine Matrix.inv_eq_right_inv ?_; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (UT k)ᴴ (UT k), hUU1, Matrix.one_mul, ← Matrix.mul_assoc (1 + D * Q' k),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hDQ'_unit), Matrix.one_mul,
        hUU2]
  have hmat : Q k * (1 + cdsXiGeneral UT Ω γ k * Q k)⁻¹ =
      UT k * (Q' k * (1 + D * Q' k)⁻¹) * (UT k)ᴴ := by
    rw [hinv_eq, show Q k = UT k * (UT k)ᴴ * Q k by rw [hUU2, Matrix.one_mul]]
    simp only [Q', Matrix.mul_assoc]
  rw [(cdsPsiGeneral_eq_trace UT hΩ hQ hγ k m).1,
    (cdsPsiGeneral_eq_trace (fun _ ↦ 1) hΩ hQ' hγ k m).2 rfl, hmat,
    show (UT k).col m = UT k *ᵥ Pi.single m (1 : ℂ) by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply],
    show (UT k * (Q' k * (1 + D * Q' k)⁻¹) * (UT k)ᴴ) *ᵥ (UT k *ᵥ Pi.single m (1 : ℂ)) =
      UT k *ᵥ ((Q' k * (1 + D * Q' k)⁻¹) *ᵥ Pi.single m (1 : ℂ)) by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (UT k * (Q' k * (1 + D * Q' k)⁻¹)) (UT k)ᴴ (UT k),
        hUU1, Matrix.mul_one, ← Matrix.mulVec_mulVec],
    Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    show star (Pi.single m (1 : ℂ)) ᵥ* (UT k)ᴴ ᵥ* UT k = star (Pi.single m (1 : ℂ)) by
      rw [Matrix.vecMul_vecMul, hUU1, Matrix.vecMul_one]]
  simp [D, dotProduct, Matrix.mulVec, Pi.single_apply]

/-- **Unitary transmit-basis invariance of `cdsJointDE`**: absorbing unitary transmit eigenbases
`UT k` into the transmit covariances via `Q k ↦ (UT k)ᴴ * Q k * UT k` preserves both the CDS fixed
point and the deterministic equivalent sum-rate `cdsJointDE`. -/
theorem cdsJointDE_eq_unitary_conj {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ) {UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Ω : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    cdsJointDE FR UT Ω σsq Q =
      cdsJointDE FR (fun _ ↦ 1) Ω σsq (fun k ↦ (UT k)ᴴ * Q k * UT k) := by
  set Q' : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦ (UT k)ᴴ * Q k * UT k
  have hγ_nn := cdsGammaFixedPoint_nonneg FR UT hΩ hσ Q
  have hγ_eq : cdsGammaFixedPoint FR UT Ω σsq Q = cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q' :=
    (existsUnique_cdsGammaFixedPoint FR (fun _ ↦ 1) hΩ hσ Q').unique ⟨hγ_nn, fun k i ↦ by
        have hfp := cdsGammaFixedPoint_eq FR UT hΩ hσ Q k i
        rwa [cdsPsiFixedPoint_def, cdsPsiGeneral_eq_unitary_conj hUT hΩ hQ hγ_nn] at hfp⟩
      ⟨cdsGammaFixedPoint_nonneg FR (fun _ ↦ 1) hΩ hσ Q',
        cdsGammaFixedPoint_eq FR (fun _ ↦ 1) hΩ hσ Q'⟩
  have hψ_eq : cdsPsiFixedPoint FR UT Ω σsq Q = cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Q' := by
    rw [cdsPsiFixedPoint_def, cdsPsiFixedPoint_def,
      cdsPsiGeneral_eq_unitary_conj hUT hΩ hQ hγ_nn, hγ_eq]
  rw [cdsJointDE_def, cdsJointDE_def, hψ_eq, hγ_eq]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hUU2 : UT k * (UT k)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 (hUT k)
  rw [show cdsXiGeneral UT Ω (cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q') k * Q k =
      UT k * (cdsXiGeneral (fun _ ↦ 1) Ω (cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q') k * Q' k) *
        (UT k)ᴴ by
      simp only [cdsXiGeneral_def, Q', Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, hUU2],
    posLogDet_unitary_conj (hUT k)]

/-! ### 3. Abstract multiplicative fixed-point contraction (Thompson contraction) -/

/-- **Abstract multiplicative (Thompson) fixed-point stability bound**: if a monotone operator `T`
on nonnegative functions satisfies `T γStar = γStar` and multiplicative subhomogeneity
`T (c • x) ≤ (1 + θ (c - 1)) • T x` at `γStar` and `γBar` with `ρ * θ < 1`, and `γBar` is a
multiplicative `ρ`-approximate fixed point comparable to `γStar`, then `γBar` lies within the
multiplicative factor `αInf = 1 + (ρ - 1) / (1 - ρ * θ)` of `γStar`. -/
theorem mul_contraction_fixedPoint_bounds {α : Type*}
    {T : (α → ℝ) → (α → ℝ)} {γStar γBar : α → ℝ} {θ ρ α₀ : ℝ}
    (hT_mono : ∀ x y, (∀ a, 0 ≤ x a) → (∀ a, 0 ≤ y a) → (∀ a, x a ≤ y a) → ∀ a, T x a ≤ T y a)
    (hγStar_nn : ∀ a, 0 ≤ γStar a) (hγBar_nn : ∀ a, 0 ≤ γBar a) (hfp : T γStar = γStar)
    (hθ₀ : 0 ≤ θ) (hρ₁ : 1 ≤ ρ) (hρθ : ρ * θ < 1)
    (happrox : ∀ a, ρ⁻¹ * T γBar a ≤ γBar a ∧ γBar a ≤ ρ * T γBar a)
    (hinit : 1 ≤ α₀ ∧ ∀ a, γBar a ≤ α₀ * γStar a ∧ γStar a ≤ α₀ * γBar a)
    (hscale_star : ∀ c : ℝ, 1 ≤ c →
      ∀ a, T (fun b ↦ c * γStar b) a ≤ (1 + θ * (c - 1)) * T γStar a)
    (hscale_bar : ∀ c : ℝ, 1 ≤ c → ∀ a, T (fun b ↦ c * γBar b) a ≤ (1 + θ * (c - 1)) * T γBar a) :
    let αInf : ℝ := 1 + (ρ - 1) / (1 - ρ * θ)
    ∀ a, αInf⁻¹ * γStar a ≤ γBar a ∧ γBar a ≤ αInf * γStar a := by
  intro αInf; have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ₁
  have h1mρθ : 0 < 1 - ρ * θ := sub_pos.2 hρθ
  have hαInf_ge : 1 ≤ αInf := by
    dsimp only [αInf]; linarith [div_nonneg (sub_nonneg.2 hρ₁) h1mρθ.le]
  have hαInf_pos : 0 < αInf := lt_of_lt_of_le zero_lt_one hαInf_ge
  let αSeq : ℕ → ℝ := fun t ↦ αInf + (ρ * θ) ^ t * (max α₀ αInf - αInf)
  have hαSeq_ge (t : ℕ) : 1 ≤ αSeq t := by
    dsimp only [αSeq]; linarith [mul_nonneg (pow_nonneg (mul_nonneg hρ_pos.le hθ₀) t)
      (sub_nonneg.2 (le_max_right α₀ αInf))]
  have hαSeq_rec (t : ℕ) : αSeq (t + 1) = ρ * (1 + θ * (αSeq t - 1)) := by
    dsimp only [αSeq, αInf]; field_simp [h1mρθ.ne']; ring
  have hind : ∀ t a, γBar a ≤ αSeq t * γStar a ∧ γStar a ≤ αSeq t * γBar a := by
    intro t; induction t with
    | zero =>
      intro a; rw [show αSeq 0 = max α₀ αInf by simp [αSeq]]
      exact ⟨(hinit.2 a).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hγStar_nn a)),
        (hinit.2 a).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hγBar_nn a))⟩
    | succ t ih =>
      intro a; have hc1 := hαSeq_ge t; have hc0 : 0 ≤ αSeq t := le_trans zero_le_one hc1
      refine ⟨?_, ?_⟩
      · have hT1 := hT_mono γBar (fun b ↦ αSeq t * γStar b) hγBar_nn
          (fun b ↦ mul_nonneg hc0 (hγStar_nn b)) (fun b ↦ (ih b).1) a
        have hT2 : T (fun b ↦ αSeq t * γStar b) a ≤ (1 + θ * (αSeq t - 1)) * γStar a := by
          simpa only [hfp] using hscale_star (αSeq t) hc1 a
        have := mul_le_mul_of_nonneg_left (hT1.trans hT2) hρ_pos.le
        have := (happrox a).2; rw [hαSeq_rec t]; linarith
      · have hT1 := hT_mono γStar (fun b ↦ αSeq t * γBar b) hγStar_nn
          (fun b ↦ mul_nonneg hc0 (hγBar_nn b)) (fun b ↦ (ih b).2) a
        have hT_le_ρ : T γBar a ≤ ρ * γBar a := by
          have h := mul_le_mul_of_nonneg_left (happrox a).1 hρ_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul] at h
        have h1 := hT1.trans (hscale_bar (αSeq t) hc1 a)
        have h2 := mul_le_mul_of_nonneg_left hT_le_ρ
          (add_nonneg zero_le_one (mul_nonneg hθ₀ (sub_nonneg.2 hc1)))
        rw [(congrFun hfp a).symm, hαSeq_rec t]; linarith
  have htend : Tendsto αSeq atTop (𝓝 αInf) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hρ_pos.le hθ₀) hρθ).mul_const
        (max α₀ αInf - αInf))
  intro a
  refine ⟨?_, ge_of_tendsto (htend.mul_const (γStar a)) (Eventually.of_forall fun t ↦ (hind t a).1)⟩
  have h := mul_le_mul_of_nonneg_left (ge_of_tendsto (htend.mul_const (γBar a))
    (Eventually.of_forall fun t ↦ (hind t a).2)) (inv_nonneg.2 hαInf_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hαInf_pos.ne', one_mul] at h

/-! ### 4. CDS operator monotonicity, scaling contraction, and fixed-point bounds -/

/-- **Monotonicity of `cdsGammaStep`**: for `0 ≤ Ω`, `0 < σsq`, and `0 ≤ γ₁ ≤ γ₂`,
`cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γ₁ k i ≤ cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γ₂ k i`. -/
theorem cdsGammaStep_mono {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {Ω : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    {γ₁ γ₂ : Fin K → Fin N → ℝ} (hγ₁ : ∀ k i, 0 ≤ γ₁ k i) (hle : ∀ k i, γ₁ k i ≤ γ₂ k i)
    (k : Fin K) (i : Fin N) : cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γ₁ k i ≤
      cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γ₂ k i := by
  rw [cdsGammaStep_def, cdsGammaStep_def, cdsPsiMat_def, cdsPsiMat_def]
  exact mul_le_mul_of_nonneg_left (quad_inv_le_of_le
    (cdsRMat_posSemidef FR hΩ hσ.le (cdsPsiGeneral_nonneg (fun _ ↦ 1) hΩ Q
      fun k' i' ↦ le_trans (hγ₁ k' i') (hle k' i')))
    (cdsRMat_sub_posSemidef FR hΩ hσ.le (cdsPsiGeneral_antitone (fun _ ↦ 1) hΩ Q hγ₁ hle))
    ((FR k).col i)) (inv_nonneg.2 hσ.le)

/-- **Quantitative multiplicative scaling lower bound for `cdsPsiGeneral`**: when
`0 ⪯ Q k ⪯ cQ • 1` and `cdsGain Ω γ k m ≤ cG`, scaling `γ` by `α ≥ 1` decreases
`cdsPsiGeneral (fun _ ↦ 1) Ω Q γ k m` by at most the factor `β⁻¹` with
`β = 1 + (M / (1 + M)) * (α - 1)` and `M = cQ * cG`. -/
theorem cdsPsiGeneral_scale_ge {K N : ℕ} {n : Fin K → ℕ}
    {Ω : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    {cQ : ℝ} (hcQ : 0 ≤ cQ)
    (hQ_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef)
    {γ : Fin K → Fin N → ℝ} (hγ_nn : ∀ k i, 0 ≤ γ k i)
    {cG : ℝ} (hcG : 0 ≤ cG) (hgain_le : ∀ k m, cdsGain Ω γ k m ≤ cG) {α : ℝ} (hα : 1 ≤ α) :
    let M : ℝ := cQ * cG; let β : ℝ := 1 + (M / (1 + M)) * (α - 1)
    ∀ k m, β⁻¹ * cdsPsiGeneral (fun _ ↦ 1) Ω Q γ k m ≤
      cdsPsiGeneral (fun _ ↦ 1) Ω Q (fun k' i ↦ α * γ k' i) k m := by
  intro M β k m; have hM_nn : 0 ≤ M := mul_nonneg hcQ hcG; have h1M_pos : 0 < 1 + M := by linarith
  have hβ_ge : 1 ≤ β := by
    dsimp only [β]; linarith [mul_nonneg (div_nonneg hM_nn h1M_pos.le) (sub_nonneg.2 hα)]
  set S := CFC.sqrt (Q k); set Ξ := cdsXiGeneral (fun _ ↦ 1) Ω γ k; set A := S * Ξ * S
  set w := S *ᵥ (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ).col m
  have hS_sq : S * S = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ k).nonneg
  have hS_h : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Q k))).1.eq
  have hA_psd : A.PosSemidef := by
    simpa only [A, hS_h] using
      (cdsXiGeneral_posSemidef (fun _ ↦ 1) hΩ hγ_nn k).mul_mul_conjTranspose_same S
  have hA_le_M : ((M : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - A).PosSemidef := by
    have hΞ_le : ((cG : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Ξ).PosSemidef := by
      rw [show (cG : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Ξ =
          Matrix.diagonal fun j : Fin (n k) ↦ ((cG - cdsGain Ω γ k j : ℝ) : ℂ) by
        simp only [Ξ, cdsXiGeneral_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        ext a b; by_cases hab : a = b <;> simp [hab]]
      exact Matrix.posSemidef_diagonal_iff.2 fun j ↦
        RCLike.ofReal_nonneg.2 (sub_nonneg.2 (hgain_le k j))
    rw [show (M : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - A =
        (cG : ℂ) • ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k) +
          S * ((cG : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Ξ) * S by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS_sq,
        smul_sub, smul_smul, show (M : ℂ) = (cG : ℂ) * (cQ : ℂ) by
          dsimp only [M]; push_cast; ring]; abel]
    exact (posSemidef_smul_real (hQ_le k) hcG).add
      (by simpa only [hS_h] using hΞ_le.mul_mul_conjTranspose_same S)
  have hinv_le := (Matrix.PosDef.one.add_posSemidef
    (posSemidef_smul_real hA_psd (lt_of_lt_of_le zero_lt_one hα).le)).inv_le_inv (by
      rw [Matrix.le_iff, show (β : ℂ) • (1 + A) - (1 + (α : ℂ) • A) =
          (((α - 1) / (1 + M) : ℝ) : ℂ) •
            ((M : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - A) by
        have h1 : (β : ℂ) - 1 = (((α - 1) / (1 + M) : ℝ) : ℂ) * (M : ℂ) := by
          dsimp only [β]; push_cast; field_simp [h1M_pos.ne']; ring
        have h2 : (α : ℂ) - (β : ℂ) = (((α - 1) / (1 + M) : ℝ) : ℂ) := by
          dsimp only [β]; push_cast; field_simp [h1M_pos.ne']; ring
        ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        by_cases hab : a = b
        · subst hab; simp only [ite_true]; linear_combination h1 - A a a * h2
        · simp only [hab, ite_false, mul_zero, zero_add, zero_sub]
          linear_combination -(A a b * h2)]
      exact posSemidef_smul_real hA_le_M (div_nonneg (sub_nonneg.2 hα) h1M_pos.le))
  rw [inv_real_smul_posDef (Matrix.PosDef.one.add_posSemidef hA_psd)
    (lt_of_lt_of_le zero_lt_one hβ_ge)] at hinv_le
  have hquad := quad_le_of_le hinv_le w
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hquad
  simp only [cdsPsiGeneral_def]
  rwa [show S * cdsXiGeneral (fun _ ↦ 1) Ω (fun k' i ↦ α * γ k' i) k * S = (α : ℂ) • A by
    rw [cdsXiGeneral_smul_gamma, Matrix.mul_smul, Matrix.smul_mul]]

/-- **Quantitative multiplicative scaling contraction for `cdsGammaStep`**: under the uniform
bounds `0 ⪯ Q k ⪯ cQ • 1` and `cdsGain Ω γ k m ≤ cG`, for any `α ≥ 1`,
`cdsGammaStep ... (α • γ) ≤ β • cdsGammaStep ... γ` with `β = 1 + (M / (1 + M)) * (α - 1)` and
`M = cQ * cG`. -/
theorem cdsGammaStep_scale_le {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {Ω : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    {cQ : ℝ} (hcQ : 0 ≤ cQ)
    (hQ_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef)
    {γ : Fin K → Fin N → ℝ} (hγ_nn : ∀ k i, 0 ≤ γ k i)
    {cG : ℝ} (hcG : 0 ≤ cG) (hgain_le : ∀ k m, cdsGain Ω γ k m ≤ cG) {α : ℝ} (hα : 1 ≤ α) :
    let M : ℝ := cQ * cG; let β : ℝ := 1 + (M / (1 + M)) * (α - 1)
    ∀ k i, cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q (fun k' i' ↦ α * γ k' i') k i ≤
      β * cdsGammaStep FR (fun _ ↦ 1) Ω σsq Q γ k i := by
  intro M β k i; have hM_nn : 0 ≤ M := mul_nonneg hcQ hcG; have h1M : 0 ≤ 1 + M := by linarith
  have hβ_ge : 1 ≤ β := by
    dsimp only [β]; linarith [mul_nonneg (div_nonneg hM_nn h1M) (sub_nonneg.2 hα)]
  have hR_sub : (cdsRMat FR Ω σsq (cdsPsiGeneral (fun _ ↦ 1) Ω Q (fun k' i' ↦ α * γ k' i')) -
      ((β⁻¹ : ℝ) : ℂ) • cdsRMat FR Ω σsq (cdsPsiGeneral (fun _ ↦ 1) Ω Q γ)).PosSemidef := by
    rw [← cdsRMat_smul]; exact cdsRMat_sub_posSemidef FR hΩ hσ.le
      (cdsPsiGeneral_scale_ge hΩ hQ hcQ hQ_le hγ_nn hcG hgain_le hα)
  have hq := quad_inv_le_scale
    (cdsRMat_posSemidef FR hΩ hσ.le (cdsPsiGeneral_nonneg (fun _ ↦ 1) hΩ Q hγ_nn)) hβ_ge hR_sub
    ((FR k).col i)
  rw [cdsGammaStep_def, cdsGammaStep_def, cdsPsiMat_def, cdsPsiMat_def]
  have := mul_le_mul_of_nonneg_left hq (inv_nonneg.2 hσ.le); linarith

/-- **Two-sided coordinatewise bounds for `cdsGammaFixedPoint`**: whenever the receive covariance
matrix `R = cdsRMat FR Ω σsq ψ*` satisfies `0 ⪯ R ⪯ M_R • 1`, each coordinate `γ*_{k,i}` satisfies
`σsq⁻¹ * (1 + M_R)⁻¹ * ‖f_{k,i}‖² ≤ γ*_{k,i} ≤ σsq⁻¹ * ‖f_{k,i}‖²`. -/
theorem cdsGammaFixedPoint_bounds {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {Ω : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    {M_R : ℝ} (hMR : 0 ≤ M_R) (hR_le : ((M_R : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) -
      cdsRMat FR Ω σsq (cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Q)).PosSemidef) :
    ∀ k i, σsq⁻¹ * (1 + M_R)⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re ≤
          cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q k i ∧
        cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q k i ≤
          σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ (FR k).col i).re := by
  intro k i; set R := cdsRMat FR Ω σsq (cdsPsiFixedPoint FR (fun _ ↦ 1) Ω σsq Q)
  have hR_psd := cdsRMat_posSemidef FR hΩ hσ.le (cdsPsiFixedPoint_nonneg FR (fun _ ↦ 1) hΩ hσ Q)
  rw [show cdsGammaFixedPoint FR (fun _ ↦ 1) Ω σsq Q k i =
      σsq⁻¹ * (star ((FR k).col i) ⬝ᵥ ((1 + R)⁻¹ *ᵥ (FR k).col i)).re by
    simpa only [R, cdsPsiMat_def] using cdsGammaFixedPoint_eq FR (fun _ ↦ 1) hΩ hσ Q k i]
  have hinv_low := (Matrix.PosDef.one.add_posSemidef hR_psd).inv_le_inv (by
    rw [Matrix.le_iff, show ((1 + M_R : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - (1 + R) =
        (M_R : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - R by
      ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one]; by_cases hab : a = b <;> simp [hab]]
    exact hR_le : (1 + R) ≤ ((1 + M_R : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))
  rw [inv_real_smul_posDef Matrix.PosDef.one (by linarith : 0 < 1 + M_R), inv_one] at hinv_low
  have hq_low := quad_le_of_le hinv_low ((FR k).col i)
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul] at hq_low
  refine ⟨?_, mul_le_mul_of_nonneg_left (quad_inv_le_self hR_psd _) (inv_nonneg.2 hσ.le)⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq_low (inv_nonneg.2 hσ.le)

/-! ### 5. Concrete `Fin 2` stability witness -/

/-- **Concrete `Fin 2` CDS stability witness**: on a symmetric two-user `2 × 2` system with
Hadamard unitary transmit eigenbases `UT` and transmit covariance `Q k = (2 / 3) • I₂`, verifies
unitary transmit-basis invariance `cdsJointDE_eq_unitary_conj` and
`ergodicJointSumRate_eq_unitary_conj`. -/
private theorem exists_cdsStability_witness :
    Nontrivial (Fin 2) ∧
      let FR : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
      let Ω : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 1]]
      let U : Matrix (Fin 2) (Fin 2) ℂ :=
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]]
      let UT : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ U
      let Q : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ ((2 / 3 : ℝ) : ℂ) • 1
      cdsJointDE FR UT Ω 1 Q = cdsJointDE FR (fun _ ↦ 1) Ω 1 (fun k ↦ (UT k)ᴴ * Q k * UT k) ∧
        ergodicJointSumRate FR UT Ω 1 Q =
          ergodicJointSumRate FR (fun _ ↦ 1) Ω 1 (fun k ↦ (UT k)ᴴ * Q k * UT k) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set FR : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  set Ω : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 1]]
  set U : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]]
  set UT : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ U
  set Q : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ ((2 / 3 : ℝ) : ℂ) • 1
  have hΩ : ∀ k i m, 0 ≤ Ω k i m := fun k i m ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases m <;> norm_num [Ω]
  have hQ : ∀ k, (Q k).PosSemidef :=
    fun _ ↦ posSemidef_smul_real Matrix.PosSemidef.one (by norm_num)
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2⁻¹ : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun _ ↦ by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [UT, U, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      ring_nf <;> norm_num [hsq2]
  exact ⟨cdsJointDE_eq_unitary_conj FR hUT hΩ zero_lt_one hQ,
    ergodicJointSumRate_eq_unitary_conj FR UT Ω 1 Q⟩

end PaperLib.InformationTheory

end
