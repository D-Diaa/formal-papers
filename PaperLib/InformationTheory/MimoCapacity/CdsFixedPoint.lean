module

public import PaperLib.InformationTheory.MimoCapacity.ResolventCalculus
public import PaperLib.InformationTheory.MimoCapacity.Yates
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Defs.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Couillet–Debbah–Silverstein Fixed-Point Systems via Yates Interference Theory

This module develops deterministic-equivalent fixed-point theory for both the diagonalized
and general positive-semidefinite Couillet–Debbah–Silverstein (CDS) multi-user MIMO systems,
proving global existence, uniqueness, and Picard/cyclic convergence via Yates standard interference
functions (`InformationTheory.IsYatesStandardInterference`).

## Main declarations

* **Diagonal CDS system**:
  `InformationTheory.cdsGain`, `InformationTheory.cdsDiagPsi`, `InformationTheory.cdsRMat`,
  `InformationTheory.cdsPsiMat`, `InformationTheory.CdsActiveCol`,
  `InformationTheory.cdsExtendActive`, `InformationTheory.cdsInterference`,
  `InformationTheory.isYates_cdsInterference`, `InformationTheory.cdsDiagFixedPoint`,
  `InformationTheory.cdsDiagPsiFixedPoint`, `InformationTheory.existsUnique_cdsDiagFixedPoint`,
  `InformationTheory.cdsDiagStep`, `InformationTheory.tendsto_cdsDiagPicard`, and
  `InformationTheory.tendsto_cdsDiagCyclic`.
* **General-PSD CDS system**:
  `InformationTheory.cdsXiGeneral`, `InformationTheory.cdsPsiGeneral`,
  `InformationTheory.cdsPsiGeneral_eq_trace`, `InformationTheory.cdsPsiGeneral_nonneg`,
  `InformationTheory.cdsPsiGeneral_antitone`, `InformationTheory.cdsPsiGeneral_scalable_lower`,
  `InformationTheory.cdsPsiGeneral_continuousOn`,
  `InformationTheory.cdsPsiGeneral_eq_of_diagonal`, `InformationTheory.cdsGammaMap`,
  `InformationTheory.isYates_cdsGammaMap`, `InformationTheory.cdsGammaFixedPoint`,
  `InformationTheory.cdsPsiFixedPoint`, `InformationTheory.existsUnique_cdsGammaFixedPoint`,
  `InformationTheory.cdsGammaStep`, `InformationTheory.tendsto_cdsPicard`,
  `InformationTheory.tendsto_cdsCyclic_prod`,
  `InformationTheory.cdsGammaFixedPoint_eq_of_diagonal`, and
  `InformationTheory.cdsPsiFixedPoint_eq_of_diagonal`.
* **Concrete `Fin 2` witness**: `InformationTheory.exists_cdsFixedPoint_witness`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace InformationTheory

/-! ### 1. Private helper lemmas for matrix scalability, Loewner order, and quadratic forms -/

private lemma posSemidef_of_inv_le_one {L : ℕ} {R : Matrix (Fin L) (Fin L) ℂ}
    (hR : R.PosSemidef) : ((1 : Matrix (Fin L) (Fin L) ℂ) - (1 + R)⁻¹).PosSemidef := by
  have hdiff : ((1 + R) - (1 : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).PosSemidef := by
    simpa only [one_smul, add_sub_cancel_left] using hR
  simpa only [inv_one, Complex.ofReal_one, one_smul] using
    posSemidef_sub_smul_one_of_inv_le (Matrix.PosDef.one.add_posSemidef hR) zero_lt_one hdiff

private lemma cds_inv_scale_sub_posDef {L : ℕ} {R : Matrix (Fin L) (Fin L) ℂ}
    (hR : R.PosSemidef) {r : ℝ} (hr : 1 < r) :
    ((r : ℂ) • (1 + R)⁻¹ - (1 + ((r⁻¹ : ℝ) : ℂ) • R)⁻¹).PosDef := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  set Rr : Matrix (Fin L) (Fin L) ℂ := ((r⁻¹ : ℝ) : ℂ) • R
  have hRr : Rr.PosSemidef := posSemidef_smul_real hR (inv_nonneg.2 hr_pos.le)
  have h1R : (1 + R).PosDef := Matrix.PosDef.one.add_posSemidef hR
  have h1Rr : (1 + Rr).PosDef := Matrix.PosDef.one.add_posSemidef hRr
  have h1R_inv : (1 + R)⁻¹ * (1 + R) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1R.isUnit)
  have h1Rr_inv : (1 + Rr) * (1 + Rr)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1Rr.isUnit)
  have hprod : (1 + Rr) * (1 + R) =
      1 + ((1 + r⁻¹ : ℝ) : ℂ) • R + ((r⁻¹ : ℝ) : ℂ) • (R * R) := by
    ext i j
    simp only [Rr, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_inv]
    ring
  have hRR : (R * R).PosSemidef := by
    simpa only [hR.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose R
  have hprod_inv_pd : ((1 + R)⁻¹ * (1 + Rr)⁻¹).PosDef := by
    have hpd : ((1 + Rr) * (1 + R)).PosDef := by
      rw [hprod]
      exact (Matrix.PosDef.one.add_posSemidef
        (posSemidef_smul_real hR (by linarith [inv_nonneg.2 hr_pos.le]))).add_posSemidef
        (posSemidef_smul_real hRR (inv_nonneg.2 hr_pos.le))
    simpa only [Matrix.mul_inv_rev] using hpd.inv
  have hdiff : (r : ℂ) • (1 + Rr) - (1 + R) =
      ((r - 1 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    rw [smul_add, smul_smul, Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hr_pos.ne'), one_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; split_ifs <;> ring
  have hident : (r : ℂ) • (1 + R)⁻¹ - (1 + Rr)⁻¹ =
      ((r - 1 : ℝ) : ℂ) • ((1 + R)⁻¹ * (1 + Rr)⁻¹) := by
    calc (r : ℂ) • (1 + R)⁻¹ - (1 + Rr)⁻¹
        = (1 + R)⁻¹ * ((r : ℂ) • (1 + Rr) - (1 + R)) * (1 + Rr)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
            h1Rr_inv, Matrix.mul_one, h1R_inv, Matrix.one_mul]
      _ = ((r - 1 : ℝ) : ℂ) • ((1 + R)⁻¹ * (1 + Rr)⁻¹) := by
          rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hident]; exact hprod_inv_pd.smul (RCLike.ofReal_pos.2 (sub_pos.2 hr))

private lemma cds_quad_inv_strict_scalable {L : ℕ} {R : Matrix (Fin L) (Fin L) ℂ}
    (hR : R.PosSemidef) {r : ℝ} (hr : 1 < r) {v : Fin L → ℂ} (hv : v ≠ 0) :
    (star v ⬝ᵥ ((1 + ((r⁻¹ : ℝ) : ℂ) • R)⁻¹ *ᵥ v)).re <
      r * (star v ⬝ᵥ ((1 + R)⁻¹ *ᵥ v)).re := by
  have hpos := (RCLike.pos_iff.1 ((cds_inv_scale_sub_posDef hR hr).re_dotProduct_pos hv)).1
  change 0 < (star v ⬝ᵥ (((r : ℂ) • (1 + R)⁻¹ - (1 + ((r⁻¹ : ℝ) : ℂ) • R)⁻¹) *ᵥ v)).re at hpos
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    smul_eq_mul, Complex.re_ofReal_mul] at hpos
  linarith

private lemma cds_quad_inv_le_of_le {L : ℕ} {R₁ R₂ : Matrix (Fin L) (Fin L) ℂ}
    (hR₁ : R₁.PosSemidef) (hR₁₂ : (R₂ - R₁).PosSemidef) (v : Fin L → ℂ) :
    (star v ⬝ᵥ ((1 + R₂)⁻¹ *ᵥ v)).re ≤ (star v ⬝ᵥ ((1 + R₁)⁻¹ *ᵥ v)).re := by
  have hle : (1 + R₁) ≤ (1 + R₂) := by
    rw [Matrix.le_iff]; simpa only [add_sub_add_left_eq_sub] using hR₁₂
  have hquad :=
    (Matrix.le_iff.1 ((Matrix.PosDef.one.add_posSemidef hR₁).inv_le_inv hle)).re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ (((1 + R₁)⁻¹ - (1 + R₂)⁻¹) *ᵥ v)).re at hquad
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hquad
  linarith

private lemma col_dotProduct_inv_posSemidef_le_self {L : ℕ} {M : Matrix (Fin L) (Fin L) ℂ}
    (hM_psd : M.PosSemidef) (hM_le : (1 - M).PosSemidef) (v : Fin L → ℂ) :
    0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re ∧ (star v ⬝ᵥ (M *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  refine ⟨hM_psd.re_dotProduct_nonneg v, ?_⟩
  have hq := hM_le.re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ ((1 - M) *ᵥ v)).re at hq
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at hq
  linarith

private lemma continuous_real_div_one_add_mul {α : Type*} [TopologicalSpace α]
    (p : ℝ) (hp : 0 ≤ p) {f : α → ℝ} {s : Set α} (hf_cont : ContinuousOn f s)
    (hf_nonneg : ∀ x ∈ s, 0 ≤ f x) :
    ContinuousOn (fun x ↦ p / (1 + p * f x)) s :=
  ContinuousOn.div continuousOn_const
    (continuousOn_const.add (continuousOn_const.mul hf_cont))
    fun x hx ↦ (by nlinarith [hf_nonneg x hx] : 0 < 1 + p * f x).ne'

private lemma cds_re_dotProduct_conjTranspose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (M : Matrix m m ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((Aᴴ * M * A) *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private lemma continuousOn_matrix_inv_of_det_ne_zero {L : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} {A : X → Matrix (Fin L) (Fin L) ℂ} (hA : ContinuousOn A s)
    (hdet : ∀ x ∈ s, (A x).det ≠ 0) : ContinuousOn (fun x ↦ (A x)⁻¹) s := fun x hx ↦
  (continuousAt_matrix_inv (A x)
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hdet x hx))).comp_continuousWithinAt
    (hA x hx)


private lemma continuousOn_quad_inv {L : ℕ} {X : Type*} [TopologicalSpace X] {s : Set X}
    {M : X → Matrix (Fin L) (Fin L) ℂ} (hM : ContinuousOn M s)
    (hdet : ∀ x ∈ s, (M x).det ≠ 0) (v w : Fin L → ℂ) :
    ContinuousOn (fun x ↦ (star w ⬝ᵥ ((M x)⁻¹ *ᵥ v)).re) s := by
  have hinv := continuousOn_matrix_inv_of_det_ne_zero hM hdet
  refine Complex.continuous_re.comp_continuousOn ?_
  simp only [dotProduct, Matrix.mulVec]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.mul continuousOn_const
    (continuousOn_finsetSum Finset.univ fun j _ ↦ ContinuousOn.mul ?_ continuousOn_const)
  exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hinv

/-! ### 2. Diagonal Couillet–Debbah–Silverstein (CDS) Yates system -/

/-- Weighted interference gain `∑ i, Ω k i m * γ k i` experienced by transmit eigenmode `m` of
user `k` under the diagonalized Weichselberger channel coupling profile `Ω`. -/
def cdsGain {K N : ℕ} {n : Fin K → ℕ} (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (γ : Fin K → Fin N → ℝ) (k : Fin K) (m : Fin (n k)) : ℝ :=
  ∑ i : Fin N, Ω k i m * γ k i

/-- Definitional unfolding lemma for `InformationTheory.cdsGain`. -/
theorem cdsGain_def {K N : ℕ} {n : Fin K → ℕ} (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (γ : Fin K → Fin N → ℝ) (k : Fin K) (m : Fin (n k)) :
    cdsGain Ω γ k m = ∑ i : Fin N, Ω k i m * γ k i := rfl

/-- Evaluation lemma for `InformationTheory.cdsGain`. -/
@[simp]
theorem cdsGain_apply {K N : ℕ} {n : Fin K → ℕ} (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (γ : Fin K → Fin N → ℝ) (k : Fin K) (m : Fin (n k)) :
    cdsGain Ω γ k m = ∑ i : Fin N, Ω k i m * γ k i := rfl

/-- Nonnegativity of `InformationTheory.cdsGain` for nonnegative `Ω` and `γ`. -/
theorem cdsGain_nonneg {K N : ℕ} {n : Fin K → ℕ} {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {γ : Fin K → Fin N → ℝ} (hγ : ∀ k i, 0 ≤ γ k i)
    (k : Fin K) (m : Fin (n k)) : 0 ≤ cdsGain Ω γ k m :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΩ k i m) (hγ k i)

/-- Componentwise monotonicity of `InformationTheory.cdsGain` in `γ` for nonnegative `Ω`. -/
theorem cdsGain_monotone {K N : ℕ} {n : Fin K → ℕ} {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {γ₁ γ₂ : Fin K → Fin N → ℝ} (hγ : ∀ k i, γ₁ k i ≤ γ₂ k i)
    (k : Fin K) (m : Fin (n k)) : cdsGain Ω γ₁ k m ≤ cdsGain Ω γ₂ k m :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hγ k i) (hΩ k i m)

/-- Homogeneity of `InformationTheory.cdsGain` under scalar multiplication of `γ`. -/
theorem cdsGain_smul {K N : ℕ} {n : Fin K → ℕ} (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (r : ℝ) (γ : Fin K → Fin N → ℝ) (k : Fin K) (m : Fin (n k)) :
    cdsGain Ω (fun k' i ↦ r * γ k' i) k m = r * cdsGain Ω γ k m := by
  simp only [cdsGain_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma continuous_cdsGain {K N : ℕ} {n : Fin K → ℕ}
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (k : Fin K) (m : Fin (n k)) :
    Continuous (fun γ : Fin K → Fin N → ℝ ↦ cdsGain Ω γ k m) := by
  simp only [cdsGain_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp (continuous_apply k))

/-- Diagonal CDS transmit-side auxiliary variable
`ψ_{k,m} = p_{k,m} / (1 + p_{k,m} * cdsGain Ω γ k m)`. -/
def cdsDiagPsi {K N : ℕ} {n : Fin K → ℕ} (p : ∀ k, Fin (n k) → ℝ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (γ : Fin K → Fin N → ℝ)
    (k : Fin K) (m : Fin (n k)) : ℝ :=
  p k m / (1 + p k m * cdsGain Ω γ k m)

/-- Definitional unfolding lemma for `InformationTheory.cdsDiagPsi`. -/
theorem cdsDiagPsi_def {K N : ℕ} {n : Fin K → ℕ} (p : ∀ k, Fin (n k) → ℝ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (γ : Fin K → Fin N → ℝ)
    (k : Fin K) (m : Fin (n k)) :
    cdsDiagPsi p Ω γ k m = p k m / (1 + p k m * cdsGain Ω γ k m) := rfl

/-- Nonnegativity of `InformationTheory.cdsDiagPsi` for nonnegative powers, couplings, and `γ`. -/
theorem cdsDiagPsi_nonneg {K N : ℕ} {n : Fin K → ℕ} {p : ∀ k, Fin (n k) → ℝ}
    (hp : ∀ k m, 0 ≤ p k m) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {γ : Fin K → Fin N → ℝ} (hγ : ∀ k i, 0 ≤ γ k i)
    (k : Fin K) (m : Fin (n k)) : 0 ≤ cdsDiagPsi p Ω γ k m :=
  div_nonneg (hp k m) (by nlinarith [hp k m, cdsGain_nonneg hΩ hγ k m])

/-- Antitonicity of `InformationTheory.cdsDiagPsi` in `γ` on the nonnegative orthant. -/
theorem cdsDiagPsi_antitone {K N : ℕ} {n : Fin K → ℕ} {p : ∀ k, Fin (n k) → ℝ}
    (hp : ∀ k m, 0 ≤ p k m) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {γ₁ γ₂ : Fin K → Fin N → ℝ}
    (hγ₁ : ∀ k i, 0 ≤ γ₁ k i) (hle : ∀ k i, γ₁ k i ≤ γ₂ k i)
    (k : Fin K) (m : Fin (n k)) :
    cdsDiagPsi p Ω γ₂ k m ≤ cdsDiagPsi p Ω γ₁ k m := by
  have hg₁ : 0 ≤ cdsGain Ω γ₁ k m := cdsGain_nonneg hΩ hγ₁ k m
  have hden₁ : 0 < 1 + p k m * cdsGain Ω γ₁ k m := by nlinarith [hp k m]
  exact div_le_div_of_nonneg_left (hp k m) hden₁
    (by linarith [mul_le_mul_of_nonneg_left (cdsGain_monotone hΩ hle k m) (hp k m)])

private lemma cdsDiagPsi_scalable_lower {K N : ℕ} {n : Fin K → ℕ} {p : ∀ k, Fin (n k) → ℝ}
    (hp : ∀ k m, 0 ≤ p k m) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {γ : Fin K → Fin N → ℝ} (hγ : ∀ k i, 0 ≤ γ k i)
    {r : ℝ} (hr : 1 < r) (k : Fin K) (m : Fin (n k)) :
    r⁻¹ * cdsDiagPsi p Ω γ k m ≤ cdsDiagPsi p Ω (fun k' i ↦ r * γ k' i) k m := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hg : 0 ≤ cdsGain Ω γ k m := cdsGain_nonneg hΩ hγ k m
  have hden1 : 0 < 1 + p k m * cdsGain Ω γ k m := by nlinarith [hp k m]
  have hden2 : 0 < 1 + p k m * (r * cdsGain Ω γ k m) := by
    nlinarith [hp k m, mul_nonneg hr_pos.le hg]
  rw [cdsDiagPsi_def, cdsDiagPsi_def, cdsGain_smul, ← div_eq_inv_mul, div_div, mul_comm _ r,
    div_le_div_iff₀ (mul_pos hr_pos hden1) hden2]
  have hsub : 0 ≤ p k m * (r - 1) := mul_nonneg (hp k m) (sub_nonneg.2 hr.le)
  nlinarith

private lemma continuousOn_cdsDiagPsi {K N : ℕ} {n : Fin K → ℕ} (p : ∀ k, Fin (n k) → ℝ)
    (hp : ∀ k m, 0 ≤ p k m) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) (k : Fin K) (m : Fin (n k)) :
    ContinuousOn (fun γ : Fin K → Fin N → ℝ ↦ cdsDiagPsi p Ω γ k m) {γ | ∀ k' i, 0 ≤ γ k' i} :=
  continuous_real_div_one_add_mul (p k m) (hp k m) (continuous_cdsGain Ω k m).continuousOn
    fun _ hγ ↦ cdsGain_nonneg hΩ hγ k m

/-- Normalized receive-side deterministic-equivalent covariance matrix
`cdsRMat F Ω σsq ψ = σsq⁻¹ • ∑ k, rank1Cov (F k) (fun i ↦ ∑ m, Ω k i m * ψ k m)`. -/
def cdsRMat {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (σsq : ℝ) (ψ : ∀ k, Fin (n k) → ℝ) :
    Matrix (Fin L) (Fin L) ℂ :=
  ((σsq⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, rank1Cov (F k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m)

/-- Definitional unfolding lemma for `InformationTheory.cdsRMat`. -/
theorem cdsRMat_def {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (σsq : ℝ) (ψ : ∀ k, Fin (n k) → ℝ) :
    cdsRMat F Ω σsq ψ =
      ((σsq⁻¹ : ℝ) : ℂ) •
        ∑ k : Fin K, rank1Cov (F k) (fun i ↦ ∑ m : Fin (n k), Ω k i m * ψ k m) := rfl

/-- Evaluating `InformationTheory.cdsRMat` at `ψ = 0` yields the zero matrix. -/
@[simp]
theorem cdsRMat_zero {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (σsq : ℝ) :
    cdsRMat F Ω σsq (0 : ∀ k, Fin (n k) → ℝ) = 0 := by
  simp only [cdsRMat_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hcov : ∀ k : Fin K, rank1Cov (F k) (fun _ : Fin N ↦ (0 : ℝ)) = 0 := fun k ↦ by
    simpa only [Pi.zero_def] using rank1Cov_zero (F k)
  simp [hcov]

/-- Positive semidefiniteness of `InformationTheory.cdsRMat` for `0 ≤ σsq`, `0 ≤ Ω`, and `0 ≤ ψ`. -/
theorem cdsRMat_posSemidef {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 ≤ σsq)
    {ψ : ∀ k, Fin (n k) → ℝ} (hψ : ∀ k m, 0 ≤ ψ k m) :
    (cdsRMat F Ω σsq ψ).PosSemidef := by
  rw [cdsRMat_def]
  exact posSemidef_smul_real (Matrix.posSemidef_sum Finset.univ fun k _ ↦
    rank1Cov_posSemidef (F k) fun i ↦
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (hΩ k i m) (hψ k m)) (inv_nonneg.2 hσ)

/-- Receive-side deterministic-equivalent matrix `1 + cdsRMat F Ω σsq ψ`. -/
def cdsPsiMat {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (σsq : ℝ) (ψ : ∀ k, Fin (n k) → ℝ) :
    Matrix (Fin L) (Fin L) ℂ :=
  1 + cdsRMat F Ω σsq ψ

/-- Definitional unfolding lemma for `InformationTheory.cdsPsiMat`. -/
theorem cdsPsiMat_def {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (σsq : ℝ) (ψ : ∀ k, Fin (n k) → ℝ) :
    cdsPsiMat F Ω σsq ψ = 1 + cdsRMat F Ω σsq ψ := rfl

/-- Positive definiteness of `InformationTheory.cdsPsiMat` for `0 ≤ σsq`, `0 ≤ Ω`, and `0 ≤ ψ`. -/
theorem cdsPsiMat_posDef {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 ≤ σsq)
    {ψ : ∀ k, Fin (n k) → ℝ} (hψ : ∀ k m, 0 ≤ ψ k m) :
    (cdsPsiMat F Ω σsq ψ).PosDef :=
  Matrix.PosDef.one.add_posSemidef (cdsRMat_posSemidef F hΩ hσ hψ)

/-- Positive definiteness of `(cdsPsiMat F Ω σsq ψ)⁻¹`. -/
theorem cdsPsiMat_inv_posDef {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 ≤ σsq)
    {ψ : ∀ k, Fin (n k) → ℝ} (hψ : ∀ k m, 0 ≤ ψ k m) :
    (cdsPsiMat F Ω σsq ψ)⁻¹.PosDef :=
  (cdsPsiMat_posDef F hΩ hσ hψ).inv

/-- Loewner upper bound `1 - (cdsPsiMat F Ω σsq ψ)⁻¹ ≽ 0`. -/
theorem cdsPsiMat_inv_le_one {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 ≤ σsq)
    {ψ : ∀ k, Fin (n k) → ℝ} (hψ : ∀ k m, 0 ≤ ψ k m) :
    ((1 : Matrix (Fin L) (Fin L) ℂ) - (cdsPsiMat F Ω σsq ψ)⁻¹).PosSemidef := by
  rw [cdsPsiMat_def]
  exact posSemidef_of_inv_le_one (cdsRMat_posSemidef F hΩ hσ hψ)

private lemma cdsRMat_antitone_diff {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 ≤ σsq)
    {ψ₁ ψ₂ : ∀ k, Fin (n k) → ℝ} (hψ : ∀ k m, ψ₂ k m ≤ ψ₁ k m) :
    (cdsRMat F Ω σsq ψ₁ - cdsRMat F Ω σsq ψ₂).PosSemidef := by
  have heq : cdsRMat F Ω σsq ψ₁ - cdsRMat F Ω σsq ψ₂ =
      cdsRMat F Ω σsq (fun k m ↦ ψ₁ k m - ψ₂ k m) := by
    simp only [cdsRMat_def, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ext i j
    simp only [Matrix.sub_apply, rank1Cov_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsum : (∑ m : Fin (n k), Ω k t m * ψ₁ k m : ℝ) -
        (∑ m : Fin (n k), Ω k t m * ψ₂ k m : ℝ) =
        ∑ m : Fin (n k), Ω k t m * (ψ₁ k m - ψ₂ k m) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [← hsum]; push_cast; ring
  rw [heq]; exact cdsRMat_posSemidef F hΩ hσ fun k m ↦ sub_nonneg.2 (hψ k m)

private lemma cdsRMat_scalable_diff {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 ≤ σsq)
    {ψ₁ ψ₂ : ∀ k, Fin (n k) → ℝ} {r : ℝ} (hle : ∀ k m, r⁻¹ * ψ₁ k m ≤ ψ₂ k m) :
    (cdsRMat F Ω σsq ψ₂ - ((r⁻¹ : ℝ) : ℂ) • cdsRMat F Ω σsq ψ₁).PosSemidef := by
  have hsmul : ((r⁻¹ : ℝ) : ℂ) • cdsRMat F Ω σsq ψ₁ =
      cdsRMat F Ω σsq (fun k m ↦ r⁻¹ * ψ₁ k m) := by
    rw [cdsRMat_def, cdsRMat_def, smul_comm ((r⁻¹ : ℝ) : ℂ) ((σsq⁻¹ : ℝ) : ℂ), Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ext i j
    simp only [Matrix.smul_apply, rank1Cov_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsum : r⁻¹ * ∑ m : Fin (n k), Ω k t m * ψ₁ k m =
        ∑ m : Fin (n k), Ω k t m * (r⁻¹ * ψ₁ k m) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [← hsum]; push_cast; ring
  rw [hsmul]; exact cdsRMat_antitone_diff F hΩ hσ hle

private lemma continuousOn_cdsRMat {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (σsq : ℝ)
    {X : Type*} [TopologicalSpace X] {s : Set X} {ψ : X → ∀ k, Fin (n k) → ℝ}
    (hψ : ∀ k m, ContinuousOn (fun x ↦ ψ x k m) s) :
    ContinuousOn (fun x ↦ cdsRMat F Ω σsq (ψ x)) s := by
  simp only [cdsRMat_def]
  refine ContinuousOn.smul (continuousOn_const (c := ((σsq⁻¹ : ℝ) : ℂ)))
    (continuousOn_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦ ?_)
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
  simp only [rank1Cov_apply]
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin N)) fun t _ ↦
    ContinuousOn.mul (ContinuousOn.mul ?_ continuousOn_const) continuousOn_const
  exact Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_finsetSum (Finset.univ : Finset (Fin (n k))) fun m _ ↦
      continuousOn_const.mul (hψ k m))

/-- Active column index subtype `{a : (k : Fin K) × Fin N // (F a.1).col a.2 ≠ 0}` for receive
eigenbases `F`. Restricting the Yates fixed-point operator to active columns guarantees strict
positivity and strict scalability unconditionally for arbitrary matrices `F` (including zero columns
when receive antennas or eigenmodes are unselected). -/
abbrev CdsActiveCol {K L N : ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ) : Type :=
  {a : (_ : Fin K) × Fin N // (F a.1).col a.2 ≠ 0}

/-- Extension of an active-column profile `x : CdsActiveCol F → ℝ` to all `(k, i)` by `0` on
zero columns `(F k).col i = 0`. -/
def cdsExtendActive {K L N : ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (x : CdsActiveCol F → ℝ) : Fin K → Fin N → ℝ :=
  fun k i ↦ if h : (F k).col i ≠ 0 then x ⟨⟨k, i⟩, h⟩ else 0

/-- Definitional unfolding lemma for `InformationTheory.cdsExtendActive`. -/
theorem cdsExtendActive_def {K L N : ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (x : CdsActiveCol F → ℝ) (k : Fin K) (i : Fin N) :
    cdsExtendActive F x k i = if h : (F k).col i ≠ 0 then x ⟨⟨k, i⟩, h⟩ else 0 := rfl

private lemma cdsExtendActive_nonneg {K L N : ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {x : CdsActiveCol F → ℝ} (hx : ∀ a, 0 ≤ x a) (k : Fin K) (i : Fin N) :
    0 ≤ cdsExtendActive F x k i := by
  by_cases h : (F k).col i ≠ 0
  · rw [cdsExtendActive_def, dite_eq_left h]; exact hx ⟨⟨k, i⟩, h⟩
  · rw [cdsExtendActive_def, dite_eq_right h]

private lemma cdsExtendActive_mono {K L N : ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    {x y : CdsActiveCol F → ℝ} (hxy : ∀ a, x a ≤ y a) (k : Fin K) (i : Fin N) :
    cdsExtendActive F x k i ≤ cdsExtendActive F y k i := by
  by_cases h : (F k).col i ≠ 0
  · rw [cdsExtendActive_def, dite_eq_left h, cdsExtendActive_def, dite_eq_left h]
    exact hxy ⟨⟨k, i⟩, h⟩
  · rw [cdsExtendActive_def, dite_eq_right h, cdsExtendActive_def, dite_eq_right h]

private lemma cdsExtendActive_smul {K L N : ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (r : ℝ) (x : CdsActiveCol F → ℝ) :
    cdsExtendActive F (fun b ↦ r * x b) = fun k i ↦ r * cdsExtendActive F x k i := by
  ext k i; rw [cdsExtendActive_def, cdsExtendActive_def]; split_ifs <;> simp

private lemma continuous_cdsExtendActive {K L N : ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (k : Fin K) (i : Fin N) :
    Continuous (fun x : CdsActiveCol F → ℝ ↦ cdsExtendActive F x k i) := by
  by_cases h : (F k).col i ≠ 0
  · simp only [cdsExtendActive_def, dite_eq_left h]
    exact continuous_apply (⟨⟨k, i⟩, h⟩ : CdsActiveCol F)
  · simp only [cdsExtendActive_def, dite_eq_right h]; exact continuous_const

private lemma cdsCol_inv_eval_eq_of_eq_on_active {K L N : ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {γ : Fin K → Fin N → ℝ}
    (hzero : ∀ k i, (F k).col i = 0 → γ k i = 0) (k : Fin K) (i : Fin N) :
    γ k i = cdsExtendActive F (fun a ↦ γ a.1.1 a.1.2) k i := by
  by_cases h : (F k).col i ≠ 0
  · simp only [cdsExtendActive_def, dite_eq_left h]
  · simp only [cdsExtendActive_def, dite_eq_right h]; exact hzero k i (not_not.1 h)

private lemma cdsCol_eval_nonneg {L : ℕ} {M : Matrix (Fin L) (Fin L) ℂ}
    (hM_psd : M.PosSemidef) (hM_le : (1 - M).PosSemidef) (σsq : ℝ) (hσ : 0 ≤ σsq)
    (v : Fin L → ℂ) :
    0 ≤ σsq⁻¹ * (star v ⬝ᵥ (M *ᵥ v)).re ∧
      σsq⁻¹ * (star v ⬝ᵥ (M *ᵥ v)).re ≤ σsq⁻¹ * (star v ⬝ᵥ v).re :=
  let hq := col_dotProduct_inv_posSemidef_le_self hM_psd hM_le v
  ⟨mul_nonneg (inv_nonneg.2 hσ) hq.1, mul_le_mul_of_nonneg_left hq.2 (inv_nonneg.2 hσ)⟩

private lemma cdsCol_eval_pos_of_posDef {L : ℕ} {M : Matrix (Fin L) (Fin L) ℂ}
    (hM_pd : M.PosDef) {σsq : ℝ} (hσ : 0 < σsq) {v : Fin L → ℂ} (hv : v ≠ 0) :
    0 < σsq⁻¹ * (star v ⬝ᵥ (M *ᵥ v)).re :=
  mul_pos (inv_pos.2 hσ) (RCLike.pos_iff.1 (hM_pd.re_dotProduct_pos hv)).1

private lemma cdsCol_eval_zero {L N : ℕ} {F : Matrix (Fin L) (Fin N) ℂ} {i : Fin N}
    (hcol : F.col i = 0) (σsq : ℝ) (M : Matrix (Fin L) (Fin L) ℂ) :
    σsq⁻¹ * (star (F.col i) ⬝ᵥ (M *ᵥ F.col i)).re = 0 := by simp [hcol]

private lemma cdsCol_eval_continuousOn {L : ℕ} {X : Type*} [TopologicalSpace X] {s : Set X}
    {R : X → Matrix (Fin L) (Fin L) ℂ} (hR_cont : ContinuousOn R s)
    (hR_psd : ∀ x ∈ s, (R x).PosSemidef) (σsq : ℝ) (v : Fin L → ℂ) :
    ContinuousOn (fun x ↦ σsq⁻¹ * (star v ⬝ᵥ ((1 + R x)⁻¹ *ᵥ v)).re) s :=
  continuousOn_const.mul (continuousOn_quad_inv (continuousOn_const.add hR_cont)
    (fun x hx ↦ (Matrix.PosDef.one.add_posSemidef (hR_psd x hx)).det_pos.ne') v v)

private lemma cdsActiveCol_isYates {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 < σsq)
    (ψMap : (Fin K → Fin N → ℝ) → ∀ k, Fin (n k) → ℝ)
    (hψ_nn : ∀ {γ}, (∀ k i, 0 ≤ γ k i) → ∀ k m, 0 ≤ ψMap γ k m)
    (hψ_anti : ∀ {γ₁ γ₂}, (∀ k i, 0 ≤ γ₁ k i) → (∀ k i, γ₁ k i ≤ γ₂ k i) →
      ∀ k m, ψMap γ₂ k m ≤ ψMap γ₁ k m)
    (hψ_scal : ∀ {γ}, (∀ k i, 0 ≤ γ k i) → ∀ {r : ℝ}, 1 < r →
      ∀ k m, r⁻¹ * ψMap γ k m ≤ ψMap (fun k' i ↦ r * γ k' i) k m)
    (hψ_cont : ∀ k m, ContinuousOn (fun γ ↦ ψMap γ k m) {γ | ∀ k' i, 0 ≤ γ k' i}) :
    let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
    IsYatesStandardInterference (fun (x : CdsActiveCol F → ℝ) (a : CdsActiveCol F) ↦
      σsq⁻¹ * (star ((F a.1.1).col a.1.2) ⬝ᵥ
        ((cdsPsiMat F Ω σsq (ψMap (cdsExtendActive F x)))⁻¹ *ᵥ (F a.1.1).col a.1.2)).re) := by
  let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx a
    exact cdsCol_eval_pos_of_posDef
      (cdsPsiMat_inv_posDef F hΩ hσ.le (hψ_nn (cdsExtendActive_nonneg F hx))) hσ a.2
  · intro x y hx hy hxy a
    have hR₁ := cdsRMat_posSemidef F hΩ hσ.le (hψ_nn (cdsExtendActive_nonneg F hy))
    have hR₁₂ := cdsRMat_antitone_diff F hΩ hσ.le
      (hψ_anti (cdsExtendActive_nonneg F hx) (cdsExtendActive_mono F hxy))
    simp only [cdsPsiMat_def]
    exact mul_le_mul_of_nonneg_left
      (cds_quad_inv_le_of_le hR₁ hR₁₂ ((F a.1.1).col a.1.2)) (inv_nonneg.2 hσ.le)
  · intro x hx r hr a
    have hx_nn : ∀ b, 0 ≤ x b := fun b ↦ (hx b).le
    have hR := cdsRMat_posSemidef F hΩ hσ.le (hψ_nn (cdsExtendActive_nonneg F hx_nn))
    have hR_le : (cdsRMat F Ω σsq (ψMap (cdsExtendActive F (fun b ↦ r * x b))) -
        ((r⁻¹ : ℝ) : ℂ) • cdsRMat F Ω σsq (ψMap (cdsExtendActive F x))).PosSemidef := by
      refine cdsRMat_scalable_diff F hΩ hσ.le fun k m ↦ ?_
      rw [cdsExtendActive_smul]; exact hψ_scal (cdsExtendActive_nonneg F hx_nn) hr k m
    have h1 := cds_quad_inv_le_of_le
      (posSemidef_smul_real hR (inv_nonneg.2 (lt_trans zero_lt_one hr).le)) hR_le
      ((F a.1.1).col a.1.2)
    have h2 := cds_quad_inv_strict_scalable hR hr a.2
    simp only [cdsPsiMat_def]
    have h3 : (star ((F a.1.1).col a.1.2) ⬝ᵥ
        ((1 + cdsRMat F Ω σsq (ψMap (cdsExtendActive F (fun b ↦ r * x b))))⁻¹ *ᵥ
          (F a.1.1).col a.1.2)).re <
        r * (star ((F a.1.1).col a.1.2) ⬝ᵥ
          ((1 + cdsRMat F Ω σsq (ψMap (cdsExtendActive F x)))⁻¹ *ᵥ
            (F a.1.1).col a.1.2)).re := lt_of_le_of_lt h1 h2
    nlinarith [inv_pos.2 hσ]
  · refine ⟨fun a ↦ σsq⁻¹ * (star ((F a.1.1).col a.1.2) ⬝ᵥ (F a.1.1).col a.1.2).re,
      fun x hx _ ↦ ?_⟩
    have hψ_x := hψ_nn (cdsExtendActive_nonneg F hx)
    exact (cdsCol_eval_nonneg (cdsPsiMat_inv_posDef F hΩ hσ.le hψ_x).posSemidef
      (cdsPsiMat_inv_le_one F hΩ hσ.le hψ_x) σsq hσ.le _).2
  · refine continuousOn_pi.2 fun a ↦ ?_
    have hR_cont : ContinuousOn (fun x : CdsActiveCol F → ℝ ↦
        cdsRMat F Ω σsq (ψMap (cdsExtendActive F x))) {x | ∀ b, 0 ≤ x b} := by
      refine continuousOn_cdsRMat F Ω σsq fun k m ↦ (hψ_cont k m).comp
        (continuous_pi fun k' ↦ continuous_pi fun i ↦
          continuous_cdsExtendActive F k' i).continuousOn
        fun _ hx k' i ↦ cdsExtendActive_nonneg F hx k' i
    exact cdsCol_eval_continuousOn hR_cont
      (fun _ hx ↦ cdsRMat_posSemidef F hΩ hσ.le (hψ_nn (cdsExtendActive_nonneg F hx)))
      σsq ((F a.1.1).col a.1.2)

private lemma cds_picard_of_yates {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 < σsq)
    (ψMap : (Fin K → Fin N → ℝ) → ∀ k, Fin (n k) → ℝ)
    (hψ_nn : ∀ {γ}, (∀ k i, 0 ≤ γ k i) → ∀ k m, 0 ≤ ψMap γ k m)
    {T : (CdsActiveCol F → ℝ) → (CdsActiveCol F → ℝ)}
    (hT_def : ∀ x a, T x a = σsq⁻¹ * (star ((F a.1.1).col a.1.2) ⬝ᵥ
      ((cdsPsiMat F Ω σsq (ψMap (cdsExtendActive F x)))⁻¹ *ᵥ (F a.1.1).col a.1.2)).re)
    (hT : let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
      IsYatesStandardInterference T)
    (step : (Fin K → Fin N → ℝ) → (Fin K → Fin N → ℝ))
    (hstep_def : ∀ γ k i, step γ k i = σsq⁻¹ * (star ((F k).col i) ⬝ᵥ
      ((cdsPsiMat F Ω σsq (ψMap γ))⁻¹ *ᵥ (F k).col i)).re)
    {γ₀ : Fin K → Fin N → ℝ} (hγ₀ : ∀ k i, 0 ≤ γ₀ k i) :
    Filter.Tendsto (fun t : ℕ ↦ step^[t] γ₀)
      Filter.atTop (nhds (cdsExtendActive F (yatesFixedPoint T))) := by
  let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
  let x₀ : CdsActiveCol F → ℝ := fun a ↦ σsq⁻¹ * (star ((F a.1.1).col a.1.2) ⬝ᵥ
    ((cdsPsiMat F Ω σsq (ψMap γ₀))⁻¹ *ᵥ (F a.1.1).col a.1.2)).re
  have hx₀ : ∀ a, 0 ≤ x₀ a := fun a ↦
    (cdsCol_eval_nonneg (cdsPsiMat_inv_posDef F hΩ hσ.le (hψ_nn hγ₀)).posSemidef
      (cdsPsiMat_inv_le_one F hΩ hσ.le (hψ_nn hγ₀)) σsq hσ.le _).1
  have hshift : ∀ t : ℕ, step^[t + 1] γ₀ = cdsExtendActive F (yatesPicard T x₀ t) := by
    intro t; induction t with
    | zero =>
      ext k i; rw [Function.iterate_one, yatesPicard_zero, hstep_def]
      by_cases h : (F k).col i ≠ 0
      · simp only [cdsExtendActive_def, dite_eq_left h, x₀]
      · simp only [cdsExtendActive_def, dite_eq_right h]; exact cdsCol_eval_zero (not_not.1 h) σsq _
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih, yatesPicard_succ]
      ext k i; rw [hstep_def]
      by_cases h : (F k).col i ≠ 0
      · simp only [cdsExtendActive_def, dite_eq_left h]; exact (hT_def _ ⟨⟨k, i⟩, h⟩).symm
      · simp only [cdsExtendActive_def, dite_eq_right h]; exact cdsCol_eval_zero (not_not.1 h) σsq _
  have hext_cont : Continuous (cdsExtendActive F) :=
    continuous_pi fun k ↦ continuous_pi fun i ↦ continuous_cdsExtendActive F k i
  have htail : Filter.Tendsto (fun t : ℕ ↦ step^[t + 1] γ₀) Filter.atTop
      (nhds (cdsExtendActive F (yatesFixedPoint T))) := by
    have hcomp :=
      (hext_cont.tendsto (yatesFixedPoint T)).comp (hT.tendsto_yatesPicard_of_nonneg hx₀)
    simpa only [Function.comp_def, hshift] using hcomp
  exact (Filter.tendsto_add_atTop_iff_nat 1).1 htail

private lemma cds_cyclic_of_picard {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 < σsq)
    (ψMap : (Fin K → Fin N → ℝ) → ∀ k, Fin (n k) → ℝ)
    (hψ_nn : ∀ {γ}, (∀ k i, 0 ≤ γ k i) → ∀ k m, 0 ≤ ψMap γ k m)
    (hψ_cont : ∀ k m, ContinuousOn (fun γ ↦ ψMap γ k m) {γ | ∀ k' i, 0 ≤ γ k' i})
    (step : (Fin K → Fin N → ℝ) → (Fin K → Fin N → ℝ))
    (hstep_def : ∀ γ k i, step γ k i = σsq⁻¹ * (star ((F k).col i) ⬝ᵥ
      ((cdsPsiMat F Ω σsq (ψMap γ))⁻¹ *ᵥ (F k).col i)).re)
    (γfp : Fin K → Fin N → ℝ) (hγfp_nn : ∀ k i, 0 ≤ γfp k i)
    (hpic : ∀ {γ₀ : Fin K → Fin N → ℝ}, (∀ k i, 0 ≤ γ₀ k i) →
      Filter.Tendsto (fun t : ℕ ↦ step^[t] γ₀) Filter.atTop (nhds γfp)) :
    (∀ {γ₀ : Fin K → Fin N → ℝ}, (∀ k i, 0 ≤ γ₀ k i) →
      let γSeq : ℕ → Fin K → Fin N → ℝ := fun t ↦ step^[t] γ₀
      let ψSeq : ℕ → ∀ k, Fin (n k) → ℝ := fun t ↦ ψMap (γSeq t)
      Filter.Tendsto (fun t ↦ (γSeq t, ψSeq t)) Filter.atTop (nhds (γfp, ψMap γfp))) ∧
    (∀ {ψ₀ : ∀ k, Fin (n k) → ℝ}, (∀ k m, 0 ≤ ψ₀ k m) →
      let γ₀ : Fin K → Fin N → ℝ := fun k i ↦
        σsq⁻¹ * (star ((F k).col i) ⬝ᵥ ((cdsPsiMat F Ω σsq ψ₀)⁻¹ *ᵥ (F k).col i)).re
      let γSeq : ℕ → Fin K → Fin N → ℝ := fun t ↦ step^[t] γ₀
      let ψSeq : ℕ → ∀ k, Fin (n k) → ℝ := Nat.rec ψ₀ (fun t _ ↦ ψMap (γSeq t))
      Filter.Tendsto (fun t ↦ (γSeq t, ψSeq t)) Filter.atTop (nhds (γfp, ψMap γfp))) := by
  have hψ_cont_all : ContinuousOn ψMap {γ | ∀ k i, 0 ≤ γ k i} :=
    continuousOn_pi.2 fun k ↦ continuousOn_pi.2 fun m ↦ hψ_cont k m
  have hstep_nn : ∀ {γ}, (∀ k i, 0 ≤ γ k i) → ∀ k i, 0 ≤ step γ k i := fun hγ k i ↦ by
    rw [hstep_def]
    exact (cdsCol_eval_nonneg (cdsPsiMat_inv_posDef F hΩ hσ.le (hψ_nn hγ)).posSemidef
      (cdsPsiMat_inv_le_one F hΩ hσ.le (hψ_nn hγ)) σsq hσ.le _).1
  have hpair : ∀ {γ₀ : Fin K → Fin N → ℝ}, (∀ k i, 0 ≤ γ₀ k i) →
      Filter.Tendsto (fun t ↦ (step^[t] γ₀, ψMap (step^[t] γ₀)))
        Filter.atTop (nhds (γfp, ψMap γfp)) := by
    intro γ₀ hγ₀
    have hγ_tend := hpic hγ₀
    have hγ_nn : ∀ t k i, 0 ≤ step^[t] γ₀ k i := fun t ↦ by
      induction t with
      | zero => exact hγ₀
      | succ s ih => rw [Function.iterate_succ_apply']; exact hstep_nn ih
    have hψ_tend : Filter.Tendsto (fun t ↦ ψMap (step^[t] γ₀))
        Filter.atTop (nhds (ψMap γfp)) :=
      (hψ_cont_all γfp hγfp_nn).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_tend
          (Filter.Eventually.of_forall hγ_nn))
    exact hγ_tend.prodMk_nhds hψ_tend
  refine ⟨fun hγ₀ ↦ hpair hγ₀, fun {ψ₀} hψ₀ ↦ ?_⟩
  intro γ₀ γSeq ψSeq
  have hγ₀_nn : ∀ k i, 0 ≤ γ₀ k i := fun k i ↦
    (cdsCol_eval_nonneg (cdsPsiMat_inv_posDef F hΩ hσ.le hψ₀).posSemidef
      (cdsPsiMat_inv_le_one F hΩ hσ.le hψ₀) σsq hσ.le _).1
  have hψ_tail : Filter.Tendsto (fun t ↦ ψSeq (t + 1)) Filter.atTop (nhds (ψMap γfp)) := by
    have h1 : (fun t ↦ ψSeq (t + 1)) = fun t ↦ ψMap (γSeq t) := rfl
    rw [h1]; exact (continuous_snd.tendsto (γfp, ψMap γfp)).comp (hpair hγ₀_nn)
  exact (hpic hγ₀_nn).prodMk_nhds ((Filter.tendsto_add_atTop_iff_nat 1).1 hψ_tail)

/-- Yates interference operator `cdsInterference F Ω σsq p` on active columns
`{a : (k : Fin K) × Fin N // (F a.1).col a.2 ≠ 0}`, mapping active `γ`-profiles to
`σsq⁻¹ * Re (f_{k,i}ᴴ * (1 + cdsRMat F Ω σsq (cdsDiagPsi p Ω (cdsExtendActive F γ)))⁻¹ * f_{k,i})`.
-/
def cdsInterference {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (p : ∀ k, Fin (n k) → ℝ) :
    (CdsActiveCol F → ℝ) → (CdsActiveCol F → ℝ) :=
  fun x a ↦ σsq⁻¹ * (star ((F a.1.1).col a.1.2) ⬝ᵥ
    ((cdsPsiMat F Ω σsq (cdsDiagPsi p Ω (cdsExtendActive F x)))⁻¹ *ᵥ (F a.1.1).col a.1.2)).re

/-- Definitional unfolding lemma for `InformationTheory.cdsInterference`. -/
theorem cdsInterference_def {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (p : ∀ k, Fin (n k) → ℝ) (x : CdsActiveCol F → ℝ) (a : CdsActiveCol F) :
    cdsInterference F Ω σsq p x a = σsq⁻¹ * (star ((F a.1.1).col a.1.2) ⬝ᵥ
      ((cdsPsiMat F Ω σsq (cdsDiagPsi p Ω (cdsExtendActive F x)))⁻¹ *ᵥ
        (F a.1.1).col a.1.2)).re := rfl

/-- The diagonal CDS operator `InformationTheory.cdsInterference F Ω σsq p` is a Yates standard
interference function unconditionally whenever `0 < σsq`, `0 ≤ Ω`, and `0 ≤ p`, even if `F` has
zero columns. -/
theorem isYates_cdsInterference {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 < σsq) {p : ∀ k, Fin (n k) → ℝ}
    (hp : ∀ k m, 0 ≤ p k m) :
    let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
    IsYatesStandardInterference (cdsInterference F Ω σsq p) :=
  cdsActiveCol_isYates F hΩ hσ (cdsDiagPsi p Ω) (fun hγ ↦ cdsDiagPsi_nonneg hp hΩ hγ)
    (fun hγ₁ hle k m ↦ cdsDiagPsi_antitone hp hΩ hγ₁ hle k m)
    (fun {_} hγ {_} hr k m ↦ cdsDiagPsi_scalable_lower hp hΩ hγ hr k m)
    (fun k m ↦ continuousOn_cdsDiagPsi p hp Ω hΩ k m)

/-- Canonical fixed point `γ^* : Fin K → Fin N → ℝ` of the diagonal CDS system, obtained by
extending `yatesFixedPoint (cdsInterference F Ω σsq p)` by `0` on zero columns. -/
def cdsDiagFixedPoint {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (p : ∀ k, Fin (n k) → ℝ) : Fin K → Fin N → ℝ :=
  cdsExtendActive F (yatesFixedPoint (cdsInterference F Ω σsq p))

/-- Definitional unfolding lemma for `InformationTheory.cdsDiagFixedPoint`. -/
theorem cdsDiagFixedPoint_def {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (p : ∀ k, Fin (n k) → ℝ) :
    cdsDiagFixedPoint F Ω σsq p =
      cdsExtendActive F (yatesFixedPoint (cdsInterference F Ω σsq p)) := rfl

/-- Canonical transmit-side fixed point `ψ^* = cdsDiagPsi p Ω (cdsDiagFixedPoint F Ω σsq p)`
for the diagonal CDS system. -/
def cdsDiagPsiFixedPoint {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (p : ∀ k, Fin (n k) → ℝ) : ∀ k, Fin (n k) → ℝ :=
  cdsDiagPsi p Ω (cdsDiagFixedPoint F Ω σsq p)

/-- Definitional unfolding lemma for `InformationTheory.cdsDiagPsiFixedPoint`. -/
theorem cdsDiagPsiFixedPoint_def {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (p : ∀ k, Fin (n k) → ℝ) :
    cdsDiagPsiFixedPoint F Ω σsq p = cdsDiagPsi p Ω (cdsDiagFixedPoint F Ω σsq p) := rfl

/-- Componentwise nonnegativity of `InformationTheory.cdsDiagFixedPoint`. -/
theorem cdsDiagFixedPoint_nonneg {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 < σsq) {p : ∀ k, Fin (n k) → ℝ}
    (hp : ∀ k m, 0 ≤ p k m) (k : Fin K) (i : Fin N) :
    0 ≤ cdsDiagFixedPoint F Ω σsq p k i := by
  let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
  rw [cdsDiagFixedPoint_def]
  exact cdsExtendActive_nonneg F
    (fun a ↦ ((isYates_cdsInterference F hΩ hσ hp).yatesFixedPoint_pos a).le) k i

/-- Componentwise nonnegativity of `InformationTheory.cdsDiagPsiFixedPoint`. -/
theorem cdsDiagPsiFixedPoint_nonneg {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 < σsq) {p : ∀ k, Fin (n k) → ℝ}
    (hp : ∀ k m, 0 ≤ p k m) (k : Fin K) (m : Fin (n k)) :
    0 ≤ cdsDiagPsiFixedPoint F Ω σsq p k m :=
  cdsDiagPsi_nonneg hp hΩ (cdsDiagFixedPoint_nonneg F hΩ hσ hp) k m

/-- Fixed-point equation satisfied by `InformationTheory.cdsDiagFixedPoint` across all `(k, i)`. -/
theorem cdsDiagFixedPoint_eq {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 < σsq) {p : ∀ k, Fin (n k) → ℝ}
    (hp : ∀ k m, 0 ≤ p k m) (k : Fin K) (i : Fin N) :
    cdsDiagFixedPoint F Ω σsq p k i =
      σsq⁻¹ * (star ((F k).col i) ⬝ᵥ
        ((cdsPsiMat F Ω σsq (cdsDiagPsiFixedPoint F Ω σsq p))⁻¹ *ᵥ (F k).col i)).re := by
  let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
  by_cases hcol : (F k).col i = 0
  · rw [cdsDiagFixedPoint_def, cdsExtendActive_def, dite_eq_right (not_not.2 hcol),
      cdsCol_eval_zero hcol]
  · have hfp := congrFun (isYates_cdsInterference F hΩ hσ hp).yatesFixedPoint_eq ⟨⟨k, i⟩, hcol⟩
    rw [cdsDiagFixedPoint_def, cdsExtendActive_def, dite_eq_left hcol]
    simpa only [cdsDiagPsiFixedPoint_def, cdsDiagFixedPoint_def, cdsInterference_def] using hfp.symm

/-- **Global existence and uniqueness** of the nonnegative fixed point of the diagonal CDS
system across arbitrary receive eigenbasis matrices `F`. -/
theorem existsUnique_cdsDiagFixedPoint {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 < σsq) {p : ∀ k, Fin (n k) → ℝ}
    (hp : ∀ k m, 0 ≤ p k m) :
    ∃! γ : Fin K → Fin N → ℝ, (∀ k i, 0 ≤ γ k i) ∧
      ∀ k i, γ k i = σsq⁻¹ * (star ((F k).col i) ⬝ᵥ
        ((cdsPsiMat F Ω σsq (cdsDiagPsi p Ω γ))⁻¹ *ᵥ (F k).col i)).re := by
  let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
  refine ⟨cdsDiagFixedPoint F Ω σsq p, ⟨cdsDiagFixedPoint_nonneg F hΩ hσ hp,
    cdsDiagFixedPoint_eq F hΩ hσ hp⟩, ?_⟩
  rintro γ ⟨hγ_nn, hγ_eq⟩
  have hzero : ∀ k i, (F k).col i = 0 → γ k i = 0 := fun k i hcol ↦ by
    rw [hγ_eq k i, cdsCol_eval_zero hcol]
  have hγ_ext : γ = cdsExtendActive F (fun a ↦ γ a.1.1 a.1.2) := by
    ext k i; exact cdsCol_inv_eval_eq_of_eq_on_active F hzero k i
  have hfp : cdsInterference F Ω σsq p (fun a ↦ γ a.1.1 a.1.2) = fun a ↦ γ a.1.1 a.1.2 := by
    ext a; rw [cdsInterference_def, ← hγ_ext, ← hγ_eq a.1.1 a.1.2]
  have hsub := ((isYates_cdsInterference F hΩ hσ hp).existsUnique_fixedPoint).unique
    ⟨fun a ↦ hγ_nn a.1.1 a.1.2, hfp⟩
    ⟨fun a ↦ ((isYates_cdsInterference F hΩ hσ hp).yatesFixedPoint_pos a).le,
      (isYates_cdsInterference F hΩ hσ hp).yatesFixedPoint_eq⟩
  rw [hγ_ext, cdsDiagFixedPoint_def, hsub]

/-- Single-step diagonal CDS update map for `(γ, ψ)` Picard and cyclic iterations. -/
def cdsDiagStep {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (p : ∀ k, Fin (n k) → ℝ) (γ : Fin K → Fin N → ℝ) :
    Fin K → Fin N → ℝ :=
  fun k i ↦ σsq⁻¹ * (star ((F k).col i) ⬝ᵥ
    ((cdsPsiMat F Ω σsq (cdsDiagPsi p Ω γ))⁻¹ *ᵥ (F k).col i)).re

/-- Definitional unfolding lemma for `InformationTheory.cdsDiagStep`. -/
theorem cdsDiagStep_def {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (p : ∀ k, Fin (n k) → ℝ) (γ : Fin K → Fin N → ℝ) (k : Fin K) (i : Fin N) :
    cdsDiagStep F Ω σsq p γ k i = σsq⁻¹ * (star ((F k).col i) ⬝ᵥ
      ((cdsPsiMat F Ω σsq (cdsDiagPsi p Ω γ))⁻¹ *ᵥ (F k).col i)).re := rfl

/-- **Global Picard convergence for the diagonal CDS system**: starting from any componentwise
nonnegative `γ₀`, repeated application of `cdsDiagStep` converges to `cdsDiagFixedPoint`. -/
theorem tendsto_cdsDiagPicard {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 < σsq) {p : ∀ k, Fin (n k) → ℝ}
    (hp : ∀ k m, 0 ≤ p k m) {γ₀ : Fin K → Fin N → ℝ} (hγ₀ : ∀ k i, 0 ≤ γ₀ k i) :
    Filter.Tendsto (fun t : ℕ ↦ (cdsDiagStep F Ω σsq p)^[t] γ₀)
      Filter.atTop (nhds (cdsDiagFixedPoint F Ω σsq p)) :=
  cds_picard_of_yates F hΩ hσ (cdsDiagPsi p Ω) (fun hγ ↦ cdsDiagPsi_nonneg hp hΩ hγ)
    (cdsInterference_def F Ω σsq p) (isYates_cdsInterference F hΩ hσ hp)
    (cdsDiagStep F Ω σsq p) (cdsDiagStep_def F Ω σsq p) hγ₀

/-- **Global cyclic convergence for the diagonal CDS system**: for both nonnegative `γ₀`-initialized
updates (`γ_{t+1} = cdsDiagStep γ_t`, `ψ_{t+1} = cdsDiagPsi γ_{t+1}`) and nonnegative
`ψ₀`-initialized updates (`γ_t = Γ(ψ_t)`, `ψ_{t+1} = cdsDiagPsi γ_t`), `(γ_t, ψ_t)` converges to
`(cdsDiagFixedPoint, cdsDiagPsiFixedPoint)`. -/
theorem tendsto_cdsDiagCyclic {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ}
    (hΩ : ∀ k i m, 0 ≤ Ω k i m) {σsq : ℝ} (hσ : 0 < σsq) {p : ∀ k, Fin (n k) → ℝ}
    (hp : ∀ k m, 0 ≤ p k m) :
    (∀ {γ₀ : Fin K → Fin N → ℝ}, (∀ k i, 0 ≤ γ₀ k i) →
      let γSeq : ℕ → Fin K → Fin N → ℝ := fun t ↦ (cdsDiagStep F Ω σsq p)^[t] γ₀
      let ψSeq : ℕ → ∀ k, Fin (n k) → ℝ := fun t ↦ cdsDiagPsi p Ω (γSeq t)
      Filter.Tendsto (fun t ↦ (γSeq t, ψSeq t)) Filter.atTop
        (nhds (cdsDiagFixedPoint F Ω σsq p, cdsDiagPsiFixedPoint F Ω σsq p))) ∧
    (∀ {ψ₀ : ∀ k, Fin (n k) → ℝ}, (∀ k m, 0 ≤ ψ₀ k m) →
      let γ₀ : Fin K → Fin N → ℝ := fun k i ↦
        σsq⁻¹ * (star ((F k).col i) ⬝ᵥ ((cdsPsiMat F Ω σsq ψ₀)⁻¹ *ᵥ (F k).col i)).re
      let γSeq : ℕ → Fin K → Fin N → ℝ := fun t ↦ (cdsDiagStep F Ω σsq p)^[t] γ₀
      let ψSeq : ℕ → ∀ k, Fin (n k) → ℝ := Nat.rec ψ₀ (fun t _ ↦ cdsDiagPsi p Ω (γSeq t))
      Filter.Tendsto (fun t ↦ (γSeq t, ψSeq t)) Filter.atTop
        (nhds (cdsDiagFixedPoint F Ω σsq p, cdsDiagPsiFixedPoint F Ω σsq p))) :=
  cds_cyclic_of_picard F hΩ hσ (cdsDiagPsi p Ω) (fun hγ ↦ cdsDiagPsi_nonneg hp hΩ hγ)
    (fun k m ↦ continuousOn_cdsDiagPsi p hp Ω hΩ k m) (cdsDiagStep F Ω σsq p)
    (cdsDiagStep_def F Ω σsq p) (cdsDiagFixedPoint F Ω σsq p)
    (cdsDiagFixedPoint_nonneg F hΩ hσ hp) (tendsto_cdsDiagPicard F hΩ hσ hp)

/-! ### 3. General-PSD Couillet–Debbah–Silverstein (CDS) Yates system -/

/-- General transmit-side interference matrix
`cdsXiGeneral UT Ω γ k = UT k * diagonal (cdsGain Ω γ k) * (UT k)ᴴ`. -/
def cdsXiGeneral {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (γ : Fin K → Fin N → ℝ) (k : Fin K) :
    Matrix (Fin (n k)) (Fin (n k)) ℂ :=
  UT k * Matrix.diagonal (fun m ↦ (cdsGain Ω γ k m : ℂ)) * (UT k)ᴴ

/-- Definitional unfolding lemma for `InformationTheory.cdsXiGeneral`. -/
theorem cdsXiGeneral_def {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (γ : Fin K → Fin N → ℝ) (k : Fin K) :
    cdsXiGeneral UT Ω γ k =
      UT k * Matrix.diagonal (fun m ↦ (cdsGain Ω γ k m : ℂ)) * (UT k)ᴴ := rfl

/-- Positive semidefiniteness of `InformationTheory.cdsXiGeneral` for `0 ≤ Ω` and `0 ≤ γ`. -/
theorem cdsXiGeneral_posSemidef {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {γ : Fin K → Fin N → ℝ} (hγ : ∀ k i, 0 ≤ γ k i) (k : Fin K) :
    (cdsXiGeneral UT Ω γ k).PosSemidef := by
  rw [cdsXiGeneral_def]
  exact (Matrix.posSemidef_diagonal_iff.2 fun m ↦
    RCLike.ofReal_nonneg.2 (cdsGain_nonneg hΩ hγ k m)).mul_mul_conjTranspose_same (UT k)

/-- Loewner monotonicity of `InformationTheory.cdsXiGeneral` in `γ` for `0 ≤ Ω`. -/
theorem cdsXiGeneral_monotone {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {γ₁ γ₂ : Fin K → Fin N → ℝ} (hγ : ∀ k i, γ₁ k i ≤ γ₂ k i) (k : Fin K) :
    cdsXiGeneral UT Ω γ₁ k ≤ cdsXiGeneral UT Ω γ₂ k := by
  rw [Matrix.le_iff]
  have heq : cdsXiGeneral UT Ω γ₂ k - cdsXiGeneral UT Ω γ₁ k =
      UT k * Matrix.diagonal (fun m ↦ ((cdsGain Ω γ₂ k m - cdsGain Ω γ₁ k m : ℝ) : ℂ)) *
        (UT k)ᴴ := by
    rw [cdsXiGeneral_def, cdsXiGeneral_def, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [heq]
  exact (Matrix.posSemidef_diagonal_iff.2 fun m ↦
    RCLike.ofReal_nonneg.2 (sub_nonneg.2 (cdsGain_monotone hΩ hγ k m))).mul_mul_conjTranspose_same
      (UT k)

private lemma cdsXiGeneral_smul {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (r : ℝ) (γ : Fin K → Fin N → ℝ) (k : Fin K) :
    cdsXiGeneral UT Ω (fun k' i ↦ r * γ k' i) k = (r : ℂ) • cdsXiGeneral UT Ω γ k := by
  rw [cdsXiGeneral_def, cdsXiGeneral_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      cdsGain_smul, Complex.ofReal_mul]
  · simp [hij]

private lemma continuous_cdsXiGeneral {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ) (k : Fin K) :
    Continuous (fun γ : Fin K → Fin N → ℝ ↦ cdsXiGeneral UT Ω γ k) := by
  simp only [cdsXiGeneral_def]
  refine Continuous.mul (Continuous.mul continuous_const ?_) continuous_const
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]
    exact Complex.continuous_ofReal.comp (continuous_cdsGain Ω k i)
  · simpa only [Matrix.diagonal_apply_ne _ hij] using continuous_const

/-- General-PSD CDS transmit-side auxiliary variable
`ψ_{k,m}(γ) = Re ((S *ᵥ u_{k,m})ᴴ * (1 + S * Ξ_k(γ) * S)⁻¹ * (S *ᵥ u_{k,m}))`,
where `S = CFC.sqrt (Q k)` and `u_{k,m}` is the `m`-th column of `UT k`. -/
def cdsPsiGeneral {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (γ : Fin K → Fin N → ℝ) (k : Fin K) (m : Fin (n k)) : ℝ :=
  let S := CFC.sqrt (Q k)
  let v : Fin (n k) → ℂ := (UT k).col m
  (star (S *ᵥ v) ⬝ᵥ ((1 + S * cdsXiGeneral UT Ω γ k * S)⁻¹ *ᵥ (S *ᵥ v))).re

/-- Definitional unfolding lemma for `InformationTheory.cdsPsiGeneral`. -/
theorem cdsPsiGeneral_def {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (γ : Fin K → Fin N → ℝ) (k : Fin K) (m : Fin (n k)) :
    cdsPsiGeneral UT Ω Q γ k m =
      let S := CFC.sqrt (Q k)
      let v : Fin (n k) → ℂ := (UT k).col m
      (star (S *ᵥ v) ⬝ᵥ ((1 + S * cdsXiGeneral UT Ω γ k * S)⁻¹ *ᵥ (S *ᵥ v))).re := rfl

/-- Symmetric matrix push-through formula for `InformationTheory.cdsPsiGeneral`:
`cdsPsiGeneral UT Ω Q γ k m = Re (u_{k,m}ᴴ * Q k * (1 + cdsXiGeneral UT Ω γ k * Q k)⁻¹ * u_{k,m})`
(reducing to `((Q k * (1 + cdsXiGeneral UT Ω γ k * Q k)⁻¹) m m).re` when `UT k = 1`). -/
theorem cdsPsiGeneral_eq_trace {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef)
    {γ : Fin K → Fin N → ℝ} (hγ : ∀ k i, 0 ≤ γ k i) (k : Fin K) (m : Fin (n k)) :
    cdsPsiGeneral UT Ω Q γ k m =
      (star ((UT k).col m) ⬝ᵥ
        ((Q k * (1 + cdsXiGeneral UT Ω γ k * Q k)⁻¹) *ᵥ (UT k).col m)).re ∧
      (UT k = 1 → cdsPsiGeneral UT Ω Q γ k m =
        ((Q k * (1 + cdsXiGeneral UT Ω γ k * Q k)⁻¹) m m).re) := by
  set S : Matrix (Fin (n k)) (Fin (n k)) ℂ := CFC.sqrt (Q k)
  set Xi : Matrix (Fin (n k)) (Fin (n k)) ℂ := cdsXiGeneral UT Ω γ k
  have hS_sq : S * S = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ k).nonneg
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Q k))).1.eq
  have hSXiS : (S * Xi * S).PosSemidef := by
    simpa only [hS_herm] using (cdsXiGeneral_posSemidef UT hΩ hγ k).mul_mul_conjTranspose_same S
  have hpush_swap : IsUnit (1 + S * (Xi * S)) := by
    simpa only [Matrix.mul_assoc] using (Matrix.PosDef.one.add_posSemidef hSXiS).isUnit
  have hpush_swap' : IsUnit (1 + (Xi * S) * S) := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_one_add_mul_comm (Xi * S) S,
      ← Matrix.isUnit_iff_isUnit_det]
  have hpush_eq : (1 + S * (Xi * S))⁻¹ * S = S * (1 + (Xi * S) * S)⁻¹ := by
    calc (1 + S * (Xi * S))⁻¹ * S
        = (1 + S * (Xi * S))⁻¹ * (S * (1 + (Xi * S) * S)) * (1 + (Xi * S) * S)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpush_swap'),
            Matrix.mul_one]
      _ = ((1 + S * (Xi * S))⁻¹ * (1 + S * (Xi * S))) * S * (1 + (Xi * S) * S)⁻¹ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = S * (1 + (Xi * S) * S)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpush_swap),
            Matrix.one_mul]
  have hmat : S * (1 + S * Xi * S)⁻¹ * S = Q k * (1 + Xi * Q k)⁻¹ := by
    rw [Matrix.mul_assoc S _ S, Matrix.mul_assoc S Xi S, hpush_eq, ← Matrix.mul_assoc S S _,
      hS_sq, Matrix.mul_assoc Xi S S, hS_sq]
  have heval : cdsPsiGeneral UT Ω Q γ k m =
      (star ((UT k).col m) ⬝ᵥ ((Q k * (1 + Xi * Q k)⁻¹) *ᵥ (UT k).col m)).re := by
    rw [cdsPsiGeneral_def, ← hmat]
    have h1 := cds_re_dotProduct_conjTranspose_mulVec S (1 + S * Xi * S)⁻¹ ((UT k).col m)
    rw [hS_herm] at h1; rw [h1]
  refine ⟨heval, fun hUT1 ↦ ?_⟩
  rw [heval, hUT1]
  have hcol1 : (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ).col m = fun j ↦ if m = j then 1 else 0 := by
    ext j; simp [Matrix.col_apply, Matrix.one_apply, eq_comm]
  rw [hcol1]; simp [dotProduct, Matrix.mulVec]

/-- Nonnegativity of `InformationTheory.cdsPsiGeneral`. -/
theorem cdsPsiGeneral_nonneg {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {γ : Fin K → Fin N → ℝ} (hγ : ∀ k i, 0 ≤ γ k i) (k : Fin K) (m : Fin (n k)) :
    0 ≤ cdsPsiGeneral UT Ω Q γ k m := by
  set S := CFC.sqrt (Q k)
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Q k))).1.eq
  have hSXiS : (S * cdsXiGeneral UT Ω γ k * S).PosSemidef := by
    simpa only [hS_herm] using (cdsXiGeneral_posSemidef UT hΩ hγ k).mul_mul_conjTranspose_same S
  exact (Matrix.PosDef.one.add_posSemidef hSXiS).inv.posSemidef.re_dotProduct_nonneg _

/-- Antitonicity of `InformationTheory.cdsPsiGeneral` in `γ` on the nonnegative orthant. -/
theorem cdsPsiGeneral_antitone {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {γ₁ γ₂ : Fin K → Fin N → ℝ} (hγ₁ : ∀ k i, 0 ≤ γ₁ k i)
    (hle : ∀ k i, γ₁ k i ≤ γ₂ k i) (k : Fin K) (m : Fin (n k)) :
    cdsPsiGeneral UT Ω Q γ₂ k m ≤ cdsPsiGeneral UT Ω Q γ₁ k m := by
  set S := CFC.sqrt (Q k)
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Q k))).1.eq
  have hSXi₁ : (S * cdsXiGeneral UT Ω γ₁ k * S).PosSemidef := by
    simpa only [hS_herm] using (cdsXiGeneral_posSemidef UT hΩ hγ₁ k).mul_mul_conjTranspose_same S
  have hdiff : (S * cdsXiGeneral UT Ω γ₂ k * S - S * cdsXiGeneral UT Ω γ₁ k * S).PosSemidef := by
    rw [show S * cdsXiGeneral UT Ω γ₂ k * S - S * cdsXiGeneral UT Ω γ₁ k * S =
        S * (cdsXiGeneral UT Ω γ₂ k - cdsXiGeneral UT Ω γ₁ k) * S by
      rw [Matrix.mul_sub, Matrix.sub_mul]]
    simpa only [hS_herm] using
      (Matrix.le_iff.1 (cdsXiGeneral_monotone UT hΩ hle k)).mul_mul_conjTranspose_same S
  exact cds_quad_inv_le_of_le hSXi₁ hdiff _

/-- Scalability lower bound for `InformationTheory.cdsPsiGeneral`: for `1 < r`,
`r⁻¹ * cdsPsiGeneral UT Ω Q γ k m ≤ cdsPsiGeneral UT Ω Q (fun k' i ↦ r * γ k' i) k m`. -/
theorem cdsPsiGeneral_scalable_lower {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {γ : Fin K → Fin N → ℝ} (hγ : ∀ k i, 0 ≤ γ k i) {r : ℝ} (hr : 1 < r)
    (k : Fin K) (m : Fin (n k)) :
    r⁻¹ * cdsPsiGeneral UT Ω Q γ k m ≤
      cdsPsiGeneral UT Ω Q (fun k' i ↦ r * γ k' i) k m := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  set S := CFC.sqrt (Q k)
  set w : Fin (n k) → ℂ := S *ᵥ (UT k).col m
  set R : Matrix (Fin (n k)) (Fin (n k)) ℂ := S * cdsXiGeneral UT Ω γ k * S
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Q k))).1.eq
  have hR_psd : R.PosSemidef := by
    simpa only [R, hS_herm] using (cdsXiGeneral_posSemidef UT hΩ hγ k).mul_mul_conjTranspose_same S
  have hsmul : S * cdsXiGeneral UT Ω (fun k' i ↦ r * γ k' i) k * S = (r : ℂ) • R := by
    rw [cdsXiGeneral_smul, Matrix.mul_smul, Matrix.smul_mul]
  have hle : (1 + (r : ℂ) • R) ≤ (r : ℂ) • (1 + R) := by
    rw [Matrix.le_iff]
    have hdiff : (r : ℂ) • (1 + R) - (1 + (r : ℂ) • R) =
        ((r - 1 : ℝ) : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) := by
      rw [smul_add]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; split_ifs <;> ring
    rw [hdiff]; exact Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.2 (sub_nonneg.2 hr.le))
  have hinv_le : ((r : ℂ) • (1 + R))⁻¹ ≤ (1 + (r : ℂ) • R)⁻¹ :=
    (Matrix.PosDef.one.add_posSemidef (posSemidef_smul_real hR_psd hr_pos.le)).inv_le_inv hle
  have hinv_smul : ((r : ℂ) • (1 + R))⁻¹ = ((r⁻¹ : ℝ) : ℂ) • (1 + R)⁻¹ := by
    have : Invertible (r : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.2 hr_pos.ne')
    have hdet : IsUnit (1 + R).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef hR_psd).isUnit
    rw [Matrix.inv_smul (1 + R) (r : ℂ) hdet, invOf_eq_inv, Complex.ofReal_inv]
  have hquad := (Matrix.le_iff.1 (hinv_smul ▸ hinv_le)).re_dotProduct_nonneg w
  change 0 ≤ (star w ⬝ᵥ (((1 + (r : ℂ) • R)⁻¹ - ((r⁻¹ : ℝ) : ℂ) • (1 + R)⁻¹) *ᵥ w)).re at hquad
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    smul_eq_mul, Complex.re_ofReal_mul] at hquad
  simp only [cdsPsiGeneral_def] at hquad ⊢; rw [hsmul]; linarith

/-- Continuity of `InformationTheory.cdsPsiGeneral` on the nonnegative orthant. -/
theorem cdsPsiGeneral_continuousOn {K N : ℕ} {n : Fin K → ℕ}
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (k : Fin K) (m : Fin (n k)) :
    ContinuousOn (fun γ : Fin K → Fin N → ℝ ↦ cdsPsiGeneral UT Ω Q γ k m)
      {γ | ∀ k' i, 0 ≤ γ k' i} := by
  set S := CFC.sqrt (Q k)
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Q k))).1.eq
  have hM_cont : Continuous (fun γ : Fin K → Fin N → ℝ ↦ 1 + S * cdsXiGeneral UT Ω γ k * S) :=
    continuous_const.add
      ((continuous_const.mul (continuous_cdsXiGeneral UT Ω k)).mul continuous_const)
  refine continuousOn_quad_inv hM_cont.continuousOn (fun γ hγ ↦ ?_) (S *ᵥ (UT k).col m)
    (S *ᵥ (UT k).col m)
  have hSXiS : (S * cdsXiGeneral UT Ω γ k * S).PosSemidef := by
    simpa only [hS_herm] using (cdsXiGeneral_posSemidef UT hΩ hγ k).mul_mul_conjTranspose_same S
  exact (Matrix.PosDef.one.add_posSemidef hSXiS).det_pos.ne'

/-- Exact reduction of `InformationTheory.cdsPsiGeneral` to `InformationTheory.cdsDiagPsi` when
each transmit covariance diagonalizes as `Q k = UT k * diagonal (p k) * (UT k)ᴴ` in the unitary
eigenbasis `UT k`. -/
theorem cdsPsiGeneral_eq_of_diagonal {K N : ℕ} {n : Fin K → ℕ}
    {UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {p : ∀ k, Fin (n k) → ℝ} (hp : ∀ k m, 0 ≤ p k m)
    {γ : Fin K → Fin N → ℝ} (hγ : ∀ k i, 0 ≤ γ k i) (k : Fin K) (m : Fin (n k)) :
    cdsPsiGeneral UT Ω (fun j ↦ UT j * Matrix.diagonal (fun t ↦ (p j t : ℂ)) * (UT j)ᴴ) γ k m =
      cdsDiagPsi p Ω γ k m := by
  set Q_fn : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ :=
    fun j ↦ UT j * Matrix.diagonal (fun t ↦ (p j t : ℂ)) * (UT j)ᴴ
  set Dp : Matrix (Fin (n k)) (Fin (n k)) ℂ := Matrix.diagonal fun t ↦ (p k t : ℂ)
  set Dg : Matrix (Fin (n k)) (Fin (n k)) ℂ := Matrix.diagonal fun t ↦ (cdsGain Ω γ k t : ℂ)
  have hUU1 : (UT k)ᴴ * UT k = 1 :=
    by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 (hUT k)
  have hUU2 : UT k * (UT k)ᴴ = 1 :=
    by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 (hUT k)
  have htrace := (cdsPsiGeneral_eq_trace UT hΩ (fun j ↦
    (Matrix.posSemidef_diagonal_iff.2 fun t ↦
      RCLike.ofReal_nonneg.2 (hp j t)).mul_mul_conjTranspose_same (UT j)) hγ k m).1
  have hXiprod : 1 + cdsXiGeneral UT Ω γ k * Q_fn k = UT k * (1 + Dg * Dp) * (UT k)ᴴ := by
    rw [cdsXiGeneral_def]
    calc (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) + (UT k * Dg * (UT k)ᴴ) * (UT k * Dp * (UT k)ᴴ)
        = UT k * (UT k)ᴴ + UT k * Dg * ((UT k)ᴴ * UT k) * Dp * (UT k)ᴴ := by
          rw [hUU2]; simp only [Matrix.mul_assoc]
      _ = UT k * (1 + Dg * Dp) * (UT k)ᴴ := by
          rw [hUU1, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have hdiag_eq :
      1 + Dg * Dp = Matrix.diagonal fun t ↦ ((1 + p k t * cdsGain Ω γ k t : ℝ) : ℂ) := by
    ext a b; by_cases hab : a = b
    · subst hab; simp only [Dg, Dp, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]; push_cast; ring
    · simp [Dg, Dp, hab]
  have hdiag_inv :
      (1 + Dg * Dp)⁻¹ = Matrix.diagonal fun t ↦ ((1 + p k t * cdsGain Ω γ k t : ℝ)⁻¹ : ℂ) := by
    rw [hdiag_eq]; refine Matrix.inv_eq_right_inv ?_
    ext a b; by_cases hab : a = b
    · subst hab
      have hpos : (1 + p k a * cdsGain Ω γ k a : ℝ) ≠ 0 := ne_of_gt
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hp k a) (cdsGain_nonneg hΩ hγ k a)))
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos, Complex.ofReal_one]
    · simp [hab]
  have hconj_inv : (UT k * (1 + Dg * Dp) * (UT k)ᴴ)⁻¹ = UT k * (1 + Dg * Dp)⁻¹ * (UT k)ᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have hpd : (1 + Dg * Dp).PosDef := by
      rw [hdiag_eq]; refine Matrix.PosDef.diagonal fun t ↦ RCLike.ofReal_pos.2
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hp k t) (cdsGain_nonneg hΩ hγ k t)))
    have hdet : IsUnit (1 + Dg * Dp).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
    calc (UT k * (1 + Dg * Dp) * (UT k)ᴴ) * (UT k * (1 + Dg * Dp)⁻¹ * (UT k)ᴴ)
        = UT k * ((1 + Dg * Dp) * ((UT k)ᴴ * UT k) * (1 + Dg * Dp)⁻¹) * (UT k)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU1, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, hUU2]
  have hQinv : Q_fn k * (1 + cdsXiGeneral UT Ω γ k * Q_fn k)⁻¹ =
      UT k * (Dp * (1 + Dg * Dp)⁻¹) * (UT k)ᴴ := by
    rw [hXiprod, hconj_inv]
    calc (UT k * Dp * (UT k)ᴴ) * (UT k * (1 + Dg * Dp)⁻¹ * (UT k)ᴴ)
        = UT k * (Dp * ((UT k)ᴴ * UT k) * (1 + Dg * Dp)⁻¹) * (UT k)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = UT k * (Dp * (1 + Dg * Dp)⁻¹) * (UT k)ᴴ := by rw [hUU1, Matrix.mul_one]
  have hcol_vec : (UT k).col m = UT k *ᵥ Pi.single m (1 : ℂ) := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
  have hmid : star ((UT k).col m) ⬝ᵥ
      ((UT k * (Dp * (1 + Dg * Dp)⁻¹) * (UT k)ᴴ) *ᵥ (UT k).col m) =
      ((p k m / (1 + p k m * cdsGain Ω γ k m) : ℝ) : ℂ) := by
    have hmul1 : (UT k * (Dp * (1 + Dg * Dp)⁻¹) * (UT k)ᴴ) *ᵥ (UT k *ᵥ Pi.single m (1 : ℂ)) =
        UT k *ᵥ ((Dp * (1 + Dg * Dp)⁻¹) *ᵥ Pi.single m (1 : ℂ)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (UT k * (Dp * (1 + Dg * Dp)⁻¹)) (UT k)ᴴ (UT k),
        hUU1, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [hcol_vec, hmul1, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    have hleft : star (Pi.single m (1 : ℂ)) ᵥ* (UT k)ᴴ ᵥ* UT k = star (Pi.single m (1 : ℂ)) := by
      rw [Matrix.vecMul_vecMul, hUU1, Matrix.vecMul_one]
    rw [hleft, hdiag_inv]; simp [Dp, dotProduct, Matrix.mulVec, Pi.single_apply, div_eq_mul_inv]
  change cdsPsiGeneral UT Ω Q_fn γ k m = _ at htrace
  rw [htrace]
  change (star ((UT k).col m) ⬝ᵥ ((Q_fn k * (1 + cdsXiGeneral UT Ω γ k * Q_fn k)⁻¹) *ᵥ
    (UT k).col m)).re = _
  rw [hQinv, hmid, Complex.ofReal_re, cdsDiagPsi_def]

/-- Active-column Yates operator `cdsGammaMap F UT Ω σsq Q` for the general-PSD CDS system. -/
def cdsGammaMap {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    (CdsActiveCol F → ℝ) → (CdsActiveCol F → ℝ) := fun x a ↦ σsq⁻¹ * (star ((F a.1.1).col a.1.2) ⬝ᵥ
  ((cdsPsiMat F Ω σsq (cdsPsiGeneral UT Ω Q (cdsExtendActive F x)))⁻¹ *ᵥ (F a.1.1).col a.1.2)).re

/-- Definitional unfolding lemma for `InformationTheory.cdsGammaMap`. -/
theorem cdsGammaMap_def {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (x : CdsActiveCol F → ℝ) (a : CdsActiveCol F) :
    cdsGammaMap F UT Ω σsq Q x a = σsq⁻¹ * (star ((F a.1.1).col a.1.2) ⬝ᵥ
      ((cdsPsiMat F Ω σsq (cdsPsiGeneral UT Ω Q (cdsExtendActive F x)))⁻¹ *ᵥ
        (F a.1.1).col a.1.2)).re := rfl

/-- The general-PSD CDS operator `InformationTheory.cdsGammaMap F UT Ω σsq Q` is a Yates standard
interference function unconditionally whenever `0 < σsq`, `0 ≤ Ω`, and each `Q k` is positive
semidefinite, even if `F` has zero columns. -/
theorem isYates_cdsGammaMap {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
    IsYatesStandardInterference (cdsGammaMap F UT Ω σsq Q) :=
  cdsActiveCol_isYates F hΩ hσ (cdsPsiGeneral UT Ω Q) (fun hγ ↦ cdsPsiGeneral_nonneg UT hΩ Q hγ)
    (fun hγ₁ hle k m ↦ cdsPsiGeneral_antitone UT hΩ Q hγ₁ hle k m)
    (fun {_} hγ {_} hr k m ↦ cdsPsiGeneral_scalable_lower UT hΩ Q hγ hr k m)
    (fun k m ↦ cdsPsiGeneral_continuousOn UT hΩ Q k m)

/-- Canonical receive-side fixed point `γ^* : Fin K → Fin N → ℝ` of the general-PSD CDS system,
extended by `0` on zero columns. -/
def cdsGammaFixedPoint {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) : Fin K → Fin N → ℝ :=
  cdsExtendActive F (yatesFixedPoint (cdsGammaMap F UT Ω σsq Q))

/-- Definitional unfolding lemma for `InformationTheory.cdsGammaFixedPoint`. -/
theorem cdsGammaFixedPoint_def {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    cdsGammaFixedPoint F UT Ω σsq Q =
      cdsExtendActive F (yatesFixedPoint (cdsGammaMap F UT Ω σsq Q)) := rfl

/-- Canonical transmit-side fixed point
`ψ^* = cdsPsiGeneral UT Ω Q (cdsGammaFixedPoint F UT Ω σsq Q)` of the general-PSD CDS system. -/
def cdsPsiFixedPoint {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) : ∀ k, Fin (n k) → ℝ :=
  cdsPsiGeneral UT Ω Q (cdsGammaFixedPoint F UT Ω σsq Q)

/-- Definitional unfolding lemma for `InformationTheory.cdsPsiFixedPoint`. -/
theorem cdsPsiFixedPoint_def {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    cdsPsiFixedPoint F UT Ω σsq Q =
      cdsPsiGeneral UT Ω Q (cdsGammaFixedPoint F UT Ω σsq Q) := rfl

/-- Componentwise nonnegativity of `InformationTheory.cdsGammaFixedPoint`. -/
theorem cdsGammaFixedPoint_nonneg {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (k : Fin K) (i : Fin N) : 0 ≤ cdsGammaFixedPoint F UT Ω σsq Q k i := by
  let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
  rw [cdsGammaFixedPoint_def]
  exact cdsExtendActive_nonneg F
    (fun a ↦ ((isYates_cdsGammaMap F UT hΩ hσ Q).yatesFixedPoint_pos a).le) k i

/-- Componentwise nonnegativity of `InformationTheory.cdsPsiFixedPoint`. -/
theorem cdsPsiFixedPoint_nonneg {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (k : Fin K) (m : Fin (n k)) : 0 ≤ cdsPsiFixedPoint F UT Ω σsq Q k m :=
  cdsPsiGeneral_nonneg UT hΩ Q (cdsGammaFixedPoint_nonneg F UT hΩ hσ Q) k m

/-- Fixed-point equation satisfied by `InformationTheory.cdsGammaFixedPoint` across all `(k, i)`. -/
theorem cdsGammaFixedPoint_eq {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (k : Fin K) (i : Fin N) :
    cdsGammaFixedPoint F UT Ω σsq Q k i = σsq⁻¹ * (star ((F k).col i) ⬝ᵥ
      ((cdsPsiMat F Ω σsq (cdsPsiFixedPoint F UT Ω σsq Q))⁻¹ *ᵥ (F k).col i)).re := by
  let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
  by_cases hcol : (F k).col i = 0
  · rw [cdsGammaFixedPoint_def, cdsExtendActive_def, dite_eq_right (not_not.2 hcol),
      cdsCol_eval_zero hcol]
  · have hfp := congrFun (isYates_cdsGammaMap F UT hΩ hσ Q).yatesFixedPoint_eq ⟨⟨k, i⟩, hcol⟩
    rw [cdsGammaFixedPoint_def, cdsExtendActive_def, dite_eq_left hcol]
    simpa only [cdsPsiFixedPoint_def, cdsGammaFixedPoint_def, cdsGammaMap_def] using hfp.symm

/-- Transmit-side fixed-point identity for `InformationTheory.cdsPsiFixedPoint`. -/
theorem cdsPsiFixedPoint_eq {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hQ : ∀ k, (Q k).PosSemidef) (k : Fin K) (m : Fin (n k)) :
    cdsPsiFixedPoint F UT Ω σsq Q k m = (star ((UT k).col m) ⬝ᵥ
      ((Q k * (1 + cdsXiGeneral UT Ω (cdsGammaFixedPoint F UT Ω σsq Q) k * Q k)⁻¹) *ᵥ
        (UT k).col m)).re :=
  (cdsPsiGeneral_eq_trace UT hΩ hQ (cdsGammaFixedPoint_nonneg F UT hΩ hσ Q) k m).1

/-- **Global existence and uniqueness** of the nonnegative fixed point of the general-PSD CDS
system across arbitrary receive eigenbasis matrices `F`. -/
theorem existsUnique_cdsGammaFixedPoint {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    ∃! γ : Fin K → Fin N → ℝ, (∀ k i, 0 ≤ γ k i) ∧
      ∀ k i, γ k i = σsq⁻¹ * (star ((F k).col i) ⬝ᵥ
        ((cdsPsiMat F Ω σsq (cdsPsiGeneral UT Ω Q γ))⁻¹ *ᵥ (F k).col i)).re := by
  let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
  refine ⟨cdsGammaFixedPoint F UT Ω σsq Q, ⟨cdsGammaFixedPoint_nonneg F UT hΩ hσ Q,
    cdsGammaFixedPoint_eq F UT hΩ hσ Q⟩, ?_⟩
  rintro γ ⟨hγ_nn, hγ_eq⟩
  have hzero : ∀ k i, (F k).col i = 0 → γ k i = 0 := fun k i hcol ↦ by
    rw [hγ_eq k i, cdsCol_eval_zero hcol]
  have hγ_ext : γ = cdsExtendActive F (fun a ↦ γ a.1.1 a.1.2) := by
    ext k i; exact cdsCol_inv_eval_eq_of_eq_on_active F hzero k i
  have hfp : cdsGammaMap F UT Ω σsq Q (fun a ↦ γ a.1.1 a.1.2) = fun a ↦ γ a.1.1 a.1.2 := by
    ext a; rw [cdsGammaMap_def, ← hγ_ext, ← hγ_eq a.1.1 a.1.2]
  have hsub := ((isYates_cdsGammaMap F UT hΩ hσ Q).existsUnique_fixedPoint).unique
    ⟨fun a ↦ hγ_nn a.1.1 a.1.2, hfp⟩
    ⟨fun a ↦ ((isYates_cdsGammaMap F UT hΩ hσ Q).yatesFixedPoint_pos a).le,
      (isYates_cdsGammaMap F UT hΩ hσ Q).yatesFixedPoint_eq⟩
  rw [hγ_ext, cdsGammaFixedPoint_def, hsub]

/-- Single-step general-PSD CDS update map `γ ↦ Γ(cdsPsiGeneral UT Ω Q γ)`. -/
def cdsGammaStep {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (γ : Fin K → Fin N → ℝ) :
    Fin K → Fin N → ℝ := fun k i ↦ σsq⁻¹ * (star ((F k).col i) ⬝ᵥ
  ((cdsPsiMat F Ω σsq (cdsPsiGeneral UT Ω Q γ))⁻¹ *ᵥ (F k).col i)).re

/-- Definitional unfolding lemma for `InformationTheory.cdsGammaStep`. -/
theorem cdsGammaStep_def {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) (Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (γ : Fin K → Fin N → ℝ) (k : Fin K) (i : Fin N) :
    cdsGammaStep F UT Ω σsq Q γ k i = σsq⁻¹ * (star ((F k).col i) ⬝ᵥ
      ((cdsPsiMat F Ω σsq (cdsPsiGeneral UT Ω Q γ))⁻¹ *ᵥ (F k).col i)).re := rfl

/-- **Global Picard convergence for the general-PSD CDS system**: starting from any componentwise
nonnegative `γ₀`, repeated application of `cdsGammaStep` converges to `cdsGammaFixedPoint`. -/
theorem tendsto_cdsPicard {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {γ₀ : Fin K → Fin N → ℝ} (hγ₀ : ∀ k i, 0 ≤ γ₀ k i) :
    Filter.Tendsto (fun t : ℕ ↦ (cdsGammaStep F UT Ω σsq Q)^[t] γ₀)
      Filter.atTop (nhds (cdsGammaFixedPoint F UT Ω σsq Q)) :=
  cds_picard_of_yates F hΩ hσ (cdsPsiGeneral UT Ω Q) (fun hγ ↦ cdsPsiGeneral_nonneg UT hΩ Q hγ)
    (cdsGammaMap_def F UT Ω σsq Q) (isYates_cdsGammaMap F UT hΩ hσ Q)
    (cdsGammaStep F UT Ω σsq Q) (cdsGammaStep_def F UT Ω σsq Q) hγ₀

/-- **Global cyclic convergence for the general-PSD CDS system**: for both nonnegative
`γ₀`-initialized updates and nonnegative `ψ₀`-initialized updates, the coupled sequence
`(γ_t, ψ_t)` converges to `(cdsGammaFixedPoint, cdsPsiFixedPoint)`. -/
theorem tendsto_cdsCyclic_prod {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    (∀ {γ₀ : Fin K → Fin N → ℝ}, (∀ k i, 0 ≤ γ₀ k i) →
      let γSeq : ℕ → Fin K → Fin N → ℝ := fun t ↦ (cdsGammaStep F UT Ω σsq Q)^[t] γ₀
      let ψSeq : ℕ → ∀ k, Fin (n k) → ℝ := fun t ↦ cdsPsiGeneral UT Ω Q (γSeq t)
      Filter.Tendsto (fun t ↦ (γSeq t, ψSeq t)) Filter.atTop
        (nhds (cdsGammaFixedPoint F UT Ω σsq Q, cdsPsiFixedPoint F UT Ω σsq Q))) ∧
    (∀ {ψ₀ : ∀ k, Fin (n k) → ℝ}, (∀ k m, 0 ≤ ψ₀ k m) →
      let γ₀ : Fin K → Fin N → ℝ := fun k i ↦
        σsq⁻¹ * (star ((F k).col i) ⬝ᵥ ((cdsPsiMat F Ω σsq ψ₀)⁻¹ *ᵥ (F k).col i)).re
      let γSeq : ℕ → Fin K → Fin N → ℝ := fun t ↦ (cdsGammaStep F UT Ω σsq Q)^[t] γ₀
      let ψSeq : ℕ → ∀ k, Fin (n k) → ℝ := Nat.rec ψ₀ (fun t _ ↦ cdsPsiGeneral UT Ω Q (γSeq t))
      Filter.Tendsto (fun t ↦ (γSeq t, ψSeq t)) Filter.atTop
        (nhds (cdsGammaFixedPoint F UT Ω σsq Q, cdsPsiFixedPoint F UT Ω σsq Q))) :=
  cds_cyclic_of_picard F hΩ hσ (cdsPsiGeneral UT Ω Q) (fun hγ ↦ cdsPsiGeneral_nonneg UT hΩ Q hγ)
    (fun k m ↦ cdsPsiGeneral_continuousOn UT hΩ Q k m)
    (cdsGammaStep F UT Ω σsq Q) (cdsGammaStep_def F UT Ω σsq Q)
    (cdsGammaFixedPoint F UT Ω σsq Q) (cdsGammaFixedPoint_nonneg F UT hΩ hσ Q)
    (tendsto_cdsPicard F UT hΩ hσ Q)

/-- Exact agreement between `InformationTheory.cdsGammaFixedPoint` and
`InformationTheory.cdsDiagFixedPoint` when each transmit covariance diagonalizes as
`Q k = UT k * diagonal (p k) * (UT k)ᴴ` in the unitary eigenbasis `UT k`. -/
theorem cdsGammaFixedPoint_eq_of_diagonal {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) {p : ∀ k, Fin (n k) → ℝ} (hp : ∀ k m, 0 ≤ p k m) :
    cdsGammaFixedPoint F UT Ω σsq
        (fun k ↦ UT k * Matrix.diagonal (fun m ↦ (p k m : ℂ)) * (UT k)ᴴ) =
      cdsDiagFixedPoint F Ω σsq p := by
  let Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ :=
    fun k ↦ UT k * Matrix.diagonal (fun m ↦ (p k m : ℂ)) * (UT k)ᴴ
  have hdiag_fp : (∀ k i, 0 ≤ cdsDiagFixedPoint F Ω σsq p k i) ∧
      ∀ k i, cdsDiagFixedPoint F Ω σsq p k i = σsq⁻¹ * (star ((F k).col i) ⬝ᵥ
        ((cdsPsiMat F Ω σsq (cdsPsiGeneral UT Ω Q (cdsDiagFixedPoint F Ω σsq p)))⁻¹ *ᵥ
          (F k).col i)).re := by
    refine ⟨cdsDiagFixedPoint_nonneg F hΩ hσ hp, fun k i ↦ ?_⟩
    have hpsi : cdsPsiGeneral UT Ω Q (cdsDiagFixedPoint F Ω σsq p) =
        cdsDiagPsi p Ω (cdsDiagFixedPoint F Ω σsq p) := by
      ext j m
      exact cdsPsiGeneral_eq_of_diagonal hUT hΩ hp (cdsDiagFixedPoint_nonneg F hΩ hσ hp) j m
    rw [hpsi]; exact cdsDiagFixedPoint_eq F hΩ hσ hp k i
  exact (existsUnique_cdsGammaFixedPoint F UT hΩ hσ Q).unique
    ⟨cdsGammaFixedPoint_nonneg F UT hΩ hσ Q, cdsGammaFixedPoint_eq F UT hΩ hσ Q⟩ hdiag_fp

/-- Exact agreement between `InformationTheory.cdsPsiFixedPoint` and
`InformationTheory.cdsDiagPsiFixedPoint` when each transmit covariance diagonalizes as
`Q k = UT k * diagonal (p k) * (UT k)ᴴ` in the unitary eigenbasis `UT k`. -/
theorem cdsPsiFixedPoint_eq_of_diagonal {K L N : ℕ} {n : Fin K → ℕ}
    (F : Fin K → Matrix (Fin L) (Fin N) ℂ) {UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) {p : ∀ k, Fin (n k) → ℝ} (hp : ∀ k m, 0 ≤ p k m) :
    cdsPsiFixedPoint F UT Ω σsq
        (fun k ↦ UT k * Matrix.diagonal (fun m ↦ (p k m : ℂ)) * (UT k)ᴴ) =
      cdsDiagPsiFixedPoint F Ω σsq p := by
  rw [cdsPsiFixedPoint_def, cdsGammaFixedPoint_eq_of_diagonal F hUT hΩ hσ hp,
    cdsDiagPsiFixedPoint_def]
  ext k m; exact cdsPsiGeneral_eq_of_diagonal hUT hΩ hp (cdsDiagFixedPoint_nonneg F hΩ hσ hp) k m

/-! ### 4. Concrete `Fin 2` witness -/

/-- **Concrete `Fin 2` CDS fixed-point witness**: verifies both the diagonal CDS fixed point
(`γ^* = ![1 / 2, 1 / 2]`, `ψ^* = ![1, 1]` at `p = 2`) and a genuinely non-diagonal `2 × 2`
complex positive-semidefinite CDS system (coupled through a Hadamard unitary eigenbasis and a
non-diagonal covariance `((1 / 2) • ![![3, 1], ![1, 3]])`), establishing uniqueness and the exact
rational evaluation `cdsPsiGeneral ... (1 / 2) 0 0 = 5 / 6`. -/
theorem exists_cdsFixedPoint_witness :
    Nontrivial (Fin 2) ∧
      let F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
      let Ω : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 1]]
      let p : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ _ ↦ 2
      let U : Matrix (Fin 2) (Fin 2) ℂ :=
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]]
      let UT : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ U
      let Qdiag : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ (2 : ℂ) • 1
      let Qnondiag : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ :=
        fun _ ↦ ((1 / 2 : ℝ) : ℂ) • Matrix.of ![![3, 1], ![1, 3]]
      (∃! γ, (∀ k i, 0 ≤ γ k i) ∧
        ∀ k i, γ k i = (1 : ℝ)⁻¹ * (star ((F k).col i) ⬝ᵥ
          ((cdsPsiMat F Ω 1 (cdsDiagPsi p Ω γ))⁻¹ *ᵥ (F k).col i)).re) ∧
      cdsDiagFixedPoint F Ω 1 p 0 = ![1 / 2, 1 / 2] ∧
      cdsDiagPsiFixedPoint F Ω 1 p 0 = ![1, 1] ∧
      cdsGammaFixedPoint F UT Ω 1 Qdiag 0 = ![1 / 2, 1 / 2] ∧
      (∃! γ, (∀ k i, 0 ≤ γ k i) ∧
        ∀ k i, γ k i = (1 : ℝ)⁻¹ * (star ((F k).col i) ⬝ᵥ
          ((cdsPsiMat F Ω 1 (cdsPsiGeneral (fun _ ↦ 1) Ω Qnondiag γ))⁻¹ *ᵥ
            (F k).col i)).re) ∧
      cdsPsiGeneral (fun _ ↦ 1) Ω Qnondiag (fun _ _ ↦ 1 / 2) 0 0 = 5 / 6 := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  set Ω : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 1]]
  set p : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ _ ↦ 2
  set U : Matrix (Fin 2) (Fin 2) ℂ :=
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]]
  set UT : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ U
  set Qdiag : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ (2 : ℂ) • 1
  set Qnondiag : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ ((1 / 2 : ℝ) : ℂ) • Matrix.of ![![3, 1], ![1, 3]]
  have hΩ : ∀ k i m, 0 ≤ Ω k i m :=
    fun k i m ↦ by fin_cases k; fin_cases i <;> fin_cases m <;> norm_num [Ω]
  have hp : ∀ k m, 0 ≤ p k m := fun _ _ ↦ by norm_num [p]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv_rev, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2⁻¹ : ℂ) := by rw [sq, mul_inv_rev, hsq]
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.conj_ofReal] <;> ring_nf <;> norm_num [hsq2]
  have hUT_mem : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun _ ↦ hU_mem
  have hU_mul : U * Matrix.diagonal (fun m : Fin 2 ↦ (p 0 m : ℂ)) * Uᴴ = Qdiag 0 := by
    have hD : Matrix.diagonal (fun m : Fin 2 ↦ (p 0 m : ℂ)) = (2 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [p]
    have hUU : U * Uᴴ = 1 :=
      by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 hU_mem
    rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hQnondiag_psd : ∀ k, (Qnondiag k).PosSemidef := fun k ↦ by
    fin_cases k
    let X : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(1 : ℂ), (Real.sqrt 2 : ℂ)⁻¹], ![1, -(Real.sqrt 2 : ℂ)⁻¹]]
    have hfac : Qnondiag 0 = X * Xᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Qnondiag, X, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.conj_ofReal] <;> ring_nf <;> norm_num [hsq2]
    exact hfac ▸ Matrix.posSemidef_self_mul_conjTranspose X
  have huniq_diag := existsUnique_cdsDiagFixedPoint F hΩ zero_lt_one hp
  have huniq_nondiag := existsUnique_cdsGammaFixedPoint F (fun _ ↦ 1) hΩ zero_lt_one Qnondiag
  have hγ_diag_val : cdsDiagFixedPoint F Ω 1 p 0 = ![1 / 2, 1 / 2] := by
    let γsol : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    have hψsol : ∀ k m, cdsDiagPsi p Ω γsol k m = 1 := fun k m ↦ by
      fin_cases k; fin_cases m <;> simp [cdsDiagPsi_def, γsol, Ω, p, Fin.sum_univ_two] <;> norm_num
    have hRsol : cdsRMat F Ω 1 (cdsDiagPsi p Ω γsol) = 1 := by
      rw [cdsRMat_def, Fin.sum_univ_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [F, Ω, rank1Cov_apply, hψsol, Fin.sum_univ_two]
    have hPinv : (cdsPsiMat F Ω 1 (cdsDiagPsi p Ω γsol))⁻¹ = ((1 / 2 : ℝ) : ℂ) • 1 := by
      rw [cdsPsiMat_def, hRsol]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hγsol_eq : ∀ k i, γsol k i = (1 : ℝ)⁻¹ * (star ((F k).col i) ⬝ᵥ
        ((cdsPsiMat F Ω 1 (cdsDiagPsi p Ω γsol))⁻¹ *ᵥ (F k).col i)).re := fun k i ↦ by
      rw [hPinv]; fin_cases k; fin_cases i <;>
        simp [γsol, F, dotProduct, Matrix.mulVec, Matrix.col_apply, Fin.sum_univ_two]
    rw [huniq_diag.unique ⟨cdsDiagFixedPoint_nonneg F hΩ zero_lt_one hp,
      cdsDiagFixedPoint_eq F hΩ zero_lt_one hp⟩ ⟨fun _ _ ↦ by norm_num, hγsol_eq⟩]
    ext i; fin_cases i <;> rfl
  have hψ_diag_val : cdsDiagPsiFixedPoint F Ω 1 p 0 = ![1, 1] := by
    ext m; rw [cdsDiagPsiFixedPoint_def, cdsDiagPsi_def, cdsGain_def, hγ_diag_val]
    fin_cases m <;> simp [Ω, p, Fin.sum_univ_two] <;> norm_num
  have hγ_gen_diag : cdsGammaFixedPoint F UT Ω 1 Qdiag 0 = ![1 / 2, 1 / 2] := by
    have hQeq : Qdiag = fun k ↦ UT k * Matrix.diagonal (fun m ↦ (p k m : ℂ)) * (UT k)ᴴ := by
      ext k i j; have hk : k = 0 := Fin.eq_zero k; subst hk
      exact congrFun (congrFun hU_mul.symm i) j
    rw [hQeq, cdsGammaFixedPoint_eq_of_diagonal F hUT_mem hΩ zero_lt_one hp, hγ_diag_val]
  have hpsi_nondiag_val : cdsPsiGeneral (fun _ ↦ 1) Ω Qnondiag (fun _ _ ↦ 1 / 2) 0 0 = 5 / 6 := by
    rw [(cdsPsiGeneral_eq_trace (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) hΩ
      hQnondiag_psd (γ := fun _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ by norm_num) 0 0).2 rfl]
    have hXi : cdsXiGeneral (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) Ω
        (fun _ _ ↦ 1 / 2) 0 = ((1 / 2 : ℝ) : ℂ) • 1 := by
      rw [cdsXiGeneral_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [Ω, Fin.sum_univ_two]
    have hA : (1 : Matrix (Fin 2) (Fin 2) ℂ) + cdsXiGeneral (fun _ : Fin 1 ↦
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) Ω (fun _ _ ↦ 1 / 2) 0 * Qnondiag 0 =
        ((1 / 4 : ℝ) : ℂ) • Matrix.of ![![7, 1], ![1, 7]] := by
      rw [hXi]; ext i j; fin_cases i <;> fin_cases j <;> simp [Qnondiag] <;> norm_num
    have hAinv : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + cdsXiGeneral (fun _ : Fin 1 ↦
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) Ω (fun _ _ ↦ 1 / 2) 0 * Qnondiag 0)⁻¹ =
        ((1 / 12 : ℝ) : ℂ) • Matrix.of ![![7, -1], ![-1, 7]] := by
      rw [hA]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hAinv]; simp [Qnondiag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  exact ⟨huniq_diag, hγ_diag_val, hψ_diag_val, hγ_gen_diag, huniq_nondiag, hpsi_nondiag_val⟩

end InformationTheory
