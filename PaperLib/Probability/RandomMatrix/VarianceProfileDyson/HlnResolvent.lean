module

public import PaperLib.Probability.RandomMatrix.VarianceProfileDyson.CutPlaneResolvent
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Hachem--Loubaton--Najim Intermediate Diagonal Resolvent and Contraction Domain

Defines the Hachem--Loubaton--Najim (HLN) intermediate diagonal resolvent `R_p(z)` built from the
sample-space companion resolvent `Q̃_n(z)` and column variance matrices `D̃_j`:
`R_p^{(j)}(z) = -(z (1 + n⁻¹ Tr[D̃_j Q̃_n(z)]))⁻¹`.

Establishes:
* Upper-half-plane Herglotz positivity `0 < Im(R_p^{(j)}(z))`, `0 ≤ Im(z R_p^{(j)}(z))`, and the
  `1 / Im(z)` bound.
* Nonvanishing of the HLN denominator `ProbabilityTheory.hlnDenom` and holomorphy of `z ↦ R_p(z)`
  across the entire cut plane `ℂ \ [0, ∞)` (`TauCeti.extNonnegReals`).
* `P`-a.e. measurability helpers for `gramRightRes`, `gramLeftRes`, and `hlnDiagResolventEntry`.
* Openness and accumulation-sequence properties of the HLN contracting domain
  `ProbabilityTheory.hlnContractDomain d γMax`.

## Main declarations

* `ProbabilityTheory.hlnDenom`, `ProbabilityTheory.hlnDenom_ne_zero`,
  `ProbabilityTheory.hlnDiagResolventEntry`, `ProbabilityTheory.hlnDiagResolvent`.
* `ProbabilityTheory.z_im_le_im_hlnDenom`, `ProbabilityTheory.im_hlnDiagResolventEntry_pos`,
  `ProbabilityTheory.im_mul_hlnDiagResolventEntry_nonneg`,
  `ProbabilityTheory.norm_hlnDiagResolventEntry_le`,
  `ProbabilityTheory.analyticOnNhd_hlnDiagResolventEntry`,
  `ProbabilityTheory.analyticOnNhd_hlnDiagResolvent`.
* `ProbabilityTheory.aemeasurable_gramRightRes_apply`,
  `ProbabilityTheory.aemeasurable_gramLeftRes_apply`,
  `ProbabilityTheory.aemeasurable_hlnDiagResolventEntry`.
* `ProbabilityTheory.hlnContractDomain`, `ProbabilityTheory.isOpen_hlnContractDomain`,
  `ProbabilityTheory.exists_seq_hlnContractDomain_tendsto`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ComplexOrder Matrix

namespace ProbabilityTheory

section HlnResolvent

/-- HLN intermediate denominator `W_j(z) = z * (1 + n⁻¹ Tr[D̃_j Q̃_n(z)])`. -/
def hlnDenom {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℂ)
    (z : ℂ) (j : Fin p) : ℂ :=
  z * (1 + ((n : ℝ)⁻¹ : ℂ) * (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes X z).trace)

/-- Definitional expansion of `ProbabilityTheory.hlnDenom`. -/
theorem hlnDenom_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℂ)
    (z : ℂ) (j : Fin p) :
    hlnDenom γ X z j =
      z * (1 + ((n : ℝ)⁻¹ : ℂ) * (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes X z).trace) := by
  rfl

/-- Diagonal entry `R_p^{(j)}(z) = -1 / (z * (1 + n⁻¹ Tr[D̃_j Q̃_n(z)]))` of the HLN
intermediate resolvent matrix. -/
def hlnDiagResolventEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℂ)
    (z : ℂ) (j : Fin p) : ℂ :=
  -(hlnDenom γ X z j)⁻¹

/-- Definitional expansion of `ProbabilityTheory.hlnDiagResolventEntry`. -/
theorem hlnDiagResolventEntry_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) (j : Fin p) :
    hlnDiagResolventEntry γ X z j =
      -(z * (1 + ((n : ℝ)⁻¹ : ℂ) *
        (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes X z).trace))⁻¹ := by
  rfl

/-- `hlnDiagResolventEntry` expressed via `hlnDenom`. -/
theorem hlnDiagResolventEntry_eq_neg_inv_hlnDenom {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) (j : Fin p) :
    hlnDiagResolventEntry γ X z j = -(hlnDenom γ X z j)⁻¹ := by rfl

/-- HLN intermediate diagonal resolvent matrix
`R_p(z) = diag(R_p^{(0)}(z), ..., R_p^{(p-1)}(z))`. -/
def hlnDiagResolvent {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℂ)
    (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal (hlnDiagResolventEntry γ X z)

/-- Definitional expansion of `ProbabilityTheory.hlnDiagResolvent`. -/
theorem hlnDiagResolvent_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℂ)
    (z : ℂ) : hlnDiagResolvent γ X z = Matrix.diagonal (hlnDiagResolventEntry γ X z) := by rfl

@[simp, grind =] theorem hlnDiagResolvent_apply_same {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) (j : Fin p) :
    hlnDiagResolvent γ X z j j = hlnDiagResolventEntry γ X z j := by
  simp [hlnDiagResolvent_def]

@[simp, grind =] theorem hlnDiagResolvent_apply_ne {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) {j k : Fin p} (hjk : j ≠ k) :
    hlnDiagResolvent γ X z j k = 0 := by
  simp [hlnDiagResolvent_def, hjk]

private lemma im_ofReal_sub_inv_nonneg {t : ℝ} {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (((t : ℂ) - z)⁻¹).im := by
  rw [Complex.inv_im]
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
  exact div_nonneg hz.le (Complex.normSq_nonneg _)

private lemma im_mul_ofReal_sub_inv_nonneg {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (z * ((t : ℂ) - z)⁻¹).im := by
  rw [← div_eq_mul_inv, Complex.div_im]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
  have hnum : z.im * (t - z.re) - z.re * -z.im = t * z.im := by ring
  rw [← sub_div, hnum]
  exact div_nonneg (mul_nonneg ht hz.le) (Complex.normSq_nonneg _)

private lemma trace_colVarDiag_mul_gramLeftRes_eq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    let hH := (Matrix.posSemidef_sampleGramLeft X).isHermitian
    (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes X z).trace =
      ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * ∑ k : Fin n,
        (((‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℝ) : ℂ) *
          ((hH.eigenvalues k : ℂ) - z)⁻¹) := by
  intro hH
  have hnotMem := (Matrix.posSemidef_sampleGramLeft X).notMem_spectrum_of_mem_extNonnegReals hz
  rw [Matrix.trace_colVarDiag_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Matrix.gramLeftRes_def, hH.inv_sub_smul_one_apply hnotMem i i]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set u : ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k
  have hu : u * star u = (((‖u‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  calc u * ((hH.eigenvalues k : ℂ) - z)⁻¹ * star u
      = (u * star u) * ((hH.eigenvalues k : ℂ) - z)⁻¹ := by ring
    _ = (((‖u‖ ^ 2 : ℝ) : ℂ)) * ((hH.eigenvalues k : ℂ) - z)⁻¹ := by rw [hu]

/-- On `ℂ₊`, `Im(1 + n⁻¹ Tr[D̃_j Q̃_n(z)]) ≥ 0`. -/
theorem im_one_add_trace_colVarDiag_mul_nonneg {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) (j : Fin p) :
    0 ≤ (1 + ((n : ℝ)⁻¹ : ℂ) *
      (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes X z).trace).im := by
  have hPSD := Matrix.posSemidef_sampleGramLeft X
  have hH := hPSD.isHermitian
  rw [Complex.add_im, Complex.one_im, zero_add,
    trace_colVarDiag_mul_gramLeftRes_eq γ X (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne') j]
  simp_rw [Finset.mul_sum]
  rw [Complex.im_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Complex.im_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  set U := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hfac : ((n : ℝ)⁻¹ : ℂ) * ((((γ i j) ^ 2 : ℝ) : ℂ) *
      ((((‖U i k‖ ^ 2 : ℝ) : ℂ)) * ((hH.eigenvalues k : ℂ) - z)⁻¹)) =
      ((((n : ℝ)⁻¹ * (γ i j) ^ 2 * ‖U i k‖ ^ 2 : ℝ) : ℂ)) * ((hH.eigenvalues k : ℂ) - z)⁻¹ := by
    push_cast; ring
  rw [hfac, Complex.im_ofReal_mul]
  exact mul_nonneg (by positivity) (im_ofReal_sub_inv_nonneg hz)

/-- On `ℂ₊`, `Im(hlnDenom γ X z j) ≥ Im(z) > 0`. -/
theorem z_im_le_im_hlnDenom {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) (j : Fin p) :
    z.im ≤ (hlnDenom γ X z j).im := by
  have hPSD := Matrix.posSemidef_sampleGramLeft X
  have hH := hPSD.isHermitian
  have htr := trace_colVarDiag_mul_gramLeftRes_eq γ X
    (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne') j
  have hsum_im : 0 ≤ (z * (((n : ℝ)⁻¹ : ℂ) *
      (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes X z).trace)).im := by
    rw [htr]
    simp_rw [Finset.mul_sum]
    rw [Complex.im_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Complex.im_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    set U := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    have hfac : z * (((n : ℝ)⁻¹ : ℂ) * ((((γ i j) ^ 2 : ℝ) : ℂ) *
        ((((‖U i k‖ ^ 2 : ℝ) : ℂ)) * ((hH.eigenvalues k : ℂ) - z)⁻¹))) =
        ((((n : ℝ)⁻¹ * (γ i j) ^ 2 * ‖U i k‖ ^ 2 : ℝ) : ℂ)) *
          (z * ((hH.eigenvalues k : ℂ) - z)⁻¹) := by
      push_cast; ring
    rw [hfac, Complex.im_ofReal_mul]
    exact mul_nonneg (by positivity) (im_mul_ofReal_sub_inv_nonneg (hPSD.eigenvalues_nonneg k) hz)
  rw [hlnDenom_def, mul_add, mul_one, Complex.add_im]
  linarith

/-- On `ℂ₊`, `Im(hlnDiagResolventEntry γ X z j) > 0` (HLJ 2007, Prop. 5.1). -/
theorem im_hlnDiagResolventEntry_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) (j : Fin p) :
    0 < (hlnDiagResolventEntry γ X z j).im := by
  have him_pos : 0 < (hlnDenom γ X z j).im := hz.trans_le (z_im_le_im_hlnDenom γ X hz j)
  rw [hlnDiagResolventEntry_eq_neg_inv_hlnDenom, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos him_pos (Complex.normSq_pos.mpr fun h0 ↦ by rw [h0] at him_pos; simp at him_pos)

/-- On `ℂ₊`, `Im(z * hlnDiagResolventEntry γ X z j) ≥ 0`. -/
theorem im_mul_hlnDiagResolventEntry_nonneg {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) (j : Fin p) :
    0 ≤ (z * hlnDiagResolventEntry γ X z j).im := by
  set D : ℂ := 1 + ((n : ℝ)⁻¹ : ℂ) * (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes X z).trace
  have hD_im : 0 ≤ D.im := im_one_add_trace_colVarDiag_mul_nonneg γ X hz j
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have heq : z * hlnDiagResolventEntry γ X z j = -D⁻¹ := by
    rw [hlnDiagResolventEntry_eq_neg_inv_hlnDenom, hlnDenom_def]
    change z * -(z * D)⁻¹ = -D⁻¹
    rw [mul_neg, mul_inv_rev, mul_comm D⁻¹ z⁻¹, ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
  rw [heq, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_nonneg hD_im (Complex.normSq_nonneg _)

/-- On `ℂ₊`, `‖hlnDiagResolventEntry γ X z j‖ ≤ (Im z)⁻¹` (HLJ 2007, Prop. 5.1). -/
theorem norm_hlnDiagResolventEntry_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) (j : Fin p) :
    ‖hlnDiagResolventEntry γ X z j‖ ≤ z.im⁻¹ := by
  rw [hlnDiagResolventEntry_eq_neg_inv_hlnDenom, norm_neg, norm_inv]
  exact inv_anti₀ hz ((z_im_le_im_hlnDenom γ X hz j).trans
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)))

/-- Conjugation symmetry `hlnDenom γ X (conj z) j = conj (hlnDenom γ X z j)`. -/
@[simp] theorem hlnDenom_conj {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) (j : Fin p) :
    hlnDenom γ X (conj z) j = conj (hlnDenom γ X z j) := by
  rw [hlnDenom_def, hlnDenom_def, Matrix.trace_colVarDiag_mul, Matrix.trace_colVarDiag_mul,
    ← Matrix.gramLeftRes_conjTranspose]
  simp only [map_mul, map_add, map_one, map_inv₀, Complex.conj_ofReal, map_sum,
    Matrix.conjTranspose_apply, star_def]

/-- Conjugation symmetry for `hlnDiagResolventEntry`. -/
@[simp] theorem hlnDiagResolventEntry_conj {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) (z : ℂ) (j : Fin p) :
    hlnDiagResolventEntry γ X (conj z) j = conj (hlnDiagResolventEntry γ X z j) := by
  simp [hlnDiagResolventEntry_eq_neg_inv_hlnDenom]

/-- On `TauCeti.extNonnegReals`, `hlnDenom γ X z j ≠ 0`. -/
theorem hlnDenom_ne_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    hlnDenom γ X z j ≠ 0 := by
  rcases TauCeti.mem_extNonnegReals_iff.mp hz with hz_re | hz_im
  · by_cases him : z.im = 0
    · have hz_ofReal : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      have hPSD := Matrix.posSemidef_sampleGramLeft X
      have hH := hPSD.isHermitian
      have htr := trace_colVarDiag_mul_gramLeftRes_eq γ X hz j
      set trR : ℝ := ∑ i : Fin n, (γ i j) ^ 2 * ∑ k : Fin n,
        ‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 * (hH.eigenvalues k - z.re)⁻¹
      have htrR_nn : 0 ≤ trR := Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _)
          (inv_nonneg.mpr (by linarith [hPSD.eigenvalues_nonneg k])))
      have htrC : (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes X z).trace = (trR : ℂ) := by
        rw [htr, hz_ofReal]
        simp only [trR, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_inv, Complex.ofReal_sub]
      rw [hlnDenom_def, htrC, hz_ofReal]
      have hval : ((z.re : ℂ) * (1 + ((n : ℝ)⁻¹ : ℂ) * (trR : ℂ))) =
          ((z.re * (1 + (n : ℝ)⁻¹ * trR) : ℝ) : ℂ) := by push_cast; ring
      rw [hval]
      have hreal_neg : z.re * (1 + (n : ℝ)⁻¹ * trR) < 0 :=
        mul_neg_of_neg_of_pos hz_re (by positivity)
      exact Complex.ofReal_ne_zero.mpr hreal_neg.ne
    · rcases lt_or_gt_of_ne him with hneg | hpos
      · have hc : 0 < (conj z).im := by simpa using neg_pos.mpr hneg
        have himc : 0 < (hlnDenom γ X (conj z) j).im :=
          hc.trans_le (z_im_le_im_hlnDenom γ X hc j)
        rw [hlnDenom_conj] at himc
        intro h0; simp [h0] at himc
      · have himp : 0 < (hlnDenom γ X z j).im := hpos.trans_le (z_im_le_im_hlnDenom γ X hpos j)
        intro h0; simp [h0] at himp
  · rcases lt_or_gt_of_ne hz_im with hneg | hpos
    · have hc : 0 < (conj z).im := by simpa using neg_pos.mpr hneg
      have himc : 0 < (hlnDenom γ X (conj z) j).im :=
        hc.trans_le (z_im_le_im_hlnDenom γ X hc j)
      rw [hlnDenom_conj] at himc
      intro h0; simp [h0] at himc
    · have himp : 0 < (hlnDenom γ X z j).im := hpos.trans_le (z_im_le_im_hlnDenom γ X hpos j)
      intro h0; simp [h0] at himp

/-- On `TauCeti.extNonnegReals`, `hlnDiagResolventEntry γ X z j ≠ 0`. -/
theorem hlnDiagResolventEntry_ne_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    hlnDiagResolventEntry γ X z j ≠ 0 := by
  rw [hlnDiagResolventEntry_eq_neg_inv_hlnDenom]
  exact neg_ne_zero.mpr (inv_ne_zero (hlnDenom_ne_zero γ X hz j))

/-- On `TauCeti.extNonnegReals`, `z ↦ hlnDenom γ X z j` is holomorphic. -/
theorem analyticOnNhd_hlnDenom {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) (j : Fin p) :
    AnalyticOnNhd ℂ (fun z ↦ hlnDenom γ X z j) TauCeti.extNonnegReals := by
  intro z hz
  have htr : AnalyticAt ℂ
      (fun w ↦ (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes X w).trace) z := by
    simp_rw [Matrix.trace_colVarDiag_mul]
    exact Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
      analyticAt_const.fun_mul (Matrix.analyticOnNhd_gramLeftRes_apply X i i z hz)
  have heq : (fun w ↦ hlnDenom γ X w j) = fun w ↦
      w * (1 + ((n : ℝ)⁻¹ : ℂ) * (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes X w).trace) :=
    funext fun w ↦ hlnDenom_def γ X w j
  rw [heq]
  exact analyticAt_id.fun_mul (analyticAt_const.fun_add (analyticAt_const.fun_mul htr))

/-- On `TauCeti.extNonnegReals`, `z ↦ hlnDiagResolventEntry γ X z j` is holomorphic. -/
theorem analyticOnNhd_hlnDiagResolventEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) (j : Fin p) :
    AnalyticOnNhd ℂ (fun z ↦ hlnDiagResolventEntry γ X z j) TauCeti.extNonnegReals := by
  intro z hz
  have heq : (fun w ↦ hlnDiagResolventEntry γ X w j) = fun w ↦ -(hlnDenom γ X w j)⁻¹ :=
    funext fun w ↦ hlnDiagResolventEntry_eq_neg_inv_hlnDenom γ X w j
  rw [heq]
  exact ((analyticOnNhd_hlnDenom γ X j z hz).inv (hlnDenom_ne_zero γ X hz j)).fun_neg

section L2Norm

open scoped Matrix.Norms.L2Operator

/-- On `TauCeti.extNonnegReals`, the diagonal matrix `z ↦ hlnDiagResolvent γ X z` is holomorphic. -/
theorem analyticOnNhd_hlnDiagResolvent {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℂ) :
    AnalyticOnNhd ℂ (hlnDiagResolvent γ X) TauCeti.extNonnegReals := by
  have hfun : hlnDiagResolvent γ X =
      fun w ↦ ∑ j : Fin p, hlnDiagResolventEntry γ X w j • Matrix.single j j (1 : ℂ) := by
    ext w i k
    rw [Matrix.sum_apply]
    by_cases hik : i = k
    · subst hik; simp [Matrix.single_apply]
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero,
        hlnDiagResolvent_apply_ne _ _ _ hik]
      exact (Finset.sum_eq_zero fun c _ ↦
        ite_eq_right_iff.mpr fun ⟨hci, hck⟩ ↦ (hik (hci.symm.trans hck)).elim).symm
  rw [hfun]
  intro z hz
  exact Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin p)) fun j _ ↦
    (analyticOnNhd_hlnDiagResolventEntry γ X j z hz).smul analyticAt_const

end L2Norm

end HlnResolvent

section Measurability

private lemma measurable_matrix_inv {m : ℕ} :
    Measurable (fun A : Matrix (Fin m) (Fin m) ℂ ↦ A⁻¹) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have heq : (fun A : Matrix (Fin m) (Fin m) ℂ ↦ A⁻¹ i j) =
      fun A ↦ A.det⁻¹ * A.adjugate i j := by
    ext A; simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact (continuous_id.matrix_det.measurable.inv).mul
    (Matrix.measurable_apply.comp continuous_id.matrix_adjugate.measurable)

private lemma aemeasurable_matrix_of_eval {Ω α : Type*} {m n : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} {f : Ω → Matrix (Fin m) (Fin n) α}
    (hf : ∀ i j, AEMeasurable (fun ω ↦ f ω i j) P) :
    AEMeasurable f P :=
  AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ hf i j

/-- If every entry of `X` is `P`-a.e. measurable, then each entry of `gramRightRes (X ω) z` is
`P`-a.e. measurable. -/
theorem aemeasurable_gramRightRes_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℂ}
    (hX : ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P) (z : ℂ) (i j : Fin p) :
    AEMeasurable (fun ω ↦ Matrix.gramRightRes (X ω) z i j) P := by
  have hgram : AEMeasurable (fun ω ↦ Matrix.sampleGramRight (X ω) - z • 1) P := by
    refine aemeasurable_matrix_of_eval fun a b ↦ ?_
    simp only [Matrix.sub_apply, Matrix.sampleGramRight_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    exact (aemeasurable_const.fun_mul (Finset.aemeasurable_fun_sum _ fun k _ ↦
      ((continuous_star.measurable.comp_aemeasurable (hX k a)).fun_mul (hX k b)))).fun_sub
      aemeasurable_const
  have hres : (fun ω ↦ Matrix.gramRightRes (X ω) z i j) =
      fun ω ↦ (Matrix.sampleGramRight (X ω) - z • 1)⁻¹ i j :=
    funext fun ω ↦ by rw [Matrix.gramRightRes_def]
  rw [hres]
  exact (Matrix.measurable_apply.comp measurable_matrix_inv).comp_aemeasurable hgram

/-- If every entry of `X` is `P`-a.e. measurable, then each entry of `gramLeftRes (X ω) z` is
`P`-a.e. measurable. -/
theorem aemeasurable_gramLeftRes_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℂ}
    (hX : ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P) (z : ℂ) (i j : Fin n) :
    AEMeasurable (fun ω ↦ Matrix.gramLeftRes (X ω) z i j) P := by
  have hgram : AEMeasurable (fun ω ↦ Matrix.sampleGramLeft (X ω) - z • 1) P := by
    refine aemeasurable_matrix_of_eval fun a b ↦ ?_
    simp only [Matrix.sub_apply, Matrix.sampleGramLeft_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    exact (aemeasurable_const.fun_mul (Finset.aemeasurable_fun_sum _ fun k _ ↦
      ((hX a k).fun_mul (continuous_star.measurable.comp_aemeasurable (hX b k))))).fun_sub
      aemeasurable_const
  have hres : (fun ω ↦ Matrix.gramLeftRes (X ω) z i j) =
      fun ω ↦ (Matrix.sampleGramLeft (X ω) - z • 1)⁻¹ i j :=
    funext fun ω ↦ by rw [Matrix.gramLeftRes_def]
  rw [hres]
  exact (Matrix.measurable_apply.comp measurable_matrix_inv).comp_aemeasurable hgram

/-- If every entry of `X` is `P`-a.e. measurable, then `hlnDiagResolventEntry γ (X ω) z j` is
`P`-a.e. measurable. -/
theorem aemeasurable_hlnDiagResolventEntry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {X : Ω → Matrix (Fin n) (Fin p) ℂ}
    (hX : ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P) (z : ℂ) (j : Fin p) :
    AEMeasurable (fun ω ↦ hlnDiagResolventEntry γ (X ω) z j) P := by
  simp_rw [hlnDiagResolventEntry_def, Matrix.trace_colVarDiag_mul]
  exact ((aemeasurable_const.fun_mul (aemeasurable_const.fun_add (aemeasurable_const.fun_mul
    (Finset.aemeasurable_fun_sum _ fun i _ ↦
      aemeasurable_const.fun_mul (aemeasurable_gramLeftRes_apply hX z i i))))).fun_inv).fun_neg

end Measurability

section ContractDomain

/-- HLN upper-half-plane contracting domain
`𝒟 = {z ∈ ℂ₊ | ‖z‖ / Im(z) < 2 ∧ 4 * d * γMax² < Im(z)}`. -/
def hlnContractDomain (d γMax : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ ‖z‖ / z.im < 2 ∧ 4 * d * γMax ^ 2 < z.im}

/-- Definitional expansion of `ProbabilityTheory.hlnContractDomain`. -/
theorem hlnContractDomain_def (d γMax : ℝ) :
    hlnContractDomain d γMax = {z : ℂ | 0 < z.im ∧ ‖z‖ / z.im < 2 ∧ 4 * d * γMax ^ 2 < z.im} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.hlnContractDomain`. -/
@[simp, grind =] theorem mem_hlnContractDomain_iff {d γMax : ℝ} {z : ℂ} :
    z ∈ hlnContractDomain d γMax ↔ 0 < z.im ∧ ‖z‖ / z.im < 2 ∧ 4 * d * γMax ^ 2 < z.im := by
  rfl

/-- `hlnContractDomain d γMax` is contained in `TauCeti.extNonnegReals`. -/
theorem hlnContractDomain_subset_extNonnegReals (d γMax : ℝ) :
    hlnContractDomain d γMax ⊆ TauCeti.extNonnegReals :=
  fun _ hz ↦ TauCeti.mem_extNonnegReals_of_im_ne_zero hz.1.ne'

/-- `hlnContractDomain d γMax` is open in `ℂ`. -/
theorem isOpen_hlnContractDomain (d γMax : ℝ) : IsOpen (hlnContractDomain d γMax) := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {z : ℂ | 4 * d * γMax ^ 2 < z.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  have h3 : IsOpen {z : ℂ | ‖z‖ < 2 * z.im} :=
    isOpen_lt continuous_norm (continuous_const.mul Complex.continuous_im)
  have heq : hlnContractDomain d γMax =
      {z : ℂ | 0 < z.im} ∩ ({z : ℂ | ‖z‖ < 2 * z.im} ∩ {z : ℂ | 4 * d * γMax ^ 2 < z.im}) := by
    ext z
    simp only [mem_inter_iff, mem_hlnContractDomain_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hpos, hdiv, hbig⟩ ↦ ⟨hpos, (div_lt_iff₀ hpos).mp hdiv, hbig⟩,
      fun ⟨hpos, hmul, hbig⟩ ↦ ⟨hpos, (div_lt_iff₀ hpos).mpr hmul, hbig⟩⟩
  rw [heq]
  exact h1.inter (h3.inter h2)

/-- For all `d γMax : ℝ`, `hlnContractDomain d γMax` contains the accumulation sequence
`((max (4 * d * γMax²) 0 + 1 + (k + 1)⁻¹) : ℂ) * I` converging to
`((max (4 * d * γMax²) 0 + 1) : ℂ) * I`. -/
theorem exists_seq_hlnContractDomain_tendsto (d γMax : ℝ) :
    ∃ (z₀ : ℂ) (seq : ℕ → ℂ), z₀ ∈ hlnContractDomain d γMax ∧
      (∀ k : ℕ, seq k ∈ hlnContractDomain d γMax ∧ seq k ≠ z₀) ∧
      Tendsto seq atTop (𝓝 z₀) := by
  let y₀ : ℝ := max (4 * d * γMax ^ 2) 0 + 1
  let z₀ : ℂ := (y₀ : ℂ) * I
  let seq : ℕ → ℂ := fun k ↦ ((y₀ + ((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I
  have hy₀ : 0 < y₀ := by dsimp [y₀]; linarith [le_max_right (4 * d * γMax ^ 2) 0]
  have hyk (k : ℕ) : 0 < y₀ + ((k : ℝ) + 1)⁻¹ := by positivity
  refine ⟨z₀, seq, ?_, fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [mem_hlnContractDomain_iff, z₀, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hy₀.le, Complex.norm_I, mul_one, div_self hy₀.ne']
    exact ⟨hy₀, by norm_num, by dsimp [y₀]; linarith [le_max_left (4 * d * γMax ^ 2) 0]⟩
  · have hpos := hyk k
    simp only [mem_hlnContractDomain_iff, seq, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, Complex.norm_I, mul_one, div_self hpos.ne']
    exact ⟨hpos, by norm_num, by
      dsimp [y₀]
      have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith [le_max_left (4 * d * γMax ^ 2) 0]⟩
  · intro h
    have him := congrArg Complex.im h
    simp only [seq, z₀, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
    have h0 : ((k : ℝ) + 1)⁻¹ = 0 := by linarith
    exact (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne' h0
  · have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      ((tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_atTop_nhds_zero_nat).congr
        (fun k ↦ by push_cast; rw [one_div])
    have hsum : Tendsto (fun k : ℕ ↦ y₀ + ((k : ℝ) + 1)⁻¹) atTop (𝓝 y₀) := by
      simpa using tendsto_const_nhds.add hinv
    simpa [seq, z₀] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hsum).mul
      tendsto_const_nhds

end ContractDomain

end ProbabilityTheory
