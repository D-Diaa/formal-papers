module

public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Resolvent.RankOne

/-!
# Local Resolvent Bounds, Eigenvector Delocalization, and Spectral Counting

Deterministic semicircle stability bounds, Hermitian Schur entrywise identities, the
`HasLocalResolventBound` predicate, and its deterministic consequences: arbitrary unit eigenvector
delocalization, local eigenvalue counting, and zero-loss stability under rank-one and elementary
Hermitian rank-two updates.

## Main declarations

* Semicircle bounds: `norm_resolventTransform_semicircleReal_lt_one`,
  `inv_norm_add_one_le_norm_resolventTransform_semicircleReal`,
  `resolventTransform_sub_semicircleUnstableRoot_eq`,
  `norm_semicircleStabilityDenom_mono_im`.
* Schur entrywise bounds: `Matrix.IsHermitian.inv_sub_smul_one_apply_offDiag_eq_minor`,
  `Matrix.IsHermitian.norm_inv_sub_smul_one_apply_self_sub_semicircle_le`.
* Local resolvent bound and consequences: `HasLocalResolventBound`,
  `hasLocalResolventBound_def`, `HasLocalResolventBound.isHermitian`,
  `HasLocalResolventBound.mono`,
  `HasLocalResolventBound.norm_inv_sub_smul_one_apply_le`,
  `HasLocalResolventBound.norm_eigenvector_apply_le`,
  `HasLocalResolventBound.card_eigenvalues_mem_Icc_le`,
  `HasLocalResolventBound.card_eigenvalues₀_mem_Icc_le`,
  `HasLocalResolventBound.of_rank_one_add`,
  `HasLocalResolventBound.of_add_smul_symmElementary`,
  `HasLocalResolventBound.of_add_smul_skewHermitianElementary`.

## Source correspondence

Tao--Vu (2011), Acta Math. 206, §3; Erdős--Yau--Yin (2012), Adv. Math. 229, §3.
-/

public section
noncomputable section

open Complex MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### Deterministic semicircle bounds -/

section SemicircleBounds

/-- In the upper half-plane, the standard semicircle Stieltjes transform satisfies
`‖m_{sc}(z)‖ < 1`. -/
theorem norm_resolventTransform_semicircleReal_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ < 1 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hq
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hq
  change m * m + z * m + 1 = 0 at hq
  have hz_eq : z = -m - m⁻¹ := by
    apply mul_right_cancel₀ hm_ne
    rw [sub_mul, neg_mul, inv_mul_cancel₀ hm_ne]
    linear_combination hq
  have him_eq : z.im = m.im * ((Complex.normSq m)⁻¹ - 1) := by
    have h1 := congrArg Complex.im hz_eq
    simp only [sub_im, neg_im, Complex.inv_im, div_eq_mul_inv] at h1
    linarith
  have hpos_fac : 0 < (Complex.normSq m)⁻¹ - 1 := by
    nlinarith [him_eq, hz, hm_im]
  have hnsq_pos : 0 < Complex.normSq m := Complex.normSq_pos.mpr hm_ne
  have hnsq_lt : Complex.normSq m < 1 := by
    have hinv : 1 < (Complex.normSq m)⁻¹ := by linarith
    exact (one_lt_inv₀ hnsq_pos).mp hinv
  rw [Complex.normSq_eq_norm_sq] at hnsq_lt
  nlinarith [norm_nonneg m]

/-- Lower bound `(‖z‖ + 1)⁻¹ ≤ ‖m_{sc}(z)‖` in the upper half-plane. -/
theorem inv_norm_add_one_le_norm_resolventTransform_semicircleReal {z : ℂ} (hz : 0 < z.im) :
    (‖z‖ + 1)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hq
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hq
  change m * m + z * m + 1 = 0 at hq
  have h1 : m * (z + m) = -1 := by linear_combination hq
  have hnorm : 1 = ‖m‖ * ‖z + m‖ := by
    have := congrArg norm h1
    simpa [norm_mul, norm_neg, norm_one] using this.symm
  have hzm : ‖z + m‖ ≤ ‖z‖ + 1 := by
    linarith [norm_add_le z m, norm_resolventTransform_semicircleReal_lt_one hz]
  have hle : 1 ≤ ‖m‖ * (‖z‖ + 1) := by
    calc 1 = ‖m‖ * ‖z + m‖ := hnorm
      _ ≤ ‖m‖ * (‖z‖ + 1) := mul_le_mul_of_nonneg_left hzm (norm_nonneg m)
  exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)

/-- Exact difference between the stable and unstable semicircle roots:
`m_{sc}(z) - m_{sc}(z)⁻¹ = 2 m_{sc}(z) + z = semicircleStabilityDenom 0 1 z`. -/
theorem resolventTransform_sub_semicircleUnstableRoot_eq {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (semicircleReal 0 1) z - semicircleUnstableRoot 0 1 z =
      semicircleStabilityDenom 0 1 z := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hq
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hq
  rw [semicircleUnstableRoot_def, semicircleStabilityDenom_def]
  simp only [NNReal.coe_one, ofReal_one, one_mul, mul_one, ofReal_zero, sub_zero]
  apply mul_right_cancel₀ hm_ne
  rw [sub_mul, inv_mul_cancel₀ hm_ne]
  linear_combination -hq

/-- Monotonicity of `‖semicircleStabilityDenom 0 1 (E + η * I)‖` in `η > 0`. -/
theorem norm_semicircleStabilityDenom_mono_im {E η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) :
    ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₁ : ℂ) * Complex.I)‖ ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₂ : ℂ) * Complex.I)‖ := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hle
  have hz₁ : 0 < ((E : ℂ) + (η₁ : ℂ) * Complex.I).im := by simp [hη₁]
  have hz₂ : 0 < ((E : ℂ) + (η₂ : ℂ) * Complex.I).im := by simp [hη₂]
  rw [norm_semicircleStabilityDenom hz₁, norm_semicircleStabilityDenom hz₂]
  refine Real.sqrt_le_sqrt ?_
  have hsq_eq (η : ℝ) :
      ‖(((E : ℂ) + (η : ℂ) * Complex.I) - (0 : ℝ)) ^ 2 - 4 * ((1 : ℝ≥0) : ℂ)‖ ^ 2 =
        (E ^ 2 - 4) ^ 2 + 2 * (E ^ 2 + 4) * η ^ 2 + η ^ 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, mul_one, sq,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hsq_eq η₁, hsq_eq η₂]
  have hsq : η₁ ^ 2 ≤ η₂ ^ 2 := by nlinarith
  have h4 : η₁ ^ 4 ≤ η₂ ^ 4 := by nlinarith [sq_nonneg η₁, sq_nonneg η₂]
  nlinarith [sq_nonneg E]

end SemicircleBounds

end ProbabilityTheory

/-! ### Schur off-diagonal identity and diagonal stability -/

namespace Matrix.IsHermitian

section SchurEntrywise

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- Off-diagonal Schur complement identity: for `j ≠ i`,
`(A - z • 1)⁻¹ j.1 i = -((A - z • 1)⁻¹ i i * ((A^{(i)} - z • 1)⁻¹ *ᵥ a_i) j)`. -/
theorem inv_sub_smul_one_apply_offDiag_eq_minor (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (i : n) (j : {a : n // a ≠ i}) :
    (A - z • 1)⁻¹ j.1 i =
      -((A - z • 1)⁻¹ i i *
        (((A.submatrix (↑) (↑) : Matrix {a : n // a ≠ i} {a : n // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
          fun a : {a : n // a ≠ i} ↦ A a.1 i) j) := by
  let pMin : Matrix {a : n // a ≠ i} {a : n // a ≠ i} ℂ := A.submatrix (↑) (↑)
  let aCol : {a : n // a ≠ i} → ℂ := fun a ↦ A a.1 i
  have hu := (isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu' := (isUnit_iff_isUnit_det _).mp
    ((hA.submatrix ((↑) : {a : n // a ≠ i} → n)).isUnit_sub_smul_one_of_im_ne_zero
      (by simpa using hz))
  have hmul : (A - z • 1) * (A - z • 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hinv_left : (pMin - z • 1)⁻¹ * (pMin - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu'
  have hsys : (pMin - z • 1) *ᵥ (fun l : {a : n // a ≠ i} ↦ (A - z • 1)⁻¹ l.1 i) =
      -((A - z • 1)⁻¹ i i • aCol) := by
    ext m
    have hm := congrFun (congrFun hmul m.1) i
    rw [Matrix.mul_apply, Matrix.one_apply_ne m.2] at hm
    have hsplit : (A - z • 1) m.1 i * (A - z • 1)⁻¹ i i +
        ∑ l : {a : n // a ≠ i}, (A - z • 1) m.1 l.1 * (A - z • 1)⁻¹ l.1 i =
        ∑ l : n, (A - z • 1) m.1 l * (A - z • 1)⁻¹ l i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_bij (fun (l : {a : n // a ≠ i}) _ ↦ l.1)
        (fun l _ ↦ Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hsplit] at hm
    have hA_mi : (A - z • 1) m.1 i = aCol m := by simp [aCol, Matrix.one_apply_ne m.2]
    have hsum_eq : ∑ l : {a : n // a ≠ i}, (pMin - z • 1) m l * (A - z • 1)⁻¹ l.1 i =
        ∑ l : {a : n // a ≠ i}, (A - z • 1) m.1 l.1 * (A - z • 1)⁻¹ l.1 i := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [pMin, Matrix.one_apply, Subtype.ext_iff]
    change ∑ l : {a : n // a ≠ i}, (pMin - z • 1) m l * (A - z • 1)⁻¹ l.1 i =
      -((A - z • 1)⁻¹ i i * aCol m)
    rw [hsum_eq]; rw [hA_mi] at hm
    linear_combination hm
  have hvec : (fun l : {a : n // a ≠ i} ↦ (A - z • 1)⁻¹ l.1 i) =
      -((A - z • 1)⁻¹ i i • ((pMin - z • 1)⁻¹ *ᵥ aCol)) := by
    calc (fun l : {a : n // a ≠ i} ↦ (A - z • 1)⁻¹ l.1 i)
        = (pMin - z • 1)⁻¹ *ᵥ ((pMin - z • 1) *ᵥ fun l ↦ (A - z • 1)⁻¹ l.1 i) := by
            rw [mulVec_mulVec, hinv_left, one_mulVec]
      _ = -((A - z • 1)⁻¹ i i • ((pMin - z • 1)⁻¹ *ᵥ aCol)) := by
            rw [hsys, mulVec_neg, mulVec_smul]
  simpa only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using congrFun hvec j

/-- Uniform diagonal Schur stability bound without `‖m_{sc}(z)‖⁻¹` loss:
if `‖m_A(z) - m_{sc}(z)‖ + ‖ε_i(z)‖ ≤ 1 / 2`, then
`‖R_{ii}(z) - m_{sc}(z)‖ ≤ 2 * (‖m_A(z) - m_{sc}(z)‖ + ‖ε_i(z)‖)`. -/
theorem norm_inv_sub_smul_one_apply_self_sub_semicircle_le (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (i : n)
    (hsmall : ‖((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace -
        resolventTransform (semicircleReal 0 1) z‖ + ‖A.schurFluctuation 1 z i‖ ≤ 1 / 2) :
    ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      2 * (‖((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace -
        resolventTransform (semicircleReal 0 1) z‖ + ‖A.schurFluctuation 1 z i‖) := by
  set mA : ℂ := ((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace
  set mSc : ℂ := resolventTransform (semicircleReal 0 1) z
  set eps : ℂ := A.schurFluctuation 1 z i
  set Rii : ℂ := (A - z • 1)⁻¹ i i
  have hRii_ne : Rii ≠ 0 := by
    have him := hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) i
    exact fun h0 ↦ by simp [Rii, h0] at him
  have hRii_eq : Rii * (eps - z - mA) = 1 := by
    have h1 := hA.inv_sub_smul_one_apply_self_eq_schurFluctuation 1 hz.ne' i
    simp only [NNReal.coe_one, ofReal_one, one_mul] at h1
    change Rii = (eps - z - mA)⁻¹ at h1
    have hden_ne : eps - z - mA ≠ 0 := fun h0 ↦ hRii_ne (by simpa [h0] using h1)
    rw [h1, inv_mul_cancel₀ hden_ne]
  have hmSc_eq : mSc * (-z - mSc) = 1 := by
    have hq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at hq
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hq
    change mSc * mSc + z * mSc + 1 = 0 at hq
    linear_combination -hq
  have hdiff : Rii - mSc = mSc * Rii * (mA - mSc - eps) := by
    linear_combination mSc * hRii_eq - Rii * hmSc_eq
  have hmSc_lt : ‖mSc‖ < 1 := norm_resolventTransform_semicircleReal_lt_one hz
  have hRii_le : ‖Rii‖ ≤ ‖Rii - mSc‖ + 1 := by
    have htri : ‖Rii‖ ≤ ‖Rii - mSc‖ + ‖mSc‖ := by
      simpa [sub_add_cancel] using norm_add_le (Rii - mSc) mSc
    linarith
  have hsub_le : ‖mA - mSc - eps‖ ≤ ‖mA - mSc‖ + ‖eps‖ := norm_sub_le (mA - mSc) eps
  have hprod : ‖Rii - mSc‖ ≤ (‖Rii - mSc‖ + 1) * (‖mA - mSc‖ + ‖eps‖) := by
    calc ‖Rii - mSc‖
        = ‖mSc‖ * ‖Rii‖ * ‖mA - mSc - eps‖ := by rw [hdiff, norm_mul, norm_mul]
      _ ≤ 1 * (‖Rii - mSc‖ + 1) * (‖mA - mSc‖ + ‖eps‖) := by gcongr
      _ = (‖Rii - mSc‖ + 1) * (‖mA - mSc‖ + ‖eps‖) := by rw [one_mul]
  nlinarith [norm_nonneg (Rii - mSc)]

end SchurEntrywise

end Matrix.IsHermitian

namespace ProbabilityTheory

/-! ### Local resolvent bound predicate and deterministic consequences -/

section LocalResolventBound

/-- Entrywise local semicircle resolvent bound on `{E + η I : |E| ≤ M, m^{-1+30ε} ≤ η ≤ 2}`. -/
def HasLocalResolventBound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (ε M Λ : ℝ) : Prop :=
  A.IsHermitian ∧
  ∀ E η : ℝ, |E| ≤ M → (m : ℝ) ^ (-1 + 30 * ε) ≤ η → η ≤ 2 →
    ∀ a b : Fin m,
      ‖(A - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)
         else 0)‖ ≤ Λ

/-- Definitional expansion of `ProbabilityTheory.HasLocalResolventBound`. -/
theorem hasLocalResolventBound_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (ε M Λ : ℝ) :
    HasLocalResolventBound A ε M Λ ↔
      A.IsHermitian ∧
      ∀ E η : ℝ, |E| ≤ M → (m : ℝ) ^ (-1 + 30 * ε) ≤ η → η ≤ 2 →
        ∀ a b : Fin m,
          ‖(A - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ a b -
            (if a = b then resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)
             else 0)‖ ≤ Λ := Iff.rfl

/-- Any matrix satisfying `HasLocalResolventBound` is Hermitian. -/
theorem HasLocalResolventBound.isHermitian {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {ε M Λ : ℝ} (hL : HasLocalResolventBound A ε M Λ) : A.IsHermitian := hL.1

/-- Monotonicity of `HasLocalResolventBound` in the spectral box radius `M` and tolerance `Λ`. -/
theorem HasLocalResolventBound.mono {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {ε M M' Λ Λ' : ℝ} (hL : HasLocalResolventBound A ε M Λ) (hM : M' ≤ M) (hΛ : Λ ≤ Λ') :
    HasLocalResolventBound A ε M' Λ' :=
  ⟨hL.1, fun E η hE hη1 hη2 a b ↦ (hL.2 E η (hE.trans hM) hη1 hη2 a b).trans hΛ⟩

/-- Every entry of the resolvent on the spectral domain is bounded by `1 + Λ`. -/
theorem HasLocalResolventBound.norm_inv_sub_smul_one_apply_le {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {ε M Λ : ℝ} (hL : HasLocalResolventBound A ε M Λ)
    {E η : ℝ} (hE : |E| ≤ M) (hη_pos : 0 < η) (hη1 : (m : ℝ) ^ (-1 + 30 * ε) ≤ η) (hη2 : η ≤ 2)
    (a b : Fin m) :
    ‖(A - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ a b‖ ≤ 1 + Λ := by
  set z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  have hz : 0 < z.im := by simp [z, hη_pos]
  have hdiff := hL.2 E η hE hη1 hη2 a b
  split_ifs at hdiff with hab
  · have htri : ‖(A - z • 1)⁻¹ a b‖ ≤ ‖(A - z • 1)⁻¹ a b -
        resolventTransform (semicircleReal 0 1) z‖ +
        ‖resolventTransform (semicircleReal 0 1) z‖ := by
      simpa [sub_add_cancel] using
        norm_add_le ((A - z • 1)⁻¹ a b - resolventTransform (semicircleReal 0 1) z)
          (resolventTransform (semicircleReal 0 1) z)
    linarith [norm_resolventTransform_semicircleReal_lt_one hz]
  · simp only [sub_zero] at hdiff
    linarith

/-- **Eigenvector delocalization**: if `HasLocalResolventBound A ε M Λ` holds with `Λ ≤ 1`,
then every unit eigenvector `v` of `A` with eigenvalue `|μ| ≤ M` satisfies
`‖v a‖ ≤ 2 * m ^ (-1/2 + 15 * ε)`. -/
theorem HasLocalResolventBound.norm_eigenvector_apply_le {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {ε M Λ : ℝ} (hL : HasLocalResolventBound A ε M Λ)
    (hm : 1 ≤ m) (hΛ : Λ ≤ 1) (hη₀ : (m : ℝ) ^ (-1 + 30 * ε) ≤ 2)
    {v : EuclideanSpace ℂ (Fin m)} (hv_norm : ‖v‖ = 1) {μ : ℝ} (hμ : |μ| ≤ M)
    (heig : A *ᵥ v.ofLp = (μ : ℂ) • v.ofLp) (a : Fin m) :
    ‖v.ofLp a‖ ≤ 2 * (m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε) := by
  set η : ℝ := (m : ℝ) ^ (-1 + 30 * ε)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hm_pos _
  set z : ℂ := (μ : ℂ) + (η : ℂ) * Complex.I
  have hz : 0 < z.im := by simp [z, hη_pos]
  have hR_eq : (A - z • 1) *ᵥ v.ofLp = (-(η : ℂ) * Complex.I) • v.ofLp := by
    rw [Matrix.sub_mulVec, heig, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul]
    congr 1; simp [z]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hL.1.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne'))
  have hv_eq : v.ofLp = (-(η : ℂ) * Complex.I) • ((A - z • 1)⁻¹ *ᵥ v.ofLp) := by
    calc v.ofLp = ((A - z • 1)⁻¹ * (A - z • 1)) *ᵥ v.ofLp := by
            rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      _ = (A - z • 1)⁻¹ *ᵥ ((A - z • 1) *ᵥ v.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (-(η : ℂ) * Complex.I) • ((A - z • 1)⁻¹ *ᵥ v.ofLp) := by
            rw [hR_eq, Matrix.mulVec_smul]
  have hcoord : ‖v.ofLp a‖ = η * ‖((A - z • 1)⁻¹ *ᵥ v.ofLp) a‖ := by
    have h1 := congrArg (fun f : Fin m → ℂ ↦ ‖f a‖) hv_eq
    simpa [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hη_pos.le,
      Complex.norm_I] using h1
  let x : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun b ↦ star ((A - z • 1)⁻¹ a b)
  have hinner : ⟪x, v⟫_ℂ = ((A - z • 1)⁻¹ *ᵥ v.ofLp) a := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    change ∑ b, star (star ((A - z • 1)⁻¹ a b)) * v.ofLp b = ∑ b, (A - z • 1)⁻¹ a b * v.ofLp b
    simp_rw [star_star]
  have hcs : ‖((A - z • 1)⁻¹ *ᵥ v.ofLp) a‖ ^ 2 ≤ ((A - z • 1)⁻¹ a a).im / η := by
    have h1 : ‖((A - z • 1)⁻¹ *ᵥ v.ofLp) a‖ ≤ ‖x‖ * ‖v‖ := by
      rw [← hinner]; exact norm_inner_le_norm x v
    rw [hv_norm, mul_one] at h1
    have h2 : ‖((A - z • 1)⁻¹ *ᵥ v.ofLp) a‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq] at h2
    have hx_eq : ∑ b : Fin m, ‖x.ofLp b‖ ^ 2 = ∑ b : Fin m, ‖(A - z • 1)⁻¹ a b‖ ^ 2 := by
      refine Finset.sum_congr rfl fun b _ ↦ by simp [x]
    rw [hx_eq] at h2
    have hward := hL.1.sum_norm_inv_sub_smul_one_apply_sq (z := z) (by simpa using hz.ne') a
    simpa [z] using h2.trans_eq hward
  have hRaa_le : ((A - z • 1)⁻¹ a a).im ≤ 2 := by
    calc ((A - z • 1)⁻¹ a a).im ≤ |((A - z • 1)⁻¹ a a).im| := le_abs_self _
      _ ≤ ‖(A - z • 1)⁻¹ a a‖ := Complex.abs_im_le_norm _
      _ ≤ 1 + Λ := hL.norm_inv_sub_smul_one_apply_le hμ hη_pos le_rfl hη₀ a a
      _ ≤ 2 := by linarith
  have hsq : ‖v.ofLp a‖ ^ 2 ≤ 2 * η := by
    rw [hcoord, mul_pow]
    calc η ^ 2 * ‖((A - z • 1)⁻¹ *ᵥ v.ofLp) a‖ ^ 2
        ≤ η ^ 2 * (((A - z • 1)⁻¹ a a).im / η) := by gcongr
      _ = η * ((A - z • 1)⁻¹ a a).im := by field_simp [hη_pos.ne']
      _ ≤ η * 2 := by gcongr
      _ = 2 * η := mul_comm _ _
  have hrpow_sq : ((m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε)) ^ 2 = η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    congr 1; push_cast; ring
  have hsq4 : ‖v.ofLp a‖ ^ 2 ≤ (2 * (m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε)) ^ 2 := by
    rw [mul_pow, hrpow_sq]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq4

/-- **Local eigenvalue count** (indexed by `hL.isHermitian.eigenvalues`):
if `HasLocalResolventBound A ε M Λ` holds with `Λ ≤ 1` and `‖A‖ ≤ M - 2`, then for every `E : ℝ`
and every `r ≥ m ^ (-1 + 30 * ε)`, at most `4 * m * r` eigenvalues lie within `r` of `E`. -/
theorem HasLocalResolventBound.card_eigenvalues_mem_Icc_le {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {ε M Λ : ℝ} (hL : HasLocalResolventBound A ε M Λ)
    (hm : 1 ≤ m) (hΛ : Λ ≤ 1) (hnorm : ‖A‖ ≤ M - 2)
    (E : ℝ) {r : ℝ} (hr : (m : ℝ) ^ (-1 + 30 * ε) ≤ r) :
    ((Finset.univ.filter fun β : Fin m ↦ |hL.isHermitian.eigenvalues β - E| ≤ r).card : ℝ) ≤
      4 * (m : ℝ) * r := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hr_pos : 0 < r := (Real.rpow_pos_of_pos hm_pos _).trans_le hr
  by_cases hr2 : r ≤ 2
  · by_cases hE : |E| ≤ M
    · set z : ℂ := (E : ℂ) + (r : ℂ) * Complex.I
      have hz : 0 < z.im := by simp [z, hr_pos]
      set S := Finset.univ.filter fun β : Fin m ↦ |hL.isHermitian.eigenvalues β - E| ≤ r
      have htr_eq := hL.isHermitian.trace_inv_sub_smul_one
        (hL.isHermitian.notMem_spectrum_of_im_ne_zero (z := z) (by simpa using hz.ne'))
      have him_term (β : Fin m) :
          (((hL.isHermitian.eigenvalues β : ℂ) - z)⁻¹).im =
            r / ((hL.isHermitian.eigenvalues β - E) ^ 2 + r ^ 2) := by
        rw [Complex.inv_im, Complex.normSq_apply]
        simp only [z, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
          zero_sub, neg_neg, neg_mul_neg, sq]
      have him_tr : ((A - z • 1)⁻¹.trace).im =
          ∑ β : Fin m, r / ((hL.isHermitian.eigenvalues β - E) ^ 2 + r ^ 2) := by
        rw [htr_eq, Complex.im_sum]
        exact Finset.sum_congr rfl fun β _ ↦ him_term β
      have hlow : (S.card : ℝ) * (2 * r)⁻¹ ≤ ((A - z • 1)⁻¹.trace).im := by
        rw [him_tr]
        calc (S.card : ℝ) * (2 * r)⁻¹
            = ∑ _β ∈ S, (2 * r)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ β ∈ S, r / ((hL.isHermitian.eigenvalues β - E) ^ 2 + r ^ 2) := by
              refine Finset.sum_le_sum fun β hβ ↦ ?_
              have hβ' : |hL.isHermitian.eigenvalues β - E| ≤ r := (Finset.mem_filter.mp hβ).2
              have hsq : (hL.isHermitian.eigenvalues β - E) ^ 2 ≤ r ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hβ' 2
              have hden_pos : 0 < (hL.isHermitian.eigenvalues β - E) ^ 2 + r ^ 2 := by positivity
              rw [le_div_iff₀ hden_pos]
              have hle2 : (2 * r)⁻¹ * ((hL.isHermitian.eigenvalues β - E) ^ 2 + r ^ 2) ≤
                  (2 * r)⁻¹ * (2 * r ^ 2) := by gcongr; linarith
              exact hle2.trans_eq (by field_simp [hr_pos.ne'])
          _ ≤ ∑ β : Fin m, r / ((hL.isHermitian.eigenvalues β - E) ^ 2 + r ^ 2) :=
              Finset.sum_le_univ_sum_of_nonneg fun β ↦ by positivity
      have hup : ((A - z • 1)⁻¹.trace).im ≤ 2 * (m : ℝ) := by
        change (∑ a : Fin m, (A - z • 1)⁻¹ a a).im ≤ 2 * (m : ℝ)
        rw [Complex.im_sum]
        calc ∑ a : Fin m, ((A - z • 1)⁻¹ a a).im
            ≤ ∑ a : Fin m, (2 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
              calc ((A - z • 1)⁻¹ a a).im ≤ |((A - z • 1)⁻¹ a a).im| := le_abs_self _
                _ ≤ ‖(A - z • 1)⁻¹ a a‖ := Complex.abs_im_le_norm _
                _ ≤ 1 + Λ := hL.norm_inv_sub_smul_one_apply_le hE hr_pos hr hr2 a a
                _ ≤ 2 := by linarith
          _ = 2 * (m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_comm]
      have hprod : (S.card : ℝ) * (2 * r)⁻¹ ≤ 2 * (m : ℝ) := hlow.trans hup
      have hmul := mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ 2 * r)
      rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at hmul
      linarith
    · push Not at hE
      have hempty : (Finset.univ.filter fun β : Fin m ↦
          |hL.isHermitian.eigenvalues β - E| ≤ r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro β _
        push Not
        have hβ_le : |hL.isHermitian.eigenvalues β| ≤ M - 2 := by
          have h1 : ‖hL.isHermitian.eigenvalues β‖ ≤ ‖hL.isHermitian.eigenvalues‖ :=
            norm_le_pi_norm _ β
          rw [← hL.isHermitian.l2_opNorm_eq_norm_eigenvalues, Real.norm_eq_abs] at h1
          exact h1.trans hnorm
        have htri : |E| - |hL.isHermitian.eigenvalues β| ≤ |hL.isHermitian.eigenvalues β - E| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub E _
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  · push Not at hr2
    have hcard : ((Finset.univ.filter fun β : Fin m ↦
        |hL.isHermitian.eigenvalues β - E| ≤ r).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    nlinarith

/-- **Local eigenvalue count** (indexed by `hL.isHermitian.eigenvalues₀`). -/
theorem HasLocalResolventBound.card_eigenvalues₀_mem_Icc_le {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {ε M Λ : ℝ} (hL : HasLocalResolventBound A ε M Λ)
    (hm : 1 ≤ m) (hΛ : Λ ≤ 1) (hnorm : ‖A‖ ≤ M - 2)
    (E : ℝ) {r : ℝ} (hr : (m : ℝ) ^ (-1 + 30 * ε) ≤ r) :
    ((Finset.univ.filter fun β : Fin (Fintype.card (Fin m)) ↦
        |hL.isHermitian.eigenvalues₀ β - E| ≤ r).card : ℝ) ≤ 4 * (m : ℝ) * r := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have hbij : (Finset.univ.filter fun β : Fin (Fintype.card (Fin m)) ↦
        |hL.isHermitian.eigenvalues₀ β - E| ≤ r).card =
      (Finset.univ.filter fun β : Fin m ↦ |hL.isHermitian.eigenvalues β - E| ≤ r).card := by
    refine Finset.card_bij (fun β _ ↦ e β) (fun β hβ ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun b hb ↦ ⟨e.symm b, ?_, e.apply_symm_apply b⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
      simpa [Matrix.IsHermitian.eigenvalues, e] using hβ
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      simpa [Matrix.IsHermitian.eigenvalues, e] using hb
  rw [hbij]
  exact hL.card_eigenvalues_mem_Icc_le hm hΛ hnorm E hr

/-- Rank-one Hermitian update stability for `HasLocalResolventBound` with zero `η₀⁻¹` loss. -/
theorem HasLocalResolventBound.of_rank_one_add {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {ε M Λ : ℝ} (hL : HasLocalResolventBound A ε M Λ) (hm : 1 ≤ m) (hΛ : Λ ≤ 1)
    (u : Fin m → ℂ) {B_u c : ℝ} (hu : ∑ k : Fin m, ‖u k‖ ≤ B_u)
    (hc : |c| * B_u ^ 2 * 2 ≤ 1 / 2) :
    HasLocalResolventBound (A + (c : ℂ) • Matrix.vecMulVec u (star u)) ε M
      (Λ + 8 * |c| * B_u ^ 2) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hBu_nn : 0 ≤ B_u := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hu
  have huH : (Matrix.vecMulVec u (star u)).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec]
  have hB : (A + (c : ℂ) • Matrix.vecMulVec u (star u)).IsHermitian :=
    hL.1.add (huH.smul (by simp [IsSelfAdjoint]))
  refine ⟨hB, fun E η hE hη1 hη2 a b ↦ ?_⟩
  have hη_pos : 0 < η := (Real.rpow_pos_of_pos hm_pos _).trans_le hη1
  set z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  have hz : z.im ≠ 0 := by simp [z, hη_pos.ne']
  set R := (A - z • 1)⁻¹
  have hR_le (i j : Fin m) : ‖R i j‖ ≤ 2 :=
    (hL.norm_inv_sub_smul_one_apply_le hE hη_pos hη1 hη2 i j).trans (by linarith)
  have hRu (i : Fin m) : ‖(R *ᵥ u) i‖ ≤ 2 * B_u := by
    change ‖∑ k, R i k * u k‖ ≤ 2 * B_u
    calc ‖∑ k, R i k * u k‖
        ≤ ∑ k, ‖R i k * u k‖ := norm_sum_le _ _
      _ ≤ ∑ k, 2 * ‖u k‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hR_le i k) (norm_nonneg _)
      _ = 2 * ∑ k, ‖u k‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * B_u := by gcongr
  have huR (j : Fin m) : ‖(star u ᵥ* R) j‖ ≤ 2 * B_u := by
    change ‖∑ k, star (u k) * R k j‖ ≤ 2 * B_u
    calc ‖∑ k, star (u k) * R k j‖
        ≤ ∑ k, ‖star (u k) * R k j‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖u k‖ * 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left (hR_le k j) (norm_nonneg _)
      _ = (∑ k, ‖u k‖) * 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ B_u * 2 := by gcongr
      _ = 2 * B_u := mul_comm _ _
  have hquad : ‖star u ⬝ᵥ (R *ᵥ u)‖ ≤ 2 * B_u ^ 2 := by
    change ‖∑ k, star (u k) * (R *ᵥ u) k‖ ≤ 2 * B_u ^ 2
    calc ‖∑ k, star (u k) * (R *ᵥ u) k‖
        ≤ ∑ k, ‖star (u k) * (R *ᵥ u) k‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖u k‖ * (2 * B_u) := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left (hRu k) (norm_nonneg _)
      _ = (∑ k, ‖u k‖) * (2 * B_u) := (Finset.sum_mul _ _ _).symm
      _ ≤ B_u * (2 * B_u) := by gcongr
      _ = 2 * B_u ^ 2 := by ring
  have hden_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (c : ℂ) * (star u ⬝ᵥ (R *ᵥ u))‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-((c : ℂ) * (star u ⬝ᵥ (R *ᵥ u))))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : |c| * ‖star u ⬝ᵥ (R *ᵥ u)‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hquad (abs_nonneg c)).trans (by linarith)
    linarith
  have hupd : (A + (c : ℂ) • Matrix.vecMulVec u (star u) - z • 1)⁻¹ a b =
      R a b - (c : ℂ) / (1 + (c : ℂ) * (star u ⬝ᵥ (R *ᵥ u))) *
        ((R *ᵥ u) a * (star u ᵥ* R) b) := by
    simpa [R] using
      hL.1.inv_add_smul_vecMulVec_sub_smul_one_apply c u (z := z) (by simpa using hz) a b
  have hcorr : ‖(A + (c : ℂ) • Matrix.vecMulVec u (star u) - z • 1)⁻¹ a b - R a b‖ ≤
      8 * |c| * B_u ^ 2 := by
    rw [hupd, sub_sub_cancel_left, norm_neg, norm_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, norm_mul]
    have hdiv : |c| / ‖(1 : ℂ) + (c : ℂ) * (star u ⬝ᵥ (R *ᵥ u))‖ ≤ 2 * |c| := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hden_ge (abs_nonneg c)]
    calc |c| / ‖(1 : ℂ) + (c : ℂ) * (star u ⬝ᵥ (R *ᵥ u))‖ * (‖(R *ᵥ u) a‖ * ‖(star u ᵥ* R) b‖)
        ≤ (2 * |c|) * ((2 * B_u) * (2 * B_u)) := by
            gcongr
            · exact hRu a
            · exact huR b
      _ = 8 * |c| * B_u ^ 2 := by ring
  have htri : ‖(A + (c : ℂ) • Matrix.vecMulVec u (star u) - z • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
      ‖(A + (c : ℂ) • Matrix.vecMulVec u (star u) - z • 1)⁻¹ a b - R a b‖ +
      ‖R a b - (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      ((A + (c : ℂ) • Matrix.vecMulVec u (star u) - z • 1)⁻¹ a b - R a b)
      (R a b - (if a = b then resolventTransform (semicircleReal 0 1) z else 0))
  linarith [hL.2 E η hE hη1 hη2 a b]

private lemma sum_norm_piSingle_eq_one {m : ℕ} (p : Fin m) :
    ∑ k : Fin m, ‖(Pi.single p (1 : ℂ) : Fin m → ℂ) k‖ = 1 := by
  simp [Pi.single_apply, apply_ite norm]

private lemma sum_norm_piSingle_add_le {m : ℕ} (p q : Fin m) (α : ℂ) (hα : ‖α‖ = 1) :
    ∑ k : Fin m, ‖(Pi.single p (1 : ℂ) + α • Pi.single q (1 : ℂ) : Fin m → ℂ) k‖ ≤ 2 := by
  calc ∑ k : Fin m, ‖(Pi.single p (1 : ℂ) + α • Pi.single q (1 : ℂ) : Fin m → ℂ) k‖
      ≤ ∑ k : Fin m, (‖(Pi.single p (1 : ℂ) : Fin m → ℂ) k‖ +
          ‖(α • Pi.single q (1 : ℂ) : Fin m → ℂ) k‖) :=
        Finset.sum_le_sum fun k _ ↦ norm_add_le _ _
    _ = ∑ k : Fin m, ‖(Pi.single p (1 : ℂ) : Fin m → ℂ) k‖ +
          ∑ k : Fin m, ‖α‖ * ‖(Pi.single q (1 : ℂ) : Fin m → ℂ) k‖ := by
        rw [Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp
    _ = 1 + 1 := by
        rw [hα]; simp [sum_norm_piSingle_eq_one]
    _ = 2 := by norm_num

private lemma symmElementary_eq_rank_two {m : ℕ} {p q : Fin m} (hpq : p ≠ q) :
    Matrix.symmElementary p q =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (Pi.single p (1 : ℂ) + (1 : ℂ) • Pi.single q 1)
          (star (Pi.single p (1 : ℂ) + (1 : ℂ) • Pi.single q 1)) +
      ((-(1 / 2) : ℝ) : ℂ) •
        Matrix.vecMulVec (Pi.single p (1 : ℂ) + (-1 : ℂ) • Pi.single q 1)
          (star (Pi.single p (1 : ℂ) + (-1 : ℂ) • Pi.single q 1)) := by
  ext i j
  rw [Matrix.symmElementary_of_ne hpq]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.single_apply,
    Pi.add_apply, Pi.smul_apply, Pi.star_apply, Pi.single_apply, smul_eq_mul, one_mul, neg_mul,
    ofReal_div, ofReal_one, ofReal_ofNat, ofReal_neg, star_add, star_neg]
  have hpi : (p = i) = (i = p) := propext eq_comm
  have hqi : (q = i) = (i = q) := propext eq_comm
  have hpj : (p = j) = (j = p) := propext eq_comm
  have hqj : (q = j) = (j = q) := propext eq_comm
  simp only [hpi, hqi, hpj, hqj]
  by_cases hi1 : i = p <;> by_cases hi2 : i = q <;>
    by_cases hj1 : j = p <;> by_cases hj2 : j = q
  all_goals
    first
    | exact absurd (hi1.symm.trans hi2) hpq
    | exact absurd (hj1.symm.trans hj2) hpq
    | (simp only [hi1, hi2, hj1, hj2, hpq, hpq.symm, ↓reduceIte, and_true, and_false,
        star_one, star_zero]; ring)

private lemma skewHermitianElementary_eq_rank_two {m : ℕ} {p q : Fin m} (hpq : p ≠ q) :
    Matrix.skewHermitianElementary p q =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (Pi.single p (1 : ℂ) + (-Complex.I) • Pi.single q 1)
          (star (Pi.single p (1 : ℂ) + (-Complex.I) • Pi.single q 1)) +
      ((-(1 / 2) : ℝ) : ℂ) •
        Matrix.vecMulVec (Pi.single p (1 : ℂ) + Complex.I • Pi.single q 1)
          (star (Pi.single p (1 : ℂ) + Complex.I • Pi.single q 1)) := by
  ext i j
  rw [Matrix.skewHermitianElementary_of_ne hpq]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.single_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply, Pi.single_apply, smul_eq_mul,
    ofReal_div, ofReal_one, ofReal_ofNat, ofReal_neg, star_add, star_mul', star_neg,
    Complex.star_def, Complex.conj_I]
  have hpi : (p = i) = (i = p) := propext eq_comm
  have hqi : (q = i) = (i = q) := propext eq_comm
  have hpj : (p = j) = (j = p) := propext eq_comm
  have hqj : (q = j) = (j = q) := propext eq_comm
  simp only [hpi, hqi, hpj, hqj]
  by_cases hi1 : i = p <;> by_cases hi2 : i = q <;>
    by_cases hj1 : j = p <;> by_cases hj2 : j = q
  all_goals
    first
    | exact absurd (hi1.symm.trans hi2) hpq
    | exact absurd (hj1.symm.trans hj2) hpq
    | (simp only [hi1, hi2, hj1, hj2, hpq, hpq.symm, ↓reduceIte, and_true, and_false,
        map_one, map_zero]; ring)

/-- Stability of `HasLocalResolventBound` under adding `t • symmElementary p q`. -/
theorem HasLocalResolventBound.of_add_smul_symmElementary {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {ε M Λ : ℝ} (hL : HasLocalResolventBound A ε M Λ)
    (hm : 1 ≤ m) (hΛ : Λ ≤ 1 / 2) (p q : Fin m) {t : ℝ} (ht : |t| ≤ 1 / 32) :
    HasLocalResolventBound (A + (t : ℂ) • Matrix.symmElementary p q) ε M (Λ + 32 * |t|) := by
  by_cases hpq : p = q
  · subst hpq
    have h1 : Matrix.symmElementary p p =
        Matrix.vecMulVec (Pi.single p (1 : ℂ)) (star (Pi.single p (1 : ℂ))) := by
      ext i j
      rw [Matrix.symmElementary_self]
      simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
      have hpi : (p = i) = (i = p) := propext eq_comm
      have hpj : (p = j) = (j = p) := propext eq_comm
      simp only [hpi, hpj]
      by_cases hi : i = p <;> by_cases hj : j = p <;> simp [hi, hj]
    rw [h1]
    have hsum : ∑ k : Fin m, ‖(Pi.single p (1 : ℂ) : Fin m → ℂ) k‖ ≤ 1 :=
      (sum_norm_piSingle_eq_one p).le
    exact (hL.of_rank_one_add hm (by linarith) (Pi.single p 1) hsum (by linarith)).mono le_rfl
      (by linarith [abs_nonneg t])
  · rw [symmElementary_eq_rank_two hpq, smul_add, smul_smul, smul_smul, ← add_assoc]
    have h1 : (t : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((t / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (t : ℂ) * ((-(1 / 2) : ℝ) : ℂ) = ((-(t / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2]
    have hstep1 := hL.of_rank_one_add hm (by linarith)
      (Pi.single p (1 : ℂ) + (1 : ℂ) • Pi.single q 1)
      (sum_norm_piSingle_add_le p q 1 (by simp))
      (c := t / 2) (by rw [abs_div, abs_two]; linarith)
    have hΛ1 : Λ + 8 * |t / 2| * 2 ^ 2 ≤ 1 := by rw [abs_div, abs_two]; linarith
    have hstep2 := hstep1.of_rank_one_add hm hΛ1
      (Pi.single p (1 : ℂ) + (-1 : ℂ) • Pi.single q 1)
      (sum_norm_piSingle_add_le p q (-1) (by simp))
      (c := -(t / 2)) (by rw [abs_neg, abs_div, abs_two]; linarith)
    exact hstep2.mono le_rfl (by rw [abs_neg, abs_div, abs_two]; linarith)

/-- Stability of `HasLocalResolventBound` under adding `t • skewHermitianElementary p q`. -/
theorem HasLocalResolventBound.of_add_smul_skewHermitianElementary {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {ε M Λ : ℝ} (hL : HasLocalResolventBound A ε M Λ)
    (hm : 1 ≤ m) (hΛ : Λ ≤ 1 / 2) (p q : Fin m) {t : ℝ} (ht : |t| ≤ 1 / 32) :
    HasLocalResolventBound (A + (t : ℂ) • Matrix.skewHermitianElementary p q) ε M
      (Λ + 32 * |t|) := by
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.skewHermitianElementary_self, smul_zero, add_zero]
    exact hL.mono le_rfl (by linarith [abs_nonneg t])
  · rw [skewHermitianElementary_eq_rank_two hpq, smul_add, smul_smul, smul_smul, ← add_assoc]
    have h1 : (t : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((t / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (t : ℂ) * ((-(1 / 2) : ℝ) : ℂ) = ((-(t / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2]
    have hstep1 := hL.of_rank_one_add hm (by linarith)
      (Pi.single p (1 : ℂ) + (-Complex.I) • Pi.single q 1)
      (sum_norm_piSingle_add_le p q (-Complex.I) (by simp))
      (c := t / 2) (by rw [abs_div, abs_two]; linarith)
    have hΛ1 : Λ + 8 * |t / 2| * 2 ^ 2 ≤ 1 := by rw [abs_div, abs_two]; linarith
    have hstep2 := hstep1.of_rank_one_add hm hΛ1
      (Pi.single p (1 : ℂ) + Complex.I • Pi.single q 1)
      (sum_norm_piSingle_add_le p q Complex.I (by simp))
      (c := -(t / 2)) (by rw [abs_neg, abs_div, abs_two]; linarith)
    exact hstep2.mono le_rfl (by rw [abs_neg, abs_div, abs_two]; linarith)

end LocalResolventBound

end ProbabilityTheory
