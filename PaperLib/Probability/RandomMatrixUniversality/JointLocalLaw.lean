module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeGridBootstrap

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

/-!
# Strong Local Semicircle Law and Upper-Edge Rigidity

This module upgrades the finite-step 2D-grid bootstrap of `EdgeGridBootstrap` to the continuous
spectral domain `|z.re| ≤ N, N^{-4/5} ≤ z.im ≤ 10`, establishing both the entrywise and averaged
strong local semicircle laws and upper-edge eigenvalue rigidity for standard real symmetric Wigner
ensembles with uniform finite moments.

## Main declarations

* `ProbabilityTheory.strong_local_semicircle_law_real_wigner`: for every moment envelope `μ`,
  tolerance `ε > 0`, and decay exponent `D : ℕ`, yields measurable events `Ω` (independent of the
  entry laws `ν` and diagonal variance `c₂`) of complement probability `≤ C_prob / N^D` on which
  the averaged resolvent error is `≤ N^ε / (N z.im)` and every diagonal/off-diagonal resolvent
  entry satisfies the optimal `N^ε (√(Im m_sc / (N z.im)) + (N z.im)⁻¹ + N^{-1/2})` bound across
  `|z.re| ≤ N, N^{-4/5} ≤ z.im ≤ 10`.
* `ProbabilityTheory.measureReal_exists_eigenvalue_gt_le`: upper-edge rigidity showing that every
  eigenvalue lies in `(-∞, 2 + N^{-2/3 + ε₀}]` outside a measurable event of probability
  `≤ C_prob / N^D`, uniformly over standard real Wigner families with moment envelope `μ`.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Continuous-Domain Grid Projection Helpers -/

section LocalLawHelpers

/-- There exists a finite bootstrap depth `M` with `1 - bootstrapExp M ≤ ε`. -/
private lemma exists_nat_one_sub_bootstrapExp_le {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 - bootstrapExp M ≤ ε := by
  let M : ℕ := Nat.ceil (1 / ε) + 1
  refine ⟨M, ?_⟩
  rw [one_sub_bootstrapExp]
  have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ M := by
    exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
  have hceil : 1 / ε ≤ (M : ℝ) := by
    have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (M : ℝ) = (Nat.ceil (1 / ε) : ℝ) + 1 := by dsimp only [M]; push_cast; ring
    linarith
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h2M_ge : 1 / ε ≤ (2 : ℝ) ^ M := hceil.trans hM_le
  have hprod : 1 ≤ ε * (2 : ℝ) ^ M := (div_le_iff₀' hε).mp h2M_ge
  rw [div_le_iff₀ h2M_pos]
  linarith

/-- Subadditivity of `Real.sqrt` on a sum of three nonnegative reals. -/
private lemma sqrt_add_add_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : (Real.sqrt a + Real.sqrt b + Real.sqrt c) ^ 2 =
      Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + Real.sqrt c ^ 2 +
      2 * (Real.sqrt a * Real.sqrt b + Real.sqrt a * Real.sqrt c +
        Real.sqrt b * Real.sqrt c) := by ring
  rw [h1, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]
  have hab : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hac : 0 ≤ Real.sqrt a * Real.sqrt c := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hbc : 0 ≤ Real.sqrt b * Real.sqrt c := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith

/-- For `2 ≤ N` and `-1 ≤ α`, we have `(N^4)⁻¹ ≤ (1/2) * N^α`. -/
private lemma inv_pow_four_le_half_rpow {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : -1 ≤ α) :
    ((N : ℝ) ^ 4)⁻¹ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have h1 : ((N : ℝ) ^ 4)⁻¹ = ((N : ℝ) ^ 3)⁻¹ * (N : ℝ)⁻¹ := by
    rw [show (N : ℝ) ^ 4 = (N : ℝ) ^ 3 * (N : ℝ) by ring, mul_inv]
  have h2 : ((N : ℝ) ^ 3)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have h8 : (8 : ℝ) ≤ (N : ℝ) ^ 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hN2 3
    linarith
  have h3 : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ α := by
    rw [← Real.rpow_neg_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hα
  rw [h1]
  exact mul_le_mul h2 h3 (by positivity) (by norm_num)

/-- For `2 ≤ N`, every `z` with `|z.re| ≤ N` and `N^{-4/5} ≤ z.im ≤ 10` admits a nearby 2D-grid
point `z₀ = E₀ + i (etaSeq N j)` whose imaginary part is within a factor `2` of `z.im` and at
which `m_sc`, every resolvent entry, and the normalized trace differ from `z` by at most
`2 * N^{-12/5}`. -/
private lemma exists_grid_point_lipschitz {N : ℕ} (hN : 2 ≤ N) (x : UpperTri N → ℝ)
    {z : ℂ} (hE : |z.re| ≤ (N : ℝ))
    (hη_lo : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ z.im) (hη_hi : z.im ≤ 10) :
    ∃ E₀ ∈ eGrid N, ∃ j : Fin (10 * N ^ 4 + 1),
      let z₀ : ℂ := (E₀ : ℂ) + (etaSeq N j : ℂ) * I
      (z.im / 2 ≤ z₀.im ∧ z₀.im ≤ 2 * z.im) ∧
      ‖resolventTransform (semicircleReal 0 1) z -
          resolventTransform (semicircleReal 0 1) z₀‖ ≤ 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) ∧
      (∀ a b : Fin N,
        ‖(symmMatrixOfUpper N x - z • 1)⁻¹ a b -
          (symmMatrixOfUpper N x - z₀ • 1)⁻¹ a b‖ ≤ 2 * (N : ℝ) ^ (-(12 : ℝ) / 5)) ∧
      ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
          ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace‖ ≤
        2 * (N : ℝ) ^ (-(12 : ℝ) / 5) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hA := isHermitian_symmMatrixOfUpper N x
  obtain ⟨E₀, hE₀, hE_near⟩ := exists_eGrid_near hN1 hE
  obtain ⟨j, hj_near⟩ := exists_etaSeq_near hN1 hη_lo hη_hi
  refine ⟨E₀, hE₀, j, ?_⟩
  let z₀ : ℂ := (E₀ : ℂ) + (etaSeq N j : ℂ) * I
  have hz_pos : 0 < z.im := (Real.rpow_pos_of_pos hNpos _).trans_le hη_lo
  have hz₀_im : z₀.im = etaSeq N j := by simp [z₀]
  have hz₀_lo : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ z₀.im := by rw [hz₀_im]; exact (etaSeq_bounds hN1 j).1
  have hz₀_pos : 0 < z₀.im := (Real.rpow_pos_of_pos hNpos _).trans_le hz₀_lo
  have hN4_le : ((N : ℝ) ^ 4)⁻¹ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(4 : ℝ) / 5) :=
    inv_pow_four_le_half_rpow hN (by norm_num)
  have hcomp_im : z.im / 2 ≤ z₀.im ∧ z₀.im ≤ 2 * z.im := by
    have habs := abs_le.mp hj_near
    rw [hz₀_im]
    constructor <;> linarith
  have hdz : ‖z - z₀‖ ≤ 2 * ((N : ℝ) ^ 4)⁻¹ := by
    have hre : (z - z₀).re = z.re - E₀ := by simp [z₀]
    have him : (z - z₀).im = z.im - etaSeq N j := by simp [z₀]
    have htri : ‖z - z₀‖ ≤ |(z - z₀).re| + |(z - z₀).im| := by
      have h1 : z - z₀ = (((z - z₀).re : ℝ) : ℂ) + (((z - z₀).im : ℝ) : ℂ) * I :=
        (Complex.re_add_im _).symm
      calc ‖z - z₀‖ = ‖(((z - z₀).re : ℝ) : ℂ) + (((z - z₀).im : ℝ) : ℂ) * I‖ := by rw [← h1]
        _ ≤ ‖(((z - z₀).re : ℝ) : ℂ)‖ + ‖(((z - z₀).im : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = |(z - z₀).re| + |(z - z₀).im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hre, him] at htri
    linarith
  have hprod_ge : (N : ℝ) ^ (-(8 : ℝ) / 5) ≤ z.im * z₀.im := by
    have hpos_r : 0 < (N : ℝ) ^ (-(4 : ℝ) / 5) := Real.rpow_pos_of_pos hNpos _
    calc (N : ℝ) ^ (-(8 : ℝ) / 5)
        = ((N : ℝ) ^ (-(4 : ℝ) / 5)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
      _ ≤ z.im * z₀.im := by rw [sq]; exact mul_le_mul hη_lo hz₀_lo hpos_r.le hz_pos.le
  have hN4_inv : ((N : ℝ) ^ 4)⁻¹ = (N : ℝ) ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg hNpos.le]; norm_cast
  have hlip_val : ‖z - z₀‖ / (z.im * z₀.im) ≤ 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) := by
    have h1 : ‖z - z₀‖ / (z.im * z₀.im) ≤ (2 * ((N : ℝ) ^ 4)⁻¹) / (N : ℝ) ^ (-(8 : ℝ) / 5) :=
      div_le_div₀ (by positivity) hdz (Real.rpow_pos_of_pos hNpos _) hprod_ge
    refine h1.trans (le_of_eq ?_)
    rw [mul_div_assoc, hN4_inv, ← Real.rpow_sub hNpos]
    congr 2; norm_num
  have hm_lip : ‖resolventTransform (semicircleReal 0 1) z -
      resolventTransform (semicircleReal 0 1) z₀‖ ≤ 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) :=
    (je_norm_resTrans_semi_sub_le hz_pos hz₀_pos).trans hlip_val
  have hent_lip : ∀ a b : Fin N,
      ‖(symmMatrixOfUpper N x - z • 1)⁻¹ a b - (symmMatrixOfUpper N x - z₀ • 1)⁻¹ a b‖ ≤
        2 * (N : ℝ) ^ (-(12 : ℝ) / 5) := fun a b ↦ by
    have h := hA.norm_minorRes_sub_parameter_le (T := ∅) hz_pos.ne' hz₀_pos.ne' a b
    simp only [Matrix.jMinRes_empty, abs_of_pos hz_pos, abs_of_pos hz₀_pos] at h
    exact (h.trans_eq (by rw [div_eq_mul_inv, mul_inv]; ring)).trans hlip_val
  have htr_lip : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
      ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace‖ ≤
        2 * (N : ℝ) ^ (-(12 : ℝ) / 5) := by
    have hdiff : ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace =
        ((N : ℂ)⁻¹) * ∑ i : Fin N,
          ((symmMatrixOfUpper N x - z • 1)⁻¹ i i - (symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i) := by
      rw [← mul_sub, Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]; rfl
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N,
            ((symmMatrixOfUpper N x - z • 1)⁻¹ i i - (symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i)‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i i - (symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (2 * (N : ℝ) ^ (-(12 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hent_lip i i) (by positivity)
      _ = 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) := by simp [hNpos.ne']
  exact ⟨hcomp_im, hm_lip, hent_lip, htr_lip⟩

/-- Deterministic entrywise resolvent bounds at continuous `z` obtained from
`minorRes_bounds_of_isLdiGood` at a nearby grid point `z₀`. -/
private lemma entrywise_bounds_from_grid {N : ℕ} (hN : 1 ≤ N) {x : UpperTri N → ℝ}
    {z z₀ : ℂ} {ε ε' C_lam C_ent : ℝ}
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ ε) (hC_lam_pos : 0 < C_lam)
    (hC1 : 4 * C_lam + 4 * Real.sqrt C_lam + 100 ≤ C_ent)
    (hC2 : 92 * Real.sqrt C_lam + 300 ≤ C_ent)
    (hz_pos : 0 < z.im) (hz₀_pos : 0 < z₀.im) (hz₀_hi : z₀.im ≤ 10)
    (hu_ge : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) * z.im)
    (hu_comp_lo : (N : ℝ) * z.im / 2 ≤ (N : ℝ) * z₀.im)
    (hm_lip : ‖resolventTransform (semicircleReal 0 1) z -
        resolventTransform (semicircleReal 0 1) z₀‖ ≤ 2 * (N : ℝ) ^ (-(12 : ℝ) / 5))
    (hent_lip : ∀ a b : Fin N,
      ‖(symmMatrixOfUpper N x - z • 1)⁻¹ a b -
        (symmMatrixOfUpper N x - z₀ • 1)⁻¹ a b‖ ≤ 2 * (N : ℝ) ^ (-(12 : ℝ) / 5))
    (hldi_z₀ : IsLdiGood N x z₀ 1 ((N : ℝ) ^ (ε' / 16)))
    (hgrid_m₀ : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) z₀‖ ≤
      C_lam * (N : ℝ) ^ (ε' / 2) / ((N : ℝ) * z₀.im))
    (hsmall_mb : C_lam * (N : ℝ) ^ (ε' / 2) / ((N : ℝ) * z₀.im) +
        (N : ℝ) ^ (ε' / 16) / Real.sqrt (N : ℝ) +
        (N : ℝ) ^ (ε' / 16) * Real.sqrt (((resolventTransform (semicircleReal 0 1) z₀).im +
          C_lam * (N : ℝ) ^ (ε' / 2) / ((N : ℝ) * z₀.im)) / ((N : ℝ) * z₀.im)) +
        2 * (N : ℝ) ^ (ε' / 16) * ((0 : ℕ) + 2 : ℝ) / ((N : ℝ) * z₀.im) ≤ 1 / 2)
    (hent_N : C_ent * (N : ℝ) ^ (-(3 * ε' / 8)) ≤ 1) :
    let G := (symmMatrixOfUpper N x - z • 1)⁻¹
    let m := resolventTransform (semicircleReal 0 1) z
    (∀ i : Fin N, ‖G i i - m‖ ≤
      (N : ℝ) ^ ε * (Real.sqrt (m.im / ((N : ℝ) * z.im)) +
        1 / ((N : ℝ) * z.im) + 1 / Real.sqrt (N : ℝ))) ∧
    (∀ i j : Fin N, i ≠ j → ‖G i j‖ ≤
      (N : ℝ) ^ ε * (Real.sqrt (m.im / ((N : ℝ) * z.im)) +
        1 / ((N : ℝ) * z.im) + 1 / Real.sqrt (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set δ : ℝ := ε' / 16
  set t : ℝ := (N : ℝ) ^ δ
  have ht : 1 ≤ t := Real.one_le_rpow hN_ge1 (by dsimp only [δ]; positivity)
  set u : ℝ := (N : ℝ) * z.im
  set u₀ : ℝ := (N : ℝ) * z₀.im
  have hu_pos : 0 < u := mul_pos hNpos hz_pos
  have hu₀_pos : 0 < u₀ := mul_pos hNpos hz₀_pos
  set m := resolventTransform (semicircleReal 0 1) z
  set m₀ := resolventTransform (semicircleReal 0 1) z₀
  set Λ₀ : ℝ := C_lam * (N : ℝ) ^ (ε' / 2) / u₀
  have hΛ₀_nn : 0 ≤ Λ₀ := by dsimp only [Λ₀]; positivity
  have hmb := minorRes_bounds_of_isLdiGood hN hz₀_pos hz₀_hi ht hΛ₀_nn hldi_z₀ hgrid_m₀
    hsmall_mb (T := (∅ : Finset (Fin N))) (by simp)
  have hm₀_le1 : ‖m₀‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz₀_pos
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos
  have hN_lip_sqrt : 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) ≤ 2 / Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv (2 : ℝ), ← Real.rpow_neg hNpos.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
  have hΛ₀_u : Λ₀ ≤ 2 * C_lam * (N : ℝ) ^ (ε' / 2) / u := by
    have h0 : Λ₀ ≤ C_lam * (N : ℝ) ^ (ε' / 2) / (u / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hu_comp_lo
    exact h0.trans_eq (by ring)
  have hsq_u₀ : Real.sqrt ((m₀.im + Λ₀) / u₀) ≤
      Real.sqrt 2 * Real.sqrt (m.im / u) + 2 / Real.sqrt (N : ℝ) +
        2 * Real.sqrt C_lam * (N : ℝ) ^ (ε' / 4) / u := by
    have hm₀_im_le : m₀.im ≤ m.im + 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) := by
      have h1 : |m₀.im - m.im| ≤ ‖m₀ - m‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (m₀ - m)
      rw [norm_sub_rev] at h1
      linarith [(abs_le.mp h1).2]
    have hfrac : (m₀.im + Λ₀) / u₀ ≤
        2 * (m.im / u) + (2 / Real.sqrt (N : ℝ)) ^ 2 +
          (2 * Real.sqrt C_lam * (N : ℝ) ^ (ε' / 4) / u) ^ 2 := by
      have hinv : u₀⁻¹ ≤ 2 * u⁻¹ := by
        rw [inv_le_comm₀ hu₀_pos (by positivity)]
        calc (2 * u⁻¹)⁻¹ = u / 2 := by field_simp [hu_pos.ne']
          _ ≤ u₀ := hu_comp_lo
      have hstep : (m₀.im + Λ₀) / u₀ ≤
          2 * (m.im / u) + 4 * (N : ℝ) ^ (-(12 : ℝ) / 5) / u + 2 * Λ₀ / u := by
        rw [div_eq_mul_inv]
        calc (m₀.im + Λ₀) * u₀⁻¹
            ≤ (m.im + 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) + Λ₀) * (2 * u⁻¹) :=
              mul_le_mul (by linarith) hinv (by positivity) (by positivity)
          _ = 2 * (m.im / u) + 4 * (N : ℝ) ^ (-(12 : ℝ) / 5) / u + 2 * Λ₀ / u := by ring
      have ht2 : 4 * (N : ℝ) ^ (-(12 : ℝ) / 5) / u ≤ (2 / Real.sqrt (N : ℝ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hNpos.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
        calc 4 * (N : ℝ) ^ (-(12 : ℝ) / 5) / u
            ≤ 4 * (N : ℝ) ^ (-(12 : ℝ) / 5) / (N : ℝ) ^ ((1 : ℝ) / 5) :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hNpos _) hu_ge
          _ = 4 * (N : ℝ) ^ (-(13 : ℝ) / 5) := by
              rw [mul_div_assoc, ← Real.rpow_sub hNpos]; congr 2; norm_num
          _ ≤ 4 * (N : ℝ) ^ (-(1 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
          _ = 4 / (N : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      have ht3 : 2 * Λ₀ / u ≤ (2 * Real.sqrt C_lam * (N : ℝ) ^ (ε' / 4) / u) ^ 2 := by
        have hsq : (2 * Real.sqrt C_lam * (N : ℝ) ^ (ε' / 4) / u) ^ 2 =
            4 * C_lam * (N : ℝ) ^ (ε' / 2) / (u * u) := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hC_lam_pos.le,
            ← Real.rpow_natCast ((N : ℝ) ^ (ε' / 4)), ← Real.rpow_mul hNpos.le, sq u]
          have hexp : ε' / 4 * (2 : ℕ) = ε' / 2 := by push_cast; ring
          rw [hexp]; ring
        rw [hsq]
        calc 2 * Λ₀ / u ≤ 2 * (2 * C_lam * (N : ℝ) ^ (ε' / 2) / u) / u :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ₀_u (by norm_num)) hu_pos.le
          _ = 4 * C_lam * (N : ℝ) ^ (ε' / 2) / (u * u) := by ring
      linarith
    calc Real.sqrt ((m₀.im + Λ₀) / u₀)
        ≤ Real.sqrt (2 * (m.im / u) + (2 / Real.sqrt (N : ℝ)) ^ 2 +
            (2 * Real.sqrt C_lam * (N : ℝ) ^ (ε' / 4) / u) ^ 2) := Real.sqrt_le_sqrt hfrac
      _ ≤ Real.sqrt (2 * (m.im / u)) + Real.sqrt ((2 / Real.sqrt (N : ℝ)) ^ 2) +
            Real.sqrt ((2 * Real.sqrt C_lam * (N : ℝ) ^ (ε' / 4) / u) ^ 2) :=
          sqrt_add_add_le (by positivity) (sq_nonneg _) (sq_nonneg _)
      _ = Real.sqrt 2 * Real.sqrt (m.im / u) + 2 / Real.sqrt (N : ℝ) +
            2 * Real.sqrt C_lam * (N : ℝ) ^ (ε' / 4) / u := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity),
            Real.sqrt_sq (by positivity)]
  set P : ℝ := (N : ℝ) ^ (5 * ε' / 8)
  have hP_ge1 : 1 ≤ P := Real.one_le_rpow hN_ge1 (by positivity)
  have ht_le_P : t ≤ P := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [δ]; linarith)
  have ht2_le_P : t * t ≤ P := by
    have : t * t = (N : ℝ) ^ (2 * δ) := by
      dsimp only [t]; rw [← Real.rpow_add hNpos]; congr 1; ring
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [δ]; linarith)
  have hNε2_le_P : (N : ℝ) ^ (ε' / 2) ≤ P :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have htNε4_le_P : t * (N : ℝ) ^ (ε' / 4) ≤ P := by
    have : t * (N : ℝ) ^ (ε' / 4) = (N : ℝ) ^ (δ + ε' / 4) := by
      dsimp only [t]; rw [← Real.rpow_add hNpos]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [δ]; linarith)
  have hCP_le : C_ent * P ≤ (N : ℝ) ^ ε := by
    have h1 : C_ent * P ≤ (N : ℝ) ^ ε' := by
      have hmul := mul_le_mul_of_nonneg_right hent_N (Real.rpow_pos_of_pos hNpos ε').le
      rw [one_mul, mul_assoc, ← Real.rpow_add hNpos] at hmul
      have hexp : -(3 * ε' / 8) + ε' = 5 * ε' / 8 := by ring
      rwa [hexp] at hmul
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 hε'_le)
  have hΛ₀_P : Λ₀ ≤ 2 * C_lam * P / u :=
    hΛ₀_u.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNε2_le_P (by positivity)) hu_pos.le)
  have ht_u₀ : t / u₀ ≤ 2 * P / u := by
    have h1 : t / u₀ ≤ t / (u / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hu_comp_lo
    calc t / u₀ ≤ 2 * t / u := h1.trans_eq (by ring)
      _ ≤ 2 * P / u := div_le_div_of_nonneg_right (by linarith) hu_pos.le
  have ht2_u₀ : t * t / u₀ ≤ 2 * P / u := by
    have h1 : t * t / u₀ ≤ t * t / (u / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hu_comp_lo
    calc t * t / u₀ ≤ 2 * (t * t) / u := h1.trans_eq (by ring)
      _ ≤ 2 * P / u := div_le_div_of_nonneg_right (by linarith) hu_pos.le
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have htsq_u₀ : t * Real.sqrt ((m₀.im + Λ₀) / u₀) ≤
      2 * P * Real.sqrt (m.im / u) + 2 * P / Real.sqrt (N : ℝ) +
        2 * Real.sqrt C_lam * P / u := by
    have h1 := mul_le_mul_of_nonneg_left hsq_u₀ (by positivity : 0 ≤ t)
    have ht1 : t * (Real.sqrt 2 * Real.sqrt (m.im / u)) ≤ 2 * P * Real.sqrt (m.im / u) := by
      have : t * Real.sqrt 2 ≤ 2 * P := by nlinarith [Real.sqrt_nonneg 2]
      calc t * (Real.sqrt 2 * Real.sqrt (m.im / u))
          = (t * Real.sqrt 2) * Real.sqrt (m.im / u) := by ring
        _ ≤ (2 * P) * Real.sqrt (m.im / u) :=
            mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have ht2 : t * (2 / Real.sqrt (N : ℝ)) ≤ 2 * P / Real.sqrt (N : ℝ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have ht3 : t * (2 * Real.sqrt C_lam * (N : ℝ) ^ (ε' / 4) / u) ≤
        2 * Real.sqrt C_lam * P / u := by
      have heq : t * (2 * Real.sqrt C_lam * (N : ℝ) ^ (ε' / 4) / u) =
          2 * Real.sqrt C_lam * (t * (N : ℝ) ^ (ε' / 4)) / u := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left htNε4_le_P (by positivity)) hu_pos.le
    linarith [show t * (Real.sqrt 2 * Real.sqrt (m.im / u) + 2 / Real.sqrt (N : ℝ) +
        2 * Real.sqrt C_lam * (N : ℝ) ^ (ε' / 4) / u) =
      t * (Real.sqrt 2 * Real.sqrt (m.im / u)) + t * (2 / Real.sqrt (N : ℝ)) +
        t * (2 * Real.sqrt C_lam * (N : ℝ) ^ (ε' / 4) / u) by ring]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hdiag0 := (hmb.1 i (Finset.notMem_empty i)).2.2
    simp only [Matrix.jMinRes_empty] at hdiag0
    have hsplit : (symmMatrixOfUpper N x - z • 1)⁻¹ i i - m =
        ((symmMatrixOfUpper N x - z • 1)⁻¹ i i - (symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i) +
        ((symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i - m₀) + (m₀ - m) := by ring
    have htri : ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i i - m‖ ≤
        4 / Real.sqrt (N : ℝ) + ‖(symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i - m₀‖ := by
      rw [hsplit]
      have h1 : ‖((symmMatrixOfUpper N x - z • 1)⁻¹ i i -
          (symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i) +
          ((symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i - m₀) + (m₀ - m)‖ ≤
          ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i i - (symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i‖ +
          ‖(symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i - m₀‖ + ‖m₀ - m‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
      rw [norm_sub_rev m₀ m] at h1
      linarith [hent_lip i i, hm_lip, hN_lip_sqrt,
        show 2 / Real.sqrt (N : ℝ) + 2 / Real.sqrt (N : ℝ) = 4 / Real.sqrt (N : ℝ) by ring]
    have hm₀_sq : ‖m₀‖ ^ 2 ≤ 1 := by
      calc ‖m₀‖ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg m₀) hm₀_le1 2
        _ = 1 := one_pow 2
    have hdiag_raw : ‖(symmMatrixOfUpper N x - z₀ • 1)⁻¹ i i - m₀‖ ≤
        2 * (Λ₀ + t / Real.sqrt (N : ℝ) + t * Real.sqrt ((m₀.im + Λ₀) / u₀) + 2 * t / u₀) := by
      have hnn : 0 ≤ Λ₀ + t / Real.sqrt (N : ℝ) + t * Real.sqrt ((m₀.im + Λ₀) / u₀) +
          2 * t * ((0 : ℕ) + 1 : ℝ) / u₀ := by positivity
      have heq : 2 * t * ((0 : ℕ) + 1 : ℝ) / u₀ = 2 * t / u₀ := by push_cast; ring
      have h1 : 2 * ‖m₀‖ ^ 2 * (Λ₀ + t / Real.sqrt (N : ℝ) +
          t * Real.sqrt ((m₀.im + Λ₀) / u₀) + 2 * t * ((0 : ℕ) + 1 : ℝ) / u₀) ≤
          2 * (Λ₀ + t / Real.sqrt (N : ℝ) +
            t * Real.sqrt ((m₀.im + Λ₀) / u₀) + 2 * t / u₀) := by
        rw [heq] at hnn ⊢
        exact mul_le_mul_of_nonneg_right (by linarith [hm₀_sq]) hnn
      exact hdiag0.trans h1
    have h4_le : 4 / Real.sqrt (N : ℝ) ≤ 4 * P / Real.sqrt (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have ht_N_le : t / Real.sqrt (N : ℝ) ≤ P / Real.sqrt (N : ℝ) :=
      div_le_div_of_nonneg_right ht_le_P (Real.sqrt_nonneg _)
    have h2tu : 2 * t / u₀ ≤ 4 * P / u := by
      have : 2 * t / u₀ = 2 * (t / u₀) := by ring
      rw [this]; linarith [show 2 * (2 * P / u) = 4 * P / u by ring]
    have hsum_P : ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i i - m‖ ≤
        C_ent * P * (Real.sqrt (m.im / u) + 1 / u + 1 / Real.sqrt (N : ℝ)) := by
      have hb1 : 4 * P * Real.sqrt (m.im / u) ≤ C_ent * P * Real.sqrt (m.im / u) := by
        have hcoeff : 4 ≤ C_ent := by linarith [hC1, hC_lam_pos, Real.sqrt_nonneg C_lam]
        have hstep : 4 * (P * Real.sqrt (m.im / u)) ≤ C_ent * (P * Real.sqrt (m.im / u)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        linarith
      have hb2 : (4 * C_lam + 4 * Real.sqrt C_lam + 8) * P / u ≤ C_ent * P * (1 / u) := by
        have hcoeff : (4 * C_lam + 4 * Real.sqrt C_lam + 8) * P ≤ C_ent * P :=
          mul_le_mul_of_nonneg_right (by linarith [hC1]) (zero_le_one.trans hP_ge1)
        calc (4 * C_lam + 4 * Real.sqrt C_lam + 8) * P / u
            ≤ C_ent * P / u := div_le_div_of_nonneg_right hcoeff hu_pos.le
          _ = C_ent * P * (1 / u) := by ring
      have hb3 : 10 * P / Real.sqrt (N : ℝ) ≤ C_ent * P * (1 / Real.sqrt (N : ℝ)) := by
        have hcoeff : 10 * P ≤ C_ent * P :=
          mul_le_mul_of_nonneg_right
            (by linarith [hC1, hC_lam_pos, Real.sqrt_nonneg C_lam]) (zero_le_one.trans hP_ge1)
        calc 10 * P / Real.sqrt (N : ℝ)
            ≤ C_ent * P / Real.sqrt (N : ℝ) :=
              div_le_div_of_nonneg_right hcoeff (Real.sqrt_pos.mpr hNpos).le
          _ = C_ent * P * (1 / Real.sqrt (N : ℝ)) := by ring
      linarith [show 2 * (2 * C_lam * P / u + P / Real.sqrt (N : ℝ) +
          (2 * P * Real.sqrt (m.im / u) + 2 * P / Real.sqrt (N : ℝ) +
            2 * Real.sqrt C_lam * P / u) + 4 * P / u) + 4 * P / Real.sqrt (N : ℝ) =
        4 * P * Real.sqrt (m.im / u) + (4 * C_lam + 4 * Real.sqrt C_lam + 8) * P / u +
          10 * P / Real.sqrt (N : ℝ) by ring,
        show C_ent * P * (Real.sqrt (m.im / u) + 1 / u + 1 / Real.sqrt (N : ℝ)) =
          C_ent * P * Real.sqrt (m.im / u) + C_ent * P * (1 / u) +
            C_ent * P * (1 / Real.sqrt (N : ℝ)) by ring]
    exact hsum_P.trans (mul_le_mul_of_nonneg_right hCP_le (by positivity))
  · have hni : j ∉ insert i (∅ : Finset (Fin N)) := by simp [hij.symm]
    have hoff0 := hmb.2 i (Finset.notMem_empty i) j hni
    simp only [Matrix.jMinRes_empty] at hoff0
    have htri : ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i j‖ ≤
        2 / Real.sqrt (N : ℝ) + ‖(symmMatrixOfUpper N x - z₀ • 1)⁻¹ i j‖ := by
      have h1 := norm_le_norm_sub_add ((symmMatrixOfUpper N x - z • 1)⁻¹ i j)
        ((symmMatrixOfUpper N x - z₀ • 1)⁻¹ i j)
      linarith [hent_lip i j, hN_lip_sqrt]
    have hoff_raw : ‖(symmMatrixOfUpper N x - z₀ • 1)⁻¹ i j‖ ≤
        46 * (t * Real.sqrt ((m₀.im + Λ₀) / u₀) + t * t / u₀ + 2 * t / u₀) := by
      have hsq2 : Real.sqrt ((0 : ℕ) + 2 : ℝ) ≤ 2 := by simp [hsq2_le2]
      have hfrac : (t + Real.sqrt ((0 : ℕ) + 2 : ℝ)) / u₀ ≤ (t + 2) / u₀ :=
        div_le_div_of_nonneg_right (by linarith) hu₀_pos.le
      have hstep1 : 46 * t * ‖m₀‖ * (Real.sqrt ((m₀.im + Λ₀) / u₀) +
          (t + Real.sqrt ((0 : ℕ) + 2 : ℝ)) / u₀) ≤
          46 * t * (Real.sqrt ((m₀.im + Λ₀) / u₀) + (t + 2) / u₀) := by
        have hnn : 0 ≤ Real.sqrt ((m₀.im + Λ₀) / u₀) +
            (t + Real.sqrt ((0 : ℕ) + 2 : ℝ)) / u₀ := by positivity
        calc 46 * t * ‖m₀‖ * (Real.sqrt ((m₀.im + Λ₀) / u₀) +
                (t + Real.sqrt ((0 : ℕ) + 2 : ℝ)) / u₀)
            ≤ 46 * t * 1 * (Real.sqrt ((m₀.im + Λ₀) / u₀) +
                (t + Real.sqrt ((0 : ℕ) + 2 : ℝ)) / u₀) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm₀_le1 (by positivity)) hnn
          _ = 46 * t * (Real.sqrt ((m₀.im + Λ₀) / u₀) +
                (t + Real.sqrt ((0 : ℕ) + 2 : ℝ)) / u₀) := by ring
          _ ≤ 46 * t * (Real.sqrt ((m₀.im + Λ₀) / u₀) + (t + 2) / u₀) :=
              mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hfrac) (by positivity)
      exact (hoff0.trans hstep1).trans_eq (by ring)
    have h2_le : 2 / Real.sqrt (N : ℝ) ≤ 2 * P / Real.sqrt (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have h2tu : 2 * t / u₀ ≤ 4 * P / u := by
      have : 2 * t / u₀ = 2 * (t / u₀) := by ring
      rw [this]; linarith [show 2 * (2 * P / u) = 4 * P / u by ring]
    have hsum_P : ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i j‖ ≤
        C_ent * P * (Real.sqrt (m.im / u) + 1 / u + 1 / Real.sqrt (N : ℝ)) := by
      have hb1 : 92 * P * Real.sqrt (m.im / u) ≤ C_ent * P * Real.sqrt (m.im / u) := by
        have hcoeff : 92 ≤ C_ent := by linarith [hC2, Real.sqrt_nonneg C_lam]
        have hstep : 92 * (P * Real.sqrt (m.im / u)) ≤ C_ent * (P * Real.sqrt (m.im / u)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        linarith
      have hb2 : (92 * Real.sqrt C_lam + 276) * P / u ≤ C_ent * P * (1 / u) := by
        have hcoeff : (92 * Real.sqrt C_lam + 276) * P ≤ C_ent * P :=
          mul_le_mul_of_nonneg_right (by linarith [hC2]) (zero_le_one.trans hP_ge1)
        calc (92 * Real.sqrt C_lam + 276) * P / u
            ≤ C_ent * P / u := div_le_div_of_nonneg_right hcoeff hu_pos.le
          _ = C_ent * P * (1 / u) := by ring
      have hb3 : 94 * P / Real.sqrt (N : ℝ) ≤ C_ent * P * (1 / Real.sqrt (N : ℝ)) := by
        have hcoeff : 94 * P ≤ C_ent * P :=
          mul_le_mul_of_nonneg_right
            (by linarith [hC2, Real.sqrt_nonneg C_lam]) (zero_le_one.trans hP_ge1)
        calc 94 * P / Real.sqrt (N : ℝ)
            ≤ C_ent * P / Real.sqrt (N : ℝ) :=
              div_le_div_of_nonneg_right hcoeff (Real.sqrt_pos.mpr hNpos).le
          _ = C_ent * P * (1 / Real.sqrt (N : ℝ)) := by ring
      linarith [show 2 * P / Real.sqrt (N : ℝ) + 46 * ((2 * P * Real.sqrt (m.im / u) +
          2 * P / Real.sqrt (N : ℝ) + 2 * Real.sqrt C_lam * P / u) + 2 * P / u + 4 * P / u) =
        92 * P * Real.sqrt (m.im / u) + (92 * Real.sqrt C_lam + 276) * P / u +
          94 * P / Real.sqrt (N : ℝ) by ring,
        show C_ent * P * (Real.sqrt (m.im / u) + 1 / u + 1 / Real.sqrt (N : ℝ)) =
          C_ent * P * Real.sqrt (m.im / u) + C_ent * P * (1 / u) +
            C_ent * P * (1 / Real.sqrt (N : ℝ)) by ring]
    exact hsum_P.trans (mul_le_mul_of_nonneg_right hCP_le (by positivity))

end LocalLawHelpers

/-! ### Section 2: Strong Local Semicircle Law on the Continuous Spectral Domain -/

section StrongLocalLaw

/-- **Strong Local Semicircle Law (averaged & entrywise)** on `|z.re| ≤ N, N^{-4/5} ≤ z.im ≤ 10`:
for every moment envelope `μ`, tolerance `ε > 0`, and decay exponent `D : ℕ`, there exist uniform
constants `N₀ ≥ 1024`, `C_prob ≥ 0` and measurable events `Ω` (independent of `ν, c₂`) with
`(Measure.pi ν).real Ωᶜ ≤ C_prob / N^D` on which simultaneously for every `z` in the spectral
domain:
1. `‖m_A(z) - m_sc(z)‖ ≤ N^ε / (N z.im)`,
2. `∀ i, ‖G_{ii}(z) - m_sc(z)‖ ≤ N^ε * (√(Im m_sc(z) / (N z.im)) + (N z.im)⁻¹ + N^{-1/2})`,
3. `∀ i ≠ j, ‖G_{ij}(z)‖ ≤ N^ε * (√(Im m_sc(z) / (N z.im)) + (N z.im)⁻¹ + N^{-1/2})`. -/
theorem strong_local_semicircle_law_real_wigner (μ : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∃ (N₀ : ℕ) (C_prob : ℝ), 1024 ≤ N₀ ∧ 0 ≤ C_prob ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∃ Ω : Set (UpperTri N → ℝ), MeasurableSet Ω ∧
          (∀ x ∈ Ω, ∀ z : ℂ, |z.re| ≤ (N : ℝ) →
            (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ z.im → z.im ≤ 10 →
            let G := (symmMatrixOfUpper N x - z • 1)⁻¹
            let m := resolventTransform (semicircleReal 0 1) z
            ‖((N : ℂ)⁻¹) * G.trace - m‖ ≤ (N : ℝ) ^ ε / ((N : ℝ) * z.im) ∧
            (∀ i : Fin N, ‖G i i - m‖ ≤
              (N : ℝ) ^ ε * (Real.sqrt (m.im / ((N : ℝ) * z.im)) +
                1 / ((N : ℝ) * z.im) + 1 / Real.sqrt (N : ℝ))) ∧
            (∀ i j : Fin N, i ≠ j → ‖G i j‖ ≤
              (N : ℝ) ^ ε * (Real.sqrt (m.im / ((N : ℝ) * z.im)) +
                1 / ((N : ℝ) * z.im) + 1 / Real.sqrt (N : ℝ)))) ∧
          (∀ (ν : UpperTri N → Measure ℝ) (c₂ : ℝ), IsStandardRealWignerFamily N ν c₂ μ →
            (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ D) := by
  set ε' : ℝ := min ε (1 / 20)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_hi : ε' ≤ 1 / 20 := min_le_right _ _
  set δ : ℝ := ε' / 16
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_hi : δ ≤ 1 / 160 := by dsimp only [δ]; linarith
  obtain ⟨M, hM⟩ := exists_nat_one_sub_bootstrapExp_le (ε := ε' / 4) (by positivity)
  obtain ⟨N_b, C_err, C_prob, hN_b1024, hC_err_pos, hC_prob_nn, hΩ_ex⟩ :=
    strong_grid_bootstrap μ hδ_pos hδ_hi M D 1
  set C_lam : ℝ := C_err * (10 : ℝ) ^ (ε' / 4)
  have hC_lam_pos : 0 < C_lam := mul_pos hC_err_pos (Real.rpow_pos_of_pos (by norm_num) _)
  set C_ent : ℝ := max (4 * C_lam + 4 * Real.sqrt C_lam + 100) (92 * Real.sqrt C_lam + 300)
  have hC_ent_pos : 0 < C_ent := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨N_mb1, _, hN_mb1⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := C_lam) (α := 7 / 40) (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨N_mb2, _, hN_mb2⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := 5 + Real.sqrt 2) (α := 1 / 20) (ε := 3 / 8) (by norm_num) (by norm_num)
  obtain ⟨N_tr, _, hN_tr⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := 2 * C_lam + 40) (α := ε' / 2) (ε := 1) (by positivity) (by norm_num)
  obtain ⟨N_ent, _, hN_ent⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := C_ent) (α := 3 * ε' / 8) (ε := 1) (by positivity) (by norm_num)
  refine ⟨max N_b (max N_mb1 (max N_mb2 (max N_tr N_ent))), C_prob,
    hN_b1024.trans (le_max_left _ _), hC_prob_nn, fun N hN ↦ ?_⟩
  have hN_b : N_b ≤ N := (le_max_left _ _).trans hN
  have hN1024 : 1024 ≤ N := hN_b1024.trans hN_b
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hmb1 := hN_mb1 N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hmb2 := hN_mb2 N ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have htr_N := hN_tr N ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  have hent_N := hN_ent N ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  obtain ⟨Ω, hΩ_meas, hΩ_good, hΩ_prob⟩ := hΩ_ex N hN_b
  refine ⟨Ω, hΩ_meas, fun x hx z hE hη_lo hη_hi ↦ ?_, hΩ_prob⟩
  obtain ⟨E₀, hE₀, j, hcomp_im, hm_lip, hent_lip, htr_lip⟩ :=
    exists_grid_point_lipschitz hN2 x hE hη_lo hη_hi
  let z₀ : ℂ := (E₀ : ℂ) + (etaSeq N j : ℂ) * I
  have hz_pos : 0 < z.im := (Real.rpow_pos_of_pos hNpos _).trans_le hη_lo
  have hz₀_im : z₀.im = etaSeq N j := by simp [z₀]
  have hz₀_lo : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ z₀.im := by rw [hz₀_im]; exact (etaSeq_bounds hN1 j).1
  have hz₀_hi : z₀.im ≤ 10 := by rw [hz₀_im]; exact (etaSeq_bounds hN1 j).2
  have hz₀_pos : 0 < z₀.im := (Real.rpow_pos_of_pos hNpos _).trans_le hz₀_lo
  set t : ℝ := (N : ℝ) ^ δ
  have ht : 1 ≤ t := Real.one_le_rpow hN_ge1 hδ_pos.le
  set u : ℝ := (N : ℝ) * z.im
  set u₀ : ℝ := (N : ℝ) * z₀.im
  have hu_pos : 0 < u := mul_pos hNpos hz_pos
  have hu₀_pos : 0 < u₀ := mul_pos hNpos hz₀_pos
  have hu_ge : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ u := by
    dsimp only [u]
    calc (N : ℝ) ^ ((1 : ℝ) / 5)
        = (N : ℝ) * (N : ℝ) ^ (-(4 : ℝ) / 5) := by
            rw [← Real.rpow_one_add' hNpos.le (by norm_num)]; congr 1; norm_num
      _ ≤ (N : ℝ) * z.im := mul_le_mul_of_nonneg_left hη_lo hNpos.le
  have hu₀_ge : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ u₀ := by
    dsimp only [u₀]
    calc (N : ℝ) ^ ((1 : ℝ) / 5)
        = (N : ℝ) * (N : ℝ) ^ (-(4 : ℝ) / 5) := by
            rw [← Real.rpow_one_add' hNpos.le (by norm_num)]; congr 1; norm_num
      _ ≤ (N : ℝ) * z₀.im := mul_le_mul_of_nonneg_left hz₀_lo hNpos.le
  have hu₀_ge1 : 1 ≤ u₀ := (Real.one_le_rpow hN_ge1 (by norm_num)).trans hu₀_ge
  have hu₀_le : u₀ ≤ 10 * (N : ℝ) := by dsimp only [u₀]; nlinarith
  have hu_le : u ≤ 10 * (N : ℝ) := by dsimp only [u]; nlinarith
  have hu_comp_lo : u / 2 ≤ u₀ := by
    dsimp only [u, u₀]; linarith [mul_le_mul_of_nonneg_left hcomp_im.1 hNpos.le]
  have hu_comp_hi : u₀ ≤ 2 * u := by
    dsimp only [u, u₀]; linarith [mul_le_mul_of_nonneg_left hcomp_im.2 hNpos.le]
  set m := resolventTransform (semicircleReal 0 1) z
  set m₀ := resolventTransform (semicircleReal 0 1) z₀
  set Λ₀ : ℝ := C_lam * (N : ℝ) ^ (ε' / 2) / u₀
  have hΛ₀_nn : 0 ≤ Λ₀ := by dsimp only [Λ₀]; positivity
  have hgrid_m₀ : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace - m₀‖ ≤ Λ₀ := by
    have h0 := (hΩ_good x hx).2 E₀ hE₀ j
    refine h0.trans ?_
    have hpow_le : u₀ ^ (1 - bootstrapExp M) ≤ (10 : ℝ) ^ (ε' / 4) * (N : ℝ) ^ (ε' / 4) := by
      have h1 : u₀ ^ (1 - bootstrapExp M) ≤ u₀ ^ (ε' / 4) :=
        Real.rpow_le_rpow_of_exponent_le hu₀_ge1 hM
      have h2 : u₀ ^ (ε' / 4) ≤ (10 * (N : ℝ)) ^ (ε' / 4) :=
        Real.rpow_le_rpow hu₀_pos.le hu₀_le (by positivity)
      rw [Real.mul_rpow (by norm_num) hNpos.le] at h2
      exact h1.trans h2
    have hdiv_eq : C_err * (N : ℝ) ^ (4 * δ) / u₀ ^ (bootstrapExp M) =
        C_err * (N : ℝ) ^ (4 * δ) * u₀ ^ (1 - bootstrapExp M) / u₀ := by
      have hmul : u₀ ^ (bootstrapExp M) * u₀ ^ (1 - bootstrapExp M) = u₀ := by
        rw [← Real.rpow_add hu₀_pos]; simp
      field_simp [hu₀_pos.ne', (Real.rpow_pos_of_pos hu₀_pos (bootstrapExp M)).ne']
      linarith [show C_err * (N : ℝ) ^ (4 * δ) * u₀ =
        C_err * (N : ℝ) ^ (4 * δ) * (u₀ ^ (bootstrapExp M) * u₀ ^ (1 - bootstrapExp M)) by
          rw [hmul]]
    have h4δ_add : (N : ℝ) ^ (4 * δ) * (N : ℝ) ^ (ε' / 4) = (N : ℝ) ^ (ε' / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; dsimp only [δ]; ring
    dsimp only [Λ₀, C_lam, u₀]
    rw [← hz₀_im]
    change C_err * (N : ℝ) ^ (4 * δ) / u₀ ^ (bootstrapExp M) ≤
      C_err * (10 : ℝ) ^ (ε' / 4) * (N : ℝ) ^ (ε' / 2) / u₀
    rw [hdiv_eq]
    refine div_le_div_of_nonneg_right ?_ hu₀_pos.le
    calc C_err * (N : ℝ) ^ (4 * δ) * u₀ ^ (1 - bootstrapExp M)
        ≤ C_err * (N : ℝ) ^ (4 * δ) * ((10 : ℝ) ^ (ε' / 4) * (N : ℝ) ^ (ε' / 4)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = C_err * (10 : ℝ) ^ (ε' / 4) * ((N : ℝ) ^ (4 * δ) * (N : ℝ) ^ (ε' / 4)) := by ring
      _ = C_err * (10 : ℝ) ^ (ε' / 4) * (N : ℝ) ^ (ε' / 2) := by rw [h4δ_add]
  have hΛ₀_le : Λ₀ ≤ 1 / 8 := by
    have h1 : Λ₀ ≤ C_lam * (N : ℝ) ^ (-(7 : ℝ) / 40) := by
      calc Λ₀ ≤ C_lam * (N : ℝ) ^ (ε' / 2) / (N : ℝ) ^ ((1 : ℝ) / 5) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hNpos _) hu₀_ge
        _ = C_lam * (N : ℝ) ^ (ε' / 2 - 1 / 5) := by rw [mul_div_assoc, ← Real.rpow_sub hNpos]
        _ ≤ C_lam * (N : ℝ) ^ (-(7 : ℝ) / 40) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) hC_lam_pos.le
    exact h1.trans (by simpa only [neg_div] using hmb1)
  have hN_lip_u : 4 * (N : ℝ) ^ (-(12 : ℝ) / 5) ≤ 40 / u := by
    rw [le_div_iff₀ hu_pos]
    calc 4 * (N : ℝ) ^ (-(12 : ℝ) / 5) * u
        ≤ 4 * (N : ℝ) ^ (-(12 : ℝ) / 5) * (10 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ = 40 * ((N : ℝ) * (N : ℝ) ^ (-(12 : ℝ) / 5)) := by ring
      _ = 40 * (N : ℝ) ^ (-(7 : ℝ) / 5) := by
          rw [← Real.rpow_one_add' hNpos.le (by norm_num)]; congr 2; norm_num
      _ ≤ 40 * (N : ℝ) ^ (0 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
      _ = 40 := by simp
  have htr_bound : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace - m‖ ≤
      (N : ℝ) ^ ε / u := by
    have hsplit : ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace - m =
        (((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
          ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace) +
        (((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace - m₀) + (m₀ - m) := by ring
    have htri : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace - m‖ ≤
        4 * (N : ℝ) ^ (-(12 : ℝ) / 5) + Λ₀ := by
      rw [hsplit]
      have h1 : ‖(((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
          ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace) +
          (((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace - m₀) + (m₀ - m)‖ ≤
          ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
            ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace‖ +
          ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace - m₀‖ + ‖m₀ - m‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
      rw [norm_sub_rev m₀ m] at h1
      linarith [htr_lip, hgrid_m₀, hm_lip]
    have hΛ₀_u : Λ₀ ≤ 2 * C_lam * (N : ℝ) ^ (ε' / 2) / u := by
      have h1 : Λ₀ ≤ C_lam * (N : ℝ) ^ (ε' / 2) / (u / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hu_comp_lo
      exact h1.trans_eq (by ring)
    have h40_u : 40 / u ≤ 40 * (N : ℝ) ^ (ε' / 2) / u := by
      refine div_le_div_of_nonneg_right ?_ hu_pos.le
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (ε' / 2) := Real.one_le_rpow hN_ge1 (by positivity)
      linarith
    have hcoeff : (2 * C_lam + 40) * (N : ℝ) ^ (ε' / 2) ≤ (N : ℝ) ^ ε := by
      have h1 : (2 * C_lam + 40) * (N : ℝ) ^ (ε' / 2) ≤ (N : ℝ) ^ ε' := by
        have hmul := mul_le_mul_of_nonneg_right htr_N (Real.rpow_pos_of_pos hNpos ε').le
        rw [one_mul, mul_assoc, ← Real.rpow_add hNpos] at hmul
        have hexp : -(ε' / 2) + ε' = ε' / 2 := by ring
        rwa [hexp] at hmul
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 hε'_le_ε)
    calc ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace - m‖
        ≤ 4 * (N : ℝ) ^ (-(12 : ℝ) / 5) + Λ₀ := htri
      _ ≤ 40 * (N : ℝ) ^ (ε' / 2) / u + 2 * C_lam * (N : ℝ) ^ (ε' / 2) / u := by linarith
      _ = (2 * C_lam + 40) * (N : ℝ) ^ (ε' / 2) / u := by ring
      _ ≤ (N : ℝ) ^ ε / u := div_le_div_of_nonneg_right hcoeff hu_pos.le
  have hsmall_mb : Λ₀ + t / Real.sqrt (N : ℝ) +
      t * Real.sqrt ((m₀.im + Λ₀) / u₀) + 2 * t * ((0 : ℕ) + 2 : ℝ) / u₀ ≤ 1 / 2 := by
    have ht_sqrt : t / Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (-(1 : ℝ) / 20) := by
      rw [Real.sqrt_eq_rpow]
      dsimp only [t]
      rw [← Real.rpow_sub hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [δ]; linarith)
    have hm₀_im_le : m₀.im ≤ 1 := by
      exact ((le_abs_self _).trans (Complex.abs_im_le_norm m₀)).trans
        (norm_resolventTransform_semicircleReal_zero_one_le_one hz₀_pos)
    have hsq_term : t * Real.sqrt ((m₀.im + Λ₀) / u₀) ≤
        Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
      have h1 : (m₀.im + Λ₀) / u₀ ≤ 2 / (N : ℝ) ^ ((1 : ℝ) / 5) :=
        div_le_div₀ (by norm_num) (by linarith) (Real.rpow_pos_of_pos hNpos _) hu₀_ge
      have h2 : Real.sqrt ((m₀.im + Λ₀) / u₀) ≤ Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 10) := by
        calc Real.sqrt ((m₀.im + Λ₀) / u₀)
            ≤ Real.sqrt (2 / (N : ℝ) ^ ((1 : ℝ) / 5)) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt 2 / Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 5)) := Real.sqrt_div (by norm_num) _
          _ = Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 10) := by
              rw [Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 5)), ← Real.rpow_mul hNpos.le,
                div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
              congr 2; norm_num
      calc t * Real.sqrt ((m₀.im + Λ₀) / u₀)
          ≤ t * (Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.sqrt 2 * ((N : ℝ) ^ δ * (N : ℝ) ^ (-(1 : ℝ) / 10)) := by dsimp only [t]; ring
        _ = Real.sqrt 2 * (N : ℝ) ^ (δ + -(1 : ℝ) / 10) := by rw [← Real.rpow_add hNpos]
        _ ≤ Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [δ]; linarith))
              (Real.sqrt_nonneg _)
    have h4t : 2 * t * ((0 : ℕ) + 2 : ℝ) / u₀ ≤ 4 * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
      have heq : 2 * t * ((0 : ℕ) + 2 : ℝ) = 4 * t := by push_cast; ring
      rw [heq]
      calc 4 * t / u₀ ≤ 4 * t / (N : ℝ) ^ ((1 : ℝ) / 5) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hNpos _) hu₀_ge
        _ = 4 * (N : ℝ) ^ (δ - 1 / 5) := by
            dsimp only [t]; rw [mul_div_assoc, ← Real.rpow_sub hNpos]
        _ ≤ 4 * (N : ℝ) ^ (-(1 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [δ]; linarith)) (by norm_num)
    have hsum_le : t / Real.sqrt (N : ℝ) + t * Real.sqrt ((m₀.im + Λ₀) / u₀) +
        2 * t * ((0 : ℕ) + 2 : ℝ) / u₀ ≤ 3 / 8 := by
      have hmb2' : (5 + Real.sqrt 2) * (N : ℝ) ^ (-(1 : ℝ) / 20) ≤ 3 / 8 := by
        simpa only [neg_div] using hmb2
      linarith [show (5 + Real.sqrt 2) * (N : ℝ) ^ (-(1 : ℝ) / 20) =
        (N : ℝ) ^ (-(1 : ℝ) / 20) + Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 20) +
          4 * (N : ℝ) ^ (-(1 : ℝ) / 20) by ring]
    linarith
  have hldi_z₀ := (isGridLdiGood_def N x 1 t).mp (hΩ_good x hx).1 E₀ hE₀ j
  have hent := entrywise_bounds_from_grid hN1 hε'_pos hε'_le_ε hC_lam_pos (le_max_left _ _)
    (le_max_right _ _) hz_pos hz₀_pos hz₀_hi hu_ge hu_comp_lo hm_lip hent_lip hldi_z₀ hgrid_m₀
    hsmall_mb hent_N
  exact ⟨htr_bound, hent.1, hent.2⟩

end StrongLocalLaw

/-! ### Section 3: Upper-Edge Eigenvalue Rigidity -/

section UpperEdgeRigidity

/-- **Upper-Edge Eigenvalue Rigidity**: for every moment envelope `μ`, tolerance `ε₀ > 0`, and
decay exponent `D : ℕ`, there exist uniform constants `N₀ ≥ 1024`, `C_prob ≥ 0` and measurable
events `Ω` (independent of `ν, c₂`) of complement probability `≤ C_prob / N^D` on which every
eigenvalue of `symmMatrixOfUpper N x` is bounded above by `2 + N^{-2/3 + ε₀}`. -/
theorem measureReal_exists_eigenvalue_gt_le (μ : ℕ → ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (D : ℕ) :
    ∃ (N₀ : ℕ) (C_prob : ℝ), 1024 ≤ N₀ ∧ 0 ≤ C_prob ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∃ Ω : Set (UpperTri N → ℝ), MeasurableSet Ω ∧
          (∀ x ∈ Ω, ∀ r : Fin (Fintype.card (Fin N)),
            (isHermitian_symmMatrixOfUpper N x).eigenvalues₀ r ≤
              2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε₀)) ∧
          (∀ (ν : UpperTri N → Measure ℝ) (c₂ : ℝ), IsStandardRealWignerFamily N ν c₂ μ →
            (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ D) := by
  set ε₁ : ℝ := min ε₀ (1 / 12)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ (by norm_num)
  have hε₁_le : ε₁ ≤ ε₀ := min_le_left _ _
  have hε₁_hi : ε₁ ≤ 1 / 12 := min_le_right _ _
  set δ : ℝ := ε₁ / 40
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_hi : δ ≤ 1 / 160 := by dsimp only [δ]; linarith
  obtain ⟨M, hM⟩ := exists_nat_one_sub_bootstrapExp_le (ε := ε₁ / 10) (by positivity)
  obtain ⟨N_b, C_A, C_prev, _, C_prob_b, hN_b1024, hC_A_pos, hC_prev_pos, _, hC_prob_b_nn,
      hΩ_b_ex⟩ := strong_grid_bootstrap_exterior μ hδ_pos hδ_hi M D 1
  set C_B : ℝ := 2 * Real.sqrt 2 * C_A + 4 * C_A * C_prev * (2 : ℝ) ^ (ε₁ / 10) +
    C_A + 4 * C_A ^ 2
  have hC_B_pos : 0 < C_B := by dsimp only [C_B]; positivity
  obtain ⟨N_1, _, hN_1⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := 4) (α := ε₁) (ε := 1) (by positivity) (by norm_num)
  obtain ⟨N_2, _, hN_2⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := 6 * Real.sqrt C_B) (α := 23 * ε₁ / 60) (ε := 1) (by positivity) (by norm_num)
  obtain ⟨N_3, _, hN_3⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := Real.sqrt 2) (α := ε₁ / 2) (ε := 1 / 16) (by positivity) (by norm_num)
  obtain ⟨N_4, _, hN_4⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := Real.sqrt 2 * C_B) (α := 4 * ε₁ / 15) (ε := 1 / 16) (by positivity) (by norm_num)
  set C_prob : ℝ := C_prob_b + |μ (2 * (D + 2))|
  have hC_prob_nn : 0 ≤ C_prob := by dsimp only [C_prob]; positivity
  refine ⟨max N_b (max N_1 (max N_2 (max N_3 N_4))), C_prob,
    hN_b1024.trans (le_max_left _ _), hC_prob_nn, fun N hN ↦ ?_⟩
  have hN_b : N_b ≤ N := (le_max_left _ _).trans hN
  have hN1024 : 1024 ≤ N := hN_b1024.trans hN_b
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have h1_N := hN_1 N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have h2_N := hN_2 N ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have h3_N := hN_3 N ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  have h4_N := hN_4 N ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  obtain ⟨Ω_b, hΩ_b_meas, hΩ_b_good, hΩ_b_prob⟩ := hΩ_b_ex N hN_b
  let Ω_ent : Set (UpperTri N → ℝ) := {x | ∀ e : UpperTri N, |x e| ≤ 1}
  have hΩ_ent_meas : MeasurableSet Ω_ent := by
    have heq : Ω_ent = ⋂ e : UpperTri N, {x : UpperTri N → ℝ | |x e| ≤ 1} := by
      ext x; simp only [Ω_ent, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    exact MeasurableSet.iInter fun e ↦
      measurableSet_le (continuous_apply e).abs.measurable measurable_const
  refine ⟨Ω_b ∩ Ω_ent, hΩ_b_meas.inter hΩ_ent_meas, ?_, ?_⟩
  · intro x ⟨hx_b, hx_ent⟩ r
    by_contra hgt
    push Not at hgt
    have hgt1 : 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε₁) <
        (isHermitian_symmMatrixOfUpper N x).eigenvalues₀ r :=
      lt_of_le_of_lt
        (add_le_add (le_refl (2 : ℝ))
          (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))) hgt
    set lam : ℝ := (isHermitian_symmMatrixOfUpper N x).eigenvalues₀ r
    have hlam_abs : |lam| ≤ (N : ℝ) := abs_eigenvalues₀_le_of_entry_le_one hN1 hx_ent r
    obtain ⟨E₀, hE₀, hE_near⟩ := exists_eGrid_near hN1 hlam_abs
    set η_t : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
    have hη_t_lo : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ η_t :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hη_t_hi : η_t ≤ 10 := by
      calc η_t ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        _ = 1 := Real.rpow_zero _
        _ ≤ 10 := by norm_num
    obtain ⟨j, hj_near⟩ := exists_etaSeq_near hN1 hη_t_lo hη_t_hi
    set η₀ : ℝ := etaSeq N j
    set z₀ : ℂ := (E₀ : ℂ) + (η₀ : ℂ) * I
    have hz₀_re : z₀.re = E₀ := by simp [z₀]
    have hz₀_im : z₀.im = η₀ := by simp [z₀]
    have hN4_le : ((N : ℝ) ^ 4)⁻¹ ≤ (1 / 2 : ℝ) * η_t :=
      inv_pow_four_le_half_rpow (by omega) (by norm_num)
    have hη₀_lo : (1 / 2 : ℝ) * η_t ≤ η₀ := by linarith [(abs_le.mp hj_near).2]
    have hη₀_hi : η₀ ≤ 2 * η_t := by
      have hη_t_pos : 0 < η_t := Real.rpow_pos_of_pos hNpos _
      linarith [(abs_le.mp hj_near).1]
    have hη₀_pos : 0 < η₀ := lt_of_lt_of_le (by positivity) hη₀_lo
    have h4η_le : 4 * η_t ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + ε₁) := by
      have hmul := mul_le_mul_of_nonneg_right h1_N
        (Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + ε₁)).le
      rw [one_mul, mul_assoc, ← Real.rpow_add hNpos] at hmul
      have hexp : -ε₁ + (-(2 : ℝ) / 3 + ε₁) = -(2 : ℝ) / 3 := by ring
      rwa [hexp] at hmul
    have hE₀_gap : (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε₁) < E₀ - 2 := by
      have h1 : (N : ℝ) ^ (-(2 : ℝ) / 3 + ε₁) < lam - 2 := by linarith
      have h2 : lam - E₀ ≤ ((N : ℝ) ^ 4)⁻¹ := (abs_le.mp hE_near).2
      have hη_t_pos : 0 < η_t := Real.rpow_pos_of_pos hNpos _
      linarith
    have hE₀_gt2 : 2 < z₀.re := by
      rw [hz₀_re]
      have : 0 < (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε₁) := by positivity
      linarith
    have hη₀_le_gap : z₀.im ≤ z₀.re - 2 := by
      rw [hz₀_re, hz₀_im]
      linarith
    have ⟨hD_ge, hm₀_im_le⟩ := exterior_semicircle_bounds hE₀_gt2 (by rw [hz₀_im]; exact hη₀_pos)
      hη₀_le_gap
    rw [hz₀_re] at hD_ge hm₀_im_le
    rw [hz₀_im] at hm₀_im_le
    have hsqrt_gap : (Real.sqrt 2 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) ≤
        Real.sqrt (E₀ - 2) := by
      have h1 : Real.sqrt ((1 / 2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε₁)) ≤ Real.sqrt (E₀ - 2) :=
        Real.sqrt_le_sqrt hE₀_gap.le
      refine le_trans ?_ h1
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ _),
        ← Real.rpow_mul hNpos.le]
      have hsq_half : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        field_simp [h2pos.ne']
        rw [Real.sq_sqrt (by norm_num)]
      have hexp : (-(2 : ℝ) / 3 + ε₁) * (1 / 2 : ℝ) = -(1 : ℝ) / 3 + ε₁ / 2 := by ring
      rw [hsq_half, hexp]
    have hD_lb : Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) ≤
        ‖semicircleStabilityDenom 0 1 z₀‖ := by
      linarith [show 2 * ((Real.sqrt 2 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2)) =
        Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) by ring]
    have hm₀_im_ub : (resolventTransform (semicircleReal 0 1) z₀).im ≤
        Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - ε₁ / 2) := by
      have hden_pos : 0 < Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) := by positivity
      have hden_le : Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) ≤ 2 * Real.sqrt (E₀ - 2) := by
        linarith [show 2 * ((Real.sqrt 2 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2)) =
          Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) by ring]
      have hstep1 : η₀ / (2 * Real.sqrt (E₀ - 2)) ≤
          (2 * η_t) / (Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2)) :=
        div_le_div₀ (by positivity) hη₀_hi hden_pos hden_le
      refine hm₀_im_le.trans (hstep1.trans (le_of_eq ?_))
      have h2_div : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
        have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        rw [div_eq_iff h2pos.ne', Real.mul_self_sqrt (by norm_num)]
      have hpow_div : η_t / (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) =
          (N : ℝ) ^ (-(1 : ℝ) / 3 - ε₁ / 2) := by
        dsimp only [η_t]
        rw [← Real.rpow_sub hNpos]
        congr 1; ring
      rw [mul_div_mul_comm, h2_div, hpow_div]
    set u₀ : ℝ := (N : ℝ) * η₀
    have hu₀_pos : 0 < u₀ := mul_pos hNpos hη₀_pos
    have hu₀_lo : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ u₀ := by
      have hNηt : (N : ℝ) * η_t = (N : ℝ) ^ ((1 : ℝ) / 3) := by
        dsimp only [η_t]
        rw [← Real.rpow_one_add' hNpos.le (by norm_num)]; congr 1; norm_num
      calc (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)
          = (N : ℝ) * ((1 / 2 : ℝ) * η_t) := by rw [← hNηt]; ring
        _ ≤ (N : ℝ) * η₀ := mul_le_mul_of_nonneg_left hη₀_lo hNpos.le
    have hu₀_hi : u₀ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have hNηt : (N : ℝ) * η_t = (N : ℝ) ^ ((1 : ℝ) / 3) := by
        dsimp only [η_t]
        rw [← Real.rpow_one_add' hNpos.le (by norm_num)]; congr 1; norm_num
      calc u₀ ≤ (N : ℝ) * (2 * η_t) := mul_le_mul_of_nonneg_left hη₀_hi hNpos.le
        _ = 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by rw [← hNηt]; ring
    have hu₀_ge1 : 1 ≤ u₀ := by
      have hN13 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
        have h1024 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 8 ≤ N)
        have h1 : (8 : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by norm_num) h1024 (by norm_num)
        have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      linarith
    set Λ : ℝ := C_prev * (N : ℝ) ^ (4 * δ) / u₀ ^ (bootstrapExp M)
    set A : ℝ := C_A * (N : ℝ) ^ (4 * δ)
    set B : ℝ := sharpResidualBound N z₀ A Λ
    have hΛ_ub : Λ ≤ 2 * C_prev * (2 : ℝ) ^ (ε₁ / 10) *
        (N : ℝ) ^ (-(1 : ℝ) / 3 + 4 * δ + ε₁ / 30) := by
      have hpow_le : u₀ ^ (1 - bootstrapExp M) ≤ (2 : ℝ) ^ (ε₁ / 10) * (N : ℝ) ^ (ε₁ / 30) := by
        have h1 : u₀ ^ (1 - bootstrapExp M) ≤ u₀ ^ (ε₁ / 10) :=
          Real.rpow_le_rpow_of_exponent_le hu₀_ge1 hM
        have h2 : u₀ ^ (ε₁ / 10) ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ (ε₁ / 10) :=
          Real.rpow_le_rpow hu₀_pos.le hu₀_hi (by positivity)
        rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hNpos _).le,
          ← Real.rpow_mul hNpos.le] at h2
        have hexp : (1 : ℝ) / 3 * (ε₁ / 10) = ε₁ / 30 := by ring
        rw [hexp] at h2
        exact h1.trans h2
      have hdiv_eq : Λ = C_prev * (N : ℝ) ^ (4 * δ) * u₀ ^ (1 - bootstrapExp M) / u₀ := by
        dsimp only [Λ]
        have hmul : u₀ ^ (bootstrapExp M) * u₀ ^ (1 - bootstrapExp M) = u₀ := by
          rw [← Real.rpow_add hu₀_pos]; simp
        field_simp [hu₀_pos.ne', (Real.rpow_pos_of_pos hu₀_pos (bootstrapExp M)).ne']
        linarith [show C_prev * (N : ℝ) ^ (4 * δ) * u₀ =
          C_prev * (N : ℝ) ^ (4 * δ) * (u₀ ^ (bootstrapExp M) * u₀ ^ (1 - bootstrapExp M)) by
            rw [hmul]]
      rw [hdiv_eq]
      calc C_prev * (N : ℝ) ^ (4 * δ) * u₀ ^ (1 - bootstrapExp M) / u₀
          ≤ C_prev * (N : ℝ) ^ (4 * δ) * ((2 : ℝ) ^ (ε₁ / 10) * (N : ℝ) ^ (ε₁ / 30)) /
              ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity) hu₀_lo
        _ = 2 * C_prev * (2 : ℝ) ^ (ε₁ / 10) *
              ((N : ℝ) ^ (4 * δ) * (N : ℝ) ^ (ε₁ / 30) / (N : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = 2 * C_prev * (2 : ℝ) ^ (ε₁ / 10) *
              (N : ℝ) ^ (-(1 : ℝ) / 3 + 4 * δ + ε₁ / 30) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_sub hNpos]; congr 2; ring
    have hB_ub : B ≤ C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) := by
      have hB_eq : B = A * ((resolventTransform (semicircleReal 0 1) z₀).im / u₀) +
          A * (Λ / u₀) + A * (N : ℝ)⁻¹ + A ^ 2 / u₀ ^ 2 := by
        dsimp only [B, u₀]; rw [sharpResidualBound_def, hz₀_im, add_div]; ring
      rw [hB_eq]
      have hterm1 : A * ((resolventTransform (semicircleReal 0 1) z₀).im / u₀) ≤
          2 * Real.sqrt 2 * C_A * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) := by
        have hfrac : (resolventTransform (semicircleReal 0 1) z₀).im / u₀ ≤
            2 * Real.sqrt 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₁ / 2) := by
          calc (resolventTransform (semicircleReal 0 1) z₀).im / u₀
              ≤ (Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 - ε₁ / 2)) /
                  ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) :=
                div_le_div₀ (by positivity) hm₀_im_ub (by positivity) hu₀_lo
            _ = 2 * Real.sqrt 2 * ((N : ℝ) ^ (-(1 : ℝ) / 3 - ε₁ / 2) /
                  (N : ℝ) ^ ((1 : ℝ) / 3)) := by ring
            _ = 2 * Real.sqrt 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₁ / 2) := by
                rw [← Real.rpow_sub hNpos]; congr 2; ring
        calc A * ((resolventTransform (semicircleReal 0 1) z₀).im / u₀)
            ≤ A * (2 * Real.sqrt 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₁ / 2)) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = 2 * Real.sqrt 2 * C_A * ((N : ℝ) ^ (4 * δ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₁ / 2)) := by
              dsimp only [A]; ring
          _ = 2 * Real.sqrt 2 * C_A * (N : ℝ) ^ (4 * δ + (-(2 : ℝ) / 3 - ε₁ / 2)) := by
              rw [← Real.rpow_add hNpos]
          _ ≤ 2 * Real.sqrt 2 * C_A * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [δ]; linarith))
                (by positivity)
      have hterm2 : A * (Λ / u₀) ≤
          4 * C_A * C_prev * (2 : ℝ) ^ (ε₁ / 10) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) := by
        have hfrac : Λ / u₀ ≤ 4 * C_prev * (2 : ℝ) ^ (ε₁ / 10) *
            (N : ℝ) ^ (-(2 : ℝ) / 3 + 4 * δ + ε₁ / 30) := by
          calc Λ / u₀
              ≤ (2 * C_prev * (2 : ℝ) ^ (ε₁ / 10) * (N : ℝ) ^ (-(1 : ℝ) / 3 + 4 * δ + ε₁ / 30)) /
                  ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) :=
                div_le_div₀ (by positivity) hΛ_ub (by positivity) hu₀_lo
            _ = 4 * C_prev * (2 : ℝ) ^ (ε₁ / 10) *
                  ((N : ℝ) ^ (-(1 : ℝ) / 3 + 4 * δ + ε₁ / 30) / (N : ℝ) ^ ((1 : ℝ) / 3)) := by ring
            _ = 4 * C_prev * (2 : ℝ) ^ (ε₁ / 10) *
                  (N : ℝ) ^ (-(2 : ℝ) / 3 + 4 * δ + ε₁ / 30) := by
                rw [← Real.rpow_sub hNpos]; congr 2; ring
        calc A * (Λ / u₀)
            ≤ A * (4 * C_prev * (2 : ℝ) ^ (ε₁ / 10) *
                (N : ℝ) ^ (-(2 : ℝ) / 3 + 4 * δ + ε₁ / 30)) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = 4 * C_A * C_prev * (2 : ℝ) ^ (ε₁ / 10) *
                ((N : ℝ) ^ (4 * δ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 4 * δ + ε₁ / 30)) := by
              dsimp only [A]; ring
          _ = 4 * C_A * C_prev * (2 : ℝ) ^ (ε₁ / 10) *
                (N : ℝ) ^ (4 * δ + (-(2 : ℝ) / 3 + 4 * δ + ε₁ / 30)) := by
              rw [← Real.rpow_add hNpos]
          _ ≤ 4 * C_A * C_prev * (2 : ℝ) ^ (ε₁ / 10) *
                (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [δ]; linarith))
                (by positivity)
      have hterm3 : A * (N : ℝ)⁻¹ ≤ C_A * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) := by
        dsimp only [A]
        rw [mul_assoc, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [δ]; linarith)) hC_A_pos.le
      have hterm4 : A ^ 2 / u₀ ^ 2 ≤ 4 * C_A ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) := by
        have hu₀_sq : (1 / 4 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ u₀ ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hu₀_lo 2
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3)),
            ← Real.rpow_mul hNpos.le] at h1
          have h14 : ((1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
          have h23 : (1 : ℝ) / 3 * (2 : ℕ) = 2 / 3 := by push_cast; ring
          rwa [h14, h23] at h1
        have hA_sq : A ^ 2 = C_A ^ 2 * (N : ℝ) ^ (8 * δ) := by
          dsimp only [A]
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (4 * δ)), ← Real.rpow_mul hNpos.le]
          congr 2; push_cast; ring
        rw [hA_sq]
        calc C_A ^ 2 * (N : ℝ) ^ (8 * δ) / u₀ ^ 2
            ≤ C_A ^ 2 * (N : ℝ) ^ (8 * δ) / ((1 / 4 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hu₀_sq
          _ = 4 * C_A ^ 2 * ((N : ℝ) ^ (8 * δ) / (N : ℝ) ^ ((2 : ℝ) / 3)) := by ring
          _ = 4 * C_A ^ 2 * (N : ℝ) ^ (8 * δ - 2 / 3) := by rw [← Real.rpow_sub hNpos]
          _ ≤ 4 * C_A ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [δ]; linarith))
                (by positivity)
      dsimp only [C_B]
      linarith [show (2 * Real.sqrt 2 * C_A + 4 * C_A * C_prev * (2 : ℝ) ^ (ε₁ / 10) +
          C_A + 4 * C_A ^ 2) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) =
        2 * Real.sqrt 2 * C_A * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) +
        4 * C_A * C_prev * (2 : ℝ) ^ (ε₁ / 10) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) +
        C_A * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) +
        4 * C_A ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) by ring]
    have h6sqB_lt : 6 * Real.sqrt B < ‖semicircleStabilityDenom 0 1 z₀‖ := by
      have h1 : 6 * Real.sqrt B ≤
          6 * Real.sqrt C_B * (N : ℝ) ^ (-(1 : ℝ) / 3 + 7 * ε₁ / 60) := by
        calc 6 * Real.sqrt B
            ≤ 6 * Real.sqrt (C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB_ub) (by norm_num)
          _ = 6 * (Real.sqrt C_B * Real.sqrt ((N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30))) := by
              rw [Real.sqrt_mul hC_B_pos.le]
          _ = 6 * Real.sqrt C_B * (N : ℝ) ^ (-(1 : ℝ) / 3 + 7 * ε₁ / 60) := by
              rw [Real.sqrt_eq_rpow ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le, ← mul_assoc]
              congr 2; ring
      have h2 : 6 * Real.sqrt C_B * (N : ℝ) ^ (-(1 : ℝ) / 3 + 7 * ε₁ / 60) ≤
          (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) := by
        have hmul := mul_le_mul_of_nonneg_right h2_N
          (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3 + ε₁ / 2)).le
        rw [one_mul, mul_assoc, ← Real.rpow_add hNpos] at hmul
        have hexp : -(23 * ε₁ / 60) + (-(1 : ℝ) / 3 + ε₁ / 2) = -(1 : ℝ) / 3 + 7 * ε₁ / 60 := by
          ring
        rwa [hexp] at hmul
      have hlt : (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) <
          Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) := by
        have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        exact lt_mul_of_one_lt_left (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3 + ε₁ / 2)) hsq2_gt
      linarith
    have hext := ((hΩ_b_good x hx_b).2 E₀ hE₀ j).1 h6sqB_lt
    have hdiff_ub : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) z₀‖ ≤
        (1 / 16 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      have hden_pos : 0 < Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) := by positivity
      have h2B_div : 2 * B / ‖semicircleStabilityDenom 0 1 z₀‖ ≤
          Real.sqrt 2 * C_B * (N : ℝ) ^ (-(1 : ℝ) / 3 - 4 * ε₁ / 15) := by
        have h1 : 2 * B / ‖semicircleStabilityDenom 0 1 z₀‖ ≤
            (2 * (C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30))) /
              (Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hB_ub (by norm_num)) hden_pos hD_lb
        refine h1.trans (le_of_eq ?_)
        have h2_div : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
          have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          rw [div_eq_iff h2pos.ne', Real.mul_self_sqrt (by norm_num)]
        have hpow_div : (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) /
            (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2) = (N : ℝ) ^ (-(1 : ℝ) / 3 - 4 * ε₁ / 15) := by
          rw [← Real.rpow_sub hNpos]; congr 1; ring
        calc 2 * (C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30)) /
              (Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2))
            = (2 / Real.sqrt 2) * C_B *
                ((N : ℝ) ^ (-(2 : ℝ) / 3 + 7 * ε₁ / 30) /
                  (N : ℝ) ^ (-(1 : ℝ) / 3 + ε₁ / 2)) := by ring
          _ = Real.sqrt 2 * C_B * (N : ℝ) ^ (-(1 : ℝ) / 3 - 4 * ε₁ / 15) := by
              rw [h2_div, hpow_div]
      have h4_scaled : Real.sqrt 2 * C_B * (N : ℝ) ^ (-(1 : ℝ) / 3 - 4 * ε₁ / 15) ≤
          (1 / 16 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
        have hmul := mul_le_mul_of_nonneg_right h4_N
          (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3)).le
        rw [mul_assoc, ← Real.rpow_add hNpos] at hmul
        have hexp : -(4 * ε₁ / 15) + -(1 : ℝ) / 3 = -(1 : ℝ) / 3 - 4 * ε₁ / 15 := by ring
        rwa [hexp] at hmul
      exact hext.trans (h2B_div.trans h4_scaled)
    have hm₀_scaled : (resolventTransform (semicircleReal 0 1) z₀).im ≤
        (1 / 16 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      have hmul := mul_le_mul_of_nonneg_right h3_N
        (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3)).le
      rw [mul_assoc, ← Real.rpow_add hNpos] at hmul
      have hexp : -(ε₁ / 2) + -(1 : ℝ) / 3 = -(1 : ℝ) / 3 - ε₁ / 2 := by ring
      rw [hexp] at hmul
      exact hm₀_im_ub.trans hmul
    have hIm_lb : (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤
        (((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace).im := by
      have h1 := im_normalized_trace_ge_of_eigenvalue hN1 (isHermitian_symmMatrixOfUpper N x)
        hη₀_pos r (hE_near.trans (hN4_le.trans hη₀_lo))
      have h2 : (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ (2 * u₀)⁻¹ := by
        have hrew : (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) =
            (4 * (N : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
          rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hNpos.le, mul_inv]
          norm_num
        rw [hrew]
        exact inv_anti₀ (by positivity) (by linarith)
      exact h2.trans (by simpa [u₀, z₀, mul_assoc] using h1)
    have hIm_ub : (((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace).im ≤
        (1 / 8 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h1 : (((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace).im -
          (resolventTransform (semicircleReal 0 1) z₀).im ≤
          ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace -
            resolventTransform (semicircleReal 0 1) z₀‖ := by
        simpa [Complex.sub_im] using
          (le_abs_self _).trans (Complex.abs_im_le_norm
            (((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z₀ • 1)⁻¹).trace -
              resolventTransform (semicircleReal 0 1) z₀))
      linarith
    have hpos_r : 0 < (N : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
    linarith
  · intro ν c₂ hW
    have hunion : (Measure.pi ν).real (Ω_b ∩ Ω_ent)ᶜ ≤
        (Measure.pi ν).real Ω_bᶜ + (Measure.pi ν).real Ω_entᶜ := by
      rw [Set.compl_inter]
      exact measureReal_union_le _ _
    have hcompl_ent : Ω_entᶜ = {x : UpperTri N → ℝ | ∃ e : UpperTri N, (1 : ℝ) < |x e|} := by
      ext x
      simp only [Ω_ent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le]
    have hent_bd : (Measure.pi ν).real Ω_entᶜ ≤ |μ (2 * (D + 2))| / (N : ℝ) ^ D := by
      rw [hcompl_ent]
      have h0 := measureReal_exists_entry_gt_le hN1 hW (q := D + 2) (by omega) (r := 1)
        (by norm_num)
      have hpow : (N : ℝ) ^ (D + 2) = (N : ℝ) ^ D * (N : ℝ) ^ 2 := by rw [pow_add]
      have hsimp : (N : ℝ) ^ 2 * (μ (2 * (D + 2)) / ((N : ℝ) ^ (D + 2) * (1 : ℝ) ^ (2 * (D + 2)))) =
          μ (2 * (D + 2)) / (N : ℝ) ^ D := by
        rw [one_pow, mul_one, hpow]
        field_simp [hNpos.ne']
      rw [hsimp] at h0
      exact h0.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
    have hb_bd := hΩ_b_prob ν c₂ hW
    have hsplit : C_prob / (N : ℝ) ^ D =
        C_prob_b / (N : ℝ) ^ D + |μ (2 * (D + 2))| / (N : ℝ) ^ D := by
      dsimp only [C_prob]; ring
    linarith

end UpperEdgeRigidity

end ProbabilityTheory

end
