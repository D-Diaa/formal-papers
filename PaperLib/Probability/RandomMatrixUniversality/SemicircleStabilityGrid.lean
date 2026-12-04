module

public import PaperLib.Probability.RandomMatrixUniversality.ResolventCumulantEngine
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Deterministic Semicircle Stability, Continuity Mesh, and Eigenvalue Exclusion

Under standard Lean axioms, deterministic semicircle stability bounds, geometric `η`-mesh
continuity (root selection), eigenvalue exclusion via `Im m_A`, and `η`-drop entrywise resolvent
bounds for Hermitian matrices.

## Main declarations

### Part 1: Semicircle transform and discriminant bounds
* `PaperLib.Probability.inv_one_add_norm_le_norm_resolventTransform_semicircleReal`
* `PaperLib.Probability.norm_add_semicircleUnstableRoot_eq`
* `PaperLib.Probability.norm_two_mul_add_le_stabilityDenom_add_two_min`
* `PaperLib.Probability.im_le_im_semicircle_add_min`
* `PaperLib.Probability.norm_sub_unstableRoot_eq_stabilityDenom`
* `PaperLib.Probability.norm_add_ge_of_semicircleResidual_small`
* `PaperLib.Probability.im_resolventTransform_semicircleReal_le_half_stabilityDenom`
* `PaperLib.Probability.norm_resolventTransform_semicircleReal_sub_mono_im`
* `PaperLib.Probability.norm_semicircleStabilityDenom_le_mul_of_im_le`

### Part 2: Continuity on a geometric `η`-mesh (root selection)
* `PaperLib.Probability.geomEtaMesh`, `PaperLib.Probability.geomEtaMesh_def`
* `PaperLib.Probability.geomEtaMesh_le_of_div_le`
* `PaperLib.Probability.im_normTrace_resolvent_nonneg`,
  `PaperLib.Probability.norm_normTrace_resolvent_sub_mono_im`
* `PaperLib.Probability.norm_normTrace_sub_semicircle_of_geomMesh`

### Part 3: Eigenvalue exclusion and `η`-drop entry bounds
* `PaperLib.Probability.no_eigenvalue_in_Icc_of_im_normTrace_lt`
* `PaperLib.Probability.eigenvalues_le_of_net_im_normTrace_lt`,
  `PaperLib.Probability.eigenvalues₀_zero_le_of_net_im_normTrace_lt`
* `PaperLib.Probability.norm_resolvent_entry_and_im_of_upper_eta`

## References

* L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes
  in Mathematics, vol. 28, American Mathematical Society, 2017, DOI:10.1090/cln/028.
* T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics, vol. 132,
  American Mathematical Society, 2012, DOI:10.1090/gsm/132.
* L. Erdős, H.-T. Yau, and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*,
  Adv. Math. 229 (2012), 1435--1515, DOI:10.1016/j.aim.2011.12.010.
* L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *Spectral Statistics of Erdős--Rényi Graphs II:
  Eigenvalue Spacing and the Extreme Eigenvalues*, Comm. Math. Phys. 314 (2012), 587--640,
  DOI:10.1007/s00220-012-1527-7.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator NNReal

namespace PaperLib.Probability

/-! ### Part 1: Semicircle transform lower/upper bounds -/

private lemma semicircle_quad_one {a : ℝ} {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (semicircleReal a 1) z * resolventTransform (semicircleReal a 1) z +
      (z - a) * resolventTransform (semicircleReal a 1) z + 1 = 0 := by
  have h := semicircleResidual_at_resolventTransform (a := a) (v := 1) hz
  rw [semicircleResidual_def] at h
  simpa only [NNReal.coe_one, ofReal_one, one_mul] using h

private lemma add_semicircleUnstableRoot_eq_neg {a : ℝ} {z : ℂ} (hz : 0 < z.im) :
    (z - a) + semicircleUnstableRoot a 1 z = -resolventTransform (semicircleReal a 1) z := by
  set m := resolventTransform (semicircleReal a 1) z
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hq := semicircle_quad_one (a := a) hz
  refine mul_left_cancel₀ hm_ne ?_
  rw [semicircleUnstableRoot_def]
  simp only [NNReal.coe_one, ofReal_one, one_mul]
  rw [mul_add, mul_inv_cancel₀ hm_ne]
  linear_combination hq

private lemma sub_semicircleUnstableRoot_eq_stabilityDenom {a : ℝ} {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (semicircleReal a 1) z - semicircleUnstableRoot a 1 z =
      semicircleStabilityDenom a 1 z := by
  have hu := add_semicircleUnstableRoot_eq_neg (a := a) hz
  rw [semicircleStabilityDenom_def]
  simp only [NNReal.coe_one, ofReal_one, mul_one]
  linear_combination -hu

/-- Lower bound `(1 + ‖z‖)⁻¹ ≤ ‖m_sc(z)‖` for `0 < z.im`. -/
theorem inv_one_add_norm_le_norm_resolventTransform_semicircleReal {z : ℂ} (hz : 0 < z.im) :
    (1 + ‖z‖)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hq := semicircle_quad_one (a := 0) hz
  simp only [ofReal_zero, sub_zero] at hq
  have hmul : ‖m‖ * ‖m + z‖ = 1 := by
    have h1 : m * (m + z) = -1 := by linear_combination hq
    simpa [norm_mul] using congrArg norm h1
  have hsum : ‖m + z‖ ≤ 1 + ‖z‖ :=
    (norm_add_le m z).trans (add_le_add (norm_resolventTransform_semicircleReal_le_one hz) le_rfl)
  have hpos : 0 < 1 + ‖z‖ := by positivity
  rw [inv_le_iff_one_le_mul₀ hpos]
  calc (1 : ℝ) = ‖m‖ * ‖m + z‖ := hmul.symm
    _ ≤ ‖m‖ * (1 + ‖z‖) := mul_le_mul_of_nonneg_left hsum (norm_nonneg m)

/-- Identity `‖z + u(z)‖ = ‖m_sc(z)‖` for the unstable root `u = semicircleUnstableRoot 0 1`. -/
theorem norm_add_semicircleUnstableRoot_eq {z : ℂ} (hz : 0 < z.im) :
    ‖z + semicircleUnstableRoot 0 1 z‖ = ‖resolventTransform (semicircleReal 0 1) z‖ := by
  have hu := add_semicircleUnstableRoot_eq_neg (a := 0) hz
  simp only [ofReal_zero, sub_zero] at hu
  rw [hu, norm_neg]

/-- Upper bound on `‖2 * w + z‖` in terms of `‖β(z)‖` and distance to the nearer semicircle root. -/
theorem norm_two_mul_add_le_stabilityDenom_add_two_min {z w : ℂ} (hz : 0 < z.im) :
    ‖2 * w + z‖ ≤ ‖semicircleStabilityDenom 0 1 z‖ +
      2 * min ‖w - resolventTransform (semicircleReal 0 1) z‖
        ‖w - semicircleUnstableRoot 0 1 z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  set u := semicircleUnstableRoot 0 1 z
  set β := semicircleStabilityDenom 0 1 z
  have hβ : β = 2 * m + z := by
    dsimp only [β]
    rw [semicircleStabilityDenom_def]
    simp only [NNReal.coe_one, ofReal_one, mul_one, ofReal_zero, sub_zero, m]
  have hβu : 2 * u + z = -β := by
    have hu := add_semicircleUnstableRoot_eq_neg (a := 0) hz
    simp only [ofReal_zero, sub_zero] at hu
    linear_combination 2 * hu + hβ
  have h1 : ‖2 * w + z‖ ≤ ‖β‖ + 2 * ‖w - m‖ := by
    rw [show 2 * w + z = β + 2 * (w - m) by linear_combination -hβ]
    refine (norm_add_le _ _).trans ?_
    simp
  have h2 : ‖2 * w + z‖ ≤ ‖β‖ + 2 * ‖w - u‖ := by
    rw [show 2 * w + z = -β + 2 * (w - u) by linear_combination hβu]
    refine (norm_add_le _ _).trans ?_
    simp
  rcases le_total ‖w - m‖ ‖w - u‖ with h | h
  · simpa [min_eq_left h] using h1
  · simpa [min_eq_right h] using h2

/-- Upper bound on `w.im` in terms of `m_{a,v}(z).im` and distance to the nearer semicircle root. -/
theorem im_le_im_semicircle_add_min {a : ℝ} {v : ℝ≥0} (hv : 0 < v) {z w : ℂ} (hz : 0 < z.im) :
    w.im ≤ (resolventTransform (semicircleReal a v) z).im +
      min ‖w - resolventTransform (semicircleReal a v) z‖
        ‖w - semicircleUnstableRoot a v z‖ := by
  set m := resolventTransform (semicircleReal a v) z
  set u := semicircleUnstableRoot a v z
  have hm_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hu_neg : u.im < 0 := im_semicircleUnstableRoot_neg hv hz
  have h1 : w.im ≤ m.im + ‖w - m‖ := by
    have := (le_abs_self (w - m).im).trans (Complex.abs_im_le_norm (w - m))
    rw [sub_im] at this; linarith
  have h2 : w.im ≤ m.im + ‖w - u‖ := by
    have := (le_abs_self (w - u).im).trans (Complex.abs_im_le_norm (w - u))
    rw [sub_im] at this; linarith
  rcases le_total ‖w - m‖ ‖w - u‖ with h | h
  · simpa [min_eq_left h] using h1
  · simpa [min_eq_right h] using h2

/-- Root-separation identity `‖m_{a,1}(z) - u_{a,1}(z)‖ = ‖semicircleStabilityDenom a 1 z‖`. -/
theorem norm_sub_unstableRoot_eq_stabilityDenom {a : ℝ} {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal a 1) z - semicircleUnstableRoot a 1 z‖ =
      ‖semicircleStabilityDenom a 1 z‖ := by
  rw [sub_semicircleUnstableRoot_eq_stabilityDenom hz]

/-- Root-selection-free coarse lower bound `(2 * (1 + ‖z‖))⁻¹ ≤ ‖z + w‖` whenever the semicircle
residual satisfies `‖semicircleResidual 0 1 z w‖ ≤ (2 * (1 + ‖z‖))⁻¹ ^ 2`. -/
theorem norm_add_ge_of_semicircleResidual_small {z w : ℂ} (hz : 0 < z.im)
    (hR : ‖semicircleResidual 0 1 z w‖ ≤ (2 * (1 + ‖z‖))⁻¹ ^ 2) :
    (2 * (1 + ‖z‖))⁻¹ ≤ ‖z + w‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  set u := semicircleUnstableRoot 0 1 z
  set c : ℝ := (2 * (1 + ‖z‖))⁻¹
  have hc_nn : 0 ≤ c := by positivity
  have hmin : min ‖w - m‖ ‖w - u‖ ≤ c := by
    have h1 := min_norm_sub_semicircleReal_roots_le_sqrt (a := 0) (v := 1) zero_lt_one hz w
    simp only [NNReal.coe_one, div_one] at h1
    exact h1.trans <| (Real.sqrt_le_sqrt hR).trans_eq (Real.sqrt_sq hc_nn)
  have hinv_le : (1 + ‖z‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg z])
  have hhalf : (1 + ‖z‖)⁻¹ - c = c := by simp only [c]; field_simp; ring
  rcases min_le_iff.mp hmin with hm | hu
  · have htri : ‖z + m‖ - ‖w - m‖ ≤ ‖z + w‖ := by
      have h1 := norm_sub_norm_le (z + m) (z + w)
      rw [show (z + m) - (z + w) = -(w - m) by ring, norm_neg] at h1
      linarith
    linarith [one_le_norm_add_resolventTransform_semicircleReal hz]
  · have htri : ‖z + u‖ - ‖w - u‖ ≤ ‖z + w‖ := by
      have h1 := norm_sub_norm_le (z + u) (z + w)
      rw [show (z + u) - (z + w) = -(w - u) by ring, norm_neg] at h1
      linarith
    have hzu : (1 + ‖z‖)⁻¹ ≤ ‖z + u‖ := by
      rw [norm_add_semicircleUnstableRoot_eq hz]
      exact inv_one_add_norm_le_norm_resolventTransform_semicircleReal hz
    linarith

/-- Sharp upper bound `m_{a,1}(z).im ≤ ‖semicircleStabilityDenom a 1 z‖ / 2` for all `0 < z.im`. -/
theorem im_resolventTransform_semicircleReal_le_half_stabilityDenom {a : ℝ} {z : ℂ}
    (hz : 0 < z.im) :
    (resolventTransform (semicircleReal a 1) z).im ≤
      ‖semicircleStabilityDenom a 1 z‖ / 2 := by
  have him : (semicircleStabilityDenom a 1 z).im =
      2 * (resolventTransform (semicircleReal a 1) z).im + z.im := by
    rw [semicircleStabilityDenom_def]; simp
  have hle : (semicircleStabilityDenom a 1 z).im ≤ ‖semicircleStabilityDenom a 1 z‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  linarith

/-- Sharp vertical (`η`-increment) continuity bound for the semicircle Stieltjes transform:
for `0 < η' ≤ η`,
`‖m_{a,v}(E + i η') - m_{a,v}(E + i η)‖ ≤ ((η - η') / η') * Im m_{a,v}(E + i η)`. -/
theorem norm_resolventTransform_semicircleReal_sub_mono_im {a : ℝ} {v : ℝ≥0} {E η η' : ℝ}
    (hη' : 0 < η') (hle : η' ≤ η) :
    ‖resolventTransform (semicircleReal a v) ((E : ℂ) + Complex.I * (η' : ℂ)) -
        resolventTransform (semicircleReal a v) ((E : ℂ) + Complex.I * (η : ℂ))‖ ≤
      ((η - η') / η') *
        (resolventTransform (semicircleReal a v) ((E : ℂ) + Complex.I * (η : ℂ))).im := by
  have hη : 0 < η := hη'.trans_le hle
  let μ : Measure ℝ := semicircleReal a v
  let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  let z' : ℂ := (E : ℂ) + Complex.I * (η' : ℂ)
  have hz : z.im ≠ 0 := by simpa [z] using hη.ne'
  have hz' : z'.im ≠ 0 := by simpa [z'] using hη'.ne'
  have hiz := integrable_resolvent_of_im_ne_zero (μ := μ) hz
  have hiz' := integrable_resolvent_of_im_ne_zero (μ := μ) hz'
  have hdiff_norm : ‖z' - z‖ = η - η' := by
    rw [show z' - z = Complex.I * ((η' - η : ℝ) : ℂ) by simp [z, z']; ring,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hpt : ∀ x : ℝ, ‖resolvent (R := ℝ) z' x - resolvent (R := ℝ) z x‖ ≤
      ((η - η') / η') * (η / ((x - E) ^ 2 + η ^ 2)) := fun x ↦ by
    rw [spectrum.resolvent_sub_resolvent (Complex.mem_resolventSet_real hz' x)
      (Complex.mem_resolventSet_real hz x), norm_mul, norm_mul, hdiff_norm]
    have hnz : ‖resolvent (R := ℝ) z x‖ ^ 2 = ((x - E) ^ 2 + η ^ 2)⁻¹ := by
      rw [resolvent, Ring.inverse_eq_inv', norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]; simp [z, sq]
    have hnz' : ‖resolvent (R := ℝ) z' x‖ ^ 2 = ((x - E) ^ 2 + η' ^ 2)⁻¹ := by
      rw [resolvent, Ring.inverse_eq_inv', norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]; simp [z', sq]
    have hratio : ‖resolvent (R := ℝ) z' x‖ ≤ (η / η') * ‖resolvent (R := ℝ) z x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, hnz', hnz, div_pow, ← one_div, ← one_div, div_mul_div_comm, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (x - E), mul_le_mul_of_nonneg_left hle hη'.le,
        mul_le_mul_of_nonneg_right hle hη.le]
    have hprod : ‖resolvent (R := ℝ) z' x‖ * ‖resolvent (R := ℝ) z x‖ ≤
        η'⁻¹ * (η / ((x - E) ^ 2 + η ^ 2)) := by
      calc ‖resolvent (R := ℝ) z' x‖ * ‖resolvent (R := ℝ) z x‖
          ≤ ((η / η') * ‖resolvent (R := ℝ) z x‖) * ‖resolvent (R := ℝ) z x‖ :=
            mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
        _ = (η / η') * ‖resolvent (R := ℝ) z x‖ ^ 2 := by ring
        _ = η'⁻¹ * (η / ((x - E) ^ 2 + η ^ 2)) := by rw [hnz]; field_simp [hη'.ne']
    calc ‖resolvent (R := ℝ) z' x‖ * (η - η') * ‖resolvent (R := ℝ) z x‖
        = (η - η') * (‖resolvent (R := ℝ) z' x‖ * ‖resolvent (R := ℝ) z x‖) := by ring
      _ ≤ (η - η') * (η'⁻¹ * (η / ((x - E) ^ 2 + η ^ 2))) :=
          mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hle)
      _ = ((η - η') / η') * (η / ((x - E) ^ 2 + η ^ 2)) := by ring
  have hint_im : Integrable (fun x : ℝ ↦ η / ((x - E) ^ 2 + η ^ 2)) μ := by
    simpa [z, RCLike.im_eq_complex_im, Complex.im_resolvent_real] using hiz.im
  calc ‖resolventTransform μ z' - resolventTransform μ z‖
      = ‖∫ x, (resolvent (R := ℝ) z' x - resolvent (R := ℝ) z x) ∂μ‖ := by
        rw [resolventTransform_apply, resolventTransform_apply, ← integral_sub hiz' hiz]
    _ ≤ ∫ x, ‖resolvent (R := ℝ) z' x - resolvent (R := ℝ) z x‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, ((η - η') / η') * (η / ((x - E) ^ 2 + η ^ 2)) ∂μ :=
        integral_mono (hiz'.sub hiz).norm (hint_im.const_mul _) hpt
    _ = ((η - η') / η') * (resolventTransform μ z).im := by
        rw [integral_const_mul, im_resolventTransform]; simp [z]

/-- General ratio comparison for `‖semicircleStabilityDenom a v (E + i η)‖`: if `0 < η'`,
`0 < η`, `1 ≤ c`, and `η ≤ c * η'`, then `‖β_{a,v}(E + i η)‖ ≤ c * ‖β_{a,v}(E + i η')‖`. -/
theorem norm_semicircleStabilityDenom_le_mul_of_im_le {a : ℝ} {v : ℝ≥0} {E η η' c : ℝ}
    (hη' : 0 < η') (hη : 0 < η) (hc : 1 ≤ c) (hratio : η ≤ c * η') :
    ‖semicircleStabilityDenom a v ((E : ℂ) + Complex.I * (η : ℂ))‖ ≤
      c * ‖semicircleStabilityDenom a v ((E : ℂ) + Complex.I * (η' : ℂ))‖ := by
  let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  let z' : ℂ := (E : ℂ) + Complex.I * (η' : ℂ)
  have hz : 0 < z.im := by simpa [z] using hη
  have hz' : 0 < z'.im := by simpa [z'] using hη'
  have hc0 : 0 ≤ c := by linarith
  have hshift : ∀ b : ℝ, ‖z - (b : ℂ)‖ ≤ c * ‖z' - (b : ℂ)‖ := fun b ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [z, z', sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, zero_mul, one_mul, sub_zero, add_zero, zero_add]
    have hsq : η ^ 2 ≤ c ^ 2 * η' ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hη.le hratio 2
    have hc2 : 1 ≤ c ^ 2 := by nlinarith
    nlinarith [sq_nonneg (E - b)]
  let r₁ : ℝ := a + 2 * Real.sqrt v
  let r₂ : ℝ := a - 2 * Real.sqrt v
  have hfac : ∀ w : ℂ,
      (w - (a : ℂ)) ^ 2 - 4 * (v : ℂ) = (w - (r₁ : ℂ)) * (w - (r₂ : ℂ)) := fun w ↦ by
    have hv_sq : ((Real.sqrt v : ℝ) : ℂ) ^ 2 = (v : ℂ) := by
      exact_mod_cast Real.sq_sqrt (NNReal.coe_nonneg v)
    simp only [r₁, r₂, ofReal_add, ofReal_sub, ofReal_mul, ofReal_ofNat]
    linear_combination 4 * hv_sq
  have h1 : ‖z - (r₁ : ℂ)‖ ≤ c * ‖z' - (r₁ : ℂ)‖ := hshift r₁
  have h2 : ‖z - (r₂ : ℂ)‖ ≤ c * ‖z' - (r₂ : ℂ)‖ := hshift r₂
  have hsq_z : ‖semicircleStabilityDenom a v z‖ ^ 2 = ‖z - (r₁ : ℂ)‖ * ‖z - (r₂ : ℂ)‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq hz, hfac, norm_mul]
  have hsq_z' : ‖semicircleStabilityDenom a v z'‖ ^ 2 = ‖z' - (r₁ : ℂ)‖ * ‖z' - (r₂ : ℂ)‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq hz', hfac, norm_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, hsq_z, hsq_z']
  calc ‖z - (r₁ : ℂ)‖ * ‖z - (r₂ : ℂ)‖ ≤ (c * ‖z' - (r₁ : ℂ)‖) * (c * ‖z' - (r₂ : ℂ)‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = c ^ 2 * (‖z' - (r₁ : ℂ)‖ * ‖z' - (r₂ : ℂ)‖) := by ring

/-! ### Part 2: Continuity on a geometric `η`-mesh (root selection) -/

/-- Geometric `η`-mesh `j ↦ η₀ * r ^ j`. -/
def geomEtaMesh (η₀ r : ℝ) (j : ℕ) : ℝ := η₀ * r ^ j

/-- Definitional expansion of `PaperLib.Probability.geomEtaMesh`. -/
theorem geomEtaMesh_def (η₀ r : ℝ) (j : ℕ) : geomEtaMesh η₀ r j = η₀ * r ^ j := by rfl

/-- Bernoulli mesh-depth bound: for `0 < r < 1`, `0 < η`, and `M : ℕ`, if
`r / (1 - r) * (η₀ / η) ≤ M`, then `geomEtaMesh η₀ r M ≤ η`. -/
theorem geomEtaMesh_le_of_div_le {η₀ η r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hη : 0 < η) {M : ℕ}
    (hM : r / (1 - r) * (η₀ / η) ≤ (M : ℝ)) :
    geomEtaMesh η₀ r M ≤ η := by
  rw [geomEtaMesh_def]
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  have hδ_pos : 0 < (1 - r) / r := div_pos hsub hr0
  have hbern : 1 + (M : ℝ) * ((1 - r) / r) ≤ (1 + (1 - r) / r) ^ M :=
    one_add_mul_le_pow (by linarith) M
  have hstep : (1 : ℝ) + (1 - r) / r = r⁻¹ := by field_simp [hr0.ne']; ring
  rw [hstep] at hbern
  have hpow_pos : (0 : ℝ) < r⁻¹ ^ M := pow_pos (inv_pos.mpr hr0) M
  have hdiv_le : η₀ / η ≤ (M : ℝ) * ((1 - r) / r) := by
    have hmul := mul_le_mul_of_nonneg_right hM hδ_pos.le
    have hcancel : r / (1 - r) * (η₀ / η) * ((1 - r) / r) = η₀ / η := by
      field_simp [hr0.ne', hsub.ne']
    linarith
  have hpow_ge : η₀ / η ≤ r⁻¹ ^ M := by linarith
  have hinv : r ^ M = (r⁻¹ ^ M)⁻¹ := by rw [← inv_pow, inv_inv]
  rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hpow_pos]
  have := mul_le_mul_of_nonneg_right hpow_ge hη.le
  rwa [div_mul_cancel₀ _ hη.ne', mul_comm] at this

private lemma im_resolvent_diag_pos_grid {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (a : n) :
    0 < ((A - z • 1)⁻¹ a a).im := by
  simpa using hA.im_inv_sub_smul_one_apply_self_pos (z := z) (by simpa using hz) a

/-- Nonnegativity of `Im (N⁻¹ * Tr (A - z • 1)⁻¹)` for Hermitian `A` and `0 < z.im`. -/
theorem im_normTrace_resolvent_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (((N : ℂ)⁻¹) * (A - z • 1)⁻¹.trace).im := by
  rw [show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
    Matrix.trace, Complex.im_sum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun a _ ↦ (im_resolvent_diag_pos_grid hA hz a).le)

/-- Vertical (`η`-increment) continuity bound for the normalized resolvent trace `m_A`:
for `0 < η' ≤ η`, `‖m_A(E + i η') - m_A(E + i η)‖ ≤ ((η - η') / η') * Im m_A(E + i η)`. -/
theorem norm_normTrace_resolvent_sub_mono_im {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E η η' : ℝ} (hη' : 0 < η') (hle : η' ≤ η) :
    ‖((N : ℂ)⁻¹) * (A - ((E : ℂ) + Complex.I * (η' : ℂ)) • 1)⁻¹.trace -
        ((N : ℂ)⁻¹) * (A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹.trace‖ ≤
      ((η - η') / η') *
        (((N : ℂ)⁻¹) * (A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹.trace).im := by
  have hη : 0 < η := hη'.trans_le hle
  let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have hz : 0 < z.im := by simpa [z] using hη
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, Matrix.trace, Matrix.trace,
    ← Finset.sum_sub_distrib, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.im_ofReal_mul, Complex.im_sum, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_))
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hdiag := norm_resolvent_apply_sub_mono_im hA (E := E) hη' hle a a
  have ha_pos : 0 ≤ ((A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ a a).im :=
    (im_resolvent_diag_pos_grid hA hz a).le
  simpa only [Matrix.diag_apply, Real.sqrt_mul_self ha_pos] using hdiag

/-- **Deterministic continuity on a geometric `η`-mesh (root-selection theorem)**: if the
self-consistent semicircle residual for `m_A(z) = N⁻¹ Tr (A - z • 1)⁻¹` stays at most
`‖β(z)‖^2 / 32` along the clamped geometric mesh `η_j = max η (η₀ * r ^ j)` (`0 ≤ j ≤ M`)
with step ratio `r ∈ [4 / 5, 1]` reaching `η` at `j = M`, and satisfies the macroscopic base
condition at `j = 0`, then at the target point `z = E + I * η`, `m_A(z)` selects the stable
semicircle root `m_sc(z)` with `‖m_A(z) - m_sc(z)‖ ≤ 2 * ‖R(z)‖ / ‖β(z)‖` and
`‖m_A(z) - m_sc(z)‖ ≤ ‖β(z)‖ / 16`. -/
theorem norm_normTrace_sub_semicircle_of_geomMesh {N M : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E η₀ η r : ℝ}
    (hr_lo : 4 / 5 ≤ r) (hr_hi : r ≤ 1)
    (hη : 0 < η) (hη₀ : η ≤ η₀) (hM_end : geomEtaMesh η₀ r M ≤ η)
    (hR : ∀ j ≤ M,
      let z_j : ℂ := (E : ℂ) + Complex.I * ((max η (geomEtaMesh η₀ r j) : ℝ) : ℂ)
      ‖semicircleResidual 0 1 z_j (((N : ℂ)⁻¹) * (A - z_j • 1)⁻¹.trace)‖ ≤
        ‖semicircleStabilityDenom 0 1 z_j‖ ^ 2 / 32)
    (hR0 :
      let z₀ : ℂ := (E : ℂ) + Complex.I * (η₀ : ℂ)
      ‖semicircleResidual 0 1 z₀ (((N : ℂ)⁻¹) * (A - z₀ • 1)⁻¹.trace)‖ ≤
        ‖semicircleStabilityDenom 0 1 z₀‖ * η₀ / 4) :
    let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
    ‖((N : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - resolventTransform (semicircleReal 0 1) z‖ ≤
      2 * ‖semicircleResidual 0 1 z (((N : ℂ)⁻¹) * (A - z • 1)⁻¹.trace)‖ /
        ‖semicircleStabilityDenom 0 1 z‖ ∧
    ‖((N : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - resolventTransform (semicircleReal 0 1) z‖ ≤
      ‖semicircleStabilityDenom 0 1 z‖ / 16 := by
  dsimp only
  have hr0 : 0 < r := by linarith
  have hinv_ge : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr_hi
  have hstep_nn : 0 ≤ (1 - r) / r := div_nonneg (by linarith) hr0.le
  let ηg : ℕ → ℝ := fun j ↦ max η (geomEtaMesh η₀ r j)
  let zg : ℕ → ℂ := fun j ↦ (E : ℂ) + Complex.I * (ηg j : ℂ)
  let mA : ℂ → ℂ := fun w ↦ ((N : ℂ)⁻¹) * (A - w • 1)⁻¹.trace
  let msc : ℂ → ℂ := resolventTransform (semicircleReal 0 1)
  let β : ℂ → ℂ := semicircleStabilityDenom 0 1
  have hηg_pos : ∀ j, 0 < ηg j := fun j ↦ lt_of_lt_of_le hη (le_max_left _ _)
  have hzg_im : ∀ j, (zg j).im = ηg j := fun j ↦ by simp [zg]
  have hboot : ∀ j ≤ M, ‖mA (zg j) - msc (zg j)‖ ≤ ‖β (zg j)‖ / 2 →
      ‖mA (zg j) - msc (zg j)‖ ≤
          2 * ‖semicircleResidual 0 1 (zg j) (mA (zg j))‖ / ‖β (zg j)‖ ∧
        ‖mA (zg j) - msc (zg j)‖ ≤ ‖β (zg j)‖ / 16 := fun j hj hhalf ↦ by
    have hz_pos : 0 < (zg j).im := by rw [hzg_im]; exact hηg_pos j
    have hβ_pos : 0 < ‖β (zg j)‖ := norm_semicircleStabilityDenom_pos hz_pos
    have htwo : ‖mA (zg j) - msc (zg j)‖ ≤
        2 * ‖semicircleResidual 0 1 (zg j) (mA (zg j))‖ / ‖β (zg j)‖ :=
      norm_sub_resolventTransform_semicircleReal_le_two_mul_div hz_pos (by simpa using hhalf)
    refine ⟨htwo, htwo.trans ?_⟩
    rw [div_le_iff₀ hβ_pos]
    have := hR j hj
    dsimp only at this
    change ‖semicircleResidual 0 1 (zg j) (mA (zg j))‖ ≤ ‖β (zg j)‖ ^ 2 / 32 at this
    nlinarith
  have hind : ∀ j ≤ M,
      ‖mA (zg j) - msc (zg j)‖ ≤
          2 * ‖semicircleResidual 0 1 (zg j) (mA (zg j))‖ / ‖β (zg j)‖ ∧
        ‖mA (zg j) - msc (zg j)‖ ≤ ‖β (zg j)‖ / 16 := by
    intro j
    induction j with
    | zero =>
        intro h0
        have hη0_eq : ηg 0 = η₀ := by simp [ηg, geomEtaMesh_def, max_eq_right hη₀]
        have hz0_eq : zg 0 = (E : ℂ) + Complex.I * (η₀ : ℂ) := by simp [zg, hη0_eq]
        have hz0_pos : 0 < (zg 0).im := by rw [hzg_im]; exact hηg_pos 0
        have hcoarse := norm_sub_resolventTransform_semicircleReal_le_div_im (a := 0) (v := 1)
          (w := mA (zg 0)) hz0_pos (im_normTrace_resolvent_nonneg hA hz0_pos)
        have hη₀_pos : 0 < η₀ := hη.trans_le hη₀
        have hhalf : ‖mA (zg 0) - msc (zg 0)‖ ≤ ‖β (zg 0)‖ / 2 := by
          refine hcoarse.trans ?_
          rw [hzg_im, hη0_eq, div_le_iff₀ hη₀_pos]
          dsimp only [β, mA] at hR0 ⊢
          rw [hz0_eq]
          linarith [hR0, mul_nonneg
            (norm_nonneg (semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η₀ : ℂ))))
            hη₀_pos.le]
        exact hboot 0 h0 hhalf
    | succ j ih =>
        intro hjs
        obtain ⟨_, hprev⟩ := ih (Nat.le_of_succ_le hjs)
        have hη₀_pos : 0 < η₀ := hη.trans_le hη₀
        have hle : ηg (j + 1) ≤ ηg j := by
          refine max_le_max_left η ?_
          simp only [geomEtaMesh_def, pow_succ]
          have hpow : 0 ≤ η₀ * r ^ j := mul_nonneg hη₀_pos.le (pow_nonneg hr0.le j)
          nlinarith
        have hratio : ηg j ≤ r⁻¹ * ηg (j + 1) := by
          refine max_le ?_ ?_
          · have : η ≤ ηg (j + 1) := le_max_left _ _
            nlinarith
          · have hstep : geomEtaMesh η₀ r j = r⁻¹ * geomEtaMesh η₀ r (j + 1) := by
              simp only [geomEtaMesh_def, pow_succ]; field_simp [hr0.ne']
            rw [hstep]
            exact mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hr0.le)
        have hfrac : (ηg j - ηg (j + 1)) / ηg (j + 1) ≤ (1 - r) / r := by
          rw [div_le_iff₀ (hηg_pos (j + 1))]
          have hr_sub : (1 - r) / r = r⁻¹ - 1 := by field_simp [hr0.ne']
          rw [hr_sub]; nlinarith
        have hβ_rat : ‖β (zg j)‖ ≤ r⁻¹ * ‖β (zg (j + 1))‖ :=
          norm_semicircleStabilityDenom_le_mul_of_im_le (hηg_pos (j + 1)) (hηg_pos j)
            hinv_ge hratio
        have hm_im : (msc (zg j)).im ≤ ‖β (zg j)‖ / 2 :=
          im_resolventTransform_semicircleReal_le_half_stabilityDenom
            (by rw [hzg_im]; exact hηg_pos j)
        have hmA_im : (mA (zg j)).im ≤ (9 / 16 : ℝ) * ‖β (zg j)‖ := by
          have hsub : (mA (zg j)).im - (msc (zg j)).im ≤ ‖mA (zg j) - msc (zg j)‖ := by
            have := (le_abs_self (mA (zg j) - msc (zg j)).im).trans (Complex.abs_im_le_norm _)
            rwa [sub_im] at this
          linarith
        have hstep_mA : ‖mA (zg (j + 1)) - mA (zg j)‖ ≤
            ((1 - r) / r) * ((9 / 16 : ℝ) * ‖β (zg j)‖) := by
          have h1 := norm_normTrace_resolvent_sub_mono_im hA (E := E) (hηg_pos (j + 1)) hle
          have hnn : 0 ≤ (mA (zg j)).im :=
            im_normTrace_resolvent_nonneg hA (by rw [hzg_im]; exact hηg_pos j)
          exact h1.trans (mul_le_mul hfrac hmA_im hnn hstep_nn)
        have hstep_msc : ‖msc (zg (j + 1)) - msc (zg j)‖ ≤
            ((1 - r) / r) * (‖β (zg j)‖ / 2) := by
          have h1 := norm_resolventTransform_semicircleReal_sub_mono_im (a := 0) (v := 1) (E := E)
            (hηg_pos (j + 1)) hle
          have hnn : 0 ≤ (msc (zg j)).im :=
            (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _)
              (by rw [hzg_im]; exact hηg_pos j)).le
          exact h1.trans (mul_le_mul hfrac hm_im hnn hstep_nn)
        have htri : ‖mA (zg (j + 1)) - msc (zg (j + 1))‖ ≤
            ‖mA (zg (j + 1)) - mA (zg j)‖ + ‖mA (zg j) - msc (zg j)‖ +
              ‖msc (zg (j + 1)) - msc (zg j)‖ := by
          calc ‖mA (zg (j + 1)) - msc (zg (j + 1))‖
              = ‖(mA (zg (j + 1)) - mA (zg j)) + (mA (zg j) - msc (zg j)) -
                  (msc (zg (j + 1)) - msc (zg j))‖ := by congr 1; ring
            _ ≤ ‖(mA (zg (j + 1)) - mA (zg j)) + (mA (zg j) - msc (zg j))‖ +
                  ‖msc (zg (j + 1)) - msc (zg j)‖ := norm_sub_le _ _
            _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
        have hcoeff : (1 / 16 + (17 / 16 : ℝ) * ((1 - r) / r)) * r⁻¹ ≤ 1 / 2 := by
          have hsq : 0 ≤ 8 * r ^ 2 + 16 * r - 17 := by nlinarith
          have heq : (1 / 16 + (17 / 16 : ℝ) * ((1 - r) / r)) * r⁻¹ =
              (17 - 16 * r) / (16 * r ^ 2) := by
            field_simp [hr0.ne']; ring
          rw [heq, div_le_iff₀ (by positivity)]
          linarith
        have hhalf : ‖mA (zg (j + 1)) - msc (zg (j + 1))‖ ≤ ‖β (zg (j + 1))‖ / 2 := by
          calc ‖mA (zg (j + 1)) - msc (zg (j + 1))‖
              ≤ (1 / 16 + (17 / 16 : ℝ) * ((1 - r) / r)) * ‖β (zg j)‖ := by linarith
            _ ≤ (1 / 16 + (17 / 16 : ℝ) * ((1 - r) / r)) * (r⁻¹ * ‖β (zg (j + 1))‖) :=
                mul_le_mul_of_nonneg_left hβ_rat (by positivity)
            _ = ((1 / 16 + (17 / 16 : ℝ) * ((1 - r) / r)) * r⁻¹) * ‖β (zg (j + 1))‖ := by ring
            _ ≤ (1 / 2) * ‖β (zg (j + 1))‖ :=
                mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            _ = ‖β (zg (j + 1))‖ / 2 := by ring
        exact hboot (j + 1) hjs hhalf
  have hηM : ηg M = η := max_eq_left hM_end
  have hzM : zg M = (E : ℂ) + Complex.I * (η : ℂ) := by simp [zg, hηM]
  simpa only [hzM, mA, msc, β] using hind M le_rfl

/-! ### Part 3: Deterministic eigenvalue exclusion and `η`-drop lemmas -/

private lemma im_normTrace_resolvent_eq_sum_eigenvalues {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (((N : ℂ)⁻¹) * (A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹.trace).im =
      (N : ℝ)⁻¹ * ∑ j : Fin N, η / ((hA.eigenvalues j - E) ^ 2 + η ^ 2) := by
  let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have hz : RCLike.im z ≠ 0 := by simpa [z] using hη.ne'
  rw [hA.trace_inv_sub_smul_one (hA.notMem_spectrum_of_im_ne_zero hz),
    show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
    Complex.im_sum]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp [z, Complex.inv_im, Complex.normSq_apply, sq]

/-- **Single-interval eigenvalue exclusion**: if `Im m_A(E + i η) < (2 N η)⁻¹`, then no eigenvalue
of `A` lies in `[E - η, E + η]`. -/
theorem no_eigenvalue_in_Icc_of_im_normTrace_lt {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (E : ℝ) {η : ℝ} (hη : 0 < η)
    (him : (((N : ℂ)⁻¹) * (A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹.trace).im <
      (2 * (N : ℝ) * η)⁻¹) :
    ∀ i : Fin N, hA.eigenvalues i ∉ Set.Icc (E - η) (E + η) := by
  intro i hi
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsq : (hA.eigenvalues i - E) ^ 2 ≤ η ^ 2 := by
    have habs : |hA.eigenvalues i - E| ≤ η := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hterm : (2 * η)⁻¹ ≤ η / ((hA.eigenvalues i - E) ^ 2 + η ^ 2) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hsum : η / ((hA.eigenvalues i - E) ^ 2 + η ^ 2) ≤
      ∑ j : Fin N, η / ((hA.eigenvalues j - E) ^ 2 + η ^ 2) :=
    Finset.single_le_sum (f := fun j : Fin N ↦ η / ((hA.eigenvalues j - E) ^ 2 + η ^ 2))
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  have hge : (2 * (N : ℝ) * η)⁻¹ ≤
      (((N : ℂ)⁻¹) * (A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹.trace).im := by
    rw [im_normTrace_resolvent_eq_sum_eigenvalues hA E hη]
    calc (2 * (N : ℝ) * η)⁻¹ = (N : ℝ)⁻¹ * (2 * η)⁻¹ := by field_simp [hN_pos.ne', hη.ne']
      _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, η / ((hA.eigenvalues j - E) ^ 2 + η ^ 2) :=
          mul_le_mul_of_nonneg_left (hterm.trans hsum) (inv_nonneg.mpr hN_pos.le)
  linarith

/-- **Net-based eigenvalue upper bound**: if `‖A‖ ≤ b ≤ a + 2 M η` and `Im m_A(E_j + i η) <
(2 N η)⁻¹` at the `M + 1` net points `E_j = a + (2 j + 1) η`, then every eigenvalue of `A` is at
most `a`. -/
theorem eigenvalues_le_of_net_im_normTrace_lt {N M : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {a b η : ℝ}
    (hη : 0 < η) (hb : b ≤ a + 2 * (M : ℝ) * η) (hnorm : ‖A‖ ≤ b)
    (hnet : ∀ j : Fin (M + 1),
      let E_j : ℝ := a + (2 * (j : ℝ) + 1) * η
      (((N : ℂ)⁻¹) * (A - ((E_j : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹.trace).im <
        (2 * (N : ℝ) * η)⁻¹) :
    ∀ i : Fin N, hA.eigenvalues i ≤ a := by
  intro i
  by_contra hgt
  push Not at hgt
  have hle_b : hA.eigenvalues i ≤ b := by
    have h1 : |hA.eigenvalues i| ≤ ‖hA.eigenvalues‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i
    rw [← hA.l2_opNorm_eq_norm_eigenvalues] at h1
    exact (le_abs_self _).trans (h1.trans hnorm)
  set t : ℝ := (hA.eigenvalues i - a) / (2 * η)
  have ht_nn : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht_le : t ≤ (M : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  set k : ℕ := ⌊t⌋₊
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht_nn
  have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hkM : k ≤ M := Nat.cast_le.mp (hk_le.trans ht_le)
  let j : Fin (M + 1) := ⟨k, Nat.lt_succ_of_le hkM⟩
  have hmem : hA.eigenvalues i ∈
      Set.Icc (a + (2 * (j : ℝ) + 1) * η - η) (a + (2 * (j : ℝ) + 1) * η + η) := by
    have h1 : (k : ℝ) * (2 * η) ≤ hA.eigenvalues i - a := by
      have := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ 2 * η)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h2 : hA.eigenvalues i - a < ((k : ℝ) + 1) * (2 * η) := by
      have := mul_lt_mul_of_pos_right ht_lt (by positivity : 0 < 2 * η)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    exact ⟨by dsimp [j]; linarith, by dsimp [j]; linarith⟩
  exact no_eigenvalue_in_Icc_of_im_normTrace_lt hN hA (a + (2 * (j : ℝ) + 1) * η) hη
    (hnet j) i hmem

/-- **Net-based largest-eigenvalue upper bound**: under the hypotheses of
`eigenvalues_le_of_net_im_normTrace_lt`, `hA.eigenvalues₀ ⟨0, _⟩ ≤ a`. -/
theorem eigenvalues₀_zero_le_of_net_im_normTrace_lt {N M : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {a b η : ℝ}
    (hη : 0 < η) (hb : b ≤ a + 2 * (M : ℝ) * η) (hnorm : ‖A‖ ≤ b)
    (hnet : ∀ j : Fin (M + 1),
      let E_j : ℝ := a + (2 * (j : ℝ) + 1) * η
      (((N : ℂ)⁻¹) * (A - ((E_j : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹.trace).im <
        (2 * (N : ℝ) * η)⁻¹) :
    hA.eigenvalues₀ ⟨0, by simp; omega⟩ ≤ a := by
  have hall := eigenvalues_le_of_net_im_normTrace_lt hN hA hη hb hnorm hnet
  have h0 := hall ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
    ⟨0, by simp; omega⟩)
  simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] using h0

/-- **Deterministic `η`-drop bound** for entrywise resolvent norms and diagonal imaginary parts:
from `η₀` down to `η` (`0 < η ≤ η₀`), uniform entrywise bound `M₀` and diagonal imaginary bound
`I₀` at `E + i η₀` imply `(G(E + i η) u u).im ≤ (η₀ / η) * I₀` and
`‖G(E + i η) u v‖ ≤ M₀ + (η₀ / η) * I₀`. -/
theorem norm_resolvent_entry_and_im_of_upper_eta {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {E η₀ η M₀ I₀ : ℝ}
    (hη : 0 < η) (hle : η ≤ η₀)
    (hM₀ : ∀ u v : n, ‖(A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u v‖ ≤ M₀)
    (hI₀ : ∀ u : n, ((A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u u).im ≤ I₀) :
    (∀ u : n, ((A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u u).im ≤ (η₀ / η) * I₀) ∧
    (∀ u v : n, ‖(A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v‖ ≤ M₀ + (η₀ / η) * I₀) := by
  have hη₀ : 0 < η₀ := hη.trans_le hle
  refine ⟨fun u ↦ ?_, fun u v ↦ ?_⟩
  · exact (im_resolvent_diag_mono_im hA (E := E) hη hle u).trans
      (mul_le_mul_of_nonneg_left (hI₀ u) (div_nonneg hη₀.le hη.le))
  · have hu_pos : 0 < ((A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u u).im :=
      im_resolvent_diag_pos_grid hA (by simpa using hη₀) u
    have hv_pos : 0 < ((A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ v v).im :=
      im_resolvent_diag_pos_grid hA (by simpa using hη₀) v
    have hI₀_nn : 0 ≤ I₀ := hu_pos.le.trans (hI₀ u)
    have hdiff := norm_resolvent_apply_sub_mono_im hA (E := E) hη hle u v
    have hsqrt : Real.sqrt (((A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u u).im *
        ((A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ v v).im) ≤ I₀ :=
      (Real.sqrt_le_sqrt (mul_le_mul (hI₀ u) (hI₀ v) hv_pos.le hI₀_nn)).trans_eq
        (Real.sqrt_mul_self hI₀_nn)
    have hstep : ‖(A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v -
        (A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u v‖ ≤ (η₀ / η) * I₀ :=
      hdiff.trans <| (mul_le_mul_of_nonneg_left hsqrt (div_nonneg (sub_nonneg.mpr hle) hη.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hη.le) hI₀_nn)
    have htri : ‖(A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v‖ ≤
        ‖(A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u v‖ +
          ‖(A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v -
            (A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u v‖ := by
      simpa only [add_sub_cancel] using
        norm_add_le ((A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u v)
          ((A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v -
            (A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u v)
    linarith [hM₀ u v]

end PaperLib.Probability

end
