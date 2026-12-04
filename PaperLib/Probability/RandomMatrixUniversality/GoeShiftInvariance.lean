module

public import PaperLib.Probability.RandomMatrixUniversality.BulkResolventProd
public import PaperLib.Probability.RandomMatrixUniversality.BlockResolvent
public import PaperLib.Probability.RandomMatrixUniversality.OUMomentBound

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# GOE Shift Invariance, Pointwise Shift Bounds, and Tail Truncation

Provides three building blocks for Step C of the bulk GOE universality proof:
1. Deterministic pointwise resolvent shift bound for `bulkResolventProd` under real energy
   shifts `|r| ≤ c * z.im` (`bulkResolventProd_sub_real_le`,
   `bulkResolventProd_bulkScaledZ_sub_real_le`).
2. `L²`-based smooth-cap truncation error `|𝔼[X] - 𝔼[smoothCap M X]| ≤ 𝔼[X²] / M`
   (`abs_integral_sub_integral_smoothCap_le`).
3. Self-contained Pinsker inequality (`abs_integral_mul_sub_integral_le_pinsker`) from the
   scalar inequality `3 (u - 1)² ≤ (2 u + 4) (u log u - u + 1)`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Deterministic pointwise real-shift bound for `bulkResolventProd` -/

section PointwiseShiftBound

theorem nonneg_inv_mul_trace_im {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (N : ℝ)⁻¹ * (((A - z • 1)⁻¹).trace).im := by
  rw [im_trace_inv_sub_smul_one hA hz.ne']
  exact mul_nonneg (by positivity) (mul_nonneg hz.le (Finset.sum_nonneg fun _ _ ↦ by positivity))

private lemma norm_sq_ofReal_sub_le_shift {lam r : ℝ} {z : ℂ} {c : ℝ} (_hc : 0 ≤ c)
    (hr : |r| ≤ c * z.im) :
    ‖(lam : ℂ) - z‖ ^ 2 ≤ (2 + 2 * c ^ 2) * ‖(lam : ℂ) - (z - (r : ℂ))‖ ^ 2 := by
  have heq1 : ‖(lam : ℂ) - z‖ ^ 2 = (lam - z.re) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sub_re, sub_im, sq]
  have heq2 : ‖(lam : ℂ) - (z - (r : ℂ))‖ ^ 2 = (lam - z.re + r) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    ring
  rw [heq1, heq2]
  have hr_sq : r ^ 2 ≤ c ^ 2 * z.im ^ 2 := by
    have := sq_le_sq' (by linarith [neg_abs_le r]) (abs_le.mp hr).2
    nlinarith [sq_nonneg c, sq_nonneg z.im]
  have hsq : (lam - z.re) ^ 2 ≤ 2 * (lam - z.re + r) ^ 2 + 2 * r ^ 2 := by
    nlinarith [sq_nonneg ((lam - z.re + r) + r)]
  nlinarith [sq_nonneg c, sq_nonneg (lam - z.re + r), sq_nonneg z.im]

theorem inv_mul_trace_im_sub_real_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) {r c : ℝ} (hc : 0 ≤ c)
    (hr : |r| ≤ c * z.im) :
    (N : ℝ)⁻¹ * (((A - (z - (r : ℂ)) • 1)⁻¹).trace).im ≤
      (2 + 2 * c ^ 2) * ((N : ℝ)⁻¹ * (((A - z • 1)⁻¹).trace).im) := by
  have hzr_im : (z - (r : ℂ)).im = z.im := by simp
  have hzr_pos : 0 < (z - (r : ℂ)).im := by simpa [hzr_im] using hz
  rw [im_trace_inv_sub_smul_one hA hzr_pos.ne', im_trace_inv_sub_smul_one hA hz.ne', hzr_im]
  have hscale :
      (2 + 2 * c ^ 2) *
          ((N : ℝ)⁻¹ * (z.im * ∑ j : Fin N, (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹)) =
        (N : ℝ)⁻¹ * (z.im *
          ∑ j : Fin N, (2 + 2 * c ^ 2) * (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹) := by
    rw [← Finset.mul_sum]
    ring
  rw [hscale]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    hz.le) (by positivity)
  have hpos1 : 0 < ‖(hA.eigenvalues j : ℂ) - z‖ ^ 2 := by
    rw [sq_pos_iff, norm_ne_zero_iff]
    intro h0
    have him := congrArg Complex.im h0
    rw [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub] at him
    exact hz.ne' (by linarith)
  have hpos2 : 0 < ‖(hA.eigenvalues j : ℂ) - (z - (r : ℂ))‖ ^ 2 := by
    rw [sq_pos_iff, norm_ne_zero_iff]
    intro h0
    have him := congrArg Complex.im h0
    rw [Complex.sub_im, Complex.ofReal_im, Complex.sub_im, Complex.ofReal_im,
      Complex.zero_im, sub_zero, zero_sub] at him
    exact hz.ne' (by linarith)
  have hbd := norm_sq_ofReal_sub_le_shift (lam := hA.eigenvalues j) hc hr
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hpos2 hpos1]
  simpa [one_mul] using hbd

theorem bulkResolventProd_nonneg {N k : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : Fin k → ℂ} (hz : ∀ i, 0 < (z i).im) :
    0 ≤ bulkResolventProd z A := by
  rw [bulkResolventProd_def]
  exact Finset.prod_nonneg fun i _ ↦ nonneg_inv_mul_trace_im hA (hz i)

theorem bulkResolventProd_sub_real_le {N k : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : Fin k → ℂ} (hz : ∀ i, 0 < (z i).im) {r c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ i, |r| ≤ c * (z i).im) :
    bulkResolventProd (fun i ↦ z i - (r : ℂ)) A ≤
      (2 + 2 * c ^ 2) ^ k * bulkResolventProd z A := by
  rw [bulkResolventProd_def, bulkResolventProd_def,
    show (2 + 2 * c ^ 2) ^ k = ∏ _i : Fin k, (2 + 2 * c ^ 2) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have hpos : 0 < (z i - (r : ℂ)).im := by simpa using hz i
    exact nonneg_inv_mul_trace_im hA hpos
  · exact inv_mul_trace_im_sub_real_le hA (hz i) hc (hr i)

theorem bulkResolventProd_bulkScaledZ_sub_real_le {N k : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) {η : ℝ} (hη : 0 < η) (x : Fin k → ℝ) {r : ℝ}
    (hr : |r| ≤ ((N : ℝ) * stdSemicircleDensity E)⁻¹) :
    bulkResolventProd (fun i ↦ bulkScaledZ E N (x i) η - (r : ℂ)) A ≤
      (2 + 2 * η⁻¹ ^ 2) ^ k * bulkResolventProd (fun i ↦ bulkScaledZ E N (x i) η) A := by
  have hρ : 0 < stdSemicircleDensity E := stdSemicircleDensity_pos_iff.mpr hE
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine bulkResolventProd_sub_real_le hA (fun i ↦ by rw [bulkScaledZ_im]; positivity)
    (by positivity) fun i ↦ ?_
  rw [bulkScaledZ_im]
  calc |r| ≤ ((N : ℝ) * stdSemicircleDensity E)⁻¹ := hr
    _ = η⁻¹ * (η / ((N : ℝ) * stdSemicircleDensity E)) := by field_simp [hη.ne']

end PointwiseShiftBound

/-! ### 2. Smooth-cap `L²` tail truncation bound -/

section SmoothCapL2Tail

theorem unitCap_le_self_of_nonneg {t : ℝ} (_ht : 0 ≤ t) : unitCap t ≤ t := by
  rw [unitCap_def]
  split_ifs with h1 h2
  · exact le_rfl
  · have hdiff : t - (t - t ^ 2 + t ^ 3 / 3) = t ^ 2 * (3 - t) / 3 := by ring
    have hnn : 0 ≤ t ^ 2 * (3 - t) / 3 := by nlinarith [sq_nonneg t]
    linarith
  · linarith

theorem smoothCap_le_self_of_nonneg {M y : ℝ} (hM : 0 < M) (_hy : 0 ≤ y) :
    smoothCap M y ≤ y := by
  by_cases hyM : y ≤ M
  · rw [smoothCap_eq_self hM hyM]
  · rw [smoothCap_def]
    have ht : 0 ≤ (y - M) / M := div_nonneg (by linarith) hM.le
    have hu := mul_le_mul_of_nonneg_left (unitCap_le_self_of_nonneg ht) hM.le
    rw [mul_div_cancel₀ _ hM.ne'] at hu
    linarith

theorem abs_sub_smoothCap_le_sq_div {M y : ℝ} (hM : 0 < M) (hy : 0 ≤ y) :
    |y - smoothCap M y| ≤ y ^ 2 / M := by
  have hle : smoothCap M y ≤ y := smoothCap_le_self_of_nonneg hM hy
  have hnn : 0 ≤ smoothCap M y := smoothCap_nonneg hM hy
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  by_cases hyM : y ≤ M
  · rw [smoothCap_eq_self hM hyM, sub_self]
    positivity
  · have h1 : y - smoothCap M y ≤ y := sub_le_self y hnn
    have h2 : y ≤ y ^ 2 / M := by
      rw [le_div_iff₀ hM]
      nlinarith [hy, show M < y from lt_of_not_ge hyM]
    exact h1.trans h2

theorem abs_integral_sub_integral_smoothCap_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X P) (hX_nn : ∀ ω, 0 ≤ X ω)
    {C₂ M : ℝ} (hM : 0 < M)
    (hX_sq_int : Integrable (fun ω ↦ X ω ^ 2) P)
    (hX_sq : ∫ ω, X ω ^ 2 ∂P ≤ C₂) :
    |(∫ ω, X ω ∂P) - (∫ ω, smoothCap M (X ω) ∂P)| ≤ C₂ / M := by
  have hX_int : Integrable X P := by
    have hdom : ∀ ω, ‖X ω‖ ≤ 1 + X ω ^ 2 := fun ω ↦ by
      rw [Real.norm_of_nonneg (hX_nn ω)]
      nlinarith [sq_nonneg (X ω - 1)]
    exact ((integrable_const (1 : ℝ)).add hX_sq_int).mono hX_meas (ae_of_all _ fun ω ↦ by
      change ‖X ω‖ ≤ ‖1 + X ω ^ 2‖
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + X ω ^ 2)]
      exact hdom ω)
  have hcap_int : Integrable (fun ω ↦ smoothCap M (X ω)) P := by
    refine Integrable.of_bound ((continuous_smoothCap hM.ne').comp_aestronglyMeasurable hX_meas)
      ((4 / 3 : ℝ) * M) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (smoothCap_nonneg hM (hX_nn ω))]
    exact smoothCap_le hM (X ω)
  rw [← integral_sub hX_int hcap_int]
  calc |∫ ω, (X ω - smoothCap M (X ω)) ∂P|
      ≤ ∫ ω, |X ω - smoothCap M (X ω)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, X ω ^ 2 / M ∂P := by
        refine integral_mono (hX_int.sub hcap_int).abs (hX_sq_int.div_const M) fun ω ↦ ?_
        exact abs_sub_smoothCap_le_sq_div hM (hX_nn ω)
    _ = (∫ ω, X ω ^ 2 ∂P) / M := integral_div _ _
    _ ≤ C₂ / M := div_le_div_of_nonneg_right hX_sq hM.le

end SmoothCapL2Tail

/-! ### 3. Elementary Pinsker inequality -/

section PinskerInequality

/-- Nonnegative KL integrand `u log u - u + 1` on `[0, ∞)` (equal to `1` at `u = 0`). -/
def klIntegrand (u : ℝ) : ℝ :=
  if u = 0 then 1 else u * Real.log u - u + 1

@[simp] theorem klIntegrand_zero : klIntegrand 0 = 1 := by simp [klIntegrand]

@[simp] theorem klIntegrand_one : klIntegrand 1 = 0 := by simp [klIntegrand]

private lemma log_add_inv_sub_one_nonneg {u : ℝ} (hu : 0 < u) :
    0 ≤ Real.log u + u⁻¹ - 1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h
  linarith

private lemma three_sq_sub_one_le_kl_aux (u : ℝ) (hu : 0 < u) :
    0 ≤ (2 * u + 4) * (u * Real.log u - u + 1) - 3 * (u - 1) ^ 2 := by
  let φ : ℝ → ℝ := fun x ↦ (2 * x + 4) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2
  let φ' : ℝ → ℝ := fun x ↦ (4 * x + 4) * Real.log x - 8 * x + 8
  let φ'' : ℝ → ℝ := fun x ↦ 4 * (Real.log x + x⁻¹ - 1)
  have hφ' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t + 4) 2 x := by
      simpa using ((hasDerivAt_id' x).const_mul 2).add_const 4
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.log t - t + 1) (Real.log x) x := by
      have hm := (hasDerivAt_id' x).mul hlog
      have hs := (hm.sub (hasDerivAt_id' x)).add_const 1
      refine hs.congr_deriv ?_
      simp [hx0]
    have h3 : HasDerivAt (fun t : ℝ ↦ 3 * (t - 1) ^ 2) (6 * (x - 1)) x := by
      have hp := ((hasDerivAt_id' x).sub_const 1).pow 2
      exact (hp.const_mul 3).congr_deriv (by simp; ring)
    exact ((h1.mul h2).sub h3).congr_deriv (by dsimp only [φ']; ring)
  have hφ'' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt φ' (φ'' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t + 4) 4 x := by
      simpa using ((hasDerivAt_id' x).const_mul 4).add_const 4
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have hm := (h1.mul hlog).sub ((hasDerivAt_id' x).const_mul 8) |>.add_const 8
    refine hm.congr_deriv ?_
    dsimp only [φ'']
    field_simp [hx0]
    ring
  have hφ'_mono : MonotoneOn φ' (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx ↦ (hφ'' x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        exact (hφ'' x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        rw [(hφ'' x hx).deriv]
        exact mul_nonneg (by norm_num) (log_add_inv_sub_one_nonneg hx))
  have hφ'1 : φ' 1 = 0 := by simp [φ']
  have hφ1 : φ 1 = 0 := by simp [φ]
  rcases le_total 1 u with h1u | hu1
  · have hmono : MonotoneOn φ (Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun x hx ↦ (hφ' x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ici] at hx
          exact (hφ' x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Ici] at hx
          have hx_pos : (0 : ℝ) < x := lt_trans zero_lt_one hx
          have h1_lt : (1 : ℝ) < x := hx
          rw [(hφ' x hx_pos).deriv, ← hφ'1]
          exact hφ'_mono (by norm_num) hx_pos h1_lt.le)
    rw [← hφ1]
    exact hmono (by norm_num : (1 : ℝ) ∈ Ici 1) h1u h1u
  · have hanti : AntitoneOn φ (Ioc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun x hx ↦ (hφ' x hx.1).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioc] at hx
          exact (hφ' x hx.1).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioc] at hx
          rw [(hφ' x hx.1).deriv, ← hφ'1]
          exact hφ'_mono hx.1 (by norm_num) hx.2.le)
    rw [← hφ1]
    exact hanti ⟨hu, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1

theorem klIntegrand_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ klIntegrand u := by
  rw [klIntegrand]
  split_ifs with h0
  · norm_num
  · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    have h := three_sq_sub_one_le_kl_aux u hpos
    have h24 : 0 < 2 * u + 4 := by linarith
    have hsq : 0 ≤ 3 * (u - 1) ^ 2 := by positivity
    nlinarith

theorem three_sq_sub_one_le_kl {u : ℝ} (hu : 0 ≤ u) :
    3 * (u - 1) ^ 2 ≤ (2 * u + 4) * klIntegrand u := by
  rw [klIntegrand]
  split_ifs with h0
  · subst h0; norm_num
  · linarith [three_sq_sub_one_le_kl_aux u (lt_of_le_of_ne hu (Ne.symm h0))]

theorem abs_integral_mul_sub_integral_le_pinsker {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {u f : α → ℝ}
    (hu_nn : ∀ a, 0 ≤ u a) (hu_int : Integrable u ν) (hu_one : ∫ a, u a ∂ν = 1)
    (hkl_int : Integrable (fun a ↦ klIntegrand (u a)) ν)
    (hf_meas : AEStronglyMeasurable f ν) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ a, |f a| ≤ M) :
    |(∫ a, f a * u a ∂ν) - (∫ a, f a ∂ν)| ≤
      M * Real.sqrt (2 * ∫ a, klIntegrand (u a) ∂ν) := by
  have hf_int : Integrable f ν :=
    Integrable.of_bound hf_meas M (ae_of_all _ fun a ↦ by simpa [Real.norm_eq_abs] using hf_bd a)
  have hfu_int : Integrable (fun a ↦ f a * u a) ν := by
    refine (hu_int.const_mul M).mono (hf_meas.mul hu_int.aestronglyMeasurable)
      (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (mul_nonneg hM (hu_nn a)),
      abs_of_nonneg (hu_nn a)]
    exact mul_le_mul_of_nonneg_right (hf_bd a) (hu_nn a)
  have hsub_int : Integrable (fun a ↦ |u a - 1|) ν :=
    (hu_int.sub (integrable_const 1)).abs
  have hmain : |∫ a, f a * u a ∂ν - ∫ a, f a ∂ν| ≤ M * ∫ a, |u a - 1| ∂ν := by
    rw [← integral_sub hfu_int hf_int]
    calc |∫ a, (f a * u a - f a) ∂ν|
        ≤ ∫ a, |f a * u a - f a| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ a, M * |u a - 1| ∂ν := by
          refine integral_mono (hfu_int.sub hf_int).abs (hsub_int.const_mul M) fun a ↦ ?_
          rw [show f a * u a - f a = f a * (u a - 1) by ring, abs_mul]
          exact mul_le_mul_of_nonneg_right (hf_bd a) (abs_nonneg _)
      _ = M * ∫ a, |u a - 1| ∂ν := integral_const_mul _ _
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hM)
  let A : α → ℝ := fun a ↦ Real.sqrt ((2 * u a + 4) / 3)
  let B : α → ℝ := fun a ↦ |u a - 1| / Real.sqrt ((2 * u a + 4) / 3)
  have hden_pos : ∀ a, 0 < (2 * u a + 4) / 3 := fun a ↦ by linarith [hu_nn a]
  have hA_sq : ∀ a, A a ^ 2 = (2 * u a + 4) / 3 := fun a ↦ Real.sq_sqrt (hden_pos a).le
  have hB_sq : ∀ a, B a ^ 2 ≤ klIntegrand (u a) := fun a ↦ by
    dsimp only [B]
    rw [div_pow, sq_abs, Real.sq_sqrt (hden_pos a).le]
    have hkl := three_sq_sub_one_le_kl (hu_nn a)
    have h24 : 0 < 2 * u a + 4 := by linarith [hu_nn a]
    rw [div_le_iff₀ (hden_pos a)]
    linarith
  have hAB : ∀ a, A a * B a = |u a - 1| := fun a ↦ by
    dsimp only [A, B]
    have hsq_pos : 0 < Real.sqrt ((2 * u a + 4) / 3) := Real.sqrt_pos.mpr (hden_pos a)
    exact mul_div_cancel₀ _ hsq_pos.ne'
  have hA_sq_int : Integrable (fun a ↦ A a ^ 2) ν := by
    have heq : (fun a ↦ A a ^ 2) = fun a ↦ (2 / 3 : ℝ) * u a + 4 / 3 := by
      funext a; rw [hA_sq a]; ring
    rw [heq]
    exact (hu_int.const_mul _).add (integrable_const _)
  have hB_sq_int : Integrable (fun a ↦ B a ^ 2) ν := by
    have hB_meas : AEStronglyMeasurable (fun a ↦ B a ^ 2) ν := by
      let g : ℝ → ℝ := fun x ↦ (|x - 1| / Real.sqrt ((2 * max x 0 + 4) / 3)) ^ 2
      have hg_cont : Continuous g := by
        refine (Continuous.div (continuous_abs.comp (continuous_id.sub continuous_const))
          (Real.continuous_sqrt.comp
            (((continuous_const.mul (continuous_id.max continuous_const)).add
              continuous_const).div_const 3)) fun x ↦ ?_).pow 2
        have hpos : 0 < (2 * max x 0 + 4) / 3 := by linarith [le_max_right x 0]
        exact (Real.sqrt_pos.mpr hpos).ne'
      have heq : (fun a ↦ g (u a)) = fun a ↦ B a ^ 2 := by
        funext a; simp only [g, B, max_eq_left (hu_nn a)]
      rw [← heq]
      exact hg_cont.comp_aestronglyMeasurable hu_int.aestronglyMeasurable
    refine hkl_int.mono hB_meas (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (klIntegrand_nonneg (hu_nn a))]
    exact hB_sq a
  have hIA : ∫ a, A a ^ 2 ∂ν = 2 := by
    have heq : (fun a ↦ A a ^ 2) = fun a ↦ (2 / 3 : ℝ) * u a + (4 / 3 : ℝ) := by
      funext a; rw [hA_sq a]; ring
    rw [heq, integral_add (hu_int.const_mul _) (integrable_const _), integral_const_mul,
      hu_one, integral_const, probReal_univ, one_smul]
    norm_num
  have hIB : ∫ a, B a ^ 2 ∂ν ≤ ∫ a, klIntegrand (u a) ∂ν :=
    integral_mono hB_sq_int hkl_int hB_sq
  let t : ℝ := (∫ a, |u a - 1| ∂ν) / 2
  have hquad_nn : 0 ≤ ∫ a, (t * A a - B a) ^ 2 ∂ν :=
    integral_nonneg fun a ↦ sq_nonneg _
  have hquad_eq : ∫ a, (t * A a - B a) ^ 2 ∂ν =
      t ^ 2 * 2 - 2 * t * ∫ a, |u a - 1| ∂ν + ∫ a, B a ^ 2 ∂ν := by
    have hexp : ∀ a, (t * A a - B a) ^ 2 =
        (t ^ 2 * A a ^ 2 - 2 * t * |u a - 1|) + B a ^ 2 := fun a ↦ by
      rw [← hAB a]; ring
    simp_rw [hexp]
    calc ∫ a, (t ^ 2 * A a ^ 2 - 2 * t * |u a - 1| + B a ^ 2) ∂ν
        = (∫ a, (t ^ 2 * A a ^ 2 - 2 * t * |u a - 1|) ∂ν) + ∫ a, B a ^ 2 ∂ν :=
          integral_add ((hA_sq_int.const_mul (t ^ 2)).sub (hsub_int.const_mul (2 * t)))
            hB_sq_int
      _ = ((∫ a, t ^ 2 * A a ^ 2 ∂ν) - ∫ a, 2 * t * |u a - 1| ∂ν) +
            ∫ a, B a ^ 2 ∂ν := by
          rw [integral_sub (hA_sq_int.const_mul (t ^ 2)) (hsub_int.const_mul (2 * t))]
      _ = t ^ 2 * 2 - 2 * t * ∫ a, |u a - 1| ∂ν + ∫ a, B a ^ 2 ∂ν := by
          rw [integral_const_mul, integral_const_mul, hIA]
  have hsq_le : (∫ a, |u a - 1| ∂ν) ^ 2 ≤ 2 * ∫ a, klIntegrand (u a) ∂ν := by
    have h1 : (∫ a, |u a - 1| ∂ν) ^ 2 / 2 ≤ ∫ a, B a ^ 2 ∂ν := by
      dsimp only [t] at hquad_eq
      linarith
    linarith
  exact Real.le_sqrt_of_sq_le hsq_le

end PinskerInequality

end ProbabilityTheory

end
