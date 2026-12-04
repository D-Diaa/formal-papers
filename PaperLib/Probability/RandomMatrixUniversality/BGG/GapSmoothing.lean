module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.GapCount
public import PaperLib.Probability.RandomMatrixUniversality.BGG.GapFunctional
public import PaperLib.Probability.RandomMatrixUniversality.BGG.SpectralCounting

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Deterministic Eigenvalue Smoothing Error for Bulk Gap Observables

Proves the global spacing lower bound `abs_semicircleClassicalLocation_sub_ge`, the exact
Poisson counting error `abs_smoothedCount_sub_counting_le`, and the deterministic rigidity-to-
smoothing error estimate `exists_deterministic_smoothing_error`.
-/

public section
noncomputable section

open Complex Finset Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### 4. Deterministic eigenvalue-smoothing error from rigidity -/

section DeterministicSmoothingError

private lemma cdf_semicircleReal_sub_eq_integral {x y : ℝ} :
    cdf (semicircleReal 0 1) y - cdf (semicircleReal 0 1) x =
      ∫ t in x..y, stdSemicircleDensity t := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_cdf_semicircleReal_zero_one t) ?_).symm
  have hcont : Continuous stdSemicircleDensity := by
    have heq : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
      funext stdSemicircleDensity_def
    rw [heq]; fun_prop
  exact hcont.intervalIntegrable x y

private lemma cdf_semicircleClassicalLocation (N : ℕ) (k : Fin N) :
    cdf (semicircleReal 0 1) (semicircleClassicalLocation N k) =
      (((N : ℝ) - k.val) - 1 / 2) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos k)
  rw [semicircleClassicalLocation_def]
  have hk_le : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  exact cdf_semicircleQuantile ⟨div_pos (by linarith) hN_pos,
    (div_lt_one hN_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k.val])⟩

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume a b) :
    ∫ u in a..b, ∑ k ∈ s, f k u = ∑ k ∈ s, ∫ u in a..b, f k u := by
  classical
  have hs_int : ∀ (t : Finset ι), (∀ x ∈ t, IntervalIntegrable (f x) volume a b) →
      IntervalIntegrable (fun u ↦ ∑ j ∈ t, f j u) volume a b := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp [intervalIntegrable_const]
    | insert j t hjt iht =>
        intro hft
        simpa only [Finset.sum_insert hjt] using
          (hft j (Finset.mem_insert_self j t)).add
            (iht fun x hx ↦ hft x (Finset.mem_insert_of_mem hx))
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
          (hs_int s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, f k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
      have hsum : Integrable (fun x ↦ f k x + ∑ j ∈ s, f j x) μ :=
        ((hf k (Finset.mem_insert_self k s)).add
          (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr (.of_forall fun _ ↦ rfl)
      simpa only [Finset.sum_insert hks] using hsum

private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ x, (∑ k ∈ s, f k x) ∂μ = ∑ k ∈ s, ∫ x, f k x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      rw [integral_add (hf k (Finset.mem_insert_self k s))
          (integrable_sum_finset s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Lower bound on spacing between classical semicircle locations:
`Real.pi * |(a : ℝ) - (b : ℝ)| / N ≤ |γ_{N, a} - γ_{N, b}|` for all `a, b : Fin N`. -/
theorem abs_semicircleClassicalLocation_sub_ge {N : ℕ} (hN : 1 ≤ N) (a b : Fin N) :
    Real.pi * |(a.val : ℝ) - (b.val : ℝ)| / (N : ℝ) ≤
      |semicircleClassicalLocation N a - semicircleClassicalLocation N b| := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle_case : ∀ u v : Fin N, u ≤ v →
      Real.pi * ((v.val : ℝ) - (u.val : ℝ)) / (N : ℝ) ≤
        semicircleClassicalLocation N u - semicircleClassicalLocation N v := by
    intro u v huv
    set γu := semicircleClassicalLocation N u
    set γv := semicircleClassicalLocation N v
    have hγv_le : γv ≤ γu := (strictAnti_semicircleClassicalLocation N).antitone huv
    have hcdf_diff : cdf (semicircleReal 0 1) γu - cdf (semicircleReal 0 1) γv =
        ((v.val : ℝ) - (u.val : ℝ)) / (N : ℝ) := by
      rw [cdf_semicircleClassicalLocation, cdf_semicircleClassicalLocation]; ring
    have hcont : Continuous stdSemicircleDensity := by
      have heq : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
        funext stdSemicircleDensity_def
      rw [heq]; fun_prop
    have hint_diff : cdf (semicircleReal 0 1) γu - cdf (semicircleReal 0 1) γv =
        ∫ t in γv..γu, stdSemicircleDensity t := cdf_semicircleReal_sub_eq_integral
    have hdens_le (t : ℝ) : stdSemicircleDensity t ≤ (Real.pi)⁻¹ := by
      rw [stdSemicircleDensity_def]
      have hsq : Real.sqrt (4 - t ^ 2) ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
      calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2)
          ≤ (2 * Real.pi)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (Real.pi)⁻¹ := by field_simp [Real.pi_pos.ne']
    have hint_le : ∫ t in γv..γu, stdSemicircleDensity t ≤ (Real.pi)⁻¹ * (γu - γv) := by
      calc ∫ t in γv..γu, stdSemicircleDensity t
          ≤ ∫ _t in γv..γu, (Real.pi)⁻¹ :=
            intervalIntegral.integral_mono_on hγv_le (hcont.intervalIntegrable _ _)
              intervalIntegrable_const fun t _ ↦ hdens_le t
        _ = (Real.pi)⁻¹ * (γu - γv) := by simp [mul_comm]
    rw [← hint_diff, hcdf_diff] at hint_le
    rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul_of_nonneg_left hint_le Real.pi_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul hN_pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hN_pos.ne'] at hmul2
    linarith
  rcases le_total a b with hab | hba
  · have h1 := hle_case a b hab
    have h2 : (a.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hab
    rw [abs_sub_comm (a.val : ℝ) (b.val : ℝ), abs_of_nonneg (sub_nonneg.mpr h2),
      abs_of_nonneg (sub_nonneg.mpr ((strictAnti_semicircleClassicalLocation N).antitone hab))]
    exact h1
  · have h1 := hle_case b a hba
    have h2 : (b.val : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast hba
    rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ((strictAnti_semicircleClassicalLocation N).antitone hba))]
    exact h1

private lemma arctan_le_self_of_nn {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  have hd : ∀ x ∈ Icc (0 : ℝ) u,
      HasDerivAt (fun t ↦ Real.arctan t - t) (1 / (1 + x ^ 2) - 1) x :=
    fun x _ ↦ (Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)
  have hanti : AntitoneOn (fun t ↦ Real.arctan t - t) (Icc 0 u) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
      (Real.continuous_arctan.sub continuous_id).continuousOn
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hd x (interior_subset hx)).deriv]
        have : 1 / (1 + x ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]
        linarith
  have hle := hanti (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  simp only [Real.arctan_zero, sub_zero] at hle; linarith

private lemma pi_div_two_sub_arctan_div_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 < η) :
    (Real.pi / 2 - Real.arctan (u / η)) / Real.pi ≤ η / (u + η) := by
  by_cases h : u ≤ η
  · have h1 : (Real.pi / 2 - Real.arctan (u / η)) / Real.pi ≤ 1 / 2 := by
      have hnn : 0 ≤ Real.arctan (u / η) := Real.arctan_nonneg.mpr (div_nonneg hu hη.le)
      rw [div_le_iff₀ Real.pi_pos]; linarith
    have h2 : (1 / 2 : ℝ) ≤ η / (u + η) := by rw [le_div_iff₀ (by linarith)]; linarith
    exact h1.trans h2
  · push Not at h
    have hu_pos : 0 < u := lt_trans hη h
    have hinv : Real.pi / 2 - Real.arctan (u / η) = Real.arctan (η / u) := by
      have h1 := Real.arctan_inv_of_pos (div_pos hu_pos hη); rw [inv_div] at h1; exact h1.symm
    rw [hinv]
    have hle1 : Real.arctan (η / u) ≤ η / u := arctan_le_self_of_nn (div_nonneg hη.le hu_pos.le)
    have hle2 : (η / u) / Real.pi ≤ η / (u + η) := by
      rw [div_div, div_le_div_iff₀ (mul_pos hu_pos Real.pi_pos) (by linarith)]
      have h3 := Real.pi_gt_three
      have h1 : u + η ≤ 2 * u := by linarith
      have h2 : 2 * u ≤ u * Real.pi := by nlinarith
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hη.le
    exact (div_le_div_of_nonneg_right hle1 Real.pi_pos.le).trans hle2

/-- Exact Poisson counting error for `bggSmoothCnt A η u` against the discrete eigenvalue count
`#{k | λ_k ≤ u}` when all eigenvalues lie in `[-3, 3]`. -/
theorem abs_smoothedCount_sub_counting_le {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hspec : ∀ k : Fin N, |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)| ≤ 3)
    {η u : ℝ} (hη : 0 < η) (hu : -4 ≤ u) :
    |bggSmoothCnt A η u -
        ((Finset.univ.filter fun k : Fin N ↦
          hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) ≤ u).card : ℝ)| ≤
      (N : ℝ) * η / Real.pi +
        ∑ k : Fin N, η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set μA : Measure ℝ := (A.spectralMeasure hA : Measure ℝ)
  have htr_eq (x : ℝ) : (((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im =
      (N : ℝ) * (resolventTransform μA ((x : ℂ) + (η : ℂ) * I)).im := by
    have hz : RCLike.im ((x : ℂ) + (η : ℂ) * I) ≠ 0 := by simp [hη.ne']
    have hres := Matrix.resolventTransform_spectralMeasure A hA
      (hA.notMem_spectrum_of_im_ne_zero hz)
    rw [Fintype.card_fin] at hres
    have hmul : (N : ℂ) * resolventTransform μA ((x : ℂ) + (η : ℂ) * I) =
        ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace := by
      rw [hres, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    rw [← hmul, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
  have hsc_sum : bggSmoothCnt A η u =
      ∑ k : Fin N,
        (Real.arctan ((u - hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)) / η) -
          Real.arctan ((-4 - hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)) / η)) /
          Real.pi := by
    rw [bggSmoothCnt_def]
    simp_rw [htr_eq]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_resolventTransform_im_eq μA hu hη]
    have hspec_int (f : ℝ → ℝ) :
        ∫ t, f t ∂μA = (N : ℝ)⁻¹ * ∑ k : Fin N,
          f (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)) := by
      rw [Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀ A hA, smul_eq_mul]
      refine congrArg₂ (· * ·) (by rw [Fintype.card_fin]) ?_
      exact Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin N)).toEquiv _ _ fun k ↦ by
        simp
    rw [hspec_int, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hN_pos.ne', Real.pi_pos.ne']
  have hcnt_sum : ((Finset.univ.filter fun k : Fin N ↦
        hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) ≤ u).card : ℝ) =
      ∑ k : Fin N, (Iic u).indicator (1 : ℝ → ℝ)
        (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) ≤ u
    · simp [hk]
    · simp [hk]
  rw [hsc_sum, hcnt_sum, ← Finset.sum_sub_distrib]
  have hterm (k : Fin N) :
      |(Real.arctan ((u - hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)) / η) -
          Real.arctan ((-4 - hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)) / η)) /
          Real.pi -
        (Iic u).indicator (1 : ℝ → ℝ)
          (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm))| ≤
      η / Real.pi + η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η) := by
    set t := hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)
    have ht3 : -3 ≤ t := (abs_le.mp (hspec k)).1
    have hpart1 : |(Real.arctan ((u - t) / η) - Real.arctan ((-4 - t) / η)) / Real.pi -
        (Real.arctan ((u - t) / η) + Real.pi / 2) / Real.pi| ≤ η / Real.pi := by
      have hpos : 0 < t + 4 := by linarith
      have hneg : Real.arctan ((-4 - t) / η) = -Real.arctan ((t + 4) / η) := by
        rw [show (-4 - t) / η = -((t + 4) / η) by ring, Real.arctan_neg]
      have heq : (Real.arctan ((u - t) / η) - Real.arctan ((-4 - t) / η)) / Real.pi -
          (Real.arctan ((u - t) / η) + Real.pi / 2) / Real.pi =
          -((Real.pi / 2 - Real.arctan ((t + 4) / η)) / Real.pi) := by rw [hneg]; ring
      rw [heq, abs_neg]
      have hinv : Real.pi / 2 - Real.arctan ((t + 4) / η) = Real.arctan (η / (t + 4)) := by
        have h1 := Real.arctan_inv_of_pos (div_pos hpos hη); rw [inv_div] at h1; exact h1.symm
      rw [hinv,
        abs_of_nonneg (div_nonneg (Real.arctan_nonneg.mpr (by positivity)) Real.pi_pos.le)]
      exact div_le_div_of_nonneg_right
        ((arctan_le_self_of_nn (by positivity)).trans (div_le_self hη.le (by linarith)))
        Real.pi_pos.le
    have hpart2 : |(Real.arctan ((u - t) / η) + Real.pi / 2) / Real.pi -
        (Iic u).indicator (1 : ℝ → ℝ) t| ≤ η / (|t - u| + η) := by
      by_cases ht : t ≤ u
      · rw [Set.indicator_of_mem ht, Pi.one_apply]
        have heq : (Real.arctan ((u - t) / η) + Real.pi / 2) / Real.pi - 1 =
            -((Real.pi / 2 - Real.arctan ((u - t) / η)) / Real.pi) := by
          field_simp [Real.pi_pos.ne']; ring
        rw [heq, abs_neg, abs_of_nonneg (div_nonneg
          (by linarith [Real.arctan_lt_pi_div_two ((u - t) / η)]) Real.pi_pos.le),
          show |t - u| = u - t by rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
        exact pi_div_two_sub_arctan_div_le (by linarith) hη
      · push Not at ht
        rw [Set.indicator_of_notMem (not_le.mpr ht), sub_zero]
        have hneg : Real.arctan ((u - t) / η) = -Real.arctan ((t - u) / η) := by
          rw [show (u - t) / η = -((t - u) / η) by ring, Real.arctan_neg]
        rw [hneg, show (-Real.arctan ((t - u) / η) + Real.pi / 2) / Real.pi =
            (Real.pi / 2 - Real.arctan ((t - u) / η)) / Real.pi by ring,
          abs_of_nonneg (div_nonneg (by linarith [Real.arctan_lt_pi_div_two ((t - u) / η)])
            Real.pi_pos.le), abs_of_pos (by linarith)]
        exact pi_div_two_sub_arctan_div_le (by linarith) hη
    calc |(Real.arctan ((u - t) / η) - Real.arctan ((-4 - t) / η)) / Real.pi -
            (Iic u).indicator (1 : ℝ → ℝ) t|
        = |((Real.arctan ((u - t) / η) - Real.arctan ((-4 - t) / η)) / Real.pi -
              (Real.arctan ((u - t) / η) + Real.pi / 2) / Real.pi) +
            ((Real.arctan ((u - t) / η) + Real.pi / 2) / Real.pi -
              (Iic u).indicator (1 : ℝ → ℝ) t)| := by ring_nf
      _ ≤ η / Real.pi + η / (|t - u| + η) :=
          (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
  calc |∑ k : Fin N, _|
      ≤ ∑ k : Fin N, _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin N, (η / Real.pi +
          η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (N : ℝ) * η / Real.pi +
          ∑ k : Fin N, η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        refine congrArg (· + _) ?_
        rw [Fintype.card_fin, mul_div_assoc]

private lemma intervalIntegral_eta_div_abs_le {η a b c : ℝ} (hη : 0 < η) (hab : a ≤ b) :
    ∫ u in a..b, η / (|c - u| + η) ≤ 2 * η * Real.log (1 + (b - a) / η) := by
  have hcont (x : ℝ) : Continuous (fun u : ℝ ↦ η / (|x - u| + η)) :=
    continuous_const.div (((continuous_const.sub continuous_id).abs).add continuous_const)
      fun u ↦ (add_pos_of_nonneg_of_pos (abs_nonneg _) hη).ne'
  have hone_side (d : ℝ) (hd : 0 ≤ d) :
      ∫ v in (0 : ℝ)..d, η / (v + η) = η * Real.log (1 + d / η) := by
    have hderiv : ∀ v ∈ uIcc (0 : ℝ) d,
        HasDerivAt (fun s : ℝ ↦ η * Real.log (s + η)) (η / (v + η)) v := fun v hv ↦ by
      rw [uIcc_of_le hd] at hv
      have hpos : 0 < v + η := by linarith [hv.1]
      have h1 := ((hasDerivAt_id v).add_const η).log hpos.ne'
      exact (h1.const_mul η).congr_deriv (by simp only [id_eq]; ring)
    have hcont' : ContinuousOn (fun v : ℝ ↦ η / (v + η)) (uIcc 0 d) := by
      rw [uIcc_of_le hd]
      exact continuousOn_const.div (continuousOn_id.add continuousOn_const)
        fun v hv ↦ (by linarith [hv.1] : v + η ≠ 0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont'.intervalIntegrable,
      zero_add, ← mul_sub, ← Real.log_div (by positivity) hη.ne',
      show (d + η) / η = 1 + d / η by field_simp [hη.ne']; ring]
  have hsplit_le (c : ℝ) (hc1 : a ≤ c) (hc2 : c ≤ b) :
      ∫ u in a..b, η / (|c - u| + η) ≤ 2 * η * Real.log (1 + (b - a) / η) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hcont c).intervalIntegrable a c)
      ((hcont c).intervalIntegrable c b)]
    have hL : ∫ u in a..c, η / (|c - u| + η) = η * Real.log (1 + (c - a) / η) := by
      have hcongr : ∫ u in a..c, η / (|c - u| + η) = ∫ u in a..c, η / (c - u + η) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le hc1] at hu; rw [abs_of_nonneg (by linarith [hu.2])]
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun v ↦ η / (v + η)) c (a := a) (b := c)
      rw [hsub, sub_self]; exact hone_side (c - a) (by linarith)
    have hR : ∫ u in c..b, η / (|c - u| + η) = η * Real.log (1 + (b - c) / η) := by
      have hcongr : ∫ u in c..b, η / (|c - u| + η) = ∫ u in c..b, η / (u - c + η) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le hc2] at hu
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.1])]
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun v ↦ η / (v + η)) c (a := c) (b := b)
      rw [hsub, sub_self]; exact hone_side (b - c) (by linarith)
    rw [hL, hR]
    have hlog1 : Real.log (1 + (c - a) / η) ≤ Real.log (1 + (b - a) / η) :=
      Real.log_le_log (by positivity) (by gcongr)
    have hlog2 : Real.log (1 + (b - c) / η) ≤ Real.log (1 + (b - a) / η) :=
      Real.log_le_log (by positivity) (by gcongr)
    nlinarith
  by_cases h1 : c < a
  · have hmono : ∫ u in a..b, η / (|c - u| + η) ≤ ∫ u in a..b, η / (|a - u| + η) :=
      intervalIntegral.integral_mono_on hab ((hcont c).intervalIntegrable _ _)
        ((hcont a).intervalIntegrable _ _) fun u hu ↦ by
        refine div_le_div_of_nonneg_left hη.le (by positivity) ?_
        rw [abs_sub_comm a u, abs_of_nonneg (by linarith [hu.1]),
          abs_sub_comm c u, abs_of_nonneg (by linarith [hu.1])]
        linarith
    exact hmono.trans (hsplit_le a le_rfl hab)
  · by_cases h2 : b < c
    · have hmono : ∫ u in a..b, η / (|c - u| + η) ≤ ∫ u in a..b, η / (|b - u| + η) :=
        intervalIntegral.integral_mono_on hab ((hcont c).intervalIntegrable _ _)
          ((hcont b).intervalIntegrable _ _) fun u hu ↦ by
          refine div_le_div_of_nonneg_left hη.le (by positivity) ?_
          rw [abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg (by linarith [hu.2])]
          linarith
      exact hmono.trans (hsplit_le b hab le_rfl)
    · exact hsplit_le c (not_lt.mp h1) (not_lt.mp h2)

private lemma abs_fin_prod_sub_fin_prod_le :
    ∀ {d : ℕ} (f₁ f₂ : Fin d → ℝ),
      (∀ r, f₁ r ∈ Icc (0 : ℝ) 1) → (∀ r, f₂ r ∈ Icc (0 : ℝ) 1) →
      |∏ r : Fin d, f₁ r - ∏ r : Fin d, f₂ r| ≤ ∑ r : Fin d, |f₁ r - f₂ r|
  | 0, _, _, _, _ => by simp
  | d + 1, f₁, f₂, hf₁, hf₂ => by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      set p₁ := ∏ r : Fin d, f₁ r.castSucc
      set p₂ := ∏ r : Fin d, f₂ r.castSucc
      set x₁ := f₁ (Fin.last d)
      set x₂ := f₂ (Fin.last d)
      have hp₂_nn : 0 ≤ p₂ := Finset.prod_nonneg fun r _ ↦ (hf₂ r.castSucc).1
      have hp₂_le1 : p₂ ≤ 1 :=
        (Finset.prod_le_prod₀ (fun r _ ↦ (hf₂ r.castSucc).1)
          fun r _ ↦ (hf₂ r.castSucc).2).trans_eq Finset.prod_const_one
      have hx₁_nn : 0 ≤ x₁ := (hf₁ (Fin.last d)).1
      have hx₁_le1 : x₁ ≤ 1 := (hf₁ (Fin.last d)).2
      have hih := abs_fin_prod_sub_fin_prod_le (fun r : Fin d ↦ f₁ r.castSucc)
        (fun r : Fin d ↦ f₂ r.castSucc) (fun r ↦ hf₁ r.castSucc) (fun r ↦ hf₂ r.castSucc)
      calc |p₁ * x₁ - p₂ * x₂|
          = |(p₁ - p₂) * x₁ + p₂ * (x₁ - x₂)| := by ring_nf
        _ ≤ |(p₁ - p₂) * x₁| + |p₂ * (x₁ - x₂)| := abs_add_le _ _
        _ = |p₁ - p₂| * x₁ + p₂ * |x₁ - x₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hx₁_nn, abs_of_nonneg hp₂_nn]
        _ ≤ |p₁ - p₂| * 1 + 1 * |x₁ - x₂| := by
            gcongr
        _ = |p₁ - p₂| + |x₁ - x₂| := by ring
        _ ≤ (∑ r : Fin d, |f₁ r.castSucc - f₂ r.castSucc|) + |x₁ - x₂| := by linarith

private lemma sum_inv_Icc_le :
    ∀ (N : ℕ), 1 ≤ N → ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ)
  | 0, hN => by omega
  | 1, _ => by simp
  | n + 2, _ => by
      have hih := sum_inv_Icc_le (n + 1) (Nat.succ_pos n)
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2)]
      have hstep : ((n + 2 : ℕ) : ℝ)⁻¹ ≤
          Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hpos2 : (0 : ℝ) < (n + 2 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
        have hdiff : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = -((n + 2 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
        linarith
      linarith

private lemma sum_inv_abs_sub_le {N : ℕ} (hN : 1 ≤ N) (a : Fin N) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k ≠ a), (|(k.val : ℝ) - (a.val : ℝ)|)⁻¹ ≤
      2 * (1 + Real.log (N : ℝ)) := by
  set S₁ := Finset.univ.filter (fun k : Fin N ↦ k.val < a.val)
  set S₂ := Finset.univ.filter (fun k : Fin N ↦ a.val < k.val)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    omega
  have hunion : Finset.univ.filter (fun k : Fin N ↦ k ≠ a) = S₁ ∪ S₂ := by
    ext k
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff]
    omega
  rw [hunion, Finset.sum_union hdisj]
  have hS₁_le : ∑ k ∈ S₁, (|(k.val : ℝ) - (a.val : ℝ)|)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
    have heq : ∑ k ∈ S₁, (|(k.val : ℝ) - (a.val : ℝ)|)⁻¹ =
        ∑ d ∈ S₁.image (fun k : Fin N ↦ a.val - k.val), (d : ℝ)⁻¹ := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k.val < a.val := (Finset.mem_filter.mp hk).2
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (by exact_mod_cast hlt)),
          Nat.cast_sub hlt.le]
      · intro k₁ hk₁ k₂ hk₂ h
        dsimp only at h
        have h1 : k₁.val < a.val := (Finset.mem_filter.mp hk₁).2
        have h2 : k₂.val < a.val := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
    rw [heq]
    have hsub : S₁.image (fun k : Fin N ↦ a.val - k.val) ⊆ Finset.Icc 1 N := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      have hlt : k.val < a.val := (Finset.mem_filter.mp hk).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_inv_Icc_le N hN)
  have hS₂_le : ∑ k ∈ S₂, (|(k.val : ℝ) - (a.val : ℝ)|)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
    have heq : ∑ k ∈ S₂, (|(k.val : ℝ) - (a.val : ℝ)|)⁻¹ =
        ∑ d ∈ S₂.image (fun k : Fin N ↦ k.val - a.val), (d : ℝ)⁻¹ := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : a.val < k.val := (Finset.mem_filter.mp hk).2
        rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hlt)), Nat.cast_sub hlt.le]
      · intro k₁ hk₁ k₂ hk₂ h
        dsimp only at h
        have h1 : a.val < k₁.val := (Finset.mem_filter.mp hk₁).2
        have h2 : a.val < k₂.val := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
    rw [heq]
    have hsub : S₂.image (fun k : Fin N ↦ k.val - a.val) ⊆ Finset.Icc 1 N := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      have hlt : a.val < k.val := (Finset.mem_filter.mp hk).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_inv_Icc_le N hN)
  linarith

private lemma stdSemicircleDensity_bulk_bounds {N : ℕ} (hN : 1 ≤ N) {κ' : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (i : Fin N)
    (hmin_ge : κ' * (N : ℝ) ≤ (min (i.rev.val + 1) (N - i.rev.val) : ℕ)) :
    (2 * Real.pi)⁻¹ * Real.sqrt (κ' / 4) ≤
      stdSemicircleDensity (semicircleClassicalLocation N i.rev) ∧
      stdSemicircleDensity (semicircleClassicalLocation N i.rev) ≤ 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set γ := semicircleClassicalLocation N i.rev
  have hγ_mem : γ ∈ Ioo (-2 : ℝ) 2 := semicircleClassicalLocation_mem_Ioo N i.rev
  have hcont : Continuous stdSemicircleDensity := by
    have heq : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
      funext stdSemicircleDensity_def
    rw [heq]; fun_prop
  have hdens (t : ℝ) : stdSemicircleDensity t ≤ (Real.pi)⁻¹ := by
    rw [stdSemicircleDensity_def]
    have hsq' : Real.sqrt (4 - t ^ 2) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2)
        ≤ (2 * Real.pi)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsq' (by positivity)
      _ = (Real.pi)⁻¹ := by field_simp [Real.pi_pos.ne']
  constructor
  · have h4sub : κ' / 4 ≤ 4 - γ ^ 2 := by
      have hpos_m : 0 < (min (i.rev.val + 1) (N - i.rev.val) : ℕ) := by
        have : (0 : ℝ) < (min (i.rev.val + 1) (N - i.rev.val) : ℕ) :=
          lt_of_lt_of_le (mul_pos hκ'.1 hN_pos) hmin_ge
        exact_mod_cast this
      have htail : (((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) - 1 / 2) / (N : ℝ) ≤
          (Real.pi)⁻¹ * (2 - |γ|) := by
        rcases le_total 0 γ with hγ0 | hγ0
        · rw [abs_of_nonneg hγ0]
          have hcdf : 1 - cdf (semicircleReal 0 1) γ = ∫ t in γ..2, stdSemicircleDensity t := by
            have hsub := cdf_semicircleReal_sub_eq_integral (x := γ) (y := 2)
            have h2 : cdf (semicircleReal 0 1) 2 = 1 := by
              have hneg := cdf_semicircleReal_zero_one_neg 2
              rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl] at hneg
              linarith
            linarith
          have hdef : 1 - cdf (semicircleReal 0 1) γ = ((i.rev.val : ℝ) + 1 / 2) / (N : ℝ) := by
            rw [cdf_semicircleClassicalLocation]; field_simp [hN_pos.ne']; ring
          have hle_int : ∫ t in γ..2, stdSemicircleDensity t ≤ (Real.pi)⁻¹ * (2 - γ) := by
            calc ∫ t in γ..2, stdSemicircleDensity t
                ≤ ∫ _t in γ..2, (Real.pi)⁻¹ :=
                  intervalIntegral.integral_mono_on hγ_mem.2.le (hcont.intervalIntegrable _ _)
                    intervalIntegrable_const fun t _ ↦ hdens t
              _ = (Real.pi)⁻¹ * (2 - γ) := by simp [mul_comm]
          have hmin_le : ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) - 1 / 2 ≤
              (i.rev.val : ℝ) + 1 / 2 := by
            have hcast :
                ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) ≤ (i.rev.val : ℝ) + 1 := by
              exact_mod_cast min_le_left (i.rev.val + 1) (N - i.rev.val)
            linarith
          calc (((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) - 1 / 2) / (N : ℝ)
              ≤ ((i.rev.val : ℝ) + 1 / 2) / (N : ℝ) :=
                div_le_div_of_nonneg_right hmin_le hN_pos.le
            _ = ∫ t in γ..2, stdSemicircleDensity t := by rw [← hdef, hcdf]
            _ ≤ (Real.pi)⁻¹ * (2 - γ) := hle_int
        · rw [abs_of_nonpos hγ0]
          have hcdf : cdf (semicircleReal 0 1) γ = ∫ t in (-2 : ℝ)..γ, stdSemicircleDensity t := by
            have hsub := cdf_semicircleReal_sub_eq_integral (x := -2) (y := γ)
            rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl, sub_zero] at hsub
            exact hsub
          have hdef : cdf (semicircleReal 0 1) γ =
              (((N - i.rev.val : ℕ) : ℝ) - 1 / 2) / (N : ℝ) := by
            rw [cdf_semicircleClassicalLocation, Nat.cast_sub i.rev.isLt.le]
          have hle_int : ∫ t in (-2 : ℝ)..γ, stdSemicircleDensity t ≤ (Real.pi)⁻¹ * (γ - -2) := by
            calc ∫ t in (-2 : ℝ)..γ, stdSemicircleDensity t
                ≤ ∫ _t in (-2 : ℝ)..γ, (Real.pi)⁻¹ :=
                  intervalIntegral.integral_mono_on hγ_mem.1.le (hcont.intervalIntegrable _ _)
                    intervalIntegrable_const fun t _ ↦ hdens t
              _ = (Real.pi)⁻¹ * (γ - -2) := by simp [mul_comm]
          have hmin_le :
              ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) ≤ (N - i.rev.val : ℕ) := by
            exact_mod_cast min_le_right (i.rev.val + 1) (N - i.rev.val)
          calc (((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) - 1 / 2) / (N : ℝ)
              ≤ (((N - i.rev.val : ℕ) : ℝ) - 1 / 2) / (N : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) hN_pos.le
            _ = ∫ t in (-2 : ℝ)..γ, stdSemicircleDensity t := by rw [← hdef, hcdf]
            _ ≤ (Real.pi)⁻¹ * (2 - -γ) := by linarith
      have h12 : (1 / 2 : ℝ) ≤ (min (i.rev.val + 1) (N - i.rev.val) : ℕ) / 2 := by
        have : (1 : ℝ) ≤ (min (i.rev.val + 1) (N - i.rev.val) : ℕ) := by exact_mod_cast hpos_m
        linarith
      have hpi1 : (Real.pi)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_iff_one_le_mul₀ Real.pi_pos]; linarith [Real.pi_gt_three]
      have hstep : ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) / (2 * (N : ℝ)) ≤
          (1 / 2 : ℝ) * (2 - |γ|) := by
        calc ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) / (2 * (N : ℝ))
            ≤ (((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) - 1 / 2) / (N : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
          _ ≤ (Real.pi)⁻¹ * (2 - |γ|) := htail
          _ ≤ (1 / 2 : ℝ) * (2 - |γ|) :=
              mul_le_mul_of_nonneg_right hpi1 (by linarith [abs_lt.mpr hγ_mem])
      have hle_m : ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) / (N : ℝ) ≤ 2 - |γ| := by
        have hmul := mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 2)
        have hlhs : 2 * (((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) / (2 * (N : ℝ))) =
            ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) / (N : ℝ) := by
          field_simp [hN_pos.ne']
        linarith
      have hκ4 : κ' / 4 ≤ 2 - |γ| := by
        calc κ' / 4 = κ' * (N : ℝ) / (4 * (N : ℝ)) := by field_simp [hN_pos.ne']
          _ ≤ ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) / (4 * (N : ℝ)) :=
              div_le_div_of_nonneg_right hmin_ge (by positivity)
          _ ≤ ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) / (N : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
          _ ≤ 2 - |γ| := hle_m
      have h2plus : 2 ≤ 2 + |γ| := by linarith [abs_nonneg γ]
      have hfac : 4 - γ ^ 2 = (2 - |γ|) * (2 + |γ|) := by rw [← sq_abs γ]; ring
      rw [hfac]; nlinarith [hκ'.1]
    rw [stdSemicircleDensity_def]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4sub) (by positivity)
  · have hpi : (Real.pi)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; linarith [Real.pi_gt_three]
    exact (hdens γ).trans hpi

private lemma intervalIntegral_poisson_sum_le {N : ℕ} (hN4 : 4 ≤ N) {κ' τ δ_G : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100)
    (_hδG_pos : 0 < δ_G) (hδG_le : δ_G ≤ 1 / 4)
    (i : Fin N) (hmin_ge_i : κ' * (N : ℝ) ≤ (min (i.rev.val + 1) (N - i.rev.val) : ℕ))
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hrig : ∀ k : Fin N,
      |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k| ≤
        40 * (N : ℝ) ^ (4 * τ) *
          ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
          (N : ℝ) ^ (-(2 / 3 : ℝ)))
    (hNL0_ge1 : 1 ≤ (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 5 * τ))
    (h320 : 320 / (Real.pi * κ') ≤ (N : ℝ) ^ (2 / 3 - 4 * τ))
    (hrig_bulk : ∀ k : Fin N,
      (κ' / 2) * (N : ℝ) ≤ (min (k.val + 1) (N - k.val) : ℕ) →
      |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k| ≤
        (N : ℝ) ^ (-(1 : ℝ) + 5 * τ)) :
    let γ := semicircleClassicalLocation N i.rev
    let L₀ := (N : ℝ) ^ (-(1 : ℝ) + 5 * τ)
    let η := (N : ℝ) ^ (-(1 : ℝ) - δ_G)
    ∑ k : Fin N, ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
        η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η) ≤
      84 * ((N : ℝ) * L₀ * η) * (1 + Real.log (N : ℝ)) := by
  intro γ L₀ η
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL₀_pos : 0 < L₀ := Real.rpow_pos_of_pos hN_pos _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hcont_k (k : Fin N) : Continuous (fun u : ℝ ↦
      η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)) :=
    continuous_const.div (((continuous_const.sub continuous_id).abs).add continuous_const)
      fun u ↦ (add_pos_of_nonneg_of_pos (abs_nonneg _) hη_pos).ne'
  set S_near := Finset.univ.filter (fun k : Fin N ↦
    |semicircleClassicalLocation N k - γ| ≤ 12 * L₀)
  set S_far := Finset.univ.filter (fun k : Fin N ↦
    ¬|semicircleClassicalLocation N k - γ| ≤ 12 * L₀)
  have hsplit_k :
      ∑ k : Fin N, ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
          η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η) =
        (∑ k ∈ S_near, ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
          η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)) +
        (∑ k ∈ S_far, ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
          η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hnear_bd :
      ∑ k ∈ S_near, ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
          η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η) ≤
        72 * ((N : ℝ) * L₀ * η) * Real.log (N : ℝ) := by
    have hterm_near (k : Fin N) :
        ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
            η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η) ≤
          8 * η * Real.log (N : ℝ) := by
      refine (intervalIntegral_eta_div_abs_le hη_pos (by linarith)).trans ?_
      have hlen : γ + 3 * L₀ - (γ - 3 * L₀) = 6 * L₀ := by ring
      rw [hlen]
      have hratio_le : L₀ / η ≤ (N : ℝ) := by
        have heq : L₀ / η = (N : ℝ) ^ (5 * τ + δ_G) := by
          dsimp only [L₀, η]; rw [← Real.rpow_sub hN_pos]; congr 1; ring
        rw [heq]
        exact (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith : 5 * τ + δ_G ≤ 1)).trans_eq
          (Real.rpow_one _)
      have harg_le : 1 + 6 * L₀ / η ≤ (N : ℝ) ^ (4 : ℕ) := by
        have hN4r : (4 : ℝ) ≤ N := by exact_mod_cast hN4
        have h6 : 1 + 6 * L₀ / η ≤ 7 * (N : ℝ) := by
          have : 6 * L₀ / η = 6 * (L₀ / η) := by ring
          linarith
        have hNpow : 7 * (N : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
          have hsq : (16 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
          have hcu : (64 : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
          nlinarith [show (N : ℝ) ^ (4 : ℕ) = (N : ℝ) ^ 3 * (N : ℝ) by ring]
        exact h6.trans hNpow
      have hlog_le : Real.log (1 + 6 * L₀ / η) ≤ 4 * Real.log (N : ℝ) := by
        have h := Real.log_le_log (by positivity) harg_le
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      nlinarith
    have hcard_near : (S_near.card : ℝ) ≤ 9 * ((N : ℝ) * L₀) := by
      set M_nat : ℕ := Nat.floor (4 * ((N : ℝ) * L₀))
      have hsub : S_near.image Fin.val ⊆ Finset.Icc (i.rev.val - M_nat) (i.rev.val + M_nat) := by
        intro d hd
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
        have hle_γ : |semicircleClassicalLocation N k - γ| ≤ 12 * L₀ :=
          (Finset.mem_filter.mp hk).2
        have hsp := abs_semicircleClassicalLocation_sub_ge hN1 k i.rev
        have hdist : |(k.val : ℝ) - (i.rev.val : ℝ)| ≤ 4 * ((N : ℝ) * L₀) := by
          have h1 : Real.pi * |(k.val : ℝ) - (i.rev.val : ℝ)| ≤ 12 * ((N : ℝ) * L₀) := by
            have h2 := hsp.trans hle_γ
            rw [div_le_iff₀ hN_pos] at h2; linarith
          nlinarith [Real.pi_gt_three, abs_nonneg ((k.val : ℝ) - (i.rev.val : ℝ))]
        have hdist_nat : (k.val : ℤ) - (i.rev.val : ℤ) ≤ M_nat ∧
            (i.rev.val : ℤ) - (k.val : ℤ) ≤ M_nat := by
          have habs := abs_le.mp hdist
          constructor
          · have hle_fl : (((k.val : ℤ) - (i.rev.val : ℤ) : ℤ) : ℝ) ≤ 4 * ((N : ℝ) * L₀) := by
              push_cast; linarith
            by_cases hnn : 0 ≤ (k.val : ℤ) - (i.rev.val : ℤ)
            · lift (k.val : ℤ) - (i.rev.val : ℤ) to ℕ using hnn with d hd
              rw [Int.cast_natCast] at hle_fl
              exact_mod_cast Nat.le_floor hle_fl
            · omega
          · have hle_fl : (((i.rev.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) ≤ 4 * ((N : ℝ) * L₀) := by
              push_cast; linarith
            by_cases hnn : 0 ≤ (i.rev.val : ℤ) - (k.val : ℤ)
            · lift (i.rev.val : ℤ) - (k.val : ℤ) to ℕ using hnn with d hd
              rw [Int.cast_natCast] at hle_fl
              exact_mod_cast Nat.le_floor hle_fl
            · omega
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard1 : S_near.card ≤ 2 * M_nat + 1 := by
        have h1 : S_near.card = (S_near.image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
        have h2 : (S_near.image Fin.val).card ≤
            (Finset.Icc (i.rev.val - M_nat) (i.rev.val + M_nat)).card := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h2; omega
      have hM_le : (M_nat : ℝ) ≤ 4 * ((N : ℝ) * L₀) := Nat.floor_le (by positivity)
      have hcard_r : (S_near.card : ℝ) ≤ 2 * (M_nat : ℝ) + 1 := by exact_mod_cast hcard1
      linarith
    calc ∑ k ∈ S_near, ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
            η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)
        ≤ ∑ _k ∈ S_near, 8 * η * Real.log (N : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ hterm_near k
      _ = (S_near.card : ℝ) * (8 * η * Real.log (N : ℝ)) := by simp
      _ ≤ (9 * ((N : ℝ) * L₀)) * (8 * η * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_near (by positivity)
      _ = 72 * ((N : ℝ) * L₀ * η) * Real.log (N : ℝ) := by ring
  have hfar_bd :
      ∑ k ∈ S_far, ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
          η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η) ≤
        12 * ((N : ℝ) * L₀ * η) * (1 + Real.log (N : ℝ)) := by
    have hfar_sub : S_far ⊆ Finset.univ.filter (fun k : Fin N ↦ k ≠ i.rev) := by
      intro k hk
      have hgt : 12 * L₀ < |semicircleClassicalLocation N k - γ| :=
        not_le.mp (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun hki ↦ ?_⟩
      subst hki; simp only [γ, sub_self, abs_zero] at hgt; linarith
    have hterm_far (k : Fin N) (hk : k ∈ S_far) :
        ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
            η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η) ≤
          6 * ((N : ℝ) * L₀ * η) * (|(k.val : ℝ) - (i.rev.val : ℝ)|)⁻¹ := by
      have hgt : 12 * L₀ < |semicircleClassicalLocation N k - γ| :=
        not_le.mp (Finset.mem_filter.mp hk).2
      have hkne : k ≠ i.rev := (Finset.mem_filter.mp (hfar_sub hk)).2
      have hdist_pos : 0 < |(k.val : ℝ) - (i.rev.val : ℝ)| :=
        abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hkne))
      have hrig_k : |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N k| ≤ |semicircleClassicalLocation N k - γ| / 4 := by
        by_cases hbk : (κ' / 2) * (N : ℝ) ≤ (min (k.val + 1) (N - k.val) : ℕ)
        · exact (hrig_bulk k hbk).trans (by linarith)
        · push Not at hbk
          have hidx_ge : (κ' / 2) * (N : ℝ) ≤ |(k.val : ℝ) - (i.rev.val : ℝ)| := by
            have hmin_le1 : ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) ≤
                (i.rev.val : ℝ) + 1 := by exact_mod_cast min_le_left _ _
            have hmin_le2 : ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) ≤
                (N : ℝ) - (i.rev.val : ℝ) := by
              have hcast : ((min (i.rev.val + 1) (N - i.rev.val) : ℕ) : ℝ) ≤
                  ((N - i.rev.val : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
              rwa [Nat.cast_sub i.rev.isLt.le] at hcast
            rcases le_total (k.val + 1) (N - k.val) with hmk | hmk
            · rw [min_eq_left hmk, Nat.cast_add, Nat.cast_one] at hbk
              have : (κ' / 2) * (N : ℝ) ≤ (i.rev.val : ℝ) - (k.val : ℝ) := by linarith
              exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)
            · rw [min_eq_right hmk, Nat.cast_sub k.isLt.le] at hbk
              have : (κ' / 2) * (N : ℝ) ≤ (k.val : ℝ) - (i.rev.val : ℝ) := by linarith
              exact this.trans (le_abs_self _)
          have hγ_gap : Real.pi * κ' / 2 ≤ |semicircleClassicalLocation N k - γ| := by
            have hsp := abs_semicircleClassicalLocation_sub_ge hN1 k i.rev
            calc Real.pi * κ' / 2 = Real.pi * ((κ' / 2) * (N : ℝ)) / (N : ℝ) := by
                  field_simp [hN_pos.ne']
              _ ≤ Real.pi * |(k.val : ℝ) - (i.rev.val : ℝ)| / (N : ℝ) := by gcongr
              _ ≤ |semicircleClassicalLocation N k - γ| := hsp
          have hmin_ge1 : (1 : ℝ) ≤ (min (k.val + 1) (N - k.val) : ℕ) := by
            have : 1 ≤ min (k.val + 1) (N - k.val) := le_min (Nat.succ_pos _) (by omega)
            exact_mod_cast this
          have hpow_le1 : ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hmin_ge1 (by norm_num)
          have hprod : (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) =
              ((N : ℝ) ^ (2 / 3 - 4 * τ))⁻¹ := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_neg hN_pos.le]; congr 1; ring
          have hinv_le : ((N : ℝ) ^ (2 / 3 - 4 * τ))⁻¹ ≤ (320 / (Real.pi * κ'))⁻¹ :=
            inv_anti₀ (div_pos (by norm_num) (mul_pos Real.pi_pos hκ'.1)) h320
          have hrig_edge : 40 * (N : ℝ) ^ (4 * τ) *
              ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
              (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ Real.pi * κ' / 8 := by
            calc 40 * (N : ℝ) ^ (4 * τ) *
                    ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
                    (N : ℝ) ^ (-(2 / 3 : ℝ))
                ≤ 40 * (N : ℝ) ^ (4 * τ) * 1 * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by gcongr
              _ = 40 * ((N : ℝ) ^ (2 / 3 - 4 * τ))⁻¹ := by rw [← hprod]; ring
              _ ≤ 40 * (320 / (Real.pi * κ'))⁻¹ :=
                  mul_le_mul_of_nonneg_left hinv_le (by norm_num)
              _ = Real.pi * κ' / 8 := by field_simp [Real.pi_pos.ne', hκ'.1.ne']; ring
          exact ((hrig k).trans hrig_edge).trans (by linarith)
      have hpt_far (u : ℝ) (hu : u ∈ Icc (γ - 3 * L₀) (γ + 3 * L₀)) :
          η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η) ≤
            (N : ℝ) * η * (|(k.val : ℝ) - (i.rev.val : ℝ)|)⁻¹ := by
        have hu_dist : |u - γ| ≤ 3 * L₀ := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have htri : |semicircleClassicalLocation N k - γ| ≤
            |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
              semicircleClassicalLocation N k| +
            |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + |u - γ| := by
          have h1 := abs_add_le
            (semicircleClassicalLocation N k - hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm))
            (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - γ)
          have h2 := abs_add_le
            (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u) (u - γ)
          rw [sub_add_sub_cancel] at h1 h2
          rw [abs_sub_comm (semicircleClassicalLocation N k)
            (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm))] at h1
          linarith
        have hdenom_ge : |(k.val : ℝ) - (i.rev.val : ℝ)| / (N : ℝ) ≤
            |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η := by
          have hsp := abs_semicircleClassicalLocation_sub_ge hN1 k i.rev
          have hpi2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
          have hhalf : |(k.val : ℝ) - (i.rev.val : ℝ)| / (N : ℝ) ≤
              |semicircleClassicalLocation N k - γ| / 2 := by
            have h1 : 2 * |(k.val : ℝ) - (i.rev.val : ℝ)| / (N : ℝ) ≤
                Real.pi * |(k.val : ℝ) - (i.rev.val : ℝ)| / (N : ℝ) := by gcongr
            have h2 := h1.trans hsp
            rw [mul_div_assoc] at h2
            linarith
          linarith
        calc η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)
            ≤ η / (|(k.val : ℝ) - (i.rev.val : ℝ)| / (N : ℝ)) :=
              div_le_div_of_nonneg_left hη_pos.le (div_pos hdist_pos hN_pos) hdenom_ge
          _ = (N : ℝ) * η * (|(k.val : ℝ) - (i.rev.val : ℝ)|)⁻¹ := by
              rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
      calc ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
              η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)
          ≤ ∫ _u in (γ - 3 * L₀)..(γ + 3 * L₀),
              (N : ℝ) * η * (|(k.val : ℝ) - (i.rev.val : ℝ)|)⁻¹ :=
            intervalIntegral.integral_mono_on (by linarith) ((hcont_k k).intervalIntegrable _ _)
              intervalIntegrable_const hpt_far
        _ = 6 * ((N : ℝ) * L₀ * η) * (|(k.val : ℝ) - (i.rev.val : ℝ)|)⁻¹ := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc ∑ k ∈ S_far, ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
            η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)
        ≤ ∑ k ∈ S_far, 6 * ((N : ℝ) * L₀ * η) * (|(k.val : ℝ) - (i.rev.val : ℝ)|)⁻¹ :=
          Finset.sum_le_sum hterm_far
      _ = 6 * ((N : ℝ) * L₀ * η) *
            ∑ k ∈ S_far, (|(k.val : ℝ) - (i.rev.val : ℝ)|)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 6 * ((N : ℝ) * L₀ * η) *
            ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k ≠ i.rev),
              (|(k.val : ℝ) - (i.rev.val : ℝ)|)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hfar_sub fun _ _ _ ↦ by positivity)
            (by positivity)
      _ ≤ 6 * ((N : ℝ) * L₀ * η) * (2 * (1 + Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_inv_abs_sub_le hN1 i.rev) (by positivity)
      _ = 12 * ((N : ℝ) * L₀ * η) * (1 + Real.log (N : ℝ)) := by ring
  rw [hsplit_k]
  have hNL0η_nn : 0 ≤ (N : ℝ) * L₀ * η := by positivity
  nlinarith

private lemma count_eigenvalues₀_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {j : ℕ} (hj : j < N) (u : ℝ) :
    hA.eigenvalues₀ ((⟨j, hj⟩ : Fin N).rev.cast (Fintype.card_fin N).symm) ≤ u ↔
      j + 1 ≤ (Finset.univ.filter fun k : Fin N ↦
        hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) ≤ u).card := by
  set k₀ : Fin N := (⟨j, hj⟩ : Fin N).rev
  have hk₀_val : k₀.val = N - (j + 1) := Fin.val_rev _
  constructor
  · intro hle
    have hsub : Finset.univ.filter (fun k : Fin N ↦ k₀ ≤ k) ⊆
        Finset.univ.filter (fun k : Fin N ↦
          hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) ≤ u) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact (hA.eigenvalues₀_antitone (by exact_mod_cast hk)).trans hle
    have hcard : (Finset.univ.filter (fun k : Fin N ↦ k₀ ≤ k)).card = j + 1 := by
      have himg : (Finset.univ.filter (fun k : Fin N ↦ k₀ ≤ k)).image Fin.val =
          Finset.Ico k₀.val N := by
        ext d
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ ⟨hk, k.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨d, h2⟩, h1, rfl⟩⟩
      have h1 : (Finset.univ.filter (fun k : Fin N ↦ k₀ ≤ k)).card =
          ((Finset.univ.filter (fun k : Fin N ↦ k₀ ≤ k)).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      rw [h1, himg, Nat.card_Ico]; omega
    exact hcard ▸ Finset.card_le_card hsub
  · intro hge
    by_contra hlt
    push Not at hlt
    have hsub : Finset.univ.filter (fun k : Fin N ↦
          hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) ≤ u) ⊆
        Finset.univ.filter (fun k : Fin N ↦ k₀ < k) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hle'
      push Not at hle'
      have hlam : hA.eigenvalues₀ (k₀.cast (Fintype.card_fin N).symm) ≤
          hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) :=
        hA.eigenvalues₀_antitone (by exact_mod_cast hle')
      linarith
    have hcard : (Finset.univ.filter (fun k : Fin N ↦ k₀ < k)).card = j := by
      have himg : (Finset.univ.filter (fun k : Fin N ↦ k₀ < k)).image Fin.val =
          Finset.Ico (k₀.val + 1) N := by
        ext d
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ ⟨hk, k.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨d, h2⟩, h1, rfl⟩⟩
      have h1 : (Finset.univ.filter (fun k : Fin N ↦ k₀ < k)).card =
          ((Finset.univ.filter (fun k : Fin N ↦ k₀ < k)).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      rw [h1, himg, Nat.card_Ico]; omega
    have hle_cnt := hcard ▸ Finset.card_le_card hsub
    omega

private lemma abs_integral_mul_fin_prod_sub_le {d : ℕ} {w : (Fin d → ℝ) → ℝ}
    (hw_meas : AEStronglyMeasurable w volume) (hw_int : Integrable (fun E ↦ |w E|) volume)
    {f₁ f₂ : Fin d → ℝ → ℝ}
    (hf₁_mem : ∀ r u, f₁ r u ∈ Icc (0 : ℝ) 1) (hf₂_mem : ∀ r u, f₂ r u ∈ Icc (0 : ℝ) 1)
    (hf₁_meas : ∀ r, Measurable (f₁ r)) (hf₂_meas : ∀ r, Measurable (f₂ r)) :
    |∫ E : Fin d → ℝ, w E * (∏ r, f₁ r (E r) - ∏ r, f₂ r (E r))| ≤
      ∑ r : Fin d, ∫ E : Fin d → ℝ, |w E| * |f₁ r (E r) - f₂ r (E r)| := by
  have hint_term (r : Fin d) :
      Integrable (fun E : Fin d → ℝ ↦ |w E| * |f₁ r (E r) - f₂ r (E r)|) volume :=
    hw_int.mono' (hw_int.aestronglyMeasurable.mul
      (((continuous_abs.measurable.comp ((hf₁_meas r).sub (hf₂_meas r))).comp
        (measurable_pi_apply r)).aestronglyMeasurable)) (.of_forall fun E ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_le]
      exact ⟨by linarith [(hf₁_mem r (E r)).1, (hf₂_mem r (E r)).2],
        by linarith [(hf₁_mem r (E r)).2, (hf₂_mem r (E r)).1]⟩)
  have hmeas_p1 : Measurable (fun E : Fin d → ℝ ↦ ∏ r, f₁ r (E r)) :=
    Finset.measurable_prod Finset.univ fun r _ ↦ (hf₁_meas r).comp (measurable_pi_apply r)
  have hmeas_p2 : Measurable (fun E : Fin d → ℝ ↦ ∏ r, f₂ r (E r)) :=
    Finset.measurable_prod Finset.univ fun r _ ↦ (hf₂_meas r).comp (measurable_pi_apply r)
  have hint_diff : Integrable
      (fun E : Fin d → ℝ ↦ |w E * (∏ r, f₁ r (E r) - ∏ r, f₂ r (E r))|) volume := by
    refine (hw_int.const_mul 2).mono' ((hw_meas.mul
      (hmeas_p1.sub hmeas_p2).aestronglyMeasurable).norm) (.of_forall fun E ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    have hp1 : ∏ r, f₁ r (E r) ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun r _ ↦ (hf₁_mem r (E r)).1,
        (Finset.prod_le_prod₀ (fun r _ ↦ (hf₁_mem r (E r)).1)
          fun r _ ↦ (hf₁_mem r (E r)).2).trans_eq Finset.prod_const_one⟩
    have hp2 : ∏ r, f₂ r (E r) ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun r _ ↦ (hf₂_mem r (E r)).1,
        (Finset.prod_le_prod₀ (fun r _ ↦ (hf₂_mem r (E r)).1)
          fun r _ ↦ (hf₂_mem r (E r)).2).trans_eq Finset.prod_const_one⟩
    have hd : |∏ r, f₁ r (E r) - ∏ r, f₂ r (E r)| ≤ 2 := by
      rw [abs_le]; exact ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩
    calc |w E| * |∏ r, f₁ r (E r) - ∏ r, f₂ r (E r)|
        ≤ |w E| * 2 := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = 2 * |w E| := mul_comm _ _
  calc |∫ E : Fin d → ℝ, w E * (∏ r, f₁ r (E r) - ∏ r, f₂ r (E r))|
      ≤ ∫ E : Fin d → ℝ, |w E * (∏ r, f₁ r (E r) - ∏ r, f₂ r (E r))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ E : Fin d → ℝ, ∑ r : Fin d, |w E| * |f₁ r (E r) - f₂ r (E r)| := by
        refine integral_mono hint_diff (integrable_sum_finset _ _ fun r _ ↦ hint_term r) fun E ↦ ?_
        rw [abs_mul, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (abs_fin_prod_sub_fin_prod_le (fun r ↦ f₁ r (E r)) (fun r ↦ f₂ r (E r))
            (fun r ↦ hf₁_mem r (E r)) (fun r ↦ hf₂_mem r (E r)))
          (abs_nonneg _)
    _ = ∑ r : Fin d, ∫ E : Fin d → ℝ, |w E| * |f₁ r (E r) - f₂ r (E r)| :=
        integral_sum_finset _ _ fun r _ ↦ hint_term r

private lemma intervalIntegral_step_diff_le {N : ℕ} (hN1 : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hrig_spec : ∀ k : Fin N, |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)| ≤ 3)
    {γ L₀ η : ℝ} (hL₀_pos : 0 < L₀) (hη_pos : 0 < η) (hγ_lo : -2 < γ) (h3L_le1 : 3 * L₀ ≤ 1)
    (hpoisson : ∑ k : Fin N, ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
        η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η) ≤
      84 * ((N : ℝ) * L₀ * η) * (1 + Real.log (N : ℝ)))
    {j : ℕ} (hj : j < N) :
    ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
        |(Ici (hA.eigenvalues₀ ((⟨j, hj⟩ : Fin N).rev.cast
            (Fintype.card_fin N).symm))).indicator (1 : ℝ → ℝ) u -
          smoothStep (bggSmoothCnt A η u - (j : ℝ))| ≤
      3 * 86 * ((N : ℝ) * L₀ * η) * (1 + Real.log (N : ℝ)) := by
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set a_j := hA.eigenvalues₀ ((⟨j, hj⟩ : Fin N).rev.cast (Fintype.card_fin N).symm)
  set f₁ : ℝ → ℝ := fun u ↦ (Ici a_j).indicator (1 : ℝ → ℝ) u
  set f₂ : ℝ → ℝ := fun u ↦ smoothStep (bggSmoothCnt A η u - (j : ℝ))
  set cnt : ℝ → ℕ := fun u ↦ (Finset.univ.filter fun k : Fin N ↦
    hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) ≤ u).card
  have hf₁_mem (u : ℝ) : f₁ u ∈ Icc (0 : ℝ) 1 := by
    by_cases h : u ∈ Ici a_j <;> simp [f₁, h]
  have hf₂_mem (u : ℝ) : f₂ u ∈ Icc (0 : ℝ) 1 := ⟨smoothStep_nonneg _, smoothStep_le_one _⟩
  have hf₁_meas : Measurable f₁ := measurable_const.indicator measurableSet_Ici
  have hf₂_cont : Continuous f₂ :=
    contDiff_smoothStep.continuous.comp ((continuous_smoothedCount hA hη_pos).sub continuous_const)
  have hpt (u : ℝ) (hu : u ∈ Icc (γ - 3 * L₀) (γ + 3 * L₀)) :
      |f₁ u - f₂ u| ≤ 3 * ((N : ℝ) * η / Real.pi +
        ∑ k : Fin N, η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)) := by
    have hf1_eq : f₁ u = if j + 1 ≤ cnt u then (1 : ℝ) else 0 := by
      by_cases h : a_j ≤ u
      · have hle : j + 1 ≤ cnt u := (count_eigenvalues₀_iff hA hj u).mp h
        simp only [f₁, Set.indicator_of_mem (Set.mem_Ici.mpr h), Pi.one_apply, hle, ↓reduceIte]
      · have hnot : ¬(j + 1 ≤ cnt u) := mt (count_eigenvalues₀_iff hA hj u).mpr h
        simp only [f₁, Set.indicator_of_notMem (show u ∉ Ici a_j from h), hnot, ↓reduceIte]
    rw [abs_sub_comm, hf1_eq]
    have hstep := abs_smoothStep_sub_indicator_le (bggSmoothCnt A η u) j (cnt u)
    have hu4 : -4 ≤ u := by linarith [hu.1]
    exact hstep.trans (mul_le_mul_of_nonneg_left
      (abs_smoothedCount_sub_counting_le hN1 hA hrig_spec hη_pos hu4) (by norm_num))
  have hcont_k (k : Fin N) : Continuous (fun u : ℝ ↦
      η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)) :=
    continuous_const.div (((continuous_const.sub continuous_id).abs).add continuous_const)
      fun u ↦ (add_pos_of_nonneg_of_pos (abs_nonneg _) hη_pos).ne'
  have hint_lhs : IntervalIntegrable (fun u ↦ |f₁ u - f₂ u|) volume (γ - 3 * L₀) (γ + 3 * L₀) := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
      (continuous_abs.measurable.comp (hf₁_meas.sub hf₂_cont.measurable)
        |>.aestronglyMeasurable) (.of_forall fun u ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    exact ⟨by linarith [(hf₁_mem u).1, (hf₂_mem u).2], by linarith [(hf₁_mem u).2, (hf₂_mem u).1]⟩
  have hint_rhs : IntervalIntegrable (fun u ↦ 3 * ((N : ℝ) * η / Real.pi +
      ∑ k : Fin N, η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)))
      volume (γ - 3 * L₀) (γ + 3 * L₀) :=
    (continuous_const.mul (continuous_const.add
      (continuous_finsetSum _ fun k _ ↦ hcont_k k))).intervalIntegrable _ _
  have hint_mono :
      ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀), |f₁ u - f₂ u| ≤
        3 * (6 * L₀ * ((N : ℝ) * η / Real.pi) +
          ∑ k : Fin N, ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
            η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)) := by
    calc ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀), |f₁ u - f₂ u|
        ≤ ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀), 3 * ((N : ℝ) * η / Real.pi +
            ∑ k : Fin N,
              η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)) :=
          intervalIntegral.integral_mono_on (by linarith) hint_lhs hint_rhs hpt
      _ = 3 * ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀), ((N : ℝ) * η / Real.pi +
            ∑ k : Fin N,
              η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)) :=
          intervalIntegral.integral_const_mul _ _
      _ = 3 * ((∫ _u in (γ - 3 * L₀)..(γ + 3 * L₀), (N : ℝ) * η / Real.pi) +
            ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀), ∑ k : Fin N,
              η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((continuous_finsetSum _ fun k _ ↦ hcont_k k).intervalIntegrable _ _)]
      _ = 3 * (6 * L₀ * ((N : ℝ) * η / Real.pi) +
            ∑ k : Fin N, ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀),
              η / (|hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - u| + η)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            intervalIntegral_sum_finset Finset.univ _ _ _
              fun k _ ↦ (hcont_k k).intervalIntegrable _ _]
          ring_nf
  have hconst_bd : 6 * L₀ * ((N : ℝ) * η / Real.pi) ≤ 2 * ((N : ℝ) * L₀ * η) := by
    have h1 : (6 : ℝ) / Real.pi ≤ 2 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    calc 6 * L₀ * ((N : ℝ) * η / Real.pi) = (6 / Real.pi) * ((N : ℝ) * L₀ * η) := by ring
      _ ≤ 2 * ((N : ℝ) * L₀ * η) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hNL0η_nn : 0 ≤ (N : ℝ) * L₀ * η := by positivity
  refine hint_mono.trans ?_
  nlinarith [hpoisson]

private lemma gapTestFn_eq_zero_of_abs_ge_four {N m : ℕ} {O : (Fin m → ℝ) → ℝ}
    {R_O L₀ : ℝ} (hL₀_pos : 0 < L₀) (h3L_le1 : 3 * L₀ ≤ 1)
    (i : Fin N) (hs_pos : 0 < (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev))
    (hRL : R_O / ((N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev)) ≤ L₀)
    (hO_zero : ∀ u : Fin m → ℝ, (∃ q : Fin m, R_O < |u q|) → O u = 0)
    (x : Fin (m + 1) → ℝ) (hx : ∃ r : Fin (m + 1), (4 : ℝ) ≤ |x r|) :
    gapTestFn N O i L₀ x = 0 := by
  set γ := semicircleClassicalLocation N i.rev
  set s := (N : ℝ) * stdSemicircleDensity γ
  have hγ_mem : γ ∈ Ioo (-2 : ℝ) 2 := semicircleClassicalLocation_mem_Ioo N i.rev
  obtain ⟨r, hr⟩ := hx
  by_cases h0 : 2 * L₀ ≤ |x 0 - γ|
  · rw [gapTestFn_def, smoothCutoff_eq_zero_of_abs_ge (by
      rw [abs_div, abs_of_pos hL₀_pos, le_div_iff₀ hL₀_pos]; exact h0), zero_mul]
  · push Not at h0
    have hx0_lt : |x 0| < 3 := by
      rcases abs_lt.mp h0 with ⟨h1, h2⟩
      rw [abs_lt]; exact ⟨by linarith [hγ_mem.1], by linarith [hγ_mem.2]⟩
    refine Fin.cases (fun h ↦ by linarith) (fun q hq ↦ ?_) r hr
    have hdiff_gt : L₀ < |x q.succ - x 0| := by
      have htri := abs_sub_abs_le_abs_sub (x q.succ) (x 0)
      linarith
    have hRO_lt : R_O < |s * (x q.succ - x 0)| := by
      rw [abs_mul, abs_of_pos hs_pos]
      calc R_O = (R_O / s) * s := by field_simp [hs_pos.ne']
        _ ≤ L₀ * s := mul_le_mul_of_nonneg_right hRL hs_pos.le
        _ < |x q.succ - x 0| * s := mul_lt_mul_of_pos_right hdiff_gt hs_pos
        _ = s * |x q.succ - x 0| := mul_comm _ _
    have hO0 : O (fun q' : Fin m ↦ s * (x q'.succ - x 0)) = 0 := hO_zero _ ⟨q, hRO_lt⟩
    rw [gapTestFn_def]
    change bggCutoff ((x 0 - γ) / L₀) * O (fun q' : Fin m ↦ s * (x q'.succ - x 0)) = 0
    rw [hO0, mul_zero]

/-- **Deterministic eigenvalue-smoothing error**: on any Hermitian matrix `A` satisfying pointwise
rigidity, the smoothed functional `smoothedGapFunctional` approximates `O (dysonBulkGapTuple)`
up to `C * N^{5 τ - δ_G} * (1 + log N)`. -/
theorem exists_deterministic_smoothing_error {m : ℕ} {O : (Fin m → ℝ) → ℝ}
    (hO_cd : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O)
    {κ' τ δ_G : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100) (hδG_pos : 0 < δ_G) (hδG_le : δ_G ≤ 1 / 4) :
    ∃ (N₀ : ℕ) (C_sm : ℝ), 0 < C_sm ∧
      ∀ {N : ℕ}, N₀ ≤ N →
        ∀ (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) →
          (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          (him : i.val + 1 + m ≤ N) →
          ∀ {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian),
            (∀ k : Fin N,
              |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
                semicircleClassicalLocation N k| ≤
                40 * (N : ℝ) ^ (4 * τ) *
                  ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
                  (N : ℝ) ^ (-(2 / 3 : ℝ))) →
            let L₀ := (N : ℝ) ^ (-(1 : ℝ) + 5 * τ)
            let η := (N : ℝ) ^ (-(1 : ℝ) - δ_G)
            |O (fun q : Fin m ↦
                (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
                  (hA.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
                      (Fintype.card_fin N).symm) -
                    hA.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm))) -
              smoothedGapFunctional O i L₀ η A| ≤
              C_sm * (N : ℝ) ^ (5 * τ - δ_G) * (1 + Real.log N) := by
  obtain ⟨R_O, C_O, hRO_pos, hCO_pos, hO_zero, hmp_bds⟩ :=
    exists_mixedPartial_gapTestFn_bounds hO_cd hO_supp
  set ρ_min : ℝ := (2 * Real.pi)⁻¹ * Real.sqrt (κ' / 4)
  have hρmin_pos : 0 < ρ_min := by
    have : 0 < κ' := hκ'.1; positivity
  obtain ⟨N₁, hN₁⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 5 * τ) (by positivity)
    (max (R_O / ρ_min) (max 1 12))
  obtain ⟨N₂, hN₂⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := τ) hτ_pos
    (max (80 * (κ' / 2) ^ (-(1 / 3 : ℝ))) 2)
  obtain ⟨N₃, hN₃⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 - 5 * τ) (by linarith) 12
  obtain ⟨N₄, hN₄⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 2 / 3 - 4 * τ) (by linarith)
    (max 80 (320 / (Real.pi * κ')))
  set N₀ : ℕ := max 4 (max N₁ (max N₂ (max N₃ N₄)))
  set C_sm : ℝ := 3 * ((m + 1 : ℕ) : ℝ) * C_O * 2 * (6 + 50 + 300)
  refine ⟨N₀, C_sm, by positivity, ?_⟩
  intro N hN i hi_lo hi_hi him A hA hrig L₀ η
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL₀_pos : 0 < L₀ := Real.rpow_pos_of_pos hN_pos _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  set γ := semicircleClassicalLocation N i.rev
  set ρ := stdSemicircleDensity γ
  set s := (N : ℝ) * ρ
  have hγ_mem : γ ∈ Ioo (-2 : ℝ) 2 := semicircleClassicalLocation_mem_Ioo N i.rev
  have hmin_ge_i : κ' * (N : ℝ) ≤ (min (i.rev.val + 1) (N - i.rev.val) : ℕ) := by
    have hrev_val : i.rev.val = N - (i.val + 1) := Fin.val_rev i
    have h1 : i.rev.val + 1 = N - i.val := by omega
    have h2 : N - i.rev.val = i.val + 1 := by omega
    rw [h1, h2]
    have hle1 : κ' * (N : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; exact hi_lo
    have hle2 : κ' * (N : ℝ) ≤ ((N - i.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; linarith
    rcases le_total (N - i.val) (i.val + 1) with hmin | hmin
    · rw [min_eq_left hmin]; exact hle2
    · rw [min_eq_right hmin]; exact hle1
  obtain ⟨hρ_lo, hρ_le1⟩ := stdSemicircleDensity_bulk_bounds hN1 hκ' i hmin_ge_i
  have hs_pos : 0 < s := mul_pos hN_pos (lt_of_lt_of_le hρmin_pos hρ_lo)
  have hs_le_N : s ≤ (N : ℝ) := by
    calc s = (N : ℝ) * ρ := rfl
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hρ_le1 hN_pos.le
      _ = (N : ℝ) := mul_one _
  have hN1_le : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2_le : N₂ ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN3_le : N₃ ≤ N :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN4_le : N₄ ≤ N :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN_L0_eq : (N : ℝ) * L₀ = (N : ℝ) ^ (5 * τ) := by
    dsimp only [L₀]; rw [← Real.rpow_one_add' hN_pos.le (by linarith)]; congr 1; ring
  have hRL : R_O / s ≤ L₀ := by
    have h1 : R_O / ρ_min ≤ (N : ℝ) ^ (5 * τ) :=
      (le_max_left _ _).trans (hN₁ N hN1_le)
    rw [div_le_iff₀ hs_pos]
    calc R_O = (R_O / ρ_min) * ρ_min := by field_simp [hρmin_pos.ne']
      _ ≤ (N : ℝ) ^ (5 * τ) * ρ := mul_le_mul h1 hρ_lo hρmin_pos.le (by positivity)
      _ = L₀ * s := by rw [← hN_L0_eq]; dsimp only [s]; ring
  have h3L_le1 : 3 * L₀ ≤ 1 := by
    have h1 : (12 : ℝ) ≤ (N : ℝ) ^ (1 - 5 * τ) := hN₃ N hN3_le
    have hinv : L₀ = ((N : ℝ) ^ (1 - 5 * τ))⁻¹ := by
      dsimp only [L₀]; rw [← Real.rpow_neg hN_pos.le]; congr 1; ring
    rw [hinv]; have hpos : 0 < (N : ℝ) ^ (1 - 5 * τ) := by positivity
    rw [mul_inv_le_iff₀ hpos]; linarith
  have hrig_spec :
      ∀ k : Fin N, |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)| ≤ 3 := fun k ↦ by
    have h1 := hrig k
    have hmin_ge1 : (1 : ℝ) ≤ (min (k.val + 1) (N - k.val) : ℕ) := by
      have : 1 ≤ min (k.val + 1) (N - k.val) := le_min (Nat.succ_pos _) (by omega)
      exact_mod_cast this
    have hpow_le1 : ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hmin_ge1 (by norm_num)
    have hbd1 : 40 * (N : ℝ) ^ (4 * τ) *
        ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
        (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 := by
      have h40 : (80 : ℝ) ≤ (N : ℝ) ^ (2 / 3 - 4 * τ) :=
        (le_max_left _ _).trans (hN₄ N hN4_le)
      have hprod : (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) =
          ((N : ℝ) ^ (2 / 3 - 4 * τ))⁻¹ := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_neg hN_pos.le]; congr 1; ring
      calc 40 * (N : ℝ) ^ (4 * τ) *
              ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
              (N : ℝ) ^ (-(2 / 3 : ℝ))
          ≤ 40 * (N : ℝ) ^ (4 * τ) * 1 * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by gcongr
        _ = 40 * ((N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
        _ = 40 * ((N : ℝ) ^ (2 / 3 - 4 * τ))⁻¹ := by rw [hprod]
        _ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
    have hγk : |semicircleClassicalLocation N k| ≤ 2 :=
      (abs_lt.mpr (semicircleClassicalLocation_mem_Ioo N k)).le
    have htri := abs_sub_abs_le_abs_sub
      (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)) (semicircleClassicalLocation N k)
    linarith
  have hrig_bulk : ∀ k : Fin N,
      (κ' / 2) * (N : ℝ) ≤ (min (k.val + 1) (N - k.val) : ℕ) →
      |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k| ≤ L₀ := by
    intro k hmin_ge
    have h1 := hrig k
    have hpow_le : ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        ((κ' / 2) * (N : ℝ)) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith [hκ'.1]) hN_pos) hmin_ge (by norm_num)
    have hNτ : 80 * (κ' / 2) ^ (-(1 / 3 : ℝ)) ≤ (N : ℝ) ^ τ :=
      (le_max_left _ _).trans (hN₂ N hN2_le)
    refine h1.trans ?_
    calc 40 * (N : ℝ) ^ (4 * τ) *
            ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
            (N : ℝ) ^ (-(2 / 3 : ℝ))
        ≤ 40 * (N : ℝ) ^ (4 * τ) * (((κ' / 2) * (N : ℝ)) ^ (-(1 / 3 : ℝ))) *
            (N : ℝ) ^ (-(2 / 3 : ℝ)) := by gcongr
      _ = (40 * (κ' / 2) ^ (-(1 / 3 : ℝ))) *
            ((N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ))) := by
          rw [Real.mul_rpow (by linarith [hκ'.1]) hN_pos.le]; ring
      _ = (40 * (κ' / 2) ^ (-(1 / 3 : ℝ))) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ (N : ℝ) ^ τ * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hnn : 0 ≤ (κ' / 2) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by linarith [hκ'.1]) _
          linarith
      _ = L₀ := by dsimp only [L₀]; rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hrig_i : |hA.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm) - γ| ≤ L₀ :=
    hrig_bulk i.rev (by linarith [mul_pos hκ'.1 hN_pos])
  set a_eig : Fin (m + 1) → ℝ := fun r ↦
    hA.eigenvalues₀ ((⟨i.val + r.val, by omega⟩ : Fin N).rev.cast (Fintype.card_fin N).symm)
  have hO_eq_psi : O (fun q : Fin m ↦
        (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
          (hA.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
              (Fintype.card_fin N).symm) -
            hA.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm))) =
      gapTestFn N O i L₀ a_eig := by
    rw [gapTestFn_def]
    have hcut1 : bggCutoff ((a_eig 0 - γ) / L₀) = 1 :=
      smoothCutoff_eq_one_of_abs_le (by
        rw [abs_div, abs_of_pos hL₀_pos, div_le_one hL₀_pos]
        simpa [a_eig, γ] using hrig_i)
    rw [hcut1, one_mul]
    rfl
  obtain ⟨_, hint_mp, _, hmarg_mp⟩ := hmp_bds i hL₀_pos hs_pos hRL
  have hsupp_box := gapTestFn_eq_zero_of_abs_ge_four hL₀_pos h3L_le1 i hs_pos hRL hO_zero
  have hftc := eq_neg_one_pow_mul_integral_mixedPartial (m + 1)
    (contDiff_gapTestFn N hO_cd i L₀) (by norm_num : (0 : ℝ) < 4) hsupp_box a_eig
    (fun r ↦ (hrig_spec _).trans (by norm_num))
  set w : (Fin (m + 1) → ℝ) → ℝ := mixedPartial (m + 1) (gapTestFn N O i L₀)
  set f₁ : Fin (m + 1) → ℝ → ℝ := fun r u ↦ (Ici (a_eig r)).indicator (1 : ℝ → ℝ) u
  set f₂ : Fin (m + 1) → ℝ → ℝ := fun r u ↦
    smoothStep (bggSmoothCnt A η u - ((i.val + r.val : ℕ) : ℝ))
  have hf₁_mem (r : Fin (m + 1)) (u : ℝ) : f₁ r u ∈ Icc (0 : ℝ) 1 := by
    by_cases h : u ∈ Ici (a_eig r) <;> simp [f₁, h]
  have hf₂_mem (r : Fin (m + 1)) (u : ℝ) : f₂ r u ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothStep_nonneg _, smoothStep_le_one _⟩
  have hf₁_meas (r : Fin (m + 1)) : Measurable (f₁ r) :=
    measurable_const.indicator measurableSet_Ici
  have hf₂_cont (r : Fin (m + 1)) : Continuous (f₂ r) :=
    contDiff_smoothStep.continuous.comp ((continuous_smoothedCount hA hη_pos).sub continuous_const)
  have hint_prod1 : Integrable (fun E : Fin (m + 1) → ℝ ↦ w E * ∏ r, f₁ r (E r)) volume := by
    have hmeas_p : Measurable (fun E : Fin (m + 1) → ℝ ↦ ∏ r, f₁ r (E r)) :=
      Finset.measurable_prod Finset.univ fun r _ ↦ (hf₁_meas r).comp (measurable_pi_apply r)
    refine hint_mp.mono' (((contDiff_mixedPartial (m + 1)
      (contDiff_gapTestFn N hO_cd i L₀)).continuous.aestronglyMeasurable).mul
      hmeas_p.aestronglyMeasurable) (.of_forall fun E ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
      rw [abs_of_nonneg (hf₁_mem r (E r)).1]; exact (hf₁_mem r (E r)).2).trans_eq
      Finset.prod_const_one
  have hint_prod2 : Integrable (fun E : Fin (m + 1) → ℝ ↦ w E * ∏ r, f₂ r (E r)) volume := by
    refine hint_mp.mono' (((contDiff_mixedPartial (m + 1)
      (contDiff_gapTestFn N hO_cd i L₀)).continuous.aestronglyMeasurable).mul
      (continuous_finsetProd _ fun r _ ↦
        (hf₂_cont r).comp (continuous_apply r)).aestronglyMeasurable) (.of_forall fun E ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
      rw [abs_of_nonneg (hf₂_mem r (E r)).1]; exact (hf₂_mem r (E r)).2).trans_eq
      Finset.prod_const_one
  have hdiff_eq :
      |O (fun q : Fin m ↦
          (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
            (hA.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
                (Fintype.card_fin N).symm) -
              hA.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm))) -
        smoothedGapFunctional O i L₀ η A| =
      |∫ E : Fin (m + 1) → ℝ, w E * (∏ r, f₁ r (E r) - ∏ r, f₂ r (E r))| := by
    rw [hO_eq_psi, hftc, smoothedGapFunctional_def, ← mul_sub, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, ← integral_sub hint_prod1 hint_prod2]
    congr 1; refine integral_congr_ae (.of_forall fun E ↦ by ring)
  have hNL0_ge1 : 1 ≤ (N : ℝ) * L₀ := by
    rw [hN_L0_eq]; exact ((le_max_left 1 12).trans (le_max_right _ _)).trans (hN₁ N hN1_le)
  have h320 : 320 / (Real.pi * κ') ≤ (N : ℝ) ^ (2 / 3 - 4 * τ) :=
    (le_max_right _ _).trans (hN₄ N hN4_le)
  have hpoisson := intervalIntegral_poisson_sum_le hN4 hκ' hτ_pos hτ_le hδG_pos hδG_le
    i hmin_ge_i hA hrig hNL0_ge1 h320 hrig_bulk
  have h1d_err (r : Fin (m + 1)) :
      ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀), |f₁ r u - f₂ r u| ≤
        3 * 86 * ((N : ℝ) * L₀ * η) * (1 + Real.log (N : ℝ)) :=
    intervalIntegral_step_diff_le hN1 hA hrig_spec hL₀_pos hη_pos hγ_mem.1 h3L_le1 hpoisson
      (by omega)
  have hsum_int :
      |∫ E : Fin (m + 1) → ℝ, w E * (∏ r, f₁ r (E r) - ∏ r, f₂ r (E r))| ≤
        ∑ r : Fin (m + 1), ∫ E : Fin (m + 1) → ℝ, |w E| * |f₁ r (E r) - f₂ r (E r)| :=
    abs_integral_mul_fin_prod_sub_le
      (contDiff_mixedPartial (m + 1)
        (contDiff_gapTestFn N hO_cd i L₀)).continuous.aestronglyMeasurable
      hint_mp hf₁_mem hf₂_mem hf₁_meas fun r ↦ (hf₂_cont r).measurable
  have hsL_le : s + L₀⁻¹ ≤ 2 * (N : ℝ) := by
    have hL_inv : L₀⁻¹ ≤ (N : ℝ) := by
      have heq : L₀⁻¹ = (N : ℝ) ^ (1 - 5 * τ) := by
        dsimp only [L₀]; rw [← Real.rpow_neg hN_pos.le]; congr 1; ring
      rw [heq]
      exact (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith : 1 - 5 * τ ≤ 1)).trans_eq
        (Real.rpow_one _)
    linarith
  have hpow_eq : (N : ℝ) * ((N : ℝ) * L₀ * η) = (N : ℝ) ^ (5 * τ - δ_G) := by
    rw [hN_L0_eq]; dsimp only [η]
    calc (N : ℝ) * ((N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (-(1 : ℝ) - δ_G))
        = (N : ℝ) ^ (5 * τ) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) - δ_G)) := by
          rw [Real.rpow_one]; ring
      _ = (N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (-δ_G) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ = (N : ℝ) ^ (5 * τ - δ_G) := by
          rw [← Real.rpow_add hN_pos, ← sub_eq_add_neg]
  have hlog1_nn : 0 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg hN_ge1]
  rw [hdiff_eq]
  refine hsum_int.trans ?_
  calc ∑ r : Fin (m + 1), ∫ E : Fin (m + 1) → ℝ, |w E| * |f₁ r (E r) - f₂ r (E r)|
      ≤ ∑ r : Fin (m + 1),
          C_O * (s + L₀⁻¹) * ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀), |f₁ r u - f₂ r u| := by
        refine Finset.sum_le_sum fun r _ ↦ hmarg_mp r (fun u ↦ |f₁ r u - f₂ r u|)
          (continuous_abs.measurable.comp ((hf₁_meas r).sub (hf₂_cont r).measurable))
          (fun _ ↦ abs_nonneg _) fun u ↦ ?_
        rw [abs_le]
        exact ⟨by linarith [(hf₁_mem r u).1, (hf₂_mem r u).2],
          by linarith [(hf₁_mem r u).2, (hf₂_mem r u).1]⟩
    _ ≤ ∑ _r : Fin (m + 1),
          C_O * (2 * (N : ℝ)) * (3 * 86 * ((N : ℝ) * L₀ * η) * (1 + Real.log (N : ℝ))) := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul
          (mul_le_mul_of_nonneg_left hsL_le hCO_pos.le) (h1d_err r)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _) (by positivity)
    _ = ((m + 1 : ℕ) : ℝ) * (C_O * (2 * (N : ℝ)) *
          (3 * 86 * ((N : ℝ) * L₀ * η) * (1 + Real.log (N : ℝ)))) := by simp
    _ = 3 * ((m + 1 : ℕ) : ℝ) * C_O * 2 * 86 * ((N : ℝ) * ((N : ℝ) * L₀ * η)) *
          (1 + Real.log (N : ℝ)) := by ring
    _ = 3 * ((m + 1 : ℕ) : ℝ) * C_O * 2 * 86 * (N : ℝ) ^ (5 * τ - δ_G) *
          (1 + Real.log (N : ℝ)) := by rw [hpow_eq]
    _ ≤ C_sm * (N : ℝ) ^ (5 * τ - δ_G) * (1 + Real.log (N : ℝ)) := by
        dsimp only [C_sm]
        have h86 : (86 : ℝ) ≤ 6 + 50 + 300 := by norm_num
        have hpos : 0 ≤ (N : ℝ) ^ (5 * τ - δ_G) * (1 + Real.log (N : ℝ)) := by positivity
        have hfac_le : 3 * ((m + 1 : ℕ) : ℝ) * C_O * 2 * 86 ≤
            3 * ((m + 1 : ℕ) : ℝ) * C_O * 2 * (6 + 50 + 300) := by
          gcongr
        nlinarith

end DeterministicSmoothingError

end ProbabilityTheory

