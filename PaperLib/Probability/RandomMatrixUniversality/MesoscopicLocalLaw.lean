module

public import PaperLib.Probability.RandomMatrixUniversality.BeyLocalLaw

/-!
# Mesoscopic Uniform Local Semicircle Law

Proves the universal generalized-Wigner Schur contraction on `[-4, 4] × (0, 2]` (including right up
to the spectral edges `±2`) and the mesoscopic uniform local semicircle law on
`[-4, 4] × [N ^ (-1 / 10), 1]` (`norm_sq_resolventTransform_semicircleReal_le`,
`mesoscopic_schur_contraction`, `mesoscopic_uniform_local_law`).
-/

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Topology

public section

noncomputable section

namespace ProbabilityTheory


private lemma exists_nat_rpow_le_mes {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ (1 / δ))
  refine ⟨max 1 N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hle : C ^ (1 / δ) ≤ (N : ℝ) :=
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right _ _).trans hN))).le
  have hpow := Real.rpow_le_rpow (by positivity) hle hδ.le
  rwa [← Real.rpow_mul hC, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow

/-! ### Section 1: Universal generalized-Wigner Schur contraction and mesoscopic local law -/

section MesoscopicLocalLaw

/-- Strict norm-squared contraction for the standard semicircle Stieltjes transform everywhere
on `[-4, 4] × (0, 2]`, including right up to the spectral edges `±2`:
`‖resolventTransform (semicircleReal 0 1) z‖ ^ 2 ≤ 1 - z.im / 49`. -/
theorem norm_sq_resolventTransform_semicircleReal_le {z : ℂ}
    (hre : |z.re| ≤ 4) (hz : 0 < z.im) (hy : z.im ≤ 2) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ^ 2 ≤ 1 - z.im / 49 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_im_pos : 0 < m.im := lt_of_lt_of_le (by positivity)
    (im_resolventTransform_semicircleReal_zero_one_ge_div_forty hre hz hy)
  have hm_im_le : m.im ≤ 1 := im_resolventTransform_semicircleReal_zero_one_le_one hz
  have hm_norm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
  have hz7 : ‖z‖ + 1 ≤ 7 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz] at h1; linarith
  have hm_ge : (1 / 7 : ℝ) ≤ ‖m‖ := by
    have h1 : (1 / 7 : ℝ) ≤ (‖z‖ + 1)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hz7
    exact h1.trans (inv_norm_add_one_le_norm_resolventTransform_semicircleReal_zero_one hz)
  have hm_quad : m * m + z * m + 1 = 0 := by
    simpa [m, semicircleResidual_def] using
      semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  have hsum : m + m⁻¹ = -z := by
    apply mul_right_cancel₀ hm_ne
    have h1 : (m + m⁻¹) * m = m * m + 1 := by
      rw [add_mul, inv_mul_cancel₀ hm_ne]
    rw [h1]; linear_combination hm_quad
  have him_eq : m.im + (m⁻¹).im = -z.im := by
    have h := congrArg Complex.im hsum
    simpa [Complex.add_im, Complex.neg_im] using h
  have hinv_im : (m⁻¹).im = -m.im / ‖m‖ ^ 2 := by
    rw [Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div]
  rw [hinv_im] at him_eq
  have hmul : m.im * (1 - ‖m‖ ^ 2) = z.im * ‖m‖ ^ 2 := by
    have hne : ‖m‖ ^ 2 ≠ 0 := (sq_pos_of_pos hm_norm_pos).ne'
    have h1 := congrArg (fun t : ℝ ↦ t * ‖m‖ ^ 2) him_eq
    rw [add_mul, div_mul_cancel₀ _ hne] at h1
    linarith
  have hm_sq_le1 : ‖m‖ ^ 2 ≤ 1 := by
    have h1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
    nlinarith [norm_nonneg m]
  have h1 : m.im * (1 - ‖m‖ ^ 2) ≤ 1 - ‖m‖ ^ 2 := by nlinarith
  have h2 : z.im / 49 ≤ z.im * ‖m‖ ^ 2 := by
    have hsq : (1 / 49 : ℝ) ≤ ‖m‖ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 7) hm_ge 2
      linarith [show ((1 / 7 : ℝ)) ^ 2 = 1 / 49 by norm_num]
    nlinarith
  linarith

private lemma sum_norm_rankOne_update_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    ∑ a ∈ Finset.univ.erase i,
        ‖(A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ i a / (A - z • 1)⁻¹ i i‖ ≤ 1 / z.im := by
  set G := (A - z • 1)⁻¹
  have hGii_ne : G i i ≠ 0 := by
    simpa only [bMinRes_empty] using minorRes_self_ne_zero hA ∅ hz (Finset.notMem_empty i)
  have hGii_pos : 0 < ‖G i i‖ := norm_pos_iff.mpr hGii_ne
  have hcol : ∑ a : Fin N, ‖G a i‖ ^ 2 = (G i i).im / z.im := by
    simpa only [bMinRes_empty] using sum_norm_minorRes_col_sq hA ∅ hz i
  have hrow : ∑ a : Fin N, ‖G i a‖ ^ 2 = (G i i).im / z.im := by
    simpa only [bMinRes_empty] using sum_norm_minorRes_sq hA ∅ hz i
  have hsum_num : ∑ a ∈ Finset.univ.erase i, ‖G a i‖ * ‖G i a‖ ≤ (G i i).im / z.im := by
    calc ∑ a ∈ Finset.univ.erase i, ‖G a i‖ * ‖G i a‖
        ≤ ∑ a : Fin N, ‖G a i‖ * ‖G i a‖ :=
          Finset.sum_le_univ_sum_of_nonneg fun a ↦ by positivity
      _ ≤ ∑ a : Fin N, ((‖G a i‖ ^ 2 + ‖G i a‖ ^ 2) / 2) :=
          Finset.sum_le_sum fun a _ ↦ by nlinarith [sq_nonneg (‖G a i‖ - ‖G i a‖)]
      _ = ((∑ a : Fin N, ‖G a i‖ ^ 2) + ∑ a : Fin N, ‖G i a‖ ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = (G i i).im / z.im := by rw [hcol, hrow]; ring
  calc ∑ a ∈ Finset.univ.erase i, ‖G a i * G i a / G i i‖
      = (∑ a ∈ Finset.univ.erase i, ‖G a i‖ * ‖G i a‖) / ‖G i i‖ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [norm_div, norm_mul]
    _ ≤ ((G i i).im / z.im) / ‖G i i‖ := div_le_div_of_nonneg_right hsum_num hGii_pos.le
    _ = ((G i i).im / ‖G i i‖) / z.im := by ring
    _ ≤ 1 / z.im := div_le_div_of_nonneg_right
        ((div_le_one hGii_pos).mpr ((le_abs_self _).trans (Complex.abs_im_le_norm _))) hz.le

private lemma sum_norm_minorRes_erase_sq_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (hNy : 1 ≤ (N : ℝ) * z.im)
    (hG : ∀ j : Fin N, ‖(A - z • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z‖ ≤ 1)
    (i : Fin N) :
    ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
        ‖bMinRes A {i} z a b‖ ^ 2 ≤ 3 * (N : ℝ) / z.im := by
  set G := (A - z • 1)⁻¹
  have hm_im : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
    im_resolventTransform_semicircleReal_zero_one_le_one hz
  have hG_im : ∀ a : Fin N, (G a a).im ≤ 2 := fun a ↦ by
    have h1 : (G a a).im - (resolventTransform (semicircleReal 0 1) z).im ≤
        ‖G a a - resolventTransform (semicircleReal 0 1) z‖ :=
      (le_abs_self _).trans
        (Complex.abs_im_le_norm (G a a - resolventTransform (semicircleReal 0 1) z))
    linarith [hG a]
  have hupd : ∀ a ∈ Finset.univ.erase i,
      (bMinRes A {i} z a a).im ≤ (G a a).im + ‖G a i * G i a / G i i‖ := fun a ha ↦ by
    have hai : a ≠ i := (Finset.mem_erase.mp ha).1
    have h := minorRes_update hA ∅ hz (k := i) (i := a) (j := a)
      (Finset.notMem_empty i) (by simp [hai]) (by simp [hai])
    rw [bMinRes_empty, show insert i (∅ : Finset (Fin N)) = {i} from rfl] at h
    have him : (bMinRes A {i} z a a).im = (G a a).im - (G a i * G i a / G i i).im := by
      have heq : bMinRes A {i} z a a = G a a - G a i * G i a / G i i := by linear_combination -h
      rw [heq, Complex.sub_im]
    have habs : -(G a i * G i a / G i i).im ≤ ‖G a i * G i a / G i i‖ :=
      (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    linarith
  have hsum_im : ∑ a ∈ Finset.univ.erase i, (bMinRes A {i} z a a).im ≤ 3 * (N : ℝ) := by
    have hinv_le : 1 / z.im ≤ (N : ℝ) := by rw [div_le_iff₀ hz]; linarith
    calc ∑ a ∈ Finset.univ.erase i, (bMinRes A {i} z a a).im
        ≤ ∑ a ∈ Finset.univ.erase i, ((G a a).im + ‖G a i * G i a / G i i‖) :=
          Finset.sum_le_sum hupd
      _ = (∑ a ∈ Finset.univ.erase i, (G a a).im) +
            ∑ a ∈ Finset.univ.erase i, ‖G a i * G i a / G i i‖ := Finset.sum_add_distrib
      _ ≤ (∑ _a ∈ Finset.univ.erase i, (2 : ℝ)) + 1 / z.im :=
          add_le_add (Finset.sum_le_sum fun a _ ↦ hG_im a) (sum_norm_rankOne_update_le hA hz i)
      _ ≤ 2 * (N : ℝ) + (N : ℝ) := by
          have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
            have hle : (Finset.univ.erase i).card ≤ (Finset.univ : Finset (Fin N)).card :=
              Finset.card_le_card (Finset.erase_subset _ _)
            simpa only [Finset.card_univ, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle
          simp only [Finset.sum_const, nsmul_eq_mul]; linarith
      _ = 3 * (N : ℝ) := by ring
  calc ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, ‖bMinRes A {i} z a b‖ ^ 2
      ≤ ∑ a ∈ Finset.univ.erase i, ∑ b : Fin N, ‖bMinRes A {i} z a b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = ∑ a ∈ Finset.univ.erase i, (bMinRes A {i} z a a).im / z.im :=
        Finset.sum_congr rfl fun a _ ↦ sum_norm_minorRes_sq hA {i} hz a
    _ = (∑ a ∈ Finset.univ.erase i, (bMinRes A {i} z a a).im) / z.im := (Finset.sum_div _ _ _).symm
    _ ≤ 3 * (N : ℝ) / z.im := div_le_div_of_nonneg_right hsum_im hz.le

private lemma norm_schurError_le_of_localLawLDEvent {N : ℕ} (hN : 1 ≤ N)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    {z : ℂ} (hz : 0 < z.im) (hy : z.im ≤ 2) (hNy : 1 ≤ (N : ℝ) * z.im)
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    {c₂ c₃ ε₁ : ℝ} (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hε₁ : 0 ≤ ε₁)
    (hS_hi : ∀ a b : Fin N, wignerVarianceMatrix (Measure.pi μ) a b ≤ c₂ / N)
    (hS_row : ∀ a : Fin N, |∑ b : Fin N, wignerVarianceMatrix (Measure.pi μ) a b - 1| ≤ c₃ / N)
    {x : BUpIdx N → ℂ} (hx : x ∈ localLawLDEvent z ε₁ (wignerVarianceMatrix (Measure.pi μ)))
    (hG : ∀ j : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z‖ ≤ 1)
    (i : Fin N) :
    ‖schurError (Measure.pi μ) (wignerVarianceMatrix (Measure.pi μ)) z x i‖ ≤
      (6 + 5 * c₂ + 2 * c₃) * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  set A := hermMatrixOfUpper x
  have hA : A.IsHermitian := isHermitian_hermMatrixOfUpper x
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hNε1 : (1 : ℝ) ≤ (N : ℝ) ^ ε₁ := Real.one_le_rpow hN1 hε₁
  have hsq_pos : 0 < Real.sqrt ((N : ℝ) * z.im) := Real.sqrt_pos.mpr (by positivity)
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((N : ℝ) * z.im) := (Real.one_le_sqrt).mpr hNy
  have hinv_le : 1 / ((N : ℝ) * z.im) ≤ 1 / Real.sqrt ((N : ℝ) * z.im) := by
    refine div_le_div_of_nonneg_left zero_le_one hsq_pos ?_
    calc Real.sqrt ((N : ℝ) * z.im) ≤ Real.sqrt ((N : ℝ) * z.im) * Real.sqrt ((N : ℝ) * z.im) :=
          le_mul_of_one_le_right hsq_pos.le hsq_ge1
      _ = (N : ℝ) * z.im := Real.mul_self_sqrt (by positivity)
  have hinvN_le : 1 / (N : ℝ) ≤ 2 / Real.sqrt ((N : ℝ) * z.im) := by
    have h1 : (N : ℝ) * z.im ≤ 2 * (N : ℝ) := by nlinarith
    have h2 : Real.sqrt ((N : ℝ) * z.im) ≤ 2 * (N : ℝ) :=
      (Real.sqrt_le_sqrt h1).trans (by
        have h3 : (2 : ℝ) * N ≤ (2 * (N : ℝ)) ^ 2 := by nlinarith
        exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity)))
    rw [div_le_div_iff₀ hN_pos hsq_pos]; linarith
  have hld := mem_localLawLDEvent_iff.mp hx
  have hsum2 := sum_norm_minorRes_erase_sq_le hA hz hNy hG i
  have hdiag_sq : ∑ a ∈ Finset.univ.erase i, ‖bMinRes A {i} z a a‖ ^ 2 ≤ 3 * (N : ℝ) / z.im :=
    (Finset.sum_le_sum fun a ha ↦ Finset.single_le_sum
      (f := fun b ↦ ‖bMinRes A {i} z a b‖ ^ 2) (fun _ _ ↦ sq_nonneg _) ha).trans hsum2
  have hoff_sq : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
      ‖bMinRes A {i} z a b‖ ^ 2 ≤ 3 * (N : ℝ) / z.im :=
    (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset a (Finset.univ.erase i)) fun _ _ _ ↦ sq_nonneg _).trans hsum2
  have hsqrt_bd : (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * Real.sqrt (3 * (N : ℝ) / z.im) ≤
      2 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by
    have h3le : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hrew : (N : ℝ)⁻¹ * Real.sqrt (3 * (N : ℝ) / z.im) =
        Real.sqrt 3 / Real.sqrt ((N : ℝ) * z.im) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_mul hN_pos.le]
      field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne', (Real.sqrt_pos.mpr hz).ne']
      exact Real.sq_sqrt hN_pos.le
    calc (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * Real.sqrt (3 * (N : ℝ) / z.im)
        = (N : ℝ) ^ ε₁ * ((N : ℝ)⁻¹ * Real.sqrt (3 * (N : ℝ) / z.im)) := by ring
      _ = (N : ℝ) ^ ε₁ * (Real.sqrt 3 / Real.sqrt ((N : ℝ) * z.im)) := by rw [hrew]
      _ ≤ (N : ℝ) ^ ε₁ * (2 / Real.sqrt ((N : ℝ) * z.im)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3le hsq_pos.le) (by positivity)
      _ = 2 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by ring
  have hfl : ‖fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ ≤
      6 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by
    rw [fluctOp_neg_inv_diag_eq μ hz hmean hLp i x]
    have h1 : ‖-A i i‖ ≤ 2 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by
      rw [norm_neg]
      have hsqz : Real.sqrt z.im ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
      calc ‖A i i‖ ≤ (N : ℝ) ^ ε₁ / Real.sqrt N := hld.1 i i
        _ = (N : ℝ) ^ ε₁ * Real.sqrt z.im / Real.sqrt ((N : ℝ) * z.im) := by
            rw [Real.sqrt_mul hN_pos.le]
            field_simp [(Real.sqrt_pos.mpr hN_pos).ne', (Real.sqrt_pos.mpr hz).ne']
        _ ≤ (N : ℝ) ^ ε₁ * 2 / Real.sqrt ((N : ℝ) * z.im) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqz (by positivity)) hsq_pos.le
        _ = 2 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by ring
    have h2 : ‖∑ a ∈ Finset.univ.erase i,
          ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes A {i} z a a‖ ≤
        2 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) :=
      (hld.2.2.1 i).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiag_sq)
        (by positivity)).trans hsqrt_bd)
    have h3 : ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          A i a * bMinRes A {i} z a b * A b i‖ ≤
        2 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) :=
      (hld.2.2.2.1 i).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hoff_sq)
        (by positivity)).trans hsqrt_bd)
    calc _ ≤ ‖-A i i‖ +
            ‖∑ a ∈ Finset.univ.erase i,
              ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes A {i} z a a‖ +
            ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
              A i a * bMinRes A {i} z a b * A b i‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) +
            2 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) +
            2 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) :=
          add_le_add (add_le_add h1 h2) h3
      _ = 6 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by ring
  have hsd : ‖schurDefect S z x i‖ ≤ 5 * c₂ * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by
    rw [schurDefect_def]
    have hGii_le2 : ‖(A - z • 1)⁻¹ i i‖ ≤ 2 := by
      have hm1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
      have htri := norm_add_le ((A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z)
        (resolventTransform (semicircleReal 0 1) z)
      rw [sub_add_cancel] at htri; linarith [hG i]
    have ht1 : ‖(S i i : ℂ) * (A - z • 1)⁻¹ i i‖ ≤ 4 * c₂ / Real.sqrt ((N : ℝ) * z.im) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (wignerVarianceMatrix_nonneg ν i i)]
      calc S i i * ‖(A - z • 1)⁻¹ i i‖ ≤ (c₂ / N) * 2 :=
            mul_le_mul (hS_hi i i) hGii_le2 (norm_nonneg _) (by positivity)
        _ = 2 * c₂ * (1 / (N : ℝ)) := by ring
        _ ≤ 2 * c₂ * (2 / Real.sqrt ((N : ℝ) * z.im)) :=
            mul_le_mul_of_nonneg_left hinvN_le (by positivity)
        _ = 4 * c₂ / Real.sqrt ((N : ℝ) * z.im) := by ring
    have ht2 : ‖∑ a ∈ Finset.univ.erase i, (S i a : ℂ) *
          ((A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ i a / (A - z • 1)⁻¹ i i)‖ ≤
        c₂ / Real.sqrt ((N : ℝ) * z.im) := by
      calc _ ≤ ∑ a ∈ Finset.univ.erase i,
              ‖(S i a : ℂ) * ((A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ i a / (A - z • 1)⁻¹ i i)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a ∈ Finset.univ.erase i,
              (c₂ / N) * ‖(A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ i a / (A - z • 1)⁻¹ i i‖ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (wignerVarianceMatrix_nonneg ν i a)]
            exact mul_le_mul_of_nonneg_right (hS_hi i a) (norm_nonneg _)
        _ = (c₂ / N) * ∑ a ∈ Finset.univ.erase i,
              ‖(A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ i a / (A - z • 1)⁻¹ i i‖ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (c₂ / N) * (1 / z.im) :=
            mul_le_mul_of_nonneg_left (sum_norm_rankOne_update_le hA hz i) (by positivity)
        _ = c₂ * (1 / ((N : ℝ) * z.im)) := by ring
        _ ≤ c₂ * (1 / Real.sqrt ((N : ℝ) * z.im)) := mul_le_mul_of_nonneg_left hinv_le hc₂
        _ = c₂ / Real.sqrt ((N : ℝ) * z.im) := by ring
    have hsum_le : ‖(S i i : ℂ) * (A - z • 1)⁻¹ i i +
          ∑ a ∈ Finset.univ.erase i, (S i a : ℂ) *
            ((A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ i a / (A - z • 1)⁻¹ i i)‖ ≤
        5 * c₂ / Real.sqrt ((N : ℝ) * z.im) := by
      calc _ ≤ ‖(S i i : ℂ) * (A - z • 1)⁻¹ i i‖ +
              ‖∑ a ∈ Finset.univ.erase i, (S i a : ℂ) *
                ((A - z • 1)⁻¹ a i * (A - z • 1)⁻¹ i a / (A - z • 1)⁻¹ i i)‖ := norm_add_le _ _
        _ ≤ 4 * c₂ / Real.sqrt ((N : ℝ) * z.im) + c₂ / Real.sqrt ((N : ℝ) * z.im) :=
            add_le_add ht1 ht2
        _ = 5 * c₂ / Real.sqrt ((N : ℝ) * z.im) := by ring
    calc _ ≤ 5 * c₂ / Real.sqrt ((N : ℝ) * z.im) := hsum_le
      _ ≤ 5 * c₂ * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by
          refine div_le_div_of_nonneg_right ?_ hsq_pos.le
          exact le_mul_of_one_le_right (by positivity) hNε1
  have hrow_err : ‖((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) *
        resolventTransform (semicircleReal 0 1) z‖ ≤
      2 * c₃ * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hm1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
    calc |∑ j : Fin N, S i j - 1| * ‖resolventTransform (semicircleReal 0 1) z‖
        ≤ (c₃ / N) * 1 := mul_le_mul (hS_row i) hm1 (norm_nonneg _) (by positivity)
      _ = c₃ * (1 / (N : ℝ)) := by ring
      _ ≤ c₃ * (2 / Real.sqrt ((N : ℝ) * z.im)) := mul_le_mul_of_nonneg_left hinvN_le hc₃
      _ = 2 * c₃ / Real.sqrt ((N : ℝ) * z.im) := by ring
      _ ≤ 2 * c₃ * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by
          refine div_le_div_of_nonneg_right ?_ hsq_pos.le
          exact le_mul_of_one_le_right (by positivity) hNε1
  rw [schurError_def]
  have htri : ‖-fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x +
        schurDefect S z x i -
        ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * resolventTransform (semicircleReal 0 1) z‖ ≤
      ‖fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ +
      ‖schurDefect S z x i‖ +
      ‖((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * resolventTransform (semicircleReal 0 1) z‖ := by
    have h1 := norm_sub_le
      (-fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x + schurDefect S z x i)
      (((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * resolventTransform (semicircleReal 0 1) z)
    have h2 := norm_add_le
      (-fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x) (schurDefect S z x i)
    rw [norm_neg] at h2; linarith
  calc _ ≤ 6 * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) +
            5 * c₂ * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) +
            2 * c₃ * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by linarith
    _ = (6 + 5 * c₂ + 2 * c₃) * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im) := by ring

/-- **Universal generalized-Wigner Schur contraction**: everywhere on `[-4, 4] × (0, 2]` (including
right up to the spectral edges `±2`), if `max_j ‖G_{jj} - m_sc(z)‖ ≤ z.im / 400` and
`c₃ / N ≤ z.im / 200`, then `max_j ‖G_{jj} - m_sc(z)‖ ≤ (400 / z.im) * max_j ‖Z'_j‖`. -/
theorem mesoscopic_schur_contraction {N : ℕ} (hN : 1 ≤ N)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    {z : ℂ} (hre : |z.re| ≤ 4) (hz : 0 < z.im) (hy : z.im ≤ 2)
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    {c₃ B : ℝ} (hc₃ : c₃ / (N : ℝ) ≤ z.im / 200)
    (hS_row : ∀ a : Fin N, |∑ b : Fin N, wignerVarianceMatrix (Measure.pi μ) a b - 1| ≤ c₃ / N)
    {x : BUpIdx N → ℂ}
    (hpre : ∀ j : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z‖ ≤
        z.im / 400)
    (hZ : ∀ j : Fin N,
      ‖schurError (Measure.pi μ) (wignerVarianceMatrix (Measure.pi μ)) z x j‖ ≤ B) :
    ∀ j : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z‖ ≤
        400 * B / z.im := by
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  set m := resolventTransform (semicircleReal 0 1) z
  let u : Fin N → ℂ := fun j ↦ (hermMatrixOfUpper x - z • 1)⁻¹ j j - m
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖u j‖) hne
  set M : ℝ := ‖u i‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hM_le : M ≤ z.im / 400 := hpre i
  have hM_le1 : M ≤ 1 := hM_le.trans (by linarith)
  have hm1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hm2 : ‖m‖ ^ 2 ≤ 1 - z.im / 49 := norm_sq_resolventTransform_semicircleReal_le hre hz hy
  have hrow_sum : ∑ j : Fin N, S i j ≤ 1 + z.im / 200 := by
    linarith [(abs_le.mp (hS_row i)).2]
  have hSu_le : ‖∑ j : Fin N, (S i j : ℂ) * u j‖ ≤ (1 + z.im / 200) * M := by
    calc ‖∑ j : Fin N, (S i j : ℂ) * u j‖
        ≤ ∑ j : Fin N, ‖(S i j : ℂ) * u j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, S i j * M := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (wignerVarianceMatrix_nonneg ν i j)]
          exact mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j))
            (wignerVarianceMatrix_nonneg ν i j)
      _ = (∑ j : Fin N, S i j) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + z.im / 200) * M := mul_le_mul_of_nonneg_right hrow_sum hM_nn
  have heq := schur_vectorSemicircle_eq μ hz hmean hLp x i
  dsimp only at heq
  have hui_eq : u i = m ^ 2 * (∑ j : Fin N, (S i j : ℂ) * u j) +
      m * u i * (∑ j : Fin N, (S i j : ℂ) * u j) -
      m * (m + u i) * schurError ν S z x i := by
    linear_combination heq
  have ht1 : ‖m ^ 2 * (∑ j : Fin N, (S i j : ℂ) * u j)‖ ≤ (1 - z.im / 100) * M := by
    rw [norm_mul, norm_pow]
    have hprod : ‖m‖ ^ 2 * (1 + z.im / 200) ≤ 1 - z.im / 100 := by
      have h1 : ‖m‖ ^ 2 * (1 + z.im / 200) ≤ (1 - z.im / 49) * (1 + z.im / 200) :=
        mul_le_mul_of_nonneg_right hm2 (by positivity)
      nlinarith [sq_nonneg z.im]
    calc ‖m‖ ^ 2 * ‖∑ j : Fin N, (S i j : ℂ) * u j‖
        ≤ ‖m‖ ^ 2 * ((1 + z.im / 200) * M) := mul_le_mul_of_nonneg_left hSu_le (sq_nonneg _)
      _ = (‖m‖ ^ 2 * (1 + z.im / 200)) * M := by ring
      _ ≤ (1 - z.im / 100) * M := mul_le_mul_of_nonneg_right hprod hM_nn
  have ht2 : ‖m * u i * (∑ j : Fin N, (S i j : ℂ) * u j)‖ ≤ (z.im / 200) * M := by
    rw [norm_mul, norm_mul]
    have h1 : ‖m‖ * M * ‖∑ j : Fin N, (S i j : ℂ) * u j‖ ≤ 2 * M ^ 2 := by
      calc ‖m‖ * M * ‖∑ j : Fin N, (S i j : ℂ) * u j‖
          ≤ 1 * M * ((1 + z.im / 200) * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hm1 hM_nn) hSu_le (norm_nonneg _) (by positivity)
        _ = (1 + z.im / 200) * M ^ 2 := by ring
        _ ≤ 2 * M ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    nlinarith
  have ht3 : ‖m * (m + u i) * schurError ν S z x i‖ ≤ 2 * B := by
    rw [norm_mul, norm_mul]
    have hmu : ‖m + u i‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    calc ‖m‖ * ‖m + u i‖ * ‖schurError ν S z x i‖
        ≤ 1 * 2 * B :=
          mul_le_mul (mul_le_mul hm1 hmu (norm_nonneg _) zero_le_one) (hZ i) (norm_nonneg _)
            (by positivity)
      _ = 2 * B := by ring
  have hM_tri : M ≤ (1 - z.im / 100) * M + (z.im / 200) * M + 2 * B := by
    have h := congrArg norm hui_eq
    have h1 := norm_sub_le
      (m ^ 2 * (∑ j : Fin N, (S i j : ℂ) * u j) + m * u i * (∑ j : Fin N, (S i j : ℂ) * u j))
      (m * (m + u i) * schurError ν S z x i)
    have h2 := norm_add_le
      (m ^ 2 * (∑ j : Fin N, (S i j : ℂ) * u j))
      (m * u i * (∑ j : Fin N, (S i j : ℂ) * u j))
    linarith
  have hM_bd : M ≤ 400 * B / z.im := by
    rw [le_div_iff₀ hz]; linarith
  intro j
  exact (himax j (Finset.mem_univ j)).trans hM_bd

private def mesXGrid (M_y : ℕ) (k : Fin (2 * (4 * M_y) + 1)) : ℝ :=
  -4 + 4 * (k.val : ℝ) / ((4 * M_y : ℕ) : ℝ)

private def mesYGrid (N M_y : ℕ) (j : Fin (M_y + 1)) : ℝ :=
  1 - (j.val : ℝ) * (1 - (N : ℝ) ^ (-(1 / 10 : ℝ))) / (M_y : ℝ)

private def mesZGrid (N M_y : ℕ)
    (p : Fin (2 * (4 * M_y) + 1) × Fin (M_y + 1)) : ℂ :=
  ⟨mesXGrid M_y p.1, mesYGrid N M_y p.2⟩

private lemma mesXGrid_abs_le {M_y : ℕ} (hMy : 1 ≤ M_y) (k : Fin (2 * (4 * M_y) + 1)) :
    |mesXGrid M_y k| ≤ 4 := by
  have hk : (k.val : ℝ) ≤ 2 * ((4 * M_y : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hMx_pos : (0 : ℝ) < ((4 * M_y : ℕ) : ℝ) := by positivity
  dsimp only [mesXGrid]
  have h1 : 0 ≤ 4 * (k.val : ℝ) / ((4 * M_y : ℕ) : ℝ) := by positivity
  have h2 : 4 * (k.val : ℝ) / ((4 * M_y : ℕ) : ℝ) ≤ 8 := by
    rw [div_le_iff₀ hMx_pos]; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma mesYGrid_ge {N M_y : ℕ} (hN : 1 ≤ N) (hMy : 1 ≤ M_y) (j : Fin (M_y + 1)) :
    (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ mesYGrid N M_y j := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hη_le1 : (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hMy_pos : (0 : ℝ) < M_y := Nat.cast_pos.mpr hMy
  have hj : (j.val : ℝ) ≤ M_y := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  dsimp only [mesYGrid]
  have h1 : (j.val : ℝ) * (1 - (N : ℝ) ^ (-(1 / 10 : ℝ))) / (M_y : ℝ) ≤
      1 - (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
    rw [div_le_iff₀ hMy_pos]; nlinarith
  linarith

private lemma mesYGrid_le_one {N M_y : ℕ} (hN : 1 ≤ N) (hMy : 1 ≤ M_y) (j : Fin (M_y + 1)) :
    mesYGrid N M_y j ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hη_le1 : (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hMy_pos : (0 : ℝ) < M_y := Nat.cast_pos.mpr hMy
  dsimp only [mesYGrid]
  have h1 : 0 ≤ (j.val : ℝ) * (1 - (N : ℝ) ^ (-(1 / 10 : ℝ))) / (M_y : ℝ) :=
    div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) j.val]) hMy_pos.le
  linarith

private lemma mesoscopic_grid_diag_of_events {N M_y : ℕ} (hN_8192 : (8192 : ℝ) ≤ N)
    (hMy1 : 1 ≤ M_y) (hMy_ge : Real.sqrt N ≤ (M_y : ℝ))
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp2 : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    {c₂ c₃ : ℝ} (hc₂_nn : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hN_c3 : 200 * c₃ + 1 ≤ (N : ℝ) ^ (9 / 10 : ℝ))
    (hN_err : 2 * (400 * (6 + 5 * c₂ + 2 * c₃)) + 1 ≤ (N : ℝ) ^ (14 / 100 : ℝ))
    (hN_th : 800 ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (hS_hi : ∀ a b : Fin N, wignerVarianceMatrix (Measure.pi μ) a b ≤ c₂ / N)
    (hS_row : ∀ a : Fin N, |∑ b : Fin N, wignerVarianceMatrix (Measure.pi μ) a b - 1| ≤ c₃ / N)
    {x : BUpIdx N → ℂ}
    (hx_mac : ∀ k : Fin (2 * (4 * M_y) + 1), ∀ i : Fin N,
      ‖(hermMatrixOfUpper x - (⟨mesXGrid M_y k, 1⟩ : ℂ) • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) ⟨mesXGrid M_y k, 1⟩‖ ≤
        (N : ℝ) ^ (1 / 10 : ℝ) * localLawPsi N ⟨mesXGrid M_y k, 1⟩)
    (hx_ld : ∀ p : Fin (2 * (4 * M_y) + 1) × Fin (M_y + 1),
      x ∈ localLawLDEvent (mesZGrid N M_y p) (1 / 100) (wignerVarianceMatrix (Measure.pi μ)))
    (k : Fin (2 * (4 * M_y) + 1)) (j : Fin (M_y + 1)) (i : Fin N) :
    ‖(hermMatrixOfUpper x - mesZGrid N M_y (k, j) • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) (mesZGrid N M_y (k, j))‖ ≤
      (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  have hN_ge1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hMy_pos : (0 : ℝ) < M_y := Nat.cast_pos.mpr hMy1
  let η : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  have hη_le1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  let A := hermMatrixOfUpper x
  have hA : A.IsHermitian := isHermitian_hermMatrixOfUpper x
  let C_err : ℝ := 400 * (6 + 5 * c₂ + 2 * c₃)
  suffices hnat : ∀ n : ℕ, (hn : n < M_y + 1) → ∀ i : Fin N,
      ‖(A - mesZGrid N M_y (k, ⟨n, hn⟩) • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) (mesZGrid N M_y (k, ⟨n, hn⟩))‖ ≤
        (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)) by
    exact hnat j.val j.isLt i
  intro n
  induction n with
  | zero =>
    intro hn i
    set z0 : ℂ := ⟨mesXGrid M_y k, 1⟩
    have hz0 : mesZGrid N M_y (k, ⟨0, hn⟩) = z0 := by
      apply Complex.ext <;> simp [z0, mesZGrid, mesYGrid]
    rw [hz0]
    have hmac := hx_mac k i
    have hpsi : localLawPsi N z0 ≤ 3 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [localLawPsi_def]
      have hz0_im : z0.im = 1 := rfl
      rw [hz0_im]
      have h0 : (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow]
      have him1 : (resolventTransform (semicircleReal 0 1) z0).im ≤ 1 :=
        im_resolventTransform_semicircleReal_zero_one_le_one (by norm_num)
      have h1 : Real.sqrt ((resolventTransform (semicircleReal 0 1) z0).im /
          ((N : ℝ) * 1)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [mul_one, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
        refine Real.sqrt_le_sqrt ?_
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) him1
      have h2 : ((N : ℝ) * 1)⁻¹ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [mul_one, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      linarith
    have hsmall : 3 * (N : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have h6_le : (6 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
        have h1 : (6 : ℝ) ^ (5 : ℕ) ≤ N := by linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        have h3 : ((6 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 6 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have hmul := mul_le_mul_of_nonneg_right h6_le
        (Real.rpow_nonneg hN_pos.le (-(2 / 5 : ℝ)))
      rw [← Real.rpow_add hN_pos, show (1 / 5 : ℝ) + -(2 / 5) = -(1 / 5) by ring] at hmul
      linarith
    calc _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) * localLawPsi N z0 := hmac
      _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) * (3 * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpsi (by positivity)
      _ = 3 * ((N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 3 * (N : ℝ) ^ (-(2 / 5 : ℝ)) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := hsmall
  | succ n ih =>
    intro hn
    have hn' : n < M_y + 1 := Nat.lt_of_succ_lt hn
    set z_prev := mesZGrid N M_y (k, ⟨n, hn'⟩)
    set z_curr := mesZGrid N M_y (k, ⟨n + 1, hn⟩)
    have hprev := ih hn'
    have hy_prev : η ≤ z_prev.im := mesYGrid_ge hN_ge1 hMy1 ⟨n, hn'⟩
    have hy_curr : η ≤ z_curr.im := mesYGrid_ge hN_ge1 hMy1 ⟨n + 1, hn⟩
    have hy_curr1 : z_curr.im ≤ 1 := mesYGrid_le_one hN_ge1 hMy1 ⟨n + 1, hn⟩
    have hdist_z : ‖z_curr - z_prev‖ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hre_eq : (z_curr - z_prev).re = 0 := by simp [z_curr, z_prev, mesZGrid]
      have him_eq : (z_curr - z_prev).im = -(1 - η) / (M_y : ℝ) := by
        simp only [z_curr, z_prev, mesZGrid, mesYGrid, Complex.sub_im, Nat.cast_add, Nat.cast_one]
        ring
      have hnorm : ‖z_curr - z_prev‖ = |(z_curr - z_prev).im| := by
        rw [Complex.norm_def, Complex.normSq_apply, hre_eq]
        simp [Real.sqrt_mul_self_eq_abs]
      rw [hnorm, him_eq, abs_div, abs_neg, abs_of_nonneg (sub_nonneg.mpr hη_le1),
        abs_of_pos hMy_pos, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
      exact (div_le_div_of_nonneg_right (by linarith) hMy_pos.le).trans
        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hN_pos) hMy_ge)
    have hlip_bd : ‖z_curr - z_prev‖ / (z_curr.im * z_prev.im) ≤ (N : ℝ) ^ (-(3 / 10 : ℝ)) := by
      have hη2 : η ^ 2 = (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
        dsimp only [η]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
        congr 1; push_cast; ring
      calc ‖z_curr - z_prev‖ / (z_curr.im * z_prev.im)
          ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) / (η * η) :=
            div_le_div₀ (by positivity) hdist_z (by positivity)
              (mul_le_mul hy_curr hy_prev hη_pos.le (lt_of_lt_of_le hη_pos hy_curr).le)
        _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) / (N : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [← sq, hη2]
        _ = (N : ℝ) ^ (-(3 / 10 : ℝ)) := by
            rw [← Real.rpow_sub hN_pos]; congr 1; ring
    have hpre_curr : ∀ j : Fin N,
        ‖(A - z_curr • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z_curr‖ ≤
          z_curr.im / 400 := fun j ↦ by
      have hlipG : ‖(A - z_curr • 1)⁻¹ j j - (A - z_prev • 1)⁻¹ j j‖ ≤
          (N : ℝ) ^ (-(3 / 10 : ℝ)) := by
        have h := norm_minorRes_sub_le hA ∅ (lt_of_lt_of_le hη_pos hy_curr)
          (lt_of_lt_of_le hη_pos hy_prev) j j
        rw [bMinRes_empty, bMinRes_empty] at h
        exact h.trans hlip_bd
      have hlipm : ‖resolventTransform (semicircleReal 0 1) z_curr -
          resolventTransform (semicircleReal 0 1) z_prev‖ ≤ (N : ℝ) ^ (-(3 / 10 : ℝ)) :=
        (bulk_norm_resTrans_scReal_sub_le (lt_of_lt_of_le hη_pos hy_curr)
          (lt_of_lt_of_le hη_pos hy_prev)).trans hlip_bd
      have hstep : ‖(A - z_curr • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z_curr‖ ≤
          (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)) + 2 * (N : ℝ) ^ (-(3 / 10 : ℝ)) := by
        have heq : (A - z_curr • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z_curr =
            ((A - z_prev • 1)⁻¹ j j - resolventTransform (semicircleReal 0 1) z_prev) +
            ((A - z_curr • 1)⁻¹ j j - (A - z_prev • 1)⁻¹ j j) -
            (resolventTransform (semicircleReal 0 1) z_curr -
              resolventTransform (semicircleReal 0 1) z_prev) := by ring
        rw [heq]
        exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (by linarith [hprev j, hlipG, hlipm])
      have h4_le : 2 * (N : ℝ) ^ (-(3 / 10 : ℝ)) ≤ (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
        have h1 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := (by norm_num : (4 : ℝ) ≤ 800).trans hN_th
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le (-(3 / 10 : ℝ)))
        rw [← Real.rpow_add hN_pos, show (1 / 10 : ℝ) + -(3 / 10) = -(1 / 5) by ring] at hmul
        linarith
      have h400 : (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ η / 400 := by
        have h1 : (400 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
          (by norm_num : (400 : ℝ) ≤ 800).trans hN_th
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le (-(1 / 5 : ℝ)))
        rw [← Real.rpow_add hN_pos, show (1 / 10 : ℝ) + -(1 / 5) = -(1 / 10) by ring] at hmul
        dsimp only [η]; linarith
      linarith
    have hNy_curr : 1 ≤ (N : ℝ) * z_curr.im := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      have h2 : (N : ℝ) * η = (N : ℝ) ^ (9 / 10 : ℝ) := by
        calc (N : ℝ) * η = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
              rw [Real.rpow_one]
          _ = (N : ℝ) ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      nlinarith [mul_le_mul_of_nonneg_left hy_curr hN_pos.le]
    have hc3_curr : c₃ / (N : ℝ) ≤ z_curr.im / 200 := by
      have h1 : 200 * c₃ ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by linarith
      have h2 : (N : ℝ) * η = (N : ℝ) ^ (9 / 10 : ℝ) := by
        calc (N : ℝ) * η = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
              rw [Real.rpow_one]
          _ = (N : ℝ) ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      have h3 : c₃ / (N : ℝ) ≤ η / 200 := by
        rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
      linarith
    have hZ_curr : ∀ j : Fin N,
        ‖schurError (Measure.pi μ) (wignerVarianceMatrix (Measure.pi μ)) z_curr x j‖ ≤
          (6 + 5 * c₂ + 2 * c₃) * (N : ℝ) ^ (1 / 100 : ℝ) /
            Real.sqrt ((N : ℝ) * z_curr.im) := fun j ↦
      norm_schurError_le_of_localLawLDEvent hN_ge1 μ (lt_of_lt_of_le hη_pos hy_curr)
        (hy_curr1.trans (by norm_num)) hNy_curr hmean hLp2 hc₂_nn hc₃ (by norm_num) hS_hi
        hS_row (hx_ld (k, ⟨n + 1, hn⟩)) (fun r ↦ (hpre_curr r).trans (by linarith)) j
    have hcon := mesoscopic_schur_contraction hN_ge1 μ (mesXGrid_abs_le hMy1 k)
      (lt_of_lt_of_le hη_pos hy_curr) (hy_curr1.trans (by norm_num)) hmean hLp2 hc3_curr
      hS_row hpre_curr hZ_curr
    intro i
    have hi_bd := hcon i
    have hfinal : 400 * ((6 + 5 * c₂ + 2 * c₃) * (N : ℝ) ^ (1 / 100 : ℝ) /
          Real.sqrt ((N : ℝ) * z_curr.im)) / z_curr.im ≤
        (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have hy32 : (N : ℝ) ^ (-(3 / 20 : ℝ)) ≤ Real.sqrt z_curr.im * z_curr.im := by
        have h1 : Real.sqrt η * η = (N : ℝ) ^ (-(3 / 20 : ℝ)) := by
          dsimp only [η]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
          congr 1; ring
        rw [← h1]
        exact mul_le_mul (Real.sqrt_le_sqrt hy_curr) hy_curr hη_pos.le (Real.sqrt_nonneg _)
      have hrew : 400 * ((6 + 5 * c₂ + 2 * c₃) * (N : ℝ) ^ (1 / 100 : ℝ) /
            Real.sqrt ((N : ℝ) * z_curr.im)) / z_curr.im =
          C_err * (N : ℝ) ^ (1 / 100 : ℝ) /
            (Real.sqrt N * (Real.sqrt z_curr.im * z_curr.im)) := by
        rw [Real.sqrt_mul hN_pos.le]; dsimp only [C_err]; ring
      rw [hrew]
      have hden_ge : (N : ℝ) ^ (7 / 20 : ℝ) ≤
          Real.sqrt N * (Real.sqrt z_curr.im * z_curr.im) := by
        have h1 : Real.sqrt N * (N : ℝ) ^ (-(3 / 20 : ℝ)) = (N : ℝ) ^ (7 / 20 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; congr 1; ring
        rw [← h1]; exact mul_le_mul_of_nonneg_left hy32 (Real.sqrt_nonneg _)
      have hpow1 : C_err * (N : ℝ) ^ (1 / 100 : ℝ) / (N : ℝ) ^ (7 / 20 : ℝ) =
          C_err * (N : ℝ) ^ (-(34 / 100 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_sub hN_pos]; congr 2; ring
      have hpow2 : C_err * (N : ℝ) ^ (-(34 / 100 : ℝ)) ≤
          (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
        have h1 : 2 * C_err ≤ (N : ℝ) ^ (14 / 100 : ℝ) := by dsimp only [C_err]; linarith
        have hmul := mul_le_mul_of_nonneg_right h1
          (Real.rpow_nonneg hN_pos.le (-(34 / 100 : ℝ)))
        rw [← Real.rpow_add hN_pos,
          show (14 / 100 : ℝ) + -(34 / 100) = -(1 / 5) by ring] at hmul
        linarith
      calc _ ≤ C_err * (N : ℝ) ^ (1 / 100 : ℝ) / (N : ℝ) ^ (7 / 20 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = C_err * (N : ℝ) ^ (-(34 / 100 : ℝ)) := hpow1
        _ ≤ (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := hpow2
    exact hi_bd.trans hfinal

private lemma mesoscopic_interp_of_grid {N M_y : ℕ} (hN_ge1 : 1 ≤ N)
    (hMy1 : 1 ≤ M_y) (hMy_ge : Real.sqrt N ≤ (M_y : ℝ))
    (hN_th : 800 ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hgrid : ∀ (k : Fin (2 * (4 * M_y) + 1)) (j : Fin (M_y + 1)) (i : Fin N),
      ‖(A - mesZGrid N M_y (k, j) • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) (mesZGrid N M_y (k, j))‖ ≤
        (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)))
    {z : ℂ} (hre : |z.re| ≤ 4) (hy_lo : (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ z.im) (hy_hi : z.im ≤ 1) :
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hMy_pos : (0 : ℝ) < M_y := Nat.cast_pos.mpr hMy1
  let η : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  have hη_le1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  let M_x : ℕ := 4 * M_y
  have hMx_pos : (0 : ℝ) < M_x := by dsimp only [M_x]; positivity
  have hre' := abs_le.mp hre
  let kNat : ℕ := min (2 * M_x) (Nat.floor ((z.re + 4) * (M_x : ℝ) / 4))
  let jNat : ℕ := min M_y (Nat.floor ((1 - z.im) * (M_y : ℝ) / (1 - η)))
  let k0 : Fin (2 * M_x + 1) := ⟨kNat, Nat.lt_succ_of_le (min_le_left _ _)⟩
  let j0 : Fin (M_y + 1) := ⟨jNat, Nat.lt_succ_of_le (min_le_left _ _)⟩
  set z0 := mesZGrid N M_y (k0, j0)
  have hx_near : |z.re - mesXGrid M_y k0| ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have ht_nn : 0 ≤ (z.re + 4) * (M_x : ℝ) / 4 :=
      div_nonneg (mul_nonneg (by linarith) hMx_pos.le) (by norm_num)
    have ht_le : (z.re + 4) * (M_x : ℝ) / 4 ≤ (2 * M_x : ℕ) := by
      push_cast; rw [div_le_iff₀ (by norm_num)]; nlinarith
    have hk_eq : kNat = Nat.floor ((z.re + 4) * (M_x : ℝ) / 4) :=
      min_eq_right (Nat.floor_le_of_le ht_le)
    have hfl1 : (kNat : ℝ) ≤ (z.re + 4) * (M_x : ℝ) / 4 := by
      rw [hk_eq]; exact Nat.floor_le ht_nn
    have hfl2 : (z.re + 4) * (M_x : ℝ) / 4 < (kNat : ℝ) + 1 := by
      rw [hk_eq]; exact Nat.lt_floor_add_one _
    have hdiff1 : 0 ≤ z.re - mesXGrid M_y k0 := by
      dsimp only [mesXGrid, k0]
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hfl1
      have hdiv : 4 * (kNat : ℝ) / (M_x : ℝ) ≤ z.re + 4 := by
        rw [div_le_iff₀ hMx_pos]; linarith
      linarith
    have hdiff2 : z.re - mesXGrid M_y k0 ≤ 4 / (M_x : ℝ) := by
      dsimp only [mesXGrid, k0]
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hfl2
      have hdiv : z.re + 4 ≤ 4 * ((kNat : ℝ) + 1) / (M_x : ℝ) := by
        rw [le_div_iff₀ hMx_pos]; linarith
      have hrew : 4 * ((kNat : ℝ) + 1) / (M_x : ℝ) =
          4 * (kNat : ℝ) / (M_x : ℝ) + 4 / (M_x : ℝ) := by ring
      linarith
    have h4Mx : 4 / (M_x : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [show (M_x : ℝ) = 4 * (M_y : ℝ) by dsimp only [M_x]; push_cast; ring,
        show 4 / (4 * (M_y : ℝ)) = 1 / (M_y : ℝ) by field_simp [hMy_pos.ne'],
        Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hN_pos) hMy_ge
    rw [abs_of_nonneg hdiff1]; exact hdiff2.trans h4Mx
  have hy_near : |z.im - mesYGrid N M_y j0| ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    by_cases hη_eq : η = 1
    · have h1 : z.im = 1 := by linarith
      have h2 : mesYGrid N M_y j0 = 1 := by
        dsimp only [mesYGrid]; rw [show (N : ℝ) ^ (-(1 / 10 : ℝ)) = 1 from hη_eq,
          sub_self, mul_zero, zero_div, sub_zero]
      rw [h1, h2, sub_self, abs_zero]; positivity
    · have h1η_pos : 0 < 1 - η := sub_pos.mpr (lt_of_le_of_ne hη_le1 hη_eq)
      have ht_nn : 0 ≤ (1 - z.im) * (M_y : ℝ) / (1 - η) :=
        div_nonneg (mul_nonneg (by linarith) hMy_pos.le) h1η_pos.le
      have ht_le : (1 - z.im) * (M_y : ℝ) / (1 - η) ≤ (M_y : ℝ) := by
        rw [div_le_iff₀ h1η_pos]; nlinarith
      have hj_eq : jNat = Nat.floor ((1 - z.im) * (M_y : ℝ) / (1 - η)) :=
        min_eq_right (Nat.floor_le_of_le ht_le)
      have hfl1 : (jNat : ℝ) ≤ (1 - z.im) * (M_y : ℝ) / (1 - η) := by
        rw [hj_eq]; exact Nat.floor_le ht_nn
      have hfl2 : (1 - z.im) * (M_y : ℝ) / (1 - η) < (jNat : ℝ) + 1 := by
        rw [hj_eq]; exact Nat.lt_floor_add_one _
      have hdiff1 : z.im ≤ mesYGrid N M_y j0 := by
        dsimp only [mesYGrid, j0]
        have h1 := (le_div_iff₀ h1η_pos).mp hfl1
        have h2 : (jNat : ℝ) * (1 - η) / (M_y : ℝ) ≤ 1 - z.im := by
          rw [div_le_iff₀ hMy_pos]; linarith
        linarith
      have hdiff2 : mesYGrid N M_y j0 - z.im ≤ (1 - η) / (M_y : ℝ) := by
        dsimp only [mesYGrid, j0]
        have h1 := (div_lt_iff₀ h1η_pos).mp hfl2
        have h2 : 1 - z.im ≤ ((jNat : ℝ) + 1) * (1 - η) / (M_y : ℝ) := by
          rw [le_div_iff₀ hMy_pos]; linarith
        have hrew : ((jNat : ℝ) + 1) * (1 - η) / (M_y : ℝ) =
            (jNat : ℝ) * (1 - η) / (M_y : ℝ) + (1 - η) / (M_y : ℝ) := by ring
        linarith
      have hbd : (1 - η) / (M_y : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
        exact (div_le_div_of_nonneg_right (by linarith) hMy_pos.le).trans
          (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hN_pos) hMy_ge)
      rw [abs_of_nonpos (by linarith)]; linarith
  have hz_dist : ‖z - z0‖ ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (z - z0)
    have hre_s : (z - z0).re = z.re - mesXGrid M_y k0 := rfl
    have him_s : (z - z0).im = z.im - mesYGrid N M_y j0 := rfl
    rw [hre_s, him_s] at h1; linarith
  have hy0_ge : η ≤ z0.im := mesYGrid_ge hN_ge1 hMy1 j0
  have hlip_z : ‖z - z0‖ / (z.im * z0.im) ≤ 2 * (N : ℝ) ^ (-(3 / 10 : ℝ)) := by
    have hη2 : η ^ 2 = (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
      dsimp only [η]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
      congr 1; push_cast; ring
    calc ‖z - z0‖ / (z.im * z0.im)
        ≤ (2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) / (η * η) :=
          div_le_div₀ (by positivity) hz_dist (by positivity)
            (mul_le_mul hy_lo hy0_ge hη_pos.le (lt_of_lt_of_le hη_pos hy_lo).le)
      _ = 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) / (N : ℝ) ^ (-(1 / 5 : ℝ))) := by rw [← sq, hη2]; ring
      _ = 2 * (N : ℝ) ^ (-(3 / 10 : ℝ)) := by
          rw [← Real.rpow_sub hN_pos]; congr 2; ring
  have hdiag_z : ∀ i : Fin N,
      ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ (-(1 / 5 : ℝ)) := fun i ↦ by
    have hlipG : ‖(A - z • 1)⁻¹ i i - (A - z0 • 1)⁻¹ i i‖ ≤
        2 * (N : ℝ) ^ (-(3 / 10 : ℝ)) := by
      have h := norm_minorRes_sub_le hA ∅ (lt_of_lt_of_le hη_pos hy_lo)
        (lt_of_lt_of_le hη_pos hy0_ge) i i
      rw [bMinRes_empty, bMinRes_empty] at h; exact h.trans hlip_z
    have hlipm : ‖resolventTransform (semicircleReal 0 1) z -
        resolventTransform (semicircleReal 0 1) z0‖ ≤ 2 * (N : ℝ) ^ (-(3 / 10 : ℝ)) :=
      (bulk_norm_resTrans_scReal_sub_le (lt_of_lt_of_le hη_pos hy_lo)
        (lt_of_lt_of_le hη_pos hy0_ge)).trans hlip_z
    have h4_le : 4 * (N : ℝ) ^ (-(3 / 10 : ℝ)) ≤ (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have h1 : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := (by norm_num : (8 : ℝ) ≤ 800).trans hN_th
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le (-(3 / 10 : ℝ)))
      rw [← Real.rpow_add hN_pos, show (1 / 10 : ℝ) + -(3 / 10) = -(1 / 5) by ring] at hmul
      linarith
    have heq : (A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z =
        ((A - z0 • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z0) +
        ((A - z • 1)⁻¹ i i - (A - z0 • 1)⁻¹ i i) -
        (resolventTransform (semicircleReal 0 1) z -
          resolventTransform (semicircleReal 0 1) z0) := by ring
    rw [heq]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith [hgrid k0 j0 i, hlipG, hlipm])
  have havg_eq : ((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
      resolventTransform (semicircleReal 0 1) z =
      ((N : ℂ)⁻¹) * ∑ i : Fin N,
        ((A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      one_mul]
  rw [havg_eq, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N,
          ((A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z)‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (N : ℝ) ^ (-(1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdiag_z i) (by positivity)
    _ = (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
        simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']

/-- **Mesoscopic uniform local semicircle law** on the entire rectangle
`[-4, 4] × [N ^ (-1 / 10), 1]` (including right up to the spectral edges `±2`):
`‖(N : ℂ)⁻¹ ∑_i (H ω - z • 1)⁻¹ i i - m_sc(z)‖ ≤ N ^ (-1 / 5)` outside probability `N ^ (-D)`. -/
theorem mesoscopic_uniform_local_law.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (μ_mom : ℕ → ℝ)
    {D : ℝ} (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ),
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ →
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_mom p) →
        P.real {ω : Ω | ¬ ∀ z : ℂ, |z.re| ≤ 4 → (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ z.im → z.im ≤ 1 →
          ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (-(1 / 5 : ℝ))} ≤
          (N : ℝ) ^ (-D) := by
  let q : ℕ := max 1 (Nat.ceil (50 * (D + 5)))
  have hq1 : 1 ≤ q := le_max_left _ _
  have hq_ge : 50 * (D + 5) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let M_ld : ℝ := max 1 (μ_mom (4 * q))
  have hM_ld1 : 1 ≤ M_ld := le_max_left _ _
  have hc₂_nn : 0 ≤ c₂ := hc₁.le.trans hc₂
  let C_q : ℝ := 5 * ((4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M_ld + c₂ ^ (2 * q))) *
    ((4 * q : ℝ) ^ (4 * q)))
  let C_err : ℝ := 400 * (6 + 5 * c₂ + 2 * c₃)
  obtain ⟨N_mac, hN_mac1, hN_mac⟩ := macroscopic_uniform_local_law.{u} hc₁ hc₂ hc₃ μ_mom
    (η₀ := 1 / 2) (α := 1 / 4) (Y₀ := 1) (ε := 1 / 10) (D := D + 1)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by linarith)
  obtain ⟨N_c3, hN_c3_1, hN_c3⟩ := exists_nat_rpow_le_mes (C := 200 * c₃ + 1) (δ := 9 / 10)
    (by positivity) (by norm_num)
  obtain ⟨N_err, hN_err_1, hN_err⟩ := exists_nat_rpow_le_mes (C := 2 * C_err + 1) (δ := 14 / 100)
    (by positivity) (by norm_num)
  obtain ⟨N_pr, hN_pr_1, hN_pr⟩ := exists_nat_rpow_le_mes (C := 120 * C_q + 2) (δ := 1)
    (by positivity) one_pos
  obtain ⟨N_th, hN_th_1, hN_th⟩ := exists_nat_rpow_le_mes (C := 800) (δ := 1 / 10)
    (by positivity) (by norm_num)
  let N₀ : ℕ := max (max (max N_mac N_c3) (max N_err N_pr)) (max N_th 8192)
  have hN₀1 : 1 ≤ N₀ :=
    le_trans (by omega : 1 ≤ 8192) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨N₀, hN₀1, fun N hN {Ω} _ P _ H hW hMom ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := hN₀1.trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hN_8192 : (8192 : ℝ) ≤ N :=
    Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_mac_le : N_mac ≤ N :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hN_c3_le : N_c3 ≤ N :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hN_err_le : N_err ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hN_pr_le : N_pr ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hN_th_le : N_th ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  let η : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  let M_y : ℕ := max 1 (Nat.ceil (Real.sqrt N))
  have hMy1 : 1 ≤ M_y := le_max_left _ _
  have hMy_ge : Real.sqrt N ≤ (M_y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  -- Transfer to product space `BUpIdx N → ℂ`
  let μ := upperMarginals H P
  let ν := Measure.pi μ
  let S := wignerVarianceMatrix ν
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨_, _, _, _, hmeas, _, _, _, hrow, _, hhi⟩
  have hμ_prob : ∀ e : BUpIdx N, IsProbabilityMeasure (μ e) := fun e ↦
    isProbabilityMeasure_upperMarginals hmeas e
  have hmp : MeasurePreserving (upperMap H) P ν := measurePreserving_upperMap hW
  have hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0 := integral_upperMarginals_eq_zero hW
  have hS_hi : ∀ a b : Fin N, S a b ≤ c₂ / N := fun a b ↦ by
    dsimp only [S, ν, μ]; rw [wignerVarianceMatrix_pi_upperMarginals hW]; exact hhi a b
  have hS_row : ∀ a : Fin N, |∑ b : Fin N, S a b - 1| ≤ c₃ / N := fun a ↦ by
    have heq : ∑ b : Fin N, S a b = ∑ b : Fin N, ∫ ω, ‖H ω a b‖ ^ 2 ∂P :=
      Finset.sum_congr rfl fun b _ ↦ by
        dsimp only [S, ν, μ]; exact wignerVarianceMatrix_pi_upperMarginals hW a b
    rw [heq]; exact hrow a
  have hMom_ld := upperMarginals_memLp_and_moment hN_ge1 hmeas (p := 4 * q) (M := M_ld)
    (fun i j ↦ ⟨(hMom (4 * q) (by omega) i j).1,
      (hMom (4 * q) (by omega) i j).2.trans (le_max_right _ _)⟩)
  have hLp2 : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e) := fun e ↦
    (hMom_ld e).1.mono_exponent (by
      have : (2 : ℕ) ≤ 4 * q := by omega
      exact_mod_cast this)
  let E_mac : Set Ω := {ω : Ω | ∀ z : ℂ, |z.re| ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
    (1 / 2 : ℝ) ≤ z.im → z.im ≤ 1 →
      (∀ i : Fin N,
        ‖(H ω - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
          (N : ℝ) ^ (1 / 10 : ℝ) * localLawPsi N z) ∧
      (∀ i j : Fin N, i ≠ j →
        ‖(H ω - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ (1 / 10 : ℝ) * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ (1 / 10 : ℝ) * localLawAveragedScale N z}
  let G_ld : Set (BUpIdx N → ℂ) := ⋂ p, localLawLDEvent (mesZGrid N M_y p) (1 / 100) S
  have h4le : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (4 : ℝ) ^ (4 : ℕ) ≤ N := by linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h3 : ((4 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hsub : {ω : Ω | ¬ ∀ z : ℂ, |z.re| ≤ 4 → η ≤ z.im → z.im ≤ 1 →
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (-(1 / 5 : ℝ))} ⊆
      E_macᶜ ∪ (upperMap H) ⁻¹' G_ldᶜ := by
    intro ω hω
    by_cases hm : ω ∈ E_mac
    · refine Or.inr ?_
      intro hld
      have hH_eq : hermMatrixOfUpper (upperMap H ω) = H ω :=
        hermMatrixOfUpper_upperMap hW.isHermitian ω
      have hgrid : ∀ k j i,
          ‖(H ω - mesZGrid N M_y (k, j) • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) (mesZGrid N M_y (k, j))‖ ≤
            (1 / 2) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := fun k j i ↦ by
        rw [← hH_eq]
        exact mesoscopic_grid_diag_of_events hN_8192 hMy1 hMy_ge μ hmean hLp2 hc₂_nn hc₃
          (hN_c3 N hN_c3_le) (hN_err N hN_err_le) (hN_th N hN_th_le) hS_hi hS_row
          (fun k' i' ↦ by
            rw [hH_eq]
            exact (hm ⟨mesXGrid M_y k', 1⟩ ((mesXGrid_abs_le hMy1 k').trans h4le)
              (by norm_num) le_rfl).1 i')
          (fun p ↦ Set.mem_iInter.mp hld p) k j i
      exact hω (fun z hre hy_lo hy_hi ↦
        mesoscopic_interp_of_grid hN_ge1 hMy1 hMy_ge (hN_th N hN_th_le) (hW.isHermitian ω)
          hgrid hre hy_lo hy_hi)
    · exact Or.inl hm
  have hP_mac : P.real E_macᶜ ≤ (N : ℝ) ^ (-(D + 1)) :=
    hN_mac N hN_mac_le P H hW hMom
  have hP_ld : P.real ((upperMap H) ⁻¹' G_ldᶜ) ≤ (1 / 2) * (N : ℝ) ^ (-D) := by
    have hG_meas : MeasurableSet G_ld := MeasurableSet.iInter fun p ↦
      measurableSet_localLawLDEvent
        (lt_of_lt_of_le hη_pos (mesYGrid_ge hN_ge1 hMy1 p.2)) (1 / 100) S
    rw [measureReal_def, hmp.measure_preimage hG_meas.compl.nullMeasurableSet, ← measureReal_def]
    have hcompl_eq : G_ldᶜ = ⋃ p, (localLawLDEvent (mesZGrid N M_y p) (1 / 100) S)ᶜ := by
      simp [G_ld]
    rw [hcompl_eq]
    have hunion : ν.real (⋃ p, (localLawLDEvent (mesZGrid N M_y p) (1 / 100) S)ᶜ) ≤
        ∑ p : Fin (2 * (4 * M_y) + 1) × Fin (M_y + 1),
          ν.real (localLawLDEvent (mesZGrid N M_y p) (1 / 100) S)ᶜ :=
      measureReal_iUnion_fintype_le _
    have heach : ∀ p : Fin (2 * (4 * M_y) + 1) × Fin (M_y + 1),
        ν.real (localLawLDEvent (mesZGrid N M_y p) (1 / 100) S)ᶜ ≤
          C_q * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 5)) := fun p ↦ by
      have hz_im : 0 < (mesZGrid N M_y p).im :=
        lt_of_lt_of_le hη_pos (mesYGrid_ge hN_ge1 hMy1 p.2)
      have hld_p := measureReal_localLawLDEvent_compl_le hN_ge1 hq1 μ (z := mesZGrid N M_y p)
        hz_im hmean (fun e ↦ (hMom_ld e).1) hM_ld1 hc₂_nn
        (fun e ↦ (hMom_ld e).2) hS_hi (ε₁ := 1 / 100) (by norm_num) (by norm_num)
      have hexp_le : (N : ℝ) ^ (-(2 * (q : ℝ) * (1 / 100))) ≤ (N : ℝ) ^ (-(D + 5)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      calc ν.real (localLawLDEvent (mesZGrid N M_y p) (1 / 100) S)ᶜ
          ≤ C_q * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(2 * (q : ℝ) * (1 / 100))) := by
            dsimp only [C_q, ν, S]; linarith
        _ ≤ C_q * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 5)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hcard_le :
        (Fintype.card (Fin (2 * (4 * M_y) + 1) × Fin (M_y + 1)) : ℝ) ≤ 60 * (N : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
      have hsq1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN1
      have hMy_le : (M_y : ℝ) ≤ 2 * Real.sqrt N := by
        have hceil : (Nat.ceil (Real.sqrt N) : ℝ) ≤ Real.sqrt N + 1 :=
          (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
        have hmax : (M_y : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt N) : ℝ) := by
          dsimp only [M_y]; push_cast; rfl
        rw [hmax]; exact max_le (by linarith) (by linarith)
      have h1 : ((2 * (4 * M_y) + 1 : ℕ) : ℝ) ≤ 17 * Real.sqrt N := by
        push_cast; linarith
      have h2 : ((M_y + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt N := by
        push_cast; linarith
      calc ((2 * (4 * M_y) + 1 : ℕ) : ℝ) * ((M_y + 1 : ℕ) : ℝ)
          ≤ (17 * Real.sqrt N) * (3 * Real.sqrt N) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 51 * (Real.sqrt N * Real.sqrt N) := by ring
        _ = 51 * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
        _ ≤ 60 * (N : ℝ) := by linarith
    calc ν.real (⋃ p, (localLawLDEvent (mesZGrid N M_y p) (1 / 100) S)ᶜ)
        ≤ (Fintype.card (Fin (2 * (4 * M_y) + 1) × Fin (M_y + 1)) : ℝ) *
            (C_q * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 5))) := by
          refine hunion.trans ((Finset.sum_le_sum fun p _ ↦ heach p).trans ?_)
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_refl]
      _ ≤ (60 * (N : ℝ)) * (C_q * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 5))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (60 * C_q) * (N : ℝ) ^ (-(D + 2)) := by
          have hpow : (N : ℝ) * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 5)) = (N : ℝ) ^ (-(D + 2)) := by
            rw [show (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ (3 : ℝ) by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
              ← Real.rpow_add hN_pos]; congr 1; ring
          calc (60 * (N : ℝ)) * (C_q * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 5)))
              = (60 * C_q) * ((N : ℝ) * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(D + 5))) := by ring
            _ = (60 * C_q) * (N : ℝ) ^ (-(D + 2)) := by rw [hpow]
      _ ≤ (1 / 2) * (N : ℝ) ^ (-D) := by
          have h1 : 120 * C_q ≤ (N : ℝ) ^ (1 : ℝ) := by linarith [hN_pr N hN_pr_le]
          have h2 : (N : ℝ) ^ (1 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          have hmul := mul_le_mul_of_nonneg_right (h1.trans h2)
            (Real.rpow_nonneg hN_pos.le (-(D + 2)))
          rw [← Real.rpow_add hN_pos, show (2 : ℝ) + -(D + 2) = -D by ring] at hmul
          linarith
  have hP_mac' : (N : ℝ) ^ (-(D + 1)) ≤ (1 / 2) * (N : ℝ) ^ (-D) := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le (-(D + 1)))
    rw [← Real.rpow_add hN_pos, show (1 : ℝ) + -(D + 1) = -D by ring] at hmul
    linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

end MesoscopicLocalLaw


end ProbabilityTheory

end
