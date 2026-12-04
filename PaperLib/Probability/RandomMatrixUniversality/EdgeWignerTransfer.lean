module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeSemicircleBounds
public import PaperLib.Probability.RandomMatrixUniversality.WignerEntryTruncation
public import PaperLib.Probability.RandomMatrixUniversality.GueEdgeConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Edge Semicircle Ratios and Wigner Truncation-to-Original Transfer

Under standard Lean axioms, deterministic semicircle bounds for the geometric-mesh edge bootstrap
and the
truncation-to-original transfer for joint `k`-point upper-edge eigenvalue gap probabilities:

1. **Deterministic semicircle bounds**:
   * `ProbabilityTheory.im_semicircle_ge_half_inv_of_four_mul_abs_le`
   * `ProbabilityTheory.im_semicircle_mono_ratio`
   * `ProbabilityTheory.norm_stabilityDenom_ge_sqrt_im_of_one_le`
2. **Wigner truncation transfer**:
   * `ProbabilityTheory.tendsto_edgeEigGapProb_of_trunc`
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### Part 1: Deterministic Semicircle Bounds -/
section DeterministicSemicircleBounds

private lemma semicircle_quad_eq_ewt {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (semicircleReal 0 1) z * resolventTransform (semicircleReal 0 1) z +
      z * resolventTransform (semicircleReal 0 1) z + 1 = 0 := by
  have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at h
  simpa only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] using h

/-- Lower bound `η₀⁻¹ ≤ 2 * Im m_sc(E + i η₀)` for `10 ≤ η₀` and `4 * |E| ≤ η₀`. -/
theorem im_semicircle_ge_half_inv_of_four_mul_abs_le {E η₀ : ℝ}
    (h10 : 10 ≤ η₀) (hE : 4 * |E| ≤ η₀) :
    η₀⁻¹ ≤
      2 * (resolventTransform (semicircleReal 0 1)
        ((E : ℂ) + Complex.I * (η₀ : ℂ))).im := by
  have hη₀ : 0 < η₀ := by linarith
  set z : ℂ := (E : ℂ) + Complex.I * (η₀ : ℂ)
  have hz : 0 < z.im := by simp [z, hη₀]
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hq : m * (z + m) = -1 := by linear_combination semicircle_quad_eq_ewt hz
  have hzm_im : (z + m).im = η₀ + m.im := by simp [z]
  have hzm_ge10 : 10 ≤ ‖z + m‖ := by
    have h := (le_abs_self (z + m).im).trans (Complex.abs_im_le_norm (z + m))
    linarith
  have hzm_ne : z + m ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hzm_ge10; linarith
  have hm_inv : m = -(z + m)⁻¹ := by
    refine mul_right_cancel₀ hzm_ne ?_
    rw [hq, neg_mul, inv_mul_cancel₀ hzm_ne]
  have hm_im_eq : m.im = (η₀ + m.im) / ‖z + m‖ ^ 2 := by
    have h := congrArg Complex.im hm_inv
    rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq, hzm_im] at h
    exact h.trans (by ring)
  have hm_le : ‖m‖ ≤ 1 / 10 := by
    have hmul : ‖m‖ * ‖z + m‖ = 1 := by
      simpa [norm_mul] using congrArg norm hq
    nlinarith [norm_nonneg m]
  have hz_le : ‖z‖ ≤ (5 / 4 : ℝ) * η₀ := by
    have htri := norm_add_le (E : ℂ) (Complex.I * (η₀ : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη₀.le] at htri
    linarith
  have hzm_le : ‖z + m‖ ≤ (13 / 10 : ℝ) * η₀ := by
    have htri := norm_add_le z m
    linarith
  have hzm_sq_le : ‖z + m‖ ^ 2 ≤ 2 * η₀ ^ 2 := by
    nlinarith [norm_nonneg (z + m)]
  have hzm_sq_pos : 0 < ‖z + m‖ ^ 2 := sq_pos_of_pos (by linarith)
  have hmul_lhs : η₀⁻¹ * ‖z + m‖ ^ 2 ≤ 2 * η₀ := by
    calc η₀⁻¹ * ‖z + m‖ ^ 2
        ≤ η₀⁻¹ * (2 * η₀ ^ 2) := mul_le_mul_of_nonneg_left hzm_sq_le (by positivity)
      _ = 2 * η₀ := by field_simp [hη₀.ne']
  have hmul_rhs : 2 * η₀ ≤ 2 * m.im * ‖z + m‖ ^ 2 := by
    rw [hm_im_eq]
    have hcancel :
        2 * ((η₀ + m.im) / ‖z + m‖ ^ 2) * ‖z + m‖ ^ 2 = 2 * (η₀ + m.im) := by
      field_simp [hzm_sq_pos.ne']
    linarith
  nlinarith

/-- Monotonicity of `η ↦ Im m_sc(E + i η) / η`: for `0 < η₂ ≤ η₁`,
`Im m_sc(E + i η₁) ≤ (η₁ / η₂) * Im m_sc(E + i η₂)`. -/
theorem im_semicircle_mono_ratio {E η₁ η₂ : ℝ}
    (hη₂ : 0 < η₂) (hle : η₂ ≤ η₁) :
    (resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η₁ : ℂ))).im ≤
      (η₁ / η₂) *
        (resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η₂ : ℂ))).im := by
  have hη₁ : 0 < η₁ := hη₂.trans_le hle
  set m₁ := resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η₁ : ℂ))
  set m₂ := resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η₂ : ℂ))
  have hm₁ : 0 < m₁.im :=
    im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) (by simp [hη₁])
  have hm₂ : 0 < m₂.im :=
    im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) (by simp [hη₂])
  set u₁ : ℝ := m₁.im / η₁
  set u₂ : ℝ := m₂.im / η₂
  have hu₁ : 0 < u₁ := div_pos hm₁ hη₁
  have hu₂ : 0 < u₂ := div_pos hm₂ hη₂
  have heq_ratio (η : ℝ) (hη : 0 < η) :
      let m := resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η : ℂ))
      let u := m.im / η
      u * (u + 1) * (η ^ 2 * (2 * u + 1) ^ 2 + (E ^ 2 - 4)) = 1 := by
    intro m u
    have hex := semicircle_im_exact_eq (E := E) hη
    have hm_eq : m.im = u * η := (div_mul_cancel₀ m.im hη.ne').symm
    have hmul : η ^ 2 * (u * (u + 1) * (η ^ 2 * (2 * u + 1) ^ 2 + (E ^ 2 - 4))) =
        η ^ 2 * 1 := by
      have halg : η ^ 2 * (u * (u + 1) * (η ^ 2 * (2 * u + 1) ^ 2 + (E ^ 2 - 4))) =
          (u * η) * (u * η + η) * ((2 * (u * η) + η) ^ 2 + (E ^ 2 - 4)) := by ring
      rw [halg, ← hm_eq, hex, mul_one]
    exact mul_left_cancel₀ (sq_pos_of_pos hη).ne' hmul
  have h1 : u₁ * (u₁ + 1) * (η₁ ^ 2 * (2 * u₁ + 1) ^ 2 + (E ^ 2 - 4)) = 1 :=
    heq_ratio η₁ hη₁
  have h2 : u₂ * (u₂ + 1) * (η₂ ^ 2 * (2 * u₂ + 1) ^ 2 + (E ^ 2 - 4)) = 1 :=
    heq_ratio η₂ hη₂
  have hF₂ : 0 < η₂ ^ 2 * (2 * u₂ + 1) ^ 2 + (E ^ 2 - 4) := by
    have hpos : 0 < u₂ * (u₂ + 1) := by positivity
    nlinarith
  have hu_le : u₁ ≤ u₂ := by
    by_contra hlt
    push Not at hlt
    have hA : u₂ * (u₂ + 1) < u₁ * (u₁ + 1) := by nlinarith
    have hB : η₂ ^ 2 * (2 * u₂ + 1) ^ 2 + (E ^ 2 - 4) <
        η₁ ^ 2 * (2 * u₁ + 1) ^ 2 + (E ^ 2 - 4) := by
      have hηsq : η₂ ^ 2 ≤ η₁ ^ 2 := by nlinarith
      have husq : (2 * u₂ + 1) ^ 2 < (2 * u₁ + 1) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hη₂]
    have hprod : u₂ * (u₂ + 1) * (η₂ ^ 2 * (2 * u₂ + 1) ^ 2 + (E ^ 2 - 4)) <
        u₁ * (u₁ + 1) * (η₁ ^ 2 * (2 * u₁ + 1) ^ 2 + (E ^ 2 - 4)) := by
      nlinarith [mul_pos hu₂ (show 0 < u₂ + 1 by linarith)]
    linarith
  have hmul : m₁.im = η₁ * u₁ := by simp only [u₁]; field_simp [hη₁.ne']
  rw [hmul, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hu_le hη₁.le

/-- Lower bound `√η ≤ ‖β(E + i η)‖` for `1 ≤ E`, `0 < η`. -/
theorem norm_stabilityDenom_ge_sqrt_im_of_one_le {E η : ℝ} (hE : 1 ≤ E) (hη : 0 < η) :
    Real.sqrt η ≤ ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ := by
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have hz : 0 < z.im := by simp [z, hη]
  have hsq : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 = ‖z - 2‖ * ‖z + 2‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq (a := 0) (v := 1) hz, ← norm_mul]
    congr 1; simp; ring
  have h1 : η ≤ ‖z - 2‖ := by
    have h := (le_abs_self (z - 2).im).trans (Complex.abs_im_le_norm (z - 2))
    simpa [z] using h
  have h2 : (3 : ℝ) ≤ ‖z + 2‖ := by
    have h := (le_abs_self (z + 2).re).trans (Complex.abs_re_le_norm (z + 2))
    have hre : (z + 2).re = E + 2 := by simp [z]
    linarith
  have hge : η ≤ ‖semicircleStabilityDenom 0 1 z‖ ^ 2 := by
    rw [hsq]
    have hmul : η * 3 ≤ ‖z - 2‖ * ‖z + 2‖ :=
      mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
    linarith
  exact (Real.sqrt_le_sqrt hge).trans_eq (Real.sqrt_sq (norm_nonneg _))

end DeterministicSemicircleBounds

/-! ### Part 2: Wigner Truncation-to-Original Edge Universality Transfer -/
section TruncationTransfer

private lemma gueEdgeGapProb_mono {k : ℕ} {s t : Fin k → ℝ}
    (hst : ∀ r, s r ≤ t r) (n : ℕ) :
    gueEdgeGapProb s n ≤ gueEdgeGapProb t n := by
  rw [gueEdgeGapProb_def, gueEdgeGapProb_def]
  exact measureReal_mono fun g hg r ↦ (hg r).trans (hst r)

private lemma edgeEigGapProb_eq_eigenvalues₀_ewt {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian) {k : ℕ} (s : Fin k → ℝ) {n : ℕ}
    (hn : k ≤ n + 1) :
    edgeEigGapProb P H hH s n = (P (n + 1)).real {ω | ∀ r : Fin k,
      (hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤
        2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * s r} := by
  rw [edgeEigGapProb_def]
  refine congrArg (P (n + 1)).real (Set.ext fun ω ↦ ?_)
  have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hinv : ((n + 1 : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [neg_div, Real.rpow_neg (by positivity)]
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun r ↦ ?_
  have hr : r.val < Fintype.card (Fin (n + 1)) := by simp; omega
  refine ⟨fun h ↦ ?_, fun h _ ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (h hr) (inv_nonneg.mpr hpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, hinv] at h1
    linarith
  · have h2 := mul_le_mul_of_nonneg_left (by linarith :
      (hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨r.val, hr⟩ - 2 ≤
        (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * s r) hpos.le
    rwa [← mul_assoc, ← hinv, mul_inv_cancel₀ hpos.ne', one_mul] at h2

private lemma rpow_neg_one_le_rpow_neg_two_thirds_mul {N : ℕ} (hN : 1 ≤ N)
    {c : ℝ} (hc : 0 < c) (hcN : c⁻¹ ^ 3 ≤ (N : ℝ)) :
    (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) * c := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcube : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hc_le : c⁻¹ ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h3 : (c⁻¹) ^ 3 ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := hcube.symm ▸ hcN
    by_contra hgt
    push Not at hgt
    have hpos1 : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
    have hlt3 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (c⁻¹) ^ 3 :=
      pow_lt_pow_left₀ hgt hpos1.le (by norm_num)
    linarith
  have hone_le : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * c := by
    have h := mul_le_mul_of_nonneg_right hc_le hc.le
    rwa [inv_mul_cancel₀ hc.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left hone_le (Real.rpow_pos_of_pos hNpos (-1 : ℝ)).le
  rw [mul_one, ← mul_assoc, ← Real.rpow_add hNpos] at hmul
  exact hmul.trans_eq (by congr 2; norm_num)

/-- **Wigner truncation-to-original edge universality transfer**: if the truncated Wigner
matrices `truncWignerMatrix (H N) (P N) τ` match the GUE `k`-point soft-edge limit for every
threshold vector `t : Fin k → ℝ`, then the original Wigner matrices `H N` have the same
`k`-point soft-edge limit as the complex GUE. -/
theorem tendsto_edgeEigGapProb_of_trunc
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ τ : ℝ} {μ : ℕ → ℝ} (hτ : 0 < τ)
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (hk : 1 ≤ k)
    (htrunc : ∀ t : Fin k → ℝ, ∃ L : ℝ,
      Tendsto (edgeEigGapProb P (fun N ↦ truncWignerMatrix (H N) (P N) τ)
        (fun N _ ↦ isHermitian_truncWignerMatrix (H N) (P N) τ) t) atTop (𝓝 L) ∧
      Tendsto (gueEdgeGapProb t) atTop (𝓝 L))
    (s : Fin k → ℝ) :
    ∃ L : ℝ,
      Tendsto (edgeEigGapProb P H (fun N hN ↦ (hW N hN).isHermitian) s) atTop (𝓝 L) ∧
      Tendsto (gueEdgeGapProb s) atTop (𝓝 L) := by
  let H_tr : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ :=
    fun N ↦ truncWignerMatrix (H N) (P N) τ
  let hH_tr : ∀ N, 1 ≤ N → ∀ ω, (H_tr N ω).IsHermitian :=
    fun N _ ↦ isHermitian_truncWignerMatrix (H N) (P N) τ
  let hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian :=
    fun N hN ↦ (hW N hN).isHermitian
  obtain ⟨L, _, hGUE⟩ := htrunc s
  refine ⟨L, ?_, hGUE⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hanti⟩ := gue_edgeGapProb_anticonc hk s (ε := ε / 4) (by linarith)
  let t_p : Fin k → ℝ := fun r ↦ s r + 2 * δ
  let t_m : Fin k → ℝ := fun r ↦ s r - 2 * δ
  obtain ⟨L_p, htr_p, hGUE_p⟩ := htrunc t_p
  obtain ⟨L_m, htr_m, hGUE_m⟩ := htrunc t_m
  have hLm_le_L : L_m ≤ L :=
    le_of_tendsto_of_tendsto hGUE_m hGUE (Filter.Eventually.of_forall fun n ↦
      gueEdgeGapProb_mono (fun r ↦ by dsimp [t_m]; linarith) n)
  have hL_le_Lp : L ≤ L_p :=
    le_of_tendsto_of_tendsto hGUE hGUE_p (Filter.Eventually.of_forall fun n ↦
      gueEdgeGapProb_mono (fun r ↦ by dsimp [t_p]; linarith) n)
  have hLp_sub_Lm : L_p - L_m ≤ ε / 4 :=
    le_of_tendsto (hGUE_p.sub hGUE_m) hanti
  obtain ⟨N₁, hN₁⟩ :=
    truncWignerMatrix_l2_opNorm_sub_tail hW hsym hmom hτ (D := 1) zero_lt_one
  have hev_p := (Metric.tendsto_atTop.mp htr_p) (ε / 4) (by linarith)
  have hev_m := (Metric.tendsto_atTop.mp htr_m) (ε / 4) (by linarith)
  obtain ⟨N_p, hNp⟩ := hev_p
  obtain ⟨N_m, hNm⟩ := hev_m
  let N_δ : ℕ := Nat.ceil ((2 * δ)⁻¹ ^ 3)
  let N_ε : ℕ := Nat.ceil (4 / ε) + 1
  refine ⟨max (max k N₁) (max (max N_p N_m) (max N_δ N_ε)), fun n hn ↦ ?_⟩
  have hkn : k ≤ n + 1 := by
    have : k ≤ n := (le_max_left k N₁).trans ((le_max_left _ _).trans hn)
    omega
  have hN1_le : N₁ ≤ n + 1 := by
    have : N₁ ≤ n := (le_max_right k N₁).trans ((le_max_left _ _).trans hn)
    omega
  have hNp_le : N_p ≤ n :=
    (le_max_left N_p N_m).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hNm_le : N_m ≤ n :=
    (le_max_right N_p N_m).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hNδ_le : N_δ ≤ n + 1 := by
    have : N_δ ≤ n :=
      (le_max_left N_δ N_ε).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    omega
  have hNε_le : N_ε ≤ n + 1 := by
    have : N_ε ≤ n :=
      (le_max_right N_δ N_ε).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    omega
  set N : ℕ := n + 1
  have hN1 : 1 ≤ N := Nat.succ_pos n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  set cN : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  let idx : Fin k → Fin (Fintype.card (Fin N)) := fun r ↦ ⟨r.val, by simp [N]; omega⟩
  have hsand := weyl_eigenvalues₀_prob_sandwich (P := P N)
    (hH N hN1) (hH_tr N hN1) idx (fun r ↦ 2 + cN * s r) (cN * (2 * δ))
  have hcN : (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) = cN := by
    simp only [cN, N, Nat.cast_succ]
  have heq_H : edgeEigGapProb P H hH s n =
      (P N).real {ω | ∀ r : Fin k, (hH N hN1 ω).eigenvalues₀ (idx r) ≤ 2 + cN * s r} := by
    rw [edgeEigGapProb_eq_eigenvalues₀_ewt P H hH s hkn]
    simp only [hcN]; rfl
  have heq_m : edgeEigGapProb P H_tr hH_tr t_m n =
      (P N).real {ω | ∀ r : Fin k,
        (hH_tr N hN1 ω).eigenvalues₀ (idx r) ≤ (2 + cN * s r) - cN * (2 * δ)} := by
    rw [edgeEigGapProb_eq_eigenvalues₀_ewt P H_tr hH_tr t_m hkn]
    refine congrArg (P N).real (Set.ext fun ω ↦ ?_)
    simp only [Set.mem_ofPred_eq, t_m, hcN]
    refine forall_congr' fun r ↦ ?_
    rw [show 2 + cN * (s r - 2 * δ) = 2 + cN * s r - cN * (2 * δ) by ring]
  have heq_p : edgeEigGapProb P H_tr hH_tr t_p n =
      (P N).real {ω | ∀ r : Fin k,
        (hH_tr N hN1 ω).eigenvalues₀ (idx r) ≤ (2 + cN * s r) + cN * (2 * δ)} := by
    rw [edgeEigGapProb_eq_eigenvalues₀_ewt P H_tr hH_tr t_p hkn]
    refine congrArg (P N).real (Set.ext fun ω ↦ ?_)
    simp only [Set.mem_ofPred_eq, t_p, hcN]
    refine forall_congr' fun r ↦ ?_
    rw [show 2 + cN * (s r + 2 * δ) = 2 + cN * s r + cN * (2 * δ) by ring]
  have hδ_cmp : (N : ℝ) ^ (-1 : ℝ) ≤ cN * (2 * δ) :=
    rpow_neg_one_le_rpow_neg_two_thirds_mul hN1 (by linarith)
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hNδ_le))
  have htail : (P N).real {ω | cN * (2 * δ) < ‖H N ω - H_tr N ω‖} ≤ (N : ℝ)⁻¹ := by
    have hsub : {ω | cN * (2 * δ) < ‖H N ω - H_tr N ω‖} ⊆
        {ω | (N : ℝ) ^ (-1 : ℝ) < ‖H N ω - H_tr N ω‖} :=
      fun ω hω ↦ lt_of_le_of_lt hδ_cmp hω
    calc (P N).real {ω | cN * (2 * δ) < ‖H N ω - H_tr N ω‖}
        ≤ (P N).real {ω | (N : ℝ) ^ (-1 : ℝ) < ‖H N ω - H_tr N ω‖} :=
          measureReal_mono hsub
      _ ≤ (N : ℝ) ^ (-1 : ℝ) := hN₁ N hN1_le
      _ = (N : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
  have hinv_lt : (N : ℝ)⁻¹ < ε / 4 := by
    have h4 : 4 / ε < (N : ℝ) := by
      have hceil : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
      have hcast : ((Nat.ceil (4 / ε) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNε_le
      push_cast at hcast
      linarith
    rw [div_lt_iff₀ hε] at h4
    rw [inv_lt_comm₀ hNpos (by linarith)]
    have : 4 / ε = (ε / 4)⁻¹ := by field_simp [hε.ne']
    rw [← this, div_lt_iff₀ hε]
    exact h4
  have hdist_p := Real.dist_eq (edgeEigGapProb P H_tr hH_tr t_p n) L_p ▸ hNp n hNp_le
  have hdist_m := Real.dist_eq (edgeEigGapProb P H_tr hH_tr t_m n) L_m ▸ hNm n hNm_le
  rw [abs_lt] at hdist_p hdist_m
  rw [Real.dist_eq, abs_lt]
  rw [← heq_H, ← heq_m, ← heq_p] at hsand
  constructor <;> linarith [hsand.1, hsand.2, htail, hinv_lt]

end TruncationTransfer

end ProbabilityTheory
