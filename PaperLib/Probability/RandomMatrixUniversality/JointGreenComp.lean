module

public import PaperLib.Probability.RandomMatrix.EdgeGreenInterp
public import PaperLib.Probability.RandomMatrixUniversality.AiryOperatorLimit
public import PaperLib.Probability.RandomMatrixUniversality.AiryNoiseLimit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import PaperLib.Probability.RandomMatrixUniversality.EdgeCoordTools
import PaperLib.Probability.RandomMatrixUniversality.EdgeObsBounds
import PaperLib.Probability.RandomMatrixUniversality.EdgeSkewCancel

/-!
# Edge Green Function Comparison and Joint `k`-Point GOE Edge Universality

Completes the Green function comparison argument for real symmetric standard Wigner matrices with
uniform moments and deduces joint `k`-point Airy upper-edge universality:

* `ProbabilityTheory.tendsto_integral_edgeSmoothObs_sub`: uniform `O(N^{-12/100})` comparison
  between expectations of `edgeSmoothObs` under any two real symmetric standard Wigner ensembles
  with uniform moments, proved via trigonometric interpolation `Z(θ) = cos θ • X + sin θ • Y`,
  differentiation under the integral, order-2 (diagonal) and order-4 (off-diagonal) Taylor
  expansions, and 1-step skewness cancellation.
* `ProbabilityTheory.tendsto_joint_edge_prob_real_wigner`: convergence of the joint `k`-point
  Airy-rescaled upper-edge probability of any real symmetric standard Wigner ensemble with uniform
  moments to `goeEdgeLimitCdf k s`, combining `tendsto_integral_edgeSmoothObs_sub` with
  `edge_poisson_sandwich`, `tendsto_goe_joint_edge_prob`, and `continuous_goeEdgeLimitCdf`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### Section 1: Edge Green Function Comparison via Trigonometric Interpolation -/

section GreenComparisonMain

open PaperLib.Probability
open scoped ContDiff

private lemma continuous_deriv_edgeObsPartial_offDiag {N k : ℕ} (p : UpperTri N)
    (hp : p.1.1 ≠ p.1.2) (r : Fin k) (a : Fin k → ℝ) (b η : ℝ) (hη : 0 < η) :
    Continuous (fun x : UpperTri N → ℝ ↦
      deriv (fun s ↦ edgeObsPartial k r
        (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a q) b η))
        (x p)) := by
  let φ : Fin k → ℝ → ℝ := fun q ↦ if q = r then deriv (chiCutoff r.val) else chiCutoff q.val
  have hφ_cd : ∀ q : Fin k, ContDiff ℝ ∞ (φ q) := fun q ↦ by
    dsimp only [φ]; split_ifs
    · exact (contDiff_infty_iff_deriv.mp (contDiff_chiCutoff r.val)).2
    · exact contDiff_chiCutoff q.val
  have hformula : ∀ x : UpperTri N → ℝ,
      deriv (fun s ↦ edgeObsPartial k r
        (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a q) b η))
        (x p) =
      ∑ q : Fin k,
        (deriv (φ q) (edgeCountSmooth (symmMatrixOfUpper N x) (a q) b η) *
          ((2 / Real.pi) *
            (((symmMatrixOfUpper N x - ((a q : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
             ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im))) *
        ∏ u ∈ Finset.univ.erase q,
          φ u (edgeCountSmooth (symmMatrixOfUpper N x) (a u) b η) := fun x ↦ by
    set A := symmMatrixOfUpper N (Function.update x p 0)
    have hA : A.IsHermitian := isHermitian_symmMatrixOfUpper N _
    have hAT : Aᵀ = A := transpose_symmMatrixOfUpper N _
    have hupd : ∀ s : ℝ, symmMatrixOfUpper N (Function.update x p s) =
        A + s • Matrix.symmElementary p.1.1 p.1.2 := fun s ↦ symmMatrixOfUpper_update_eq N x p s
    have hfun : (fun s : ℝ ↦ edgeObsPartial k r
        (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a q) b η)) =
        fun s ↦ ∏ q : Fin k,
          φ q (edgeCountSmooth (A + s • Matrix.symmElementary p.1.1 p.1.2) (a q) b η) := by
      funext s
      rw [edgeObsPartial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [φ, ite_true, hupd s]
      exact congrArg _ (Finset.prod_congr rfl fun q hq ↦ by
        simp only [(Finset.mem_erase.mp hq).1, ite_false])
    have hmat_self : A + (x p) • Matrix.symmElementary p.1.1 p.1.2 = symmMatrixOfUpper N x := by
      rw [← hupd (x p), Function.update_eq_self]
    have hhd : ∀ q ∈ (Finset.univ : Finset (Fin k)),
        HasDerivAt (fun s : ℝ ↦ φ q (edgeCountSmooth
            (A + s • Matrix.symmElementary p.1.1 p.1.2) (a q) b η))
          (deriv (φ q) (edgeCountSmooth (symmMatrixOfUpper N x) (a q) b η) *
            ((2 / Real.pi) *
              (((symmMatrixOfUpper N x - ((a q : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
               ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im)))
          (x p) := fun q _ ↦ by
      have h1 := hasDerivAt_edgeCountSmooth_symmElementary_offDiag hA hAT (a := a q) (b := b)
        hη hp (x p)
      simp only [Matrix.perturbedResolvent_def, hmat_self] at h1
      have h2 := (((hφ_cd q).differentiable (by simp)).differentiableAt
        (x := edgeCountSmooth (A + (x p) • Matrix.symmElementary p.1.1 p.1.2)
          (a q) b η)).hasDerivAt
      simpa only [Function.comp_def, hmat_self] using h2.comp (x p) h1
    rw [hfun, (hasDerivAt_finset_prod_real Finset.univ _ _ hhd).deriv]
    refine Finset.sum_congr rfl fun q _ ↦ congrArg _ (Finset.prod_congr rfl fun u _ ↦ by
      rw [hmat_self])
  simp_rw [hformula]
  have hza : ∀ q : Fin k, (((a q : ℂ) + (η : ℂ) * I)).im ≠ 0 := fun _ ↦ by simp [hη.ne']
  have hzb : (((b : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  have hc_h : ∀ u : Fin k,
      Continuous (fun x : UpperTri N → ℝ ↦ edgeCountSmooth (symmMatrixOfUpper N x) (a u) b η) :=
    fun u ↦ continuous_edgeCountSmooth_symmMatrixOfUpper N (a u) b hη
  refine continuous_finsetSum Finset.univ fun q _ ↦ ?_
  have hc1 := ((contDiff_infty_iff_deriv.mp (hφ_cd q)).2.continuous).comp (hc_h q)
  have hc2 : Continuous (fun x : UpperTri N → ℝ ↦ (2 / Real.pi) *
      (((symmMatrixOfUpper N x - ((a q : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
       ((symmMatrixOfUpper N x - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im)) :=
    continuous_const.mul
      ((Complex.continuous_im.comp
          (continuous_inv_sub_smul_one_symmMatrixOfUpper (hza q) p.1.1 p.1.2)).sub
        (Complex.continuous_im.comp
          (continuous_inv_sub_smul_one_symmMatrixOfUpper hzb p.1.1 p.1.2)))
  have hc3 := continuous_finsetProd (Finset.univ.erase q) fun u _ ↦
    (hφ_cd u).continuous.comp (hc_h u)
  exact (hc1.mul hc2).mul hc3

private lemma edgeObsPartial_skew_bound {N k : ℕ} (hN1 : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hfam : IsStandardRealWignerFamily N ν c₂ μ)
    {i j : Fin N} (hij : i ≠ j) (r : Fin k) (a : Fin k → ℝ) (b E : ℝ)
    (hη_pos : 0 < edgeEta N) (hη_le1 : edgeEta N ≤ 1) (hη_inv : (edgeEta N)⁻¹ ≤ (N : ℝ))
    (hΨ_pos : 0 < jEdgPsi N) (hΨ_hi : jEdgPsi N ≤ 1 / 16)
    {Ω : Set (UpperTri N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    {C_prob C_det C_Φ M : ℝ} (hCp : 0 ≤ C_prob) (hC_det : 0 ≤ C_det) (hC_Φ : 0 ≤ C_Φ)
    (hM_ge1 : 1 ≤ M) (hμ1 : μ 1 ≤ M) (hμ2 : μ 2 ≤ M) (hμ3 : μ 3 ≤ M)
    (hμ4 : μ 4 ≤ M) (hμ6 : μ 6 ≤ M)
    (hprob : (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ 18)
    (hdet_Φ : ∀ (x : UpperTri N → ℝ) (q : UpperTri N) (t : ℝ) (m : ℕ), m ≤ 2 →
      |iteratedDeriv m (fun s ↦ edgeObsPartial k r (fun u ↦
        edgeCountSmooth (symmMatrixOfUpper N (Function.update x q s)) (a u) b (edgeEta N))) t| ≤
        C_det * (edgeEta N)⁻¹ ^ m)
    (hΩ_tr : ∀ x ∈ Ω,
      ‖(N : ℂ)⁻¹ * ((symmMatrixOfUpper N x - ((E : ℂ) + (edgeEta N : ℂ) * I) • 1)⁻¹).trace -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1)
          ((E : ℂ) + (edgeEta N : ℂ) * I)‖ ≤ jEdgPsi N)
    (hΩ_res : ∀ x ∈ Ω, ∀ q : UpperTri N, ∀ s ∈ Set.uIcc (0 : ℝ) (x q),
      IsGoodEdgeResolvent ((symmMatrixOfUpper N (Function.update x q s) -
        ((E : ℂ) + (edgeEta N : ℂ) * I) • 1)⁻¹) (jEdgPsi N))
    (hΩ_Φ : ∀ x ∈ Ω, ∀ q : UpperTri N, ∀ s ∈ Set.uIcc (0 : ℝ) (x q),
      |edgeObsPartial k r (fun u ↦ edgeCountSmooth
        (symmMatrixOfUpper N (Function.update x q s)) (a u) b (edgeEta N))| ≤ C_Φ ∧
      |iteratedDeriv 1 (fun t ↦ edgeObsPartial k r (fun u ↦ edgeCountSmooth
        (symmMatrixOfUpper N (Function.update x q t)) (a u) b (edgeEta N))) s| ≤
        C_Φ * jEdgPsi N ∧
      |iteratedDeriv 2 (fun t ↦ edgeObsPartial k r (fun u ↦ edgeCountSmooth
        (symmMatrixOfUpper N (Function.update x q t)) (a u) b (edgeEta N))) s| ≤
        C_Φ * jEdgPsi N) :
    |∫ x, edgeObsPartial k r (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N x) (a q) b (edgeEta N)) *
        ((symmMatrixOfUpper N x - ((E : ℂ) + (edgeEta N : ℂ) * I) • 1)⁻¹ i j).im ∂Measure.pi ν| ≤
      (200 * C_Φ * M * 16 + 4 * C_det * C_prob + 12 * C_det * (M + 1) * Real.sqrt C_prob) *
        (N : ℝ) ^ (-(62 : ℝ) / 100) := by
  set η := edgeEta N
  set Ψ := jEdgPsi N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  let Φ : (UpperTri N → ℝ) → ℝ := fun x ↦
    edgeObsPartial k r (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N x) (a q) b η)
  have hΦ_cont : Continuous Φ := (continuous_edgeObsPartial k r).comp
    (continuous_pi fun q ↦ continuous_edgeCountSmooth_symmMatrixOfUpper N (a q) b hη_pos)
  have hΦ_cd : ∀ (x : UpperTri N → ℝ) (q : UpperTri N),
      ContDiff ℝ 2 (fun s : ℝ ↦ Φ (Function.update x q s)) := fun x q ↦
    (contDiff_edgeObsPartial_line x q r a b hη_pos).of_le (by simp)
  have hΦ_dcont : ∀ q : UpperTri N, q.1.1 ≠ q.1.2 →
      Continuous (fun x ↦ deriv (fun s ↦ Φ (Function.update x q s)) (x q)) :=
    fun q hq ↦ continuous_deriv_edgeObsPartial_offDiag q hq r a b η hη_pos
  have hΨ_lo : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ Ψ := by
    dsimp only [Ψ]; rw [jEdgPsi_def]
    calc (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ (N : ℝ) ^ (-(31 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
      _ = 1 * (N : ℝ) ^ (-(31 : ℝ) / 100) := (one_mul _).symm
      _ ≤ 4 * (N : ℝ) ^ (-(31 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hsk_base := abs_integral_mul_im_resolvent_le_of_inv_sqrt_le hN1 hfam hΦ_cont hΦ_cd hΦ_dcont
    hη_pos hη_le1 (by simp : ((E : ℂ) + (η : ℂ) * I).im = η) hij hΨ_pos hΨ_hi hΨ_lo
    hΩ_meas (by positivity) hprob hC_det hC_Φ hM_ge1 hμ1 hμ2 hμ3 hμ4 hμ6 hdet_Φ hΩ_tr
    hΩ_res hΩ_Φ
  have hη_inv_nn : 0 ≤ η⁻¹ := inv_nonneg.mpr hη_pos.le
  have hbad1 : η⁻¹ ^ 2 * (C_prob / (N : ℝ) ^ 18) ≤ C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100) := by
    have h16 : (N : ℝ) ^ 2 * (C_prob / (N : ℝ) ^ 18) = C_prob * (N : ℝ) ^ (-(16 : ℝ)) := by
      have h16' : ((N : ℝ) ^ 16)⁻¹ = (N : ℝ) ^ (-(16 : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) 16, ← Real.rpow_neg hNpos.le]; norm_num
      rw [← h16']; field_simp [hNpos.ne']
    calc η⁻¹ ^ 2 * (C_prob / (N : ℝ) ^ 18)
        ≤ (N : ℝ) ^ 2 * (C_prob / (N : ℝ) ^ 18) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη_inv_nn hη_inv 2) (by positivity)
      _ = C_prob * (N : ℝ) ^ (-(16 : ℝ)) := h16
      _ ≤ C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)) hCp
  have hbad2 : η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (C_prob / (N : ℝ) ^ 18) ≤
      Real.sqrt C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100) := by
    have hsqrt_pow : Real.sqrt ((N : ℝ) ^ 18) = (N : ℝ) ^ 9 := by
      rw [show (N : ℝ) ^ 18 = ((N : ℝ) ^ 9) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hrw : (N : ℝ) ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * (Real.sqrt C_prob / (N : ℝ) ^ 9) =
        Real.sqrt C_prob * (N : ℝ) ^ (-(13 : ℝ) / 2) := by
      have h9 : ((N : ℝ) ^ 9)⁻¹ = (N : ℝ) ^ (-(9 : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) 9, ← Real.rpow_neg hNpos.le]; norm_num
      have hdiv : Real.sqrt C_prob / (N : ℝ) ^ 9 = Real.sqrt C_prob * (N : ℝ) ^ (-(9 : ℝ)) := by
        rw [div_eq_mul_inv, h9]
      rw [hdiv, ← Real.rpow_natCast (N : ℝ) 3]
      calc (N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) * (Real.sqrt C_prob * (N : ℝ) ^ (-(9 : ℝ)))
          = Real.sqrt C_prob * ((N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) *
              (N : ℝ) ^ (-(9 : ℝ))) := by ring
        _ = Real.sqrt C_prob * (N : ℝ) ^ (-(13 : ℝ) / 2) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 2; norm_num
    calc η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (C_prob / (N : ℝ) ^ 18)
        = η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * (Real.sqrt C_prob / (N : ℝ) ^ 9) := by
          rw [Real.sqrt_div hCp, hsqrt_pow]
      _ ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * (Real.sqrt C_prob / (N : ℝ) ^ 9) := by
          gcongr
      _ = Real.sqrt C_prob * (N : ℝ) ^ (-(13 : ℝ) / 2) := hrw
      _ ≤ Real.sqrt C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num))
            (Real.sqrt_nonneg _)
  rw [show Ψ ^ 2 = 16 * (N : ℝ) ^ (-(62 : ℝ) / 100) from edgePsi_sq_eq hN1] at hsk_base
  have hle1 : 4 * C_det * η⁻¹ ^ 2 * (C_prob / (N : ℝ) ^ 18) ≤
      4 * C_det * C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100) := by
    calc 4 * C_det * η⁻¹ ^ 2 * (C_prob / (N : ℝ) ^ 18)
        = 4 * C_det * (η⁻¹ ^ 2 * (C_prob / (N : ℝ) ^ 18)) := by ring
      _ ≤ 4 * C_det * (C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_left hbad1 (by positivity)
      _ = 4 * C_det * C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100) := by ring
  have hle2 : 12 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) *
        Real.sqrt (C_prob / (N : ℝ) ^ 18) ≤
      12 * C_det * (M + 1) * Real.sqrt C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100) := by
    calc 12 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.sqrt (C_prob / (N : ℝ) ^ 18)
        = 12 * C_det * (M + 1) *
            (η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (C_prob / (N : ℝ) ^ 18)) := by ring
      _ ≤ 12 * C_det * (M + 1) * (Real.sqrt C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_left hbad2 (by positivity)
      _ = 12 * C_det * (M + 1) * Real.sqrt C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100) := by ring
  simpa only [Φ, η] using hsk_base.trans (by
    calc 200 * C_Φ * M * (16 * (N : ℝ) ^ (-(62 : ℝ) / 100)) +
          4 * C_det * η⁻¹ ^ 2 * (C_prob / (N : ℝ) ^ 18) +
          12 * C_det * (M + 1) * η⁻¹ ^ 3 * (N : ℝ) ^ (-(1 : ℝ) / 2) *
            Real.sqrt (C_prob / (N : ℝ) ^ 18)
        ≤ 200 * C_Φ * M * (16 * (N : ℝ) ^ (-(62 : ℝ) / 100)) +
            4 * C_det * C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100) +
            12 * C_det * (M + 1) * Real.sqrt C_prob * (N : ℝ) ^ (-(62 : ℝ) / 100) :=
          add_le_add (add_le_add le_rfl hle1) hle2
      _ = (200 * C_Φ * M * 16 + 4 * C_det * C_prob +
            12 * C_det * (M + 1) * Real.sqrt C_prob) * (N : ℝ) ^ (-(62 : ℝ) / 100) := by ring)

/-- **Edge Green function comparison**: for any `k : ℕ` and moment envelopes `μ₁, μ₂`, there
exist `N₀ ≥ 1024` and `C ≥ 0` such that for all `N ≥ N₀`, any two standard real Wigner families
`(ν₁, c₂₁, μ₁)` and `(ν₂, c₂₂, μ₂)`, and any thresholds `a : Fin k → ℝ` and `b : ℝ` in the
upper-edge window `|· - 2| ≤ 4 N^{-2/3 + edgeEps0}`, the expectations of `edgeSmoothObs` differ
by at most `C · N^{-12/100}`. -/
theorem tendsto_integral_edgeSmoothObs_sub (k : ℕ) (μ₁ μ₂ : ℕ → ℝ) :
    ∃ (N₀ : ℕ) (C : ℝ), 1024 ≤ N₀ ∧ 0 ≤ C ∧
      ∀ {N : ℕ}, N₀ ≤ N →
        ∀ {ν₁ ν₂ : UpperTri N → Measure ℝ} {c₂₁ c₂₂ : ℝ},
          IsStandardRealWignerFamily N ν₁ c₂₁ μ₁ →
          IsStandardRealWignerFamily N ν₂ c₂₂ μ₂ →
          ∀ (a : Fin k → ℝ) (b : ℝ),
            (∀ r : Fin k, |a r - 2| ≤ 4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0)) →
            |b - 2| ≤ 4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) →
            |(∫ x, edgeSmoothObs a b (edgeEta N) x ∂Measure.pi ν₁) -
              (∫ y, edgeSmoothObs a b (edgeEta N) y ∂Measure.pi ν₂)| ≤
              C * (N : ℝ) ^ (-(12 : ℝ) / 100) := by
  let μ_int : ℕ → ℝ := fun m ↦ 2 ^ m * (μ₁ m + μ₂ m)
  obtain ⟨N_ev, C_prob, hNev, hCp, hevent⟩ := exists_goodEdgeResolvent_event μ_int
  obtain ⟨C_det_sk, hC_det_sk, hdet_sk_all⟩ := exists_bound_iteratedDeriv_edgeObsPartial_det k
  obtain ⟨C_Φ_sk, hC_Φ_sk, hgood_sk_all⟩ := exists_bound_edgeObsPartial_good k
  let M_sk : ℝ := max 1 (max (μ_int 1) (max (μ_int 2) (max (μ_int 3)
    (max (μ_int 4) (μ_int 6)))))
  have hMsk_ge1 : (1 : ℝ) ≤ M_sk := le_max_left _ _
  have hμint1 : μ_int 1 ≤ M_sk := (le_max_left _ _).trans (le_max_right _ _)
  have hμint2 : μ_int 2 ≤ M_sk :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hμint3 : μ_int 3 ≤ M_sk := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hμint4 : μ_int 4 ≤ M_sk := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))))
  have hμint6 : μ_int 6 ≤ M_sk := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))))
  let C_sk : ℝ := 200 * C_Φ_sk * M_sk * 16 + 4 * C_det_sk * C_prob +
    12 * C_det_sk * (M_sk + 1) * Real.sqrt C_prob
  have hCsk : 0 ≤ C_sk := by positivity
  obtain ⟨C_g3, hCg3, hg3_bd⟩ :=
    abs_integral_iteratedDeriv_three_offDiag_le k μ_int 2 4 C_prob C_sk 1 9
      ((31 : ℝ) / 100) ((62 : ℝ) / 100) (by norm_num) hCp hCsk
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_det, hC_det, hdet_all⟩ := exists_bound_iteratedDeriv_edgeSmoothObs_det k
  obtain ⟨C_diag, hC_diag, hdiag_all⟩ := exists_bound_edgeSmoothObs_good_diag k
  obtain ⟨C_off, hC_off, hoff_all⟩ := exists_bound_edgeSmoothObs_good_offDiag k
  let M : ℝ := max 1 (max (μ₁ 2 + μ₂ 2) (max (μ₁ 3 + μ₂ 3) (max (μ₁ 4 + μ₂ 4)
    (max (μ₁ 5 + μ₂ 5) (max (μ₁ 6 + μ₂ 6) (μ₁ 10 + μ₂ 10))))))
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := by linarith
  have hμ2 : μ₁ 2 + μ₂ 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hμ3 : μ₁ 3 + μ₂ 3 ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hμ4 : μ₁ 4 + μ₂ 4 ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hμ5 : μ₁ 5 + μ₂ 5 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hμ6 : μ₁ 6 + μ₂ 6 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))))
  have hμ10 : μ₁ 10 + μ₂ 10 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))))
  set C_step : ℝ := 100 * (C_diag + C_off + C_g3 + C_det) * (M + C_prob + 1) ^ 2
  refine ⟨N_ev, 2 * C_step, hNev, by positivity,
    fun {N} hN {ν₁ ν₂ c₂₁ c₂₂} h1 h2 a b ha hb ↦ ?_⟩
  have : ∀ q, IsProbabilityMeasure (ν₁ q) :=
    ((isStandardRealWignerFamily_def N ν₁ c₂₁ μ₁).mp h1).1
  have : ∀ q, IsProbabilityMeasure (ν₂ q) :=
    ((isStandardRealWignerFamily_def N ν₂ c₂₂ μ₂).mp h2).1
  set P₁ := Measure.pi ν₁
  set P₂ := Measure.pi ν₂
  set Q := P₁.prod P₂
  set η : ℝ := edgeEta N
  set Ψ : ℝ := jEdgPsi N
  have hN_ev : N_ev ≤ N := hN
  have hN1024 : 1024 ≤ N := hNev.trans hN_ev
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  obtain ⟨hΨ_pos, hΨ_hi, _, hη_pos, hη_le1, Ω, hΩ_meas, hΩ_ent, hΩ_good, hΩ_prob⟩ :=
    hevent N hN_ev
  have hη_inv : η⁻¹ ≤ (N : ℝ) := edgeEta_inv_le hN1
  have hη_inv_nn : 0 ≤ η⁻¹ := inv_nonneg.mpr hη_pos.le
  have hza_im : ∀ q : Fin k, ((a q : ℂ) + (η : ℂ) * I).im = η := fun q ↦ by simp
  have hzb_im : ((b : ℂ) + (η : ℂ) * I).im = η := by simp
  have hza_re : ∀ q : Fin k, |((a q : ℂ) + (η : ℂ) * I).re - 2| ≤
      4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := fun q ↦ by simpa using ha q
  have hzb_re : |((b : ℂ) + (η : ℂ) * I).re - 2| ≤
      4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := by simpa using hb
  let Z : ℝ → (UpperTri N → ℝ) × (UpperTri N → ℝ) → UpperTri N → ℝ :=
    fun θ xy p ↦ Real.cos θ * xy.1 p + Real.sin θ * xy.2 p
  let W : ℝ → (UpperTri N → ℝ) × (UpperTri N → ℝ) → UpperTri N → ℝ :=
    fun θ xy p ↦ -Real.sin θ * xy.1 p + Real.cos θ * xy.2 p
  let F : ℝ → ℝ := fun θ ↦ ∫ xy, edgeSmoothObs a b η (Z θ xy) ∂Q
  let F' : ℝ → ℝ := fun θ ↦ ∑ p : UpperTri N, ∫ xy, W θ xy p *
    deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) (Z θ xy p) ∂Q
  have hZ_cont : ∀ θ : ℝ, Continuous (Z θ) := fun θ ↦ continuous_pi fun p ↦
    (continuous_const.mul ((continuous_apply p).comp continuous_fst)).add
      (continuous_const.mul ((continuous_apply p).comp continuous_snd))
  have hW_cont : ∀ (θ : ℝ) (p : UpperTri N), Continuous (fun xy ↦ W θ xy p) := fun θ p ↦
    (continuous_const.mul ((continuous_apply p).comp continuous_fst)).add
      (continuous_const.mul ((continuous_apply p).comp continuous_snd))
  have hW_le : ∀ (θ : ℝ) (xy : (UpperTri N → ℝ) × (UpperTri N → ℝ)) (p : UpperTri N),
      |W θ xy p| ≤ |xy.1 p| + |xy.2 p| := fun θ xy p ↦ by
    dsimp only [W]
    calc |-Real.sin θ * xy.1 p + Real.cos θ * xy.2 p|
        ≤ |-Real.sin θ * xy.1 p| + |Real.cos θ * xy.2 p| := abs_add_le _ _
      _ = |Real.sin θ| * |xy.1 p| + |Real.cos θ| * |xy.2 p| := by rw [abs_mul, abs_neg, abs_mul]
      _ ≤ 1 * |xy.1 p| + 1 * |xy.2 p| := add_le_add
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
      _ = |xy.1 p| + |xy.2 p| := by ring
  have hZ_le : ∀ (θ : ℝ) (xy : (UpperTri N → ℝ) × (UpperTri N → ℝ)) (p : UpperTri N),
      |Z θ xy p| ≤ |xy.1 p| + |xy.2 p| := fun θ xy p ↦ by
    dsimp only [Z]
    calc |Real.cos θ * xy.1 p + Real.sin θ * xy.2 p|
        ≤ |Real.cos θ * xy.1 p| + |Real.sin θ * xy.2 p| := abs_add_le _ _
      _ = |Real.cos θ| * |xy.1 p| + |Real.sin θ| * |xy.2 p| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |xy.1 p| + 1 * |xy.2 p| := add_le_add
          (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
      _ = |xy.1 p| + |xy.2 p| := by ring
  have hF0 : F 0 = ∫ x, edgeSmoothObs a b η x ∂P₁ := by
    have hZ0 : ∀ xy, Z 0 xy = xy.1 := fun xy ↦ by
      funext p; simp only [Z, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
    dsimp only [F]
    simp_rw [hZ0]
    have hint1 : Integrable (edgeSmoothObs a b η) P₁ := integrable_edgeSmoothObs a b hη_pos
    rw [integral_prod _ (hint1.comp_fst P₂)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hFpi2 : F (Real.pi / 2) = ∫ y, edgeSmoothObs a b η y ∂P₂ := by
    have hZpi : ∀ xy, Z (Real.pi / 2) xy = xy.2 := fun xy ↦ by
      funext p
      simp only [Z, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add]
    dsimp only [F]
    simp_rw [hZpi]
    have hint2 : Integrable (edgeSmoothObs a b η) P₂ := integrable_edgeSmoothObs a b hη_pos
    rw [integral_prod _ (hint2.comp_snd P₁)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hderiv_F : ∀ θ : ℝ, HasDerivAt F (F' θ) θ := fun θ ↦ by
    let F_pt : ℝ → (UpperTri N → ℝ) × (UpperTri N → ℝ) → ℝ :=
      fun u xy ↦ edgeSmoothObs a b η (Z u xy)
    let F'_pt : ℝ → (UpperTri N → ℝ) × (UpperTri N → ℝ) → ℝ := fun u xy ↦
      ∑ p : UpperTri N, W u xy p *
        deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z u xy) p s)) (Z u xy p)
    let bd : (UpperTri N → ℝ) × (UpperTri N → ℝ) → ℝ := fun xy ↦
      ∑ p : UpperTri N, (C_det * η⁻¹) * (|xy.1 p| + |xy.2 p|)
    have hbd_p : ∀ p : UpperTri N,
        Integrable (fun xy : (UpperTri N → ℝ) × (UpperTri N → ℝ) ↦
          (C_det * η⁻¹) * (|xy.1 p| + |xy.2 p|)) Q := fun p ↦ by
      have ha1 := (integrable_eval_abs_pow_of_wignerFamily hN1 h1 p le_rfl).1
      have ha2 := (integrable_eval_abs_pow_of_wignerFamily hN1 h2 p le_rfl).1
      simp only [pow_one] at ha1 ha2
      exact ((ha1.comp_fst P₂).add (ha2.comp_snd P₁)).const_mul (C_det * η⁻¹)
    have hbd_int : Integrable bd Q :=
      integrable_finsetSum Finset.univ fun p _ ↦ hbd_p p
    have hterm_meas : ∀ (u : ℝ) (p : UpperTri N),
        Measurable (fun xy : (UpperTri N → ℝ) × (UpperTri N → ℝ) ↦ W u xy p *
          deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z u xy) p s)) (Z u xy p)) :=
      fun u p ↦ by
        have hd1 := (measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos 1).comp
          ((hZ_cont u).measurable.prodMk (((continuous_apply p).comp (hZ_cont u)).measurable))
        simp_rw [iteratedDeriv_one] at hd1
        exact (hW_cont u p).measurable.mul hd1
    have hterm_bd : ∀ (u : ℝ) (xy : (UpperTri N → ℝ) × (UpperTri N → ℝ))
        (p : UpperTri N),
        |W u xy p *
          deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z u xy) p s)) (Z u xy p)| ≤
          (C_det * η⁻¹) * (|xy.1 p| + |xy.2 p|) := fun u xy p ↦ by
      rw [abs_mul]
      have hd := hdet_all (Z u xy) p a b η hη_pos hη_le1 (Z u xy p) 1 (by omega)
      rw [iteratedDeriv_one, pow_one] at hd
      calc |W u xy p| * |deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z u xy) p s))
              (Z u xy p)|
          ≤ (|xy.1 p| + |xy.2 p|) * (C_det * η⁻¹) :=
            mul_le_mul (hW_le u xy p) hd (abs_nonneg _) (by positivity)
        _ = (C_det * η⁻¹) * (|xy.1 p| + |xy.2 p|) := mul_comm _ _
    have hterm_int : ∀ p ∈ (Finset.univ : Finset (UpperTri N)),
        Integrable (fun xy ↦ W θ xy p *
          deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) (Z θ xy p)) Q :=
      fun p _ ↦ (hbd_p p).mono' (hterm_meas θ p).aestronglyMeasurable
        (ae_of_all _ fun xy ↦ by rw [Real.norm_eq_abs]; exact hterm_bd θ xy p)
    have hF'_meas : Measurable (F'_pt θ) :=
      Finset.measurable_sum Finset.univ fun p _ ↦ hterm_meas θ p
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F_pt) (F' := F'_pt)
      (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun u ↦
        ((continuous_edgeSmoothObs a b hη_pos).comp (hZ_cont u)).aestronglyMeasurable)
      (Integrable.of_bound
        ((continuous_edgeSmoothObs a b hη_pos).comp (hZ_cont θ)).aestronglyMeasurable 1
        (ae_of_all _ fun xy ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (edgeSmoothObs_nonneg a b η _)]
          exact edgeSmoothObs_le_one a b η _))
      hF'_meas.aestronglyMeasurable
      (ae_of_all _ fun xy u _ ↦ by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun p _ ↦ hterm_bd u xy p))
      hbd_int
      (ae_of_all _ fun xy u _ ↦ hasDerivAt_edgeSmoothObs_trig xy.1 xy.2 a b hη_pos u)
    have hint_eq : ∫ xy, F'_pt θ xy ∂Q = F' θ :=
      integral_finsetSum Finset.univ hterm_int
    simpa only [hint_eq, F_pt] using hdom.2
  have hF'_bd : ∀ θ : ℝ, |F' θ| ≤ C_step * (N : ℝ) ^ (-(12 : ℝ) / 100) := fun θ ↦ by
    set ν_θ := interpEntryLaw ν₁ ν₂ θ
    set P_θ := Measure.pi ν_θ
    have hfam_θ : IsStandardRealWignerFamily N ν_θ (max c₂₁ c₂₂) μ_int :=
      (isStandardRealWignerFamily_interp h1 h2 θ).1
    have : ∀ q, IsProbabilityMeasure (ν_θ q) :=
      ((isStandardRealWignerFamily_def N ν_θ (max c₂₁ c₂₂) μ_int).mp hfam_θ).1
    have hmp_θ : MeasurePreserving (Z θ) Q P_θ := measurePreserving_trigInterp h1 h2 θ
    have hprob_θ : P_θ.real Ωᶜ ≤ C_prob / (N : ℝ) ^ 18 :=
      hΩ_prob ν_θ (max c₂₁ c₂₂) hfam_θ
    set Ω_prod : Set ((UpperTri N → ℝ) × (UpperTri N → ℝ)) := Z θ ⁻¹' Ω
    have hΩp_meas : MeasurableSet Ω_prod := hΩ_meas.preimage hmp_θ.measurable
    have hΩp_prob : Q.real Ω_prodᶜ ≤ C_prob / (N : ℝ) ^ 18 := by
      have hcompl : Ω_prodᶜ = Z θ ⁻¹' Ωᶜ := rfl
      rw [hcompl, Measure.real_def, hmp_θ.measure_preimage hΩ_meas.compl.nullMeasurableSet,
        ← Measure.real_def]
      exact hprob_θ
    have hpert_uIcc : ∀ xy ∈ Ω_prod, ∀ (p : UpperTri N) (s : ℝ),
        s ∈ Set.uIcc (0 : ℝ) (Z θ xy p) →
        |s - Z θ xy p| ≤ 4 * (N : ℝ) ^ (-(48 : ℝ) / 100) := fun xy hxy p s hs ↦ by
      have hzp := hΩ_ent (Z θ xy) hxy p
      have h1_le : |s - Z θ xy p| ≤ |Z θ xy p| := by
        rcases Set.mem_uIcc.mp hs with ⟨h0s, hsz⟩ | ⟨hzs, hs0⟩
        · rw [abs_of_nonpos (sub_nonpos.mpr hsz), abs_of_nonneg (h0s.trans hsz)]; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hzs), abs_of_nonpos (hzs.trans hs0)]; linarith
      linarith [Real.rpow_pos_of_pos hNpos (-(48 : ℝ) / 100)]
    have hprod_fact : ∀ (p : UpperTri N) (j m : ℕ), m ≤ 5 →
        Integrable (fun xy ↦ (W θ xy p * Z θ xy p ^ j) *
          iteratedDeriv m (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0) Q ∧
        ∫ xy, (W θ xy p * Z θ xy p ^ j) *
            iteratedDeriv m (fun s ↦
              edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 ∂Q =
          (∫ uv, (-Real.sin θ * uv.1 + Real.cos θ * uv.2) *
              (Real.cos θ * uv.1 + Real.sin θ * uv.2) ^ j ∂((ν₁ p).prod (ν₂ p))) *
            ∫ x, iteratedDeriv m (fun s ↦
              edgeSmoothObs a b η (Function.update x p s)) 0 ∂P_θ := by
      intro p j m hm
      let G0 : (UpperTri N → ℝ) → ℝ := fun x ↦
        iteratedDeriv m (fun s ↦ edgeSmoothObs a b η (Function.update x p s)) 0
      have hG0_meas : Measurable G0 :=
        (measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos m).comp
          (measurable_id.prodMk
            (measurable_const : Measurable fun _ : UpperTri N → ℝ ↦ (0 : ℝ)))
      have hG0_bd : ∀ x, |G0 x| ≤ C_det * η⁻¹ ^ m := fun x ↦
        hdet_all x p a b η hη_pos hη_le1 0 m hm
      have hpow_int : Integrable (fun xy : (UpperTri N → ℝ) × (UpperTri N → ℝ) ↦
          2 ^ (j + 1) * (|xy.1 p| ^ (j + 1) + |xy.2 p| ^ (j + 1))) Q := by
        have ha1 := (integrable_eval_abs_pow_of_wignerFamily hN1 h1 p (by omega : 1 ≤ j + 1)).1
        have ha2 := (integrable_eval_abs_pow_of_wignerFamily hN1 h2 p (by omega : 1 ≤ j + 1)).1
        exact ((ha1.comp_fst P₂).add (ha2.comp_snd P₁)).const_mul (2 ^ (j + 1))
      have hWZ_le : ∀ xy : (UpperTri N → ℝ) × (UpperTri N → ℝ),
          |W θ xy p * Z θ xy p ^ j| ≤ 2 ^ (j + 1) * (|xy.1 p| ^ (j + 1) + |xy.2 p| ^ (j + 1)) :=
        fun xy ↦ by
          calc |W θ xy p * Z θ xy p ^ j|
              = |W θ xy p| * |Z θ xy p| ^ j := by rw [abs_mul, abs_pow]
            _ ≤ (|xy.1 p| + |xy.2 p|) * (|xy.1 p| + |xy.2 p|) ^ j :=
                mul_le_mul (hW_le θ xy p) (pow_le_pow_left₀ (abs_nonneg _) (hZ_le θ xy p) j)
                  (by positivity) (by positivity)
            _ = (|xy.1 p| + |xy.2 p|) ^ (j + 1) := (pow_succ' _ j).symm
            _ = abs (|xy.1 p| + |xy.2 p|) ^ (j + 1) := by
                rw [abs_of_nonneg (add_nonneg (abs_nonneg (xy.1 p)) (abs_nonneg (xy.2 p)))]
            _ ≤ 2 ^ (j + 1) * (abs |xy.1 p| ^ (j + 1) + abs |xy.2 p| ^ (j + 1)) :=
                abs_add_pow_le_two_pow _ _ (j + 1)
            _ = 2 ^ (j + 1) * (|xy.1 p| ^ (j + 1) + |xy.2 p| ^ (j + 1)) := by simp only [abs_abs]
      have hf_meas : Measurable (fun xy ↦ (W θ xy p * Z θ xy p ^ j) * G0 (Z θ xy)) :=
        ((hW_cont θ p).measurable.mul
          (((continuous_apply p).comp (hZ_cont θ)).measurable.pow_const j)).mul
          (hG0_meas.comp hmp_θ.measurable)
      have hf_int : Integrable (fun xy ↦ (W θ xy p * Z θ xy p ^ j) * G0 (Z θ xy)) Q :=
        (hpow_int.const_mul (C_det * η⁻¹ ^ m)).mono' hf_meas.aestronglyMeasurable
          (ae_of_all _ fun xy ↦ by
            rw [Real.norm_eq_abs, abs_mul, mul_comm (C_det * η⁻¹ ^ m)]
            exact mul_le_mul (hWZ_le xy) (hG0_bd (Z θ xy)) (abs_nonneg _) (by positivity))
      refine ⟨hf_int, ?_⟩
      have hindep : ∀ xy u v, G0 (Z θ (Function.update xy.1 p u, Function.update xy.2 p v)) =
          G0 (Z θ xy) := fun xy u v ↦ by
        dsimp only [G0]
        have hupd : ∀ s : ℝ,
            Function.update (Z θ (Function.update xy.1 p u, Function.update xy.2 p v)) p s =
              Function.update (Z θ xy) p s := fun s ↦ by
          funext q
          by_cases hq : q = p
          · subst hq; simp only [Function.update_self]
          · simp only [Function.update_of_ne hq, Z]
        simp_rw [hupd]
      have hfac := integral_prod_pi_mul_indep_coord p
        (g := fun uv : ℝ × ℝ ↦ (-Real.sin θ * uv.1 + Real.cos θ * uv.2) *
          (Real.cos θ * uv.1 + Real.sin θ * uv.2) ^ j)
        (h := fun xy ↦ G0 (Z θ xy)) hindep hf_int
      have hpush : ∫ xy, G0 (Z θ xy) ∂Q = ∫ x, G0 x ∂P_θ := by
        rw [← hmp_θ.map_eq,
          integral_map hmp_θ.measurable.aemeasurable hG0_meas.aestronglyMeasurable]
      rw [hfac, hpush]
    have hdiag_term : ∀ p : UpperTri N, p.1.1 = p.1.2 →
        |∫ xy, W θ xy p *
          deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s))
            (Z θ xy p) ∂Q| ≤
          (24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 *
            (N : ℝ) ^ (-(112 : ℝ) / 100) := by
      intro p hp
      obtain ⟨hm0, _, hmj⟩ := trig_coord_moment_props hN1 h1 h2 θ p
      obtain ⟨hI0, hE0⟩ := hprod_fact p 0 1 (by omega)
      obtain ⟨hI1, hE1⟩ := hprod_fact p 1 2 (by omega)
      let Rfn : (UpperTri N → ℝ) × (UpperTri N → ℝ) → ℝ := fun xy ↦
        W θ xy p * (deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s))
            (Z θ xy p) -
          iteratedDeriv 1 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 -
          Z θ xy p * iteratedDeriv 2 (fun s ↦
            edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0)
      have hR_taylor : ∀ (xy : (UpperTri N → ℝ) × (UpperTri N → ℝ)) (B : ℝ), 0 ≤ B →
          (∀ s ∈ Set.uIcc (0 : ℝ) (Z θ xy p),
            |iteratedDeriv 3 (fun u ↦
              edgeSmoothObs a b η (Function.update (Z θ xy) p u)) s| ≤ B) →
          |Rfn xy| ≤ (4 * B) * (|xy.1 p| ^ 3 + |xy.2 p| ^ 3) := fun xy B hB hBd ↦ by
        have hcd1 : ContDiff ℝ ∞
            (deriv (fun u ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p u))) :=
          (contDiff_infty_iff_deriv.mp (contDiff_edgeSmoothObs_line (Z θ xy) p a b hη_pos)).2
        have htay := norm_sub_taylor_sum_le hcd1 (x := Z θ xy p) 2 (M := B) fun s hs ↦ by
          rw [Real.norm_eq_abs, ← iteratedDeriv_succ']
          exact hBd s hs
        rw [Finset.sum_range_succ, Finset.sum_range_one] at htay
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
          Nat.factorial_one, pow_one, smul_eq_mul, Nat.factorial_two, Nat.cast_ofNat,
          Real.norm_eq_abs, ← iteratedDeriv_succ', Nat.reduceAdd, sub_add_eq_sub_sub] at htay
        have hWZ3 : |W θ xy p| * |Z θ xy p| ^ 2 ≤ 8 * (|xy.1 p| ^ 3 + |xy.2 p| ^ 3) := by
          calc |W θ xy p| * |Z θ xy p| ^ 2
              ≤ (|xy.1 p| + |xy.2 p|) * (|xy.1 p| + |xy.2 p|) ^ 2 :=
                mul_le_mul (hW_le θ xy p) (pow_le_pow_left₀ (abs_nonneg _) (hZ_le θ xy p) 2)
                  (by positivity) (by positivity)
            _ = abs (|xy.1 p| + |xy.2 p|) ^ 3 := by
                rw [abs_of_nonneg (add_nonneg (abs_nonneg (xy.1 p)) (abs_nonneg (xy.2 p)))]; ring
            _ ≤ 2 ^ 3 * (abs |xy.1 p| ^ 3 + abs |xy.2 p| ^ 3) := abs_add_pow_le_two_pow _ _ 3
            _ = 8 * (|xy.1 p| ^ 3 + |xy.2 p| ^ 3) := by simp only [abs_abs]; ring
        dsimp only [Rfn]
        rw [abs_mul]
        calc |W θ xy p| * |deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s))
                (Z θ xy p) -
              iteratedDeriv 1 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 -
              Z θ xy p * iteratedDeriv 2 (fun s ↦ edgeSmoothObs a b η
                (Function.update (Z θ xy) p s)) 0|
            ≤ |W θ xy p| * (B * |Z θ xy p| ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left htay (abs_nonneg _)
          _ = (B / 2) * (|W θ xy p| * |Z θ xy p| ^ 2) := by ring
          _ ≤ (B / 2) * (8 * (|xy.1 p| ^ 3 + |xy.2 p| ^ 3)) :=
              mul_le_mul_of_nonneg_left hWZ3 (by positivity)
          _ = (4 * B) * (|xy.1 p| ^ 3 + |xy.2 p| ^ 3) := by ring
      have hR_meas : Measurable Rfn := by
        have hd1x := (measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos 1).comp
          (hmp_θ.measurable.prodMk (((continuous_apply p).comp (hZ_cont θ)).measurable))
        simp_rw [iteratedDeriv_one] at hd1x
        have hzero_m : Measurable (fun _ : (UpperTri N → ℝ) × (UpperTri N → ℝ) ↦ (0 : ℝ)) :=
          measurable_const
        have hd10 := (measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos 1).comp
          (hmp_θ.measurable.prodMk hzero_m)
        have hd20 := (measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos 2).comp
          (hmp_θ.measurable.prodMk hzero_m)
        exact (hW_cont θ p).measurable.mul
          ((hd1x.sub hd10).sub (((continuous_apply p).comp (hZ_cont θ)).measurable.mul hd20))
      obtain ⟨hR_int, hR_bd⟩ := prod_trig_weight_good_bad_bound hN1 h1 h2 p (by omega : 1 ≤ 3)
        hR_meas.aestronglyMeasurable hΩp_meas 9 (by positivity) (by positivity)
        (by simpa only [show (2 : ℝ) * 9 = ((18 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast] using hΩp_prob)
        (fun xy hxy ↦ hR_taylor xy C_diag (zero_le_one.trans hC_diag) fun s hs ↦
          (hdiag_all (Z θ xy) p hp a b η s Ψ hη_pos hΨ_pos hΨ_hi
            (fun q ↦ (hΩ_good (Z θ xy) hxy _ (hza_re q) (hza_im q)).2 p s
              (hpert_uIcc xy hxy p s hs))
            ((hΩ_good (Z θ xy) hxy _ hzb_re hzb_im).2 p s
              (hpert_uIcc xy hxy p s hs))).2)
        (fun xy ↦ hR_taylor xy (C_det * η⁻¹ ^ 3) (by positivity) fun s _ ↦
          hdet_all (Z θ xy) p a b η hη_pos hη_le1 s 3 (by omega))
      have hE0_zero : ∫ xy, (W θ xy p * Z θ xy p ^ 0) *
          iteratedDeriv 1 (fun s ↦
            edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 ∂Q = 0 := by
        rw [hE0]
        simp only [pow_zero, mul_one, hm0, zero_mul]
      have hg2_bd : |∫ x, iteratedDeriv 2 (fun s ↦
          edgeSmoothObs a b η (Function.update x p s)) 0 ∂P_θ| ≤
          (4 * C_diag + C_det * C_prob) * (N : ℝ) ^ (-(31 : ℝ) / 100) := by
        simpa only [neg_div] using
          abs_integral_iteratedDeriv_even_zero_le hN1 p a b η 2 hΩ_meas
            C_diag C_det C_prob 4 1 18 ((31 : ℝ) / 100) Ψ
            (zero_le_one.trans hC_diag) (zero_le_one.trans hC_det) hCp
            hη_pos (by simpa only [Real.rpow_one] using hη_inv) (by norm_num)
            hΨ_pos.le (by dsimp only [Ψ]; rw [jEdgPsi_def, neg_div])
            (by simpa only [show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast] using hprob_θ)
            (fun x hx ↦ by
              have h0 : |(0 : ℝ) - x p| ≤ 4 * (N : ℝ) ^ (-(48 : ℝ) / 100) := by
                rw [zero_sub, abs_neg]
                linarith only [hΩ_ent x hx p, Real.rpow_pos_of_pos hNpos (-(48 : ℝ) / 100)]
              exact (hdiag_all x p hp a b η 0 Ψ hη_pos hΨ_pos hΨ_hi
                (fun q ↦ (hΩ_good x hx _ (hza_re q) (hza_im q)).2 p 0 h0)
                ((hΩ_good x hx _ hzb_re hzb_im).2 p 0 h0)).1)
            (fun x ↦ hdet_all x p a b η hη_pos hη_le1 0 2 (by omega))
      have hE1_bd : |∫ xy, (W θ xy p * Z θ xy p ^ 1) *
          iteratedDeriv 2 (fun s ↦
            edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 ∂Q| ≤
          4 * M * (4 * C_diag + C_det * C_prob) * (N : ℝ) ^ (-(112 : ℝ) / 100) := by
        rw [hE1, abs_mul]
        have hmom1 : |∫ uv, (-Real.sin θ * uv.1 + Real.cos θ * uv.2) *
            (Real.cos θ * uv.1 + Real.sin θ * uv.2) ^ 1 ∂((ν₁ p).prod (ν₂ p))| ≤
            4 * M * (N : ℝ) ^ (-(1 : ℝ)) := by
          have hm := (hmj 1).2
          have hpow : (-((1 + 1 : ℕ) : ℝ) / 2) = -(1 : ℝ) := by norm_num
          rw [hpow] at hm
          calc _ ≤ 2 ^ 2 * (μ₁ 2 + μ₂ 2) * (N : ℝ) ^ (-(1 : ℝ)) := hm
            _ ≤ 4 * M * (N : ℝ) ^ (-(1 : ℝ)) := by
                have : (2 : ℝ) ^ 2 = 4 := by norm_num
                rw [this]; gcongr
        have hrpow : (N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ (-(31 : ℝ) / 100) ≤
            (N : ℝ) ^ (-(112 : ℝ) / 100) := by
          rw [← Real.rpow_add hNpos]
          exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        calc _ ≤ (4 * M * (N : ℝ) ^ (-(1 : ℝ))) *
              ((4 * C_diag + C_det * C_prob) * (N : ℝ) ^ (-(31 : ℝ) / 100)) :=
              mul_le_mul hmom1 hg2_bd (abs_nonneg _) (by positivity)
          _ = 4 * M * (4 * C_diag + C_det * C_prob) *
              ((N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ (-(31 : ℝ) / 100)) := by ring
          _ ≤ 4 * M * (4 * C_diag + C_det * C_prob) * (N : ℝ) ^ (-(112 : ℝ) / 100) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
      have hR_le : |∫ xy, Rfn xy ∂Q| ≤
          (4 * C_diag * M + 4 * C_det * (2 * M + C_prob)) * (N : ℝ) ^ (-(112 : ℝ) / 100) := by
        have ha : (N : ℝ) ^ (-((3 : ℕ) : ℝ) / 2) ≤ (N : ℝ) ^ (-(112 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        have hb : η⁻¹ ^ 3 * (N : ℝ) ^ (-(9 : ℝ)) ≤ (N : ℝ) ^ (-(112 : ℝ) / 100) := by
          calc η⁻¹ ^ 3 * (N : ℝ) ^ (-(9 : ℝ))
              ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ (-(9 : ℝ)) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη_inv_nn hη_inv 3) (by positivity)
            _ = (N : ℝ) ^ (-(6 : ℝ)) := by
                rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hNpos]; norm_num
            _ ≤ (N : ℝ) ^ (-(112 : ℝ) / 100) :=
                Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        have h1_le : 4 * C_diag * (μ₁ 3 + μ₂ 3) * (N : ℝ) ^ (-((3 : ℕ) : ℝ) / 2) ≤
            4 * C_diag * M * (N : ℝ) ^ (-(112 : ℝ) / 100) := by
          calc _ ≤ 4 * C_diag * M * (N : ℝ) ^ (-((3 : ℕ) : ℝ) / 2) := by gcongr
            _ ≤ 4 * C_diag * M * (N : ℝ) ^ (-(112 : ℝ) / 100) :=
                mul_le_mul_of_nonneg_left ha (by positivity)
        have h2_le : 4 * (C_det * η⁻¹ ^ 3) * (2 * (μ₁ (2 * 3) + μ₂ (2 * 3)) + C_prob) *
            (N : ℝ) ^ (-(9 : ℝ)) ≤
            4 * C_det * (2 * M + C_prob) * (N : ℝ) ^ (-(112 : ℝ) / 100) := by
          have hm6 : 2 * (μ₁ (2 * 3) + μ₂ (2 * 3)) + C_prob ≤ 2 * M + C_prob := by
            have : 2 * 3 = 6 := rfl; rw [this]; linarith only [hμ6]
          calc _ = 4 * C_det * (2 * (μ₁ (2 * 3) + μ₂ (2 * 3)) + C_prob) *
                (η⁻¹ ^ 3 * (N : ℝ) ^ (-(9 : ℝ))) := by ring
            _ ≤ 4 * C_det * (2 * M + C_prob) * (η⁻¹ ^ 3 * (N : ℝ) ^ (-(9 : ℝ))) := by
                have hnn : 0 ≤ η⁻¹ ^ 3 * (N : ℝ) ^ (-(9 : ℝ)) := by positivity
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hm6 (by positivity)) hnn
            _ ≤ 4 * C_det * (2 * M + C_prob) * (N : ℝ) ^ (-(112 : ℝ) / 100) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
        linarith only [hR_bd, h1_le, h2_le]
      have hdecomp : (fun xy ↦ W θ xy p *
          deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) (Z θ xy p)) =
          fun xy ↦ ((W θ xy p * Z θ xy p ^ 0) *
            iteratedDeriv 1 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 +
            (W θ xy p * Z θ xy p ^ 1) *
            iteratedDeriv 2 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0) +
            Rfn xy := by
        funext xy; dsimp only [Rfn]; ring
      have hI01 : Integrable (fun xy ↦
          (W θ xy p * Z θ xy p ^ 0) *
            iteratedDeriv 1 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 +
          (W θ xy p * Z θ xy p ^ 1) *
            iteratedDeriv 2 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0) Q :=
        hI0.add hI1
      rw [hdecomp, integral_add hI01 hR_int, integral_add hI0 hI1, hE0_zero, zero_add]
      have hcoeff : 4 * M * (4 * C_diag + C_det * C_prob) +
          (4 * C_diag * M + 4 * C_det * (2 * M + C_prob)) ≤
          (24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 := by
        have hdiff : (24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 -
            (4 * M * (4 * C_diag + C_det * C_prob) +
              (4 * C_diag * M + 4 * C_det * (2 * M + C_prob))) =
            C_diag * (24 * M ^ 2 + 24 * C_prob ^ 2 + 24 + 48 * M * C_prob + 28 * M +
              48 * C_prob) +
            C_det * (12 * M ^ 2 + 12 * C_prob ^ 2 + 12 + 20 * M * C_prob + 16 * M +
              20 * C_prob) := by ring
        have hnn : 0 ≤ (24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 -
            (4 * M * (4 * C_diag + C_det * C_prob) +
              (4 * C_diag * M + 4 * C_det * (2 * M + C_prob))) := by
          rw [hdiff]; positivity
        linarith only [hnn]
      exact ((abs_add_le _ _).trans (add_le_add hE1_bd hR_le)).trans
        (by
          calc _ = (4 * M * (4 * C_diag + C_det * C_prob) +
                  (4 * C_diag * M + 4 * C_det * (2 * M + C_prob))) *
                  (N : ℝ) ^ (-(112 : ℝ) / 100) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity))
    have hoff_term : ∀ p : UpperTri N, p.1.1 < p.1.2 →
        |∫ xy, W θ xy p *
          deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s))
            (Z θ xy p) ∂Q| ≤
          (8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2 *
            (N : ℝ) ^ (-(212 : ℝ) / 100) := by
      intro p hlt
      obtain ⟨hm0, hm1, hmj⟩ := trig_coord_moment_props hN1 h1 h2 θ p
      obtain ⟨hI0, hE0⟩ := hprod_fact p 0 1 (by omega)
      obtain ⟨hI1, hE1⟩ := hprod_fact p 1 2 (by omega)
      obtain ⟨hI2, hE2⟩ := hprod_fact p 2 3 (by omega)
      obtain ⟨hI3, hE3⟩ := hprod_fact p 3 4 (by omega)
      let Rfn : (UpperTri N → ℝ) × (UpperTri N → ℝ) → ℝ := fun xy ↦
        W θ xy p * (deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s))
            (Z θ xy p) -
          (iteratedDeriv 1 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 +
           Z θ xy p * iteratedDeriv 2 (fun s ↦
             edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 +
           (2 : ℝ)⁻¹ * Z θ xy p ^ 2 *
             iteratedDeriv 3 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 +
           (6 : ℝ)⁻¹ * Z θ xy p ^ 3 *
             iteratedDeriv 4 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0))
      have hR_taylor : ∀ (xy : (UpperTri N → ℝ) × (UpperTri N → ℝ)) (B : ℝ), 0 ≤ B →
          (∀ s ∈ Set.uIcc (0 : ℝ) (Z θ xy p),
            |iteratedDeriv 5 (fun u ↦
              edgeSmoothObs a b η (Function.update (Z θ xy) p u)) s| ≤ B) →
          |Rfn xy| ≤ (2 * B) * (|xy.1 p| ^ 5 + |xy.2 p| ^ 5) := fun xy B hB hBd ↦ by
        have hcd1 : ContDiff ℝ ∞
            (deriv (fun u ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p u))) :=
          (contDiff_infty_iff_deriv.mp (contDiff_edgeSmoothObs_line (Z θ xy) p a b hη_pos)).2
        have htay := norm_sub_taylor_sum_le hcd1 (x := Z θ xy p) 4 (M := B) fun s hs ↦ by
          rw [Real.norm_eq_abs, ← iteratedDeriv_succ']
          exact hBd s hs
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one] at htay
        have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
        have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
        have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
          Nat.factorial_one, pow_one, smul_eq_mul, hfac2, hfac3, hfac4, Real.norm_eq_abs,
          ← iteratedDeriv_succ', Nat.reduceAdd] at htay
        have hWZ5 : |W θ xy p| * |Z θ xy p| ^ 4 ≤ 32 * (|xy.1 p| ^ 5 + |xy.2 p| ^ 5) := by
          calc |W θ xy p| * |Z θ xy p| ^ 4
              ≤ (|xy.1 p| + |xy.2 p|) * (|xy.1 p| + |xy.2 p|) ^ 4 :=
                mul_le_mul (hW_le θ xy p) (pow_le_pow_left₀ (abs_nonneg _) (hZ_le θ xy p) 4)
                  (by positivity) (by positivity)
            _ = abs (|xy.1 p| + |xy.2 p|) ^ 5 := by
                rw [abs_of_nonneg (add_nonneg (abs_nonneg (xy.1 p)) (abs_nonneg (xy.2 p)))]; ring
            _ ≤ 2 ^ 5 * (abs |xy.1 p| ^ 5 + abs |xy.2 p| ^ 5) := abs_add_pow_le_two_pow _ _ 5
            _ = 32 * (|xy.1 p| ^ 5 + |xy.2 p| ^ 5) := by simp only [abs_abs]; ring
        dsimp only [Rfn]
        rw [abs_mul]
        calc |W θ xy p| * _
            ≤ |W θ xy p| * (B * |Z θ xy p| ^ 4 / 24) :=
              mul_le_mul_of_nonneg_left htay (abs_nonneg _)
          _ = (B / 24) * (|W θ xy p| * |Z θ xy p| ^ 4) := by ring
          _ ≤ (B / 24) * (32 * (|xy.1 p| ^ 5 + |xy.2 p| ^ 5)) :=
              mul_le_mul_of_nonneg_left hWZ5 (by positivity)
          _ = ((4 : ℝ) / 3 * B) * (|xy.1 p| ^ 5 + |xy.2 p| ^ 5) := by ring
          _ ≤ (2 * B) * (|xy.1 p| ^ 5 + |xy.2 p| ^ 5) :=
              mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity)
      have hR_meas : Measurable Rfn := by
        have hd1x := (measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos 1).comp
          (hmp_θ.measurable.prodMk (((continuous_apply p).comp (hZ_cont θ)).measurable))
        simp_rw [iteratedDeriv_one] at hd1x
        have hzero_m : Measurable (fun _ : (UpperTri N → ℝ) × (UpperTri N → ℝ) ↦ (0 : ℝ)) :=
          measurable_const
        have hd10 := (measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos 1).comp
          (hmp_θ.measurable.prodMk hzero_m)
        have hd20 := (measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos 2).comp
          (hmp_θ.measurable.prodMk hzero_m)
        have hd30 := (measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos 3).comp
          (hmp_θ.measurable.prodMk hzero_m)
        have hd40 := (measurable_iteratedDeriv_edgeSmoothObs_line p a b hη_pos 4).comp
          (hmp_θ.measurable.prodMk hzero_m)
        have hzp_m : Measurable (fun xy ↦ Z θ xy p) :=
          ((continuous_apply p).comp (hZ_cont θ)).measurable
        exact (hW_cont θ p).measurable.mul
          (hd1x.sub (((hd10.add (hzp_m.mul hd20)).add
            ((measurable_const.mul (hzp_m.pow_const 2)).mul hd30)).add
            ((measurable_const.mul (hzp_m.pow_const 3)).mul hd40)))
      obtain ⟨hR_int, hR_bd⟩ := prod_trig_weight_good_bad_bound hN1 h1 h2 p (by omega : 1 ≤ 5)
        hR_meas.aestronglyMeasurable hΩp_meas 9 (by positivity) (by positivity)
        (by simpa only [show (2 : ℝ) * 9 = ((18 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast] using hΩp_prob)
        (fun xy hxy ↦ hR_taylor xy C_off (zero_le_one.trans hC_off) fun s hs ↦
          (hoff_all (Z θ xy) p hlt.ne a b η s Ψ hη_pos hΨ_pos hΨ_hi
            (fun q ↦ (hΩ_good (Z θ xy) hxy _ (hza_re q) (hza_im q)).2 p s
              (hpert_uIcc xy hxy p s hs))
            ((hΩ_good (Z θ xy) hxy _ hzb_re hzb_im).2 p s
              (hpert_uIcc xy hxy p s hs))).2.2)
        (fun xy ↦ hR_taylor xy (C_det * η⁻¹ ^ 5) (by positivity) fun s _ ↦
          hdet_all (Z θ xy) p a b η hη_pos hη_le1 s 5 (by omega))
      have hE0_zero : ∫ xy, (W θ xy p * Z θ xy p ^ 0) *
          iteratedDeriv 1 (fun s ↦
            edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 ∂Q = 0 := by
        rw [hE0]; simp only [pow_zero, mul_one, hm0, zero_mul]
      have hE1_zero : ∫ xy, (W θ xy p * Z θ xy p ^ 1) *
          iteratedDeriv 2 (fun s ↦
            edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 ∂Q = 0 := by
        rw [hE1]; simp only [pow_one, hm1 hlt, zero_mul]
      have hE2_bd : |(2 : ℝ)⁻¹ * ∫ xy, (W θ xy p * Z θ xy p ^ 2) *
          iteratedDeriv 3 (fun s ↦
            edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 ∂Q| ≤
          4 * M * C_g3 * (N : ℝ) ^ (-(212 : ℝ) / 100) := by
        rw [hE2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
        have hmom2 : |∫ uv, (-Real.sin θ * uv.1 + Real.cos θ * uv.2) *
            (Real.cos θ * uv.1 + Real.sin θ * uv.2) ^ 2 ∂((ν₁ p).prod (ν₂ p))| ≤
            8 * M * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
          have hm := (hmj 2).2
          have hpow : (-((2 + 1 : ℕ) : ℝ) / 2) = -(3 : ℝ) / 2 := by norm_num
          rw [hpow] at hm
          calc _ ≤ 2 ^ 3 * (μ₁ 3 + μ₂ 3) * (N : ℝ) ^ (-(3 : ℝ) / 2) := hm
            _ ≤ 8 * M * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
                have : (2 : ℝ) ^ 3 = 8 := by norm_num
                rw [this]; gcongr
        have hg3 : |∫ x, iteratedDeriv 3 (fun s ↦
            edgeSmoothObs a b η (Function.update x p s)) 0 ∂P_θ| ≤
            C_g3 * (N : ℝ) ^ (-(62 : ℝ) / 100) := by
          simpa only [neg_div] using
            hg3_bd hN1 hfam_θ p hlt a b η Ψ (4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0))
              (4 * (N : ℝ) ^ (-(48 : ℝ) / 100)) hη_pos hη_le1
              (by simpa only [Real.rpow_one] using hη_inv) hΨ_pos hΨ_hi
              (by dsimp only [Ψ]; rw [jEdgPsi_def, neg_div]) (by positivity) ha hb Ω hΩ_meas
              (fun x hx ↦ by
                linarith only [hΩ_ent x hx p, Real.rpow_pos_of_pos hNpos (-(48 : ℝ) / 100)])
              (fun x hx z hzre hzim t ht ↦ (hΩ_good x hx z hzre hzim).2 p t ht)
              (by simpa only [show (2 : ℝ) * 9 = ((18 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast] using hprob_θ)
              (fun r E hE ↦ by
                have hs_pert : ∀ x ∈ Ω, ∀ (q : UpperTri N) (s : ℝ),
                    s ∈ Set.uIcc (0 : ℝ) (x q) →
                    |s - x q| ≤ 4 * (N : ℝ) ^ (-(48 : ℝ) / 100) := fun x hx q s hs ↦ by
                  have hxq := hΩ_ent x hx q
                  have hle : |s - x q| ≤ |x q| := by
                    rcases Set.mem_uIcc.mp hs with ⟨h0s, hsx⟩ | ⟨hxs, hs0⟩
                    · rw [abs_of_nonpos (sub_nonpos.mpr hsx), abs_of_nonneg (h0s.trans hsx)]
                      linarith
                    · rw [abs_of_nonneg (sub_nonneg.mpr hxs), abs_of_nonpos (hxs.trans hs0)]
                      linarith
                  linarith [Real.rpow_pos_of_pos hNpos (-(48 : ℝ) / 100)]
                simpa only [η, neg_div] using edgeObsPartial_skew_bound hN1 hfam_θ hlt.ne r a b E
                  hη_pos hη_le1 hη_inv hΨ_pos hΨ_hi hΩ_meas hCp
                  (zero_le_one.trans hC_det_sk) (zero_le_one.trans hC_Φ_sk) hMsk_ge1
                  hμint1 hμint2 hμint3 hμint4 hμint6 hprob_θ
                  (fun x q t m hm ↦ hdet_sk_all x q r a b η hη_pos hη_le1 t m (by omega))
                  (fun x hx ↦ (hΩ_good x hx ((E : ℂ) + (η : ℂ) * I)
                    (by simpa using hE) (by simp [η])).1)
                  (fun x hx q s hs ↦ (hΩ_good x hx ((E : ℂ) + (η : ℂ) * I)
                    (by simpa using hE) (by simp [η])).2 q s (hs_pert x hx q s hs))
                  (fun x hx q s hs ↦ hgood_sk_all x q r a b η s Ψ hη_pos hΨ_pos hΨ_hi
                    (fun q' ↦ (hΩ_good x hx _ (hza_re q') (hza_im q')).2 q s
                      (hs_pert x hx q s hs))
                    ((hΩ_good x hx _ hzb_re hzb_im).2 q s (hs_pert x hx q s hs))))
        have hrpow : (N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ (-(62 : ℝ) / 100) =
            (N : ℝ) ^ (-(212 : ℝ) / 100) := by
          rw [← Real.rpow_add hNpos]; congr 1; norm_num
        calc _ ≤ (2 : ℝ)⁻¹ * ((8 * M * (N : ℝ) ^ (-(3 : ℝ) / 2)) *
              (C_g3 * (N : ℝ) ^ (-(62 : ℝ) / 100))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hmom2 hg3 (abs_nonneg _) (by positivity)) (by norm_num)
          _ = 4 * M * C_g3 *
              ((N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ (-(62 : ℝ) / 100)) := by ring
          _ = 4 * M * C_g3 * (N : ℝ) ^ (-(212 : ℝ) / 100) := by rw [hrpow]
      have hg4_bd : |∫ x, iteratedDeriv 4 (fun s ↦
          edgeSmoothObs a b η (Function.update x p s)) 0 ∂P_θ| ≤
          (4 * C_off + C_det * C_prob) * (N : ℝ) ^ (-(31 : ℝ) / 100) := by
        simpa only [neg_div] using
          abs_integral_iteratedDeriv_even_zero_le hN1 p a b η 4 hΩ_meas
            C_off C_det C_prob 4 1 18 ((31 : ℝ) / 100) Ψ
            (zero_le_one.trans hC_off) (zero_le_one.trans hC_det) hCp
            hη_pos (by simpa only [Real.rpow_one] using hη_inv) (by norm_num)
            hΨ_pos.le (by dsimp only [Ψ]; rw [jEdgPsi_def, neg_div])
            (by simpa only [show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast] using hprob_θ)
            (fun x hx ↦ by
              have h0 : |(0 : ℝ) - x p| ≤ 4 * (N : ℝ) ^ (-(48 : ℝ) / 100) := by
                rw [zero_sub, abs_neg]
                linarith only [hΩ_ent x hx p, Real.rpow_pos_of_pos hNpos (-(48 : ℝ) / 100)]
              exact (hoff_all x p hlt.ne a b η 0 Ψ hη_pos hΨ_pos hΨ_hi
                (fun q ↦ (hΩ_good x hx _ (hza_re q) (hza_im q)).2 p 0 h0)
                ((hΩ_good x hx _ hzb_re hzb_im).2 p 0 h0)).2.1)
            (fun x ↦ hdet_all x p a b η hη_pos hη_le1 0 4 (by omega))
      have hE3_bd : |(6 : ℝ)⁻¹ * ∫ xy, (W θ xy p * Z θ xy p ^ 3) *
          iteratedDeriv 4 (fun s ↦
            edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 ∂Q| ≤
          3 * M * (4 * C_off + C_det * C_prob) * (N : ℝ) ^ (-(212 : ℝ) / 100) := by
        rw [hE3, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (6 : ℝ)⁻¹)]
        have hmom3 : |∫ uv, (-Real.sin θ * uv.1 + Real.cos θ * uv.2) *
            (Real.cos θ * uv.1 + Real.sin θ * uv.2) ^ 3 ∂((ν₁ p).prod (ν₂ p))| ≤
            16 * M * (N : ℝ) ^ (-(2 : ℝ)) := by
          have hm := (hmj 3).2
          have hpow : (-((3 + 1 : ℕ) : ℝ) / 2) = -(2 : ℝ) := by norm_num
          rw [hpow] at hm
          calc _ ≤ 2 ^ 4 * (μ₁ 4 + μ₂ 4) * (N : ℝ) ^ (-(2 : ℝ)) := hm
            _ ≤ 16 * M * (N : ℝ) ^ (-(2 : ℝ)) := by
                have : (2 : ℝ) ^ 4 = 16 := by norm_num
                rw [this]; gcongr
        have hrpow : (N : ℝ) ^ (-(2 : ℝ)) * (N : ℝ) ^ (-(31 : ℝ) / 100) ≤
            (N : ℝ) ^ (-(212 : ℝ) / 100) := by
          rw [← Real.rpow_add hNpos]
          exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        calc _ ≤ (6 : ℝ)⁻¹ * ((16 * M * (N : ℝ) ^ (-(2 : ℝ))) *
              ((4 * C_off + C_det * C_prob) * (N : ℝ) ^ (-(31 : ℝ) / 100))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hmom3 hg4_bd (abs_nonneg _) (by positivity)) (by norm_num)
          _ = ((8 : ℝ) / 3) * (M * (4 * C_off + C_det * C_prob) *
              ((N : ℝ) ^ (-(2 : ℝ)) * (N : ℝ) ^ (-(31 : ℝ) / 100))) := by ring
          _ ≤ 3 * (M * (4 * C_off + C_det * C_prob) *
              ((N : ℝ) ^ (-(2 : ℝ)) * (N : ℝ) ^ (-(31 : ℝ) / 100))) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 3 * M * (4 * C_off + C_det * C_prob) *
              ((N : ℝ) ^ (-(2 : ℝ)) * (N : ℝ) ^ (-(31 : ℝ) / 100)) := by ring
          _ ≤ 3 * M * (4 * C_off + C_det * C_prob) * (N : ℝ) ^ (-(212 : ℝ) / 100) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
      have hR_le : |∫ xy, Rfn xy ∂Q| ≤
          (2 * C_off * M + 2 * C_det * (2 * M + C_prob)) * (N : ℝ) ^ (-(212 : ℝ) / 100) := by
        have ha : (N : ℝ) ^ (-((5 : ℕ) : ℝ) / 2) ≤ (N : ℝ) ^ (-(212 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        have hb : η⁻¹ ^ 5 * (N : ℝ) ^ (-(9 : ℝ)) ≤ (N : ℝ) ^ (-(212 : ℝ) / 100) := by
          calc η⁻¹ ^ 5 * (N : ℝ) ^ (-(9 : ℝ))
              ≤ (N : ℝ) ^ 5 * (N : ℝ) ^ (-(9 : ℝ)) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη_inv_nn hη_inv 5) (by positivity)
            _ = (N : ℝ) ^ (-(4 : ℝ)) := by
                rw [← Real.rpow_natCast (N : ℝ) 5, ← Real.rpow_add hNpos]; norm_num
            _ ≤ (N : ℝ) ^ (-(212 : ℝ) / 100) :=
                Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        have h1_le : 2 * C_off * (μ₁ 5 + μ₂ 5) * (N : ℝ) ^ (-((5 : ℕ) : ℝ) / 2) ≤
            2 * C_off * M * (N : ℝ) ^ (-(212 : ℝ) / 100) := by
          calc _ ≤ 2 * C_off * M * (N : ℝ) ^ (-((5 : ℕ) : ℝ) / 2) := by gcongr
            _ ≤ 2 * C_off * M * (N : ℝ) ^ (-(212 : ℝ) / 100) :=
                mul_le_mul_of_nonneg_left ha (by positivity)
        have h2_le : 2 * (C_det * η⁻¹ ^ 5) * (2 * (μ₁ (2 * 5) + μ₂ (2 * 5)) + C_prob) *
            (N : ℝ) ^ (-(9 : ℝ)) ≤
            2 * C_det * (2 * M + C_prob) * (N : ℝ) ^ (-(212 : ℝ) / 100) := by
          have hm10 : 2 * (μ₁ (2 * 5) + μ₂ (2 * 5)) + C_prob ≤ 2 * M + C_prob := by
            have : 2 * 5 = 10 := rfl; rw [this]; linarith only [hμ10]
          calc _ = 2 * C_det * (2 * (μ₁ (2 * 5) + μ₂ (2 * 5)) + C_prob) *
                (η⁻¹ ^ 5 * (N : ℝ) ^ (-(9 : ℝ))) := by ring
            _ ≤ 2 * C_det * (2 * M + C_prob) * (η⁻¹ ^ 5 * (N : ℝ) ^ (-(9 : ℝ))) := by
                have hnn : 0 ≤ η⁻¹ ^ 5 * (N : ℝ) ^ (-(9 : ℝ)) := by positivity
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hm10 (by positivity)) hnn
            _ ≤ 2 * C_det * (2 * M + C_prob) * (N : ℝ) ^ (-(212 : ℝ) / 100) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
        linarith only [hR_bd, h1_le, h2_le]
      have hdecomp : (fun xy ↦ W θ xy p *
          deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) (Z θ xy p)) =
          fun xy ↦ (((W θ xy p * Z θ xy p ^ 0) *
            iteratedDeriv 1 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 +
            (W θ xy p * Z θ xy p ^ 1) *
            iteratedDeriv 2 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0) +
            ((2 : ℝ)⁻¹ * ((W θ xy p * Z θ xy p ^ 2) *
            iteratedDeriv 3 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0) +
            (6 : ℝ)⁻¹ * ((W θ xy p * Z θ xy p ^ 3) *
            iteratedDeriv 4 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0))) +
            Rfn xy := by
        funext xy; dsimp only [Rfn]; ring
      have hI01 : Integrable (fun xy ↦
          (W θ xy p * Z θ xy p ^ 0) *
            iteratedDeriv 1 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 +
          (W θ xy p * Z θ xy p ^ 1) *
            iteratedDeriv 2 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0) Q :=
        hI0.add hI1
      have hI2' : Integrable (fun xy ↦ (2 : ℝ)⁻¹ * ((W θ xy p * Z θ xy p ^ 2) *
          iteratedDeriv 3 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0)) Q :=
        hI2.const_mul (2 : ℝ)⁻¹
      have hI3' : Integrable (fun xy ↦ (6 : ℝ)⁻¹ * ((W θ xy p * Z θ xy p ^ 3) *
          iteratedDeriv 4 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0)) Q :=
        hI3.const_mul (6 : ℝ)⁻¹
      have hI23 : Integrable (fun xy ↦
          (2 : ℝ)⁻¹ * ((W θ xy p * Z θ xy p ^ 2) *
            iteratedDeriv 3 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0) +
          (6 : ℝ)⁻¹ * ((W θ xy p * Z θ xy p ^ 3) *
            iteratedDeriv 4 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0)) Q :=
        hI2'.add hI3'
      have hI0123 : Integrable (fun xy ↦
          ((W θ xy p * Z θ xy p ^ 0) *
            iteratedDeriv 1 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0 +
          (W θ xy p * Z θ xy p ^ 1) *
            iteratedDeriv 2 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0) +
          ((2 : ℝ)⁻¹ * ((W θ xy p * Z θ xy p ^ 2) *
            iteratedDeriv 3 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0) +
          (6 : ℝ)⁻¹ * ((W θ xy p * Z θ xy p ^ 3) *
            iteratedDeriv 4 (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) 0))) Q :=
        hI01.add hI23
      rw [hdecomp, integral_add hI0123 hR_int, integral_add hI01 hI23, integral_add hI0 hI1,
        integral_add hI2' hI3', integral_const_mul, integral_const_mul,
        hE0_zero, hE1_zero, add_zero, zero_add]
      have hcoeff : 4 * M * C_g3 + 3 * M * (4 * C_off + C_det * C_prob) +
          (2 * C_off * M + 2 * C_det * (2 * M + C_prob)) ≤
          (8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2 := by
        have hdiff : (8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2 -
            (4 * M * C_g3 + 3 * M * (4 * C_off + C_det * C_prob) +
              (2 * C_off * M + 2 * C_det * (2 * M + C_prob))) =
            C_g3 * (8 * M ^ 2 + 8 * C_prob ^ 2 + 8 + 16 * M * C_prob + 12 * M + 16 * C_prob) +
            C_off * (20 * M ^ 2 + 20 * C_prob ^ 2 + 20 + 40 * M * C_prob + 26 * M + 40 * C_prob) +
            C_det * (8 * M ^ 2 + 8 * C_prob ^ 2 + 8 + 13 * M * C_prob + 12 * M +
              14 * C_prob) := by ring
        have hnn : 0 ≤ (8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2 -
            (4 * M * C_g3 + 3 * M * (4 * C_off + C_det * C_prob) +
              (2 * C_off * M + 2 * C_det * (2 * M + C_prob))) := by
          rw [hdiff]; positivity
        linarith only [hnn]
      exact ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hE2_bd hE3_bd)) hR_le)).trans
        (by
          calc _ = (4 * M * C_g3 + 3 * M * (4 * C_off + C_det * C_prob) +
                  (2 * C_off * M + 2 * C_det * (2 * M + C_prob))) *
                  (N : ℝ) ^ (-(212 : ℝ) / 100) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity))
    set S_diag : Finset (UpperTri N) := Finset.univ.filter fun p : UpperTri N ↦ p.1.1 = p.1.2
    set S_off : Finset (UpperTri N) := Finset.univ.filter fun p : UpperTri N ↦ ¬p.1.1 = p.1.2
    have hcard_diag : (S_diag.card : ℝ) ≤ (N : ℝ) := by
      have hle : S_diag.card ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_le_card_of_injOn (fun p : UpperTri N ↦ p.1.1)
          (fun _ _ ↦ Finset.mem_univ _) fun p hp q hq hpq ↦ by
            dsimp only at hpq
            have hpe : p.1.1 = p.1.2 := (Finset.mem_filter.mp hp).2
            have hqe : q.1.1 = q.1.2 := (Finset.mem_filter.mp hq).2
            exact Subtype.ext (Prod.ext hpq (by rw [← hpe, ← hqe, hpq]))
      rw [Finset.card_univ, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hcard_off : (S_off.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hle : S_off.card ≤ Fintype.card (Fin N × Fin N) :=
        (Finset.card_le_univ S_off).trans (Fintype.card_subtype_le _)
      rw [Fintype.card_prod, Fintype.card_fin, ← sq] at hle
      exact_mod_cast hle
    dsimp only [F']
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : UpperTri N ↦ p.1.1 = p.1.2)]
    have hsum_diag : |∑ p ∈ S_diag, ∫ xy, W θ xy p *
        deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) (Z θ xy p) ∂Q| ≤
        (24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 * (N : ℝ) ^ (-(12 : ℝ) / 100) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ S_diag, |∫ xy, W θ xy p *
              deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s))
                (Z θ xy p) ∂Q|
          ≤ ∑ _p ∈ S_diag, ((24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 *
              (N : ℝ) ^ (-(112 : ℝ) / 100)) :=
            Finset.sum_le_sum fun p hp ↦ hdiag_term p (Finset.mem_filter.mp hp).2
        _ = (S_diag.card : ℝ) * ((24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 *
              (N : ℝ) ^ (-(112 : ℝ) / 100)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 *
              (N : ℝ) ^ (-(112 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_right hcard_diag (by positivity)
        _ = (24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 *
              ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(112 : ℝ) / 100)) := by
            rw [Real.rpow_one]; ring
        _ = (24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 *
              (N : ℝ) ^ (-(12 : ℝ) / 100) := by
            rw [← Real.rpow_add hNpos]; congr 2; norm_num
    have hsum_off : |∑ p ∈ S_off, ∫ xy, W θ xy p *
        deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s)) (Z θ xy p) ∂Q| ≤
        (8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2 *
          (N : ℝ) ^ (-(12 : ℝ) / 100) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ S_off, |∫ xy, W θ xy p *
              deriv (fun s ↦ edgeSmoothObs a b η (Function.update (Z θ xy) p s))
                (Z θ xy p) ∂Q|
          ≤ ∑ _p ∈ S_off, ((8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2 *
              (N : ℝ) ^ (-(212 : ℝ) / 100)) :=
            Finset.sum_le_sum fun p hp ↦
              hoff_term p (lt_of_le_of_ne p.2 (Finset.mem_filter.mp hp).2)
        _ = (S_off.card : ℝ) * ((8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2 *
              (N : ℝ) ^ (-(212 : ℝ) / 100)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) ^ 2 * ((8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2 *
              (N : ℝ) ^ (-(212 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_right hcard_off (by positivity)
        _ = (8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2 *
              ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(212 : ℝ) / 100)) := by
            rw [Real.rpow_two]; ring
        _ = (8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2 *
              (N : ℝ) ^ (-(12 : ℝ) / 100) := by
            rw [← Real.rpow_add hNpos]; congr 2; norm_num
    have hcoeff_tot : (24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 +
        (8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2 ≤ C_step := by
      dsimp only [C_step]
      have h1 : (24 * C_diag + 12 * C_det) + (8 * C_g3 + 20 * C_off + 8 * C_det) ≤
          100 * (C_diag + C_off + C_g3 + C_det) := by
        linarith only [hC_diag, hC_off, hCg3, hC_det]
      calc _ = ((24 * C_diag + 12 * C_det) + (8 * C_g3 + 20 * C_off + 8 * C_det)) *
              (M + C_prob + 1) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    exact ((abs_add_le _ _).trans (add_le_add hsum_diag hsum_off)).trans
      (by
        calc _ = ((24 * C_diag + 12 * C_det) * (M + C_prob + 1) ^ 2 +
                (8 * C_g3 + 20 * C_off + 8 * C_det) * (M + C_prob + 1) ^ 2) *
                (N : ℝ) ^ (-(12 : ℝ) / 100) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff_tot (by positivity))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := F') (s := Set.Icc 0 (Real.pi / 2))
    (fun θ _ ↦ (hderiv_F θ).hasDerivWithinAt)
    (fun θ _ ↦ by rw [Real.norm_eq_abs]; exact hF'_bd θ)
    (convex_Icc 0 (Real.pi / 2))
    (Set.left_mem_Icc.mpr (by positivity))
    (Set.right_mem_Icc.mpr (by positivity))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
    abs_of_pos (by positivity : 0 < Real.pi / 2), abs_sub_comm, hF0, hFpi2] at hmvt
  have hpi2_le : Real.pi / 2 ≤ 2 := by linarith only [Real.pi_le_four]
  calc |(∫ x, edgeSmoothObs a b η x ∂P₁) - ∫ y, edgeSmoothObs a b η y ∂P₂|
      ≤ (C_step * (N : ℝ) ^ (-(12 : ℝ) / 100)) * (Real.pi / 2) := hmvt
    _ ≤ (C_step * (N : ℝ) ^ (-(12 : ℝ) / 100)) * 2 :=
        mul_le_mul_of_nonneg_left hpi2_le (by positivity)
    _ = (2 * C_step) * (N : ℝ) ^ (-(12 : ℝ) / 100) := by ring

end GreenComparisonMain

/-! ### Section 2: Joint `k`-Point Airy Edge Universality for Real Symmetric Wigner Matrices -/

section JointEdgeUniversality

private lemma jointEdgeEvent_prob_eq_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} (P : Measure Ω) (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ ω, (H ω).IsHermitian) (hH_meas : Measurable H)
    (ν : UpperTri N → Measure ℝ)
    (hmap : P.map H = (Measure.pi ν).map (symmMatrixOfUpper N)) (s : Fin k → ℝ) :
    P.real {ω | ∀ r : Fin k, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ((if hr : r.val < N then (hH ω).eigenvalues₀ ⟨r.val, by simpa using hr⟩ else 0) - 2) ≤
        s r} =
    (Measure.pi ν).real {x | ∀ r : Fin k, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ((if hr : r.val < N then
        (isHermitian_symmMatrixOfUpper N x).eigenvalues₀ ⟨r.val, by simpa using hr⟩
      else 0) - 2) ≤ s r} := by
  have hconj_cont : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ ↦ Aᴴ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
  have hHerm_closed : IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A.IsHermitian} :=
    isClosed_eq hconj_cont continuous_id
  let K : Set {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} :=
    {A | ∀ r : Fin k, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ((if hr : r.val < N then A.2.eigenvalues₀ ⟨r.val, by simpa using hr⟩ else 0) - 2) ≤
        s r}
  have hK_closed : IsClosed K := by
    have hK_eq : K = ⋂ r : Fin k, {A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} |
        (N : ℝ) ^ ((2 : ℝ) / 3) *
          ((if hr : r.val < N then A.2.eigenvalues₀ ⟨r.val, by simpa using hr⟩ else 0) - 2) ≤
            s r} := by
      ext A; simp [K]
    rw [hK_eq]
    refine isClosed_iInter fun r ↦ ?_
    by_cases hr : r.val < N
    · simp only [hr, ↓reduceDIte]
      have hev : Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
          A.2.eigenvalues₀ ⟨r.val, by simpa using hr⟩) := by
        simpa only [Function.comp_def] using
          (continuous_apply (⟨r.val, by simpa using hr⟩ : Fin (Fintype.card (Fin N)))).comp
            (Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ))
      exact isClosed_le (continuous_const.mul (hev.sub continuous_const)) continuous_const
    · simp only [hr, ↓reduceDIte]
      exact isClosed_const
  let S : Set (Matrix (Fin N) (Fin N) ℂ) := Subtype.val '' K
  have hS_meas : MeasurableSet S :=
    (hHerm_closed.isClosedMap_subtype_val K hK_closed).measurableSet
  have hpre1 : H ⁻¹' S = {ω | ∀ r : Fin k, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ((if hr : r.val < N then (hH ω).eigenvalues₀ ⟨r.val, by simpa using hr⟩ else 0) - 2) ≤
        s r} := by
    ext ω
    constructor
    · rintro ⟨⟨A, hA⟩, hAK, hAeq⟩
      simp only at hAeq
      subst hAeq
      exact hAK
    · intro hω
      exact ⟨⟨H ω, hH ω⟩, hω, rfl⟩
  have hpre2 : (symmMatrixOfUpper N) ⁻¹' S = {x | ∀ r : Fin k, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ((if hr : r.val < N then
        (isHermitian_symmMatrixOfUpper N x).eigenvalues₀ ⟨r.val, by simpa using hr⟩
      else 0) - 2) ≤ s r} := by
    ext x
    constructor
    · rintro ⟨⟨A, hA⟩, hAK, hAeq⟩
      simp only at hAeq
      subst hAeq
      exact hAK
    · intro hx
      exact ⟨⟨symmMatrixOfUpper N x, isHermitian_symmMatrixOfUpper N x⟩, hx, rfl⟩
  rw [← hpre1, ← hpre2, Measure.real_def, Measure.real_def,
    ← Measure.map_apply hH_meas hS_meas, hmap,
    Measure.map_apply (measurable_symmMatrixOfUpper N) hS_meas]

/-- **Joint `k`-point Airy edge universality for real symmetric Wigner matrices**: for any real
symmetric standard Wigner ensemble `(P, H)` with uniform finite moments of all orders `p ≥ 1`,
every `k : ℕ`, and every threshold tuple `s : Fin k → ℝ`, the joint `k`-point Airy-rescaled
upper-edge probability converges to `goeEdgeLimitCdf k s`. -/
theorem tendsto_joint_edge_prob_real_wigner
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (s : Fin k → ℝ) :
    Tendsto (fun n : ℕ ↦
      (P (n + 1)).real {ω | ∀ r : Fin k,
        ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((if hr : r.val < n + 1 then
            ((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀
              ⟨r.val, by simpa using hr⟩
          else 0) - 2) ≤ s r})
      atTop (𝓝 (goeEdgeLimitCdf k s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L : ℝ := goeEdgeLimitCdf k s
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp
    ((continuous_goeEdgeLimitCdf k).continuousAt (x := s)) (ε / 4) (by linarith)
  let s_lo : Fin k → ℝ := fun r ↦ s r - δ / 2
  let s_hi : Fin k → ℝ := fun r ↦ s r + δ / 2
  have hlo_dist : dist s_lo s < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro r
    rw [Real.dist_eq]
    have hsub : s_lo r - s r = -(δ / 2) := by dsimp only [s_lo]; ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hhi_dist : dist s_hi s < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro r
    rw [Real.dist_eq]
    have hsub : s_hi r - s r = δ / 2 := by dsimp only [s_hi]; ring
    rw [hsub, abs_of_pos (by positivity)]
    linarith
  have hL_lo : L - ε / 4 < goeEdgeLimitCdf k s_lo := by
    have h := hδ_cont hlo_dist
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  have hL_hi : goeEdgeLimitCdf k s_hi < L + ε / 4 := by
    have h := hδ_cont hhi_dist
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  obtain ⟨N_glo, hN_glo⟩ := Metric.tendsto_atTop.mp (tendsto_goe_joint_edge_prob s_lo)
    (ε / 4) (by linarith)
  obtain ⟨N_ghi, hN_ghi⟩ := Metric.tendsto_atTop.mp (tendsto_goe_joint_edge_prob s_hi)
    (ε / 4) (by linarith)
  let μ_goe : ℕ → ℝ := fun p ↦ 2 * Real.exp 1 * Real.Gamma ((p : ℝ) + 1)
  obtain ⟨N_sH, C_sH, hNsH, hCsH, hsH⟩ := edge_poisson_sandwich μ s 1
  obtain ⟨N_sGlo, C_sGlo, hNsGlo, hCsGlo, hsGlo⟩ := edge_poisson_sandwich μ_goe s_lo 1
  obtain ⟨N_sGhi, C_sGhi, hNsGhi, hCsGhi, hsGhi⟩ := edge_poisson_sandwich μ_goe s_hi 1
  obtain ⟨N_cmp, C_cmp, hNcmp, hCcmp, hcmp⟩ := tendsto_integral_edgeSmoothObs_sub k μ μ_goe
  set S_max : ℝ := Finset.univ.sup' ⟨0, by simp⟩
    (fun r : Fin (k + 1) ↦ if hr : r.val < k then |s ⟨r.val, hr⟩| else 0) + 1
  have hS_max_ge : ∀ r : Fin k, |s r| ≤ S_max := fun r ↦ by
    have hsup := Finset.le_sup'
      (f := fun j : Fin (k + 1) ↦ if hj : j.val < k then |s ⟨j.val, hj⟩| else 0)
      (Finset.mem_univ (⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (k + 1)))
    simp only [r.isLt, ↓reduceDIte, Fin.eta] at hsup
    linarith
  have hS_max_nn : 0 ≤ S_max := by
    have h0 := Finset.le_sup'
      (f := fun j : Fin (k + 1) ↦ if hj : j.val < k then |s ⟨j.val, hj⟩| else 0)
      (Finset.mem_univ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)))
    simp only [lt_irrefl, ↓reduceDIte] at h0
    linarith
  obtain ⟨N_sh, _, hN_sh⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := 2) (α := edgeDelta) (ε := δ / 2) (by rw [edgeDelta_def]; norm_num) (by positivity)
  obtain ⟨N_win, _, hN_win⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := S_max + 1) (α := edgeEps0) (ε := 4) (by rw [edgeEps0_def]; norm_num) (by norm_num)
  obtain ⟨N_err1, _, hN_err1⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := C_sH + C_sGlo + C_sGhi + 1) (α := 1) (ε := ε / 8) (by norm_num) (by linarith)
  obtain ⟨N_err2, _, hN_err2⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := C_cmp + 1) (α := (12 : ℝ) / 100) (ε := ε / 8) (by norm_num) (by linarith)
  set N_big : ℕ := max (max N_glo N_ghi) (max (max N_sH (max N_sGlo N_sGhi))
    (max N_cmp (max N_sh (max N_win (max N_err1 N_err2)))))
  refine ⟨N_big, fun n hn ↦ ?_⟩
  set N : ℕ := n + 1
  have hN1 : 1 ≤ N := Nat.succ_pos n
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hn_glo : N_glo ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_ghi : N_ghi ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hN_ge_big : N_big ≤ N := hn.trans (Nat.le_succ n)
  have hN_sH : N_sH ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN_ge_big
  have hN_sGlo : N_sGlo ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_max_left _ _).trans (le_max_right _ _))).trans hN_ge_big
  have hN_sGhi : N_sGhi ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_left _ _).trans (le_max_right _ _))).trans hN_ge_big
  have hN_cmp : N_cmp ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge_big
  have hN_sh' : N_sh ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge_big
  have hN_win' : N_win ≤ N :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge_big
  have hN_err1' : N_err1 ≤ N :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge_big
  have hN_err2' : N_err2 ≤ N :=
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge_big
  obtain ⟨νH, hfamH, hmapH⟩ :=
    exists_standardRealWignerFamily_of_isStandardWignerMatrix P H hW hsym hmom hN1
  obtain ⟨νG, hfamG, hmapG⟩ := exists_standardRealWignerFamily_goe hN1
  have : ∀ q, IsProbabilityMeasure (νG q) :=
    ((isStandardRealWignerFamily_def N νG 2 μ_goe).mp hfamG).1
  have hH_meas : Measurable (H N) := Matrix.measurable_iff.mpr fun i j ↦
    ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
      ((isStandardWignerMatrix_def _ _ _).mp (hW N hN1)).1).2.2.2.2.1 i j
  have hG_meas : Measurable (gaussianEnsemble 1 N) := Matrix.measurable_iff.mpr fun i j ↦
    ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
      (isAsymptoticWignerMatrix_gaussianEnsemble_one N hN1)).2.2.2.2.1 i j
  have hpH_eq := jointEdgeEvent_prob_eq_of_map_eq (P N) (H N) (hW N hN1).isHermitian hH_meas νH
    hmapH s
  have hpGlo_eq := jointEdgeEvent_prob_eq_of_map_eq (gaussianMatrixMeasure N) (gaussianEnsemble 1 N)
    (isHermitian_gaussianEnsemble 1 N) hG_meas νG hmapG s_lo
  have hpGhi_eq := jointEdgeEvent_prob_eq_of_map_eq (gaussianMatrixMeasure N) (gaussianEnsemble 1 N)
    (isHermitian_gaussianEnsemble 1 N) hG_meas νG hmapG s_hi
  have hη_pos : 0 < edgeEta N := by rw [edgeEta_def]; exact Real.rpow_pos_of_pos hNpos _
  have hsh_le : 2 * edgeShift N ≤ (δ / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
    have h2 := hN_sh N hN_sh'
    rw [edgeShift_def, sub_eq_add_neg, Real.rpow_add hNpos]
    calc 2 * ((N : ℝ) ^ (-(2 : ℝ) / 3) * (N : ℝ) ^ (-edgeDelta))
        = (2 * (N : ℝ) ^ (-edgeDelta)) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by ring
      _ ≤ (δ / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hNpos _).le
  have hmono_lo : ∀ r : Fin k, edgeThresh N (s_lo r) + edgeShift N ≤
      edgeThresh N (s r) - edgeShift N := fun r ↦ by
    rw [edgeThresh_def, edgeThresh_def]
    have hdiff : s r - s_lo r = δ / 2 := by dsimp only [s_lo]; ring
    linarith [show s r * (N : ℝ) ^ (-(2 : ℝ) / 3) - s_lo r * (N : ℝ) ^ (-(2 : ℝ) / 3) =
      (δ / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3) by rw [← sub_mul, hdiff]]
  have hmono_hi : ∀ r : Fin k, edgeThresh N (s r) + edgeShift N ≤
      edgeThresh N (s_hi r) - edgeShift N := fun r ↦ by
    rw [edgeThresh_def, edgeThresh_def]
    have hdiff : s_hi r - s r = δ / 2 := by dsimp only [s_hi]; ring
    linarith [show s_hi r * (N : ℝ) ^ (-(2 : ℝ) / 3) - s r * (N : ℝ) ^ (-(2 : ℝ) / 3) =
      (δ / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3) by rw [← sub_mul, hdiff]]
  have hwin_b : |edgeUpper N - 2| ≤ 4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := by
    rw [edgeUpper_def]
    have h1 : 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) + edgeShift N - 2 =
        (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) + edgeShift N := by ring
    rw [h1]
    have hsh_le_u : edgeShift N ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := by
      rw [edgeShift_def]
      exact Real.rpow_le_rpow_of_exponent_le hNge1
        (by rw [edgeDelta_def, edgeEps0_def]; norm_num)
    have hpos_u : 0 < (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := Real.rpow_pos_of_pos hNpos _
    have hpos_sh : 0 < edgeShift N := by rw [edgeShift_def]; exact Real.rpow_pos_of_pos hNpos _
    rw [abs_of_pos (by linarith only [hpos_u, hpos_sh])]
    linarith only [hsh_le_u, hpos_u]
  have hwin_a : ∀ (sg : ℝ) (r : Fin k), |sg| ≤ 1 →
      |(edgeThresh N (s r) + sg * edgeShift N) - 2| ≤
        4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := fun sg r hsg ↦ by
    rw [edgeThresh_def]
    have h1 : (2 + s r * (N : ℝ) ^ (-(2 : ℝ) / 3) + sg * edgeShift N) - 2 =
        s r * (N : ℝ) ^ (-(2 : ℝ) / 3) + sg * edgeShift N := by ring
    rw [h1]
    have hℓ_le : edgeShift N ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [edgeShift_def]
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (by rw [edgeDelta_def]; norm_num)
    have hℓ_pos : 0 < edgeShift N := by rw [edgeShift_def]; exact Real.rpow_pos_of_pos hNpos _
    have hwin' := hN_win N hN_win'
    have hrpow_pos := Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + edgeEps0)
    have hS_le : (S_max + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3) ≤
        4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := by
      have hfac : (N : ℝ) ^ (-(2 : ℝ) / 3) =
          (N : ℝ) ^ (-edgeEps0) * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      rw [hfac, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hwin' hrpow_pos.le
    calc |s r * (N : ℝ) ^ (-(2 : ℝ) / 3) + sg * edgeShift N|
        ≤ |s r * (N : ℝ) ^ (-(2 : ℝ) / 3)| + |sg * edgeShift N| := abs_add_le _ _
      _ = |s r| * (N : ℝ) ^ (-(2 : ℝ) / 3) + |sg| * edgeShift N := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _), abs_of_pos hℓ_pos]
      _ ≤ S_max * (N : ℝ) ^ (-(2 : ℝ) / 3) + 1 * (N : ℝ) ^ (-(2 : ℝ) / 3) :=
          add_le_add (mul_le_mul_of_nonneg_right (hS_max_ge r) (Real.rpow_pos_of_pos hNpos _).le)
            (mul_le_mul hsg hℓ_le hℓ_pos.le zero_le_one)
      _ = (S_max + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by ring
      _ ≤ 4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := hS_le
  have hwin_sub : ∀ r : Fin k, |(edgeThresh N (s r) - edgeShift N) - 2| ≤
      4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := fun r ↦ by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hwin_a (-1) r (by norm_num)
  have hwin_add : ∀ r : Fin k, |(edgeThresh N (s r) + edgeShift N) - 2| ≤
      4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + edgeEps0) := fun r ↦ by
    simpa only [one_mul] using hwin_a 1 r (by norm_num)
  obtain ⟨hH_lo, hH_hi⟩ := hsH N hN_sH νH c₂ hfamH
  obtain ⟨_, hGlo_hi⟩ := hsGlo N hN_sGlo νG 2 hfamG
  obtain ⟨hGhi_lo, _⟩ := hsGhi N hN_sGhi νG 2 hfamG
  simp only [pow_one] at hH_lo hH_hi hGlo_hi hGhi_lo
  have hcmp_sub := hcmp hN_cmp hfamH hfamG (fun r ↦ edgeThresh N (s r) - edgeShift N)
    (edgeUpper N) hwin_sub hwin_b
  have hcmp_add := hcmp hN_cmp hfamH hfamG (fun r ↦ edgeThresh N (s r) + edgeShift N)
    (edgeUpper N) hwin_add hwin_b
  have hI_mono_lo :
      ∫ x, edgeSmoothObs (fun r ↦ edgeThresh N (s_lo r) + edgeShift N)
        (edgeUpper N) (edgeEta N) x ∂Measure.pi νG ≤
      ∫ x, edgeSmoothObs (fun r ↦ edgeThresh N (s r) - edgeShift N)
        (edgeUpper N) (edgeEta N) x ∂Measure.pi νG :=
    integral_mono (integrable_edgeSmoothObs _ _ hη_pos) (integrable_edgeSmoothObs _ _ hη_pos)
      fun x ↦ edgeSmoothObs_mono_left hmono_lo hη_pos x
  have hI_mono_hi :
      ∫ x, edgeSmoothObs (fun r ↦ edgeThresh N (s r) + edgeShift N)
        (edgeUpper N) (edgeEta N) x ∂Measure.pi νG ≤
      ∫ x, edgeSmoothObs (fun r ↦ edgeThresh N (s_hi r) - edgeShift N)
        (edgeUpper N) (edgeEta N) x ∂Measure.pi νG :=
    integral_mono (integrable_edgeSmoothObs _ _ hη_pos) (integrable_edgeSmoothObs _ _ hη_pos)
      fun x ↦ edgeSmoothObs_mono_left hmono_hi hη_pos x
  have herr1 : (C_sH + C_sGlo + C_sGhi) / (N : ℝ) ≤ ε / 8 := by
    have h1 := hN_err1 N hN_err1'
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at h1
    have h2 : (C_sH + C_sGlo + C_sGhi) / (N : ℝ) ≤ (C_sH + C_sGlo + C_sGhi + 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hNpos.le
    linarith
  have herr2 : C_cmp * (N : ℝ) ^ (-(12 : ℝ) / 100) ≤ ε / 8 := by
    have h1 := hN_err2 N hN_err2'
    have h2 : C_cmp * (N : ℝ) ^ (-(12 : ℝ) / 100) ≤
        (C_cmp + 1) * (N : ℝ) ^ (-(12 : ℝ) / 100) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hNpos _).le
    linarith
  have hgoe_lo := hN_glo n hn_glo
  have hgoe_hi := hN_ghi n hn_ghi
  rw [Real.dist_eq] at hgoe_lo hgoe_hi ⊢
  have hC_sH_div :
      C_sH / (N : ℝ) + C_sGlo / (N : ℝ) ≤ (C_sH + C_sGlo + C_sGhi) / (N : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  have hC_sH_div' :
      C_sH / (N : ℝ) + C_sGhi / (N : ℝ) ≤ (C_sH + C_sGlo + C_sGhi) / (N : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  have hlow : L - ε < (P N).real {ω | ∀ r : Fin k, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ((if hr : r.val < N then
        ((hW N hN1).isHermitian ω).eigenvalues₀ ⟨r.val, by simpa using hr⟩
      else 0) - 2) ≤ s r} := by
    have h1 := (abs_lt.mp hgoe_lo).1
    have h2 := (abs_le.mp hcmp_sub).1
    have hN_cast : ((n : ℝ) + 1) = (N : ℝ) := by simp [N]
    rw [hN_cast] at h1
    linarith
  have hhigh : (P N).real {ω | ∀ r : Fin k, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ((if hr : r.val < N then
        ((hW N hN1).isHermitian ω).eigenvalues₀ ⟨r.val, by simpa using hr⟩
      else 0) - 2) ≤ s r} < L + ε := by
    have h1 := (abs_lt.mp hgoe_hi).2
    have h2 := (abs_le.mp hcmp_add).2
    have hN_cast : ((n : ℝ) + 1) = (N : ℝ) := by simp [N]
    rw [hN_cast] at h1
    linarith
  have hN_cast : ((n : ℝ) + 1) = (N : ℝ) := by simp [N]
  simpa only [hN_cast] using abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

end JointEdgeUniversality

end ProbabilityTheory
