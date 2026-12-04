/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BumpingInduction
public import PaperLib.Analysis.SeveralComplexVariablesDbar.ModelReduction

/-!
# Final Outward Radial Bump at an Isolated Levi-Degeneracy Origin

When the Levi-degeneracy locus of a real-analytic pseudoconvex graph `φ` is isolated at `0`,
the real-analytic Łojasiewicz inequality (`exists_lojasiewicz_zero_at_origin`) bounds the reduced
Levi form from below by a power of `radSq q`. A single outward radial bump `B = bumpFun Mb radSq 0`
then supplies the hypotheses of `hasDFModel_of_outward_bumping` (`ModelReduction.lean`), yielding
`bumping_final_dim0` (`ℂ²`) and `bumping_final_dim1` (`ℂ³`).
-/

public section

noncomputable section

open scoped ComplexConjugate Topology
open Filter Metric Set ContinuousLinearMap

namespace Complex

section BumpingFinalSec

/-- Unified final outward bump: once `radSq q ^ N * ‖v'‖ ^ 2 ≤ C * (redLevi φ q v' v').re` near `0`,
one single radial bump `B = bumpFun Mb radSq 0` produces the full `hasDFModel_of_outward_bumping`
polynomial model containment conclusion. -/
private lemma bumping_final_of_lojasiewicz {m L : ℕ} (hm : m ≤ 1) (hL : 1 ≤ L)
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {p : EuclideanSpace ℂ (Fin (m + 2))}
    (G : GraphNormalForm m L Ω p) (hp : p ∈ frontier Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ G.ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hφ_le : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ, φ q ≤ G.φ q)
    (hφ_O : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))))
      (fun q ↦ G.φ q - φ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)))
    {C : ℝ} {N : ℕ} (hC : 0 < C) (_hN : 1 ≤ N)
    (hLoj : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))),
      ∀ v' : EuclideanSpace ℂ (Fin (m + 1)),
        radSq q ^ N * ‖v'‖ ^ 2 ≤ C * (redLevi φ q v' v').re) :
    IsLocallyBumpableAt Ω p ∧ ∀ M₀ : ℕ,
    ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin (m + 2))))
      (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)))
      (R_poly H_poly : BivarMixedPoly) (s : EuclideanSpace ℂ (Fin (m + 2)) → ℝ)
      (k M : ℕ) (C_mod : ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
      AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧
      (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧ (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧
      1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C_mod ∧
      IsPluriharmonicFreeBivarPoly R_poly ∧ IsPluriharmonicFreeBivarPoly H_poly ∧
      (∀ a ∈ H_poly.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) ∧
      H_poly.support.Nonempty ∧
      (∃ z' : EuclideanSpace ℂ (Fin (m + 1)), hermitianPart H_poly (tangEmbed m z') ≠ 0) ∧
      AnalyticOnNhd ℝ (fun z' ↦ hermitianPart R_poly (tangEmbed m z')) univ ∧
      hermitianPart R_poly (tangEmbed m 0) = 0 ∧
      IsRealHomogeneous (m + 1) (2 * k : ℝ) (fun z' ↦ hermitianPart H_poly (tangEmbed m z')) ∧
      IsPlurisubharmonicOn (fun z' ↦ (hermitianPart H_poly (tangEmbed m z') : EReal)) univ ∧
      IsPlurisubharmonicOn (fun zw ↦ (hermitianPart H_poly zw : EReal)) univ ∧
      Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
        (fun z' ↦ hermitianPart R_poly (tangEmbed m z') - hermitianPart H_poly (tangEmbed m z'))
        (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
      AnalyticOnNhd ℝ s V ∧
      (∃ C_s : ℝ, 0 < C_s ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin (m + 2)) in 𝓝 0,
        |s w| ≤ C_s * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)) ∧
      IsPseudoconvex Ω_tilde ∧ 0 ∈ frontier Ω_tilde ∧
      Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧
      Ω_tilde ∩ V = {w | w ∈ V ∧ (w.ofLp 0).re +
        hermitianPart R_poly (tangEmbed m (euclideanTail w)) +
        C_mod * ‖euclideanTail w‖ ^ (2 * M) + s w < 0} := by
  let ι := Unit ⊕ (Fin (m + 1) ⊕ Fin (m + 1))
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let H : Fin (Fintype.card ι) → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ :=
    fun i ↦ coordFnAux m (eι i)
  have hH_sum : ∀ q, (∑ i : Fin (Fintype.card ι), (H i q) ^ 2) = radSq q := fun q ↦ by
    change (∑ i, (coordFnAux m (eι i) q) ^ 2) = radSq q
    rw [Equiv.sum_comp eι (fun x ↦ (coordFnAux m x q) ^ 2), sum_sq_coordFnAux]
  have hH_an : ∀ i, AnalyticOnNhd ℝ (H i) (ball 0 ρ) := fun i q _ ↦
    analyticOnNhd_coordFnAux m (eι i) q (mem_univ _)
  let F0 : Fin 0 → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ := Fin.elim0
  have hG_le_S : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ,
      (∑ ℓ : Fin 0, (F0 ℓ q) ^ 2) ≤ ∑ i : Fin (Fintype.card ι), (H i q) ^ 2 := fun q _ ↦ by
    rw [Fin.sum_univ_zero, hH_sum q, radSq_eq]; positivity
  have hS0 : (∑ i : Fin (Fintype.card ι), (H i 0) ^ 2) = 0 := by
    rw [hH_sum 0]; simp [radSq_eq]
  let Mb : ℕ := max 3 (max (L + 1) N)
  have hM3 : 3 ≤ Mb := le_max_left _ _
  have hM_L : 2 * L + 1 ≤ 4 * Mb := by
    have : L + 1 ≤ Mb := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hM_N : N ≤ 2 * Mb := by
    have : N ≤ Mb := (le_max_right _ _).trans (le_max_right _ _)
    omega
  obtain ⟨r₀, C_out, _, hr₀, hr₀_half, hCout, _, hS_le1, hB_an, hB_O, hOuter, _⟩ :=
    core_bump_perturbation hρ hφ (F := F0) (fun ℓ ↦ Fin.elim0 ℓ) hH_an hG_le_S hS0 hM3
  obtain ⟨r_loj, hr_loj, hLoj_ball⟩ := Metric.eventually_nhds_iff_ball.mp hLoj
  let r₁ : ℝ := min r₀ r_loj
  have hr₁ : 0 < r₁ := lt_min hr₀ hr_loj
  let ρ₁ : ℝ := r₁ / 2
  have hρ₁ : 0 < ρ₁ := half_pos hr₁
  have hr₁_le_ρ : r₁ ≤ ρ := (min_le_left _ _).trans (by linarith)
  have hρ₁_le_G : ρ₁ ≤ G.ρ := by dsimp only [ρ₁]; linarith [hρ_le]
  let ε : ℝ := min 1 (1 / (C_out * C + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_mem : ε ∈ Icc (0 : ℝ) 1 := ⟨hε_pos.le, min_le_left _ _⟩
  have hε_C : C_out * ε * C ≤ 1 := by
    have hε_le : ε ≤ 1 / (C_out * C + 1) := min_le_right _ _
    have hden : 0 < C_out * C + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ C_out * C by positivity)
    rw [show C_out * ε * C = (C_out * C) * ε by ring]
    refine h1.trans ?_
    rw [mul_one_div, div_le_iff₀ hden]; linarith
  let B : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ :=
    bumpFun Mb (fun q ↦ ∑ i, (H i q) ^ 2) (fun q ↦ ∑ ℓ : Fin 0, (F0 ℓ q) ^ 2)
  let φ₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun q ↦ φ q - ε * B q
  have hφ₁_an_r1 : AnalyticOnNhd ℝ φ₁ (ball 0 r₁) := fun q hq ↦
    (hφ q (ball_subset_ball hr₁_le_ρ hq)).sub
      (analyticAt_const.mul (hB_an q (ball_subset_ball hr₁_le_ρ hq)))
  have hφ₁_an : AnalyticOnNhd ℝ φ₁ (ball 0 ρ₁) :=
    hφ₁_an_r1.mono (ball_subset_ball (by dsimp only [ρ₁]; linarith))
  have hO_diff : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))))
      (fun q ↦ G.φ q - φ₁ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)) := by
    have hsplit : (fun q ↦ G.φ q - φ₁ q) = fun q ↦ (G.φ q - φ q) + ε * B q :=
      funext fun q ↦ by dsimp only [φ₁]; ring
    rw [hsplit]
    exact hφ_O.add ((hB_O.const_mul_left ε).trans (isBigO_pow_le hM_L))
  have hφ₁0 : φ₁ (0, 0) = 0 := by
    obtain ⟨C', hC'⟩ := hO_diff.bound
    have h0 := hC'.self_of_nhds
    have h0' : |G.φ 0 - φ₁ 0| ≤ 0 := by
      simpa [zero_pow (by omega : 2 * L + 1 ≠ 0)] using h0
    have heq : G.φ 0 - φ₁ 0 = 0 := abs_nonpos_iff.mp h0'
    change φ₁ 0 = 0
    have hG0 : G.φ 0 = 0 := G.hφ_zero
    linarith
  have hφ₁d : fderiv ℝ φ₁ (0, 0) = 0 := by
    have hlo : (fun q : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ G.φ q - φ₁ q) =o[𝓝 0]
        (fun q : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ q) := by
      have hpow_lo : (fun q : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖q‖ ^ (2 * L + 1)) =o[𝓝 0]
          (fun q : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖q‖) := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        have hpos : 0 < min 1 c := lt_min zero_lt_one hc
        filter_upwards [ball_mem_nhds (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) hpos] with q hq
        rw [mem_ball_zero_iff] at hq
        have hq1 : ‖q‖ ≤ 1 := hq.le.trans (min_le_left _ _)
        have hqc : ‖q‖ ≤ c := hq.le.trans (min_le_right _ _)
        simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg q) _), norm_norm]
        calc ‖q‖ ^ (2 * L + 1) ≤ ‖q‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg q) hq1 (by omega)
          _ = ‖q‖ * ‖q‖ := sq _
          _ ≤ c * ‖q‖ := mul_le_mul_of_nonneg_right hqc (norm_nonneg q)
      exact (hO_diff.trans_isLittleO hpow_lo).of_norm_right
    have hdiff0 : HasFDerivAt (fun q ↦ G.φ q - φ₁ q)
        (0 : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) →L[ℝ] ℝ)
        (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have h0 : G.φ 0 - φ₁ 0 = 0 := by
        rw [show G.φ 0 = 0 from G.hφ_zero, show φ₁ 0 = 0 from hφ₁0]; ring
      simpa [h0] using hlo
    have hG_diff : DifferentiableAt ℝ G.φ 0 := (G.hφ_an 0 (mem_ball_self G.hρ)).differentiableAt
    have hφ₁_diff : DifferentiableAt ℝ φ₁ 0 := (hφ₁_an 0 (mem_ball_self hρ₁)).differentiableAt
    have hsub_fd : fderiv ℝ (fun q ↦ G.φ q - φ₁ q) 0 = fderiv ℝ G.φ 0 - fderiv ℝ φ₁ 0 :=
      (hG_diff.hasFDerivAt.sub hφ₁_diff.hasFDerivAt).fderiv
    have h0_fd : fderiv ℝ (fun q ↦ G.φ q - φ₁ q) 0 = 0 := hdiff0.fderiv
    change fderiv ℝ φ₁ 0 = 0
    have hGd : fderiv ℝ G.φ 0 = 0 := G.hφ_fderiv
    rw [h0_fd, hGd, zero_sub] at hsub_fd
    exact neg_eq_zero.mp hsub_fd.symm
  have hred_nn : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (r₁ / 2),
      ∀ v' : EuclideanSpace ℂ (Fin (m + 1)), 0 ≤ (redLevi φ₁ q v' v').re := by
    intro q hq v'
    have hq_r1 : q ∈ ball 0 r₁ := ball_subset_ball (by linarith) hq
    have hq_r0 : q ∈ ball 0 r₀ := ball_subset_ball (min_le_left _ _) hq_r1
    have hq_loj : q ∈ ball 0 r_loj := ball_subset_ball (min_le_right _ _) hq_r1
    have hrad_nn : 0 ≤ radSq q := by rw [radSq_eq]; positivity
    have hrad_le1 : radSq q ≤ 1 := by simpa only [hH_sum q] using hS_le1 q hq_r0
    have hstep := hOuter ε hε_mem q hq_r0 v'
    simp only [hH_sum q] at hstep
    have hrad_pow : radSq q ^ (2 * Mb) ≤ radSq q ^ N :=
      pow_le_pow_of_le_one hrad_nn hrad_le1 hM_N
    have hLoj_v := hLoj_ball q hq_loj v'
    have herr : C_out * ε * radSq q ^ (2 * Mb) * ‖v'‖ ^ 2 ≤ (redLevi φ q v' v').re := by
      have h1 : C_out * ε * radSq q ^ (2 * Mb) * ‖v'‖ ^ 2 ≤
          C_out * ε * (C * (redLevi φ q v' v').re) := by
        calc C_out * ε * radSq q ^ (2 * Mb) * ‖v'‖ ^ 2
            = (C_out * ε) * (radSq q ^ (2 * Mb) * ‖v'‖ ^ 2) := by ring
          _ ≤ (C_out * ε) * (radSq q ^ N * ‖v'‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrad_pow (sq_nonneg _))
                (by positivity)
          _ ≤ (C_out * ε) * (C * (redLevi φ q v' v').re) :=
              mul_le_mul_of_nonneg_left hLoj_v (by positivity)
      have hre_nn : 0 ≤ (redLevi φ q v' v').re := by
        have hnn : 0 ≤ radSq q ^ N * ‖v'‖ ^ 2 := by positivity
        exact nonneg_of_mul_nonneg_right (hnn.trans hLoj_v) hC
      exact h1.trans (by
        calc C_out * ε * (C * (redLevi φ q v' v').re)
            = (C_out * ε * C) * (redLevi φ q v' v').re := by ring
          _ ≤ 1 * (redLevi φ q v' v').re := mul_le_mul_of_nonneg_right hε_C hre_nn
          _ = (redLevi φ q v' v').re := one_mul _)
    exact le_trans (sub_nonneg.mpr herr) hstep
  have hφ₁_levi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₁,
      graphDefFn φ₁ w = 0 → ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphDefFn φ₁) w) v = 0 →
        0 ≤ (TauCeti.leviForm (graphDefFn φ₁) w v v).re := fun w hw h0 v hv ↦ by
    have h := hlevi_of_re_redLevi_nonneg hφ₁_an_r1 hred_nn w
      (by simpa only [min_self] using hw) h0 v
    exact h hv
  have hdom : ∃ (c₀ : ℝ) (N_b : ℕ), 0 < c₀ ∧
      ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ₁,
        c₀ * (q.1 ^ 2 + ‖q.2‖ ^ 2) ^ N_b ≤ G.φ q - φ₁ q := by
    refine ⟨ε / 3, 2 * Mb + 8, by positivity, fun q hq ↦ ?_⟩
    have hq_ρ : q ∈ ball 0 ρ := ball_subset_ball (by dsimp only [ρ₁]; linarith) hq
    have hB_lo : (1 / 3) * radSq q ^ (2 * Mb + 8) ≤ B q := by
      have h := one_third_pow_le_bumpFun Mb (fun x ↦ ∑ i, (H i x) ^ 2)
        (fun x ↦ ∑ ℓ : Fin 0, (F0 ℓ x) ^ 2) (q := q) (by rw [hH_sum q, radSq_eq]; positivity)
      simpa only [hH_sum q] using h
    have hφ_diff : 0 ≤ G.φ q - φ q := sub_nonneg.mpr (hφ_le q hq_ρ)
    have hmul := mul_le_mul_of_nonneg_left hB_lo hε_pos.le
    dsimp only [φ₁]; rw [radSq_eq] at hmul; linarith
  exact ⟨isLocallyBumpableAt_of_outward_bumping G hp hρ₁ hρ₁_le_G hφ₁_an hφ₁0 hφ₁_levi hdom,
    fun M₀ ↦ hasDFModel_of_outward_bumping hm hL G hρ₁ hρ₁_le_G hφ₁_an hφ₁0 hφ₁d
      hφ₁_levi hdom hO_diff M₀⟩

/-- **Final outward bumping in `ℂ²` (`m = 0`)**: when `{leviScalar φ = 0} ⊆ {0}` near `0`,
concludes local bumpability and the full `hasDFModel_of_outward_bumping` model containment. -/
theorem bumping_final_dim0 {L : ℕ} (hL : 1 ≤ L)
    {Ω : Set (EuclideanSpace ℂ (Fin 2))} {p : EuclideanSpace ℂ (Fin 2)}
    (G : GraphNormalForm 0 L Ω p) (hp : p ∈ frontier Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ G.ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ))
    (hφ_le : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ, φ q ≤ G.φ q)
    (hφ_O : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)))
      (fun q ↦ G.φ q - φ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)))
    (hφ_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ / 2), 0 ≤ leviScalar φ q)
    (hiso : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)), leviScalar φ q = 0 → q = 0) :
    IsLocallyBumpableAt Ω p ∧ ∀ M₀ : ℕ,
    ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin 2)))
      (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (R_poly H_poly : BivarMixedPoly) (s : EuclideanSpace ℂ (Fin 2) → ℝ)
      (k M : ℕ) (C_mod : ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
      AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧
      (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧ (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧
      1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C_mod ∧
      IsPluriharmonicFreeBivarPoly R_poly ∧ IsPluriharmonicFreeBivarPoly H_poly ∧
      (∀ a ∈ H_poly.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) ∧
      H_poly.support.Nonempty ∧
      (∃ z' : EuclideanSpace ℂ (Fin 1), hermitianPart H_poly (tangEmbed 0 z') ≠ 0) ∧
      AnalyticOnNhd ℝ (fun z' ↦ hermitianPart R_poly (tangEmbed 0 z')) univ ∧
      hermitianPart R_poly (tangEmbed 0 0) = 0 ∧
      IsRealHomogeneous 1 (2 * k : ℝ) (fun z' ↦ hermitianPart H_poly (tangEmbed 0 z')) ∧
      IsPlurisubharmonicOn (fun z' ↦ (hermitianPart H_poly (tangEmbed 0 z') : EReal)) univ ∧
      IsPlurisubharmonicOn (fun zw ↦ (hermitianPart H_poly zw : EReal)) univ ∧
      Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin 1)))
        (fun z' ↦ hermitianPart R_poly (tangEmbed 0 z') - hermitianPart H_poly (tangEmbed 0 z'))
        (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
      AnalyticOnNhd ℝ s V ∧
      (∃ C_s : ℝ, 0 < C_s ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin 2) in 𝓝 0,
        |s w| ≤ C_s * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)) ∧
      IsPseudoconvex Ω_tilde ∧ 0 ∈ frontier Ω_tilde ∧
      Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧
      Ω_tilde ∩ V = {w | w ∈ V ∧ (w.ofLp 0).re +
        hermitianPart R_poly (tangEmbed 0 (euclideanTail w)) +
        C_mod * ‖euclideanTail w‖ ^ (2 * M) + s w < 0} := by
  have hρ_half : 0 < ρ / 2 := half_pos hρ
  obtain ⟨C₀, N, hC₀, hN, hLoj⟩ := exists_lojasiewicz_zero_at_origin
    (analyticOnNhd_leviScalar hφ 0 (mem_ball_self hρ_half))
    (Filter.eventually_of_mem (ball_mem_nhds 0 hρ_half) fun q hq ↦ hφ_levi q hq) hiso
  refine bumping_final_of_lojasiewicz (Nat.zero_le 1) hL G hp hρ hρ_le hφ hφ_le hφ_O
    (C := (2 : ℝ) ^ N * C₀) (N := N) (by positivity) hN ?_
  filter_upwards [hLoj, ball_mem_nhds 0 hρ_half] with q hq_loj hq_half v'
  have hrad_le : radSq q ^ N ≤ (2 : ℝ) ^ N * ‖q‖ ^ (2 * N) := by
    calc radSq q ^ N ≤ (2 * ‖q‖ ^ 2) ^ N :=
          pow_le_pow_left₀ (by rw [radSq_eq]; positivity) (norm_sq_le_radSq_and_le q).2 N
      _ = (2 : ℝ) ^ N * (‖q‖ ^ 2) ^ N := mul_pow _ _ _
      _ = (2 : ℝ) ^ N * ‖q‖ ^ (2 * N) := by rw [← pow_mul]
  have hnorm_v : ‖v'‖ ^ 2 = Complex.normSq (v'.ofLp 0) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Complex.normSq_eq_norm_sq]
  have hre : (redLevi φ q v' v').re = leviScalar φ q * ‖v'‖ ^ 2 := by
    rw [re_redLevi_dim0_eq hφ hq_half, hnorm_v, leviScalar_eq]; ring
  rw [hre]
  calc radSq q ^ N * ‖v'‖ ^ 2 ≤ ((2 : ℝ) ^ N * ‖q‖ ^ (2 * N)) * ‖v'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hrad_le (sq_nonneg _)
    _ ≤ ((2 : ℝ) ^ N * (C₀ * leviScalar φ q)) * ‖v'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_loj (by positivity)) (sq_nonneg _)
    _ = (2 : ℝ) ^ N * C₀ * (leviScalar φ q * ‖v'‖ ^ 2) := by ring

/-- **Final outward bumping in `ℂ³` (`m = 1`)**: when `{leviDet φ = 0} ⊆ {0}` near `0`,
concludes local bumpability and the full `hasDFModel_of_outward_bumping` model containment. -/
theorem bumping_final_dim1 {L : ℕ} (hL : 1 ≤ L)
    {Ω : Set (EuclideanSpace ℂ (Fin 3))} {p : EuclideanSpace ℂ (Fin 3)}
    (G : GraphNormalForm 1 L Ω p) (hp : p ∈ frontier Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ G.ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hφ_le : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ, φ q ≤ G.φ q)
    (hφ_O : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)))
      (fun q ↦ G.φ q - φ q) (fun q ↦ ‖q‖ ^ (2 * L + 1)))
    (hφ_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re)
    (hiso : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)), leviDet φ q = 0 → q = 0) :
    IsLocallyBumpableAt Ω p ∧ ∀ M₀ : ℕ,
    ∃ (U V Ω_tilde : Set (EuclideanSpace ℂ (Fin 3)))
      (Φ_hol Ψ_hol : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
      (R_poly H_poly : BivarMixedPoly) (s : EuclideanSpace ℂ (Fin 3) → ℝ)
      (k M : ℕ) (C_mod : ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℂ Φ_hol U ∧
      AnalyticOnNhd ℂ Ψ_hol V ∧ Φ_hol p = 0 ∧ BijOn Φ_hol U V ∧
      (∀ z ∈ U, Ψ_hol (Φ_hol z) = z) ∧ (∀ w ∈ V, Φ_hol (Ψ_hol w) = w) ∧
      1 ≤ k ∧ k ≤ L ∧ max M₀ (L + 1) ≤ M ∧ 0 < C_mod ∧
      IsPluriharmonicFreeBivarPoly R_poly ∧ IsPluriharmonicFreeBivarPoly H_poly ∧
      (∀ a ∈ H_poly.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) ∧
      H_poly.support.Nonempty ∧
      (∃ z' : EuclideanSpace ℂ (Fin 2), hermitianPart H_poly (tangEmbed 1 z') ≠ 0) ∧
      AnalyticOnNhd ℝ (fun z' ↦ hermitianPart R_poly (tangEmbed 1 z')) univ ∧
      hermitianPart R_poly (tangEmbed 1 0) = 0 ∧
      IsRealHomogeneous 2 (2 * k : ℝ) (fun z' ↦ hermitianPart H_poly (tangEmbed 1 z')) ∧
      IsPlurisubharmonicOn (fun z' ↦ (hermitianPart H_poly (tangEmbed 1 z') : EReal)) univ ∧
      IsPlurisubharmonicOn (fun zw ↦ (hermitianPart H_poly zw : EReal)) univ ∧
      Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin 2)))
        (fun z' ↦ hermitianPart R_poly (tangEmbed 1 z') - hermitianPart H_poly (tangEmbed 1 z'))
        (fun z' ↦ ‖z'‖ ^ (2 * k + 1)) ∧
      AnalyticOnNhd ℝ s V ∧
      (∃ C_s : ℝ, 0 < C_s ∧ ∀ᶠ w : EuclideanSpace ℂ (Fin 3) in 𝓝 0,
        |s w| ≤ C_s * (‖w.ofLp 0‖ ^ 2 + |(w.ofLp 0).im| * ‖euclideanTail w‖)) ∧
      IsPseudoconvex Ω_tilde ∧ 0 ∈ frontier Ω_tilde ∧
      Φ_hol '' (Ω ∩ U) ⊆ Ω_tilde ∧
      Ω_tilde ∩ V = {w | w ∈ V ∧ (w.ofLp 0).re +
        hermitianPart R_poly (tangEmbed 1 (euclideanTail w)) +
        C_mod * ‖euclideanTail w‖ ^ (2 * M) + s w < 0} := by
  have hρ_half : 0 < ρ / 2 := half_pos hρ
  have hdet_nn : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2), 0 ≤ leviDet φ q :=
    fun q hq ↦ (redLevi_psd_2x2 hφ hq (hφ_levi q hq)).2
  obtain ⟨C₀, N, hC₀, hN, hLoj⟩ := exists_lojasiewicz_zero_at_origin
    (analyticOnNhd_leviDet hφ 0 (mem_ball_self hρ_half))
    (Filter.eventually_of_mem (ball_mem_nhds 0 hρ_half) fun q hq ↦ hdet_nn q hq) hiso
  obtain ⟨T_max, hT0, hT_le⟩ := exists_nonneg_bound_on_ball (show 0 < ρ / 4 by linarith)
    (by linarith) (analyticOnNhd_leviTrace hφ)
  refine bumping_final_of_lojasiewicz le_rfl hL G hp hρ hρ_le hφ hφ_le hφ_O
    (C := (2 : ℝ) ^ N * C₀ * (T_max + 1)) (N := N) (by positivity) hN ?_
  filter_upwards [hLoj, ball_mem_nhds 0 (show 0 < ρ / 4 by linarith)] with q hq_loj hq_q v'
  have hq_half : q ∈ ball 0 (ρ / 2) := ball_subset_ball (by linarith) hq_q
  have hrad_le : radSq q ^ N ≤ (2 : ℝ) ^ N * ‖q‖ ^ (2 * N) := by
    calc radSq q ^ N ≤ (2 * ‖q‖ ^ 2) ^ N :=
          pow_le_pow_left₀ (by rw [radSq_eq]; positivity) (norm_sq_le_radSq_and_le q).2 N
      _ = (2 : ℝ) ^ N * (‖q‖ ^ 2) ^ N := mul_pow _ _ _
      _ = (2 : ℝ) ^ N * ‖q‖ ^ (2 * N) := by rw [← pow_mul]
  obtain ⟨hH_tr, hH_det⟩ := redLevi_psd_2x2 hφ hq_half (hφ_levi q hq_half)
  have hnorm_sq : ‖v'‖ ^ 2 = Complex.normSq (v'.ofLp 0) + Complex.normSq (v'.ofLp 1) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
  have hmin := herm2x2_min_eig_lower hH_tr hH_det
    (by simpa [leviTrace_eq] using hT_le q hq_q) hT0 (v'.ofLp 0) (v'.ofLp 1)
  rw [← re_redLevi_dim1_eq hφ hq_half v', ← hnorm_sq] at hmin
  have hdet_v : leviDet φ q * ‖v'‖ ^ 2 ≤ (T_max + 1) * (redLevi φ q v' v').re := by
    rw [← leviDet_eq] at hmin
    have h1 := mul_le_mul_of_nonneg_left hmin (show 0 ≤ T_max + 1 by linarith)
    rw [show (T_max + 1) * (leviDet φ q / (T_max + 1) * ‖v'‖ ^ 2) =
      leviDet φ q * ‖v'‖ ^ 2 by field_simp] at h1
    exact h1
  calc radSq q ^ N * ‖v'‖ ^ 2 ≤ ((2 : ℝ) ^ N * ‖q‖ ^ (2 * N)) * ‖v'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hrad_le (sq_nonneg _)
    _ ≤ ((2 : ℝ) ^ N * (C₀ * leviDet φ q)) * ‖v'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_loj (by positivity)) (sq_nonneg _)
    _ = (2 : ℝ) ^ N * C₀ * (leviDet φ q * ‖v'‖ ^ 2) := by ring
    _ ≤ (2 : ℝ) ^ N * C₀ * ((T_max + 1) * (redLevi φ q v' v').re) :=
        mul_le_mul_of_nonneg_left hdet_v (by positivity)
    _ = (2 : ℝ) ^ N * C₀ * (T_max + 1) * (redLevi φ q v' v').re := by ring

end BumpingFinalSec

end Complex
