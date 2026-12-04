/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.SegreVariety
import PaperLib.Analysis.SeveralComplexVariablesDbar.PuiseuxBranch
import PaperLib.Analysis.SeveralComplexVariablesDbar.AnalyticCurve
import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Inverse

/-!
# Segre Bipolar Persistence in `ℂ³` (Diederich–Fornæss Theorem 2 for `m = 1`)

This module proves `noHoloCurveOn_of_graphNormalForm_dim1`: on a real-analytic hypersurface in `ℂ³`
in graph normal form of finite D'Angelo `1`-type at `0`, there exists `ρ > 0` such that
`NoHoloCurveOn ρ G.φ` holds, via the Segre bipolar construction, boundary escape, surjective
projection onto a coordinate disc, global Weierstrass polynomial, and Puiseux branches.
-/

@[expose] public section

open Complex Filter Function Metric Polynomial Real Set Topology
open scoped ComplexConjugate

namespace Complex

section SegrePersistenceSec

/-! ### Diederich–Fornæss Theorem 2 in `ℂ³` (`m = 1`) via the Segre Bipolar -/

/-- Complex-linear isometry `ℂ × ℂ ≃L[ℂ] EuclideanSpace ℂ (Fin 2)`, `(u, v) ↦ ![u, v]`. -/
private noncomputable def pairEquiv : (ℂ × ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ WithLp.toLp 2 ![q.1, q.2]
      invFun := fun z ↦ (z.ofLp 0, z.ofLp 1)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp
      left_inv := fun q ↦ Prod.ext rfl rfl
      right_inv := fun z ↦ by ext i; fin_cases i <;> rfl }

private lemma norm_sq_pairEquiv (q : ℂ × ℂ) :
    ‖pairEquiv q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  change ‖WithLp.toLp 2 ![q.1, q.2]‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma pairEquiv_mem_ball_iff {r : ℝ} (hr : 0 < r) (q : ℂ × ℂ) :
    pairEquiv q ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) r ↔ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < r ^ 2 := by
  rw [mem_ball_zero_iff, ← norm_sq_pairEquiv]
  constructor
  · intro h; nlinarith [norm_nonneg (pairEquiv q)]
  · intro h; nlinarith [norm_nonneg (pairEquiv q)]

private lemma analyticOnNhd_segreSlice {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ₂_le : ρ₂ ≤ ρ₁)
    {h : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 3) → ℂ}
    (hh_an : AnalyticOnNhd ℂ h (ball 0 ρ₁ ×ˢ ball 0 ρ₁))
    {w : EuclideanSpace ℂ (Fin 3)} (hw : w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₂) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ ↦
        (normalSplitCLE 2).symm (h (pairEquiv q, conjVec w), pairEquiv q))
      {q : ℂ × ℂ | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < ρ₂ ^ 2} := fun q hq ↦ by
  have hq_b : pairEquiv q ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) ρ₂ :=
    (pairEquiv_mem_ball_iff hρ₂ q).mpr hq
  have hh_u : AnalyticAt ℂ (fun u : ℂ × ℂ ↦ h (pairEquiv u, conjVec w)) q :=
    AnalyticAt.comp (g := h)
      (hh_an (pairEquiv q, conjVec w)
        ⟨ball_subset_ball hρ₂_le hq_b, conjVec_mem_ball (ball_subset_ball hρ₂_le hw)⟩)
      ((pairEquiv.toContinuousLinearMap.analyticAt q).prod analyticAt_const)
  exact ((normalSplitCLE 2).symm.toContinuousLinearMap.analyticAt _).comp
    (hh_u.prod (pairEquiv.toContinuousLinearMap.analyticAt q))

/-- Unitary coordinate change + tube nonvanishing lemma for the limit Segre defining function. -/
private lemma segre_unitary_tube {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ₂_le : ρ₂ ≤ ρ₁)
    {R : EuclideanSpace ℂ (Fin 3) × EuclideanSpace ℂ (Fin 3) → ℂ}
    {h : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 3) → ℂ}
    (hR_an : AnalyticOnNhd ℂ R (ball 0 ρ₁ ×ˢ ball 0 ρ₁))
    (hh_an : AnalyticOnNhd ℂ h (ball 0 ρ₁ ×ˢ ball 0 ρ₁))
    (hσ_spec : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₂,
      ∀ z' ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) ρ₂,
        (normalSplitCLE 2).symm (h (z', conjVec w), z') ∈ ball 0 ρ₁ ∧
        R ((normalSplitCLE 2).symm (h (z', conjVec w), z'), conjVec w) = 0)
    {cstar p₀ : ℂ × ℂ}
    (hcstar_big : ‖cstar.1‖ ^ 2 + ‖cstar.2‖ ^ 2 < ρ₂ ^ 2)
    (hp₀_big : ‖p₀.1‖ ^ 2 + ‖p₀.2‖ ^ 2 < ρ₂ ^ 2)
    (hf_inf_0 : R ((normalSplitCLE 2).symm (h (pairEquiv (0, 0), conjVec 0), pairEquiv (0, 0)),
      conjVec ((normalSplitCLE 2).symm (h (pairEquiv cstar, conjVec 0), pairEquiv cstar))) = 0)
    (hf_inf_p₀ : R ((normalSplitCLE 2).symm (h (pairEquiv p₀, conjVec 0), pairEquiv p₀),
      conjVec ((normalSplitCLE 2).symm (h (pairEquiv cstar, conjVec 0), pairEquiv cstar))) ≠ 0) :
    let σ : EuclideanSpace ℂ (Fin 3) → ℂ × ℂ → EuclideanSpace ℂ (Fin 3) :=
      fun w q ↦ (normalSplitCLE 2).symm (h (pairEquiv q, conjVec w), pairEquiv q)
    ∃ (U Uinv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (r_z ρ_x : ℝ),
      0 < r_z ∧ 0 < ρ_x ∧ ρ_x ≤ r_z / 2 ∧
      (∀ q : ℂ × ℂ, U (Uinv q) = q) ∧
      (∀ q : ℂ × ℂ, ‖(U q).1‖ ^ 2 + ‖(U q).2‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ∧
      (∀ x ∈ ball (0 : ℂ) ρ_x, ∀ w ∈ closedBall (0 : ℂ) r_z,
        ‖(U (x, w)).1‖ ^ 2 + ‖(U (x, w)).2‖ ^ 2 < ρ₂ ^ 2) ∧
      (∀ v ∈ closedBall (0 : ℂ) r_z, R (σ 0 (U (0, v)), conjVec (σ 0 cstar)) = 0 → v = 0) ∧
      (∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ_x, ∀ c' ∈ ball cstar ρ_x,
        ∀ x ∈ ball (0 : ℂ) ρ_x, ∀ ζ ∈ sphere (0 : ℂ) r_z,
          R (σ w (U (x, ζ)), conjVec (σ w c')) ≠ 0) := by
  intro σ
  have hρ₁ : 0 < ρ₁ := lt_of_lt_of_le hρ₂ hρ₂_le
  have hσ_an : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₂,
      AnalyticOnNhd ℂ (σ w) {q : ℂ × ℂ | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < ρ₂ ^ 2} :=
    fun w hw ↦ analyticOnNhd_segreSlice hρ₂ hρ₂_le hh_an hw
  have hσ_in : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₂,
      ∀ q : ℂ × ℂ, ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < ρ₂ ^ 2 →
        σ w q ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₁ ∧ R (σ w q, conjVec w) = 0 :=
    fun w hw q hq ↦ hσ_spec w hw (pairEquiv q) ((pairEquiv_mem_ball_iff hρ₂ q).mpr hq)
  let B_big : Set (ℂ × ℂ) := {q : ℂ × ℂ | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < ρ₂ ^ 2}
  let f_inf : ℂ × ℂ → ℂ := fun q ↦ R (σ 0 q, conjVec (σ 0 cstar))
  have hf_inf_an : AnalyticOnNhd ℂ f_inf B_big := fun q hq ↦
    AnalyticAt.comp (g := R) (f := fun u ↦ (σ 0 u, conjVec (σ 0 cstar)))
      (hR_an (σ 0 q, conjVec (σ 0 cstar))
        ⟨(hσ_in 0 (mem_ball_self hρ₂) q hq).1,
          conjVec_mem_ball (hσ_in 0 (mem_ball_self hρ₂) cstar hcstar_big).1⟩)
      ((hσ_an 0 (mem_ball_self hρ₂) q hq).prod analyticAt_const)
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ hf_inf_p₀ (h0 ▸ hf_inf_0)
  let d_E : ℝ := √(‖p₀.1‖ ^ 2 + ‖p₀.2‖ ^ 2)
  have hd_pos : 0 < d_E := Real.sqrt_pos.mpr (by
    by_contra hle; push Not at hle
    have h1 : ‖p₀.1‖ = 0 := by nlinarith [sq_nonneg ‖p₀.1‖, sq_nonneg ‖p₀.2‖, norm_nonneg p₀.1]
    have h2 : ‖p₀.2‖ = 0 := by nlinarith [sq_nonneg ‖p₀.1‖, sq_nonneg ‖p₀.2‖, norm_nonneg p₀.2]
    exact hp₀_ne (Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)))
  have hd_sq : d_E ^ 2 = ‖p₀.1‖ ^ 2 + ‖p₀.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hd_lt : d_E < ρ₂ := by
    have : d_E ^ 2 < ρ₂ ^ 2 := hd_sq.symm ▸ hp₀_big
    nlinarith
  let dC : ℂ := (d_E : ℂ)
  have hdC_ne : dC ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  let U : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (-conj p₀.2 / dC) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (p₀.1 / dC)).prod
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (conj p₀.1 / dC) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (p₀.2 / dC))
  let Uinv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (-p₀.2 / dC) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (p₀.1 / dC)).prod
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (conj p₀.1 / dC) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (conj p₀.2 / dC))
  have hU_apply (u v : ℂ) : U (u, v) =
      (u * (-conj p₀.2 / dC) + v * (p₀.1 / dC), u * (conj p₀.1 / dC) + v * (p₀.2 / dC)) := by
    simp [U, smul_eq_mul]
  have hUinv_apply (x y : ℂ) : Uinv (x, y) =
      (x * (-p₀.2 / dC) + y * (p₀.1 / dC), x * (conj p₀.1 / dC) + y * (conj p₀.2 / dC)) := by
    simp [Uinv, smul_eq_mul]
  have hU_Uinv : ∀ q : ℂ × ℂ, U (Uinv q) = q := fun q ↦ by
    have hnorm : p₀.1 * conj p₀.1 + p₀.2 * conj p₀.2 = dC ^ 2 := by
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_add, ← hd_sq, Complex.ofReal_pow]
    rw [hUinv_apply, hU_apply]
    apply Prod.ext
    · field_simp [hdC_ne]
      linear_combination q.1 * hnorm
    · field_simp [hdC_ne]
      linear_combination q.2 * hnorm
  have hU_norm : ∀ q : ℂ × ℂ, ‖(U q).1‖ ^ 2 + ‖(U q).2‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := fun q ↦ by
    rw [hU_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hd_pos2 : 0 < d_E ^ 2 := by positivity
    have hns_d : Complex.normSq dC = d_E ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
    have h1 : q.1 * (-conj p₀.2 / dC) + q.2 * (p₀.1 / dC) =
        (q.1 * (-conj p₀.2) + q.2 * p₀.1) / dC := by ring
    have h2 : q.1 * (conj p₀.1 / dC) + q.2 * (p₀.2 / dC) =
        (q.1 * conj p₀.1 + q.2 * p₀.2) / dC := by ring
    rw [h1, h2, map_div₀, map_div₀, hns_d, ← add_div, div_eq_iff hd_pos2.ne']
    have hc : Complex.normSq p₀.1 + Complex.normSq p₀.2 = d_E ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hd_sq]
    rw [← hc]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    ring
  have hU_0d : U (0, dC) = p₀ := by
    rw [hU_apply]
    exact Prod.ext (by dsimp; rw [zero_mul, zero_add, mul_div_cancel₀ _ hdC_ne])
      (by dsimp; rw [zero_mul, zero_add, mul_div_cancel₀ _ hdC_ne])
  have hslice_an : AnalyticOnNhd ℂ (fun v : ℂ ↦ f_inf (U (0, v))) (ball 0 ρ₂) := fun v hv ↦ by
    have hUv : U (0, v) ∈ B_big := by
      change ‖(U (0, v)).1‖ ^ 2 + ‖(U (0, v)).2‖ ^ 2 < ρ₂ ^ 2
      rw [hU_norm]; simp only [norm_zero, zero_pow two_ne_zero, zero_add]
      have := mem_ball_zero_iff.mp hv; nlinarith [norm_nonneg v]
    exact AnalyticAt.comp (g := f_inf) (f := fun ζ : ℂ ↦ U (0, ζ)) (hf_inf_an (U (0, v)) hUv)
      ((U.analyticAt (0, v)).comp (analyticAt_const.prod analyticAt_id))
  have hslice_nz : ∀ᶠ v in 𝓝[≠] (0 : ℂ), f_inf (U (0, v)) ≠ 0 :=
    (hslice_an 0 (mem_ball_self hρ₂)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun h0 ↦ by
      have hd_mem : dC ∈ ball (0 : ℂ) ρ₂ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]; exact hd_lt
      have heq := hslice_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) ρ₂).isPreconnected (mem_ball_self hρ₂) h0 hd_mem
      exact hf_inf_p₀ (hU_0d ▸ heq)
  obtain ⟨δ_z, hδ_z, hδ_z_sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hslice_nz)
  let r_z : ℝ := min (δ_z / 2) (ρ₂ / 4)
  have hr_z : 0 < r_z := lt_min (half_pos hδ_z) (by linarith)
  have hrz_unique : ∀ v ∈ closedBall (0 : ℂ) r_z, f_inf (U (0, v)) = 0 → v = 0 := by
    intro v hv hf0
    by_contra hne
    have hv_b : v ∈ ball (0 : ℂ) δ_z :=
      closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ_z)) hv
    exact hδ_z_sub hv_b hne hf0
  let G_joint : (EuclideanSpace ℂ (Fin 3) × (ℂ × ℂ)) × (ℂ × ℂ) → ℂ :=
    fun q ↦ R (σ q.1.1 (U q.2), conjVec (σ q.1.1 q.1.2))
  have hG_cont : ∀ ζ ∈ sphere (0 : ℂ) r_z, ContinuousAt G_joint ((0, cstar), (0, ζ)) := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = r_z := by simpa [mem_sphere_zero_iff_norm] using hζ
    have hUζ_big : U (0, ζ) ∈ B_big := by
      change ‖(U (0, ζ)).1‖ ^ 2 + ‖(U (0, ζ)).2‖ ^ 2 < ρ₂ ^ 2
      rw [hU_norm, hζ_norm]; simp only [norm_zero, zero_pow two_ne_zero, zero_add]
      have : r_z ≤ ρ₂ / 4 := min_le_right _ _
      nlinarith
    have hσ_c1 : ContinuousAt (fun q : (EuclideanSpace ℂ (Fin 3) × (ℂ × ℂ)) × (ℂ × ℂ) ↦
        σ q.1.1 (U q.2)) ((0, cstar), (0, ζ)) := by
      have harg : ContinuousAt (fun q : (EuclideanSpace ℂ (Fin 3) × (ℂ × ℂ)) × (ℂ × ℂ) ↦
          (pairEquiv (U q.2), conjVec q.1.1)) ((0, cstar), (0, ζ)) :=
        (pairEquiv.continuous.comp (U.continuous.comp continuous_snd)).continuousAt.prodMk
          (isometry_conjVec.continuous.comp (continuous_fst.comp continuous_fst)).continuousAt
      have hh_c : ContinuousAt h (pairEquiv (U (0, ζ)), conjVec 0) :=
        (hh_an (pairEquiv (U (0, ζ)), conjVec 0)
          ⟨ball_subset_ball hρ₂_le ((pairEquiv_mem_ball_iff hρ₂ (U (0, ζ))).mpr hUζ_big),
            conjVec_mem_ball (mem_ball_self hρ₁)⟩).continuousAt
      exact (normalSplitCLE 2).symm.continuous.continuousAt.comp
        ((hh_c.comp_of_eq harg rfl).prodMk
          (pairEquiv.continuous.continuousAt.comp
            (U.continuous.continuousAt.comp continuous_snd.continuousAt)))
    have hσ_c2 : ContinuousAt (fun q : (EuclideanSpace ℂ (Fin 3) × (ℂ × ℂ)) × (ℂ × ℂ) ↦
        conjVec (σ q.1.1 q.1.2)) ((0, cstar), (0, ζ)) := by
      have harg : ContinuousAt (fun q : (EuclideanSpace ℂ (Fin 3) × (ℂ × ℂ)) × (ℂ × ℂ) ↦
          (pairEquiv q.1.2, conjVec q.1.1)) ((0, cstar), (0, ζ)) :=
        (pairEquiv.continuous.comp (continuous_snd.comp continuous_fst)).continuousAt.prodMk
          (isometry_conjVec.continuous.comp (continuous_fst.comp continuous_fst)).continuousAt
      have hh_c : ContinuousAt h (pairEquiv cstar, conjVec 0) :=
        (hh_an (pairEquiv cstar, conjVec 0)
          ⟨ball_subset_ball hρ₂_le ((pairEquiv_mem_ball_iff hρ₂ cstar).mpr hcstar_big),
            conjVec_mem_ball (mem_ball_self hρ₁)⟩).continuousAt
      exact isometry_conjVec.continuous.continuousAt.comp
        ((normalSplitCLE 2).symm.continuous.continuousAt.comp
          ((hh_c.comp_of_eq harg rfl).prodMk
            (pairEquiv.continuous.comp (continuous_snd.comp continuous_fst)).continuousAt))
    have hR_c : ContinuousAt R (σ 0 (U (0, ζ)), conjVec (σ 0 cstar)) :=
      (hR_an (σ 0 (U (0, ζ)), conjVec (σ 0 cstar))
        ⟨(hσ_in 0 (mem_ball_self hρ₂) (U (0, ζ)) hUζ_big).1,
          conjVec_mem_ball (hσ_in 0 (mem_ball_self hρ₂) cstar hcstar_big).1⟩).continuousAt
    exact hR_c.comp_of_eq (hσ_c1.prodMk hσ_c2) rfl
  have htube_loc : ∀ ζ ∈ sphere (0 : ℂ) r_z, ∃ r > 0,
      ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) r, ∀ c' ∈ ball cstar r,
        ∀ x ∈ ball (0 : ℂ) r, ∀ ζ' ∈ ball ζ r, G_joint ((w, c'), (x, ζ')) ≠ 0 := by
    intro ζ hζ
    have hne : G_joint ((0, cstar), (0, ζ)) ≠ 0 := fun h0 ↦ by
      have hζ0 := hrz_unique ζ (sphere_subset_closedBall hζ) h0
      rw [hζ0, mem_sphere_zero_iff_norm, norm_zero] at hζ
      linarith
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp ((hG_cont ζ hζ).eventually_ne hne)
    refine ⟨r, hr, fun w hw c' hc' x hx ζ' hζ' ↦ hr_sub ?_⟩
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (max_lt (mem_ball.mp hw) (mem_ball.mp hc'))
      (max_lt (mem_ball.mp hx) (mem_ball.mp hζ'))
  choose rad hrad_pos hrad_ne using fun ζ : sphere (0 : ℂ) r_z ↦ htube_loc ζ.1 ζ.2
  obtain ⟨S_fin, hS_cov⟩ := (isCompact_sphere (0 : ℂ) r_z).elim_finite_subcover
    (fun ζ : sphere (0 : ℂ) r_z ↦ ball ζ.1 (rad ζ))
    (fun _ ↦ isOpen_ball)
    (fun ζ hζ ↦ mem_iUnion.mpr ⟨⟨ζ, hζ⟩, mem_ball_self (hrad_pos ⟨ζ, hζ⟩)⟩)
  have hS_ne : S_fin.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hmem : ((r_z : ℝ) : ℂ) ∈ sphere (0 : ℂ) r_z := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hr_z.le]
    have := hS_cov hmem
    simp [hempty] at this
  let ρ_tube : ℝ := S_fin.inf' hS_ne rad
  have hρ_tube : 0 < ρ_tube := (Finset.lt_inf'_iff hS_ne).mpr fun ζ _ ↦ hrad_pos ζ
  let ρ_x : ℝ := min ρ_tube (min (r_z / 2) (ρ₂ / 4))
  have hρ_x : 0 < ρ_x := lt_min hρ_tube (lt_min (half_pos hr_z) (by linarith))
  refine ⟨U, Uinv, r_z, ρ_x, hr_z, hρ_x, (min_le_right _ _).trans (min_le_left _ _),
    hU_Uinv, hU_norm, ?_, hrz_unique, ?_⟩
  · intro x hx w hw
    rw [hU_norm]
    have hx1 : ‖x‖ < ρ₂ / 4 := (mem_ball_zero_iff.mp hx).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    have hw1 : ‖w‖ ≤ ρ₂ / 4 := (mem_closedBall_zero_iff.mp hw).trans (min_le_right _ _)
    nlinarith [norm_nonneg x, norm_nonneg w]
  · intro w hw c' hc' x hx ζ hζ
    obtain ⟨ζ₀, hζ₀S, hζ_in⟩ := mem_iUnion₂.mp (hS_cov hζ)
    have hle : ρ_x ≤ rad ζ₀ := (min_le_left _ _).trans (Finset.inf'_le rad hζ₀S)
    exact hrad_ne ζ₀ w (ball_subset_ball hle hw) c' (ball_subset_ball hle hc')
      x (ball_subset_ball hle hx) ζ hζ_in

/-- Steps 6–7 of Diederich–Fornæss Theorem 2 in `ℂ³`: given a convergent sequence of bipolar
varieties escaping to `cstar` with `f_inf (0, 0) = 0 ≠ f_inf p₀`, surjective projection + global
Weierstrass polynomial + Puiseux branches yield a holomorphic curve through `0`, contradiction. -/
private lemma segre_bipolar_contradiction {L : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin 3))} {p : EuclideanSpace ℂ (Fin 3)}
    (G : GraphNormalForm 1 L Ω p) {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ₂_le : ρ₂ ≤ ρ₁) (hρ₁_G : ρ₁ ≤ G.ρ)
    {R : EuclideanSpace ℂ (Fin 3) × EuclideanSpace ℂ (Fin 3) → ℂ}
    {h : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 3) → ℂ}
    (hR_an : AnalyticOnNhd ℂ R (ball 0 ρ₁ ×ˢ ball 0 ρ₁))
    (hh_an : AnalyticOnNhd ℂ h (ball 0 ρ₁ ×ˢ ball 0 ρ₁))
    (hh0 : h (0, 0) = 0)
    (hσ_spec : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₂,
      ∀ z' ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) ρ₂,
        (normalSplitCLE 2).symm (h (z', conjVec w), z') ∈ ball 0 ρ₁ ∧
        R ((normalSplitCLE 2).symm (h (z', conjVec w), z'), conjVec w) = 0)
    {cstar p₀ : ℂ × ℂ}
    (hcstar_big : ‖cstar.1‖ ^ 2 + ‖cstar.2‖ ^ 2 < ρ₂ ^ 2)
    (hp₀_big : ‖p₀.1‖ ^ 2 + ‖p₀.2‖ ^ 2 < ρ₂ ^ 2)
    (hf_inf_0 : R ((normalSplitCLE 2).symm (h (pairEquiv (0, 0), conjVec 0), pairEquiv (0, 0)),
      conjVec ((normalSplitCLE 2).symm (h (pairEquiv cstar, conjVec 0), pairEquiv cstar))) = 0)
    (hf_inf_p₀ : R ((normalSplitCLE 2).symm (h (pairEquiv p₀, conjVec 0), pairEquiv p₀),
      conjVec ((normalSplitCLE 2).symm (h (pairEquiv cstar, conjVec 0), pairEquiv cstar))) ≠ 0)
    {a : ℕ → EuclideanSpace ℂ (Fin 3)} {c : ℕ → ℂ × ℂ}
    (ha_lim : Tendsto a atTop (𝓝 (0 : EuclideanSpace ℂ (Fin 3))))
    (hc_lim : Tendsto c atTop (𝓝 cstar))
    {Idx : ℕ → Type} (α₀ : ∀ k, Idx k) (F : ∀ k, Idx k → ℂ × ℂ → ℂ)
    (hF_an : ∀ k α, AnalyticOnNhd ℂ (F k α) {q : ℂ × ℂ | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < ρ₂ ^ 2})
    (hF_α₀ : ∀ k q, F k (α₀ k) q =
      R ((normalSplitCLE 2).symm (h (pairEquiv q, conjVec (a k)), pairEquiv q),
        conjVec ((normalSplitCLE 2).symm (h (pairEquiv (c k), conjVec (a k)), pairEquiv (c k)))))
    (hF_M : ∀ k, ∀ q : ℂ × ℂ, ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < ρ₂ ^ 2 → (∀ α, F k α q = 0) →
      graphDefFn G.φ ((normalSplitCLE 2).symm (h (pairEquiv q, conjVec (a k)), pairEquiv q)) = 0)
    {ε : ℕ → ℝ} {β : ℕ → ℂ → ℂ × ℂ}
    (hε : ∀ k, 0 < ε k)
    (hβ_an : ∀ k, AnalyticOnNhd ℂ (β k) (ball 0 (ε k)))
    (hβ_F : ∀ k, ∀ t ∈ ball (0 : ℂ) (ε k), ∀ α, F k α (β k t) = 0)
    (hβ0_le : ∀ k, ‖(β k 0).1‖ ^ 2 + ‖(β k 0).2‖ ^ 2 ≤ ‖a k‖ ^ 2)
    (hβ_nc : ∀ k, ∃ t ∈ ball (0 : ℂ) (ε k), β k t ≠ β k 0) :
    False := by
  have hρ₁ : 0 < ρ₁ := lt_of_lt_of_le hρ₂ hρ₂_le
  let σ : EuclideanSpace ℂ (Fin 3) → ℂ × ℂ → EuclideanSpace ℂ (Fin 3) :=
    fun w q ↦ (normalSplitCLE 2).symm (h (pairEquiv q, conjVec w), pairEquiv q)
  let B_big : Set (ℂ × ℂ) := {q : ℂ × ℂ | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < ρ₂ ^ 2}
  let f_inf : ℂ × ℂ → ℂ := fun q ↦ R (σ 0 q, conjVec (σ 0 cstar))
  have hσ_an : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₂, AnalyticOnNhd ℂ (σ w) B_big :=
    fun w hw ↦ analyticOnNhd_segreSlice hρ₂ hρ₂_le hh_an hw
  have hσ_in : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₂, ∀ q ∈ B_big,
      σ w q ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₁ ∧ R (σ w q, conjVec w) = 0 :=
    fun w hw q hq ↦ hσ_spec w hw (pairEquiv q) ((pairEquiv_mem_ball_iff hρ₂ q).mpr hq)
  have hσ0_at0 : σ 0 (0, 0) = 0 := by
    change (normalSplitCLE 2).symm (h (pairEquiv (0, 0), conjVec 0), pairEquiv (0, 0)) = 0
    rw [Prod.mk_zero_zero, map_zero, conjVec_zero, hh0]
    exact map_zero _
  have hf_inf_an : AnalyticOnNhd ℂ f_inf B_big := fun q hq ↦
    AnalyticAt.comp (g := R) (f := fun u ↦ (σ 0 u, conjVec (σ 0 cstar)))
      (hR_an (σ 0 q, conjVec (σ 0 cstar))
        ⟨(hσ_in 0 (mem_ball_self hρ₂) q hq).1,
          conjVec_mem_ball (hσ_in 0 (mem_ball_self hρ₂) cstar hcstar_big).1⟩)
      ((hσ_an 0 (mem_ball_self hρ₂) q hq).prod analyticAt_const)
  obtain ⟨U, Uinv, r_z, ρ_x, hr_z, hρ_x, hρx_le, hU_Uinv, hU_norm, hbox_big, hrz_unique, hG_tube⟩ :=
    segre_unitary_tube hρ₂ hρ₂_le hR_an hh_an hσ_spec hcstar_big hp₀_big hf_inf_0 hf_inf_p₀
  have hf_inf_sph : ∀ x ∈ ball (0 : ℂ) ρ_x, ∀ ζ ∈ sphere (0 : ℂ) r_z, f_inf (U (x, ζ)) ≠ 0 :=
    fun x hx ζ hζ ↦ hG_tube 0 (mem_ball_self hρ_x) cstar (mem_ball_self hρ_x) x hx ζ hζ
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((ha_lim.eventually (ball_mem_nhds 0 hρ_x)).and (hc_lim.eventually (ball_mem_nhds cstar hρ_x)))
  have hproj_lim : ∀ x ∈ ball (0 : ℂ) ρ_x, ∃ w ∈ ball (0 : ℂ) r_z,
      f_inf (U (x, w)) = 0 ∧ graphDefFn G.φ (σ 0 (U (x, w))) = 0 := by
    intro x hx
    have hwk_ex : ∀ k ≥ K₀, ∃ w ∈ ball (0 : ℂ) r_z, ∀ α, F k α (U (x, w)) = 0 := by
      intro k hk
      let βU : ℂ → ℂ × ℂ := fun t ↦ Uinv (β k t)
      have hβU_an : AnalyticOnNhd ℂ βU (ball 0 (ε k)) := fun t ht ↦
        (Uinv.analyticAt (β k t)).comp (hβ_an k t ht)
      have hβU0 : βU 0 ∈ ball (0 : ℂ) ρ_x ×ˢ ball (0 : ℂ) r_z := by
        have hsq : ‖(βU 0).1‖ ^ 2 + ‖(βU 0).2‖ ^ 2 = ‖(β k 0).1‖ ^ 2 + ‖(β k 0).2‖ ^ 2 := by
          rw [← hU_norm (βU 0), hU_Uinv]
        have ha_lt : ‖a k‖ < ρ_x := mem_ball_zero_iff.mp (hK₀ k hk).1
        have hbn : ‖(β k 0).1‖ ^ 2 + ‖(β k 0).2‖ ^ 2 < ρ_x ^ 2 :=
          (hβ0_le k).trans_lt (by nlinarith [norm_nonneg (a k)])
        have h1 : ‖(βU 0).1‖ < ρ_x := by nlinarith [sq_nonneg ‖(βU 0).2‖, norm_nonneg (βU 0).1]
        have h2 : ‖(βU 0).2‖ < r_z := by nlinarith [sq_nonneg ‖(βU 0).1‖, norm_nonneg (βU 0).2]
        exact ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩
      have hβU_cont : ContinuousAt βU 0 := (hβU_an 0 (mem_ball_self (hε k))).continuousAt
      obtain ⟨δ_k, hδ_k, hδ_sub⟩ := Metric.mem_nhds_iff.mp
        (inter_mem (ball_mem_nhds (0 : ℂ) (hε k))
          (hβU_cont.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds hβU0)))
      have hβU_nc : ∃ t ∈ ball (0 : ℂ) δ_k, βU t ≠ βU 0 := by
        by_contra hall
        push Not at hall
        obtain ⟨t₁, ht₁, hne₁⟩ := hβ_nc k
        have hev : (fun t ↦ βU t - βU 0) =ᶠ[𝓝 (0 : ℂ)] 0 :=
          Filter.eventually_of_mem (ball_mem_nhds 0 hδ_k) fun t ht ↦ sub_eq_zero.mpr (hall t ht)
        have h0 := (hβU_an.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) (ε k)).isPreconnected (mem_ball_self (hε k)) hev ht₁
        have heq : U (βU t₁) = U (βU 0) := congrArg U (sub_eq_zero.mp h0)
        simp only [βU, hU_Uinv] at heq
        exact hne₁ heq
      exact proj_eq_ball_of_holoCurve_in_zeroSet hρ_x hr_z
        (F := fun α q ↦ F k α (U q))
        (fun α u hu w hw ↦ AnalyticAt.comp (g := F k α) (f := U)
          (hF_an k α (U (u, w)) (hbox_big u hu w hw)) (U.analyticAt (u, w)))
        (α₀ := α₀ k)
        (fun u hu ζ hζ ↦ by
          rw [hF_α₀ k (U (u, ζ))]
          exact hG_tube (a k) (hK₀ k hk).1 (c k) (hK₀ k hk).2 u hu ζ hζ)
        hδ_k (hβU_an.mono fun t ht ↦ (hδ_sub ht).1)
        (fun t ht ↦ ⟨(hδ_sub ht).2, fun α ↦ by
          dsimp only [βU]; rw [hU_Uinv]; exact hβ_F k t (hδ_sub ht).1 α⟩)
        hβU_nc x hx
    choose wk hwk_ball hwk_F using fun k : ℕ ↦ hwk_ex (K₀ + k) (Nat.le_add_right K₀ k)
    obtain ⟨w₀, hw₀_cl, ψ, hψ_mono, hw_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) r_z).tendsto_subseq fun k ↦ ball_subset_closedBall (hwk_ball k)
    have ha_lim' : Tendsto (fun k ↦ a (K₀ + ψ k)) atTop (𝓝 (0 : EuclideanSpace ℂ (Fin 3))) :=
      ((ha_lim.comp (tendsto_add_atTop_nat K₀)).comp hψ_mono.tendsto_atTop).congr
        fun k ↦ by dsimp only [Function.comp_apply]; rw [add_comm]
    have hc_lim' : Tendsto (fun k ↦ c (K₀ + ψ k)) atTop (𝓝 cstar) :=
      ((hc_lim.comp (tendsto_add_atTop_nat K₀)).comp hψ_mono.tendsto_atTop).congr
        fun k ↦ by dsimp only [Function.comp_apply]; rw [add_comm]
    have hU_w0 : U (x, w₀) ∈ B_big := hbox_big x hx w₀ hw₀_cl
    have hσ_lim : Tendsto (fun k ↦ σ (a (K₀ + ψ k)) (U (x, wk (ψ k)))) atTop
        (𝓝 (σ 0 (U (x, w₀)))) := by
      have harg : Tendsto (fun k ↦ (pairEquiv (U (x, wk (ψ k))), conjVec (a (K₀ + ψ k))))
          atTop (𝓝 (pairEquiv (U (x, w₀)), conjVec 0)) :=
        (pairEquiv.continuous.continuousAt.tendsto.comp
          (U.continuous.continuousAt.tendsto.comp
            (tendsto_const_nhds.prodMk_nhds hw_lim))).prodMk_nhds
          (isometry_conjVec.continuous.continuousAt.tendsto.comp ha_lim')
      have hh_c : ContinuousAt h (pairEquiv (U (x, w₀)), conjVec 0) :=
        (hh_an (pairEquiv (U (x, w₀)), conjVec 0)
          ⟨ball_subset_ball hρ₂_le ((pairEquiv_mem_ball_iff hρ₂ (U (x, w₀))).mpr hU_w0),
            conjVec_mem_ball (mem_ball_self hρ₁)⟩).continuousAt
      exact (normalSplitCLE 2).symm.continuous.continuousAt.tendsto.comp
        ((hh_c.tendsto.comp harg).prodMk_nhds
          (pairEquiv.continuous.continuousAt.tendsto.comp
            (U.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hw_lim))))
    have hσc_lim : Tendsto (fun k ↦ conjVec (σ (a (K₀ + ψ k)) (c (K₀ + ψ k)))) atTop
        (𝓝 (conjVec (σ 0 cstar))) := by
      have harg : Tendsto (fun k ↦ (pairEquiv (c (K₀ + ψ k)), conjVec (a (K₀ + ψ k))))
          atTop (𝓝 (pairEquiv cstar, conjVec 0)) :=
        (pairEquiv.continuous.continuousAt.tendsto.comp hc_lim').prodMk_nhds
          (isometry_conjVec.continuous.continuousAt.tendsto.comp ha_lim')
      have hh_c : ContinuousAt h (pairEquiv cstar, conjVec 0) :=
        (hh_an (pairEquiv cstar, conjVec 0)
          ⟨ball_subset_ball hρ₂_le ((pairEquiv_mem_ball_iff hρ₂ cstar).mpr hcstar_big),
            conjVec_mem_ball (mem_ball_self hρ₁)⟩).continuousAt
      exact isometry_conjVec.continuous.continuousAt.tendsto.comp
        ((normalSplitCLE 2).symm.continuous.continuousAt.tendsto.comp
          ((hh_c.tendsto.comp harg).prodMk_nhds
            (pairEquiv.continuous.continuousAt.tendsto.comp hc_lim')))
    have hf_w0 : f_inf (U (x, w₀)) = 0 := by
      have hR_c : ContinuousAt R (σ 0 (U (x, w₀)), conjVec (σ 0 cstar)) :=
        (hR_an (σ 0 (U (x, w₀)), conjVec (σ 0 cstar))
          ⟨(hσ_in 0 (mem_ball_self hρ₂) (U (x, w₀)) hU_w0).1,
            conjVec_mem_ball (hσ_in 0 (mem_ball_self hρ₂) cstar hcstar_big).1⟩).continuousAt
      refine tendsto_nhds_unique (hR_c.tendsto.comp (hσ_lim.prodMk_nhds hσc_lim))
        (tendsto_const_nhds.congr fun k ↦ ?_)
      symm
      dsimp only [Function.comp_apply, σ]
      rw [← hF_α₀ (K₀ + ψ k) (U (x, wk (ψ k)))]
      exact hwk_F (ψ k) (α₀ (K₀ + ψ k))
    have hr_w0 : graphDefFn G.φ (σ 0 (U (x, w₀))) = 0 := by
      have hr_c : ContinuousAt (graphDefFn G.φ) (σ 0 (U (x, w₀))) :=
        (analyticOnNhd_graphDefFn G.hφ_an (σ 0 (U (x, w₀)))
          (ball_subset_ball hρ₁_G (hσ_in 0 (mem_ball_self hρ₂) (U (x, w₀)) hU_w0).1)).continuousAt
      refine tendsto_nhds_unique (hr_c.tendsto.comp hσ_lim)
        (tendsto_const_nhds.congr fun k ↦ ?_)
      symm
      exact hF_M (K₀ + ψ k) (U (x, wk (ψ k)))
        (hbox_big x hx (wk (ψ k)) (ball_subset_closedBall (hwk_ball (ψ k)))) (hwk_F (ψ k))
    have hw₀_ball : w₀ ∈ ball (0 : ℂ) r_z := by
      rcases (ball_union_sphere (x := (0 : ℂ)) (ε := r_z) ▸ hw₀_cl) with hb | hs
      · exact hb
      · exact absurd hf_w0 (hf_inf_sph x hx w₀ hs)
    exact ⟨w₀, hw₀_ball, hf_w0, hr_w0⟩
  -- Global Weierstrass polynomial + Puiseux branches for `f_inf ∘ U`.
  obtain ⟨d, coeff, hcoeff_an, hP_ball, hP_iff⟩ := exists_global_weierstrass_poly hρ_x hr_z
    (g := fun q ↦ f_inf (U q))
    (fun x hx w hw ↦ AnalyticAt.comp (g := f_inf) (f := U)
      (hf_inf_an (U (x, w)) (hbox_big x hx w hw)) (U.analyticAt (x, w)))
    hf_inf_sph
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have h0' := (hP_iff 0 (mem_ball_self hρ_x) 0 (mem_ball_self hr_z)).mp
      (by rw [Prod.mk_zero_zero, map_zero]; exact hf_inf_0)
    simp [TauCeti.Polynomial.eval_monicOfCoeff] at h0'
  obtain ⟨m_p, r_p, η, hm_p, _, hr_p, hrp_fit, hη_an, hη_iff⟩ :=
    exists_puiseux_branches hd_pos hρ_x hcoeff_an
  have hpow_mem : ∀ t ∈ ball (0 : ℂ) r_p, t ^ m_p.factorial ∈ ball (0 : ℂ) ρ_x := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact (pow_lt_pow_left₀ (mem_ball_zero_iff.mp ht) (norm_nonneg t)
      m_p.factorial_ne_zero).trans_le hrp_fit
  have hη_ball : ∀ i, ∀ t ∈ ball (0 : ℂ) r_p, η i t ∈ ball (0 : ℂ) r_z := fun i t ht ↦
    hP_ball _ (hpow_mem t ht) (η i t) ((hη_iff t ht (η i t)).mpr ⟨i, rfl⟩)
  have hη0 : ∀ i, η i 0 = 0 := fun i ↦ by
    have h0b := hη_ball i 0 (mem_ball_self hr_p)
    have hroot : (TauCeti.Polynomial.monicOfCoeff fun j ↦ coeff j 0).eval (η i 0) = 0 := by
      have h := (hη_iff 0 (mem_ball_self hr_p) (η i 0)).mpr ⟨i, rfl⟩
      rwa [zero_pow m_p.factorial_ne_zero] at h
    exact hrz_unique (η i 0) (ball_subset_closedBall h0b)
      ((hP_iff 0 (mem_ball_self hρ_x) (η i 0) h0b).mpr hroot)
  let branch : Fin m_p → ℂ → EuclideanSpace ℂ (Fin 3) :=
    fun i t ↦ σ 0 (U (t ^ m_p.factorial, η i t))
  have hbr_an : ∀ i, AnalyticOnNhd ℂ (branch i) (ball 0 r_p) := fun i t ht ↦ by
    have hUb : U (t ^ m_p.factorial, η i t) ∈ B_big :=
      hbox_big _ (hpow_mem t ht) _ (ball_subset_closedBall (hη_ball i t ht))
    exact AnalyticAt.comp (g := σ 0) (hσ_an 0 (mem_ball_self hρ₂) _ hUb)
      ((U.analyticAt _).comp ((analyticAt_id.pow m_p.factorial).prod (hη_an i t ht)))
  have hbr_r_an : ∀ i, AnalyticOnNhd ℝ (fun t ↦ graphDefFn G.φ (branch i t)) (ball 0 r_p) := by
    intro i t ht
    have hUb : U (t ^ m_p.factorial, η i t) ∈ B_big :=
      hbox_big _ (hpow_mem t ht) _ (ball_subset_closedBall (hη_ball i t ht))
    exact AnalyticAt.comp (g := graphDefFn G.φ) (f := branch i)
      (analyticOnNhd_graphDefFn G.hφ_an (branch i t)
        (ball_subset_ball hρ₁_G (hσ_in 0 (mem_ball_self hρ₂) _ hUb).1))
      (hbr_an i t ht).restrictScalars
  have hcov : ∀ t ∈ ball (0 : ℂ) r_p, ∃ i : Fin m_p, graphDefFn G.φ (branch i t) = 0 := by
    intro t ht
    obtain ⟨w, hw_b, hf0, hr0⟩ := hproj_lim (t ^ m_p.factorial) (hpow_mem t ht)
    obtain ⟨i, hi⟩ := (hη_iff t ht w).mp ((hP_iff _ (hpow_mem t ht) w hw_b).mp hf0)
    exact ⟨i, by dsimp only [branch]; rw [← hi]; exact hr0⟩
  obtain ⟨i₀, t₀, δ, ht₀, hδ, _, hzero_sub⟩ :=
    exists_subball_of_iUnion_zero hr_p (fun i ↦ (hbr_r_an i).continuousOn) hcov
  have hbr_zero : ∀ t ∈ ball (0 : ℂ) r_p, graphDefFn G.φ (branch i₀ t) = 0 :=
    (hbr_r_an i₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r_p).isPreconnected ht₀
      (Filter.eventually_of_mem (ball_mem_nhds t₀ hδ) hzero_sub)
  have hbr0 : branch i₀ 0 = 0 := by
    dsimp only [branch]
    rw [zero_pow m_p.factorial_ne_zero, hη0 i₀, Prod.mk_zero_zero, map_zero]
    exact hσ0_at0
  have hbr_nc : ∃ t ∈ ball (0 : ℂ) r_p, branch i₀ t ≠ 0 := by
    refine ⟨((r_p / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · intro h0
      have ht := congrArg euclideanTail h0
      simp only [branch, σ, euclideanTail_normalSplitCLE_symm, euclideanTail_zero] at ht
      have hU0 : U (((r_p / 2 : ℝ) : ℂ) ^ m_p.factorial, η i₀ ((r_p / 2 : ℝ) : ℂ)) = 0 :=
        pairEquiv.injective (ht.trans (map_zero pairEquiv).symm)
      have hnorm0 := hU_norm (((r_p / 2 : ℝ) : ℂ) ^ m_p.factorial, η i₀ ((r_p / 2 : ℝ) : ℂ))
      rw [hU0] at hnorm0
      simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, zero_pow two_ne_zero, add_zero] at hnorm0
      have hpow_pos : 0 < ‖(((r_p / 2 : ℝ) : ℂ) ^ m_p.factorial)‖ ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        positivity
      nlinarith [sq_nonneg ‖η i₀ ((r_p / 2 : ℝ) : ℂ)‖]
  exact not_holoCurve_through_zero_of_htype G hr_p (hbr_an i₀) hbr0 hbr_zero hbr_nc

/-- **Diederich–Fornæss Theorem 2 in `ℂ³` (`m = 1`)**: finite D'Angelo `1`-type at `0` implies
`{graphDefFn G.φ = 0}` contains no nonconstant holomorphic curve in some neighborhood of `0`. -/
theorem noHoloCurveOn_of_graphNormalForm_dim1 {L : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin 3))} {p : EuclideanSpace ℂ (Fin 3)}
    (G : GraphNormalForm 1 L Ω p) :
    ∃ ρ > 0, NoHoloCurveOn ρ G.φ := by
  obtain ⟨ρ₁, ρ₂, R, h, hρ₂, hρ₂_le, hρ₁_G, hR_an, hR_symm, hR_diag, hh_an, hh0, hR_iff, hσ_spec⟩ :=
    exists_segre_graph G
  let σ : EuclideanSpace ℂ (Fin 3) → ℂ × ℂ → EuclideanSpace ℂ (Fin 3) :=
    fun w q ↦ (normalSplitCLE 2).symm (h (pairEquiv q, conjVec w), pairEquiv q)
  have hσ_an : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₂,
      AnalyticOnNhd ℂ (σ w) {q : ℂ × ℂ | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < ρ₂ ^ 2} :=
    fun w hw ↦ analyticOnNhd_segreSlice hρ₂ hρ₂_le hh_an hw
  have hσ_in : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₂,
      ∀ q : ℂ × ℂ, ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < ρ₂ ^ 2 →
        σ w q ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₁ ∧ R (σ w q, conjVec w) = 0 :=
    fun w hw q hq ↦ hσ_spec w hw (pairEquiv q) ((pairEquiv_mem_ball_iff hρ₂ q).mpr hq)
  have hσ0_at0 : σ 0 (0, 0) = 0 := by
    change (normalSplitCLE 2).symm (h (pairEquiv (0, 0), conjVec 0), pairEquiv (0, 0)) = 0
    rw [Prod.mk_zero_zero, map_zero, conjVec_zero, hh0]
    exact map_zero _
  -- Step 1: Isolation of `(0, 0)` in `A₀ := {q | ∀ ζ, R(σ 0 q, conjVec (σ 0 ζ)) = 0}`.
  let B_big : Set (ℂ × ℂ) := {q : ℂ × ℂ | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < ρ₂ ^ 2}
  let A₀_fam : B_big → ℂ × ℂ → ℂ := fun ζ q ↦ R (σ 0 q, conjVec (σ 0 ζ.1))
  have hA₀_an : ∀ ζ : B_big, AnalyticOnNhd ℂ (A₀_fam ζ) (ball (0 : ℂ × ℂ) (ρ₂ / 2)) := by
    intro ζ q hq
    have hq_big : q ∈ B_big := by
      have h1 := mem_ball_zero_iff.mp hq
      rw [Prod.norm_def, max_lt_iff] at h1
      change ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 < ρ₂ ^ 2
      nlinarith [norm_nonneg q.1, norm_nonneg q.2]
    exact AnalyticAt.comp (g := R) (f := fun u : ℂ × ℂ ↦ (σ 0 u, conjVec (σ 0 ζ.1)))
      (hR_an (σ 0 q, conjVec (σ 0 ζ.1))
        ⟨(hσ_in 0 (mem_ball_self hρ₂) q hq_big).1,
          conjVec_mem_ball (hσ_in 0 (mem_ball_self hρ₂) ζ.1 ζ.2).1⟩)
      ((hσ_an 0 (mem_ball_self hρ₂) q hq_big).prod analyticAt_const)
  have hA₀_0 : ∀ ζ : B_big, A₀_fam ζ (0, 0) = 0 := fun ζ ↦ by
    dsimp only [A₀_fam]
    have h1 := hR_symm (σ 0 ζ.1) 0
    have h2 := (hσ_in 0 (mem_ball_self hρ₂) ζ.1 ζ.2).2
    rw [conjVec_zero] at h1 h2
    rw [hσ0_at0, h1, h2, map_zero]
  have hA₀_iso : ∃ r₀ > 0, r₀ < ρ₂ / 2 ∧
      ∀ c : ℂ × ℂ, ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 = r₀ ^ 2 → ∃ ζ : B_big, A₀_fam ζ c ≠ 0 := by
    by_cases hacc : (0 : ℂ × ℂ) ∈ closure
        ({q ∈ ball (0 : ℂ × ℂ) (ρ₂ / 2) | ∀ ζ : B_big, A₀_fam ζ q = 0} \ {0})
    · exfalso
      obtain ⟨ε₀, β, hε₀, hβ_an, hβ0, hβ_mem, ⟨t₁, ht₁, hβt₁⟩⟩ :=
        exists_holoCurve_of_nonisolated_zeroSet (half_pos hρ₂) hA₀_an hA₀_0 hacc
      have hβ_big : ∀ t ∈ ball (0 : ℂ) ε₀, β t ∈ B_big := fun t ht ↦ by
        have h1 := mem_ball_zero_iff.mp (hβ_mem t ht).1
        rw [Prod.norm_def, max_lt_iff] at h1
        change ‖(β t).1‖ ^ 2 + ‖(β t).2‖ ^ 2 < ρ₂ ^ 2
        nlinarith [norm_nonneg (β t).1, norm_nonneg (β t).2]
      let τ : ℂ → EuclideanSpace ℂ (Fin 3) := fun t ↦ σ 0 (β t)
      have hτ_an : AnalyticOnNhd ℂ τ (ball 0 ε₀) := fun t ht ↦
        AnalyticAt.comp (g := σ 0) (f := β) (hσ_an 0 (mem_ball_self hρ₂) (β t) (hβ_big t ht))
          (hβ_an t ht)
      have hτ0 : τ 0 = 0 := by dsimp only [τ]; rw [hβ0]; exact hσ0_at0
      have hτ_r : ∀ t ∈ ball (0 : ℂ) ε₀, graphDefFn G.φ (τ t) = 0 := fun t ht ↦ by
        have hR0 := (hβ_mem t ht).2 ⟨β t, hβ_big t ht⟩
        dsimp only [A₀_fam] at hR0
        rw [hR_diag (σ 0 (β t)) (hσ_in 0 (mem_ball_self hρ₂) (β t) (hβ_big t ht)).1] at hR0
        exact Complex.ofReal_eq_zero.mp hR0
      have hτ_nc : ∃ t ∈ ball (0 : ℂ) ε₀, τ t ≠ 0 := by
        refine ⟨t₁, ht₁, fun h0 ↦ hβt₁ ?_⟩
        have ht := congrArg euclideanTail h0
        simp only [τ, σ, euclideanTail_normalSplitCLE_symm, euclideanTail_zero] at ht
        exact pairEquiv.injective (ht.trans (map_zero pairEquiv).symm)
      exact not_holoCurve_through_zero_of_htype G hε₀ hτ_an hτ0 hτ_r hτ_nc
    · rw [Metric.mem_closure_iff] at hacc
      push Not at hacc
      obtain ⟨δ₀, hδ₀, hδ₀_empty⟩ := hacc
      let r₀ : ℝ := min (δ₀ / 2) (ρ₂ / 4)
      have hr₀ : 0 < r₀ := lt_min (half_pos hδ₀) (by linarith)
      refine ⟨r₀, hr₀, (min_le_right _ _).trans_lt (by linarith), fun c hc ↦ ?_⟩
      by_contra hall0
      push Not at hall0
      have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0] at hc; simp at hc; nlinarith
      have hc_norm : ‖c‖ ≤ r₀ := by
        rw [Prod.norm_def]
        exact max_le (by nlinarith [sq_nonneg ‖c.2‖, norm_nonneg c.1])
          (by nlinarith [sq_nonneg ‖c.1‖, norm_nonneg c.2])
      have hc_ball : c ∈ ball (0 : ℂ × ℂ) (ρ₂ / 2) :=
        mem_ball_zero_iff.mpr (hc_norm.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
      have hc_lt : dist (0 : ℂ × ℂ) c < δ₀ := by
        rw [dist_zero_left]
        exact hc_norm.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
      exact (hδ₀_empty c ⟨⟨hc_ball, hall0⟩, hc_ne⟩).not_gt hc_lt
  obtain ⟨r₀, hr₀, hr₀_half, hA₀_sphere⟩ := hA₀_iso
  -- Step 2: Suppose for contradiction that no neighborhood is free of holomorphic curves.
  by_contra hnone
  push Not at hnone
  have hex : ∀ k : ℕ, ∃ (ε : ℝ) (γ : ℂ → EuclideanSpace ℂ (Fin 3)),
      0 < ε ∧ AnalyticOnNhd ℂ γ (ball 0 ε) ∧
      (∀ t ∈ ball (0 : ℂ) ε, γ t ∈ ball (0 : EuclideanSpace ℂ (Fin 3))
          (min (r₀ / 2) (1 / (k + 1 : ℝ))) ∧
        graphDefFn G.φ (γ t) = 0) ∧
      ∃ t ∈ ball (0 : ℂ) ε, γ t ≠ γ 0 := by
    intro k
    have hrk : 0 < min (r₀ / 2) (1 / (k + 1 : ℝ)) := lt_min (half_pos hr₀) (by positivity)
    by_contra hcon
    push Not at hcon
    exact hnone (min (r₀ / 2) (1 / (k + 1 : ℝ))) hrk hcon
  choose ε γ hε hγ_an hγ_mem hγ_nc using hex
  let a : ℕ → EuclideanSpace ℂ (Fin 3) := fun k ↦ γ k 0
  have ha_ball : ∀ k, a k ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₂ := fun k ↦
    ball_subset_ball ((min_le_left _ _).trans (by linarith))
      (hγ_mem k 0 (mem_ball_self (hε k))).1
  have ha_lim : Tendsto a atTop (𝓝 (0 : EuclideanSpace ℂ (Fin 3))) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_zero_right]
    have hlt := (mem_ball_zero_iff.mp (hγ_mem k 0 (mem_ball_self (hε k))).1).trans_le
      (min_le_right _ _)
    have hle : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact (hlt.trans_le hle).trans hN
  let W₁ : ℕ → Set (EuclideanSpace ℂ (Fin 3)) := fun k ↦
    {z ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₁ |
      ∀ s ∈ ball (0 : ℂ) (ε k), R (z, conjVec (γ k s)) = 0}
  let Idx (k : ℕ) : Type := (ball (0 : ℂ) (ε k)) ⊕ (W₁ k)
  let F_bip (k : ℕ) (α : Idx k) (q : ℂ × ℂ) : ℂ := match α with
    | Sum.inl s => R (σ (a k) q, conjVec (γ k s.1))
    | Sum.inr w => R (σ (a k) q, conjVec w.1)
  have hF_an : ∀ k α, AnalyticOnNhd ℂ (F_bip k α) B_big := by
    intro k α q hq
    have hσ_q := hσ_an (a k) (ha_ball k) q hq
    have hσ_mem := (hσ_in (a k) (ha_ball k) q hq).1
    cases α with
    | inl s =>
      have hs_ρ1 : γ k s.1 ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₁ :=
        ball_subset_ball ((min_le_left _ _).trans (by linarith)) (hγ_mem k s.1 s.2).1
      exact AnalyticAt.comp (g := R) (f := fun u ↦ (σ (a k) u, conjVec (γ k s.1)))
        (hR_an (σ (a k) q, conjVec (γ k s.1)) ⟨hσ_mem, conjVec_mem_ball hs_ρ1⟩)
        (hσ_q.prod analyticAt_const)
    | inr w =>
      exact AnalyticAt.comp (g := R) (f := fun u ↦ (σ (a k) u, conjVec w.1))
        (hR_an (σ (a k) q, conjVec w.1) ⟨hσ_mem, conjVec_mem_ball w.2.1⟩)
        (hσ_q.prod analyticAt_const)
  have hF_in_M : ∀ k, ∀ q ∈ B_big, (∀ α, F_bip k α q = 0) →
      σ (a k) q ∈ W₁ k ∧ graphDefFn G.φ (σ (a k) q) = 0 := by
    intro k q hq hall
    have hw1 : σ (a k) q ∈ W₁ k :=
      ⟨(hσ_in (a k) (ha_ball k) q hq).1, fun s hs ↦ hall (Sum.inl ⟨s, hs⟩)⟩
    have hdiag : R (σ (a k) q, conjVec (σ (a k) q)) = 0 := hall (Sum.inr ⟨σ (a k) q, hw1⟩)
    rw [hR_diag _ hw1.1] at hdiag
    exact ⟨hw1, Complex.ofReal_eq_zero.mp hdiag⟩
  let β : ℕ → ℂ → ℂ × ℂ := fun k t ↦ pairEquiv.symm (euclideanTail (γ k t))
  have hβ_spec : ∀ k, AnalyticOnNhd ℂ (β k) (ball 0 (ε k)) ∧
      (∀ t ∈ ball (0 : ℂ) (ε k), ‖(β k t).1‖ ^ 2 + ‖(β k t).2‖ ^ 2 < ρ₂ ^ 2) ∧
      (∀ t ∈ ball (0 : ℂ) (ε k), ∀ α, F_bip k α (β k t) = 0) ∧
      ‖(β k 0).1‖ ^ 2 + ‖(β k 0).2‖ ^ 2 < r₀ ^ 2 ∧
      ∃ t ∈ ball (0 : ℂ) (ε k), β k t ≠ β k 0 := by
    intro k
    have hγ_ρ1 : ∀ t ∈ ball (0 : ℂ) (ε k),
        γ k t ∈ ball (0 : EuclideanSpace ℂ (Fin 3)) ρ₁ ∧ graphDefFn G.φ (γ k t) = 0 :=
      fun t ht ↦ ⟨ball_subset_ball ((min_le_left _ _).trans (by linarith)) (hγ_mem k t ht).1,
        (hγ_mem k t ht).2⟩
    have hinv := segre_invariant_along_holoCurve (hε k) hR_an hR_diag (hγ_an k) hγ_ρ1
    have hσβ : ∀ t ∈ ball (0 : ℂ) (ε k), σ (a k) (β k t) = γ k t := by
      intro t ht
      have hR0 := hinv t ht 0 (mem_ball_self (hε k))
      have h0_eq : (γ k t).ofLp 0 = h (euclideanTail (γ k t), conjVec (a k)) :=
        (hR_iff _ (hγ_ρ1 t ht).1 _ (conjVec_mem_ball (hγ_ρ1 0 (mem_ball_self (hε k))).1)).mp hR0
      apply (normalSplitCLE 2).injective
      rw [(normalSplitCLE 2).apply_symm_apply]
      apply Prod.ext
      · change h (pairEquiv (β k t), conjVec (a k)) = (γ k t).ofLp 0
        rw [pairEquiv.apply_symm_apply, h0_eq]
      · change pairEquiv (β k t) = euclideanTail (γ k t)
        exact pairEquiv.apply_symm_apply _
    have hβ_norm : ∀ t ∈ ball (0 : ℂ) (ε k),
        ‖(β k t).1‖ ^ 2 + ‖(β k t).2‖ ^ 2 < (r₀ / 2) ^ 2 := fun t ht ↦ by
      rw [← norm_sq_pairEquiv, pairEquiv.apply_symm_apply]
      have hsq := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq (γ k t)
      have hlt := (mem_ball_zero_iff.mp (hγ_mem k t ht).1).trans_le (min_le_left _ _)
      nlinarith [sq_nonneg ‖(γ k t).ofLp 0‖, norm_nonneg (γ k t)]
    refine ⟨fun t ht ↦ (pairEquiv.symm.toContinuousLinearMap.analyticAt _).comp
        (((ContinuousLinearMap.snd ℂ ℂ _).comp
          (normalSplitCLE 2).toContinuousLinearMap).analyticAt _
          |>.comp (hγ_an k t ht)),
      fun t ht ↦ (hβ_norm t ht).trans (by nlinarith),
      fun t ht α ↦ ?_,
      (hβ_norm 0 (mem_ball_self (hε k))).trans (by nlinarith),
      ?_⟩
    · cases α with
      | inl s =>
        dsimp only [F_bip]; rw [hσβ t ht]; exact hinv t ht s.1 s.2
      | inr w =>
        dsimp only [F_bip]
        have h1 := hR_symm w.1 (conjVec (γ k t))
        rw [conjVec_conjVec] at h1
        rw [hσβ t ht, h1, w.2.2 t ht, map_zero]
    · obtain ⟨t₁, ht₁, hne₁⟩ := hγ_nc k
      exact ⟨t₁, ht₁, fun heq ↦ hne₁ (by
        rw [← hσβ t₁ ht₁, ← hσβ 0 (mem_ball_self (hε k)), heq])⟩
  have hc_ex : ∀ k : ℕ, ∃ c : ℂ × ℂ, ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 = r₀ ^ 2 ∧
      ∀ α, F_bip k α c = 0 := fun k ↦
    exists_mem_euclidSphere_of_holoCurve_in_zeroSet hr₀ (by linarith) (hF_an k) (hε k)
      (hβ_spec k).1 (hβ_spec k).2.1 (hβ_spec k).2.2.1 (hβ_spec k).2.2.2.1 (hβ_spec k).2.2.2.2
  choose c hc_sph hc_F using hc_ex
  have hc_big : ∀ k, c k ∈ B_big := fun k ↦ by
    change ‖(c k).1‖ ^ 2 + ‖(c k).2‖ ^ 2 < ρ₂ ^ 2
    rw [hc_sph k]; nlinarith
  have hS_comp : IsCompact {q : ℂ × ℂ | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = r₀ ^ 2} := by
    refine (isCompact_closedBall (0 : ℂ × ℂ) r₀).of_isClosed_subset
      (isClosed_eq ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)) continuous_const)
      fun q hq ↦ ?_
    have hq' : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = r₀ ^ 2 := hq
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by nlinarith [sq_nonneg ‖q.2‖, norm_nonneg q.1])
      (by nlinarith [sq_nonneg ‖q.1‖, norm_nonneg q.2])
  obtain ⟨cstar, hcstar_sph, φ, hφ_mono, hc_lim⟩ := hS_comp.tendsto_subseq hc_sph
  have hcstar_eq : ‖cstar.1‖ ^ 2 + ‖cstar.2‖ ^ 2 = r₀ ^ 2 := hcstar_sph
  have hcstar_big : ‖cstar.1‖ ^ 2 + ‖cstar.2‖ ^ 2 < ρ₂ ^ 2 := by rw [hcstar_eq]; nlinarith
  have ha_sub_lim : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 (0 : EuclideanSpace ℂ (Fin 3))) :=
    ha_lim.comp hφ_mono.tendsto_atTop
  -- Step 3: Limit defining function vanishes at `0` and is nonzero at `p₀ ∈ B_big`.
  have hf_inf_0 : R (σ 0 (0, 0), conjVec (σ 0 cstar)) = 0 := by
    have h1 := hR_symm (σ 0 cstar) 0
    have h2 := (hσ_in 0 (mem_ball_self hρ₂) cstar hcstar_big).2
    rw [conjVec_zero] at h1 h2
    rw [hσ0_at0, h1, h2, map_zero]
  obtain ⟨⟨p₀, hp₀_big⟩, hp₀_A⟩ := hA₀_sphere cstar hcstar_eq
  have hf_inf_p₀ : R (σ 0 p₀, conjVec (σ 0 cstar)) ≠ 0 := by
    dsimp only [A₀_fam] at hp₀_A
    have h1 := hR_symm (σ 0 cstar) (conjVec (σ 0 p₀))
    rw [conjVec_conjVec] at h1
    rw [h1]
    exact fun h0 ↦ hp₀_A (by simpa using congrArg conj h0)
  have hβ0_le : ∀ k, ‖(β (φ k) 0).1‖ ^ 2 + ‖(β (φ k) 0).2‖ ^ 2 ≤ ‖a (φ k)‖ ^ 2 := fun k ↦ by
    rw [← norm_sq_pairEquiv, pairEquiv.apply_symm_apply]
    have hsq := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq (a (φ k))
    nlinarith [sq_nonneg ‖(a (φ k)).ofLp 0‖]
  exact segre_bipolar_contradiction G hρ₂ hρ₂_le hρ₁_G hR_an hh_an hh0 hσ_spec
    hcstar_big hp₀_big hf_inf_0 hf_inf_p₀ ha_sub_lim hc_lim
    (Idx := fun k ↦ Idx (φ k))
    (fun k ↦ Sum.inr ⟨σ (a (φ k)) (c (φ k)),
      (hF_in_M (φ k) (c (φ k)) (hc_big (φ k)) (hc_F (φ k))).1⟩)
    (fun k ↦ F_bip (φ k))
    (fun k ↦ hF_an (φ k))
    (fun _ _ ↦ rfl)
    (fun k q hq hall ↦ (hF_in_M (φ k) q hq hall).2)
    (fun k ↦ hε (φ k))
    (fun k ↦ (hβ_spec (φ k)).1)
    (fun k ↦ (hβ_spec (φ k)).2.2.1)
    hβ0_le
    (fun k ↦ (hβ_spec (φ k)).2.2.2.2)

end SegrePersistenceSec

end Complex
