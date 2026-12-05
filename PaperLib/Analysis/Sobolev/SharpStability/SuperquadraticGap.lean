module

public import PaperLib.Analysis.Sobolev.SharpStability.SuperquadraticJet

import PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness
import PaperLib.Analysis.Sobolev.SharpStability.OrthogonalProjection
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Superquadratic Local Orthogonal Coercivity and Quantitative Gradient Stability (`2 ≤ p < n`)

This module establishes the superquadratic (`2 ≤ p < n`) nonlinear local orthogonality coercivity,
local orthogonal Sobolev deficit lower bound, and local Figalli–Zhang quantitative gradient
stability around `TauCeti.talentiProfileD1p0` in `D^{1,p}_0(ℝⁿ)`.

## Main declarations

* `TauCeti.talenti_orthogonality_coercivity_d1p0_of_two_le`:
  nonlinear gradient-excess spectral coercivity for `2 ≤ p < n` on perturbations
  `v ∈ D^{1,p}_0(ℝⁿ)` orthogonal in `L²(V^{p*-2})` to the `(n + 2)`-dimensional Talenti tangent
  space: for every `Λ' < talentiSpectralGap n p`, there exist `δ > 0` and `c_p > 0` such that
  `(p / 2) * Λ' * talentiLinMass n p fv + c_p * ‖v‖ ^ p ≤ ∫ talentiGradExcessPt p y (v.1 y)`
  whenever `‖v‖ < δ`.
* `TauCeti.exists_local_orthogonal_sobolev_coercivity_of_two_le`:
  sharp `‖v‖ ^ p` Sobolev deficit lower bound for small `(n + 2)`-orthogonal perturbations `v`
  around `talentiProfileD1p0 n p` (`2 ≤ p < n`).
* `TauCeti.exists_local_talenti_gradient_stability_of_two_le`:
  local Figalli–Zhang quantitative gradient stability around `talentiProfileD1p0 n p`
  (`2 ≤ p < n`): for all `u ∈ D^{1,p}_0(ℝⁿ)` with `‖u - talentiProfileD1p0 n p‖ < δ`, there
  exist `c > 0`, `lam > 0`, and `y₀ : ℝⁿ` such that
  `‖u - talentiBubbleD1p0 n p c lam y₀‖ ^ max 2 p`
  `≤ C * (S_{n,p}^p * ‖u‖ ^ p - ‖sobolevEmbeddingL u‖ ^ p)`
  (where `max 2 p = p` since `2 ≤ p`, matching `exists_talenti_gradient_stability_d1p0_of_local`).
* `TauCeti.superquadratic_local_stability_witness`:
  concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` at `p = 2`.
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Module Real Set
  TopologicalSpace Topology
open scoped BigOperators ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

/-! ### 1. Huber–quadratic lower envelope for rescaled `p`-Laplacian Taylor excess (`2 ≤ p`) -/

section HuberQuadraticEnvelope

private def huberSq (R t : ℝ) : ℝ := if t ≤ R then t ^ 2 else 2 * R * t - R ^ 2

private lemma huberSq_nonneg {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) : 0 ≤ huberSq R t := by
  dsimp [huberSq]; split_ifs <;> nlinarith [sq_nonneg t]

private lemma huberSq_le_sq {R t : ℝ} : huberSq R t ≤ t ^ 2 := by
  dsimp [huberSq]; split_ifs <;> nlinarith [sq_nonneg (t - R)]

private lemma huberSq_le_two_mul {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    huberSq R t ≤ 2 * R * t := by
  dsimp [huberSq]; split_ifs <;> nlinarith [sq_nonneg R]

private lemma huberSq_monotoneOn {R : ℝ} (hR : 0 ≤ R) : MonotoneOn (huberSq R) (Ici 0) := by
  intro x hx y hy hxy; dsimp [huberSq]; by_cases h1 : x ≤ R
  · rw [ite_eq_left h1]; by_cases h2 : y ≤ R
    · rw [ite_eq_left h2]; exact pow_le_pow_left₀ hx hxy 2
    · rw [ite_eq_right h2]; nlinarith [lt_of_not_ge h2, pow_le_pow_left₀ hx h1 2]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hxy.trans h2))]; nlinarith

private lemma huberSq_convexOn {R : ℝ} : ConvexOn ℝ (Ici 0) (huberSq R) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  let c : ℝ := min R (a * x + b * y)
  have hc_le (u : ℝ) : 2 * c * u - c ^ 2 ≤ huberSq R u := by
    dsimp [huberSq]; split_ifs with hu; · nlinarith [sq_nonneg (u - c)]
    nlinarith [lt_of_not_ge hu, min_le_left R (a * x + b * y),
      mul_nonneg (by linarith [min_le_left R (a * x + b * y), lt_of_not_ge hu] :
        0 ≤ 2 * u - R - c) (by linarith [min_le_left R (a * x + b * y)] : 0 ≤ R - c)]
  have hlhs : huberSq R (a * x + b * y) = 2 * c * (a * x + b * y) - c ^ 2 := by
    dsimp [huberSq, c]; split_ifs with h
    · rw [min_eq_right h]; ring
    · rw [min_eq_left (le_of_not_ge h)]
  have hlin : 2 * c * (a * x + b * y) - c ^ 2 =
      a * (2 * c * x - c ^ 2) + b * (2 * c * y - c ^ 2) := by
    linarith [show a * c ^ 2 + b * c ^ 2 = c ^ 2 by rw [← add_mul, hab, one_mul]]
  rw [hlhs, hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc_le x) ha) (mul_le_mul_of_nonneg_left (hc_le y) hb)

private lemma huberSq_continuous_prod : Continuous (fun q : ℝ × ℝ ↦ huberSq q.1 q.2) := by
  change Continuous (fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then q.2 ^ 2 else 2 * q.1 * q.2 - q.1 ^ 2)
  refine continuous_if_le continuous_snd continuous_fst (continuous_snd.pow 2).continuousOn
    (((continuous_const.mul continuous_fst).mul continuous_snd).sub
      (continuous_fst.pow 2)).continuousOn fun q hq ↦ by rw [hq]; ring

private lemma tendsto_huberSq_atTop (t : ℝ) :
    Tendsto (fun R : ℝ ↦ huberSq R t) atTop (𝓝 (t ^ 2)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun _ hR ↦ by
    dsimp [huberSq]; rw [ite_eq_left hR])

private def secondVarSqrtCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p δ_q : ℝ) (a : E) : E →L[ℝ] WithLp 2 (ℝ × E) := by
  classical exact if ha : a = 0 then 0 else
    let e : E := ‖a‖⁻¹ • a; let c : ℝ := (1 - δ_q) * (p / 2) * ‖a‖ ^ (p - 2)
    let L₁ : E →L[ℝ] ℝ := (Real.sqrt (c * (p - 1))) • (innerSL ℝ e)
    let L₂ : E →L[ℝ] E := (Real.sqrt c) • (ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e)
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp (L₁.prod L₂)

private lemma norm_sq_secondVarSqrtCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p δ_q : ℝ} (hp : 1 < p) (hδ : δ_q < 1) (a ξ : E) :
    ‖secondVarSqrtCLM p δ_q a ξ‖ ^ 2 = (1 - δ_q) * PDE.pLaplaceSecondVar p a ξ := by
  classical dsimp [secondVarSqrtCLM]; split_ifs with ha
  · subst ha; simp
  · have hp1 : 0 < p - 1 := sub_pos.mpr hp; have h1δ : 0 < 1 - δ_q := sub_pos.mpr hδ
    set e : E := ‖a‖⁻¹ • a; set c : ℝ := (1 - δ_q) * (p / 2) * ‖a‖ ^ (p - 2)
    have hc_nn : 0 ≤ c := by positivity
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖Real.sqrt (c * (p - 1)) * ⟪e, ξ⟫‖ ^ 2 + ‖Real.sqrt c • (ξ - ⟪e, ξ⟫ • e)‖ ^ 2 = _
    rw [real_inner_comm ξ e, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (mul_nonneg hc_nn hp1.le), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt hc_nn]
    have hproj : ‖ξ - ⟪ξ, e⟫ • e‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, e⟫ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he_norm, mul_one, sq_abs, inner_smul_right]
      ring
    have hinner : ⟪a, ξ⟫ ^ 2 / ‖a‖ ^ 2 = ⟪ξ, e⟫ ^ 2 := by
      dsimp [e]; rw [inner_smul_right, real_inner_comm a ξ, mul_pow, inv_pow, div_eq_inv_mul]
    rw [hproj, PDE.pLaplaceSecondVar_of_ne p ha, hinner]; dsimp [c]; ring

private lemma convexOn_huber_secondVar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p δ_q R : ℝ) (hR : 0 ≤ R) (a : E) :
    ConvexOn ℝ univ (fun ξ : E ↦ huberSq R ‖secondVarSqrtCLM p δ_q a ξ‖) := by
  refine ⟨convex_univ, fun ξ _ ζ _ s t hs ht hst ↦ ?_⟩
  have htri : ‖secondVarSqrtCLM p δ_q a (s • ξ + t • ζ)‖ ≤
      s * ‖secondVarSqrtCLM p δ_q a ξ‖ + t * ‖secondVarSqrtCLM p δ_q a ζ‖ := by
    rw [map_add, map_smul, map_smul]; exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])
  exact ((huberSq_monotoneOn hR) (mem_Ici.mpr (norm_nonneg _))
    (mem_Ici.mpr (add_nonneg (mul_nonneg hs (norm_nonneg _)) (mul_nonneg ht (norm_nonneg _))))
    htri).trans ((huberSq_convexOn (R := R)).2
      (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (norm_nonneg _)) hs ht hst)

private lemma huber_secondVar_le_inv_sq_mul_talentiGradExcessPt {n : ℕ} {p δ_q η c_fz : ℝ}
    (hp2 : 2 ≤ p) (hδ_lt1 : δ_q < 1) (hη : 0 < η) (hc_fz : 0 < c_fz)
    (hFZ : ∀ (a b : EuclideanSpace ℝ (Fin n)),
      (a ≠ 0 → ‖b‖ ≤ η * ‖a‖ →
        ‖a‖ ^ p + p * ⟪PDE.pLaplaceVec p a, b⟫_ℝ +
          (1 - δ_q) * PDE.pLaplaceSecondVar p a b + c_fz * ‖b‖ ^ p ≤ ‖a + b‖ ^ p) ∧
      (‖a‖ ^ p + p * ⟪PDE.pLaplaceVec p a, b⟫_ℝ +
        c_fz * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) ≤ ‖a + b‖ ^ p))
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ s₀ > 0, ∀ {s : ℝ}, 0 < s → s ≤ s₀ →
      ∀ (y ξ : EuclideanSpace ℝ (Fin n)),
        huberSq (R₀ * ‖gradient (talentiProfile p) y‖ ^ (p / 2))
            ‖secondVarSqrtCLM p δ_q (gradient (talentiProfile p) y) ξ‖ ≤
          s ^ (-2 : ℝ) * talentiGradExcessPt p y (s • ξ) := by
  have hp1 : 1 < p := by linarith
  have h1δ : 0 < 1 - δ_q := sub_pos.mpr hδ_lt1
  set C₂ : ℝ := Real.sqrt ((1 - δ_q) * max 1 (p - 1) * (p / 2))
  set s₀ : ℝ := (c_fz * η) / (2 * R₀ * C₂ + 1)
  refine ⟨s₀, by dsimp [s₀]; positivity, fun {s} hs hs_le y ξ ↦ ?_⟩
  set a := gradient (talentiProfile p) y
  have hs2_pos : 0 < s ^ (2 : ℝ) := Real.rpow_pos_of_pos hs 2
  rw [Real.rpow_neg hs.le 2, inv_mul_eq_div, le_div_iff₀ hs2_pos]
  rcases eq_or_ne a 0 with ha0 | ha_ne
  · have hzero : secondVarSqrtCLM p δ_q a ξ = 0 := by classical dsimp [secondVarSqrtCLM]; simp [ha0]
    rw [hzero, norm_zero]
    have hh0 : huberSq (R₀ * ‖a‖ ^ (p / 2)) 0 ≤ 0 := by
      simpa using huberSq_le_sq (R := R₀ * ‖a‖ ^ (p / 2)) (t := 0)
    exact (mul_le_mul_of_nonneg_right hh0 hs2_pos.le).trans
      (by rw [zero_mul]; exact talentiGradExcessPt_nonneg hp1 y (s • ξ))
  · obtain ⟨hloc, hglob⟩ := hFZ a (s • ξ)
    by_cases hsmall : ‖s • ξ‖ ≤ η * ‖a‖
    · have h1 := hloc ha_ne hsmall; rw [talentiGradExcessPt_def]
      have hhub : huberSq (R₀ * ‖a‖ ^ (p / 2)) ‖secondVarSqrtCLM p δ_q a ξ‖ * s ^ (2 : ℝ) ≤
          (1 - δ_q) * PDE.pLaplaceSecondVar p a (s • ξ) := by
        rw [PDE.pLaplaceSecondVar_smul_right, ← mul_assoc, mul_comm (1 - δ_q) (s ^ 2),
          mul_assoc, ← norm_sq_secondVarSqrtCLM hp1 hδ_lt1 a ξ, Real.rpow_two, mul_comm]
        exact mul_le_mul_of_nonneg_left huberSq_le_sq (sq_nonneg s)
      linarith [show 0 ≤ c_fz * ‖s • ξ‖ ^ p by positivity]
    · have hgt : η * ‖a‖ < ‖s • ξ‖ := lt_of_not_ge hsmall
      have hξ_gt : (η / s₀) * ‖a‖ < ‖ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs.le] at hgt
        exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hη.le hs hs_le)
          (norm_nonneg a)).trans_lt (by rw [div_mul_eq_mul_div]; exact (div_lt_iff₀' hs).mpr hgt)
      have hQ_norm : ‖secondVarSqrtCLM p δ_q a ξ‖ ≤ C₂ * ‖a‖ ^ ((p - 2) / 2) * ‖ξ‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have : 0 ≤ max 1 (p - 1) := le_trans zero_le_one (le_max_left _ _)
        rw [norm_sq_secondVarSqrtCLM hp1 hδ_lt1 a ξ, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity), ← Real.rpow_natCast (‖a‖ ^ ((p - 2) / 2)) 2,
          ← Real.rpow_mul (norm_nonneg a), show ((p - 2) / 2) * (2 : ℕ) = p - 2 by push_cast; ring]
        linarith [mul_le_mul_of_nonneg_left
          (PDE.pLaplaceSecondVar_le_mul_norm_rpow_mul_norm_sq hp1 a ξ) h1δ.le]
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
      have hpow_a : ‖a‖ ^ (p / 2) * ‖a‖ ^ ((p - 2) / 2) = ‖a‖ ^ (p - 1) := by
        rw [← Real.rpow_add ha_pos]; congr 1; ring
      have hconst_le : 2 * R₀ * C₂ ≤ c_fz * η / s₀ := by
        have : c_fz * η / s₀ = 2 * R₀ * C₂ + 1 := by
          dsimp [s₀]; field_simp [hc_fz.ne', hη.ne', show (0 : ℝ) < 2 * R₀ * C₂ + 1 by positivity]
        linarith
      have hhub1 := (huberSq_le_two_mul (by positivity) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hQ_norm (by positivity : 0 ≤ 2 * (R₀ * ‖a‖ ^ (p / 2))))
      have ha_split : ‖a‖ ^ (p - 1) = ‖a‖ * ‖a‖ ^ (p - 2) := by
        rw [← Real.rpow_one_add' ha_pos.le (by linarith : (1 : ℝ) + (p - 2) ≠ 0)]; congr 1; ring
      have hhub2 : huberSq (R₀ * ‖a‖ ^ (p / 2)) ‖secondVarSqrtCLM p δ_q a ξ‖ ≤
          c_fz * ‖a‖ ^ (p - 2) * ‖ξ‖ ^ 2 :=
        calc huberSq (R₀ * ‖a‖ ^ (p / 2)) ‖secondVarSqrtCLM p δ_q a ξ‖
            ≤ (2 * R₀ * C₂) * (‖a‖ ^ (p / 2) * ‖a‖ ^ ((p - 2) / 2)) * ‖ξ‖ := by linarith
          _ = (2 * R₀ * C₂) * ‖a‖ ^ (p - 1) * ‖ξ‖ := by rw [hpow_a]
          _ ≤ (c_fz * η / s₀) * ‖a‖ ^ (p - 1) * ‖ξ‖ := by gcongr
          _ = c_fz * ((η / s₀) * ‖a‖) * ‖a‖ ^ (p - 2) * ‖ξ‖ := by rw [ha_split]; ring
          _ ≤ c_fz * ‖ξ‖ * ‖a‖ ^ (p - 2) * ‖ξ‖ := by gcongr
          _ = c_fz * ‖a‖ ^ (p - 2) * ‖ξ‖ ^ 2 := by ring
      have hns : ‖s • ξ‖ ^ 2 = s ^ (2 : ℝ) * ‖ξ‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, Real.rpow_two]
      refine (mul_le_mul_of_nonneg_right hhub2 hs2_pos.le).trans ?_
      rw [talentiGradExcessPt_def]; rw [hns] at hglob
      linarith [show 0 ≤ c_fz * ‖s • ξ‖ ^ p by positivity]

end HuberQuadraticEnvelope

/-! ### 2. Jet convergence, stiffness continuity, and annulus Rellich compactness -/

section JetCompactnessAndConvergence

private lemma tendsto_toWeakSpace_comp_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {u : ℕ → X} {x : X}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    Tendsto (fun k ↦ toWeakSpace ℝ Y (L (u k))) atTop (𝓝 (toWeakSpace ℝ Y (L x))) := by
  have hcont : Continuous
      (fun w : WeakSpace ℝ X ↦ toWeakSpace ℝ Y (L ((toWeakSpace ℝ X).symm w))) :=
    WeakBilin.continuous_of_continuous_eval _ fun f ↦ WeakBilin.eval_continuous _ (f.comp L)
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    hcont.continuousAt.tendsto.comp hu

private lemma continuous_gradient_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) :
    Continuous (gradient (talentiProfile p) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    ((contDiff_talentiProfile (n := n) hp).continuous_fderiv one_ne_zero)

private lemma aestronglyMeasurable_secondVarSqrtCLM {n : ℕ} {p δ_q : ℝ} (hp2 : 2 ≤ p)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hξ : AEStronglyMeasurable ξ volume) :
    AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      secondVarSqrtCLM p δ_q (gradient (talentiProfile p) y) (ξ y)) volume := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  have hgrad_m := (continuous_gradient_talentiProfile (n := n) hp1).measurable
  let ξ' : E → E := hξ.mk ξ
  have hξ_m : Measurable ξ' := hξ.stronglyMeasurable_mk.measurable
  have he_m := hgrad_m.norm.inv.smul hgrad_m
  have hc_m := ((continuous_gradient_talentiProfile (n := n) hp1).norm.rpow_const
    fun _ ↦ Or.inr (sub_nonneg.mpr hp2)).const_mul ((1 - δ_q) * (p / 2)) |>.measurable
  let F : E → WithLp 2 (ℝ × E) := fun y ↦
    secondVarSqrtCLM p δ_q (gradient (talentiProfile p) y) (ξ' y)
  have hF_m : Measurable F := by
    have h_inner : Measurable (fun y : E ↦ ⟪‖gradient (talentiProfile p) y‖⁻¹ •
        gradient (talentiProfile p) y, ξ' y⟫_ℝ) :=
      (continuous_inner (𝕜 := ℝ) (E := E)).measurable.comp (he_m.prodMk hξ_m)
    have hF_eq : F = fun y : E ↦
        if gradient (talentiProfile p) y = 0 then (0 : WithLp 2 (ℝ × E)) else
        let e := ‖gradient (talentiProfile p) y‖⁻¹ • gradient (talentiProfile p) y
        let c := (1 - δ_q) * (p / 2) * ‖gradient (talentiProfile p) y‖ ^ (p - 2)
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm
          (Real.sqrt (c * (p - 1)) * ⟪e, ξ' y⟫_ℝ, Real.sqrt c • (ξ' y - ⟪e, ξ' y⟫_ℝ • e)) := by
      ext y; dsimp only [F, secondVarSqrtCLM]; split_ifs <;> rfl
    rw [hF_eq]
    have hset : MeasurableSet {y : E | gradient (talentiProfile p) y = 0} :=
      hgrad_m (measurableSet_singleton (0 : E))
    refine Measurable.ite hset measurable_const ?_
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.measurable.comp
      (((hc_m.mul_const (p - 1)).sqrt.mul h_inner).prodMk
        (hc_m.sqrt.smul (hξ_m.sub (h_inner.smul he_m))))
  exact hF_m.aestronglyMeasurable.congr (hξ.ae_eq_mk.symm.mono fun y hy ↦ by
    dsimp only [F, ξ']; rw [hy])

private lemma integrable_pLaplaceSecondVar_of_mem_talentiStiff {n : ℕ} {p : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n)
    (ξ : Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (ξ y)) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  let g_sq : E → ℝ := fun y ↦ ‖ξ y‖ ^ 2
  have hsq : Integrable g_sq (talentiStiffMeasure n p) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ξ)).mp (Lp.memLp ξ)
  have hint_w : Integrable (fun y : E ↦ talentiStiffWeight p y * ‖ξ y‖ ^ 2) volume := by
    rw [talentiStiffMeasure_def, integrable_withDensity_iff_integrable_smul₀'
      (continuous_talentiStiffWeight hp2).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq
    exact hsq.congr (ae_of_all _ fun y ↦ by
      dsimp only [g_sq]; rw [talentiStiffWeight_apply,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul])
  have hmeas : AEStronglyMeasurable (fun y : E ↦
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (ξ y)) volume := by
    have hξ_meas := (Lp.aestronglyMeasurable ξ).mono_ac (volume_ac_talentiStiffMeasure hp2 hpn)
    refine ((aestronglyMeasurable_secondVarSqrtCLM (δ_q := 0) hp2 hξ_meas).norm.pow 2).congr
      (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [Pi.pow_apply, norm_sq_secondVarSqrtCLM hp1 zero_lt_one, sub_zero, one_mul]
  refine (hint_w.const_mul ((p / 2) * max 1 (p - 1))).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (PDE.pLaplaceSecondVar_nonneg hp1 _ _)]
  exact (PDE.pLaplaceSecondVar_le_mul_norm_rpow_mul_norm_sq hp1 _ _).trans_eq
    (by rw [talentiStiffWeight_apply]; ring)

private lemma abs_pLaplaceSecondVar_sub_le_of_two_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp2 : 2 ≤ p) (a ξ ζ : E) :
    |PDE.pLaplaceSecondVar p a ξ - PDE.pLaplaceSecondVar p a ζ| ≤
      (p / 2) * max 1 (p - 1) * ‖a‖ ^ (p - 2) * (‖ξ - ζ‖ * ‖ξ + ζ‖) := by
  have hp1 : 1 < p := by linarith
  have hnn : 0 ≤ (p / 2) * max 1 (p - 1) * ‖a‖ ^ (p - 2) := by
    have : 0 ≤ max 1 (p - 1) := le_trans zero_le_one (le_max_left _ _); positivity
  let L := secondVarSqrtCLM p 0 a
  have hL (η : E) : ‖L η‖ ^ 2 = PDE.pLaplaceSecondVar p a η := by
    simpa using norm_sq_secondVarSqrtCLM hp1 zero_lt_one a η
  have hsq : |‖L ξ‖ ^ 2 - ‖L ζ‖ ^ 2| ≤ ‖L (ξ - ζ)‖ * ‖L (ξ + ζ)‖ := by
    rw [show ‖L ξ‖ ^ 2 - ‖L ζ‖ ^ 2 = ⟪L (ξ - ζ), L (ξ + ζ)⟫_ℝ by
      rw [map_sub, map_add, inner_add_right, inner_sub_left, inner_sub_left,
        real_inner_comm (L ζ) (L ξ), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring]
    exact abs_real_inner_le_norm _ _
  have hbd (η : E) : ‖L η‖ ≤ Real.sqrt ((p / 2) * max 1 (p - 1) * ‖a‖ ^ (p - 2)) * ‖η‖ := by
    refine le_of_sq_le_sq ?_ (by positivity); rw [mul_pow, Real.sq_sqrt hnn, hL]
    exact (PDE.pLaplaceSecondVar_le_mul_norm_rpow_mul_norm_sq hp1 a η).trans_eq (by ring)
  rw [← hL ξ, ← hL ζ]
  exact hsq.trans ((mul_le_mul (hbd (ξ - ζ)) (hbd (ξ + ζ)) (norm_nonneg _)
    (by positivity)).trans_eq (by
    rw [show Real.sqrt ((p / 2) * max 1 (p - 1) * ‖a‖ ^ (p - 2)) * ‖ξ - ζ‖ *
      (Real.sqrt ((p / 2) * max 1 (p - 1) * ‖a‖ ^ (p - 2)) * ‖ξ + ζ‖) =
      (Real.sqrt ((p / 2) * max 1 (p - 1) * ‖a‖ ^ (p - 2))) ^ 2 * (‖ξ - ζ‖ * ‖ξ + ζ‖) by ring,
      Real.sq_sqrt hnn]))

private lemma tendsto_integral_pLaplaceSecondVar_of_tendsto_stiff {n : ℕ} {p : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n)
    {ξ_k : ℕ → Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p)}
    {ξ : Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p)}
    (hlim : Tendsto ξ_k atTop (𝓝 ξ)) :
    Tendsto (fun k ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((ξ_k k) y))
      atTop (𝓝 (∫ y : EuclideanSpace ℝ (Fin n),
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (ξ y))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let C : ℝ := (p / 2) * max 1 (p - 1)
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))
  have hlim0 : Tendsto (fun k ↦ C * (‖ξ_k k - ξ‖ * (‖ξ_k k‖ + ‖ξ‖))) atTop (𝓝 0) := by
    simpa using (((tendsto_iff_norm_sub_tendsto_zero.mp hlim).mul
      (hlim.norm.add (tendsto_const_nhds (x := ‖ξ‖))))).const_mul C
  rw [Metric.tendsto_nhds]; intro ε hε; filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with k hk
  have hint_k := integrable_pLaplaceSecondVar_of_mem_talentiStiff hp2 hpn (ξ_k k)
  have hint_ξ := integrable_pLaplaceSecondVar_of_mem_talentiStiff hp2 hpn ξ
  rw [Real.dist_eq, ← integral_sub hint_k hint_ξ]
  let f₁ : Lp ℝ 2 (talentiStiffMeasure n p) := (Lp.memLp (ξ_k k - ξ)).norm.toLp _
  let f₂k : Lp ℝ 2 (talentiStiffMeasure n p) := (Lp.memLp (ξ_k k)).norm.toLp _
  let f₂ξ : Lp ℝ 2 (talentiStiffMeasure n p) := (Lp.memLp ξ).norm.toLp _
  let f₂ : Lp ℝ 2 (talentiStiffMeasure n p) := f₂k + f₂ξ
  have hf_norm (g : Lp E 2 (talentiStiffMeasure n p)) :
      ‖(Lp.memLp g).norm.toLp (fun y ↦ ‖g y‖)‖ = ‖g‖ := by
    rw [Lp.norm_toLp (fun y ↦ ‖g y‖) (Lp.memLp g).norm,
      eLpNorm_norm (g : E → E) (Lp.aestronglyMeasurable g), Lp.norm_def]
  have hf₂_norm : ‖f₂‖ ≤ ‖ξ_k k‖ + ‖ξ‖ :=
    (norm_add_le f₂k f₂ξ).trans_eq (by rw [hf_norm, hf_norm])
  let g_prod : E → ℝ := fun y ↦ ‖(ξ_k k - ξ) y‖ * (‖(ξ_k k) y‖ + ‖ξ y‖)
  let f_prod : E → ℝ := fun y ↦ f₁ y * f₂ y
  have hf12_ae : f_prod =ᵐ[talentiStiffMeasure n p] g_prod := by
    filter_upwards [(Lp.memLp (ξ_k k - ξ)).norm.coeFn_toLp, Lp.coeFn_add f₂k f₂ξ,
      (Lp.memLp (ξ_k k)).norm.coeFn_toLp, (Lp.memLp ξ).norm.coeFn_toLp] with y hy1 hyadd hyk hyξ
    dsimp only [f_prod, g_prod, f₁, f₂, f₂k, f₂ξ] at hy1 hyadd hyk hyξ ⊢
    rw [hy1, hyadd, Pi.add_apply, hyk, hyξ]
  have hμ_int : Integrable f_prod (talentiStiffMeasure n p) :=
    ((Lp.memLp f₁).integrable_mul (Lp.memLp f₂)).congr (ae_of_all _ fun _ ↦ rfl)
  have hw_aem : AEMeasurable (fun y : E ↦ ENNReal.ofReal (talentiStiffWeight p y)) volume :=
    (continuous_talentiStiffWeight (n := n) hp2).measurable.ennreal_ofReal.aemeasurable
  have hf12_int : Integrable (fun y : E ↦ talentiStiffWeight p y * g_prod y) volume := by
    have hμ2 : Integrable g_prod (talentiStiffMeasure n p) := hμ_int.congr hf12_ae
    rw [talentiStiffMeasure_def, integrable_withDensity_iff_integrable_smul₀' hw_aem
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hμ2
    exact hμ2.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [talentiStiffWeight_apply,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul])
  have hcs_vol : ∫ y : E, talentiStiffWeight p y * g_prod y ∂volume ≤
      ‖ξ_k k - ξ‖ * (‖ξ_k k‖ + ‖ξ‖) := by
    have heq_wd : ∫ y : E, talentiStiffWeight p y * g_prod y ∂volume =
        ∫ y : E, f_prod y ∂(talentiStiffMeasure n p) := by
      rw [talentiStiffMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hw_aem
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (((volume_ac_talentiStiffMeasure hp2 hpn).ae_eq hf12_ae).mono
        fun y hy ↦ ?_)
      dsimp only; rw [talentiStiffWeight_apply, smul_eq_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), ← hy]
    have hinn : ∫ y : E, f_prod y ∂(talentiStiffMeasure n p) = ⟪f₁, f₂⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only [f_prod]
      rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
    rw [heq_wd, hinn, ← hf_norm (ξ_k k - ξ)]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm f₁ f₂).trans
      (mul_le_mul_of_nonneg_left hf₂_norm (norm_nonneg _)))
  have hpt_ae : ∀ᵐ y : E ∂volume,
      |PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((ξ_k k) y) -
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (ξ y)| ≤
      C * (talentiStiffWeight p y * g_prod y) := by
    filter_upwards [(volume_ac_talentiStiffMeasure hp2 hpn) (Lp.coeFn_sub (ξ_k k) ξ)] with y hy
    have hb := (abs_pLaplaceSecondVar_sub_le_of_two_le hp2 (gradient (talentiProfile p) y)
      ((ξ_k k) y) (ξ y)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (norm_add_le _ _) (norm_nonneg _)) (by positivity))
    have hsub_y : ((ξ_k k) y - ξ y) = (ξ_k k - ξ) y := (hy : _ = ((ξ_k k : E → E) - ξ) y).symm
    rw [hsub_y] at hb
    exact hb.trans_eq (by dsimp only [C, g_prod]; rw [talentiStiffWeight_apply]; ring)
  exact ((abs_integral_le_integral_abs.trans
    (integral_mono_ae (hint_k.sub hint_ξ).abs (hf12_int.const_mul C) hpt_ae)).trans
    ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hcs_vol hC_nn))).trans_lt hk

/-- Annulus `W^{1,2}` Rellich compactness: if `ιX (w_k)` is uniformly bounded in
`TalentiWeightedJet n p` and converges weakly to `J_star`, then on every annulus
`V = ball 0 R \ closedBall 0 r` (`0 < r < R`), `talentiJetFst (ιX (w_k))` converges strongly
in `L²(talentiMassMeasure.restrict V)` to `talentiJetFst J_star`. -/
private lemma tendsto_restrict_annulus_of_tendsto_weak {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (ιX : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      TalentiWeightedJet n p)
    (hι_fst_ae : ∀ u, (talentiJetFst n p (ιX u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u)
    (hι_snd_ae : ∀ u, (talentiJetSnd n p (ιX u) : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) =ᵐ[volume] u.1)
    {w_k : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    {M_j : ℝ} (hM_nn : 0 ≤ M_j) (hJ_bound : ∀ k, ‖ιX (w_k k)‖ ≤ M_j)
    {J_star : TalentiWeightedJet n p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TalentiWeightedJet n p) (ιX (w_k k)))
      atTop (𝓝 (toWeakSpace ℝ (TalentiWeightedJet n p) J_star)))
    {r R : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    let E := EuclideanSpace ℝ (Fin n); let V : Set E := ball (0 : E) R \ closedBall 0 r
    let hle : (talentiMassMeasure n p).restrict V ≤ (1 : ℝ≥0∞) • talentiMassMeasure n p := by
      rw [one_smul]; exact Measure.restrict_le_self
    let resV := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle
    Tendsto (fun k ↦ resV (talentiJetFst n p (ιX (w_k k)))) atTop
      (𝓝 (resV (talentiJetFst n p J_star))) := by
  intro E V hle resV
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_two.trans_le hp2
  obtain ⟨-, hq2, -⟩ := superquadratic_exp_props hp2 hpn
  have hq_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp1 hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  let V_op : Opens E := ⟨V, isOpen_ball.sdiff isClosed_closedBall⟩
  let U_op : Opens E := ⟨ball (0 : E) (R + 1) \ closedBall 0 (r / 2),
    isOpen_ball.sdiff isClosed_closedBall⟩
  have hV_cl : closure (V_op : Set E) ⊆ (U_op : Set E) := by
    refine (closure_minimal (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
      (isClosed_closedBall.sdiff isOpen_ball)).trans fun y hy ↦ ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hy.1]
    · rw [mem_closedBall_zero_iff, not_le]
      linarith [show r ≤ ‖y‖ by simpa [mem_ball_zero_iff] using hy.2]
  have hVU : (V_op : Set E) ⊆ (U_op : Set E) := subset_closure.trans hV_cl
  have hV_cpt : IsCompact (closure (V_op : Set E)) :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
      (closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall)
  have hU_fin : IsFiniteMeasure ((volume : Measure E).restrict (U_op : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (sdiff_subset : (U_op : Set E) ⊆ ball 0 (R + 1))).trans_lt
          measure_ball_lt_top⟩
  have hU_le_top : (volume : Measure E).restrict (U_op : Set E) ≤
      (1 : ℝ≥0∞) • (volume : Measure E).restrict ((⊤ : Opens E) : Set E) := by
    rw [one_smul, Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self
  have hU_le_vol : (volume : Measure E).restrict (U_op : Set E) ≤ volume := Measure.restrict_le_self
  obtain ⟨y₀, _, hmin⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_isMinOn
    ⟨0, mem_closedBall_self (by linarith)⟩ (continuous_talentiMassWeight hp1 hq2).continuousOn
  let wU := talentiMassWeight n p y₀; have hwU_pos : 0 < wU := talentiMassWeight_pos hp1 hpn y₀
  obtain ⟨sU, hsU_pos, hsU_le⟩ :=
    exists_talentiStiffWeight_min_annulus hp2 hpn (half_pos hr0) (R + 1)
  have h2_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  let u_mem2 (w : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p)) :
      MemLp (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hU_le_top (D1p0.sobolevEmbeddingL hexp w) :
        E → ℝ) 2 (volume.restrict (U_op : Set E)) := by
    simpa using (Lp.memLp (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hU_le_top
      (D1p0.sobolevEmbeddingL hexp w))).mono_exponent (ENNReal.ofReal_le_ofReal hq2.le)
  let g_mem2 (w : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p)) :
      MemLp (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hU_le_top w.1 : E → E) 2
        (volume.restrict (U_op : Set E)) := by
    simpa using (Lp.memLp (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hU_le_top
      w.1)).mono_exponent (ENNReal.ofReal_le_ofReal hp2)
  let toW12 (w : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p)) :
      W1p (volume : Measure E) U_op 2 := by
    have h0 := (D1p0.hasWeakFDerivOn_sobolevEmbeddingL ENNReal.ofReal_ne_top hexp w).mono
      (le_top : U_op ≤ ⊤)
    have hu_ae := ((Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hU_le_top _).symm).trans
      (u_mem2 w).coeFn_toLp.symm
    have hg_ae : (fun x ↦ innerSL ℝ ((w.1 : E → E) x)) =ᵐ[volume.restrict (U_op : Set E)]
        (fun x ↦ innerSL ℝ (((g_mem2 w).toLp _ : E → E) x)) := by
      filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hU_le_top w.1,
        (g_mem2 w).coeFn_toLp] with x hx1 hx2; rw [hx2, hx1]
    exact W1p.mk ((u_mem2 w).toLp _) ((g_mem2 w).toLp _) ((h0.congr_ae hu_ae).congr_ae_deriv hg_ae)
  have hval_ae (w : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p)) :
      (W1p.value (toW12 w) : E → ℝ) =ᵐ[volume.restrict (U_op : Set E)]
        (talentiJetFst n p (ιX w) : E → ℝ) := by
    dsimp only [toW12]; rw [W1p.value_mk]
    filter_upwards [(u_mem2 w).coeFn_toLp,
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hU_le_top (D1p0.sobolevEmbeddingL hexp w),
      (hι_fst_ae w).filter_mono (ae_mono hU_le_vol)] with y hy1 hy2 hy3
    exact hy1.trans (hy2.trans hy3.symm)
  let C_W : ℝ := Real.sqrt wU⁻¹ * M_j + Real.sqrt sU⁻¹ * M_j
  have hW_bound (k : ℕ) : ‖toW12 (w_k k)‖ ≤ C_W := by
    have hfst_n := (WithLp.norm_fst_le _ _).trans (hJ_bound k)
    have hsnd_n := (WithLp.norm_snd_le _ _).trans (hJ_bound k)
    have hval_le : ‖W1p.value (toW12 (w_k k))‖ ≤ Real.sqrt wU⁻¹ * M_j := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hM_nn)
      rw [← Lp.integral_norm_sq_eq_norm_sq, integral_congr_ae
        ((hval_ae (w_k k)).mono fun y hy ↦ congrArg (fun t : ℝ ↦ ‖t‖ ^ 2) hy)]
      exact ((setIntegral_withDensity_le_inv_mul_norm_sq
        (continuous_talentiMassWeight hp1 hq2).measurable
        (fun y ↦ (talentiMassWeight_pos hp1 hpn y).le) (volume_ac_talentiMassMeasure hp1 hpn hq2)
        U_op.isOpen.measurableSet hwU_pos (fun y hy ↦ hmin (ball_subset_closedBall hy.1))
        (talentiJetFst n p (ιX (w_k k)))).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hfst_n 2) (inv_nonneg.mpr hwU_pos.le))).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hwU_pos.le)])
    have hgrad_le : ‖W1p.gradient (toW12 (w_k k))‖ ≤ Real.sqrt sU⁻¹ * M_j := by
      dsimp only [toW12]; rw [W1p.gradient_mk]
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hM_nn)
      have hg_ae : (((g_mem2 (w_k k)).toLp _ : Lp E 2 (volume.restrict (U_op : Set E))) : E → E)
          =ᵐ[volume.restrict (U_op : Set E)] (talentiJetSnd n p (ιX (w_k k)) : E → E) := by
        filter_upwards [(g_mem2 (w_k k)).coeFn_toLp,
          Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hU_le_top (w_k k).1,
          (hι_snd_ae (w_k k)).filter_mono (ae_mono hU_le_vol)] with y hy1 hy2 hy3
        exact hy1.trans (hy2.trans hy3.symm)
      rw [← Lp.integral_norm_sq_eq_norm_sq,
        integral_congr_ae (hg_ae.mono fun y hy ↦ congrArg (fun t : E ↦ ‖t‖ ^ 2) hy)]
      exact ((setIntegral_withDensity_le_inv_mul_norm_sq
        (continuous_talentiStiffWeight hp2).measurable
        (fun y ↦ by rw [talentiStiffWeight_apply]; exact Real.rpow_nonneg (norm_nonneg _) _)
        (volume_ac_talentiStiffMeasure hp2 hpn) U_op.isOpen.measurableSet hsU_pos
        (fun y hy ↦ hsU_le y ⟨ball_subset_closedBall hy.1,
          fun hball ↦ hy.2 (ball_subset_closedBall hball)⟩)
        (talentiJetSnd n p (ιX (w_k k)))).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hsnd_n 2) (inv_nonneg.mpr hsU_pos.le))).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hsU_pos.le)])
    exact (W1p.norm_le_norm_value_add_norm_gradient (toW12 (w_k k))).trans
      (add_le_add hval_le hgrad_le)
  obtain ⟨K_V, hKV_cpt, hKV_sub⟩ := (W1p.isCompactOperator_valueL_restrictL (mu := volume)
    (p := 2) hV_cpt hV_cl).image_closedBall_subset_compact C_W
  have hV_meas : MeasurableSet V := (isOpen_ball.sdiff isClosed_closedBall).measurableSet
  have hμV_le : (talentiMassMeasure n p).restrict V ≤
      ENNReal.ofReal (talentiMassWeight n p 0) • (volume : Measure E).restrict V := by
    rw [talentiMassMeasure_def, restrict_withDensity hV_meas]
    exact (withDensity_mono (ae_of_all _ fun y ↦
      ENNReal.ofReal_le_ofReal (talentiMassWeight_le_zero hp1 hpn hq2 y))).trans
      (withDensity_const _).le
  let M_to_V : Lp ℝ 2 ((volume : Measure E).restrict V) →L[ℝ]
      Lp ℝ 2 ((talentiMassMeasure n p).restrict V) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hμV_le
  have hmem_K (k : ℕ) : resV (talentiJetFst n p (ιX (w_k k))) ∈ M_to_V '' K_V := by
    refine ⟨_, hKV_sub ⟨toW12 (w_k k), mem_closedBall_zero_iff.mpr (hW_bound k), rfl⟩, Lp.ext ?_⟩
    have hμV_ac : (talentiMassMeasure n p).restrict V ≪ (volume : Measure E).restrict V := by
      rw [talentiMassMeasure_def, restrict_withDensity hV_meas]
      exact withDensity_absolutelyContinuous _ _
    have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hμV_le
      (((W1p.valueL (mu := volume) (Omega := V_op) (p := 2)).comp (W1p.restrictL hVU))
        (toW12 (w_k k)))
    have h2 : (((W1p.valueL (mu := volume) (Omega := V_op) (p := 2)).comp (W1p.restrictL hVU))
        (toW12 (w_k k)) : E → ℝ) =ᵐ[(volume : Measure E).restrict V]
        (talentiJetFst n p (ιX (w_k k)) : E → ℝ) := by
      rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply]
      exact (W1p.value_restrictL_ae hVU (toW12 (w_k k))).trans
        ((hval_ae (w_k k)).filter_mono (ae_mono (Measure.restrict_mono hVU le_rfl)))
    have h3 := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
      (talentiJetFst n p (ιX (w_k k)))
    exact h1.trans ((hμV_ac.ae_eq h2).trans h3.symm)
  have hweak_res := tendsto_toWeakSpace_comp_clm (resV.comp (talentiJetFst n p)) hweak
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨z, -, ψ, hψ_mono, hψ_lim⟩ :=
    (hKV_cpt.image M_to_V.continuous).isSeqCompact (fun k ↦ hmem_K (φ k))
  have hz_eq : z = resV (talentiJetFst n p J_star) :=
    (toWeakSpace ℝ _).injective (tendsto_nhds_unique
      (((toWeakSpaceCLM ℝ _).continuous.tendsto z).comp hψ_lim)
      (hweak_res.comp (hφ.comp hψ_mono.tendsto_atTop)))
  exact ⟨ψ, hz_eq ▸ hψ_lim⟩

private lemma tendsto_fst_talentiWeightedJet_of_tendsto_weak {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p)
    (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (ιX : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      TalentiWeightedJet n p)
    (hι_fst_ae : ∀ u, (talentiJetFst n p (ιX u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u)
    (hι_snd_ae : ∀ u, (talentiJetSnd n p (ιX u) : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) =ᵐ[volume] u.1)
    (hι_fst_sq : ∀ u, ‖talentiJetFst n p (ιX u)‖ ^ 2 = talentiLinMass n p (D1p0.sobolevEmbeddingL
      (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) u))
    (hι_snd_sq : ∀ u, ‖talentiJetSnd n p (ιX u)‖ ^ 2 =
      ∫ y, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖u.1 y‖ ^ 2)
    {w_k : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    {M_j : ℝ} (hM_nn : 0 ≤ M_j) (hJ_bound : ∀ k, ‖ιX (w_k k)‖ ≤ M_j)
    {J_star : TalentiWeightedJet n p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TalentiWeightedJet n p) (ιX (w_k k)))
      atTop (𝓝 (toWeakSpace ℝ (TalentiWeightedJet n p) J_star))) :
    Tendsto (fun k ↦ talentiJetFst n p (ιX (w_k k))) atTop (𝓝 (talentiJetFst n p J_star)) := by
  let E := EuclideanSpace ℝ (Fin n); let h_star := talentiJetFst n p J_star
  obtain ⟨C_T, hCT_pos, hext_tail, hint_tail⟩ :=
    talenti_weighted_mass_tails_d1p0 hp2 hpn ιX hι_fst_ae hι_fst_sq hι_snd_sq
  have hsq_star : Integrable (fun y : E ↦ ‖h_star y‖ ^ 2) (talentiMassMeasure n p) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h_star)).mp (Lp.memLp h_star)
  have hzero_shrink {S : ℕ → Set E} (hSm : ∀ m, MeasurableSet (S m))
      (hae : ∀ᵐ y : E ∂(talentiMassMeasure n p), ∀ᶠ m in atTop, y ∉ S m) :
      Tendsto (fun m : ℕ ↦ ∫ y in S m, ‖h_star y‖ ^ 2 ∂(talentiMassMeasure n p)) atTop (𝓝 0) := by
    rw [show (fun m : ℕ ↦ ∫ y in S m, ‖h_star y‖ ^ 2 ∂(talentiMassMeasure n p)) =
        fun m : ℕ ↦ ∫ y : E, (S m).indicator (fun z ↦ ‖h_star z‖ ^ 2) y ∂(talentiMassMeasure n p)
        from funext fun m ↦ (integral_indicator (hSm m)).symm,
      ← integral_zero E ℝ (μ := talentiMassMeasure n p)]
    exact tendsto_integral_of_dominated_convergence (fun y : E ↦ ‖h_star y‖ ^ 2)
      (fun m ↦ hsq_star.aestronglyMeasurable.indicator (hSm m)) hsq_star
      (fun m ↦ ae_of_all _ fun y ↦ by
        have hnn : 0 ≤ (S m).indicator (fun z : E ↦ ‖h_star z‖ ^ 2) y :=
          indicator_apply_nonneg fun _ ↦ sq_nonneg _
        rw [Real.norm_of_nonneg hnn]
        exact indicator_le_self' (fun z _ ↦ sq_nonneg (‖h_star z‖)) y)
      (hae.mono fun _ hy ↦ tendsto_const_nhds.congr'
        (hy.mono fun _ hm ↦ (indicator_of_notMem hm _).symm))
  have hzero_ball : Tendsto (fun m : ℕ ↦
      ∫ y in ball (0 : E) (1 / ((m : ℝ) + 1)), ‖h_star y‖ ^ 2 ∂(talentiMassMeasure n p))
      atTop (𝓝 0) := by
    refine hzero_shrink (fun _ ↦ measurableSet_ball) ?_
    obtain ⟨-, -, hn3⟩ := superquadratic_exp_props hp2 hpn
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    have hv0 : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    have hae0 : ∀ᵐ y : E ∂(talentiMassMeasure n p), y ≠ 0 := by
      rw [talentiMassMeasure_def]; exact withDensity_absolutelyContinuous (volume : Measure E) _ hv0
    exact hae0.mono fun y hy ↦ (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (norm_pos_iff.mpr hy))).mono fun m hm ↦ by
        rw [mem_ball_zero_iff, not_lt]; exact hm.le
  have hzero_compl : Tendsto (fun m : ℕ ↦
      ∫ y in (closedBall (0 : E) ((m : ℝ) + 2))ᶜ, ‖h_star y‖ ^ 2 ∂(talentiMassMeasure n p))
      atTop (𝓝 0) := by
    refine hzero_shrink (fun _ ↦ isClosed_closedBall.measurableSet.compl) (ae_of_all _ fun y ↦ ?_)
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ‖y‖
    exact (eventually_ge_atTop m₀).mono fun m hm ↦ by
      rw [notMem_compl_iff, mem_closedBall_zero_iff]; linarith [Nat.cast_le (α := ℝ).mpr hm]
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  have hp_sub : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have htend_rpow {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun m ↦ (f m) ^ (p / (p - 1))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hp_sub.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) (p / (p - 1)) (Or.inr hp_sub.le)).tendsto.comp hf
  have hr_lim : Tendsto (fun m : ℕ ↦
      C_T * (1 / ((m : ℝ) + 1)) ^ (p / (p - 1)) * (M_j ^ 2 + M_j ^ 2)) atTop (𝓝 0) := by
    simpa using ((htend_rpow tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C_T).mul_const _
  have hR_lim : Tendsto (fun m : ℕ ↦
      C_T * ((m : ℝ) + 2) ^ (-p / (p - 1)) * M_j ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2) ^ (-p / (p - 1))) atTop (𝓝 0) :=
      (htend_rpow (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))).congr
        fun m ↦ by
          dsimp only [Function.comp_def]
          rw [neg_div, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
    simpa using (hpow.const_mul C_T).mul_const (M_j ^ 2)
  have hε10 : (0 : ℝ) < ε ^ 2 / 10 := by positivity
  obtain ⟨m₁, hm₁⟩ := ((hzero_ball.eventually (gt_mem_nhds hε10)).and
    (hr_lim.eventually (gt_mem_nhds hε10))).exists
  obtain ⟨m₂, hm₂⟩ := ((hzero_compl.eventually (gt_mem_nhds hε10)).and
    (hR_lim.eventually (gt_mem_nhds hε10))).exists
  let r : ℝ := 1 / ((m₁ : ℝ) + 1); let R : ℝ := (m₂ : ℝ) + 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le1 : r ≤ 1 := by
    dsimp [r]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m₁]
  have hR_ge2 : 2 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) m₂]
  let A : Set E := ball (0 : E) (R + 1) \ closedBall 0 (r / 2)
  have hleA : (talentiMassMeasure n p).restrict A ≤ (1 : ℝ≥0∞) • talentiMassMeasure n p := by
    rw [one_smul]; exact Measure.restrict_le_self
  let resA := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hleA
  have hA_lim : Tendsto (fun k ↦ resA (talentiJetFst n p (ιX (w_k k)))) atTop (𝓝 (resA h_star)) :=
    tendsto_restrict_annulus_of_tendsto_weak hp2 hpn ιX hι_fst_ae hι_snd_ae
      hM_nn hJ_bound hweak (r := r / 2) (R := R + 1) (half_pos hr_pos) (by linarith)
  have hA_norm_lim : Tendsto (fun k ↦ ‖resA (talentiJetFst n p (ιX (w_k k))) - resA h_star‖ ^ 2)
      atTop (𝓝 0) := by simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hA_lim).pow 2)
  filter_upwards [hA_norm_lim.eventually (gt_mem_nhds hε10)] with k hkA
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  let g_k : Lp ℝ 2 (talentiMassMeasure n p) := talentiJetFst n p (ιX (w_k k))
  have hdiff_int : Integrable (fun y : E ↦ ‖(g_k - h_star) y‖ ^ 2) (talentiMassMeasure n p) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hgk_int : Integrable (fun y : E ↦ ‖g_k y‖ ^ 2) (talentiMassMeasure n p) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hcover : (univ : Set E) ⊆ ball (0 : E) r ∪ A ∪ (closedBall (0 : E) R)ᶜ := fun y _ ↦ by
    by_cases hy1 : ‖y‖ < r
    · exact Or.inl (Or.inl (mem_ball_zero_iff.mpr hy1))
    · by_cases hy2 : R < ‖y‖
      · exact Or.inr (by simpa [mem_closedBall_zero_iff] using hy2)
      · exact Or.inl (Or.inr ⟨by rw [mem_ball_zero_iff]; linarith,
          by rw [mem_closedBall_zero_iff]; linarith⟩)
  have hunion_le (S₁ S₂ : Set E) :
      ∫ y in S₁ ∪ S₂, ‖(g_k - h_star) y‖ ^ 2 ∂(talentiMassMeasure n p) ≤
        ∫ y in S₁, ‖(g_k - h_star) y‖ ^ 2 ∂(talentiMassMeasure n p) +
        ∫ y in S₂, ‖(g_k - h_star) y‖ ^ 2 ∂(talentiMassMeasure n p) := by
    have hnn (S : Set E) : 0 ≤ ∫ y in S, ‖(g_k - h_star) y‖ ^ 2 ∂(talentiMassMeasure n p) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hof (S : Set E) := ofReal_integral_eq_lintegral_ofReal
      (hdiff_int.integrableOn (s := S)) (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hle := lintegral_union_le (μ := talentiMassMeasure n p)
      (fun y ↦ ENNReal.ofReal (‖(g_k - h_star) y‖ ^ 2)) S₁ S₂
    rw [← hof, ← hof, ← hof, ← ENNReal.ofReal_add (hnn S₁) (hnn S₂)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnn S₁) (hnn S₂))).mp hle
  have hsum_le : ‖g_k - h_star‖ ^ 2 ≤
      ∫ y in ball (0 : E) r, ‖(g_k - h_star) y‖ ^ 2 ∂(talentiMassMeasure n p) +
      ∫ y in A, ‖(g_k - h_star) y‖ ^ 2 ∂(talentiMassMeasure n p) +
      ∫ y in (closedBall (0 : E) R)ᶜ, ‖(g_k - h_star) y‖ ^ 2 ∂(talentiMassMeasure n p) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← setIntegral_univ]
    linarith [hunion_le (ball (0 : E) r ∪ A) (closedBall (0 : E) R)ᶜ,
      hunion_le (ball (0 : E) r) A, setIntegral_mono_set hdiff_int.integrableOn
      (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall fun y hy ↦ hcover hy)]
  have htri_int (S : Set E) :
      ∫ y in S, ‖(g_k - h_star) y‖ ^ 2 ∂(talentiMassMeasure n p) ≤
        2 * ∫ y in S, ‖g_k y‖ ^ 2 ∂(talentiMassMeasure n p) +
        2 * ∫ y in S, ‖h_star y‖ ^ 2 ∂(talentiMassMeasure n p) := by
    have hpt : (fun y : E ↦ ‖(g_k - h_star) y‖ ^ 2) ≤ᵐ[(talentiMassMeasure n p).restrict S]
        fun y ↦ 2 * ‖g_k y‖ ^ 2 + 2 * ‖h_star y‖ ^ 2 := by
      filter_upwards [(ae_mono Measure.restrict_le_self) (Lp.coeFn_sub g_k h_star)] with y hy
      rw [hy, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, sq_abs]; nlinarith [sq_nonneg (g_k y + h_star y)]
    refine (integral_mono_ae hdiff_int.integrableOn
      ((hgk_int.integrableOn.const_mul 2).add (hsq_star.integrableOn.const_mul 2)) hpt).trans_eq ?_
    change ∫ y in S, (2 * ‖g_k y‖ ^ 2 + 2 * ‖h_star y‖ ^ 2) ∂(talentiMassMeasure n p) = _
    rw [integral_add (hgk_int.integrableOn.const_mul 2) (hsq_star.integrableOn.const_mul 2),
      integral_const_mul, integral_const_mul]
  have hfst := pow_le_pow_left₀ (norm_nonneg _) ((WithLp.norm_fst_le _ _).trans (hJ_bound k)) 2
  have hsnd := pow_le_pow_left₀ (norm_nonneg _) ((WithLp.norm_snd_le _ _).trans (hJ_bound k)) 2
  have hball_gk := ((hint_tail r hr_pos hr_le1 (w_k k)).trans (mul_le_mul_of_nonneg_left
    (add_le_add hsnd hfst) (by positivity))).trans_lt hm₁.2
  have hcompl_gk := ((hext_tail R hR_ge2 (w_k k)).trans (mul_le_mul_of_nonneg_left hsnd
    (by positivity))).trans_lt hm₂.2
  have hA_eq : ∫ y in A, ‖(g_k - h_star) y‖ ^ 2 ∂(talentiMassMeasure n p) =
      ‖resA g_k - resA h_star‖ ^ 2 := by
    rw [← map_sub resA g_k h_star, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae
      ((Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hleA (g_k - h_star)).symm.mono
        fun y hy ↦ by dsimp only; rw [hy])
  rw [hA_eq] at hsum_le; change ‖g_k - h_star‖ ^ 2 < ε ^ 2
  have htb : ∫ y in ball (0 : E) r, ‖(g_k - h_star) y‖ ^ 2 ∂(talentiMassMeasure n p) <
      4 * (ε ^ 2 / 10) := by linarith [htri_int (ball (0 : E) r), hball_gk, hm₁.1]
  have htc : ∫ y in (closedBall (0 : E) R)ᶜ, ‖(g_k - h_star) y‖ ^ 2 ∂(talentiMassMeasure n p) <
      4 * (ε ^ 2 / 10) := by linarith [htri_int (closedBall (0 : E) R)ᶜ, hcompl_gk, hm₂.1]
  have hkA' : ‖resA g_k - resA h_star‖ ^ 2 < ε ^ 2 / 10 := hkA
  linarith [hsum_le, htb, htc, hkA', hε10]

end JetCompactnessAndConvergence

/-! ### 3. Superquadratic nonlinear orthogonality coercivity (`2 ≤ p < n`) -/

section OrthogonalityCoercivity

private lemma clm_smul_norm_sq_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {s : ℝ} (hs : 0 ≤ s)
    {v w : X} (hv : v = s • w) : ‖L v‖ ^ 2 = s ^ 2 * ‖L w‖ ^ 2 := by
  rw [hv, L.map_smul, norm_smul, Real.norm_of_nonneg hs, mul_pow]

private lemma clm_smul_norm_sq_eq_one {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {s : ℝ} (hs : 0 < s)
    {v w : X} (hw : w = s⁻¹ • v) (hv : ‖L v‖ ^ 2 = s ^ 2) : ‖L w‖ ^ 2 = 1 := by
  rw [hw, L.map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, hv,
    inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne')]

private lemma superquadratic_snd_alg {s cfz a B rhs lim : ℝ} (hs : 0 < s) (hcfz : 0 < cfz)
    (hB : 0 ≤ B) (h1 : cfz * (s ^ 2 * a + B) ≤ rhs) (h2 : s ^ (-2 : ℝ) * rhs < lim) :
    a ≤ lim / cfz := by
  have h3 := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) hcfz.le).trans h1
  have hs_inv : s ^ (-2 : ℝ) * s ^ 2 = 1 := by
    rw [Real.rpow_neg hs.le, Real.rpow_two, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne')]
  have h4 : cfz * a ≤ s ^ (-2 : ℝ) * rhs := by
    calc cfz * a = (s ^ (-2 : ℝ) * s ^ 2) * (cfz * a) := by rw [hs_inv, one_mul]
      _ = s ^ (-2 : ℝ) * (cfz * (s ^ 2 * a)) := by ring
      _ ≤ s ^ (-2 : ℝ) * rhs := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hs.le _)
  rw [mul_comm cfz a] at h4; exact (le_div_iff₀ hcfz).mpr (h4.trans h2.le)

private lemma smul_inv_smul_eq' {X : Type*} [AddCommGroup X] [Module ℝ X] {s : ℝ} (hs : s ≠ 0)
    (v : X) : s • (s⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private lemma clm_eq_zero_of_smul {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace X] [TopologicalSpace Y]
    (L : X →L[ℝ] Y) {s : ℝ} {v w : X} (hw : w = s • v) (hv : L v = 0) : L w = 0 := by
  rw [hw, L.map_smul, hv, smul_zero]

private lemma clm_map_smul_eq {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace X] [TopologicalSpace Y]
    (L : X →L[ℝ] Y) {s : ℝ} {v w : X} (hv : v = s • w) : L v = s • L w := by rw [hv, L.map_smul]

private lemma clm_map_sum_smul {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace X] [TopologicalSpace Y]
    (L : X →L[ℝ] Y) {ι : Type*} (s : Finset ι) (α : ι → ℝ) (f : ι → X) {u : X}
    (hu : u = ∑ i ∈ s, α i • f i) : L u = ∑ i ∈ s, α i • L (f i) := by
  rw [hu, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ L.map_smul (α i) (f i)

private lemma huber_secondVar_sum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p δ_q R : ℝ) (hR : 0 ≤ R) (a : E) {s : Finset ℕ} {α : ℕ → ℝ} (f : ℕ → E)
    (hα_nn : ∀ i ∈ s, 0 ≤ α i) (hα_sum : ∑ i ∈ s, α i = 1) :
    huberSq R ‖secondVarSqrtCLM p δ_q a (∑ i ∈ s, α i • f i)‖ ≤
      ∑ i ∈ s, α i * huberSq R ‖secondVarSqrtCLM p δ_q a (f i)‖ :=
  (convexOn_huber_secondVar p δ_q R hR a).map_sum_le hα_nn hα_sum fun _ _ ↦ mem_univ _

private noncomputable def talentiHuberPt {n : ℕ} (p δ_q R₀ : ℝ)
    (y ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  huberSq (R₀ * ‖gradient (talentiProfile p) y‖ ^ (p / 2))
    ‖secondVarSqrtCLM p δ_q (gradient (talentiProfile p) y) ξ‖

private lemma talentiHuberPt_sum_le {n : ℕ} (p δ_q R₀ : ℝ) (hR₀ : 0 ≤ R₀)
    (y : EuclideanSpace ℝ (Fin n)) {s : Finset ℕ} {α : ℕ → ℝ} (f : ℕ → EuclideanSpace ℝ (Fin n))
    (hα_nn : ∀ i ∈ s, 0 ≤ α i) (hα_sum : ∑ i ∈ s, α i = 1) :
    talentiHuberPt p δ_q R₀ y (∑ i ∈ s, α i • f i) ≤
      ∑ i ∈ s, α i * talentiHuberPt p δ_q R₀ y (f i) :=
  huber_secondVar_sum_le p δ_q (R₀ * ‖gradient (talentiProfile p) y‖ ^ (p / 2))
    (mul_nonneg hR₀ (Real.rpow_nonneg (norm_nonneg _) _))
    (gradient (talentiProfile p) y) f hα_nn hα_sum

private lemma lp_coeFn_sum_smul_ae {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ ν : Measure α} (hac : μ ≪ ν) (s : Finset ℕ) (α_c : ℕ → ℝ)
    (f : ℕ → Lp E 2 ν) (g : ℕ → α → E) (hfg : ∀ i, (f i : α → E) =ᵐ[μ] g i) :
    ((∑ i ∈ s, α_c i • f i : Lp E 2 ν) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, α_c i • g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact hac.ae_eq (Lp.coeFn_zero E 2 ν)
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [hac.ae_eq (Lp.coeFn_add (α_c a • f a) (∑ i ∈ s, α_c i • f i)),
        hac.ae_eq (Lp.coeFn_smul (α_c a) (f a)), hfg a, ih] with x hx_add hx_sm hx_fg hx_ih
      exact hx_add.trans (congrArg₂ (· + ·) (hx_sm.trans (congrArg (α_c a • ·) hx_fg)) hx_ih)

private lemma integrable_and_integral_finset_sum_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ℕ) (c : ℕ → ℝ) (f : ℕ → α → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun y ↦ ∑ i ∈ s, c i * f i y) μ ∧
      ∫ y, (∑ i ∈ s, c i * f i y) ∂μ = ∑ i ∈ s, c i * ∫ y, f i y ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_int : Integrable (fun y ↦ c a * f a y) μ := (hf a).const_mul (c a)
      exact ⟨ha_int.add ih.1, (integral_add ha_int ih.1).trans
        (congrArg₂ (· + ·) (integral_const_mul (c a) (f a)) ih.2)⟩

private lemma huber_secondVar_lim_le_of_mazur {n : ℕ} {p δ_q η c_fz Λ'' : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (hδ_q_lt1 : δ_q < 1) (hη_pos : 0 < η) (hc_fz_pos : 0 < c_fz) (hΛ''_pos : 0 < Λ'')
    (hFZ : ∀ a b : EuclideanSpace ℝ (Fin n),
      (a ≠ 0 → ‖b‖ ≤ η * ‖a‖ → ‖a‖ ^ p + p * ⟪PDE.pLaplaceVec p a, b⟫_ℝ +
        (1 - δ_q) * PDE.pLaplaceSecondVar p a b + c_fz * ‖b‖ ^ p ≤ ‖a + b‖ ^ p) ∧
      (‖a‖ ^ p + p * ⟪PDE.pLaplaceVec p a, b⟫_ℝ +
        c_fz * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) ≤ ‖a + b‖ ^ p))
    (ιX : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      TalentiWeightedJet n p)
    (hι_snd_ae : ∀ v, (talentiJetSnd n p (ιX v) : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) =ᵐ[volume] v.1)
    {v_s w' u_m : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    {s' : ℕ → ℝ} (hs'_pos : ∀ k, 0 < s' k) (hs'_lim : Tendsto s' atTop (𝓝 0))
    (hsw' : ∀ k, s' k • w' k = v_s k)
    (hw_ex' : ∀ k, s' k ^ (-2 : ℝ) *
      ∫ y : EuclideanSpace ℝ (Fin n), talentiGradExcessPt p y ((v_s k).1 y) < (p / 2) * Λ'')
    {S : ℕ → Finset ℕ} {α : ℕ → ℕ → ℝ}
    (hα_nn : ∀ m, ∀ i ∈ S m, 0 ≤ α m i) (hα_sum : ∀ m, ∑ i ∈ S m, α m i = 1)
    (hu_jet : ∀ m, ιX (u_m m) = ∑ i ∈ S m, α m i • ιX (w' (m + i)))
    {J_star : TalentiWeightedJet n p}
    (hu_snd_lim : Tendsto (fun m ↦ talentiJetSnd n p (ιX (u_m m))) atTop
      (𝓝 (talentiJetSnd n p J_star))) :
    (1 - δ_q) * ∫ y : EuclideanSpace ℝ (Fin n),
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((talentiJetSnd n p J_star) y) ≤
      (p / 2) * Λ'' := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have huber_nn {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (y ξ : EuclideanSpace ℝ (Fin n)) :
      0 ≤ talentiHuberPt p δ_q R₀ y ξ :=
    huberSq_nonneg (mul_nonneg hR₀ (Real.rpow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
  have huber_ae (R₀ : ℝ) {ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      (hζ : AEStronglyMeasurable ζ volume) :
      AEStronglyMeasurable (fun y ↦ talentiHuberPt p δ_q R₀ y (ζ y)) volume := by
    have hL_m := aestronglyMeasurable_secondVarSqrtCLM (δ_q := δ_q) hp2 hζ
    have hR_m := ((continuous_gradient_talentiProfile (n := n) hp1).norm.rpow_const (p := p / 2)
      fun _ ↦ Or.inr (half_pos hp0).le).const_mul R₀ |>.measurable
    exact (huberSq_continuous_prod.measurable.comp_aemeasurable
      (hR_m.aemeasurable.prodMk hL_m.norm.aemeasurable)).aestronglyMeasurable
  have huber_int (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
      (ζ : Lp (EuclideanSpace ℝ (Fin n)) 2 (talentiStiffMeasure n p)) :
      Integrable (fun y ↦ talentiHuberPt p δ_q R₀ y (ζ y)) volume := by
    refine ((integrable_pLaplaceSecondVar_of_mem_talentiStiff hp2 hpn ζ).const_mul (1 - δ_q)).mono'
      (huber_ae R₀ ((Lp.aestronglyMeasurable ζ).mono_ac (volume_ac_talentiStiffMeasure hp2 hpn)))
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (huber_nn hR₀ y (ζ y)), ← norm_sq_secondVarSqrtCLM hp1 hδ_q_lt1]
    exact huberSq_le_sq
  have huber_R0 (R₀ : ℝ) (hR₀ : 0 < R₀) :
      ∫ y, talentiHuberPt p δ_q R₀ y ((talentiJetSnd n p J_star) y) ≤ (p / 2) * Λ'' := by
    obtain ⟨s₀, hs₀_pos, hhuber⟩ :=
      huber_secondVar_le_inv_sq_mul_talentiGradExcessPt hp2 hδ_q_lt1 hη_pos hc_fz_pos hFZ hR₀
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hs'_lim.eventually (gt_mem_nhds hs₀_pos))
    have hint_w (k : ℕ) : Integrable (fun y ↦ talentiHuberPt p δ_q R₀ y ((w' k).1 y)) volume :=
      (huber_int R₀ hR₀.le (talentiJetSnd n p (ιX (w' k)))).congr
        ((hι_snd_ae (w' k)).mono fun y hy ↦ congrArg (talentiHuberPt p δ_q R₀ y) hy)
    have hhub_k (k : ℕ) (hk : m₀ ≤ k) :
        ∫ y, talentiHuberPt p δ_q R₀ y ((w' k).1 y) ≤ (p / 2) * Λ'' := by
      have hsw_ae : ((v_s k).1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
          fun y ↦ s' k • (w' k).1 y := by
        have h2_eq := clm_map_smul_eq ((talentiJetSnd n p).comp ιX) (hsw' k).symm
        have h2_sm := (volume_ac_talentiStiffMeasure hp2 hpn).ae_eq
          (Lp.coeFn_smul (s' k) (talentiJetSnd n p (ιX (w' k))))
        filter_upwards [(hι_snd_ae (v_s k)).symm, h2_sm, hι_snd_ae (w' k)] with y hy1 hy2 hy3
        exact hy1.trans (((congrArg (fun f : Lp _ 2 _ ↦ (f : _ → _) y) h2_eq).trans hy2).trans
          (congrArg (s' k • ·) hy3))
      have hpt_ae : ∀ᵐ y ∂volume, talentiHuberPt p δ_q R₀ y ((w' k).1 y) ≤
          s' k ^ (-2 : ℝ) * talentiGradExcessPt p y ((v_s k).1 y) :=
        hsw_ae.mono fun y hy ↦ (hhuber (hs'_pos k) (hm₀ k hk).le y ((w' k).1 y)).trans_eq
          (congrArg (fun v ↦ s' k ^ (-2 : ℝ) * talentiGradExcessPt p y v) hy.symm)
      exact (integral_mono_ae (hint_w k)
        ((integrable_and_integral_talentiGradExcess_d1p0 hp1 hpn (v_s k)).1.const_mul _)
        hpt_ae).trans ((integral_const_mul _ _).trans_le (hw_ex' k).le)
    have hhub_m (m : ℕ) (hm : m₀ ≤ m) :
        ∫ y, talentiHuberPt p δ_q R₀ y ((talentiJetSnd n p (ιX (u_m m))) y) ≤ (p / 2) * Λ'' := by
      have hu_sum_ae : (talentiJetSnd n p (ιX (u_m m)) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
          fun y ↦ ∑ i ∈ S m, α m i • (w' (m + i)).1 y := by
        have hsum_eq := clm_map_sum_smul (talentiJetSnd n p) (S m) (α m)
          (fun i ↦ ιX (w' (m + i))) (hu_jet m)
        have h1_sm := lp_coeFn_sum_smul_ae (volume_ac_talentiStiffMeasure hp2 hpn) (S m) (α m)
          (fun i ↦ talentiJetSnd n p (ιX (w' (m + i)))) (fun i ↦ (w' (m + i)).1)
          (fun i ↦ hι_snd_ae (w' (m + i)))
        exact h1_sm.mono fun y hy ↦ (congrArg (fun f : Lp _ 2 _ ↦ (f : _ → _) y) hsum_eq).trans hy
      have hconv_ae : (fun y ↦ talentiHuberPt p δ_q R₀ y ((talentiJetSnd n p (ιX (u_m m))) y))
          ≤ᵐ[volume] fun y ↦ ∑ i ∈ S m, α m i * talentiHuberPt p δ_q R₀ y ((w' (m + i)).1 y) :=
        hu_sum_ae.mono fun y hy2 ↦ (congrArg (talentiHuberPt p δ_q R₀ y) hy2).trans_le
          (talentiHuberPt_sum_le p δ_q R₀ hR₀.le y (fun i ↦ (w' (m + i)).1 y) (hα_nn m) (hα_sum m))
      have hsum_int := integrable_and_integral_finset_sum_mul (S m) (α m)
        (fun i y ↦ talentiHuberPt p δ_q R₀ y ((w' (m + i)).1 y)) fun i ↦ hint_w (m + i)
      exact (integral_mono_ae (huber_int R₀ hR₀.le _) hsum_int.1 hconv_ae).trans
        (hsum_int.2.trans_le ((Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (hhub_k (m + i) (by omega)) (hα_nn m i hi)).trans_eq
          (by rw [← Finset.sum_mul, hα_sum m, one_mul])))
    obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
      (hu_snd_lim.comp (tendsto_add_atTop_nat m₀))).exists_seq_tendsto_ae
    have hns_vol : ∀ᵐ y ∂volume, Tendsto (fun k ↦
        (talentiJetSnd n p (ιX (u_m (m₀ + ns k))) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y) atTop
        (𝓝 ((talentiJetSnd n p J_star :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y)) :=
      Filter.Eventually.mono ((volume_ac_talentiStiffMeasure hp2 hpn).ae_le hns_ae) fun y hy ↦
        hy.congr fun k ↦ congrArg (fun m ↦ (talentiJetSnd n p (ιX (u_m m)) : _ → _) y)
          (Nat.add_comm (ns k) m₀)
    have hlim_ae : ∀ᵐ y ∂volume, Tendsto (fun k : ℕ ↦ ENNReal.ofReal
        (talentiHuberPt p δ_q R₀ y ((talentiJetSnd n p (ιX (u_m (m₀ + ns k)))) y))) atTop
        (𝓝 (ENNReal.ofReal (talentiHuberPt p δ_q R₀ y ((talentiJetSnd n p J_star) y)))) :=
      hns_vol.mono fun y hy ↦
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((huberSq_continuous_prod.comp
          (continuous_const.prodMk (secondVarSqrtCLM p δ_q
            (gradient (talentiProfile p) y)).continuous.norm)).continuousAt.tendsto.comp hy)
    have hfatou : (∫⁻ y, liminf (fun k ↦ ENNReal.ofReal
          (talentiHuberPt p δ_q R₀ y ((talentiJetSnd n p (ιX (u_m (m₀ + ns k)))) y))) atTop) ≤
        liminf (fun k ↦ ∫⁻ y, ENNReal.ofReal
          (talentiHuberPt p δ_q R₀ y ((talentiJetSnd n p (ιX (u_m (m₀ + ns k)))) y))) atTop :=
      lintegral_liminf_le' (fun k ↦ (huber_ae R₀ ((Lp.aestronglyMeasurable _).mono_ac
        (volume_ac_talentiStiffMeasure hp2 hpn))).aemeasurable.ennreal_ofReal)
    have hliminf_int : liminf (fun k : ℕ ↦ ∫⁻ y, ENNReal.ofReal
        (talentiHuberPt p δ_q R₀ y ((talentiJetSnd n p (ιX (u_m (m₀ + ns k)))) y))) atTop ≤
        ENNReal.ofReal ((p / 2) * Λ'') := by
      refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
      obtain ⟨N, hN⟩ := (hb.and (eventually_ge_atTop 0)).exists
      refine hN.1.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (huber_int R₀ hR₀.le _)
        (ae_of_all _ fun y ↦ huber_nn hR₀.le y _)]
      exact ENNReal.ofReal_le_ofReal (hhub_m (m₀ + ns N) (Nat.le_add_right m₀ _))
    have hle_lint := (lintegral_mono_ae (hlim_ae.mono fun _ hy ↦ hy.liminf_eq.ge)).trans
      (hfatou.trans hliminf_int)
    rw [← ofReal_integral_eq_lintegral_ofReal (huber_int R₀ hR₀.le _)
      (ae_of_all _ fun y ↦ huber_nn hR₀.le y _)] at hle_lint
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun y ↦ huber_nn hR₀.le y _),
      ENNReal.toReal_ofReal (mul_nonneg (half_pos hp0).le hΛ''_pos.le)] at hto
  have hint_dom := (integrable_pLaplaceSecondVar_of_mem_talentiStiff hp2 hpn
    (talentiJetSnd n p J_star)).const_mul (1 - δ_q)
  have hdct : Tendsto (fun k : ℕ ↦
      ∫ y, talentiHuberPt p δ_q ((k : ℝ) + 1) y ((talentiJetSnd n p J_star) y))
      atTop (𝓝 (∫ y, (1 - δ_q) * PDE.pLaplaceSecondVar p
        (gradient (talentiProfile p) y) ((talentiJetSnd n p J_star) y))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun k ↦ huber_ae ((k : ℝ) + 1)
        ((Lp.aestronglyMeasurable _).mono_ac (volume_ac_talentiStiffMeasure hp2 hpn)))
      hint_dom (fun k ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · rw [Real.norm_of_nonneg (huber_nn (Nat.cast_add_one_pos k).le y _),
        ← norm_sq_secondVarSqrtCLM hp1 hδ_q_lt1]; exact huberSq_le_sq
    · rw [← norm_sq_secondVarSqrtCLM hp1 hδ_q_lt1]; dsimp only [talentiHuberPt]
      by_cases ha0 : gradient (talentiProfile p) y = 0
      · have hzero : secondVarSqrtCLM p δ_q (gradient (talentiProfile p) y)
            ((talentiJetSnd n p J_star) y) = 0 := by classical dsimp [secondVarSqrtCLM]; simp [ha0]
        rw [hzero, norm_zero, ha0, norm_zero, Real.zero_rpow (half_pos hp0).ne']; simp [huberSq]
      · exact (tendsto_huberSq_atTop _).comp (Tendsto.atTop_mul_const
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha0) _)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact (integral_const_mul (1 - δ_q) _).symm ▸ le_of_tendsto hdct
    (Eventually.of_forall fun k ↦ huber_R0 ((k : ℝ) + 1) (Nat.cast_add_one_pos k))

private lemma false_of_bounded_talentiWeightedJet_seq {n : ℕ} {p δ_q η c_fz Λ'' M_j : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (hδ_q_lt1 : δ_q < 1) (hη_pos : 0 < η) (hc_fz_pos : 0 < c_fz) (hΛ''_pos : 0 < Λ'')
    (hΛ''_lt_dq : Λ'' < (1 - δ_q) * talentiSpectralGap n p) (hMj_nn : 0 ≤ M_j)
    (hFZ : ∀ a b : EuclideanSpace ℝ (Fin n),
      (a ≠ 0 → ‖b‖ ≤ η * ‖a‖ → ‖a‖ ^ p + p * ⟪PDE.pLaplaceVec p a, b⟫_ℝ +
        (1 - δ_q) * PDE.pLaplaceSecondVar p a b + c_fz * ‖b‖ ^ p ≤ ‖a + b‖ ^ p) ∧
      (‖a‖ ^ p + p * ⟪PDE.pLaplaceVec p a, b⟫_ℝ +
        c_fz * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) ≤ ‖a + b‖ ^ p))
    (ιX : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) →L[ℝ]
      TalentiWeightedJet n p)
    (hι_fst_ae : ∀ v, (talentiJetFst n p (ιX v) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) v)
    (hι_snd_ae : ∀ v, (talentiJetSnd n p (ιX v) : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) =ᵐ[volume] v.1)
    (hι_fst_sq : ∀ v, ‖talentiJetFst n p (ιX v)‖ ^ 2 = talentiLinMass n p
      (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) v))
    (hι_snd_sq : ∀ v, ‖talentiJetSnd n p (ιX v)‖ ^ 2 =
      ∫ y, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖v.1 y‖ ^ 2)
    (L_mass : Lp ℝ 2 (talentiMassMeasure n p) →L[ℝ] ℝ × ℝ × (Fin n → ℝ))
    (hL_mass : ∀ g, L_mass g = 0 ↔
      (∫ y, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * g y = 0) ∧
      (∫ y, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * g y = 0) ∧
      (∀ i, ∫ y, talentiProfile p y ^ (sobolevConjugate n p - 2) *
        talentiTransMode p i y * g y = 0))
    {v_k w_k : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    {s_k : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_k k) (hs_lim : Tendsto s_k atTop (𝓝 0))
    (hsw : ∀ k, s_k k • w_k k = v_k k)
    (hw_fst_sq : ∀ k, ‖talentiJetFst n p (ιX (w_k k))‖ ^ 2 = 1)
    (hw_ex_lt : ∀ k, s_k k ^ (-2 : ℝ) *
      ∫ y : EuclideanSpace ℝ (Fin n), talentiGradExcessPt p y ((v_k k).1 y) < (p / 2) * Λ'')
    (hJ_bound : ∀ k, ‖ιX (w_k k)‖ ≤ M_j)
    (hw_L_zero : ∀ k, L_mass (talentiJetFst n p (ιX (w_k k))) = 0) : False := by
  let E := EuclideanSpace ℝ (Fin n); have hp0 : 0 < p := zero_lt_two.trans_le hp2
  have hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  have : UniformConvexSpace (TalentiWeightedJet n p) := InnerProductSpace.toUniformConvexSpace
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (TalentiWeightedJet n p)) :=
    surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hJb : IsBounded (range fun k ↦ ιX (w_k k)) :=
    isBounded_iff_forall_norm_le.mpr ⟨M_j, forall_mem_range.mpr hJ_bound⟩
  obtain ⟨J_star, φ, hφ_mono, hweak⟩ := tendsto_subseq_toWeakSpace_of_isCompact_closure
    (𝕜 := ℝ) (E := TalentiWeightedJet n p)
    (isCompact_closure_toWeakSpace_of_isBounded hrefl hJb) (fun k ↦ mem_range_self k)
  have hs'_lim : Tendsto (fun k ↦ s_k (φ k)) atTop (𝓝 0) := hs_lim.comp hφ_mono.tendsto_atTop
  have hfst_lim := tendsto_fst_talentiWeightedJet_of_tendsto_weak hp2 hpn ιX hι_fst_ae hι_snd_ae
    hι_fst_sq hι_snd_sq hMj_nn (fun k ↦ hJ_bound (φ k)) hweak
  have hstar_norm : ‖talentiJetFst n p J_star‖ ^ 2 = 1 :=
    tendsto_nhds_unique (hfst_lim.norm.pow 2)
      (tendsto_const_nhds.congr fun k ↦ (hw_fst_sq (φ k)).symm)
  obtain ⟨S, α, hα_nn, hα_sum, hMazur⟩ := exists_tendsto_sum_smul_of_tendsto_weak hweak
  let u_m (m : ℕ) : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p) :=
    ∑ i ∈ S m, α m i • w_k (φ (m + i))
  have hu_jet (m : ℕ) : ιX (u_m m) = ∑ i ∈ S m, α m i • ιX (w_k (φ (m + i))) :=
    clm_map_sum_smul ιX (S m) (α m) (fun i ↦ w_k (φ (m + i))) rfl
  clear_value u_m
  have hu_lim : Tendsto (fun m ↦ ιX (u_m m)) atTop (𝓝 J_star) :=
    hMazur.congr fun m ↦ (hu_jet m).symm
  have hu_fst_lim := ((talentiJetFst n p).continuous.tendsto J_star).comp hu_lim
  have hu_snd_lim := ((talentiJetSnd n p).continuous.tendsto J_star).comp hu_lim
  have hu_orth (m : ℕ) :
      (∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y *
        (D1p0.sobolevEmbeddingL hexp (u_m m) : E → ℝ) y = 0) ∧
      (∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y *
        (D1p0.sobolevEmbeddingL hexp (u_m m) : E → ℝ) y = 0) ∧
      (∀ i : Fin n, ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
        talentiTransMode p i y * (D1p0.sobolevEmbeddingL hexp (u_m m) : E → ℝ) y = 0) := by
    have hL_u0 : L_mass (talentiJetFst n p (ιX (u_m m))) = 0 :=
      (clm_map_sum_smul (L_mass.comp (talentiJetFst n p)) (S m) (α m)
        (fun i ↦ ιX (w_k (φ (m + i)))) (hu_jet m)).trans (Finset.sum_eq_zero fun i _ ↦
        (congrArg (α m i • ·) (hw_L_zero (φ (m + i)))).trans (smul_zero _))
    rw [hL_mass] at hL_u0
    have hcongr (φ_m : E → ℝ) := (integral_congr_ae ((hι_fst_ae (u_m m)).mono fun y hy ↦
      congrArg (fun t ↦ talentiProfile p y ^ (sobolevConjugate n p - 2) * φ_m y * t) hy)).symm
    exact ⟨(hcongr _).trans hL_u0.1, (hcongr _).trans hL_u0.2.1,
      fun i ↦ (hcongr _).trans (hL_u0.2.2 i)⟩
  have hspec_lim : (p / 2) * talentiSpectralGap n p ≤
      ∫ y : E, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y)
        ((talentiJetSnd n p J_star) y) := by
    have hgap_m (m : ℕ) : (p / 2) * talentiSpectralGap n p *
          ‖talentiJetFst n p (ιX (u_m m))‖ ^ 2 ≤
        ∫ y : E, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y)
          ((talentiJetSnd n p (ιX (u_m m))) y) := by
      have hg := talenti_secondVar_spectral_gap_d1p0_of_two_le hp2 hpn (u_m m) (hu_orth m)
      have hl_eq := congrArg ((p / 2) * talentiSpectralGap n p * ·) (hι_fst_sq (u_m m))
      exact (hl_eq.trans_le hg).trans_eq (integral_congr_ae ((hι_snd_ae (u_m m)).mono fun y hy ↦
        congrArg (PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y)) hy.symm))
    have hlhs : Tendsto (fun m ↦ (p / 2) * talentiSpectralGap n p *
          ‖talentiJetFst n p (ιX (u_m m))‖ ^ 2) atTop
        (𝓝 ((p / 2) * talentiSpectralGap n p)) := by
      have ht := (hu_fst_lim.norm.pow 2).const_mul ((p / 2) * talentiSpectralGap n p)
      have heq_nhds := congrArg nhds
        ((congrArg ((p / 2) * talentiSpectralGap n p * ·) hstar_norm).trans (mul_one _))
      exact ht.mono_right (le_of_eq heq_nhds)
    exact le_of_tendsto_of_tendsto' hlhs
      (tendsto_integral_pLaplaceSecondVar_of_tendsto_stiff hp2 hpn hu_snd_lim) hgap_m
  have hbound_lim := huber_secondVar_lim_le_of_mazur hp2 hpn hδ_q_lt1 hη_pos hc_fz_pos hΛ''_pos
    hFZ ιX hι_snd_ae (fun k ↦ hs_pos (φ k)) hs'_lim (fun k ↦ hsw (φ k)) (fun k ↦ hw_ex_lt (φ k))
    hα_nn hα_sum hu_jet hu_snd_lim
  have hcontr : (p / 2) * ((1 - δ_q) * talentiSpectralGap n p) ≤ (p / 2) * Λ'' :=
    (by ring : (p / 2) * ((1 - δ_q) * talentiSpectralGap n p) =
      (1 - δ_q) * ((p / 2) * talentiSpectralGap n p)).trans_le
      ((mul_le_mul_of_nonneg_left hspec_lim (sub_pos.mpr hδ_q_lt1).le).trans hbound_lim)
  nlinarith [mul_lt_mul_of_pos_left hΛ''_lt_dq (half_pos hp0)]

/-- **Superquadratic nonlinear orthogonality coercivity (`2 ≤ p < n`)**:
for any `Λ' < talentiSpectralGap n p`, there exist `δ > 0` and `c_p > 0` such that for all
`v ∈ D^{1,p}_0(ℝⁿ)` orthogonal in `L²(V^{p*-2})` to the `(n + 2)`-dimensional Talenti tangent
space with `‖v‖ < δ`,
`(p / 2) * Λ' * talentiLinMass n p fv + c_p * ‖v‖ ^ p ≤ ∫ talentiGradExcessPt p y (v.1 y)`. -/
theorem talenti_orthogonality_coercivity_d1p0_of_two_le {n : ℕ} {p : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {Λ' : ℝ} (hΛ' : Λ' < talentiSpectralGap n p) :
    ∃ δ > 0, ∃ c_p > 0,
      ∀ (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      let fv := (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) v :
        EuclideanSpace ℝ (Fin n) → ℝ)
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) →
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) →
      (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv y = 0) →
      ‖v‖ < δ →
      (p / 2) * Λ' * talentiLinMass n p fv + c_p * ‖v‖ ^ p ≤
        ∫ y : EuclideanSpace ℝ (Fin n),
          talentiGradExcessPt p y
            ((v : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
              ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
                (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) y) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hΛ_pos : 0 < talentiSpectralGap n p := talentiSpectralGap_pos hp1 hpn
  by_cases hΛ'_le : Λ' ≤ 0
  · let c_p : ℝ := p / (32 * (8 : ℝ) ^ (p - 2))
    refine ⟨1, one_pos, c_p, by positivity, ?_⟩; intro v fv _ _ _ _
    have h1 : (p / 2) * Λ' * talentiLinMass n p fv ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hΛ'_le)
        (talentiLinMass_nonneg hp1 hpn fv)
    have hpt (y : E) : c_p * ‖v.1 y‖ ^ p ≤ talentiGradExcessPt p y (v.1 y) := by
      have h := PDE.taylor_superquadratic_le_norm_add_rpow hp2
        (gradient (talentiProfile p) y) (v.1 y)
      rw [talentiGradExcessPt_def]
      have hnn : 0 ≤ c_p * (‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖v.1 y‖ ^ 2) :=
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
      dsimp only [c_p] at hnn ⊢; linarith
    have hm : MemLp (v.1 : E → E) (ENNReal.ofReal p) volume := by
      simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp v.1
    have hi := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    have hint_mono := integral_mono (hi.const_mul c_p)
      (integrable_and_integral_talentiGradExcess_d1p0 hp1 hpn v).1 hpt
    rw [integral_const_mul, D1p0.integral_norm_rpow_eq_norm_rpow hp1 v] at hint_mono; linarith
  have hΛ'_pos : 0 < Λ' := lt_of_not_ge hΛ'_le
  let δ_q : ℝ := (talentiSpectralGap n p - Λ') / (2 * talentiSpectralGap n p)
  have hδ_q_pos : 0 < δ_q := div_pos (sub_pos.mpr hΛ') (by positivity)
  have hδ_q_lt1 : δ_q < 1 := by dsimp [δ_q]; rw [div_lt_one (by positivity)]; linarith
  have hΛ'_lt_dq : Λ' < (1 - δ_q) * talentiSpectralGap n p := by
    have : (1 - δ_q) * talentiSpectralGap n p = (talentiSpectralGap n p + Λ') / 2 := by
      dsimp [δ_q]; field_simp [hΛ_pos.ne']; ring
    linarith
  obtain ⟨η, hη_pos, c_fz, hc_fz_pos, hFZ⟩ :=
    PDE.exists_figalliZhang_superquadratic_taylor_lower.{0} hp2 hδ_q_pos
  let c_p : ℝ := c_fz * (1 - Λ' / ((1 - δ_q) * talentiSpectralGap n p)) / 2
  have hΛ_mid_pos : 0 < (1 - δ_q) * talentiSpectralGap n p := mul_pos (sub_pos.mpr hδ_q_lt1) hΛ_pos
  have hratio_lt1 : Λ' / ((1 - δ_q) * talentiSpectralGap n p) < 1 :=
    (div_lt_one hΛ_mid_pos).mpr hΛ'_lt_dq
  have hc_p_pos : 0 < c_p := by
    dsimp only [c_p]; exact half_pos (mul_pos hc_fz_pos (sub_pos.mpr hratio_lt1))
  let θ : ℝ := c_p / c_fz
  have hθ_pos : 0 < θ := div_pos hc_p_pos hc_fz_pos
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ, c_p]; rw [div_lt_one hc_fz_pos]; nlinarith [div_pos hΛ'_pos hΛ_mid_pos]
  let Λ'' : ℝ := Λ' / (1 - θ)
  have hΛ''_pos : 0 < Λ'' := div_pos hΛ'_pos (sub_pos.mpr hθ_lt1)
  have hΛ''_lt_dq : Λ'' < (1 - δ_q) * talentiSpectralGap n p := by
    dsimp only [Λ'', θ, c_p]
    have h1 : 1 - c_fz * (1 - Λ' / ((1 - δ_q) * talentiSpectralGap n p)) / 2 / c_fz =
        (1 + Λ' / ((1 - δ_q) * talentiSpectralGap n p)) / 2 := by field_simp [hc_fz_pos.ne']; ring
    rw [h1, div_lt_iff₀ (by positivity)]; nlinarith [div_mul_cancel₀ Λ' hΛ_mid_pos.ne']
  have hθ_cfz : θ * c_fz = c_p := div_mul_cancel₀ c_p hc_fz_pos.ne'
  have hΛ''_eq : ((p / 2) * Λ') / (1 - θ) = (p / 2) * Λ'' := by dsimp only [Λ'']; ring
  clear_value δ_q c_p θ Λ''
  by_contra hno; push Not at hno
  have hexp : (ENNReal.ofReal (sobolevConjugate n p))⁻¹ +
      (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ :=
    sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  have hno' (k : ℕ) :
      ∃ v : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p),
        (∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y *
          (D1p0.sobolevEmbeddingL hexp v : E → ℝ) y = 0) ∧
        (∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y *
          (D1p0.sobolevEmbeddingL hexp v : E → ℝ) y = 0) ∧
        (∀ i : Fin n, ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
          talentiTransMode p i y * (D1p0.sobolevEmbeddingL hexp v : E → ℝ) y = 0) ∧
        ‖v‖ < 1 / ((k : ℝ) + 1) ∧
        ∫ y : E, talentiGradExcessPt p y (v.1 y) <
          (p / 2) * Λ' * talentiLinMass n p (D1p0.sobolevEmbeddingL hexp v) + c_p * ‖v‖ ^ p := by
    obtain ⟨v, hv⟩ := hno (1 / ((k : ℝ) + 1)) (by positivity) c_p hc_p_pos
    dsimp only at hv; push Not at hv; exact ⟨v, hv⟩
  clear hno; choose v_k hv_amp hv_dil hv_tr hv_norm hv_lt using hno'
  have hv_global (k : ℕ) : c_fz *
        ((∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖(v_k k).1 y‖ ^ 2) +
          ‖v_k k‖ ^ p) ≤
      ∫ y : E, talentiGradExcessPt p y ((v_k k).1 y) := by
    obtain ⟨hint_w, -⟩ := integrable_and_integral_weighted_grad_sq_d1p0_of_two_le hp2 hpn (v_k k)
    have hm : MemLp ((v_k k).1 : E → E) (ENNReal.ofReal p) volume := by
      simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (v_k k).1
    have hint_vp := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hint_vp
    have hpt (y : E) : c_fz * (‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖(v_k k).1 y‖ ^ 2 +
          ‖(v_k k).1 y‖ ^ p) ≤ talentiGradExcessPt p y ((v_k k).1 y) := by
      rw [talentiGradExcessPt_def]; linarith [(hFZ (gradient (talentiProfile p) y) ((v_k k).1 y)).2]
    have hmono := integral_mono ((hint_w.add hint_vp).const_mul c_fz)
      (integrable_and_integral_talentiGradExcess_d1p0 hp1 hpn (v_k k)).1 hpt
    rw [integral_const_mul] at hmono
    change c_fz * ∫ y : E,
        (‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖(v_k k).1 y‖ ^ 2 + ‖(v_k k).1 y‖ ^ p) ≤
      ∫ y : E, talentiGradExcessPt p y ((v_k k).1 y) at hmono
    rwa [integral_add hint_w hint_vp, D1p0.integral_norm_rpow_eq_norm_rpow hp1 (v_k k)] at hmono
  let s_k (k : ℕ) : ℝ := Real.sqrt (talentiLinMass n p (D1p0.sobolevEmbeddingL hexp (v_k k)))
  have hs_sq (k : ℕ) : s_k k ^ 2 = talentiLinMass n p (D1p0.sobolevEmbeddingL hexp (v_k k)) :=
    Real.sq_sqrt (talentiLinMass_nonneg hp1 hpn _)
  have hex_lt_lin (k : ℕ) :
      ∫ y : E, talentiGradExcessPt p y ((v_k k).1 y) < (p / 2) * Λ'' * (s_k k ^ 2) := by
    have hw_nn : 0 ≤ ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖(v_k k).1 y‖ ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
    have hcp_le : c_p * ‖v_k k‖ ^ p ≤ θ * ∫ y : E, talentiGradExcessPt p y ((v_k k).1 y) := by
      have h1 : c_fz * ‖v_k k‖ ^ p ≤ ∫ y : E, talentiGradExcessPt p y ((v_k k).1 y) :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw_nn) hc_fz_pos.le).trans (hv_global k)
      have hmul := mul_le_mul_of_nonneg_left h1 hθ_pos.le
      rwa [← mul_assoc, hθ_cfz] at hmul
    have hlt := hv_lt k; rw [← hs_sq k] at hlt
    have h2 : ∫ y : E, talentiGradExcessPt p y ((v_k k).1 y) <
        ((p / 2) * Λ' * (s_k k ^ 2)) / (1 - θ) :=
      (lt_div_iff₀ (sub_pos.mpr hθ_lt1)).mpr (by linarith)
    exact h2.trans_eq (by rw [mul_div_right_comm, hΛ''_eq])
  have hs_pos (k : ℕ) : 0 < s_k k := by
    have hex_nn : 0 ≤ ∫ y : E, talentiGradExcessPt p y ((v_k k).1 y) :=
      integral_nonneg fun y ↦ talentiGradExcessPt_nonneg hp1 y ((v_k k).1 y)
    exact Real.sqrt_pos.mpr (hs_sq k ▸ pos_of_mul_pos_right
      (lt_of_le_of_lt hex_nn (hex_lt_lin k)) (mul_pos (by positivity) hΛ''_pos).le)
  obtain ⟨ιX, hι_fst_ae, hι_snd_ae, hι_fst_sq, hι_snd_sq⟩ := exists_d1p0ToWeightedJetCLM hp2 hpn
  have hs_lim : Tendsto s_k atTop (𝓝 0) := by
    have hnorm_lim := squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hv_norm k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hJ_lim : Tendsto (fun k ↦ ιX (v_k k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ιX.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim)
    have hsq_lim : Tendsto (fun k ↦ ‖talentiJetFst n p (ιX (v_k k))‖ ^ 2) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (((talentiJetFst n p).continuous.tendsto 0).comp hJ_lim).norm.pow 2
    exact (show Tendsto (fun k ↦ Real.sqrt (‖talentiJetFst n p (ιX (v_k k))‖ ^ 2)) atTop (𝓝 0) by
      simpa [Function.comp_def] using continuous_sqrt.continuousAt.tendsto.comp hsq_lim).congr
      fun k ↦ by dsimp only [s_k]; rw [hι_fst_sq]
  clear_value s_k
  let w_k (k : ℕ) : D1p0 (volume : Measure E) ⊤ (ENNReal.ofReal p) := (s_k k)⁻¹ • v_k k
  have hsw (k : ℕ) : s_k k • w_k k = v_k k := smul_inv_smul_eq' (hs_pos k).ne' (v_k k)
  have hw_def (k : ℕ) : w_k k = (s_k k)⁻¹ • v_k k := rfl
  clear_value w_k
  have hw_fst_sq (k : ℕ) : ‖talentiJetFst n p (ιX (w_k k))‖ ^ 2 = 1 :=
    clm_smul_norm_sq_eq_one ((talentiJetFst n p).comp ιX) (hs_pos k) (hw_def k)
      ((hι_fst_sq (v_k k)).trans (hs_sq k).symm)
  have hw_ex_lt (k : ℕ) :
      s_k k ^ (-2 : ℝ) * ∫ y : E, talentiGradExcessPt p y ((v_k k).1 y) < (p / 2) * Λ'' := by
    rw [Real.rpow_neg (hs_pos k).le, Real.rpow_two]
    exact (inv_mul_lt_iff₀ (sq_pos_of_pos (hs_pos k))).mpr ((hex_lt_lin k).trans_eq (mul_comm _ _))
  have hw_snd_sq (k : ℕ) : ‖talentiJetSnd n p (ιX (w_k k))‖ ^ 2 ≤ (p / 2) * Λ'' / c_fz := by
    have h_scale := (hι_snd_sq (v_k k)).symm.trans
      (clm_smul_norm_sq_eq ((talentiJetSnd n p).comp ιX) (hs_pos k).le (hsw k).symm)
    exact superquadratic_snd_alg (hs_pos k) hc_fz_pos
      (Real.rpow_nonneg (norm_nonneg (v_k k)) p) (h_scale ▸ hv_global k) (hw_ex_lt k)
  let M_s : ℝ := (p / 2) * Λ'' / c_fz; let M_j : ℝ := Real.sqrt (1 + M_s)
  have hMs_nn : 0 ≤ M_s := by dsimp [M_s]; positivity
  have hMj_nn : 0 ≤ M_j := Real.sqrt_nonneg _
  have hJ_bound (k : ℕ) : ‖ιX (w_k k)‖ ≤ M_j := by
    refine le_of_sq_le_sq ?_ hMj_nn; rw [WithLp.prod_norm_sq_eq_of_L2]
    exact (add_le_add (hw_fst_sq k).le (hw_snd_sq k)).trans_eq (Real.sq_sqrt (by linarith)).symm
  clear_value M_s M_j
  obtain ⟨L_mass, hL_mass⟩ := exists_massOrthogonalityCLM hp2 hpn
  have hv_L_zero (k : ℕ) : L_mass (talentiJetFst n p (ιX (v_k k))) = 0 := by
    rw [hL_mass]
    have hc (φ_m : E → ℝ) := integral_congr_ae ((hι_fst_ae (v_k k)).mono fun y hy ↦
      congrArg (fun t ↦ talentiProfile p y ^ (sobolevConjugate n p - 2) * φ_m y * t) hy)
    exact ⟨(hc _).trans (hv_amp k), (hc _).trans (hv_dil k), fun i ↦ (hc _).trans (hv_tr k i)⟩
  have hw_L_zero (k : ℕ) : L_mass (talentiJetFst n p (ιX (w_k k))) = 0 :=
    clm_eq_zero_of_smul (L_mass.comp ((talentiJetFst n p).comp ιX)) (hw_def k) (hv_L_zero k)
  exact false_of_bounded_talentiWeightedJet_seq hp2 hpn hδ_q_lt1 hη_pos hc_fz_pos hΛ''_pos
    hΛ''_lt_dq hMj_nn hFZ ιX hι_fst_ae hι_snd_ae hι_fst_sq hι_snd_sq L_mass hL_mass
    hs_pos hs_lim hsw hw_fst_sq hw_ex_lt hJ_bound hw_L_zero

end OrthogonalityCoercivity

/-! ### 4. Local orthogonal Sobolev deficit and local Figalli–Zhang stability (`2 ≤ p < n`) -/

section MainStability

/-- **Sharp `‖v‖^p` Sobolev deficit lower bound** for small `(n + 2)`-orthogonal perturbations `v`
around `talentiProfileD1p0 n p` (`2 ≤ p < n`). -/
theorem exists_local_orthogonal_sobolev_coercivity_of_two_le {n : ℕ} {p : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ δ > 0, ∃ c > 0,
      ∀ (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      let fv := (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn) v :
        EuclideanSpace ℝ (Fin n) → ℝ)
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) →
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) →
      (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv y = 0) →
      ‖v‖ < δ →
      c * ‖v‖ ^ p ≤
        ‖talentiProfileD1p0 n p + v‖ ^ p -
          sharpSobolevConst n p ^ (-p) *
            ‖D1p0.sobolevEmbeddingL
              (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn)
              (talentiProfileD1p0 n p + v)‖ ^ p := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨hpq, hq2, -⟩ := superquadratic_exp_props hp2 hpn; let q := sobolevConjugate n p
  have hgap_lt := sobolevConjugate_sub_one_lt_talentiSpectralGap hp1 hpn
  let Λ' : ℝ := (q - 1 + talentiSpectralGap n p) / 2
  have hq1_lt : q - 1 < Λ' := by dsimp [Λ']; linarith
  have hΛ'_lt : Λ' < talentiSpectralGap n p := by dsimp [Λ']; linarith
  have hq1_pos : 0 < q - 1 := by linarith
  let ε : ℝ := (Λ' - (q - 1)) / (2 * (q - 1))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hq1_lt) (by positivity)
  have hε_bound : (1 + ε) * (q - 1) ≤ Λ' := by
    linarith [show ε * (q - 1) = (Λ' - (q - 1)) / 2 by dsimp [ε]; field_simp [hq1_pos.ne']]
  obtain ⟨C_rhs, hCrhs_pos, hRHS⟩ := exists_sobolev_rhs_upper_bound_d1p0 hp1 hpn hq2 hε_pos
  obtain ⟨δ₀, hδ₀_pos, c_p, hc_p_pos, hCoerc⟩ :=
    talenti_orthogonality_coercivity_d1p0_of_two_le hp2 hpn hΛ'_lt
  have hqp_pos : 0 < q - p := sub_pos.mpr hpq
  let δ₁ : ℝ := (c_p / (2 * C_rhs)) ^ (1 / (q - p))
  have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, c_p / 2, half_pos hc_p_pos, ?_⟩
  intro v fv hamp hdil htrans hv_lt
  have hamp_q1 : ∫ y : E, talentiProfile p y ^ (q - 1) * fv y = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans hamp
    rw [talentiAmpMode_def, mul_assoc (talentiProfile p y ^ (q - 2)),
      ← mul_assoc (talentiProfile p y ^ (q - 2)),
      ← Real.rpow_add_one (talentiProfile_pos hp1 hpn y).ne']; congr 2; ring
  have hex_id := (integrable_and_integral_talentiGradExcess_d1p0 hp1 hpn v).2
  rw [hamp_q1, mul_zero, sub_zero] at hex_id
  have hlow := hCoerc v hamp hdil htrans (hv_lt.trans_le (min_le_left _ _))
  rw [hex_id] at hlow; have hup := hRHS v hamp
  have hlin_le : (1 + ε) * (p / 2) * (q - 1) * talentiLinMass n p fv ≤
      (p / 2) * Λ' * talentiLinMass n p fv := by
    linarith [mul_le_mul_of_nonneg_right hε_bound
      (mul_nonneg (by positivity : (0 : ℝ) ≤ p / 2) (talentiLinMass_nonneg hp1 hpn fv))]
  have htail_le : C_rhs * ‖v‖ ^ q ≤ (c_p / 2) * ‖v‖ ^ p := by
    have hv_qp : ‖v‖ ^ (q - p) ≤ c_p / (2 * C_rhs) := by
      have h1 := Real.rpow_le_rpow (norm_nonneg v) (hv_lt.trans_le (min_le_right _ _)).le hqp_pos.le
      dsimp only [δ₁] at h1
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hqp_pos.ne', Real.rpow_one] at h1
    have hq_split : ‖v‖ ^ q = ‖v‖ ^ (q - p) * ‖v‖ ^ p := by
      rcases eq_or_ne v 0 with rfl | hv0
      · rw [norm_zero, Real.zero_rpow (hp0.trans hpq).ne', Real.zero_rpow hp0.ne', mul_zero]
      · rw [← Real.rpow_add (norm_pos_iff.mpr hv0)]; congr 1; ring
    have hC_qp : C_rhs * ‖v‖ ^ (q - p) ≤ c_p / 2 := by
      linarith [mul_le_mul_of_nonneg_left hv_qp hCrhs_pos.le,
        show C_rhs * (c_p / (2 * C_rhs)) = c_p / 2 by field_simp [hCrhs_pos.ne']]
    rw [hq_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC_qp (Real.rpow_nonneg (norm_nonneg _) _)
  linarith

private lemma stability_scale_algebra {p c S c_orth nu ne nv nd : ℝ}
    (hc : 0 < c) (hS : 0 < S) (hc_orth : 0 < c_orth) (hnu : 0 ≤ nu) (hne : 0 ≤ ne) (hnv : 0 ≤ nv)
    (hco : c_orth * nv ^ p ≤ (c⁻¹ * nu) ^ p - S ^ (-p) * (c⁻¹ * ne) ^ p) (hnd : nd = c * nv) :
    nd ^ p ≤ (c_orth * S ^ p)⁻¹ * (S ^ p * nu ^ p - ne ^ p) := by
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hSp : 0 < S ^ p := Real.rpow_pos_of_pos hS p
  have h1 := mul_le_mul_of_nonneg_left hco (mul_nonneg hcp.le hSp.le)
  have hL : (c ^ p * S ^ p) * (c_orth * nv ^ p) = (c_orth * S ^ p) * nd ^ p := by
    rw [hnd, Real.mul_rpow hc.le hnv]; ring
  have hR : (c ^ p * S ^ p) * ((c⁻¹ * nu) ^ p - S ^ (-p) * (c⁻¹ * ne) ^ p) =
      S ^ p * nu ^ p - ne ^ p := by
    rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hnu, Real.mul_rpow (inv_nonneg.mpr hc.le) hne,
      Real.inv_rpow hc.le]
    have hc_c : c ^ p * (c ^ p)⁻¹ = 1 := mul_inv_cancel₀ hcp.ne'
    have hS_c : S ^ p * S ^ (-p) = 1 := by rw [← Real.rpow_add hS, add_neg_cancel, Real.rpow_zero]
    calc (c ^ p * S ^ p) * ((c ^ p)⁻¹ * nu ^ p - S ^ (-p) * ((c ^ p)⁻¹ * ne ^ p))
        = S ^ p * nu ^ p * (c ^ p * (c ^ p)⁻¹) -
            ne ^ p * (c ^ p * (c ^ p)⁻¹) * (S ^ p * S ^ (-p)) := by ring
      _ = S ^ p * nu ^ p - ne ^ p := by rw [hc_c, hS_c]; ring
  rw [hL, hR] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_pos hc_orth hSp).le)
  rwa [← mul_assoc, inv_mul_cancel₀ (mul_pos hc_orth hSp).ne', one_mul] at hmul

/-- **Local Figalli–Zhang quantitative gradient stability** (`2 ≤ p < n`):
for all `u ∈ D^{1,p}_0(ℝⁿ)` sufficiently close in `D^{1,p}_0` norm to `talentiProfileD1p0 n p`,
there exist `c > 0`, `lam > 0`, and `y₀ : ℝⁿ` such that
`‖u - talentiBubbleD1p0 n p c lam y₀‖ ^ max 2 p`
`≤ C * (S_{n,p}^p * ‖u‖ ^ p - ‖sobolevEmbeddingL u‖ ^ p)`.
(Since `2 ≤ p`, `max 2 p = p`; writing `max 2 p` matches the `hLocal` hypothesis of
`exists_talenti_gradient_stability_d1p0_of_local` directly.) -/
theorem exists_local_talenti_gradient_stability_of_two_le {n : ℕ} {p : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ δ > 0, ∃ C > 0,
      ∀ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
        ‖u - talentiProfileD1p0 n p‖ < δ →
        ∃ (c lam : ℝ), 0 < c ∧ 0 < lam ∧ ∃ y₀ : EuclideanSpace ℝ (Fin n),
          ‖u - talentiBubbleD1p0 n p c lam y₀‖ ^ max 2 p ≤
            C * (sharpSobolevConst n p ^ p * ‖u‖ ^ p -
              ‖D1p0.sobolevEmbeddingL
                (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_two.trans_le hp2) hpn)
                u‖ ^ p) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨-, hq2, -⟩ := superquadratic_exp_props hp2 hpn
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp1 hpn
  obtain ⟨δ_orth, hδ_orth_pos, c_orth, hc_orth_pos, hOrth⟩ :=
    exists_local_orthogonal_sobolev_coercivity_of_two_le hp2 hpn
  obtain ⟨δ_proj, hδ_proj_pos, hproj⟩ :=
    exists_talenti_orthogonal_projection hp1 hpn hq2 hδ_orth_pos
  let C : ℝ := (c_orth * sharpSobolevConst n p ^ p)⁻¹
  refine ⟨δ_proj, hδ_proj_pos, C, by dsimp [C]; positivity, fun u hu ↦ ?_⟩
  obtain ⟨c, lam, hc_pos, hlam_pos, y₀, _, _, _, hv_lt, hrecon, hnorm_recon, hamp, hdil, htrans⟩ :=
    hproj u hu
  let v := talentiRescaledRemainder p c lam y₀ u
  have hco := hOrth v hamp hdil htrans hv_lt
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  let w_sum := talentiProfileD1p0 n p + v
  have hco' : c_orth * ‖v‖ ^ p ≤
      ‖w_sum‖ ^ p - sharpSobolevConst n p ^ (-p) * ‖D1p0.sobolevEmbeddingL hexp w_sum‖ ^ p := hco
  have hnorm_recon' : ‖u - talentiBubbleD1p0 n p c lam y₀‖ = c * ‖v‖ := hnorm_recon
  have hb_eq : talentiBubbleD1p0 n p c lam y₀ =
      c • D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) (-y₀)
        (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (ENNReal.ofReal p) lam hlam_pos (talentiProfileD1p0 n p)) :=
    (talentiBubbleD1p0_def n p c lam y₀).trans (dite_eq_left hlam_pos)
  have hu_eq : u = c • D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (ENNReal.ofReal p) (-y₀) (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (ENNReal.ofReal p) lam hlam_pos w_sum) := by
    have hlin {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T D : X ≃ₗᵢ[ℝ] X)
        (V₀ v₀ u₀ b₀ : X) (hb : b₀ = c • T (D V₀)) (hr : u₀ - b₀ = c • T (D v₀)) :
        u₀ = c • T (D (V₀ + v₀)) := by
      rw [map_add, map_add, smul_add, ← hb]; exact eq_add_of_sub_eq' hr
    exact hlin _ _ _ _ _ _ hb_eq hrecon
  clear hproj hOrth hamp hdil htrans hco hrecon hnorm_recon hv_lt hb_eq; clear_value v w_sum
  have hnorm_lie {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T D : X ≃ₗᵢ[ℝ] X)
      (w u₀ : X) (heq : u₀ = c • T (D w)) : ‖w‖ = c⁻¹ * ‖u₀‖ := by
    rw [heq, norm_smul, Real.norm_of_nonneg hc_pos.le,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, inv_mul_cancel_left₀ hc_pos.ne']
  have hnorm_Vv : ‖w_sum‖ = c⁻¹ * ‖u‖ := hnorm_lie _ _ w_sum u hu_eq
  have hq_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp1 hpn⟩
  have hemb_Vv : ‖D1p0.sobolevEmbeddingL hexp w_sum‖ = c⁻¹ * ‖D1p0.sobolevEmbeddingL hexp u‖ := by
    let E := EuclideanSpace ℝ (Fin n); let psE := ENNReal.ofReal (sobolevConjugate n p)
    let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
    have hnu_haar : nu.IsAddHaarMeasure := by dsimp [nu]; rw [Measure.restrict_univ]; infer_instance
    have hemb_eq : D1p0.sobolevEmbeddingL hexp u = c • nu.translateLp psE (-y₀)
        (nu.dilateLp psE lam hlam_pos (D1p0.sobolevEmbeddingL hexp w_sum)) := by
      rw [hu_eq, map_smul, D1p0.sobolevEmbeddingL_translate ENNReal.ofReal_ne_top hexp,
        D1p0.sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top hexp hlam_pos]
    exact hnorm_lie (nu.translateLp psE (-y₀)) (nu.dilateLp psE lam hlam_pos) _ _ hemb_eq
  rw [hnorm_Vv, hemb_Vv] at hco'; refine ⟨c, lam, hc_pos, hlam_pos, y₀, ?_⟩; rw [max_eq_right hp2]
  exact stability_scale_algebra hc_pos hS_pos hc_orth_pos
    (norm_nonneg u) (norm_nonneg (D1p0.sobolevEmbeddingL hexp u)) (norm_nonneg v) hco' hnorm_recon'

/-- Concrete `[Nontrivial]` non-vacuity witness at `(n, p) = (3, 2)` (`2 ≤ 2 < 3`):
`5 < talentiSpectralGap 3 2`. -/
theorem superquadratic_local_stability_witness :
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 : ℝ)) := ⟨one_le_ofReal_of_one_lt (by norm_num)⟩
    Nontrivial (D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ (ENNReal.ofReal 2)) ∧
      (5 : ℝ) < talentiSpectralGap 3 2 := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 : ℝ)) := ⟨one_le_ofReal_of_one_lt (by norm_num)⟩
  refine ⟨⟨⟨talentiProfileD1p0 3 2, 0, fun h ↦ ?_⟩⟩, five_lt_talentiSpectralGap_three_two⟩
  have hn := norm_talentiProfileD1p0 (n := 3) (p := 2) (by norm_num) (by norm_num)
  rw [h, norm_zero] at hn
  exact (inv_pos.mpr (sharpSobolevConst_pos (n := 3) (p := 2) (by norm_num) (by norm_num))).ne hn

end MainStability

end TauCeti
