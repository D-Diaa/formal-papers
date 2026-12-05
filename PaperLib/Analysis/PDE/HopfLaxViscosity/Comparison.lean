/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HopfLaxViscosity.Evolution
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Gradient

/-!
# Crandall–Lions Comparison Principle and Uniqueness for Evolutionary Hopf–Lax

Establishes the Crandall–Lions comparison principle, finite-time uniqueness, global Hopf–Lax
identification, and non-smooth Burgers tent witnesses for first-order evolutionary Hamilton–Jacobi
equations $\partial_t u + H(\nabla_x u) = 0$:
1. Crandall–Lions comparison (`le_on_Icc_of_isEvolutiveHJSolutionOn`), uniqueness
   (`eqOn_Icc_of_isEvolutiveHJSolutionOn`), and identification
   (`hopfLaxEvo_eq_of_isEvolutiveHJSolutionOn`).
2. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 1)`
   (`hopfLaxEvo_burgers_viscosity_witness`, `hopfLaxEvo_not_solution_of_mismatch`).

## Main declarations

* `TauCeti.PDE.le_on_Icc_of_isEvolutiveHJSolutionOn`, `eqOn_Icc_of_isEvolutiveHJSolutionOn`,
  `hopfLaxEvo_eq_of_isEvolutiveHJSolutionOn`, `hopfLaxEvo_burgers_viscosity_witness`,
  `hopfLaxEvo_not_solution_of_mismatch`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

/-! ### Section 5: Crandall–Lions Comparison Principle and Uniqueness -/

section ComparisonAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_norm_sq_sub [CompleteSpace E] (x c : E) :
    HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • (x - c))) x := by
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
  intro ε hε; refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
  have hid : ‖y - c‖ ^ 2 - ‖x - c‖ ^ 2 -
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • (x - c))) (y - x) = ‖y - x‖ ^ 2 := by
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    rw [show y - c = (x - c) + (y - x) by abel, norm_add_sq_real]; ring
  rw [hid, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
    Real.norm_of_nonneg (sq_nonneg _)]
  rcases eq_or_ne ‖y - x‖ 0 with h0 | h0
  · simp [h0, hε]
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]; simpa [dist_eq_norm] using hy

private def quadSpaceTime (T a b η μ t₀ : ℝ) (x₀ : E) (t : ℝ) (x : E) : ℝ :=
  a * (t - t₀) ^ 2 + a * ‖x - x₀‖ ^ 2 + b * ‖x‖ ^ 2 + η / (T - t) + μ * t

private lemma contDiffAt_quadSpaceTime {T : ℝ} (a b η μ t₀ t₁ : ℝ) (x₀ x₁ : E)
    (ht₁ : t₁ ≠ T) (c : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ c + quadSpaceTime T a b η μ t₀ x₀ t x)
      (t₁, x₁) := by
  have h1 : ContDiff ℝ ⊤ (fun q : ℝ × E ↦ c + (a * (q.1 - t₀) ^ 2 +
      a * ⟪q.2 - x₀, q.2 - x₀⟫_ℝ + b * ⟪q.2, q.2⟫_ℝ + μ * q.1)) :=
    contDiff_const.add ((((contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow 2)).add
      (contDiff_const.mul ((contDiff_snd.sub contDiff_const).inner ℝ (contDiff_snd.sub
        contDiff_const)))).add (contDiff_const.mul (contDiff_snd.inner ℝ contDiff_snd))).add
      (contDiff_const.mul contDiff_fst))
  refine ((h1.contDiffAt.of_le (by simp)).add ((contDiffAt_const (c := η)).div
    (contDiffAt_const.sub contDiffAt_fst) (sub_ne_zero.mpr ht₁.symm))).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ by
      simp only [Function.uncurry_def, quadSpaceTime, real_inner_self_eq_norm_sq, Pi.div_apply]
      ring)

omit [InnerProductSpace ℝ E] in
private lemma deriv_quadSpaceTime {T : ℝ} (a b η μ t₀ t₁ : ℝ) (x₀ x₁ : E)
    (ht₁ : t₁ ≠ T) (c : ℝ) :
    deriv (fun t ↦ c + quadSpaceTime T a b η μ t₀ x₀ t x₁) t₁ =
      2 * a * (t₁ - t₀) + η / (T - t₁) ^ 2 + μ := by
  have hsub : HasDerivAt (fun t : ℝ ↦ T - t) (-1) t₁ :=
    ((hasDerivAt_id t₁).const_sub T).congr_deriv (by ring)
  have htot := ((((((hasDerivAt_id t₁).sub_const t₀).pow 2).const_mul a).add_const
    (a * ‖x₁ - x₀‖ ^ 2 + b * ‖x₁‖ ^ 2)).add ((hsub.inv (sub_ne_zero.mpr ht₁.symm)).const_mul
      η)).add ((hasDerivAt_id t₁).const_mul μ) |>.const_add c
  have hfn : (fun t ↦ c + quadSpaceTime T a b η μ t₀ x₀ t x₁) = fun x ↦ c + (((fun x ↦
      a * ((fun x ↦ id x - t₀) ^ 2) x + (a * ‖x₁ - x₀‖ ^ 2 + b * ‖x₁‖ ^ 2)) +
      fun y ↦ η * (fun t ↦ T - t)⁻¹ y) + fun y ↦ μ * id y) x := by
    ext t; simp only [Pi.add_apply, Pi.pow_apply, Pi.inv_apply, id_eq, quadSpaceTime]; ring
  rw [hfn, htot.deriv]; simp only [id_eq]; ring

private lemma gradient_quadSpaceTime [CompleteSpace E] {T : ℝ} (a b η μ t₀ t₁ : ℝ)
    (x₀ x₁ : E) (c : ℝ) :
    gradient (fun x ↦ c + quadSpaceTime T a b η μ t₀ x₀ t₁ x) x₁ =
      (2 * a) • (x₁ - x₀) + (2 * b) • x₁ := by
  have h1 : HasFDerivAt (fun x : E ↦ a * ‖x - x₀‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((2 * a) • (x₁ - x₀))) x₁ :=
    ((hasFDerivAt_norm_sq_sub x₁ x₀).const_mul a).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left, smul_eq_mul]; ring)
  have h2 : HasFDerivAt (fun x : E ↦ b * ‖x‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((2 * b) • x₁)) x₁ :=
    (((hasFDerivAt_norm_sq_sub x₁ 0).const_mul b).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp only [sub_zero, smul_apply, InnerProductSpace.toDual_apply_apply,
          real_inner_smul_left, smul_eq_mul]; ring)
  exact (hasGradientAt_iff_hasFDerivAt.mpr ((((((h1.add_const (a * (t₁ - t₀) ^ 2)).add
    h2).add_const (η / (T - t₁) + μ * t₁)).const_add c).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, quadSpaceTime]; ring)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by
      simp only [add_apply, InnerProductSpace.toDual_apply_apply,
        inner_add_left]))).gradient

omit [InnerProductSpace ℝ E] in
private lemma doubling_time_pos {T R δ r : ℝ} {M : NNReal} {f g : ℝ → E → ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hr : 0 < r)
    (hfg0 : ∀ y : E, f 0 y ≤ g 0 y) (hf0 : LipschitzWith M (f 0))
    (hg_unif : ∀ p ∈ Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : E) R,
      ∀ q ∈ Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : E) R,
      dist p q < r → dist (Function.uncurry g p) (Function.uncurry g q) < δ / 8)
    {t s : ℝ} {x y : E} (ht0 : 0 ≤ t) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hy : y ∈ Metric.closedBall (0 : E) R) (hts : |t - s| < r)
    (hMxy : (M : ℝ) * ‖x - y‖ ≤ δ / 8) (hgap : δ / 2 ≤ f t x - g s y) : 0 < t := by
  refine lt_of_le_of_ne ht0 fun ht_eq ↦ ?_; subst ht_eq
  have hs_lt : s < r := by simpa [abs_of_nonneg hs.1] using hts
  have hg_diff : |g s y - g 0 y| < δ / 8 := by
    simpa [Real.dist_eq] using hg_unif (s, y) ⟨hs, hy⟩ (0, y) ⟨⟨le_rfl, hT.le⟩, hy⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
          exact max_lt hs_lt hr)
  have hf_diff : |f 0 x - f 0 y| ≤ (M : ℝ) * ‖x - y‖ := by
    have h1 := hf0.dist_le_mul x y; rwa [Real.dist_eq, dist_eq_norm] at h1
  linarith [hδ, hgap, hMxy, (abs_le.mp hf_diff).2, (abs_lt.mp hg_diff).1, hfg0 y]

private lemma sq_mul_le_of_mul_sq_le {β x K : ℝ} (hβ : 0 ≤ β) (hK : β * x ^ 2 ≤ K) :
    β * x ≤ Real.sqrt (β * K) :=
  (le_total x 0).elim (fun hx ↦ (mul_nonpos_of_nonneg_of_nonpos hβ hx).trans (Real.sqrt_nonneg _))
    fun _ ↦ Real.le_sqrt_of_sq_le ((by ring : (β * x) ^ 2 = β * (β * x ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left hK hβ))

private def doublingObj (T δ α β η : ℝ) (u v : ℝ → E → ℝ) (t s : ℝ) (x y : E) : ℝ :=
  u t x - v s y - (α / 2) * ((t - s) ^ 2 + ‖x - y‖ ^ 2) -
    β * (‖x‖ ^ 2 + ‖y‖ ^ 2) - η / (T - t) - η / (T - s) - (δ / (4 * T)) * t

private lemma exists_doubling_max [FiniteDimensional ℝ E]
    {T K δ α β η : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    {u v : ℝ → E → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (huv_bdd : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E, u t x - v s y ≤ K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ico 0 T) {x₀ : E}
    (hΦ_init : δ / 2 ≤ u t₀ x₀ - v t₀ x₀ - 2 * β * ‖x₀‖ ^ 2 - 2 * η / (T - t₀) -
      (δ / (4 * T)) * t₀) :
    ∃ tm ∈ Set.Ico 0 T, ∃ sm ∈ Set.Ico 0 T,
      ∃ xm ∈ Metric.closedBall (0 : E) (Real.sqrt (K / β)),
      ∃ ym ∈ Metric.closedBall (0 : E) (Real.sqrt (K / β)),
        δ / 2 ≤ doublingObj T δ α β η u v tm sm xm ym ∧
        ∀ t ∈ Set.Ico 0 T, ∀ s ∈ Set.Ico 0 T, ∀ x y : E,
          doublingObj T δ α β η u v t s x y ≤ doublingObj T δ α β η u v tm sm xm ym := by
  have hT : 0 < T := lt_of_le_of_lt ht₀.1 ht₀.2; let Φ := doublingObj T δ α β η u v
  let R_β : ℝ := Real.sqrt (K / β); set T₁ : ℝ := max t₀ (T - η / K)
  have hT₁_lt : T₁ < T := max_lt ht₀.2 (sub_lt_self T (div_pos hη hK))
  let B_β : Set E := Metric.closedBall (0 : E) R_β
  let S_comp : Set ((ℝ × ℝ) × (E × E)) := (Set.Icc 0 T₁ ×ˢ Set.Icc 0 T₁) ×ˢ (B_β ×ˢ B_β)
  have hS_comp : IsCompact S_comp := (isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_closedBall 0 R_β).prod (isCompact_closedBall 0 R_β))
  have hx₀_mem : x₀ ∈ B_β := by
    dsimp only [B_β, R_β]; rw [Metric.mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hβ).mpr ?_)
    have hKu₀ := huv_bdd t₀ ⟨ht₀.1, ht₀.2.le⟩ t₀ ⟨ht₀.1, ht₀.2.le⟩ x₀ x₀
    have hpos1 : 0 < 2 * η / (T - t₀) := div_pos (mul_pos two_pos hη) (sub_pos.mpr ht₀.2)
    have ht₀0 : 0 ≤ t₀ := ht₀.1
    have hpos2 : 0 ≤ (δ / (4 * T)) * t₀ := by positivity
    have hβ0 : 0 ≤ ‖x₀‖ ^ 2 * β := by positivity
    rw [show 2 * β * ‖x₀‖ ^ 2 = ‖x₀‖ ^ 2 * β + ‖x₀‖ ^ 2 * β by ring] at hΦ_init
    linarith [hδ, hΦ_init, hKu₀, hpos1, hpos2, hβ0]
  have hp₀_mem : ((t₀, t₀), (x₀, x₀)) ∈ S_comp :=
    ⟨⟨⟨ht₀.1, le_max_left _ _⟩, ⟨ht₀.1, le_max_left _ _⟩⟩, ⟨hx₀_mem, hx₀_mem⟩⟩
  have hΦ_cont : ContinuousOn (fun p : (ℝ × ℝ) × (E × E) ↦ Φ p.1.1 p.1.2 p.2.1 p.2.2) S_comp := by
    have hft : Continuous (fun p : (ℝ × ℝ) × (E × E) ↦ p.1.1) := continuous_fst.comp continuous_fst
    have hfs : Continuous (fun p : (ℝ × ℝ) × (E × E) ↦ p.1.2) := continuous_snd.comp continuous_fst
    have hfx : Continuous (fun p : (ℝ × ℝ) × (E × E) ↦ p.2.1) := continuous_fst.comp continuous_snd
    have hfy : Continuous (fun p : (ℝ × ℝ) × (E × E) ↦ p.2.2) := continuous_snd.comp continuous_snd
    have hu_c : ContinuousOn (fun p ↦ u p.1.1 p.2.1) S_comp :=
      hu_cont.comp (hft.prodMk hfx).continuousOn fun p hp ↦
        ⟨Set.Icc_subset_Icc_right hT₁_lt.le hp.1.1, trivial⟩
    have hv_c : ContinuousOn (fun p ↦ v p.1.2 p.2.2) S_comp :=
      hv_cont.comp (hfs.prodMk hfy).continuousOn fun p hp ↦
        ⟨Set.Icc_subset_Icc_right hT₁_lt.le hp.1.2, trivial⟩
    have hpoly : Continuous (fun p : (ℝ × ℝ) × (E × E) ↦ (α / 2) *
        ((p.1.1 - p.1.2) ^ 2 + ‖p.2.1 - p.2.2‖ ^ 2) + β * (‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) +
        (δ / (4 * T)) * p.1.1) :=
      ((continuous_const.mul (((hft.sub hfs).pow 2).add ((hfx.sub hfy).norm.pow 2))).add
        (continuous_const.mul ((hfx.norm.pow 2).add (hfy.norm.pow 2)))).add
        (continuous_const.mul hft)
    refine ((((hu_c.sub hv_c).sub hpoly.continuousOn).sub ((continuousOn_const (c := η)).div
      (continuousOn_const.sub hft.continuousOn) fun p hp ↦
        (sub_pos.mpr (hp.1.1.2.trans_lt hT₁_lt)).ne')).sub ((continuousOn_const (c := η)).div
      (continuousOn_const.sub hfs.continuousOn) fun p hp ↦
        (sub_pos.mpr (hp.1.2.2.trans_lt hT₁_lt)).ne')).congr fun p _ ↦ by
      simp only [Pi.sub_apply, Pi.div_apply, Φ, doublingObj]; ring
  obtain ⟨p_max, hp_mem, hp_max⟩ := hS_comp.exists_isMaxOn ⟨((t₀, t₀), (x₀, x₀)), hp₀_mem⟩ hΦ_cont
  have hp_ge : δ / 2 ≤ Φ p_max.1.1 p_max.1.2 p_max.2.1 p_max.2.2 :=
    (hΦ_init.trans_eq (by
      dsimp only [Φ, doublingObj]; rw [sub_self, sub_self, norm_zero]; ring)).trans
      (hp_max hp₀_mem)
  refine ⟨p_max.1.1, ⟨hp_mem.1.1.1, hp_mem.1.1.2.trans_lt hT₁_lt⟩,
    p_max.1.2, ⟨hp_mem.1.2.1, hp_mem.1.2.2.trans_lt hT₁_lt⟩,
    p_max.2.1, hp_mem.2.1, p_max.2.2, hp_mem.2.2, hp_ge, fun t ht s hs x y ↦ ?_⟩
  by_cases hmem : ((t, s), (x, y)) ∈ S_comp
  · exact hp_max hmem
  · have hKu_ts := huv_bdd t ⟨ht.1, ht.2.le⟩ s ⟨hs.1, hs.2.le⟩ x y
    have hα_nn : 0 ≤ (α / 2) * ((t - s) ^ 2 + ‖x - y‖ ^ 2) := by positivity
    have hβx_nn : 0 ≤ β * ‖x‖ ^ 2 := by positivity
    have hβy_nn : 0 ≤ β * ‖y‖ ^ 2 := by positivity
    have hηt_pos : 0 < η / (T - t) := div_pos hη (sub_pos.mpr ht.2)
    have hηs_pos : 0 < η / (T - s) := div_pos hη (sub_pos.mpr hs.2)
    have ht0 : 0 ≤ t := ht.1
    have hδt_nn : 0 ≤ (δ / (4 * T)) * t := by positivity
    have hη_bound : ∀ {τ : ℝ}, τ < T → T₁ < τ → K < η / (T - τ) := fun {τ} hτ1 hτ2 ↦ by
      have hsub : T - τ < η / K := by linarith [le_max_right t₀ (T - η / K)]
      exact (lt_div_iff₀ (sub_pos.mpr hτ1)).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hsub)
    have hβ_bound : ∀ (z : E), ¬‖z‖ ≤ R_β → K < β * ‖z‖ ^ 2 := fun z hz ↦ by
      have hlt : Real.sqrt (K / β) < ‖z‖ := not_le.mp hz; rw [mul_comm]
      exact (div_lt_iff₀ hβ).mp ((Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) hlt)).mp hlt)
    simp only [S_comp, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hmem
    rcases hmem with ((ht1 | ht2) | (hs1 | hs2)) | (hx | hy)
    · exact absurd ht.1 (not_le.mpr ht1)
    · have hη_gt := hη_bound ht.2 ht2; dsimp only [Φ, doublingObj] at *
      linarith [hδ, hKu_ts, hα_nn, hβx_nn, hβy_nn, hη_gt, hηs_pos, hδt_nn]
    · exact absurd hs.1 (not_le.mpr hs1)
    · have hη_gt := hη_bound hs.2 hs2; dsimp only [Φ, doublingObj] at *
      linarith [hδ, hKu_ts, hα_nn, hβx_nn, hβy_nn, hηt_pos, hη_gt, hδt_nn]
    · have hβ_gt := hβ_bound x (by rwa [Metric.mem_closedBall, dist_zero_right] at hx)
      dsimp only [Φ, doublingObj] at *
      linarith [hδ, hKu_ts, hα_nn, hβ_gt, hβy_nn, hηt_pos, hηs_pos, hδt_nn]
    · have hβ_gt := hβ_bound y (by rwa [Metric.mem_closedBall, dist_zero_right] at hy)
      dsimp only [Φ, doublingObj] at *
      linarith [hδ, hKu_ts, hα_nn, hβx_nn, hβ_gt, hηt_pos, hηs_pos, hδt_nn]

private lemma doubling_contradiction [CompleteSpace E]
    {H : E → ℝ} {T K δ rH r_min α β η : ℝ} {M : NNReal} {u v : ℝ → E → ℝ}
    (hT : 0 < T) (hK_pos : 0 < K) (hδ : 0 < δ) (hrH_pos : 0 < rH) (hr_min : 0 < r_min)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hβK : β * K ≤ 1 / 4) (hβ3 : β ≤ rH ^ 2 / (32 * K))
    (hα1 : 2 * K / r_min ^ 2 + 1 ≤ α) (hα2 : 128 * ((M : ℝ) ^ 2 + 1) * K / δ ^ 2 + 1 ≤ α)
    (hrH : ∀ x ∈ Metric.closedBall (0 : E) (2 * (M : ℝ) + 5),
      ∀ y ∈ Metric.closedBall (0 : E) (2 * (M : ℝ) + 5),
      dist x y < rH → dist (H x) (H y) < δ / (4 * T))
    (huv_bdd : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E, u t x - v s y ≤ K)
    (hu_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith M (u t))
    (hv_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith M (v t))
    (hu_sub : IsEvolutiveHJSubsolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ u)
    (hv_sup : IsEvolutiveHJSupersolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ v)
    (hinit : ∀ x : E, u 0 x ≤ v 0 x)
    {ru rv : ℝ} (hru_pos : 0 < ru) (hrv_pos : 0 < rv) (hr_min_eq : r_min = min ru rv)
    (hru : ∀ p ∈ Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : E) (Real.sqrt (K / β)),
      ∀ q ∈ Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : E) (Real.sqrt (K / β)),
      dist p q < ru → dist (Function.uncurry u p) (Function.uncurry u q) < δ / 8)
    (hrv : ∀ p ∈ Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : E) (Real.sqrt (K / β)),
      ∀ q ∈ Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : E) (Real.sqrt (K / β)),
      dist p q < rv → dist (Function.uncurry v p) (Function.uncurry v q) < δ / 8)
    {tm sm : ℝ} {xm ym : E} (htm_mem : tm ∈ Set.Ico 0 T) (hsm_mem : sm ∈ Set.Ico 0 T)
    (hxm_mem : xm ∈ Metric.closedBall (0 : E) (Real.sqrt (K / β)))
    (hym_mem : ym ∈ Metric.closedBall (0 : E) (Real.sqrt (K / β)))
    (hΦ_max_pos : δ / 2 ≤ doublingObj T δ α β η u v tm sm xm ym)
    (hΦ_glob : ∀ t ∈ Set.Ico 0 T, ∀ s ∈ Set.Ico 0 T, ∀ x y : E,
      doublingObj T δ α β η u v t s x y ≤ doublingObj T δ α β η u v tm sm xm ym) : False := by
  have hKu_max := huv_bdd tm ⟨htm_mem.1, htm_mem.2.le⟩ sm ⟨hsm_mem.1, hsm_mem.2.le⟩ xm ym
  have hα_nn : 0 ≤ (α / 2) * ((tm - sm) ^ 2 + ‖xm - ym‖ ^ 2) := by positivity
  have hβ_nn : 0 ≤ β * (‖xm‖ ^ 2 + ‖ym‖ ^ 2) := by positivity
  have htm0 : 0 ≤ tm := htm_mem.1
  have hηt := div_pos hη (sub_pos.mpr htm_mem.2); have hηs := div_pos hη (sub_pos.mpr hsm_mem.2)
  have hδt : 0 ≤ (δ / (4 * T)) * tm := by positivity
  dsimp only [doublingObj] at hΦ_max_pos
  have hdiff_sq : (tm - sm) ^ 2 + ‖xm - ym‖ ^ 2 ≤ 2 * K / α :=
    (le_div_iff₀' hα).mpr (by linarith [hδ, hKu_max, hβ_nn, hηt, hηs, hδt, hΦ_max_pos])
  have hts_dist : |tm - sm| < r_min := by
    have hlt : 2 * K / α < r_min ^ 2 :=
      (div_lt_iff₀ hα).mpr ((div_lt_iff₀' (sq_pos_of_pos hr_min)).mp (by linarith only [hα1]))
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' hr_min]
    linarith only [hdiff_sq, hlt, sq_nonneg ‖xm - ym‖]
  have hxy_dist : ‖xm - ym‖ ≤ Real.sqrt (2 * K / α) :=
    Real.le_sqrt_of_sq_le (by linarith only [hdiff_sq, sq_nonneg (tm - sm)])
  have hMxy : (M : ℝ) * ‖xm - ym‖ ≤ δ / 8 := by
    have hsq : (M : ℝ) ^ 2 * (2 * K / α) ≤ (δ / 8) ^ 2 := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp (by linarith only [hα2] :
        128 * ((M : ℝ) ^ 2 + 1) * K / δ ^ 2 ≤ α)
      have h2 : (M : ℝ) ^ 2 * (2 * K) ≤ (δ / 8) ^ 2 * α := by
        nlinarith [sq_nonneg (M : ℝ), hK_pos.le]
      rw [mul_div_assoc', div_le_iff₀ hα]; linarith only [h2]
    exact (mul_le_mul_of_nonneg_left hxy_dist M.coe_nonneg).trans
      ((by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq M.coe_nonneg] :
          (M : ℝ) * Real.sqrt (2 * K / α) = Real.sqrt ((M : ℝ) ^ 2 * (2 * K / α))).trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))))
  have huv_max_gap : δ / 2 ≤ u tm xm - v sm ym := by
    linarith only [hα_nn, hβ_nn, hηt, hηs, hδt, hΦ_max_pos]
  have htm_pos : 0 < tm := doubling_time_pos hT hδ hrv_pos hinit (hu_lip 0 ⟨le_rfl, hT.le⟩)
    hrv htm_mem.1 ⟨hsm_mem.1, hsm_mem.2.le⟩ hym_mem
    (hts_dist.trans_le (hr_min_eq ▸ min_le_right ru rv)) hMxy huv_max_gap
  have hsm_pos : 0 < sm := doubling_time_pos hT hδ hru_pos (f := fun s y ↦ -v s y)
    (g := fun t x ↦ -u t x) (fun x ↦ neg_le_neg (hinit x)) (hv_lip 0 ⟨le_rfl, hT.le⟩).neg
    (fun p hp q hq hpq ↦ by
      have hru' := hru q hq p hp (dist_comm p q ▸ hpq)
      simp only [Function.uncurry, Real.dist_eq, neg_sub_neg] at hru' ⊢; exact hru')
    hsm_mem.1 ⟨htm_mem.1, htm_mem.2.le⟩ hxm_mem (abs_sub_comm tm sm ▸ hts_dist.trans_le
      (hr_min_eq ▸ min_le_left ru rv)) (by rw [norm_sub_rev]; exact hMxy)
      (by linarith only [huv_max_gap])
  let c₁ : ℝ := u tm xm - quadSpaceTime T (α / 2) β η (δ / (4 * T)) sm ym tm xm
  let φ₁ : ℝ → E → ℝ := fun t x ↦ c₁ + quadSpaceTime T (α / 2) β η (δ / (4 * T)) sm ym t x
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  have hφ₁_touch : TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ u φ₁ tm xm :=
    touchesEvoFromAboveOn_iff.mpr ⟨⟨htm_pos, htm_mem.2⟩, trivial, by simp [φ₁, c₁], by
      rw [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨⟨htm_pos, htm_mem.2⟩, trivial⟩)]
      exact Filter.eventually_of_mem (hopen.mem_nhds ⟨⟨htm_pos, htm_mem.2⟩, trivial⟩) fun q hq ↦ by
        have hmax := hΦ_glob q.1 ⟨hq.1.1.le, hq.1.2⟩ sm hsm_mem q.2 ym
        simp only [doublingObj, φ₁, c₁, quadSpaceTime] at hmax ⊢; linarith only [hmax]⟩
  have hsub_ineq := (isEvolutiveHJSubsolutionOn_iff.mp hu_sub) tm xm φ₁
    (contDiffAt_quadSpaceTime (α / 2) β η (δ / (4 * T)) sm tm ym xm htm_mem.2.ne c₁) hφ₁_touch
  rw [deriv_quadSpaceTime (α / 2) β η (δ / (4 * T)) sm tm ym xm htm_mem.2.ne c₁,
    gradient_quadSpaceTime (α / 2) β η (δ / (4 * T)) sm tm ym xm c₁] at hsub_ineq
  let c₂ : ℝ := v sm ym - quadSpaceTime T (-(α / 2)) (-β) (-η) 0 tm xm sm ym
  let φ₂ : ℝ → E → ℝ := fun s y ↦ c₂ + quadSpaceTime T (-(α / 2)) (-β) (-η) 0 tm xm s y
  have hφ₂_touch : TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ v φ₂ sm ym :=
    touchesEvoFromBelowOn_iff.mpr ⟨⟨hsm_pos, hsm_mem.2⟩, trivial, by simp [φ₂, c₂], by
      rw [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨⟨hsm_pos, hsm_mem.2⟩, trivial⟩)]
      exact Filter.eventually_of_mem (hopen.mem_nhds ⟨⟨hsm_pos, hsm_mem.2⟩, trivial⟩) fun q hq ↦ by
        have hmax := hΦ_glob tm htm_mem q.1 ⟨hq.1.1.le, hq.1.2⟩ xm q.2
        simp only [doublingObj, φ₂, c₂, quadSpaceTime, neg_div] at hmax ⊢
        rw [sub_sq_comm tm q.1, norm_sub_rev xm q.2, sub_sq_comm tm sm, norm_sub_rev xm ym] at hmax
        linarith only [hmax]⟩
  have hsup_ineq := (isEvolutiveHJSupersolutionOn_iff.mp hv_sup) sm ym φ₂
    (contDiffAt_quadSpaceTime (-(α / 2)) (-β) (-η) 0 tm sm xm ym hsm_mem.2.ne c₂) hφ₂_touch
  rw [deriv_quadSpaceTime (-(α / 2)) (-β) (-η) 0 tm sm xm ym hsm_mem.2.ne c₂,
    gradient_quadSpaceTime (-(α / 2)) (-β) (-η) 0 tm sm xm ym c₂] at hsup_ineq
  have hβ_xy_sq : β * (‖xm‖ ^ 2 + ‖ym‖ ^ 2) ≤ K := by
    linarith [hδ, hKu_max, hα_nn, hηt, hηs, hδt, hΦ_max_pos]
  have hβx_bound : β * ‖xm‖ ≤ Real.sqrt (β * K) :=
    sq_mul_le_of_mul_sq_le hβ.le (by linarith only [hβ_xy_sq, show 0 ≤ β * ‖ym‖ ^ 2 by positivity])
  have hβy_bound : β * ‖ym‖ ≤ Real.sqrt (β * K) :=
    sq_mul_le_of_mul_sq_le hβ.le (by linarith only [hβ_xy_sq, show 0 ≤ β * ‖xm‖ ^ 2 by positivity])
  have hsqrt_half : Real.sqrt (β * K) ≤ 1 / 2 := (Real.sqrt_le_sqrt hβK).trans_eq
    (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  let p_α : E := α • (xm - ym)
  have hp_norm : ‖p_α‖ ≤ 2 * (M : ℝ) + 4 := by
    have hmax_y := hΦ_glob tm htm_mem sm hsm_mem ym ym
    have hlip_xy : u tm xm - u tm ym ≤ (M : ℝ) * ‖xm - ym‖ := (le_abs_self _).trans
      (by simpa [Real.dist_eq, dist_eq_norm] using
        (hu_lip tm ⟨htm_mem.1, htm_mem.2.le⟩).dist_le_mul xm ym)
    have hnorm_diff : ‖ym‖ ^ 2 - ‖xm‖ ^ 2 ≤ (‖xm‖ + ‖ym‖) * ‖xm - ym‖ :=
      ((sq_sub_sq ‖ym‖ ‖xm‖).trans_le (mul_le_mul_of_nonneg_left (norm_sub_norm_le ym xm)
        (by positivity))).trans_eq (by rw [norm_sub_rev, add_comm])
    have hα_xy : (α / 2) * ‖xm - ym‖ ^ 2 ≤ ((M : ℝ) + β * (‖xm‖ + ‖ym‖)) * ‖xm - ym‖ := by
      dsimp only [doublingObj] at hmax_y
      rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hmax_y
      nlinarith only [show (α / 2) * ‖xm - ym‖ ^ 2 ≤ (u tm xm - u tm ym) +
        β * (‖ym‖ ^ 2 - ‖xm‖ ^ 2) by linarith only [hmax_y], hlip_xy, hnorm_diff, hβ.le]
    have hα_lin : α * ‖xm - ym‖ ≤ 2 * (M : ℝ) + 2 * (β * ‖xm‖ + β * ‖ym‖) :=
      (norm_nonneg (xm - ym)).eq_or_lt'.elim (fun hz ↦ by rw [hz, mul_zero]; positivity)
        fun hpos ↦ by
          have h1 := le_of_mul_le_mul_right (by nlinarith only [hα_xy] :
            ((α / 2) * ‖xm - ym‖) * ‖xm - ym‖ ≤ ((M : ℝ) + β * (‖xm‖ + ‖ym‖)) * ‖xm - ym‖) hpos
          linarith only [h1]
    rw [norm_smul, Real.norm_of_nonneg hα.le]
    linarith only [hα_lin, hβx_bound, hβy_bound, hsqrt_half]
  let q₁ : E := p_α + (2 * β) • xm; let q₂ : E := p_α - (2 * β) • ym
  have hq₁_eq : (2 * (α / 2)) • (xm - ym) + (2 * β) • xm = q₁ := by
    simp only [q₁, p_α, show (2 : ℝ) * (α / 2) = α by ring]
  have hq₂_eq : (2 * -(α / 2)) • (ym - xm) + (2 * -β) • ym = q₂ := by
    simp only [q₂, p_α, show (2 : ℝ) * -(α / 2) = -α by ring,
      show (2 : ℝ) * -β = -(2 * β) by ring, neg_smul, ← neg_sub xm ym, smul_neg,
      neg_neg, ← sub_eq_add_neg]
  have hq_mem : ∀ z : E, β * ‖z‖ ≤ Real.sqrt (β * K) →
      p_α + (2 * β) • z ∈ Metric.closedBall (0 : E) (2 * (M : ℝ) + 5) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz1 : ‖(2 * β) • z‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]; linarith only [hz, hsqrt_half]
    exact (norm_add_le p_α ((2 * β) • z)).trans (by linarith only [hp_norm, hz1])
  have hq₁_mem := hq_mem xm hβx_bound
  have hq₂_mem : q₂ ∈ Metric.closedBall (0 : E) (2 * (M : ℝ) + 5) := by
    simpa only [q₂, smul_neg, ← sub_eq_add_neg, norm_neg] using
      hq_mem (-ym) (by simpa using hβy_bound)
  have hq₁₂_dist : dist q₁ q₂ < rH := by
    rw [dist_eq_norm, show q₁ - q₂ = (2 * β) • xm + (2 * β) • ym by simp only [q₁, q₂]; abel]
    have h1 : ‖(2 * β) • xm + (2 * β) • ym‖ ≤ 4 * Real.sqrt (β * K) := by
      have hx : ‖(2 * β) • xm‖ = 2 * (β * ‖xm‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
      have hy : ‖(2 * β) • ym‖ = 2 * (β * ‖ym‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
      linarith only [norm_add_le ((2 * β) • xm) ((2 * β) • ym), hx, hy, hβx_bound, hβy_bound]
    have hsq : 16 * (β * K) < rH ^ 2 := ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hβ3 hK_pos.le) (by norm_num)).trans_eq
      (by field_simp [hK_pos.ne']; ring)).trans_lt (half_lt_self (sq_pos_of_pos hrH_pos))
    have h2 : 4 * Real.sqrt (β * K) < rH := by
      rw [show 4 * Real.sqrt (β * K) = Real.sqrt (16 * (β * K)) by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 4),
          Real.sqrt_sq (by norm_num)]]
      exact (Real.sqrt_lt_sqrt (by positivity) hsq).trans_eq (Real.sqrt_sq hrH_pos.le)
    linarith only [h1, h2]
  have hH_diff : |H q₁ - H q₂| < δ / (4 * T) := by
    simpa [Real.dist_eq] using hrH q₁ hq₁_mem q₂ hq₂_mem hq₁₂_dist
  have hη_t_pos := div_pos hη (sq_pos_of_pos (sub_pos.mpr htm_mem.2))
  have hη_s_pos := div_pos hη (sq_pos_of_pos (sub_pos.mpr hsm_mem.2))
  rw [hq₁_eq] at hsub_ineq; rw [hq₂_eq, neg_div] at hsup_ineq
  linarith only [show α * (tm - sm) + η / (T - tm) ^ 2 + δ / (4 * T) + H q₁ ≤ 0 by
      linarith only [hsub_ineq],
    show 0 ≤ α * (tm - sm) - η / (T - sm) ^ 2 + H q₂ by linarith only [hsup_ineq],
    hη_t_pos, hη_s_pos, (abs_lt.mp hH_diff).1]

private lemma le_on_Ico_of_isEvolutiveHJSolutionOn [FiniteDimensional ℝ E]
    {H : E → ℝ} (hHc : Continuous H) {T : ℝ} (hT : 0 < T) {u v : ℝ → E → ℝ} {M : NNReal}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bdd : Bornology.IsBounded (Function.uncurry u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_bdd : Bornology.IsBounded (Function.uncurry v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith M (u t))
    (hv_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith M (v t))
    (hu_sub : IsEvolutiveHJSubsolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ u)
    (hv_sup : IsEvolutiveHJSupersolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ v)
    (hinit : ∀ x : E, u 0 x ≤ v 0 x) : ∀ t ∈ Set.Ico 0 T, ∀ x : E, u t x ≤ v t x := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨t₀, ⟨ht₀_nonneg, ht₀_lt⟩, x₀, hgt⟩
  set δ : ℝ := u t₀ x₀ - v t₀ x₀; have hδ : 0 < δ := sub_pos.mpr hgt
  obtain ⟨Ku, hKu⟩ := hu_bdd.exists_norm_le; obtain ⟨Kv, hKv⟩ := hv_bdd.exists_norm_le
  set K : ℝ := max Ku 0 + max Kv 0 + 1; have hK_pos : 0 < K := by positivity
  have huv_bdd : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E, u t x - v s y ≤ K :=
    fun t ht s hs x y ↦ by
      have h1 : |u t x| ≤ Ku := by simpa using hKu (u t x) ⟨(t, x), ⟨ht, trivial⟩, rfl⟩
      have h2 : |v s y| ≤ Kv := by simpa using hKv (v s y) ⟨(s, y), ⟨hs, trivial⟩, rfl⟩
      linarith only [h1, h2, (abs_le.mp h1).2, (abs_le.mp h2).1, le_max_left Ku 0, le_max_left Kv 0]
  set η : ℝ := δ * (T - t₀) / 16
  have hη : 0 < η := div_pos (mul_pos hδ (sub_pos.mpr ht₀_lt)) (by norm_num)
  have hucH : UniformContinuousOn H (Metric.closedBall (0 : E) (2 * (M : ℝ) + 5)) :=
    (isCompact_closedBall (0 : E) (2 * (M : ℝ) + 5)).uniformContinuousOn_of_continuous
      hHc.continuousOn
  obtain ⟨rH, hrH_pos, hrH⟩ :=
    Metric.uniformContinuousOn_iff.mp hucH (δ / (4 * T)) (div_pos hδ (mul_pos (by norm_num) hT))
  set β : ℝ := min (min (δ / (16 * (‖x₀‖ ^ 2 + 1))) (1 / (4 * K))) (min (rH ^ 2 / (32 * K)) 1)
  have hβ : 0 < β := lt_min (lt_min (div_pos hδ (by positivity))
    (div_pos one_pos (mul_pos (by norm_num) hK_pos)))
    (lt_min (div_pos (sq_pos_of_pos hrH_pos) (mul_pos (by norm_num) hK_pos)) one_pos)
  have hβK : β * K ≤ 1 / 4 := (mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (min_le_right _ _)) hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
  have hβ3 : β ≤ rH ^ 2 / (32 * K) := (min_le_right _ _).trans (min_le_left _ _)
  have hK_comp_uv :
      IsCompact (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : E) (Real.sqrt (K / β))) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : E) (Real.sqrt (K / β)))
  have hucU : UniformContinuousOn (Function.uncurry u)
      (Set.Icc 0 T ×ˢ Metric.closedBall (0 : E) (Real.sqrt (K / β))) :=
    hK_comp_uv.uniformContinuousOn_of_continuous
      (hu_cont.mono (Set.prod_mono Subset.rfl (Set.subset_univ _)))
  have hucV : UniformContinuousOn (Function.uncurry v)
      (Set.Icc 0 T ×ˢ Metric.closedBall (0 : E) (Real.sqrt (K / β))) :=
    hK_comp_uv.uniformContinuousOn_of_continuous
      (hv_cont.mono (Set.prod_mono Subset.rfl (Set.subset_univ _)))
  obtain ⟨ru, hru_pos, hru⟩ := Metric.uniformContinuousOn_iff.mp hucU (δ / 8) (by positivity)
  obtain ⟨rv, hrv_pos, hrv⟩ := Metric.uniformContinuousOn_iff.mp hucV (δ / 8) (by positivity)
  set r_min : ℝ := min ru rv; have hr_min : 0 < r_min := lt_min hru_pos hrv_pos
  set α : ℝ := max (2 * K / r_min ^ 2 + 1) (128 * ((M : ℝ) ^ 2 + 1) * K / δ ^ 2 + 1)
  have hα : 0 < α := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hΦ_init : δ / 2 ≤ u t₀ x₀ - v t₀ x₀ - 2 * β * ‖x₀‖ ^ 2 - 2 * η / (T - t₀) -
      (δ / (4 * T)) * t₀ := by
    have h1 : (δ / (4 * T)) * t₀ ≤ δ / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hδ, ht₀_lt]
    have h2 : 2 * η / (T - t₀) = δ / 8 := by
      have hne : T - t₀ ≠ 0 := (sub_pos.mpr ht₀_lt).ne'; dsimp only [η]; field_simp; ring
    have h3 : 2 * β * ‖x₀‖ ^ 2 ≤ δ / 8 := by
      have hpos : 0 < ‖x₀‖ ^ 2 + 1 := by positivity
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
        (min_le_left _ _)) two_pos.le) (sq_nonneg ‖x₀‖)).trans (mul_le_mul_of_nonneg_left
        (by linarith only : ‖x₀‖ ^ 2 ≤ ‖x₀‖ ^ 2 + 1) (by positivity))).trans_eq
        (by field_simp [hpos.ne']; ring)
    linarith only [h1, h2, h3, show u t₀ x₀ - v t₀ x₀ = δ from rfl]
  obtain ⟨tm, htm_mem, sm, hsm_mem, xm, hxm_mem, ym, hym_mem, hΦ_max_pos, hΦ_glob⟩ :=
    exists_doubling_max hK_pos hδ hα hβ hη hu_cont hv_cont huv_bdd ⟨ht₀_nonneg, ht₀_lt⟩ hΦ_init
  exact doubling_contradiction hT hK_pos hδ hrH_pos hr_min hα hβ hη hβK hβ3
    (le_max_left _ _) (le_max_right _ _) hrH huv_bdd hu_lip hv_lip hu_sub hv_sup hinit
    hru_pos hrv_pos rfl hru hrv htm_mem hsm_mem hxm_mem hym_mem hΦ_max_pos hΦ_glob

/-- **Crandall–Lions comparison principle**: on a finite-dimensional real inner product space, for
any continuous Hamiltonian `H : E → ℝ` and `T > 0`, if `u, v : ℝ → E → ℝ` are continuous and
bounded on `[0, T] × E`, spatially `M`-Lipschitz on `[0, T]`, satisfy `IsEvolutiveHJSubsolutionOn`
and `IsEvolutiveHJSupersolutionOn` on `(0, T) × E` respectively, and `u 0 x ≤ v 0 x` for all `x`,
then `u t x ≤ v t x` for all `t ∈ [0, T]` and `x : E`. -/
theorem le_on_Icc_of_isEvolutiveHJSolutionOn [FiniteDimensional ℝ E]
    {H : E → ℝ} (hHc : Continuous H) {T : ℝ} (hT : 0 < T) {u v : ℝ → E → ℝ} {M : NNReal}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bdd : Bornology.IsBounded (Function.uncurry u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_bdd : Bornology.IsBounded (Function.uncurry v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith M (u t))
    (hv_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith M (v t))
    (hu_sub : IsEvolutiveHJSubsolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ u)
    (hv_sup : IsEvolutiveHJSupersolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ v)
    (hinit : ∀ x : E, u 0 x ≤ v 0 x) : ∀ t ∈ Set.Icc 0 T, ∀ x : E, u t x ≤ v t x := by
  have hIco := le_on_Ico_of_isEvolutiveHJSolutionOn hHc hT hu_cont hv_cont hu_bdd hv_bdd
    hu_lip hv_lip hu_sub hv_sup hinit
  intro t ht x; rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · let seq : ℕ → ℝ × E := fun n ↦ (t - t / ((n : ℝ) + 2), x)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc (0 : ℝ) t ×ˢ (Set.univ : Set E) := fun n ↦ by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      exact ⟨⟨by linarith [div_le_div_of_nonneg_left hT.le (by norm_num) hn, half_le_self hT.le],
        by linarith [div_pos hT hpos]⟩, trivial⟩
    have hseq_within : Tendsto seq atTop (𝓝[Set.Icc (0 : ℝ) t ×ˢ (Set.univ : Set E)] (t, x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
        simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))).prodMk_nhds
          (tendsto_const_nhds (x := x))) (Eventually.of_forall hseq_mem)
    exact le_of_tendsto_of_tendsto
      ((hu_cont (t, x) ⟨⟨hT.le, le_rfl⟩, trivial⟩).tendsto.comp hseq_within)
      ((hv_cont (t, x) ⟨⟨hT.le, le_rfl⟩, trivial⟩).tendsto.comp hseq_within)
      (Eventually.of_forall fun n ↦
        hIco (seq n).1 ⟨(hseq_mem n).1.1, sub_lt_self t (div_pos hT (by positivity))⟩ x)
  · exact hIco t ⟨ht.1, ht_lt⟩ x

/-- **Crandall–Lions uniqueness on `[0, T] × E`**: two continuous, bounded, spatially Lipschitz
evolutionary Hamilton–Jacobi viscosity solutions on `(0, T) × E` that agree at `t = 0` coincide on
all of `[0, T] × E`. -/
theorem eqOn_Icc_of_isEvolutiveHJSolutionOn [FiniteDimensional ℝ E]
    {H : E → ℝ} (hHc : Continuous H) {T : ℝ} (hT : 0 < T) {u v : ℝ → E → ℝ} {M : NNReal}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_bdd : Bornology.IsBounded (Function.uncurry u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_bdd : Bornology.IsBounded (Function.uncurry v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith M (u t))
    (hv_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith M (v t))
    (hu_sol : IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ u)
    (hv_sol : IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ v)
    (hinit : ∀ x : E, u 0 x = v 0 x) :
    Set.EqOn (Function.uncurry u) (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ) := by
  rw [isEvolutiveHJSolutionOn_iff] at hu_sol hv_sol
  exact fun q hq ↦ le_antisymm
    (le_on_Icc_of_isEvolutiveHJSolutionOn hHc hT hu_cont hv_cont hu_bdd hv_bdd hu_lip hv_lip
      hu_sol.1 hv_sol.2 (fun x ↦ (hinit x).le) q.1 hq.1 q.2)
    (le_on_Icc_of_isEvolutiveHJSolutionOn hHc hT hv_cont hu_cont hv_bdd hu_bdd hv_lip hu_lip
      hv_sol.1 hu_sol.2 (fun x ↦ (hinit x).ge) q.1 hq.1 q.2)

/-- **Global uniqueness and Hopf–Lax identification**: for a continuous, convex, superlinear
Hamiltonian `H : E → ℝ` on a finite-dimensional real inner product space, any continuous,
locally-in-time bounded, spatially Lipschitz evolutionary Hamilton–Jacobi viscosity solution `u` on
`(0, ∞) × E` with bounded Lipschitz initial datum `G` coincides with `hopfLaxEvo L G` for all
`t ≥ 0` and `x : E`. -/
theorem hopfLaxEvo_eq_of_isEvolutiveHJSolutionOn [FiniteDimensional ℝ E]
    {H : E → ℝ} (hHc : Continuous H) (hH_conv : ConvexOn ℝ Set.univ H)
    (hH_sup : Tendsto (fun p : E ↦ H p / ‖p‖) (cocompact E) atTop)
    {G : E → ℝ} {M M_u : NNReal} (hG_lip : LipschitzWith M G)
    (hG_bdd : Bornology.IsBounded (Set.range G)) {u : ℝ → E → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ))
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (Function.uncurry u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_lip : ∀ t ≥ 0, LipschitzWith M_u (u t))
    (hu_sol : IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioi 0) Set.univ u)
    (hu_init : ∀ x : E, u 0 x = G x) : ∀ t ≥ 0, ∀ x : E, u t x = hopfLaxEvo
      (fun w : E ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) w).toReal)
      G t x := by
  let L : E → ℝ := fun w ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) w).toReal
  let w_hl : ℝ → E → ℝ := hopfLaxEvo L G
  have hLc := continuous_fenchelConjugate_toReal hHc hH_sup
  have hL_conv := convexOn_fenchelConjugate_toReal hHc hH_sup
  have hL_sup := superlinear_fenchelConjugate_toReal hHc hH_sup
  have hL_bdd := bddBelow_fenchelConjugate_toReal hHc hH_sup
  obtain ⟨KG, hKG⟩ := hG_bdd.exists_norm_le
  obtain ⟨C₀, hC₀_nonneg, htime⟩ := abs_hopfLax_sub_le hLc hL_sup M
  intro t ht x; set T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have hIcc_sub : Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set E) ⊆ Set.Ici 0 ×ˢ Set.univ :=
    Set.prod_mono Set.Icc_subset_Ici_self Subset.rfl
  have hw_bdd : Bornology.IsBounded (Function.uncurry w_hl '' (Set.Icc 0 T ×ˢ Set.univ)) := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨C₀ * T + max KG 0, fun r ⟨⟨s, y⟩, ⟨hs, _⟩, hr⟩ ↦ ?_⟩
    subst hr; have hs1 := htime hG_lip hs.1 y; have hsT := mul_le_mul_of_nonneg_left hs.2 hC₀_nonneg
    have hs2 : |G y| ≤ KG := by simpa using hKG (G y) (Set.mem_range_self y)
    have hs1' : |hopfLaxEvo L G s y - G y| ≤ C₀ * s := hs1
    have hsT' : C₀ * s ≤ C₀ * T := hsT
    have htri := abs_add_le (hopfLaxEvo L G s y - G y) (G y)
    rw [sub_add_cancel] at htri
    change |hopfLaxEvo L G s y| ≤ C₀ * T + max KG 0
    linarith [hs1', hsT', hs2, htri, le_max_left KG 0]
  exact eqOn_Icc_of_isEvolutiveHJSolutionOn (M := max M M_u) hHc hT (hu_cont.mono hIcc_sub)
    ((continuousOn_hopfLaxEvo hG_lip hLc hL_conv hL_sup).mono hIcc_sub) (hu_bdd T hT) hw_bdd
    (fun s hs ↦ (hu_lip s hs.1).weaken (le_max_right M M_u))
    (fun s hs ↦ (lipschitzWith_hopfLaxEvo hG_lip hL_bdd hs.1).weaken (le_max_left M M_u))
    (hu_sol.mono (isOpen_Ioo.prod isOpen_univ) Set.Ioo_subset_Ioi_self Subset.rfl)
    ((isEvolutiveHJSolutionOn_hopfLaxEvo hHc hH_conv hH_sup hG_lip).mono (isOpen_Ioo.prod
      isOpen_univ) Set.Ioo_subset_Ioi_self Subset.rfl) (fun y ↦ by simp [hu_init y])
    (x := (t, x)) ⟨⟨ht, le_max_left t 1⟩, trivial⟩

end ComparisonAndUniqueness

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

private def e0 : E1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)

private lemma e0_norm : ‖e0‖ = 1 := by
  nlinarith [norm_nonneg e0, show ‖e0‖ ^ 2 = 1 by simp [e0, EuclideanSpace.norm_sq_eq]]

private lemma e0_inner_self : ⟪e0, e0⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, e0_norm]; norm_num

private lemma fenchelConjugate_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : E) :
    (TauCeti.fenchelConjugate (innerₗ E)
      (fun p : E ↦ (((1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal)) w).toReal = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  have hident : ∀ p : E, ⟪p, w⟫_ℝ - (1 / 2 : ℝ) * ‖p‖ ^ 2 =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * ‖w - p‖ ^ 2 :=
    fun p ↦ by rw [norm_sub_sq_real w p, real_inner_comm w p]; ring
  have hle : TauCeti.fenchelConjugate (innerₗ E)
      (fun p : E ↦ (((1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal)) w ≤
      (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal) := TauCeti.fenchelConjugate_le (innerₗ E) fun p ↦ by
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, hident p]
    linarith [show 0 ≤ (1 / 2 : ℝ) * ‖w - p‖ ^ 2 by positivity]
  have hge : (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal) ≤ TauCeti.fenchelConjugate (innerₗ E)
      (fun p : E ↦ (((1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal)) w := by
    have h := TauCeti.sub_le_fenchelConjugate (innerₗ E)
      (fun p : E ↦ (((1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal)) w w
    rw [innerₗ_apply_apply, ← EReal.coe_sub, hident w, sub_self, norm_zero] at h; simpa using h
  rw [le_antisymm hle hge, EReal.toReal_coe]

private lemma half_norm_sq_convex : ConvexOn ℝ Set.univ (fun p : E1 ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hsq : (1 / 2 : ℝ) * ‖a • p + b • q‖ ^ 2 ≤ (1 / 2 : ℝ) * (a * ‖p‖ + b * ‖q‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (a • p) (b • q)).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) 2
    linarith
  have h1 : a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 = (a + b) * (a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2) := by
    rw [hab, one_mul]
  have h2 : (a + b) * (a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2) - (a * ‖p‖ + b * ‖q‖) ^ 2 =
      a * b * (‖p‖ - ‖q‖) ^ 2 := by ring
  have h3 : 0 ≤ a * b * (‖p‖ - ‖q‖) ^ 2 := by positivity
  linarith

private lemma half_norm_sq_superlinear :
    Tendsto (fun p : E1 ↦ ((1 / 2 : ℝ) * ‖p‖ ^ 2) / ‖p‖) (cocompact E1) atTop := by
  refine (tendsto_norm_cocompact_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with p hp
  field_simp [(lt_of_lt_of_le zero_lt_one hp).ne']

private lemma tent_lipschitzWith : LipschitzWith 1 (fun x : E1 ↦ max (1 - |⟪e0, x⟫_ℝ|) 0) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  exact ((abs_max_sub_max_le_abs _ _ _).trans_eq (by ring_nf)).trans
    ((abs_abs_sub_abs_le_abs_sub _ _).trans ((by rw [inner_sub_right] :
      |⟪e0, y⟫_ℝ - ⟪e0, x⟫_ℝ| = |⟪e0, y - x⟫_ℝ|).trans_le
      ((abs_real_inner_le_norm e0 (y - x)).trans_eq (by rw [e0_norm, one_mul, norm_sub_rev]))))

private lemma hopfLax_tent_quarter_eq (r : ℝ) (hr : |r| < 1 / 4) :
    TauCeti.hopfLax (fun w : E1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (fun y : E1 ↦ max (1 - |⟪e0, y⟫_ℝ|) 0) (1 / 4) (r • e0) = 7 / 8 - |r| := by
  let L : E1 → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  let G : E1 → ℝ := fun y ↦ max (1 - |⟪e0, y⟫_ℝ|) 0
  refine le_antisymm ?_ (TauCeti.le_hopfLax fun y ↦ ?_)
  · let s : ℝ := if 0 ≤ r then r + 1 / 4 else r - 1 / 4
    refine (TauCeti.hopfLax_le (L := L) (φ := G)
      ⟨0, Set.forall_mem_range.2 fun _ ↦ le_max_right _ _⟩
      ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (r • e0) (s • e0)).trans_eq ?_
    have hnorm_sq : ‖(1 / 4 : ℝ)⁻¹ • (r • e0 - s • e0)‖ ^ 2 = 16 * (r - s) ^ 2 := by
      rw [← sub_smul, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, e0_norm]; ring
    dsimp only [G, L]; rw [real_inner_smul_right, e0_inner_self, mul_one, hnorm_sq]
    rcases abs_lt.mp hr with ⟨hr_lo, hr_hi⟩; rcases le_or_gt 0 r with hr0 | hr_neg
    · have hs : s = r + 1 / 4 := ite_eq_left_iff.mpr fun h ↦ absurd hr0 h
      rw [hs, abs_of_nonneg hr0, abs_of_nonneg (by linarith),
        max_eq_left (by linarith : 0 ≤ 1 - (r + 1 / 4))]; ring
    · have hs : s = r - 1 / 4 := ite_eq_right_iff.mpr fun h ↦ absurd h hr_neg.not_ge
      rw [hs, abs_of_neg hr_neg, abs_of_neg (by linarith),
        max_eq_left (by linarith : 0 ≤ 1 - -(r - 1 / 4))]; ring
  · set s : ℝ := ⟪e0, y⟫_ℝ
    have hproj : |r - s| ≤ ‖r • e0 - y‖ := by
      simpa [inner_sub_right, real_inner_smul_right, e0_inner_self, e0_norm] using
        abs_real_inner_le_norm e0 (r • e0 - y)
    have hpen : 2 * (r - s) ^ 2 ≤ (1 / 4 : ℝ) * L ((1 / 4 : ℝ)⁻¹ • (r • e0 - y)) := by
      dsimp only [L]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ)⁻¹),
        mul_pow]; linarith [sq_le_sq.mpr (hproj.trans_eq (abs_of_nonneg (norm_nonneg _)).symm)]
    have hG_ge : 1 - |s| ≤ G y := by dsimp only [G]; exact le_max_left _ _
    change 7 / 8 - |r| ≤ G y + (1 / 4 : ℝ) * L ((1 / 4 : ℝ)⁻¹ • (r • e0 - y))
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0] at hG_ge; have hp1 : 0 ≤ 2 * (s - (r + 1 / 4)) ^ 2 := by positivity
      linarith [le_abs_self r,
        show 1 - s + 2 * (r - s) ^ 2 = 7 / 8 - r + 2 * (s - (r + 1 / 4)) ^ 2 by ring]
    · rw [abs_of_neg hs0] at hG_ge; have hp1 : 0 ≤ 2 * (s - (r - 1 / 4)) ^ 2 := by positivity
      linarith [neg_le_abs r,
        show 1 + s + 2 * (r - s) ^ 2 = 7 / 8 + r + 2 * (s - (r - 1 / 4)) ^ 2 by ring]

private lemma not_differentiableAt_of_tent_slice {f : E1 → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hev : ∀ r ∈ Set.Ioo (-δ) δ, f (r • e0) = c - |r|) : ¬ DifferentiableAt ℝ f 0 := by
  intro hdiff
  have hg0 : HasDerivAt (fun r : ℝ ↦ r • e0) e0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0
  have hf0 : DifferentiableAt ℝ f ((0 : ℝ) • e0) := by simpa using hdiff
  have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    rw [show (abs : ℝ → ℝ) = fun r : ℝ ↦ c - (c - |r|) from funext fun r ↦ by ring]
    exact (differentiableAt_const c).sub
      ((hf0.comp (0 : ℝ) hg0.differentiableAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
          fun r hr ↦ (hev r hr).symm))
  have h1 := (((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).congr
    (fun x (hx : 0 ≤ x) ↦ abs_of_nonneg hx) abs_zero).derivWithin (uniqueDiffWithinAt_Ici 0)
  have h2 := (((hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt).congr (fun x (hx : x ≤ 0) ↦
    abs_of_nonpos hx) (abs_zero.trans neg_zero.symm)).derivWithin (uniqueDiffWithinAt_Iic 0)
  linarith [h1.symm.trans (habs_diff.derivWithin (uniqueDiffWithinAt_Ici 0)),
    h2.symm.trans (habs_diff.derivWithin (uniqueDiffWithinAt_Iic 0))]

private lemma isEvolutiveHJSolutionOn_halfNorm {φ : E1 → ℝ} {M : NNReal} (hφ : LipschitzWith M φ) :
    IsEvolutiveHJSolutionOn (fun _ (p : E1) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (Set.Ioi 0) Set.univ
      (hopfLaxEvo (fun w : E1 ↦ (TauCeti.fenchelConjugate (innerₗ E1)
        (fun p ↦ (((1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal)) w).toReal) φ) :=
  isEvolutiveHJSolutionOn_hopfLaxEvo (by fun_prop) half_norm_sq_convex
    half_norm_sq_superlinear hφ

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`**: for the quadratic Hamiltonian
`H p = (1 / 2) * ‖p‖ ^ 2` and the non-smooth piecewise-affine tent initial datum
`G x = max (1 - |⟪e₀, x⟫|) 0`, `hopfLaxEvo L G` is an evolutionary Hamilton–Jacobi viscosity
solution on `(0, ∞) × E₁` that fails to be classically differentiable both at `(0, 0)` and at the
interior shock point `(1 / 4, 0)`. -/
theorem hopfLaxEvo_burgers_viscosity_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
    let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun p ↦ (H p : EReal)) w).toReal
    let G : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max (1 - |⟪e₀, x⟫_ℝ|) 0
    IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioi 0) Set.univ (hopfLaxEvo L G) ∧
      ¬ DifferentiableAt ℝ G 0 ∧ ¬ DifferentiableAt ℝ (hopfLaxEvo L G (1 / 4)) 0 := by
  refine ⟨isEvolutiveHJSolutionOn_halfNorm tent_lipschitzWith, ?_, ?_⟩
  · refine not_differentiableAt_of_tent_slice (c := 1) (δ := 1) zero_lt_one fun r hr ↦ ?_
    change max (1 - |⟪e0, r • e0⟫_ℝ|) 0 = 1 - |r|
    rw [real_inner_smul_right, e0_inner_self, mul_one,
      max_eq_left (by linarith [abs_le.mpr ⟨hr.1.le, hr.2.le⟩])]
  · refine not_differentiableAt_of_tent_slice (c := 7 / 8) (δ := 1 / 4) (by norm_num) fun r hr ↦ ?_
    change hopfLaxEvo _ _ (1 / 4) (r • e0) = _
    rw [hopfLaxEvo_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      show (fun w : E1 ↦ (TauCeti.fenchelConjugate (innerₗ E1)
        (fun p ↦ (((1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal)) w).toReal) =
        fun w : E1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 from funext fenchelConjugate_half_norm_sq]
    exact hopfLax_tent_quarter_eq r (abs_lt.mpr hr)

/-- **Sharpness witness under mismatched initial data**: for the quadratic Hamiltonian
`H p = (1 / 2) * ‖p‖ ^ 2` on `EuclideanSpace ℝ (Fin 1)`, two Hopf–Lax viscosity solutions with
different initial data `G` and `0` both solve the evolutionary Hamilton–Jacobi equation on
`(0, ∞) × E₁` yet remain distinct at interior time `t = 1 / 4`. -/
theorem hopfLaxEvo_not_solution_of_mismatch :
    let e₀ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
    let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun p ↦ (H p : EReal)) w).toReal
    let G : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max (1 - |⟪e₀, x⟫_ℝ|) 0
    let G₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioi 0) Set.univ (hopfLaxEvo L G) ∧
      IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioi 0) Set.univ (hopfLaxEvo L G₀) ∧
      hopfLaxEvo L G (1 / 4) 0 ≠ hopfLaxEvo L G₀ (1 / 4) 0 ∧
      ¬ Set.EqOn (Function.uncurry (hopfLaxEvo L G)) (Function.uncurry (hopfLaxEvo L G₀))
        (Set.Icc 0 1 ×ˢ Set.univ) := by
  intro e₀ H L G G₀
  have hL_eq : L = fun w : E1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 := funext fenchelConjugate_half_norm_sq
  have hne : hopfLaxEvo L G (1 / 4) 0 ≠ hopfLaxEvo L G₀ (1 / 4) 0 := by
    have hval₁ : hopfLaxEvo L G (1 / 4) 0 = 7 / 8 := by
      rw [hopfLaxEvo_of_pos (by norm_num : (0 : ℝ) < 1 / 4), hL_eq]
      have hq := hopfLax_tent_quarter_eq 0 (by norm_num); rwa [zero_smul, abs_zero, sub_zero] at hq
    have hval₂ : hopfLaxEvo L G₀ (1 / 4) 0 = 0 := by
      rw [hopfLaxEvo_of_pos (by norm_num : (0 : ℝ) < 1 / 4), hL_eq, TauCeti.hopfLax_def]
      dsimp only [G₀]
      have hbdd0 : BddBelow (Set.range fun y : E1 ↦
          (0 : ℝ) + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ‖(1 / 4 : ℝ)⁻¹ • (0 - y)‖ ^ 2)) :=
        ⟨0, Set.forall_mem_range.2 fun y ↦ by positivity⟩
      exact le_antisymm (by simpa using ciInf_le hbdd0 0) (le_ciInf fun y ↦ by positivity)
    rw [hval₁, hval₂]; norm_num
  exact ⟨isEvolutiveHJSolutionOn_halfNorm tent_lipschitzWith,
    isEvolutiveHJSolutionOn_halfNorm (LipschitzWith.const 0), hne,
    fun h ↦ hne (h (x := (1 / 4, 0)) ⟨⟨by norm_num, by norm_num⟩, trivial⟩)⟩

end Witnesses

end TauCeti.PDE
