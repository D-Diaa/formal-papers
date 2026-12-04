module

public import PaperLib.Analysis.RotationalWaterWaves.StripHolder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Unit-Strip $C^2$ Regularity Assembly and Arzelà–Ascoli Translate Compactness

This module establishes two regularity and compactness primitives on the closed unit strip
$\overline{S} = \mathbb{R} \times [0, 1]$:

- Assembly of $C^1(\overline{S})$ and $C^2(\overline{S})$ regularity from continuous horizontal
  and vertical partial derivatives on the closed strip;
- Arzelà–Ascoli compactness for horizontal translates of any $u \in C^{2,\gamma}(\overline{S})$,
  producing a subsequence converging in $C^{2,\gamma'}(K)$ on every compact $K \subseteq
  \overline{S}$ and every $\gamma' \in (0, \gamma)$ to a limit $u_{\lim} \in
  C^{2,\gamma}(\overline{S})$.

## Main declarations

- `WaterWave.contDiffOn_one_of_partials_closedUnitStrip`,
  `WaterWave.contDiffOn_two_of_partials_closedUnitStrip`: $C^1$ and $C^2$ assembly on
  $\overline{S}$ from continuous partial derivatives.
- `WaterWave.exists_stripTranslateLimit_subseq`: Arzelà–Ascoli compactness for horizontal
  translates in $C^{2,\gamma}(\overline{S})$.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### $C^1(\overline{S})$ and $C^2(\overline{S})$ assembly from partial derivatives -/

section StripRegularityAssembly

private lemma hasFDerivWithinAt_of_partials_closedUnitStrip {u uq up : ℝ → ℝ → ℝ}
    (huq_cont : ContinuousOn (Function.uncurry uq) closedUnitStrip)
    (hup_cont : ContinuousOn (Function.uncurry up) closedUnitStrip)
    (huq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ u q' p) (uq q p) q)
    (hup : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ u q p') (up q p) (Icc (0 : ℝ) 1) p)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ closedUnitStrip) :
    HasFDerivWithinAt (Function.uncurry u)
      (uq z₀.1 z₀.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        up z₀.1 z₀.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      closedUnitStrip z₀ := by
  rcases z₀ with ⟨q₀, p₀⟩
  have hp₀ : p₀ ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz₀
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨δ₁, hδ₁, hq_ball⟩ := Metric.continuousWithinAt_iff.mp (huq_cont (q₀, p₀) hz₀) (c / 2) hc2
  obtain ⟨δ₂, hδ₂, hp_ball⟩ := Metric.continuousWithinAt_iff.mp (hup_cont (q₀, p₀) hz₀) (c / 2) hc2
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hnhds : Metric.ball (q₀, p₀) δ ∩ closedUnitStrip ∈ 𝓝[closedUnitStrip] (q₀, p₀) :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)) self_mem_nhdsWithin
  refine Filter.mem_of_superset hnhds fun z hz ↦ ?_
  rcases hz with ⟨hz_ball, hz_strip⟩
  rcases z with ⟨q, p⟩
  have hp : p ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz_strip
  have hdist_lt : dist (q, p) (q₀, p₀) < δ := Metric.mem_ball.mp hz_ball
  have hq_le_norm : |q - q₀| ≤ ‖(q, p) - (q₀, p₀)‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have hp_le_norm : |p - p₀| ≤ ‖(q, p) - (q₀, p₀)‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  let Iq : Set ℝ := Icc (min q₀ q) (max q₀ q)
  have hterm1 : |u q p - u q₀ p - uq q₀ p₀ * (q - q₀)| ≤ (c / 2) * |q - q₀| := by
    let g₁ : ℝ → ℝ := fun q' ↦ u q' p - uq q₀ p₀ * q'
    have hg₁_d : ∀ q' ∈ Iq, HasDerivWithinAt g₁ (uq q' p - uq q₀ p₀) Iq q' := fun q' _ ↦
      ((huq q' p hp).sub (((hasDerivAt_id q').const_mul (uq q₀ p₀)).congr_deriv
        (by ring))).hasDerivWithinAt
    have hg₁_bd : ∀ q' ∈ Iq, ‖uq q' p - uq q₀ p₀‖ ≤ c / 2 := by
      intro q' hq'
      have hdist_q' : dist (q', p) (q₀, p₀) < δ₁ := by
        have h1 : |q' - q₀| ≤ |q - q₀| := by
          dsimp only [Iq] at hq'
          rcases le_total q₀ q with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hq'
            rw [abs_of_nonneg (by linarith [hq'.1]), abs_of_nonneg (by linarith)]
            linarith [hq'.2]
          · rw [min_eq_right hle, max_eq_left hle] at hq'
            rw [abs_of_nonpos (by linarith [hq'.2]), abs_of_nonpos (by linarith)]
            linarith [hq'.1]
        have h2 : dist (q', p) (q₀, p₀) ≤ dist (q, p) (q₀, p₀) := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_le_max h1 le_rfl
        exact h2.trans_lt (hdist_lt.trans_le (min_le_left _ _))
      have hbd := hq_ball (x := (q', p)) ⟨mem_univ q', hp⟩ hdist_q'
      simpa [Real.norm_eq_abs, Real.dist_eq] using hbd.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg₁_d hg₁_bd
      (convex_Icc _ _) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have hdiff : g₁ q - g₁ q₀ = u q p - u q₀ p - uq q₀ p₀ * (q - q₀) := by dsimp [g₁]; ring
    simpa [Real.norm_eq_abs, hdiff] using hmvt
  let Ip : Set ℝ := Icc (min p₀ p) (max p₀ p)
  have hIp_sub : Ip ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (le_min hp₀.1 hp.1) (max_le hp₀.2 hp.2)
  have hterm2 : |u q₀ p - u q₀ p₀ - up q₀ p₀ * (p - p₀)| ≤ (c / 2) * |p - p₀| := by
    let g₂ : ℝ → ℝ := fun p' ↦ u q₀ p' - up q₀ p₀ * p'
    have hg₂_d : ∀ p' ∈ Ip, HasDerivWithinAt g₂ (up q₀ p' - up q₀ p₀) Ip p' := fun p' hp' ↦
      ((hup q₀ p' (hIp_sub hp')).mono hIp_sub).sub
        (((hasDerivAt_id p').const_mul (up q₀ p₀)).congr_deriv (by ring)).hasDerivWithinAt
    have hg₂_bd : ∀ p' ∈ Ip, ‖up q₀ p' - up q₀ p₀‖ ≤ c / 2 := by
      intro p' hp'
      have hdist_p' : dist (q₀, p') (q₀, p₀) < δ₂ := by
        have h1 : |p' - p₀| ≤ |p - p₀| := by
          dsimp only [Ip] at hp'
          rcases le_total p₀ p with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hp'
            rw [abs_of_nonneg (by linarith [hp'.1]), abs_of_nonneg (by linarith)]
            linarith [hp'.2]
          · rw [min_eq_right hle, max_eq_left hle] at hp'
            rw [abs_of_nonpos (by linarith [hp'.2]), abs_of_nonpos (by linarith)]
            linarith [hp'.1]
        have h2 : dist (q₀, p') (q₀, p₀) ≤ dist (q, p) (q₀, p₀) := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
            sub_self, abs_zero]
          exact max_le ((abs_nonneg _).trans (le_max_left _ _)) (h1.trans (le_max_right _ _))
        exact h2.trans_lt (hdist_lt.trans_le (min_le_right _ _))
      have hbd := hp_ball (x := (q₀, p')) ⟨mem_univ q₀, hIp_sub hp'⟩ hdist_p'
      simpa [Real.norm_eq_abs, Real.dist_eq] using hbd.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg₂_d hg₂_bd
      (convex_Icc _ _) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have hdiff : g₂ p - g₂ p₀ = u q₀ p - u q₀ p₀ - up q₀ p₀ * (p - p₀) := by dsimp [g₂]; ring
    simpa [Real.norm_eq_abs, hdiff] using hmvt
  have hsplit : u q p - u q₀ p₀ - (uq q₀ p₀ * (q - q₀) + up q₀ p₀ * (p - p₀)) =
      (u q p - u q₀ p - uq q₀ p₀ * (q - q₀)) + (u q₀ p - u q₀ p₀ - up q₀ p₀ * (p - p₀)) := by
    ring
  change |u q p - u q₀ p₀ - (uq q₀ p₀ * (q - q₀) + up q₀ p₀ * (p - p₀))| ≤
    c * ‖(q, p) - (q₀, p₀)‖
  rw [hsplit]
  calc |u q p - u q₀ p - uq q₀ p₀ * (q - q₀) + (u q₀ p - u q₀ p₀ - up q₀ p₀ * (p - p₀))|
      ≤ |u q p - u q₀ p - uq q₀ p₀ * (q - q₀)| + |u q₀ p - u q₀ p₀ - up q₀ p₀ * (p - p₀)| :=
        abs_add_le _ _
    _ ≤ (c / 2) * |q - q₀| + (c / 2) * |p - p₀| := add_le_add hterm1 hterm2
    _ ≤ (c / 2) * ‖(q, p) - (q₀, p₀)‖ + (c / 2) * ‖(q, p) - (q₀, p₀)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hq_le_norm hc2.le)
          (mul_le_mul_of_nonneg_left hp_le_norm hc2.le)
    _ = c * ‖(q, p) - (q₀, p₀)‖ := by ring

/-- Assemble $C^1(\overline{S})$ regularity on the closed unit strip from continuous horizontal
and vertical partial derivatives. -/
theorem contDiffOn_one_of_partials_closedUnitStrip {u uq up : ℝ → ℝ → ℝ}
    (huq_cont : ContinuousOn (Function.uncurry uq) closedUnitStrip)
    (hup_cont : ContinuousOn (Function.uncurry up) closedUnitStrip)
    (huq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ u q' p) (uq q p) q)
    (hup : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ u q p') (up q p) (Icc (0 : ℝ) 1) p) :
    ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip := by
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun z ↦
    uq z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + up z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfd : ∀ z ∈ closedUnitStrip,
      HasFDerivWithinAt (Function.uncurry u) (L z) closedUnitStrip z := fun z hz ↦
    hasFDerivWithinAt_of_partials_closedUnitStrip huq_cont hup_cont huq hup hz
  have hEq : EqOn (fderivWithin ℝ (Function.uncurry u) closedUnitStrip) L closedUnitStrip :=
    fun z hz ↦ (hfd z hz).fderivWithin (uniqueDiffOn_closedUnitStrip z hz)
  have hL_cont : ContinuousOn L closedUnitStrip :=
    (huq_cont.smul continuousOn_const).add (hup_cont.smul continuousOn_const)
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from by norm_num,
    contDiffOn_succ_iff_fderivWithin uniqueDiffOn_closedUnitStrip]
  refine ⟨fun z hz ↦ (hfd z hz).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact hL_cont.congr hEq

/-- Assemble $C^2(\overline{S})$ regularity on the closed unit strip from continuous first and
second partial derivatives. -/
theorem contDiffOn_two_of_partials_closedUnitStrip {u uq up uqq uqp upp : ℝ → ℝ → ℝ}
    (huq_cont : ContinuousOn (Function.uncurry uq) closedUnitStrip)
    (hup_cont : ContinuousOn (Function.uncurry up) closedUnitStrip)
    (huqq_cont : ContinuousOn (Function.uncurry uqq) closedUnitStrip)
    (huqp_cont : ContinuousOn (Function.uncurry uqp) closedUnitStrip)
    (hupp_cont : ContinuousOn (Function.uncurry upp) closedUnitStrip)
    (huq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ u q' p) (uq q p) q)
    (hup : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ u q p') (up q p) (Icc (0 : ℝ) 1) p)
    (huqq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ uq q' p) (uqq q p) q)
    (huqp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ uq q p') (uqp q p) (Icc (0 : ℝ) 1) p)
    (hupq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ up q' p) (uqp q p) q)
    (hupp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ up q p') (upp q p) (Icc (0 : ℝ) 1) p) :
    ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip := by
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun z ↦
    uq z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + up z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfd : ∀ z ∈ closedUnitStrip,
      HasFDerivWithinAt (Function.uncurry u) (L z) closedUnitStrip z := fun z hz ↦
    hasFDerivWithinAt_of_partials_closedUnitStrip huq_cont hup_cont huq hup hz
  have hEq : EqOn (fderivWithin ℝ (Function.uncurry u) closedUnitStrip) L closedUnitStrip :=
    fun z hz ↦ (hfd z hz).fderivWithin (uniqueDiffOn_closedUnitStrip z hz)
  have huq_cd1 : ContDiffOn ℝ 1 (Function.uncurry uq) closedUnitStrip :=
    contDiffOn_one_of_partials_closedUnitStrip huqq_cont huqp_cont huqq huqp
  have hup_cd1 : ContDiffOn ℝ 1 (Function.uncurry up) closedUnitStrip :=
    contDiffOn_one_of_partials_closedUnitStrip huqp_cont hupp_cont hupq hupp
  have hL_cd1 : ContDiffOn ℝ 1 L closedUnitStrip :=
    (huq_cd1.smul contDiffOn_const).add (hup_cd1.smul contDiffOn_const)
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from by norm_num,
    contDiffOn_succ_iff_fderivWithin uniqueDiffOn_closedUnitStrip]
  exact ⟨fun z hz ↦ (hfd z hz).differentiableWithinAt, fun h ↦ by simp at h, hL_cd1.congr hEq⟩

end StripRegularityAssembly

/-! ### Arzelà–Ascoli compactness of horizontal translates in $C^{2,\gamma}(\overline{S})$ -/

section TranslateCompactness

private def clamp01 (p : ℝ) : ℝ := max 0 (min 1 p)

private lemma clamp01_mem_Icc (p : ℝ) : clamp01 p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_self {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : clamp01 p = p := by
  rw [clamp01, min_eq_right hp.2, max_eq_right hp.1]

private lemma abs_clamp01_sub_le (p₁ p₂ : ℝ) : |clamp01 p₁ - clamp01 p₂| ≤ |p₁ - p₂| := by
  have h1 : |max (0 : ℝ) (min 1 p₁) - max (0 : ℝ) (min 1 p₂)| ≤ |min 1 p₁ - min 1 p₂| := by
    rw [max_comm 0 (min 1 p₁), max_comm 0 (min 1 p₂)]
    exact abs_max_sub_max_le_abs (min 1 p₁) (min 1 p₂) 0
  have h2 : |min (1 : ℝ) p₁ - min (1 : ℝ) p₂| ≤ |p₁ - p₂| := by
    have habs := abs_le.mp (le_refl |p₁ - p₂|)
    simp only [min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  exact h1.trans h2

private lemma strip_lipschitz_of_partials_le {f fq fp : ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hfq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ f q' p) (fq q p) q)
    (hfp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ f q p') (fp q p) (Icc (0 : ℝ) 1) p)
    (hbq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |fq q p| ≤ B)
    (hbp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |fp q p| ≤ B)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ closedUnitStrip) (hz₂ : z₂ ∈ closedUnitStrip) :
    |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ (2 * B) * dist z₁ z₂ := by
  rcases z₁ with ⟨q₁, p₁⟩; rcases z₂ with ⟨q₂, p₂⟩
  have hp₁ : p₁ ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz₁
  have hp₂ : p₂ ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz₂
  have h1 : |f q₁ p₁ - f q₂ p₁| ≤ B * |q₁ - q₂| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun q ↦ f q p₁) (f' := fun q ↦ fq q p₁) (s := univ)
      (fun q _ ↦ (hfq q p₁ hp₁).hasDerivWithinAt)
      (fun q _ ↦ by simpa [Real.norm_eq_abs] using hbq q p₁ hp₁)
      convex_univ (mem_univ q₂) (mem_univ q₁)
    simpa [Real.norm_eq_abs] using hmvt
  have h2 : |f q₂ p₁ - f q₂ p₂| ≤ B * |p₁ - p₂| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun p ↦ f q₂ p) (f' := fun p ↦ fp q₂ p) (s := Icc (0 : ℝ) 1)
      (fun p hp ↦ hfp q₂ p hp)
      (fun p hp ↦ by simpa [Real.norm_eq_abs] using hbp q₂ p hp)
      (convex_Icc 0 1) hp₂ hp₁
    simpa [Real.norm_eq_abs] using hmvt
  have hdq : |q₁ - q₂| ≤ dist (q₁, p₁) (q₂, p₂) := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hdp : |p₁ - p₂| ≤ dist (q₁, p₁) (q₂, p₂) := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have htri : |f q₁ p₁ - f q₂ p₂| ≤ |f q₁ p₁ - f q₂ p₁| + |f q₂ p₁ - f q₂ p₂| := by
    simpa [sub_add_sub_cancel] using abs_add_le (f q₁ p₁ - f q₂ p₁) (f q₂ p₁ - f q₂ p₂)
  nlinarith [mul_le_mul_of_nonneg_left hdq hB, mul_le_mul_of_nonneg_left hdp hB]

private lemma hasDerivWithinAt_of_tendstoUniformlyOn_Icc {a b : ℝ} (_hab : a ≤ b)
    {fn fn' : ℕ → ℝ → ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (fn n) (fn' n t) (Icc a b) t)
    (hc_n : ∀ n, ContinuousOn (fn' n) (Icc a b))
    (hc_lim : ContinuousOn f' (Icc a b))
    (hf_pt : ∀ t ∈ Icc a b, Tendsto (fun n ↦ fn n t) atTop (𝓝 (f t)))
    (hf'_unif : TendstoUniformlyOn fn' f' atTop (Icc a b))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) :
    HasDerivWithinAt f (f' x₀) (Icc a b) x₀ := by
  have hint_eq : ∀ x ∈ Icc a b, f x - f x₀ = ∫ t in x₀..x, f' t := by
    intro x hx
    have hftc : ∀ n, fn n x - fn n x₀ = ∫ t in x₀..x, fn' n t := by
      intro n
      rcases le_total x₀ x with hle | hle
      · have hsub : Icc x₀ x ⊆ Icc a b := Icc_subset_Icc hx₀.1 hx.2
        exact (integral_eq_sub_of_hasDerivWithinAt_Icc hle
          (fun t ht ↦ (hd n t (hsub ht)).mono hsub) ((hc_n n).mono hsub)).symm
      · have hsub : Icc x x₀ ⊆ Icc a b := Icc_subset_Icc hx.1 hx₀.2
        have hrev := integral_eq_sub_of_hasDerivWithinAt_Icc hle
          (fun t ht ↦ (hd n t (hsub ht)).mono hsub) ((hc_n n).mono hsub)
        rw [intervalIntegral.integral_symm]; linarith
    have htend_int : Tendsto (fun n ↦ ∫ t in x₀..x, fn' n t) atTop (𝓝 (∫ t in x₀..x, f' t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let L : ℝ := |x - x₀| + 1
      have hL_pos : 0 < L := by positivity
      have hunif := Metric.tendstoUniformlyOn_iff.mp hf'_unif (ε / L) (by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hunif
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub_u : Set.uIcc x₀ x ⊆ Icc a b := Set.uIcc_subset_Icc hx₀ hx
      have hi_n : IntervalIntegrable (fn' n) volume x₀ x :=
        ((hc_n n).mono hsub_u).intervalIntegrable
      have hi_l : IntervalIntegrable f' volume x₀ x := (hc_lim.mono hsub_u).intervalIntegrable
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_n hi_l]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := x)
        (f := fun t ↦ fn' n t - f' t) (C := ε / L) fun t ht ↦ by
          have ht' : t ∈ Icc a b := hsub_u (Set.uIoc_subset_uIcc ht)
          have hbd := hN n hn t ht'
          rw [Real.dist_eq, abs_sub_comm] at hbd
          simpa [Real.norm_eq_abs] using hbd.le
      have hnorm' : |∫ t in x₀..x, (fn' n t - f' t)| ≤ ε / L * |x - x₀| := by
        simpa [Real.norm_eq_abs] using hnorm
      have hlt : ε / L * |x - x₀| < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hL_pos]
        dsimp [L]; nlinarith
      exact hnorm'.trans_lt hlt
    exact tendsto_nhds_unique ((hf_pt x hx).sub (hf_pt x₀ hx₀))
      (htend_int.congr fun n ↦ (hftc n).symm)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hc_lim x₀ hx₀) c hc
  have hnhds : Metric.ball x₀ δ ∩ Icc a b ∈ 𝓝[Icc a b] x₀ :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)) self_mem_nhdsWithin
  refine Filter.mem_of_superset hnhds fun x hx ↦ ?_
  rcases hx with ⟨hx_ball, hx_Icc⟩
  have hdist : |x - x₀| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx_ball
  have hsub_u : Set.uIcc x₀ x ⊆ Icc a b := Set.uIcc_subset_Icc hx₀ hx_Icc
  have hi_l : IntervalIntegrable f' volume x₀ x := (hc_lim.mono hsub_u).intervalIntegrable
  have hi_c : IntervalIntegrable (fun _ : ℝ ↦ f' x₀) volume x₀ x := intervalIntegrable_const
  have heq : f x - f x₀ - f' x₀ * (x - x₀) = ∫ t in x₀..x, (f' t - f' x₀) := by
    rw [hint_eq x hx_Icc, intervalIntegral.integral_sub hi_l hi_c, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := x)
    (f := fun t ↦ f' t - f' x₀) (C := c) fun t ht ↦ by
      have ht_u : t ∈ Set.uIcc x₀ x := Set.uIoc_subset_uIcc ht
      have ht_Icc : t ∈ Icc a b := hsub_u ht_u
      have ht_dist : dist t x₀ < δ := by
        rw [Real.dist_eq]
        rcases le_total x₀ x with hle | hle
        · rw [Set.uIcc_of_le hle] at ht_u
          rw [abs_of_nonneg (by linarith [ht_u.1])]
          rw [abs_of_nonneg (by linarith)] at hdist
          linarith [ht_u.2]
        · rw [Set.uIcc_of_ge hle] at ht_u
          rw [abs_of_nonpos (by linarith [ht_u.2])]
          rw [abs_of_nonpos (by linarith)] at hdist
          linarith [ht_u.1]
      have hbd := hball ht_Icc ht_dist
      simpa [Real.norm_eq_abs, Real.dist_eq] using hbd.le
  change |f x - f x₀ - (x - x₀) * f' x₀| ≤ c * |x - x₀|
  rw [mul_comm (x - x₀) (f' x₀), heq]
  simpa only [Real.norm_eq_abs] using hnorm

private lemma hasDerivAt_of_tendstoUniformlyOn_real
    {fn fn' : ℕ → ℝ → ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ n, ∀ t : ℝ, HasDerivAt (fn n) (fn' n t) t)
    (hc_n : ∀ n, Continuous (fn' n)) (hc_lim : Continuous f')
    (hf_pt : ∀ t : ℝ, Tendsto (fun n ↦ fn n t) atTop (𝓝 (f t)))
    (hf'_unif : ∀ R > 0, TendstoUniformlyOn fn' f' atTop (Icc (-R) R)) (x₀ : ℝ) :
    HasDerivAt f (f' x₀) x₀ := by
  let R : ℝ := |x₀| + 1
  have hR_pos : 0 < R := by positivity
  have hx₀_Ioo : x₀ ∈ Ioo (-R) R := by
    have h := abs_le.mp (le_refl |x₀|)
    exact ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩
  have hdw := hasDerivWithinAt_of_tendstoUniformlyOn_Icc (a := -R) (b := R) (by linarith)
    (fun n t _ ↦ (hd n t).hasDerivWithinAt) (fun n ↦ (hc_n n).continuousOn) hc_lim.continuousOn
    (fun t _ ↦ hf_pt t) (hf'_unif R hR_pos) (Ioo_subset_Icc_self hx₀_Ioo)
  exact hdw.hasDerivAt (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)

private lemma holder_diff_bound_of_uniform {K : Set (ℝ × ℝ)} {γ γ' H ε : ℝ}
    (hγ' : γ' ∈ Ioo (0 : ℝ) γ) (hH : 0 ≤ H) (hε : 0 < ε)
    {d : ℝ × ℝ → ℝ}
    (hhold : ∀ z₁ ∈ K, ∀ z₂ ∈ K, |d z₁ - d z₂| ≤ (2 * H) * dist z₁ z₂ ^ γ)
    (hsup : ∀ z ∈ K, |d z| ≤ (ε / 2) * (min 1 ((ε / (2 * H + 1)) ^ (1 / (γ - γ')))) ^ γ') :
    ∀ z₁ ∈ K, ∀ z₂ ∈ K, |d z₁ - d z₂| ≤ ε * dist z₁ z₂ ^ γ' := by
  intro z₁ hz₁ z₂ hz₂
  have hgap : 0 < γ - γ' := sub_pos.mpr hγ'.2
  let r : ℝ := min 1 ((ε / (2 * H + 1)) ^ (1 / (γ - γ')))
  have hr_pos : 0 < r := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  rcases le_or_gt (dist z₁ z₂) r with hle | hgt
  · have hr_pow : r ^ (γ - γ') ≤ ε / (2 * H + 1) := by
      have h1 : r ≤ (ε / (2 * H + 1)) ^ (1 / (γ - γ')) := min_le_right _ _
      calc r ^ (γ - γ')
          ≤ ((ε / (2 * H + 1)) ^ (1 / (γ - γ'))) ^ (γ - γ') :=
            Real.rpow_le_rpow hr_pos.le h1 hgap.le
        _ = (ε / (2 * H + 1)) ^ ((1 / (γ - γ')) * (γ - γ')) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = ε / (2 * H + 1) := by rw [one_div_mul_cancel hgap.ne', Real.rpow_one]
    have hsplit : dist z₁ z₂ ^ γ = dist z₁ z₂ ^ (γ - γ') * dist z₁ z₂ ^ γ' := by
      rw [← Real.rpow_add' dist_nonneg (by linarith [hγ'.1])]
      congr 1; ring
    have hcoeff : (2 * H) * dist z₁ z₂ ^ (γ - γ') ≤ ε := by
      have hpow : dist z₁ z₂ ^ (γ - γ') ≤ r ^ (γ - γ') :=
        Real.rpow_le_rpow dist_nonneg hle hgap.le
      calc (2 * H) * dist z₁ z₂ ^ (γ - γ')
          ≤ (2 * H) * r ^ (γ - γ') := mul_le_mul_of_nonneg_left hpow (by linarith)
        _ ≤ (2 * H) * (ε / (2 * H + 1)) := mul_le_mul_of_nonneg_left hr_pow (by linarith)
        _ ≤ (2 * H + 1) * (ε / (2 * H + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    calc |d z₁ - d z₂| ≤ (2 * H) * dist z₁ z₂ ^ γ := hhold z₁ hz₁ z₂ hz₂
      _ = ((2 * H) * dist z₁ z₂ ^ (γ - γ')) * dist z₁ z₂ ^ γ' := by rw [hsplit]; ring
      _ ≤ ε * dist z₁ z₂ ^ γ' :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg dist_nonneg γ')
  · have htri : |d z₁ - d z₂| ≤ |d z₁| + |d z₂| := abs_sub _ _
    have hrpow : r ^ γ' ≤ dist z₁ z₂ ^ γ' := Real.rpow_le_rpow hr_pos.le hgt.le hγ'.1.le
    calc |d z₁ - d z₂| ≤ |d z₁| + |d z₂| := htri
      _ ≤ (ε / 2) * r ^ γ' + (ε / 2) * r ^ γ' := add_le_add (hsup z₁ hz₁) (hsup z₂ hz₂)
      _ = ε * r ^ γ' := by ring
      _ ≤ ε * dist z₁ z₂ ^ γ' := mul_le_mul_of_nonneg_left hrpow hε.le

/-- **Arzelà–Ascoli compactness for horizontal translates in $C^{2,\gamma}(\overline{S})$**:
for any $u \in C^{2,\gamma}(\overline{S})$ and any shift sequence $(q_n)$, there exist a limit
$u_{\lim} \in C^{2,\gamma}(\overline{S})$ and a strictly increasing subsequence $\varphi$ such
that the translates $\tau_{q_{\varphi(n)}} u$ converge to $u_{\lim}$ in $C^{2,\gamma'}(K)$ on
every compact $K \subseteq \overline{S}$ and every $\gamma' \in (0, \gamma)$. -/
theorem exists_stripTranslateLimit_subseq {γ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : MemStripC2Holder γ u) (qSeq : ℕ → ℝ) :
    ∃ (uLim : ℝ → ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ MemStripC2Holder γ uLim ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedUnitStrip →
        ∀ γ' ∈ Ioo (0 : ℝ) γ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
          (∀ z ∈ K,
            |horizShift (qSeq (φ n)) u z.1 z.2 - uLim z.1 z.2| ≤ ε ∧
            |stripDerivQ (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivQ uLim z.1 z.2| ≤ ε ∧
            |stripDerivP (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivP uLim z.1 z.2| ≤ ε ∧
            |stripDerivQQ (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivQQ uLim z.1 z.2| ≤ ε ∧
            |stripDerivQP (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivQP uLim z.1 z.2| ≤ ε ∧
            |stripDerivPP (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivPP uLim z.1 z.2| ≤ ε) ∧
          (∀ z₁ ∈ K, ∀ z₂ ∈ K,
            |(stripDerivQQ (horizShift (qSeq (φ n)) u) z₁.1 z₁.2 - stripDerivQQ uLim z₁.1 z₁.2) -
              (stripDerivQQ (horizShift (qSeq (φ n)) u) z₂.1 z₂.2 -
                stripDerivQQ uLim z₂.1 z₂.2)| ≤ ε * dist z₁ z₂ ^ γ' ∧
            |(stripDerivQP (horizShift (qSeq (φ n)) u) z₁.1 z₁.2 - stripDerivQP uLim z₁.1 z₁.2) -
              (stripDerivQP (horizShift (qSeq (φ n)) u) z₂.1 z₂.2 -
                stripDerivQP uLim z₂.1 z₂.2)| ≤ ε * dist z₁ z₂ ^ γ' ∧
            |(stripDerivPP (horizShift (qSeq (φ n)) u) z₁.1 z₁.2 - stripDerivPP uLim z₁.1 z₁.2) -
              (stripDerivPP (horizShift (qSeq (φ n)) u) z₂.1 z₂.2 -
                stripDerivPP uLim z₂.1 z₂.2)| ≤ ε * dist z₁ z₂ ^ γ')) := by
  have hγ₀ := hu.gamma_pos
  have hγ₁ := hu.gamma_lt_one
  have hcd := hu.contDiffOn
  have hcd1 := hcd.of_le one_le_two
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hcd
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hcd
  obtain ⟨B, H, hB, hH, hbdd, hhold⟩ := hu.exists_common_bounds
  have hu_dq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ u q' p) (stripDerivQ u q p) q :=
    fun q p hp ↦ by
      have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hcd1 (q := q) hp
      rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hcd1 hp] at hd
  have hu_dp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ u q p') (stripDerivP u q p) (Icc (0 : ℝ) 1) p :=
    fun q p hp ↦ by
      have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hcd1 (q := q) hp
      rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hcd1 hp] at hd
  have huq_dq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun q' ↦ stripDerivQ u q' p) (stripDerivQQ u q p) q := fun q p hp ↦ by
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hQ1 (q := q) hp
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hQ1 hp] at hd; exact hd
  have huq_dp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ stripDerivQ u q p') (stripDerivQP u q p) (Icc (0 : ℝ) 1) p :=
    fun q p hp ↦ by
      have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hQ1 (q := q) hp
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hQ1 hp, stripDerivP_apply,
        derivWithin_stripDerivQ_eq_stripDerivQP hcd hp] at hd
      exact hd
  have hup_dq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun q' ↦ stripDerivP u q' p) (stripDerivQP u q p) q := fun q p hp ↦ by
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hP1 (q := q) hp
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hP1 hp] at hd; exact hd
  have hup_dp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ stripDerivP u q p') (stripDerivPP u q p) (Icc (0 : ℝ) 1) p :=
    fun q p hp ↦ by
      have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hP1 (q := q) hp
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hP1 hp] at hd; exact hd
  have hlip_u : ∀ z₁ ∈ closedUnitStrip, ∀ z₂ ∈ closedUnitStrip,
      |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤ (2 * B) * dist z₁ z₂ := fun z₁ hz₁ z₂ hz₂ ↦
    strip_lipschitz_of_partials_le hB hu_dq hu_dp (fun q p hp ↦ (hbdd (q, p) ⟨mem_univ _, hp⟩).2.1)
      (fun q p hp ↦ (hbdd (q, p) ⟨mem_univ _, hp⟩).2.2.1) hz₁ hz₂
  have hlip_uq : ∀ z₁ ∈ closedUnitStrip, ∀ z₂ ∈ closedUnitStrip,
      |stripDerivQ u z₁.1 z₁.2 - stripDerivQ u z₂.1 z₂.2| ≤ (2 * B) * dist z₁ z₂ :=
    fun z₁ hz₁ z₂ hz₂ ↦ strip_lipschitz_of_partials_le hB huq_dq huq_dp
      (fun q p hp ↦ (hbdd (q, p) ⟨mem_univ _, hp⟩).2.2.2.1)
      (fun q p hp ↦ (hbdd (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.1) hz₁ hz₂
  have hlip_up : ∀ z₁ ∈ closedUnitStrip, ∀ z₂ ∈ closedUnitStrip,
      |stripDerivP u z₁.1 z₁.2 - stripDerivP u z₂.1 z₂.2| ≤ (2 * B) * dist z₁ z₂ :=
    fun z₁ hz₁ z₂ hz₂ ↦ strip_lipschitz_of_partials_le hB hup_dq hup_dp
      (fun q p hp ↦ (hbdd (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.1)
      (fun q p hp ↦ (hbdd (q, p) ⟨mem_univ _, hp⟩).2.2.2.2.2) hz₁ hz₂
  let clampMap : ℕ → ℝ × ℝ → ℝ × ℝ := fun n z ↦ (z.1 + qSeq n, clamp01 z.2)
  have hclamp_mem : ∀ n z, clampMap n z ∈ closedUnitStrip :=
    fun _ z ↦ ⟨mem_univ _, clamp01_mem_Icc z.2⟩
  have hclamp_dist : ∀ n z₁ z₂, dist (clampMap n z₁) (clampMap n z₂) ≤ dist z₁ z₂ := by
    intro n z₁ z₂
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |(z₁.1 + qSeq n) - (z₂.1 + qSeq n)| = |z₁.1 - z₂.1| := by ring_nf
    rw [h1]
    exact max_le_max le_rfl (abs_clamp01_sub_le z₁.2 z₂.2)
  let G : ℕ → ℝ × ℝ → (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := fun n z ↦
    stripJet u (z.1 + qSeq n) (clamp01 z.2)
  have hG_unif_equi : UniformEquicontinuous G := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    let δ : ℝ := min (ε / (2 * B + 1)) ((ε / (H + 1)) ^ (1 / γ))
    have hδ : 0 < δ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨δ, hδ, fun z₁ z₂ hdist n ↦ ?_⟩
    have hd_c : dist (clampMap n z₁) (clampMap n z₂) < δ := (hclamp_dist n z₁ z₂).trans_lt hdist
    have h2B : (2 * B) * dist (clampMap n z₁) (clampMap n z₂) < ε := by
      have h1 : dist (clampMap n z₁) (clampMap n z₂) < ε / (2 * B + 1) :=
        hd_c.trans_le (min_le_left _ _)
      calc (2 * B) * dist (clampMap n z₁) (clampMap n z₂)
          ≤ (2 * B) * (ε / (2 * B + 1)) := mul_le_mul_of_nonneg_left h1.le (by linarith)
        _ < (2 * B + 1) * (ε / (2 * B + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hHr : H * dist (clampMap n z₁) (clampMap n z₂) ^ γ < ε := by
      have h1 : dist (clampMap n z₁) (clampMap n z₂) < (ε / (H + 1)) ^ (1 / γ) :=
        hd_c.trans_le (min_le_right _ _)
      have hpow : dist (clampMap n z₁) (clampMap n z₂) ^ γ ≤ ε / (H + 1) := by
        calc dist (clampMap n z₁) (clampMap n z₂) ^ γ
            ≤ ((ε / (H + 1)) ^ (1 / γ)) ^ γ := Real.rpow_le_rpow dist_nonneg h1.le hγ₀.le
          _ = (ε / (H + 1)) ^ ((1 / γ) * γ) := (Real.rpow_mul (by positivity) _ _).symm
          _ = ε / (H + 1) := by rw [one_div_mul_cancel hγ₀.ne', Real.rpow_one]
      calc H * dist (clampMap n z₁) (clampMap n z₂) ^ γ
          ≤ H * (ε / (H + 1)) := mul_le_mul_of_nonneg_left hpow hH
        _ < (H + 1) * (ε / (H + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hm1 := hclamp_mem n z₁; have hm2 := hclamp_mem n z₂
    have hh2 := hhold _ hm1 _ hm2
    dsimp only [G]
    rw [stripJet_apply, stripJet_apply]
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨(hlip_u _ hm1 _ hm2).trans_lt h2B, (hlip_uq _ hm1 _ hm2).trans_lt h2B,
      (hlip_up _ hm1 _ hm2).trans_lt h2B, hh2.1.trans_lt hHr, hh2.2.1.trans_lt hHr,
      hh2.2.2.trans_lt hHr⟩
  have hG_cont : ∀ n, Continuous (G n) := fun n ↦ hG_unif_equi.equicontinuous.continuous n
  let Gcm : ℕ → C(ℝ × ℝ, ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := fun n ↦ ⟨G n, hG_cont n⟩
  let Kbox : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
    Icc (-B) B ×ˢ (Icc (-B) B ×ˢ (Icc (-B) B ×ˢ (Icc (-B) B ×ˢ (Icc (-B) B ×ˢ Icc (-B) B))))
  have hKbox : IsCompact Kbox :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  have hG_mem : ∀ n z, G n z ∈ Kbox := fun n z ↦ by
    have hb := hbdd _ (hclamp_mem n z)
    exact ⟨abs_le.mp hb.1, abs_le.mp hb.2.1, abs_le.mp hb.2.2.1, abs_le.mp hb.2.2.2.1,
      abs_le.mp hb.2.2.2.2.1, abs_le.mp hb.2.2.2.2.2⟩
  obtain ⟨g, -, φ, hφ, hlim_cm⟩ := (ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (f := Gcm) hG_unif_equi.equicontinuous fun z ↦ ⟨Kbox, hKbox, fun n ↦ hG_mem n z⟩).tendsto_subseq
    (fun n ↦ subset_closure (mem_range_self n))
  have hloc : TendstoLocallyUniformly (fun n z ↦ G (φ n) z) g atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim_cm
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hloc
  let uLim : ℝ → ℝ → ℝ := fun q p ↦ (g (q, p)).1
  let vq : ℝ → ℝ → ℝ := fun q p ↦ (g (q, p)).2.1
  let vp : ℝ → ℝ → ℝ := fun q p ↦ (g (q, p)).2.2.1
  let vqq : ℝ → ℝ → ℝ := fun q p ↦ (g (q, p)).2.2.2.1
  let vqp : ℝ → ℝ → ℝ := fun q p ↦ (g (q, p)).2.2.2.2.1
  let vpp : ℝ → ℝ → ℝ := fun q p ↦ (g (q, p)).2.2.2.2.2
  have hunif_comp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedUnitStrip →
      TendstoUniformlyOn (fun n z ↦ horizShift (qSeq (φ n)) u z.1 z.2)
        (Function.uncurry uLim) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ stripDerivQ (horizShift (qSeq (φ n)) u) z.1 z.2)
        (Function.uncurry vq) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ stripDerivP (horizShift (qSeq (φ n)) u) z.1 z.2)
        (Function.uncurry vp) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ stripDerivQQ (horizShift (qSeq (φ n)) u) z.1 z.2)
        (Function.uncurry vqq) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ stripDerivQP (horizShift (qSeq (φ n)) u) z.1 z.2)
        (Function.uncurry vqp) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ stripDerivPP (horizShift (qSeq (φ n)) u) z.1 z.2)
        (Function.uncurry vpp) atTop K := by
    intro K hK hK_sub
    have hK_unif := Metric.tendstoUniformlyOn_iff.mp (hloc K hK)
    have h_each : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ K,
        dist (g z).1 (horizShift (qSeq (φ n)) u z.1 z.2) < ε ∧
        dist (g z).2.1 (stripDerivQ (horizShift (qSeq (φ n)) u) z.1 z.2) < ε ∧
        dist (g z).2.2.1 (stripDerivP (horizShift (qSeq (φ n)) u) z.1 z.2) < ε ∧
        dist (g z).2.2.2.1 (stripDerivQQ (horizShift (qSeq (φ n)) u) z.1 z.2) < ε ∧
        dist (g z).2.2.2.2.1 (stripDerivQP (horizShift (qSeq (φ n)) u) z.1 z.2) < ε ∧
        dist (g z).2.2.2.2.2 (stripDerivPP (horizShift (qSeq (φ n)) u) z.1 z.2) < ε := by
      intro ε hε
      filter_upwards [hK_unif ε hε] with n hn z hz
      have hdz := hn z hz
      have hp : z.2 ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp (hK_sub hz)
      have hG_eq : G (φ n) z = stripJet u (z.1 + qSeq (φ n)) z.2 := by
        dsimp only [G]; rw [clamp01_eq_self hp]
      rw [hG_eq, stripJet_apply] at hdz
      have hdz' : dist (g z).1 (u (z.1 + qSeq (φ n)) z.2) < ε ∧
          dist (g z).2.1 (stripDerivQ u (z.1 + qSeq (φ n)) z.2) < ε ∧
          dist (g z).2.2.1 (stripDerivP u (z.1 + qSeq (φ n)) z.2) < ε ∧
          dist (g z).2.2.2.1 (stripDerivQQ u (z.1 + qSeq (φ n)) z.2) < ε ∧
          dist (g z).2.2.2.2.1 (stripDerivQP u (z.1 + qSeq (φ n)) z.2) < ε ∧
          dist (g z).2.2.2.2.2 (stripDerivPP u (z.1 + qSeq (φ n)) z.2) < ε := by
        simpa only [Prod.dist_eq, max_lt_iff] using hdz
      simpa only [horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift,
        stripDerivQQ_horizShift, stripDerivQP_horizShift, stripDerivPP_horizShift] using hdz'
    refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (h_each ε hε).mono fun n hn z hz ↦
        (hn z hz).1,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (h_each ε hε).mono fun n hn z hz ↦
        (hn z hz).2.1,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (h_each ε hε).mono fun n hn z hz ↦
        (hn z hz).2.2.1,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (h_each ε hε).mono fun n hn z hz ↦
        (hn z hz).2.2.2.1,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (h_each ε hε).mono fun n hn z hz ↦
        (hn z hz).2.2.2.2.1,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (h_each ε hε).mono fun n hn z hz ↦
        (hn z hz).2.2.2.2.2⟩
  have hpt : ∀ z ∈ closedUnitStrip,
      Tendsto (fun n ↦ horizShift (qSeq (φ n)) u z.1 z.2) atTop (𝓝 (uLim z.1 z.2)) ∧
      Tendsto (fun n ↦ stripDerivQ (horizShift (qSeq (φ n)) u) z.1 z.2) atTop (𝓝 (vq z.1 z.2)) ∧
      Tendsto (fun n ↦ stripDerivP (horizShift (qSeq (φ n)) u) z.1 z.2) atTop (𝓝 (vp z.1 z.2)) ∧
      Tendsto (fun n ↦ stripDerivQQ (horizShift (qSeq (φ n)) u) z.1 z.2) atTop (𝓝 (vqq z.1 z.2)) ∧
      Tendsto (fun n ↦ stripDerivQP (horizShift (qSeq (φ n)) u) z.1 z.2) atTop (𝓝 (vqp z.1 z.2)) ∧
      Tendsto (fun n ↦ stripDerivPP (horizShift (qSeq (φ n)) u) z.1 z.2) atTop
        (𝓝 (vpp z.1 z.2)) := by
    intro z hz
    have hK := hunif_comp {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    exact ⟨hK.1.tendsto_at (mem_singleton z), hK.2.1.tendsto_at (mem_singleton z),
      hK.2.2.1.tendsto_at (mem_singleton z), hK.2.2.2.1.tendsto_at (mem_singleton z),
      hK.2.2.2.2.1.tendsto_at (mem_singleton z), hK.2.2.2.2.2.tendsto_at (mem_singleton z)⟩
  have hslice_q : ∀ {fn : ℕ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ},
      (∀ K, IsCompact K → K ⊆ closedUnitStrip →
        TendstoUniformlyOn (fun n z ↦ fn n z.1 z.2) (Function.uncurry f) atTop K) →
      ∀ p ∈ Icc (0 : ℝ) 1, ∀ R > 0,
        TendstoUniformlyOn (fun n q ↦ fn n q p) (fun q ↦ f q p) atTop (Icc (-R) R) := by
    intro fn f hunif p hp R _
    have hK := hunif (Icc (-R) R ×ˢ {p}) (isCompact_Icc.prod isCompact_singleton)
      (fun z hz ↦ ⟨mem_univ _, by rw [mem_singleton_iff.mp hz.2]; exact hp⟩)
    rw [Metric.tendstoUniformlyOn_iff] at hK ⊢
    intro ε hε
    filter_upwards [hK ε hε] with n hn q hq
    exact hn (q, p) ⟨hq, mem_singleton p⟩
  have hslice_p : ∀ {fn : ℕ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ},
      (∀ K, IsCompact K → K ⊆ closedUnitStrip →
        TendstoUniformlyOn (fun n z ↦ fn n z.1 z.2) (Function.uncurry f) atTop K) →
      ∀ q : ℝ, TendstoUniformlyOn (fun n p ↦ fn n q p) (fun p ↦ f q p) atTop (Icc (0 : ℝ) 1) := by
    intro fn f hunif q
    have hK := hunif ({q} ×ˢ Icc (0 : ℝ) 1) (isCompact_singleton.prod isCompact_Icc)
      (fun z hz ↦ ⟨mem_univ _, hz.2⟩)
    rw [Metric.tendstoUniformlyOn_iff] at hK ⊢
    intro ε hε
    filter_upwards [hK ε hε] with n hn p hp
    exact hn (q, p) ⟨mem_singleton q, hp⟩
  have hvq_c : Continuous (Function.uncurry vq) := (continuous_fst.comp continuous_snd).comp g.2
  have hvp_c : Continuous (Function.uncurry vp) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp g.2
  have hvqq_c : Continuous (Function.uncurry vqq) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp g.2
  have hvqp_c : Continuous (Function.uncurry vqp) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))).comp g.2
  have hvpp_c : Continuous (Function.uncurry vpp) :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))).comp g.2
  have hcont_q_n : ∀ {fn : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry fn) closedUnitStrip →
      ∀ p ∈ Icc (0 : ℝ) 1, Continuous (fun q ↦ fn q p) := fun hfn p hp ↦
    continuousOn_univ.mp (hfn.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ _ ↦ ⟨mem_univ _, hp⟩)
  have hcont_p_n : ∀ {fn : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry fn) closedUnitStrip →
      ∀ q : ℝ, ContinuousOn (fun p ↦ fn q p) (Icc (0 : ℝ) 1) := fun hfn q ↦
    hfn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have huLim_dq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ uLim q' p) (vq q p) q := by
    intro q p hp
    refine hasDerivAt_of_tendstoUniformlyOn_real
      (fn := fun n q' ↦ horizShift (qSeq (φ n)) u q' p)
      (fn' := fun n q' ↦ stripDerivQ (horizShift (qSeq (φ n)) u) q' p)
      (fun n t ↦ ?_) (fun n ↦ hcont_q_n (contDiffOn_stripDerivQ_of_contDiffOn_two
        (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn).continuousOn p hp)
      (hvq_c.comp (continuous_id.prodMk continuous_const))
      (fun t ↦ (hpt (t, p) ⟨mem_univ _, hp⟩).1)
      (hslice_q (fun K hK hKs ↦ (hunif_comp K hK hKs).2.1) p hp) q
    have hcd_n := (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn.of_le one_le_two
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hcd_n (q := t) hp
    rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hcd_n hp] at hd
  have huLim_dp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ uLim q p') (vp q p) (Icc (0 : ℝ) 1) p := by
    intro q p hp
    refine hasDerivWithinAt_of_tendstoUniformlyOn_Icc zero_le_one
      (fn := fun n p' ↦ horizShift (qSeq (φ n)) u q p')
      (fn' := fun n p' ↦ stripDerivP (horizShift (qSeq (φ n)) u) q p')
      (fun n t ht ↦ ?_) (fun n ↦ hcont_p_n (contDiffOn_stripDerivP_of_contDiffOn_two
        (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn).continuousOn q)
      (hvp_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht ↦ (hpt (q, t) ⟨mem_univ _, ht⟩).1)
      (hslice_p (fun K hK hKs ↦ (hunif_comp K hK hKs).2.2.1) q) hp
    have hcd_n := (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn.of_le one_le_two
    have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hcd_n (q := q) ht
    rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hcd_n ht] at hd
  have hvq_dq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ vq q' p) (vqq q p) q := by
    intro q p hp
    refine hasDerivAt_of_tendstoUniformlyOn_real
      (fn := fun n q' ↦ stripDerivQ (horizShift (qSeq (φ n)) u) q' p)
      (fn' := fun n q' ↦ stripDerivQQ (horizShift (qSeq (φ n)) u) q' p)
      (fun n t ↦ ?_) (fun n ↦ hcont_q_n (continuousOn_stripDerivQ_of_contDiffOn_one
        (contDiffOn_stripDerivQ_of_contDiffOn_two
          (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn)) p hp)
      (hvqq_c.comp (continuous_id.prodMk continuous_const))
      (fun t ↦ (hpt (t, p) ⟨mem_univ _, hp⟩).2.1)
      (hslice_q (fun K hK hKs ↦ (hunif_comp K hK hKs).2.2.2.1) p hp) q
    have hQ_n := contDiffOn_stripDerivQ_of_contDiffOn_two
      (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hQ_n (q := t) hp
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hQ_n hp] at hd; exact hd
  have hvq_dp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ vq q p') (vqp q p) (Icc (0 : ℝ) 1) p := by
    intro q p hp
    refine hasDerivWithinAt_of_tendstoUniformlyOn_Icc zero_le_one
      (fn := fun n p' ↦ stripDerivQ (horizShift (qSeq (φ n)) u) q p')
      (fn' := fun n p' ↦ stripDerivQP (horizShift (qSeq (φ n)) u) q p')
      (fun n t ht ↦ ?_) (fun n ↦ hcont_p_n (continuousOn_stripDerivQ_of_contDiffOn_one
        (contDiffOn_stripDerivP_of_contDiffOn_two
          (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn)) q)
      (hvqp_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht ↦ (hpt (q, t) ⟨mem_univ _, ht⟩).2.1)
      (hslice_p (fun K hK hKs ↦ (hunif_comp K hK hKs).2.2.2.2.1) q) hp
    have hcd_n := (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn
    have hQ_n := contDiffOn_stripDerivQ_of_contDiffOn_two hcd_n
    have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hQ_n (q := q) ht
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hQ_n ht, stripDerivP_apply,
      derivWithin_stripDerivQ_eq_stripDerivQP hcd_n ht] at hd
    exact hd
  have hvp_dq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ vp q' p) (vqp q p) q := by
    intro q p hp
    refine hasDerivAt_of_tendstoUniformlyOn_real
      (fn := fun n q' ↦ stripDerivP (horizShift (qSeq (φ n)) u) q' p)
      (fn' := fun n q' ↦ stripDerivQP (horizShift (qSeq (φ n)) u) q' p)
      (fun n t ↦ ?_) (fun n ↦ hcont_q_n (continuousOn_stripDerivQ_of_contDiffOn_one
        (contDiffOn_stripDerivP_of_contDiffOn_two
          (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn)) p hp)
      (hvqp_c.comp (continuous_id.prodMk continuous_const))
      (fun t ↦ (hpt (t, p) ⟨mem_univ _, hp⟩).2.2.1)
      (hslice_q (fun K hK hKs ↦ (hunif_comp K hK hKs).2.2.2.2.1) p hp) q
    have hP_n := contDiffOn_stripDerivP_of_contDiffOn_two
      (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hP_n (q := t) hp
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hP_n hp] at hd; exact hd
  have hvp_dp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun p' ↦ vp q p') (vpp q p) (Icc (0 : ℝ) 1) p := by
    intro q p hp
    refine hasDerivWithinAt_of_tendstoUniformlyOn_Icc zero_le_one
      (fn := fun n p' ↦ stripDerivP (horizShift (qSeq (φ n)) u) q p')
      (fn' := fun n p' ↦ stripDerivPP (horizShift (qSeq (φ n)) u) q p')
      (fun n t ht ↦ ?_) (fun n ↦ hcont_p_n (continuousOn_stripDerivP_of_contDiffOn_one
        (contDiffOn_stripDerivP_of_contDiffOn_two
          (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn)) q)
      (hvpp_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht ↦ (hpt (q, t) ⟨mem_univ _, ht⟩).2.2.1)
      (hslice_p (fun K hK hKs ↦ (hunif_comp K hK hKs).2.2.2.2.2) q) hp
    have hP_n := contDiffOn_stripDerivP_of_contDiffOn_two
      (memStripC2Holder_horizShift (qSeq (φ n)) hu).contDiffOn
    have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hP_n (q := q) ht
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hP_n ht] at hd; exact hd
  have huLim_cd2 : ContDiffOn ℝ 2 (Function.uncurry uLim) closedUnitStrip :=
    contDiffOn_two_of_partials_closedUnitStrip hvq_c.continuousOn hvp_c.continuousOn
      hvqq_c.continuousOn hvqp_c.continuousOn hvpp_c.continuousOn
      huLim_dq huLim_dp hvq_dq hvq_dp hvp_dq hvp_dp
  have hQ_eq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, stripDerivQ uLim q p = vq q p :=
    fun q p hp ↦ (huLim_dq q p hp).deriv
  have hP_eq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, stripDerivP uLim q p = vp q p :=
    fun q p hp ↦ (huLim_dp q p hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  have hQQ_eq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, stripDerivQQ uLim q p = vqq q p := by
    intro q p hp
    have heq : (fun q' ↦ stripDerivQ uLim q' p) = fun q' ↦ vq q' p := funext fun q' ↦ hQ_eq q' p hp
    rw [stripDerivQQ_apply, heq]; exact (hvq_dq q p hp).deriv
  have hQP_eq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, stripDerivQP uLim q p = vqp q p := by
    intro q p hp
    have heq : (fun q' ↦ stripDerivP uLim q' p) = fun q' ↦ vp q' p := funext fun q' ↦ hP_eq q' p hp
    rw [stripDerivQP_apply, heq]; exact (hvp_dq q p hp).deriv
  have hPP_eq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, stripDerivPP uLim q p = vpp q p := by
    intro q p hp
    have heq : EqOn (fun p' ↦ stripDerivP uLim q p') (fun p' ↦ vp q p') (Icc (0 : ℝ) 1) :=
      fun p' hp' ↦ hP_eq q p' hp'
    rw [stripDerivPP_apply, derivWithin_congr heq (heq hp)]
    exact (hvp_dp q p hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  have hhold_uLim : ∀ z₁ ∈ closedUnitStrip, ∀ z₂ ∈ closedUnitStrip,
      |stripDerivQQ uLim z₁.1 z₁.2 - stripDerivQQ uLim z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
      |stripDerivQP uLim z₁.1 z₁.2 - stripDerivQP uLim z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
      |stripDerivPP uLim z₁.1 z₁.2 - stripDerivPP uLim z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ := by
    intro z₁ hz₁ z₂ hz₂
    have hp₁ := mem_closedUnitStrip_iff.mp hz₁; have hp₂ := mem_closedUnitStrip_iff.mp hz₂
    rw [hQQ_eq z₁.1 z₁.2 hp₁, hQQ_eq z₂.1 z₂.2 hp₂, hQP_eq z₁.1 z₁.2 hp₁, hQP_eq z₂.1 z₂.2 hp₂,
      hPP_eq z₁.1 z₁.2 hp₁, hPP_eq z₂.1 z₂.2 hp₂]
    have hpz₁ := hpt z₁ hz₁; have hpz₂ := hpt z₂ hz₂
    have hdist_eq : ∀ n, dist (z₁.1 + qSeq (φ n), z₁.2) (z₂.1 + qSeq (φ n), z₂.2) =
        dist z₁ z₂ := fun n ↦ by simp [Prod.dist_eq, Real.dist_eq]
    have hnh : ∀ n,
        |stripDerivQQ (horizShift (qSeq (φ n)) u) z₁.1 z₁.2 -
            stripDerivQQ (horizShift (qSeq (φ n)) u) z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
        |stripDerivQP (horizShift (qSeq (φ n)) u) z₁.1 z₁.2 -
            stripDerivQP (horizShift (qSeq (φ n)) u) z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
        |stripDerivPP (horizShift (qSeq (φ n)) u) z₁.1 z₁.2 -
            stripDerivPP (horizShift (qSeq (φ n)) u) z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ :=
      fun n ↦ by
        have hh_n := hhold (z₁.1 + qSeq (φ n), z₁.2) ⟨mem_univ _, hp₁⟩
          (z₂.1 + qSeq (φ n), z₂.2) ⟨mem_univ _, hp₂⟩
        rw [hdist_eq n] at hh_n
        simpa only [stripDerivQQ_horizShift, stripDerivQP_horizShift, stripDerivPP_horizShift]
          using hh_n
    exact ⟨le_of_tendsto (hpz₁.2.2.2.1.sub hpz₂.2.2.2.1).abs
        (Eventually.of_forall fun n ↦ (hnh n).1),
      le_of_tendsto (hpz₁.2.2.2.2.1.sub hpz₂.2.2.2.2.1).abs
        (Eventually.of_forall fun n ↦ (hnh n).2.1),
      le_of_tendsto (hpz₁.2.2.2.2.2.sub hpz₂.2.2.2.2.2).abs
        (Eventually.of_forall fun n ↦ (hnh n).2.2)⟩
  have huLim_mem : MemStripC2Holder γ uLim := by
    refine memStripC2Holder_of_common_bounds hγ₀ hγ₁ huLim_cd2 hB hH (fun z hz ↦ ?_) hhold_uLim
    have hp := mem_closedUnitStrip_iff.mp hz
    rw [hQ_eq z.1 z.2 hp, hP_eq z.1 z.2 hp, hQQ_eq z.1 z.2 hp, hQP_eq z.1 z.2 hp,
      hPP_eq z.1 z.2 hp]
    have hpz := hpt z hz
    have hnb : ∀ n, |horizShift (qSeq (φ n)) u z.1 z.2| ≤ B ∧
        |stripDerivQ (horizShift (qSeq (φ n)) u) z.1 z.2| ≤ B ∧
        |stripDerivP (horizShift (qSeq (φ n)) u) z.1 z.2| ≤ B ∧
        |stripDerivQQ (horizShift (qSeq (φ n)) u) z.1 z.2| ≤ B ∧
        |stripDerivQP (horizShift (qSeq (φ n)) u) z.1 z.2| ≤ B ∧
        |stripDerivPP (horizShift (qSeq (φ n)) u) z.1 z.2| ≤ B := fun n ↦ by
      simpa only [horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift,
        stripDerivQQ_horizShift, stripDerivQP_horizShift, stripDerivPP_horizShift] using
        hbdd (z.1 + qSeq (φ n), z.2) ⟨mem_univ _, hp⟩
    exact ⟨le_of_tendsto hpz.1.abs (Eventually.of_forall fun n ↦ (hnb n).1),
      le_of_tendsto hpz.2.1.abs (Eventually.of_forall fun n ↦ (hnb n).2.1),
      le_of_tendsto hpz.2.2.1.abs (Eventually.of_forall fun n ↦ (hnb n).2.2.1),
      le_of_tendsto hpz.2.2.2.1.abs (Eventually.of_forall fun n ↦ (hnb n).2.2.2.1),
      le_of_tendsto hpz.2.2.2.2.1.abs (Eventually.of_forall fun n ↦ (hnb n).2.2.2.2.1),
      le_of_tendsto hpz.2.2.2.2.2.abs (Eventually.of_forall fun n ↦ (hnb n).2.2.2.2.2)⟩
  refine ⟨uLim, φ, hφ, huLim_mem, fun K hK hK_sub γ' hγ' ε hε ↦ ?_⟩
  let r : ℝ := min 1 ((ε / (2 * H + 1)) ^ (1 / (γ - γ')))
  have hr_pos : 0 < r := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  let η : ℝ := min ε ((ε / 2) * r ^ γ')
  have hη : 0 < η := lt_min hε (mul_pos (half_pos hε) (Real.rpow_pos_of_pos hr_pos _))
  have hK_unif := hunif_comp K hK hK_sub
  have hev : ∀ᶠ n in atTop, ∀ z ∈ K,
      |horizShift (qSeq (φ n)) u z.1 z.2 - uLim z.1 z.2| < η ∧
      |stripDerivQ (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivQ uLim z.1 z.2| < η ∧
      |stripDerivP (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivP uLim z.1 z.2| < η ∧
      |stripDerivQQ (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivQQ uLim z.1 z.2| < η ∧
      |stripDerivQP (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivQP uLim z.1 z.2| < η ∧
      |stripDerivPP (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivPP uLim z.1 z.2| < η := by
    have h1 := Metric.tendstoUniformlyOn_iff.mp hK_unif.1 η hη
    have h2 := Metric.tendstoUniformlyOn_iff.mp hK_unif.2.1 η hη
    have h3 := Metric.tendstoUniformlyOn_iff.mp hK_unif.2.2.1 η hη
    have h4 := Metric.tendstoUniformlyOn_iff.mp hK_unif.2.2.2.1 η hη
    have h5 := Metric.tendstoUniformlyOn_iff.mp hK_unif.2.2.2.2.1 η hη
    have h6 := Metric.tendstoUniformlyOn_iff.mp hK_unif.2.2.2.2.2 η hη
    filter_upwards [h1, h2, h3, h4, h5, h6] with n hn1 hn2 hn3 hn4 hn5 hn6 z hz
    have hp := mem_closedUnitStrip_iff.mp (hK_sub hz)
    rw [hQ_eq z.1 z.2 hp, hP_eq z.1 z.2 hp, hQQ_eq z.1 z.2 hp, hQP_eq z.1 z.2 hp,
      hPP_eq z.1 z.2 hp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Real.dist_eq, abs_sub_comm, Function.uncurry] using hn1 z hz
    · simpa only [Real.dist_eq, abs_sub_comm, Function.uncurry] using hn2 z hz
    · simpa only [Real.dist_eq, abs_sub_comm, Function.uncurry] using hn3 z hz
    · simpa only [Real.dist_eq, abs_sub_comm, Function.uncurry] using hn4 z hz
    · simpa only [Real.dist_eq, abs_sub_comm, Function.uncurry] using hn5 z hz
    · simpa only [Real.dist_eq, abs_sub_comm, Function.uncurry] using hn6 z hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩⟩
  · have hnz := hN n hn z hz
    have hη_le : η ≤ ε := min_le_left _ _
    exact ⟨hnz.1.le.trans hη_le, hnz.2.1.le.trans hη_le, hnz.2.2.1.le.trans hη_le,
      hnz.2.2.2.1.le.trans hη_le, hnz.2.2.2.2.1.le.trans hη_le, hnz.2.2.2.2.2.le.trans hη_le⟩
  · have hη_r : η ≤ (ε / 2) * r ^ γ' := min_le_right _ _
    have hdist_eq : ∀ w₁ w₂ : ℝ × ℝ,
        dist (w₁.1 + qSeq (φ n), w₁.2) (w₂.1 + qSeq (φ n), w₂.2) = dist w₁ w₂ := fun w₁ w₂ ↦ by
      simp [Prod.dist_eq, Real.dist_eq]
    have hshift_h : ∀ w₁ ∈ K, ∀ w₂ ∈ K,
        |stripDerivQQ (horizShift (qSeq (φ n)) u) w₁.1 w₁.2 -
            stripDerivQQ (horizShift (qSeq (φ n)) u) w₂.1 w₂.2| ≤ H * dist w₁ w₂ ^ γ ∧
        |stripDerivQP (horizShift (qSeq (φ n)) u) w₁.1 w₁.2 -
            stripDerivQP (horizShift (qSeq (φ n)) u) w₂.1 w₂.2| ≤ H * dist w₁ w₂ ^ γ ∧
        |stripDerivPP (horizShift (qSeq (φ n)) u) w₁.1 w₁.2 -
            stripDerivPP (horizShift (qSeq (φ n)) u) w₂.1 w₂.2| ≤ H * dist w₁ w₂ ^ γ := by
      intro w₁ hw₁ w₂ hw₂
      have hp₁ : w₁.2 ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp (hK_sub hw₁)
      have hp₂ : w₂.2 ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp (hK_sub hw₂)
      have hh_n := hhold (w₁.1 + qSeq (φ n), w₁.2) ⟨mem_univ _, hp₁⟩
        (w₂.1 + qSeq (φ n), w₂.2) ⟨mem_univ _, hp₂⟩
      rw [hdist_eq w₁ w₂] at hh_n
      simpa only [stripDerivQQ_horizShift, stripDerivQP_horizShift, stripDerivPP_horizShift]
        using hh_n
    refine ⟨?_, ?_, ?_⟩
    · refine holder_diff_bound_of_uniform hγ' hH hε
        (d := fun z ↦ stripDerivQQ (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivQQ uLim z.1 z.2)
        (fun w₁ hw₁ w₂ hw₂ ↦ by
          have h1 := (hshift_h w₁ hw₁ w₂ hw₂).1
          have h2 := (hhold_uLim w₁ (hK_sub hw₁) w₂ (hK_sub hw₂)).1
          have htri : |(stripDerivQQ (horizShift (qSeq (φ n)) u) w₁.1 w₁.2 -
                stripDerivQQ uLim w₁.1 w₁.2) -
              (stripDerivQQ (horizShift (qSeq (φ n)) u) w₂.1 w₂.2 -
                stripDerivQQ uLim w₂.1 w₂.2)| ≤
              |stripDerivQQ (horizShift (qSeq (φ n)) u) w₁.1 w₁.2 -
                stripDerivQQ (horizShift (qSeq (φ n)) u) w₂.1 w₂.2| +
              |stripDerivQQ uLim w₁.1 w₁.2 - stripDerivQQ uLim w₂.1 w₂.2| := by
            simpa [sub_sub_sub_comm] using abs_sub _ _
          linarith)
        (fun w hw ↦ (hN n hn w hw).2.2.2.1.le.trans hη_r) z₁ hz₁ z₂ hz₂
    · refine holder_diff_bound_of_uniform hγ' hH hε
        (d := fun z ↦ stripDerivQP (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivQP uLim z.1 z.2)
        (fun w₁ hw₁ w₂ hw₂ ↦ by
          have h1 := (hshift_h w₁ hw₁ w₂ hw₂).2.1
          have h2 := (hhold_uLim w₁ (hK_sub hw₁) w₂ (hK_sub hw₂)).2.1
          have htri : |(stripDerivQP (horizShift (qSeq (φ n)) u) w₁.1 w₁.2 -
                stripDerivQP uLim w₁.1 w₁.2) -
              (stripDerivQP (horizShift (qSeq (φ n)) u) w₂.1 w₂.2 -
                stripDerivQP uLim w₂.1 w₂.2)| ≤
              |stripDerivQP (horizShift (qSeq (φ n)) u) w₁.1 w₁.2 -
                stripDerivQP (horizShift (qSeq (φ n)) u) w₂.1 w₂.2| +
              |stripDerivQP uLim w₁.1 w₁.2 - stripDerivQP uLim w₂.1 w₂.2| := by
            simpa [sub_sub_sub_comm] using abs_sub _ _
          linarith)
        (fun w hw ↦ (hN n hn w hw).2.2.2.2.1.le.trans hη_r) z₁ hz₁ z₂ hz₂
    · refine holder_diff_bound_of_uniform hγ' hH hε
        (d := fun z ↦ stripDerivPP (horizShift (qSeq (φ n)) u) z.1 z.2 - stripDerivPP uLim z.1 z.2)
        (fun w₁ hw₁ w₂ hw₂ ↦ by
          have h1 := (hshift_h w₁ hw₁ w₂ hw₂).2.2
          have h2 := (hhold_uLim w₁ (hK_sub hw₁) w₂ (hK_sub hw₂)).2.2
          have htri : |(stripDerivPP (horizShift (qSeq (φ n)) u) w₁.1 w₁.2 -
                stripDerivPP uLim w₁.1 w₁.2) -
              (stripDerivPP (horizShift (qSeq (φ n)) u) w₂.1 w₂.2 -
                stripDerivPP uLim w₂.1 w₂.2)| ≤
              |stripDerivPP (horizShift (qSeq (φ n)) u) w₁.1 w₁.2 -
                stripDerivPP (horizShift (qSeq (φ n)) u) w₂.1 w₂.2| +
              |stripDerivPP uLim w₁.1 w₁.2 - stripDerivPP uLim w₂.1 w₂.2| := by
            simpa [sub_sub_sub_comm] using abs_sub _ _
          linarith)
        (fun w hw ↦ (hN n hn w hw).2.2.2.2.2.le.trans hη_r) z₁ hz₁ z₂ hz₂

end TranslateCompactness

end WaterWave
