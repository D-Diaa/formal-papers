module

public import PaperLib.Probability.RandomMatrixUniversality.AiryPainleveODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Global Strict Positivity of the Hastings--McLeod Painlevé II Solution `airyq 1`

This module proves global strict positivity `∀ s : ℝ, 0 < airyq 1 s` via a connectedness barrier
argument on `(1, ∞)`:

1. Local ODE uniqueness for the Painlevé II system `(q, q')` rules out tangential zeros of any
   nonnegative solution `airyq lam`.
2. For `lam > 1` with `airyBlowupPoint lam ≥ 0`, strict convexity of `airyq lam` above any last
   nonpositive point yields strict positivity on `(airyBlowupPoint lam, ∞)`.
3. The positivity set `S = {lam > 1 | ∀ s > airyBlowupPoint lam, 0 < airyq lam s}` is both closed
   and open in `(1, ∞)`, using the log-determinant blowup lower bound near `airyBlowupPoint lam`
   to construct a strictly decreasing convex barrier on `(airyBlowupPoint lam, s₁)`.
4. By connectedness of `(1, ∞)`, `S = (1, ∞)`, and letting `lam ↓ 1` gives `0 ≤ airyq 1 s` and
   hence `0 < airyq 1 s` for all `s : ℝ`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace ProbabilityTheory

/-! ### ODE uniqueness for Painlevé II and non-vanishing of nonnegative solutions -/

private lemma eq_zero_of_painleveII_zero {q q' : ℝ → ℝ} {c s₀ : ℝ} (hs₀ : c < s₀)
    (hq : ∀ t > c, HasDerivAt q (q' t) t)
    (hq' : ∀ t > c, HasDerivAt q' (t * q t + 2 * q t ^ 3) t)
    (hz : q s₀ = 0) (hz' : q' s₀ = 0) :
    ∀ t > c, q t = 0 := by
  intro t' ht'
  let a : ℝ := (c + min s₀ t') / 2
  let b : ℝ := max s₀ t' + 1
  have hca : c < a := by
    dsimp only [a]
    linarith [lt_min hs₀ ht']
  have hs₀_mem : s₀ ∈ Set.Ioo a b := by
    dsimp only [a, b]
    exact ⟨by linarith [min_le_left s₀ t', lt_min hs₀ ht'], by linarith [le_max_left s₀ t']⟩
  have ht'_mem : t' ∈ Set.Ioo a b := by
    dsimp only [a, b]
    exact ⟨by linarith [min_le_right s₀ t', lt_min hs₀ ht'], by linarith [le_max_right s₀ t']⟩
  let f : ℝ → ℝ × ℝ := fun t ↦ (q t, q' t)
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun t ht ↦ by
    have hct : c < t := hca.trans_le ht.1
    exact ((hq t hct).continuousAt.prodMk (hq' t hct).continuousAt).continuousWithinAt
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let K : NNReal := ⟨1 + max |a| |b| + 6 * R ^ 2, by positivity⟩
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p ↦ (p.2, t * p.1 + 2 * p.1 ^ 3)
  have hv_lip : ∀ t ∈ Set.Ioo a b, LipschitzOnWith K (v t) (Metric.closedBall (0 : ℝ × ℝ) R) := by
    intro t ht
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p₁ hp₁ p₂ hp₂
    have hp₁_le : |p₁.1| ≤ R := by
      have h1 : ‖p₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp₁
      exact (le_max_left ‖p₁.1‖ ‖p₁.2‖).trans h1
    have hp₂_le : |p₂.1| ≤ R := by
      have h2 : ‖p₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp₂
      exact (le_max_left ‖p₂.1‖ ‖p₂.2‖).trans h2
    have ht_abs : |t| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
      change (1 : ℝ) ≤ 1 + max |a| |b| + 6 * R ^ 2
      have : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
      nlinarith
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · calc dist p₁.2 p₂.2 ≤ dist p₁ p₂ := le_max_right _ _
        _ ≤ (K : ℝ) * dist p₁ p₂ := le_mul_of_one_le_left dist_nonneg hK_ge1
    · rw [Real.dist_eq]
      have hfac : (t * p₁.1 + 2 * p₁.1 ^ 3) - (t * p₂.1 + 2 * p₂.1 ^ 3) =
          (t + 2 * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2)) * (p₁.1 - p₂.1) := by ring
      have hcoef : |t + 2 * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2)| ≤ (K : ℝ) := by
        have htri : |p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2| ≤ 3 * R ^ 2 := by
          calc |p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2|
              ≤ |p₁.1 ^ 2 + p₁.1 * p₂.1| + |p₂.1 ^ 2| := abs_add_le _ _
            _ ≤ |p₁.1 ^ 2| + |p₁.1 * p₂.1| + |p₂.1 ^ 2| :=
                add_le_add (abs_add_le _ _) le_rfl
            _ = |p₁.1| ^ 2 + |p₁.1| * |p₂.1| + |p₂.1| ^ 2 := by
                rw [abs_pow, abs_mul, abs_pow]
            _ ≤ R ^ 2 + R * R + R ^ 2 := by
                nlinarith [abs_nonneg p₁.1, abs_nonneg p₂.1]
            _ = 3 * R ^ 2 := by ring
        calc |t + 2 * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2)|
            ≤ |t| + |2 * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2)| := abs_add_le _ _
          _ = |t| + 2 * |p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ max |a| |b| + 2 * (3 * R ^ 2) := by linarith
          _ ≤ (K : ℝ) := by
              change max |a| |b| + 2 * (3 * R ^ 2) ≤ 1 + max |a| |b| + 6 * R ^ 2
              linarith
      rw [hfac, abs_mul]
      calc |t + 2 * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2)| * |p₁.1 - p₂.1|
          ≤ (K : ℝ) * |p₁.1 - p₂.1| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        _ = (K : ℝ) * dist p₁.1 p₂.1 := by rw [Real.dist_eq]
        _ ≤ (K : ℝ) * dist p₁ p₂ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (NNReal.coe_nonneg K)
  have hf_sol : ∀ t ∈ Set.Ioo a b,
      HasDerivAt f (v t (f t)) t ∧ f t ∈ Metric.closedBall (0 : ℝ × ℝ) R := fun t ht ↦ by
    have hct : c < t := hca.trans ht.1
    refine ⟨(hq t hct).prodMk (hq' t hct), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₀ t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left R₀ 1)
  have hg_sol : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) (v t (0, 0)) t ∧
        ((0 : ℝ), (0 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) R := fun t _ ↦ by
    refine ⟨?_, ?_⟩
    · have hv0 : v t (0, 0) = (0, 0) := by dsimp only [v]; ext <;> ring
      rw [hv0]
      exact hasDerivAt_const t ((0 : ℝ), (0 : ℝ))
    · rw [Metric.mem_closedBall]
      change dist (0 : ℝ × ℝ) 0 ≤ R
      rw [dist_self]
      exact hR_pos.le
  have huniq := ODE_solution_unique_of_mem_Ioo hv_lip hs₀_mem hf_sol hg_sol
    (by dsimp only [f]; ext <;> assumption)
  exact congrArg Prod.fst (huniq ht'_mem)

private lemma pos_of_nonneg_airyq {lam c : ℝ} (hlam : 0 < lam)
    (hrad : ∀ s > c, lam * airyOpNorm s < 1)
    (hnn : ∀ s > c, 0 ≤ airyq lam s) :
    ∀ s > c, 0 < airyq lam s := by
  intro s₀ hs₀
  by_contra hle
  push Not at hle
  have hz : airyq lam s₀ = 0 := le_antisymm hle (hnn s₀ hs₀)
  have hmin : IsLocalMin (airyq lam) s₀ := by
    filter_upwards [Ioi_mem_nhds hs₀] with s hs
    rw [hz]
    exact hnn s hs
  have hz' : deriv (airyq lam) s₀ = 0 := hmin.deriv_eq_zero
  have hq : ∀ t > c, HasDerivAt (airyq lam) (deriv (airyq lam) t) t := fun t ht ↦ by
    have hrad_abs : |lam| * airyOpNorm t < 1 := by rw [abs_of_pos hlam]; exact hrad t ht
    have hd := hasDerivAt_airyq hlam.le hrad_abs
    rw [hd.deriv]
    exact hd
  have hq' : ∀ t > c, HasDerivAt (deriv (airyq lam))
      (t * airyq lam t + 2 * airyq lam t ^ 3) t := fun t ht ↦ by
    have hrad_abs : |lam| * airyOpNorm t < 1 := by rw [abs_of_pos hlam]; exact hrad t ht
    exact hasDerivAt_deriv_airyq hlam.le hrad_abs
  have hall0 := eq_zero_of_painleveII_zero hs₀ hq hq' hz hz'
  obtain ⟨S₀, _, hpos⟩ := exists_airyq_pos_uniform lam
  have h1 : 0 < airyq lam (max c S₀ + 1) :=
    (hpos hlam le_rfl (by linarith [le_max_right c S₀])).2
  have h0 : airyq lam (max c S₀ + 1) = 0 := hall0 _ (by linarith [le_max_left c S₀])
  linarith

/-! ### Last-crossing helper and positivity for `airyBlowupPoint lam ≥ 0` -/

private lemma exists_last_le_of_continuous {f : ℝ → ℝ} {lo hi thresh x : ℝ}
    (hf : ContinuousOn f (Set.Ioo lo hi))
    (hx : x ∈ Set.Ioo lo hi) (hfx : f x < thresh)
    (hright : ∃ η > 0, ∀ t ∈ Set.Ioo (hi - η) hi, thresh < f t) :
    ∃ x₀ ∈ Set.Ioo lo hi, f x₀ = thresh ∧ ∀ t ∈ Set.Ioo x₀ hi, thresh < f t := by
  let E : Set ℝ := {t ∈ Set.Ioo lo hi | f t ≤ thresh}
  have hxE : x ∈ E := ⟨hx, hfx.le⟩
  have hEne : E.Nonempty := ⟨x, hxE⟩
  have hEbdd : BddAbove E := ⟨hi, fun t ht ↦ ht.1.2.le⟩
  obtain ⟨η, hη, hη_gt⟩ := hright
  have hupper : ∀ t ∈ E, t ≤ hi - η := fun t ht ↦ by
    by_contra hlt
    push Not at hlt
    have := hη_gt t ⟨hlt, ht.1.2⟩
    linarith [ht.2]
  let x₀ : ℝ := sSup E
  have hlo : lo < x₀ := hx.1.trans_le (le_csSup hEbdd hxE)
  have hhi : x₀ < hi := (csSup_le hEne hupper).trans_lt (by linarith)
  have hx₀ : x₀ ∈ Set.Ioo lo hi := ⟨hlo, hhi⟩
  have hf_at : ContinuousAt f x₀ := hf.continuousAt (Ioo_mem_nhds hlo hhi)
  have hgt : ∀ t ∈ Set.Ioo x₀ hi, thresh < f t := fun t ht ↦ by
    by_contra hle
    push Not at hle
    have htE : t ∈ E := ⟨⟨hlo.trans ht.1, ht.2⟩, hle⟩
    exact absurd (le_csSup hEbdd htE) (not_le_of_gt ht.1)
  have hfx₀_le : f x₀ ≤ thresh := by
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hf_at.eventually (lt_mem_nhds hlt))
    obtain ⟨t, htE, hxt⟩ := (lt_csSup_iff hEbdd hEne).mp (by linarith : x₀ - δ < sSup E)
    have ht_le : t ≤ x₀ := le_csSup hEbdd htE
    have hdist : dist t x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    linarith [hball hdist, htE.2]
  have hfx₀_ge : thresh ≤ f x₀ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hf_at.eventually (gt_mem_nhds hlt))
    let t : ℝ := x₀ + min (δ / 2) ((hi - x₀) / 2)
    have ht_mem : t ∈ Set.Ioo x₀ hi := by
      dsimp only [t]
      refine ⟨by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hhi))],
        by linarith [min_le_right (δ / 2) ((hi - x₀) / 2)]⟩
    have hdist : dist t x₀ < δ := by
      dsimp only [t]
      rw [Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (lt_min (half_pos hδ) (half_pos (sub_pos.mpr hhi)))]
      linarith [min_le_left (δ / 2) ((hi - x₀) / 2)]
    linarith [hball hdist, hgt t ht_mem]
  exact ⟨x₀, hx₀, le_antisymm hfx₀_le hfx₀_ge, hgt⟩

private lemma continuousOn_airyq_of_gt {lam c : ℝ} (hlam : 0 < lam)
    (hrad : ∀ s > c, lam * airyOpNorm s < 1) :
    ContinuousOn (airyq lam) (Set.Ioi c) := fun s hs ↦ by
  have hrad_abs : |lam| * airyOpNorm s < 1 := by rw [abs_of_pos hlam]; exact hrad s hs
  exact (hasDerivAt_airyq hlam.le hrad_abs).continuousAt.continuousWithinAt

private lemma continuousOn_deriv_airyq_of_gt {lam c : ℝ} (hlam : 0 < lam)
    (hrad : ∀ s > c, lam * airyOpNorm s < 1) :
    ContinuousOn (deriv (airyq lam)) (Set.Ioi c) := fun s hs ↦ by
  have hrad_abs : |lam| * airyOpNorm s < 1 := by rw [abs_of_pos hlam]; exact hrad s hs
  exact (hasDerivAt_deriv_airyq hlam.le hrad_abs).continuousAt.continuousWithinAt

private lemma airyq_pos_of_airyBlowupPoint_nonneg {lam : ℝ} (hlam : 1 < lam)
    (hbp : 0 ≤ airyBlowupPoint lam) :
    ∀ s > airyBlowupPoint lam, 0 < airyq lam s := by
  have hlam0 : 0 < lam := by linarith
  have hrad : ∀ s > airyBlowupPoint lam, lam * airyOpNorm s < 1 :=
    fun s hs ↦ (mul_airyOpNorm_lt_one_iff hlam).mpr hs
  refine pos_of_nonneg_airyq hlam0 hrad (fun x hx ↦ ?_)
  by_contra hlt
  push Not at hlt
  obtain ⟨S₀, _, hpos⟩ := exists_airyq_pos_uniform lam
  let M : ℝ := max x S₀ + 1
  have hx_lt_M : x < M := by dsimp only [M]; linarith [le_max_left x S₀]
  have hM_pos : ∀ s ≥ M, 0 < airyq lam s := fun s hs ↦
    (hpos hlam0 le_rfl (by dsimp only [M] at hs; linarith [le_max_right x S₀])).2
  have hright : ∃ η > 0, ∀ t ∈ Set.Ioo (M - η) M, 0 < airyq lam t := by
    have hcontM : ContinuousAt (airyq lam) M :=
      (continuousOn_airyq_of_gt hlam0 hrad).continuousAt
        (Ioi_mem_nhds (hx.trans hx_lt_M))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcontM.eventually (lt_mem_nhds (hM_pos M le_rfl)))
    refine ⟨η, hη, fun t ht ↦ hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨x₀, hx₀, hqx₀, hgt_Ioo⟩ := exists_last_le_of_continuous
    ((continuousOn_airyq_of_gt hlam0 hrad).mono Set.Ioo_subset_Ioi_self)
    ⟨hx, hx_lt_M⟩ hlt hright
  have hgt_all : ∀ t > x₀, 0 < airyq lam t := fun t ht ↦ by
    rcases lt_or_ge t M with hltM | hgeM
    · exact hgt_Ioo t ⟨ht, hltM⟩
    · exact hM_pos t hgeM
  have hq'_strictMono : StrictMonoOn (deriv (airyq lam)) (Set.Ici x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x₀)
      ((continuousOn_deriv_airyq_of_gt hlam0 hrad).mono
        (Set.Ici_subset_Ioi.mpr hx₀.1)) ?_
    intro t ht
    rw [interior_Ici] at ht
    have hrad_t : |lam| * airyOpNorm t < 1 := by
      rw [abs_of_pos hlam0]; exact hrad t (hx₀.1.trans ht)
    rw [deriv_deriv_airyq_eq hlam0.le hrad_t]
    have ht_pos : 0 < t := lt_of_le_of_lt hbp (hx₀.1.trans ht)
    have hqt_pos : 0 < airyq lam t := hgt_all t ht
    nlinarith [sq_nonneg (airyq lam t)]
  have hq'_neg : ∀ t > x₀, deriv (airyq lam) t < 0 := fun t ht ↦ by
    by_contra hge
    push Not at hge
    have hq_inc : StrictMonoOn (airyq lam) (Set.Ici t) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici t)
        ((continuousOn_airyq_of_gt hlam0 hrad).mono
          (Set.Ici_subset_Ioi.mpr (hx₀.1.trans ht))) ?_
      intro u hu
      rw [interior_Ici] at hu
      exact hge.trans_lt (hq'_strictMono ht.le (ht.trans hu).le hu)
    have hqt1_pos : 0 < airyq lam (t + 1) := hgt_all (t + 1) (by linarith)
    have hev := (tendsto_airyq_atTop hlam0.le).eventually (gt_mem_nhds hqt1_pos)
    obtain ⟨R, hR⟩ := eventually_atTop.mp hev
    let u : ℝ := max R (t + 2)
    have hu_lt : airyq lam u < airyq lam (t + 1) := hR u (le_max_left R (t + 2))
    have ht1_mem : t + 1 ∈ Set.Ici t := by rw [Set.mem_Ici]; linarith
    have hu_mem : u ∈ Set.Ici t := by
      rw [Set.mem_Ici]; dsimp only [u]; linarith [le_max_right R (t + 2)]
    have ht1_lt_u : t + 1 < u := by
      dsimp only [u]; linarith [le_max_right R (t + 2)]
    have hu_gt : airyq lam (t + 1) < airyq lam u := hq_inc ht1_mem hu_mem ht1_lt_u
    linarith
  have hq_dec : StrictAntiOn (airyq lam) (Set.Ici x₀) :=
    strictAntiOn_of_deriv_neg (convex_Ici x₀)
      ((continuousOn_airyq_of_gt hlam0 hrad).mono (Set.Ici_subset_Ioi.mpr hx₀.1))
      (fun t ht ↦ by rw [interior_Ici] at ht; exact hq'_neg t ht)
  have h1 : airyq lam (x₀ + 1) < airyq lam x₀ :=
    hq_dec (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have h2 : 0 < airyq lam (x₀ + 1) := hgt_all (x₀ + 1) (by linarith)
  linarith

/-! ### Connectedness barrier on `(1, ∞)` -/

private def airyPosSet : Set ℝ :=
  {lam ∈ Set.Ioi (1 : ℝ) | ∀ s > airyBlowupPoint lam, 0 < airyq lam s}

private lemma airyPosSet_nonempty : airyPosSet.Nonempty := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (tendsto_airyBlowupPoint_atTop.eventually (eventually_ge_atTop (0 : ℝ)))
  let lam : ℝ := max L 2
  have hlam1 : 1 < lam := by dsimp only [lam]; linarith [le_max_right L 2]
  have hbp : 0 ≤ airyBlowupPoint lam := hL lam (le_max_left L 2)
  exact ⟨lam, hlam1, airyq_pos_of_airyBlowupPoint_nonneg hlam1 hbp⟩

private lemma closure_airyPosSet_inter_subset :
    closure airyPosSet ∩ Set.Ioi (1 : ℝ) ⊆ airyPosSet := by
  intro lam ⟨hclos, hlam1⟩
  have hlam0 : 0 < lam := by linarith [Set.mem_Ioi.mp hlam1]
  have hrad : ∀ s > airyBlowupPoint lam, lam * airyOpNorm s < 1 :=
    fun s hs ↦ (mul_airyOpNorm_lt_one_iff hlam1).mpr hs
  refine ⟨hlam1, pos_of_nonneg_airyq hlam0 hrad (fun s hs ↦ ?_)⟩
  by_contra hlt
  push Not at hlt
  have hrad_abs : |lam| * airyOpNorm s < 1 := by rw [abs_of_pos hlam0]; exact hrad s hs
  have hcont_q : ContinuousAt (fun lam' : ℝ ↦ airyq lam' s) lam :=
    (continuousAt_airyq (p := (lam, s)) hrad_abs).comp (f := fun lam' : ℝ ↦ (lam', s))
      (continuousAt_id.prodMk continuousAt_const)
  have hcont_bp : ContinuousAt airyBlowupPoint lam :=
    continuousOn_airyBlowupPoint.continuousAt (Ioi_mem_nhds hlam1)
  have hev : ∀ᶠ lam' in 𝓝 lam,
      1 < lam' ∧ airyBlowupPoint lam' < s ∧ airyq lam' s < 0 :=
    (eventually_gt_nhds hlam1).and ((hcont_bp.eventually (gt_mem_nhds hs)).and
      (hcont_q.eventually (gt_mem_nhds hlt)))
  obtain ⟨lam', ⟨_, hbp', hq'⟩, hlam'S⟩ := mem_closure_iff_nhds.mp hclos _ hev
  linarith [hlam'S.2 s hbp']

private lemma exists_gt_of_blowup_barrier {lam₀ B : ℝ} (hlam₀ : 1 < lam₀)
    (hpos : ∀ s > airyBlowupPoint lam₀, 0 < airyq lam₀ s) :
    ∃ a > airyBlowupPoint lam₀, B < airyq lam₀ a := by
  let s₀ : ℝ := airyBlowupPoint lam₀
  let s_hi : ℝ := s₀ + 1 / 2
  have hlam₀0 : 0 < lam₀ := by linarith
  have hrad_hi : lam₀ * airyOpNorm s_hi < 1 :=
    (mul_airyOpNorm_lt_one_iff hlam₀).mpr (by dsimp only [s_hi]; linarith)
  by_contra hle
  push Not at hle
  have hB0 : 0 ≤ B := (hpos s_hi (by dsimp only [s_hi]; linarith)).le.trans
    (hle s_hi (by dsimp only [s_hi]; linarith))
  have hint_hi : IntegrableOn (fun x : ℝ ↦ (x - s₀) * airyq lam₀ x ^ 2) (Set.Ioi s_hi) volume := by
    have hfun : (fun x : ℝ ↦ (x - s₀) * airyq lam₀ x ^ 2) =
        fun x : ℝ ↦ x * airyq lam₀ x ^ 2 - s₀ * airyq lam₀ x ^ 2 :=
      funext fun x ↦ sub_mul x s₀ (airyq lam₀ x ^ 2)
    rw [hfun]
    exact (integrableOn_mul_airyq_sq hlam₀0.le hrad_hi).sub
      ((integrableOn_airyq_sq hlam₀0.le hrad_hi).const_mul s₀)
  let I_tail : ℝ := ∫ x in Set.Ioi s_hi, (x - s₀) * airyq lam₀ x ^ 2
  let ε : ℝ := Real.exp (-(B ^ 2 + I_tail + 1))
  have hε : 0 < ε := Real.exp_pos _
  have hcont_f : ContinuousAt (fun s : ℝ ↦ 1 - lam₀ * airyOpNorm s) s₀ :=
    continuousAt_const.sub (continuousAt_const.mul continuous_airyOpNorm.continuousAt)
  have hf0 : 1 - lam₀ * airyOpNorm s₀ = 0 := by
    dsimp only [s₀]
    rw [airyOpNorm_airyBlowupPoint hlam₀, mul_inv_cancel₀ hlam₀0.ne', sub_self]
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont_f.eventually (show ∀ᶠ y in 𝓝 (1 - lam₀ * airyOpNorm s₀), y ∈ Metric.ball 0 ε by
      rw [hf0]; exact Metric.ball_mem_nhds 0 hε))
  let s : ℝ := s₀ + min (1 / 4) (η / 2)
  have hs_gt : s₀ < s := by
    dsimp only [s]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hη)]
  have hs_lt : s < s_hi := by
    dsimp only [s, s_hi]; linarith [min_le_left (1 / 4 : ℝ) (η / 2)]
  have hrad_s : lam₀ * airyOpNorm s < 1 := (mul_airyOpNorm_lt_one_iff hlam₀).mpr hs_gt
  have hdist_s : dist s s₀ < η := by
    dsimp only [s]
    rw [Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hη))]
    linarith [min_le_right (1 / 4 : ℝ) (η / 2)]
  have hfs_lt : 1 - lam₀ * airyOpNorm s < ε := by
    have h1 : 1 - lam₀ * airyOpNorm s ∈ Metric.ball 0 ε := hball hdist_s
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at h1
    exact h1
  have hlog_gt : B ^ 2 + I_tail + 1 < -Real.log (1 - lam₀ * airyOpNorm s) := by
    have h1 := (Real.log_lt_iff_lt_exp (by linarith : 0 < 1 - lam₀ * airyOpNorm s)).mpr hfs_lt
    linarith
  have hdet_eq : -airyGUELogDet lam₀ s = ∫ x in Set.Ioi s, (x - s) * airyq lam₀ x ^ 2 := by
    rw [airyGUELogDet_eq_neg_integral hlam₀0.le hrad_s, neg_neg]
  have hint_s : IntegrableOn (fun x : ℝ ↦ (x - s) * airyq lam₀ x ^ 2) (Set.Ioi s) volume := by
    have hfun : (fun x : ℝ ↦ (x - s) * airyq lam₀ x ^ 2) =
        fun x : ℝ ↦ x * airyq lam₀ x ^ 2 - s * airyq lam₀ x ^ 2 :=
      funext fun x ↦ sub_mul x s (airyq lam₀ x ^ 2)
    rw [hfun]
    exact (integrableOn_mul_airyq_sq hlam₀0.le hrad_s).sub
      ((integrableOn_airyq_sq hlam₀0.le hrad_s).const_mul s)
  have hsplit : ∫ x in Set.Ioi s, (x - s) * airyq lam₀ x ^ 2 =
      (∫ x in Set.Ioc s s_hi, (x - s) * airyq lam₀ x ^ 2) +
        ∫ x in Set.Ioi s_hi, (x - s) * airyq lam₀ x ^ 2 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hs_lt.le]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_s.mono_set (Set.Ioc_subset_Ioi_self)) (hint_s.mono_set (Set.Ioi_subset_Ioi hs_lt.le))
  have hpart1 : ∫ x in Set.Ioc s s_hi, (x - s) * airyq lam₀ x ^ 2 ≤ B ^ 2 := by
    calc ∫ x in Set.Ioc s s_hi, (x - s) * airyq lam₀ x ^ 2
        ≤ ∫ _ in Set.Ioc s s_hi, B ^ 2 := by
          refine setIntegral_mono_on (hint_s.mono_set Set.Ioc_subset_Ioi_self)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_ne_top))
            measurableSet_Ioc fun x hx ↦ ?_
          have hxs₀ : s₀ < x := hs_gt.trans hx.1
          have hq_nn : 0 ≤ airyq lam₀ x := (hpos x hxs₀).le
          have hq_le : airyq lam₀ x ≤ B := hle x hxs₀
          have hq_sq : airyq lam₀ x ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hq_nn hq_le 2
          have hxm_le : x - s ≤ 1 := by dsimp only [s_hi] at hx; linarith [hx.2, hs_gt]
          calc (x - s) * airyq lam₀ x ^ 2
              ≤ 1 * B ^ 2 := mul_le_mul hxm_le hq_sq (sq_nonneg _) zero_le_one
            _ = B ^ 2 := one_mul _
      _ = (s_hi - s) * B ^ 2 := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      _ ≤ 1 * B ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [s_hi]; linarith) (sq_nonneg _)
      _ = B ^ 2 := one_mul _
  have hpart2 : ∫ x in Set.Ioi s_hi, (x - s) * airyq lam₀ x ^ 2 ≤ I_tail := by
    refine setIntegral_mono_on (hint_s.mono_set (Set.Ioi_subset_Ioi hs_lt.le)) hint_hi
      measurableSet_Ioi fun x _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hbd_log := neg_log_one_sub_le_neg_airyGUELogDet hlam₀0 hrad_s
  linarith

private lemma exists_decreasing_barrier_point {lam₀ B : ℝ} (hlam₀ : 1 < lam₀) (hB : 0 < B)
    (hpos : ∀ s > airyBlowupPoint lam₀, 0 < airyq lam₀ s) :
    ∃ s₁ > airyBlowupPoint lam₀, B < airyq lam₀ s₁ ∧ deriv (airyq lam₀) s₁ < 0 := by
  have hlam₀0 : 0 < lam₀ := by linarith
  have hrad : ∀ s > airyBlowupPoint lam₀, lam₀ * airyOpNorm s < 1 :=
    fun s hs ↦ (mul_airyOpNorm_lt_one_iff hlam₀).mpr hs
  obtain ⟨a, ha_gt, ha_B⟩ := exists_gt_of_blowup_barrier (B := B) hlam₀ hpos
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_airyq_atTop hlam₀0.le).eventually (gt_mem_nhds hB))
  let b : ℝ := max R (a + 1)
  have hab : a < b := by dsimp only [b]; linarith [le_max_right R (a + 1)]
  have hb_B : airyq lam₀ b < B := hR b (le_max_left R (a + 1))
  let E : Set ℝ := {x ∈ Set.Icc a b | airyq lam₀ x ≤ B}
  have hEne : E.Nonempty := ⟨b, ⟨hab.le, le_rfl⟩, hb_B.le⟩
  have hEbdd : BddBelow E := ⟨a, fun x hx ↦ hx.1.1⟩
  let c : ℝ := sInf E
  have hcont_Icc : ContinuousOn (airyq lam₀) (Set.Icc a b) :=
    (continuousOn_airyq_of_gt hlam₀0 hrad).mono (fun x hx ↦ ha_gt.trans_le hx.1)
  have hc_gt_a : a < c := by
    have hcont_a : ContinuousAt (airyq lam₀) a :=
      (continuousOn_airyq_of_gt hlam₀0 hrad).continuousAt (Ioi_mem_nhds ha_gt)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont_a.eventually (lt_mem_nhds ha_B))
    have hlow : ∀ x ∈ E, a + min (δ / 2) (b - a) ≤ x := fun x hx ↦ by
      by_contra hlt
      push Not at hlt
      have hdist : dist x a < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.1)]
        linarith [min_le_left (δ / 2) (b - a)]
      linarith [hball hdist, hx.2]
    exact lt_of_lt_of_le (by linarith [lt_min (half_pos hδ) (sub_pos.mpr hab)])
      (le_csInf hEne hlow)
  have hc_le_b : c ≤ b := csInf_le hEbdd ⟨⟨hab.le, le_rfl⟩, hb_B.le⟩
  have hc_gt : airyBlowupPoint lam₀ < c := ha_gt.trans hc_gt_a
  have hcont_c : ContinuousAt (airyq lam₀) c :=
    (continuousOn_airyq_of_gt hlam₀0 hrad).continuousAt (Ioi_mem_nhds hc_gt)
  have hqc_le : airyq lam₀ c ≤ B := by
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont_c.eventually (lt_mem_nhds hlt))
    obtain ⟨x, hxE, hxc⟩ := (csInf_lt_iff hEbdd hEne).mp (by linarith : sInf E < c + δ)
    have hcx : c ≤ x := csInf_le hEbdd hxE
    have hdist : dist x c < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcx)]
      linarith
    linarith [hball hdist, hxE.2]
  have hgt_Ioo : ∀ x ∈ Set.Ioo a c, B < airyq lam₀ x := fun x hx ↦ by
    by_contra hle
    push Not at hle
    have hxE : x ∈ E := ⟨⟨hx.1.le, hx.2.le.trans hc_le_b⟩, hle⟩
    exact absurd (csInf_le hEbdd hxE) (not_le_of_gt hx.2)
  have hderiv_Ioo : ∀ x ∈ Set.Ioo a c, HasDerivAt (airyq lam₀) (deriv (airyq lam₀) x) x :=
    fun x hx ↦ by
      have hrad_x : |lam₀| * airyOpNorm x < 1 := by
        rw [abs_of_pos hlam₀0]; exact hrad x (ha_gt.trans hx.1)
      have hd := hasDerivAt_airyq hlam₀0.le hrad_x
      rw [hd.deriv]
      exact hd
  obtain ⟨s₁, hs₁_mem, hs₁_slope⟩ := exists_hasDerivAt_eq_slope (airyq lam₀) (deriv (airyq lam₀))
    hc_gt_a (hcont_Icc.mono (Set.Icc_subset_Icc_right hc_le_b)) hderiv_Ioo
  refine ⟨s₁, ha_gt.trans hs₁_mem.1, hgt_Ioo s₁ hs₁_mem, ?_⟩
  rw [hs₁_slope]
  exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hc_gt_a)

private lemma isOpen_airyPosSet : IsOpen airyPosSet := by
  rw [Metric.isOpen_iff]
  intro lam₀ hlam₀S
  obtain ⟨hlam₀ : 1 < lam₀, hpos₀⟩ := hlam₀S
  let s₀ : ℝ := airyBlowupPoint lam₀
  let s_min : ℝ := s₀ - 1
  let B : ℝ := Real.sqrt (max 0 (-s_min) + 1)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by linarith [le_max_left (0 : ℝ) (-s_min)])
  have hB_sq : B ^ 2 = max 0 (-s_min) + 1 :=
    Real.sq_sqrt (by linarith [le_max_left (0 : ℝ) (-s_min)])
  obtain ⟨s₁, hs₁_gt, hs₁_B, hs₁_deriv⟩ := exists_decreasing_barrier_point hlam₀ hB_pos hpos₀
  obtain ⟨S₀, _, hunif⟩ := exists_airyq_pos_uniform (lam₀ + 1)
  let M : ℝ := max (s₁ + 1) S₀
  have hs₁_le_M : s₁ ≤ M := by dsimp only [M]; linarith [le_max_left (s₁ + 1) S₀]
  -- Choose `r > 0` keeping `lam ∈ (1, lam₀ + 1]` and `s_min < airyBlowupPoint lam < s₁`.
  have hcont_bp : ContinuousAt airyBlowupPoint lam₀ :=
    continuousOn_airyBlowupPoint.continuousAt (Ioi_mem_nhds hlam₀)
  have hbp_ev : ∀ᶠ lam in 𝓝 lam₀, s_min < airyBlowupPoint lam ∧ airyBlowupPoint lam < s₁ :=
    (hcont_bp.eventually (lt_mem_nhds (by dsimp only [s_min]; linarith))).and
      (hcont_bp.eventually (gt_mem_nhds hs₁_gt))
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp hbp_ev
  let r : ℝ := min (min (r₀ / 2) 1) ((lam₀ - 1) / 2)
  have hr_pos : 0 < r :=
    lt_min (lt_min (half_pos hr₀) zero_lt_one) (half_pos (sub_pos.mpr hlam₀))
  have hr_mem : ∀ lam ∈ Metric.closedBall lam₀ r,
      1 < lam ∧ lam ≤ lam₀ + 1 ∧ s_min < airyBlowupPoint lam ∧ airyBlowupPoint lam < s₁ := by
    intro lam hlam
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hlam
    have h1 : 1 < lam := by
      linarith [hlam.1, min_le_right (min (r₀ / 2) 1) ((lam₀ - 1) / 2)]
    have h2 : lam ≤ lam₀ + 1 := by
      have hr_le1 : r ≤ 1 :=
        (min_le_left (min (r₀ / 2) 1) ((lam₀ - 1) / 2)).trans (min_le_right (r₀ / 2) 1)
      linarith [hlam.2]
    have hdist : dist lam lam₀ < r₀ := by
      have hr_le : r ≤ r₀ / 2 :=
        (min_le_left (min (r₀ / 2) 1) ((lam₀ - 1) / 2)).trans (min_le_left (r₀ / 2) 1)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    exact ⟨h1, h2, hr₀_ball hdist⟩
  -- Uniform positivity on the compact box `closedBall lam₀ r ×ˢ [s₁, M]`.
  let K : Set (ℝ × ℝ) := Metric.closedBall lam₀ r ×ˢ Set.Icc s₁ M
  have hK_cpt : IsCompact K := (isCompact_closedBall lam₀ r).prod isCompact_Icc
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ airyq p.1 p.2) K := fun p hp ↦ by
    obtain ⟨h1, _, _, hbp_lt⟩ := hr_mem p.1 hp.1
    have hrad : |p.1| * airyOpNorm p.2 < 1 := by
      rw [abs_of_pos (by linarith)]
      exact (mul_airyOpNorm_lt_one_iff h1).mpr (hbp_lt.trans_le hp.2.1)
    exact (continuousAt_airyq hrad).continuousWithinAt
  have hmid_cont : ContinuousOn (airyq lam₀) (Set.Icc s₁ M) :=
    (continuousOn_airyq_of_gt (by linarith)
      (fun s hs ↦ (mul_airyOpNorm_lt_one_iff hlam₀).mpr hs)).mono
      (fun s hs ↦ hs₁_gt.trans_le hs.1)
  obtain ⟨s_min_pt, hs_min_pt, hs_min_le⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hs₁_le_M) hmid_cont
  let m : ℝ := airyq lam₀ s_min_pt
  have hm_pos : 0 < m := hpos₀ s_min_pt (hs₁_gt.trans_le hs_min_pt.1)
  have hK_uc := hK_cpt.uniformContinuousOn_of_continuous hK_cont
  rw [Metric.uniformContinuousOn_iff] at hK_uc
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := hK_uc (m / 2) (half_pos hm_pos)
  -- Pointwise continuity at `(lam₀, s₁)` for `airyq` and `deriv airyq = airyp - airyU * airyq`.
  have hrad_s₁ : |lam₀| * airyOpNorm s₁ < 1 := by
    rw [abs_of_pos (by linarith)]; exact (mul_airyOpNorm_lt_one_iff hlam₀).mpr hs₁_gt
  have hcont_q1 : ContinuousAt (fun lam : ℝ ↦ airyq lam s₁) lam₀ :=
    (continuousAt_airyq (p := (lam₀, s₁)) hrad_s₁).comp (f := fun lam : ℝ ↦ (lam, s₁))
      (continuousAt_id.prodMk continuousAt_const)
  have hcont_dq1 : ContinuousAt
      (fun lam : ℝ ↦ airyp lam s₁ - airyU lam s₁ * airyq lam s₁) lam₀ :=
    ((continuousAt_airyp (p := (lam₀, s₁)) hrad_s₁).comp (f := fun lam : ℝ ↦ (lam, s₁))
      (continuousAt_id.prodMk continuousAt_const)).sub
      (((continuousAt_airyU (p := (lam₀, s₁)) hrad_s₁).comp (f := fun lam : ℝ ↦ (lam, s₁))
        (continuousAt_id.prodMk continuousAt_const)).mul hcont_q1)
  have hdq1_neg : airyp lam₀ s₁ - airyU lam₀ s₁ * airyq lam₀ s₁ < 0 := by
    rwa [← deriv_airyq_eq (by linarith) hrad_s₁]
  obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_q1.eventually (lt_mem_nhds hs₁_B)).and (hcont_dq1.eventually (gt_mem_nhds hdq1_neg)))
  let δ : ℝ := min (min r δ₁) δ₂
  refine ⟨δ, lt_min (lt_min hr_pos hδ₁) hδ₂, fun lam hlam_ball ↦ ?_⟩
  rw [Metric.mem_ball] at hlam_ball
  have hlam_r : lam ∈ Metric.closedBall lam₀ r := by
    rw [Metric.mem_closedBall]
    exact hlam_ball.le.trans ((min_le_left _ _).trans (min_le_left r δ₁))
  obtain ⟨hlam1, hlam_hi, hbp_min, hbp_s₁⟩ := hr_mem lam hlam_r
  have hlam0 : 0 < lam := by linarith
  have hrad_lam : ∀ s > airyBlowupPoint lam, lam * airyOpNorm s < 1 :=
    fun s hs ↦ (mul_airyOpNorm_lt_one_iff hlam1).mpr hs
  obtain ⟨hqs₁_B, hdqs₁_raw⟩ := hδ₂_ball (hlam_ball.trans_le (min_le_right _ _))
  have hdqs₁ : deriv (airyq lam) s₁ < 0 := by
    have hrad_s₁' : |lam| * airyOpNorm s₁ < 1 := by
      rw [abs_of_pos hlam0]; exact hrad_lam s₁ hbp_s₁
    rwa [deriv_airyq_eq hlam0.le hrad_s₁']
  refine ⟨hlam1, fun s hs ↦ ?_⟩
  rcases lt_or_ge s s₁ with hs_left | hs_ge1
  · -- Left barrier on `(airyBlowupPoint lam, s₁)`: prove `airyq lam s₁ ≤ airyq lam s`.
    suffices hle : airyq lam s₁ ≤ airyq lam s by linarith
    by_contra hlt
    push Not at hlt
    have hright : ∃ η > 0, ∀ t ∈ Set.Ioo (s₁ - η) s₁, airyq lam s₁ < airyq lam t := by
      have hrad_s₁' : |lam| * airyOpNorm s₁ < 1 := by
        rw [abs_of_pos hlam0]; exact hrad_lam s₁ hbp_s₁
      have hd := hasDerivAt_airyq hlam0.le hrad_s₁'
      rw [← hd.deriv] at hd
      have hslope := hasDerivAt_iff_tendsto_slope.mp hd
      have hev := hslope.eventually (gt_mem_nhds hdqs₁)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨η, hη, fun t ht ↦ ?_⟩
      have hdist : dist t s₁ < η := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsl : slope (airyq lam) s₁ t < 0 := hball hdist ht.2.ne
      rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr ht.2), zero_mul] at hsl
      linarith
    obtain ⟨x₀, hx₀, hqx₀, hgt_Ioo⟩ := exists_last_le_of_continuous
      ((continuousOn_airyq_of_gt hlam0 hrad_lam).mono Set.Ioo_subset_Ioi_self)
      ⟨hs, hs_left⟩ hlt hright
    have hq'_inc : StrictMonoOn (deriv (airyq lam)) (Set.Icc x₀ s₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x₀ s₁)
        ((continuousOn_deriv_airyq_of_gt hlam0 hrad_lam).mono
          (fun t ht ↦ hx₀.1.trans_le ht.1)) ?_
      intro t ht
      rw [interior_Icc] at ht
      have hrad_t : |lam| * airyOpNorm t < 1 := by
        rw [abs_of_pos hlam0]; exact hrad_lam t (hx₀.1.trans ht.1)
      rw [deriv_deriv_airyq_eq hlam0.le hrad_t]
      have hqt_B : B < airyq lam t := hqs₁_B.trans (hgt_Ioo t ht)
      have hqt_pos : 0 < airyq lam t := hB_pos.trans hqt_B
      have ht_min : s_min < t := hbp_min.trans (hx₀.1.trans ht.1)
      have hsq : B ^ 2 < airyq lam t ^ 2 := by nlinarith
      have hfac : 0 < t + 2 * airyq lam t ^ 2 := by
        have h1 : -s_min ≤ max 0 (-s_min) := le_max_right 0 (-s_min)
        have h2 : 0 ≤ max 0 (-s_min) := le_max_left 0 (-s_min)
        linarith
      nlinarith
    have hq_dec : StrictAntiOn (airyq lam) (Set.Icc x₀ s₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x₀ s₁)
        ((continuousOn_airyq_of_gt hlam0 hrad_lam).mono (fun t ht ↦ hx₀.1.trans_le ht.1)) ?_
      intro t ht
      rw [interior_Icc] at ht
      exact (hq'_inc ⟨ht.1.le, ht.2.le⟩ ⟨hx₀.2.le, le_rfl⟩ ht.2).trans hdqs₁
    have hcontra := hq_dec ⟨le_rfl, hx₀.2.le⟩ ⟨hx₀.2.le, le_rfl⟩ hx₀.2
    linarith
  · rcases le_or_gt s M with hs_mid | hs_tail
    · -- Compact middle `[s₁, M]`.
      have hp1 : (lam, s) ∈ K := ⟨hlam_r, ⟨hs_ge1, hs_mid⟩⟩
      have hp2 : (lam₀, s) ∈ K := ⟨Metric.mem_closedBall_self hr_pos.le, ⟨hs_ge1, hs_mid⟩⟩
      have hdist : dist (lam, s) (lam₀, s) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hlam_ball.trans_le ((min_le_left _ _).trans (min_le_right r δ₁))
      have hclose := hδ₁_uc (lam, s) hp1 (lam₀, s) hp2 hdist
      rw [Real.dist_eq, abs_lt] at hclose
      have hm_le : m ≤ airyq lam₀ s := hs_min_le ⟨hs_ge1, hs_mid⟩
      linarith
    · -- Uniform tail `(M, ∞)`.
      have hs_S₀ : S₀ ≤ s := by
        dsimp only [M] at hs_tail; linarith [le_max_right (s₁ + 1) S₀]
      exact (hunif hlam0 hlam_hi hs_S₀).2

/-- For every `lam > 1` and `s > airyBlowupPoint lam`, `0 < airyq lam s`. -/
theorem airyq_pos_of_gt_one {lam s : ℝ} (hlam : 1 < lam) (hs : airyBlowupPoint lam < s) :
    0 < airyq lam s := by
  have hsub : Set.Ioi (1 : ℝ) ⊆ airyPosSet := by
    refine isPreconnected_Ioi.subset_left_of_subset_union isOpen_airyPosSet
      (isClosed_closure (s := airyPosSet)).isOpen_compl ?_ ?_ ?_
    · exact disjoint_compl_right.mono_left subset_closure
    · intro x hx
      by_cases hxc : x ∈ closure airyPosSet
      · exact Or.inl (closure_airyPosSet_inter_subset ⟨hxc, hx⟩)
      · exact Or.inr hxc
    · obtain ⟨lam₀, hlam₀⟩ := airyPosSet_nonempty
      exact ⟨lam₀, hlam₀.1, hlam₀⟩
  exact (hsub hlam).2 s hs

/-- Global strict positivity `0 < airyq 1 s` for all `s : ℝ`. -/
theorem airyq_one_pos (s : ℝ) : 0 < airyq 1 s := by
  have hnn : ∀ t : ℝ, 0 ≤ airyq 1 t := fun t ↦ by
    by_contra hlt
    push Not at hlt
    have hrad1 : |(1 : ℝ)| * airyOpNorm t < 1 := by
      rw [abs_one, one_mul]; exact airyOpNorm_lt_one t
    have hcont_q : ContinuousAt (fun lam : ℝ ↦ airyq lam t) 1 :=
      (continuousAt_airyq (p := (1, t)) hrad1).comp (f := fun lam : ℝ ↦ (lam, t))
        (continuousAt_id.prodMk continuousAt_const)
    have hcont_r : ContinuousAt (fun lam : ℝ ↦ lam * airyOpNorm t) 1 :=
      continuousAt_id.mul continuousAt_const
    have hrad1' : (1 : ℝ) * airyOpNorm t < 1 := by rw [one_mul]; exact airyOpNorm_lt_one t
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hcont_q.eventually (gt_mem_nhds hlt)).and (hcont_r.eventually (gt_mem_nhds hrad1')))
    let lam : ℝ := 1 + δ / 2
    have hdist : dist lam 1 < δ := by
      dsimp only [lam]
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith
    obtain ⟨hq_neg, hrad_lam⟩ := hball hdist
    have hlam1 : 1 < lam := by dsimp only [lam]; linarith
    have hbp_lt : airyBlowupPoint lam < t := (mul_airyOpNorm_lt_one_iff hlam1).mp hrad_lam
    linarith [airyq_pos_of_gt_one hlam1 hbp_lt]
  exact pos_of_nonneg_airyq (c := s - 1) zero_lt_one
    (fun t _ ↦ by rw [one_mul]; exact airyOpNorm_lt_one t)
    (fun t _ ↦ hnn t) s (by linarith)

end ProbabilityTheory
