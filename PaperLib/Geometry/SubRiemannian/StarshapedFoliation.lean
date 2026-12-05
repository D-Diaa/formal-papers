module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parabolic Starshaped Foliations and Homogeneous Gauges on `ℝ³`

Sub-Riemannian parabolic starshaped domains in symmetric Heisenberg coordinates `ℝ × ℝ × ℝ`
with parabolic dilations `(x, y, z) ↦ (r x, r y, r² z)`: sets `B = {F < 0}` with `C¹` defining
function satisfying `DF(p)(x, y, 2z) > 0` on `∂B`, existence and uniqueness of the parabolic
boundary projection, the homogeneous continuous `starGauge`, and local integrability of
`1 / starGauge B` on every bounded set.

## Main declarations

- `Heisenberg.parabolicRadialField`, `Heisenberg.IsStrictlyParabolicStarshaped`,
  `Heisenberg.not_isStrictlyParabolicStarshaped_empty`,
  `Heisenberg.mem_of_mem_frontier_of_lt_one`,
  `Heisenberg.existsUnique_parabolic_dilation_mem_frontier`, `Heisenberg.starGauge`,
  `Heisenberg.starGauge_zero`, `Heisenberg.starGauge_pos_of_ne_zero`,
  `Heisenberg.starGauge_nonneg`, `Heisenberg.starGauge_eq_iff_mem_frontier`,
  `Heisenberg.starGauge_dilation`, `Heisenberg.mem_dilation_iff_starGauge_lt`,
  `Heisenberg.continuous_starGauge`, `Heisenberg.exists_pos_mul_sqrt_le_starGauge`,
  `Heisenberg.integrableOn_inv_starGauge`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Real

noncomputable section

namespace Heisenberg


section StrictlyParabolicStarshaped

private abbrev pDil (r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r * p.1, r * p.2.1, r ^ 2 * p.2.2)

private lemma pDil_pDil (a b : ℝ) (p : ℝ × ℝ × ℝ) : pDil a (pDil b p) = pDil (a * b) p := by
  ext <;> dsimp [pDil] <;> ring

private lemma pDil_one (p : ℝ × ℝ × ℝ) : pDil 1 p = p := by simp [pDil]

private lemma pDil_zero (p : ℝ × ℝ × ℝ) : pDil 0 p = 0 := by simp [pDil]

private lemma pDil_inv_cancel {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    pDil r (pDil r⁻¹ p) = p := by rw [pDil_pDil, mul_inv_cancel₀ hr, pDil_one]

private lemma inv_pDil_cancel {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    pDil r⁻¹ (pDil r p) = p := by rw [pDil_pDil, inv_mul_cancel₀ hr, pDil_one]

private lemma continuous_pDil_left (p : ℝ × ℝ × ℝ) :
    Continuous (fun t : ℝ ↦ pDil t p) := by fun_prop

private lemma continuous_pDil_right (r : ℝ) : Continuous (pDil r) := by fun_prop

private lemma coord_abs_le_of_norm_le {p : ℝ × ℝ × ℝ} {M : ℝ} (h : ‖p‖ ≤ M) :
    |p.1| ≤ M ∧ |p.2.1| ≤ M ∧ |p.2.2| ≤ M :=
  ⟨(norm_fst_le p).trans h, ((norm_fst_le p.2).trans (norm_snd_le p)).trans h,
    ((norm_snd_le p.2).trans (norm_snd_le p)).trans h⟩

/-- The infinitesimal generator `Z(x, y, z) = (x, y, 2z)` of parabolic Heisenberg dilations. -/
def parabolicRadialField (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, 2 * p.2.2)

lemma parabolicRadialField_def (p : ℝ × ℝ × ℝ) :
    parabolicRadialField p = (p.1, p.2.1, 2 * p.2.2) := rfl

@[simp]
lemma parabolicRadialField_zero : parabolicRadialField 0 = 0 := by simp [parabolicRadialField]

/-- A bounded set `B = {F < 0} ⊆ ℝ × ℝ × ℝ` containing `0` is strictly parabolic starshaped
with `C¹` defining function `F` if `∂B = {F = 0}` and `DF(p)(Z(p)) > 0` on `∂B`. -/
def IsStrictlyParabolicStarshaped (B : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧ Bornology.IsBounded B ∧ (0 : ℝ × ℝ × ℝ) ∈ B ∧
    B = {p | F p < 0} ∧ frontier B = {p | F p = 0} ∧
    ∀ p ∈ frontier B, 0 < fderiv ℝ F p (parabolicRadialField p)

lemma isStrictlyParabolicStarshaped_iff (B : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → ℝ) :
    IsStrictlyParabolicStarshaped B F ↔
      ContDiff ℝ 1 F ∧ Bornology.IsBounded B ∧ (0 : ℝ × ℝ × ℝ) ∈ B ∧
        B = {p | F p < 0} ∧ frontier B = {p | F p = 0} ∧
        ∀ p ∈ frontier B, 0 < fderiv ℝ F p (parabolicRadialField p) := Iff.rfl

/-- Negative non-vacuity witness: the empty set is never strictly parabolic starshaped. -/
theorem not_isStrictlyParabolicStarshaped_empty (F : ℝ × ℝ × ℝ → ℝ) :
    ¬ IsStrictlyParabolicStarshaped ∅ F := fun h ↦ h.2.2.1

private lemma hasDerivAt_comp_pDil {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (p : ℝ × ℝ × ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ F (pDil t p))
      (fderiv ℝ F (pDil r p) (p.1, p.2.1, 2 * r * p.2.2)) r := by
  have hd : HasDerivAt (fun t : ℝ ↦ pDil t p) (p.1, p.2.1, 2 * r * p.2.2) r :=
    ((hasDerivAt_id r).mul_const p.1 |>.congr_deriv (one_mul p.1)).prodMk <|
      ((hasDerivAt_id r).mul_const p.2.1 |>.congr_deriv (one_mul p.2.1)).prodMk
        (by simpa [pow_one] using (hasDerivAt_pow 2 r).mul_const p.2.2)
  exact ((hF.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r hd

private lemma mul_fderiv_pDil {F : ℝ × ℝ × ℝ → ℝ} (p : ℝ × ℝ × ℝ) (r : ℝ) :
    r * fderiv ℝ F (pDil r p) (p.1, p.2.1, 2 * r * p.2.2) =
      fderiv ℝ F (pDil r p) (parabolicRadialField (pDil r p)) := by
  rw [← smul_eq_mul, ← map_smul]; congr 1; ext <;> simp [parabolicRadialField]; ring

private lemma hasDerivAt_pos_sign {g : ℝ → ℝ} {a d : ℝ}
    (hg : HasDerivAt g d a) (ha : g a = 0) (hd : 0 < d) :
    ∃ ε > 0, (∀ t ∈ Ioo (a - ε) a, g t < 0) ∧ (∀ t ∈ Ioo a (a + ε), 0 < g t) := by
  have hlim : Tendsto (fun t ↦ (t - a)⁻¹ * (g t - g a)) (𝓝[≠] a) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hg).congr fun t ↦ by simp [slope, smul_eq_mul]
  have hpos := hlim.eventually (Ioi_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos
  obtain ⟨ε, hε, hmem⟩ := hpos
  refine ⟨ε, hε, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hp := hmem (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) ht.2.ne
    rw [ha, sub_zero] at hp; nlinarith [inv_lt_zero.mpr (sub_neg.mpr ht.2)]
  · have hp := hmem (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) ht.1.ne'
    rw [ha, sub_zero] at hp; nlinarith [inv_pos.mpr (sub_pos.mpr ht.1)]

/-- If `B` is strictly parabolic starshaped and `p ∈ ∂B`, every parabolic contraction
`(r x, r y, r² z)` with `0 ≤ r < 1` lies in `B`. -/
theorem mem_of_mem_frontier_of_lt_one {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) {p : ℝ × ℝ × ℝ} (hp : p ∈ frontier B)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (r * p.1, r * p.2.1, r ^ 2 * p.2.2) ∈ B := by
  rcases hB with ⟨hF, _, h0B, hBeq, hFrEq, hStar⟩
  rw [hBeq]; change F (pDil r p) < 0
  let g : ℝ → ℝ := fun t ↦ F (pDil t p)
  have hg_cont : Continuous g := hF.continuous.comp (continuous_pDil_left p)
  have hg0 : g 0 < 0 := by rw [hBeq] at h0B; simpa [g, pDil_zero] using h0B
  have hg1 : g 1 = 0 := by rw [hFrEq] at hp; simpa [g, pDil_one] using hp
  have hd1 : 0 < fderiv ℝ F (pDil 1 p) (p.1, p.2.1, 2 * 1 * p.2.2) := by
    have h1 := mul_fderiv_pDil (F := F) p 1; rw [one_mul, pDil_one] at h1
    rw [pDil_one, h1]; exact hStar p hp
  obtain ⟨ε, hε, hneg, _⟩ := hasDerivAt_pos_sign (hasDerivAt_comp_pDil hF p 1) hg1 hd1
  by_contra hnot; push Not at hnot
  have hr_le : r ≤ 1 - ε := by
    by_contra hlt; push Not at hlt; exact (hneg r ⟨hlt, hr1⟩).not_ge hnot
  let b : ℝ := 1 - min ε 1 / 2
  have hb_lt1 : b < 1 := by dsimp [b]; linarith [lt_min hε zero_lt_one]
  have h1ε_lt_b : 1 - ε < b := by dsimp [b]; linarith [min_le_left ε 1]
  obtain ⟨t₀, ht₀K, ht₀max⟩ := (isCompact_Icc.inter_right
    (isClosed_le continuous_const hg_cont)).exists_isMaxOn
      ⟨r, ⟨hr0, hr_le.trans h1ε_lt_b.le⟩, hnot⟩ continuousOn_id
  have ht₀_gt0 : 0 < t₀ := lt_of_le_of_ne ht₀K.1.1 fun h ↦ absurd (h ▸ ht₀K.2) hg0.not_ge
  have ht₀_lt1 : t₀ < 1 := ht₀K.1.2.trans_lt hb_lt1
  have hneg_r : ∀ t ∈ Ioo t₀ 1, g t < 0 := fun t ht ↦ by
    by_cases htb : t ≤ b
    · by_contra hge; push Not at hge
      exact (ht₀max ⟨⟨ht₀_gt0.le.trans ht.1.le, htb⟩, hge⟩).not_gt ht.1
    · exact hneg t ⟨h1ε_lt_b.trans (not_le.mp htb), ht.2⟩
  have hgt₀_eq : g t₀ = 0 := le_antisymm
    (le_of_tendsto (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₀_lt1) fun t ht ↦ (hneg_r t ht).le)) ht₀K.2
  have hd₀ : 0 < fderiv ℝ F (pDil t₀ p) (p.1, p.2.1, 2 * t₀ * p.2.2) := by
    nlinarith [hStar (pDil t₀ p) (by rw [hFrEq]; exact hgt₀_eq), mul_fderiv_pDil (F := F) p t₀]
  obtain ⟨δ, hδ, _, hpos_r⟩ := hasDerivAt_pos_sign (hasDerivAt_comp_pDil hF p t₀) hgt₀_eq hd₀
  let t₁ : ℝ := t₀ + min δ (1 - t₀) / 2
  have hm : 0 < min δ (1 - t₀) := lt_min hδ (sub_pos.mpr ht₀_lt1)
  exact (hneg_r t₁ ⟨by dsimp [t₁]; linarith,
    by dsimp [t₁]; linarith [min_le_right δ (1 - t₀)]⟩).not_gt
      (hpos_r t₁ ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith [min_le_left δ (1 - t₀)]⟩)

private lemma pos_of_mem_frontier_of_gt_one {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) {p : ℝ × ℝ × ℝ} (hp : p ∈ frontier B)
    {r : ℝ} (hr1 : 1 < r) : 0 < F (pDil r p) := by
  have hpFr : F p = 0 := by rw [hB.2.2.2.2.1] at hp; exact hp
  by_contra hle; push Not at hle
  have hcontra : ∀ t > 1, F (pDil t p) = 0 → False := fun t ht1 hft ↦ by
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hpB := mem_of_mem_frontier_of_lt_one hB (by rw [hB.2.2.2.2.1]; exact hft)
      (inv_nonneg.mpr ht0.le) (inv_lt_one_of_one_lt₀ ht1)
    change pDil t⁻¹ (pDil t p) ∈ B at hpB
    rw [inv_pDil_cancel ht0.ne', hB.2.2.2.1] at hpB; change F p < 0 at hpB; linarith
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact hcontra r hr1 heq
  · have hd1 : 0 < fderiv ℝ F (pDil 1 p) (p.1, p.2.1, 2 * 1 * p.2.2) := by
      have h1 := mul_fderiv_pDil (F := F) p 1; rw [one_mul, pDil_one] at h1
      rw [pDil_one, h1]; exact hB.2.2.2.2.2 p hp
    obtain ⟨δ, hδ, _, hpos_r⟩ := hasDerivAt_pos_sign (hasDerivAt_comp_pDil hB.1 p 1)
      (by rwa [pDil_one]) hd1
    let t₁ : ℝ := 1 + min δ (r - 1) / 2
    have hm : 0 < min δ (r - 1) := lt_min hδ (sub_pos.mpr hr1)
    have ht₁_gt1 : 1 < t₁ := by dsimp [t₁]; linarith
    have ht₁_ltr : t₁ < r := by dsimp [t₁]; linarith [min_le_right δ (r - 1)]
    have hgt₁ : 0 < F (pDil t₁ p) :=
      hpos_r t₁ ⟨ht₁_gt1, by dsimp [t₁]; linarith [min_le_left δ (r - 1)]⟩
    obtain ⟨t₂, ht₂, hgt₂⟩ := intermediate_value_Icc' ht₁_ltr.le
      (hB.1.continuous.comp (continuous_pDil_left p)).continuousOn ⟨hlt.le, hgt₁.le⟩
    exact hcontra t₂ (ht₁_gt1.trans_le ht₂.1) hgt₂

/-- Parabolic foliation lemma: for every nonzero `q ∈ ℝ × ℝ × ℝ`, there exists a unique `l > 0`
such that `(l⁻¹ q₁, l⁻¹ q₂, l⁻² q₃) ∈ ∂B`. -/
theorem existsUnique_parabolic_dilation_mem_frontier {B : Set (ℝ × ℝ × ℝ)}
    {F : ℝ × ℝ × ℝ → ℝ} (hB : IsStrictlyParabolicStarshaped B F)
    {q : ℝ × ℝ × ℝ} (hq : q ≠ 0) :
    ∃! l : ℝ, 0 < l ∧ (l⁻¹ * q.1, l⁻¹ * q.2.1, l⁻¹ ^ 2 * q.2.2) ∈ frontier B := by
  have hB' := hB; obtain ⟨hF, hBdd, h0B, hBeq, hFrEq, _⟩ := hB
  obtain ⟨M, hM⟩ := hBdd.subset_closedBall (0 : ℝ × ℝ × ℝ)
  let R : ℝ := max M 1 + 1
  have hRpos : 0 < R := by dsimp [R]; linarith [le_max_right M 1]
  have hR : ∀ p ∈ B, |p.1| < R ∧ |p.2.1| < R ∧ |p.2.2| < R := fun p hp ↦ by
    have hn : ‖p‖ ≤ M := by
      have hp' := hM hp; rwa [Metric.mem_closedBall, dist_zero_right] at hp'
    have hM1 : M < R := by dsimp [R]; linarith [le_max_left M 1]
    have hc := coord_abs_le_of_norm_le hn
    exact ⟨hc.1.trans_lt hM1, hc.2.1.trans_lt hM1, hc.2.2.trans_lt hM1⟩
  have hex_s : ∃ s₀ > 0, pDil s₀ q ∉ B := by
    by_cases h1 : q.1 ≠ 0
    · refine ⟨R / |q.1|, by positivity, fun hm ↦ lt_irrefl R ?_⟩
      simpa [abs_mul, abs_of_pos (by positivity : 0 < R / |q.1|),
        div_mul_cancel₀ _ (abs_ne_zero.mpr h1)] using (hR _ hm).1
    · by_cases h2 : q.2.1 ≠ 0
      · refine ⟨R / |q.2.1|, by positivity, fun hm ↦ lt_irrefl R ?_⟩
        simpa [abs_mul, abs_of_pos (by positivity : 0 < R / |q.2.1|),
          div_mul_cancel₀ _ (abs_ne_zero.mpr h2)] using (hR _ hm).2.1
      · have h3 : q.2.2 ≠ 0 := fun h3 ↦ hq (by ext <;> simp_all)
        refine ⟨√(R / |q.2.2|), Real.sqrt_pos.mpr (by positivity), fun hm ↦ lt_irrefl R ?_⟩
        have hlt := (hR _ hm).2.2; change |√(R / |q.2.2|) ^ 2 * q.2.2| < R at hlt
        rwa [Real.sq_sqrt (by positivity), abs_mul, abs_of_pos (by positivity : 0 < R / |q.2.2|),
          div_mul_cancel₀ _ (abs_ne_zero.mpr h3)] at hlt
  obtain ⟨s₀, hs₀, hnotB⟩ := hex_s
  have hh0 : F (pDil 0 q) < 0 := by rw [pDil_zero]; rw [hBeq] at h0B; exact h0B
  have hhs₀ : 0 ≤ F (pDil s₀ q) := by
    by_contra hlt; push Not at hlt; exact hnotB (by rw [hBeq]; exact hlt)
  obtain ⟨s, hsIcc, hhs⟩ := intermediate_value_Icc hs₀.le
    (hF.continuous.comp (continuous_pDil_left q)).continuousOn ⟨hh0.le, hhs₀⟩
  dsimp only [Function.comp_apply] at hhs
  have hs_pos : 0 < s := lt_of_le_of_ne hsIcc.1 fun h ↦ by rw [← h] at hhs; linarith
  refine ⟨s⁻¹, ⟨inv_pos.mpr hs_pos, by rw [inv_inv, hFrEq]; exact hhs⟩, ?_⟩
  rintro l ⟨hl_pos, hl_fr⟩; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : l * s < 1 := by
      have := mul_lt_mul_of_pos_right hlt hs_pos; rwa [inv_mul_cancel₀ hs_pos.ne'] at this
    have hm := mem_of_mem_frontier_of_lt_one hB' hl_fr (mul_nonneg hl_pos.le hs_pos.le) h1
    change pDil (l * s) (pDil l⁻¹ q) ∈ B at hm
    rw [pDil_pDil, mul_assoc, mul_comm s l⁻¹, ← mul_assoc, mul_inv_cancel₀ hl_pos.ne', one_mul,
      hBeq] at hm; change F (pDil s q) < 0 at hm; linarith
  · have h1 : (l * s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
      have := mul_lt_mul_of_pos_right hgt hs_pos; rwa [inv_mul_cancel₀ hs_pos.ne'] at this)
    have hm := mem_of_mem_frontier_of_lt_one hB' (by rw [hFrEq]; exact hhs)
      (inv_nonneg.mpr (mul_nonneg hl_pos.le hs_pos.le)) h1
    change pDil (l * s)⁻¹ (pDil s q) ∈ B at hm
    rw [pDil_pDil, mul_inv, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one, hBeq] at hm
    change F (pDil l⁻¹ q) < 0 at hm
    rw [hFrEq] at hl_fr; change F (pDil l⁻¹ q) = 0 at hl_fr; linarith

/-- Parabolic Minkowski-type gauge associated with `B ⊆ ℝ × ℝ × ℝ`, vanishing at `0` and
defined elsewhere as the infimum of positive dilation factors `l` with `q ∈ δ_l(B)`. -/
def starGauge (B : Set (ℝ × ℝ × ℝ)) (q : ℝ × ℝ × ℝ) : ℝ :=
  if q = 0 then 0
  else sInf {l : ℝ | 0 < l ∧ q ∈ (fun p : ℝ × ℝ × ℝ ↦ (l * p.1, l * p.2.1, l ^ 2 * p.2.2)) '' B}

lemma starGauge_def (B : Set (ℝ × ℝ × ℝ)) (q : ℝ × ℝ × ℝ) :
    starGauge B q = if q = 0 then 0 else
      sInf {l : ℝ | 0 < l ∧
        q ∈ (fun p : ℝ × ℝ × ℝ ↦ (l * p.1, l * p.2.1, l ^ 2 * p.2.2)) '' B} := rfl

@[simp]
lemma starGauge_zero (B : Set (ℝ × ℝ × ℝ)) : starGauge B 0 = 0 := by simp [starGauge]

private lemma mem_dilation_image_iff {B : Set (ℝ × ℝ × ℝ)} {l : ℝ} (hl : 0 < l)
    {q : ℝ × ℝ × ℝ} : q ∈ (fun p : ℝ × ℝ × ℝ ↦ pDil l p) '' B ↔ pDil l⁻¹ q ∈ B :=
  ⟨by rintro ⟨p, hp, rfl⟩; rwa [inv_pDil_cancel hl.ne' p],
    fun hm ↦ ⟨pDil l⁻¹ q, hm, pDil_inv_cancel hl.ne' q⟩⟩

private lemma pDil_sign_of_mem_frontier {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) {q : ℝ × ℝ × ℝ} {l₀ l : ℝ}
    (hl₀ : 0 < l₀) (hfr : pDil l₀⁻¹ q ∈ frontier B) (hl : 0 < l) :
    (pDil l⁻¹ q ∈ B ↔ l₀ < l) ∧ (0 < F (pDil l⁻¹ q) ↔ l < l₀) := by
  have hmemB : ∀ x, x ∈ B ↔ F x < 0 := fun x ↦ by rw [hB.2.2.2.1]; rfl
  have hfr0 : F (pDil l₀⁻¹ q) = 0 := by rw [hB.2.2.2.2.1] at hfr; exact hfr
  have hpeq : pDil l⁻¹ q = pDil (l₀ / l) (pDil l₀⁻¹ q) := by
    rw [pDil_pDil, div_mul_eq_mul_div, mul_inv_cancel₀ hl₀.ne', one_div]
  have hlt_B : l₀ < l → pDil l⁻¹ q ∈ B := fun h ↦ by
    rw [hpeq]
    exact mem_of_mem_frontier_of_lt_one hB hfr (div_nonneg hl₀.le hl.le) ((div_lt_one hl).mpr h)
  have hgt_F : l < l₀ → 0 < F (pDil l⁻¹ q) := fun h ↦ by
    rw [hpeq]; exact pos_of_mem_frontier_of_gt_one hB hfr ((one_lt_div hl).mpr h)
  refine ⟨⟨fun hm ↦ ?_, hlt_B⟩, ⟨fun hp ↦ ?_, hgt_F⟩⟩
  · have hF := (hmemB _).mp hm; by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · exact (hgt_F hlt).not_gt hF
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · exact hp.not_gt ((hmemB _).mp (hlt_B hlt))

private lemma starGauge_eq_of_mem_frontier {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) {q : ℝ × ℝ × ℝ} {l₀ : ℝ}
    (hl₀ : 0 < l₀) (hfr : pDil l₀⁻¹ q ∈ frontier B) : starGauge B q = l₀ := by
  have hq : q ≠ 0 := by
    rintro rfl
    have h0B : F 0 < 0 := by rw [hB.2.2.2.1] at hB; exact hB.2.2.1
    have h0Fr : F 0 = 0 := by
      have hp : pDil l₀⁻¹ (0 : ℝ × ℝ × ℝ) = 0 := by simp [pDil]
      rw [hp, hB.2.2.2.2.1] at hfr; exact hfr
    linarith
  rw [starGauge_def]; simp only [hq, ↓reduceIte]
  have hset : {l : ℝ | 0 < l ∧ q ∈ (fun p : ℝ × ℝ × ℝ ↦ pDil l p) '' B} = Ioi l₀ := by
    ext l; simp only [mem_ofPred_eq, mem_Ioi]
    exact ⟨fun ⟨hl, hm⟩ ↦ (pDil_sign_of_mem_frontier hB hl₀ hfr hl).1.mp
        ((mem_dilation_image_iff hl).mp hm),
      fun hlt ↦ ⟨hl₀.trans hlt, (mem_dilation_image_iff (hl₀.trans hlt)).mpr
        ((pDil_sign_of_mem_frontier hB hl₀ hfr (hl₀.trans hlt)).1.mpr hlt)⟩⟩
  rw [hset, csInf_Ioi]

/-- On a strictly parabolic starshaped set `B`, `starGauge B q > 0` for every `q ≠ 0`. -/
theorem starGauge_pos_of_ne_zero {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) {q : ℝ × ℝ × ℝ} (hq : q ≠ 0) :
    0 < starGauge B q := by
  obtain ⟨l₀, ⟨hl₀, hfr⟩, _⟩ := existsUnique_parabolic_dilation_mem_frontier hB hq
  rwa [starGauge_eq_of_mem_frontier hB hl₀ hfr]

/-- On a strictly parabolic starshaped set `B`, `starGauge B q ≥ 0` everywhere. -/
theorem starGauge_nonneg {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) (q : ℝ × ℝ × ℝ) : 0 ≤ starGauge B q := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (starGauge_pos_of_ne_zero hB hq).le

/-- Boundary characterization: for `l > 0`, `starGauge B q = l ↔ (l⁻¹ q₁, l⁻¹ q₂, l⁻² q₃) ∈ ∂B`. -/
theorem starGauge_eq_iff_mem_frontier {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) {q : ℝ × ℝ × ℝ} {l : ℝ} (hl : 0 < l) :
    starGauge B q = l ↔ (l⁻¹ * q.1, l⁻¹ * q.2.1, l⁻¹ ^ 2 * q.2.2) ∈ frontier B := by
  refine ⟨fun heq ↦ ?_, starGauge_eq_of_mem_frontier hB hl⟩
  have hq : q ≠ 0 := by rintro rfl; rw [starGauge_zero] at heq; linarith
  obtain ⟨l₀, ⟨hl₀, hfr⟩, _⟩ := existsUnique_parabolic_dilation_mem_frontier hB hq
  rwa [← (starGauge_eq_of_mem_frontier hB hl₀ hfr).symm.trans heq]

/-- `starGauge` is positively 1-homogeneous with respect to parabolic dilations. -/
theorem starGauge_dilation {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) {r : ℝ} (hr : 0 ≤ r) (q : ℝ × ℝ × ℝ) :
    starGauge B (r * q.1, r * q.2.1, r ^ 2 * q.2.2) = r * starGauge B q := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact starGauge_zero B
  · by_cases hq : q = 0
    · subst hq; simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, starGauge_zero]
      exact starGauge_zero B
    · have hlpos := starGauge_pos_of_ne_zero hB hq
      have hfr := (starGauge_eq_iff_mem_frontier hB hlpos).mp rfl
      refine (starGauge_eq_iff_mem_frontier hB (mul_pos hrpos hlpos)).mpr ?_
      change pDil (r * starGauge B q)⁻¹ (pDil r q) ∈ frontier B
      rwa [pDil_pDil, show (r * starGauge B q)⁻¹ * r = (starGauge B q)⁻¹ by
        field_simp [hrpos.ne', hlpos.ne']]

/-- Dilation sublevel characterization: for `l > 0`, `q ∈ δ_l(B) ↔ starGauge B q < l`. -/
theorem mem_dilation_iff_starGauge_lt {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) {q : ℝ × ℝ × ℝ} {l : ℝ} (hl : 0 < l) :
    q ∈ (fun p : ℝ × ℝ × ℝ ↦ (l * p.1, l * p.2.1, l ^ 2 * p.2.2)) '' B ↔
      starGauge B q < l := by
  by_cases hq : q = 0
  · subst hq; simp only [starGauge_zero, hl, iff_true]; exact ⟨0, hB.2.2.1, by simp⟩
  · have hl₀ := starGauge_pos_of_ne_zero hB hq
    rw [mem_dilation_image_iff hl]
    exact (pDil_sign_of_mem_frontier hB hl₀ ((starGauge_eq_iff_mem_frontier hB hl₀).mp rfl) hl).1

/-- `starGauge B` is continuous whenever `B` is strictly parabolic starshaped. -/
theorem continuous_starGauge {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) : Continuous (starGauge B) := by
  refine continuous_iff_continuousAt.mpr fun q ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hopen_lt : ∀ l > 0, IsOpen {p | starGauge B p < l} := fun l hl ↦ by
    have heq : {p | starGauge B p < l} = pDil l⁻¹ ⁻¹' {p | F p < 0} := by
      ext p; simp only [mem_ofPred_eq, mem_preimage]
      rw [← mem_dilation_iff_starGauge_lt hB hl, mem_dilation_image_iff hl, hB.2.2.2.1]; rfl
    rw [heq]
    exact (isOpen_lt hB.1.continuous continuous_const).preimage (continuous_pDil_right l⁻¹)
  have hopen_gt : ∀ l > 0, IsOpen {p | l < starGauge B p} := fun l hl ↦ by
    have heq : {p | l < starGauge B p} = pDil l⁻¹ ⁻¹' {p | 0 < F p} := by
      ext p; simp only [mem_ofPred_eq, mem_preimage]
      by_cases hp : p = 0
      · subst hp
        have h0B : F 0 < 0 := by rw [hB.2.2.2.1] at hB; exact hB.2.2.1
        rw [starGauge_zero, show pDil l⁻¹ (0 : ℝ × ℝ × ℝ) = 0 by simp [pDil]]
        exact ⟨fun h ↦ absurd h hl.not_gt, fun h ↦ absurd h h0B.not_gt⟩
      · have hl₀ := starGauge_pos_of_ne_zero hB hp
        exact (pDil_sign_of_mem_frontier hB hl₀
          ((starGauge_eq_iff_mem_frontier hB hl₀).mp rfl) hl).2.symm
    rw [heq]
    exact (isOpen_lt continuous_const hB.1.continuous).preimage (continuous_pDil_right l⁻¹)
  by_cases hq : q = 0
  · subst hq
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hopen_lt ε hε) 0 (by simp [hε])
    refine ⟨δ, hδ, fun p hp ↦ ?_⟩
    rw [starGauge_zero, Real.dist_eq, sub_zero, abs_of_nonneg (starGauge_nonneg hB p)]
    exact hsub hp
  · have hl₀ := starGauge_pos_of_ne_zero hB hq
    let l₁ : ℝ := max (starGauge B q - ε) (starGauge B q / 2)
    have hl₁_pos : 0 < l₁ := lt_of_lt_of_le (half_pos hl₀) (le_max_right _ _)
    have hl₁_lt : l₁ < starGauge B q := max_lt (by linarith) (half_lt_self hl₀)
    have hUopen := (hopen_gt l₁ hl₁_pos).inter (hopen_lt (starGauge B q + ε) (by linarith))
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hUopen q ⟨hl₁_lt, lt_add_of_pos_right _ hε⟩
    refine ⟨δ, hδ, fun p hp ↦ ?_⟩
    obtain ⟨hp1, hp2⟩ := hsub hp; simp only [mem_ofPred_eq] at hp1 hp2
    have hlt1 : starGauge B q - ε < starGauge B p :=
      lt_of_le_of_lt (le_max_left (starGauge B q - ε) (starGauge B q / 2)) hp1
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Uniform horizontal lower bound `c √(x² + y²) ≤ starGauge B (x, y, z)`. -/
theorem exists_pos_mul_sqrt_le_starGauge {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) :
    ∃ c > 0, ∀ p : ℝ × ℝ × ℝ, c * √(p.1 ^ 2 + p.2.1 ^ 2) ≤ starGauge B p := by
  obtain ⟨M, hM⟩ := hB.2.1.subset_closedBall (0 : ℝ × ℝ × ℝ)
  let R : ℝ := 2 * max M 1
  have hRpos : 0 < R := by dsimp [R]; positivity
  refine ⟨R⁻¹, inv_pos.mpr hRpos, fun q ↦ ?_⟩
  by_cases hq : q = 0
  · subst hq; simp
  · have hl₀ := starGauge_pos_of_ne_zero hB hq
    let p := pDil (starGauge B q)⁻¹ q
    have hp_ball : p ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) M :=
      (closure_minimal hM Metric.isClosed_closedBall)
        (frontier_subset_closure ((starGauge_eq_iff_mem_frontier hB hl₀).mp rfl))
    have hnorm : ‖p‖ ≤ M := by rwa [Metric.mem_closedBall, dist_zero_right] at hp_ball
    have hc := coord_abs_le_of_norm_le hnorm
    have h1 : |p.1| ≤ max M 1 := hc.1.trans (le_max_left M 1)
    have h2 : |p.2.1| ≤ max M 1 := hc.2.1.trans (le_max_left M 1)
    have hsq : p.1 ^ 2 + p.2.1 ^ 2 ≤ R ^ 2 := by
      have ha : p.1 ^ 2 ≤ (max M 1) ^ 2 := by
        rw [← sq_abs p.1]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hb : p.2.1 ^ 2 ≤ (max M 1) ^ 2 := by
        rw [← sq_abs p.2.1]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      dsimp only [R]; nlinarith
    have hsqrt : (starGauge B q)⁻¹ * √(q.1 ^ 2 + q.2.1 ^ 2) ≤ R := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hl₀.le), ← Real.sqrt_mul (sq_nonneg _),
        show ((starGauge B q)⁻¹) ^ 2 * (q.1 ^ 2 + q.2.1 ^ 2) = p.1 ^ 2 + p.2.1 ^ 2 by
          dsimp [p]; ring]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hRpos.le)
    have hmul := mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr hRpos.le)
    rw [inv_mul_cancel₀ hRpos.ne'] at hmul
    calc R⁻¹ * √(q.1 ^ 2 + q.2.1 ^ 2)
        = R⁻¹ * ((starGauge B q)⁻¹ * √(q.1 ^ 2 + q.2.1 ^ 2)) * starGauge B q := by
          field_simp [hl₀.ne']
      _ ≤ 1 * starGauge B q := mul_le_mul_of_nonneg_right hmul hl₀.le
      _ = starGauge B q := one_mul _

private lemma integrableOn_abs_rpow_neg_half {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) (Icc (-R) R) volume := by
  have hint0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by norm_num))
  have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) (Ioc 0 R) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hint0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc
  have hneg0 : IntervalIntegrable (fun x : ℝ ↦ (-x) ^ (-(1 / 2 : ℝ))) volume (-R) 0 := by
    rw [IntervalIntegrable.iff_comp_neg (a := -R) (b := 0)
      (f := fun x : ℝ ↦ (-x) ^ (-(1 / 2 : ℝ)))]
    simpa using hint0.symm
  have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) (Ioc (-R) 0) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr hR.le)).mp hneg0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx.2]) measurableSet_Ioc
  have hunion : Ioc (-R) 0 ∪ Ioc 0 R = Ioc (-R) R :=
    Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hR.le) hR.le
  exact ((hunion ▸ hneg.union hpos)).congr_set_ae Ioc_ae_eq_Icc.symm

/-- The reciprocal `1 / starGauge B` is Lebesgue integrable on every bounded subset of `ℝ³`. -/
theorem integrableOn_inv_starGauge {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) {S : Set (ℝ × ℝ × ℝ)} (hS : Bornology.IsBounded S) :
    IntegrableOn (fun p ↦ (starGauge B p)⁻¹) S volume := by
  obtain ⟨c, hc, hlb⟩ := exists_pos_mul_sqrt_le_starGauge hB
  obtain ⟨M, hM⟩ := hS.subset_closedBall (0 : ℝ × ℝ × ℝ)
  let R : ℝ := max M 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let I : Set ℝ := Icc (-R) R
  have hSsub : S ⊆ I ×ˢ (I ×ˢ I) := fun p hp ↦ by
    have hp' : ‖p‖ ≤ M := by
      have hpm := hM hp; rwa [Metric.mem_closedBall, dist_zero_right] at hpm
    have hc := coord_abs_le_of_norm_le hp'
    exact ⟨abs_le.mp (hc.1.trans (le_max_left M 1)), abs_le.mp (hc.2.1.trans (le_max_left M 1)),
      abs_le.mp (hc.2.2.trans (le_max_left M 1))⟩
  suffices hbox : IntegrableOn (fun p ↦ (starGauge B p)⁻¹) (I ×ˢ (I ×ˢ I)) volume from
    hbox.mono_set hSsub
  have hg1 : Integrable (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) (volume.restrict I) :=
    integrableOn_abs_rpow_neg_half hR
  have hg_const : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict I) :=
    integrableOn_const (by simp [I])
  have hg23 : Integrable (fun q : ℝ × ℝ ↦ |q.1| ^ (-(1 / 2 : ℝ)) * (1 : ℝ))
      (volume.restrict (I ×ˢ I)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hg1.mul_prod hg_const
  have hdom : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦
      c⁻¹ * (|p.1| ^ (-(1 / 2 : ℝ)) * (|p.2.1| ^ (-(1 / 2 : ℝ)) * 1)))
      (I ×ˢ (I ×ˢ I)) volume := by
    change Integrable _ (volume.restrict (I ×ˢ (I ×ˢ I)))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hg1.mul_prod hg23).const_mul c⁻¹
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ ↦ (starGauge B p)⁻¹)
      (volume.restrict (I ×ˢ (I ×ˢ I))) :=
    (continuous_starGauge hB).measurable.inv.aestronglyMeasurable
  have hae_x : ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, p.1 ≠ 0 := by
    rw [ae_iff, show {a : ℝ × ℝ × ℝ | ¬ a.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) by
      ext ⟨x, y, z⟩; simp, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton,
      zero_mul]
  have hae_y : ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, p.2.1 ≠ 0 := by
    have h2 : volume (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    rw [ae_iff, show {a : ℝ × ℝ × ℝ | ¬ a.2.1 ≠ 0} =
        (univ : Set ℝ) ×ˢ (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) by ext ⟨x, y, z⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, h2, mul_zero]
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_of_ae (hae_x.and hae_y)] with p ⟨hx, hy⟩
  have hax : 0 < |p.1| := abs_pos.mpr hx; have hay : 0 < |p.2.1| := abs_pos.mpr hy
  have hamgm : |p.1| * |p.2.1| ≤ p.1 ^ 2 + p.2.1 ^ 2 := by
    nlinarith [sq_nonneg (|p.1| - |p.2.1|), sq_abs p.1, sq_abs p.2.1, mul_nonneg hax.le hay.le]
  have hpos_prod : 0 < c * (√|p.1| * √|p.2.1|) := by positivity
  have hle_gauge : c * (√|p.1| * √|p.2.1|) ≤ starGauge B p :=
    (mul_le_mul_of_nonneg_left (by rw [← Real.sqrt_mul hax.le]; exact Real.sqrt_le_sqrt hamgm)
      hc.le).trans (hlb p)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hpos_prod.trans_le hle_gauge).le)]
  have hinv := inv_anti₀ hpos_prod hle_gauge
  rwa [show (c * (√|p.1| * √|p.2.1|))⁻¹ =
      c⁻¹ * (|p.1| ^ (-(1 / 2 : ℝ)) * (|p.2.1| ^ (-(1 / 2 : ℝ)) * 1)) by
    rw [mul_one, mul_inv, mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hax.le, ← Real.rpow_neg hay.le]] at hinv

end StrictlyParabolicStarshaped

/-! ### 2. Axially Symmetric Horizontal Mean Curvature and Euclidean Principal Curvatures -/


end Heisenberg
