module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# The Banach--Lamperti Isometry Theorem and Non-Embeddability of $\ell_2$ into $\ell_p$

This module proves the Banach--Lamperti linear isometry classification on real sequence spaces
`lp (fun _ : ι ↦ ℝ) p` (`1 ≤ p < ∞`, `p ≠ 2`) and the isomorphic non-embeddability of
`lp (fun _ : ℕ ↦ 𝕜) 2` into `lp (fun _ : ι ↦ 𝕜) p` (`1 ≤ p < ∞`, `p ≠ 2`, `[RCLike 𝕜]`):

1. **Scalar Clarkson--Lamperti inequality and equality rigidity**: `|a + b| ^ p + |a - b| ^ p` vs.
   `2 * (|a| ^ p + |b| ^ p)` for `1 ≤ p ≤ 2` and `2 ≤ p`, with equality iff `a * b = 0` (`p ≠ 2`).
2. **Disjoint-support rigidity in `lp (fun _ : ι ↦ ℝ) p`**: norm-equality characterization of
   `∀ i, x i * y i = 0` for `1 ≤ p < ∞`, `p ≠ 2`, and invariance under linear isometries.
3. **Banach--Lamperti theorem**: semidirect product isomorphism `lp.banachLampertiEquiv`, split
   short exact sequence, and $45^\circ$ Givens rotation witness at `p = 2`.
4. **Non-embeddability of `ℓ₂(ℕ, 𝕜)` into `ℓ_p(ι, 𝕜)` (`p ≠ 2`)**: unified gliding-hump proof of
   `lp.not_exists_norm_le_mul_norm_l2_to_lp`, antilipschitz/isometry corollaries, and
   extension-by-zero embeddings (`lp.extendByZeroLinearIsometry`, `lp.natEmbeddingLinearIsometry`).

## Main declarations

* `Real.abs_add_rpow_add_abs_sub_rpow_lt`, `Real.abs_add_rpow_add_abs_sub_rpow_le`,
  `Real.two_mul_abs_rpow_lt_abs_add_rpow_add_abs_sub_rpow`,
  `Real.two_mul_abs_rpow_le_abs_add_rpow_add_abs_sub_rpow`,
  `Real.abs_add_rpow_add_abs_sub_rpow_eq_two_mul_iff`
* `lp.norm_add_rpow_add_norm_sub_rpow_le`,
  `lp.two_mul_norm_rpow_le_norm_add_rpow_add_norm_sub_rpow`,
  `lp.norm_add_rpow_add_norm_sub_rpow_eq_two_mul_iff`, `lp.forall_apply_mul_eq_zero_map_iff`
* `lp.permSignAut`, `lp.signedPermLinearIsometry`, `lp.signedPermHom`,
  `lp.signedPermHom_injective`, `lp.signedPermHom_surjective`, `lp.banachLampertiEquiv`,
  `lp.signLinearIsometryHom`, `lp.permLinearIsometryHom`, `lp.permProjHom`,
  `lp.signLinearIsometryHom_injective`, `lp.permProjHom_surjective`,
  `lp.mulExact_signLinearIsometryHom_permProjHom`, `lp.permProjHom_comp_permLinearIsometryHom`,
  `lp.givensRotationLinearIsometry`, `lp.givensRotationLinearIsometry_notMem_range_signedPermHom`
* `lp.not_exists_norm_le_mul_norm_l2_to_lp`, `lp.not_antilipschitzWith_l2_to_lp`,
  `lp.isEmpty_linearIsometry_l2_to_lp`, `lp.isEmpty_linearIsometryEquiv_l2_to_lp`,
  `lp.extendByZeroLinearIsometry`, `lp.natEmbeddingLinearIsometry`,
  `lp.nonempty_linearIsometry_l2_of_infinite`
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Real

private noncomputable def clarksonGap (p a b : ℝ) : ℝ :=
  |a + b| ^ p + |a - b| ^ p - 2 * (|a| ^ p + |b| ^ p)

private lemma clarksonGap_comm (p a b : ℝ) : clarksonGap p b a = clarksonGap p a b := by
  simp only [clarksonGap, add_comm b a, abs_sub_comm b a]; ring

private lemma clarksonGap_abs (p a b : ℝ) : clarksonGap p |a| |b| = clarksonGap p a b := by
  have hneg : ∀ x y : ℝ, clarksonGap p (-x) y = clarksonGap p x y := fun x y ↦ by
    have h1 : |-x + y| = |x - y| := by rw [← abs_neg]; ring_nf
    have h2 : |-x - y| = |x + y| := by rw [← abs_neg]; ring_nf
    simp only [clarksonGap, h1, h2, abs_neg]; ring
  have habs_l : ∀ x y : ℝ, clarksonGap p |x| y = clarksonGap p x y := fun x y ↦ by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hneg]
  rw [habs_l, clarksonGap_comm p |b| a, habs_l, clarksonGap_comm]

private lemma clarksonGap_of_mul_eq_zero {p a b : ℝ} (hp : 0 < p) (hab : a * b = 0) :
    clarksonGap p a b = 0 := by
  rcases mul_eq_zero.mp hab with rfl | rfl
  · rw [clarksonGap_comm]; simp only [clarksonGap, add_zero, sub_zero, abs_zero, zero_rpow hp.ne']
    ring
  · simp only [clarksonGap, add_zero, sub_zero, abs_zero, zero_rpow hp.ne']; ring

private lemma clarksonGap_two (a b : ℝ) : clarksonGap 2 a b = 0 := by
  simp only [clarksonGap, rpow_two, sq_abs]; ring

private noncomputable def clarksonProfile (p t : ℝ) : ℝ :=
  (1 + t) ^ p + (1 - t) ^ p - 2 - 2 * t ^ p

private lemma exists_clarksonProfile_eq_mul {p t : ℝ} (hp1 : 1 ≤ p) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ c ∈ Ioo 0 1, clarksonProfile p t =
      t * (p * ((1 + c) ^ (p - 1) - (1 - c) ^ (p - 1) - 2 * c ^ (p - 1))) := by
  have hder : ∀ s : ℝ, HasDerivAt (clarksonProfile p)
      (p * ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1) - 2 * s ^ (p - 1))) s := fun s ↦ by
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
    have h1 := (hid.const_add 1).rpow_const (Or.inr hp1)
    have h2 := (show HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s by
      simpa using hid.const_sub (1 : ℝ)).rpow_const (Or.inr hp1)
    have h3 := (hid.rpow_const (Or.inr hp1)).const_mul 2
    convert (((h1.add h2).sub_const 2).sub h3).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (rfl : clarksonProfile p x = _)) using 1; ring
  obtain ⟨c, ⟨hc0, hct⟩, hslope⟩ := exists_hasDerivAt_eq_slope (clarksonProfile p) _ ht0
    (fun s _ ↦ (hder s).continuousAt.continuousWithinAt) fun s _ ↦ hder s
  have h0 : clarksonProfile p 0 = 0 := by
    simp only [clarksonProfile, add_zero, sub_zero, one_rpow,
      zero_rpow (zero_lt_one.trans_le hp1).ne', mul_zero]; ring
  rw [h0, sub_zero, sub_zero, eq_div_iff ht0.ne'] at hslope
  exact ⟨c, ⟨hc0, hct.trans_le ht1⟩, by linarith⟩

private lemma exists_pos_clarksonGap_eq {p a b : ℝ} (hab : a * b ≠ 0) :
    ∃ u > 0, ∃ t ∈ Ioc (0 : ℝ) 1, clarksonGap p a b = u ^ p * clarksonProfile p t := by
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hab
  have hscale : ∀ (u v : ℝ), 0 < u → 0 < v → v ≤ u →
      clarksonGap p u v = u ^ p * clarksonProfile p (v / u) := fun u v hu hv hvu ↦ by
    set t : ℝ := v / u
    have h_ut : u * t = v := mul_div_cancel₀ v hu.ne'
    have h_add : |u + v| = u * (1 + t) := by
      rw [abs_of_nonneg (by positivity), mul_add, mul_one, h_ut]
    have h_sub : |u - v| = u * (1 - t) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hvu), mul_sub, mul_one, h_ut]
    simp only [clarksonGap, clarksonProfile, h_add, h_sub, abs_of_pos hu, abs_of_pos hv]
    have ht1 : t ≤ 1 := (div_le_one hu).mpr hvu
    rw [← h_ut, mul_rpow hu.le (by positivity), mul_rpow hu.le (by linarith),
      mul_rpow hu.le (div_nonneg hv.le hu.le)]; ring
  have ha' : 0 < |a| := abs_pos.mpr ha
  have hb' : 0 < |b| := abs_pos.mpr hb
  rcases le_total |b| |a| with hba | hab'
  · exact ⟨|a|, ha', |b| / |a|, ⟨div_pos hb' ha', (div_le_one ha').mpr hba⟩,
      (clarksonGap_abs p a b).symm.trans (hscale |a| |b| ha' hb' hba)⟩
  · refine ⟨|b|, hb', |a| / |b|, ⟨div_pos ha' hb', (div_le_one hb').mpr hab'⟩, ?_⟩
    rw [← clarksonGap_abs, clarksonGap_comm]; exact hscale |b| |a| hb' ha' hab'

/-- **Strict scalar Clarkson--Lamperti inequality (`1 ≤ p < 2`).** For `1 ≤ p < 2` and `a * b ≠ 0`,
`|a + b| ^ p + |a - b| ^ p < 2 * (|a| ^ p + |b| ^ p)`. -/
theorem abs_add_rpow_add_abs_sub_rpow_lt {p a b : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hab : a * b ≠ 0) : |a + b| ^ p + |a - b| ^ p < 2 * (|a| ^ p + |b| ^ p) := by
  obtain ⟨u, hu, t, ⟨ht0, ht1⟩, hgap⟩ := exists_pos_clarksonGap_eq (p := p) hab
  obtain ⟨c, ⟨hc0, hc1⟩, hval⟩ := exists_clarksonProfile_eq_mul hp1 ht0 ht1
  set r : ℝ := p - 1; have hr1 : r < 1 := by linarith
  have hsubadd : (1 + c) ^ r ≤ (1 - c) ^ r + 2 ^ r * c ^ r := by
    rw [show 1 + c = (1 - c) + 2 * c by ring, ← mul_rpow zero_le_two hc0.le]
    exact rpow_add_le_add_rpow (by linarith) (by linarith) (sub_nonneg.mpr hp1) hr1.le
  have h2lt : (2 : ℝ) ^ r < 2 := by simpa using rpow_lt_rpow_of_exponent_lt one_lt_two hr1
  have hmul : 2 ^ r * c ^ r < 2 * c ^ r := mul_lt_mul_of_pos_right h2lt (rpow_pos_of_pos hc0 r)
  have hprof : clarksonProfile p t < 0 := by
    have hneg := mul_neg_of_pos_of_neg (zero_lt_one.trans_le hp1)
      (by linarith : (1 + c) ^ r - (1 - c) ^ r - 2 * c ^ r < 0)
    linarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht0) hneg]
  have hlt := mul_neg_of_pos_of_neg (rpow_pos_of_pos hu p) hprof
  unfold clarksonGap at hgap; linarith

/-- **Scalar Clarkson--Lamperti inequality (`1 ≤ p ≤ 2`).** -/
theorem abs_add_rpow_add_abs_sub_rpow_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (a b : ℝ) :
    |a + b| ^ p + |a - b| ^ p ≤ 2 * (|a| ^ p + |b| ^ p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · have h := clarksonGap_two a b; unfold clarksonGap at h; linarith
  · rcases eq_or_ne (a * b) 0 with hab | hab
    · have h := clarksonGap_of_mul_eq_zero (zero_lt_one.trans_le hp1) hab
      unfold clarksonGap at h; linarith
    · exact (abs_add_rpow_add_abs_sub_rpow_lt hp1 hp2_lt hab).le

/-- **Strict scalar Clarkson--Lamperti inequality (`2 < p`).** For `2 < p` and `a * b ≠ 0`,
`2 * (|a| ^ p + |b| ^ p) < |a + b| ^ p + |a - b| ^ p`. -/
theorem two_mul_abs_rpow_lt_abs_add_rpow_add_abs_sub_rpow {p a b : ℝ} (hp2 : 2 < p)
    (hab : a * b ≠ 0) : 2 * (|a| ^ p + |b| ^ p) < |a + b| ^ p + |a - b| ^ p := by
  obtain ⟨u, hu, t, ⟨ht0, ht1⟩, hgap⟩ := exists_pos_clarksonGap_eq (p := p) hab
  obtain ⟨c, ⟨hc0, hc1⟩, hval⟩ := exists_clarksonProfile_eq_mul (by linarith : 1 ≤ p) ht0 ht1
  set r : ℝ := p - 1; have hr1 : 1 < r := by linarith
  have hsuper : (1 - c) ^ r + 2 ^ r * c ^ r ≤ (1 + c) ^ r := by
    rw [show 1 + c = (1 - c) + 2 * c by ring, ← mul_rpow zero_le_two hc0.le]
    exact add_rpow_le_rpow_add (by linarith) (by linarith) hr1.le
  have h2gt : 2 < (2 : ℝ) ^ r := by simpa using rpow_lt_rpow_of_exponent_lt one_lt_two hr1
  have hmul : 2 * c ^ r < 2 ^ r * c ^ r := mul_lt_mul_of_pos_right h2gt (rpow_pos_of_pos hc0 r)
  have hprof : 0 < clarksonProfile p t := by
    have hpos : 0 < p * ((1 + c) ^ r - (1 - c) ^ r - 2 * c ^ r) :=
      mul_pos (by linarith) (by linarith)
    linarith [mul_pos ht0 hpos]
  have hgt := mul_pos (rpow_pos_of_pos hu p) hprof
  unfold clarksonGap at hgap; linarith

/-- **Scalar Clarkson--Lamperti inequality (`2 ≤ p`).** -/
theorem two_mul_abs_rpow_le_abs_add_rpow_add_abs_sub_rpow {p : ℝ} (hp2 : 2 ≤ p) (a b : ℝ) :
    2 * (|a| ^ p + |b| ^ p) ≤ |a + b| ^ p + |a - b| ^ p := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · have h := clarksonGap_two a b; unfold clarksonGap at h; linarith
  · rcases eq_or_ne (a * b) 0 with hab | hab
    · have h := clarksonGap_of_mul_eq_zero (by linarith : 0 < p) hab
      unfold clarksonGap at h; linarith
    · exact (two_mul_abs_rpow_lt_abs_add_rpow_add_abs_sub_rpow hp2_lt hab).le

/-- **Scalar Clarkson--Lamperti equality rigidity.** For `1 ≤ p` with `p ≠ 2`,
`|a + b| ^ p + |a - b| ^ p = 2 * (|a| ^ p + |b| ^ p)` holds if and only if `a * b = 0`. -/
theorem abs_add_rpow_add_abs_sub_rpow_eq_two_mul_iff {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≠ 2)
    (a b : ℝ) : |a + b| ^ p + |a - b| ^ p = 2 * (|a| ^ p + |b| ^ p) ↔ a * b = 0 := by
  refine ⟨fun heq ↦ ?_, fun hab ↦ ?_⟩
  · by_contra hab
    rcases lt_or_gt_of_ne hp2 with hlt | hgt
    · linarith [abs_add_rpow_add_abs_sub_rpow_lt hp1 hlt hab]
    · linarith [two_mul_abs_rpow_lt_abs_add_rpow_add_abs_sub_rpow hgt hab]
  · have h := clarksonGap_of_mul_eq_zero (zero_lt_one.trans_le hp1) hab
    unfold clarksonGap at h; linarith

end Real

namespace lp

section DisjointSupport

private lemma toReal_ne_two {p : ℝ≥0∞} (hp_top : p ≠ ∞) (hp2 : p ≠ 2) : p.toReal ≠ 2 := by
  intro h; apply hp2; rw [← ENNReal.ofReal_toReal hp_top, h]; norm_num

variable {ι ι' : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma toReal_one_le (hp_top : p ≠ ∞) : 1 ≤ p.toReal := by
  simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)

private lemma toReal_pos_of_ne_top (hp_top : p ≠ ∞) : 0 < p.toReal :=
  zero_lt_one.trans_le (toReal_one_le hp_top)

private lemma hasSum_clarksonGap_lp (hp_top : p ≠ ∞) (x y : lp (fun _ : ι ↦ ℝ) p) :
    HasSum (fun i ↦ |x i + y i| ^ p.toReal + |x i - y i| ^ p.toReal -
        2 * (|x i| ^ p.toReal + |y i| ^ p.toReal))
      (‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal - 2 * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal)) := by
  have hp0 := toReal_pos_of_ne_top hp_top
  simpa only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs] using
    ((lp.hasSum_norm hp0 (x + y)).add (lp.hasSum_norm hp0 (x - y))).sub
      (((lp.hasSum_norm hp0 x).add (lp.hasSum_norm hp0 y)).mul_left 2)

/-- **Parallelogram inequality in `lp (fun _ : ι ↦ ℝ) p` (`1 ≤ p ≤ 2`).** -/
theorem norm_add_rpow_add_norm_sub_rpow_le (hp2 : p ≤ 2) (x y : lp (fun _ : ι ↦ ℝ) p) :
    ‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal ≤ 2 * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) := by
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top (by simp) hp2
  have hp2_real : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by simp) hp2
  have hnonneg := (hasSum_clarksonGap_lp hp_top x y).neg.nonneg fun i ↦ by
    linarith [Real.abs_add_rpow_add_abs_sub_rpow_le (toReal_one_le hp_top) hp2_real (x i) (y i)]
  linarith

/-- **Parallelogram inequality in `lp (fun _ : ι ↦ ℝ) p` (`2 ≤ p < ∞`).** -/
theorem two_mul_norm_rpow_le_norm_add_rpow_add_norm_sub_rpow (hp_top : p ≠ ∞) (hp2 : 2 ≤ p)
    (x y : lp (fun _ : ι ↦ ℝ) p) :
    2 * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) ≤ ‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal := by
  have hp2_real : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2
  have hnonneg := (hasSum_clarksonGap_lp hp_top x y).nonneg fun i ↦ by
    linarith [Real.two_mul_abs_rpow_le_abs_add_rpow_add_abs_sub_rpow hp2_real (x i) (y i)]
  linarith

/-- **Norm-equality characterization of disjoint supports in `lp (fun _ : ι ↦ ℝ) p`.** For
`1 ≤ p < ∞` with `p ≠ 2`,
`‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal = 2 * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal)` holds if and
only if `x i * y i = 0` for every index `i : ι`. -/
theorem norm_add_rpow_add_norm_sub_rpow_eq_two_mul_iff (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (x y : lp (fun _ : ι ↦ ℝ) p) :
    ‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal = 2 * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) ↔
      ∀ i, x i * y i = 0 := by
  have hp1 := toReal_one_le hp_top
  have hp2_real := toReal_ne_two hp_top hp2
  have hsum := hasSum_clarksonGap_lp hp_top x y
  refine ⟨fun heq ↦ ?_, fun hdisj ↦ ?_⟩
  · rw [sub_eq_zero.mpr heq] at hsum
    rcases lt_or_gt_of_ne hp2_real with hlt | hgt
    · have hsum' := hsum.neg; rw [neg_zero] at hsum'
      have hfn0 := (hasSum_zero_iff_of_nonneg fun i ↦ by
        linarith [Real.abs_add_rpow_add_abs_sub_rpow_le hp1 hlt.le (x i) (y i)]).mp hsum'
      intro i; have hi := congrFun hfn0 i; simp only [Pi.zero_apply] at hi
      exact (Real.abs_add_rpow_add_abs_sub_rpow_eq_two_mul_iff hp1 hp2_real (x i) (y i)).mp
        (by linarith)
    · have hfn0 := (hasSum_zero_iff_of_nonneg fun i ↦ by
        linarith [Real.two_mul_abs_rpow_le_abs_add_rpow_add_abs_sub_rpow hgt.le (x i) (y i)]).mp
        hsum
      intro i; have hi := congrFun hfn0 i; simp only [Pi.zero_apply] at hi
      exact (Real.abs_add_rpow_add_abs_sub_rpow_eq_two_mul_iff hp1 hp2_real (x i) (y i)).mp
        (by linarith)
  · have hterm : (fun i ↦ |x i + y i| ^ p.toReal + |x i - y i| ^ p.toReal -
        2 * (|x i| ^ p.toReal + |y i| ^ p.toReal)) = 0 := funext fun i ↦ by
      have hi := (Real.abs_add_rpow_add_abs_sub_rpow_eq_two_mul_iff hp1 hp2_real (x i) (y i)).mpr
        (hdisj i)
      simp only [Pi.zero_apply]; linarith
    rw [hterm] at hsum; linarith [hsum.unique hasSum_zero]

/-- **Linear isometries preserve and reflect disjoint supports on `ℓ_p(ι, ℝ)` (`p ≠ 2`).** -/
theorem forall_apply_mul_eq_zero_map_iff (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (T : lp (fun _ : ι ↦ ℝ) p →ₗᵢ[ℝ] lp (fun _ : ι' ↦ ℝ) p) (x y : lp (fun _ : ι ↦ ℝ) p) :
    (∀ j, T x j * T y j = 0) ↔ ∀ i, x i * y i = 0 := by
  rw [← norm_add_rpow_add_norm_sub_rpow_eq_two_mul_iff hp_top hp2 (T x) (T y),
    ← norm_add_rpow_add_norm_sub_rpow_eq_two_mul_iff hp_top hp2 x y,
    ← T.map_add, ← T.map_sub, T.norm_map, T.norm_map, T.norm_map, T.norm_map]

end DisjointSupport

/-! ### The Banach--Lamperti Theorem on Real `ℓ_p` Spaces -/

section BanachLamperti

/-- The permutation action `Equiv.Perm ι →* MulAut (ι → ℤˣ)` on coordinate sign families, given by
`(permSignAut ι σ ε) j = ε (σ⁻¹ j)`. -/
def permSignAut (ι : Type*) : Equiv.Perm ι →* MulAut (ι → ℤˣ) where
  toFun σ :=
    { toFun := fun ε j ↦ ε (σ⁻¹ j)
      invFun := fun ε j ↦ ε (σ j)
      left_inv := fun ε ↦ funext fun j ↦ by simp
      right_inv := fun ε ↦ funext fun j ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ funext fun _ ↦ rfl

/-- Unfolding `permSignAut` on a sign family. -/
theorem permSignAut_def (ι : Type*) (σ : Equiv.Perm ι) (ε : ι → ℤˣ) :
    permSignAut ι σ ε = fun j ↦ ε (σ⁻¹ j) := by rfl

/-- Evaluation of `permSignAut` at a coordinate `j`. -/
@[simp, grind =] theorem permSignAut_apply {ι : Type*} (σ : Equiv.Perm ι) (ε : ι → ℤˣ) (j : ι) :
    permSignAut ι σ ε j = ε (σ⁻¹ j) := by rfl

/-- Evaluation of `(permSignAut ι σ).symm` at a coordinate `j`. -/
@[simp, grind =] theorem permSignAut_symm_apply {ι : Type*} (σ : Equiv.Perm ι) (ε : ι → ℤˣ)
    (j : ι) : (permSignAut ι σ).symm ε j = ε (σ j) := by rfl

section SignedPerm

variable {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]

@[simp] private lemma abs_cast_intUnits (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma memℓp_signedPerm_real (ε : ι → ℤˣ) (e : ι ≃ ι) (x : lp (fun _ : ι ↦ ℝ) p) :
    Memℓp (fun j ↦ (ε j : ℤ) • x (e j)) p := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain ⟨C, hC⟩ := (lp.memℓp x).bddAbove
    refine memℓp_infty ⟨C, ?_⟩; rintro _ ⟨j, rfl⟩
    simpa [Real.norm_eq_abs, zsmul_eq_mul] using hC ⟨e j, rfl⟩
  · refine memℓp_gen ?_
    have hcomp : (fun j ↦ ‖(ε j : ℤ) • x (e j)‖ ^ p.toReal) = (fun i ↦ ‖x i‖ ^ p.toReal) ∘ e := by
      ext j; simp [Real.norm_eq_abs, zsmul_eq_mul]
    rw [hcomp, e.summable_iff]; exact (lp.memℓp x).summable (toReal_pos_of_ne_top hp_top)

private lemma norm_signedPerm_real_eq (ε : ι → ℤˣ) (e : ι ≃ ι) (x : lp (fun _ : ι ↦ ℝ) p) :
    ‖(⟨fun j ↦ (ε j : ℤ) • x (e j), memℓp_signedPerm_real p ε e x⟩ : lp (fun _ : ι ↦ ℝ) p)‖ =
      ‖x‖ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · change (⨆ j, ‖(ε j : ℤ) • x (e j)‖) = ⨆ i, ‖x i‖
    have h : (fun j ↦ ‖(ε j : ℤ) • x (e j)‖) = fun j ↦ ‖x (e j)‖ := by
      ext j; simp [Real.norm_eq_abs, zsmul_eq_mul]
    rw [h]; exact Equiv.iSup_comp e (g := fun i ↦ ‖x i‖)
  · have hp0 := toReal_pos_of_ne_top hp_top
    rw [lp.norm_eq_tsum_rpow hp0, lp.norm_eq_tsum_rpow hp0]; congr 1
    change (∑' j, ‖(ε j : ℤ) • x (e j)‖ ^ p.toReal) = ∑' i, ‖x i‖ ^ p.toReal
    have h : (fun j ↦ ‖(ε j : ℤ) • x (e j)‖ ^ p.toReal) = fun j ↦ ‖x (e j)‖ ^ p.toReal := by
      ext j; simp [Real.norm_eq_abs, zsmul_eq_mul]
    rw [h]; exact e.tsum_eq fun i ↦ ‖x i‖ ^ p.toReal

/-- The signed-permutation linear isometry equivalence on `lp (fun _ : ι ↦ ℝ) p` sending `x` to
`j ↦ (ε j : ℤ) • x (σ⁻¹ j)`. -/
noncomputable def signedPermLinearIsometry (ε : ι → ℤˣ) (σ : Equiv.Perm ι) :
    lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) p where
  toFun x := ⟨fun j ↦ (ε j : ℤ) • x (σ⁻¹ j), memℓp_signedPerm_real p ε σ⁻¹ x⟩
  invFun y := ⟨fun i ↦ (ε (σ i) : ℤ) • y (σ i), memℓp_signedPerm_real p (fun i ↦ ε (σ i)) σ y⟩
  map_add' x y := by ext j; simp only [lp.coeFn_add, Pi.add_apply, zsmul_eq_mul, mul_add]
  map_smul' c x := by ext j; simp; ring
  left_inv x := by
    ext i; change (ε (σ i) : ℤ) • ((ε (σ i) : ℤ) • x (σ.symm (σ i))) = x i
    rw [σ.symm_apply_apply]; rcases Int.units_eq_one_or (ε (σ i)) with h | h <;> simp [h]
  right_inv y := by
    ext j; change (ε j : ℤ) • ((ε (σ (σ.symm j)) : ℤ) • y (σ (σ.symm j))) = y j
    rw [σ.apply_symm_apply]; rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
  norm_map' x := norm_signedPerm_real_eq p ε σ⁻¹ x

/-- Unfolding `signedPermLinearIsometry` as a function `ι → ℝ`. -/
theorem signedPermLinearIsometry_def (ε : ι → ℤˣ) (σ : Equiv.Perm ι)
    (x : lp (fun _ : ι ↦ ℝ) p) :
    (signedPermLinearIsometry p ε σ x : ι → ℝ) = fun j ↦ (ε j : ℤ) • x (σ⁻¹ j) := by rfl

/-- Coordinate evaluation of `signedPermLinearIsometry`. -/
@[simp, grind =] theorem signedPermLinearIsometry_apply (ε : ι → ℤˣ) (σ : Equiv.Perm ι)
    (x : lp (fun _ : ι ↦ ℝ) p) (j : ι) :
    signedPermLinearIsometry p ε σ x j = (ε j : ℤ) • x (σ⁻¹ j) := by rfl

/-- Coordinate evaluation of `(signedPermLinearIsometry p ε σ).symm`. -/
@[simp, grind =] theorem signedPermLinearIsometry_symm_apply (ε : ι → ℤˣ) (σ : Equiv.Perm ι)
    (y : lp (fun _ : ι ↦ ℝ) p) (i : ι) :
    (signedPermLinearIsometry p ε σ).symm y i = (ε (σ i) : ℤ) • y (σ i) := by rfl

/-- Action of `signedPermLinearIsometry` on single-coordinate vectors. -/
@[simp, grind =] theorem signedPermLinearIsometry_single [DecidableEq ι] (ε : ι → ℤˣ)
    (σ : Equiv.Perm ι) (i : ι) (a : ℝ) :
    signedPermLinearIsometry p ε σ (lp.single p i a) =
      lp.single p (σ i) ((ε (σ i) : ℤ) • a) := by
  ext j; simp only [signedPermLinearIsometry_apply, lp.single_apply]
  by_cases hj : j = σ i
  · subst hj; simp
  · rw [Pi.single_eq_of_ne fun h ↦ hj (by simpa using congrArg σ h),
      Pi.single_eq_of_ne hj, smul_zero]

end SignedPerm

/-- The group homomorphism from `(ι → ℤˣ) ⋊[permSignAut ι] Equiv.Perm ι` into the linear isometry
group of `lp (fun _ : ι ↦ ℝ) p`. -/
noncomputable def signedPermHom (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ι → ℤˣ) ⋊[permSignAut ι] Equiv.Perm ι →*
      (lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) p) where
  toFun g := signedPermLinearIsometry p g.left g.right
  map_one' := by
    ext x j
    simp only [SemidirectProduct.one_left, SemidirectProduct.one_right,
      signedPermLinearIsometry_apply, Pi.one_apply, inv_one, Equiv.Perm.coe_one, id_eq,
      Units.val_one, one_smul]; rfl
  map_mul' g₁ g₂ := by
    ext x j
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      signedPermLinearIsometry_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      Pi.mul_apply, permSignAut_apply, mul_inv_rev, Equiv.Perm.coe_mul, Units.val_mul, mul_smul]

/-- Unfolding `signedPermHom` on a semidirect-product element. -/
theorem signedPermHom_def (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : (ι → ℤˣ) ⋊[permSignAut ι] Equiv.Perm ι) :
    signedPermHom ι p g = signedPermLinearIsometry p g.left g.right := by rfl

/-- Evaluation of `signedPermHom` on a semidirect-product element. -/
@[simp, grind =] theorem signedPermHom_apply {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : (ι → ℤˣ) ⋊[permSignAut ι] Equiv.Perm ι) :
    signedPermHom ι p g = signedPermLinearIsometry p g.left g.right := by rfl

/-- The signed-permutation representation `signedPermHom ι p` is injective for every `1 ≤ p ≤ ∞`
and every (possibly empty) index type `ι`. -/
theorem signedPermHom_injective (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (signedPermHom ι p) := by
  classical
  rw [injective_iff_map_eq_one]; intro ⟨ε, σ⟩ hg
  have hsingle : ∀ i : ι,
      signedPermLinearIsometry p ε σ (lp.single p i (1 : ℝ)) = lp.single p i (1 : ℝ) := fun i ↦ by
    simpa [signedPermHom_apply] using
      congrArg (fun U : lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) p ↦
        U (lp.single p i (1 : ℝ))) hg
  have hσ_eq : σ = 1 := Equiv.ext fun i ↦ by
    have hi := congrArg (fun y : lp (fun _ : ι ↦ ℝ) p ↦ y (σ i)) (hsingle i)
    rw [signedPermLinearIsometry_single, lp.single_apply_self] at hi
    by_contra hne; rw [lp.single_apply_ne (E := fun _ : ι ↦ ℝ) p i 1 hne] at hi
    rcases Int.units_eq_one_or (ε (σ i)) with hε | hε <;> simp [hε] at hi
  subst hσ_eq
  have hε_eq : ε = 1 := funext fun i ↦ by
    have hi := congrArg (fun y : lp (fun _ : ι ↦ ℝ) p ↦ y i) (hsingle i)
    rw [signedPermLinearIsometry_single] at hi
    simp only [Equiv.Perm.coe_one, id_eq, lp.single_apply_self, zsmul_one] at hi
    rw [Pi.one_apply]; exact Units.ext (Int.cast_injective (α := ℝ) (by simpa using hi))
  subst hε_eq; rfl

private lemma exists_unique_single_image {ι : Type*} [DecidableEq ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (V : lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) p) (i : ι) :
    ∃ j : ι, V (lp.single p i 1) = lp.single p j (V (lp.single p i 1) j) ∧
      |V (lp.single p i 1) j| = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  set y : lp (fun _ : ι ↦ ℝ) p := V (lp.single p i 1) with hy_def
  have hy_norm : ‖y‖ = 1 := by simp [hy_def, V.norm_map, lp.norm_single hp0]
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, lp.norm_zero] at hy_norm; norm_num at hy_norm
  obtain ⟨j₀, hj₀⟩ : ∃ j, y j ≠ 0 := by by_contra! hall; exact hy_ne (lp.ext (funext hall))
  have hj_uniq : ∀ j₁, y j₁ ≠ 0 → j₁ = j₀ := fun j₁ hj₁ ↦ by
    by_contra hj_ne
    let u : lp (fun _ : ι ↦ ℝ) p := lp.single p j₁ (y j₁)
    let w : lp (fun _ : ι ↦ ℝ) p := y - u
    have hu_ne : u ≠ 0 := fun h0 ↦ hj₁ (by simpa [u] using congrArg (fun z : lp _ p ↦ z j₁) h0)
    have hw_ne : w ≠ 0 := fun h0 ↦ hj₀ (by
      simpa [w, u, lp.single_apply, Pi.single_eq_of_ne (Ne.symm hj_ne)] using
        congrArg (fun z : lp _ p ↦ z j₀) h0)
    have huw_disj : ∀ k, u k * w k = 0 := fun k ↦ by
      by_cases hk : k = j₁
      · subst hk; simp [u, w]
      · simp [u, lp.single_apply, Pi.single_eq_of_ne hk]
    have hab_disj : ∀ k, V.symm u k * V.symm w k = 0 :=
      (forall_apply_mul_eq_zero_map_iff hp_top hp2 V.symm.toLinearIsometry u w).mpr huw_disj
    have hab_sum : V.symm u + V.symm w = lp.single p i 1 := by
      rw [← map_add, show u + w = y by simp [w], hy_def, V.symm_apply_apply]
    have houtside : ∀ k ≠ i, V.symm u k = 0 ∧ V.symm w k = 0 := fun k hk ↦ by
      have hsum_k : V.symm u k + V.symm w k = 0 := by
        simpa [lp.single_apply, Pi.single_eq_of_ne hk] using congrArg (fun z : lp _ p ↦ z k) hab_sum
      exact (mul_eq_zero.mp (hab_disj k)).elim (fun hu0 ↦ ⟨hu0, by linarith⟩)
        fun hw0 ↦ ⟨by linarith, hw0⟩
    rcases mul_eq_zero.mp (hab_disj i) with hui | hwi
    · refine hu_ne (V.symm.injective ?_)
      rw [map_zero]; ext k; exact if hk : k = i then hk ▸ hui else (houtside k hk).1
    · refine hw_ne (V.symm.injective ?_)
      rw [map_zero]; ext k; exact if hk : k = i then hk ▸ hwi else (houtside k hk).2
  have heq : y = lp.single p j₀ (y j₀) := by
    ext k; by_cases hk : k = j₀
    · subst hk; simp
    · rw [lp.single_apply, Pi.single_eq_of_ne hk]; exact not_not.mp fun hne ↦ hk (hj_uniq k hne)
  refine ⟨j₀, heq, ?_⟩
  rwa [heq, lp.norm_single hp0, Real.norm_eq_abs] at hy_norm

/-- **Banach--Lamperti surjectivity.** For `1 ≤ p < ∞` with `p ≠ 2`, every surjective real-linear
isometry of `lp (fun _ : ι ↦ ℝ) p` is a signed coordinate permutation. -/
theorem signedPermHom_surjective (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) : Function.Surjective (signedPermHom ι p) := by
  classical
  intro U
  let f : ι → ι := fun i ↦ (exists_unique_single_image hp_top hp2 U i).choose
  let g : ι → ι := fun j ↦ (exists_unique_single_image hp_top hp2 U.symm j).choose
  have hf : ∀ i, U (lp.single p i 1) = lp.single p (f i) (U (lp.single p i 1) (f i)) ∧
      |U (lp.single p i 1) (f i)| = 1 :=
    fun i ↦ (exists_unique_single_image hp_top hp2 U i).choose_spec
  have hg : ∀ j, U.symm (lp.single p j 1) = lp.single p (g j) (U.symm (lp.single p j 1) (g j)) ∧
      |U.symm (lp.single p j 1) (g j)| = 1 :=
    fun j ↦ (exists_unique_single_image hp_top hp2 U.symm j).choose_spec
  have hinv_pair : ∀ (V W : lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) p)
      (hVW : ∀ z, W (V z) = z) (fV fW : ι → ι)
      (hfV : ∀ i, V (lp.single p i 1) = lp.single p (fV i) (V (lp.single p i 1) (fV i)))
      (hfW : ∀ j, W (lp.single p j 1) = lp.single p (fW j) (W (lp.single p j 1) (fW j)))
      (i : ι), fW (fV i) = i := fun V W hVW fV fW hfV hfW i ↦ by
    set c : ℝ := V (lp.single p i 1) (fV i)
    set d : ℝ := W (lp.single p (fV i) 1) (fW (fV i))
    have hc : V (lp.single p i 1) = c • lp.single (E := fun _ : ι ↦ ℝ) p (fV i) 1 := by
      rw [hfV i, ← lp.single_smul (𝕜 := ℝ), smul_eq_mul, mul_one]
    have hd : W (lp.single p (fV i) 1) = d • lp.single (E := fun _ : ι ↦ ℝ) p (fW (fV i)) 1 := by
      rw [hfW (fV i), ← lp.single_smul (𝕜 := ℝ), smul_eq_mul, mul_one]
    have hcomp : lp.single (E := fun _ : ι ↦ ℝ) p i 1 =
        lp.single (E := fun _ : ι ↦ ℝ) p (fW (fV i)) (c * d) := by
      calc lp.single (E := fun _ : ι ↦ ℝ) p i 1 = W (V (lp.single p i 1)) := (hVW _).symm
        _ = c • (d • lp.single (E := fun _ : ι ↦ ℝ) p (fW (fV i)) 1) := by rw [hc, map_smul, hd]
        _ = lp.single (E := fun _ : ι ↦ ℝ) p (fW (fV i)) (c * d) := by
          rw [smul_smul, ← lp.single_smul (𝕜 := ℝ), smul_eq_mul, mul_one]
    have hi := congrArg (fun z : lp (fun _ : ι ↦ ℝ) p ↦ z i) hcomp
    rw [lp.single_apply_self, lp.single_apply] at hi
    by_contra hne; rw [Pi.single_eq_of_ne (Ne.symm hne)] at hi; exact one_ne_zero hi
  let σ : Equiv.Perm ι :=
    ⟨f, g, hinv_pair U U.symm U.symm_apply_apply f g (fun i ↦ (hf i).1) (fun j ↦ (hg j).1),
      hinv_pair U.symm U U.apply_symm_apply g f (fun j ↦ (hg j).1) (fun i ↦ (hf i).1)⟩
  let ε : ι → ℤˣ := fun j ↦ if U (lp.single p (σ⁻¹ j) 1) j = 1 then 1 else -1
  have hε_val : ∀ i, ((ε (σ i) : ℤ) : ℝ) = U (lp.single p i 1) (σ i) := fun i ↦ by
    have hinv : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
    have habs : |U (lp.single p i 1) (σ i)| = 1 := (hf i).2
    dsimp only [ε]; rw [hinv]
    split_ifs with h1
    · simp [h1]
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1' | hneg1
      · exact absurd h1' h1
      · simp [hneg1]
  refine ⟨⟨ε, σ⟩, ?_⟩
  have hclm : (signedPermLinearIsometry p ε σ).toContinuousLinearEquiv.toContinuousLinearMap =
      U.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine lp.ext_continuousLinearMap (𝕜 := ℝ) hp_top fun i ↦ ContinuousLinearMap.ext fun a ↦ ?_
    have ha : lp.single (E := fun _ : ι ↦ ℝ) p i a =
        a • lp.single (E := fun _ : ι ↦ ℝ) p i 1 := by
      rw [← lp.single_smul (𝕜 := ℝ), smul_eq_mul, mul_one]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      lp.singleContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    have hfi : U (lp.single p i 1) = lp.single p (σ i) (U (lp.single p i 1) (σ i)) := (hf i).1
    rw [signedPermLinearIsometry_single, ha, map_smul, hfi, ← lp.single_smul (𝕜 := ℝ)]
    congr 1; rw [zsmul_eq_mul, smul_eq_mul, hε_val i, mul_comm]
  ext x j; exact congrArg (fun z : lp (fun _ : ι ↦ ℝ) p ↦ z j) (DFunLike.congr_fun hclm x)

/-- **Banach--Lamperti theorem on `lp (fun _ : ι ↦ ℝ) p`.** For `1 ≤ p < ∞` with `p ≠ 2` and any
index type `ι`, the group of surjective real-linear isometries of `lp (fun _ : ι ↦ ℝ) p` is
canonically isomorphic to the semidirect product `(ι → ℤˣ) ⋊[permSignAut ι] Equiv.Perm ι`. -/
noncomputable def banachLampertiEquiv (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    (ι → ℤˣ) ⋊[permSignAut ι] Equiv.Perm ι ≃*
      (lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) p) :=
  MulEquiv.ofBijective (signedPermHom ι p)
    ⟨signedPermHom_injective ι p, signedPermHom_surjective ι p hp_top hp2⟩

/-- Unfolding `banachLampertiEquiv` as `signedPermHom`. -/
theorem banachLampertiEquiv_def (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    (banachLampertiEquiv ι p hp_top hp2 : _ → _) = signedPermHom ι p := by rfl

/-- Evaluation of `banachLampertiEquiv` on a semidirect-product element. -/
@[simp, grind =] theorem banachLampertiEquiv_apply {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) (g : (ι → ℤˣ) ⋊[permSignAut ι] Equiv.Perm ι) :
    banachLampertiEquiv ι p hp_top hp2 g = signedPermLinearIsometry p g.left g.right := by rfl

/-- Underlying `MonoidHom` of `banachLampertiEquiv`. -/
@[grind =] theorem banachLampertiEquiv_toMonoidHom (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    (banachLampertiEquiv ι p hp_top hp2).toMonoidHom = signedPermHom ι p := by rfl

/-- Normal factor homomorphism `(ι → ℤˣ) →* (lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) p)`
acting by coordinatewise sign changes. -/
noncomputable def signLinearIsometryHom (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ι → ℤˣ) →* (lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) p) :=
  (signedPermHom ι p).comp SemidirectProduct.inl

/-- Unfolding `signLinearIsometryHom`. -/
theorem signLinearIsometryHom_def (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    signLinearIsometryHom ι p = (signedPermHom ι p).comp SemidirectProduct.inl := by rfl

/-- Evaluation of `signLinearIsometryHom` on a sign family `ε`. -/
@[simp, grind =] theorem signLinearIsometryHom_apply {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ε : ι → ℤˣ) : signLinearIsometryHom ι p ε = signedPermLinearIsometry p ε 1 := by rfl

/-- Complementary factor homomorphism `Equiv.Perm ι →* (lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] ...)` acting by
coordinate permutations without sign changes. -/
noncomputable def permLinearIsometryHom (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Equiv.Perm ι →* (lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) p) :=
  (signedPermHom ι p).comp SemidirectProduct.inr

/-- Unfolding `permLinearIsometryHom`. -/
theorem permLinearIsometryHom_def (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    permLinearIsometryHom ι p = (signedPermHom ι p).comp SemidirectProduct.inr := by rfl

/-- Evaluation of `permLinearIsometryHom` on a permutation `σ`. -/
@[simp, grind =] theorem permLinearIsometryHom_apply {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (σ : Equiv.Perm ι) : permLinearIsometryHom ι p σ = signedPermLinearIsometry p 1 σ := by rfl

/-- Canonical quotient homomorphism extracting the underlying index permutation of a surjective
linear isometry of `lp (fun _ : ι ↦ ℝ) p` (`1 ≤ p < ∞`, `p ≠ 2`). -/
noncomputable def permProjHom (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    (lp (fun _ : ι ↦ ℝ) p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) p) →* Equiv.Perm ι :=
  SemidirectProduct.rightHom.comp (banachLampertiEquiv ι p hp_top hp2).symm.toMonoidHom

/-- Unfolding `permProjHom`. -/
theorem permProjHom_def (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    permProjHom ι p hp_top hp2 =
      SemidirectProduct.rightHom.comp (banachLampertiEquiv ι p hp_top hp2).symm.toMonoidHom := by
  rfl

/-- `permProjHom` extracts the right coordinate along `banachLampertiEquiv`. -/
@[grind =] theorem permProjHom_banachLampertiEquiv {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) (g : (ι → ℤˣ) ⋊[permSignAut ι] Equiv.Perm ι) :
    permProjHom ι p hp_top hp2 (banachLampertiEquiv ι p hp_top hp2 g) = g.right := by
  rw [permProjHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, SemidirectProduct.rightHom_eq_right]

/-- `permProjHom` recovers `σ` from `signedPermLinearIsometry p ε σ`. -/
@[simp, grind =] theorem permProjHom_signedPermLinearIsometry {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) (ε : ι → ℤˣ) (σ : Equiv.Perm ι) :
    permProjHom ι p hp_top hp2 (signedPermLinearIsometry p ε σ) = σ :=
  permProjHom_banachLampertiEquiv p hp_top hp2 ⟨ε, σ⟩

/-- `signLinearIsometryHom ι p` is injective for every `1 ≤ p ≤ ∞`. -/
theorem signLinearIsometryHom_injective (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (signLinearIsometryHom ι p) :=
  (signedPermHom_injective ι p).comp SemidirectProduct.inl_injective

/-- `permLinearIsometryHom ι p` is injective for every `1 ≤ p ≤ ∞`. -/
theorem permLinearIsometryHom_injective (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (permLinearIsometryHom ι p) :=
  (signedPermHom_injective ι p).comp SemidirectProduct.inr_injective

/-- `permProjHom ι p hp_top hp2` is surjective onto `Equiv.Perm ι`. -/
theorem permProjHom_surjective (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) : Function.Surjective (permProjHom ι p hp_top hp2) :=
  SemidirectProduct.rightHom_surjective.comp (banachLampertiEquiv ι p hp_top hp2).symm.surjective

/-- The sign subgroup lies in the kernel of `permProjHom`. -/
@[simp, grind =] theorem permProjHom_comp_signLinearIsometryHom (ι : Type*) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    (permProjHom ι p hp_top hp2).comp (signLinearIsometryHom ι p) = 1 := by
  ext ε i; simp [signLinearIsometryHom_apply]

/-- `permLinearIsometryHom` is a group-homomorphic section of `permProjHom`. -/
@[simp, grind =] theorem permProjHom_comp_permLinearIsometryHom (ι : Type*) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    (permProjHom ι p hp_top hp2).comp (permLinearIsometryHom ι p) =
      MonoidHom.id (Equiv.Perm ι) := by
  ext σ i; simp [permLinearIsometryHom_apply]

/-- The image of `signLinearIsometryHom` equals the kernel of `permProjHom`. -/
theorem range_signLinearIsometryHom_eq_ker_permProjHom (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    (signLinearIsometryHom ι p).range = (permProjHom ι p hp_top hp2).ker := by
  ext U; obtain ⟨⟨ε, σ⟩, rfl⟩ := (banachLampertiEquiv ι p hp_top hp2).surjective U
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker, signLinearIsometryHom_apply,
    banachLampertiEquiv_apply, permProjHom_signedPermLinearIsometry]
  refine ⟨fun ⟨ε', hε'⟩ ↦ ?_, fun hσ ↦ hσ ▸ ⟨ε, rfl⟩⟩
  exact (congrArg SemidirectProduct.right
    (signedPermHom_injective ι p (a₁ := ⟨ε', 1⟩) (a₂ := ⟨ε, σ⟩) hε')).symm

/-- **Short exactness of the Banach--Lamperti decomposition.** For `1 ≤ p < ∞`, `p ≠ 2`, the pair
`(signLinearIsometryHom ι p, permProjHom ι p hp_top hp2)` is multiplicatively exact. -/
theorem mulExact_signLinearIsometryHom_permProjHom (ι : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    Function.MulExact (signLinearIsometryHom ι p) (permProjHom ι p hp_top hp2) :=
  MonoidHom.mulExact_iff.mpr (range_signLinearIsometryHom_eq_ker_permProjHom ι p hp_top hp2).symm

/-! #### Sharpness Witness at `p = 2`: Planar Givens Rotation on `ℓ₂(ℤ, ℝ)` -/

private noncomputable def givensLinearMap (sgn : ℝ) :
    lp (fun _ : ℤ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  let c : ℝ := (Real.sqrt 2)⁻¹
  LinearMap.id +
    (lp.lsingle 2 (0 : ℤ)).comp
      ((c - 1) • lp.evalₗ (𝕜 := ℝ) (fun _ : ℤ ↦ ℝ) 2 0 -
        (sgn * c) • lp.evalₗ (𝕜 := ℝ) (fun _ : ℤ ↦ ℝ) 2 1) +
    (lp.lsingle 2 (1 : ℤ)).comp
      ((sgn * c) • lp.evalₗ (𝕜 := ℝ) (fun _ : ℤ ↦ ℝ) 2 0 +
        (c - 1) • lp.evalₗ (𝕜 := ℝ) (fun _ : ℤ ↦ ℝ) 2 1)

private lemma givensLinearMap_apply_zero (sgn : ℝ) (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    givensLinearMap sgn x 0 = (Real.sqrt 2)⁻¹ * x 0 - sgn * (Real.sqrt 2)⁻¹ * x 1 := by
  simp only [givensLinearMap, LinearMap.add_apply, LinearMap.id_coe, id_eq, LinearMap.comp_apply,
    lp.lsingle_apply, LinearMap.sub_apply, LinearMap.smul_apply, lp.evalₗ_apply, smul_eq_mul,
    lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : ℤ) ≠ 1)]; ring

private lemma givensLinearMap_apply_one (sgn : ℝ) (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    givensLinearMap sgn x 1 = sgn * (Real.sqrt 2)⁻¹ * x 0 + (Real.sqrt 2)⁻¹ * x 1 := by
  simp only [givensLinearMap, LinearMap.add_apply, LinearMap.id_coe, id_eq, LinearMap.comp_apply,
    lp.lsingle_apply, LinearMap.sub_apply, LinearMap.smul_apply, lp.evalₗ_apply, smul_eq_mul,
    lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : ℤ) ≠ 0)]; ring

private lemma givensLinearMap_apply_of_ne (sgn : ℝ) (x : lp (fun _ : ℤ ↦ ℝ) 2)
    {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) : givensLinearMap sgn x k = x k := by
  simp [givensLinearMap, hk0, hk1]

private lemma givensLinearMap_comp_apply (sgn₁ sgn₂ : ℝ) (hsgn : sgn₁ + sgn₂ = 0)
    (hsgn_sq : sgn₁ * sgn₂ = -1) (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    givensLinearMap sgn₁ (givensLinearMap sgn₂ x) = x := by
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext k; by_cases hk0 : k = 0
  · subst hk0
    rw [givensLinearMap_apply_zero, givensLinearMap_apply_zero, givensLinearMap_apply_one]
    linear_combination (2 * x 0) * hsq - ((Real.sqrt 2)⁻¹ ^ 2 * x 1) * hsgn -
      ((Real.sqrt 2)⁻¹ ^ 2 * x 0) * hsgn_sq
  · by_cases hk1 : k = 1
    · subst hk1
      rw [givensLinearMap_apply_one, givensLinearMap_apply_zero, givensLinearMap_apply_one]
      linear_combination (2 * x 1) * hsq + ((Real.sqrt 2)⁻¹ ^ 2 * x 0) * hsgn -
        ((Real.sqrt 2)⁻¹ ^ 2 * x 1) * hsgn_sq
    · rw [givensLinearMap_apply_of_ne _ _ hk0 hk1, givensLinearMap_apply_of_ne _ _ hk0 hk1]

/-- The planar $45^\circ$ Givens rotation on coordinates `0` and `1` of `lp (fun _ : ℤ ↦ ℝ) 2`,
fixing all other coordinates. -/
noncomputable def givensRotationLinearIsometry :
    lp (fun _ : ℤ ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 where
  toLinearMap := givensLinearMap 1
  invFun := givensLinearMap (-1)
  left_inv x := givensLinearMap_comp_apply (-1) 1 (by norm_num) (by norm_num) x
  right_inv x := givensLinearMap_comp_apply 1 (-1) (by norm_num) (by norm_num) x
  norm_map' x := by
    set y := givensLinearMap 1 x; let s : Finset ℤ := {0, 1}
    have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have htail : y - ∑ i ∈ s, lp.single 2 i (y i) = x - ∑ i ∈ s, lp.single 2 i (x i) := by
      ext k; by_cases hk0 : k = 0
      · subst hk0; simp [s]
      · by_cases hk1 : k = 1
        · subst hk1; simp [s]
        · simp [s, hk0, hk1, y, givensLinearMap_apply_of_ne 1 x hk0 hk1]
    have hsum_eq : ∑ i ∈ s, ‖y i‖ ^ (2 : ℝ≥0∞).toReal = ∑ i ∈ s, ‖x i‖ ^ (2 : ℝ≥0∞).toReal := by
      have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, y,
        givensLinearMap_apply_zero, givensLinearMap_apply_one]
      linear_combination (2 * (x 0 ^ 2 + x 1 ^ 2)) * hsq
    have hy := lp.norm_sub_norm_compl_sub_single hp2 y s
    have hx := lp.norm_sub_norm_compl_sub_single hp2 x s
    rw [htail, hsum_eq] at hy
    have hrpow : ‖y‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ) := by
      simp only [ENNReal.toReal_ofNat] at hy hx; linarith
    exact (Real.rpow_left_inj (norm_nonneg y) (norm_nonneg x) (by norm_num : (2 : ℝ) ≠ 0)).mp hrpow

/-- Coordinate `0` formula for `givensRotationLinearIsometry`. -/
@[simp, grind =] theorem givensRotationLinearIsometry_apply_zero (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    givensRotationLinearIsometry x 0 = (Real.sqrt 2)⁻¹ * (x 0 - x 1) := by
  change givensLinearMap 1 x 0 = _; rw [givensLinearMap_apply_zero]; ring

/-- Coordinate `1` formula for `givensRotationLinearIsometry`. -/
@[simp, grind =] theorem givensRotationLinearIsometry_apply_one (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    givensRotationLinearIsometry x 1 = (Real.sqrt 2)⁻¹ * (x 0 + x 1) := by
  change givensLinearMap 1 x 1 = _; rw [givensLinearMap_apply_one]; ring

/-- Outside `{0, 1}`, `givensRotationLinearIsometry` acts as the identity. -/
theorem givensRotationLinearIsometry_apply_of_ne (x : lp (fun _ : ℤ ↦ ℝ) 2)
    {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) : givensRotationLinearIsometry x k = x k :=
  givensLinearMap_apply_of_ne 1 x hk0 hk1

/-- Explicit coordinate formula for `givensRotationLinearIsometry`. -/
theorem givensRotationLinearIsometry_def (x : lp (fun _ : ℤ ↦ ℝ) 2) (k : ℤ) :
    givensRotationLinearIsometry x k =
      if k = 0 then (Real.sqrt 2)⁻¹ * (x 0 - x 1)
      else if k = 1 then (Real.sqrt 2)⁻¹ * (x 0 + x 1) else x k := by
  split_ifs with h0 h1
  · exact h0 ▸ givensRotationLinearIsometry_apply_zero x
  · exact h1 ▸ givensRotationLinearIsometry_apply_one x
  · exact givensRotationLinearIsometry_apply_of_ne x h0 h1

/-- **Sharpness of `p ≠ 2` in the Banach--Lamperti theorem.** The planar $45^\circ$ Givens rotation
on `lp (fun _ : ℤ ↦ ℝ) 2` is not a signed coordinate permutation. -/
theorem givensRotationLinearIsometry_notMem_range_signedPermHom :
    givensRotationLinearIsometry ∉ Set.range (signedPermHom ℤ 2) := by
  rintro ⟨⟨ε, σ⟩, hR⟩
  let e0 : lp (fun _ : ℤ ↦ ℝ) 2 := lp.single 2 (0 : ℤ) (1 : ℝ)
  have h0 := congrArg (fun U : lp (fun _ : ℤ ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 ↦ U e0 0) hR
  have h1 := congrArg (fun U : lp (fun _ : ℤ ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 ↦ U e0 1) hR
  simp only [e0, signedPermHom_apply, signedPermLinearIsometry_single,
    givensRotationLinearIsometry_apply_zero, givensRotationLinearIsometry_apply_one,
    lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : ℤ) ≠ 0),
    sub_zero, add_zero, mul_one] at h0 h1
  have hc_ne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hσ0 : σ 0 = 0 := by
    by_contra hne; rw [Pi.single_eq_of_ne (Ne.symm hne)] at h0; exact hc_ne h0.symm
  have hσ1 : σ 0 = 1 := by
    by_contra hne; rw [Pi.single_eq_of_ne (Ne.symm hne)] at h1; exact hc_ne h1.symm
  omega

/-- At `p = 2`, `signedPermHom ℤ 2` fails to be surjective. -/
theorem not_surjective_signedPermHom_two_int : ¬ Function.Surjective (signedPermHom ℤ 2) :=
  fun hsurj ↦ givensRotationLinearIsometry_notMem_range_signedPermHom (hsurj _)

end BanachLamperti

/-! ### Non-Embeddability of `ℓ₂(ℕ, 𝕜)` into `ℓ_p(ι, 𝕜)` for `1 ≤ p < ∞`, `p ≠ 2` -/

section NonEmbeddability

section GlidingHumpHelpers

private noncomputable def coordTrunc {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    (F : Finset ι) (y : lp (fun _ : ι ↦ 𝕜) p) : lp (fun _ : ι ↦ 𝕜) p := by
  classical exact ∑ i ∈ F, lp.single p i (y i)

private lemma coordTrunc_apply {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    (F : Finset ι) (y : lp (fun _ : ι ↦ 𝕜) p) (j : ι) :
    coordTrunc F y j = by classical exact if j ∈ F then y j else 0 := by
  classical
  simp only [coordTrunc, lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Finset.sum_pi_single]

private abbrev stdBasisL2 (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n 1

variable {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma norm_coordTrunc_rpow (hp_top : p ≠ ∞) (F : Finset ι) (y : lp (fun _ : ι ↦ 𝕜) p) :
    ‖coordTrunc F y‖ ^ p.toReal = ∑ i ∈ F, ‖y i‖ ^ p.toReal := by
  classical simpa [coordTrunc] using lp.norm_sum_single (toReal_pos_of_ne_top hp_top) y F

private lemma norm_coordTrunc_le (hp_top : p ≠ ∞) (F : Finset ι)
    (y : lp (fun _ : ι ↦ 𝕜) p) : ‖coordTrunc F y‖ ≤ ‖y‖ := by
  have hp0 := toReal_pos_of_ne_top hp_top
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0, norm_coordTrunc_rpow hp_top]
  exact lp.sum_rpow_le_norm_rpow hp0 y F

private lemma tendsto_norm_coordTrunc_atTop_zero (hp_top : p ≠ ∞)
    (T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) p) (F : Finset ι) :
    Tendsto (fun n : ℕ ↦ ‖coordTrunc F (T (stdBasisL2 𝕜 n))‖) atTop (𝓝 0) := by
  classical
  have hp0 := toReal_pos_of_ne_top hp_top
  have hterm : ∀ i : ι, Tendsto (fun n : ℕ ↦ ‖T (stdBasisL2 𝕜 n) i‖ ^ p.toReal) atTop (𝓝 0) :=
    fun i ↦ by
      let f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := (lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p i).comp T
      have hsummable : Summable (fun n : ℕ ↦ ‖T (stdBasisL2 𝕜 n) i‖ ^ (2 : ℝ)) :=
        summable_of_sum_le (fun _ ↦ by positivity) fun s ↦ by
          simpa [f, stdBasisL2, ENNReal.toReal_ofNat] using
            f.sum_norm_lp_single_rpow_le (p := 2) (by simp) s
      have hc := ((Real.continuous_rpow_const (by positivity : 0 ≤ p.toReal / 2)).continuousAt
        ).tendsto.comp hsummable.tendsto_atTop_zero
      rw [Real.zero_rpow (div_ne_zero hp0.ne' two_ne_zero)] at hc
      refine hc.congr fun n ↦ ?_
      dsimp; rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ two_ne_zero]
  have hsum : Tendsto (fun n : ℕ ↦ ∑ i ∈ F, ‖T (stdBasisL2 𝕜 n) i‖ ^ p.toReal) atTop (𝓝 0) := by
    induction F using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      have h := (hterm a).add ih; rw [add_zero] at h
      exact h.congr fun n ↦ (Finset.sum_cons has).symm
  have hsum' : Tendsto (fun n : ℕ ↦ ‖coordTrunc F (T (stdBasisL2 𝕜 n))‖ ^ p.toReal)
      atTop (𝓝 0) := by simpa only [norm_coordTrunc_rpow hp_top] using hsum
  have hcomp := ((Real.continuous_rpow_const
    (by positivity : 0 ≤ 1 / p.toReal)).continuousAt).tendsto.comp hsum'
  rw [Real.zero_rpow (one_div_ne_zero hp0.ne')] at hcomp
  refine hcomp.congr fun n ↦ ?_
  dsimp; rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma exists_gt_disjoint_norm_sub_coordTrunc_lt (hp_top : p ≠ ∞)
    (T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) p) (F : Finset ι) (M : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (S : Finset ι), M < n ∧ Disjoint F S ∧
      ‖T (stdBasisL2 𝕜 n) - coordTrunc S (T (stdBasisL2 𝕜 n))‖ < ε := by
  classical
  have hev : ∀ᶠ n in atTop, ‖coordTrunc F (T (stdBasisL2 𝕜 n))‖ < ε / 2 :=
    (tendsto_order.mp (tendsto_norm_coordTrunc_atTop_zero hp_top T F)).2 (ε / 2) (half_pos hε)
  obtain ⟨n, hn_lt, hn_gt⟩ := (hev.and (eventually_gt_atTop M)).exists
  set y : lp (fun _ : ι ↦ 𝕜) p := T (stdBasisL2 𝕜 n)
  let z : lp (fun _ : ι ↦ 𝕜) p := y - coordTrunc F y
  obtain ⟨S₀, hclose⟩ :=
    ((lp.hasSum_single hp_top z).eventually (Metric.ball_mem_nhds z (half_pos hε))).exists
  change dist (∑ i ∈ S₀, lp.single p i (z i)) z < ε / 2 at hclose
  have hsum_eq : (∑ i ∈ S₀, lp.single p i (z i)) = coordTrunc (S₀ \ F) y := by
    ext j; rw [lp.coeFn_sum, Finset.sum_apply, coordTrunc_apply]
    simp only [lp.single_apply, Finset.sum_pi_single, Finset.mem_sdiff, z, lp.coeFn_sub,
      Pi.sub_apply, coordTrunc_apply]
    by_cases hjF : j ∈ F <;> by_cases hjS : j ∈ S₀ <;> simp [hjF, hjS]
  rw [dist_eq_norm, hsum_eq, norm_sub_rev] at hclose
  refine ⟨n, S₀ \ F, hn_gt, Finset.disjoint_sdiff, ?_⟩
  have hsplit : y - coordTrunc (S₀ \ F) y = coordTrunc F y + (z - coordTrunc (S₀ \ F) y) := by
    dsimp only [z]; abel
  calc ‖y - coordTrunc (S₀ \ F) y‖
      = ‖coordTrunc F y + (z - coordTrunc (S₀ \ F) y)‖ := congrArg norm hsplit
    _ ≤ ‖coordTrunc F y‖ + ‖z - coordTrunc (S₀ \ F) y‖ := norm_add_le _ _
    _ < ε := by linarith

private noncomputable def humpState [DecidableEq ι] (hp_top : p ≠ ∞)
    (T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) p) {ε : ℝ} (hε : 0 < ε) :
    ℕ → ℕ × Finset ι × Finset ι
  | 0 =>
    let h := exists_gt_disjoint_norm_sub_coordTrunc_lt hp_top T ∅ 0 hε
    (h.choose, h.choose_spec.choose, h.choose_spec.choose)
  | k + 1 =>
    let prev := humpState hp_top T hε k
    let h := exists_gt_disjoint_norm_sub_coordTrunc_lt hp_top T prev.2.2 prev.1 hε
    (h.choose, h.choose_spec.choose, prev.2.2 ∪ h.choose_spec.choose)

private lemma exists_strictMono_pairwiseDisjoint_norm_sub_lt (hp_top : p ≠ ∞)
    (T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ → ℕ) (S : ℕ → Finset ι),
      StrictMono n ∧ (∀ ⦃j k⦄, j ≠ k → Disjoint (S j) (S k)) ∧
      ∀ k, ‖T (stdBasisL2 𝕜 (n k)) - coordTrunc (S k) (T (stdBasisL2 𝕜 (n k)))‖ < ε := by
  classical
  let st := humpState hp_top T hε
  let n : ℕ → ℕ := fun k ↦ (st k).1
  let S : ℕ → Finset ι := fun k ↦ (st k).2.1
  let U : ℕ → Finset ι := fun k ↦ (st k).2.2
  have hstep : ∀ k, n k < n (k + 1) ∧ Disjoint (U k) (S (k + 1)) ∧ U (k + 1) = U k ∪ S (k + 1) := by
    intro k; dsimp [n, S, U, st, humpState]
    set h := exists_gt_disjoint_norm_sub_coordTrunc_lt hp_top T (st k).2.2 (st k).1 hε
    exact ⟨h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1, rfl⟩
  have hsub : ∀ k j, j ≤ k → S j ⊆ U k := by
    intro k; induction k with
    | zero => intro j hj; obtain rfl := Nat.eq_zero_of_le_zero hj; exact Subset.rfl
    | succ k ih =>
      intro j hj; rw [(hstep k).2.2]
      exact (Nat.of_le_succ hj).elim (fun hle ↦ (ih j hle).trans Finset.subset_union_left)
        fun h ↦ h ▸ Finset.subset_union_right
  have hdisj_lt : ∀ {j k}, j < k → Disjoint (S j) (S k) := by
    rintro j (_ | m) hjk; · omega
    exact Disjoint.mono_left (hsub m j (Nat.lt_succ_iff.mp hjk)) (hstep m).2.1
  have hpair : ∀ ⦃j k⦄, j ≠ k → Disjoint (S j) (S k) := fun j k hjk ↦
    (lt_or_gt_of_ne hjk).elim hdisj_lt fun hgt ↦ (hdisj_lt hgt).symm
  have happrox : ∀ k, ‖T (stdBasisL2 𝕜 (n k)) -
      coordTrunc (S k) (T (stdBasisL2 𝕜 (n k)))‖ < ε := by
    rintro (_ | k)
    · exact (exists_gt_disjoint_norm_sub_coordTrunc_lt hp_top T ∅ 0 hε).choose_spec.choose_spec.2.2
    · exact (exists_gt_disjoint_norm_sub_coordTrunc_lt hp_top T (st k).2.2 (st k).1
        hε).choose_spec.choose_spec.2.2
  exact ⟨n, S, strictMono_nat_of_lt_succ fun k ↦ (hstep k).1, hpair, happrox⟩

private lemma norm_sum_rpow_of_pairwiseDisjoint (hp_top : p ≠ ∞)
    {S : ℕ → Finset ι} (hS : ∀ ⦃j k⦄, j ≠ k → Disjoint (S j) (S k))
    {u : ℕ → lp (fun _ : ι ↦ 𝕜) p} (hu : ∀ k i, i ∉ S k → u k i = 0) (s : Finset ℕ) :
    ‖∑ k ∈ s, u k‖ ^ p.toReal = ∑ k ∈ s, ‖u k‖ ^ p.toReal := by
  have hp0 := toReal_pos_of_ne_top hp_top
  have hadd : ∀ {v w : lp (fun _ : ι ↦ 𝕜) p}, (∀ i, v i = 0 ∨ w i = 0) →
      ‖v + w‖ ^ p.toReal = ‖v‖ ^ p.toReal + ‖w‖ ^ p.toReal := fun {v w} hvw ↦ by
    refine (lp.hasSum_norm hp0 (v + w)).unique ?_
    convert (lp.hasSum_norm hp0 v).add (lp.hasSum_norm hp0 w) using 1
    ext i; simp only [lp.coeFn_add, Pi.add_apply]
    rcases hvw i with h0 | h0 <;> simp [h0, Real.zero_rpow hp0.ne']
  induction s using Finset.cons_induction with
  | empty => simp [Real.zero_rpow hp0.ne']
  | cons a t hat ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    refine hadd fun i ↦ ?_
    by_cases hi : i ∈ S a
    · right; rw [lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun k hk ↦ hu k i fun hik ↦ ?_
      have hne : a ≠ k := by rintro rfl; exact hat hk
      exact Finset.disjoint_left.mp (hS hne) hi hik
    · exact Or.inl (hu a i hi)

private lemma glidingHump_block_bounds (hp_top : p ≠ ∞)
    (T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) p) {c : ℝ} (hc : 0 < c)
    (hT_low : ∀ x : lp (fun _ : ℕ ↦ 𝕜) 2, c * ‖x‖ ≤ ‖T x‖) {N : ℕ} (hN : 1 ≤ N) :
    (c * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (‖T‖ + c / 2) * (N : ℝ) ^ (1 / p.toReal)) ∧
      ((c / 2) * (N : ℝ) ^ (1 / p.toReal) ≤ (‖T‖ + c / 2) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
  classical
  have hp0 := toReal_pos_of_ne_top hp_top
  set η : ℝ := c / 2; have hη : 0 < η := half_pos hc
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set ε : ℝ := η / N
  obtain ⟨n, S, hn_mono, hS_disj, happrox⟩ :=
    exists_strictMono_pairwiseDisjoint_norm_sub_lt hp_top T (div_pos hη hN_pos)
  let x : lp (fun _ : ℕ ↦ 𝕜) 2 := ∑ k ∈ Finset.range N, stdBasisL2 𝕜 (n k)
  let u : ℕ → lp (fun _ : ι ↦ 𝕜) p := fun k ↦ coordTrunc (S k) (T (stdBasisL2 𝕜 (n k)))
  let w : lp (fun _ : ι ↦ 𝕜) p := ∑ k ∈ Finset.range N, u k
  have hx_norm : ‖x‖ = (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsum : x = ∑ m ∈ (Finset.range N).image n, lp.single 2 m ((fun _ : ℕ ↦ (1 : 𝕜)) m) :=
      (Finset.sum_image fun _ _ _ _ h ↦ hn_mono.injective h).symm
    have hsq : ‖x‖ ^ 2 = (N : ℝ) := by
      rw [hsum, lp.norm_sum_single_sq]; simp [Finset.card_image_of_injective _ hn_mono.injective]
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow] at hsqrt
  have hw_rpow : ‖w‖ ^ p.toReal = ∑ k ∈ Finset.range N, ‖u k‖ ^ p.toReal :=
    norm_sum_rpow_of_pairwiseDisjoint hp_top hS_disj
      (fun k i hi ↦ by simp [u, coordTrunc_apply, hi]) (Finset.range N)
  have herr : ‖T x - w‖ ≤ η := by
    have hdiff : T x - w = ∑ k ∈ Finset.range N, (T (stdBasisL2 𝕜 (n k)) - u k) := by
      simp [x, w, map_sum, Finset.sum_sub_distrib]
    calc ‖T x - w‖ ≤ ∑ k ∈ Finset.range N, ‖T (stdBasisL2 𝕜 (n k)) - u k‖ := hdiff ▸ norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, ε := Finset.sum_le_sum fun k _ ↦ (happrox k).le
      _ = η := by simp [ε, mul_div_cancel₀ η hN_pos.ne']
  have hTx_le_w : ‖T x‖ ≤ ‖w‖ + η :=
    (congrArg norm (by abel : T x = w + (T x - w))).trans_le ((norm_add_le _ _).trans (by linarith))
  have hw_le_Tx : ‖w‖ ≤ ‖T x‖ + η :=
    (congrArg norm (by abel : w = T x - (T x - w))).trans_le ((norm_sub_le _ _).trans (by linarith))
  have hw_upper : ‖w‖ ≤ ‖T‖ * (N : ℝ) ^ (1 / p.toReal) := by
    rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp0, hw_rpow,
      Real.mul_rpow (norm_nonneg T) (by positivity),
      ← Real.rpow_mul hN_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    calc ∑ k ∈ Finset.range N, ‖u k‖ ^ p.toReal
        ≤ ∑ _k ∈ Finset.range N, ‖T‖ ^ p.toReal := Finset.sum_le_sum fun k _ ↦
          Real.rpow_le_rpow (norm_nonneg _) ((norm_coordTrunc_le hp_top _ _).trans
            ((T.le_opNorm _).trans_eq
              (by simp [stdBasisL2, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]))) hp0.le
      _ = ‖T‖ ^ p.toReal * (N : ℝ) := by simp [mul_comm]
  have hw_lower : η * (N : ℝ) ^ (1 / p.toReal) ≤ ‖w‖ := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (norm_nonneg _) hp0, hw_rpow,
      Real.mul_rpow hη.le (by positivity),
      ← Real.rpow_mul hN_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    calc η ^ p.toReal * (N : ℝ) = ∑ _k ∈ Finset.range N, η ^ p.toReal := by simp [mul_comm]
      _ ≤ ∑ k ∈ Finset.range N, ‖u k‖ ^ p.toReal := Finset.sum_le_sum fun k _ ↦ by
          refine Real.rpow_le_rpow hη.le ?_ hp0.le
          have hlow_k : c ≤ ‖T (stdBasisL2 𝕜 (n k))‖ := by
            simpa [stdBasisL2, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using
              hT_low (stdBasisL2 𝕜 (n k))
          have htri := (congrArg norm (by abel : T (stdBasisL2 𝕜 (n k)) =
            u k + (T (stdBasisL2 𝕜 (n k)) - u k))).trans_le (norm_add_le _ _)
          linarith [(happrox k).le, div_le_self hη.le hN_one, show c - η = η by simp [η]; ring]
  have h1_le_p : 1 ≤ (N : ℝ) ^ (1 / p.toReal) := by
    simpa using Real.rpow_le_rpow zero_le_one hN_one (by positivity : 0 ≤ 1 / p.toReal)
  have h1_le_2 : 1 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one hN_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact ⟨by nlinarith [hx_norm ▸ hT_low x], by nlinarith [hx_norm ▸ T.le_opNorm x]⟩

end GlidingHumpHelpers

/-- **Non-embeddability of `ℓ₂(ℕ, 𝕜)` into `ℓ_p(ι, 𝕜)` (`1 ≤ p < ∞`, `p ≠ 2`).** For real or
complex scalars `𝕜` (`[RCLike 𝕜]`), any index type `ι`, and any exponent `1 ≤ p < ∞` with `p ≠ 2`,
no continuous linear operator `T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) p` is bounded
below by a positive multiple of the norm. -/
theorem not_exists_norm_le_mul_norm_l2_to_lp {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) p) :
    ¬ ∃ c > 0, ∀ x : lp (fun _ : ℕ ↦ 𝕜) 2, c * ‖x‖ ≤ ‖T x‖ := by
  rintro ⟨c, hc, hT_low⟩
  have hp0 := toReal_pos_of_ne_top hp_top
  set η : ℝ := c / 2; have hη : 0 < η := half_pos hc
  rcases lt_or_gt_of_ne (toReal_ne_two hp_top hp2) with hlt | hgt
  · have hβ : 0 < 1 / p.toReal - 1 / 2 := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hlt)
    have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / p.toReal - 1 / 2)) atTop atTop :=
      (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hgt_N, hN1⟩ :=
      ((hlim.eventually_gt_atTop ((‖T‖ + η) / η)).and (eventually_ge_atTop 1)).exists
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN1)
    have hb : η * (N : ℝ) ^ (1 / p.toReal) ≤ (‖T‖ + η) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      (glidingHump_block_bounds hp_top T hc hT_low hN1).2
    have hdiv : (N : ℝ) ^ (1 / p.toReal - 1 / 2) ≤ (‖T‖ + η) / η := by
      rw [Real.rpow_sub hN_pos, div_le_div_iff₀ (Real.rpow_pos_of_pos hN_pos _) hη]; linarith
    exact lt_irrefl _ (hgt_N.trans_le hdiv)
  · have hα : 0 < 1 / 2 - 1 / p.toReal :=
      sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hgt)
    have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 - 1 / p.toReal)) atTop atTop :=
      (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hgt_N, hN1⟩ :=
      ((hlim.eventually_gt_atTop ((‖T‖ + η) / c)).and (eventually_ge_atTop 1)).exists
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN1)
    have hb : c * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (‖T‖ + η) * (N : ℝ) ^ (1 / p.toReal) :=
      (glidingHump_block_bounds hp_top T hc hT_low hN1).1
    have hdiv : (N : ℝ) ^ (1 / 2 - 1 / p.toReal) ≤ (‖T‖ + η) / c := by
      rw [Real.rpow_sub hN_pos, div_le_div_iff₀ (Real.rpow_pos_of_pos hN_pos _) hc]; linarith
    exact lt_irrefl _ (hgt_N.trans_le hdiv)

/-- **No continuous linear map `ℓ₂(ℕ, 𝕜) →L[𝕜] ℓ_p(ι, 𝕜)` (`1 ≤ p < ∞`, `p ≠ 2`) is
antilipschitz.** -/
theorem not_antilipschitzWith_l2_to_lp {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) p) (K : ℝ≥0) :
    ¬ AntilipschitzWith K T := by
  intro hanti
  rcases eq_or_ne K 0 with rfl | hK
  · have h0 := hanti.le_mul_norm_sub (stdBasisL2 𝕜 0) 0
    simp [stdBasisL2, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] at h0; linarith
  · have hK_pos : 0 < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    refine not_exists_norm_le_mul_norm_l2_to_lp hp_top hp2 T ⟨(K : ℝ)⁻¹, inv_pos.mpr hK_pos, ?_⟩
    intro x; have hx : ‖x‖ ≤ (K : ℝ) * ‖T x‖ := by simpa using hanti.le_mul_norm_sub x 0
    rwa [inv_mul_le_iff₀ hK_pos]

/-- **There exists no linear isometric embedding `ℓ₂(ℕ, 𝕜) →ₗᵢ[𝕜] ℓ_p(ι, 𝕜)` for `1 ≤ p < ∞`,
`p ≠ 2`.** -/
theorem isEmpty_linearIsometry_l2_to_lp {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    IsEmpty (lp (fun _ : ℕ ↦ 𝕜) 2 →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p) :=
  ⟨fun L ↦ not_exists_norm_le_mul_norm_l2_to_lp hp_top hp2 L.toContinuousLinearMap
    ⟨1, zero_lt_one, fun x ↦ by simp [L.norm_map]⟩⟩

/-- **There exists no linear isometric equivalence `ℓ₂(ℕ, 𝕜) ≃ₗᵢ[𝕜] ℓ_p(ι, 𝕜)` for `1 ≤ p < ∞`,
`p ≠ 2`.** -/
theorem isEmpty_linearIsometryEquiv_l2_to_lp {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    IsEmpty (lp (fun _ : ℕ ↦ 𝕜) 2 ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p) :=
  ⟨fun U ↦ (isEmpty_linearIsometry_l2_to_lp hp_top hp2).false U.toLinearIsometry⟩

/-! #### Extension-by-Zero Isometric Embeddings and Sharpness Witness at `p = 2` -/

section ExtendByZero

private noncomputable def extendByZeroFun {ι' ι E : Type*} [Zero E] (κ : ι' ↪ ι)
    (x : ι' → E) (j : ι) : E := by
  classical exact if h : ∃ i, κ i = j then x h.choose else 0

private lemma extendByZeroFun_apply_embedding {ι' ι E : Type*} [Zero E] (κ : ι' ↪ ι)
    (x : ι' → E) (i : ι') : extendByZeroFun κ x (κ i) = x i := by
  classical
  have hex : ∃ i', κ i' = κ i := ⟨i, rfl⟩
  simp only [extendByZeroFun, hex, ↓reduceDIte]; exact congrArg x (κ.injective hex.choose_spec)

private lemma extendByZeroFun_apply_of_notMem_range {ι' ι E : Type*} [Zero E] (κ : ι' ↪ ι)
    (x : ι' → E) {j : ι} (hj : j ∉ Set.range κ) : extendByZeroFun κ x j = 0 := by
  classical simp [extendByZeroFun, show ¬ ∃ i, κ i = j from hj]

private noncomputable def rangeInvFun {ι' ι : Type*} (κ : ι' ↪ ι) (i₀ : ι') (j : ι) : ι' := by
  classical exact if h : ∃ i, κ i = j then h.choose else i₀

private lemma rangeInvFun_injOn {ι' ι : Type*} (κ : ι' ↪ ι) (i₀ : ι') :
    (Set.range κ).InjOn (rangeInvFun κ i₀) := by
  classical
  rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hgeq
  have happ : ∀ i, rangeInvFun κ i₀ (κ i) = i := fun i ↦ by
    have hex : ∃ i', κ i' = κ i := ⟨i, rfl⟩
    simp only [rangeInvFun, hex, ↓reduceDIte]; exact κ.injective hex.choose_spec
  rw [happ i₁, happ i₂] at hgeq; exact congrArg κ hgeq

private lemma extendByZeroFun_eq_indicator {ι' ι E : Type*} [Zero E] (κ : ι' ↪ ι) (i₀ : ι')
    (x : ι' → E) : extendByZeroFun κ x = (Set.range κ).indicator (x ∘ rangeInvFun κ i₀) := by
  classical
  ext j; by_cases hj : ∃ i, κ i = j <;> simp [extendByZeroFun, rangeInvFun, Set.mem_range, hj]

private lemma memℓp_extendByZeroFun {ι' ι E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (κ : ι' ↪ ι) (x : lp (fun _ : ι' ↦ E) p) : Memℓp (extendByZeroFun κ x) p := by
  by_cases hne : Nonempty ι'
  · obtain ⟨i₀⟩ := hne; rw [extendByZeroFun_eq_indicator κ i₀ x]
    exact (lp.memℓp x).indicator_comp (rangeInvFun_injOn κ i₀)
  · have : IsEmpty ι' := not_nonempty_iff.mp hne
    rw [show extendByZeroFun κ x = 0 from funext fun j ↦
      extendByZeroFun_apply_of_notMem_range κ x (by simp)]; exact zero_memℓp

/-- Extension by zero along an injection `κ : ι' ↪ ι` defines a linear isometric embedding
`lp (fun _ : ι' ↦ 𝕜) p →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p` for every `1 ≤ p ≤ ∞`. -/
noncomputable def extendByZeroLinearIsometry (𝕜 : Type*) [NormedField 𝕜] {ι' ι : Type*}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (κ : ι' ↪ ι) :
    lp (fun _ : ι' ↦ 𝕜) p →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p where
  toFun x := ⟨extendByZeroFun κ x, memℓp_extendByZeroFun κ x⟩
  map_add' x y := by
    classical ext j
    change extendByZeroFun κ (x + y) j = extendByZeroFun κ x j + extendByZeroFun κ y j
    by_cases hj : ∃ i, κ i = j <;> simp [extendByZeroFun, hj]
  map_smul' c x := by
    classical ext j
    change extendByZeroFun κ (c • x) j = c • extendByZeroFun κ x j
    by_cases hj : ∃ i, κ i = j <;> simp [extendByZeroFun, hj]
  norm_map' x := by
    let y : lp (fun _ : ι ↦ 𝕜) p := ⟨extendByZeroFun κ x, memℓp_extendByZeroFun κ x⟩
    change ‖y‖ = ‖x‖
    have hxy : ‖x‖ ≤ ‖y‖ :=
      lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ) κ.injective.injOn fun i ↦ by
        simp [y, extendByZeroFun_apply_embedding]
    by_cases hne : Nonempty ι'
    · obtain ⟨i₀⟩ := hne
      have hyx : ‖y‖ ≤ ‖x‖ :=
        lp.norm_le_of_forall_eq_indicator_comp (s := Set.range κ) (rangeInvFun_injOn κ i₀)
          fun j ↦ congrFun (extendByZeroFun_eq_indicator κ i₀ x) j
      exact le_antisymm hyx hxy
    · have : IsEmpty ι' := not_nonempty_iff.mp hne
      have hy0 : y = 0 := lp.ext (funext fun j ↦
        extendByZeroFun_apply_of_notMem_range κ x (by simp))
      simp [lp.eq_zero' x, hy0]

/-- Coordinate evaluation of `extendByZeroLinearIsometry` on the image of `κ`. -/
@[simp, grind =] theorem extendByZeroLinearIsometry_apply_embedding {𝕜 : Type*} [NormedField 𝕜]
    {ι' ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (κ : ι' ↪ ι) (x : lp (fun _ : ι' ↦ 𝕜) p) (i : ι') :
    extendByZeroLinearIsometry 𝕜 p κ x (κ i) = x i :=
  extendByZeroFun_apply_embedding κ x i

/-- Outside `Set.range κ`, `extendByZeroLinearIsometry` vanishes. -/
theorem extendByZeroLinearIsometry_apply_of_notMem_range {𝕜 : Type*} [NormedField 𝕜]
    {ι' ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (κ : ι' ↪ ι) (x : lp (fun _ : ι' ↦ 𝕜) p)
    {j : ι} (hj : j ∉ Set.range κ) : extendByZeroLinearIsometry 𝕜 p κ x j = 0 :=
  extendByZeroFun_apply_of_notMem_range κ x hj

/-- Explicit piecewise formula for `extendByZeroLinearIsometry`. -/
theorem extendByZeroLinearIsometry_def (𝕜 : Type*) [NormedField 𝕜] {ι' ι : Type*}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (κ : ι' ↪ ι) [DecidablePred (· ∈ Set.range κ)]
    (x : lp (fun _ : ι' ↦ 𝕜) p) (j : ι) :
    extendByZeroLinearIsometry 𝕜 p κ x j =
      if h : j ∈ Set.range κ then x h.choose else 0 := by
  by_cases hj : j ∈ Set.range κ
  · obtain ⟨i, rfl⟩ := hj; have hex : ∃ i', κ i' = κ i := ⟨i, rfl⟩
    simp only [Set.mem_range, hex, ↓reduceDIte, extendByZeroLinearIsometry_apply_embedding]
    exact congrArg x (κ.injective hex.choose_spec).symm
  · simp only [hj, ↓reduceDIte, extendByZeroLinearIsometry_apply_of_notMem_range p κ x hj]

/-- **Canonical isometric embedding `ℓ₂(ℕ, 𝕜) →ₗᵢ[𝕜] ℓ₂(ι, 𝕜)` for infinite `ι`.** -/
noncomputable def natEmbeddingLinearIsometry (𝕜 : Type*) [NormedField 𝕜]
    (ι : Type*) [Infinite ι] : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  extendByZeroLinearIsometry 𝕜 2 (Infinite.natEmbedding ι)

/-- Unfolding `natEmbeddingLinearIsometry` via `extendByZeroLinearIsometry`. -/
theorem natEmbeddingLinearIsometry_def (𝕜 : Type*) [NormedField 𝕜] (ι : Type*) [Infinite ι] :
    natEmbeddingLinearIsometry 𝕜 ι = extendByZeroLinearIsometry 𝕜 2 (Infinite.natEmbedding ι) := by
  rfl

/-- Coordinate evaluation of `natEmbeddingLinearIsometry` along `Infinite.natEmbedding ι`. -/
@[simp, grind =] theorem natEmbeddingLinearIsometry_apply_natEmbedding {𝕜 : Type*} [NormedField 𝕜]
    (ι : Type*) [Infinite ι] (x : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    natEmbeddingLinearIsometry 𝕜 ι x (Infinite.natEmbedding ι n) = x n :=
  extendByZeroLinearIsometry_apply_embedding 2 (Infinite.natEmbedding ι) x n

/-- **Sharpness of `p ≠ 2` in `isEmpty_linearIsometry_l2_to_lp`.** Whenever `ι` is infinite, there
exists a linear isometric embedding `lp (fun _ : ℕ ↦ 𝕜) 2 →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem nonempty_linearIsometry_l2_of_infinite (𝕜 : Type*) [NormedField 𝕜]
    (ι : Type*) [Infinite ι] :
    Nonempty (lp (fun _ : ℕ ↦ 𝕜) 2 →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) :=
  ⟨natEmbeddingLinearIsometry 𝕜 ι⟩

end ExtendByZero

end NonEmbeddability

end lp
