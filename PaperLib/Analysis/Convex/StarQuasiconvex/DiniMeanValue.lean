/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Real.DiniDeriv
public import PaperLib.Analysis.Convex.StarQuasiconvex.Defs

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Dini Mean Value Theorem and Monotonic Composition for Strong Star Quasiconvexity

This module develops the within-set extended-real lower right Dini derivative
`PaperLib.Real.lowerRightDiniWithin`, proves the Demyanov–Rubinov Dini mean value theorem and its
countable-exceptional Zygmund–Dini variant, establishes the radial quadratic increment and jump
decomposition for strongly star quasiconvex functions without continuity hypotheses, and deduces
the monotonic composition theorem, signed reciprocal preservation, and `PiLp 2` product
pointwise-minimum preservation with sharpness counterexamples.

## Main definitions

* `PaperLib.Real.lowerRightDiniWithin`.

## Main results

* `PaperLib.Real.lowerRightDiniWithin_def`, `PaperLib.Real.lowerRightDiniWithin_univ`,
  `PaperLib.Real.lowerRightDiniWithin_eq_lowerRightDini_of_mem_nhdsGT`,
  `PaperLib.Real.lowerRightDiniWithin_antitone_set`,
  `PaperLib.Real.lowerRightDiniWithin_add_linear`,
  `PaperLib.Real.lowerRightDiniWithin_nonneg_of_monotoneOn`,
  `PaperLib.Real.le_lowerRightDiniWithin_of_hasDerivWithinAt`,
  `PaperLib.Real.le_lowerRightDiniWithin_of_hasDerivAt`,
  `PaperLib.Real.lowerRightDiniWithin_eq_of_hasDerivWithinAt`,
  `PaperLib.Real.lowerRightDiniWithin_eq_of_hasDerivAt`,
  `PaperLib.Real.mul_sub_le_sub_of_lowerRightDiniWithin_ge_off_countable`,
  `PaperLib.Real.mul_sub_le_sub_of_lowerRightDiniWithin_ge`,
  `PaperLib.Real.mul_sub_le_sub_of_lowerRightDini_ge`,
  `PaperLib.Real.sInf_lowerRightDiniWithin_image_Ico_nonneg`,
  `PaperLib.Real.sInf_lowerRightDiniWithin_image_Ico_le_div`,
  `PaperLib.Real.toReal_sInf_lowerRightDiniWithin_mul_sub_le_sub`.
* `PaperLib.Convex.StrongStarQuasiconvexOn.radial_quad_le_sub`,
  `PaperLib.Convex.StrongStarQuasiconvexOn.exists_radial_jump_decomp`,
  `PaperLib.Convex.StrongStarQuasiconvexOn.comp_monotoneOn`,
  `PaperLib.Convex.StrongStarQuasiconvexOn.comp_monotone`,
  `PaperLib.Convex.StrongStarQuasiconvexOn.comp_monotoneOn_sInf`,
  `PaperLib.Convex.isMinOn_comp_iff_of_strictMonoOn`,
  `PaperLib.Convex.isMinOn_comp_iff_isMaxOn_of_strictAntiOn`,
  `PaperLib.Convex.StrongStarQuasiconcaveOn.inv_of_forall_pos_or_forall_neg`,
  `PaperLib.Convex.StrongStarQuasiconcaveOn.inv_of_pos`,
  `PaperLib.Convex.StrongStarQuasiconcaveOn.inv_of_neg`,
  `PaperLib.Convex.StrongStarQuasiconvexOn.inv_of_forall_pos_or_forall_neg`,
  `PaperLib.Convex.StrongStarQuasiconvexOn.inv_of_pos`,
  `PaperLib.Convex.StrongStarQuasiconvexOn.inv_of_neg`,
  `PaperLib.Convex.strongStarQuasiconvexOn_zero_inf'`,
  `PaperLib.Convex.not_strongStarQuasiconvexOn_univ_min_sq`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI: `10.1515/9781400873173`.
* F. H. Clarke, *Optimization and Nonsmooth Analysis*, Society for Industrial and Applied
  Mathematics, 1990, DOI: `10.1137/1.9781611971309`.
* P. K. Sahoo and T. Riedel, *Mean Value Theorems and Functional Equations*, World Scientific,
  1998, DOI: `10.1142/3857`.
* A. M. Rubinov and M. Yu. Andramonov, *Minimizing Increasing Star-shaped Functions Based on
  Abstract Convexity*, Journal of Global Optimization 15(1) (1999), 19–39,
  DOI: `10.1023/a:1008344317743`.
* A. M. Rubinov and I. Singer, *Topical and sub-topical functions, downward sets and abstract
  convexity*, Optimization 50(5–6) (2001), 307–351, DOI: `10.1080/02331930108844567`.
* C. Zalinescu, *Convex Analysis in General Vector Spaces*, World Scientific, 2002,
  DOI: `10.1142/5021`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Real

/-! ### 1. Within-Set Lower Right Dini Derivative and Dini Mean Value Theorem -/

/-- The within-`J` lower right Dini derivative
$D_+^J g(t) = \liminf_{s \to t^+,\, s \in J} \frac{g(s) - g(t)}{s - t}$, valued in `EReal`. -/
@[expose] noncomputable def lowerRightDiniWithin (g : ℝ → ℝ) (J : Set ℝ) (t : ℝ) : EReal :=
  Filter.liminf (fun s ↦ ((slope g t s : ℝ) : EReal)) (𝓝[J ∩ Set.Ioi t] t)

/-- Definitional expansion of `PaperLib.Real.lowerRightDiniWithin`. -/
theorem lowerRightDiniWithin_def (g : ℝ → ℝ) (J : Set ℝ) (t : ℝ) :
    lowerRightDiniWithin g J t =
      Filter.liminf (fun s ↦ ((slope g t s : ℝ) : EReal)) (𝓝[J ∩ Set.Ioi t] t) := rfl

@[simp] theorem lowerRightDiniWithin_univ (g : ℝ → ℝ) (t : ℝ) :
    lowerRightDiniWithin g Set.univ t = _root_.Real.lowerRightDini g t := by
  simp [lowerRightDiniWithin, _root_.Real.lowerRightDini_def]

/-- When `𝓝[J ∩ Set.Ioi t] t = ⊥`, `lowerRightDiniWithin g J t = ⊤`. -/
theorem lowerRightDiniWithin_eq_top_of_nhdsWithin_eq_bot (g : ℝ → ℝ) {J : Set ℝ} {t : ℝ}
    (hbot : 𝓝[J ∩ Set.Ioi t] t = ⊥) : lowerRightDiniWithin g J t = ⊤ := by
  rw [lowerRightDiniWithin, hbot, Filter.liminf_bot]

/-- `lowerRightDiniWithin` is antitone in the subset `J`. -/
theorem lowerRightDiniWithin_antitone_set (g : ℝ → ℝ) {J₁ J₂ : Set ℝ} (hJ : J₁ ⊆ J₂) (t : ℝ) :
    lowerRightDiniWithin g J₂ t ≤ lowerRightDiniWithin g J₁ t :=
  Filter.liminf_le_liminf_of_le (nhdsWithin_mono t (inter_subset_inter_left _ hJ))
    (by isBoundedDefault) (by isBoundedDefault)

/-- Whenever `J ∈ 𝓝[>] t`, `lowerRightDiniWithin g J t = _root_.Real.lowerRightDini g t`. -/
theorem lowerRightDiniWithin_eq_lowerRightDini_of_mem_nhdsGT (g : ℝ → ℝ) {J : Set ℝ} {t : ℝ}
    (hJ : J ∈ 𝓝[>] t) : lowerRightDiniWithin g J t = _root_.Real.lowerRightDini g t := by
  rw [lowerRightDiniWithin, _root_.Real.lowerRightDini_def, nhdsWithin_inter_of_mem hJ]

/-- At any `t ∈ interior J`, `lowerRightDiniWithin g J t = _root_.Real.lowerRightDini g t`. -/
theorem lowerRightDiniWithin_eq_lowerRightDini_of_mem_interior (g : ℝ → ℝ) {J : Set ℝ} {t : ℝ}
    (ht : t ∈ interior J) : lowerRightDiniWithin g J t = _root_.Real.lowerRightDini g t :=
  lowerRightDiniWithin_eq_lowerRightDini_of_mem_nhdsGT g
    (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht))

/-- If `t < b` and `Set.Ioc t b ⊆ J`, then
`lowerRightDiniWithin g J t = _root_.Real.lowerRightDini g t`. -/
theorem lowerRightDiniWithin_eq_lowerRightDini_of_Ioc_subset (g : ℝ → ℝ) {J : Set ℝ} {t b : ℝ}
    (htb : t < b) (hsub : Set.Ioc t b ⊆ J) :
    lowerRightDiniWithin g J t = _root_.Real.lowerRightDini g t :=
  lowerRightDiniWithin_eq_lowerRightDini_of_mem_nhdsGT g (mem_of_superset (Ioc_mem_nhdsGT htb) hsub)

/-- Adding `s ↦ c * s + d` shifts `lowerRightDiniWithin` unconditionally by `(c : EReal)`
(including when `𝓝[J ∩ Set.Ioi t] t = ⊥`, where both sides equal `⊤`). -/
@[simp] theorem lowerRightDiniWithin_add_linear (g : ℝ → ℝ) (c d : ℝ) (J : Set ℝ) (t : ℝ) :
    lowerRightDiniWithin (fun s ↦ g s + (c * s + d)) J t =
      lowerRightDiniWithin g J t + (c : EReal) := by
  have hev : (fun s ↦ ((slope (fun u ↦ g u + (c * u + d)) t s : ℝ) : EReal)) =ᶠ[𝓝[J ∩ Set.Ioi t] t]
      fun s ↦ ((slope g t s : ℝ) : EReal) + (c : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hs.2.ne'
    rw [← EReal.coe_add]; congr 1; simp only [slope_def_field]; field_simp [hne]; ring
  rw [lowerRightDiniWithin, Filter.liminf_congr hev]
  rcases eq_or_ne (𝓝[J ∩ Set.Ioi t] t) ⊥ with hbot | _
  · rw [lowerRightDiniWithin, hbot, Filter.liminf_bot, Filter.liminf_bot, EReal.top_add_coe]
  · exact ((EReal.addRightCoeOrderIso c).liminf_apply
      (u := fun s ↦ ((slope g t s : ℝ) : EReal)) (f := 𝓝[J ∩ Set.Ioi t] t)).symm

/-- If `g` is monotone on `J` and `t ∈ J`, then `0 ≤ lowerRightDiniWithin g J t`. -/
theorem lowerRightDiniWithin_nonneg_of_monotoneOn {g : ℝ → ℝ} {J : Set ℝ} (hg : MonotoneOn g J)
    {t : ℝ} (ht : t ∈ J) : 0 ≤ lowerRightDiniWithin g J t := by
  rw [lowerRightDiniWithin]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact EReal.coe_nonneg.mpr <| by
    rw [slope_def_field]; exact div_nonneg (sub_nonneg.mpr (hg ht hs.1 hs.2.le))
      (sub_nonneg.mpr hs.2.le)

/-- If `HasDerivWithinAt g g' J t` and `(𝓝[J ∩ Set.Ioi t] t).NeBot`, then
`lowerRightDiniWithin g J t = g'`. -/
theorem lowerRightDiniWithin_eq_of_hasDerivWithinAt {g : ℝ → ℝ} {g' : ℝ} {J : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g g' J t) (hne : (𝓝[J ∩ Set.Ioi t] t).NeBot) :
    lowerRightDiniWithin g J t = g' :=
  @Filter.Tendsto.liminf_eq _ _ _ _ _ _ _ _ hne <| EReal.tendsto_coe.mpr <|
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ J ∩ Set.Ioi t ↦ lt_irrefl t h.2)).mp
      (hg.mono inter_subset_left)

/-- Unconditional bound `(g' : EReal) ≤ lowerRightDiniWithin g J t` from `HasDerivWithinAt`. -/
theorem le_lowerRightDiniWithin_of_hasDerivWithinAt {g : ℝ → ℝ} {g' : ℝ} {J : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g g' J t) : (g' : EReal) ≤ lowerRightDiniWithin g J t := by
  rcases eq_or_ne (𝓝[J ∩ Set.Ioi t] t) ⊥ with hbot | hne
  · rw [lowerRightDiniWithin_eq_top_of_nhdsWithin_eq_bot g hbot]; exact le_top
  · have hneBot : (𝓝[J ∩ Set.Ioi t] t).NeBot := ⟨hne⟩
    rw [lowerRightDiniWithin_eq_of_hasDerivWithinAt hg hneBot]

/-- If `HasDerivAt g g' t` and `(𝓝[J ∩ Set.Ioi t] t).NeBot`, `lowerRightDiniWithin g J t = g'`. -/
theorem lowerRightDiniWithin_eq_of_hasDerivAt {g : ℝ → ℝ} {g' : ℝ} {J : Set ℝ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hne : (𝓝[J ∩ Set.Ioi t] t).NeBot) :
    lowerRightDiniWithin g J t = g' :=
  lowerRightDiniWithin_eq_of_hasDerivWithinAt hg.hasDerivWithinAt hne

/-- Unconditional bound `(g' : EReal) ≤ lowerRightDiniWithin g J t` from `HasDerivAt g g' t`. -/
theorem le_lowerRightDiniWithin_of_hasDerivAt {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t)
    (J : Set ℝ) : (g' : EReal) ≤ lowerRightDiniWithin g J t :=
  le_lowerRightDiniWithin_of_hasDerivWithinAt hg.hasDerivWithinAt

/-- **Countable-Exceptional Zygmund–Dini Lemma**: if `a ≤ b`, `f` is continuous on `Set.Icc a b`,
`E` is countable, and `(μ : EReal) ≤ lowerRightDiniWithin f (Set.Icc a b) t` for all
`t ∈ Set.Ico a b \ E`, then `μ * (b - a) ≤ f b - f a`. -/
theorem mul_sub_le_sub_of_lowerRightDiniWithin_ge_off_countable {f : ℝ → ℝ} {a b μ : ℝ}
    {E : Set ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hE : E.Countable)
    (hd : ∀ t ∈ Set.Ico a b \ E, (μ : EReal) ≤ lowerRightDiniWithin f (Set.Icc a b) t) :
    μ * (b - a) ≤ f b - f a := by
  let ψ : ℝ → ℝ := fun s ↦ f s + (-μ * s + 0)
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) :=
    hf.add ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
  have hmono : MonotoneOn ψ (Set.Icc a b) := by
    refine _root_.Real.monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Icc a b) hψ_cont
      (hE.union (countable_singleton b)) fun t ht ↦ ?_
    have htb : t < b := lt_of_le_of_ne ht.1.2 fun heq ↦ ht.2 (Or.inr heq)
    have hd_eq := lowerRightDiniWithin_eq_lowerRightDini_of_Ioc_subset f htb
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1.1))
    have hle : (μ : EReal) ≤ _root_.Real.upperRightDini f t :=
      ((hd t ⟨⟨ht.1.1, htb⟩, fun hm ↦ ht.2 (Or.inl hm)⟩).trans_eq hd_eq).trans
        (_root_.Real.lowerRightDini_le_upperRightDini f t)
    rw [_root_.Real.upperRightDini_add_linear]
    calc (0 : EReal) = (μ : EReal) + ((-μ : ℝ) : EReal) := by
          rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
      _ ≤ _root_.Real.upperRightDini f t + ((-μ : ℝ) : EReal) := add_le_add_left hle _
  have hab_le := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp only [ψ] at hab_le; linarith

/-- **Demyanov–Rubinov Dini Mean Value Theorem (lower-bound form)**: if `a ≤ b`, `Set.Icc a b ⊆ J`,
`ContinuousOn g (Set.Icc a b)`, and `(μ : EReal) ≤ lowerRightDiniWithin g J t` on `Set.Ico a b`,
then `μ * (b - a) ≤ g b - g a`. -/
theorem mul_sub_le_sub_of_lowerRightDiniWithin_ge {g : ℝ → ℝ} {J : Set ℝ} {a b μ : ℝ}
    (hab : a ≤ b) (hJ : Set.Icc a b ⊆ J) (hg : ContinuousOn g (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ico a b, (μ : EReal) ≤ lowerRightDiniWithin g J t) : μ * (b - a) ≤ g b - g a :=
  mul_sub_le_sub_of_lowerRightDiniWithin_ge_off_countable hab hg countable_empty fun t ht ↦
    (hd t ht.1).trans (lowerRightDiniWithin_antitone_set g hJ t)

/-- Unconstrained `lowerRightDini` corollary of `mul_sub_le_sub_of_lowerRightDiniWithin_ge`. -/
theorem mul_sub_le_sub_of_lowerRightDini_ge {g : ℝ → ℝ} {a b μ : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ico a b, (μ : EReal) ≤ _root_.Real.lowerRightDini g t) :
    μ * (b - a) ≤ g b - g a :=
  mul_sub_le_sub_of_lowerRightDiniWithin_ge hab (subset_univ _) hg fun t ht ↦ by
    simpa only [lowerRightDiniWithin_univ] using hd t ht

/-- Nonnegativity of `sInf (lowerRightDiniWithin g J '' Set.Ico a b)` under `MonotoneOn`. -/
theorem sInf_lowerRightDiniWithin_image_Ico_nonneg {g : ℝ → ℝ} {J : Set ℝ} {a b : ℝ}
    (hJ : Set.Icc a b ⊆ J) (hmono : MonotoneOn g (Set.Icc a b)) :
    0 ≤ sInf (lowerRightDiniWithin g J '' Set.Ico a b) := by
  refine le_sInf ?_; rintro _ ⟨t, ht, rfl⟩
  have hsub : Set.Ioc t b ⊆ Set.Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)
  rw [lowerRightDiniWithin_eq_lowerRightDini_of_Ioc_subset g ht.2 (hsub.trans hJ),
    ← lowerRightDiniWithin_eq_lowerRightDini_of_Ioc_subset g ht.2 hsub]
  exact lowerRightDiniWithin_nonneg_of_monotoneOn hmono (Ico_subset_Icc_self ht)

/-- **Demyanov–Rubinov Dini Mean Value Theorem (secant upper bound)**: for `a < b`,
`Set.Icc a b ⊆ J`, and `ContinuousOn g (Set.Icc a b)`,
`sInf (lowerRightDiniWithin g J '' Set.Ico a b) ≤ (((g b - g a) / (b - a) : ℝ) : EReal)`. -/
theorem sInf_lowerRightDiniWithin_image_Ico_le_div {g : ℝ → ℝ} {J : Set ℝ} {a b : ℝ}
    (hab : a < b) (hJ : Set.Icc a b ⊆ J) (hg : ContinuousOn g (Set.Icc a b)) :
    sInf (lowerRightDiniWithin g J '' Set.Ico a b) ≤ (((g b - g a) / (b - a) : ℝ) : EReal) := by
  by_contra! hlt; set S : EReal := sInf (lowerRightDiniWithin g J '' Set.Ico a b)
  set q : ℝ := (g b - g a) / (b - a)
  obtain ⟨M, hqM, hMS⟩ : ∃ M : ℝ, q < M ∧ (M : EReal) ≤ S := by
    rcases eq_or_ne S ⊤ with htop | htop
    · exact ⟨q + 1, lt_add_one q, htop ▸ le_top⟩
    · have hS : (S.toReal : EReal) = S := EReal.coe_toReal htop (fun hb ↦ not_lt_bot (hb ▸ hlt))
      exact ⟨S.toReal, EReal.coe_lt_coe_iff.mp (hS.symm ▸ hlt), hS.le⟩
  have hinc := mul_sub_le_sub_of_lowerRightDiniWithin_ge hab.le hJ hg fun t ht ↦
    hMS.trans (sInf_le (mem_image_of_mem _ ht))
  exact not_lt_of_ge ((le_div_iff₀ (sub_pos.mpr hab)).mpr hinc) hqM

/-- When `a < b`, `Set.Icc a b ⊆ J`, and `ContinuousOn g (Set.Icc a b)`, the Dini `sInf` ≠ `⊤`. -/
theorem sInf_lowerRightDiniWithin_image_Ico_ne_top {g : ℝ → ℝ} {J : Set ℝ} {a b : ℝ}
    (hab : a < b) (hJ : Set.Icc a b ⊆ J) (hg : ContinuousOn g (Set.Icc a b)) :
    sInf (lowerRightDiniWithin g J '' Set.Ico a b) ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_lowerRightDiniWithin_image_Ico_le_div hab hJ hg)

/-- Under `Set.Icc a b ⊆ J` and `MonotoneOn g (Set.Icc a b)`, the Dini `sInf` is not `⊥`. -/
theorem sInf_lowerRightDiniWithin_image_Ico_ne_bot {g : ℝ → ℝ} {J : Set ℝ} {a b : ℝ}
    (hJ : Set.Icc a b ⊆ J) (hmono : MonotoneOn g (Set.Icc a b)) :
    sInf (lowerRightDiniWithin g J '' Set.Ico a b) ≠ ⊥ :=
  ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
    (sInf_lowerRightDiniWithin_image_Ico_nonneg hJ hmono))

/-- **Demyanov–Rubinov Dini Mean Value Theorem (monotone `toReal` form)**: if `a < b`,
`Set.Icc a b ⊆ J`, and `g` is continuous and monotone on `Set.Icc a b`, then
`(sInf (lowerRightDiniWithin g J '' Set.Ico a b)).toReal * (b - a) ≤ g b - g a`. -/
theorem toReal_sInf_lowerRightDiniWithin_mul_sub_le_sub {g : ℝ → ℝ} {J : Set ℝ} {a b : ℝ}
    (hab : a < b) (hJ : Set.Icc a b ⊆ J) (hg : ContinuousOn g (Set.Icc a b))
    (hmono : MonotoneOn g (Set.Icc a b)) :
    (sInf (lowerRightDiniWithin g J '' Set.Ico a b)).toReal * (b - a) ≤ g b - g a := by
  have hreal : (sInf (lowerRightDiniWithin g J '' Set.Ico a b)).toReal ≤ (g b - g a) / (b - a) := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
      (sInf_lowerRightDiniWithin_image_Ico_ne_top hab hJ hg)
      (sInf_lowerRightDiniWithin_image_Ico_ne_bot hJ hmono)]
    exact sInf_lowerRightDiniWithin_image_Ico_le_div hab hJ hg
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp hreal

end PaperLib.Real

namespace PaperLib.Convex

/-! ### 2. Radial Quadratic Increment and Jump Decomposition -/

private noncomputable def radialLeftLim (ϕ : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup (insert (ϕ 0) (ϕ '' Set.Ico 0 r))

private noncomputable def radialRightLim (ϕ : ℝ → ℝ) (r : ℝ) : ℝ :=
  sInf (insert (ϕ 1) (ϕ '' Set.Ioc r 1))

private noncomputable def radialTotalJump (ϕ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ∈ Set.Icc (0 : ℝ) 1 then radialRightLim ϕ r - radialLeftLim ϕ r else 0

private noncomputable def radialJumpRamp (ϕ : ℝ → ℝ) (r s : ℝ) : ℝ :=
  if r ∈ Set.Icc (0 : ℝ) 1 then max 0 (min s (radialRightLim ϕ r) - radialLeftLim ϕ r) else 0

private noncomputable def radialJumpMap (ϕ : ℝ → ℝ) (s : ℝ) : ℝ := ∑' d : ℝ, radialJumpRamp ϕ d s

section JumpHelpers
variable {ϕ : ℝ → ℝ}

private lemma mem_radialLeftLim_le (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : ∀ y ∈ insert (ϕ 0) (ϕ '' Set.Ico 0 r), y ≤ ϕ r := by
  rintro _ (rfl | ⟨s, hs, rfl⟩)
  exacts [hϕ ⟨le_rfl, zero_le_one⟩ hr hr.1, hϕ ⟨hs.1, hs.2.le.trans hr.2⟩ hr hs.2.le]

private lemma le_mem_radialRightLim (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : ∀ y ∈ insert (ϕ 1) (ϕ '' Set.Ioc r 1), ϕ r ≤ y := by
  rintro _ (rfl | ⟨s, hs, rfl⟩)
  exacts [hϕ hr ⟨zero_le_one, le_rfl⟩ hr.2, hϕ hr ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1.le]

private lemma radialLeftLim_le_self (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : radialLeftLim ϕ r ≤ ϕ r :=
  csSup_le (insert_nonempty _ _) (mem_radialLeftLim_le hϕ hr)

private lemma self_le_radialRightLim (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : ϕ r ≤ radialRightLim ϕ r :=
  le_csInf (insert_nonempty _ _) (le_mem_radialRightLim hϕ hr)

private lemma apply_le_radialLeftLim (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) {s r : ℝ} (hs0 : 0 ≤ s)
    (hsr : s < r) (hr1 : r ≤ 1) : ϕ s ≤ radialLeftLim ϕ r :=
  le_csSup ⟨ϕ r, mem_radialLeftLim_le hϕ ⟨hs0.trans hsr.le, hr1⟩⟩
    (mem_insert_of_mem _ ⟨s, ⟨hs0, hsr⟩, rfl⟩)

private lemma radialRightLim_le_apply (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) {s r : ℝ} (hs0 : 0 ≤ s)
    (hsr : s < r) (hr1 : r ≤ 1) : radialRightLim ϕ s ≤ ϕ r :=
  csInf_le ⟨ϕ s, le_mem_radialRightLim hϕ ⟨hs0, hsr.le.trans hr1⟩⟩
    (mem_insert_of_mem _ ⟨r, ⟨hsr, hr1⟩, rfl⟩)

private lemma radialTotalJump_nonneg (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) (r : ℝ) :
    0 ≤ radialTotalJump ϕ r := by
  dsimp only [radialTotalJump]; split_ifs with hr
  exacts [sub_nonneg.mpr ((radialLeftLim_le_self hϕ hr).trans (self_le_radialRightLim hϕ hr)),
    le_rfl]

private lemma monotone_radialJumpRamp (ϕ : ℝ → ℝ) (r : ℝ) : Monotone (radialJumpRamp ϕ r) :=
  fun _ _ hs ↦ by
    dsimp only [radialJumpRamp]; split_ifs
    exacts [max_le_max_left 0 (sub_le_sub_right (min_le_min_right _ hs) _), le_rfl]

private lemma radialJumpRamp_nonneg (ϕ : ℝ → ℝ) (r s : ℝ) : 0 ≤ radialJumpRamp ϕ r s := by
  dsimp only [radialJumpRamp]; split_ifs <;> positivity

private lemma radialJumpRamp_le_totalJump (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) (r s : ℝ) :
    radialJumpRamp ϕ r s ≤ radialTotalJump ϕ r := by
  dsimp only [radialJumpRamp, radialTotalJump]; split_ifs with hr
  exacts [max_le (sub_nonneg.mpr ((radialLeftLim_le_self hϕ hr).trans
    (self_le_radialRightLim hϕ hr))) (sub_le_sub_right (min_le_right _ _) _), le_rfl]

private lemma sum_radialJumpRamp_sub_le (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) (F : Finset ℝ) :
    ∑ d ∈ F, (radialJumpRamp ϕ d s₂ - radialJumpRamp ϕ d s₁) ≤ s₂ - s₁ := by
  let G : Finset ℝ :=
    F.filter fun d ↦ d ∈ Set.Icc (0 : ℝ) 1 ∧ radialLeftLim ϕ d < s₂ ∧ s₁ < radialRightLim ϕ d
  have hsum_eq : ∑ d ∈ F, (radialJumpRamp ϕ d s₂ - radialJumpRamp ϕ d s₁) =
      ∑ d ∈ G, (min s₂ (radialRightLim ϕ d) - max s₁ (radialLeftLim ϕ d)) := by
    rw [show G = F.filter _ from rfl, Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd : d ∈ Set.Icc (0 : ℝ) 1
    · have hLR := (radialLeftLim_le_self hϕ hd).trans (self_le_radialRightLim hϕ hd)
      by_cases hL : radialLeftLim ϕ d < s₂ <;> by_cases hR : s₁ < radialRightLim ϕ d <;>
        simp only [radialJumpRamp, hd, hL, hR, and_self, and_false, false_and, ↓reduceIte,
          min_def, max_def] <;> split_ifs <;> linarith
    · simp [hd, radialJumpRamp]
  rw [hsum_eq]
  suffices hrec : ∀ H : Finset ℝ,
      (∀ d ∈ H, d ∈ Set.Icc (0 : ℝ) 1 ∧ radialLeftLim ϕ d < s₂ ∧ s₁ < radialRightLim ϕ d) →
      ∀ hne : H.Nonempty, ∑ d ∈ H, (min s₂ (radialRightLim ϕ d) - max s₁ (radialLeftLim ϕ d)) ≤
        min s₂ (radialRightLim ϕ (H.max' hne)) - s₁ by
    rcases G.eq_empty_or_nonempty with hGe | hne
    · rw [hGe]; simp [sub_nonneg.mpr hs]
    · exact (hrec G (fun d hd ↦ (Finset.mem_filter.mp hd).2) hne).trans
        (sub_le_sub_right (min_le_left _ _) _)
  intro H; induction hn : H.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    intro hH hne; let m : ℝ := H.max' hne; have hm : m ∈ H := H.max'_mem hne
    rw [← Finset.sum_erase_add _ _ hm]
    rcases (H.erase m).eq_empty_or_nonempty with hHe | hne'
    · rw [hHe, Finset.sum_empty, zero_add]; exact sub_le_sub_left (le_max_left _ _) _
    · have hH' : ∀ d ∈ H.erase m,
          d ∈ Set.Icc (0 : ℝ) 1 ∧ radialLeftLim ϕ d < s₂ ∧ s₁ < radialRightLim ϕ d :=
        fun d hd ↦ hH d (Finset.mem_of_mem_erase hd)
      have ihm := ih (H.erase m).card (hn ▸ Finset.card_erase_lt_of_mem hm) (H.erase m) rfl hH' hne'
      let m' : ℝ := (H.erase m).max' hne'; have hm'H : m' ∈ H.erase m := (H.erase m).max'_mem hne'
      have hm'_lt : m' < m := lt_of_le_of_ne
        (H.le_max' m' (Finset.mem_of_mem_erase hm'H)) (Finset.ne_of_mem_erase hm'H)
      have hm'0 : 0 ≤ m' := (hH' m' hm'H).1.1; have hm1 : m ≤ 1 := (hH m hm).1.2
      have hRL : radialRightLim ϕ m' ≤ radialLeftLim ϕ m :=
        (radialRightLim_le_apply hϕ hm'0 (r := (m' + m) / 2) (by linarith) (by linarith)).trans
          (apply_le_radialLeftLim hϕ (by linarith) (by linarith) hm1)
      linarith [(min_le_right s₂ _).trans (hRL.trans (le_max_right s₁ _))]

private lemma summable_radialTotalJump (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) :
    Summable (radialTotalJump ϕ) ∧ ∑' d : ℝ, radialTotalJump ϕ d ≤ ϕ 1 - ϕ 0 := by
  have h01 := hϕ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hfin : ∀ F : Finset ℝ, ∑ d ∈ F, radialTotalJump ϕ d ≤ ϕ 1 - ϕ 0 := fun F ↦ by
    have heq : ∀ d : ℝ, radialTotalJump ϕ d =
        radialJumpRamp ϕ d (ϕ 1) - radialJumpRamp ϕ d (ϕ 0) := fun d ↦ by
      by_cases hd : d ∈ Set.Icc (0 : ℝ) 1
      · have hL : ϕ 0 ≤ radialLeftLim ϕ d :=
          le_csSup ⟨ϕ d, mem_radialLeftLim_le hϕ hd⟩ (mem_insert _ _)
        have hR : radialRightLim ϕ d ≤ ϕ 1 :=
          csInf_le ⟨ϕ d, le_mem_radialRightLim hϕ hd⟩ (mem_insert _ _)
        have hLR := (radialLeftLim_le_self hϕ hd).trans (self_le_radialRightLim hϕ hd)
        simp only [radialTotalJump, radialJumpRamp, hd, ↓reduceIte, min_def, max_def]
        split_ifs <;> linarith
      · simp [radialTotalJump, radialJumpRamp, hd]
    simp_rw [heq]; exact sum_radialJumpRamp_sub_le hϕ h01 F
  exact ⟨summable_of_sum_le (radialTotalJump_nonneg hϕ) hfin,
    _root_.Real.tsum_le_of_sum_le (radialTotalJump_nonneg hϕ) hfin⟩

private lemma summable_radialTotalJump_ite (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) (P : ℝ → Prop)
    [DecidablePred P] : Summable fun d : ℝ ↦ if P d then radialTotalJump ϕ d else 0 :=
  (summable_radialTotalJump hϕ).1.of_nonneg_of_le
    (fun d ↦ by by_cases h : P d <;> simp [h, radialTotalJump_nonneg hϕ d])
    (fun d ↦ by by_cases h : P d <;> simp [h, radialTotalJump_nonneg hϕ d])

private lemma summable_radialJumpRamp (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) (s : ℝ) :
    Summable (fun d ↦ radialJumpRamp ϕ d s) :=
  (summable_radialTotalJump hϕ).1.of_nonneg_of_le (fun d ↦ radialJumpRamp_nonneg ϕ d s)
    (fun d ↦ radialJumpRamp_le_totalJump hϕ d s)

private lemma continuous_radialJumpMap (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) :
    Continuous (radialJumpMap ϕ) := by
  refine continuous_tsum (fun r ↦ ?_) (summable_radialTotalJump hϕ).1 fun d s ↦ ?_
  · by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
    · have heq : radialJumpRamp ϕ r =
          fun s ↦ max 0 (min s (radialRightLim ϕ r) - radialLeftLim ϕ r) := by
        ext s; simp [radialJumpRamp, hr]
      rw [heq]
      exact continuous_const.max ((continuous_id.min continuous_const).sub continuous_const)
    · have heq : radialJumpRamp ϕ r = fun _ ↦ 0 := by ext s; simp [radialJumpRamp, hr]
      rw [heq]; exact continuous_const
  · rw [_root_.Real.norm_eq_abs, abs_of_nonneg (radialJumpRamp_nonneg ϕ d s)]
    exact radialJumpRamp_le_totalJump hϕ d s

private lemma monotone_radialJumpMap (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) :
    Monotone (radialJumpMap ϕ) := fun s₁ s₂ hs ↦
  (summable_radialJumpRamp hϕ s₁).tsum_le_tsum (fun d ↦ monotone_radialJumpRamp ϕ d hs)
    (summable_radialJumpRamp hϕ s₂)

private lemma radialJumpMap_sub_le (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    radialJumpMap ϕ s₂ - radialJumpMap ϕ s₁ ≤ s₂ - s₁ := by
  rw [radialJumpMap, radialJumpMap, ← (summable_radialJumpRamp hϕ s₂).tsum_sub
    (summable_radialJumpRamp hϕ s₁)]
  exact _root_.Real.tsum_le_of_sum_le (fun d ↦ sub_nonneg.mpr (monotone_radialJumpRamp ϕ d hs))
    (sum_radialJumpRamp_sub_le hϕ hs)

private lemma quad_le_radialContPart_sub {c : ℝ} (hϕ : MonotoneOn ϕ (Set.Icc 0 1))
    (hquad : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 → c * (r₂ ^ 2 - r₁ ^ 2) ≤ ϕ r₂ - ϕ r₁) :
    ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 → c * (r₂ ^ 2 - r₁ ^ 2) ≤
      (ϕ r₂ - radialJumpMap ϕ (ϕ r₂)) - (ϕ r₁ - radialJumpMap ϕ (ϕ r₁)) := by
  let ψ : ℝ → ℝ := fun r ↦ ϕ r - radialJumpMap ϕ (ϕ r)
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 1) := fun u hu v hv huv ↦ by
    dsimp only [ψ]; linarith [radialJumpMap_sub_le hϕ (hϕ hu hv huv)]
  have hbase : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 → c * (r₂ ^ 2 - r₁ ^ 2) -
      (∑' d : ℝ, if r₁ < d ∧ d < r₂ then radialTotalJump ϕ d else 0) ≤ ψ r₂ - ψ r₁ := by
    intro r₁ r₂ hr₁ hlt hr₂
    set R : ℝ := ∑' d : ℝ, if r₁ < d ∧ d < r₂ then radialTotalJump ϕ d else 0
    have hδ_bound : ∀ δ ∈ Set.Ioo (0 : ℝ) ((r₂ - r₁) / 2),
        c * ((r₂ - δ) ^ 2 - (r₁ + δ) ^ 2) - R ≤ ψ r₂ - ψ r₁ := fun δ ⟨hδ0, hδ2⟩ ↦ by
      have hmid : r₁ + δ < r₂ - δ := by linarith
      have hu : r₂ - δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hv : r₁ + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hψ1 : ψ r₁ ≤ ψ (r₁ + δ) := hψ_mono ⟨hr₁, hlt.le.trans hr₂⟩ hv (by linarith)
      have hψ2 : ψ (r₂ - δ) ≤ ψ r₂ := hψ_mono hu ⟨hr₁.trans hlt.le, hr₂⟩ (by linarith)
      have hq := hquad (r₁ + δ) (r₂ - δ) hv.1 hmid.le hu.2
      have h1 := summable_radialJumpRamp hϕ (ϕ (r₂ - δ))
      have h2 := summable_radialJumpRamp hϕ (ϕ (r₁ + δ))
      have hj : radialJumpMap ϕ (ϕ (r₂ - δ)) - radialJumpMap ϕ (ϕ (r₁ + δ)) ≤ R := by
        rw [radialJumpMap, radialJumpMap, ← h1.tsum_sub h2]
        refine (h1.sub h2).tsum_le_tsum (fun d ↦ ?_) (summable_radialTotalJump_ite hϕ _)
        by_cases hd : d ∈ Set.Icc (0 : ℝ) 1
        · by_cases hd1 : d < r₁ + δ
          · simp only [radialJumpRamp, hd, ↓reduceIte,
              min_eq_right (radialRightLim_le_apply hϕ hd.1 hd1 hv.2),
              min_eq_right (radialRightLim_le_apply hϕ hd.1 (hd1.trans hmid) hu.2), sub_self]
            by_cases h : r₁ < d ∧ d < r₂ <;> simp [h, radialTotalJump_nonneg hϕ d]
          · by_cases hd2 : r₂ - δ < d
            · have hLu := apply_le_radialLeftLim hϕ hu.1 hd2 hd.2
              have hLv := apply_le_radialLeftLim hϕ hv.1 (hmid.trans hd2) hd.2
              have hLR := (radialLeftLim_le_self hϕ hd).trans (self_le_radialRightLim hϕ hd)
              simp only [radialJumpRamp, hd, ↓reduceIte, min_def, max_def]
              split_ifs <;> linarith [radialTotalJump_nonneg hϕ d]
            · simp only [show r₁ < d ∧ d < r₂ from ⟨by linarith, by linarith⟩, and_self, ↓reduceIte]
              linarith [radialJumpRamp_nonneg ϕ d (ϕ (r₁ + δ)),
                radialJumpRamp_le_totalJump hϕ d (ϕ (r₂ - δ))]
        · simp only [radialJumpRamp, hd, ↓reduceIte, sub_self]
          by_cases h : r₁ < d ∧ d < r₂ <;> simp [h, radialTotalJump_nonneg hϕ d]
      dsimp only [ψ] at hψ1 hψ2 ⊢; linarith
    have hcont : Continuous fun δ : ℝ ↦ c * ((r₂ - δ) ^ 2 - (r₁ + δ) ^ 2) - R := by fun_prop
    have htend0 := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [sub_zero, add_zero] at htend0
    exact le_of_tendsto htend0
      (eventually_of_mem (Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hlt))) hδ_bound)
  have hstep : ∀ (A : Finset ℝ) {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 →
      (∀ s ∈ A, r₁ < s ∧ s < r₂) → c * (r₂ ^ 2 - r₁ ^ 2) -
        (∑' d : ℝ, if (r₁ < d ∧ d < r₂) ∧ d ∉ A then radialTotalJump ϕ d else 0) ≤ ψ r₂ - ψ r₁ := by
    intro A; induction hn : A.card using Nat.strong_induction_on generalizing A with
    | _ n ih =>
      intro r₁ r₂ hr₁ hlt hr₂ hA; rcases A.eq_empty_or_nonempty with rfl | hne
      · simpa using hbase hr₁ hlt hr₂
      · let s : ℝ := A.max' hne; have hsA : s ∈ A := A.max'_mem hne
        obtain ⟨hr₁s, hsr₂⟩ := hA s hsA; let A' : Finset ℝ := A.erase s
        have ih₁ := ih A'.card (hn ▸ Finset.card_erase_lt_of_mem hsA) A' rfl hr₁ hr₁s
          (hsr₂.le.trans hr₂) fun x hx ↦ ⟨(hA x (Finset.mem_of_mem_erase hx)).1,
            lt_of_le_of_ne (A.le_max' x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)⟩
        have ih₂ := hbase (hr₁.trans hr₁s.le) hsr₂ hr₂
        have hs1 := summable_radialTotalJump_ite hϕ (fun d ↦ (r₁ < d ∧ d < s) ∧ d ∉ A')
        have hs2 := summable_radialTotalJump_ite hϕ (fun d ↦ s < d ∧ d < r₂)
        have htsum_eq : (∑' d : ℝ, if (r₁ < d ∧ d < s) ∧ d ∉ A' then radialTotalJump ϕ d else 0) +
            (∑' d : ℝ, if s < d ∧ d < r₂ then radialTotalJump ϕ d else 0) =
            ∑' d : ℝ, if (r₁ < d ∧ d < r₂) ∧ d ∉ A then radialTotalJump ϕ d else 0 := by
          rw [← hs1.tsum_add hs2]; refine tsum_congr fun d ↦ ?_
          rcases lt_trichotomy d s with hds | rfl | hsd
          · have hmem : d ∈ A' ↔ d ∈ A := by simp [A', hds.ne]
            have heq1 : ((r₁ < d ∧ d < s) ∧ d ∉ A') ↔ ((r₁ < d ∧ d < r₂) ∧ d ∉ A) := by
              rw [hmem]; exact and_congr_left fun _ ↦
                ⟨fun ⟨h1, _⟩ ↦ ⟨h1, hds.trans hsr₂⟩, fun ⟨h1, _⟩ ↦ ⟨h1, hds⟩⟩
            simp [show ¬ (s < d ∧ d < r₂) from fun h ↦ not_lt_of_gt hds h.1, heq1]
          · simp [hsA]
          · have hd_not : d ∉ A := fun hdA ↦ not_lt_of_ge (A.le_max' d hdA) hsd
            have heq2 : (s < d ∧ d < r₂) ↔ ((r₁ < d ∧ d < r₂) ∧ d ∉ A) :=
              ⟨fun ⟨_, h1⟩ ↦ ⟨⟨hr₁s.trans hsd, h1⟩, hd_not⟩, fun ⟨⟨_, h1⟩, _⟩ ↦ ⟨hsd, h1⟩⟩
            simp [show ¬ (r₁ < d ∧ d < s) from fun h ↦ not_lt_of_gt hsd h.2, heq2]
        linarith
  intro r₁ r₂ hr₁ hle hr₂; rcases hle.eq_or_lt with rfl | hlt; · simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (radialTotalJump ϕ)).eventually
    (gt_mem_nhds hε)).exists
  have hcompl_eq : (∑' x : {x // x ∉ F}, radialTotalJump ϕ x) =
      ∑' d : ℝ, if d ∉ F then radialTotalJump ϕ d else 0 := by
    change (∑' x : ↑{d : ℝ | d ∉ F}, radialTotalJump ϕ x) = _
    rw [tsum_subtype]; exact tsum_congr fun d ↦ by simp [Set.indicator_apply]
  rw [hcompl_eq] at hF; let A : Finset ℝ := F.filter fun s ↦ r₁ < s ∧ s < r₂
  have hA_bound := hstep A hr₁ hlt hr₂ fun s hs ↦ (Finset.mem_filter.mp hs).2
  have htsum_le : (∑' d : ℝ, if (r₁ < d ∧ d < r₂) ∧ d ∉ A then radialTotalJump ϕ d else 0) ≤
      ∑' d : ℝ, if d ∉ F then radialTotalJump ϕ d else 0 := by
    refine (summable_radialTotalJump_ite hϕ _).tsum_le_tsum (fun d ↦ ?_)
      (summable_radialTotalJump_ite hϕ _)
    by_cases hdF : d ∈ F
    · simp [hdF, show ¬ ((r₁ < d ∧ d < r₂) ∧ d ∉ A) from
        fun ⟨h1, h2⟩ ↦ h2 (Finset.mem_filter.mpr ⟨hdF, h1⟩)]
    · by_cases h : (r₁ < d ∧ d < r₂) ∧ d ∉ A <;> simp [hdF, h, radialTotalJump_nonneg hϕ d]
  dsimp only [ψ] at hA_bound; linarith

private lemma radialJumpMap_apply_eq (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialJumpMap ϕ (ϕ r) =
      (∑' d : ℝ, if d < r then radialTotalJump ϕ d else 0) + (ϕ r - radialLeftLim ϕ r) := by
  have hpoint : ∀ d : ℝ, radialJumpRamp ϕ d (ϕ r) =
      (if d < r then radialTotalJump ϕ d else 0) +
        if d = r then ϕ r - radialLeftLim ϕ r else 0 := fun d ↦ by
    rcases lt_trichotomy d r with hdr | rfl | hrd
    · by_cases hd : d ∈ Set.Icc (0 : ℝ) 1
      · have hR := radialRightLim_le_apply hϕ hd.1 hdr hr.2
        have hLR := (radialLeftLim_le_self hϕ hd).trans (self_le_radialRightLim hϕ hd)
        simp [radialJumpRamp, radialTotalJump, hd, hdr, hdr.ne, min_eq_right hR,
          max_eq_right (sub_nonneg.mpr hLR)]
      · simp [radialJumpRamp, radialTotalJump, hd, hdr.ne]
    · have hL := radialLeftLim_le_self hϕ hr
      have hR := self_le_radialRightLim hϕ hr
      simp [radialJumpRamp, hr, min_eq_left hR, max_eq_right (sub_nonneg.mpr hL)]
    · by_cases hd : d ∈ Set.Icc (0 : ℝ) 1
      · have hL := apply_le_radialLeftLim hϕ hr.1 hrd hd.2
        have hmin : min (ϕ r) (radialRightLim ϕ d) - radialLeftLim ϕ d ≤ 0 :=
          sub_nonpos.mpr ((min_le_left _ _).trans hL)
        simp [radialJumpRamp, hd, not_lt.mpr hrd.le, hrd.ne', max_eq_left hmin]
      · simp [radialJumpRamp, hd, not_lt.mpr hrd.le, hrd.ne']
  rw [radialJumpMap, tsum_congr hpoint,
    (summable_radialTotalJump_ite hϕ (· < r)).tsum_add (hasSum_ite_eq r _).summable, tsum_ite_eq]

private lemma continuousOn_radialContPart (hϕ : MonotoneOn ϕ (Set.Icc 0 1)) :
    ContinuousOn (fun r ↦ ϕ r - radialJumpMap ϕ (ϕ r)) (Set.Icc 0 1) := by
  let ψ : ℝ → ℝ := fun r ↦ ϕ r - radialJumpMap ϕ (ϕ r)
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 1) := fun u hu v hv huv ↦ by
    dsimp only [ψ]; linarith [radialJumpMap_sub_le hϕ (hϕ hu hv huv)]
  have hleft_bound : ∀ {s r : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 → s < r →
      ψ r - ψ s ≤ radialLeftLim ϕ r - ϕ s := fun {s r} hs hr hsr ↦ by
    have h1 := summable_radialJumpRamp hϕ (ϕ r)
    have h2 := summable_radialJumpRamp hϕ (ϕ s)
    have hsub := h1.sub h2
    have hj_term : ∀ d : ℝ, 0 ≤ radialJumpRamp ϕ d (ϕ r) - radialJumpRamp ϕ d (ϕ s) := fun d ↦
      sub_nonneg.mpr (monotone_radialJumpRamp ϕ d (hϕ hs hr hsr.le))
    have hj_r : ϕ r - radialLeftLim ϕ r =
        radialJumpRamp ϕ r (ϕ r) - radialJumpRamp ϕ r (ϕ s) := by
      have hL := radialLeftLim_le_self hϕ hr
      have hR := self_le_radialRightLim hϕ hr
      have hsL : ϕ s ≤ radialLeftLim ϕ r := apply_le_radialLeftLim hϕ hs.1 hsr hr.2
      have hmin : min (ϕ s) (radialRightLim ϕ r) - radialLeftLim ϕ r ≤ 0 :=
        sub_nonpos.mpr ((min_le_left _ _).trans hsL)
      simp [radialJumpRamp, hr, min_eq_left hR, max_eq_right (sub_nonneg.mpr hL), max_eq_left hmin]
    have hj_le : ϕ r - radialLeftLim ϕ r ≤ radialJumpMap ϕ (ϕ r) - radialJumpMap ϕ (ϕ s) := by
      rw [radialJumpMap, radialJumpMap, ← h1.tsum_sub h2, hj_r]
      exact hsub.le_tsum r fun d _ ↦ hj_term d
    dsimp only [ψ]; linarith
  have hright_bound : ∀ {r s : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → r < s →
      ψ s - ψ r ≤ ϕ s - radialRightLim ϕ r := fun {r s} hr hs hrs ↦ by
    have h1 := summable_radialJumpRamp hϕ (ϕ s)
    have h2 := summable_radialJumpRamp hϕ (ϕ r)
    have hsub := h1.sub h2
    have hj_term : ∀ d : ℝ, 0 ≤ radialJumpRamp ϕ d (ϕ s) - radialJumpRamp ϕ d (ϕ r) := fun d ↦
      sub_nonneg.mpr (monotone_radialJumpRamp ϕ d (hϕ hr hs hrs.le))
    have hj_r : radialRightLim ϕ r - ϕ r =
        radialJumpRamp ϕ r (ϕ s) - radialJumpRamp ϕ r (ϕ r) := by
      have hL := radialLeftLim_le_self hϕ hr
      have hR := self_le_radialRightLim hϕ hr
      have hLR := hL.trans hR
      have hrs' : radialRightLim ϕ r ≤ ϕ s := radialRightLim_le_apply hϕ hr.1 hrs hs.2
      simp [radialJumpRamp, hr, min_eq_right hrs', min_eq_left hR,
        max_eq_right (sub_nonneg.mpr hLR), max_eq_right (sub_nonneg.mpr hL)]
    have hj_le : radialRightLim ϕ r - ϕ r ≤ radialJumpMap ϕ (ϕ s) - radialJumpMap ϕ (ϕ r) := by
      rw [radialJumpMap, radialJumpMap, ← h1.tsum_sub h2, hj_r]
      exact hsub.le_tsum r fun d _ ↦ hj_term d
    dsimp only [ψ]; linarith
  intro r hr
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hleft⟩ : ∃ δ₁ > (0 : ℝ),
      ∀ s ∈ Set.Icc (0 : ℝ) 1, s < r → r - s < δ₁ → ψ r - ψ s < ε := by
    rcases hr.1.eq_or_lt with rfl | hr0
    · exact ⟨1, one_pos, fun s hs hlt _ ↦ False.elim (not_lt_of_ge hs.1 hlt)⟩
    · have hne : (insert (ϕ 0) (ϕ '' Set.Ico 0 r)).Nonempty := insert_nonempty _ _
      obtain ⟨y, hy, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (radialLeftLim ϕ r) hε)
      obtain ⟨s₀, hs₀, hs₀_eq⟩ : ∃ s₀ ∈ Set.Ico (0 : ℝ) r, ϕ s₀ = y := by
        rcases hy with rfl | ⟨s₀, hs₀, rfl⟩
        · exact ⟨0, ⟨le_rfl, hr0⟩, rfl⟩
        · exact ⟨s₀, hs₀, rfl⟩
      refine ⟨r - s₀, sub_pos.mpr hs₀.2, fun s hs hsr hdist ↦ ?_⟩
      have hs₀s : s₀ < s := by linarith
      have hϕ_le : ϕ s₀ ≤ ϕ s := hϕ ⟨hs₀.1, hs₀.2.le.trans hr.2⟩ hs hs₀s.le
      have hb := hleft_bound hs hr hsr
      linarith
  obtain ⟨δ₂, hδ₂, hright⟩ : ∃ δ₂ > (0 : ℝ),
      ∀ s ∈ Set.Icc (0 : ℝ) 1, r < s → s - r < δ₂ → ψ s - ψ r < ε := by
    rcases hr.2.eq_or_lt with rfl | hr1
    · exact ⟨1, one_pos, fun s hs hlt _ ↦ False.elim (not_lt_of_ge hs.2 hlt)⟩
    · have hne : (insert (ϕ 1) (ϕ '' Set.Ioc r 1)).Nonempty := insert_nonempty _ _
      obtain ⟨y, hy, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (radialRightLim ϕ r) hε)
      obtain ⟨s₁, hs₁, hs₁_eq⟩ : ∃ s₁ ∈ Set.Ioc r 1, ϕ s₁ = y := by
        rcases hy with rfl | ⟨s₁, hs₁, rfl⟩
        · exact ⟨1, ⟨hr1, le_rfl⟩, rfl⟩
        · exact ⟨s₁, hs₁, rfl⟩
      refine ⟨s₁ - r, sub_pos.mpr hs₁.1, fun s hs hrs hdist ↦ ?_⟩
      have hss₁ : s < s₁ := by linarith
      have hϕ_le : ϕ s ≤ ϕ s₁ := hϕ hs ⟨hr.1.trans hs₁.1.le, hs₁.2⟩ hss₁.le
      have hb := hright_bound hr hs hrs
      linarith
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases lt_trichotomy s r with hsr | rfl | hrs
  · have hnonneg : 0 ≤ ψ r - ψ s := sub_nonneg.mpr (hψ_mono hs hr hsr.le)
    have hlt := hleft s hs hsr (by linarith [abs_of_neg (sub_neg.mpr hsr), min_le_left δ₁ δ₂])
    rw [abs_sub_comm, abs_of_nonneg hnonneg]; exact hlt
  · simpa using hε
  · have hnonneg : 0 ≤ ψ s - ψ r := sub_nonneg.mpr (hψ_mono hr hs hrs.le)
    have hlt := hright s hs hrs (by linarith [abs_of_pos (sub_pos.mpr hrs), min_le_right δ₁ δ₂])
    rw [abs_of_nonneg hnonneg]; exact hlt

end JumpHelpers

section RadialJump
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {γ : ℝ} {x₀ y : E} {h : E → ℝ}

/-- **Radial Quadratic Increment**: if `StrongStarQuasiconvexOn K γ x₀ h`, `y ∈ K`, and
`0 ≤ r₁ ≤ r₂ ≤ 1`, then `(γ / 4) * ‖y - x₀‖ ^ 2 * (r₂ ^ 2 - r₁ ^ 2)` bounds
`h ((1 - r₂) • x₀ + r₂ • y) - h ((1 - r₁) • x₀ + r₁ • y)` from below. -/
theorem StrongStarQuasiconvexOn.radial_quad_le_sub (hh : StrongStarQuasiconvexOn K γ x₀ h)
    (hy : y ∈ K) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ 1) :
    (γ / 4) * ‖y - x₀‖ ^ 2 * (r₂ ^ 2 - r₁ ^ 2) ≤
      h ((1 - r₂) • x₀ + r₂ • y) - h ((1 - r₁) • x₀ + r₁ • y) := by
  let ϕ : ℝ → ℝ := fun r ↦ h ((1 - r) • x₀ + r • y)
  rcases hle.eq_or_lt with rfl | hlt; · simp
  have hstep : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      (γ / 2) * ‖y - x₀‖ ^ 2 * (u * (v - u)) ≤ ϕ v - ϕ u := fun {u v} hu huv hv ↦ by
    have hv_pos : 0 < v := hu.trans_lt huv
    have hzv : (1 - v) • x₀ + v • y ∈ K :=
      hh.convex hh.mem hy (sub_nonneg.mpr hv) hv_pos.le (sub_add_cancel 1 v)
    let lam : ℝ := u / v; have hlam_v : lam * v = u := div_mul_cancel₀ u hv_pos.ne'
    have hcoeff : 1 - lam + lam * (1 - v) = 1 - u := by linear_combination -hlam_v
    have hcomb : (1 - lam) • x₀ + lam • ((1 - v) • x₀ + v • y) = (1 - u) • x₀ + u • y := by
      calc (1 - lam) • x₀ + lam • ((1 - v) • x₀ + v • y)
          = (1 - lam + lam * (1 - v)) • x₀ + (lam * v) • y := by module
        _ = (1 - u) • x₀ + u • y := by rw [hcoeff, hlam_v]
    have hnorm : ‖((1 - v) • x₀ + v • y) - x₀‖ ^ 2 = v ^ 2 * ‖y - x₀‖ ^ 2 := by
      rw [show ((1 - v) • x₀ + v • y) - x₀ = v • (y - x₀) by module,
        norm_smul, _root_.Real.norm_eq_abs, abs_of_nonneg hv_pos.le, mul_pow]
    have hstar := hh.le_sub hzv (sub_nonneg.mpr ((div_le_one hv_pos).mpr huv.le))
      (div_nonneg hu hv_pos.le) (sub_add_cancel 1 lam)
    rw [hcomb, hnorm] at hstar
    have halg : (1 - lam) * lam * (γ / 2) * (v ^ 2 * ‖y - x₀‖ ^ 2) =
        (γ / 2) * ‖y - x₀‖ ^ 2 * (u * (v - u)) := by dsimp only [lam]; field_simp [hv_pos.ne']
    linarith
  have hN : ∀ n : ℕ, (γ / 4) * ‖y - x₀‖ ^ 2 *
      ((r₂ ^ 2 - r₁ ^ 2) - (r₂ - r₁) ^ 2 / ((n : ℝ) + 1)) ≤ ϕ r₂ - ϕ r₁ := fun n ↦ by
    set N : ℕ := n + 1; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
    let δ : ℝ := (r₂ - r₁) / N; have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) hN_pos
    let t : ℕ → ℝ := fun k ↦ r₁ + (k : ℝ) * δ; have ht0 : t 0 = r₁ := by simp [t]
    have htN : t N = r₂ := by dsimp only [t, δ]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
    have htele : ϕ r₂ - ϕ r₁ = ∑ k ∈ Finset.range N, (ϕ (t (k + 1)) - ϕ (t k)) := by
      rw [Finset.sum_range_sub (fun k ↦ ϕ (t k)) N, htN, ht0]
    have hterm : ∀ k ∈ Finset.range N, (γ / 4) * ‖y - x₀‖ ^ 2 *
        ((t (k + 1) ^ 2 - t k ^ 2) - δ ^ 2) ≤ ϕ (t (k + 1)) - ϕ (t k) := fun k hk ↦ by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_range.mp hk)
      have hs := hstep (u := t k) (v := t (k + 1)) (by dsimp only [t]; positivity)
        (by dsimp only [t]; push_cast; linarith)
        ((show t (k + 1) ≤ t N by dsimp only [t]; gcongr).trans (htN.trans_le hr₂))
      have hid : (γ / 2) * ‖y - x₀‖ ^ 2 * (t k * (t (k + 1) - t k)) =
          (γ / 4) * ‖y - x₀‖ ^ 2 * ((t (k + 1) ^ 2 - t k ^ 2) - δ ^ 2) := by
        dsimp only [t]; push_cast; ring
      linarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [← htele, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun k ↦ t k ^ 2) N, htN, ht0, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum_le
    rw [show (r₂ ^ 2 - r₁ ^ 2) - N * δ ^ 2 = (r₂ ^ 2 - r₁ ^ 2) - (r₂ - r₁) ^ 2 / N by
      dsimp only [δ]; field_simp [hN_pos.ne'], Nat.cast_succ n] at hsum_le; exact hsum_le
  have hdiv : Tendsto (fun n : ℕ ↦ (r₂ - r₁) ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact le_of_tendsto (by simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub hdiv))
    (Eventually.of_forall hN)

/-- **Quadratic Growth Bound**: `(γ / 4) * ‖y - x₀‖ ^ 2 ≤ h y - h x₀` for `y ∈ K`. -/
theorem StrongStarQuasiconvexOn.quad_growth_le_sub (hh : StrongStarQuasiconvexOn K γ x₀ h)
    (hy : y ∈ K) : (γ / 4) * ‖y - x₀‖ ^ 2 ≤ h y - h x₀ := by
  simpa using hh.radial_quad_le_sub hy le_rfl zero_le_one le_rfl

/-- For `0 ≤ γ` and `y ∈ K`, `r ↦ h ((1 - r) • x₀ + r • y)` is monotone on `Set.Icc 0 1`. -/
theorem StrongStarQuasiconvexOn.monotoneOn_radial (hh : StrongStarQuasiconvexOn K γ x₀ h)
    (hγ : 0 ≤ γ) (hy : y ∈ K) : MonotoneOn (fun r : ℝ ↦ h ((1 - r) • x₀ + r • y)) (Set.Icc 0 1) :=
  fun r₁ hr₁ r₂ hr₂ hle ↦ by
    have hq := hh.radial_quad_le_sub hy hr₁.1 hle hr₂.2
    have hnn : 0 ≤ (γ / 4) * ‖y - x₀‖ ^ 2 * (r₂ ^ 2 - r₁ ^ 2) :=
      mul_nonneg (mul_nonneg (div_nonneg hγ (by norm_num)) (sq_nonneg _))
        (sub_nonneg.mpr (pow_le_pow_left₀ hr₁.1 hle 2))
    dsimp only; linarith

/-- **Radial Jump Decomposition**: for `0 ≤ γ` and `y ∈ K`, `ϕ r = h ((1 - r) • x₀ + r • y)`
decomposes on `Set.Icc 0 1` into `ϕ = J + ψ` where `D = {r ∈ [0, 1] | ϕ(r⁻) < ϕ(r⁺)}` is countable,
`jump r = ϕ(r⁺) - ϕ(r⁻)` on `[0, 1]` with summable positive jumps `≤ ϕ 1 - ϕ 0`,
`J r = ∑_{d < r} jump d + (ϕ r - ϕ(r⁻))` is monotone, and `ψ = ϕ - J` is continuous, monotone, and
satisfies the radial quadratic growth bound. -/
theorem StrongStarQuasiconvexOn.exists_radial_jump_decomp (hh : StrongStarQuasiconvexOn K γ x₀ h)
    (hγ : 0 ≤ γ) (hy : y ∈ K) :
    let ϕ : ℝ → ℝ := fun r ↦ h ((1 - r) • x₀ + r • y)
    let ϕL : ℝ → ℝ := fun r ↦ sSup (insert (ϕ 0) (ϕ '' Set.Ico 0 r))
    let ϕR : ℝ → ℝ := fun r ↦ sInf (insert (ϕ 1) (ϕ '' Set.Ioc r 1))
    ∃ (D : Set ℝ) (jump J ψ : ℝ → ℝ),
      D = {r ∈ Set.Icc (0 : ℝ) 1 | ϕL r < ϕR r} ∧ D.Countable ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, jump r = ϕR r - ϕL r) ∧
      (∀ d ∈ D, 0 < jump d) ∧ (∀ r ∉ D, jump r = 0) ∧
      Summable jump ∧ (∑' d : ℝ, jump d) ≤ ϕ 1 - ϕ 0 ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, J r = (∑' d : ℝ, if d < r then jump d else 0) + (ϕ r - ϕL r)) ∧
      MonotoneOn J (Set.Icc 0 1) ∧ MonotoneOn ψ (Set.Icc 0 1) ∧
      ContinuousOn ψ (Set.Icc 0 1) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ψ r = ϕ r - J r) ∧
      (∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 →
        (γ / 4) * ‖y - x₀‖ ^ 2 * (r₂ ^ 2 - r₁ ^ 2) ≤ ψ r₂ - ψ r₁) := by
  dsimp only; let ϕ : ℝ → ℝ := fun r ↦ h ((1 - r) • x₀ + r • y)
  have hϕ : MonotoneOn ϕ (Set.Icc 0 1) := hh.monotoneOn_radial hγ hy
  obtain ⟨hsum, htsum_le⟩ := summable_radialTotalJump hϕ
  let J : ℝ → ℝ := fun r ↦ radialJumpMap ϕ (ϕ r); let ψ : ℝ → ℝ := fun r ↦ ϕ r - J r
  have hD_eq : Function.support (radialTotalJump ϕ) =
      {r ∈ Set.Icc (0 : ℝ) 1 | radialLeftLim ϕ r < radialRightLim ϕ r} := by
    ext r; simp only [Function.mem_support, Set.mem_ofPred_eq]
    by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
    · have hLR := (radialLeftLim_le_self hϕ hr).trans (self_le_radialRightLim hϕ hr)
      simp only [radialTotalJump, hr, ↓reduceIte, true_and]
      exact ⟨fun hne ↦ lt_of_le_of_ne hLR (sub_ne_zero.mp hne).symm,
        fun hlt ↦ sub_ne_zero.mpr hlt.ne'⟩
    · simp [radialTotalJump, hr]
  refine ⟨Function.support (radialTotalJump ϕ), radialTotalJump ϕ, J, ψ,
    by simpa [radialLeftLim, radialRightLim, ϕ] using hD_eq,
    hsum.countable_support, fun r hr ↦ by
      simp [radialTotalJump, hr, radialLeftLim, radialRightLim, ϕ],
    fun d hd ↦ lt_of_le_of_ne (radialTotalJump_nonneg hϕ d) (Ne.symm hd),
    fun r hr ↦ Function.notMem_support.mp hr, hsum, htsum_le,
    fun r hr ↦ by simpa [J, radialLeftLim, ϕ] using radialJumpMap_apply_eq hϕ hr,
    fun r₁ hr₁ r₂ hr₂ hle ↦ monotone_radialJumpMap hϕ (hϕ hr₁ hr₂ hle),
    fun r₁ hr₁ r₂ hr₂ hle ↦ by
      dsimp only [ψ, J]; linarith [radialJumpMap_sub_le hϕ (hϕ hr₁ hr₂ hle)],
    continuousOn_radialContPart hϕ, fun _ _ ↦ rfl, fun r₁ r₂ hr₁ hle hr₂ ↦
      quad_le_radialContPart_sub hϕ (fun u v hu huv hv ↦ hh.radial_quad_le_sub hy hu huv hv)
        hr₁ hle hr₂⟩

end RadialJump

/-! ### 3. Monotonic Composition Theorem -/

/-- Strict monotonicity of `g` on `I` preserves and reflects `IsMinOn` under `MapsTo h K I`. -/
theorem isMinOn_comp_iff_of_strictMonoOn {α : Type*} {K : Set α} {h : α → ℝ} {I : Set ℝ}
    {g : ℝ → ℝ} (hK : MapsTo h K I) (hg : StrictMonoOn g I) {x₀ : α} (hx₀ : x₀ ∈ K) :
    IsMinOn (g ∘ h) K x₀ ↔ IsMinOn h K x₀ := forall₂_congr fun _ hy ↦ hg.le_iff_le (hK hx₀) (hK hy)

/-- Strict antitonicity of `g` on `I` exchanges `IsMinOn (g ∘ h)` and `IsMaxOn h` on `K`. -/
theorem isMinOn_comp_iff_isMaxOn_of_strictAntiOn {α : Type*} {K : Set α} {h : α → ℝ} {I : Set ℝ}
    {g : ℝ → ℝ} (hK : MapsTo h K I) (hg : StrictAntiOn g I) {x₀ : α} (hx₀ : x₀ ∈ K) :
    IsMinOn (g ∘ h) K x₀ ↔ IsMaxOn h K x₀ := forall₂_congr fun _ hy ↦ hg.le_iff_ge (hK hx₀) (hK hy)

section MonotonicComp
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {γ : ℝ} {x₀ : E} {h : E → ℝ}

/-- **Monotonic Composition Theorem**: if `h : E → ℝ` is `γ`-strongly star quasiconvex on `K` about
`x₀` (`0 ≤ γ`, without continuity of `h`), `I ⊆ ℝ` is convex with `MapsTo h K I`, `g : ℝ → ℝ` is
continuous and monotone on `I`, and `0 ≤ μ` satisfies
`(μ : EReal) ≤ PaperLib.Real.lowerRightDiniWithin g I t` for all `t ∈ h '' K`, then `g ∘ h` is
`(μ * γ)`-strongly star quasiconvex on `K` about `x₀`. -/
theorem StrongStarQuasiconvexOn.comp_monotoneOn {μ : ℝ} {I : Set ℝ} {g : ℝ → ℝ}
    (hh : StrongStarQuasiconvexOn K γ x₀ h) (hγ : 0 ≤ γ) (hI : Convex ℝ I) (hK : MapsTo h K I)
    (hg_cont : ContinuousOn g I) (hg_mono : MonotoneOn g I) (hμ : 0 ≤ μ)
    (hd : ∀ t ∈ h '' K, (μ : EReal) ≤ PaperLib.Real.lowerRightDiniWithin g I t) :
    StrongStarQuasiconvexOn K (μ * γ) x₀ (g ∘ h) := by
  refine ⟨hh.convex, hh.mem, fun y hy ↦ hg_mono (hK hh.mem) (hK hy) (hh.isMinOn hy), ?_⟩
  intro y hy a b ha hb hab; obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  have hb1 : b ≤ 1 := by linarith
  have hbase_le : (g ∘ h) ((1 - b) • x₀ + b • y) ≤ (g ∘ h) y := by
    have hmod_nn : 0 ≤ (1 - b) * b * (γ / 2) * ‖y - x₀‖ ^ 2 := by positivity
    exact hg_mono (hK (hh.convex hh.mem hy ha hb hab)) (hK hy)
      ((hh.le_sub hy ha hb hab).trans (by linarith))
  rcases hμ.eq_or_lt with rfl | hμ_pos; · simpa using hbase_le
  rcases hγ.eq_or_lt with rfl | hγ_pos; · simpa using hbase_le
  rcases (norm_nonneg (y - x₀)).eq_or_lt with hnorm0 | hnorm_pos
  · simp only [← hnorm0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero]; exact hbase_le
  rcases hb.eq_or_lt with rfl | hb_pos; · simpa using hbase_le
  rcases hb1.eq_or_lt with rfl | hb_lt1; · simp
  let ϕ : ℝ → ℝ := fun r ↦ h ((1 - r) • x₀ + r • y)
  have hϕ_mono : MonotoneOn ϕ (Set.Icc 0 1) := hh.monotoneOn_radial hγ hy
  have hϕ_mem_K : ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • x₀ + r • y ∈ K := fun r hr ↦
    hh.convex hh.mem hy (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  have hϕ0 : ϕ 0 = h x₀ := by simp [ϕ]
  have hϕ1 : ϕ 1 = h y := by simp [ϕ]
  have hIcc_sub : Set.Icc (ϕ 0) (ϕ 1) ⊆ I := hI.ordConnected.out (hϕ0 ▸ hK hh.mem) (hϕ1 ▸ hK hy)
  have hϕb_le_1 : ϕ b ≤ ϕ 1 := hϕ_mono ⟨hb_pos.le, hb_lt1.le⟩ ⟨zero_le_one, le_rfl⟩ hb_lt1.le
  have hIcc_b_sub : Set.Icc (ϕ b) (ϕ 1) ⊆ I := (Icc_subset_Icc_left
    (hϕ_mono ⟨le_rfl, zero_le_one⟩ ⟨hb_pos.le, hb_lt1.le⟩ hb_pos.le)).trans hIcc_sub
  let Λ : ℝ → ℝ := radialJumpMap ϕ; let G : ℝ → ℝ := fun s ↦ g s + μ * Λ s
  have hG_cont : ContinuousOn G (Set.Icc (ϕ b) (ϕ 1)) := (hg_cont.mono hIcc_b_sub).add
    (continuous_const.mul (continuous_radialJumpMap hϕ_mono)).continuousOn
  let D : Set ℝ := Function.support (radialTotalJump ϕ); let E₀ : Set ℝ := radialRightLim ϕ '' D
  have hE₀_cnt : E₀.Countable := (summable_radialTotalJump hϕ_mono).1.countable_support.image _
  have hG_dini : ∀ s ∈ Set.Ico (ϕ b) (ϕ 1) \ E₀,
      (μ : EReal) ≤ PaperLib.Real.lowerRightDiniWithin G (Set.Icc (ϕ b) (ϕ 1)) s := by
    intro s ⟨⟨hs_lo, hs_hi⟩, hs_not_E₀⟩
    rw [PaperLib.Real.lowerRightDiniWithin_eq_lowerRightDini_of_Ioc_subset G hs_hi
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs_lo))]
    by_cases hs_im : s ∈ ϕ '' Set.Icc 0 1
    · obtain ⟨r, hr, rfl⟩ := hs_im
      have hg_eq := PaperLib.Real.lowerRightDiniWithin_eq_lowerRightDini_of_Ioc_subset g hs_hi
        ((Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs_lo)).trans hIcc_b_sub)
      have hle_slope : ∀ᶠ u in 𝓝[>] (ϕ r),
          ((slope g (ϕ r) u : ℝ) : EReal) ≤ ((slope G (ϕ r) u : ℝ) : EReal) := by
        filter_upwards [self_mem_nhdsWithin] with u (hu : ϕ r < u)
        refine EReal.coe_le_coe_iff.mpr ?_; rw [slope_def_field, slope_def_field]
        refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hu.le)
        have hΛ : Λ (ϕ r) ≤ Λ u := monotone_radialJumpMap hϕ_mono hu.le; dsimp only [G]; nlinarith
      exact ((hd (ϕ r) ⟨(1 - r) • x₀ + r • y, hϕ_mem_K r hr, rfl⟩).trans_eq hg_eq).trans
        (Filter.liminf_le_liminf hle_slope (by isBoundedDefault) (by isBoundedDefault))
    · have hs0 := (hϕ_mono ⟨le_rfl, zero_le_one⟩ ⟨hb_pos.le, hb_lt1.le⟩ hb_pos.le).trans hs_lo
      let S_le : Set ℝ := {r ∈ Set.Icc (0 : ℝ) 1 | ϕ r ≤ s}
      have h0_mem : (0 : ℝ) ∈ S_le := ⟨⟨le_rfl, zero_le_one⟩, hs0⟩
      have hbdd : BddAbove S_le := ⟨1, fun _ hr ↦ hr.1.2⟩; let r_star : ℝ := sSup S_le
      have hr_star_Icc : r_star ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_csSup hbdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ hr ↦ hr.1.2⟩
      have hleft_le_s : radialLeftLim ϕ r_star ≤ s := by
        refine csSup_le (insert_nonempty _ _) ?_; rintro _ (rfl | ⟨r, hr, rfl⟩); · exact hs0
        obtain ⟨r', hr'S, hrr'⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hr.2
        exact (hϕ_mono ⟨hr.1, (hrr'.trans_le hr'S.1.2).le⟩ hr'S.1 hrr'.le).trans hr'S.2
      have hs_le_right : s ≤ radialRightLim ϕ r_star := by
        refine le_csInf (insert_nonempty _ _) ?_; rintro _ (rfl | ⟨r, hr, rfl⟩); · exact hs_hi.le
        by_contra! hlt_r
        exact not_lt_of_ge (le_csSup hbdd ⟨⟨hr_star_Icc.1.trans hr.1.le, hr.2⟩, hlt_r.le⟩) hr.1
      have hr_star_D : r_star ∈ D := fun hzero ↦ by
        have heq_lim : radialLeftLim ϕ r_star = radialRightLim ϕ r_star := by
          simp only [radialTotalJump, hr_star_Icc, ↓reduceIte] at hzero; linarith
        exact hs_im ⟨r_star, hr_star_Icc, le_antisymm
          ((self_le_radialRightLim hϕ_mono hr_star_Icc).trans (heq_lim ▸ hleft_le_s))
          (hs_le_right.trans (heq_lim.symm ▸ radialLeftLim_le_self hϕ_mono hr_star_Icc))⟩
      have hs_lt_right : s < radialRightLim ϕ r_star :=
        lt_of_le_of_ne hs_le_right fun heq ↦ hs_not_E₀ ⟨r_star, hr_star_D, heq.symm⟩
      rw [_root_.Real.lowerRightDini_def]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hs_lt_right hs_hi)] with u ⟨hsu, hu_hi⟩
      refine EReal.coe_le_coe_iff.mpr ?_
      have hg_inc : 0 ≤ g u - g s := sub_nonneg.mpr (hg_mono (hIcc_b_sub ⟨hs_lo, hs_hi.le⟩)
        (hIcc_b_sub ⟨hs_lo.trans hsu.le, hu_hi.le.trans (min_le_right _ _)⟩) hsu.le)
      have hsum_u := summable_radialJumpRamp hϕ_mono u
      have hsum_s := summable_radialJumpRamp hϕ_mono s
      have hramp_le : radialJumpRamp ϕ r_star u - radialJumpRamp ϕ r_star s ≤ Λ u - Λ s := by
        dsimp only [Λ, radialJumpMap]; rw [← hsum_u.tsum_sub hsum_s]
        exact (hsum_u.sub hsum_s).le_tsum r_star fun d _ ↦
          sub_nonneg.mpr (monotone_radialJumpRamp ϕ d hsu.le)
      have hramp_eq : radialJumpRamp ϕ r_star u - radialJumpRamp ϕ r_star s = u - s := by
        simp only [radialJumpRamp, hr_star_Icc, ↓reduceIte,
          min_eq_left (hu_hi.le.trans (min_le_left _ _)),
          max_eq_right (sub_nonneg.mpr (hleft_le_s.trans hsu.le)), min_eq_left hs_lt_right.le,
          max_eq_right (sub_nonneg.mpr hleft_le_s)]; ring
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hsu)]; dsimp only [G]; nlinarith
  have hG_inc := PaperLib.Real.mul_sub_le_sub_of_lowerRightDiniWithin_ge_off_countable
    hϕb_le_1 hG_cont hE₀_cnt hG_dini
  have hψ_quad := quad_le_radialContPart_sub hϕ_mono
    (fun u v hu huv hv ↦ hh.radial_quad_le_sub hy hu huv hv) hb_pos.le hb_lt1.le le_rfl
  have hg_diff : μ * ((γ / 4) * ‖y - x₀‖ ^ 2 * (1 - b ^ 2)) ≤ g (ϕ 1) - g (ϕ b) := by
    dsimp only [G, Λ] at hG_inc; nlinarith
  change g (ϕ b) ≤ g (h y) - (1 - b) * b * (μ * γ / 2) * ‖y - x₀‖ ^ 2
  rw [← hϕ1]; linarith [show 0 ≤ (μ * γ / 4) * ‖y - x₀‖ ^ 2 * (1 - b) ^ 2 by positivity]

/-- Global `ℝ` specialization of `StrongStarQuasiconvexOn.comp_monotoneOn`. -/
theorem StrongStarQuasiconvexOn.comp_monotone {μ : ℝ} {g : ℝ → ℝ}
    (hh : StrongStarQuasiconvexOn K γ x₀ h) (hγ : 0 ≤ γ) (hg_cont : Continuous g)
    (hg_mono : Monotone g) (hμ : 0 ≤ μ)
    (hd : ∀ t ∈ h '' K, (μ : EReal) ≤ _root_.Real.lowerRightDini g t) :
    StrongStarQuasiconvexOn K (μ * γ) x₀ (g ∘ h) :=
  hh.comp_monotoneOn hγ convex_univ (mapsTo_univ h K) hg_cont.continuousOn
    (hg_mono.monotoneOn Set.univ) hμ fun t ht ↦ by
      simpa only [PaperLib.Real.lowerRightDiniWithin_univ] using hd t ht

/-- Infimum-modulus form of `StrongStarQuasiconvexOn.comp_monotoneOn`. -/
theorem StrongStarQuasiconvexOn.comp_monotoneOn_sInf {I : Set ℝ} {g : ℝ → ℝ}
    (hh : StrongStarQuasiconvexOn K γ x₀ h) (hγ : 0 ≤ γ) (hI : Convex ℝ I) (hK : MapsTo h K I)
    (hg_cont : ContinuousOn g I) (hg_mono : MonotoneOn g I) :
    StrongStarQuasiconvexOn K
      ((sInf (PaperLib.Real.lowerRightDiniWithin g I '' (h '' K))).toReal * γ) x₀ (g ∘ h) := by
  set S : EReal := sInf (PaperLib.Real.lowerRightDiniWithin g I '' (h '' K))
  have hS_nn : 0 ≤ S := le_sInf <| by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact PaperLib.Real.lowerRightDiniWithin_nonneg_of_monotoneOn hg_mono (hK hx)
  rcases eq_or_ne S ⊤ with htop | htop
  · rw [htop, EReal.toReal_top]
    exact hh.comp_monotoneOn hγ hI hK hg_cont hg_mono le_rfl fun _ ⟨x, hx, htx⟩ ↦
      htx ▸ PaperLib.Real.lowerRightDiniWithin_nonneg_of_monotoneOn hg_mono (hK hx)
  · have hbot : S ≠ ⊥ := ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hS_nn)
    refine hh.comp_monotoneOn hγ hI hK hg_cont hg_mono (EReal.toReal_nonneg hS_nn) fun t ht ↦ ?_
    rw [EReal.coe_toReal htop hbot]; exact sInf_le (mem_image_of_mem _ ht)

end MonotonicComp

/-! ### 4. Reciprocal of Signed Strongly Star Quasiconcave / Quasiconvex Functions -/

private lemma hasDerivAt_neg_inv {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ -u⁻¹) (s⁻¹ ^ 2) s := by
  have h := (hasDerivAt_inv hs).neg; rwa [neg_neg, ← inv_pow] at h

section SignedInv
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {γ : ℝ} {x₀ : E} {h : E → ℝ}

/-- If `h` is `γ`-strongly star quasiconcave on `K` about `x₀` (`0 ≤ γ`), strictly signed on `K`,
and `0 ≤ μ ≤ (h x)⁻¹ ^ 2` on `K`, then `(h ·)⁻¹` is `(μ * γ)`-strongly star quasiconvex at `x₀`. -/
theorem StrongStarQuasiconcaveOn.inv_of_forall_pos_or_forall_neg_of_le {μ : ℝ}
    (hh : StrongStarQuasiconcaveOn K γ x₀ h) (hγ : 0 ≤ γ)
    (hsign : (∀ x ∈ K, 0 < h x) ∨ (∀ x ∈ K, h x < 0)) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x ∈ K, μ ≤ (h x)⁻¹ ^ 2) : StrongStarQuasiconvexOn K (μ * γ) x₀ (fun x ↦ (h x)⁻¹) := by
  rw [show (fun x ↦ (h x)⁻¹) = (fun s : ℝ ↦ -s⁻¹) ∘ (-h) by ext x; simp]
  rcases hsign with hpos | hneg
  · refine hh.neg.comp_monotoneOn hγ (convex_Iio 0) (fun x hx ↦ neg_lt_zero.mpr (hpos x hx))
      (continuousOn_inv₀.mono fun s (hs : s ∈ Set.Iio (0 : ℝ)) ↦ ne_of_lt hs).neg
      (fun s₁ (hs₁ : s₁ < 0) s₂ (hs₂ : s₂ < 0) hle ↦
        neg_le_neg ((inv_le_inv_of_neg hs₂ hs₁).mpr hle)) hμ0 ?_
    rintro _ ⟨x, hx, rfl⟩; have hsq : (((-h) x)⁻¹ ^ 2 : ℝ) = (h x)⁻¹ ^ 2 := by simp
    exact (EReal.coe_le_coe_iff.mpr (hμ x hx)).trans
      (hsq ▸ PaperLib.Real.le_lowerRightDiniWithin_of_hasDerivAt
        (hasDerivAt_neg_inv (neg_ne_zero.mpr (hpos x hx).ne')) _)
  · refine hh.neg.comp_monotoneOn hγ (convex_Ioi 0) (fun x hx ↦ neg_pos.mpr (hneg x hx))
      (continuousOn_inv₀.mono fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hs).neg
      (fun s₁ (hs₁ : 0 < s₁) _ _ hle ↦ neg_le_neg (inv_anti₀ hs₁ hle)) hμ0 ?_
    rintro _ ⟨x, hx, rfl⟩; have hsq : (((-h) x)⁻¹ ^ 2 : ℝ) = (h x)⁻¹ ^ 2 := by simp
    exact (EReal.coe_le_coe_iff.mpr (hμ x hx)).trans
      (hsq ▸ PaperLib.Real.le_lowerRightDiniWithin_of_hasDerivAt
        (hasDerivAt_neg_inv (neg_ne_zero.mpr (hneg x hx).ne)) _)

/-- **Reciprocal of a Signed Strongly Star Quasiconcave Function (`sInf` form)**. -/
theorem StrongStarQuasiconcaveOn.inv_of_forall_pos_or_forall_neg
    (hh : StrongStarQuasiconcaveOn K γ x₀ h) (hγ : 0 ≤ γ)
    (hsign : (∀ x ∈ K, 0 < h x) ∨ (∀ x ∈ K, h x < 0)) :
    StrongStarQuasiconvexOn K (sInf ((fun x ↦ (h x)⁻¹ ^ 2) '' K) * γ) x₀ (fun x ↦ (h x)⁻¹) :=
  hh.inv_of_forall_pos_or_forall_neg_of_le hγ hsign
    (le_csInf ⟨_, x₀, hh.mem, rfl⟩ (by rintro _ ⟨x, _, rfl⟩; positivity))
    fun _ hx ↦ csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; positivity⟩ (mem_image_of_mem _ hx)

/-- **Reciprocal of a Positive Strongly Star Quasiconcave Function** (`((h x₀)⁻¹ ^ 2 * γ)`). -/
theorem StrongStarQuasiconcaveOn.inv_of_pos (hh : StrongStarQuasiconcaveOn K γ x₀ h) (hγ : 0 ≤ γ)
    (hpos : ∀ x ∈ K, 0 < h x) :
    StrongStarQuasiconvexOn K ((h x₀)⁻¹ ^ 2 * γ) x₀ (fun x ↦ (h x)⁻¹) :=
  hh.inv_of_forall_pos_or_forall_neg_of_le hγ (Or.inl hpos) (sq_nonneg _) fun x hx ↦
    pow_le_pow_left₀ (inv_nonneg.mpr (hpos x₀ hh.mem).le) (inv_anti₀ (hpos x hx) (hh.isMaxOn hx)) 2

/-- **Reciprocal of a Negative Strongly Star Quasiconcave Function**. -/
theorem StrongStarQuasiconcaveOn.inv_of_neg (hh : StrongStarQuasiconcaveOn K γ x₀ h) (hγ : 0 ≤ γ)
    (hneg : ∀ x ∈ K, h x < 0) :
    StrongStarQuasiconvexOn K (sInf ((fun x ↦ (h x)⁻¹ ^ 2) '' K) * γ) x₀ (fun x ↦ (h x)⁻¹) :=
  hh.inv_of_forall_pos_or_forall_neg hγ (Or.inr hneg)

/-- Dual reciprocal preservation with lower bound `0 ≤ μ ≤ (h x)⁻¹ ^ 2`. -/
theorem StrongStarQuasiconvexOn.inv_of_forall_pos_or_forall_neg_of_le {μ : ℝ}
    (hh : StrongStarQuasiconvexOn K γ x₀ h) (hγ : 0 ≤ γ)
    (hsign : (∀ x ∈ K, 0 < h x) ∨ (∀ x ∈ K, h x < 0)) (hμ0 : 0 ≤ μ)
    (hμ : ∀ x ∈ K, μ ≤ (h x)⁻¹ ^ 2) : StrongStarQuasiconcaveOn K (μ * γ) x₀ (fun x ↦ (h x)⁻¹) := by
  rw [strongStarQuasiconcaveOn_def, show -(fun x ↦ (h x)⁻¹) = fun x ↦ ((-h) x)⁻¹ by ext x; simp]
  exact hh.neg.inv_of_forall_pos_or_forall_neg_of_le hγ
    (hsign.symm.imp (fun hn x hx ↦ neg_pos.mpr (hn x hx)) (fun hp x hx ↦ neg_lt_zero.mpr (hp x hx)))
    hμ0 fun x hx ↦ by simpa using hμ x hx

/-- Dual reciprocal preservation (`sInf` form) for signed `γ`-strongly star quasiconvex `h`. -/
theorem StrongStarQuasiconvexOn.inv_of_forall_pos_or_forall_neg
    (hh : StrongStarQuasiconvexOn K γ x₀ h) (hγ : 0 ≤ γ)
    (hsign : (∀ x ∈ K, 0 < h x) ∨ (∀ x ∈ K, h x < 0)) :
    StrongStarQuasiconcaveOn K (sInf ((fun x ↦ (h x)⁻¹ ^ 2) '' K) * γ) x₀ (fun x ↦ (h x)⁻¹) :=
  hh.inv_of_forall_pos_or_forall_neg_of_le hγ hsign
    (le_csInf ⟨_, x₀, hh.mem, rfl⟩ (by rintro _ ⟨x, _, rfl⟩; positivity))
    fun _ hx ↦ csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; positivity⟩ (mem_image_of_mem _ hx)

/-- Dual reciprocal preservation for positive `γ`-strongly star quasiconvex functions. -/
theorem StrongStarQuasiconvexOn.inv_of_pos (hh : StrongStarQuasiconvexOn K γ x₀ h) (hγ : 0 ≤ γ)
    (hpos : ∀ x ∈ K, 0 < h x) :
    StrongStarQuasiconcaveOn K (sInf ((fun x ↦ (h x)⁻¹ ^ 2) '' K) * γ) x₀ (fun x ↦ (h x)⁻¹) :=
  hh.inv_of_forall_pos_or_forall_neg hγ (Or.inl hpos)

/-- Dual reciprocal preservation for negative `γ`-strongly star quasiconvex `h`. -/
theorem StrongStarQuasiconvexOn.inv_of_neg (hh : StrongStarQuasiconvexOn K γ x₀ h) (hγ : 0 ≤ γ)
    (hneg : ∀ x ∈ K, h x < 0) :
    StrongStarQuasiconcaveOn K ((h x₀)⁻¹ ^ 2 * γ) x₀ (fun x ↦ (h x)⁻¹) :=
  hh.inv_of_forall_pos_or_forall_neg_of_le hγ (Or.inr hneg) (sq_nonneg _) fun x hx ↦ by
    simpa using pow_le_pow_left₀ (inv_nonneg.mpr (neg_pos.mpr (hneg x₀ hh.mem)).le)
      (inv_anti₀ (neg_pos.mpr (hneg x hx)) (neg_le_neg (hh.isMinOn hx))) 2

end SignedInv

private lemma strongStarQuasiconvexOn_univ_sq :
    StrongStarQuasiconvexOn Set.univ 2 (0 : ℝ) (fun x : ℝ ↦ x ^ 2) := by
  exact (show (fun x : ℝ ↦ ‖x‖ ^ 2) = fun x : ℝ ↦ x ^ 2 by
      ext x; rw [_root_.Real.norm_eq_abs, sq_abs]) ▸
    strongStarQuasiconvexOn_univ_norm_sq

/-- Sharpness for positive `h > 1`: on `Set.Icc (-1 : ℝ) 1`, `x ↦ 4 - x ^ 2` is positive and
`2`-strongly star quasiconcave at `0`, yet `(4 - x ^ 2)⁻¹` is not `2`-strongly star quasiconvex. -/
theorem strongStarQuasiconcaveOn_Icc_four_sub_sq_and_not_inv :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < 4 - x ^ 2) ∧
      StrongStarQuasiconcaveOn (Set.Icc (-1 : ℝ) 1) 2 0 (fun x : ℝ ↦ 4 - x ^ 2) ∧
      ¬ StrongStarQuasiconvexOn (Set.Icc (-1 : ℝ) 1) 2 0 (fun x : ℝ ↦ (4 - x ^ 2)⁻¹) := by
  refine ⟨fun x hx ↦ by nlinarith [hx.1, hx.2], ?_, fun hstar ↦ ?_⟩
  · exact ((show -(fun x : ℝ ↦ x ^ 2 + -4) = fun x : ℝ ↦ 4 - x ^ 2 by ext x; dsimp; ring) ▸
      (strongStarQuasiconvexOn_univ_sq.add_const (-4)).neg).restrict
      (subset_univ _) (convex_Icc _ _) (by norm_num)
  · have hle := hstar.le_sub (y := (1 : ℝ)) (by norm_num) (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at hle

/-- Sharpness for negative `h < -1`: on `Set.Icc (-1 : ℝ) 1`, `x ↦ -(x ^ 2 + 2)` is negative and
`2`-strongly star quasiconcave at `0`, yet `(-(x ^ 2 + 2))⁻¹` is not `2`-strongly star
quasiconvex at `0`. -/
theorem strongStarQuasiconcaveOn_Icc_neg_sq_add_two_and_not_inv :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, -(x ^ 2 + 2) < 0) ∧
      StrongStarQuasiconcaveOn (Set.Icc (-1 : ℝ) 1) 2 0 (fun x : ℝ ↦ -(x ^ 2 + 2)) ∧
      ¬ StrongStarQuasiconvexOn (Set.Icc (-1 : ℝ) 1) 2 0 (fun x : ℝ ↦ (-(x ^ 2 + 2))⁻¹) := by
  refine ⟨fun x _ ↦ by nlinarith [sq_nonneg x],
    (strongStarQuasiconvexOn_univ_sq.add_const 2).neg.restrict (subset_univ _) (convex_Icc _ _)
      (by norm_num), fun hstar ↦ ?_⟩
  have hle := hstar.le_sub (y := (1 : ℝ)) (by norm_num) (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hle

/-- Collapse to modulus `0` for unbounded negative `h`: on `ℝ`, `x ↦ -(x ^ 2 + 1)` is negative and
`2`-strongly star quasiconcave at `0`, its inverse-square infimum is `0`, and `x ↦ (-(x ^ 2 + 1))⁻¹`
fails `StrongStarQuasiconvexOn Set.univ γ' 0` for every `0 < γ'`. -/
theorem strongStarQuasiconcaveOn_univ_neg_sq_add_one_and_not_inv :
    (∀ x : ℝ, -(x ^ 2 + 1) < 0) ∧
      StrongStarQuasiconcaveOn Set.univ 2 0 (fun x : ℝ ↦ -(x ^ 2 + 1)) ∧
      sInf ((fun x : ℝ ↦ (-(x ^ 2 + 1))⁻¹ ^ 2) '' Set.univ) = 0 ∧
      ∀ γ' : ℝ, 0 < γ' →
        ¬ StrongStarQuasiconvexOn Set.univ γ' 0 (fun x : ℝ ↦ (-(x ^ 2 + 1))⁻¹) := by
  refine ⟨fun x ↦ by nlinarith [sq_nonneg x], (strongStarQuasiconvexOn_univ_sq.add_const 1).neg,
    ?_, fun γ' hγ' hstar ↦ ?_⟩
  · have hbdd : BddBelow ((fun x : ℝ ↦ (-(x ^ 2 + 1))⁻¹ ^ 2) '' Set.univ) :=
      ⟨0, by rintro _ ⟨x, _, rfl⟩; positivity⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf ⟨_, 0, mem_univ 0, rfl⟩ (by rintro _ ⟨x, _, rfl⟩; positivity))
    rw [zero_add]; let x : ℝ := _root_.Real.sqrt (ε⁻¹)
    have hx_sq : x ^ 2 = ε⁻¹ := _root_.Real.sq_sqrt (inv_nonneg.mpr hε.le)
    refine (csInf_le hbdd (mem_image_of_mem _ (mem_univ x))).trans ?_
    rw [inv_neg, neg_sq, inv_pow]
    exact (inv_anti₀ (inv_pos.mpr hε) (by rw [← hx_sq]; nlinarith [sq_nonneg x])).trans_eq
      (inv_inv ε)
  · let y : ℝ := _root_.Real.sqrt (4 / γ')
    have hy_sq : y ^ 2 = 4 / γ' := _root_.Real.sq_sqrt (by positivity)
    have hq := hstar.quad_growth_le_sub (mem_univ y)
    have hlhs : (γ' / 4) * ‖y - 0‖ ^ 2 = 1 := by
      rw [sub_zero, _root_.Real.norm_eq_abs, sq_abs, hy_sq]; field_simp [hγ'.ne']
    linarith [inv_lt_zero.mpr (show -(y ^ 2 + 1) < 0 by linarith [sq_nonneg y]),
      show (-(0 ^ 2 + 1 : ℝ))⁻¹ = -1 by norm_num]

/-! ### 5. Pointwise Minimum on `PiLp 2` Product Domains -/

/-- **Pointwise Minimum on `PiLp 2` Product Domains (`γ = 0`)**: if `ι` is finite and nonempty and
each `h i` is `0`-strongly star quasiconvex on `X i` about `x₀ i`, then
`x ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ h i (x i))` is `0`-strongly star quasiconvex
on `{x : PiLp 2 E | ∀ i, x i ∈ X i}` about `x₀`. -/
theorem strongStarQuasiconvexOn_zero_inf' {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} {x₀ : PiLp 2 E} {h : ∀ i, E i → ℝ}
    (hh : ∀ i, StrongStarQuasiconvexOn (X i) 0 (x₀ i) (h i)) :
    StrongStarQuasiconvexOn {x : PiLp 2 E | ∀ i, x i ∈ X i} 0 x₀
      (fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ h i (x i)) := by
  refine ⟨fun x hx y hy a b ha hb hab i ↦ (hh i).convex (hx i) (hy i) ha hb hab,
    fun i ↦ (hh i).mem, fun y hy ↦ Finset.le_inf' _ _ fun i hi ↦
      (Finset.inf'_le (fun j ↦ h j (x₀ j)) hi).trans ((hh i).isMinOn (hy i)),
    fun y hy a b ha hb hab ↦ ?_⟩
  simp only [zero_div, mul_zero, zero_mul, sub_zero]; refine Finset.le_inf' _ _ fun i hi ↦
    (Finset.inf'_le (fun j ↦ h j ((a • x₀ + b • y) j)) hi).trans ?_
  simpa using (hh i).le_sub (hy i) ha hb hab

/-- For any `0 ≤ γ`, `u ↦ (γ / 2) * u ^ 2` on `ℝ` is `γ`-strongly star quasiconvex about `0`. -/
theorem strongStarQuasiconvexOn_univ_half_mul_sq {γ : ℝ} (hγ : 0 ≤ γ) :
    StrongStarQuasiconvexOn Set.univ γ (0 : ℝ) (fun u : ℝ ↦ (γ / 2) * u ^ 2) := by
  simpa [div_mul_cancel₀ γ two_ne_zero] using
    strongStarQuasiconvexOn_univ_sq.smul_left (div_nonneg hγ zero_le_two)

/-- **Failure of Positive-Modulus Product Minimum**: on `EuclideanSpace ℝ (Fin 2)`,
`x ↦ (γ / 2) * min (x 0 ^ 2) (x 1 ^ 2)` fails `StrongStarQuasiconvexOn Set.univ γ' 0` for every
`γ : ℝ` and every `0 < γ'`. -/
theorem not_strongStarQuasiconvexOn_univ_min_sq (γ : ℝ) {γ' : ℝ} (hγ' : 0 < γ') :
    ¬ StrongStarQuasiconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) γ' 0
      (fun x ↦ (γ / 2) * min (x 0 ^ 2) (x 1 ^ 2)) := fun hstar ↦ by
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hy0 : y 0 = 1 := rfl; have hy1 : y 1 = 0 := rfl
  have hy_ne : y ≠ 0 := fun heq ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq; rw [hy0] at h0; norm_num at h0
  have hlt := hstar.lt_of_ne hγ' (mem_univ y) hy_ne; dsimp only at hlt; rw [hy0, hy1] at hlt
  simp at hlt

end PaperLib.Convex
