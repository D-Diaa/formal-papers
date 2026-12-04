/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.StrictQuasiconvex
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# One-Dimensional Unimodality and Radial Sector Growth for Quasiconvexity

This module characterizes one-dimensional strict quasiconvexity around a minimizer and proves a
radial sector growth criterion for continuous real functions, together with a smooth non-convex
saddle-inflection witness:

1. **One-dimensional strict unimodality**
   (`Convex.strictAntiOn_and_strictMonoOn_iff_strictQuasiconvexOn_isMinOn`,
   `Convex.strictAntiOn_and_strictMonoOn_iff_strictQuasiconvexOn_lt`, and global specializations on
   `Set.univ`): on any convex subset `s ⊆ ℝ` containing `xStar`, strict decrease on `s ∩ Iic xStar`
   and strict increase on `s ∩ Ici xStar` hold if and only if `f` is `Convex.StrictQuasiconvexOn`
   on `s` with minimizer `xStar`.
2. **Half-line intermediate-value rigidity and radial sector growth**
   (`Convex.strictMonoOn_or_strictAntiOn_Ici_of_continuousOn_of_injOn`,
   `Convex.strictMonoOn_or_strictAntiOn_Iic_of_continuousOn_of_injOn`,
   `Convex.strictMonoOn_Ici_and_strictAntiOn_Iic_of_sameSide_growth`,
   `Convex.strictMonoOn_Ici_and_strictAntiOn_Iic_of_sameSide_growth_of_isLocalMin`,
   `Convex.strictMonoOn_Ici_and_strictAntiOn_Iic_of_sameSide_growth_of_abs_sub_le`,
   `Convex.strictQuasiconvexOn_and_isMinOn_of_sameSide_growth`,
   `Convex.le_sub_of_strictMonoOn_Ici_of_sameSide_growth`,
   `Convex.le_sub_of_strictAntiOn_Iic_of_sameSide_growth`,
   `Convex.le_sub_Ici_and_Iic_of_sameSide_growth`): if `m : ℝ → ℝ` is continuous and satisfies
   `α |x₂ - x₁| ≤ |m x₂ - m x₁|` for same-side points `(x₁ - xStar) * (x₂ - xStar) ≥ 0` with
   `α r > 0` for `r > 0`, and either `m` is bounded below with `α r → +∞` (in particular, if
   `|h - m| ≤ A` around a minimizer of `h`) or `m` has a local minimum at `xStar`, then `m` is
   unimodal and strictly quasiconvex on `ℝ` with unique strict global minimizer `xStar`.
3. **Smooth non-convex saddle-inflection witness** (`Convex.saddleInflectionPotential` and
   `Convex.saddleInflectionPotential_witness`): `F x = x ^ 4 / 4 - 2 * x ^ 3 / 3 + x ^ 2 / 2` is
   `C^∞`, strictly quasiconvex on `ℝ`, uniquely minimized at `0`, stationary at `1`, and not
   convex on `ℝ`.
-/

public section

open Filter Set
open scoped Topology

namespace Convex

open PaperLib.Convex

/-! ### 1. One-dimensional strict unimodality -/

section OneDimUnimodality

variable {β : Type*} [LinearOrder β]

private lemma open_combo_of_lt {p q r : ℝ} (hpq : p < q) (hqr : q < r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • p + b • r = q := by
  have hpos : 0 < r - p := by linarith
  refine ⟨(r - q) / (r - p), (q - p) / (r - p), div_pos (sub_pos.mpr hqr) hpos,
    div_pos (sub_pos.mpr hpq) hpos, ?_, ?_⟩
  · field_simp [hpos.ne']; ring
  · simp only [smul_eq_mul]; field_simp [hpos.ne']; ring

private lemma strictAnti_strictMono_of_strictQuasiconvexOn_lt {s : Set ℝ} {f : ℝ → β}
    {xStar : ℝ} (hstrict : StrictQuasiconvexOn ℝ s f)
    (hlt_star : ∀ x ∈ s, x ≠ xStar → f xStar < f x) (hxStar : xStar ∈ s) :
    StrictAntiOn f (s ∩ Set.Iic xStar) ∧ StrictMonoOn f (s ∩ Set.Ici xStar) := by
  have hmax := (strictQuasiconvexOn_iff_lt_max.mp hstrict).2
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · exact hlt_star x hx.1 hxy.ne
    · obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := open_combo_of_lt hxy hy_lt
      have hlt_x : f xStar < f x := hlt_star x hx.1 (hxy.trans hy_lt).ne
      have hsc := hmax hxStar hx.1 (hxy.trans hy_lt).ne' hb ha (by rw [add_comm]; exact hab)
      rw [max_eq_right hlt_x.le, add_comm (b • xStar), hy_eq] at hsc
      exact hsc
  · rcases eq_or_lt_of_le hx.2 with rfl | hx_gt
    · exact hlt_star y hy.1 hxy.ne'
    · obtain ⟨a, b, ha, hb, hab, hx_eq⟩ := open_combo_of_lt hx_gt hxy
      have hlt_y : f xStar < f y := hlt_star y hy.1 (hx_gt.trans hxy).ne'
      have hsc := hmax hxStar hy.1 (hx_gt.trans hxy).ne ha hb hab
      rw [max_eq_right hlt_y.le, hx_eq] at hsc
      exact hsc

/-- On any convex subset `s ⊆ ℝ` containing `xStar`, strict unimodality around `xStar` is
equivalent to `Convex.StrictQuasiconvexOn ℝ s f ∧ IsMinOn f s xStar`. -/
theorem strictAntiOn_and_strictMonoOn_iff_strictQuasiconvexOn_isMinOn {s : Set ℝ} {f : ℝ → β}
    {xStar : ℝ} (hs : Convex ℝ s) (hxStar : xStar ∈ s) :
    (StrictAntiOn f (s ∩ Set.Iic xStar) ∧ StrictMonoOn f (s ∩ Set.Ici xStar)) ↔
      (StrictQuasiconvexOn ℝ s f ∧ IsMinOn f s xStar) := by
  refine ⟨fun ⟨hanti, hmono⟩ ↦ ⟨⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩, fun x hx ↦ ?_⟩,
      fun ⟨hf, hmin⟩ ↦ ?_⟩
  · have hstep : ∀ {u v : ℝ} {c d : ℝ},
        u ∈ s → v ∈ s → u < v → 0 < c → 0 < d → c + d = 1 →
        f (c • u + d • v) < max (f u) (f v) := by
      intro u v c d hu hv huv hc hd hcd
      set z : ℝ := c • u + d • v
      have hz_mem : z ∈ s := hs hu hv hc.le hd.le hcd
      have huv_sub : 0 < v - u := sub_pos.mpr huv
      have huz : u < z := by
        calc u = (c + d) * u := by rw [hcd, one_mul]
          _ < c * u + d * v := by nlinarith [mul_pos hd huv_sub]
      have hzv : z < v := by
        calc c * u + d * v < (c + d) * v := by nlinarith [mul_pos hc huv_sub]
          _ = v := by rw [hcd, one_mul]
      rcases le_or_gt z xStar with hz_le | hz_gt
      · exact (hanti ⟨hu, huz.le.trans hz_le⟩ ⟨hz_mem, hz_le⟩ huz).trans_le (le_max_left _ _)
      · exact (hmono ⟨hz_mem, hz_gt.le⟩ ⟨hv, (hz_gt.trans hzv).le⟩ hzv).trans_le
          (le_max_right _ _)
    rw [← lt_max_iff]
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact hstep hx hy hlt ha hb hab
    · rw [max_comm, add_comm (a • x)]
      exact hstep hy hx hlt hb ha (by rw [add_comm]; exact hab)
  · rcases le_total x xStar with hx_le | hx_ge
    · exact hanti.antitoneOn ⟨hx, hx_le⟩ ⟨hxStar, le_rfl⟩ hx_le
    · exact hmono.monotoneOn ⟨hxStar, le_rfl⟩ ⟨hx, hx_ge⟩ hx_ge
  · exact strictAnti_strictMono_of_strictQuasiconvexOn_lt hf
      (fun _ hx hne ↦ hf.gt_of_isMinOn hxStar hmin hx hne) hxStar

/-- On any convex subset `s ⊆ ℝ` containing `xStar`, strict unimodality around `xStar` is
equivalent to `Convex.StrictQuasiconvexOn ℝ s f ∧ ∀ x ∈ s, x ≠ xStar → f xStar < f x`. -/
theorem strictAntiOn_and_strictMonoOn_iff_strictQuasiconvexOn_lt {s : Set ℝ} {f : ℝ → β}
    {xStar : ℝ} (hs : Convex ℝ s) (hxStar : xStar ∈ s) :
    (StrictAntiOn f (s ∩ Set.Iic xStar) ∧ StrictMonoOn f (s ∩ Set.Ici xStar)) ↔
      (StrictQuasiconvexOn ℝ s f ∧ ∀ x ∈ s, x ≠ xStar → f xStar < f x) :=
  ⟨fun h ↦ by
      obtain ⟨hsqc, hmin⟩ :=
        (strictAntiOn_and_strictMonoOn_iff_strictQuasiconvexOn_isMinOn hs hxStar).mp h
      exact ⟨hsqc, fun _ hx hne ↦ hsqc.gt_of_isMinOn hxStar hmin hx hne⟩,
    fun ⟨hsqc, hlt⟩ ↦ strictAnti_strictMono_of_strictQuasiconvexOn_lt hsqc hlt hxStar⟩

/-- Global specialization on `ℝ`: `StrictAntiOn f (Iic xStar) ∧ StrictMonoOn f (Ici xStar)` is
equivalent to `Convex.StrictQuasiconvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ xStar`. -/
theorem strictAntiOn_Iic_and_strictMonoOn_Ici_iff_strictQuasiconvexOn_isMinOn {f : ℝ → β}
    {xStar : ℝ} :
    (StrictAntiOn f (Set.Iic xStar) ∧ StrictMonoOn f (Set.Ici xStar)) ↔
      (StrictQuasiconvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ xStar) := by
  simpa only [Set.univ_inter] using
    strictAntiOn_and_strictMonoOn_iff_strictQuasiconvexOn_isMinOn (f := f) convex_univ
      (Set.mem_univ xStar)

/-- Global specialization on `ℝ`: `StrictAntiOn f (Iic xStar) ∧ StrictMonoOn f (Ici xStar)` is
equivalent to `Convex.StrictQuasiconvexOn ℝ Set.univ f ∧ ∀ x, x ≠ xStar → f xStar < f x`. -/
theorem strictAntiOn_Iic_and_strictMonoOn_Ici_iff_strictQuasiconvexOn_lt {f : ℝ → β}
    {xStar : ℝ} :
    (StrictAntiOn f (Set.Iic xStar) ∧ StrictMonoOn f (Set.Ici xStar)) ↔
      (StrictQuasiconvexOn ℝ Set.univ f ∧ ∀ x : ℝ, x ≠ xStar → f xStar < f x) := by
  simpa only [Set.univ_inter, Set.mem_univ, forall_true_left] using
    strictAntiOn_and_strictMonoOn_iff_strictQuasiconvexOn_lt (f := f) convex_univ
      (Set.mem_univ xStar)

end OneDimUnimodality

/-! ### 2. Half-line intermediate-value rigidity and radial sector growth -/

section RadialSectorGrowth

/-- By the intermediate value theorem, a real function continuous and injective on `[xStar, +∞)` is
either strictly monotone or strictly antitone on `[xStar, +∞)`. -/
theorem strictMonoOn_or_strictAntiOn_Ici_of_continuousOn_of_injOn {m : ℝ → ℝ} {xStar : ℝ}
    (hm_cont : ContinuousOn m (Set.Ici xStar)) (hm_inj : (Set.Ici xStar).InjOn m) :
    StrictMonoOn m (Set.Ici xStar) ∨ StrictAntiOn m (Set.Ici xStar) := by
  have hunit : StrictMonoOn m (Set.Icc xStar (xStar + 1)) ∨
      StrictAntiOn m (Set.Icc xStar (xStar + 1)) :=
    (hm_cont.mono Icc_subset_Ici_self).strictMonoOn_of_injOn_Icc' (by linarith)
      (hm_inj.mono Icc_subset_Ici_self)
  rcases hunit with hmono | hanti
  · refine Or.inl fun x hx y hy hxy ↦ ?_
    set b : ℝ := max (xStar + 1) y
    have hxb : xStar ≤ b := le_trans (by linarith) (le_max_left _ _)
    have hsub : Set.Icc xStar b ⊆ Set.Ici xStar := Icc_subset_Ici_self
    rcases (hm_cont.mono hsub).strictMonoOn_of_injOn_Icc' hxb (hm_inj.mono hsub) with hmb | hab
    · exact hmb ⟨hx, hxy.le.trans (le_max_right _ _)⟩ ⟨hy, le_max_right _ _⟩ hxy
    · exfalso
      have h1 := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : xStar < xStar + 1)
      have h2 := hab ⟨le_rfl, hxb⟩ ⟨by linarith, le_max_left _ _⟩ (by linarith : xStar < xStar + 1)
      exact lt_asymm h1 h2
  · refine Or.inr fun x hx y hy hxy ↦ ?_
    set b : ℝ := max (xStar + 1) y
    have hxb : xStar ≤ b := le_trans (by linarith) (le_max_left _ _)
    have hsub : Set.Icc xStar b ⊆ Set.Ici xStar := Icc_subset_Ici_self
    rcases (hm_cont.mono hsub).strictMonoOn_of_injOn_Icc' hxb (hm_inj.mono hsub) with hmb | hab
    · exfalso
      have h1 := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : xStar < xStar + 1)
      have h2 := hmb ⟨le_rfl, hxb⟩ ⟨by linarith, le_max_left _ _⟩ (by linarith : xStar < xStar + 1)
      exact lt_asymm h1 h2
    · exact hab ⟨hx, hxy.le.trans (le_max_right _ _)⟩ ⟨hy, le_max_right _ _⟩ hxy

/-- By the intermediate value theorem, a real function continuous and injective on `(-∞, xStar]` is
either strictly monotone or strictly antitone on `(-∞, xStar]`. -/
theorem strictMonoOn_or_strictAntiOn_Iic_of_continuousOn_of_injOn {m : ℝ → ℝ} {xStar : ℝ}
    (hm_cont : ContinuousOn m (Set.Iic xStar)) (hm_inj : (Set.Iic xStar).InjOn m) :
    StrictMonoOn m (Set.Iic xStar) ∨ StrictAntiOn m (Set.Iic xStar) := by
  let n : ℝ → ℝ := fun t ↦ m (-t)
  have hn_cont : ContinuousOn n (Set.Ici (-xStar)) :=
    hm_cont.comp continuous_neg.continuousOn fun t ht ↦ Set.mem_Iic.mpr (neg_le.mp ht)
  have hn_inj : (Set.Ici (-xStar)).InjOn n := fun x hx y hy hxy ↦
    neg_inj.mp (hm_inj (Set.mem_Iic.mpr (neg_le.mp hx)) (Set.mem_Iic.mpr (neg_le.mp hy)) hxy)
  rcases strictMonoOn_or_strictAntiOn_Ici_of_continuousOn_of_injOn hn_cont hn_inj with hmono | hanti
  · refine Or.inr fun x hx y hy hxy ↦ ?_
    simpa only [n, neg_neg] using
      hmono (Set.mem_Ici.mpr (neg_le_neg hy)) (Set.mem_Ici.mpr (neg_le_neg hx)) (neg_lt_neg hxy)
  · refine Or.inl fun x hx y hy hxy ↦ ?_
    simpa only [n, neg_neg] using
      hanti (Set.mem_Ici.mpr (neg_le_neg hy)) (Set.mem_Ici.mpr (neg_le_neg hx)) (neg_lt_neg hxy)

private lemma injOn_Ici_of_sameSide_growth {m α : ℝ → ℝ} {xStar : ℝ}
    (hα_pos : ∀ r > 0, 0 < α r)
    (hgrowth : ∀ x₁ x₂ : ℝ, 0 ≤ (x₁ - xStar) * (x₂ - xStar) → α |x₂ - x₁| ≤ |m x₂ - m x₁|) :
    (Set.Ici xStar).InjOn m := by
  intro x₁ hx₁ x₂ hx₂ heq
  by_contra hne
  have hprod : 0 ≤ (x₁ - xStar) * (x₂ - xStar) :=
    mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hx₂)
  have hpos : 0 < α |x₂ - x₁| := hα_pos _ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  have hle := hgrowth x₁ x₂ hprod
  rw [heq, sub_self, abs_zero] at hle
  exact not_lt_of_ge hle hpos

private lemma injOn_Iic_of_sameSide_growth {m α : ℝ → ℝ} {xStar : ℝ}
    (hα_pos : ∀ r > 0, 0 < α r)
    (hgrowth : ∀ x₁ x₂ : ℝ, 0 ≤ (x₁ - xStar) * (x₂ - xStar) → α |x₂ - x₁| ≤ |m x₂ - m x₁|) :
    (Set.Iic xStar).InjOn m := by
  intro x₁ hx₁ x₂ hx₂ heq
  by_contra hne
  have hprod : 0 ≤ (x₁ - xStar) * (x₂ - xStar) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx₁) (sub_nonpos.mpr hx₂)
  have hpos : 0 < α |x₂ - x₁| := hα_pos _ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  have hle := hgrowth x₁ x₂ hprod
  rw [heq, sub_self, abs_zero] at hle
  exact not_lt_of_ge hle hpos

/-- **Radial sector growth criterion (global lower bound version)**: if `m : ℝ → ℝ` is continuous
and globally bounded below, `α r > 0` for `r > 0` with `α r → +∞` as `r → +∞`, and `m` satisfies
the same-side growth lower bound `α |x₂ - x₁| ≤ |m x₂ - m x₁|` whenever
`0 ≤ (x₁ - xStar) * (x₂ - xStar)`, then `m` is automatically strictly increasing on `[xStar, +∞)`
and strictly decreasing on `(-∞, xStar]`. -/
theorem strictMonoOn_Ici_and_strictAntiOn_Iic_of_sameSide_growth {m α : ℝ → ℝ} {xStar : ℝ}
    (hm_cont : Continuous m) (hα_pos : ∀ r > 0, 0 < α r)
    (hα_top : Tendsto α atTop atTop)
    (hgrowth : ∀ x₁ x₂ : ℝ, 0 ≤ (x₁ - xStar) * (x₂ - xStar) → α |x₂ - x₁| ≤ |m x₂ - m x₁|)
    (hbdd : BddBelow (Set.range m)) :
    StrictMonoOn m (Set.Ici xStar) ∧ StrictAntiOn m (Set.Iic xStar) := by
  obtain ⟨B, hB⟩ := hbdd
  have hB_le : ∀ x : ℝ, B ≤ m x := fun x ↦ hB ⟨x, rfl⟩
  have h_right : ∀ {g : ℝ → ℝ} {yStar : ℝ},
      Continuous g →
      (∀ u₁ u₂ : ℝ, 0 ≤ (u₁ - yStar) * (u₂ - yStar) → α |u₂ - u₁| ≤ |g u₂ - g u₁|) →
      (∀ u : ℝ, B ≤ g u) →
      StrictMonoOn g (Set.Ici yStar) := by
    intro g yStar hg_cont hg_growth hg_bdd
    have hg_inj := injOn_Ici_of_sameSide_growth hα_pos hg_growth
    rcases strictMonoOn_or_strictAntiOn_Ici_of_continuousOn_of_injOn hg_cont.continuousOn hg_inj
      with hmono | hanti
    · exact hmono
    · exfalso
      obtain ⟨R, hR⟩ := eventually_atTop.mp (tendsto_atTop.mp hα_top (g yStar - B + 1))
      let r : ℝ := max R 1
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      have hα_large : g yStar - B + 1 ≤ α r := hR r (le_max_left R 1)
      have hmem_self : yStar ∈ Set.Ici yStar := le_rfl
      have hmem_r : yStar + r ∈ Set.Ici yStar := by change yStar ≤ yStar + r; linarith
      have hlt : g (yStar + r) < g yStar := hanti hmem_self hmem_r (by linarith)
      have hprod : 0 ≤ (yStar - yStar) * ((yStar + r) - yStar) := by simp
      have hgr := hg_growth yStar (yStar + r) hprod
      rw [show (yStar + r) - yStar = r by ring, abs_of_pos hr_pos,
        abs_of_neg (sub_neg.mpr hlt)] at hgr
      linarith [hg_bdd (yStar + r)]
  refine ⟨h_right hm_cont hgrowth hB_le, ?_⟩
  have hn_mono : StrictMonoOn (fun t : ℝ ↦ m (-t)) (Set.Ici (-xStar)) := by
    refine h_right (hm_cont.comp continuous_neg) (fun u₁ u₂ hu ↦ ?_) (fun u ↦ hB_le (-u))
    have hu' : 0 ≤ (-u₁ - xStar) * (-u₂ - xStar) := by
      have heq : (-u₁ - xStar) * (-u₂ - xStar) = (u₁ - -xStar) * (u₂ - -xStar) := by ring
      rwa [heq]
    have hgr := hgrowth (-u₁) (-u₂) hu'
    rwa [show -u₂ - -u₁ = -(u₂ - u₁) by ring, abs_neg] at hgr
  intro x hx y hy hxy
  simpa only [neg_neg] using
    hn_mono (Set.mem_Ici.mpr (neg_le_neg hy)) (Set.mem_Ici.mpr (neg_le_neg hx)) (neg_lt_neg hxy)

/-- **Radial sector growth criterion (local minimum version)**: if `m : ℝ → ℝ` is continuous,
attains a local minimum at `xStar`, `α r > 0` for `r > 0`, and `m` satisfies the same-side growth
bound `α |x₂ - x₁| ≤ |m x₂ - m x₁|`, then `m` is strictly increasing on `[xStar, +∞)` and strictly
decreasing on `(-∞, xStar]`. -/
theorem strictMonoOn_Ici_and_strictAntiOn_Iic_of_sameSide_growth_of_isLocalMin {m α : ℝ → ℝ}
    {xStar : ℝ} (hm_cont : Continuous m) (hα_pos : ∀ r > 0, 0 < α r)
    (hgrowth : ∀ x₁ x₂ : ℝ, 0 ≤ (x₁ - xStar) * (x₂ - xStar) → α |x₂ - x₁| ≤ |m x₂ - m x₁|)
    (hloc : IsLocalMin m xStar) :
    StrictMonoOn m (Set.Ici xStar) ∧ StrictAntiOn m (Set.Iic xStar) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  have hIci_inj := injOn_Ici_of_sameSide_growth hα_pos hgrowth
  have hIic_inj := injOn_Iic_of_sameSide_growth hα_pos hgrowth
  refine ⟨?_, ?_⟩
  · rcases strictMonoOn_or_strictAntiOn_Ici_of_continuousOn_of_injOn hm_cont.continuousOn hIci_inj
      with hmono | hanti
    · exact hmono
    · exfalso
      have hmem : dist (xStar + δ / 2) xStar < δ := by
        rw [Real.dist_eq, show xStar + δ / 2 - xStar = δ / 2 by ring, abs_of_pos (half_pos hδ)]
        linarith
      have hmem_self : xStar ∈ Set.Ici xStar := le_rfl
      have hmem_Ici : xStar + δ / 2 ∈ Set.Ici xStar := by change xStar ≤ xStar + δ / 2; linarith
      have hle : m xStar ≤ m (xStar + δ / 2) := hball hmem
      have hlt : m (xStar + δ / 2) < m xStar := hanti hmem_self hmem_Ici (by linarith)
      exact lt_irrefl _ (lt_of_le_of_lt hle hlt)
  · rcases strictMonoOn_or_strictAntiOn_Iic_of_continuousOn_of_injOn hm_cont.continuousOn hIic_inj
      with hmono | hanti
    · exfalso
      have hmem : dist (xStar - δ / 2) xStar < δ := by
        rw [Real.dist_eq, show xStar - δ / 2 - xStar = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ)]
        linarith
      have hmem_self : xStar ∈ Set.Iic xStar := le_rfl
      have hmem_Iic : xStar - δ / 2 ∈ Set.Iic xStar := by change xStar - δ / 2 ≤ xStar; linarith
      have hle : m xStar ≤ m (xStar - δ / 2) := hball hmem
      have hlt : m (xStar - δ / 2) < m xStar := hmono hmem_Iic hmem_self (by linarith)
      exact lt_irrefl _ (lt_of_le_of_lt hle hlt)
    · exact hanti

/-- **Radial sector growth criterion (uniform approximation sandwich version)**: if `m` approximates
a function `h` globally minimized at `xStar` (`∀ x, |h x - m x| ≤ A` and `∀ x, h xStar ≤ h x`),
and satisfies continuous same-side growth with `α r → +∞`, then `m` is strictly increasing on
`[xStar, +∞)` and strictly decreasing on `(-∞, xStar]`. -/
theorem strictMonoOn_Ici_and_strictAntiOn_Iic_of_sameSide_growth_of_abs_sub_le {m h α : ℝ → ℝ}
    {xStar A : ℝ} (hm_cont : Continuous m) (hα_pos : ∀ r > 0, 0 < α r)
    (hα_top : Tendsto α atTop atTop)
    (hgrowth : ∀ x₁ x₂ : ℝ, 0 ≤ (x₁ - xStar) * (x₂ - xStar) → α |x₂ - x₁| ≤ |m x₂ - m x₁|)
    (hsandwich : ∀ x : ℝ, |h x - m x| ≤ A) (hmin : ∀ x : ℝ, h xStar ≤ h x) :
    StrictMonoOn m (Set.Ici xStar) ∧ StrictAntiOn m (Set.Iic xStar) :=
  strictMonoOn_Ici_and_strictAntiOn_Iic_of_sameSide_growth hm_cont hα_pos hα_top hgrowth
    ⟨h xStar - A, by
      rintro _ ⟨x, rfl⟩
      have h1 := (abs_le.mp (hsandwich x)).2
      linarith [hmin x]⟩

/-- Combining the radial sector growth criterion with 1D unimodality gives global strict
quasiconvexity together with strict global minimality at `xStar`. -/
theorem strictQuasiconvexOn_and_isMinOn_of_sameSide_growth {m α : ℝ → ℝ} {xStar : ℝ}
    (hm_cont : Continuous m) (hα_pos : ∀ r > 0, 0 < α r)
    (hα_top : Tendsto α atTop atTop)
    (hgrowth : ∀ x₁ x₂ : ℝ, 0 ≤ (x₁ - xStar) * (x₂ - xStar) → α |x₂ - x₁| ≤ |m x₂ - m x₁|)
    (hbdd : BddBelow (Set.range m)) :
    StrictQuasiconvexOn ℝ Set.univ m ∧
      IsMinOn m Set.univ xStar ∧ ∀ x : ℝ, x ≠ xStar → m xStar < m x := by
  have hmono_anti :=
    strictMonoOn_Ici_and_strictAntiOn_Iic_of_sameSide_growth hm_cont hα_pos hα_top hgrowth hbdd
  have h1 := strictAntiOn_Iic_and_strictMonoOn_Ici_iff_strictQuasiconvexOn_isMinOn.mp
    ⟨hmono_anti.2, hmono_anti.1⟩
  have h2 := strictAntiOn_Iic_and_strictMonoOn_Ici_iff_strictQuasiconvexOn_lt.mp
    ⟨hmono_anti.2, hmono_anti.1⟩
  exact ⟨h1.1, h1.2, h2.2⟩

/-- Signed increment lower bound on `[xStar, +∞)` from strict monotonicity and same-side growth. -/
theorem le_sub_of_strictMonoOn_Ici_of_sameSide_growth {m α : ℝ → ℝ} {xStar x₁ x₂ : ℝ}
    (hmono : StrictMonoOn m (Set.Ici xStar))
    (hgrowth : ∀ u v : ℝ, 0 ≤ (u - xStar) * (v - xStar) → α |v - u| ≤ |m v - m u|)
    (hx₁ : xStar ≤ x₁) (hx₁₂ : x₁ ≤ x₂) :
    α (x₂ - x₁) ≤ m x₂ - m x₁ := by
  have hprod : 0 ≤ (x₁ - xStar) * (x₂ - xStar) :=
    mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr (hx₁.trans hx₁₂))
  have hgr := hgrowth x₁ x₂ hprod
  rw [abs_of_nonneg (sub_nonneg.mpr hx₁₂),
    abs_of_nonneg (sub_nonneg.mpr (hmono.monotoneOn hx₁ (hx₁.trans hx₁₂) hx₁₂))] at hgr
  exact hgr

/-- Signed increment lower bound on `(-∞, xStar]` from strict antitoneness and same-side growth. -/
theorem le_sub_of_strictAntiOn_Iic_of_sameSide_growth {m α : ℝ → ℝ} {xStar x₁ x₂ : ℝ}
    (hanti : StrictAntiOn m (Set.Iic xStar))
    (hgrowth : ∀ u v : ℝ, 0 ≤ (u - xStar) * (v - xStar) → α |v - u| ≤ |m v - m u|)
    (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ xStar) :
    α (x₂ - x₁) ≤ m x₁ - m x₂ := by
  have hprod : 0 ≤ (x₁ - xStar) * (x₂ - xStar) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx₁₂.trans hx₂)) (sub_nonpos.mpr hx₂)
  have hgr := hgrowth x₁ x₂ hprod
  rw [abs_of_nonneg (sub_nonneg.mpr hx₁₂),
    abs_of_nonpos (sub_nonpos.mpr (hanti.antitoneOn (hx₁₂.trans hx₂) hx₂ hx₁₂)),
    neg_sub] at hgr
  exact hgr

/-- One-shot signed difference bounds on `[xStar, +∞)` and `(-∞, xStar]` under the global radial
sector growth hypotheses. -/
theorem le_sub_Ici_and_Iic_of_sameSide_growth {m α : ℝ → ℝ} {xStar : ℝ}
    (hm_cont : Continuous m) (hα_pos : ∀ r > 0, 0 < α r)
    (hα_top : Tendsto α atTop atTop)
    (hgrowth : ∀ x₁ x₂ : ℝ, 0 ≤ (x₁ - xStar) * (x₂ - xStar) → α |x₂ - x₁| ≤ |m x₂ - m x₁|)
    (hbdd : BddBelow (Set.range m)) :
    (∀ ⦃x₁ x₂ : ℝ⦄, xStar ≤ x₁ → x₁ ≤ x₂ → α (x₂ - x₁) ≤ m x₂ - m x₁) ∧
      (∀ ⦃x₁ x₂ : ℝ⦄, x₁ ≤ x₂ → x₂ ≤ xStar → α (x₂ - x₁) ≤ m x₁ - m x₂) := by
  obtain ⟨hmono, hanti⟩ :=
    strictMonoOn_Ici_and_strictAntiOn_Iic_of_sameSide_growth hm_cont hα_pos hα_top hgrowth hbdd
  exact ⟨fun _ _ hx₁ hx₁₂ ↦ le_sub_of_strictMonoOn_Ici_of_sameSide_growth hmono hgrowth hx₁ hx₁₂,
    fun _ _ hx₁₂ hx₂ ↦ le_sub_of_strictAntiOn_Iic_of_sameSide_growth hanti hgrowth hx₁₂ hx₂⟩

end RadialSectorGrowth

/-! ### 3. Concrete non-vacuity saddle-inflection witness -/

section Witnesses

/-- Smooth non-convex saddle-inflection polynomial `F(x) = x ^ 4 / 4 - 2 * x ^ 3 / 3 + x ^ 2 / 2`
with unique global minimizer at `0` and a stationary inflection point at `1`. -/
@[expose] noncomputable def saddleInflectionPotential (x : ℝ) : ℝ :=
  x ^ 4 / 4 - 2 * x ^ 3 / 3 + x ^ 2 / 2

/-- Definitional formula for `Convex.saddleInflectionPotential`. -/
lemma saddleInflectionPotential_def (x : ℝ) :
    saddleInflectionPotential x = x ^ 4 / 4 - 2 * x ^ 3 / 3 + x ^ 2 / 2 := by
  rfl

private lemma hasDerivAt_saddleInflectionPotential (x : ℝ) :
    HasDerivAt saddleInflectionPotential (x * (x - 1) ^ 2) x := by
  have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4) ((4 * x ^ (4 - 1)) / 4) x :=
    (hasDerivAt_pow 4 x).div_const 4
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3 / 3) ((2 * (3 * x ^ (3 - 1))) / 3) x :=
    ((hasDerivAt_pow 3 x).const_mul 2).div_const 3
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
    (hasDerivAt_pow 2 x).div_const 2
  have hsum : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4 - 2 * t ^ 3 / 3 + t ^ 2 / 2)
      ((4 * x ^ (4 - 1)) / 4 - (2 * (3 * x ^ (3 - 1))) / 3 + (2 * x ^ (2 - 1)) / 2) x :=
    (h4.sub h3).add h2
  refine hsum.congr_deriv ?_
  norm_num
  ring

/-- `Convex.saddleInflectionPotential` is `C^∞` on `ℝ`. -/
theorem contDiff_saddleInflectionPotential : ContDiff ℝ ⊤ saddleInflectionPotential := by
  change ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 4 / 4 - 2 * x ^ 3 / 3 + x ^ 2 / 2)
  exact (((contDiff_id.pow 4).div_const 4).sub
    ((contDiff_const.mul (contDiff_id.pow 3)).div_const 3)).add ((contDiff_id.pow 2).div_const 2)

private lemma strictAntiOn_Iic_saddleInflectionPotential :
    StrictAntiOn saddleInflectionPotential (Set.Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0)
    contDiff_saddleInflectionPotential.continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_saddleInflectionPotential x).deriv]
  exact mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero (by linarith [Set.mem_Iio.mp hx]))

private lemma strictMonoOn_Ici_saddleInflectionPotential :
    StrictMonoOn saddleInflectionPotential (Set.Ici 0) := by
  have hcont : ContinuousOn saddleInflectionPotential Set.univ :=
    contDiff_saddleInflectionPotential.continuous.continuousOn
  have h01 : StrictMonoOn saddleInflectionPotential (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hcont.mono (Set.subset_univ _))
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_saddleInflectionPotential x).deriv]
    exact mul_pos hx.1 (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne))
  have h1 : StrictMonoOn saddleInflectionPotential (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) (hcont.mono (Set.subset_univ _))
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hasDerivAt_saddleInflectionPotential x).deriv]
    exact mul_pos (zero_lt_one.trans hx)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'))
  intro x hx y hy hxy
  rcases le_or_gt y 1 with hy1 | hy1
  · exact h01 ⟨hx, hy1.trans' hxy.le⟩ ⟨hy, hy1⟩ hxy
  · rcases le_or_gt 1 x with hx1 | hx1
    · exact h1 hx1 hy1.le hxy
    · exact (h01 ⟨hx, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1).trans (h1 le_rfl hy1.le hy1)

/-- `Convex.saddleInflectionPotential` is strictly quasiconvex on `ℝ`. -/
theorem strictQuasiconvexOn_saddleInflectionPotential :
    StrictQuasiconvexOn ℝ Set.univ saddleInflectionPotential :=
  (strictAntiOn_Iic_and_strictMonoOn_Ici_iff_strictQuasiconvexOn_isMinOn.mp
    ⟨strictAntiOn_Iic_saddleInflectionPotential, strictMonoOn_Ici_saddleInflectionPotential⟩).1

/-- `0` is the unique global minimizer of `Convex.saddleInflectionPotential` on `ℝ`. -/
theorem unique_isMinOn_saddleInflectionPotential :
    IsMinOn saddleInflectionPotential Set.univ 0 ∧
      ∀ x : ℝ, IsMinOn saddleInflectionPotential Set.univ x → x = 0 := by
  have hmin0 : IsMinOn saddleInflectionPotential Set.univ 0 :=
    (strictAntiOn_Iic_and_strictMonoOn_Ici_iff_strictQuasiconvexOn_isMinOn.mp
      ⟨strictAntiOn_Iic_saddleInflectionPotential, strictMonoOn_Ici_saddleInflectionPotential⟩).2
  exact ⟨hmin0, fun x hx ↦ strictQuasiconvexOn_saddleInflectionPotential.eq_of_isMinOn
    (Set.mem_univ x) (Set.mem_univ 0) hx hmin0⟩

/-- `Convex.saddleInflectionPotential` has a stationary inflection point at `1`. -/
theorem deriv_saddleInflectionPotential_one : deriv saddleInflectionPotential 1 = 0 := by
  rw [(hasDerivAt_saddleInflectionPotential 1).deriv]
  norm_num

/-- `Convex.saddleInflectionPotential` fails to be convex on `ℝ`. -/
theorem not_convexOn_saddleInflectionPotential :
    ¬ ConvexOn ℝ Set.univ saddleInflectionPotential := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (1 / 3 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [saddleInflectionPotential_def] at hmid

/-- Bundled smooth non-convex saddle-inflection witness combining `ContDiff ℝ ⊤`,
`StrictQuasiconvexOn`, unique global minimizer at `0`, stationary inflection point at `1`, and
failure of global convexity. -/
theorem saddleInflectionPotential_witness :
    ContDiff ℝ ⊤ saddleInflectionPotential ∧
      StrictQuasiconvexOn ℝ Set.univ saddleInflectionPotential ∧
      IsMinOn saddleInflectionPotential Set.univ 0 ∧
      (∀ x : ℝ, IsMinOn saddleInflectionPotential Set.univ x → x = 0) ∧
      deriv saddleInflectionPotential 1 = 0 ∧
      ¬ ConvexOn ℝ Set.univ saddleInflectionPotential :=
  ⟨contDiff_saddleInflectionPotential, strictQuasiconvexOn_saddleInflectionPotential,
    unique_isMinOn_saddleInflectionPotential.1, unique_isMinOn_saddleInflectionPotential.2,
    deriv_saddleInflectionPotential_one, not_convexOn_saddleInflectionPotential⟩

end Witnesses

end Convex
