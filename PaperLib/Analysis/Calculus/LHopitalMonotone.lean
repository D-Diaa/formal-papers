/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# L'Hôpital's Monotonicity Rule and Quotient-Monotonicity Superadditivity

This module formalizes L'Hôpital's monotonicity rule (Pinelis, *J. Inequal. Pure Appl. Math.*
3(1), Art. 5, 2002) via Cauchy's mean value theorem, together with the quotient-monotonicity
criterion for superadditivity and subadditivity (Arpad–Neuman, *J. Inequal. Pure Appl. Math.*
6(3), Art. 87, 2005):

1. **L'Hôpital's monotonicity rule on open intervals $(a, b)$**:
   * Left-endpoint zero limit (`Tendsto f (𝓝[>] a) (𝓝 0)` and `Tendsto g (𝓝[>] a) (𝓝 0)`):
     `MonotoneOn.div_of_tendsto_nhdsGT_zero`, `StrictMonoOn.div_of_tendsto_nhdsGT_zero`,
     `AntitoneOn.div_of_tendsto_nhdsGT_zero`, `StrictAntiOn.div_of_tendsto_nhdsGT_zero`.
   * Right-endpoint zero limit (`Tendsto f (𝓝[<] b) (𝓝 0)` and `Tendsto g (𝓝[<] b) (𝓝 0)`):
     `MonotoneOn.div_of_tendsto_nhdsLT_zero`, `StrictMonoOn.div_of_tendsto_nhdsLT_zero`,
     `AntitoneOn.div_of_tendsto_nhdsLT_zero`, `StrictAntiOn.div_of_tendsto_nhdsLT_zero`.
2. **Half-line $(a, \infty)$ and endpoint-vanishing specializations**:
   * `MonotoneOn.div_Ioi_of_tendsto_nhdsGT_zero`, `StrictMonoOn.div_Ioi_of_tendsto_nhdsGT_zero`,
     `AntitoneOn.div_Ioi_of_tendsto_nhdsGT_zero`, `StrictAntiOn.div_Ioi_of_tendsto_nhdsGT_zero`.
   * `MonotoneOn.div_Ioi_of_zero`, `StrictMonoOn.div_Ioi_of_zero`,
     `AntitoneOn.div_Ioi_of_zero`, `StrictAntiOn.div_Ioi_of_zero`.
3. **Quotient-monotonicity superadditivity and subadditivity**:
   * On arbitrary subsets $s \subseteq (0, \infty)$: `MonotoneOn.superadditive_of_div_id`,
     `StrictMonoOn.strictSuperadditive_of_div_id`, `AntitoneOn.subadditive_of_div_id`,
     `StrictAntiOn.strictSubadditive_of_div_id`.
   * Specializations to $(0, \infty)$: `MonotoneOn.superadditive_Ioi_of_div_id`,
     `StrictMonoOn.strictSuperadditive_Ioi_of_div_id`, `AntitoneOn.subadditive_Ioi_of_div_id`,
     `StrictAntiOn.strictSubadditive_Ioi_of_div_id`.
4. **Non-vacuity and sharpness witnesses**:
   * Strict monotonicity of $(e^x - 1) / x$ on $(0, \infty)$
     (`strictMonoOn_exp_sub_one_div_Ioi_zero`) and strict superadditivity of $e^x - 1$
     (`strictSuperadditive_exp_sub_one_Ioi_zero`).
   * Strict antitonicity of $\sin x / x$ on $(0, \pi)$ (`strictAntiOn_sin_div_Ioo_zero_pi`) and
     strict subadditivity of $\sin x$ on $(0, \pi)$ (`strictSubadditive_sin_Ioo_zero_pi`).
   * Sharpness counterexample showing that the boundary vanishing hypothesis $f(a^+) = 0$ cannot
     be omitted (`not_monotoneOn_sq_add_one_div_Ioo`).
-/

@[expose] public section

open Filter Set Topology

/-! ### 1. L'Hôpital's Monotonicity Rule on Open Intervals -/

section LHopitalMonotoneIoo

/-- If $g$ is continuous on $(a, b)$, tends to $0$ as $x \to a^+$, and has a nonzero derivative on
$(a, b)$, then for any $a < x < y < b$ the increment $g(y) - g(x)$ and value $g(y)$ share the
same strict sign, so $(g(y) - g(x)) / g(y) > 0$. -/
private lemma div_sub_self_pos_of_tendsto_nhdsGT_zero {a b x y : ℝ} {g g' : ℝ → ℝ}
    (hab : a < b) (hgc : ContinuousOn g (Ioo a b))
    (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hgd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Ioo a b, g' t ≠ 0)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y) :
    0 < (g y - g x) / g y := by
  have hinj : InjOn g (Ioo a b) := by
    intro u hu v hv huv
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · obtain ⟨c, hc, hgc0⟩ := exists_hasDerivAt_eq_zero hlt
        (hgc.mono (Icc_subset_Ioo hu.1 hv.2)) huv
        (fun t ht ↦ hgd t (Ioo_subset_Ioo hu.1.le hv.2.le ht))
      exact absurd hgc0 (hg' c (Ioo_subset_Ioo hu.1.le hv.2.le hc))
    · rfl
    · obtain ⟨c, hc, hgc0⟩ := exists_hasDerivAt_eq_zero hgt
        (hgc.mono (Icc_subset_Ioo hv.1 hu.2)) huv.symm
        (fun t ht ↦ hgd t (Ioo_subset_Ioo hv.1.le hu.2.le ht))
      exact absurd hgc0 (hg' c (Ioo_subset_Ioo hv.1.le hu.2.le hc))
  rcases hgc.strictMonoOn_of_injOn_Ioo hab hinj with hmono | hanti
  · have hsub : 0 < g y - g x := sub_pos.mpr (hmono hx hy hxy)
    have hgy : 0 < g y := by
      set z : ℝ := (a + y) / 2 with hz_def
      have hza : a < z := by linarith [hy.1, hz_def]
      have hzy : z < y := by linarith [hy.1, hz_def]
      have hzmem : z ∈ Ioo a b := ⟨hza, hzy.trans hy.2⟩
      have hgz_nonneg : 0 ≤ g z := by
        refine le_of_tendsto hga ?_
        filter_upwards [Ioo_mem_nhdsGT hza] with w hw
        exact (hmono ⟨hw.1, hw.2.trans hzmem.2⟩ hzmem hw.2).le
      exact hgz_nonneg.trans_lt (hmono hzmem hy hzy)
    exact div_pos hsub hgy
  · have hsub : g y - g x < 0 := sub_neg.mpr (hanti hx hy hxy)
    have hgy : g y < 0 := by
      set z : ℝ := (a + y) / 2 with hz_def
      have hza : a < z := by linarith [hy.1, hz_def]
      have hzy : z < y := by linarith [hy.1, hz_def]
      have hzmem : z ∈ Ioo a b := ⟨hza, hzy.trans hy.2⟩
      have hgz_nonpos : g z ≤ 0 := by
        refine ge_of_tendsto hga ?_
        filter_upwards [Ioo_mem_nhdsGT hza] with w hw
        exact (hanti ⟨hw.1, hw.2.trans hzmem.2⟩ hzmem hw.2).le
      exact (hanti hzmem hy hzy).trans_le hgz_nonpos
    exact div_pos_of_neg_of_neg hsub hgy

/-- Algebraic decomposition expressing $f(y)/g(y) - f(x)/g(x)$ in terms of the increment ratio
$(f(y) - f(x)) / (g(y) - g(x))$. -/
private lemma div_sub_div_eq_ratio_mul {fx fy gx gy : ℝ}
    (hgx : gx ≠ 0) (hgy : gy ≠ 0) (hsub : gy - gx ≠ 0) :
    fy / gy - fx / gx = ((gy - gx) / gy) * ((fy - fx) / (gy - gx) - fx / gx) := by
  field_simp
  ring

/-- Limit comparison for Cauchy's mean-value ratio from the right at $a$: if $f(z) \to 0$ and
$g(z) \to 0$ as $z \to a^+$, $g(x) \ne 0$, and $(f(x) - f(z)) / (g(x) - g(z)) \le M$ for all
$z \in (a, x)$, then $f(x) / g(x) \le M$. -/
private lemma div_le_of_tendsto_nhdsGT_zero {a x M : ℝ} {f g : ℝ → ℝ}
    (hax : a < x) (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hgx : g x ≠ 0)
    (hbound : ∀ z ∈ Ioo a x, (f x - f z) / (g x - g z) ≤ M) :
    f x / g x ≤ M := by
  have htend : Tendsto (fun z ↦ (f x - f z) / (g x - g z)) (𝓝[>] a) (𝓝 (f x / g x)) := by
    have hnum : Tendsto (fun z ↦ f x - f z) (𝓝[>] a) (𝓝 (f x)) := by
      simpa using tendsto_const_nhds.sub hfa
    have hden : Tendsto (fun z ↦ g x - g z) (𝓝[>] a) (𝓝 (g x)) := by
      simpa using tendsto_const_nhds.sub hga
    exact hnum.div hden hgx
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hax] with z hz
  exact hbound z hz

/-- **L'Hôpital's monotonicity rule (non-strict increasing, left zero limit).**
If $f, g$ are continuous on $(a, b)$, differentiable on $(a, b)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to a^+} f(x) = \lim_{x \to a^+} g(x) = 0$, and $f' / g'$ is
monotone increasing on $(a, b)$, then $f / g$ is monotone increasing on $(a, b)$. -/
theorem MonotoneOn.div_of_tendsto_nhdsGT_zero {a b : ℝ} {f g f' g' : ℝ → ℝ}
    (hmono : MonotoneOn (fun x ↦ f' x / g' x) (Ioo a b))
    (hab : a < b) (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo a b))
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioo a b, g x ≠ 0) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) :
    MonotoneOn (fun x ↦ f x / g x) (Ioo a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hlt
      (hfc.mono (Icc_subset_Ioo hx.1 hy.2))
      (fun t ht ↦ hfd t (Ioo_subset_Ioo hx.1.le hy.2.le ht))
      g g' (hgc.mono (Icc_subset_Ioo hx.1 hy.2))
      (fun t ht ↦ hgd t (Ioo_subset_Ioo hx.1.le hy.2.le ht))
    have hc₂_mem : c₂ ∈ Ioo a b := Ioo_subset_Ioo hx.1.le hy.2.le hc₂
    have hpre_pos : 0 < (g y - g x) / g y :=
      div_sub_self_pos_of_tendsto_nhdsGT_zero hab hgc hga hgd hg' hx hy hlt
    have hsub_ne : g y - g x ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hpre_pos
      exact lt_irrefl 0 hpre_pos
    have hratio₂ : (f y - f x) / (g y - g x) = f' c₂ / g' c₂ := by
      rw [div_eq_div_iff hsub_ne (hg' c₂ hc₂_mem)]
      linarith [hc₂_eq]
    have hle₁ : f x / g x ≤ f' c₂ / g' c₂ := by
      refine div_le_of_tendsto_nhdsGT_zero hx.1 hfa hga (hg x hx) ?_
      intro z hz
      obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hz.2
        (hfc.mono (Icc_subset_Ioo hz.1 hx.2))
        (fun t ht ↦ hfd t (Ioo_subset_Ioo hz.1.le hx.2.le ht))
        g g' (hgc.mono (Icc_subset_Ioo hz.1 hx.2))
        (fun t ht ↦ hgd t (Ioo_subset_Ioo hz.1.le hx.2.le ht))
      have hc₁_mem : c₁ ∈ Ioo a b := Ioo_subset_Ioo hz.1.le hx.2.le hc₁
      have hsub₁_ne : g x - g z ≠ 0 := by
        have hp := div_sub_self_pos_of_tendsto_nhdsGT_zero hab hgc hga hgd hg'
          ⟨hz.1, hz.2.trans hx.2⟩ hx hz.2
        intro h0
        rw [h0, zero_div] at hp
        exact lt_irrefl 0 hp
      have hratio₁ : (f x - f z) / (g x - g z) = f' c₁ / g' c₁ := by
        rw [div_eq_div_iff hsub₁_ne (hg' c₁ hc₁_mem)]
        linarith [hc₁_eq]
      rw [hratio₁]
      exact hmono hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1).le
    have hdiff_nonneg : 0 ≤ f y / g y - f x / g x := by
      rw [div_sub_div_eq_ratio_mul (hg x hx) (hg y hy) hsub_ne, hratio₂]
      exact mul_nonneg hpre_pos.le (sub_nonneg.mpr hle₁)
    linarith

/-- **L'Hôpital's monotonicity rule (strictly increasing, left zero limit).**
If $f, g$ are continuous on $(a, b)$, differentiable on $(a, b)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to a^+} f(x) = \lim_{x \to a^+} g(x) = 0$, and $f' / g'$ is
strictly increasing on $(a, b)$, then $f / g$ is strictly increasing on $(a, b)$. -/
theorem StrictMonoOn.div_of_tendsto_nhdsGT_zero {a b : ℝ} {f g f' g' : ℝ → ℝ}
    (hmono : StrictMonoOn (fun x ↦ f' x / g' x) (Ioo a b))
    (hab : a < b) (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo a b))
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioo a b, g x ≠ 0) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) :
    StrictMonoOn (fun x ↦ f x / g x) (Ioo a b) := by
  intro x hx y hy hxy
  obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hxy
    (hfc.mono (Icc_subset_Ioo hx.1 hy.2))
    (fun t ht ↦ hfd t (Ioo_subset_Ioo hx.1.le hy.2.le ht))
    g g' (hgc.mono (Icc_subset_Ioo hx.1 hy.2))
    (fun t ht ↦ hgd t (Ioo_subset_Ioo hx.1.le hy.2.le ht))
  have hc₂_mem : c₂ ∈ Ioo a b := Ioo_subset_Ioo hx.1.le hy.2.le hc₂
  have hpre_pos : 0 < (g y - g x) / g y :=
    div_sub_self_pos_of_tendsto_nhdsGT_zero hab hgc hga hgd hg' hx hy hxy
  have hsub_ne : g y - g x ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hpre_pos
    exact lt_irrefl 0 hpre_pos
  have hratio₂ : (f y - f x) / (g y - g x) = f' c₂ / g' c₂ := by
    rw [div_eq_div_iff hsub_ne (hg' c₂ hc₂_mem)]
    linarith [hc₂_eq]
  set m : ℝ := (x + c₂) / 2 with hm_def
  have hxm : x < m := by linarith [hc₂.1, hm_def]
  have hmc₂ : m < c₂ := by linarith [hc₂.1, hm_def]
  have hm_mem : m ∈ Ioo a b := ⟨hx.1.trans hxm, hmc₂.trans hc₂_mem.2⟩
  have hle_m : f x / g x ≤ f' m / g' m := by
    refine div_le_of_tendsto_nhdsGT_zero hx.1 hfa hga (hg x hx) ?_
    intro z hz
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hz.2
      (hfc.mono (Icc_subset_Ioo hz.1 hx.2))
      (fun t ht ↦ hfd t (Ioo_subset_Ioo hz.1.le hx.2.le ht))
      g g' (hgc.mono (Icc_subset_Ioo hz.1 hx.2))
      (fun t ht ↦ hgd t (Ioo_subset_Ioo hz.1.le hx.2.le ht))
    have hc₁_mem : c₁ ∈ Ioo a b := Ioo_subset_Ioo hz.1.le hx.2.le hc₁
    have hsub₁_ne : g x - g z ≠ 0 := by
      have hp := div_sub_self_pos_of_tendsto_nhdsGT_zero hab hgc hga hgd hg'
        ⟨hz.1, hz.2.trans hx.2⟩ hx hz.2
      intro h0
      rw [h0, zero_div] at hp
      exact lt_irrefl 0 hp
    have hratio₁ : (f x - f z) / (g x - g z) = f' c₁ / g' c₁ := by
      rw [div_eq_div_iff hsub₁_ne (hg' c₁ hc₁_mem)]
      linarith [hc₁_eq]
    rw [hratio₁]
    exact (hmono hc₁_mem hm_mem (hc₁.2.trans hxm)).le
  have hlt₂ : f x / g x < f' c₂ / g' c₂ := hle_m.trans_lt (hmono hm_mem hc₂_mem hmc₂)
  have hdiff_pos : 0 < f y / g y - f x / g x := by
    rw [div_sub_div_eq_ratio_mul (hg x hx) (hg y hy) hsub_ne, hratio₂]
    exact mul_pos hpre_pos (sub_pos.mpr hlt₂)
  linarith

/-- **L'Hôpital's monotonicity rule (non-strict decreasing, left zero limit).**
If $f, g$ are continuous on $(a, b)$, differentiable on $(a, b)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to a^+} f(x) = \lim_{x \to a^+} g(x) = 0$, and $f' / g'$ is
monotone decreasing on $(a, b)$, then $f / g$ is monotone decreasing on $(a, b)$. -/
theorem AntitoneOn.div_of_tendsto_nhdsGT_zero {a b : ℝ} {f g f' g' : ℝ → ℝ}
    (hanti : AntitoneOn (fun x ↦ f' x / g' x) (Ioo a b))
    (hab : a < b) (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo a b))
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioo a b, g x ≠ 0) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) :
    AntitoneOn (fun x ↦ f x / g x) (Ioo a b) := by
  have hmono' : MonotoneOn (fun x ↦ (-f' x) / g' x) (Ioo a b) := by
    simpa [neg_div] using hanti.neg
  have hres : MonotoneOn (fun x ↦ (-f x) / g x) (Ioo a b) :=
    hmono'.div_of_tendsto_nhdsGT_zero hab hfc.neg hgc
      (by simpa using hfa.neg) hga (fun x hx ↦ (hfd x hx).neg) hgd hg hg'
  simpa [neg_div] using hres.neg

/-- **L'Hôpital's monotonicity rule (strictly decreasing, left zero limit).**
If $f, g$ are continuous on $(a, b)$, differentiable on $(a, b)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to a^+} f(x) = \lim_{x \to a^+} g(x) = 0$, and $f' / g'$ is
strictly decreasing on $(a, b)$, then $f / g$ is strictly decreasing on $(a, b)$. -/
theorem StrictAntiOn.div_of_tendsto_nhdsGT_zero {a b : ℝ} {f g f' g' : ℝ → ℝ}
    (hanti : StrictAntiOn (fun x ↦ f' x / g' x) (Ioo a b))
    (hab : a < b) (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo a b))
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioo a b, g x ≠ 0) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) :
    StrictAntiOn (fun x ↦ f x / g x) (Ioo a b) := by
  have hmono' : StrictMonoOn (fun x ↦ (-f' x) / g' x) (Ioo a b) := by
    simpa [neg_div] using hanti.neg
  have hres : StrictMonoOn (fun x ↦ (-f x) / g x) (Ioo a b) :=
    hmono'.div_of_tendsto_nhdsGT_zero hab hfc.neg hgc
      (by simpa using hfa.neg) hga (fun x hx ↦ (hfd x hx).neg) hgd hg hg'
  simpa [neg_div] using hres.neg

private lemma reflected_nhdsGT_hypotheses {a b : ℝ} {f g f' g' : ℝ → ℝ}
    (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo a b))
    (hfb : Tendsto f (𝓝[<] b) (𝓝 0)) (hgb : Tendsto g (𝓝[<] b) (𝓝 0))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioo a b, g x ≠ 0) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) :
    ContinuousOn (f ∘ Neg.neg) (Ioo (-b) (-a)) ∧
      ContinuousOn (g ∘ Neg.neg) (Ioo (-b) (-a)) ∧
      Tendsto (f ∘ Neg.neg) (𝓝[>] (-b)) (𝓝 0) ∧
      Tendsto (g ∘ Neg.neg) (𝓝[>] (-b)) (𝓝 0) ∧
      (∀ t ∈ Ioo (-b) (-a), HasDerivAt (f ∘ Neg.neg) (f' (-t) * -1) t) ∧
      (∀ t ∈ Ioo (-b) (-a), HasDerivAt (g ∘ Neg.neg) (g' (-t) * -1) t) ∧
      (∀ t ∈ Ioo (-b) (-a), (g ∘ Neg.neg) t ≠ 0) ∧
      (∀ t ∈ Ioo (-b) (-a), g' (-t) * -1 ≠ 0) := by
  have hmap : MapsTo Neg.neg (Ioo (-b) (-a)) (Ioo a b) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨hfc.comp continuous_neg.continuousOn hmap,
    hgc.comp continuous_neg.continuousOn hmap,
    hfb.comp tendsto_neg_nhdsGT_neg,
    hgb.comp tendsto_neg_nhdsGT_neg,
    fun t ht ↦ (hfd (-t) (hmap ht)).comp t (hasDerivAt_neg t),
    fun t ht ↦ (hgd (-t) (hmap ht)).comp t (hasDerivAt_neg t),
    fun t ht ↦ hg (-t) (hmap ht),
    fun t ht ↦ by simp [hg' (-t) (hmap ht)]⟩

/-- **L'Hôpital's monotonicity rule (non-strict increasing, right zero limit).**
If $f, g$ are continuous on $(a, b)$, differentiable on $(a, b)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to b^-} f(x) = \lim_{x \to b^-} g(x) = 0$, and $f' / g'$ is
monotone increasing on $(a, b)$, then $f / g$ is monotone increasing on $(a, b)$. -/
theorem MonotoneOn.div_of_tendsto_nhdsLT_zero {a b : ℝ} {f g f' g' : ℝ → ℝ}
    (hmono : MonotoneOn (fun x ↦ f' x / g' x) (Ioo a b))
    (hab : a < b) (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo a b))
    (hfb : Tendsto f (𝓝[<] b) (𝓝 0)) (hgb : Tendsto g (𝓝[<] b) (𝓝 0))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioo a b, g x ≠ 0) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) :
    MonotoneOn (fun x ↦ f x / g x) (Ioo a b) := by
  have hmap : MapsTo Neg.neg (Ioo (-b) (-a)) (Ioo a b) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hanti' : AntitoneOn (fun t ↦ (f' (-t) * -1) / (g' (-t) * -1)) (Ioo (-b) (-a)) := by
    intro u hu v hv huv
    simp only [mul_neg_one, neg_div_neg_eq]
    exact hmono (hmap hv) (hmap hu) (neg_le_neg huv)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    reflected_nhdsGT_hypotheses hfc hgc hfb hgb hfd hgd hg hg'
  have hres := hanti'.div_of_tendsto_nhdsGT_zero (neg_lt_neg hab) h1 h2 h3 h4 h5 h6 h7 h8
  intro x hx y hy hxy
  have h := hres ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_le_neg hxy)
  simpa [Function.comp] using h

/-- **L'Hôpital's monotonicity rule (strictly increasing, right zero limit).**
If $f, g$ are continuous on $(a, b)$, differentiable on $(a, b)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to b^-} f(x) = \lim_{x \to b^-} g(x) = 0$, and $f' / g'$ is
strictly increasing on $(a, b)$, then $f / g$ is strictly increasing on $(a, b)$. -/
theorem StrictMonoOn.div_of_tendsto_nhdsLT_zero {a b : ℝ} {f g f' g' : ℝ → ℝ}
    (hmono : StrictMonoOn (fun x ↦ f' x / g' x) (Ioo a b))
    (hab : a < b) (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo a b))
    (hfb : Tendsto f (𝓝[<] b) (𝓝 0)) (hgb : Tendsto g (𝓝[<] b) (𝓝 0))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioo a b, g x ≠ 0) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) :
    StrictMonoOn (fun x ↦ f x / g x) (Ioo a b) := by
  have hmap : MapsTo Neg.neg (Ioo (-b) (-a)) (Ioo a b) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hanti' : StrictAntiOn (fun t ↦ (f' (-t) * -1) / (g' (-t) * -1)) (Ioo (-b) (-a)) := by
    intro u hu v hv huv
    simp only [mul_neg_one, neg_div_neg_eq]
    exact hmono (hmap hv) (hmap hu) (neg_lt_neg huv)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    reflected_nhdsGT_hypotheses hfc hgc hfb hgb hfd hgd hg hg'
  have hres := hanti'.div_of_tendsto_nhdsGT_zero (neg_lt_neg hab) h1 h2 h3 h4 h5 h6 h7 h8
  intro x hx y hy hxy
  have h := hres ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)
  simpa [Function.comp] using h

/-- **L'Hôpital's monotonicity rule (non-strict decreasing, right zero limit).**
If $f, g$ are continuous on $(a, b)$, differentiable on $(a, b)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to b^-} f(x) = \lim_{x \to b^-} g(x) = 0$, and $f' / g'$ is
monotone decreasing on $(a, b)$, then $f / g$ is monotone decreasing on $(a, b)$. -/
theorem AntitoneOn.div_of_tendsto_nhdsLT_zero {a b : ℝ} {f g f' g' : ℝ → ℝ}
    (hanti : AntitoneOn (fun x ↦ f' x / g' x) (Ioo a b))
    (hab : a < b) (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo a b))
    (hfb : Tendsto f (𝓝[<] b) (𝓝 0)) (hgb : Tendsto g (𝓝[<] b) (𝓝 0))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioo a b, g x ≠ 0) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) :
    AntitoneOn (fun x ↦ f x / g x) (Ioo a b) := by
  have hmono' : MonotoneOn (fun x ↦ (-f' x) / g' x) (Ioo a b) := by
    simpa [neg_div] using hanti.neg
  have hres : MonotoneOn (fun x ↦ (-f x) / g x) (Ioo a b) :=
    hmono'.div_of_tendsto_nhdsLT_zero hab hfc.neg hgc
      (by simpa using hfb.neg) hgb (fun x hx ↦ (hfd x hx).neg) hgd hg hg'
  simpa [neg_div] using hres.neg

/-- **L'Hôpital's monotonicity rule (strictly decreasing, right zero limit).**
If $f, g$ are continuous on $(a, b)$, differentiable on $(a, b)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to b^-} f(x) = \lim_{x \to b^-} g(x) = 0$, and $f' / g'$ is
strictly decreasing on $(a, b)$, then $f / g$ is strictly decreasing on $(a, b)$. -/
theorem StrictAntiOn.div_of_tendsto_nhdsLT_zero {a b : ℝ} {f g f' g' : ℝ → ℝ}
    (hanti : StrictAntiOn (fun x ↦ f' x / g' x) (Ioo a b))
    (hab : a < b) (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo a b))
    (hfb : Tendsto f (𝓝[<] b) (𝓝 0)) (hgb : Tendsto g (𝓝[<] b) (𝓝 0))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioo a b, g x ≠ 0) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) :
    StrictAntiOn (fun x ↦ f x / g x) (Ioo a b) := by
  have hmono' : StrictMonoOn (fun x ↦ (-f' x) / g' x) (Ioo a b) := by
    simpa [neg_div] using hanti.neg
  have hres : StrictMonoOn (fun x ↦ (-f x) / g x) (Ioo a b) :=
    hmono'.div_of_tendsto_nhdsLT_zero hab hfc.neg hgc
      (by simpa using hfb.neg) hgb (fun x hx ↦ (hfd x hx).neg) hgd hg hg'
  simpa [neg_div] using hres.neg

end LHopitalMonotoneIoo

/-! ### 2. Half-Line `(a, ∞)` and Endpoint-Vanishing Specializations -/

section LHopitalMonotoneIoi

private lemma ioo_bounds_of_mem_Ioi {a x y : ℝ} (hx : a < x) (hy : a < y) :
    a < max x y + 1 ∧ x ∈ Ioo a (max x y + 1) ∧ y ∈ Ioo a (max x y + 1) :=
  ⟨by linarith [le_max_left x y], ⟨hx, by linarith [le_max_left x y]⟩,
    ⟨hy, by linarith [le_max_right x y]⟩⟩

/-- **L'Hôpital's monotonicity rule on `(a, ∞)` (non-strict increasing).**
If $f, g$ are continuous on $(a, \infty)$, differentiable on $(a, \infty)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to a^+} f(x) = \lim_{x \to a^+} g(x) = 0$, and $f' / g'$ is
monotone increasing on $(a, \infty)$, then $f / g$ is monotone increasing on $(a, \infty)$. -/
theorem MonotoneOn.div_Ioi_of_tendsto_nhdsGT_zero {a : ℝ} {f g f' g' : ℝ → ℝ}
    (hmono : MonotoneOn (fun x ↦ f' x / g' x) (Ioi a))
    (hfc : ContinuousOn f (Ioi a)) (hgc : ContinuousOn g (Ioi a))
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hfd : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioi a, g x ≠ 0) (hg' : ∀ x ∈ Ioi a, g' x ≠ 0) :
    MonotoneOn (fun x ↦ f x / g x) (Ioi a) := by
  intro x hx y hy hxy
  obtain ⟨hab, hx', hy'⟩ := ioo_bounds_of_mem_Ioi hx hy
  exact (hmono.mono Ioo_subset_Ioi_self).div_of_tendsto_nhdsGT_zero hab
    (hfc.mono Ioo_subset_Ioi_self) (hgc.mono Ioo_subset_Ioi_self) hfa hga
    (fun t ht ↦ hfd t ht.1) (fun t ht ↦ hgd t ht.1)
    (fun t ht ↦ hg t ht.1) (fun t ht ↦ hg' t ht.1) hx' hy' hxy

/-- **L'Hôpital's monotonicity rule on `(a, ∞)` (strictly increasing).**
If $f, g$ are continuous on $(a, \infty)$, differentiable on $(a, \infty)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to a^+} f(x) = \lim_{x \to a^+} g(x) = 0$, and $f' / g'$ is
strictly increasing on $(a, \infty)$, then $f / g$ is strictly increasing on $(a, \infty)$. -/
theorem StrictMonoOn.div_Ioi_of_tendsto_nhdsGT_zero {a : ℝ} {f g f' g' : ℝ → ℝ}
    (hmono : StrictMonoOn (fun x ↦ f' x / g' x) (Ioi a))
    (hfc : ContinuousOn f (Ioi a)) (hgc : ContinuousOn g (Ioi a))
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hfd : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioi a, g x ≠ 0) (hg' : ∀ x ∈ Ioi a, g' x ≠ 0) :
    StrictMonoOn (fun x ↦ f x / g x) (Ioi a) := by
  intro x hx y hy hxy
  obtain ⟨hab, hx', hy'⟩ := ioo_bounds_of_mem_Ioi hx hy
  exact (hmono.mono Ioo_subset_Ioi_self).div_of_tendsto_nhdsGT_zero hab
    (hfc.mono Ioo_subset_Ioi_self) (hgc.mono Ioo_subset_Ioi_self) hfa hga
    (fun t ht ↦ hfd t ht.1) (fun t ht ↦ hgd t ht.1)
    (fun t ht ↦ hg t ht.1) (fun t ht ↦ hg' t ht.1) hx' hy' hxy

/-- **L'Hôpital's monotonicity rule on `(a, ∞)` (non-strict decreasing).**
If $f, g$ are continuous on $(a, \infty)$, differentiable on $(a, \infty)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to a^+} f(x) = \lim_{x \to a^+} g(x) = 0$, and $f' / g'$ is
monotone decreasing on $(a, \infty)$, then $f / g$ is monotone decreasing on $(a, \infty)$. -/
theorem AntitoneOn.div_Ioi_of_tendsto_nhdsGT_zero {a : ℝ} {f g f' g' : ℝ → ℝ}
    (hanti : AntitoneOn (fun x ↦ f' x / g' x) (Ioi a))
    (hfc : ContinuousOn f (Ioi a)) (hgc : ContinuousOn g (Ioi a))
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hfd : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioi a, g x ≠ 0) (hg' : ∀ x ∈ Ioi a, g' x ≠ 0) :
    AntitoneOn (fun x ↦ f x / g x) (Ioi a) := by
  have hmono' : MonotoneOn (fun x ↦ (-f' x) / g' x) (Ioi a) := by
    simpa [neg_div] using hanti.neg
  have hres : MonotoneOn (fun x ↦ (-f x) / g x) (Ioi a) :=
    hmono'.div_Ioi_of_tendsto_nhdsGT_zero hfc.neg hgc
      (by simpa using hfa.neg) hga (fun x hx ↦ (hfd x hx).neg) hgd hg hg'
  simpa [neg_div] using hres.neg

/-- **L'Hôpital's monotonicity rule on `(a, ∞)` (strictly decreasing).**
If $f, g$ are continuous on $(a, \infty)$, differentiable on $(a, \infty)$ with $g(x) \ne 0$ and
$g'(x) \ne 0$, satisfy $\lim_{x \to a^+} f(x) = \lim_{x \to a^+} g(x) = 0$, and $f' / g'$ is
strictly decreasing on $(a, \infty)$, then $f / g$ is strictly decreasing on $(a, \infty)$. -/
theorem StrictAntiOn.div_Ioi_of_tendsto_nhdsGT_zero {a : ℝ} {f g f' g' : ℝ → ℝ}
    (hanti : StrictAntiOn (fun x ↦ f' x / g' x) (Ioi a))
    (hfc : ContinuousOn f (Ioi a)) (hgc : ContinuousOn g (Ioi a))
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hfd : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioi a, g x ≠ 0) (hg' : ∀ x ∈ Ioi a, g' x ≠ 0) :
    StrictAntiOn (fun x ↦ f x / g x) (Ioi a) := by
  have hmono' : StrictMonoOn (fun x ↦ (-f' x) / g' x) (Ioi a) := by
    simpa [neg_div] using hanti.neg
  have hres : StrictMonoOn (fun x ↦ (-f x) / g x) (Ioi a) :=
    hmono'.div_Ioi_of_tendsto_nhdsGT_zero hfc.neg hgc
      (by simpa using hfa.neg) hga (fun x hx ↦ (hfd x hx).neg) hgd hg hg'
  simpa [neg_div] using hres.neg

private lemma ioi_tendsto_nhdsGT_zero_hypotheses {a : ℝ} {f g f' g' : ℝ → ℝ}
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hfca : ContinuousWithinAt f (Ioi a) a) (hgca : ContinuousWithinAt g (Ioi a) a)
    (hfd : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x) :
    ContinuousOn f (Ioi a) ∧ ContinuousOn g (Ioi a) ∧
      Tendsto f (𝓝[>] a) (𝓝 0) ∧ Tendsto g (𝓝[>] a) (𝓝 0) :=
  ⟨fun x hx ↦ (hfd x hx).continuousAt.continuousWithinAt,
    fun x hx ↦ (hgd x hx).continuousAt.continuousWithinAt,
    by simpa [ContinuousWithinAt, hfa0] using hfca,
    by simpa [ContinuousWithinAt, hga0] using hgca⟩

/-- **L'Hôpital's monotonicity rule on `(a, ∞)` from endpoint vanishing (non-strict increasing).**
When $f(a) = g(a) = 0$ and $f, g$ are right-continuous at $a$ and differentiable on $(a, \infty)$
with $g(x) \ne 0$, $g'(x) \ne 0$, monotonicity of $f' / g'$ on $(a, \infty)$ implies
monotonicity of $f / g$ on $(a, \infty)$. -/
theorem MonotoneOn.div_Ioi_of_zero {a : ℝ} {f g f' g' : ℝ → ℝ}
    (hmono : MonotoneOn (fun x ↦ f' x / g' x) (Ioi a))
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hfca : ContinuousWithinAt f (Ioi a) a) (hgca : ContinuousWithinAt g (Ioi a) a)
    (hfd : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioi a, g x ≠ 0) (hg' : ∀ x ∈ Ioi a, g' x ≠ 0) :
    MonotoneOn (fun x ↦ f x / g x) (Ioi a) := by
  obtain ⟨hfc, hgc, hfa, hga⟩ := ioi_tendsto_nhdsGT_zero_hypotheses hfa0 hga0 hfca hgca hfd hgd
  exact hmono.div_Ioi_of_tendsto_nhdsGT_zero hfc hgc hfa hga hfd hgd hg hg'

/-- **L'Hôpital's monotonicity rule on `(a, ∞)` from endpoint vanishing (strictly increasing).**
When $f(a) = g(a) = 0$ and $f, g$ are right-continuous at $a$ and differentiable on $(a, \infty)$
with $g(x) \ne 0$, $g'(x) \ne 0$, strict monotonicity of $f' / g'$ on $(a, \infty)$ implies strict
monotonicity of $f / g$ on $(a, \infty)$. -/
theorem StrictMonoOn.div_Ioi_of_zero {a : ℝ} {f g f' g' : ℝ → ℝ}
    (hmono : StrictMonoOn (fun x ↦ f' x / g' x) (Ioi a))
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hfca : ContinuousWithinAt f (Ioi a) a) (hgca : ContinuousWithinAt g (Ioi a) a)
    (hfd : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioi a, g x ≠ 0) (hg' : ∀ x ∈ Ioi a, g' x ≠ 0) :
    StrictMonoOn (fun x ↦ f x / g x) (Ioi a) := by
  obtain ⟨hfc, hgc, hfa, hga⟩ := ioi_tendsto_nhdsGT_zero_hypotheses hfa0 hga0 hfca hgca hfd hgd
  exact hmono.div_Ioi_of_tendsto_nhdsGT_zero hfc hgc hfa hga hfd hgd hg hg'

/-- **L'Hôpital's monotonicity rule on `(a, ∞)` from endpoint vanishing (non-strict decreasing).**
When $f(a) = g(a) = 0$ and $f, g$ are right-continuous at $a$ and differentiable on $(a, \infty)$
with $g(x) \ne 0$, $g'(x) \ne 0$, antitonicity of $f' / g'$ on $(a, \infty)$ implies antitonicity
of $f / g$ on $(a, \infty)$. -/
theorem AntitoneOn.div_Ioi_of_zero {a : ℝ} {f g f' g' : ℝ → ℝ}
    (hanti : AntitoneOn (fun x ↦ f' x / g' x) (Ioi a))
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hfca : ContinuousWithinAt f (Ioi a) a) (hgca : ContinuousWithinAt g (Ioi a) a)
    (hfd : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioi a, g x ≠ 0) (hg' : ∀ x ∈ Ioi a, g' x ≠ 0) :
    AntitoneOn (fun x ↦ f x / g x) (Ioi a) := by
  obtain ⟨hfc, hgc, hfa, hga⟩ := ioi_tendsto_nhdsGT_zero_hypotheses hfa0 hga0 hfca hgca hfd hgd
  exact hanti.div_Ioi_of_tendsto_nhdsGT_zero hfc hgc hfa hga hfd hgd hg hg'

/-- **L'Hôpital's monotonicity rule on `(a, ∞)` from endpoint vanishing (strictly decreasing).**
When $f(a) = g(a) = 0$ and $f, g$ are right-continuous at $a$ and differentiable on $(a, \infty)$
with $g(x) \ne 0$, $g'(x) \ne 0$, strict antitonicity of $f' / g'$ on $(a, \infty)$ implies strict
antitonicity of $f / g$ on $(a, \infty)$. -/
theorem StrictAntiOn.div_Ioi_of_zero {a : ℝ} {f g f' g' : ℝ → ℝ}
    (hanti : StrictAntiOn (fun x ↦ f' x / g' x) (Ioi a))
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hfca : ContinuousWithinAt f (Ioi a) a) (hgca : ContinuousWithinAt g (Ioi a) a)
    (hfd : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x)
    (hg : ∀ x ∈ Ioi a, g x ≠ 0) (hg' : ∀ x ∈ Ioi a, g' x ≠ 0) :
    StrictAntiOn (fun x ↦ f x / g x) (Ioi a) := by
  obtain ⟨hfc, hgc, hfa, hga⟩ := ioi_tendsto_nhdsGT_zero_hypotheses hfa0 hga0 hfca hgca hfd hgd
  exact hanti.div_Ioi_of_tendsto_nhdsGT_zero hfc hgc hfa hga hfd hgd hg hg'

end LHopitalMonotoneIoi

/-! ### 3. Quotient-Monotonicity Superadditivity and Subadditivity -/

section QuotientMonotoneSubadditivity

/-- **Quotient-monotonicity superadditivity criterion.**
If $s \subseteq (0, \infty)$ and $x \mapsto f(x) / x$ is monotone increasing on $s$, then
$f(x) + f(y) \le f(x + y)$ for all $x, y \in s$ with $x + y \in s$. -/
theorem MonotoneOn.superadditive_of_div_id {f : ℝ → ℝ} {s : Set ℝ}
    (hmono : MonotoneOn (fun x ↦ f x / x) s) (hs : s ⊆ Ioi 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x + y ∈ s) :
    f x + f y ≤ f (x + y) := by
  have hx0 : 0 < x := hs hx
  have hy0 : 0 < y := hs hy
  have hxy0 : 0 < x + y := hs hxy
  have h1 : f x / x ≤ f (x + y) / (x + y) := hmono hx hxy (by linarith)
  have h2 : f y / y ≤ f (x + y) / (x + y) := hmono hy hxy (by linarith)
  have h1' : f x ≤ x * (f (x + y) / (x + y)) := by
    have := mul_le_mul_of_nonneg_left h1 hx0.le
    rwa [mul_div_cancel₀ _ hx0.ne'] at this
  have h2' : f y ≤ y * (f (x + y) / (x + y)) := by
    have := mul_le_mul_of_nonneg_left h2 hy0.le
    rwa [mul_div_cancel₀ _ hy0.ne'] at this
  calc
    f x + f y ≤ x * (f (x + y) / (x + y)) + y * (f (x + y) / (x + y)) := add_le_add h1' h2'
    _ = (x + y) * (f (x + y) / (x + y)) := by ring
    _ = f (x + y) := mul_div_cancel₀ _ hxy0.ne'

/-- **Quotient-monotonicity strict superadditivity criterion.**
If $s \subseteq (0, \infty)$ and $x \mapsto f(x) / x$ is strictly increasing on $s$, then
$f(x) + f(y) < f(x + y)$ for all $x, y \in s$ with $x + y \in s$. -/
theorem StrictMonoOn.strictSuperadditive_of_div_id {f : ℝ → ℝ} {s : Set ℝ}
    (hmono : StrictMonoOn (fun x ↦ f x / x) s) (hs : s ⊆ Ioi 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x + y ∈ s) :
    f x + f y < f (x + y) := by
  have hx0 : 0 < x := hs hx
  have hy0 : 0 < y := hs hy
  have hxy0 : 0 < x + y := hs hxy
  have h1 : f x / x < f (x + y) / (x + y) := hmono hx hxy (by linarith)
  have h2 : f y / y < f (x + y) / (x + y) := hmono hy hxy (by linarith)
  have h1' : f x < x * (f (x + y) / (x + y)) := by
    have := mul_lt_mul_of_pos_left h1 hx0
    rwa [mul_div_cancel₀ _ hx0.ne'] at this
  have h2' : f y < y * (f (x + y) / (x + y)) := by
    have := mul_lt_mul_of_pos_left h2 hy0
    rwa [mul_div_cancel₀ _ hy0.ne'] at this
  calc
    f x + f y < x * (f (x + y) / (x + y)) + y * (f (x + y) / (x + y)) := add_lt_add h1' h2'
    _ = (x + y) * (f (x + y) / (x + y)) := by ring
    _ = f (x + y) := mul_div_cancel₀ _ hxy0.ne'

/-- **Quotient-monotonicity subadditivity criterion.**
If $s \subseteq (0, \infty)$ and $x \mapsto f(x) / x$ is monotone decreasing on $s$, then
$f(x + y) \le f(x) + f(y)$ for all $x, y \in s$ with $x + y \in s$. -/
theorem AntitoneOn.subadditive_of_div_id {f : ℝ → ℝ} {s : Set ℝ}
    (hanti : AntitoneOn (fun x ↦ f x / x) s) (hs : s ⊆ Ioi 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x + y ∈ s) :
    f (x + y) ≤ f x + f y := by
  have hmono : MonotoneOn (fun x ↦ (-f x) / x) s := by
    simpa [neg_div] using hanti.neg
  have h := hmono.superadditive_of_div_id hs hx hy hxy
  linarith

/-- **Quotient-monotonicity strict subadditivity criterion.**
If $s \subseteq (0, \infty)$ and $x \mapsto f(x) / x$ is strictly decreasing on $s$, then
$f(x + y) < f(x) + f(y)$ for all $x, y \in s$ with $x + y \in s$. -/
theorem StrictAntiOn.strictSubadditive_of_div_id {f : ℝ → ℝ} {s : Set ℝ}
    (hanti : StrictAntiOn (fun x ↦ f x / x) s) (hs : s ⊆ Ioi 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x + y ∈ s) :
    f (x + y) < f x + f y := by
  have hmono : StrictMonoOn (fun x ↦ (-f x) / x) s := by
    simpa [neg_div] using hanti.neg
  have h := hmono.strictSuperadditive_of_div_id hs hx hy hxy
  linarith

/-- Specialization of `MonotoneOn.superadditive_of_div_id` to the positive half-line `(0, ∞)`. -/
theorem MonotoneOn.superadditive_Ioi_of_div_id {f : ℝ → ℝ}
    (hmono : MonotoneOn (fun x ↦ f x / x) (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f x + f y ≤ f (x + y) :=
  hmono.superadditive_of_div_id Subset.rfl hx hy (add_pos hx hy)

/-- Specialization of `StrictMonoOn.strictSuperadditive_of_div_id` to the positive half-line
`(0, ∞)`. -/
theorem StrictMonoOn.strictSuperadditive_Ioi_of_div_id {f : ℝ → ℝ}
    (hmono : StrictMonoOn (fun x ↦ f x / x) (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f x + f y < f (x + y) :=
  hmono.strictSuperadditive_of_div_id Subset.rfl hx hy (add_pos hx hy)

/-- Specialization of `AntitoneOn.subadditive_of_div_id` to the positive half-line `(0, ∞)`. -/
theorem AntitoneOn.subadditive_Ioi_of_div_id {f : ℝ → ℝ}
    (hanti : AntitoneOn (fun x ↦ f x / x) (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f (x + y) ≤ f x + f y :=
  hanti.subadditive_of_div_id Subset.rfl hx hy (add_pos hx hy)

/-- Specialization of `StrictAntiOn.strictSubadditive_of_div_id` to the positive half-line
`(0, ∞)`. -/
theorem StrictAntiOn.strictSubadditive_Ioi_of_div_id {f : ℝ → ℝ}
    (hanti : StrictAntiOn (fun x ↦ f x / x) (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f (x + y) < f x + f y :=
  hanti.strictSubadditive_of_div_id Subset.rfl hx hy (add_pos hx hy)

end QuotientMonotoneSubadditivity

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section LHopitalMonotoneWitnesses

/-- Non-vacuity witness: $x \mapsto (e^x - 1) / x$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_exp_sub_one_div_Ioi_zero :
    StrictMonoOn (fun x ↦ (Real.exp x - 1) / x) (Ioi 0) := by
  have hmono : StrictMonoOn (fun x ↦ Real.exp x / (1 : ℝ)) (Ioi 0) := by
    simpa [div_one] using Real.exp_strictMono.strictMonoOn (s := Ioi 0)
  exact hmono.div_Ioi_of_zero (by simp) rfl
    (Real.continuous_exp.sub continuous_const).continuousAt.continuousWithinAt
    continuous_id.continuousAt.continuousWithinAt
    (fun x _ ↦ (Real.hasDerivAt_exp x).sub_const 1)
    (fun x _ ↦ hasDerivAt_id x)
    (fun x hx ↦ (mem_Ioi.mp hx).ne')
    (fun _ _ ↦ one_ne_zero)

/-- Strict superadditivity of $x \mapsto e^x - 1$ on $(0, \infty)$ deduced from
`strictMonoOn_exp_sub_one_div_Ioi_zero`. -/
theorem strictSuperadditive_exp_sub_one_Ioi_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.exp x - 1) + (Real.exp y - 1) < Real.exp (x + y) - 1 :=
  strictMonoOn_exp_sub_one_div_Ioi_zero.strictSuperadditive_Ioi_of_div_id hx hy

/-- Non-vacuity witness: $x \mapsto \sin x / x$ is strictly decreasing on $(0, \pi)$. -/
theorem strictAntiOn_sin_div_Ioo_zero_pi :
    StrictAntiOn (fun x ↦ Real.sin x / x) (Ioo 0 Real.pi) := by
  have hanti : StrictAntiOn (fun x ↦ Real.cos x / (1 : ℝ)) (Ioo 0 Real.pi) := by
    simpa [div_one] using Real.strictAntiOn_cos.mono Ioo_subset_Icc_self
  have hsin0 : Tendsto Real.sin (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sin.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hid0 : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact hanti.div_of_tendsto_nhdsGT_zero Real.pi_pos
    Real.continuous_sin.continuousOn continuous_id.continuousOn hsin0 hid0
    (fun x _ ↦ Real.hasDerivAt_sin x)
    (fun x _ ↦ hasDerivAt_id x)
    (fun x hx ↦ hx.1.ne')
    (fun _ _ ↦ one_ne_zero)

/-- Strict subadditivity of $\sin$ on $(0, \pi)$ deduced from
`strictAntiOn_sin_div_Ioo_zero_pi`. -/
theorem strictSubadditive_sin_Ioo_zero_pi {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y < Real.pi) :
    Real.sin (x + y) < Real.sin x + Real.sin y :=
  strictAntiOn_sin_div_Ioo_zero_pi.strictSubadditive_of_div_id
    (fun _ ht ↦ ht.1) ⟨hx, by linarith⟩ ⟨hy, by linarith⟩ ⟨add_pos hx hy, hxy⟩

/-- Sharpness counterexample: the boundary vanishing condition $\lim_{x \to a^+} f(x) = 0$
cannot be omitted. For $f(x) = x^2 + 1$ and $g(x) = x$ on $(0, 1)$, $f'(x) / g'(x) = 2x$ is
strictly increasing and $\lim_{x \to 0^+} g(x) = 0$, yet $f(x) / g(x) = x + 1/x$ fails to be
monotone increasing since $f(1/4) / g(1/4) = 17/4 > 5/2 = f(1/2) / g(1/2)$. -/
theorem not_monotoneOn_sq_add_one_div_Ioo :
    ¬ MonotoneOn (fun x : ℝ ↦ (x ^ 2 + 1) / x) (Ioo 0 1) := by
  intro hmono
  have h := hmono (a := 1 / 4) (b := 1 / 2) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  norm_num at h

end LHopitalMonotoneWitnesses
