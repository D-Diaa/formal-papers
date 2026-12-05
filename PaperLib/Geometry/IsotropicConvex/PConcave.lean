module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.LogConcave

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Coordinate-Free Theory of $\alpha$-Concave Functions

Coordinate-free theory of $\alpha$-concave functions ($\alpha > 0$) on real vector spaces,
topological vector spaces, finite-dimensional normed spaces, and $[0, \infty)$, bridging directly
to `ConcaveOn` and `TauCeti.LogConcave`.

A function $f \colon E \to \mathbb{R}$ is *$\alpha$-concave on $s \subseteq E$*
(`Convex.IsAlphaConcaveOn α s f`) if $0 < \alpha$, $f \ge 0$ on $s$, and $x \mapsto f(x)^\alpha$
is concave on $s \cap \mathrm{supp}(f)$. Bundling $0 < \alpha$ avoids degenerate totalized values
at $\alpha \le 0$ and cleanly separates power-concavity from `TauCeti.LogConcave`. Global
$\alpha$-concavity (`Convex.IsAlphaConcave α f`) is $s = \mathrm{univ}$, and
`Convex.isAlphaConcave_indicator_iff` equates `IsAlphaConcave α (s.indicator f)` with
`IsAlphaConcaveOn α s f` unconditionally.

## Main declarations

- `Convex.IsAlphaConcaveOn`, `Convex.IsAlphaConcave`, `Convex.isAlphaConcaveOn_iff`,
  `Convex.isAlphaConcave_iff`, `Convex.isAlphaConcave_indicator_iff`,
  `Convex.isAlphaConcaveOn_of_concaveOn`, `Convex.isAlphaConcave_of_concaveOn_subset`.
- `Convex.IsAlphaConcaveOn.mono_alpha`, `Convex.IsAlphaConcave.logConcave`,
  `Convex.IsAlphaConcaveOn.logConcave_indicator`, `Convex.IsAlphaConcave.apply_le_zero_of_even`.
- `Convex.IsAlphaConcave.convex_tsupport`, `Convex.IsAlphaConcave.concaveOn_tsupport`,
  `Convex.IsAlphaConcave.interior_tsupport_eq_support`,
  `Convex.IsAlphaConcaveOn.continuousOn_interior_inter_support`.
- `Convex.IsAlphaConcaveOn.monotoneOn_Ici_of_forall_pos`,
  `Convex.IsAlphaConcaveOn.bddAbove_support_inter_Ici_of_integrableOn`,
  `Convex.IsAlphaConcaveOn.eq_zero_of_gt_sSup`, `Convex.IsAlphaConcaveOn.pos_of_mem_Ico_sSup`,
  `Convex.IsAlphaConcaveOn.concaveOn_Icc_sSup`, `Convex.IsAlphaConcaveOn.continuousOn_Ioo_sSup`,
  `Convex.IsAlphaConcaveOn.exists_bound_on_Ici_of_integrableOn`,
  `Convex.IsAlphaConcaveOn.integrableOn_Ioi_rpow_mul`.
- `Convex.isAlphaConcaveOn_rpow_inv`, `Convex.isAlphaConcaveOn_max_zero_rpow`,
  `Convex.isAlphaConcave_indicator_Icc_cone`, `Convex.isAlphaConcaveOn_Ici_max_sub_div`,
  `Convex.isAlphaConcave_indicator_gauge_cone`, `Convex.isAlphaConcave_max_sub_gauge_cone`.
- `Convex.isAlphaConcave_max_one_sub_abs_rpow`, `Convex.isAlphaConcave_indicator_Icc_zero_one`,
  `Convex.not_isAlphaConcave_sq`, `Convex.not_isAlphaConcave_exp_neg`,
  `Convex.logConcave_exp_neg_not_isAlphaConcave`, `Convex.not_isAlphaConcaveOn_zero_const_one`,
  `Convex.isAlphaConcave_half_not_one_sq_tent`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex

private lemma support_indicator_eq {α : Type*} (s : Set α) (f : α → ℝ) :
    Function.support (s.indicator f) = s ∩ Function.support f := by
  ext x; by_cases hx : x ∈ s <;> simp [hx]

section Core

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- A function `f : E → ℝ` is **$\alpha$-concave on `s`** if `0 < α`, `f ≥ 0` on `s`, and
`x ↦ (f x) ^ α` is concave on `s ∩ Function.support f`. -/
def IsAlphaConcaveOn (α : ℝ) (s : Set E) (f : E → ℝ) : Prop :=
  0 < α ∧ (∀ x ∈ s, 0 ≤ f x) ∧ ConcaveOn ℝ (s ∩ Function.support f) (fun x ↦ (f x) ^ α)

/-- A function `f : E → ℝ` is globally **$\alpha$-concave** if it is $\alpha$-concave on `univ`. -/
def IsAlphaConcave (α : ℝ) (f : E → ℝ) : Prop := IsAlphaConcaveOn α Set.univ f

lemma isAlphaConcaveOn_def {α : ℝ} {s : Set E} {f : E → ℝ} :
    IsAlphaConcaveOn α s f ↔
      0 < α ∧ (∀ x ∈ s, 0 ≤ f x) ∧ ConcaveOn ℝ (s ∩ Function.support f) (fun x ↦ (f x) ^ α) :=
  Iff.rfl

lemma isAlphaConcave_iff_isAlphaConcaveOn_univ {α : ℝ} {f : E → ℝ} :
    IsAlphaConcave α f ↔ IsAlphaConcaveOn α Set.univ f := Iff.rfl

lemma isAlphaConcave_def {α : ℝ} {f : E → ℝ} :
    IsAlphaConcave α f ↔
      0 < α ∧ (∀ x, 0 ≤ f x) ∧ ConcaveOn ℝ (Function.support f) (fun x ↦ (f x) ^ α) := by
  simp [IsAlphaConcave, IsAlphaConcaveOn]

/-- Pointwise characterization of `Convex.IsAlphaConcaveOn` on an arbitrary set `s`. -/
theorem isAlphaConcaveOn_iff {α : ℝ} {s : Set E} {f : E → ℝ} :
    IsAlphaConcaveOn α s f ↔
      0 < α ∧ (∀ x ∈ s, 0 ≤ f x) ∧ Convex ℝ (s ∩ Function.support f) ∧
        ∀ ⦃x⦄, x ∈ s → 0 < f x → ∀ ⦃y⦄, y ∈ s → 0 < f y →
          ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
            a * (f x) ^ α + b * (f y) ^ α ≤ (f (a • x + b • y)) ^ α := by
  refine ⟨fun ⟨hα, hnn, hc⟩ ↦ ⟨hα, hnn, hc.1, fun _ hx hfx _ hy hfy _ _ ha hb hab ↦ by
    simpa only [smul_eq_mul] using
      hc.2 ⟨hx, Function.mem_support.mpr hfx.ne'⟩ ⟨hy, Function.mem_support.mpr hfy.ne'⟩
        ha hb hab⟩, fun ⟨hα, hnn, hcv, hi⟩ ↦ ⟨hα, hnn, hcv, fun x hx y hy _ _ ha hb hab ↦ by
    simpa only [smul_eq_mul] using hi hx.1 (lt_of_le_of_ne (hnn x hx.1)
      (Ne.symm (Function.mem_support.mp hx.2))) hy.1 (lt_of_le_of_ne (hnn y hy.1)
      (Ne.symm (Function.mem_support.mp hy.2))) ha hb hab⟩⟩

/-- On a convex domain `s`, convexity of `s ∩ Function.support f` is automatic. -/
theorem isAlphaConcaveOn_iff_of_convex {α : ℝ} {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} :
    IsAlphaConcaveOn α s f ↔
      0 < α ∧ (∀ x ∈ s, 0 ≤ f x) ∧
        ∀ ⦃x⦄, x ∈ s → 0 < f x → ∀ ⦃y⦄, y ∈ s → 0 < f y →
          ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
            a * (f x) ^ α + b * (f y) ^ α ≤ (f (a • x + b • y)) ^ α := by
  rw [isAlphaConcaveOn_iff]
  refine ⟨fun ⟨hα, hnn, _, hi⟩ ↦ ⟨hα, hnn, hi⟩, fun ⟨hα, hnn, hi⟩ ↦ ⟨hα, hnn, ?_, hi⟩⟩
  intro x hx y hy a b ha hb hab
  have hfx := lt_of_le_of_ne (hnn x hx.1) (Ne.symm (Function.mem_support.mp hx.2))
  have hfy := lt_of_le_of_ne (hnn y hy.1) (Ne.symm (Function.mem_support.mp hy.2))
  have hsum : 0 < a * (f x) ^ α + b * (f y) ^ α := by
    rcases ha.eq_or_lt with rfl | hap
    · simpa [show b = 1 by linarith] using Real.rpow_pos_of_pos hfy α
    · exact add_pos_of_pos_of_nonneg (mul_pos hap (Real.rpow_pos_of_pos hfx α))
        (mul_nonneg hb (Real.rpow_nonneg hfy.le α))
  have hpos := hsum.trans_le (hi hx.1 hfx hy.1 hfy ha hb hab)
  refine ⟨hs hx.1 hy.1 ha hb hab, Function.mem_support.mpr fun h0 ↦ ?_⟩
  rw [h0, Real.zero_rpow hα.ne'] at hpos; exact lt_irrefl 0 hpos

/-- Pointwise characterization of global $\alpha$-concavity `Convex.IsAlphaConcave`. -/
theorem isAlphaConcave_iff {α : ℝ} {f : E → ℝ} :
    IsAlphaConcave α f ↔
      0 < α ∧ (∀ x, 0 ≤ f x) ∧
        ∀ ⦃x y : E⦄, 0 < f x → 0 < f y →
          ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
            a * (f x) ^ α + b * (f y) ^ α ≤ (f (a • x + b • y)) ^ α := by
  rw [isAlphaConcave_iff_isAlphaConcaveOn_univ, isAlphaConcaveOn_iff_of_convex convex_univ]
  simp only [mem_univ, forall_const]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h _ _ hx hy ↦ h hx hy, fun h _ hx _ hy ↦ h hx hy⟩

@[simp, grind =] lemma isAlphaConcaveOn_empty {α : ℝ} {f : E → ℝ} :
    IsAlphaConcaveOn α (∅ : Set E) f ↔ 0 < α :=
  ⟨fun h ↦ h.1, fun hα ↦ ⟨hα, fun _ hx ↦ hx.elim,
    by rw [empty_inter]; exact ⟨convex_empty, fun _ hx ↦ hx.elim⟩⟩⟩

@[simp, grind =] lemma isAlphaConcaveOn_zero {α : ℝ} {s : Set E} :
    IsAlphaConcaveOn α s (0 : E → ℝ) ↔ 0 < α :=
  ⟨fun h ↦ h.1, fun hα ↦ ⟨hα, fun _ _ ↦ le_rfl,
    by rw [Function.support_zero, inter_empty]; exact ⟨convex_empty, fun _ hx ↦ hx.elim⟩⟩⟩

@[simp, grind =] lemma isAlphaConcave_zero {α : ℝ} : IsAlphaConcave α (0 : E → ℝ) ↔ 0 < α :=
  isAlphaConcaveOn_zero

/-- No function is $\alpha$-concave on any set when $\alpha \le 0$. -/
theorem not_isAlphaConcaveOn_of_nonpos {α : ℝ} (hα : α ≤ 0) (s : Set E) (f : E → ℝ) :
    ¬ IsAlphaConcaveOn α s f := fun h ↦ not_lt_of_ge hα h.1

namespace IsAlphaConcaveOn
variable {α : ℝ} {s t : Set E} {f g : E → ℝ}

/-- The exponent $\alpha$ is strictly positive. -/
theorem alpha_pos (hf : IsAlphaConcaveOn α s f) : 0 < α := hf.1

/-- `f` is nonnegative on `s`. -/
theorem nonneg (hf : IsAlphaConcaveOn α s f) {x : E} (hx : x ∈ s) : 0 ≤ f x := hf.2.1 x hx

/-- `x ↦ (f x) ^ α` is concave on `s ∩ Function.support f`. -/
theorem concaveOn (hf : IsAlphaConcaveOn α s f) :
    ConcaveOn ℝ (s ∩ Function.support f) (fun x ↦ (f x) ^ α) := hf.2.2

/-- The active support `s ∩ Function.support f` is convex. -/
theorem convex_inter_support (hf : IsAlphaConcaveOn α s f) : Convex ℝ (s ∩ Function.support f) :=
  hf.2.2.1

/-- For `x ∈ s`, membership in `s ∩ Function.support f` is equivalent to `0 < f x`. -/
theorem mem_inter_support_iff (hf : IsAlphaConcaveOn α s f) {x : E} (hx : x ∈ s) :
    x ∈ s ∩ Function.support f ↔ 0 < f x :=
  ⟨fun h ↦ lt_of_le_of_ne (hf.nonneg hx) (Ne.symm (Function.mem_support.mp h.2)),
    fun h ↦ ⟨hx, Function.mem_support.mpr h.ne'⟩⟩

/-- Every point `x ∈ s` with `0 < f x` lies in `s ∩ Function.support f`. -/
theorem apply_pos_mem_support (hf : IsAlphaConcaveOn α s f) {x : E} (hx : x ∈ s) (hfx : 0 < f x) :
    x ∈ s ∩ Function.support f := (hf.mem_inter_support_iff hx).mpr hfx

/-- Pointwise $\alpha$-power concavity inequality on `s`. -/
theorem apply_rpow_le (hf : IsAlphaConcaveOn α s f) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hfx : 0 < f x) (hfy : 0 < f y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (f x) ^ α + b * (f y) ^ α ≤ (f (a • x + b • y)) ^ α :=
  (isAlphaConcaveOn_iff.mp hf).2.2.2 hx hfx hy hfy ha hb hab

/-- Convex combinations of strictly positive points in `s` remain strictly positive. -/
theorem apply_pos_of_pos (hf : IsAlphaConcaveOn α s f) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hfx : 0 < f x) (hfy : 0 < f y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < f (a • x + b • y) := by
  have hm := hf.convex_inter_support (hf.apply_pos_mem_support hx hfx)
    (hf.apply_pos_mem_support hy hfy) ha hb hab
  exact (hf.mem_inter_support_iff hm.1).mp hm

/-- Quasiconcavity along segments in `s`: `min (f x) (f y) ≤ f (a • x + b • y)`. -/
theorem le_on_segment (hf : IsAlphaConcaveOn α s f) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hfx : 0 < f x) (hfy : 0 < f y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    min (f x) (f y) ≤ f (a • x + b • y) := by
  have hm : 0 < min (f x) (f y) := lt_min hfx hfy
  rw [← Real.rpow_le_rpow_iff hm.le (hf.apply_pos_of_pos hx hy hfx hfy ha hb hab).le hf.alpha_pos]
  calc (min (f x) (f y)) ^ α = (a + b) * (min (f x) (f y)) ^ α := by rw [hab, one_mul]
    _ ≤ a * (f x) ^ α + b * (f y) ^ α := by
        rw [add_mul]; exact add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le (min_le_left _ _) hf.alpha_pos.le) ha)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le (min_le_right _ _) hf.alpha_pos.le)
            hb)
    _ ≤ (f (a • x + b • y)) ^ α := hf.apply_rpow_le hx hy hfx hfy ha hb hab

/-- Congruence of `IsAlphaConcaveOn` under equality on `s`. -/
theorem congr (hf : IsAlphaConcaveOn α s f) (hfg : Set.EqOn f g s) : IsAlphaConcaveOn α s g := by
  have hs : s ∩ Function.support f = s ∩ Function.support g := by
    ext x; simp only [mem_inter_iff, Function.mem_support]; exact and_congr_right fun hx ↦ by
      rw [hfg hx]
  exact ⟨hf.alpha_pos, fun x hx ↦ hfg hx ▸ hf.nonneg hx,
    hs ▸ hf.concaveOn.congr fun x hx ↦ by dsimp only; rw [hfg hx.1]⟩

/-- Restriction of an $\alpha$-concave function to a convex subset `t ⊆ s`. -/
theorem mono_set (hf : IsAlphaConcaveOn α s f) (hts : t ⊆ s) (ht : Convex ℝ t) :
    IsAlphaConcaveOn α t f := by
  have heq : t ∩ Function.support f = t ∩ (s ∩ Function.support f) := by
    ext x; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hts h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  exact ⟨hf.alpha_pos, fun _ hx ↦ hf.nonneg (hts hx),
    hf.concaveOn.subset (fun _ ⟨h1, h2⟩ ↦ ⟨hts h1, h2⟩) (heq ▸ ht.inter hf.convex_inter_support)⟩

/-- Scaling by a nonnegative constant preserves `IsAlphaConcaveOn`. -/
theorem const_mul (hf : IsAlphaConcaveOn α s f) {c : ℝ} (hc : 0 ≤ c) :
    IsAlphaConcaveOn α s (fun x ↦ c * f x) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact (show (fun x : E ↦ (0 : ℝ) * f x) = (0 : E → ℝ) by ext; simp) ▸
      isAlphaConcaveOn_zero.mpr hf.alpha_pos
  · have hs : s ∩ Function.support (fun x ↦ c * f x) = s ∩ Function.support f := by
      ext x; simp [hc_pos.ne']
    have hsc : ConcaveOn ℝ (s ∩ Function.support f) (fun x ↦ c ^ α * (f x) ^ α) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hf.concaveOn.smul (Real.rpow_nonneg hc_pos.le α)
    exact ⟨hf.alpha_pos, fun _ hx ↦ mul_nonneg hc_pos.le (hf.nonneg hx),
      hs ▸ hsc.congr fun x hx ↦ (Real.mul_rpow hc_pos.le (hf.nonneg hx.1)).symm⟩

/-- Precomposing with a linear map preserves `IsAlphaConcaveOn` on the preimage domain. -/
theorem comp_linearMap (hf : IsAlphaConcaveOn α s f) (L : F →ₗ[ℝ] E) :
    IsAlphaConcaveOn α (L ⁻¹' s) (f ∘ L) := by
  have hpre : L ⁻¹' s ∩ Function.support (f ∘ L) = L ⁻¹' (s ∩ Function.support f) := by ext x; simp
  refine ⟨hf.alpha_pos, fun _ hx ↦ hf.nonneg hx, hpre ▸ ⟨hf.convex_inter_support.linear_preimage L,
    fun _ hx _ hy _ _ ha hb hab ↦ ?_⟩⟩
  simpa only [Function.comp_apply, map_add, map_smul] using hf.concaveOn.2 hx hy ha hb hab

/-- Ray restriction of an $\alpha$-concave function on `s` to `t ↦ t • u` on `[0, ∞)`. -/
theorem comp_smul_ray (hf : IsAlphaConcaveOn α s f) {u : E} (hu : ∀ t : ℝ, 0 ≤ t → t • u ∈ s) :
    IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ f (t • u)) :=
  (hf.comp_linearMap (LinearMap.toSpanSingleton ℝ E u)).mono_set (fun t ht ↦ hu t ht) (convex_Ici 0)

/-- Every positive closed superlevel set `{x ∈ s | r ≤ f x}` (`0 < r`) is convex. -/
theorem convex_superlevel_ge (hf : IsAlphaConcaveOn α s f) {r : ℝ} (hr : 0 < r) :
    Convex ℝ {x ∈ s | r ≤ f x} := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨(hf.convex_inter_support (hf.apply_pos_mem_support hx.1 (hr.trans_le hx.2))
    (hf.apply_pos_mem_support hy.1 (hr.trans_le hy.2)) ha hb hab).1,
    (le_min hx.2 hy.2).trans (hf.le_on_segment hx.1 hy.1 (hr.trans_le hx.2) (hr.trans_le hy.2)
      ha hb hab)⟩

/-- Every nonnegative strict superlevel set `{x ∈ s | r < f x}` (`0 ≤ r`) is convex. -/
theorem convex_superlevel_gt (hf : IsAlphaConcaveOn α s f) {r : ℝ} (hr : 0 ≤ r) :
    Convex ℝ {x ∈ s | r < f x} := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨(hf.convex_inter_support (hf.apply_pos_mem_support hx.1 (hr.trans_lt hx.2))
    (hf.apply_pos_mem_support hy.1 (hr.trans_lt hy.2)) ha hb hab).1,
    (lt_min hx.2 hy.2).trans_le (hf.le_on_segment hx.1 hy.1 (hr.trans_lt hx.2) (hr.trans_lt hy.2)
      ha hb hab)⟩
end IsAlphaConcaveOn

namespace IsAlphaConcave
variable {α : ℝ} {f : E → ℝ}

/-- View a globally $\alpha$-concave function as $\alpha$-concave on `Set.univ`. -/
theorem isAlphaConcaveOn (hf : IsAlphaConcave α f) : IsAlphaConcaveOn α Set.univ f := hf

/-- The exponent $\alpha$ is strictly positive. -/
theorem alpha_pos (hf : IsAlphaConcave α f) : 0 < α := hf.1

/-- A globally $\alpha$-concave function is everywhere nonnegative. -/
theorem nonneg (hf : IsAlphaConcave α f) (x : E) : 0 ≤ f x := hf.2.1 x trivial

/-- `x ↦ (f x) ^ α` is concave on `Function.support f`. -/
theorem concaveOn (hf : IsAlphaConcave α f) :
    ConcaveOn ℝ (Function.support f) (fun x ↦ (f x) ^ α) := (isAlphaConcave_def.mp hf).2.2

/-- The support of a globally $\alpha$-concave function is convex. -/
theorem convex_support (hf : IsAlphaConcave α f) : Convex ℝ (Function.support f) := hf.concaveOn.1

/-- Pointwise $\alpha$-power concavity inequality. -/
theorem apply_rpow_le (hf : IsAlphaConcave α f) {x y : E} (hfx : 0 < f x) (hfy : 0 < f y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (f x) ^ α + b * (f y) ^ α ≤ (f (a • x + b • y)) ^ α :=
  hf.isAlphaConcaveOn.apply_rpow_le trivial trivial hfx hfy ha hb hab

/-- Scaling by a nonnegative constant preserves `IsAlphaConcave`. -/
theorem const_mul (hf : IsAlphaConcave α f) {c : ℝ} (hc : 0 ≤ c) :
    IsAlphaConcave α (fun x ↦ c * f x) := hf.isAlphaConcaveOn.const_mul hc

/-- Precomposing with a linear map preserves `IsAlphaConcave`. -/
theorem comp_linearMap (hf : IsAlphaConcave α f) (L : F →ₗ[ℝ] E) : IsAlphaConcave α (f ∘ L) := by
  simpa [IsAlphaConcave] using hf.isAlphaConcaveOn.comp_linearMap L

/-- Restriction to a line `t ↦ t • u` is globally $\alpha$-concave on `ℝ`. -/
theorem comp_smul_ray (hf : IsAlphaConcave α f) (u : E) :
    IsAlphaConcave α (fun t : ℝ ↦ f (t • u)) := hf.comp_linearMap (LinearMap.toSpanSingleton ℝ E u)

/-- Restriction to a ray `t ↦ t • u` on `[0, ∞)` is $\alpha$-concave on `Set.Ici 0`. -/
theorem comp_smul_ray_Ici (hf : IsAlphaConcave α f) (u : E) :
    IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ f (t • u)) :=
  hf.isAlphaConcaveOn.comp_smul_ray fun _ _ ↦ trivial
end IsAlphaConcave

/-- Construct `IsAlphaConcaveOn α s f` from concavity of `x ↦ (f x) ^ α` on a superset `t`. -/
theorem isAlphaConcaveOn_of_concaveOn_subset {α : ℝ} (hα : 0 < α) {s t : Set E} {f : E → ℝ}
    (hs : Convex ℝ s) (hnn : ∀ x ∈ s, 0 ≤ f x) (hsub : s ∩ Function.support f ⊆ t)
    (hconc : ConcaveOn ℝ t (fun x ↦ (f x) ^ α)) : IsAlphaConcaveOn α s f := by
  rw [isAlphaConcaveOn_iff_of_convex hs]
  exact ⟨hα, hnn, fun _ hx hfx _ hy hfy _ _ ha hb hab ↦ by
    simpa only [smul_eq_mul] using hconc.2 (hsub ⟨hx, Function.mem_support.mpr hfx.ne'⟩)
      (hsub ⟨hy, Function.mem_support.mpr hfy.ne'⟩) ha hb hab⟩

/-- Construct `IsAlphaConcaveOn α s f` from concavity of `x ↦ (f x) ^ α` on `s`. -/
theorem isAlphaConcaveOn_of_concaveOn {α : ℝ} (hα : 0 < α) {s : Set E} {f : E → ℝ}
    (hnn : ∀ x ∈ s, 0 ≤ f x) (hconc : ConcaveOn ℝ s (fun x ↦ (f x) ^ α)) :
    IsAlphaConcaveOn α s f :=
  isAlphaConcaveOn_of_concaveOn_subset hα hconc.1 hnn inter_subset_left hconc

/-- Construct global `IsAlphaConcave α f` from concavity of `x ↦ (f x) ^ α` on a superset `t`. -/
theorem isAlphaConcave_of_concaveOn_subset {α : ℝ} (hα : 0 < α) {t : Set E} {f : E → ℝ}
    (hnn : ∀ x, 0 ≤ f x) (hsub : Function.support f ⊆ t)
    (hconc : ConcaveOn ℝ t (fun x ↦ (f x) ^ α)) : IsAlphaConcave α f :=
  isAlphaConcaveOn_of_concaveOn_subset hα convex_univ (fun x _ ↦ hnn x) (by simpa using hsub) hconc

/-- Global $\alpha$-concavity of `s.indicator f` is unconditionally equivalent to
`IsAlphaConcaveOn α s f`. -/
@[simp, grind =]
theorem isAlphaConcave_indicator_iff {α : ℝ} {s : Set E} {f : E → ℝ} :
    IsAlphaConcave α (s.indicator f) ↔ IsAlphaConcaveOn α s f := by
  rw [isAlphaConcave_def, isAlphaConcaveOn_def, support_indicator_eq]
  refine and_congr_right fun _ ↦ and_congr
    ⟨fun h x hx ↦ by simpa [indicator_of_mem hx] using h x, fun h x ↦ indicator_nonneg h x⟩ ?_
  have hc : Set.EqOn (fun x ↦ (s.indicator f x) ^ α) (fun x ↦ (f x) ^ α)
      (s ∩ Function.support f) := fun x hx ↦ by dsimp only; rw [indicator_of_mem hx.1]
  exact ⟨fun h ↦ h.congr hc, fun h ↦ h.congr hc.symm⟩

/-- The constant-valued indicator of a convex set is globally $\alpha$-concave for `0 < α, 0 ≤ c`.
-/
theorem isAlphaConcave_indicator_const {α c : ℝ} {s : Set E} (hs : Convex ℝ s) (hα : 0 < α)
    (hc : 0 ≤ c) : IsAlphaConcave α (s.indicator fun _ ↦ c) :=
  isAlphaConcave_indicator_iff.mpr <|
    isAlphaConcaveOn_of_concaveOn hα (fun _ _ ↦ hc) (concaveOn_const (c ^ α) hs)

/-- For `0 < c`, `s.indicator (fun _ ↦ c)` is globally $\alpha$-concave iff `0 < α ∧ Convex ℝ s`.
-/
theorem isAlphaConcave_indicator_const_iff {α c : ℝ} {s : Set E} (hc : 0 < c) :
    IsAlphaConcave α (s.indicator fun _ ↦ c) ↔ 0 < α ∧ Convex ℝ s := by
  refine ⟨fun h ↦ ⟨h.alpha_pos, ?_⟩, fun ⟨hα, hs⟩ ↦ isAlphaConcave_indicator_const hs hα hc.le⟩
  have hs_eq : Function.support (s.indicator fun _ ↦ c) = s := by
    rw [support_indicator_eq, Function.support_const hc.ne', inter_univ]
  exact hs_eq ▸ h.convex_support

end Core

section AffineAndSymmetry
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Precomposing with an affine map preserves `IsAlphaConcaveOn` on the preimage domain. -/
theorem IsAlphaConcaveOn.comp_affineMap {α : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsAlphaConcaveOn α s f) (A : F →ᵃ[ℝ] E) : IsAlphaConcaveOn α (A ⁻¹' s) (f ∘ A) := by
  have hpre : A ⁻¹' s ∩ Function.support (f ∘ A) = A ⁻¹' (s ∩ Function.support f) := by ext x; simp
  refine ⟨hf.alpha_pos, fun _ hx ↦ hf.nonneg hx, hpre ▸ ⟨hf.convex_inter_support.affine_preimage A,
    fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  have hmap : A (a • x + b • y) = a • A x + b • A y := by
    rw [show a = 1 - b by linarith]
    simpa [AffineMap.lineMap_apply_module, add_comm] using A.apply_lineMap x y b
  simpa only [Function.comp_apply, hmap] using hf.concaveOn.2 hx hy ha hb hab

/-- Precomposing with an affine map preserves `IsAlphaConcave`. -/
theorem IsAlphaConcave.comp_affineMap {α : ℝ} {f : E → ℝ} (hf : IsAlphaConcave α f)
    (A : F →ᵃ[ℝ] E) : IsAlphaConcave α (f ∘ A) := by
  simpa [IsAlphaConcave] using hf.isAlphaConcaveOn.comp_affineMap A

/-- An even globally $\alpha$-concave function attains its global maximum at the origin. -/
theorem IsAlphaConcave.apply_le_zero_of_even {α : ℝ} {f : E → ℝ} (hf : IsAlphaConcave α f)
    (heven : f.Even) (x : E) : f x ≤ f 0 := by
  rcases (hf.nonneg x).eq_or_lt with hfx0 | hfx
  · exact hfx0 ▸ hf.nonneg 0
  · have h := hf.isAlphaConcaveOn.le_on_segment trivial trivial hfx (by rwa [heven x])
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rwa [heven x, min_self, show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • -x = 0 by module] at h

end AffineAndSymmetry

section HierarchyAndLogConcave
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Power-mean monotonicity: if `0 < β ≤ α`, then `IsAlphaConcaveOn α s f → IsAlphaConcaveOn β s f`.
-/
theorem IsAlphaConcaveOn.mono_alpha {α β : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsAlphaConcaveOn α s f) (hβ : 0 < β) (hβα : β ≤ α) : IsAlphaConcaveOn β s f := by
  have hα := hf.alpha_pos; have hr_nn : 0 ≤ β / α := div_nonneg hβ.le hα.le
  have hphi := Real.concaveOn_rpow hr_nn ((div_le_one hα).mpr hβα)
  refine ⟨hβ, hf.2.1, hf.convex_inter_support, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hu := Real.rpow_nonneg (hf.nonneg hx.1) α; have hv := Real.rpow_nonneg (hf.nonneg hy.1) α
  have hpow (z : ℝ) (hz : 0 ≤ z) : (z ^ α) ^ (β / α) = z ^ β := by
    rw [← Real.rpow_mul hz, mul_div_cancel₀ β hα.ne']
  simp only [smul_eq_mul]
  calc a * (f x) ^ β + b * (f y) ^ β
      = a * ((f x) ^ α) ^ (β / α) + b * ((f y) ^ α) ^ (β / α) := by
          rw [hpow _ (hf.nonneg hx.1), hpow _ (hf.nonneg hy.1)]
    _ ≤ (a * (f x) ^ α + b * (f y) ^ α) ^ (β / α) := by
          simpa only [smul_eq_mul] using hphi.2 hu hv ha hb hab
    _ ≤ ((f (a • x + b • y)) ^ α) ^ (β / α) :=
          Real.rpow_le_rpow (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv))
            (by simpa only [smul_eq_mul] using hf.concaveOn.2 hx hy ha hb hab) hr_nn
    _ = (f (a • x + b • y)) ^ β := hpow _ (hf.nonneg (hf.convex_inter_support hx hy ha hb hab).1)

/-- Power-mean monotonicity for globally $\alpha$-concave functions. -/
theorem IsAlphaConcave.mono_alpha {α β : ℝ} {f : E → ℝ} (hf : IsAlphaConcave α f)
    (hβ : 0 < β) (hβα : β ≤ α) : IsAlphaConcave β f := hf.isAlphaConcaveOn.mono_alpha hβ hβα

/-- Every globally $\alpha$-concave function ($\alpha > 0$) is log-concave (`TauCeti.LogConcave`).
-/
theorem IsAlphaConcave.logConcave {α : ℝ} {f : E → ℝ} (hf : IsAlphaConcave α f) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)) := by
  rw [TauCeti.logConcave_def]; intro x y a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
  rcases (hf.nonneg x).eq_or_lt with hfx0 | hfx; · simp [← hfx0, ENNReal.zero_rpow_of_pos ha_pos]
  rcases (hf.nonneg y).eq_or_lt with hfy0 | hfy; · simp [← hfy0, ENNReal.zero_rpow_of_pos hb_pos]
  have hpow_le : (f x ^ a * f y ^ b) ^ α ≤ (f (a • x + b • y)) ^ α :=
    calc (f x ^ a * f y ^ b) ^ α
        = (f x ^ α) ^ a * (f y ^ α) ^ b := by
            rw [Real.mul_rpow (Real.rpow_nonneg hfx.le a) (Real.rpow_nonneg hfy.le b),
              ← Real.rpow_mul hfx.le, ← Real.rpow_mul hfy.le, mul_comm a α, mul_comm b α,
              Real.rpow_mul hfx.le, Real.rpow_mul hfy.le]
      _ ≤ a * f x ^ α + b * f y ^ α := Real.geom_mean_le_arith_mean2_weighted ha hb
            (Real.rpow_nonneg hfx.le α) (Real.rpow_nonneg hfy.le α) hab
      _ ≤ (f (a • x + b • y)) ^ α := hf.apply_rpow_le hfx hfy ha hb hab
  have hreal := (Real.rpow_le_rpow_iff
    (mul_nonneg (Real.rpow_nonneg hfx.le a) (Real.rpow_nonneg hfy.le b))
    (hf.nonneg (a • x + b • y)) hf.alpha_pos).mp hpow_le
  rw [ENNReal.ofReal_rpow_of_nonneg hfx.le ha, ENNReal.ofReal_rpow_of_nonneg hfy.le hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hfx.le a)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The zero-extension `s.indicator f` of an $\alpha$-concave function on `s` is log-concave. -/
theorem IsAlphaConcaveOn.logConcave_indicator {α : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsAlphaConcaveOn α s f) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (s.indicator f x)) :=
  (isAlphaConcave_indicator_iff.mpr hf).logConcave

end HierarchyAndLogConcave

section TopologicalSupport

section TVS
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul ℝ E]

/-- The topological support `tsupport f` of a globally $\alpha$-concave function is convex. -/
theorem IsAlphaConcave.convex_tsupport {α : ℝ} {f : E → ℝ} (hf : IsAlphaConcave α f) :
    Convex ℝ (tsupport f) := hf.convex_support.closure

/-- Continuous extension of `ConcaveOn` for `x ↦ (f x) ^ α` to `closure (s ∩ support f)`. -/
theorem IsAlphaConcaveOn.concaveOn_closure {α : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsAlphaConcaveOn α s f) (hc : ContinuousOn f (closure (s ∩ Function.support f))) :
    ConcaveOn ℝ (closure (s ∩ Function.support f)) (fun x ↦ (f x) ^ α) :=
  neg_convexOn_iff.mp <| hf.concaveOn.neg.closure_of_continuousOn
    ((hc.rpow_const fun _ _ ↦ Or.inr hf.alpha_pos.le).neg)

/-- Continuous extension of `ConcaveOn` for `x ↦ (f x) ^ α` to `tsupport f`. -/
theorem IsAlphaConcave.concaveOn_tsupport_of_continuousOn {α : ℝ} {f : E → ℝ}
    (hf : IsAlphaConcave α f) (hc : ContinuousOn f (tsupport f)) :
    ConcaveOn ℝ (tsupport f) (fun x ↦ (f x) ^ α) := by
  simpa [tsupport] using hf.isAlphaConcaveOn.concaveOn_closure (by simpa [tsupport] using hc)

/-- If `f` is globally $\alpha$-concave and continuous, `x ↦ (f x) ^ α` is concave on `tsupport f`.
-/
theorem IsAlphaConcave.concaveOn_tsupport {α : ℝ} {f : E → ℝ} (hf : IsAlphaConcave α f)
    (hc : Continuous f) : ConcaveOn ℝ (tsupport f) (fun x ↦ (f x) ^ α) :=
  hf.concaveOn_tsupport_of_continuousOn hc.continuousOn
end TVS

section TVSInterior
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- The active support `s ∩ Function.support f` of an $\alpha$-concave function is preconnected. -/
theorem IsAlphaConcaveOn.isPreconnected_inter_support {α : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsAlphaConcaveOn α s f) : IsPreconnected (s ∩ Function.support f) :=
  hf.convex_inter_support.isPreconnected

/-- For any continuous globally $\alpha$-concave function, `interior (tsupport f) = support f`. -/
theorem IsAlphaConcave.interior_tsupport_eq_support {α : ℝ} {f : E → ℝ}
    (hf : IsAlphaConcave α f) (hc : Continuous f) :
    interior (tsupport f) = Function.support f := by
  by_cases hne : (Function.support f).Nonempty
  · have hopen : IsOpen (Function.support f) := isOpen_ne.preimage hc
    rw [tsupport, hf.convex_support.interior_closure_eq_interior_of_nonempty_interior
      (by rwa [hopen.interior_eq]), hopen.interior_eq]
  · rw [not_nonempty_iff_eq_empty] at hne; simp [tsupport, hne]
end TVSInterior

section FiniteDimensionalContinuity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional normed space, `f` is continuous on `interior (s ∩ support f)`. -/
theorem IsAlphaConcaveOn.continuousOn_interior_inter_support {α : ℝ} {s : Set E} {f : E → ℝ}
    (hf : IsAlphaConcaveOn α s f) : ContinuousOn f (interior (s ∩ Function.support f)) := by
  refine (hf.concaveOn.continuousOn_interior.rpow_const fun _ _ ↦
    Or.inr (one_div_pos.mpr hf.alpha_pos).le).congr fun x hx ↦ ?_
  dsimp only
  rw [← Real.rpow_mul (hf.nonneg (interior_subset hx).1),
    mul_one_div_cancel hf.alpha_pos.ne', Real.rpow_one]
end FiniteDimensionalContinuity

end TopologicalSupport

section OneDimensionalRay

/-- If `g` is $\alpha$-concave on `Ici a` and positive at `x, y ∈ Ici a`, then `0 < g` on
`Icc x y`. -/
theorem IsAlphaConcaveOn.pos_of_mem_Icc {α a x y : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici a) g) (hx : a ≤ x) (hy : a ≤ y)
    (hgx : 0 < g x) (hgy : 0 < g y) {r : ℝ} (hr : r ∈ Set.Icc x y) : 0 < g r := by
  have hm := hg.convex_inter_support.ordConnected.out
    (hg.apply_pos_mem_support hx hgx) (hg.apply_pos_mem_support hy hgy) hr
  exact (hg.mem_inter_support_iff hm.1).mp hm

private lemma monotoneOn_Ici_of_concaveOn_nonneg {a : ℝ} {h : ℝ → ℝ}
    (hh : ConcaveOn ℝ (Set.Ici a) h) (hnn : ∀ t ∈ Set.Ici a, 0 ≤ h t) :
    MonotoneOn h (Set.Ici a) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst_lt; · exact le_rfl
  by_contra hlt; push Not at hlt
  have hdiff : 0 < h s - h t := sub_pos.mpr hlt
  let R : ℝ := max (t + 1) ((t * h s - s * h t) / (h s - h t) + 1)
  have hRt : t < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRb : (t * h s - s * h t) / (h s - h t) < R :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hRa : a ≤ R := (hs.trans hst_lt.le).trans hRt.le
  have hRs : 0 < R - s := by linarith
  have hab : (R - t) / (R - s) + (t - s) / (R - s) = 1 := by field_simp [hRs.ne']; ring
  have hconc := hh.2 hs hRa (div_nonneg (by linarith) hRs.le) (div_nonneg (by linarith) hRs.le) hab
  rw [show ((R - t) / (R - s)) • s + ((t - s) / (R - s)) • R = t by
    simp only [smul_eq_mul]; field_simp [hRs.ne']; ring] at hconc
  simp only [smul_eq_mul] at hconc
  have hmul := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (by linarith) hRs.le) (hnn R hRa))).trans hconc) hRs.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hRs.ne', mul_comm (h t)] at hmul
  linarith [(div_lt_iff₀ hdiff).mp hRb]

/-- Any $\alpha$-concave function on `Set.Ici a` strictly positive everywhere on `Set.Ici a` is
nondecreasing (`MonotoneOn`) on `Set.Ici a`. -/
theorem IsAlphaConcaveOn.monotoneOn_Ici_of_forall_pos {α a : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici a) g) (hpos : ∀ t ∈ Set.Ici a, 0 < g t) :
    MonotoneOn g (Set.Ici a) := by
  have heq : Set.Ici a ∩ Function.support g = Set.Ici a := by
    ext t; simp only [mem_inter_iff, Function.mem_support, and_iff_left_iff_imp]
    exact fun ht ↦ (hpos t ht).ne'
  have hm := monotoneOn_Ici_of_concaveOn_nonneg (heq ▸ hg.concaveOn)
    (fun t ht ↦ Real.rpow_nonneg (hpos t ht).le α)
  exact fun _ hs _ ht hst ↦ (Real.rpow_le_rpow_iff (hpos _ hs).le (hpos _ ht).le
    hg.alpha_pos).mp (hm hs ht hst)

/-- Every integrable $\alpha$-concave function on `[0, ∞)` has bounded-above nonnegative support
`Set.Ici 0 ∩ Function.support g` (no continuity or positivity at `0` is required). -/
theorem IsAlphaConcaveOn.bddAbove_support_inter_Ici_of_integrableOn {α : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) g) (hint : IntegrableOn g (Set.Ici (0 : ℝ))) :
    BddAbove (Set.Ici (0 : ℝ) ∩ Function.support g) := by
  by_cases hne : (Set.Ici (0 : ℝ) ∩ Function.support g).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne; by_contra hnot
    have hgt₀ : 0 < g t₀ := (hg.mem_inter_support_iff ht₀.1).mp ht₀
    have hpos_ge : ∀ t ∈ Set.Ici t₀, 0 < g t := fun t ht ↦ by
      have hex : ∃ R ∈ Set.Ici (0 : ℝ) ∩ Function.support g, t < R := by
        by_contra hall; push Not at hall; exact hnot ⟨t, hall⟩
      obtain ⟨R, hR, htR⟩ := hex
      exact hg.pos_of_mem_Icc ht₀.1 hR.1 hgt₀ ((hg.mem_inter_support_iff hR.1).mp hR) ⟨ht, htR.le⟩
    have hmono := (hg.mono_set (Ici_subset_Ici.mpr ht₀.1)
      (convex_Ici t₀)).monotoneOn_Ici_of_forall_pos hpos_ge
    have htop : ENNReal.ofReal (g t₀) * volume (Set.Ici t₀) ≤ ∫⁻ t in Set.Ici t₀, ‖g t‖ₑ := by
      rw [← setLIntegral_const]; refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [Real.eNorm_eq_ofReal (hpos_ge t ht).le]
      exact ENNReal.ofReal_le_ofReal (hmono le_rfl ht ht)
    rw [Real.volume_Ici, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hgt₀).ne'] at htop
    exact htop.not_gt (hint.mono_set (Ici_subset_Ici.mpr ht₀.1)).2
  · rw [not_nonempty_iff_eq_empty.mp hne]; exact bddAbove_empty

/-- Beyond `sSup (Set.Ici 0 ∩ Function.support g)`, an integrable $\alpha$-concave `g` vanishes. -/
theorem IsAlphaConcaveOn.eq_zero_of_gt_sSup {α : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) g) (hint : IntegrableOn g (Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : sSup (Set.Ici (0 : ℝ) ∩ Function.support g) < t) : g t = 0 := by
  have hbdd := hg.bddAbove_support_inter_Ici_of_integrableOn hint
  have hM_nn : 0 ≤ sSup (Set.Ici (0 : ℝ) ∩ Function.support g) := Real.sSup_nonneg fun _ hx ↦ hx.1
  by_contra hne; exact not_le_of_gt ht (le_csSup hbdd ⟨hM_nn.trans ht.le, hne⟩)

/-- For $\alpha$-concave `g` on `[0, ∞)` with `0 < g 0` and bounded support, `0 < g` on `[0, M)`. -/
theorem IsAlphaConcaveOn.pos_of_mem_Ico_sSup {α : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) g)
    (hbdd : BddAbove (Set.Ici (0 : ℝ) ∩ Function.support g)) (hg0 : 0 < g 0)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (sSup (Set.Ici (0 : ℝ) ∩ Function.support g))) :
    0 < g t := by
  obtain ⟨t₁, ht₁, htt₁⟩ := (lt_csSup_iff hbdd ⟨0, le_rfl, hg0.ne'⟩).mp ht.2
  exact hg.pos_of_mem_Icc le_rfl ht₁.1 hg0 ((hg.mem_inter_support_iff ht₁.1).mp ht₁) ⟨ht.1, htt₁.le⟩

/-- On `[0, M)` where `M = sSup (Set.Ici 0 ∩ Function.support g)`, `t ↦ (g t) ^ α` is concave. -/
theorem IsAlphaConcaveOn.concaveOn_Ico_sSup {α : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) g)
    (hbdd : BddAbove (Set.Ici (0 : ℝ) ∩ Function.support g)) (hg0 : 0 < g 0) :
    ConcaveOn ℝ (Set.Ico (0 : ℝ) (sSup (Set.Ici (0 : ℝ) ∩ Function.support g)))
      (fun t ↦ (g t) ^ α) :=
  hg.concaveOn.subset
    (fun _ ht ↦ ⟨ht.1, Function.mem_support.mpr (hg.pos_of_mem_Ico_sSup hbdd hg0 ht).ne'⟩)
    (convex_Ico 0 _)

/-- If `g` is continuous on `[0, M]`, `t ↦ (g t) ^ α` is concave on `[0, M]`. -/
theorem IsAlphaConcaveOn.concaveOn_Icc_sSup {α : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) g)
    (hbdd : BddAbove (Set.Ici (0 : ℝ) ∩ Function.support g)) (hg0 : 0 < g 0)
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) (sSup (Set.Ici (0 : ℝ) ∩ Function.support g)))) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (sSup (Set.Ici (0 : ℝ) ∩ Function.support g)))
      (fun t ↦ (g t) ^ α) := by
  set M := sSup (Set.Ici (0 : ℝ) ∩ Function.support g)
  have hM_nn : 0 ≤ M := le_csSup hbdd ⟨le_rfl, hg0.ne'⟩
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · rw [← hM0, Icc_self]
    refine ⟨convex_singleton 0, fun x hx y hy _ _ _ _ hab ↦ ?_⟩
    simp only [mem_singleton_iff] at hx hy; subst hx hy; simp [← add_mul, hab]
  · have hcl : closure (Set.Ico (0 : ℝ) M) = Set.Icc (0 : ℝ) M := closure_Ico hM_pos.ne
    have hcvx := (hg.concaveOn_Ico_sSup hbdd hg0).neg.closure_of_continuousOn
      (by rw [hcl]; exact (hcont.rpow_const fun _ _ ↦ Or.inr hg.alpha_pos.le).neg)
    rw [hcl] at hcvx; exact neg_convexOn_iff.mp hcvx

/-- Automatic interior continuity on `(0, sSup (Set.Ici 0 ∩ Function.support g))`. -/
theorem IsAlphaConcaveOn.continuousOn_Ioo_sSup {α : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) g)
    (hbdd : BddAbove (Set.Ici (0 : ℝ) ∩ Function.support g)) (hg0 : 0 < g 0) :
    ContinuousOn g (Set.Ioo (0 : ℝ) (sSup (Set.Ici (0 : ℝ) ∩ Function.support g))) := by
  have hconc := (hg.concaveOn_Ico_sSup hbdd hg0).subset Ioo_subset_Ico_self (convex_Ioo 0 _)
  refine ((hconc.continuousOn isOpen_Ioo).rpow_const fun _ _ ↦
    Or.inr (one_div_pos.mpr hg.alpha_pos).le).congr fun t ht ↦ ?_
  dsimp only
  rw [← Real.rpow_mul (hg.pos_of_mem_Ico_sSup hbdd hg0 ⟨ht.1.le, ht.2⟩).le,
    mul_one_div_cancel hg.alpha_pos.ne', Real.rpow_one]

private lemma half_dist_mul_le_integral {α : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) g) (hint : IntegrableOn g (Set.Ici (0 : ℝ)))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hgx : 0 < g x) (hgy : 0 < g y) :
    (|y - x| / 2) * (((1 : ℝ) / 2) ^ (1 / α) * g x) ≤ ∫ s in Set.Ici (0 : ℝ), g s := by
  rcases eq_or_ne x y with rfl | hne
  · simp only [sub_self, abs_zero, zero_div, zero_mul]
    exact setIntegral_nonneg measurableSet_Ici fun _ h ↦ hg.nonneg h
  set u := min x ((x + y) / 2); set v := max x ((x + y) / 2)
  have hsub : Set.Ioo u v ⊆ Set.Ici (0 : ℝ) := fun _ hs ↦ (le_min hx (by linarith)).trans hs.1.le
  have hlow : ∀ s ∈ Set.Ioo u v, ((1 : ℝ) / 2) ^ (1 / α) * g x ≤ g s := fun s hs ↦ by
    set θ := (s - x) / (y - x)
    have hdy : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
    have hs1 : min x ((x + y) / 2) < s := hs.1; have hs2 : s < max x ((x + y) / 2) := hs.2
    have hθ_bnd : 0 ≤ θ ∧ θ ≤ 1 / 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [min_eq_left (by linarith)] at hs1; rw [max_eq_right (by linarith)] at hs2
        exact ⟨div_nonneg (sub_nonneg.mpr hs1.le) (sub_nonneg.mpr hlt.le),
          (div_le_iff₀ (sub_pos.mpr hlt)).mpr (by linarith)⟩
      · rw [max_eq_left (by linarith)] at hs2; rw [min_eq_right (by linarith)] at hs1
        exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hs2.le) (sub_nonpos.mpr hlt.le),
          (div_le_iff_of_neg (sub_neg.mpr hlt)).mpr (by linarith)⟩
    have hcomb : (1 - θ) * x + θ * y = s := by simp only [θ]; field_simp [hdy]; ring
    have hrpow := hg.apply_rpow_le hx hy hgx hgy (by linarith) hθ_bnd.1 (sub_add_cancel 1 θ)
    simp only [smul_eq_mul, hcomb] at hrpow
    have hhalf : (1 / 2 : ℝ) * (g x) ^ α ≤ (g s) ^ α := by
      have : 0 ≤ θ * (g y) ^ α := mul_nonneg hθ_bnd.1 (Real.rpow_nonneg hgy.le α)
      nlinarith [Real.rpow_pos_of_pos hgx α]
    calc ((1 : ℝ) / 2) ^ (1 / α) * g x = ((1 / 2 : ℝ) * (g x) ^ α) ^ (1 / α) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hgx.le α),
            ← Real.rpow_mul hgx.le, mul_one_div_cancel hg.alpha_pos.ne', Real.rpow_one]
      _ ≤ ((g s) ^ α) ^ (1 / α) :=
          Real.rpow_le_rpow (by positivity) hhalf (one_div_pos.mpr hg.alpha_pos).le
      _ = g s := by rw [← Real.rpow_mul (hg.nonneg (hsub hs)),
          mul_one_div_cancel hg.alpha_pos.ne', Real.rpow_one]
  have hlen : v - u = |y - x| / 2 := by
    rw [max_sub_min_eq_abs, show (x + y) / 2 - x = (y - x) / 2 by ring, abs_div, abs_two]
  have h1 := setIntegral_mono_on
    (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    (hint.mono_set hsub) measurableSet_Ioo hlow
  rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr min_le_max),
    smul_eq_mul, hlen] at h1
  refine h1.trans (setIntegral_mono_set hint ?_ (Eventually.of_forall hsub))
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs; exact hg.nonneg hs

/-- Every integrable $\alpha$-concave function on `[0, ∞)` with `0 < g 0` is uniformly bounded
above on `[0, ∞)` (no continuity hypothesis required). -/
theorem IsAlphaConcaveOn.exists_bound_on_Ici_of_integrableOn {α : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) g) (hg0 : 0 < g 0)
    (hint : IntegrableOn g (Set.Ici (0 : ℝ))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ici (0 : ℝ), g t ≤ B := by
  have hbdd := hg.bddAbove_support_inter_Ici_of_integrableOn hint
  set M := sSup (Set.Ici (0 : ℝ) ∩ Function.support g)
  have hM_nn : 0 ≤ M := le_csSup hbdd ⟨le_rfl, hg0.ne'⟩
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · refine ⟨g 0, hg0.le, fun t ht ↦ ?_⟩
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · exact le_rfl
    · rw [hg.eq_zero_of_gt_sSup hint (by linarith : M < t)]; exact hg0.le
  · set I := ∫ s in Set.Ici (0 : ℝ), g s; set c := ((1 : ℝ) / 2) ^ (1 / α)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    have hMc : 0 < M * c := mul_pos hM_pos hc_pos
    refine ⟨max (g 0) (8 * I / (M * c)), hg0.le.trans (le_max_left _ _), fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := mem_Ici.mp ht
    rcases (hg.nonneg ht).eq_or_lt with hgt0 | hgt_pos
    · exact hgt0 ▸ hg0.le.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right (g 0) _)
      have hcg : 0 ≤ c * g t := mul_nonneg hc_pos.le hgt_pos.le
      rw [le_div_iff₀ hMc]
      rcases le_or_gt t (M / 4) with ht_small | ht_large
      · have hI := half_dist_mul_le_integral hg hint t (M / 2) ht_nn (by linarith) hgt_pos
          (hg.pos_of_mem_Ico_sSup hbdd hg0 ⟨by linarith, by linarith⟩)
        have hd : M / 8 ≤ |M / 2 - t| / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
        linarith [(mul_le_mul_of_nonneg_right hd hcg).trans hI]
      · have hI := half_dist_mul_le_integral hg hint t 0 ht_nn le_rfl hgt_pos hg0
        have hd : M / 8 ≤ |(0 : ℝ) - t| / 2 := by
          rw [zero_sub, abs_neg, abs_of_nonneg ht_nn]; linarith
        linarith [(mul_le_mul_of_nonneg_right hd hcg).trans hI]

private lemma integrableOn_Ioi_rpow_mul_of_bound {α p B : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) g) (hint : IntegrableOn g (Set.Ici (0 : ℝ)))
    (hp : 0 < p) (hB : ∀ t ∈ Set.Icc (0 : ℝ) (sSup (Set.Ici (0 : ℝ) ∩ Function.support g)),
      g t ≤ B) : IntegrableOn (fun t ↦ p * t ^ (p - 1) * g t) (Set.Ioi (0 : ℝ)) := by
  set M := sSup (Set.Ici (0 : ℝ) ∩ Function.support g)
  have hM_nn : 0 ≤ M := Real.sSup_nonneg fun _ hx ↦ hx.1
  have h_ioc : IntegrableOn (fun t ↦ p * t ^ (p - 1) * g t) (Set.Ioc 0 M) := by
    have hr : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Set.Ioc 0 M) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hM_nn).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hmg : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 M)) :=
      (hint.mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)).aestronglyMeasurable
    have hmw : Measurable (fun t : ℝ ↦ p * t ^ (p - 1)) := by fun_prop
    refine (hr.const_mul (p * B)).mono' (hmw.aestronglyMeasurable.mul hmg) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hw : 0 ≤ p * t ^ (p - 1) := mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (hg.nonneg ht.1.le))]
    exact (mul_le_mul_of_nonneg_left (hB t ⟨ht.1.le, ht.2⟩) hw).trans_eq (by ring)
  have h_ioi : IntegrableOn (fun t ↦ p * t ^ (p - 1) * g t) (Set.Ioi M) :=
    integrableOn_zero.congr_fun (fun t ht ↦ by
      simp [hg.eq_zero_of_gt_sSup hint (mem_Ioi.mp ht)]) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hM_nn]; exact h_ioc.union h_ioi

/-- For every integrable $\alpha$-concave `g` on `[0, ∞)` with `0 < g 0` and `0 < p`, the weighted
moment integrand `t ↦ p * t ^ (p - 1) * g t` is integrable on `(0, ∞)`. -/
theorem IsAlphaConcaveOn.integrableOn_Ioi_rpow_mul {α p : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) g) (hg0 : 0 < g 0)
    (hint : IntegrableOn g (Set.Ici (0 : ℝ))) (hp : 0 < p) :
    IntegrableOn (fun t ↦ p * t ^ (p - 1) * g t) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨B, _, hB⟩ := hg.exists_bound_on_Ici_of_integrableOn hg0 hint
  exact integrableOn_Ioi_rpow_mul_of_bound hg hint hp fun t ht ↦ hB t ht.1

/-- For every continuous integrable $\alpha$-concave `g` on `[0, ∞)` and `0 < p`, the weighted
moment integrand `t ↦ p * t ^ (p - 1) * g t` is integrable on `(0, ∞)`. -/
theorem IsAlphaConcaveOn.integrableOn_Ioi_rpow_mul_of_continuousOn {α p : ℝ} {g : ℝ → ℝ}
    (hg : IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) g) (hcont : ContinuousOn g (Set.Ici (0 : ℝ)))
    (hint : IntegrableOn g (Set.Ici (0 : ℝ))) (hp : 0 < p) :
    IntegrableOn (fun t ↦ p * t ^ (p - 1) * g t) (Set.Ioi (0 : ℝ)) := by
  set M := sSup (Set.Ici (0 : ℝ) ∩ Function.support g)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.mono (fun _ ht ↦ ht.1) : ContinuousOn g (Set.Icc 0 M))
  exact integrableOn_Ioi_rpow_mul_of_bound hg hint hp fun t ht ↦
    (le_abs_self (g t)).trans (by simpa [Real.norm_eq_abs] using hB t ht)

end OneDimensionalRay

section ModelCones

section ClampedRpow
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Raising any nonnegative concave function `φ` on `s` to `1 / α` (`0 < α`) yields an
$\alpha$-concave function on `s`. -/
theorem isAlphaConcaveOn_rpow_inv {α : ℝ} {s : Set E} {φ : E → ℝ} (hα : 0 < α)
    (hnn : ∀ x ∈ s, 0 ≤ φ x) (hφ : ConcaveOn ℝ s φ) :
    IsAlphaConcaveOn α s (fun x ↦ (φ x) ^ (1 / α)) := by
  refine isAlphaConcaveOn_of_concaveOn hα (fun x hx ↦ Real.rpow_nonneg (hnn x hx) (1 / α))
    (hφ.congr fun x hx ↦ ?_)
  exact (by rw [← Real.rpow_mul (hnn x hx), one_div_mul_cancel hα.ne', Real.rpow_one] :
    (φ x ^ (1 / α)) ^ α = φ x).symm

/-- Clamping any concave function `φ` at `0` and raising to `1 / α` (`0 < α`) produces an
$\alpha$-concave function `x ↦ (max 0 (φ x)) ^ (1 / α)` on `s`. -/
theorem isAlphaConcaveOn_max_zero_rpow {α : ℝ} {s : Set E} {φ : E → ℝ} (hα : 0 < α)
    (hφ : ConcaveOn ℝ s φ) : IsAlphaConcaveOn α s (fun x ↦ (max 0 (φ x)) ^ (1 / α)) := by
  rw [isAlphaConcaveOn_iff_of_convex hφ.1]
  refine ⟨hα, fun _ _ ↦ Real.rpow_nonneg (le_max_left 0 _) (1 / α),
    fun x hx hfx y hy hfy a b ha hb hab ↦ ?_⟩
  have hpos_of : ∀ z : E, 0 < (max 0 (φ z)) ^ (1 / α) → 0 < φ z := fun z hz ↦ by
    by_contra hnp; push Not at hnp
    rw [max_eq_left hnp, Real.zero_rpow (one_div_pos.mpr hα).ne'] at hz; exact lt_irrefl 0 hz
  have hφx := hpos_of x hfx; have hφy := hpos_of y hfy
  have hlin : a * φ x + b * φ y ≤ φ (a • x + b • y) := by
    simpa only [smul_eq_mul] using hφ.2 hx hy ha hb hab
  have hc_nn : 0 ≤ φ (a • x + b • y) :=
    (add_nonneg (mul_nonneg ha hφx.le) (mul_nonneg hb hφy.le)).trans hlin
  rw [max_eq_right hφx.le, max_eq_right hφy.le, max_eq_right hc_nn,
    ← Real.rpow_mul hφx.le, ← Real.rpow_mul hφy.le, ← Real.rpow_mul hc_nn,
    one_div_mul_cancel hα.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one]
  exact hlin
end ClampedRpow

private lemma concaveOn_one_sub_div {s : Set ℝ} (hs : Convex ℝ s) (M : ℝ) :
    ConcaveOn ℝ s (fun t : ℝ ↦ 1 - t / M) :=
  ⟨hs, fun x _ y _ a b _ _ hab ↦ by
    simp only [smul_eq_mul]
    have : a * (1 - x / M) + b * (1 - y / M) - (1 - (a * x + b * y) / M) = a + b - 1 := by ring
    linarith⟩

/-- The 1D model cone-power profile `(Set.Icc 0 M).indicator (fun t ↦ (1 - t / M) ^ (1 / α))` is
globally $\alpha$-concave on `ℝ` for every `0 < α` and `0 < M`. -/
theorem isAlphaConcave_indicator_Icc_cone {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    IsAlphaConcave α ((Set.Icc 0 M).indicator (fun t : ℝ ↦ (1 - t / M) ^ (1 / α))) :=
  isAlphaConcave_indicator_iff.mpr <| isAlphaConcaveOn_rpow_inv hα
    (fun _ ht ↦ sub_nonneg.mpr ((div_le_one hM).mpr ht.2))
    (concaveOn_one_sub_div (convex_Icc 0 M) M)

/-- On `[0, ∞)`, `t ↦ (max 0 (1 - t / M)) ^ (1 / α)` is $\alpha$-concave for `0 < α, M : ℝ`. -/
theorem isAlphaConcaveOn_Ici_max_sub_div {α : ℝ} (hα : 0 < α) (M : ℝ) :
    IsAlphaConcaveOn α (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ (max 0 (1 - t / M)) ^ (1 / α)) :=
  isAlphaConcaveOn_max_zero_rpow hα (concaveOn_one_sub_div (convex_Ici 0) M)

section GaugeCone
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma concaveOn_one_sub_gauge {L : Set E} (hL : Convex ℝ L) (habs : Absorbent ℝ L) :
    ConcaveOn ℝ Set.univ (fun x ↦ 1 - gauge L x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hle : gauge L (a • x + b • y) ≤ a * gauge L x + b * gauge L y :=
    (gauge_add_le hL habs _ _).trans_eq (by
      rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul])
  simp only [smul_eq_mul]; linarith

/-- Higher-dimensional cone-power model on an arbitrary convex absorbent set `L`:
`L.indicator (fun x ↦ c * (1 - gauge L x) ^ (1 / α))` is globally $\alpha$-concave for `0 < α`
and `0 ≤ c`. -/
theorem isAlphaConcave_indicator_gauge_cone {L : Set E} (hL : Convex ℝ L) (habs : Absorbent ℝ L)
    {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    IsAlphaConcave α (L.indicator fun x ↦ c * (1 - gauge L x) ^ (1 / α)) := by
  have h1 : IsAlphaConcave α (L.indicator fun x ↦ (1 - gauge L x) ^ (1 / α)) :=
    isAlphaConcave_indicator_iff.mpr <| isAlphaConcaveOn_rpow_inv hα
      (fun _ hx ↦ sub_nonneg.mpr (gauge_le_of_mem zero_le_one (by rw [one_smul]; exact hx)))
      ((concaveOn_one_sub_gauge hL habs).subset (subset_univ L) hL)
  have heq : (fun x ↦ c * L.indicator (fun x ↦ (1 - gauge L x) ^ (1 / α)) x) =
      L.indicator (fun x ↦ c * (1 - gauge L x) ^ (1 / α)) := by
    ext x; by_cases hx : x ∈ L <;> simp [hx]
  exact heq ▸ h1.const_mul hc

/-- Clamped Minkowski-gauge cone-power model: `x ↦ c * (max 0 (1 - gauge L x)) ^ (1 / α)` is
globally $\alpha$-concave for any convex absorbent set `L`, `0 < α`, and `0 ≤ c`. -/
theorem isAlphaConcave_max_sub_gauge_cone {L : Set E} (hL : Convex ℝ L) (habs : Absorbent ℝ L)
    {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    IsAlphaConcave α (fun x ↦ c * (max 0 (1 - gauge L x)) ^ (1 / α)) :=
  (isAlphaConcave_iff_isAlphaConcaveOn_univ.mpr <|
    isAlphaConcaveOn_max_zero_rpow hα (concaveOn_one_sub_gauge hL habs)).const_mul hc
end GaugeCone

end ModelCones

section Witnesses

/-- Positive witness on `ℝ`: `x ↦ (max 0 (1 - |x|)) ^ (1 / α)` is globally $\alpha$-concave. -/
theorem isAlphaConcave_max_one_sub_abs_rpow {α : ℝ} (hα : 0 < α) :
    IsAlphaConcave α (fun x : ℝ ↦ (max 0 (1 - |x|)) ^ (1 / α)) := by
  refine isAlphaConcave_iff_isAlphaConcaveOn_univ.mpr <|
    isAlphaConcaveOn_max_zero_rpow hα ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  simp only [smul_eq_mul]; linarith

/-- Positive witness on `ℝ`: the indicator of `[0, 1]` is globally $\alpha$-concave for `0 < α`. -/
theorem isAlphaConcave_indicator_Icc_zero_one {α : ℝ} (hα : 0 < α) :
    IsAlphaConcave α ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) :=
  isAlphaConcave_indicator_const (convex_Icc 0 1) hα zero_le_one

/-- Negative witness on `ℝ`: `x ↦ x ^ 2` is not globally $\alpha$-concave for any `α : ℝ`. -/
theorem not_isAlphaConcave_sq (α : ℝ) : ¬ IsAlphaConcave α (fun x : ℝ ↦ x ^ 2) := by
  intro hf
  have h := hf.apply_rpow_le (x := (-1 : ℝ)) (y := (1 : ℝ)) (by norm_num) (by norm_num)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 by norm_num] at h
  simp [hf.alpha_pos.ne'] at h; norm_num at h

/-- Negative witness on `ℝ`: `x ↦ Real.exp (-x)` is not globally $\alpha$-concave for any `α`. -/
theorem not_isAlphaConcave_exp_neg (α : ℝ) : ¬ IsAlphaConcave α (fun x : ℝ ↦ Real.exp (-x)) := by
  intro hf
  have hα := hf.alpha_pos
  have h := hf.apply_rpow_le (x := -(1 / α)) (y := 1 / α) (Real.exp_pos _) (Real.exp_pos _)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • (-(1 / α)) + (1 / 2 : ℝ) • (1 / α) = 0 by ring, neg_zero, Real.exp_zero,
    Real.one_rpow, neg_neg, ← Real.exp_mul, ← Real.exp_mul, one_div_mul_cancel hα.ne', neg_mul,
    one_div_mul_cancel hα.ne'] at h
  have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne : Real.exp 1 ≠ 1 := fun heq ↦ by have := congrArg Real.log heq; simp at this
  have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith [Real.exp_pos 1, Real.exp_pos (-1)]

/-- Separation witness between `TauCeti.LogConcave` and `Convex.IsAlphaConcave`. -/
theorem logConcave_exp_neg_not_isAlphaConcave :
    TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) ∧
      ∀ α : ℝ, ¬ IsAlphaConcave α (fun x : ℝ ↦ Real.exp (-x)) :=
  ⟨TauCeti.logConcave_ofReal_exp_iff.mpr (convexOn_id convex_univ).neg,
    not_isAlphaConcave_exp_neg⟩

/-- Negative witness against degenerate `α = 0`: `IsAlphaConcaveOn 0` fails even for `1`. -/
theorem not_isAlphaConcaveOn_zero_const_one :
    ¬ IsAlphaConcaveOn 0 Set.univ (fun _ : ℝ ↦ (1 : ℝ)) :=
  not_isAlphaConcaveOn_of_nonpos le_rfl Set.univ (fun _ : ℝ ↦ (1 : ℝ))

/-- Hierarchy-sharpness witness on `ℝ`: `x ↦ (max 0 (1 - |x|)) ^ 2` is `(1 / 2)`-concave but not
`1`-concave. -/
theorem isAlphaConcave_half_not_one_sq_tent :
    IsAlphaConcave (1 / 2 : ℝ) (fun x : ℝ ↦ (max 0 (1 - |x|)) ^ 2) ∧
      ¬ IsAlphaConcave (1 : ℝ) (fun x : ℝ ↦ (max 0 (1 - |x|)) ^ 2) := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · have h := isAlphaConcave_max_one_sub_abs_rpow (α := 1 / 2) (by norm_num)
    have heq : (fun x : ℝ ↦ (max 0 (1 - |x|)) ^ (1 / (1 / 2 : ℝ))) =
        fun x : ℝ ↦ (max 0 (1 - |x|)) ^ (2 : ℕ) := by
      ext x; rw [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, ← Real.rpow_natCast]; norm_cast
    rwa [heq] at h
  · have h := hf.apply_rpow_le (x := (0 : ℝ)) (y := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h

end Witnesses

end Convex
