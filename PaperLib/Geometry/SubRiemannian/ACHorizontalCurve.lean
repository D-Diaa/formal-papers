/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.VectorBundle.Riemannian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Absolutely Continuous Horizontal Curves and Subbundle Metrics

Chart-independent absolutely continuous curves `AC([a, b]; M)` on a `C¹` manifold without boundary,
almost-everywhere horizontal curves for a tangent distribution `D ⊆ TM`, sub-Riemannian speed and
length for a `Bundle.RiemannianMetric` on `D`, length minimizers, chart characterizations,
equivalence with `AbsolutelyContinuousOnInterval` on normed model spaces, and invariance under `C¹`
partial and global diffeomorphisms (`namespace PaperLib.Manifold`). All results are proved under
standard Lean axioms.

## Main declarations

- `PaperLib.Manifold.IsAbsContCurveOn`, `PaperLib.Manifold.isAbsContCurveOn_iff_extChartAt`,
  `PaperLib.Manifold.isAbsContCurveOn_iff_of_mapsTo_extChartAt`,
  `PaperLib.Manifold.IsAbsContCurveOn.glue`.
- `PaperLib.Manifold.IsAEHorizontalCurveOn`, `PaperLib.Manifold.IsAEHorizontalCurveOn.glue`,
  `PaperLib.Manifold.subRiemannianSpeed`, `PaperLib.Manifold.subRiemannianLength`,
  `PaperLib.Manifold.IsSubRiemannianMinimizerOn`, `PaperLib.Manifold.IsSubRiemannianMinimizerOn.le`,
  `PaperLib.Manifold.IsSubRiemannianMinimizerOn.isAEHorizontalCurveOn`,
  `PaperLib.Manifold.IsSubRiemannianMinimizerOn.intervalIntegrable`,
  `PaperLib.Manifold.IsSubRiemannianMinimizerOn.length_le`.
- `PaperLib.Manifold.isAbsContCurveOn_model_iff`,
  `PaperLib.Manifold.isAEHorizontalCurveOn_model_iff`,
  `PaperLib.Manifold.isAbsContCurveOn_comp_partialDiffeomorph_iff`,
  `PaperLib.Manifold.isAEHorizontalCurveOn_comp_partialDiffeomorph_iff`,
  `PaperLib.Manifold.subRiemannianLength_comp_partialDiffeomorph`,
  `PaperLib.Manifold.pullbackSubbundleMetric`, `PaperLib.Manifold.pullbackSubbundleMetric_inner`.
-/

public section

open Bundle ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace PaperLib.Manifold

section PrivateHelpers

private lemma exists_subdivision_mapsTo_of_continuousOn
    {M : Type*} [TopologicalSpace M] {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) {P : Set M → Prop}
    (hcov : ∀ x ∈ γ '' Icc a b, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ P U) :
    ∃ (N : ℕ) (s : Fin (N + 1) → ℝ), Monotone s ∧ s 0 = a ∧ s (Fin.last N) = b ∧
      ∀ i : Fin N, ∃ U : Set M, IsOpen U ∧ MapsTo γ (Icc (s i.castSucc) (s i.succ)) U ∧ P U := by
  classical
  have hball : ∀ t : Icc a b, ∃ U : Set M, IsOpen U ∧ P U ∧
      ∃ r > 0, MapsTo γ (Metric.ball t.1 r ∩ Icc a b) U := fun t ↦ by
    obtain ⟨U, hU, hxt, hPU⟩ := hcov (γ t.1) ⟨t.1, t.2, rfl⟩
    obtain ⟨r, hr, hsub⟩ :=
      Metric.mem_nhdsWithin_iff.mp ((hγ t.1 t.2).preimage_mem_nhdsWithin (hU.mem_nhds hxt))
    exact ⟨U, hU, hPU, r, hr, fun _ hs ↦ hsub hs⟩
  choose U hU_open hU_P r hr_pos hr_maps using hball
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    lebesgue_number_lemma_of_metric (c := fun t : Icc a b ↦ Metric.ball t.1 (r t))
      isCompact_Icc (fun _ ↦ Metric.isOpen_ball)
      (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hr_pos ⟨t, ht⟩)⟩)
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact ⟨0, fun _ ↦ a, fun _ _ _ ↦ le_rfl, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  · have hba : 0 < b - a := sub_pos.mpr hab_lt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hδ_pos hba)
    set N : ℕ := m + 1; set h : ℝ := (b - a) / (N : ℝ)
    have hN : (0 : ℝ) < N := by positivity
    have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN.ne'
    have hh_lt : h < δ := by
      have hm' : (1 : ℝ) / N < δ / (b - a) := by simpa [N] using hm
      have hmul := mul_lt_mul_of_pos_right hm' hba
      rwa [one_div_mul_eq_div, div_mul_cancel₀ _ hba.ne'] at hmul
    let s : Fin (N + 1) → ℝ := fun k ↦ a + (k.val : ℝ) * h
    have hs_mem : ∀ k : Fin (N + 1), s k ∈ Icc a b := fun k ↦ by
      have hk : (k.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have hmul : (k.val : ℝ) * h ≤ (N : ℝ) * h :=
        mul_le_mul_of_nonneg_right hk (div_pos hba hN).le
      exact ⟨by dsimp only [s]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val, div_pos hba hN],
        by dsimp only [s]; linarith⟩
    refine ⟨N, s, fun i j hij ↦ add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hij) (div_pos hba hN).le) a,
      by simp [s], by dsimp only [s]; rw [Fin.val_last, hNh]; ring, fun i ↦ ?_⟩
    obtain ⟨t₀, ht₀⟩ := hδ (s i.castSucc) (hs_mem i.castSucc)
    refine ⟨U t₀, hU_open t₀, fun u hu ↦ hr_maps t₀ ⟨ht₀ ?_,
      (hs_mem i.castSucc).1.trans hu.1, hu.2.trans (hs_mem i.succ).2⟩, hU_P t₀⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    have hdiff : s i.succ - s i.castSucc = h := by
      dsimp only [s]; rw [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    linarith [hu.2]

private lemma uIcc_cell_subset {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Monotone s) (hs0 : s 0 = a) (hsN : s (Fin.last N) = b) (hab : a ≤ b) (i : Fin N) :
    uIcc (s i.castSucc) (s i.succ) ⊆ uIcc a b := by
  rw [uIcc_of_le (hs i.castSucc_le_succ), uIcc_of_le hab]
  exact fun _ ht ↦ ⟨hs0 ▸ (hs (Fin.zero_le _)).trans ht.1,
    ht.2.trans ((hs (Fin.le_last _)).trans hsN.le)⟩

private lemma ae_mem_Ioo_of_mem_uIoc (a b : ℝ) :
    ∀ᵐ t, t ∈ uIoc a b → t ∈ Ioo (min a b) (max a b) :=
  (volume.ae_ne (max a b)).mono fun _ ht hmem ↦ ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩

private lemma eventuallyEq_of_eqOn_uIcc {α : Type*} {f g : ℝ → α} {a b t : ℝ}
    (h : EqOn f g (uIcc a b)) (ht : t ∈ Ioo (min a b) (max a b)) : f =ᶠ[𝓝 t] g :=
  eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦ h (Ioo_subset_Icc_self hs)
end PrivateHelpers

/-! ### Absolutely Continuous and A.E. Horizontal Curves on Manifolds -/
section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {γ γ' : ℝ → M} {a b c d : ℝ}

/-- A curve `γ : ℝ → M` is *absolutely continuous on `uIcc a b`* (`γ ∈ AC([a, b]; M)`) if it is
continuous on `uIcc a b` and `t ↦ I (e (γ t))` is absolutely continuous on every subinterval
`uIcc c d ⊆ uIcc a b` mapped into `e.source`, for every chart `e ∈ atlas H M`. -/
def IsAbsContCurveOn (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ContinuousOn γ (uIcc a b) ∧
    ∀ e ∈ atlas H M, ∀ c d, uIcc c d ⊆ uIcc a b → MapsTo γ (uIcc c d) e.source →
      AbsolutelyContinuousOnInterval (fun t ↦ I (e (γ t))) c d

/-- Characterization of `PaperLib.Manifold.IsAbsContCurveOn`. -/
@[grind =]
theorem isAbsContCurveOn_iff :
    IsAbsContCurveOn I γ a b ↔
      ContinuousOn γ (uIcc a b) ∧
        ∀ e ∈ atlas H M, ∀ c d, uIcc c d ⊆ uIcc a b → MapsTo γ (uIcc c d) e.source →
          AbsolutelyContinuousOnInterval (fun t ↦ I (e (γ t))) c d := by rfl

/-- Every curve in `PaperLib.Manifold.IsAbsContCurveOn I γ a b` is continuous on `uIcc a b`. -/
theorem IsAbsContCurveOn.continuousOn (hγ : IsAbsContCurveOn I γ a b) :
    ContinuousOn γ (uIcc a b) := hγ.1

/-- Composing an absolutely continuous curve with `extChartAt I x₀` on a subinterval mapped into
the chart source produces an `AbsolutelyContinuousOnInterval` curve in `E`. -/
theorem IsAbsContCurveOn.comp_extChartAt (hγ : IsAbsContCurveOn I γ a b) (x₀ : M)
    (hcd : uIcc c d ⊆ uIcc a b) (hmap : MapsTo γ (uIcc c d) (extChartAt I x₀).source) :
    AbsolutelyContinuousOnInterval (extChartAt I x₀ ∘ γ) c d := by
  have hmap' : MapsTo γ (uIcc c d) (chartAt H x₀).source := by
    simpa only [extChartAt_source] using hmap
  simpa only [Function.comp_def, extChartAt_coe] using
    hγ.2 (chartAt H x₀) (chart_mem_atlas H x₀) c d hcd hmap'

/-- Monotonicity of `PaperLib.Manifold.IsAbsContCurveOn` under interval inclusion. -/
theorem IsAbsContCurveOn.mono (hγ : IsAbsContCurveOn I γ a b) (hcd : uIcc c d ⊆ uIcc a b) :
    IsAbsContCurveOn I γ c d :=
  ⟨hγ.1.mono hcd, fun e he u v huv hmap ↦ hγ.2 e he u v (huv.trans hcd) hmap⟩

/-- Symmetry of `PaperLib.Manifold.IsAbsContCurveOn` in the interval endpoints. -/
theorem IsAbsContCurveOn.symm (hγ : IsAbsContCurveOn I γ a b) : IsAbsContCurveOn I γ b a :=
  hγ.mono (by rw [uIcc_comm])

/-- Congruence of `PaperLib.Manifold.IsAbsContCurveOn` for curves agreeing on `uIcc a b`. -/
theorem IsAbsContCurveOn.congr (hγ : IsAbsContCurveOn I γ a b) (hEq : EqOn γ γ' (uIcc a b)) :
    IsAbsContCurveOn I γ' a b :=
  ⟨hγ.1.congr fun _ ht ↦ (hEq ht).symm, fun e he u v huv hmap ↦
    (hγ.2 e he u v huv fun _ ht ↦ by rw [hEq (huv ht)]; exact hmap ht).congr
      fun _ ht ↦ by dsimp only; rw [hEq (huv ht)]⟩

/-- Every curve is vacuously absolutely continuous on a degenerate singleton interval `[a, a]`. -/
@[simp]
theorem isAbsContCurveOn_refl (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (a : ℝ) :
    IsAbsContCurveOn I γ a a := by
  refine ⟨by rw [uIcc_self]; exact continuousOn_singleton γ a, fun _ _ c d hcd _ ↦ ?_⟩
  rw [uIcc_self] at hcd
  have hc : c = a := hcd left_mem_uIcc; have hd : d = a := hcd right_mem_uIcc
  subst hc hd; exact .refl _ _

/-- Absolute continuity on `[a, c]` and `[c, b]` implies absolute continuity on `[a, b]`. -/
theorem IsAbsContCurveOn.trans (h₁ : IsAbsContCurveOn I γ a c) (h₂ : IsAbsContCurveOn I γ c b)
    (hac : a ≤ c) (hcb : c ≤ b) : IsAbsContCurveOn I γ a b := by
  have hab : a ≤ b := hac.trans hcb
  refine ⟨by
    rw [uIcc_of_le hab, ← Icc_union_Icc_eq_Icc hac hcb]
    exact (uIcc_of_le hac ▸ h₁.1).union_of_isClosed (uIcc_of_le hcb ▸ h₂.1)
      isClosed_Icc isClosed_Icc, fun e he u v huv hmap ↦ ?_⟩
  wlog huv_le : u ≤ v generalizing u v
  · exact (this v u (by rwa [uIcc_comm]) (by rwa [uIcc_comm]) (le_of_not_ge huv_le)).symm
  rw [uIcc_of_le huv_le, uIcc_of_le hab] at huv; rw [uIcc_of_le huv_le] at hmap
  by_cases hvc : v ≤ c
  · have hs : uIcc u v ⊆ uIcc a c := by
      rw [uIcc_of_le huv_le, uIcc_of_le hac]; exact fun _ ht ↦ ⟨(huv ht).1, ht.2.trans hvc⟩
    exact h₁.2 e he u v hs (by rwa [uIcc_of_le huv_le])
  · by_cases hcu : c ≤ u
    · have hs : uIcc u v ⊆ uIcc c b := by
        rw [uIcc_of_le huv_le, uIcc_of_le hcb]; exact fun _ ht ↦ ⟨hcu.trans ht.1, (huv ht).2⟩
      exact h₂.2 e he u v hs (by rwa [uIcc_of_le huv_le])
    · have huc : u ≤ c := (not_le.mp hcu).le; have hcv : c ≤ v := (not_le.mp hvc).le
      have hs₁ : uIcc u c ⊆ uIcc a c := by
        rw [uIcc_of_le huc, uIcc_of_le hac]; exact fun _ ht ↦ ⟨(huv ⟨ht.1, ht.2.trans hcv⟩).1, ht.2⟩
      have hs₂ : uIcc c v ⊆ uIcc c b := by
        rw [uIcc_of_le hcv, uIcc_of_le hcb]; exact fun _ ht ↦ ⟨ht.1, (huv ⟨huc.trans ht.1, ht.2⟩).2⟩
      exact (h₁.2 e he u c hs₁
        (by rw [uIcc_of_le huc]; exact fun _ ht ↦ hmap ⟨ht.1, ht.2.trans hcv⟩)).trans
        (h₂.2 e he c v hs₂ (by rw [uIcc_of_le hcv]; exact fun _ ht ↦ hmap ⟨huc.trans ht.1, ht.2⟩))

/-- Gluing two absolutely continuous curves agreeing at `c` gives an absolutely continuous curve. -/
theorem IsAbsContCurveOn.glue {γ₁ γ₂ : ℝ → M} (h₁ : IsAbsContCurveOn I γ₁ a c)
    (h₂ : IsAbsContCurveOn I γ₂ c b) (hac : a ≤ c) (hcb : c ≤ b) (hc : γ₁ c = γ₂ c) :
    IsAbsContCurveOn I (fun t ↦ if t ≤ c then γ₁ t else γ₂ t) a b :=
  (h₁.congr fun _ ht ↦ by rw [uIcc_of_le hac] at ht; simp [ht.2]).trans
    (h₂.congr fun _ ht ↦ by
      rw [uIcc_of_le hcb] at ht; rcases ht.1.eq_or_lt with rfl | hlt
      · simp [hc]
      · simp [not_le.mpr hlt]) hac hcb

/-- A curve `γ : ℝ → M` is *almost everywhere horizontal on `uIcc a b`* for `D` if it is absolutely
continuous on `uIcc a b` and for a.e. `t ∈ uIoc a b`, `γ` is differentiable at `t` with velocity
`mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t)`. -/
def IsAEHorizontalCurveOn (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsAbsContCurveOn I γ a b ∧
    ∀ᵐ t, t ∈ uIoc a b → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t)

/-- Characterization of `PaperLib.Manifold.IsAEHorizontalCurveOn`. -/
@[grind =]
theorem isAEHorizontalCurveOn_iff :
    IsAEHorizontalCurveOn I D γ a b ↔
      IsAbsContCurveOn I γ a b ∧
        ∀ᵐ t, t ∈ uIoc a b →
          MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t) := by rfl

/-- Every a.e. horizontal curve is absolutely continuous on `uIcc a b`. -/
theorem IsAEHorizontalCurveOn.isAbsContCurveOn (hγ : IsAEHorizontalCurveOn I D γ a b) :
    IsAbsContCurveOn I γ a b := hγ.1

/-- Almost-everywhere differentiability and horizontality of `IsAEHorizontalCurveOn`. -/
theorem IsAEHorizontalCurveOn.ae_horizontal (hγ : IsAEHorizontalCurveOn I D γ a b) :
    ∀ᵐ t, t ∈ uIoc a b → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t) :=
  hγ.2

/-- Monotonicity of `PaperLib.Manifold.IsAEHorizontalCurveOn` under interval inclusion. -/
theorem IsAEHorizontalCurveOn.mono (hγ : IsAEHorizontalCurveOn I D γ a b)
    (hcd : uIcc c d ⊆ uIcc a b) : IsAEHorizontalCurveOn I D γ c d :=
  ⟨hγ.1.mono hcd, hγ.2.mono fun _ ht hmem ↦ ht (uIoc_subset_uIoc_of_uIcc_subset_uIcc hcd hmem)⟩

/-- Symmetry of `PaperLib.Manifold.IsAEHorizontalCurveOn` in the interval endpoints. -/
theorem IsAEHorizontalCurveOn.symm (hγ : IsAEHorizontalCurveOn I D γ a b) :
    IsAEHorizontalCurveOn I D γ b a := hγ.mono (by rw [uIcc_comm])

private lemma mem_D_of_eventuallyEq {f₁ f₂ : ℝ → M} {t : ℝ}
    (hgerm : f₁ =ᶠ[𝓝 t] f₂) (hhor : mfderiv 𝓘(ℝ, ℝ) I f₂ t 1 ∈ D (f₂ t)) :
    mfderiv 𝓘(ℝ, ℝ) I f₁ t 1 ∈ D (f₁ t) := by
  rw [hgerm.mfderiv_eq]; exact hgerm.eq_of_nhds.symm ▸ hhor

/-- Congruence of `PaperLib.Manifold.IsAEHorizontalCurveOn` for curves agreeing on `uIcc a b`. -/
theorem IsAEHorizontalCurveOn.congr (hγ : IsAEHorizontalCurveOn I D γ a b)
    (hEq : EqOn γ γ' (uIcc a b)) : IsAEHorizontalCurveOn I D γ' a b := by
  refine ⟨hγ.1.congr hEq, ?_⟩
  filter_upwards [hγ.2, ae_mem_Ioo_of_mem_uIoc a b] with t ht hIoo hmem
  have hgerm : γ' =ᶠ[𝓝 t] γ := (eventuallyEq_of_eqOn_uIcc hEq (hIoo hmem)).symm
  exact ⟨(ht hmem).1.congr_of_eventuallyEq hgerm, mem_D_of_eventuallyEq hgerm (ht hmem).2⟩

/-- Every curve is vacuously a.e. horizontal on a degenerate singleton interval `[a, a]`. -/
@[simp]
theorem isAEHorizontalCurveOn_refl (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (γ : ℝ → M) (a : ℝ) :
    IsAEHorizontalCurveOn I D γ a a := ⟨isAbsContCurveOn_refl I γ a, by simp⟩

/-- Concatenation of `PaperLib.Manifold.IsAEHorizontalCurveOn` across adjacent intervals `[a, c]`
and `[c, b]`. -/
theorem IsAEHorizontalCurveOn.trans (h₁ : IsAEHorizontalCurveOn I D γ a c)
    (h₂ : IsAEHorizontalCurveOn I D γ c b) (hac : a ≤ c) (hcb : c ≤ b) :
    IsAEHorizontalCurveOn I D γ a b := by
  refine ⟨h₁.1.trans h₂.1 hac hcb, ?_⟩
  filter_upwards [h₁.2, h₂.2] with t ht₁ ht₂ hmem
  rw [uIoc_of_le (hac.trans hcb), ← Ioc_union_Ioc_eq_Ioc hac hcb] at hmem
  rcases hmem with h | h
  · exact ht₁ (by rwa [uIoc_of_le hac])
  · exact ht₂ (by rwa [uIoc_of_le hcb])

/-- Gluing two a.e. horizontal curves agreeing at `c` gives an a.e. horizontal curve on `[a, b]`. -/
theorem IsAEHorizontalCurveOn.glue {γ₁ γ₂ : ℝ → M} (h₁ : IsAEHorizontalCurveOn I D γ₁ a c)
    (h₂ : IsAEHorizontalCurveOn I D γ₂ c b) (hac : a ≤ c) (hcb : c ≤ b) (hc : γ₁ c = γ₂ c) :
    IsAEHorizontalCurveOn I D (fun t ↦ if t ≤ c then γ₁ t else γ₂ t) a b :=
  (h₁.congr fun _ ht ↦ by rw [uIcc_of_le hac] at ht; simp [ht.2]).trans
    (h₂.congr fun _ ht ↦ by
      rw [uIcc_of_le hcb] at ht; rcases ht.1.eq_or_lt with rfl | hlt
      · simp [hc]
      · simp [not_le.mpr hlt]) hac hcb

/-- Pointwise sub-Riemannian speed `‖γ'(t)‖_{D_{γ(t)}, g}` of `γ` with respect to a subbundle metric
`g : Bundle.RiemannianMetric (fun x : M ↦ D x)`, equal to `0` when the velocity is not in `D`. -/
def subRiemannianSpeed (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (g : Bundle.RiemannianMetric (fun x : M ↦ D x)) (γ : ℝ → M) (t : ℝ) : ℝ :=
  let _ := Classical.propDecidable (mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t))
  if h : mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t) then
    Real.sqrt (g.inner (γ t) ⟨mfderiv 𝓘(ℝ, ℝ) I γ t 1, h⟩ ⟨mfderiv 𝓘(ℝ, ℝ) I γ t 1, h⟩)
  else 0

/-- Definitional unfolding of `PaperLib.Manifold.subRiemannianSpeed`. -/
lemma subRiemannianSpeed_def (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (g : Bundle.RiemannianMetric (fun x : M ↦ D x)) (γ : ℝ → M) (t : ℝ) :
    subRiemannianSpeed I D g γ t =
      let _ := Classical.propDecidable (mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t))
      if h : mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t) then
        Real.sqrt (g.inner (γ t) ⟨mfderiv 𝓘(ℝ, ℝ) I γ t 1, h⟩ ⟨mfderiv 𝓘(ℝ, ℝ) I γ t 1, h⟩)
      else 0 := by rfl

/-- Evaluation of `PaperLib.Manifold.subRiemannianSpeed` when the velocity belongs to
`D (γ t)`. -/
theorem subRiemannianSpeed_of_mem {g : Bundle.RiemannianMetric (fun x : M ↦ D x)} {t : ℝ}
    (h : mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t)) :
    subRiemannianSpeed I D g γ t =
      Real.sqrt (g.inner (γ t) ⟨mfderiv 𝓘(ℝ, ℝ) I γ t 1, h⟩ ⟨mfderiv 𝓘(ℝ, ℝ) I γ t 1, h⟩) := by
  classical
  simp [subRiemannianSpeed, h]

/-- Evaluation of `PaperLib.Manifold.subRiemannianSpeed` to `0` when the velocity lies outside
`D (γ t)`. -/
theorem subRiemannianSpeed_of_not_mem {g : Bundle.RiemannianMetric (fun x : M ↦ D x)} {t : ℝ}
    (h : mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∉ D (γ t)) : subRiemannianSpeed I D g γ t = 0 := by
  classical
  simp [subRiemannianSpeed, h]

/-- Nonnegativity of `PaperLib.Manifold.subRiemannianSpeed`. -/
theorem subRiemannianSpeed_nonneg (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (g : Bundle.RiemannianMetric (fun x : M ↦ D x)) (γ : ℝ → M) (t : ℝ) :
    0 ≤ subRiemannianSpeed I D g γ t := by
  classical
  by_cases h : mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t)
  · rw [subRiemannianSpeed_of_mem h]; exact Real.sqrt_nonneg _
  · rw [subRiemannianSpeed_of_not_mem h]

/-- At any parameter `t` where `γ` is not manifold-differentiable, `subRiemannianSpeed` is `0`. -/
theorem subRiemannianSpeed_of_not_mdifferentiableAt
    {g : Bundle.RiemannianMetric (fun x : M ↦ D x)} {t : ℝ}
    (h : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) : subRiemannianSpeed I D g γ t = 0 := by
  have hz : mfderiv 𝓘(ℝ, ℝ) I γ t 1 = 0 := by simp [mfderiv_zero_of_not_mdifferentiableAt h]
  have hm : mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t) := by rw [hz]; exact Submodule.zero_mem _
  rw [subRiemannianSpeed_of_mem hm]
  have hv : (⟨mfderiv 𝓘(ℝ, ℝ) I γ t 1, hm⟩ : D (γ t)) = 0 := Subtype.ext hz
  simp [hv]

/-- The oriented sub-Riemannian length `∫ t in a..b, subRiemannianSpeed I D g γ t` of `γ` from
`a` to `b`. -/
def subRiemannianLength (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (g : Bundle.RiemannianMetric (fun x : M ↦ D x)) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, subRiemannianSpeed I D g γ t

/-- Definitional unfolding of `PaperLib.Manifold.subRiemannianLength`. -/
lemma subRiemannianLength_def (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (g : Bundle.RiemannianMetric (fun x : M ↦ D x)) (γ : ℝ → M) (a b : ℝ) :
    subRiemannianLength I D g γ a b = ∫ t in a..b, subRiemannianSpeed I D g γ t := by rfl

/-- Nonnegativity of `PaperLib.Manifold.subRiemannianLength` when `a ≤ b`. -/
theorem subRiemannianLength_nonneg (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (g : Bundle.RiemannianMetric (fun x : M ↦ D x)) (γ : ℝ → M) (hab : a ≤ b) :
    0 ≤ subRiemannianLength I D g γ a b :=
  intervalIntegral.integral_nonneg hab fun t _ ↦ subRiemannianSpeed_nonneg I D g γ t

/-- Sub-Riemannian length over a degenerate singleton interval `[a, a]` is `0`. -/
@[simp]
theorem subRiemannianLength_self (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (g : Bundle.RiemannianMetric (fun x : M ↦ D x)) (γ : ℝ → M) (a : ℝ) :
    subRiemannianLength I D g γ a a = 0 := intervalIntegral.integral_same

/-- Congruence of `PaperLib.Manifold.subRiemannianLength` for curves agreeing on `uIcc a b`. -/
theorem subRiemannianLength_congr {g : Bundle.RiemannianMetric (fun x : M ↦ D x)}
    (hEq : EqOn γ γ' (uIcc a b)) :
    subRiemannianLength I D g γ a b = subRiemannianLength I D g γ' a b := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_mem_uIoc a b] with t hIoo hmem
  have hf : γ =ᶠ[𝓝 t] γ' := eventuallyEq_of_eqOn_uIcc hEq (hIoo hmem)
  by_cases h : mfderiv 𝓘(ℝ, ℝ) I γ' t 1 ∈ D (γ' t)
  · have h' : mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∈ D (γ t) := mem_D_of_eventuallyEq hf h
    rw [subRiemannianSpeed_of_mem h', subRiemannianSpeed_of_mem h]; congr 1
    have h1 : (mfderiv 𝓘(ℝ, ℝ) I γ t 1 : E) = (mfderiv 𝓘(ℝ, ℝ) I γ' t 1 : E) := by
      have hfm := hf.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)
      exact congrArg (fun L ↦ (L 1 : E)) hfm
    have hpair : ∀ (x y : M) (hxy : x = y) (u v : E) (huv : u = v) (hu : u ∈ D x)
        (hv : v ∈ D y), g.inner x ⟨u, hu⟩ ⟨u, hu⟩ = g.inner y ⟨v, hv⟩ ⟨v, hv⟩ := by
      rintro x _ rfl u _ rfl hu hv; rfl
    exact hpair (γ t) (γ' t) hf.eq_of_nhds _ _ h1 h' h
  · have h' : mfderiv 𝓘(ℝ, ℝ) I γ t 1 ∉ D (γ t) :=
      fun hh ↦ h (mem_D_of_eventuallyEq hf.symm hh)
    rw [subRiemannianSpeed_of_not_mem h', subRiemannianSpeed_of_not_mem h]

/-- A curve `γ` is a *sub-Riemannian length minimizer on `[a, b]`* if `a ≤ b`, `γ` is a.e.
horizontal on `[a, b]` with interval-integrable sub-Riemannian speed, and
`subRiemannianLength I D g γ a b ≤ subRiemannianLength I D g σ a b` for every a.e. horizontal curve
`σ` on `[a, b]` with interval-integrable sub-Riemannian speed and matching endpoints `σ a = γ a`
and `σ b = γ b`. -/
def IsSubRiemannianMinimizerOn (I : ModelWithCorners ℝ E H)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (g : Bundle.RiemannianMetric (fun x : M ↦ D x)) (γ : ℝ → M) (a b : ℝ) : Prop :=
  a ≤ b ∧ IsAEHorizontalCurveOn I D γ a b ∧
    IntervalIntegrable (subRiemannianSpeed I D g γ) volume a b ∧
    ∀ σ : ℝ → M, IsAEHorizontalCurveOn I D σ a b →
      IntervalIntegrable (subRiemannianSpeed I D g σ) volume a b →
      σ a = γ a → σ b = γ b →
      subRiemannianLength I D g γ a b ≤ subRiemannianLength I D g σ a b

/-- Characterization of `PaperLib.Manifold.IsSubRiemannianMinimizerOn`. -/
@[grind =]
theorem isSubRiemannianMinimizerOn_iff {g : Bundle.RiemannianMetric (fun x : M ↦ D x)} :
    IsSubRiemannianMinimizerOn I D g γ a b ↔
      a ≤ b ∧ IsAEHorizontalCurveOn I D γ a b ∧
        IntervalIntegrable (subRiemannianSpeed I D g γ) volume a b ∧
        ∀ σ : ℝ → M, IsAEHorizontalCurveOn I D σ a b →
          IntervalIntegrable (subRiemannianSpeed I D g σ) volume a b →
          σ a = γ a → σ b = γ b →
          subRiemannianLength I D g γ a b ≤ subRiemannianLength I D g σ a b := by rfl

/-- A sub-Riemannian length minimizer on `[a, b]` has ordered endpoints `a ≤ b`. -/
theorem IsSubRiemannianMinimizerOn.le {g : Bundle.RiemannianMetric (fun x : M ↦ D x)}
    (hγ : IsSubRiemannianMinimizerOn I D g γ a b) : a ≤ b := hγ.1

/-- Every sub-Riemannian length minimizer on `[a, b]` is a.e. horizontal on `[a, b]`. -/
theorem IsSubRiemannianMinimizerOn.isAEHorizontalCurveOn
    {g : Bundle.RiemannianMetric (fun x : M ↦ D x)}
    (hγ : IsSubRiemannianMinimizerOn I D g γ a b) : IsAEHorizontalCurveOn I D γ a b := hγ.2.1

/-- The sub-Riemannian speed of a length minimizer on `[a, b]` is interval integrable on
`a..b`. -/
theorem IsSubRiemannianMinimizerOn.intervalIntegrable
    {g : Bundle.RiemannianMetric (fun x : M ↦ D x)}
    (hγ : IsSubRiemannianMinimizerOn I D g γ a b) :
    IntervalIntegrable (subRiemannianSpeed I D g γ) volume a b := hγ.2.2.1

/-- Length comparison for a sub-Riemannian length minimizer against any integrable a.e. horizontal
competitor with matching endpoints. -/
theorem IsSubRiemannianMinimizerOn.length_le
    {g : Bundle.RiemannianMetric (fun x : M ↦ D x)}
    (hγ : IsSubRiemannianMinimizerOn I D g γ a b) {σ : ℝ → M}
    (hσ : IsAEHorizontalCurveOn I D σ a b)
    (hσ_int : IntervalIntegrable (subRiemannianSpeed I D g σ) volume a b)
    (hσa : σ a = γ a) (hσb : σ b = γ b) :
    subRiemannianLength I D g γ a b ≤ subRiemannianLength I D g σ a b :=
  hγ.2.2.2 σ hσ hσ_int hσa hσb

end BasicDefs

/-! ### Chart Characterizations and `C¹` Composition -/

section ChartCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [I.Boundaryless]
  {γ : ℝ → M} {a b : ℝ}

private lemma contMDiffAt_extend_symm_of_mem_atlas
    {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) {y : E} (hy : y ∈ (e.extend I).target) :
    ContMDiffAt 𝓘(ℝ, E) I 1 (e.extend I).symm y := by
  have hopen : IsOpen (I '' e.target) := by
    rw [I.image_eq]
    exact (I.continuous_symm.isOpen_preimage _ e.open_target).inter
      (by rw [I.range_eq_univ]; exact isOpen_univ)
  exact (contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas he)).contMDiffAt
    (hopen.mem_nhds (by rwa [OpenPartialHomeomorph.extend_target, ← I.image_eq] at hy))

/-- A curve staying inside an atlas chart `e` on a boundaryless `C¹` manifold is absolutely
continuous iff `t ↦ I (e (γ t))` is `AbsolutelyContinuousOnInterval`. -/
theorem isAbsContCurveOn_iff_of_mapsTo_chart {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M)
    (hmap : MapsTo γ (uIcc a b) e.source) :
    IsAbsContCurveOn I γ a b ↔ AbsolutelyContinuousOnInterval (fun t ↦ I (e (γ t))) a b := by
  refine ⟨fun hγ ↦ hγ.2 e he a b subset_rfl hmap, fun hAC ↦ ?_⟩
  have hcont : ContinuousOn γ (uIcc a b) := by
    have hsymm : ContinuousOn (e.extend I).symm (e.extend I).target := fun y hy ↦
      (contMDiffAt_extend_symm_of_mem_atlas he hy).continuousAt.continuousWithinAt
    refine (hsymm.comp hAC.continuousOn fun t ht ↦
      (e.extend I).map_source (by simpa [OpenPartialHomeomorph.extend_source] using hmap ht)).congr
        fun t ht ↦ ((e.extend I).left_inv
          (by simpa [OpenPartialHomeomorph.extend_source] using hmap ht)).symm
  refine ⟨hcont, fun e' he' c d hcd hmap' ↦ ?_⟩
  have hφ : ∀ y ∈ (fun t ↦ I (e (γ t))) '' uIcc c d,
      ContDiffAt ℝ 1 (e'.extend I ∘ (e.extend I).symm) y := by
    rintro y ⟨t, ht, rfl⟩
    have hts : γ t ∈ (e.extend I).source := by
      simpa [OpenPartialHomeomorph.extend_source] using hmap (hcd ht)
    have hleft : (e.extend I).symm (I (e (γ t))) = γ t := by
      have := (e.extend I).left_inv hts; rwa [OpenPartialHomeomorph.extend_coe] at this
    exact contMDiffAt_iff_contDiffAt.mp
      ((by rw [hleft]; exact e'.contMDiffAt_extend (IsManifold.subset_maximalAtlas he') (hmap' ht)
        : ContMDiffAt I 𝓘(ℝ, E) 1 (e'.extend I) ((e.extend I).symm (I (e (γ t))))).comp _
          (contMDiffAt_extend_symm_of_mem_atlas he
            (by simpa [OpenPartialHomeomorph.extend_coe] using (e.extend I).map_source hts)))
  exact ((hAC.mono hcd).comp_of_contDiffAt hφ).congr fun t ht ↦ by
    have hts : γ t ∈ (e.extend I).source := by
      simpa [OpenPartialHomeomorph.extend_source] using hmap (hcd ht)
    have hleft : (e.extend I).symm (I (e (γ t))) = γ t := by
      have := (e.extend I).left_inv hts; rwa [OpenPartialHomeomorph.extend_coe] at this
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, hleft]

/-- A curve staying inside `(extChartAt I x₀).source` on a boundaryless `C¹` manifold is
absolutely continuous iff `extChartAt I x₀ ∘ γ` is `AbsolutelyContinuousOnInterval`. -/
theorem isAbsContCurveOn_iff_of_mapsTo_extChartAt (x₀ : M)
    (hmap : MapsTo γ (uIcc a b) (extChartAt I x₀).source) :
    IsAbsContCurveOn I γ a b ↔ AbsolutelyContinuousOnInterval (extChartAt I x₀ ∘ γ) a b := by
  simpa only [Function.comp_def, extChartAt_coe] using
    isAbsContCurveOn_iff_of_mapsTo_chart (I := I) (chart_mem_atlas H x₀)
      (by simpa only [extChartAt_source] using hmap)

/-- Chart characterization of `PaperLib.Manifold.IsAbsContCurveOn` via `extChartAt` on a
boundaryless `C¹` manifold. -/
theorem isAbsContCurveOn_iff_extChartAt :
    IsAbsContCurveOn I γ a b ↔
      ContinuousOn γ (uIcc a b) ∧
        ∀ x₀ : M, ∀ c d, uIcc c d ⊆ uIcc a b → MapsTo γ (uIcc c d) (extChartAt I x₀).source →
          AbsolutelyContinuousOnInterval (extChartAt I x₀ ∘ γ) c d := by
  refine ⟨fun hγ ↦ ⟨hγ.1, fun x₀ c d hcd hmap ↦ hγ.comp_extChartAt x₀ hcd hmap⟩,
    fun ⟨hcont, hext⟩ ↦ ⟨hcont, fun e he c d hcd hmap ↦ ?_⟩⟩
  wlog hle : c ≤ d generalizing c d
  · exact (this d c (by rwa [uIcc_comm]) (by rwa [uIcc_comm]) (le_of_not_ge hle)).symm
  obtain ⟨N, s, hs_mono, hs0, hsN, hcells⟩ :=
    exists_subdivision_mapsTo_of_continuousOn hle
      ((hcont.mono hcd).mono (by rw [uIcc_of_le hle]))
      (P := fun U ↦ ∃ x₀ : M, U = (extChartAt I x₀).source)
      (fun x _ ↦ ⟨(extChartAt I x).source, isOpen_extChartAt_source x,
        mem_extChartAt_source x, x, rfl⟩)
  have hsub_all : AbsolutelyContinuousOnInterval (fun t ↦ I (e (γ t))) (s 0) (s (Fin.last N)) :=
    AbsolutelyContinuousOnInterval.of_subdivision fun i : Fin N ↦ by
      obtain ⟨U, _, hUmap, x₀, rfl⟩ := hcells i
      have hsub := uIcc_cell_subset hs_mono hs0 hsN hle i
      have hUmap' : MapsTo γ (uIcc (s i.castSucc) (s i.succ)) (extChartAt I x₀).source := by
        rwa [uIcc_of_le (hs_mono i.castSucc_le_succ)]
      exact ((isAbsContCurveOn_iff_of_mapsTo_extChartAt x₀ hUmap').mpr
        (hext x₀ _ _ (hsub.trans hcd) hUmap')).2 e he _ _ subset_rfl (hmap.mono_left hsub)
  rwa [hs0, hsN] at hsub_all

/-- Post-composing an absolutely continuous manifold curve with a `C¹` map on an open set containing
its image preserves absolute continuity. -/
theorem IsAbsContCurveOn.comp_contMDiffOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {f : M → N} {U : Set M} (hγ : IsAbsContCurveOn I γ a b)
    (hU : IsOpen U) (hmap : MapsTo γ (uIcc a b) U) (hf : ContMDiffOn I J 1 f U) :
    IsAbsContCurveOn J (f ∘ γ) a b := by
  refine ⟨hf.continuousOn.comp hγ.1 hmap, fun e he c d hcd hmap_e ↦ ?_⟩
  wlog hle : c ≤ d generalizing c d
  · exact (this d c (by rwa [uIcc_comm]) (by rwa [uIcc_comm]) (le_of_not_ge hle)).symm
  obtain ⟨N₀, s, hs_mono, hs0, hsN, hcells⟩ :=
    exists_subdivision_mapsTo_of_continuousOn hle
      ((hγ.1.mono hcd).mono (by rw [uIcc_of_le hle]))
      (P := fun V ↦ ∃ x₀ : M, V = (extChartAt I x₀).source)
      (fun x _ ↦ ⟨(extChartAt I x).source, isOpen_extChartAt_source x,
        mem_extChartAt_source x, x, rfl⟩)
  have hsub_all : AbsolutelyContinuousOnInterval (fun t ↦ J (e (f (γ t))))
      (s 0) (s (Fin.last N₀)) :=
    AbsolutelyContinuousOnInterval.of_subdivision fun i : Fin N₀ ↦ by
      obtain ⟨V, _, hVmap, x₀, rfl⟩ := hcells i
      have hsub := uIcc_cell_subset hs_mono hs0 hsN hle i
      have hVmap' : MapsTo γ (uIcc (s i.castSucc) (s i.succ)) (extChartAt I x₀).source := by
        rwa [uIcc_of_le (hs_mono i.castSucc_le_succ)]
      have hφ : ∀ y ∈ (extChartAt I x₀ ∘ γ) '' uIcc (s i.castSucc) (s i.succ),
          ContDiffAt ℝ 1 (e.extend J ∘ f ∘ (extChartAt I x₀).symm) y := by
        rintro y ⟨t, ht, rfl⟩
        have hts := hVmap' ht; have hleft := (extChartAt I x₀).left_inv hts
        have h1 := contMDiffAt_extend_symm_of_mem_atlas (chart_mem_atlas H x₀)
          ((extChartAt I x₀).map_source hts)
        have h2 : ContMDiffAt I J 1 f ((extChartAt I x₀).symm (extChartAt I x₀ (γ t))) := by
          rw [hleft]; exact (hf _ (hmap (hcd (hsub ht)))).contMDiffAt
            (hU.mem_nhds (hmap (hcd (hsub ht))))
        have h3 : ContMDiffAt J 𝓘(ℝ, F) 1 (e.extend J)
            (f ((extChartAt I x₀).symm (extChartAt I x₀ (γ t)))) := by
          rw [hleft]; exact e.contMDiffAt_extend (IsManifold.subset_maximalAtlas he)
            (hmap_e (hsub ht))
        exact contMDiffAt_iff_contDiffAt.mp
          (h3.comp (extChartAt I x₀ (γ t)) (h2.comp (extChartAt I x₀ (γ t)) h1))
      exact ((hγ.comp_extChartAt x₀ (hsub.trans hcd) hVmap').comp_of_contDiffAt hφ).congr
        fun t ht ↦ by
          simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe]
          rw [(extChartAt I x₀).left_inv (hVmap' ht)]
  rwa [hs0, hsN] at hsub_all

end ChartCharacterization

/-! ### Model-Space Equivalence and Diffeomorphism Invariance -/

section ModelAndDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a normed space `E` with `𝓘(ℝ, E)`, `IsAbsContCurveOn` coincides with
`AbsolutelyContinuousOnInterval`. -/
theorem isAbsContCurveOn_model_iff {γ : ℝ → E} {a b : ℝ} :
    IsAbsContCurveOn 𝓘(ℝ, E) γ a b ↔ AbsolutelyContinuousOnInterval γ a b := by
  refine ⟨fun hγ ↦ hγ.2 (OpenPartialHomeomorph.refl E) (chartedSpaceSelf_atlas.mpr rfl) a b
      subset_rfl (mapsTo_univ _ _), fun hγ ↦ ⟨hγ.continuousOn, fun e he c d hcd _ ↦ ?_⟩⟩
  have he_eq : e = OpenPartialHomeomorph.refl E := chartedSpaceSelf_atlas.mp he
  subst he_eq; simpa using hγ.mono hcd

/-- On a finite-dimensional real normed space `E`, `IsAEHorizontalCurveOn 𝓘(ℝ, E) D γ a b` holds
iff `γ` is `AbsolutelyContinuousOnInterval` and `deriv γ t ∈ D (γ t)` a.e. on `uIoc a b`. -/
theorem isAEHorizontalCurveOn_model_iff [FiniteDimensional ℝ E]
    {D : ∀ x : E, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {γ : ℝ → E} {a b : ℝ} :
    IsAEHorizontalCurveOn 𝓘(ℝ, E) D γ a b ↔
      AbsolutelyContinuousOnInterval γ a b ∧ ∀ᵐ t, t ∈ uIoc a b → deriv γ t ∈ D (γ t) := by
  have hmf : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 = deriv γ t := fun t ↦ by
    have h1 := TauCeti.Manifold.curveVelocity_eq_deriv (𝕜 := ℝ) (γ := γ) (t := t)
    rwa [TauCeti.Manifold.curveVelocity_apply] at h1
  refine ⟨fun ⟨hAC, hhor⟩ ↦ ⟨isAbsContCurveOn_model_iff.mp hAC,
      hhor.mono fun t ht hmem ↦ by have h := (ht hmem).2; rw [hmf t] at h; exact h⟩,
    fun ⟨hAC, hhor⟩ ↦ ⟨isAbsContCurveOn_model_iff.mpr hAC, ?_⟩⟩
  filter_upwards [hAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc, hhor]
    with t hdiff hmem_D hmem
  refine ⟨mdifferentiableAt_iff_differentiableAt.mpr (hdiff (uIoc_subset_uIcc hmem)), ?_⟩
  rw [hmf t]; exact hmem_D hmem

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A `C¹` partial diffeomorphism preserves and reflects chart-independent absolute continuity of
curves remaining in its source. -/
theorem isAbsContCurveOn_comp_partialDiffeomorph_iff
    [IsManifold I 1 M] [I.Boundaryless] [IsManifold J 1 N] [J.Boundaryless]
    {n : WithTop ℕ∞} (Φ : PartialDiffeomorph J I N M n) (hn : 1 ≤ n)
    {γ : ℝ → N} {a b : ℝ} (hγ : MapsTo γ (uIcc a b) Φ.source) :
    IsAbsContCurveOn I (Φ ∘ γ) a b ↔ IsAbsContCurveOn J γ a b :=
  ⟨fun hΦγ ↦ (hΦγ.comp_contMDiffOn Φ.open_target (fun _ ht ↦ Φ.map_source (hγ ht))
      (Φ.symm.contMDiffOn.of_le hn)).congr fun _ ht ↦ Φ.left_inv (hγ ht),
    fun hAC ↦ hAC.comp_contMDiffOn Φ.open_source hγ (Φ.contMDiffOn.of_le hn)⟩

/-- A `C¹` partial diffeomorphism preserves and reflects a.e. horizontality under pullback of the
distribution. -/
theorem isAEHorizontalCurveOn_comp_partialDiffeomorph_iff
    [IsManifold I 1 M] [I.Boundaryless] [IsManifold J 1 N] [J.Boundaryless]
    {n : WithTop ℕ∞} (Φ : PartialDiffeomorph J I N M n) (hn : 1 ≤ n)
    {D : ∀ y : M, Submodule ℝ (TangentSpace I y)}
    {γ : ℝ → N} {a b : ℝ} (hγ : MapsTo γ (uIcc a b) Φ.source) :
    IsAEHorizontalCurveOn I D (Φ ∘ γ) a b ↔
      IsAEHorizontalCurveOn J
        (fun x ↦ (D (Φ x)).comap (mfderiv J I Φ x).toLinearMap) γ a b := by
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : WithTop ℕ∞) < 1) hn)
  rw [isAEHorizontalCurveOn_iff, isAEHorizontalCurveOn_iff,
    isAbsContCurveOn_comp_partialDiffeomorph_iff Φ hn hγ]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, ae_mem_Ioo_of_mem_uIoc a b] with t ht hIoo hmem
    have hIO := hIoo hmem; have hts : γ t ∈ Φ.source := hγ (Ioo_subset_Icc_self hIO)
    obtain ⟨hdiff_comp, hmem_D⟩ := ht hmem
    have hgerm : Φ.symm ∘ (Φ ∘ γ) =ᶠ[𝓝 t] γ :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hIO) fun _ hs ↦
        Φ.left_inv (hγ (Ioo_subset_Icc_self hs))
    have hdiff_γ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ t :=
      ((Φ.symm.mdifferentiableAt hn0 (Φ.map_source hts)).comp t hdiff_comp).congr_of_eventuallyEq
        hgerm.symm
    refine ⟨hdiff_γ, ?_⟩
    rw [Submodule.mem_comap, coe_coe]
    rw [mfderiv_comp t (Φ.mdifferentiableAt hn0 hts) hdiff_γ, comp_apply] at hmem_D; exact hmem_D
  · filter_upwards [h, ae_mem_Ioo_of_mem_uIoc a b] with t ht hIoo hmem
    have hts : γ t ∈ Φ.source := hγ (Ioo_subset_Icc_self (hIoo hmem))
    obtain ⟨hdiff_γ, hmem_pb⟩ := ht hmem; have hΦ_diff := Φ.mdifferentiableAt hn0 hts
    refine ⟨hΦ_diff.comp t hdiff_γ, ?_⟩
    rw [Submodule.mem_comap, coe_coe] at hmem_pb
    rw [mfderiv_comp t hΦ_diff hdiff_γ, comp_apply]; exact hmem_pb

/-- A `C¹` partial diffeomorphism preserves sub-Riemannian length whenever the source metric agrees
with the pullback of the target metric on `Φ.source`. -/
theorem subRiemannianLength_comp_partialDiffeomorph
    {n : WithTop ℕ∞} (Φ : PartialDiffeomorph J I N M n) (hn : 1 ≤ n)
    {D : ∀ y : M, Submodule ℝ (TangentSpace I y)}
    (g : Bundle.RiemannianMetric (fun y : M ↦ D y))
    (gN : Bundle.RiemannianMetric
      (fun x : N ↦ (D (Φ x)).comap (mfderiv J I Φ x).toLinearMap))
    (hg : ∀ x ∈ Φ.source, ∀ v w,
      gN.inner x v w =
        g.inner (Φ x) ⟨mfderiv J I Φ x v.1, v.2⟩ ⟨mfderiv J I Φ x w.1, w.2⟩)
    {γ : ℝ → N} {a b : ℝ} (hγ : MapsTo γ (uIcc a b) Φ.source) :
    subRiemannianLength J
      (fun x ↦ (D (Φ x)).comap (mfderiv J I Φ x).toLinearMap) gN γ a b =
    subRiemannianLength I D g (Φ ∘ γ) a b := by
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : WithTop ℕ∞) < 1) hn)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_mem_uIoc a b] with t hIoo hmem
  have hIO := hIoo hmem; have hts : γ t ∈ Φ.source := hγ (Ioo_subset_Icc_self hIO)
  by_cases hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) J γ t
  · have hchain : mfderiv 𝓘(ℝ, ℝ) I (Φ ∘ γ) t 1 =
        mfderiv J I Φ (γ t) (mfderiv 𝓘(ℝ, ℝ) J γ t 1) := by
      rw [mfderiv_comp t (Φ.mdifferentiableAt hn0 hts) hdiff, comp_apply]
    by_cases hpb : mfderiv 𝓘(ℝ, ℝ) J γ t 1 ∈
        (D (Φ (γ t))).comap (mfderiv J I Φ (γ t)).toLinearMap
    · have hD : mfderiv 𝓘(ℝ, ℝ) I (Φ ∘ γ) t 1 ∈ D (Φ (γ t)) := by rw [hchain]; exact hpb
      rw [subRiemannianSpeed_of_mem hpb, subRiemannianSpeed_of_mem hD, hg (γ t) hts]
      congr 1; simp only [Function.comp_apply, hchain]
    · have hD : mfderiv 𝓘(ℝ, ℝ) I (Φ ∘ γ) t 1 ∉ D (Φ (γ t)) := by rw [hchain]; exact hpb
      rw [subRiemannianSpeed_of_not_mem hpb, subRiemannianSpeed_of_not_mem hD]
  · have hndiff : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (Φ ∘ γ) t := fun hcomp ↦ by
      have hgerm : Φ.symm ∘ (Φ ∘ γ) =ᶠ[𝓝 t] γ :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hIO) fun _ hs ↦
          Φ.left_inv (hγ (Ioo_subset_Icc_self hs))
      exact hdiff (((Φ.symm.mdifferentiableAt hn0 (Φ.map_source hts)).comp t hcomp
        ).congr_of_eventuallyEq hgerm.symm)
    rw [subRiemannianSpeed_of_not_mdifferentiableAt hdiff,
      subRiemannianSpeed_of_not_mdifferentiableAt hndiff]

private def pullbackSubbundleEquiv {n : WithTop ℕ∞} (Φ : N ≃ₘ^n⟮J, I⟯ M) (hn : 1 ≤ n)
    (D : ∀ y : M, Submodule ℝ (TangentSpace I y)) (x : N) :
    ↥((D (Φ x)).comap (mfderiv J I Φ x).toLinearMap) ≃L[ℝ] ↥(D (Φ x)) :=
  ContinuousLinearEquiv.equivOfInverse
    (((mfderiv J I Φ x).comp (Submodule.subtypeL _)).codRestrict (D (Φ x)) fun v ↦ v.2)
    (((mfderiv I J Φ.symm (Φ x)).comp (Submodule.subtypeL _)).codRestrict _ fun u ↦ by
      change mfderiv J I Φ x (mfderiv I J Φ.symm (Φ x) u.1) ∈ D (Φ x)
      rw [Φ.mfderiv_apply_mfderiv_symm_apply (zero_lt_one.trans_le hn).ne' x u.1]; exact u.2)
    (fun v ↦ Subtype.ext
      (Φ.mfderiv_symm_apply_mfderiv_apply (zero_lt_one.trans_le hn).ne' x v.1))
    (fun u ↦ Subtype.ext
      (Φ.mfderiv_apply_mfderiv_symm_apply (zero_lt_one.trans_le hn).ne' x u.1))

/-- Pullback of a subbundle `Bundle.RiemannianMetric` along a global `C¹` diffeomorphism. -/
def pullbackSubbundleMetric {n : WithTop ℕ∞} (Φ : N ≃ₘ^n⟮J, I⟯ M) (hn : 1 ≤ n)
    (D : ∀ y : M, Submodule ℝ (TangentSpace I y))
    (g : Bundle.RiemannianMetric (fun y : M ↦ D y)) :
    Bundle.RiemannianMetric (fun x : N ↦ (D (Φ x)).comap (mfderiv J I Φ x).toLinearMap) :=
  Bundle.RiemannianMetric.mk
    (fun x ↦ (pullbackSubbundleEquiv Φ hn D x).symm.arrowCongr
      ((pullbackSubbundleEquiv Φ hn D x).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
      (g.inner (Φ x)))
    (fun x v w ↦ by
      simpa using
        g.symm (Φ x) (pullbackSubbundleEquiv Φ hn D x v) (pullbackSubbundleEquiv Φ hn D x w))
    (fun x v hv ↦ by
      simpa using g.pos (Φ x) (pullbackSubbundleEquiv Φ hn D x v) fun h0 ↦
        hv ((pullbackSubbundleEquiv Φ hn D x).injective (by simpa using h0)))
    (fun x ↦ by
      have hg0 : ContinuousAt (fun u : ↥(D (Φ x)) ↦ g.inner (Φ x) u u)
          (pullbackSubbundleEquiv Φ hn D x 0) := by
        rw [map_zero]; exact g.continuousAt (Φ x)
      have hc : ContinuousAt (fun v ↦ g.inner (Φ x)
          (pullbackSubbundleEquiv Φ hn D x v) (pullbackSubbundleEquiv Φ hn D x v)) 0 :=
        hg0.comp ((pullbackSubbundleEquiv Φ hn D x).continuous.continuousAt (x := 0))
      simpa using hc)
    (fun x ↦ by
      have hset : {v : ↥((D (Φ x)).comap (mfderiv J I Φ x).toLinearMap) |
          ((pullbackSubbundleEquiv Φ hn D x).symm.arrowCongr
            ((pullbackSubbundleEquiv Φ hn D x).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
            (g.inner (Φ x))) v v < 1} =
          (pullbackSubbundleEquiv Φ hn D x).symm ''
            {u : ↥(D (Φ x)) | g.inner (Φ x) u u < 1} := by
        ext v; simp only [mem_ofPred_eq, ContinuousLinearEquiv.arrowCongr_apply,
          ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_apply, mem_image]
        exact ⟨fun hv ↦ ⟨pullbackSubbundleEquiv Φ hn D x v, hv,
            (pullbackSubbundleEquiv Φ hn D x).symm_apply_apply v⟩,
          fun ⟨u, hu, hvu⟩ ↦ by rwa [← hvu, (pullbackSubbundleEquiv Φ hn D x).apply_symm_apply]⟩
      rw [hset]
      exact (g.isVonNBounded (Φ x)).image
        (pullbackSubbundleEquiv Φ hn D x).symm.toContinuousLinearMap)

/-- Fiberwise inner product of `PaperLib.Manifold.pullbackSubbundleMetric`. -/
@[simp]
theorem pullbackSubbundleMetric_inner {n : WithTop ℕ∞} (Φ : N ≃ₘ^n⟮J, I⟯ M) (hn : 1 ≤ n)
    (D : ∀ y : M, Submodule ℝ (TangentSpace I y))
    (g : Bundle.RiemannianMetric (fun y : M ↦ D y))
    (x : N) (v w : (D (Φ x)).comap (mfderiv J I Φ x).toLinearMap) :
    (pullbackSubbundleMetric Φ hn D g).inner x v w =
      g.inner (Φ x) ⟨mfderiv J I Φ x v.1, v.2⟩ ⟨mfderiv J I Φ x w.1, w.2⟩ := by
  simp [pullbackSubbundleMetric, pullbackSubbundleEquiv]; rfl

end ModelAndDiffeomorph

example :
    ∃ (D : ∀ x : ℝ × ℝ, Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x))
      (g : Bundle.RiemannianMetric (fun x : ℝ × ℝ ↦ D x)) (γ : ℝ → ℝ × ℝ),
      (∀ x, D x ≠ ⊥ ∧ D x ≠ ⊤) ∧ γ 0 ≠ γ 1 ∧
      IsSubRiemannianMinimizerOn 𝓘(ℝ, ℝ × ℝ) D g γ 0 1 ∧
      subRiemannianLength 𝓘(ℝ, ℝ × ℝ) D g γ 0 1 = 1 := by
  let D : ∀ x : ℝ × ℝ, Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
    fun _ ↦ Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}
  let toR (x : ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ) x → ℝ × ℝ := id
  let proj1 (x : ℝ × ℝ) : D x →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun v ↦ (toR x v.1).1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_fst.comp continuous_subtype_val }
  let fromReal (x : ℝ × ℝ) : ℝ →L[ℝ] D x :=
    { toLinearMap :=
        { toFun := fun r ↦ ⟨r • ((1 : ℝ), (0 : ℝ)), Submodule.smul_mem _ r
            (Submodule.subset_span rfl)⟩
          map_add' := fun a b ↦ Subtype.ext (add_smul a b _)
          map_smul' := fun a b ↦ Subtype.ext (mul_smul a b _) }
      cont := (continuous_id.smul continuous_const).subtype_mk _ }
  have hretract : ∀ (x : ℝ × ℝ) (v : D x), fromReal x (proj1 x v) = v := fun x v ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
    apply Subtype.ext
    have hvc : toR x v.1 = (c, (0 : ℝ)) := hc.symm.trans (Prod.ext (mul_one c) (mul_zero c))
    have hproj : proj1 x v = c := congrArg Prod.fst hvc
    change (proj1 x v) • ((1 : ℝ), (0 : ℝ)) = toR x v.1
    rw [hproj, hvc]; ext <;> simp
  let innerD (x : ℝ × ℝ) := (proj1 x).smulRight (proj1 x)
  have hinner : ∀ x v w, innerD x v w = proj1 x v * proj1 x w := fun x v w ↦ by
    simp [innerD]
  let g0 : Bundle.RiemannianMetric (fun x : ℝ × ℝ ↦ D x) :=
    Bundle.RiemannianMetric.mk innerD
      (fun x v w ↦ by simp only [hinner]; exact mul_comm _ _)
      (fun x v hv ↦ by
        simp only [hinner]
        refine mul_self_pos.mpr fun h0 ↦ hv ?_
        calc v = fromReal x (proj1 x v) := (hretract x v).symm
          _ = fromReal x 0 := by rw [h0]
          _ = 0 := map_zero _)
      (fun x ↦ (((proj1 x).continuous.mul (proj1 x).continuous).congr
        fun v ↦ (hinner x v v).symm).continuousAt)
      (fun x ↦ by
        refine (((NormedSpace.isVonNBounded_iff ℝ).2
          (Metric.isBounded_ball (x := (0 : ℝ)) (r := 1))).image (fromReal x)).subset ?_
        intro v hv
        refine ⟨proj1 x v, ?_, hretract x v⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        have hsq : proj1 x v * proj1 x v < 1 := by simpa [hinner] using hv
        nlinarith [sq_abs (proj1 x v)])
  have hmf : ∀ (f : ℝ → ℝ × ℝ) (t : ℝ),
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) f t 1 = deriv f t := fun f t ↦ by
    have h1 := TauCeti.Manifold.curveVelocity_eq_deriv (𝕜 := ℝ) (γ := f) (t := t)
    rwa [TauCeti.Manifold.curveVelocity_apply] at h1
  let γ : ℝ → ℝ × ℝ := fun t ↦ (t, 0)
  have hγd : ∀ t : ℝ, deriv γ t = ((1 : ℝ), (0 : ℝ)) := fun t ↦
    (show HasDerivAt γ ((1 : ℝ), (0 : ℝ)) t from
      (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.hasDerivAt (x := t)).deriv
  have hγ_speed : ∀ t : ℝ, subRiemannianSpeed 𝓘(ℝ, ℝ × ℝ) D g0 γ t = 1 := fun t ↦ by
    have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t 1 ∈ D (γ t) := by
      rw [hmf γ t, hγd t]; exact Submodule.subset_span rfl
    rw [subRiemannianSpeed_of_mem hm]
    have hp : proj1 (γ t) ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t 1, hm⟩ = 1 := by
      change (toR (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ t 1)).1 = 1
      rw [hmf γ t, hγd t]; rfl
    change Real.sqrt (innerD (γ t) _ _) = 1
    rw [hinner, hp, mul_one, Real.sqrt_one]
  have hγ_len : subRiemannianLength 𝓘(ℝ, ℝ × ℝ) D g0 γ 0 1 = 1 := by
    simp [subRiemannianLength_def, hγ_speed]
  refine ⟨D, g0, γ, fun x ↦ ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩, ?_, ?_, hγ_len⟩
  · have hmem : ((1 : ℝ), (0 : ℝ)) ∈ (⊥ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x)) :=
      hbot ▸ Submodule.subset_span rfl
    have h10 : ((1 : ℝ), (0 : ℝ)) = 0 := hmem
    exact one_ne_zero (congrArg Prod.fst h10)
  · have hmem : ((0 : ℝ), (1 : ℝ)) ∈ Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} := by
      change ((0 : ℝ), (1 : ℝ)) ∈ D x
      rw [htop]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h01 : (0 : ℝ) = 1 := by simpa using congrArg Prod.snd hc
    exact zero_ne_one h01
  · intro h01; exact zero_ne_one (congrArg Prod.fst h01)
  · refine ⟨zero_le_one, ?_, ?_, ?_⟩
    · rw [isAEHorizontalCurveOn_model_iff]
      refine ⟨((LipschitzWith.id.prodMk (LipschitzWith.const (0 : ℝ))).lipschitzOnWith
          (s := uIcc 0 1)).absolutelyContinuousOnInterval,
        Eventually.of_forall fun t _ ↦ by rw [hγd t]; exact Submodule.subset_span rfl⟩
    · rw [show subRiemannianSpeed 𝓘(ℝ, ℝ × ℝ) D g0 γ = fun _ ↦ 1 from funext hγ_speed]
      exact intervalIntegrable_const
    · intro σ hσ hσ_int hσ0 hσ1
      rw [hγ_len]
      have hσm := isAEHorizontalCurveOn_model_iff.mp hσ
      have hσ_fst : AbsolutelyContinuousOnInterval (fun t ↦ (σ t).1) 0 1 :=
        (LipschitzWith.of_dist_le_mul (K := 1) (f := Prod.fst) fun x y ↦ by
          rw [NNReal.coe_one, one_mul, Prod.dist_eq]
          exact le_max_left _ _).comp_absolutelyContinuousOnInterval hσm.1
      have hae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
          deriv (fun u ↦ (σ u).1) t ≤ subRiemannianSpeed 𝓘(ℝ, ℝ × ℝ) D g0 σ t := by
        filter_upwards [hσm.1.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
          hσm.2] with t hdiff hhor hmem
        have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) σ t 1 ∈ D (σ t) := by
          rw [hmf σ t]; exact hhor hmem
        have hd1 : deriv (fun u ↦ (σ u).1) t = (toR (σ t) (deriv σ t)).1 :=
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := σ t)).comp_hasDerivAt t
            (hdiff (uIoc_subset_uIcc hmem)).hasDerivAt).deriv
        have hsp : subRiemannianSpeed 𝓘(ℝ, ℝ × ℝ) D g0 σ t = |(toR (σ t) (deriv σ t)).1| := by
          rw [subRiemannianSpeed_of_mem hm]
          have hp : proj1 (σ t) ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) σ t 1, hm⟩ =
              (toR (σ t) (deriv σ t)).1 := by
            change (toR (σ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) σ t 1)).1 = _
            rw [hmf σ t]; rfl
          change Real.sqrt (innerD (σ t) _ _) = _
          rw [hinner, hp, Real.sqrt_mul_self_eq_abs]
        rw [hd1, hsp]
        exact le_abs_self _
      have hae_icc : (deriv fun u ↦ (σ u).1) ≤ᵐ[volume.restrict (Icc 0 1)]
          subRiemannianSpeed 𝓘(ℝ, ℝ × ℝ) D g0 σ := by
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hae, volume.ae_ne (0 : ℝ)] with t ht h0 hmem
        exact ht (by rw [uIoc_of_le zero_le_one]; exact ⟨lt_of_le_of_ne hmem.1 h0.symm, hmem.2⟩)
      have hle := intervalIntegral.integral_mono_ae_restrict zero_le_one
        hσ_fst.intervalIntegrable_deriv hσ_int hae_icc
      rw [hσ_fst.integral_deriv_eq_sub, hσ0, hσ1] at hle
      simpa [γ, subRiemannianLength_def] using hle

end PaperLib.Manifold
