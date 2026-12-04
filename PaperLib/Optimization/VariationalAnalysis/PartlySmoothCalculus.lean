/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ManifoldIdentification

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.EReal.BigOperators
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Partial Smoothness Calculus and Product Submanifold Rules

Calculus rules, functional constructors, and separable `PiLp 2` product theorems for
`VariationalAnalysis.IsEmbeddedPartlySmoothAt`, `VariationalAnalysis.IsSubdiffContinuousAt`,
`VariationalAnalysis.IsProxRegularAt`, and `Manifold.IsEmbeddedSubmanifold`, proved under standard
Lean axioms (anchored in to
`\label{opt-va-psc-prop-submanifold-constructions}`, `\label{opt-va-psc-prop-calculus-rules}`,
`\label{opt-va-psc-prop-constructors}`, `\label{opt-va-psc-thm-separable-piLp}`).
-/

public section

open Filter Function Set
open scoped ContDiff InnerProductSpace Manifold Pointwise Topology

namespace VariationalAnalysis

section Helpers

private lemma ereal_finset_sum_ne_bot {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
    exact ⟨hf _ (Finset.mem_insert_self _ _), ih fun _ h ↦ hf _ (Finset.mem_insert_of_mem h)⟩

private lemma ereal_finset_sum_ne_top_iff {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊤ ↔ ∀ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ j ∈ s, f j ≠ ⊥ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.forall_mem_insert,
      EReal.add_ne_top_iff_ne_top₂ (hf _ (Finset.mem_insert_self _ _)) (ereal_finset_sum_ne_bot hs),
      ih hs]

private lemma ereal_finset_sum_toReal {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hb : ∀ i ∈ s, f i ≠ ⊥) (ht : ∀ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i).toReal = ∑ i ∈ s, (f i).toReal := by
  rw [show ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) from by
    rw [EReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun i hi ↦ (EReal.coe_toReal (ht i hi) (hb i hi)).symm,
    EReal.toReal_coe]

private lemma ereal_coe_mul_eq_bot_iff {c : ℝ} (hc : 0 < c) (z : EReal) :
    (c : EReal) * z = ⊥ ↔ z = ⊥ := by
  cases z <;> simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc, top_ne_bot,
    ← EReal.coe_mul]

private lemma ereal_coe_mul_eq_top_iff {c : ℝ} (hc : 0 < c) (z : EReal) :
    (c : EReal) * z = ⊤ ↔ z = ⊤ := by
  cases z <;> simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]

private lemma ereal_inv_mul_cancel {c : ℝ} (hc : 0 < c) (z : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * z) = z := by
  cases z <;> simp only [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.2 hc),
    EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc), ← EReal.coe_mul,
    inv_mul_cancel_left₀ hc.ne']

private lemma innerFrechetSubdiff_congr_nhds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : H → EReal} {x : H} (hfg : f =ᶠ[𝓝 x] g) :
    innerFrechetSubdiff f x = innerFrechetSubdiff g x := by
  ext v; simp only [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff, hfg.eq_of_nhds]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    eventually_congr (hfg.mono fun _ hy ↦ by rw [hy])

private lemma mem_frechetSubdiff_smul_of_pos {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x : E} {c : ℝ} (hc : 0 < c) {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ frechetSubdiff f x) : c • ξ ∈ frechetSubdiff (fun z ↦ (c : EReal) * f z) x := by
  rw [mem_frechetSubdiff_iff_exists_pos] at hξ ⊢
  refine ⟨mt (ereal_coe_mul_eq_bot_iff hc _).1 hξ.1, mt (ereal_coe_mul_eq_top_iff hc _).1 hξ.2.1,
    fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hξ.2.2 (ε / c) (div_pos hε hc); refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have h1 := hball y hy
  cases hfy : f y with
  | bot => rw [hfy] at h1; exact False.elim (not_le.2 (EReal.bot_lt_coe _) h1)
  | top => rw [EReal.coe_mul_top_of_pos hc]; exact le_top
  | coe s =>
    rw [hfy, EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.toReal_mul, EReal.toReal_coe, smul_apply,
      smul_eq_mul]
    have hm := mul_le_mul_of_nonneg_left h1 hc.le
    have heq : c * ((f x).toReal + ξ (y - x) - ε / c * ‖y - x‖) =
        c * (f x).toReal + c * ξ (y - x) - ε * ‖y - x‖ := by field_simp [hc.ne']
    linarith

private lemma innerFrechetSubdiff_smul_of_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x : H} {c : ℝ} (hc : 0 < c) :
    innerFrechetSubdiff (fun z ↦ (c : EReal) * f z) x = c • innerFrechetSubdiff f x := by
  have hiff : ∀ {ξ : H →L[ℝ] ℝ},
      ξ ∈ frechetSubdiff (fun z ↦ (c : EReal) * f z) x ↔ c⁻¹ • ξ ∈ frechetSubdiff f x := fun {ξ} ↦
    ⟨fun h ↦ by
      simpa only [ereal_inv_mul_cancel hc] using mem_frechetSubdiff_smul_of_pos (inv_pos.2 hc) h,
     fun h ↦ by simpa [smul_smul, mul_inv_cancel₀ hc.ne'] using mem_frechetSubdiff_smul_of_pos hc h⟩
  ext v; simp only [mem_innerFrechetSubdiff_iff, hiff, Set.mem_smul_set]
  exact ⟨fun hv ↦ ⟨c⁻¹ • v, by rwa [map_smul], smul_inv_smul₀ hc.ne' v⟩,
    by rintro ⟨w, hw, rfl⟩; simpa [map_smul, smul_smul, inv_mul_cancel₀ hc.ne'] using hw⟩

private lemma innerLimitingSubdiff_smul_of_pos' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x : H} {c : ℝ} (hc : 0 < c) :
    innerLimitingSubdiff (fun z ↦ (c : EReal) * f z) x = c • innerLimitingSubdiff f x := by
  have hdir : ∀ {g : H → EReal} {a : ℝ} (ha : 0 < a) {ζ : H →L[ℝ] ℝ},
      ζ ∈ limitingSubdiff g x → a • ζ ∈ limitingSubdiff (fun z ↦ (a : EReal) * g z) x := by
    rintro g a ha ζ ⟨hb, ht, u, η, hmem, hu, hval, hη⟩
    refine ⟨mt (ereal_coe_mul_eq_bot_iff ha _).1 hb, mt (ereal_coe_mul_eq_top_iff ha _).1 ht, u,
      fun n ↦ a • η n, fun n ↦ mem_frechetSubdiff_smul_of_pos ha (hmem n), hu, ?_, hη.const_smul a⟩
    rw [EReal.toReal_mul, EReal.toReal_coe]
    exact (hval.const_mul a).congr fun n ↦ by rw [EReal.toReal_mul, EReal.toReal_coe]
  have hiff : ∀ {ξ : H →L[ℝ] ℝ},
      ξ ∈ limitingSubdiff (fun z ↦ (c : EReal) * f z) x ↔ c⁻¹ • ξ ∈ limitingSubdiff f x :=
    fun {ξ} ↦ ⟨fun h ↦ by simpa only [ereal_inv_mul_cancel hc] using hdir (inv_pos.2 hc) h,
      fun h ↦ by simpa [smul_smul, mul_inv_cancel₀ hc.ne'] using hdir hc h⟩
  ext v; simp only [mem_innerLimitingSubdiff_iff, hiff, Set.mem_smul_set]
  exact ⟨fun hv ↦ ⟨c⁻¹ • v, by rwa [map_smul], smul_inv_smul₀ hc.ne' v⟩,
    by rintro ⟨w, hw, rfl⟩; simpa [map_smul, smul_smul, inv_mul_cancel₀ hc.ne'] using hw⟩

private lemma vectorSpan_smul_set_of_ne_zero {H : Type*} [AddCommGroup H] [Module ℝ H] (S : Set H)
    {c : ℝ} (hc : c ≠ 0) : vectorSpan ℝ (c • S) = vectorSpan ℝ S := by
  rw [vectorSpan_def, vectorSpan_def]
  refine le_antisymm (Submodule.span_le.2 fun z hz ↦ ?_) (Submodule.span_le.2 fun z hz ↦ ?_)
  · rcases Set.mem_vsub.1 hz with ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [vsub_eq_sub, ← smul_sub]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.vsub_mem_vsub hx hy))
  · rcases Set.mem_vsub.1 hz with ⟨x, hx, y, hy, rfl⟩
    rw [vsub_eq_sub, show x - y = c⁻¹ • (c • x - c • y) by
      rw [← smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]]
    exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span
      (Set.vsub_mem_vsub (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)))

private lemma frechetNormalCone_image_add_left {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x₀ : E) (S : Set E) (x : E) :
    frechetNormalCone ((fun y ↦ x₀ + y) '' S) (x₀ + x) = frechetNormalCone S x := by
  ext ξ; simp only [mem_frechetNormalCone_iff_exists_pos, mem_image]
  refine and_congr ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [add_left_cancel hyx] using hy,
      fun hx ↦ ⟨x, hx, rfl⟩⟩
    (forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_)
  refine ⟨fun h y hy hnorm ↦ ?_, fun h z ⟨y, hy, hzy⟩ hnorm ↦ ?_⟩
  · simpa [add_sub_add_left_eq_sub] using
      h (x₀ + y) ⟨y, hy, rfl⟩ (by simpa [add_sub_add_left_eq_sub] using hnorm)
  · subst hzy
    simpa [add_sub_add_left_eq_sub] using h y hy (by simpa [add_sub_add_left_eq_sub] using hnorm)

private lemma innerLimitingNormalCone_image_add_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x₀ : H) (S : Set H) (x : H) :
    innerLimitingNormalCone ((fun y ↦ x₀ + y) '' S) (x₀ + x) = innerLimitingNormalCone S x := by
  ext v; simp only [mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_iff]
  refine ⟨fun ⟨u, η, hmem, hu, hη⟩ ↦ ⟨fun n ↦ u n - x₀, η, fun n ↦ ?_,
      by simpa [sub_self, add_sub_cancel_left] using hu.sub_const x₀, hη⟩,
    fun ⟨u, η, hmem, hu, hη⟩ ↦ ⟨fun n ↦ x₀ + u n, η,
      fun n ↦ (frechetNormalCone_image_add_left x₀ S (u n)).symm ▸ hmem n,
      tendsto_const_nhds.add hu, hη⟩⟩
  have hm := hmem n
  rwa [show u n = x₀ + (u n - x₀) by abel, frechetNormalCone_image_add_left] at hm

private lemma tangentConeAt_image_continuousLinearEquiv_subset {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (φ : A ≃L[ℝ] B) (S : Set B) (x : A) :
    φ '' tangentConeAt ℝ (φ ⁻¹' S) x ⊆ tangentConeAt ℝ S (φ x) := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨ι, l, hl, c, d, hd0, hdS, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  exact mem_tangentConeAt_of_seq l c (fun i ↦ φ (d i))
    (by simpa only [map_zero, Function.comp_def] using (φ.continuous.tendsto 0).comp hd0)
    (hdS.mono fun i hi ↦ by simpa [map_add] using hi)
    (by simpa [Function.comp_def, map_smul] using (φ.continuous.tendsto v).comp hcd)

private lemma tangentConeAt_preimage_continuousLinearEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (e : H₁ ≃L[ℝ] H₂) (M : Set H₂) (xBar : H₁) :
    tangentConeAt ℝ (e ⁻¹' M) xBar = e.symm '' tangentConeAt ℝ M (e xBar) := by
  refine Set.ext fun v ↦ ⟨fun hv ↦ ⟨e v, tangentConeAt_image_continuousLinearEquiv_subset e M xBar
      ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  have h1 := tangentConeAt_image_continuousLinearEquiv_subset e.symm (e ⁻¹' M) (e xBar)
  rw [show e.symm ⁻¹' (e ⁻¹' M) = M by ext z; simp, e.symm_apply_apply] at h1
  exact h1 ⟨w, hw, rfl⟩

private lemma submanifoldTangentSubspace_normedSpace_eq_span {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (M : Set H) (xBar : H) :
    (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M xBar).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ M xBar) := by
  have hext : (extChartAt 𝓘(ℝ, H) xBar : PartialEquiv H H) = PartialEquiv.refl H := by
    ext z <;> simp [extChartAt]
  ext v; rw [Submodule.mem_map, Manifold.submanifoldTangentSubspace_def,
    show extChartAt 𝓘(ℝ, H) xBar '' (M ∩ (extChartAt 𝓘(ℝ, H) xBar).source) = M by rw [hext]; simp,
    hext, PartialEquiv.refl_coe]
  simp only [id_eq, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
  exact ⟨by rintro ⟨u, hu, rfl⟩; rwa [NormedSpace.fromTangentSpace_apply],
    fun hv ↦ ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).symm v,
      by rwa [NormedSpace.fromTangentSpace_symm_apply],
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).apply_symm_apply v⟩⟩

private lemma vectorSpan_image_linearEquiv {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] (e : H₁ ≃ₗ[ℝ] H₂) (S : Set H₁) :
    vectorSpan ℝ (e '' S) = (vectorSpan ℝ S).map (e : H₁ →ₗ[ℝ] H₂) := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]; congr 1; ext w
  simp only [Set.mem_image, Set.mem_vsub]; exact
    ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩,
        map_sub e a b⟩,
     by rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩,
        (map_sub e a b).symm⟩⟩

private lemma isEmbeddedPartlySmoothAt_singleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x₀ : H} {c : ℝ}
    (hfx : f x₀ = (c : EReal)) (hreg : innerLimitingSubdiff f x₀ = innerFrechetSubdiff f x₀)
    (hne : (innerLimitingSubdiff f x₀).Nonempty)
    (hspan : vectorSpan ℝ (innerLimitingSubdiff f x₀) = ⊤) :
    IsEmbeddedPartlySmoothAt f {x₀} x₀ := by
  have hman : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 2 0 ({x₀} ∩ Set.univ) := by
    simpa only [inter_univ] using Manifold.isEmbeddedSubmanifold_singleton (I := 𝓘(ℝ, H)) (r :=
      2) x₀
  rw [isEmbeddedPartlySmoothAt_iff]
  refine ⟨mem_singleton x₀, ⟨Set.univ, isOpen_univ, mem_univ x₀, 0, hman, fun _ ↦ c,
    contDiffOn_const, fun z ⟨hz, _⟩ ↦ by rw [mem_singleton_iff.1 hz, hfx]⟩,
    eventually_nhdsWithin_iff.2 (Eventually.of_forall fun z hz ↦ by
      rw [mem_singleton_iff.1 hz]; exact ⟨hfx ▸ EReal.coe_ne_bot _, hfx ▸ EReal.coe_ne_top _,
        hne, hreg⟩),
    by rw [direction_affineSpan, hspan, Manifold.submanifoldTangentSubspace_singleton (I := 𝓘(ℝ, H))
        (r := 2) (by norm_num) x₀, Submodule.map_bot, Submodule.bot_orthogonal_eq_top],
    fun V _ _ ↦ eventually_nhdsWithin_iff.2
      (Eventually.of_forall fun ζ hζ ↦ by rwa [mem_singleton_iff.1 hζ]), ?_⟩
  rw [Dynamics.isOuterSemicontinuousWithinAt_iff]; intro xs ys y hxs _ hys hyt
  exact (isClosed_innerLimitingSubdiff f x₀).mem_of_tendsto hyt
    (Eventually.of_forall fun n ↦ by simpa only [mem_singleton_iff.1 (hxs n)] using hys n)

private lemma isEmbeddedSubmanifold_preimage_diffeo {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (φ : H₁ ≃ₜ H₂) (hfin : Module.finrank ℝ H₁ = Module.finrank ℝ H₂) {r : ℕ∞ω} {d : ℕ}
    {M : Set H₂} (hφ : ContDiff ℝ r φ) (hφ_symm : ContDiff ℝ r φ.symm)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H₂) r d M) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H₁) r d (φ ⁻¹' M) := by
  obtain ⟨hd, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 hM
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin d → ℝ)
    (G := Fin (Module.finrank ℝ H₂ - d) → ℝ) (by simp)
    (by simp only [Module.finrank_fin_fun, hfin]; omega) fun y hy ↦ ?_
  obtain ⟨ψ, hsrc, hslice, hψ, hψsymm⟩ := hcharts (φ y) hy
  let φO : OpenPartialHomeomorph H₁ H₂ := φ.toOpenPartialHomeomorph
  have hsrc_eq : (φO.trans ψ).source = φ ⁻¹' ψ.source := by
    rw [OpenPartialHomeomorph.trans_source]; simp [φO]
  refine ⟨φO.trans ψ, by rw [hsrc_eq]; exact hsrc,
    TauCeti.isSliceChart_iff.2 fun z hz ↦ hslice.mem_iff (by rw [hsrc_eq] at hz; exact hz),
    contMDiffOn_iff_contDiffOn.2 ((contMDiffOn_iff_contDiffOn.1 hψ).comp hφ.contDiffOn
      fun _ hz ↦ by rw [hsrc_eq] at hz; exact hz), ?_⟩
  rw [contMDiffOn_iff_contDiffOn, OpenPartialHomeomorph.trans_target, show
    ((φO.trans ψ).symm : _ → H₁) = φ.symm ∘ ψ.symm from funext fun w ↦ by simp [φO]]
  simpa [φO] using hφ_symm.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hψsymm)

end Helpers

/-! ### Section 1: Embedded Submanifolds of Subspaces, Affine Translates, and `PiLp 2` Products -/

section Submanifolds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Every linear subspace `L : Submodule ℝ H` is an embedded `C^r` submanifold. -/
theorem isEmbeddedSubmanifold_submodule (r : ℕ∞ω) (L : Submodule ℝ H) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) r (Module.finrank ℝ L) (L : Set H) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  have : CompleteSpace L := (Submodule.isClosed_of_finiteDimensional L).completeSpace_coe
  let eL : H ≃L[ℝ] (L × Lᗮ) :=
    (L.prodEquivOfIsCompl Lᗮ (Submodule.isCompl_orthogonal L)).symm.toContinuousLinearEquiv
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts rfl
    (Submodule.finrank_add_finrank_orthogonal L) fun y _ ↦
      ⟨eL.toHomeomorph.toOpenPartialHomeomorph, mem_univ y, TauCeti.isSliceChart_iff.2 fun z _ ↦ by
        change z ∈ L ↔ eL z ∈ Set.univ ×ˢ ({0} : Set (↥Lᗮ))
        simp only [mem_prod, mem_univ, mem_singleton_iff, true_and]
        exact (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero L Lᗮ
          (Submodule.isCompl_orthogonal L)).symm,
      contMDiffOn_iff_contDiffOn.2 eL.contDiff.contDiffOn,
      contMDiffOn_iff_contDiffOn.2 eL.symm.contDiff.contDiffOn⟩

/-- At `xBar ∈ L`, `Manifold.submanifoldTangentSubspace` mapped to `H` equals `L`. -/
theorem submanifoldTangentSubspace_submodule_eq {L : Submodule ℝ H} {xBar : H} (hx : xBar ∈ L) :
    (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) (L : Set H) xBar).map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap = L := by
  rw [submanifoldTangentSubspace_normedSpace_eq_span]
  have hcl : IsClosed (L : Set H) := Submodule.isClosed_of_finiteDimensional L
  refine le_antisymm (Submodule.span_le.2 fun v hv ↦ ?_) (fun v hv ↦ Submodule.subset_span ?_)
  · obtain ⟨ι, l, hl, c, d, _, hdL, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
    exact hcl.mem_of_tendsto hcd (hdL.mono fun i hi ↦ L.smul_mem (c i)
      (by simpa only [add_sub_cancel_left] using L.sub_mem hi hx))
  · have hseg : segment ℝ xBar (xBar + v) ⊆ (L : Set H) := by
      rw [segment_eq_image']; rintro _ ⟨t, _, rfl⟩; rw [add_sub_cancel_left]
      exact L.add_mem hx (L.smul_mem t hv)
    simpa only [add_sub_cancel_left] using mem_tangentConeAt_of_segment_subset hseg

/-- At `xBar ∈ L`, `innerLimitingNormalCone (L : Set H) xBar = (Lᗮ : Set H)`. -/
theorem innerLimitingNormalCone_submodule_eq {L : Submodule ℝ H} {xBar : H} (hx : xBar ∈ L) :
    innerLimitingNormalCone (L : Set H) xBar = (Lᗮ : Set H) := by
  ext v; rw [mem_innerLimitingNormalCone_submodule_iff (Submodule.isClosed_of_finiteDimensional L)]
  simp [hx]

/-- Every affine translate `(fun y ↦ x₀ + y) '' (L : Set H)` is an embedded `C^r` submanifold. -/
theorem isEmbeddedSubmanifold_vadd_submodule (r : ℕ∞ω) (x₀ : H) (L : Submodule ℝ H) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) r (Module.finrank ℝ L)
      ((fun y ↦ x₀ + y) '' (L : Set H)) := by
  rw [show (fun y ↦ x₀ + y) '' (L : Set H) = Homeomorph.subRight x₀ ⁻¹' (L : Set H) from
    Set.ext fun z ↦ ⟨fun ⟨w, hw, hzw⟩ ↦ by simpa [← hzw] using hw,
      fun hz ↦ ⟨z - x₀, hz, add_sub_cancel x₀ z⟩⟩]
  exact isEmbeddedSubmanifold_preimage_diffeo (Homeomorph.subRight x₀) rfl
    (contDiff_id.sub contDiff_const) (contDiff_id.add contDiff_const)
    (isEmbeddedSubmanifold_submodule r L)

/-- At every point of an affine translate of `L`, `innerLimitingNormalCone` equals `Lᗮ`. -/
theorem innerLimitingNormalCone_vadd_submodule_eq {x₀ : H} {L : Submodule ℝ H} {xBar : H}
    (hx : xBar ∈ (fun y ↦ x₀ + y) '' (L : Set H)) :
    innerLimitingNormalCone ((fun y ↦ x₀ + y) '' (L : Set H)) xBar = (Lᗮ : Set H) := by
  obtain ⟨y₀, hy₀, rfl⟩ := hx
  rw [innerLimitingNormalCone_image_add_left, innerLimitingNormalCone_submodule_eq hy₀]

end Submanifolds

/-- Embedded submanifolds pull back along `e : H₁ ≃ₗᵢ[ℝ] H₂` with the same regularity and dim. -/
theorem isEmbeddedSubmanifold_preimage_linearIsometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) {r : ℕ∞ω} {d : ℕ} {M : Set H₂}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H₂) r d M) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H₁) r d (e ⁻¹' M) :=
  isEmbeddedSubmanifold_preimage_diffeo e.toHomeomorph e.toLinearEquiv.finrank_eq
    e.toContinuousLinearEquiv.contDiff e.symm.toContinuousLinearEquiv.contDiff hM

/-- Finite `PiLp 2` products of `C^r` embedded submanifolds form a `C^r` embedded submanifold. -/
theorem isEmbeddedSubmanifold_piLp {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {r : ℕ∞ω} {d : ι → ℕ} {M : ∀ i, Set (E i)}
    (hM : ∀ i, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E i) r (d i) (M i)) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, PiLp 2 E) r (∑ i, d i)
      (WithLp.ofLp ⁻¹' Set.univ.pi M : Set (PiLp 2 E)) := by
  classical
  let F := ∀ i : ι, Fin (d i) → ℝ
  let G := ∀ i : ι, Fin (Module.finrank ℝ (E i) - d i) → ℝ
  let eqv : PiLp 2 E ≃L[ℝ] (∀ i, E i) := PiLp.continuousLinearEquiv 2 ℝ E
  have hfin_F : Module.finrank ℝ F = ∑ i, d i := by simp [F, Module.finrank_pi_fintype]
  have hfin_G : Module.finrank ℝ G = ∑ i, (Module.finrank ℝ (E i) - d i) := by
    simp [G, Module.finrank_pi_fintype]
  have hdim_sum : Module.finrank ℝ F + Module.finrank ℝ G = Module.finrank ℝ (PiLp 2 E) := by
    rw [hfin_F, hfin_G, eqv.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      Nat.add_sub_of_le ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 (hM i)).1
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts hfin_F hdim_sum fun y hy ↦ ?_
  choose e hsrc hslice he hesymm using
    fun i ↦ ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 (hM i)).2 (y i) (hy i trivial)
  let perm : (∀ i, (Fin (d i) → ℝ) × (Fin (Module.finrank ℝ (E i) - d i) → ℝ)) ≃L[ℝ] (F × G) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2), invFun := fun q i ↦ (q.1 i, q.2 i),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eFull : OpenPartialHomeomorph (PiLp 2 E) (F × G) :=
    (eqv.toHomeomorph.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.pi e)).transHomeomorph
      perm.toHomeomorph
  have hsrc_iff : ∀ z : PiLp 2 E, z ∈ eFull.source ↔ ∀ i, z i ∈ (e i).source := fun z ↦ by
    simp [eFull, OpenPartialHomeomorph.pi_toPartialHomeomorph, PartialEquiv.pi_source, eqv]
  have htgt_iff : ∀ q : F × G, q ∈ eFull.target ↔ ∀ i, (q.1 i, q.2 i) ∈ (e i).target := fun q ↦ by
    simp [eFull, OpenPartialHomeomorph.pi_toPartialHomeomorph, PartialEquiv.pi_target, perm]
  refine ⟨eFull, (hsrc_iff y).2 hsrc, TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_, ?_, ?_⟩
  · change (∀ i ∈ (Set.univ : Set ι), z i ∈ M i) ↔
      ((fun i ↦ (e i (z i)).1), (fun i ↦ (e i (z i)).2)) ∈ Set.univ ×ˢ ({0} : Set G)
    simp only [mem_univ, true_implies, mem_prod, mem_singleton_iff, true_and]; rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    have hz_i := (hslice i).mem_iff ((hsrc_iff z).1 hz i)
    simp only [mem_prod, mem_univ, mem_singleton_iff, true_and] at hz_i
    exact hz_i
  · rw [contMDiffOn_iff_contDiffOn]
    change ContDiffOn ℝ r (fun z ↦ perm (fun i ↦
      e i ((ContinuousLinearMap.proj i).comp (eqv : _ →L[ℝ] _) z))) eFull.source
    refine perm.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun i ↦
      (contMDiffOn_iff_contDiffOn.1 (he i)).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := E)
        i).comp (eqv : PiLp 2 E →L[ℝ] ∀ j, E j)).contDiff.contDiffOn
        fun z hz ↦ (hsrc_iff z).1 hz i)
  · rw [contMDiffOn_iff_contDiffOn]
    change ContDiffOn ℝ r (fun q : F × G ↦ eqv.symm (fun i ↦ (e i).symm (q.1 i, q.2 i))) _
    refine eqv.symm.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun i ↦
      (contMDiffOn_iff_contDiffOn.1 (hesymm i)).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ Fin (d j) → ℝ) i).comp
          (.fst ℝ F G)).contDiff.prodMk
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun j ↦ Fin (Module.finrank ℝ (E j) - d j) → ℝ) i).comp
            (.snd ℝ F G)).contDiff).contDiffOn fun q hq ↦ (htgt_iff q).1 hq i)

/-! ### Section 2: `charIndicator` Regularity and `IsEmbeddedPartlySmoothAt` Calculus -/

section Calculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `charIndicator S` is subdifferentially continuous at every `xBar ∈ S`. -/
theorem isSubdiffContinuousAt_charIndicator {S : Set H} {xBar : H} (hx : xBar ∈ S) :
    IsSubdiffContinuousAt (charIndicator S) xBar := by
  rw [isSubdiffContinuousAt_iff]; intro vBar hvBar; rw [isSubdiffContinuousAtFor_iff]
  refine ⟨hvBar, fun x v hv _ _ ↦ ?_⟩
  have hxS : ∀ n, x n ∈ S :=
    fun n ↦ by_contra fun h ↦ ne_top_of_mem_limitingSubdiff (hv n) (charIndicator_of_notMem h)
  simpa only [charIndicator_of_mem hx, charIndicator_of_mem (hxS _)] using tendsto_const_nhds

/-- `charIndicator S` of a locally closed convex set `S` is prox-regular at every `xBar ∈ S`. -/
theorem isProxRegularAt_charIndicator_of_convex {S : Set H} {xBar : H} (hx : xBar ∈ S)
    (hconv : Convex ℝ S) (hclosed : ∃ ε > (0 : ℝ), IsClosed (S ∩ Metric.closedBall xBar ε)) :
    IsProxRegularAt (charIndicator S) xBar := by
  have hlsc := isLocallyLowerSemicontinuousAt_charIndicator hx hclosed
  refine ⟨hlsc, fun vBar hvBar ↦ ⟨hlsc, hvBar, 1, zero_lt_one, 0, le_rfl, fun x _ x' _ _ v ⟨hv,
    _⟩ ↦ ?_⟩⟩
  have hxS : x ∈ S :=
    by_contra fun h ↦ ne_top_of_mem_limitingSubdiff hv (charIndicator_of_notMem h)
  rw [mem_innerLimitingSubdiff_iff,
    mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hxS,
    limitingNormalCone_eq_frechetNormalCone_of_convex hconv hxS,
    mem_frechetNormalCone_iff_of_convex hconv hxS] at hv
  by_cases hx'S : x' ∈ S
  · simpa [charIndicator_of_mem hxS, charIndicator_of_mem hx'S] using hv x' hx'S
  · rw [charIndicator_of_notMem hx'S]; exact le_top

/-- Local congruence invariance of `IsEmbeddedPartlySmoothAt` in `𝓝 xBar`. -/
theorem IsEmbeddedPartlySmoothAt.congr_nhds {f g : H → EReal} {M : Set H} {xBar : H}
    (hf : IsEmbeddedPartlySmoothAt f M xBar) (hfg : f =ᶠ[𝓝 xBar] g) :
    IsEmbeddedPartlySmoothAt g M xBar := by
  obtain ⟨U, hU, hxU, d, hM, g₀, hg₀, hfg₀⟩ := hf.exists_isEmbeddedSubmanifold_and_contDiffOn
  obtain ⟨s, hs_eq, hs_open, hxs⟩ := eventually_nhds_iff.1 hfg
  have hfg_at : ∀ z ∈ s, f =ᶠ[𝓝 z] g := fun z hz ↦ eventually_nhds_iff.2 ⟨s, hs_eq, hs_open, hz⟩
  have hlim_bar := (innerLimitingSubdiff_congr_nhds hfg).symm
  have hM' : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 2 d (M ∩ (U ∩ s)) := by
    rw [← inter_assoc]; exact Manifold.isEmbeddedSubmanifold_inter_isOpen hM hs_open
  refine isEmbeddedPartlySmoothAt_iff.2 ⟨hf.mem, ⟨U ∩ s, hU.inter hs_open, ⟨hxU, hxs⟩, d, hM', g₀,
    hg₀.mono inter_subset_left, fun z ⟨hzM, hzU, hzs⟩ ↦ (hs_eq z hzs).symm.trans (hfg₀ z ⟨hzM,
      hzU⟩)⟩, ?_, by rw [hlim_bar, hf.direction_affineSpan_eq], ?_, ?_⟩
  · filter_upwards [hf.eventually_regular,
      nhdsWithin_le_nhds (hs_open.mem_nhds hxs)] with z ⟨hb, ht, hne, hreg⟩ hzs
    rw [← hs_eq z hzs, ← innerLimitingSubdiff_congr_nhds (hfg_at z hzs),
      ← innerFrechetSubdiff_congr_nhds (hfg_at z hzs)]
    exact ⟨hb, ht, hne, hreg⟩
  · rw [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff]; intro V hV hne
    rw [hlim_bar] at hne
    filter_upwards [hf.isLowerSemicontinuousSetValuedWithinAt hV hne,
      nhdsWithin_le_nhds (hs_open.mem_nhds hxs)] with ζ hζ hζs
    rwa [← innerLimitingSubdiff_congr_nhds (hfg_at ζ hζs)]
  · rw [Dynamics.isOuterSemicontinuousWithinAt_iff]; intro xs ys y hxsM hxst hyst hyt
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hxst.eventually (hs_open.mem_nhds hxs))
    rw [hlim_bar]
    exact Dynamics.isOuterSemicontinuousWithinAt_iff.1 hf.isOuterSemicontinuousWithinAt
      (fun n ↦ hxsM (n + N)) ((Filter.tendsto_add_atTop_iff_nat N).2 hxst) (fun n ↦ by
        rw [innerLimitingSubdiff_congr_nhds (hfg_at _ (hN (n + N) (Nat.le_add_left N n)))]
        exact hyst (n + N)) ((Filter.tendsto_add_atTop_iff_nat N).2 hyt)

/-- Left addition of a `C²` ambient real-valued function preserves `IsEmbeddedPartlySmoothAt`. -/
theorem IsEmbeddedPartlySmoothAt.coe_add_of_contDiffAt [FiniteDimensional ℝ H] {f : H → EReal}
    {g : H → ℝ} {M : Set H} {xBar : H} (hf : IsEmbeddedPartlySmoothAt f M xBar)
    (hg : ContDiffAt ℝ 2 g xBar) :
    IsEmbeddedPartlySmoothAt (fun x ↦ (g x : EReal) + f x) M xBar :=
  (hf.add_coe_of_contDiffAt hg).congr_nhds (Eventually.of_forall fun _ ↦ add_comm _ _)

/-- Positive scalar multiplication preserves `IsEmbeddedPartlySmoothAt`. -/
theorem IsEmbeddedPartlySmoothAt.smul_of_pos {f : H → EReal} {M : Set H} {xBar : H} {c : ℝ}
    (hc : 0 < c) (hf : IsEmbeddedPartlySmoothAt f M xBar) :
    IsEmbeddedPartlySmoothAt (fun x ↦ (c : EReal) * f x) M xBar := by
  obtain ⟨U, hU, hxU, d, hM, g, hg, hfg⟩ := hf.exists_isEmbeddedSubmanifold_and_contDiffOn
  refine isEmbeddedPartlySmoothAt_iff.2 ⟨hf.mem, ⟨U, hU, hxU, d, hM, fun z ↦ c * g z,
    contDiffOn_const.mul hg, fun z hz ↦ by dsimp only; rw [hfg z hz, EReal.coe_mul]⟩, ?_, ?_, ?_,
      ?_⟩
  · filter_upwards [hf.eventually_regular] with z ⟨hb, ht, hne, hreg⟩
    rw [innerLimitingSubdiff_smul_of_pos' hc, innerFrechetSubdiff_smul_of_pos hc, hreg]
    exact ⟨mt (ereal_coe_mul_eq_bot_iff hc _).1 hb, mt (ereal_coe_mul_eq_top_iff hc _).1 ht,
      (hreg ▸ hne).smul_set, rfl⟩
  · rw [innerLimitingSubdiff_smul_of_pos' hc, direction_affineSpan,
      vectorSpan_smul_set_of_ne_zero _ hc.ne', ← direction_affineSpan, hf.direction_affineSpan_eq]
  · rw [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric]; intro y hy ε hε
    rw [innerLimitingSubdiff_smul_of_pos' hc] at hy; obtain ⟨y₀, hy₀, rfl⟩ := hy
    obtain ⟨δ, hδ, hball⟩ := Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.1
      hf.isLowerSemicontinuousSetValuedWithinAt y₀ hy₀ (ε / c) (div_pos hε hc)
    refine ⟨δ, hδ, fun ζ hζ hdist ↦ ?_⟩; obtain ⟨w₀, hw₀, hdw₀⟩ := hball ζ hζ hdist
    refine ⟨c • w₀, by rw [innerLimitingSubdiff_smul_of_pos' hc]; exact Set.smul_mem_smul_set hw₀,
      ?_⟩
    rw [dist_eq_norm] at *; change ‖c • w₀ - c • y₀‖ < ε
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_lt_mul_of_pos_left hdw₀ hc).trans_eq (mul_div_cancel₀ ε hc.ne')
  · rw [Dynamics.isOuterSemicontinuousWithinAt_iff]; intro xs ys y hxsM hxst hyst hyt
    rw [innerLimitingSubdiff_smul_of_pos' hc]
    refine ⟨c⁻¹ • y, Dynamics.isOuterSemicontinuousWithinAt_iff.1 hf.isOuterSemicontinuousWithinAt
      hxsM hxst (fun n ↦ ?_) (hyt.const_smul c⁻¹), smul_inv_smul₀ hc.ne' y⟩
    have h := hyst n; rw [innerLimitingSubdiff_smul_of_pos' hc] at h
    obtain ⟨w, hw, hwy⟩ := h; rwa [← hwy, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- Positive scalar multiplication of a real-valued `IsEmbeddedPartlySmoothAt` functional. -/
theorem IsEmbeddedPartlySmoothAt.const_mul_coe_of_pos {φ : H → ℝ} {M : Set H} {xBar : H} {c : ℝ}
    (hc : 0 < c) (hφ : IsEmbeddedPartlySmoothAt (fun x ↦ (φ x : EReal)) M xBar) :
    IsEmbeddedPartlySmoothAt (fun x ↦ ((c * φ x : ℝ) : EReal)) M xBar :=
  (hφ.smul_of_pos hc).congr_nhds (Eventually.of_forall fun x ↦ (EReal.coe_mul c (φ x)).symm)

/-- Pullback of `IsEmbeddedPartlySmoothAt` along a `LinearIsometryEquiv` `e : H₁ ≃ₗᵢ[ℝ] H₂`. -/
theorem IsEmbeddedPartlySmoothAt.comp_linearIsometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) {f : H₂ → EReal} {M : Set H₂} {xBar : H₁}
    (hf : IsEmbeddedPartlySmoothAt f M (e xBar)) :
    IsEmbeddedPartlySmoothAt (f ∘ e) (e ⁻¹' M) xBar := by
  obtain ⟨U, hU, hxU, d, hM, g, hg, hfg⟩ := hf.exists_isEmbeddedSubmanifold_and_contDiffOn
  have hsub_eq : ∀ z : H₁, innerLimitingSubdiff (f ∘ e) z =
    e.symm '' innerLimitingSubdiff f (e z) :=
    fun z ↦ Set.ext fun v ↦ by rw [mem_innerLimitingSubdiff_comp_linearIsometryEquiv]; exact
      ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  have hfre_eq : ∀ z : H₁, innerFrechetSubdiff (f ∘ e) z = e.symm '' innerFrechetSubdiff f (e z) :=
    fun z ↦ Set.ext fun v ↦ by rw [mem_innerFrechetSubdiff_comp_linearIsometryEquiv]; exact
      ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  have htend : Tendsto e (𝓝[e ⁻¹' M] xBar) (𝓝[M] (e xBar)) := tendsto_nhdsWithin_iff.2
    ⟨(e.continuous.tendsto xBar).mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin fun _ hz ↦ hz⟩
  have hM' : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H₁) 2 d (e ⁻¹' M ∩ e ⁻¹' U) := by
    rw [← Set.preimage_inter]; exact isEmbeddedSubmanifold_preimage_linearIsometryEquiv e hM
  refine isEmbeddedPartlySmoothAt_iff.2 ⟨hf.mem, ⟨e ⁻¹' U, hU.preimage e.continuous, hxU, d, hM',
    g ∘ e, hg.comp e.toContinuousLinearEquiv.contDiff.contDiffOn fun _ hz ↦ hz,
    fun z hz ↦ hfg (e z) hz⟩, ?_, ?_, ?_, ?_⟩
  · filter_upwards [htend.eventually hf.eventually_regular] with z ⟨hb, ht, hne, hreg⟩
    rw [hsub_eq z, hfre_eq z, hreg]; exact ⟨hb, ht, (hreg ▸ hne).image e.symm, rfl⟩
  · have htan_eq : (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H₁) (e ⁻¹' M) xBar).map
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap =
        ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H₂) M (e xBar)).map
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e xBar)).toLinearMap).map
            e.symm.toLinearEquiv.toLinearMap := by
      have hpre : (e ⁻¹' M) = e.toContinuousLinearEquiv ⁻¹' M := rfl
      rw [submanifoldTangentSubspace_normedSpace_eq_span,
        submanifoldTangentSubspace_normedSpace_eq_span, hpre,
        tangentConeAt_preimage_continuousLinearEquiv e.toContinuousLinearEquiv M xBar,
        Submodule.map_span]; rfl
    have horth : (((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H₁) (e ⁻¹' M) xBar).map
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap)ᗮ : Submodule ℝ H₁) =
        (((Manifold.submanifoldTangentSubspace 𝓘(ℝ, H₂) M (e xBar)).map
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e xBar)).toLinearMap)ᗮ).map
            e.symm.toLinearEquiv.toLinearMap := by
      rw [htan_eq]; ext v; simp only [Submodule.mem_orthogonal, Submodule.mem_map,
        LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
      exact ⟨fun hv ↦ ⟨e v, fun u hu ↦ by
          rw [← e.symm.inner_map_map u (e v), e.symm_apply_apply]; exact hv (e.symm u) ⟨u, hu, rfl⟩,
          e.symm_apply_apply v⟩,
        fun ⟨w, hw, hwv⟩ u ⟨z, hz, hzu⟩ ↦ by rw [← hwv, ← hzu, e.symm.inner_map_map]; exact hw z hz⟩
    have himg : (e.symm '' innerLimitingSubdiff f (e xBar)) =
        e.symm.toLinearEquiv '' innerLimitingSubdiff f (e xBar) := rfl
    rw [hsub_eq xBar, himg, direction_affineSpan, vectorSpan_image_linearEquiv e.symm.toLinearEquiv,
      ← direction_affineSpan, hf.direction_affineSpan_eq, horth]
  · rw [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric]; intro y hy ε hε
    rw [hsub_eq xBar] at hy; obtain ⟨y₀, hy₀, rfl⟩ := hy
    obtain ⟨δ, hδ, hball⟩ := Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.1
      hf.isLowerSemicontinuousSetValuedWithinAt y₀ hy₀ ε hε
    refine ⟨δ, hδ, fun ζ hζ hdist ↦ ?_⟩
    obtain ⟨w₀, hw₀, hdw₀⟩ := hball (e ζ) hζ (by simpa only [e.isometry.dist_eq] using hdist)
    exact ⟨e.symm w₀, by rw [hsub_eq ζ]; exact ⟨w₀, hw₀, rfl⟩,
      by simpa only [e.symm.isometry.dist_eq] using hdw₀⟩
  · rw [Dynamics.isOuterSemicontinuousWithinAt_iff]; intro xs ys y hxsM hxst hyst hyt
    rw [hsub_eq xBar]
    refine ⟨e y, Dynamics.isOuterSemicontinuousWithinAt_iff.1 hf.isOuterSemicontinuousWithinAt
      hxsM ((e.continuous.tendsto xBar).comp hxst) (fun n ↦ ?_)
      ((e.continuous.tendsto y).comp hyt), e.symm_apply_apply y⟩
    have hmem := hyst n; rw [hsub_eq (xs n)] at hmem; obtain ⟨w, hw, hwy⟩ := hmem
    dsimp only [Function.comp_apply]; rw [← hwy, e.apply_symm_apply]; exact hw

private lemma isEmbeddedPartlySmoothAt_charIndicator_univ [FiniteDimensional ℝ H] (xBar : H) :
    IsEmbeddedPartlySmoothAt (charIndicator (Set.univ : Set H)) Set.univ xBar := by
  have h0 : ∀ v : H, innerSL ℝ v = (0 : H →L[ℝ] ℝ) ↔ v = 0 := fun v ↦
    ⟨fun h ↦ norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by
      simpa [innerSL_apply_apply, real_inner_self_eq_norm_sq] using DFunLike.congr_fun h v,
      fun h ↦ by simp [h]⟩
  have hlim0 : ∀ y : H, innerLimitingSubdiff (charIndicator (Set.univ : Set H)) y = {0} :=
    fun y ↦ Set.ext fun v ↦ by
      rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
        (mem_univ y), limitingNormalCone_univ, mem_singleton_iff, mem_singleton_iff, h0]
  have hfre0 : ∀ y : H, innerFrechetSubdiff (charIndicator (Set.univ : Set H)) y = {0} :=
    fun y ↦ Set.ext fun v ↦ by
      rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
        frechetNormalCone_univ, mem_singleton_iff, mem_singleton_iff, h0]
  have hman : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 2 (Module.finrank ℝ H)
      ((Set.univ : Set H) ∩ Set.univ) := by
    simpa only [inter_univ] using Manifold.isEmbeddedSubmanifold_univ 𝓘(ℝ, H) 2
  refine isEmbeddedPartlySmoothAt_iff.2 ⟨mem_univ xBar, ⟨Set.univ, isOpen_univ, mem_univ xBar,
    Module.finrank ℝ H, hman, fun _ ↦ 0, contDiffOn_const, fun z _ ↦ by simp⟩,
    Eventually.of_forall fun z ↦ by
      rw [hlim0 z, hfre0 z]; exact ⟨charIndicator_ne_bot _ _, by simp, singleton_nonempty 0, rfl⟩,
    by rw [hlim0 xBar, direction_affineSpan, vectorSpan_singleton,
        Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (mem_univ xBar),
          Submodule.map_top,
        LinearMap.range_eq_top.2 (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).surjective,
        Submodule.top_orthogonal_eq_bot],
    fun V _ ⟨w, hw0, hwV⟩ ↦ by
      rw [hlim0 xBar, mem_singleton_iff] at hw0; subst hw0
      exact Eventually.of_forall fun ζ ↦ ⟨0, by rw [hlim0 ζ]; exact mem_singleton 0, hwV⟩, ?_⟩
  rw [Dynamics.isOuterSemicontinuousWithinAt_iff]; intro xs ys y _ _ hys hyt
  rw [hlim0 xBar, mem_singleton_iff]
  exact tendsto_nhds_unique hyt
    (tendsto_const_nhds.congr fun n ↦ (mem_singleton_iff.1 (hlim0 (xs n) ▸ hys n)).symm)

/-- Every real-valued function `C²` at `xBar` is partly smooth relative to `Set.univ`. -/
theorem isEmbeddedPartlySmoothAt_univ_of_contDiffAt [FiniteDimensional ℝ H] {φ : H → ℝ} {xBar : H}
    (hφ : ContDiffAt ℝ 2 φ xBar) :
    IsEmbeddedPartlySmoothAt (fun x ↦ (φ x : EReal)) Set.univ xBar :=
  ((isEmbeddedPartlySmoothAt_charIndicator_univ xBar).coe_add_of_contDiffAt hφ).congr_nhds
    (Eventually.of_forall fun x ↦ by simp)

/-- Functionals eventually equal near `xBar` to a `C²` function are partly smooth on `univ`. -/
theorem isEmbeddedPartlySmoothAt_univ_of_eventuallyEq_contDiffAt [FiniteDimensional ℝ H]
    {f : H → EReal} {φ : H → ℝ} {xBar : H}
    (hfg : f =ᶠ[𝓝 xBar] fun x ↦ (φ x : EReal)) (hφ : ContDiffAt ℝ 2 φ xBar) :
    IsEmbeddedPartlySmoothAt f Set.univ xBar :=
  (isEmbeddedPartlySmoothAt_univ_of_contDiffAt hφ).congr_nhds hfg.symm

/-- Away from zero, the Euclidean norm `x ↦ (‖x‖ : EReal)` is partly smooth on `Set.univ`. -/
theorem isEmbeddedPartlySmoothAt_norm_of_ne_zero [FiniteDimensional ℝ H] {xBar : H}
    (hx : xBar ≠ 0) :
    IsEmbeddedPartlySmoothAt (fun x : H ↦ (‖x‖ : EReal)) Set.univ xBar :=
  isEmbeddedPartlySmoothAt_univ_of_contDiffAt (contDiffAt_id.norm ℝ hx)

/-- `charIndicator (Set.Iic b)` is partly smooth at `b` relative to `{b}`. -/
theorem isEmbeddedPartlySmoothAt_charIndicator_Iic_self (b : ℝ) :
    IsEmbeddedPartlySmoothAt (charIndicator (Set.Iic b)) {b} b := by
  have hfre_eq : innerFrechetSubdiff (charIndicator (Set.Iic b)) b = Set.Ici (0 : ℝ) := by
    ext v; rw [mem_innerFrechetSubdiff_iff,
      mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
      ← mem_innerFrechetNormalCone_iff, mem_innerFrechetNormalCone_Iic_iff]; simp
  have hlim_eq : innerLimitingSubdiff (charIndicator (Set.Iic b)) b = Set.Ici (0 : ℝ) := by
    ext v; rw [mem_innerLimitingSubdiff_iff,
      mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone (le_rfl : b ∈ Set.Iic b),
      ← mem_innerLimitingNormalCone_iff, mem_innerLimitingNormalCone_Iic_iff]; simp
  refine isEmbeddedPartlySmoothAt_singleton (c := 0) (charIndicator_of_mem le_rfl)
    (hlim_eq.trans hfre_eq.symm) (by rw [hlim_eq]; exact ⟨0, le_rfl⟩) ?_
  rw [hlim_eq, Submodule.eq_top_iff']; intro v
  have h1 : (1 : ℝ) ∈ vectorSpan ℝ (Set.Ici (0 : ℝ)) := by
    rw [vectorSpan_def, ← sub_zero (1 : ℝ), ← vsub_eq_sub]
    exact Submodule.subset_span (Set.vsub_mem_vsub (by norm_num : (1 : ℝ) ∈ Set.Ici (0 : ℝ)) le_rfl)
  simpa using (vectorSpan ℝ (Set.Ici (0 : ℝ))).smul_mem v h1

/-- `charIndicator (Set.Ici a)` is partly smooth at `a` relative to `{a}`. -/
theorem isEmbeddedPartlySmoothAt_charIndicator_Ici_self (a : ℝ) :
    IsEmbeddedPartlySmoothAt (charIndicator (Set.Ici a)) {a} a := by
  let neg : ℝ ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun t ↦ -t, invFun := fun t ↦ -t, left_inv := neg_neg, right_inv := neg_neg,
      map_add' := neg_add, map_smul' := fun c x ↦ by simp, norm_map' := norm_neg }
  have hpreM : neg ⁻¹' ({-a} : Set ℝ) = {a} := by ext t; simp [neg]
  have hpreS : charIndicator (Set.Ici a) = charIndicator (Set.Iic (-a)) ∘ neg := by
    ext t; change charIndicator (Set.Ici a) t = charIndicator (Set.Iic (-a)) (-t)
    by_cases ht : a ≤ t
    · rw [charIndicator_of_mem ht, charIndicator_of_mem (neg_le_neg ht)]
    · rw [charIndicator_of_notMem ht, charIndicator_of_notMem (mt neg_le_neg_iff.1 ht)]
  rw [hpreS, ← hpreM]
  exact (isEmbeddedPartlySmoothAt_charIndicator_Iic_self (-a)).comp_linearIsometryEquiv neg

/-- `charIndicator (Set.Icc a b)` (`a < b`) is partly smooth on `Set.Icc a b`. -/
theorem isEmbeddedPartlySmoothAt_charIndicator_Icc {a b tBar : ℝ} (hab : a < b)
    (ht : tBar ∈ Set.Icc a b) :
    IsEmbeddedPartlySmoothAt (charIndicator (Set.Icc a b))
      (if tBar = a then {a} else if tBar = b then {b} else Set.univ) tBar := by
  split_ifs with hta htb
  · subst hta; refine (isEmbeddedPartlySmoothAt_charIndicator_Ici_self tBar).congr_nhds ?_
    filter_upwards [Iio_mem_nhds hab] with t (htb' : t < b)
    by_cases h : t ∈ Set.Ici tBar
    · rw [charIndicator_of_mem h, charIndicator_of_mem (⟨h, htb'.le⟩ : t ∈ Set.Icc tBar b)]
    · rw [charIndicator_of_notMem h, charIndicator_of_notMem fun (hc : t ∈ Set.Icc tBar b) ↦ h hc.1]
  · subst htb; refine (isEmbeddedPartlySmoothAt_charIndicator_Iic_self tBar).congr_nhds ?_
    filter_upwards [Ioi_mem_nhds hab] with t (hta' : a < t)
    by_cases h : t ∈ Set.Iic tBar
    · rw [charIndicator_of_mem h, charIndicator_of_mem (⟨hta'.le, h⟩ : t ∈ Set.Icc a tBar)]
    · rw [charIndicator_of_notMem h, charIndicator_of_notMem fun (hc : t ∈ Set.Icc a tBar) ↦ h hc.2]
  · refine isEmbeddedPartlySmoothAt_univ_of_eventuallyEq_contDiffAt ?_ (contDiffAt_const (c := 0))
    filter_upwards [isOpen_Ioo.mem_nhds
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩] with t ht'
    rw [charIndicator_of_mem (⟨ht'.1.le, ht'.2.le⟩ : t ∈ Set.Icc a b)]; rfl

end Calculus

/-! ### Section 3: Separable `PiLp 2` Sums -/

section SeparablePiLp

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

private lemma clm_sum_comp_single_proj [DecidableEq ι] (ξ : (∀ i, E i) →L[ℝ] ℝ) :
    (∑ i : ι, (ξ.comp (.single ℝ E i)).comp (ContinuousLinearMap.proj i)) = ξ :=
  ContinuousLinearMap.ext fun v ↦ by
    simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using
      ContinuousLinearMap.sum_comp_single ℝ E ξ v

private lemma mem_frechetSubdiff_sum_pi_iff [DecidableEq ι] {φ : ∀ i, E i → EReal}
    (hbot : ∀ i y, φ i y ≠ ⊥) {x : ∀ i, E i} {ξ : (∀ i, E i) →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff (fun y : ∀ i, E i ↦ ∑ i, φ i (y i)) x ↔
      ∀ i, ξ.comp (.single ℝ E i) ∈ frechetSubdiff (φ i) (x i) := by
  refine ⟨fun hξ i ↦ ?_, fun h ↦ clm_sum_comp_single_proj ξ ▸ mem_frechetSubdiff_sum_pi h⟩
  have htop_all : ∀ j, φ j (x j) ≠ ⊤ := fun j ↦
    (ereal_finset_sum_ne_top_iff fun k _ ↦ hbot k (x k)).1 hξ.2.1 j (Finset.mem_univ j)
  rw [mem_frechetSubdiff_iff_exists_pos] at hξ ⊢
  refine ⟨hbot i (x i), htop_all i, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hξ.2.2 ε hε; refine ⟨δ, hδ, fun yᵢ hyᵢ_norm ↦ ?_⟩
  let y : ∀ j, E j := Function.update x i yᵢ
  have hsub : y - x = Pi.single i (yᵢ - x i) := by
    ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [y, *]
  have hynorm : ‖y - x‖ = ‖yᵢ - x i‖ := by
    rw [hsub]; exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ by
      by_cases hji : j = i <;> [subst hji; skip] <;> simp [*])
      (by simpa using norm_le_pi_norm (Pi.single i (yᵢ - x i)) i)
  have hineq := hball y (hynorm.symm ▸ hyᵢ_norm)
  have hsum_x : (∑ j, φ j (x j)).toReal =
      (φ i (x i)).toReal + ∑ j ∈ Finset.univ.erase i, (φ j (x j)).toReal := by
    rw [ereal_finset_sum_toReal (fun j _ ↦ hbot j (x j)) (fun j _ ↦ htop_all j),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hsum_y : ∑ j, φ j (y j) =
      φ i yᵢ + ((∑ j ∈ Finset.univ.erase i, (φ j (x j)).toReal : ℝ) : EReal) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), EReal.coe_finsetSum]
    simp only [y, Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
        EReal.coe_toReal (htop_all j) (hbot j (x j))]
  rw [hsum_x, hsum_y, hynorm, hsub] at hineq
  cases hφy : φ i yᵢ with
  | bot => exact absurd hφy (hbot i yᵢ)
  | top => exact le_top
  | coe s =>
    rw [hφy, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    rw [EReal.coe_le_coe_iff, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
    linarith

private lemma mem_limitingSubdiff_sum_pi_iff [DecidableEq ι] {φ : ∀ i, E i → EReal}
    (hbot : ∀ i y, φ i y ≠ ⊥) {x : ∀ i, E i} {ξ : (∀ i, E i) →L[ℝ] ℝ}
    (hlsc : ∀ i, LowerSemicontinuousAt (φ i) (x i)) :
    ξ ∈ limitingSubdiff (fun y : ∀ i, E i ↦ ∑ i, φ i (y i)) x ↔
      ∀ i, ξ.comp (.single ℝ E i) ∈ limitingSubdiff (φ i) (x i) := by
  refine ⟨fun ⟨_, htop_sum, u, η, hmem, hu, hval, hη⟩ i ↦ ?_,
    fun h ↦ clm_sum_comp_single_proj ξ ▸ mem_limitingSubdiff_sum_pi h⟩
  have htop_all : ∀ j, φ j (x j) ≠ ⊤ := fun j ↦
    (ereal_finset_sum_ne_top_iff fun k _ ↦ hbot k (x k)).1 htop_sum j (Finset.mem_univ j)
  have hmem_i : ∀ n j, (η n).comp (.single ℝ E j) ∈ frechetSubdiff (φ j) (u n j) :=
    fun n j ↦ (mem_frechetSubdiff_sum_pi_iff hbot).1 (hmem n) j
  have hu_j : ∀ j, Tendsto (fun n ↦ u n j) atTop (𝓝 (x j)) :=
    fun j ↦ ((continuous_apply j).tendsto x).comp hu
  have hlow : ∀ j, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, (φ j (x j)).toReal - δ < (φ j (u n j)).toReal :=
    fun j δ hδ ↦ by
      have hlt : (((φ j (x j)).toReal - δ : ℝ) : EReal) < φ j (x j) := by
        conv_rhs => rw [← EReal.coe_toReal (htop_all j) (hbot j (x j))]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [(hu_j j).eventually (hlsc j _ hlt)] with n (hn : _ < φ j (u n j))
      rw [← EReal.coe_toReal (hmem_i n j).2.1 (hmem_i n j).1] at hn
      exact EReal.coe_lt_coe_iff.1 hn
  refine ⟨hbot i (x i), htop_all i, fun n ↦ u n i, fun n ↦ (η n).comp (.single ℝ E i),
    fun n ↦ hmem_i n i, hu_j i, Metric.tendsto_atTop.2 fun ε hε ↦ ?_,
    (((ContinuousLinearMap.compL ℝ (E i) (∀ j, E j) ℝ).flip
      (.single ℝ E i)).continuous.tendsto ξ).comp hη⟩
  let s : Finset ι := Finset.univ.erase i; let M_c : ℝ := (s.card : ℝ) + 1
  have hM_pos : 0 < M_c := by positivity
  have hδ : 0 < ε / (2 * M_c) := div_pos hε (by positivity)
  have hsum_val : Tendsto (fun n ↦ ∑ j, (φ j (u n j)).toReal) atTop
      (𝓝 (∑ j, (φ j (x j)).toReal)) := by
    rw [← ereal_finset_sum_toReal (s := Finset.univ) (fun j _ ↦ hbot j (x j)) fun j _ ↦ htop_all j]
    exact hval.congr fun n ↦
      ereal_finset_sum_toReal (fun j _ ↦ (hmem_i n j).1) fun j _ ↦ (hmem_i n j).2.1
  have hsum_up : ∀ᶠ n in atTop, ∑ j, (φ j (u n j)).toReal < (∑ j, (φ j (x j)).toReal) + ε / 2 :=
    (hsum_val.eventually (Metric.ball_mem_nhds _ (half_pos hε))).mono fun n hn ↦ by
      rw [Real.dist_eq] at hn; linarith [(abs_lt.1 hn).2]
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hlow i ε hε).and (hsum_up.and ((Filter.eventually_all_finset s).2 fun j _ ↦ hlow j _ hδ)))
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨h_i_low, h_tot_up, h_rest_low⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]; refine ⟨by linarith, ?_⟩
  have hrest_sum : (∑ j ∈ s, (φ j (x j)).toReal) - (s.card : ℝ) * (ε / (2 * M_c)) ≤
      ∑ j ∈ s, (φ j (u n j)).toReal := by
    simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun j hj ↦ (h_rest_low j hj).le
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h_tot_up
  have hcard_δ : (s.card : ℝ) * (ε / (2 * M_c)) < ε / 2 :=
    (mul_lt_mul_of_pos_right (lt_add_one (s.card : ℝ)) hδ).trans_eq
      (by dsimp [M_c]; field_simp [hM_pos.ne'])
  linarith

private lemma innerSL_piLp_comp_single [DecidableEq ι] (v : PiLp 2 E) (i : ι) :
    ((innerSL ℝ v).comp
      ((PiLp.continuousLinearEquiv 2 ℝ E).symm : (∀ j, E j) →L[ℝ] PiLp 2 E)).comp
        (.single ℝ E i) = innerSL ℝ (v i) := by
  ext u; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
    ContinuousLinearMap.single_apply, PiLp.inner_apply]
  rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [real_inner_comm]

private lemma piLp_eq_sum_single [DecidableEq ι] (z : PiLp 2 E) :
    z = ∑ i : ι, (WithLp.toLp 2 (Pi.single i (z i)) : PiLp 2 E) := by
  let eqv := PiLp.continuousLinearEquiv 2 ℝ E
  apply eqv.injective; rw [map_sum eqv]; ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun _ _ hij ↦ by simp [eqv, hij])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp [eqv]

private lemma mem_dual_subdiff_sum_piLp_iff [DecidableEq ι] {φ : ∀ i, E i → EReal}
    (hbot : ∀ i y, φ i y ≠ ⊥) {y : PiLp 2 E} {ξ : PiLp 2 E →L[ℝ] ℝ} :
    (ξ ∈ frechetSubdiff (fun z : PiLp 2 E ↦ ∑ i, φ i (z i)) y ↔
      ∀ i, (ξ.comp ((PiLp.continuousLinearEquiv 2 ℝ E).symm : (∀ j, E j) →L[ℝ] PiLp 2 E)).comp
        (.single ℝ E i) ∈ frechetSubdiff (φ i) (y i)) ∧
    ((∀ i, LowerSemicontinuousAt (φ i) (y i)) →
      (ξ ∈ limitingSubdiff (fun z : PiLp 2 E ↦ ∑ i, φ i (z i)) y ↔
        ∀ i, (ξ.comp ((PiLp.continuousLinearEquiv 2 ℝ E).symm : (∀ j, E j) →L[ℝ] PiLp 2 E)).comp
          (.single ℝ E i) ∈ limitingSubdiff (φ i) (y i))) := by
  let eqv := PiLp.continuousLinearEquiv 2 ℝ E
  have hfun : (fun z : PiLp 2 E ↦ ∑ i, φ i (z i)) = (fun u : ∀ i, E i ↦ ∑ i, φ i (u i)) ∘ eqv :=
    rfl
  have hξ : ξ = (ξ.comp (eqv.symm : (∀ i, E i) →L[ℝ] PiLp 2 E)).comp
      (eqv : PiLp 2 E →L[ℝ] ∀ i, E i) := by ext u; simp
  refine ⟨by rw [hfun, hξ, mem_frechetSubdiff_comp_continuousLinearEquiv eqv,
      mem_frechetSubdiff_sum_pi_iff hbot]; rfl, fun hlsc ↦ ?_⟩
  have hlsc' : ∀ i, LowerSemicontinuousAt (φ i) (eqv y i) := hlsc
  rw [hfun, hξ, mem_limitingSubdiff_comp_continuousLinearEquiv eqv,
    mem_limitingSubdiff_sum_pi_iff hbot hlsc']; rfl

/-- Componentwise `innerFrechetSubdiff` for a finite separable sum on `PiLp 2 E`. -/
theorem mem_innerFrechetSubdiff_sum_piLp_iff {φ : ∀ i, E i → EReal} (hbot : ∀ i y, φ i y ≠ ⊥)
    {x v : PiLp 2 E} :
    v ∈ innerFrechetSubdiff (fun z : PiLp 2 E ↦ ∑ i : ι, φ i (z i)) x ↔
      ∀ i : ι, v i ∈ innerFrechetSubdiff (φ i) (x i) := by
  classical
  rw [mem_innerFrechetSubdiff_iff, (mem_dual_subdiff_sum_piLp_iff hbot).1]
  exact forall_congr' fun i ↦ by rw [innerSL_piLp_comp_single]; rfl

/-- Componentwise `innerLimitingSubdiff` for a finite separable LSC sum on `PiLp 2 E`. -/
theorem mem_innerLimitingSubdiff_sum_piLp_iff {φ : ∀ i, E i → EReal} (hbot : ∀ i y, φ i y ≠ ⊥)
    {x v : PiLp 2 E} (hlsc : ∀ i, LowerSemicontinuousAt (φ i) (x i)) :
    v ∈ innerLimitingSubdiff (fun z : PiLp 2 E ↦ ∑ i : ι, φ i (z i)) x ↔
      ∀ i : ι, v i ∈ innerLimitingSubdiff (φ i) (x i) := by
  classical
  rw [mem_innerLimitingSubdiff_iff, (mem_dual_subdiff_sum_piLp_iff hbot).2 hlsc]
  exact forall_congr' fun i ↦ by rw [innerSL_piLp_comp_single]; rfl

/-- Componentwise orthogonal complement of `Manifold.submanifoldTangentSubspace` on `PiLp 2`. -/
theorem mem_orthogonal_submanifoldTangentSubspace_piLp_iff [∀ i, FiniteDimensional ℝ (E i)]
    {M : ∀ i, Set (E i)} {xBar v : PiLp 2 E} {r : ℕ∞ω} (hr : 1 ≤ r) {d : ι → ℕ}
    (hM : ∀ i, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E i) r (d i) (M i))
    (hx : ∀ i, xBar i ∈ M i) :
    v ∈ ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, PiLp 2 E)
        (WithLp.ofLp ⁻¹' Set.univ.pi M) xBar).map
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) xBar).toLinearMap)ᗮ ↔
      ∀ i, v i ∈ ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, E i) (M i) (xBar i)).map
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (xBar i)).toLinearMap)ᗮ := by
  have : FiniteDimensional ℝ (PiLp 2 E) :=
    (PiLp.continuousLinearEquiv 2 ℝ E).symm.toLinearEquiv.finiteDimensional
  change v ∈ (_ : Set (PiLp 2 E)) ↔ ∀ i, v i ∈ (_ : Set (E i))
  rw [← innerLimitingNormalCone_eq_orthogonal_submanifoldTangentSubspace hr
      (isEmbeddedSubmanifold_piLp hM) (fun i _ ↦ hx i), mem_innerLimitingNormalCone_piLp_iff]
  exact forall_congr' fun i ↦ by
    rw [innerLimitingNormalCone_eq_orthogonal_submanifoldTangentSubspace hr (hM i) (hx i)]

/-- Finite separable sums of `IsEmbeddedPartlySmoothAt` functionals on `PiLp 2 E` are partly
smooth relative to `WithLp.ofLp ⁻¹' Set.univ.pi M`. -/
theorem isEmbeddedPartlySmoothAt_sum_piLp [∀ i, FiniteDimensional ℝ (E i)]
    {φ : ∀ i, E i → EReal} {M : ∀ i, Set (E i)} {xBar : PiLp 2 E} (hbot : ∀ i y, φ i y ≠ ⊥)
    (hlsc : ∀ i, ∀ᶠ y in 𝓝 (xBar i), LowerSemicontinuousAt (φ i) y)
    (hps : ∀ i, IsEmbeddedPartlySmoothAt (φ i) (M i) (xBar i)) :
    IsEmbeddedPartlySmoothAt (fun z : PiLp 2 E ↦ ∑ i : ι, φ i (z i))
      (WithLp.ofLp ⁻¹' Set.univ.pi M) xBar := by
  classical
  let eqv := PiLp.continuousLinearEquiv 2 ℝ E
  have : FiniteDimensional ℝ (PiLp 2 E) := eqv.symm.toLinearEquiv.finiteDimensional
  let M_pi : Set (PiLp 2 E) := WithLp.ofLp ⁻¹' Set.univ.pi M
  let Φ : PiLp 2 E → EReal := fun z ↦ ∑ i : ι, φ i (z i)
  choose U hU hxU d hM g hg hagree using
    fun i ↦ (hps i).exists_isEmbeddedSubmanifold_and_contDiffOn
  let U_pi : Set (PiLp 2 E) := WithLp.ofLp ⁻¹' Set.univ.pi U
  have hproj_cont : ∀ i : ι, Continuous (fun y : PiLp 2 E ↦ y i) := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := E) i).comp
      (eqv : PiLp 2 E →L[ℝ] ∀ j, E j)).continuous
  have hM_pi : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, PiLp 2 E) 2 (∑ i, d i) (M_pi ∩ U_pi) := by
    rw [show M_pi ∩ U_pi = WithLp.ofLp ⁻¹' Set.univ.pi (fun i ↦ M i ∩ U i) from Set.ext fun z ↦ by
      simp [M_pi, U_pi, forall_and]]
    exact isEmbeddedSubmanifold_piLp hM
  have hlsc_bar : ∀ i, LowerSemicontinuousAt (φ i) (xBar i) := fun i ↦ (hlsc i).self_of_nhds
  have hev_lsc_pi : ∀ᶠ y : PiLp 2 E in 𝓝 xBar, ∀ i, LowerSemicontinuousAt (φ i) (y i) :=
    Filter.eventually_all.2 fun i ↦ ((hproj_cont i).tendsto xBar).eventually (hlsc i)
  refine isEmbeddedPartlySmoothAt_iff_innerLimitingNormalCone.2
    ⟨fun i _ ↦ (hps i).mem, ⟨U_pi, (isOpen_set_pi Set.finite_univ fun i _ ↦ hU i).preimage
      eqv.continuous, fun i _ ↦ hxU i, ∑ i, d i, hM_pi, fun y ↦ ∑ i, g i (y i), fun z hz ↦
      (ContDiffAt.sum fun i _ ↦ ((hg i).contDiffAt ((hU i).mem_nhds (hz i trivial))).comp z
        (((ContinuousLinearMap.proj (R := ℝ) (φ := E) i).comp
          (eqv : PiLp 2 E →L[ℝ] ∀ j, E j)).contDiff.contDiffAt)).contDiffWithinAt,
      fun y ⟨hyM, hyU⟩ ↦ by
        dsimp only [Φ]; rw [EReal.coe_finsetSum]
        exact Finset.sum_congr rfl fun i _ ↦ hagree i (y i) ⟨hyM i trivial, hyU i trivial⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · have hproj_nhds : ∀ i : ι, ∀ᶠ y : PiLp 2 E in 𝓝[M_pi] xBar,
        φ i (y i) ≠ ⊥ ∧ φ i (y i) ≠ ⊤ ∧ (innerLimitingSubdiff (φ i) (y i)).Nonempty ∧
          innerLimitingSubdiff (φ i) (y i) = innerFrechetSubdiff (φ i) (y i) := fun i ↦
      (tendsto_nhdsWithin_iff.2 ⟨((hproj_cont i).tendsto xBar).mono_left nhdsWithin_le_nhds,
        mem_of_superset self_mem_nhdsWithin fun (y : PiLp 2 E) (hy : y ∈ M_pi) ↦
          hy i trivial⟩).eventually (hps i).eventually_regular
    filter_upwards [Filter.eventually_all.2 hproj_nhds, nhdsWithin_le_nhds hev_lsc_pi] with
      y hy hy_lsc
    choose w₀ hw₀ using fun i ↦ (hy i).2.2.1
    refine ⟨ereal_finset_sum_ne_bot fun i _ ↦ hbot i (y i),
      (ereal_finset_sum_ne_top_iff fun i _ ↦ hbot i (y i)).2 fun i _ ↦ (hy i).2.1,
      ⟨WithLp.toLp 2 w₀, (mem_innerLimitingSubdiff_sum_piLp_iff hbot hy_lsc).2 hw₀⟩,
      Set.ext fun v ↦ by
        rw [mem_innerLimitingSubdiff_sum_piLp_iff hbot hy_lsc,
          mem_innerFrechetSubdiff_sum_piLp_iff hbot]
        exact forall_congr' fun i ↦ by rw [(hy i).2.2.2]⟩
  · choose w₀ hw₀ using fun i ↦
      ((eventually_nhdsWithin_iff.1 (hps i).eventually_regular).self_of_nhds (hps i).mem).2.2.1
    ext v; rw [mem_innerLimitingNormalCone_piLp_iff]
    simp only [SetLike.mem_coe, direction_affineSpan,
      ← (hps _).direction_affineSpan_eq_innerLimitingNormalCone]
    refine ⟨fun hv i ↦ ?_, fun hv ↦ ?_⟩
    · let pᵢ : PiLp 2 E →ₗ[ℝ] E i := ⟨⟨fun z ↦ z i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have hle : vectorSpan ℝ (innerLimitingSubdiff Φ xBar) ≤
          (vectorSpan ℝ (innerLimitingSubdiff (φ i) (xBar i))).comap pᵢ := by
        rw [vectorSpan_def]; refine Submodule.span_le.2 fun z hz ↦ ?_
        rcases Set.mem_vsub.1 hz with ⟨a, ha, b, hb, rfl⟩
        change a i - b i ∈ vectorSpan ℝ (innerLimitingSubdiff (φ i) (xBar i)); rw [vectorSpan_def]
        exact Submodule.subset_span (Set.vsub_mem_vsub
          ((mem_innerLimitingSubdiff_sum_piLp_iff hbot hlsc_bar).1 ha i)
          ((mem_innerLimitingSubdiff_sum_piLp_iff hbot hlsc_bar).1 hb i))
      exact hle hv
    · rw [piLp_eq_sum_single v]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      let sᵢ : E i →ₗ[ℝ] PiLp 2 E := ⟨⟨fun u ↦ WithLp.toLp 2 (Pi.single i u),
        fun a b ↦ by ext j; simp [Pi.single_add]⟩, fun c a ↦ by ext j; simp [Pi.single_smul]⟩
      let upd : E i → PiLp 2 E := fun u ↦ WithLp.toLp 2 (Function.update w₀ i u)
      have hupd : ∀ {u}, u ∈ innerLimitingSubdiff (φ i) (xBar i) →
          upd u ∈ innerLimitingSubdiff Φ xBar := fun {u} hu ↦
        (mem_innerLimitingSubdiff_sum_piLp_iff hbot hlsc_bar).2 fun j ↦ by
          by_cases hji : j = i <;> [subst hji; skip] <;> simp [upd, *]
      have hle : vectorSpan ℝ (innerLimitingSubdiff (φ i) (xBar i)) ≤
          (vectorSpan ℝ (innerLimitingSubdiff Φ xBar)).comap sᵢ := by
        rw [vectorSpan_def]; refine Submodule.span_le.2 fun u hu ↦ ?_
        rcases Set.mem_vsub.1 hu with ⟨a, ha, b, hb, rfl⟩
        have hAB : sᵢ (a - b) = upd a - upd b := by
          ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [sᵢ, upd, *]
        change sᵢ (a - b) ∈ vectorSpan ℝ (innerLimitingSubdiff Φ xBar); rw [hAB, vectorSpan_def]
        exact Submodule.subset_span (Set.vsub_mem_vsub (hupd ha) (hupd hb))
      exact hle (hv i)
  · rw [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric]; intro w hw ε hε
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, zero_lt_one, fun ζ _ _ ↦ ⟨w, (mem_innerLimitingSubdiff_sum_piLp_iff hbot
        fun i ↦ hι.elim i).2 fun i ↦ hι.elim i, by simpa [dist_self] using hε⟩⟩
    · have hw_i := (mem_innerLimitingSubdiff_sum_piLp_iff hbot hlsc_bar).1 hw
      let N_c : ℝ := (Fintype.card ι : ℝ) + 1; have hN_pos : 0 < N_c := by positivity
      choose δi hδi_pos hδi using fun i : ι ↦
        Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.1
          (hps i).isLowerSemicontinuousSetValuedWithinAt (w i) (hw_i i) (ε / N_c)
          (div_pos hε hN_pos)
      obtain ⟨δ_lsc, hδ_lsc_pos, hball_lsc⟩ := Metric.eventually_nhds_iff.1 hev_lsc_pi
      refine ⟨min δ_lsc (Finset.univ.inf' Finset.univ_nonempty δi), lt_min hδ_lsc_pos
        ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hδi_pos i), fun ζ hζ hdist ↦ ?_⟩
      have hζ_lsc : ∀ i, LowerSemicontinuousAt (φ i) (ζ i) :=
        hball_lsc (hdist.trans_le (min_le_left _ _))
      choose w' hw'_mem hw'_dist using fun i : ι ↦ hδi i (ζ i) (hζ i trivial)
        ((show dist (ζ i) (xBar i) ≤ dist ζ xBar by
            rw [dist_eq_norm, dist_eq_norm]; exact PiLp.norm_apply_le (ζ - xBar) i).trans_lt
          (hdist.trans_le ((min_le_right _ _).trans (Finset.inf'_le δi (Finset.mem_univ i)))))
      refine ⟨WithLp.toLp 2 w', (mem_innerLimitingSubdiff_sum_piLp_iff hbot hζ_lsc).2 hw'_mem,
        lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
      calc ∑ i : ι, ‖w' i - w i‖ ^ 2
          ≤ ∑ _i : ι, (ε / N_c) ^ 2 := Finset.sum_le_sum fun i _ ↦ sq_le_sq'
              (by linarith [norm_nonneg (w' i - w i), div_pos hε hN_pos])
              (by simpa only [dist_eq_norm] using (hw'_dist i).le)
        _ = (Fintype.card ι : ℝ) * (ε / N_c) ^ 2 := by simp [nsmul_eq_mul]
        _ < N_c * (ε / N_c) ^ 2 :=
            mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos (div_pos hε hN_pos) 2)
        _ = ε ^ 2 / N_c := by field_simp [hN_pos.ne']
        _ ≤ ε ^ 2 := div_le_self (sq_nonneg ε) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [Dynamics.isOuterSemicontinuousWithinAt_iff]; intro xs ys y hxsM hxst hyst hyt
    rw [mem_innerLimitingSubdiff_sum_piLp_iff hbot hlsc_bar]; intro i
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hxst.eventually hev_lsc_pi)
    exact Dynamics.isOuterSemicontinuousWithinAt_iff.1 (hps i).isOuterSemicontinuousWithinAt
      (fun n ↦ hxsM (n + N) i trivial)
      (((hproj_cont i).tendsto xBar).comp ((Filter.tendsto_add_atTop_iff_nat N).2 hxst))
      (fun n ↦ (mem_innerLimitingSubdiff_sum_piLp_iff hbot
        (hN (n + N) (Nat.le_add_left N n))).1 (hyst (n + N)) i)
      (((hproj_cont i).tendsto y).comp ((Filter.tendsto_add_atTop_iff_nat N).2 hyt))

end SeparablePiLp

end VariationalAnalysis
