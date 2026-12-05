/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Figure
public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.Generalized

/-!
# Levi's Meromorphic Extension Theorem on Euclidean Domains

This module deduces the Euclidean formulations of Levi's meromorphic extension theorem, global
uniqueness on the hull, and the moving-pole non-vacuity witness under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Euclidean Levi extension (`isMeromorphicExtOn_euclideanHartogsHull`,
   `isMeromorphicExtOn_euclideanHartogsHull_dimTwo`,
   `isMeromorphicExtOn_hartogsHull_of_hartogsFigure`)**: specialization of
   `isMeromorphicExtOn_generalizedHartogsHull` to `ℂ × ℂ × (Fin n → ℂ)`, `ℂ × ℂ`, and
   `Complex.hartogsFigure` in `ℂ × (Fin q → ℂ)` (`1 ≤ q`).
2. **Uniqueness (`eqOn_meromorphicExtension_euclideanHartogsHull`)**: global uniqueness of
   meromorphic extensions on `euclideanHartogsHull`.
3. **Non-vacuity witness (`leviMeromorphic_moving_pole_example`)**: explicit moving-pole rational
   function in `ℂ × ℂ` whose intrinsic singular locus enters `H₂_hat \ H₂`.

## Main results

* `PaperLib.SeveralComplexVariables.isMeromorphicExtOn_euclideanHartogsHull`:
  Levi's theorem on Euclidean Hartogs figures (`thm:levi-mero-levi-extension`).
* `PaperLib.SeveralComplexVariables.isMeromorphicExtOn_euclideanHartogsHull_dimTwo`,
  `PaperLib.SeveralComplexVariables.isMeromorphicExtOn_hartogsHull_of_hartogsFigure`:
  two-dimensional and `Complex.hartogsFigure` formulations (`cor:levi-mero-dim-two`).
* `PaperLib.SeveralComplexVariables.eqOn_meromorphicExtension_euclideanHartogsHull`:
  uniqueness of meromorphic extensions (`prop:levi-mero-uniqueness`).
* `PaperLib.SeveralComplexVariables.leviMeromorphic_moving_pole_example`:
  concrete moving-pole witness entering the hull (`ex:levi-mero-witness`).

## References

* E. E. Levi, *Studii sui punti singolari essenziali delle funzioni analitiche di due o più
  variabili complesse*, Ann. Mat. Pura Appl. (3) **17** (1910), 61–87.
* Y.-T. Siu, *Techniques of Extension of Analytic Objects*, Marcel Dekker, 1974.
* R. M. Range, *Holomorphic Functions and Integral Representations in Several Complex Variables*,
  Springer, 1986, `doi:10.1007/978-1-4757-1918-5`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace PaperLib.SeveralComplexVariables

/-! ### Private Product-Haar and Affine Pullback Helpers -/

section Helpers

private lemma isAddHaarMeasure_prod {G H : Type*}
    [AddGroup G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableAdd G]
    [AddGroup H] [TopologicalSpace H] [MeasurableSpace H] [MeasurableAdd H]
    (μ : Measure G) (ν : Measure H) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    [SigmaFinite μ] [SigmaFinite ν] :
    (μ.prod ν).IsAddHaarMeasure :=
  { map_add_left_eq_self := fun c ↦ by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      have hm : Measurable (fun x : G × H ↦ c + x) :=
        ((measurable_const_add c.1).comp measurable_fst).prodMk
          ((measurable_const_add c.2).comp measurable_snd)
      rw [Measure.map_apply hm (hs.prod ht)]
      have hpre : (fun x : G × H ↦ c + x) ⁻¹' (s ×ˢ t) =
          ((fun x : G ↦ c.1 + x) ⁻¹' s) ×ˢ ((fun y : H ↦ c.2 + y) ⁻¹' t) := by
        ext ⟨x, y⟩; rfl
      rw [hpre, Measure.prod_prod,
        ← Measure.map_apply (measurable_const_add c.1) hs, map_add_left_eq_self,
        ← Measure.map_apply (measurable_const_add c.2) ht, map_add_left_eq_self] }

private lemma eqOn_sdiff_of_isOpen_of_interior_eq_empty {V : Type*} [PseudoMetricSpace V]
    {W S T : Set V} {f₁ f₂ : V → ℂ} (hWs : IsOpen (W \ S)) (hT_nd : interior T = ∅)
    (hf₁ : ContinuousOn f₁ (W \ S)) (hf₂ : ContinuousOn f₂ (W \ S))
    (heq : EqOn f₁ f₂ (W \ (S ∪ T))) :
    EqOn f₁ f₂ (W \ S) := by
  have hdense : W \ S ⊆ closure ((W \ S) \ T) :=
    subset_closure_sdiff_of_isOpen_of_interior_eq_empty hWs hT_nd
  have heq' : EqOn f₁ f₂ ((W \ S) \ T) := fun z ⟨⟨hzW, hzS⟩, hzT⟩ ↦
    heq ⟨hzW, fun h ↦ h.elim hzS hzT⟩
  exact heq'.of_subset_closure hf₁ hf₂ Set.sdiff_subset hdense

private lemma isMeromorphicExtOn_inter_domain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {S U₁ U₂ : Set V}
    (hf : Complex.IsMeromorphicExtOn f S U₁) (hU₂ : IsOpen U₂) (hsub : U₂ ⊆ U₁) :
    Complex.IsMeromorphicExtOn f (S ∩ U₂) U₂ := by
  have h1 := hf.mono_domain hU₂ hsub
  refine ⟨h1.1.mono (fun _ hx ↦ ⟨hx.1, fun hs ↦ hx.2 ⟨hs, hx.1⟩⟩), fun p hp ↦ ?_⟩
  obtain ⟨_, r, hr, hball, g, h, hg, hh, hq, heq⟩ := h1.2 p hp
  exact ⟨hp, r, hr, hball, g, h, hg, hh, hq,
    fun z hz ↦ heq z ⟨hz.1, fun hs ↦ hz.2 ⟨hs, hball hz.1⟩⟩⟩

private lemma measure_image_linearEquiv_eq_zero {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    {μ : Measure V} {ν : Measure W} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (L : V ≃L[ℂ] W) {S : Set V} (hS : μ S = 0) :
    ν (L '' S) = 0 := by
  have himg : L '' S = (fun w ↦ L.symm w + 0) ⁻¹' S := by
    ext w
    simp only [Set.mem_image, Set.mem_preimage, add_zero]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (by simpa only [L.symm_apply_apply] using hv),
      fun hw ↦ ⟨L.symm w, hw, L.apply_symm_apply w⟩⟩
  rw [himg]
  exact measure_preimage_affine_eq_zero L.symm 0 hS

private lemma interior_image_linearEquiv_eq_empty {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V ≃L[ℂ] W) {S : Set V} (hS : interior S = ∅) :
    interior (L '' S) = ∅ := by
  have himg : L '' S = (fun w ↦ L.symm w + (0 : V)) ⁻¹' S := by
    ext w
    simp only [Set.mem_image, Set.mem_preimage, add_zero]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (by simpa only [L.symm_apply_apply] using hv),
      fun hw ↦ ⟨L.symm w, hw, L.apply_symm_apply w⟩⟩
  rw [himg]
  exact interior_preimage_affine_eq_empty L.symm 0 hS

private lemma isMeromorphicExtOn_generalizedHartogsHull_of_linearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [MeasurableSpace (ℂ × (ℂ × E))] [BorelSpace (ℂ × (ℂ × E))]
    [MeasurableSpace F] [BorelSpace F]
    {μE : Measure (ℂ × (ℂ × E))} [μE.IsAddHaarMeasure]
    {μF : Measure F} [μF.IsAddHaarMeasure]
    (L : (ℂ × (ℂ × E)) ≃L[ℂ] F)
    {B B₀ : Set (ℂ × E)} {c₂ : ℂ} {r₁ r₂ : ℝ} {S₀ : Set F} {F_fn : F → ℂ}
    (hBo : IsOpen B) (_hBne : B.Nonempty) (_hBc : IsPreconnected B)
    (hB₀o : IsOpen B₀) (_hB₀ne : B₀.Nonempty) (_hB₀B : B₀ ⊆ B)
    (_hr₁ : 0 < r₁) (_hr₁₂ : r₁ < r₂)
    (_hS₀_sub : S₀ ⊆ L '' generalizedHartogsFigure c₂ r₁ r₂ B B₀)
    (hS₀_closed : IsOpen ((L '' generalizedHartogsFigure c₂ r₁ r₂ B B₀) \ S₀))
    (hS₀_nd : interior S₀ = ∅) (hS₀_null : μF S₀ = 0)
    (hF : Complex.IsMeromorphicExtOn F_fn S₀ (L '' generalizedHartogsFigure c₂ r₁ r₂ B B₀))
    (hext : ∀ {S_gen : Set (ℂ × (ℂ × E))} {f_gen : ℂ × (ℂ × E) → ℂ},
      S_gen ⊆ generalizedHartogsFigure c₂ r₁ r₂ B B₀ →
      IsOpen (generalizedHartogsFigure c₂ r₁ r₂ B B₀ \ S_gen) →
      interior S_gen = ∅ → μE S_gen = 0 →
      Complex.IsMeromorphicExtOn f_gen S_gen (generalizedHartogsFigure c₂ r₁ r₂ B B₀) →
      ∃ (S : Set (ℂ × (ℂ × E))) (f_ext : ℂ × (ℂ × E) → ℂ),
        S ⊆ generalizedHartogsHull c₂ r₂ B ∧
        IsOpen (generalizedHartogsHull c₂ r₂ B \ S) ∧
        interior S = ∅ ∧ μE S = 0 ∧
        Complex.IsMeromorphicExtOn f_ext S (generalizedHartogsHull c₂ r₂ B) ∧
        EqOn f_ext f_gen (generalizedHartogsFigure c₂ r₁ r₂ B B₀ \ (S ∪ S_gen))) :
    ∃ (S : Set F) (F_ext : F → ℂ),
      S ⊆ L '' generalizedHartogsHull c₂ r₂ B ∧
      IsOpen ((L '' generalizedHartogsHull c₂ r₂ B) \ S) ∧
      interior S = ∅ ∧ μF S = 0 ∧
      Complex.IsMeromorphicExtOn F_ext S (L '' generalizedHartogsHull c₂ r₂ B) ∧
      EqOn F_ext F_fn ((L '' generalizedHartogsFigure c₂ r₁ r₂ B B₀) \ (S ∪ S₀)) := by
  let H_gen := generalizedHartogsFigure c₂ r₁ r₂ B B₀
  let H_hat := generalizedHartogsHull c₂ r₂ B
  let S_gen : Set (ℂ × (ℂ × E)) := (fun z ↦ L z + 0) ⁻¹' S₀ ∩ H_gen
  let f_gen : ℂ × (ℂ × E) → ℂ := fun z ↦ F_fn (L z)
  have hS_gen_sub : S_gen ⊆ H_gen := Set.inter_subset_right
  have hH_gen_o : IsOpen H_gen := isOpen_generalizedHartogsFigure hBo hB₀o
  have hS_gen_closed : IsOpen (H_gen \ S_gen) := by
    have himg : H_gen \ S_gen = L.toHomeomorph ⁻¹' ((L '' H_gen) \ S₀) := by
      ext z
      simp only [S_gen, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, add_zero,
        ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_image, L.injective.eq_iff, exists_eq_right]
      exact ⟨fun ⟨hzH, hn⟩ ↦ ⟨hzH, fun hS₀ ↦ hn ⟨hS₀, hzH⟩⟩,
        fun ⟨hzH, hn⟩ ↦ ⟨hzH, fun h ↦ hn h.1⟩⟩
    rw [himg]
    exact hS₀_closed.preimage L.toHomeomorph.continuous
  have hS_gen_nd : interior S_gen = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have h0 : x ∈ interior ((fun z ↦ L z + 0) ⁻¹' S₀) :=
      interior_mono Set.inter_subset_left hx
    rwa [interior_preimage_affine_eq_empty L 0 hS₀_nd] at h0
  have hS_gen_null : μE S_gen = 0 :=
    measure_mono_null Set.inter_subset_left (measure_preimage_affine_eq_zero L 0 hS₀_null)
  have hf_gen : Complex.IsMeromorphicExtOn f_gen S_gen H_gen := by
    have h1 := Complex.IsMeromorphicExtOn.comp_affine_of_isOpenMap (S := S_gen) hF hH_gen_o
      L.toContinuousLinearMap 0 L.toHomeomorph.isOpenMap
      (fun z hz ↦ ⟨z, hz, by simp only [ContinuousLinearEquiv.coe_coe, add_zero]⟩)
      (fun z ⟨hzH, hzS⟩ ↦
        ⟨⟨z, hzH, by simp only [ContinuousLinearEquiv.coe_coe, add_zero]⟩,
          fun hs ↦ hzS ⟨by simpa only [Set.mem_preimage, ContinuousLinearEquiv.coe_coe,
            add_zero] using hs, hzH⟩⟩)
    simpa only [f_gen, ContinuousLinearEquiv.coe_coe, add_zero] using h1
  obtain ⟨S_ext, f_ext, hS_sub, hS_closed, hS_nd, hS_null, hf_ext_mero, heq_ext⟩ :=
    hext hS_gen_sub hS_gen_closed hS_gen_nd hS_gen_null hf_gen
  refine ⟨L '' S_ext, fun w ↦ f_ext (L.symm w), Set.image_mono hS_sub, ?_,
    interior_image_linearEquiv_eq_empty L hS_nd, measure_image_linearEquiv_eq_zero L hS_null,
    ?_, ?_⟩
  · have himg : (L '' H_hat) \ (L '' S_ext) = L.symm.toHomeomorph ⁻¹' (H_hat \ S_ext) := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_image, Set.mem_preimage,
        ContinuousLinearEquiv.coe_toHomeomorph]
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hn⟩
        rw [L.symm_apply_apply]
        exact ⟨hz, fun hs ↦ hn ⟨z, hs, rfl⟩⟩
      · rintro ⟨hz, hn⟩
        refine ⟨⟨L.symm w, hz, L.apply_symm_apply w⟩, ?_⟩
        rintro ⟨z, hs, rfl⟩
        rw [L.symm_apply_apply] at hn
        exact hn hs
    rw [himg]
    exact hS_closed.preimage L.symm.toHomeomorph.continuous
  · have hL_hat_o : IsOpen (L '' H_hat) :=
      L.toHomeomorph.isOpenMap _ (isOpen_generalizedHartogsHull hBo)
    have h2 := Complex.IsMeromorphicExtOn.comp_affine_of_isOpenMap (S := L '' S_ext) hf_ext_mero
      hL_hat_o L.symm.toContinuousLinearMap 0 L.symm.toHomeomorph.isOpenMap
      (fun w ⟨z, hz, hw⟩ ↦ by
        rw [← hw]
        simpa only [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply, add_zero] using hz)
      (fun w ⟨⟨z, hz, hw⟩, hn⟩ ↦ by
        subst hw
        simp only [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply, add_zero]
        exact ⟨hz, fun hs ↦ hn ⟨z, hs, rfl⟩⟩)
    simpa only [ContinuousLinearEquiv.coe_coe, add_zero] using h2
  · rintro w ⟨⟨z, hzH, rfl⟩, hwn⟩
    have hz_S_ext : z ∉ S_ext := fun hs ↦ hwn (Or.inl ⟨z, hs, rfl⟩)
    have hz_S_gen : z ∉ S_gen := fun hs ↦ hwn (Or.inr (by simpa [S_gen] using hs.1))
    have heq := heq_ext ⟨hzH, fun h ↦ h.elim hz_S_ext hz_S_gen⟩
    simpa only [f_gen, L.symm_apply_apply] using heq

end Helpers

/-! ### Euclidean Levi Extension, Two-Dimensional Case, Uniqueness, and Moving-Pole Witness -/

section EuclideanLeviExtension

/-- **Levi's meromorphic extension theorem on Euclidean Hartogs figures
(`thm:levi-mero-levi-extension`)**: for `n : ℕ` (with `q = n + 1`), `c₁ c₂ : ℂ`, `0 < r₀ < R`,
`0 < r₁ < r₂`, and nonempty connected open `V'' ⊆ Fin n → ℂ`, every function
`F : ℂ × ℂ × (Fin n → ℂ) → ℂ` meromorphic on `euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V''` off
a relatively closed, nowhere-dense, Lebesgue-null singular locus `S₀` extends to a meromorphic
function `F_ext` on `euclideanHartogsHull c₁ c₂ R r₂ V''` off a relatively closed, nowhere-dense,
Lebesgue-null singular locus `S`, agreeing with `F` on
`euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'' \ (S ∪ S₀)`. -/
theorem isMeromorphicExtOn_euclideanHartogsHull {n : ℕ}
    {c₁ c₂ : ℂ} {r₀ R r₁ r₂ : ℝ} {V'' : Set (Fin n → ℂ)}
    {S₀ : Set (ℂ × ℂ × (Fin n → ℂ))} {F : ℂ × ℂ × (Fin n → ℂ) → ℂ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hV''o : IsOpen V'') (hV''ne : V''.Nonempty) (hV''c : IsPreconnected V'')
    (hS₀_sub : S₀ ⊆ euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'')
    (hS₀_closed : IsOpen (euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'' \ S₀))
    (hS₀_nd : interior S₀ = ∅) (hS₀_null : volume S₀ = 0)
    (hf : Complex.IsMeromorphicExtOn F S₀ (euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'')) :
    ∃ (S : Set (ℂ × ℂ × (Fin n → ℂ))) (F_ext : ℂ × ℂ × (Fin n → ℂ) → ℂ),
      S ⊆ euclideanHartogsHull c₁ c₂ R r₂ V'' ∧
      IsOpen (euclideanHartogsHull c₁ c₂ R r₂ V'' \ S) ∧
      interior S = ∅ ∧
      volume S = 0 ∧
      Complex.IsMeromorphicExtOn F_ext S (euclideanHartogsHull c₁ c₂ R r₂ V'') ∧
      EqOn F_ext F (euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'' \ (S ∪ S₀)) := by
  have : (volume : Measure (ℂ × (Fin n → ℂ))).IsAddHaarMeasure :=
    isAddHaarMeasure_prod volume volume
  have : (volume : Measure (ℂ × (ℂ × (Fin n → ℂ)))).IsAddHaarMeasure :=
    isAddHaarMeasure_prod volume volume
  let B : Set (ℂ × (Fin n → ℂ)) := Metric.ball c₁ R ×ˢ V''
  let B₀ : Set (ℂ × (Fin n → ℂ)) := Metric.ball c₁ r₀ ×ˢ V''
  have hBo : IsOpen B := isOpen_ball.prod hV''o
  have hB₀o : IsOpen B₀ := isOpen_ball.prod hV''o
  have hBne : B.Nonempty := (Metric.nonempty_ball.mpr (hr₀.trans hr₀R)).prod hV''ne
  have hB₀ne : B₀.Nonempty := (Metric.nonempty_ball.mpr hr₀).prod hV''ne
  have hBc : IsPreconnected B := (convex_ball c₁ R).isPreconnected.prod hV''c
  have hB₀B : B₀ ⊆ B := Set.prod_mono (Metric.ball_subset_ball hr₀R.le) Subset.rfl
  let L : (ℂ × (ℂ × (Fin n → ℂ))) ≃L[ℂ] (ℂ × ℂ × (Fin n → ℂ)) :=
    { toFun := fun q ↦ (q.2.1, q.1, q.2.2)
      invFun := fun q ↦ (q.2.1, q.1, q.2.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      continuous_invFun :=
        (continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) }
  have hL_fig : L '' generalizedHartogsFigure c₂ r₁ r₂ B B₀ =
      euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'' := by
    ext ⟨z₁, w₁, w''⟩
    simp only [Set.mem_image, L, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, mem_generalizedHartogsFigure_iff,
      mem_euclideanHartogsFigure_iff, B, B₀, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨w₁', z₁', w'', hw, h_eq⟩
      rcases Prod.ext_iff.mp h_eq with ⟨rfl, h_eq2⟩
      rcases Prod.ext_iff.mp h_eq2 with ⟨rfl, rfl⟩
      rcases hw with ⟨hw1, hz1, hw''⟩ | ⟨hw1, hz1, hw''⟩
      · exact Or.inl ⟨hz1, hw1, hw''⟩
      · exact Or.inr ⟨hz1, hw1, hw''⟩
    · rintro (⟨hz1, hw1, hw''⟩ | ⟨hz1, hw1, hw''⟩)
      · exact ⟨w₁, z₁, w'', Or.inl ⟨hw1, hz1, hw''⟩, rfl⟩
      · exact ⟨w₁, z₁, w'', Or.inr ⟨hw1, hz1, hw''⟩, rfl⟩
  have hL_hull : L '' generalizedHartogsHull c₂ r₂ B =
      euclideanHartogsHull c₁ c₂ R r₂ V'' := by
    ext ⟨z₁, w₁, w''⟩
    simp only [Set.mem_image, L, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, mem_generalizedHartogsHull_iff,
      mem_euclideanHartogsHull_iff, B, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨w₁', z₁', w'', ⟨hw1, hz1, hw''⟩, h_eq⟩
      rcases Prod.ext_iff.mp h_eq with ⟨rfl, h_eq2⟩
      rcases Prod.ext_iff.mp h_eq2 with ⟨rfl, rfl⟩
      exact ⟨hz1, hw1, hw''⟩
    · rintro ⟨hz1, hw1, hw''⟩
      exact ⟨w₁, z₁, w'', ⟨hw1, hz1, hw''⟩, rfl⟩
  rw [← hL_fig] at hS₀_sub hS₀_closed hf
  rw [← hL_hull, ← hL_fig]
  exact isMeromorphicExtOn_generalizedHartogsHull_of_linearEquiv (μE := volume) (μF := volume) L hBo
    hBne hBc hB₀o hB₀ne hB₀B hr₁ hr₁₂ hS₀_sub hS₀_closed hS₀_nd hS₀_null hf
    (fun hS hSc hSnd hSnul hf' ↦ isMeromorphicExtOn_generalizedHartogsHull hBo hBne hBc hB₀o hB₀ne
      hB₀B hr₁ hr₁₂ hS hSc hSnd hSnul hf')

/-- **Two-dimensional Levi's meromorphic extension theorem (`cor:levi-mero-dim-two` (1))**:
let `c₁, c₂ : ℂ`, `0 < r₀ < R`, `0 < r₁ < r₂`, and let `F : ℂ × ℂ → ℂ` be meromorphic on
`H₂ := (Metric.ball c₁ r₀ ×ˢ Metric.ball c₂ r₂) ∪ (Metric.ball c₁ R ×ˢ {w₁ | r₁ < ‖w₁ - c₂‖ ∧
‖w₁ - c₂‖ < r₂})` off a relatively closed, nowhere-dense, Lebesgue-null set `S₀ ⊆ H₂`. Then `F`
extends meromorphically to `Metric.ball c₁ R ×ˢ Metric.ball c₂ r₂` off a relatively closed,
nowhere-dense, Lebesgue-null set `S`. -/
theorem isMeromorphicExtOn_euclideanHartogsHull_dimTwo
    {c₁ c₂ : ℂ} {r₀ R r₁ r₂ : ℝ} {S₀ : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (_hS₀_sub : S₀ ⊆ (Metric.ball c₁ r₀ ×ˢ Metric.ball c₂ r₂) ∪
      (Metric.ball c₁ R ×ˢ {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂}))
    (hS₀_closed : IsOpen (((Metric.ball c₁ r₀ ×ˢ Metric.ball c₂ r₂) ∪
      (Metric.ball c₁ R ×ˢ {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂})) \ S₀))
    (hS₀_nd : interior S₀ = ∅) (hS₀_null : volume S₀ = 0)
    (hf : Complex.IsMeromorphicExtOn F S₀
      ((Metric.ball c₁ r₀ ×ˢ Metric.ball c₂ r₂) ∪
        (Metric.ball c₁ R ×ˢ {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂}))) :
    ∃ (S : Set (ℂ × ℂ)) (F_ext : ℂ × ℂ → ℂ),
      S ⊆ Metric.ball c₁ R ×ˢ Metric.ball c₂ r₂ ∧
      IsOpen ((Metric.ball c₁ R ×ˢ Metric.ball c₂ r₂) \ S) ∧
      interior S = ∅ ∧
      volume S = 0 ∧
      Complex.IsMeromorphicExtOn F_ext S (Metric.ball c₁ R ×ˢ Metric.ball c₂ r₂) ∧
      EqOn F_ext F
        (((Metric.ball c₁ r₀ ×ˢ Metric.ball c₂ r₂) ∪
          (Metric.ball c₁ R ×ˢ {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂})) \ (S ∪ S₀)) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := isAddHaarMeasure_prod volume volume
  have : (volume : Measure (ℂ × (Fin 0 → ℂ))).IsAddHaarMeasure :=
    isAddHaarMeasure_prod volume volume
  have : (volume : Measure (ℂ × ℂ × (Fin 0 → ℂ))).IsAddHaarMeasure :=
    isAddHaarMeasure_prod volume volume
  let H₂ : Set (ℂ × ℂ) := (Metric.ball c₁ r₀ ×ˢ Metric.ball c₂ r₂) ∪
    (Metric.ball c₁ R ×ˢ {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂})
  let H₂_hat : Set (ℂ × ℂ) := Metric.ball c₁ R ×ˢ Metric.ball c₂ r₂
  let e : (ℂ × ℂ × (Fin 0 → ℂ)) ≃L[ℂ] (ℂ × ℂ) :=
    { toFun := fun q ↦ (q.1, q.2.1)
      invFun := fun q ↦ (q.1, q.2, fun i ↦ Fin.elim0 i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ Prod.ext rfl (Prod.ext rfl (funext fun i ↦ Fin.elim0 i))
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.prodMk continuous_const) }
  let H_3 := euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ (Set.univ : Set (Fin 0 → ℂ))
  let H_3_hat := euclideanHartogsHull c₁ c₂ R r₂ (Set.univ : Set (Fin 0 → ℂ))
  have he_fig : e ⁻¹' H₂ = H_3 := by
    ext ⟨z₁, w₁, w''⟩
    simp [H₂, H_3, e, mem_euclideanHartogsFigure_iff]
  have he_hat : e ⁻¹' H₂_hat = H_3_hat := by
    ext ⟨z₁, w₁, w''⟩
    simp [H₂_hat, H_3_hat, e, mem_euclideanHartogsHull_iff]
  have he_img_fig : e '' H_3 = H₂ := by
    rw [← he_fig, Set.image_preimage_eq _ e.surjective]
  have he_img_hat : e '' H_3_hat = H₂_hat := by
    rw [← he_hat, Set.image_preimage_eq _ e.surjective]
  have hH_3_o : IsOpen H_3 := isOpen_euclideanHartogsFigure isOpen_univ
  let S₃ := (fun q ↦ e q + 0) ⁻¹' S₀ ∩ H_3
  let F₃ := fun q ↦ F (e q)
  have hS₃_sub : S₃ ⊆ H_3 := Set.inter_subset_right
  have hS₃_closed : IsOpen (H_3 \ S₃) := by
    have heq : H_3 \ S₃ = H_3 ∩ e.toHomeomorph ⁻¹' (H₂ \ S₀) := by
      ext q
      simp only [S₃, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, add_zero,
        ContinuousLinearEquiv.coe_toHomeomorph]
      refine ⟨fun ⟨hq, hn⟩ ↦ ⟨hq, ?_, fun hs ↦ hn ⟨hs, hq⟩⟩, fun ⟨hq, _, hn⟩ ↦ ⟨hq, fun h ↦ hn h.1⟩⟩
      simpa only [← Set.mem_preimage, he_fig] using hq
    rw [heq]; exact hH_3_o.inter (hS₀_closed.preimage e.toHomeomorph.continuous)
  have hS₃_nd : interior S₃ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have h0 : x ∈ interior ((fun q ↦ e q + 0) ⁻¹' S₀) := interior_mono Set.inter_subset_left hx
    rwa [interior_preimage_affine_eq_empty e 0 hS₀_nd] at h0
  have hS₃_null : volume S₃ = 0 :=
    measure_mono_null Set.inter_subset_left (measure_preimage_affine_eq_zero e 0 hS₀_null)
  have hF₃_mero : Complex.IsMeromorphicExtOn F₃ S₃ H_3 := by
    have he_fig' : ∀ q ∈ H_3, e q ∈ H₂ := fun q hq ↦ by
      rw [← Set.mem_preimage, he_fig]; exact hq
    have h1 := Complex.IsMeromorphicExtOn.comp_affine_of_isOpenMap (S := S₃) hf hH_3_o
      e.toContinuousLinearMap 0 e.toHomeomorph.isOpenMap
      (fun q hq ↦ by simpa only [ContinuousLinearEquiv.coe_coe, add_zero] using he_fig' q hq)
      (fun q ⟨hq, hns⟩ ↦
        ⟨by simpa only [ContinuousLinearEquiv.coe_coe, add_zero] using he_fig' q hq,
          fun hs ↦ hns ⟨by simpa only [Set.mem_preimage, ContinuousLinearEquiv.coe_coe,
            add_zero] using hs, hq⟩⟩)
    simpa only [F₃, ContinuousLinearEquiv.coe_coe, add_zero] using h1
  obtain ⟨S_ext, F_ext, hS_sub, hS_closed, hS_nd, hS_null, hF_mero, hF_eq⟩ :=
    isMeromorphicExtOn_euclideanHartogsHull hr₀ hr₀R hr₁ hr₁₂ isOpen_univ Set.univ_nonempty
      isPreconnected_univ hS₃_sub hS₃_closed hS₃_nd hS₃_null hF₃_mero
  refine ⟨e '' S_ext, fun q ↦ F_ext (e.symm q), ?_, ?_,
    interior_image_linearEquiv_eq_empty e hS_nd, measure_image_linearEquiv_eq_zero e hS_null,
    ?_, ?_⟩
  · have hmono : e '' S_ext ⊆ e '' H_3_hat := Set.image_mono hS_sub
    simpa only [he_img_hat] using hmono
  · have heq : H₂_hat \ (e '' S_ext) = e.symm.toHomeomorph ⁻¹' (H_3_hat \ S_ext) := by
      ext q; simp only [Set.mem_sdiff, Set.mem_image, Set.mem_preimage,
        ContinuousLinearEquiv.coe_toHomeomorph, ← he_hat]
      constructor
      · rintro ⟨hq, hn⟩; exact ⟨by simpa using hq, fun hs ↦ hn ⟨e.symm q, hs, e.apply_symm_apply q⟩⟩
      · rintro ⟨hq, hn⟩
        refine ⟨by simpa using hq, ?_⟩
        rintro ⟨z, hz, rfl⟩
        rw [e.symm_apply_apply] at hn
        exact hn hz
    rw [heq]; exact hS_closed.preimage e.symm.toHomeomorph.continuous
  · have hH₂_hat_o : IsOpen H₂_hat := isOpen_ball.prod isOpen_ball
    have he_symm_hat : ∀ q ∈ H₂_hat, e.symm q ∈ H_3_hat := fun q hq ↦ by
      rw [← he_hat, Set.mem_preimage, e.apply_symm_apply]; exact hq
    have h1 := Complex.IsMeromorphicExtOn.comp_affine_of_isOpenMap (S := e '' S_ext) hF_mero
      hH₂_hat_o e.symm.toContinuousLinearMap 0 e.symm.toHomeomorph.isOpenMap
      (fun q hq ↦ by simpa only [ContinuousLinearEquiv.coe_coe, add_zero] using he_symm_hat q hq)
      (fun q ⟨hq, hn⟩ ↦
        ⟨by simpa only [ContinuousLinearEquiv.coe_coe, add_zero] using he_symm_hat q hq,
          fun hs ↦ hn ⟨e.symm q, by simpa only [ContinuousLinearEquiv.coe_coe,
            add_zero] using hs, e.apply_symm_apply q⟩⟩)
    simpa only [ContinuousLinearEquiv.coe_coe, add_zero] using h1
  · intro q ⟨hqH, hqn⟩
    have h1 : e.symm q ∈ H_3 := by
      have hq' : q ∈ H₂ := hqH
      rw [← he_img_fig] at hq'
      rcases hq' with ⟨z, hz, hzq⟩
      rw [← hzq, e.symm_apply_apply]
      exact hz
    have h2 : e.symm q ∉ S_ext := fun hs ↦ hqn (Or.inl ⟨e.symm q, hs, e.apply_symm_apply q⟩)
    have h3 : e.symm q ∉ S₃ := fun hs ↦ hqn (Or.inr (by simpa [S₃, e.apply_symm_apply] using hs.1))
    have heq := hF_eq ⟨h1, fun h ↦ h.elim h2 h3⟩
    simpa only [F₃, e.apply_symm_apply] using heq

/-- **Levi's meromorphic extension theorem on `Complex.hartogsFigure`
(`cor:levi-mero-dim-two` (2))**: for `q ≥ 1`, `c₂ : ℂ`, `0 < r₁ < r₂`, nonempty connected open
`V ⊆ Fin q → ℂ`, and nonempty open `W ⊆ V`, every function `F : ℂ × (Fin q → ℂ) → ℂ`
meromorphic on `Complex.hartogsFigure c₂ r₁ r₂ V W` off a relatively closed, nowhere-dense,
Lebesgue-null set `S₀` extends meromorphically to `Complex.hartogsAmbient c₂ r₂ V` off a
relatively closed, nowhere-dense, Lebesgue-null set `S`, agreeing with `F` on
`Complex.hartogsFigure c₂ r₁ r₂ V W \ (S ∪ S₀)`. -/
theorem isMeromorphicExtOn_hartogsHull_of_hartogsFigure {q : ℕ} (hq : 1 ≤ q)
    {c₂ : ℂ} {r₁ r₂ : ℝ} {V W : Set (Fin q → ℂ)}
    {S₀ : Set (ℂ × (Fin q → ℂ))} {F : ℂ × (Fin q → ℂ) → ℂ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hVo : IsOpen V) (hVne : V.Nonempty) (hVc : IsPreconnected V)
    (hWo : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ V)
    (hS₀_sub : S₀ ⊆ Complex.hartogsFigure c₂ r₁ r₂ V W)
    (hS₀_closed : IsOpen (Complex.hartogsFigure c₂ r₁ r₂ V W \ S₀))
    (hS₀_nd : interior S₀ = ∅) (hS₀_null : volume S₀ = 0)
    (hf : Complex.IsMeromorphicExtOn F S₀ (Complex.hartogsFigure c₂ r₁ r₂ V W)) :
    ∃ (S : Set (ℂ × (Fin q → ℂ))) (F_ext : ℂ × (Fin q → ℂ) → ℂ),
      S ⊆ Complex.hartogsAmbient c₂ r₂ V ∧
      IsOpen (Complex.hartogsAmbient c₂ r₂ V \ S) ∧
      interior S = ∅ ∧
      volume S = 0 ∧
      Complex.IsMeromorphicExtOn F_ext S (Complex.hartogsAmbient c₂ r₂ V) ∧
      EqOn F_ext F (Complex.hartogsFigure c₂ r₁ r₂ V W \ (S ∪ S₀)) := by
  let m := q - 1
  have hm : m + 1 = q := Nat.sub_add_cancel hq
  have : (volume : Measure (ℂ × (Fin m → ℂ))).IsAddHaarMeasure :=
    isAddHaarMeasure_prod volume volume
  have : (volume : Measure (ℂ × (ℂ × (Fin m → ℂ)))).IsAddHaarMeasure :=
    isAddHaarMeasure_prod volume volume
  have : (volume : Measure (ℂ × (Fin q → ℂ))).IsAddHaarMeasure :=
    isAddHaarMeasure_prod volume volume
  let e_split : (ℂ × (Fin m → ℂ)) ≃L[ℂ] (Fin (m + 1) → ℂ) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun v ↦ (v 0, Fin.tail v)
      map_add' := fun a b ↦ funext fun i ↦ by refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c p ↦ funext fun i ↦ by refine Fin.cases ?_ ?_ i <;> simp
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (funext fun i ↦ by simp)
      right_inv := fun v ↦ Fin.cons_self_tail v
      continuous_toFun := continuous_pi fun i ↦
        Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
      continuous_invFun :=
        (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ) }
  let e_cast : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin q → ℂ) :=
    ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) (finCongr hm)
  let e_base : (ℂ × (Fin m → ℂ)) ≃L[ℂ] (Fin q → ℂ) := e_split.trans e_cast
  let L : (ℂ × (ℂ × (Fin m → ℂ))) ≃L[ℂ] (ℂ × (Fin q → ℂ)) :=
    (ContinuousLinearEquiv.refl ℂ ℂ).prodCongr e_base
  let B : Set (ℂ × (Fin m → ℂ)) := e_base ⁻¹' V
  let B₀ : Set (ℂ × (Fin m → ℂ)) := e_base ⁻¹' W
  have hBo : IsOpen B := hVo.preimage e_base.continuous
  have hB₀o : IsOpen B₀ := hWo.preimage e_base.continuous
  have hBne : B.Nonempty := by
    obtain ⟨v, hv⟩ := hVne
    exact ⟨e_base.symm v, by simpa [B] using hv⟩
  have hB₀ne : B₀.Nonempty := by
    obtain ⟨w, hw⟩ := hWne
    exact ⟨e_base.symm w, by simpa [B₀] using hw⟩
  have hBc : IsPreconnected B := by
    have heq : B = e_base.symm '' V := by
      ext x; simp only [B, Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨e_base x, hx, e_base.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, e_base.apply_symm_apply]; exact hy⟩
    rw [heq]; exact hVc.image _ e_base.symm.continuous.continuousOn
  have hB₀B : B₀ ⊆ B := Set.preimage_mono hWV
  have hL_fig : L '' generalizedHartogsFigure c₂ r₁ r₂ B B₀ =
      Complex.hartogsFigure c₂ r₁ r₂ V W := by
    ext ⟨w₁, z⟩
    simp only [Set.mem_image, L, ContinuousLinearEquiv.prodCongr_apply,
      mem_generalizedHartogsFigure_iff, Complex.mem_hartogsFigure_iff, B, B₀, Set.mem_preimage,
      Prod.exists]
    constructor
    · rintro ⟨w₁', b, hb, h_mem, h_eq⟩
      rcases Prod.ext_iff.mp h_eq with ⟨h1, h2⟩
      simp only [ContinuousLinearEquiv.refl_apply] at h1
      dsimp only at h2
      rw [← h1, ← h2]
      exact h_mem.symm
    · intro h
      refine ⟨w₁, (e_base.symm z).1, (e_base.symm z).2, ?_,
        Prod.ext rfl (e_base.apply_symm_apply z)⟩
      simpa only [Prod.mk.eta, e_base.apply_symm_apply] using h.symm
  have hL_hat : L '' generalizedHartogsHull c₂ r₂ B = Complex.hartogsAmbient c₂ r₂ V := by
    ext ⟨w₁, z⟩
    simp only [Set.mem_image, L, ContinuousLinearEquiv.prodCongr_apply,
      mem_generalizedHartogsHull_iff, Complex.mem_hartogsAmbient_iff, B, Set.mem_preimage,
      Prod.exists]
    constructor
    · rintro ⟨w₁', b, hb, h_mem, h_eq⟩
      rcases Prod.ext_iff.mp h_eq with ⟨h1, h2⟩
      simp only [ContinuousLinearEquiv.refl_apply] at h1
      dsimp only at h2
      rw [← h1, ← h2]
      exact h_mem
    · intro ⟨hw, hz⟩
      exact ⟨w₁, (e_base.symm z).1, (e_base.symm z).2,
        ⟨hw, by simpa only [Prod.mk.eta, e_base.apply_symm_apply] using hz⟩,
        Prod.ext rfl (e_base.apply_symm_apply z)⟩
  rw [← hL_fig] at hS₀_sub hS₀_closed hf
  rw [← hL_hat, ← hL_fig]
  exact isMeromorphicExtOn_generalizedHartogsHull_of_linearEquiv (μE := volume) (μF := volume) L hBo
    hBne hBc hB₀o hB₀ne hB₀B hr₁ hr₁₂ hS₀_sub hS₀_closed hS₀_nd hS₀_null hf
    (fun hS hSc hSnd hSnul hf' ↦ isMeromorphicExtOn_generalizedHartogsHull hBo hBne hBc hB₀o hB₀ne
      hB₀B hr₁ hr₁₂ hS hSc hSnd hSnul hf')

/-- **Uniqueness of meromorphic extensions on Euclidean Hartogs figures
(`prop:levi-mero-uniqueness`)**: under the geometric hypotheses of
`isMeromorphicExtOn_euclideanHartogsHull`, any two meromorphic extensions `F₁, F₂` on
`euclideanHartogsHull c₁ c₂ R r₂ V''` off relatively closed, nowhere-dense singular sets `S₁, S₂`
that agree with `F` on `H \ (Sᵢ ∪ S₀)` agree everywhere on
`euclideanHartogsHull c₁ c₂ R r₂ V'' \ (S₁ ∪ S₂)`. -/
theorem eqOn_meromorphicExtension_euclideanHartogsHull {n : ℕ}
    {c₁ c₂ : ℂ} {r₀ R r₁ r₂ : ℝ} {V'' : Set (Fin n → ℂ)}
    {S₀ S₁ S₂ : Set (ℂ × ℂ × (Fin n → ℂ))} {F F₁ F₂ : ℂ × ℂ × (Fin n → ℂ) → ℂ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hV''o : IsOpen V'') (hV''ne : V''.Nonempty) (hV''c : IsPreconnected V'')
    (_hS₀_sub : S₀ ⊆ euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'')
    (hS₀_nd : interior S₀ = ∅)
    (hS₁_sub : S₁ ⊆ euclideanHartogsHull c₁ c₂ R r₂ V'')
    (hS₁_closed : IsOpen (euclideanHartogsHull c₁ c₂ R r₂ V'' \ S₁))
    (hS₁_nd : interior S₁ = ∅)
    (hS₂_sub : S₂ ⊆ euclideanHartogsHull c₁ c₂ R r₂ V'')
    (hS₂_closed : IsOpen (euclideanHartogsHull c₁ c₂ R r₂ V'' \ S₂))
    (hS₂_nd : interior S₂ = ∅)
    (hF₁ : Complex.IsMeromorphicExtOn F₁ S₁ (euclideanHartogsHull c₁ c₂ R r₂ V''))
    (hF₂ : Complex.IsMeromorphicExtOn F₂ S₂ (euclideanHartogsHull c₁ c₂ R r₂ V''))
    (heq₁ : EqOn F₁ F (euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'' \ (S₁ ∪ S₀)))
    (heq₂ : EqOn F₂ F (euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'' \ (S₂ ∪ S₀))) :
    EqOn F₁ F₂ (euclideanHartogsHull c₁ c₂ R r₂ V'' \ (S₁ ∪ S₂)) := by
  let H := euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V''
  let H_hat := euclideanHartogsHull c₁ c₂ R r₂ V''
  have hH_o : IsOpen H := isOpen_euclideanHartogsFigure hV''o
  have hH_hat_conn : IsConnected H_hat :=
    isConnected_euclideanHartogsHull (hr₀.trans hr₀R) (hr₁.trans hr₁₂) ⟨hV''ne, hV''c⟩
  have hH_sub_hat : H ⊆ H_hat := euclideanHartogsFigure_subset_euclideanHartogsHull hr₀R.le
  have hH_ne : H.Nonempty :=
    (isConnected_euclideanHartogsFigure hr₀ hr₀R hr₁.le hr₁₂ ⟨hV''ne, hV''c⟩).nonempty
  have hH_S₁₂_o : IsOpen (H \ (S₁ ∪ S₂)) := by
    have heq : H \ (S₁ ∪ S₂) = H ∩ ((H_hat \ S₁) ∩ (H_hat \ S₂)) := by
      ext q; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, not_or]
      exact ⟨fun ⟨hqH, h1, h2⟩ ↦ ⟨hqH, ⟨hH_sub_hat hqH, h1⟩, ⟨hH_sub_hat hqH, h2⟩⟩,
        fun ⟨hqH, ⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hqH, h1, h2⟩⟩
    rw [heq]; exact hH_o.inter (hS₁_closed.inter hS₂_closed)
  have heq_H_off : EqOn F₁ F₂ (H \ ((S₁ ∪ S₂) ∪ S₀)) := by
    intro q ⟨hqH, hqn⟩
    have h1 : F₁ q = F q := heq₁ ⟨hqH, fun h ↦ hqn (h.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr)⟩
    have h2 : F₂ q = F q := heq₂ ⟨hqH, fun h ↦ hqn (h.elim (fun h2 ↦ Or.inl (Or.inr h2)) Or.inr)⟩
    exact h1.trans h2.symm
  have heq_H : EqOn F₁ F₂ (H \ (S₁ ∪ S₂)) :=
    eqOn_sdiff_of_isOpen_of_interior_eq_empty hH_S₁₂_o hS₀_nd
      (hF₁.analyticOnNhd.continuousOn.mono fun q ⟨hqH, hqn⟩ ↦
        ⟨hH_sub_hat hqH, fun hs ↦ hqn (Or.inl hs)⟩)
      (hF₂.analyticOnNhd.continuousOn.mono fun q ⟨hqH, hqn⟩ ↦
        ⟨hH_sub_hat hqH, fun hs ↦ hqn (Or.inr hs)⟩)
      heq_H_off
  exact eqOn_of_isMeromorphicExtOn_of_isConnected hH_hat_conn.isPreconnected hS₁_sub hS₁_closed
    hS₁_nd hS₂_sub hS₂_closed hS₂_nd hF₁ hF₂ hH_o hH_ne hH_sub_hat heq_H

/-- **Moving-pole non-vacuity witness (`ex:levi-mero-witness`)**: in `ℂ × ℂ` with
`c₁ = c₂ = 0`, `r₀ = 1 / 2`, `R = 2`, `r₁ = 3 / 4`, `r₂ = 1`, the rational function
`F (z₁, w₁) := if w₁ = (1 / 2 : ℂ) * z₁ then 0 else (w₁ - (1 / 2 : ℂ) * z₁)⁻¹` is meromorphic on
`H₂` off `S₀ := {p ∈ H₂ | p.2 = (1 / 2 : ℂ) * p.1}`, extends meromorphically to
`H₂_hat := Metric.ball 0 2 ×ˢ Metric.ball 0 1` off `S := {p ∈ H₂_hat | p.2 = (1 / 2 : ℂ) * p.1}`,
both `S₀` and `S` are relatively closed, nowhere dense, and Lebesgue-null, and `(1, 1 / 2)` is an
intrinsic singularity of the extension lying in `H₂_hat \ H₂`. -/
theorem leviMeromorphic_moving_pole_example :
    let H₂ : Set (ℂ × ℂ) := (Metric.ball (0 : ℂ) (1 / 2) ×ˢ Metric.ball (0 : ℂ) 1) ∪
      (Metric.ball (0 : ℂ) 2 ×ˢ {w₁ : ℂ | (3 / 4 : ℝ) < ‖w₁‖ ∧ ‖w₁‖ < 1})
    let H₂_hat : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) 2 ×ˢ Metric.ball (0 : ℂ) 1
    let S₀ : Set (ℂ × ℂ) := {p ∈ H₂ | p.2 = (1 / 2 : ℂ) * p.1}
    let S : Set (ℂ × ℂ) := {p ∈ H₂_hat | p.2 = (1 / 2 : ℂ) * p.1}
    let F : ℂ × ℂ → ℂ := fun p ↦
      if p.2 = (1 / 2 : ℂ) * p.1 then 0 else (p.2 - (1 / 2 : ℂ) * p.1)⁻¹
    S₀ ⊆ H₂ ∧ IsOpen (H₂ \ S₀) ∧ interior S₀ = ∅ ∧ volume S₀ = 0 ∧
      Complex.IsMeromorphicExtOn F S₀ H₂ ∧
      S ⊆ H₂_hat ∧ IsOpen (H₂_hat \ S) ∧ interior S = ∅ ∧ volume S = 0 ∧
      Complex.IsMeromorphicExtOn F S H₂_hat ∧
      ((1 : ℂ), (1 / 2 : ℂ)) ∈ H₂_hat ∧ ((1 : ℂ), (1 / 2 : ℂ)) ∉ H₂ ∧
      ((1 : ℂ), (1 / 2 : ℂ)) ∈ intrinsicSingularLocus F S H₂_hat := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := isAddHaarMeasure_prod volume volume
  intro H₂ H₂_hat S₀ S F
  let h_denom : ℂ × ℂ → ℂ := fun p ↦ p.2 - (1 / 2 : ℂ) * p.1
  have hh_an : AnalyticOnNhd ℂ h_denom Set.univ := fun p _ ↦
    (analyticAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)).sub
      (analyticAt_const.mul (analyticAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := p)))
  have hH₂_o : IsOpen H₂ :=
    (isOpen_ball.prod isOpen_ball).union
      (isOpen_ball.prod (isOpen_Ioo.preimage continuous_norm))
  have hH₂_hat_o : IsOpen H₂_hat := isOpen_ball.prod isOpen_ball
  have hH₂_hat_conn : IsPreconnected H₂_hat :=
    (convex_ball (0 : ℂ) 2).isPreconnected.prod (convex_ball (0 : ℂ) 1).isPreconnected
  have hh_ne_hat : ∃ q ∈ H₂_hat, h_denom q ≠ 0 := by
    refine ⟨(0, (1 / 2 : ℂ)), ?_, ?_⟩
    · simp only [H₂_hat, Set.mem_prod, Metric.mem_ball, dist_zero_right]
      norm_num
    · simp [h_denom]
  have hS_eq : S = {p ∈ H₂_hat | h_denom p = 0} := by
    ext p; simp [S, h_denom, sub_eq_zero]
  have hS_nd : interior S = ∅ := by
    rw [hS_eq]
    exact zeroSet_interior_eq_empty (hh_an.mono (Set.subset_univ _)) hH₂_hat_conn hh_ne_hat
  have hS_null : volume S = 0 := by
    rw [hS_eq]
    exact zeroSet_measure_eq_zero (hh_an.mono (Set.subset_univ _)) hH₂_hat_conn hh_ne_hat
  have hH₂_sub_hat : H₂ ⊆ H₂_hat := by
    rintro ⟨z₁, w₁⟩ (⟨hz, hw⟩ | ⟨hz, hw⟩)
    · exact ⟨Metric.ball_subset_ball (by norm_num) hz, hw⟩
    · exact ⟨hz, by simpa [Metric.mem_ball, dist_zero_right] using hw.2⟩
  have hS₀_sub_S : S₀ ⊆ S := fun p ⟨hpH, hpe⟩ ↦ ⟨hH₂_sub_hat hpH, hpe⟩
  have hS₀_nd : interior S₀ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hS_nd.subset (interior_mono hS₀_sub_S hx) |>.elim
  have hS₀_null : volume S₀ = 0 := measure_mono_null hS₀_sub_S hS_null
  have h_denom_cont : Continuous h_denom :=
    continuous_snd.sub (continuous_const.mul continuous_fst)
  have hS_closed : IsOpen (H₂_hat \ S) := by
    have heq : H₂_hat \ S = H₂_hat ∩ h_denom ⁻¹' {(0 : ℂ)}ᶜ := by
      ext p; simp [S, h_denom, sub_eq_zero]
    rw [heq]
    exact hH₂_hat_o.inter (isClosed_singleton.isOpen_compl.preimage h_denom_cont)
  have hS₀_closed : IsOpen (H₂ \ S₀) := by
    have heq : H₂ \ S₀ = H₂ ∩ h_denom ⁻¹' {(0 : ℂ)}ᶜ := by
      ext p; simp [S₀, h_denom, sub_eq_zero]
    rw [heq]
    exact hH₂_o.inter (isClosed_singleton.isOpen_compl.preimage h_denom_cont)
  have hF_mero_hat : Complex.IsMeromorphicExtOn F S H₂_hat := by
    refine ⟨?_, ?_⟩
    · intro p hp
      have hp_nz : h_denom p ≠ 0 := fun h0 ↦ hp.2 ⟨hp.1, sub_eq_zero.mp h0⟩
      have h_inv_an : AnalyticAt ℂ (fun q ↦ (h_denom q)⁻¹) p :=
        (hh_an p trivial).inv hp_nz
      refine h_inv_an.congr ?_
      filter_upwards [hS_closed.mem_nhds hp] with q hq
      have hq_nz : h_denom q ≠ 0 := fun h0 ↦ hq.2 ⟨hq.1, sub_eq_zero.mp h0⟩
      have hq_ne : q.2 ≠ (1 / 2 : ℂ) * q.1 := fun h ↦ hq_nz (sub_eq_zero.mpr h)
      simp only [F, h_denom, hq_ne, ite_false]
    · intro p hp
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hH₂_hat_o p hp
      have hq_ne : ∃ q ∈ Metric.ball p r, h_denom q ≠ 0 :=
        exists_ne_zero_of_isPreconnected (hh_an.mono (Set.subset_univ _)) hH₂_hat_conn hh_ne_hat
          isOpen_ball (Metric.nonempty_ball.mpr hr) hball
      refine ⟨hp, r, hr, hball, (fun _ ↦ 1), h_denom, analyticOnNhd_const,
        hh_an.mono (Set.subset_univ _), hq_ne, ?_⟩
      intro z ⟨hzb, hznS⟩
      have hz_nz : h_denom z ≠ 0 := fun h0 ↦ hznS ⟨hball hzb, sub_eq_zero.mp h0⟩
      have hz_ne : z.2 ≠ (1 / 2 : ℂ) * z.1 := fun h ↦ hz_nz (sub_eq_zero.mpr h)
      simp only [F, h_denom, hz_ne, ite_false]
      exact mul_inv_cancel₀ hz_nz
  have hF_mero_H₂ : Complex.IsMeromorphicExtOn F S₀ H₂ := by
    have heq : S ∩ H₂ = S₀ := by
      ext p; simp only [S, S₀, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, heq⟩, hpH⟩ ↦ ⟨hpH, heq⟩, fun ⟨hpH, heq⟩ ↦ ⟨⟨hH₂_sub_hat hpH, heq⟩, hpH⟩⟩
    rw [← heq]
    exact isMeromorphicExtOn_inter_domain hF_mero_hat hH₂_o hH₂_sub_hat
  have hpt_hat : ((1 : ℂ), (1 / 2 : ℂ)) ∈ H₂_hat := by
    simp only [H₂_hat, Set.mem_prod, Metric.mem_ball, dist_zero_right]
    norm_num
  have hpt_not_H₂ : ((1 : ℂ), (1 / 2 : ℂ)) ∉ H₂ := by
    simp only [H₂, Set.mem_union, Set.mem_prod, Metric.mem_ball, dist_zero_right,
      Set.mem_ofPred_eq]
    norm_num
  have hpt_Sing : ((1 : ℂ), (1 / 2 : ℂ)) ∈ intrinsicSingularLocus F S H₂_hat := by
    rw [mem_intrinsicSingularLocus_iff]
    refine ⟨hpt_hat, fun hreg ↦ ?_⟩
    rw [mem_regLocus_iff] at hreg
    obtain ⟨_, W, _, hWo, hptW, φ, hφ_an, hφ_eq⟩ := hreg
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo ((1 : ℂ), (1 / 2 : ℂ)) hptW
    have hcont := (hφ_an ((1 : ℂ), (1 / 2 : ℂ)) hptW).continuousAt
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
    let t : ℝ := min (min (r / 2) (δ / 2)) ((‖φ ((1 : ℂ), (1 / 2 : ℂ))‖ + 2)⁻¹)
    have ht_pos : 0 < t := lt_min (lt_min (half_pos hr) (half_pos hδ)) (by positivity)
    let q : ℂ × ℂ := ((1 : ℂ), (1 / 2 : ℂ) + (t : ℂ))
    have hdist_q : dist q ((1 : ℂ), (1 / 2 : ℂ)) = t := by
      rw [Prod.dist_eq, dist_self, sup_eq_right.mpr dist_nonneg, dist_eq_norm,
        add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hq_ball : q ∈ Metric.ball ((1 : ℂ), (1 / 2 : ℂ)) r := by
      rw [Metric.mem_ball, hdist_q]
      exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr)
    have hq_not_S : q ∉ S := by
      rintro ⟨_, heq⟩
      have ht0 : (t : ℂ) = 0 := by simpa [q] using heq
      exact ht_pos.ne' (Complex.ofReal_eq_zero.mp ht0)
    have hφq_eq : φ q = (t : ℂ)⁻¹ := by
      have heq := hφ_eq ⟨hball hq_ball, hq_not_S⟩
      have hne : q.2 ≠ (1 / 2 : ℂ) * q.1 := by
        intro h
        have ht0 : (t : ℂ) = 0 := by simpa [q] using h
        exact ht_pos.ne' (Complex.ofReal_eq_zero.mp ht0)
      dsimp only [F] at heq
      simp only [hne, ite_false] at heq
      simpa [q] using heq
    have hφq_norm : dist (φ q) (φ ((1 : ℂ), (1 / 2 : ℂ))) < 1 :=
      hδ_lt (by rw [hdist_q]; exact lt_of_le_of_lt ((min_le_left _ _).trans
        (min_le_right _ _)) (half_lt_self hδ))
    have h1 : ‖φ q‖ < ‖φ ((1 : ℂ), (1 / 2 : ℂ))‖ + 1 := by
      have htri := norm_add_le (φ q - φ ((1 : ℂ), (1 / 2 : ℂ))) (φ ((1 : ℂ), (1 / 2 : ℂ)))
      have hsub : (φ q - φ ((1 : ℂ), (1 / 2 : ℂ))) + φ ((1 : ℂ), (1 / 2 : ℂ)) = φ q := by
        abel
      rw [hsub, ← dist_eq_norm] at htri
      linarith [hφq_norm]
    have h2 : ‖φ ((1 : ℂ), (1 / 2 : ℂ))‖ + 2 ≤ ‖φ q‖ := by
      rw [hφq_eq, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact (le_inv_comm₀ ht_pos (by positivity)).mp (min_le_right _ _)
    linarith
  exact ⟨fun _ h ↦ h.1, hS₀_closed, hS₀_nd, hS₀_null, hF_mero_H₂,
    fun _ h ↦ h.1, hS_closed, hS_nd, hS_null, hF_mero_hat,
    hpt_hat, hpt_not_H₂, hpt_Sing⟩

end EuclideanLeviExtension

end PaperLib.SeveralComplexVariables
