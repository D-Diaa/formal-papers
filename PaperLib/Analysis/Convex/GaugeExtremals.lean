/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.Convex.KreinMilman

/-!
# Bauer's Maximum Principle and Extremals of Gauges and Infimal Convolutions

Develops extremal structure for compact convex sets in locally convex topological vector spaces,
sublevel sets of convex positively 1-homogeneous gauges, finite sums of gauges, and exact infimal
convolutions of positively 1-homogeneous extended-real gauges, together with concrete
two-dimensional polygonal and anisotropic witnesses on `ℝ × ℝ`.

## Main declarations

- **Bauer's maximum principle**:
  `Convex.exists_mem_extremePoints_isMaxOn_of_isCompact`,
  `Convex.sSup_image_eq_sSup_image_extremePoints`.
- **Gauge sublevel and sum extremals**:
  `Convex.mem_extremePoints_sublevel_iff_strict`,
  `Convex.mem_extremePoints_add_gauge_of_left`,
  `Convex.mem_extremePoints_add_gauge_of_right`,
  `Convex.subset_extremePoints_add_gauge`.
- **Infimal-convolution extremals**:
  `Convex.extremePoints_infimalConv_subset`.
- **Concrete two-dimensional witnesses on `ℝ × ℝ`**:
  `Convex.mem_extremePoints_abs_add_abs_prod`,
  `Convex.mem_extremePoints_sum_gauge_prod`,
  `Convex.mem_extremePoints_infimalConv_anisotropic_prod`.
-/

public section

noncomputable section

open Set

namespace Convex

/-! ### 1. Bauer's Maximum Principle -/

section Bauer

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Bauer's maximum principle**: on a real Hausdorff locally convex topological vector space,
every continuous real linear functional attains its maximum over a nonempty compact convex set at
an extreme point. -/
theorem exists_mem_extremePoints_isMaxOn_of_isCompact {K : Set E}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (φ : E →L[ℝ] ℝ) :
    ∃ x ∈ K.extremePoints ℝ, IsMaxOn φ K x := by
  obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne φ.continuous.continuousOn
  let F : Set E := φ.toExposed K
  have hF_exp : IsExposed ℝ K F := ContinuousLinearMap.toExposed.isExposed
  have hF_comp : IsCompact F := hF_exp.isCompact hK_comp
  have hF_conv : Convex ℝ F := hF_exp.convex hK_conv
  have hF_ne : F.Nonempty := ⟨z₀, hz₀K, fun y hy ↦ hz₀_max hy⟩
  have hF_ext_ne : (F.extremePoints ℝ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcl := closure_convexHull_extremePoints hF_comp hF_conv
    rw [hempty, convexHull_empty, closure_empty] at hcl
    exact hF_ne.ne_empty hcl.symm
  obtain ⟨x, hxF⟩ := hF_ext_ne
  exact ⟨x, hF_exp.isExtreme.extremePoints_subset_extremePoints hxF,
    fun y hy ↦ (extremePoints_subset hxF).2 y hy⟩

/-- **Bauer's supremum identity**: on a real Hausdorff locally convex topological vector space, the
supremum of a continuous real linear functional over a nonempty compact convex set equals its
supremum over the set of extreme points. -/
theorem sSup_image_eq_sSup_image_extremePoints {K : Set E}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (φ : E →L[ℝ] ℝ) :
    sSup (φ '' K) = sSup (φ '' (K.extremePoints ℝ)) := by
  obtain ⟨x, hx_ext, hx_max⟩ :=
    exists_mem_extremePoints_isMaxOn_of_isCompact hK_ne hK_comp hK_conv φ
  have hbdd : BddAbove (φ '' K) := ⟨φ x, by rintro _ ⟨y, hy, rfl⟩; exact hx_max hy⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hK_ne.image φ) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hx_max hy).trans
      (le_csSup (hbdd.mono (image_mono extremePoints_subset)) (mem_image_of_mem φ hx_ext))
  · exact csSup_le_csSup hbdd (Set.Nonempty.image φ ⟨x, hx_ext⟩)
      (image_mono extremePoints_subset)

end Bauer

/-! ### 2. Gauge Extreme Points and Infimal-Convolution Extreme Points -/

section GaugeExtremals

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Strict-convexity characterization of extreme points of a gauge sublevel set**: for a
nonnegative, convex, positively 1-homogeneous functional `f : E → ℝ` vanishing only at `0`, an
element `e : E` is an extreme point of `{w | f w ≤ f e}` if and only if every nontrivial convex
decomposition `e = lam • u + (1 - lam) • v` with neither `u` nor `v` on the nonnegative ray through
`e` satisfies the strict inequality `f e < lam * f u + (1 - lam) * f v`. -/
theorem mem_extremePoints_sublevel_iff_strict {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hnn : ∀ u, 0 ≤ f u)
    (hhom : ∀ (t : ℝ), 0 ≤ t → ∀ u, f (t • u) = t * f u)
    (hzero : ∀ u, f u = 0 ↔ u = 0) (e : E) :
    e ∈ ({w : E | f w ≤ f e}).extremePoints ℝ ↔
      ∀ (u v : E) (lam : ℝ), 0 < lam → lam < 1 → u ≠ v →
        (∀ t : ℝ, 0 ≤ t → u ≠ t • e) → (∀ t : ℝ, 0 ≤ t → v ≠ t • e) →
        e = lam • u + (1 - lam) • v → f e < lam * f u + (1 - lam) * f v := by
  have hf_le (u v : E) (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
      (he : e = lam • u + (1 - lam) • v) : f e ≤ lam * f u + (1 - lam) * f v := by
    have h := hconv.2 (mem_univ u) (mem_univ v) h0.le (sub_nonneg.mpr h1.le) (by ring)
    simpa only [← he, smul_eq_mul] using h
  constructor
  · intro he_ext u v lam h0 h1 huv hu_ray hv_ray he_eq
    have hu_ne : u ≠ 0 := fun hu0 ↦ hu_ray 0 le_rfl (by rw [hu0, zero_smul])
    have hv_ne : v ≠ 0 := fun hv0 ↦ hv_ray 0 le_rfl (by rw [hv0, zero_smul])
    have hfu_pos : 0 < f u := lt_of_le_of_ne (hnn u) (fun h ↦ hu_ne ((hzero u).mp h.symm))
    have hfv_pos : 0 < f v := lt_of_le_of_ne (hnn v) (fun h ↦ hv_ne ((hzero v).mp h.symm))
    rcases eq_or_ne e 0 with rfl | he_ne
    · rw [(hzero 0).mpr rfl]
      exact add_pos (mul_pos h0 hfu_pos) (mul_pos (sub_pos.mpr h1) hfv_pos)
    have hfe_pos : 0 < f e := lt_of_le_of_ne (hnn e) (fun h ↦ he_ne ((hzero e).mp h.symm))
    refine lt_of_le_of_ne (hf_le u v lam h0 h1 he_eq) fun hEq ↦ ?_
    let u' : E := (f e / f u) • u
    let v' : E := (f e / f v) • v
    let a : ℝ := lam * f u / f e
    let b : ℝ := (1 - lam) * f v / f e
    have ha_pos : 0 < a := div_pos (mul_pos h0 hfu_pos) hfe_pos
    have hb_pos : 0 < b := div_pos (mul_pos (sub_pos.mpr h1) hfv_pos) hfe_pos
    have hab : a + b = 1 := by
      dsimp only [a, b]; rw [← add_div, ← hEq, div_self hfe_pos.ne']
    have hu'_mem : f u' ≤ f e := by
      dsimp only [u']; rw [hhom _ (div_nonneg hfe_pos.le hfu_pos.le), div_mul_cancel₀ _ hfu_pos.ne']
    have hv'_mem : f v' ≤ f e := by
      dsimp only [v']; rw [hhom _ (div_nonneg hfe_pos.le hfv_pos.le), div_mul_cancel₀ _ hfv_pos.ne']
    have hseg : e ∈ openSegment ℝ u' v' := by
      refine ⟨a, b, ha_pos, hb_pos, hab, ?_⟩
      dsimp only [a, b, u', v']
      rw [smul_smul, smul_smul]
      have h1' : lam * f u / f e * (f e / f u) = lam := by field_simp [hfe_pos.ne', hfu_pos.ne']
      have h2' : (1 - lam) * f v / f e * (f e / f v) = 1 - lam := by
        field_simp [hfe_pos.ne', hfv_pos.ne']
      rw [h1', h2', ← he_eq]
    have hu'_eq : u' = e := he_ext.2 hu'_mem hv'_mem hseg
    have hu_eq : u = (f u / f e) • e := by
      calc u = (f u / f e * (f e / f u)) • u := by
            rw [show f u / f e * (f e / f u) = 1 by field_simp [hfe_pos.ne', hfu_pos.ne'], one_smul]
        _ = (f u / f e) • u' := by rw [← smul_smul]
        _ = (f u / f e) • e := by rw [hu'_eq]
    exact hu_ray (f u / f e) (div_nonneg hfu_pos.le hfe_pos.le) hu_eq
  · intro hstrict
    refine ⟨show f e ≤ f e from le_rfl, fun u hu v hv hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
    have hb_eq : b = 1 - a := by linarith
    have ha1 : a < 1 := by linarith
    rcases eq_or_ne e 0 with rfl | he_ne
    · have hfu0 : f u = 0 := le_antisymm (by simpa [(hzero 0).mpr rfl] using hu) (hnn u)
      exact (hzero u).mp hfu0
    · have hfe_pos : 0 < f e := lt_of_le_of_ne (hnn e) (fun h ↦ he_ne ((hzero e).mp h.symm))
      by_cases huv : u = v
      · subst huv
        have h1 : a • u + b • u = u := by rw [← add_smul, hab, one_smul]
        exact h1.symm.trans heq
      · have hle : a * f u + (1 - a) * f v ≤ f e := by
          have h1 : a * f u ≤ a * f e := mul_le_mul_of_nonneg_left hu ha.le
          have h2 : (1 - a) * f v ≤ (1 - a) * f e := mul_le_mul_of_nonneg_left hv (by linarith)
          linarith
        have hray : (∃ t : ℝ, 0 ≤ t ∧ u = t • e) ∨ (∃ t : ℝ, 0 ≤ t ∧ v = t • e) := by
          by_contra hnot; push Not at hnot
          have hlt := hstrict u v a ha ha1 huv hnot.1 hnot.2 (by rw [← hb_eq, heq])
          linarith
        have hline {x y : E} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
            (hx : f x ≤ f e) (hy : f y ≤ f e) (hcomb : p • x + q • y = e)
            (t : ℝ) (ht : 0 ≤ t) (hxt : x = t • e) : t = 1 := by
          have ht1 : t ≤ 1 := by
            have hfx : f x = t * f e := by rw [hxt, hhom t ht e]
            have : t * f e ≤ 1 * f e := by simpa [hfx] using hx
            exact le_of_mul_le_mul_right this hfe_pos
          have hy_eq : y = ((1 - p * t) / q) • e := by
            have hqy : q • y = (1 - p * t) • e := by
              have h1 : p • (t • e) + q • y = e := by rwa [← hxt]
              rw [smul_smul] at h1
              calc q • y = e - (p * t) • e := eq_sub_of_add_eq' h1
                _ = (1 - p * t) • e := by rw [sub_smul, one_smul]
            calc y = q⁻¹ • (q • y) := by rw [smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
              _ = q⁻¹ • ((1 - p * t) • e) := by rw [hqy]
              _ = ((1 - p * t) / q) • e := by rw [smul_smul, div_eq_inv_mul]
          have hs_nn : 0 ≤ (1 - p * t) / q :=
            div_nonneg (by nlinarith [mul_le_mul_of_nonneg_left ht1 hp.le]) hq.le
          have hfy : f y = ((1 - p * t) / q) * f e := by rw [hy_eq, hhom _ hs_nn e]
          have hs1 : (1 - p * t) / q ≤ 1 := by
            have : ((1 - p * t) / q) * f e ≤ 1 * f e := by simpa [hfy] using hy
            exact le_of_mul_le_mul_right this hfe_pos
          have h1pt : 1 - p * t ≤ q := (div_le_one hq).mp hs1
          have ht_ge : 1 ≤ t := by
            have : p * 1 ≤ p * t := by linarith
            exact le_of_mul_le_mul_left this hp
          exact le_antisymm ht1 ht_ge
        rcases hray with ⟨t, ht, hu_t⟩ | ⟨t, ht, hv_t⟩
        · rw [hu_t, hline ha hb hab hu hv heq t ht hu_t, one_smul]
        · have ht1 := hline hb ha (by linarith) hv hu (by rw [add_comm, heq]) t ht hv_t
          have hv_eq : v = e := by rw [hv_t, ht1, one_smul]
          have hau : a • u = a • e := by
            have h1 : a • u + b • e = a • e + b • e := by
              calc a • u + b • e = a • u + b • v := by rw [hv_eq]
                _ = e := heq
                _ = (a + b) • e := by rw [hab, one_smul]
                _ = a • e + b • e := add_smul a b e
            exact add_right_cancel h1
          calc u = a⁻¹ • (a • u) := by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
            _ = a⁻¹ • (a • e) := by rw [hau]
            _ = e := by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

private lemma mem_extremePoints_unit_sublevel_of_sublevel (f : E → ℝ)
    (hhom : ∀ (t : ℝ), 0 ≤ t → ∀ u, f (t • u) = t * f u)
    {e : E} (hfe : 0 < f e) :
    (f e)⁻¹ • e ∈ ({u : E | f u ≤ 1}).extremePoints ℝ ↔
      e ∈ ({w : E | f w ≤ f e}).extremePoints ℝ := by
  let L : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E (f e)⁻¹ (inv_ne_zero hfe.ne')
  have himg : L '' {w : E | f w ≤ f e} = {u : E | f u ≤ 1} := by
    ext u
    simp only [mem_image, mem_ofPred_eq, L, LinearEquiv.smulOfNeZero_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hhom _ (inv_nonneg.mpr hfe.le), inv_mul_le_iff₀ hfe, mul_one]
      exact hw
    · intro hu
      refine ⟨f e • u, ?_, by rw [smul_smul, inv_mul_cancel₀ hfe.ne', one_smul]⟩
      rw [hhom _ hfe.le]
      exact mul_le_of_le_one_right hfe.le hu
  rw [← himg, ← image_extremePoints L]
  exact ⟨fun ⟨w, hw, hLw⟩ ↦ (L.injective hLw) ▸ hw, fun he ↦ ⟨e, he, rfl⟩⟩

/-- **Extreme-point stability under gauge addition (left summand)**: if `f, g : E → ℝ` are
nonnegative, convex, positively 1-homogeneous gauges vanishing only at `0`, and `(f e)⁻¹ • e` is an
extreme point of `{u | f u ≤ 1}` for `e ≠ 0`, then `(f e + g e)⁻¹ • e` is an extreme point of
`{u | f u + g u ≤ 1}`. -/
theorem mem_extremePoints_add_gauge_of_left {f g : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_hom : ∀ (t : ℝ), 0 ≤ t → ∀ u, f (t • u) = t * f u)
    (hf_zero : ∀ u, f u = 0 ↔ u = 0)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_hom : ∀ (t : ℝ), 0 ≤ t → ∀ u, g (t • u) = t * g u)
    (hg_zero : ∀ u, g u = 0 ↔ u = 0)
    {e : E} (he : e ≠ 0)
    (he_ext : (f e)⁻¹ • e ∈ ({u : E | f u ≤ 1}).extremePoints ℝ) :
    (f e + g e)⁻¹ • e ∈ ({u : E | f u + g u ≤ 1}).extremePoints ℝ := by
  have hfe : 0 < f e := lt_of_le_of_ne (hf_nn e) (fun h ↦ he ((hf_zero e).mp h.symm))
  have hge : 0 < g e := lt_of_le_of_ne (hg_nn e) (fun h ↦ he ((hg_zero e).mp h.symm))
  let h : E → ℝ := fun u ↦ f u + g u
  have hh_conv : ConvexOn ℝ Set.univ h := hf_conv.add hg_conv
  have hh_nn : ∀ u, 0 ≤ h u := fun u ↦ add_nonneg (hf_nn u) (hg_nn u)
  have hh_hom : ∀ (t : ℝ), 0 ≤ t → ∀ u, h (t • u) = t * h u :=
    fun t ht u ↦ by dsimp only [h]; rw [hf_hom t ht u, hg_hom t ht u, mul_add]
  have hh_zero : ∀ u, h u = 0 ↔ u = 0 := fun u ↦ by
    dsimp only [h]
    exact ⟨fun hu ↦ (hf_zero u).mp (le_antisymm (by linarith [hg_nn u]) (hf_nn u)),
      fun hu ↦ by rw [hu, (hf_zero 0).mpr rfl, (hg_zero 0).mpr rfl, add_zero]⟩
  change (h e)⁻¹ • e ∈ ({u : E | h u ≤ 1}).extremePoints ℝ
  rw [mem_extremePoints_unit_sublevel_of_sublevel h hh_hom (add_pos hfe hge),
    mem_extremePoints_sublevel_iff_strict hh_conv hh_nn hh_hom hh_zero]
  have hstrict_f :=
    (mem_extremePoints_sublevel_iff_strict hf_conv hf_nn hf_hom hf_zero e).mp
      ((mem_extremePoints_unit_sublevel_of_sublevel f hf_hom hfe).mp he_ext)
  intro u v lam h0 h1 huv hu_ray hv_ray he_eq
  have hlt_f := hstrict_f u v lam h0 h1 huv hu_ray hv_ray he_eq
  have hle_g : g e ≤ lam * g u + (1 - lam) * g v := by
    have h' := hg_conv.2 (mem_univ u) (mem_univ v) h0.le (sub_nonneg.mpr h1.le) (by ring)
    simpa only [← he_eq, smul_eq_mul] using h'
  dsimp only [h]; linarith

/-- **Extreme-point stability under gauge addition (right summand)**: symmetric version of
`Convex.mem_extremePoints_add_gauge_of_left` for the right summand `g`. -/
theorem mem_extremePoints_add_gauge_of_right {f g : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_hom : ∀ (t : ℝ), 0 ≤ t → ∀ u, f (t • u) = t * f u)
    (hf_zero : ∀ u, f u = 0 ↔ u = 0)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_hom : ∀ (t : ℝ), 0 ≤ t → ∀ u, g (t • u) = t * g u)
    (hg_zero : ∀ u, g u = 0 ↔ u = 0)
    {e : E} (he : e ≠ 0)
    (he_ext : (g e)⁻¹ • e ∈ ({u : E | g u ≤ 1}).extremePoints ℝ) :
    (f e + g e)⁻¹ • e ∈ ({u : E | f u + g u ≤ 1}).extremePoints ℝ := by
  have h := mem_extremePoints_add_gauge_of_left hg_conv hg_nn hg_hom hg_zero
    hf_conv hf_nn hf_hom hf_zero he he_ext
  simpa only [add_comm (g _)] using h

/-- **Indexed-family extreme-point stability under gauge sums**: for a finite family of
nonnegative, convex, positively 1-homogeneous gauges `f i : E → ℝ` vanishing only at `0`, every
nonzero element whose rescaling is an extreme point of `{u | f i u ≤ 1}` for at least one `i ∈ s`
rescales to an extreme point of `{u | ∑ j ∈ s, f j u ≤ 1}`. -/
theorem subset_extremePoints_add_gauge {ι : Type*} (s : Finset ι)
    {f : ι → E → ℝ}
    (hconv : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i))
    (hnn : ∀ i ∈ s, ∀ u, 0 ≤ f i u)
    (hhom : ∀ i ∈ s, ∀ (t : ℝ), 0 ≤ t → ∀ u, f i (t • u) = t * f i u)
    (hzero : ∀ i ∈ s, ∀ u, f i u = 0 ↔ u = 0)
    {i : ι} (hi : i ∈ s) {e : E} (he : e ≠ 0)
    (he_ext : (f i e)⁻¹ • e ∈ ({u : E | f i u ≤ 1}).extremePoints ℝ) :
    (∑ j ∈ s, f j e)⁻¹ • e ∈ ({u : E | ∑ j ∈ s, f j u ≤ 1}).extremePoints ℝ := by
  let h : E → ℝ := fun u ↦ ∑ j ∈ s, f j u
  have hh_conv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [h, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj ↦ by
      simpa only [smul_eq_mul] using (hconv j hj).2 (mem_univ u) (mem_univ v) ha hb hab
  have hh_nn : ∀ u, 0 ≤ h u := fun u ↦ Finset.sum_nonneg fun j hj ↦ hnn j hj u
  have hh_hom : ∀ (t : ℝ), 0 ≤ t → ∀ u, h (t • u) = t * h u :=
    fun t ht u ↦ by
      dsimp only [h]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ hhom j hj t ht u
  have hh_zero : ∀ u, h u = 0 ↔ u = 0 := fun u ↦ by
    dsimp only [h]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦ hnn j hj u)]
    exact ⟨fun hu ↦ (hzero i hi u).mp (hu i hi), fun hu j hj ↦ (hzero j hj u).mpr hu⟩
  have hfe_pos : 0 < f i e :=
    lt_of_le_of_ne (hnn i hi e) (fun hu ↦ he ((hzero i hi e).mp hu.symm))
  have hh_pos : 0 < h e :=
    lt_of_le_of_ne (hh_nn e) (fun hu ↦ he ((hh_zero e).mp hu.symm))
  change (h e)⁻¹ • e ∈ ({u : E | h u ≤ 1}).extremePoints ℝ
  rw [mem_extremePoints_unit_sublevel_of_sublevel h hh_hom hh_pos,
    mem_extremePoints_sublevel_iff_strict hh_conv hh_nn hh_hom hh_zero]
  have hstrict_i :=
    (mem_extremePoints_sublevel_iff_strict (hconv i hi) (hnn i hi) (hhom i hi) (hzero i hi) e).mp
      ((mem_extremePoints_unit_sublevel_of_sublevel (f i) (hhom i hi) hfe_pos).mp he_ext)
  intro u v lam h0 h1 huv hu_ray hv_ray he_eq
  have hlt_i := hstrict_i u v lam h0 h1 huv hu_ray hv_ray he_eq
  have hle_all : ∀ j ∈ s, f j e ≤ lam * f j u + (1 - lam) * f j v := fun j hj ↦ by
    have h' := (hconv j hj).2 (mem_univ u) (mem_univ v) h0.le (sub_nonneg.mpr h1.le) (by ring)
    simpa only [← he_eq, smul_eq_mul] using h'
  have hsum_lt : ∑ j ∈ s, f j e < ∑ j ∈ s, (lam * f j u + (1 - lam) * f j v) :=
    Finset.sum_lt_sum hle_all ⟨i, hi, hlt_i⟩
  simpa only [h, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum_lt

private lemma ereal_coe_mul_le_mul_left {s : ℝ} (hs : 0 < s) {a b : EReal} (hab : a ≤ b) :
    (s : EReal) * a ≤ (s : EReal) * b :=
  mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hs.le)

private lemma infimalConv_posHom {f g : E → EReal}
    (hf_hom : ∀ (t : ℝ), 0 < t → ∀ u, f (t • u) = (t : EReal) * f u)
    (hg_hom : ∀ (t : ℝ), 0 < t → ∀ u, g (t • u) = (t : EReal) * g u)
    {t : ℝ} (ht : 0 < t) (u : E) :
    TauCeti.infimalConv f g (t • u) = (t : EReal) * TauCeti.infimalConv f g u := by
  have hscale_le (s : ℝ) (hs : 0 < s) (v : E) :
      TauCeti.infimalConv f g (s • v) ≤ (s : EReal) * TauCeti.infimalConv f g v := by
    have hmul_iInf (w : E → EReal) : (s : EReal) * (⨅ y, w y) = ⨅ y, ((s : EReal) * w y) := by
      refine le_antisymm (le_iInf fun y ↦ ereal_coe_mul_le_mul_left hs (iInf_le w y)) ?_
      have hinv : 0 < s⁻¹ := inv_pos.mpr hs
      have h1 := le_iInf fun y ↦ ereal_coe_mul_le_mul_left hinv
        (iInf_le (fun z ↦ (s : EReal) * w z) y)
      have hsimp (y : E) : ((s⁻¹ : ℝ) : EReal) * ((s : EReal) * w y) = w y := by
        rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hs.ne', EReal.coe_one, one_mul]
      simp_rw [hsimp] at h1
      have h2 := ereal_coe_mul_le_mul_left hs h1
      rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hs.ne', EReal.coe_one, one_mul] at h2
    rw [TauCeti.infimalConv_apply, TauCeti.infimalConv_apply, hmul_iInf]
    refine le_iInf fun y ↦ ?_
    have hle := iInf_le (fun z ↦ f z + g (s • v - z)) (s • y)
    have hsub : s • v - s • y = s • (v - y) := (smul_sub s v y).symm
    rw [hsub, hf_hom s hs y, hg_hom s hs (v - y)] at hle
    exact hle.trans_eq (EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr hs.le) (EReal.coe_ne_top s) (f y) (g (v - y))).symm
  refine le_antisymm (hscale_le t ht u) ?_
  have hback := hscale_le t⁻¹ (inv_pos.mpr ht) (t • u)
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hback
  have hmul := ereal_coe_mul_le_mul_left ht hback
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht.ne', EReal.coe_one, one_mul] at hmul

/-- **Extreme points of an exact infimal-convolution unit ball**: for nonnegative, positively
1-homogeneous functionals `f, g : E → EReal` vanishing only at `0`, every nonzero extreme point `x`
of `{u | infimalConv f g u ≤ 1}` at which `infimalConv f g` is exact belongs to
`({u | f u ≤ 1}).extremePoints ℝ ∪ ({u | g u ≤ 1}).extremePoints ℝ`. -/
theorem extremePoints_infimalConv_subset {f g : E → EReal}
    (hf_nn : ∀ u, 0 ≤ f u) (hg_nn : ∀ u, 0 ≤ g u)
    (hf_hom : ∀ (t : ℝ), 0 < t → ∀ u, f (t • u) = (t : EReal) * f u)
    (hg_hom : ∀ (t : ℝ), 0 < t → ∀ u, g (t • u) = (t : EReal) * g u)
    (hf_zero : ∀ u, f u = 0 ↔ u = 0) (hg_zero : ∀ u, g u = 0 ↔ u = 0)
    {x : E} (hx_ext : x ∈ ({u : E | TauCeti.infimalConv f g u ≤ 1}).extremePoints ℝ)
    (hx_ne : x ≠ 0) (hexact : TauCeti.IsExactInfimalConv f g x) :
    x ∈ ({u : E | f u ≤ 1}).extremePoints ℝ ∪ ({u : E | g u ≤ 1}).extremePoints ℝ := by
  have hf_le_ic (u : E) : TauCeti.infimalConv f g u ≤ f u := by
    have h := TauCeti.infimalConv_le f g u u
    rwa [sub_self, (hg_zero 0).mpr rfl, add_zero] at h
  have hg_le_ic (u : E) : TauCeti.infimalConv f g u ≤ g u := by
    have h := TauCeti.infimalConv_le f g u 0
    rwa [sub_zero, (hf_zero 0).mpr rfl, zero_add] at h
  obtain ⟨z, hz⟩ := TauCeti.isExactInfimalConv_iff.mp hexact
  have hfz_nn : 0 ≤ f z := hf_nn z
  have hgw_nn : 0 ≤ g (x - z) := hg_nn (x - z)
  have hic_le1 : TauCeti.infimalConv f g x ≤ 1 := hx_ext.1
  have hfz_bot : f z ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hfz_nn
  have hgw_bot : g (x - z) ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hgw_nn
  have hfz_top : f z ≠ ⊤ := fun htop ↦ by
    have h1 : TauCeti.infimalConv f g x = ⊤ := by
      rw [hz, htop, EReal.top_add_of_ne_bot hgw_bot]
    rw [h1, ← EReal.coe_one] at hic_le1
    exact EReal.coe_ne_top 1 (top_le_iff.mp hic_le1)
  have hgw_top : g (x - z) ≠ ⊤ := fun htop ↦ by
    have h1 : TauCeti.infimalConv f g x = ⊤ := by
      rw [hz, htop, EReal.add_top_of_ne_bot hfz_bot]
    rw [h1, ← EReal.coe_one] at hic_le1
    exact EReal.coe_ne_top 1 (top_le_iff.mp hic_le1)
  set a : ℝ := (f z).toReal
  set b : ℝ := (g (x - z)).toReal
  have hfa : f z = (a : EReal) := (EReal.coe_toReal hfz_top hfz_bot).symm
  have hgb : g (x - z) = (b : EReal) := (EReal.coe_toReal hgw_top hgw_bot).symm
  have ha_nn : 0 ≤ a := by rwa [hfa, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hfz_nn
  have hb_nn : 0 ≤ b := by rwa [hgb, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hgw_nn
  have hab_le1 : a + b ≤ 1 := by
    rw [hz, hfa, hgb, ← EReal.coe_add, ← EReal.coe_one, EReal.coe_le_coe_iff] at hic_le1
    exact hic_le1
  have hab_pos : 0 < a + b := by
    by_contra hnot
    have hab0 : a + b = 0 := le_antisymm (not_lt.mp hnot) (add_nonneg ha_nn hb_nn)
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hz0 : z = 0 := (hf_zero z).mp (by rw [hfa, ha0, EReal.coe_zero])
    have hw0 : x - z = 0 := (hg_zero (x - z)).mp (by rw [hgb, hb0, EReal.coe_zero])
    exact hx_ne (by rw [sub_eq_zero.mp hw0, hz0])
  have hab_eq1 : a + b = 1 := by
    refine le_antisymm hab_le1 ?_
    by_contra hlt
    have hlt' : a + b < 1 := not_le.mp hlt
    have hx_ic : TauCeti.infimalConv f g x = ((a + b : ℝ) : EReal) := by
      rw [hz, hfa, hgb, ← EReal.coe_add]
    let y : E := (a + b)⁻¹ • x
    have hy_mem : TauCeti.infimalConv f g y ≤ 1 := by
      dsimp only [y]
      rw [infimalConv_posHom hf_hom hg_hom (inv_pos.mpr hab_pos), hx_ic,
        ← EReal.coe_mul, inv_mul_cancel₀ hab_pos.ne', EReal.coe_one]
    have h0_mem : TauCeti.infimalConv f g 0 ≤ 1 :=
      (hf_le_ic 0).trans (by rw [(hf_zero 0).mpr rfl]; exact zero_le_one)
    have hseg : x ∈ openSegment ℝ 0 y := by
      refine ⟨1 - (a + b), a + b, sub_pos.mpr hlt', hab_pos, by ring, ?_⟩
      dsimp only [y]
      rw [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ hab_pos.ne', one_smul]
    exact hx_ne (hx_ext.2 h0_mem hy_mem hseg).symm
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · right
    have hz0 : z = 0 := (hf_zero z).mp (by rw [hfa, ← ha0, EReal.coe_zero])
    have hgx : g x ≤ 1 := by
      have h1 : g (x - 0) = ((1 : ℝ) : EReal) := by rw [← hz0, hgb, show b = 1 by linarith]
      rw [sub_zero, EReal.coe_one] at h1
      exact h1.le
    exact ⟨hgx, fun u hu v hv hseg ↦ hx_ext.2 ((hg_le_ic u).trans hu) ((hg_le_ic v).trans hv) hseg⟩
  · rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
    · left
      have hw0 : x - z = 0 := (hg_zero (x - z)).mp (by rw [hgb, ← hb0, EReal.coe_zero])
      have hxz : z = x := (sub_eq_zero.mp hw0).symm
      have hfx : f x ≤ 1 := by
        have h1 : f x = ((1 : ℝ) : EReal) := by rw [← hxz, hfa, show a = 1 by linarith]
        rw [EReal.coe_one] at h1
        exact h1.le
      exact ⟨hfx, fun u hu v hv hseg ↦
        hx_ext.2 ((hf_le_ic u).trans hu) ((hf_le_ic v).trans hv) hseg⟩
    · let u : E := a⁻¹ • z
      let v : E := b⁻¹ • (x - z)
      have hu_mem : TauCeti.infimalConv f g u ≤ 1 := by
        refine (hf_le_ic u).trans ?_
        dsimp only [u]
        rw [hf_hom _ (inv_pos.mpr ha_pos), hfa, ← EReal.coe_mul, inv_mul_cancel₀ ha_pos.ne',
          EReal.coe_one]
      have hv_mem : TauCeti.infimalConv f g v ≤ 1 := by
        refine (hg_le_ic v).trans ?_
        dsimp only [v]
        rw [hg_hom _ (inv_pos.mpr hb_pos), hgb, ← EReal.coe_mul, inv_mul_cancel₀ hb_pos.ne',
          EReal.coe_one]
      have hseg : x ∈ openSegment ℝ u v := by
        refine ⟨a, b, ha_pos, hb_pos, hab_eq1, ?_⟩
        dsimp only [u, v]
        rw [smul_smul, smul_smul, mul_inv_cancel₀ ha_pos.ne', mul_inv_cancel₀ hb_pos.ne',
          one_smul, one_smul, add_sub_cancel]
      have hu_eq : u = x := hx_ext.2 hu_mem hv_mem hseg
      have hfx_le1 : f x ≤ 1 := by
        rw [← hu_eq]; dsimp only [u]
        rw [hf_hom _ (inv_pos.mpr ha_pos), hfa, ← EReal.coe_mul, inv_mul_cancel₀ ha_pos.ne',
          EReal.coe_one]
      left
      exact ⟨hfx_le1, fun u' hu' v' hv' hseg' ↦
        hx_ext.2 ((hf_le_ic u').trans hu') ((hf_le_ic v').trans hv') hseg'⟩

end GaugeExtremals

/-! ### 3. Concrete Two-Dimensional Witnesses on `ℝ × ℝ` -/

section Witnesses

private lemma convexOn_abs_add_abs_prod :
    ConvexOn ℝ Set.univ (fun w : ℝ × ℝ ↦ |w.1| + |w.2|) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨u1, u2⟩ _ ⟨v1, v2⟩ _ a b ha hb _
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have h1 : |a * u1 + b * v1| ≤ a * |u1| + b * |v1| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h2 : |a * u2 + b * v2| ≤ a * |u2| + b * |v2| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

private lemma hom_abs_add_abs_prod (t : ℝ) (ht : 0 ≤ t) (w : ℝ × ℝ) :
    |(t • w).1| + |(t • w).2| = t * (|w.1| + |w.2|) := by
  rcases w with ⟨w1, w2⟩
  simp only [Prod.smul_mk, smul_eq_mul, abs_mul, abs_of_nonneg ht]
  ring

private lemma eq_zero_abs_add_abs_prod (w : ℝ × ℝ) : |w.1| + |w.2| = 0 ↔ w = 0 :=
  ⟨fun hw ↦ Prod.ext
    (abs_eq_zero.mp (by linarith [abs_nonneg w.1, abs_nonneg w.2]))
    (abs_eq_zero.mp (by linarith [abs_nonneg w.1, abs_nonneg w.2])),
   fun hw ↦ by subst hw; norm_num⟩

/-- Concrete witness on `ℝ × ℝ` for `Convex.mem_extremePoints_sublevel_iff_strict`: under the
polygonal `ℓ¹` gauge `w ↦ |w.1| + |w.2|`, the vertex `(1, 0)` is an extreme point of the closed
unit ball `{w : ℝ × ℝ | |w.1| + |w.2| ≤ 1}`, whereas the boundary midpoint `(1 / 2, 1 / 2)` is
not. -/
theorem mem_extremePoints_abs_add_abs_prod :
    ((1 : ℝ), (0 : ℝ)) ∈ ({w : ℝ × ℝ | |w.1| + |w.2| ≤ 1}).extremePoints ℝ ∧
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∉ ({w : ℝ × ℝ | |w.1| + |w.2| ≤ 1}).extremePoints ℝ := by
  have hnn : ∀ w : ℝ × ℝ, 0 ≤ |w.1| + |w.2| := fun w ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  constructor
  · have hset : {w : ℝ × ℝ | |w.1| + |w.2| ≤ 1} =
        {w : ℝ × ℝ | |w.1| + |w.2| ≤ |((1 : ℝ), (0 : ℝ)).1| + |((1 : ℝ), (0 : ℝ)).2|} := by
      ext w; norm_num
    rw [hset, mem_extremePoints_sublevel_iff_strict convexOn_abs_add_abs_prod hnn
      hom_abs_add_abs_prod eq_zero_abs_add_abs_prod]
    intro u v lam h0 h1 _ hu_ray _ he_eq
    have hfst : 1 = lam * u.1 + (1 - lam) * v.1 := by
      simpa [smul_eq_mul] using congrArg Prod.fst he_eq
    have hv1 : (1 - lam) * v.1 ≤ (1 - lam) * |v.1| :=
      mul_le_mul_of_nonneg_left (le_abs_self v.1) (sub_nonneg.mpr h1.le)
    have hv2 : 0 ≤ (1 - lam) * |v.2| := mul_nonneg (sub_nonneg.mpr h1.le) (abs_nonneg v.2)
    have hgoal : 1 < lam * (|u.1| + |u.2|) + (1 - lam) * (|v.1| + |v.2|) := by
      by_cases hu2 : u.2 = 0
      · have hu1_lt : u.1 < 0 := by
          by_contra hu1_nn
          have hu1 : 0 ≤ u.1 := not_lt.mp hu1_nn
          refine hu_ray u.1 hu1 (Prod.ext ?_ ?_)
          · simp
          · simp [hu2]
        have hu1_strict : lam * u.1 < lam * |u.1| :=
          mul_lt_mul_of_pos_left (by rw [abs_of_neg hu1_lt]; linarith) h0
        have hu2_nn : 0 ≤ lam * |u.2| := mul_nonneg h0.le (abs_nonneg u.2)
        linarith
      · have hu1_le : lam * u.1 ≤ lam * |u.1| :=
          mul_le_mul_of_nonneg_left (le_abs_self u.1) h0.le
        have hu2_pos : 0 < lam * |u.2| := mul_pos h0 (abs_pos.mpr hu2)
        linarith
    simpa [abs_one, abs_zero, add_zero] using hgoal
  · intro he_ext
    have hset : {w : ℝ × ℝ | |w.1| + |w.2| ≤ 1} =
        {w : ℝ × ℝ |
          |w.1| + |w.2| ≤ |((1 / 2 : ℝ), (1 / 2 : ℝ)).1| + |((1 / 2 : ℝ), (1 / 2 : ℝ)).2|} := by
      ext w; norm_num
    rw [hset, mem_extremePoints_sublevel_iff_strict convexOn_abs_add_abs_prod hnn
      hom_abs_add_abs_prod eq_zero_abs_add_abs_prod] at he_ext
    have hlt := he_ext (1, 0) (0, 1) (1 / 2) (by norm_num) (by norm_num)
      (fun h ↦ by have := congrArg Prod.fst h; norm_num at this)
      (fun t _ ht ↦ by
        have h1 := congrArg Prod.fst ht
        have h2 := congrArg Prod.snd ht
        simp only [Prod.smul_mk, smul_eq_mul] at h1 h2
        linarith)
      (fun t _ ht ↦ by
        have h1 := congrArg Prod.fst ht
        have h2 := congrArg Prod.snd ht
        simp only [Prod.smul_mk, smul_eq_mul] at h1 h2
        linarith)
      (by ext <;> norm_num)
    norm_num at hlt

/-- Concrete witness on `ℝ × ℝ` for `Convex.subset_extremePoints_add_gauge`: summing the `ℓ¹`
gauge `w ↦ |w.1| + |w.2|` and the `ℓ∞` gauge `w ↦ max |w.1| |w.2|` over `Fin 2` rescales `(1, 0)`
to the extreme point `(1 / 2, 0)` of the combined sublevel set, even though `(1, 0)` is not an
extreme point of the `ℓ∞` unit square alone. -/
theorem mem_extremePoints_sum_gauge_prod :
    ((1 / 2 : ℝ), (0 : ℝ)) ∈
      ({w : ℝ × ℝ |
        (∑ i : Fin 2, if i = 0 then |w.1| + |w.2| else max |w.1| |w.2|) ≤ 1}).extremePoints ℝ ∧
      ((1 : ℝ), (0 : ℝ)) ∉ ({w : ℝ × ℝ | max |w.1| |w.2| ≤ 1}).extremePoints ℝ := by
  constructor
  · let f : Fin 2 → ℝ × ℝ → ℝ := fun i w ↦ if i = 0 then |w.1| + |w.2| else max |w.1| |w.2|
    have hconv : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ConvexOn ℝ Set.univ (f i) := by
      intro i _
      by_cases hi : i = 0
      · simpa [f, hi] using convexOn_abs_add_abs_prod
      · refine ⟨convex_univ, ?_⟩
        rintro ⟨u1, u2⟩ _ ⟨v1, v2⟩ _ a b ha hb _
        simp only [f, hi, ↓reduceIte, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        have h1 : |a * u1 + b * v1| ≤ a * max |u1| |u2| + b * max |v1| |v2| := by
          calc |a * u1 + b * v1| ≤ a * |u1| + b * |v1| :=
                (abs_add_le _ _).trans
                  (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
            _ ≤ a * max |u1| |u2| + b * max |v1| |v2| :=
                add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
                  (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
        have h2 : |a * u2 + b * v2| ≤ a * max |u1| |u2| + b * max |v1| |v2| := by
          calc |a * u2 + b * v2| ≤ a * |u2| + b * |v2| :=
                (abs_add_le _ _).trans
                  (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
            _ ≤ a * max |u1| |u2| + b * max |v1| |v2| :=
                add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        exact max_le h1 h2
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ w, 0 ≤ f i w := by
      intro i _ w
      by_cases hi : i = 0 <;> simp [f, hi, add_nonneg]
    have hhom : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        ∀ (t : ℝ), 0 ≤ t → ∀ w, f i (t • w) = t * f i w := by
      intro i _ t ht w
      by_cases hi : i = 0
      · simpa [f, hi] using hom_abs_add_abs_prod t ht w
      · rcases w with ⟨w1, w2⟩
        simp only [f, hi, ↓reduceIte, Prod.smul_mk, smul_eq_mul, abs_mul, abs_of_nonneg ht,
          mul_max_of_nonneg _ _ ht]
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ w, f i w = 0 ↔ w = 0 := by
      intro i _ w
      by_cases hi : i = 0
      · simpa [f, hi] using eq_zero_abs_add_abs_prod w
      · simp only [f, hi, ↓reduceIte]
        refine ⟨fun hw ↦ ?_, fun hw ↦ by subst hw; norm_num⟩
        have h1 : |w.1| ≤ 0 := (le_max_left |w.1| |w.2|).trans hw.le
        have h2 : |w.2| ≤ 0 := (le_max_right |w.1| |w.2|).trans hw.le
        exact Prod.ext (abs_nonpos_iff.mp h1) (abs_nonpos_iff.mp h2)
    have he_ne : ((1 : ℝ), (0 : ℝ)) ≠ 0 := fun h ↦ by
      have := congrArg Prod.fst h; norm_num at this
    have he0 : (f 0 (1, 0))⁻¹ • ((1 : ℝ), (0 : ℝ)) ∈ ({w | f 0 w ≤ 1}).extremePoints ℝ := by
      have hf0 : f 0 (1, 0) = 1 := by simp [f]
      rw [hf0, inv_one, one_smul]
      exact mem_extremePoints_abs_add_abs_prod.1
    have hres := subset_extremePoints_add_gauge Finset.univ hconv hnn hhom hzero
      (Finset.mem_univ (0 : Fin 2)) he_ne he0
    have hsum : (∑ j : Fin 2, f j (1, 0)) = 2 := by
      rw [Fin.sum_univ_two]; norm_num [f]
    rw [hsum] at hres
    convert hres using 1
    ext <;> norm_num
  · intro hext
    have hu : max |(1 : ℝ)| |(1 : ℝ)| ≤ 1 := by norm_num
    have hv : max |(1 : ℝ)| |(-1 : ℝ)| ≤ 1 := by norm_num
    have hseg : ((1 : ℝ), (0 : ℝ)) ∈ openSegment ℝ (1, 1) (1, -1) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext <;> norm_num
    have heq := hext.2 hu hv hseg
    have := congrArg Prod.snd heq
    norm_num at this

/-- Concrete witness on `ℝ × ℝ` for `Convex.extremePoints_infimalConv_subset`: for the incomparable
anisotropic gauges `f w = |w.1| + 2 * |w.2|` and `g w = 2 * |w.1| + |w.2|` in `EReal`, their
infimal convolution equals `|w.1| + |w.2|` and is exact at `(1, 0)`, so `(1, 0)` is an extreme
point of the infimal-convolution unit ball and belongs to the union of the extreme points of the
factor unit balls. -/
theorem mem_extremePoints_infimalConv_anisotropic_prod :
    let f : ℝ × ℝ → EReal := fun w ↦ ((|w.1| + 2 * |w.2| : ℝ) : EReal)
    let g : ℝ × ℝ → EReal := fun w ↦ ((2 * |w.1| + |w.2| : ℝ) : EReal)
    TauCeti.IsExactInfimalConv f g (1, 0) ∧
      ((1 : ℝ), (0 : ℝ)) ∈ ({w : ℝ × ℝ | TauCeti.infimalConv f g w ≤ 1}).extremePoints ℝ ∧
      ((1 : ℝ), (0 : ℝ)) ∈
        ({w : ℝ × ℝ | f w ≤ 1}).extremePoints ℝ ∪ ({w : ℝ × ℝ | g w ≤ 1}).extremePoints ℝ := by
  intro f g
  have hic_eq (w : ℝ × ℝ) : TauCeti.infimalConv f g w = ((|w.1| + |w.2| : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine (TauCeti.infimalConv_le f g w (w.1, 0)).trans ?_
      change (((|w.1| + 2 * |(0 : ℝ)| : ℝ) : EReal) +
        ((2 * |(w - (w.1, 0)).1| + |(w - (w.1, 0)).2| : ℝ) : EReal)) ≤ _
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      simp
    · rw [TauCeti.infimalConv_apply]
      refine le_iInf fun y ↦ ?_
      change _ ≤ (((|y.1| + 2 * |y.2| : ℝ) : EReal) + ((2 * |(w - y).1| + |(w - y).2| : ℝ) : EReal))
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have h1 : |w.1| ≤ |y.1| + |(w - y).1| := by
        have hw1 : w.1 = y.1 + (w.1 - y.1) := by ring
        simpa [Prod.fst_sub, ← hw1] using abs_add_le y.1 (w.1 - y.1)
      have h2 : |w.2| ≤ |y.2| + |(w - y).2| := by
        have hw2 : w.2 = y.2 + (w.2 - y.2) := by ring
        simpa [Prod.snd_sub, ← hw2] using abs_add_le y.2 (w.2 - y.2)
      linarith [abs_nonneg (w - y).1, abs_nonneg y.2]
  have hexact : TauCeti.IsExactInfimalConv f g (1, 0) := by
    refine TauCeti.isExactInfimalConv_iff.mpr ⟨(1, 0), ?_⟩
    rw [hic_eq]
    change _ = (((|(1 : ℝ)| + 2 * |(0 : ℝ)| : ℝ) : EReal) +
      ((2 * |(((1 : ℝ), (0 : ℝ)) - (1, 0)).1| + |(((1 : ℝ), (0 : ℝ)) - (1, 0)).2| : ℝ) : EReal))
    rw [← EReal.coe_add]
    congr 1; norm_num
  have hext_ic : ((1 : ℝ), (0 : ℝ)) ∈
      ({w : ℝ × ℝ | TauCeti.infimalConv f g w ≤ 1}).extremePoints ℝ := by
    have hset : {w : ℝ × ℝ | TauCeti.infimalConv f g w ≤ 1} =
        {w : ℝ × ℝ | |w.1| + |w.2| ≤ 1} := by
      ext w
      simp only [mem_ofPred_eq, hic_eq, ← EReal.coe_one, EReal.coe_le_coe_iff]
    rw [hset]
    exact mem_extremePoints_abs_add_abs_prod.1
  refine ⟨hexact, hext_ic, ?_⟩
  refine extremePoints_infimalConv_subset
    (fun w ↦ EReal.coe_nonneg.mpr (by positivity))
    (fun w ↦ EReal.coe_nonneg.mpr (by positivity))
    (fun t ht ⟨w1, w2⟩ ↦ by
      rw [← EReal.coe_mul]; congr 1
      simp only [Prod.smul_mk, smul_eq_mul, abs_mul, abs_of_pos ht]; ring)
    (fun t ht ⟨w1, w2⟩ ↦ by
      rw [← EReal.coe_mul]; congr 1
      simp only [Prod.smul_mk, smul_eq_mul, abs_mul, abs_of_pos ht]; ring)
    (fun w ↦ ⟨fun hw ↦ by
        rw [← EReal.coe_zero, EReal.coe_eq_coe_iff] at hw
        exact Prod.ext (abs_eq_zero.mp (by linarith [abs_nonneg w.1, abs_nonneg w.2]))
          (abs_eq_zero.mp (by linarith [abs_nonneg w.1, abs_nonneg w.2])),
      fun hw ↦ by subst hw; simp⟩)
    (fun w ↦ ⟨fun hw ↦ by
        rw [← EReal.coe_zero, EReal.coe_eq_coe_iff] at hw
        exact Prod.ext (abs_eq_zero.mp (by linarith [abs_nonneg w.1, abs_nonneg w.2]))
          (abs_eq_zero.mp (by linarith [abs_nonneg w.1, abs_nonneg w.2])),
      fun hw ↦ by subst hw; simp⟩)
    hext_ic
    (fun h ↦ by have := congrArg Prod.fst h; norm_num at this)
    hexact

end Witnesses

end Convex

end
