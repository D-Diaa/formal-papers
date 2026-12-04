module

public import PaperLib.Geometry.FractionalPerimeter.HalfSpace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Symmetries and Kernel Bounds for Nonlocal Minimal Graphs

This module establishes invariance of `MeasureTheory.IsFractionalLocallyAlmostMinimal` under
translations, positive dilations, complements, and almost-everywhere equality; reflection and
rescaling symmetries for two-dimensional subgraphs `{x : WithLp 2 (ℝ × ℝ) | x.2 < u x.1}`; and
horizontal and vertical nonlocal kernel interaction bounds on two-dimensional vertical strips,
providing the analytic ingredients for De Giorgi level-set truncation and comparison in
`PaperLib.Geometry.FractionalPerimeter.GraphComparison`.

## Main declarations

* `MeasureTheory.IsFractionalLocallyAlmostMinimal.preimage_addRight`,
  `MeasureTheory.IsFractionalLocallyAlmostMinimal.smul`,
  `MeasureTheory.IsFractionalLocallyAlmostMinimal.compl`,
  `MeasureTheory.IsFractionalLocallyAlmostMinimal.congr_ae`: symmetry and invariance of local
  fractional almost minimality.
* `MeasureTheory.volume_graph_eq_zero`,
  `MeasureTheory.isFractionalLocallyAlmostMinimal_subgraph_neg`,
  `MeasureTheory.isFractionalLocallyAlmostMinimal_subgraph_rescale`: nullity of measurable graphs
  and reflection/rescaling of locally almost minimal subgraphs in `WithLp 2 (ℝ × ℝ)`.
* `MeasureTheory.nonlocalInteraction_withLp_eq`,
  `MeasureTheory.nonlocalInteraction_box_far_le`,
  `MeasureTheory.nonlocalInteraction_strip_slab_le`,
  `MeasureTheory.nonlocalInteraction_top_slice_le`: two-dimensional coordinate integral formula
  and far-field, strip-to-slab, and top-slice nonlocal interaction estimates on vertical strips.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module Set Topology
open scoped ENNReal NNReal Pointwise symmDiff

/-! ### Invariance of local fractional almost minimality -/

section LocalAlmostMinimalInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Translation invariance of `IsFractionalLocallyAlmostMinimal`. -/
theorem IsFractionalLocallyAlmostMinimal.preimage_addRight {s Λ : ℝ} (v : E) {Ω E₀ : Set E}
    (h : IsFractionalLocallyAlmostMinimal s Λ Ω E₀) :
    IsFractionalLocallyAlmostMinimal s Λ ((· + v) ⁻¹' Ω) ((· + v) ⁻¹' E₀) := by
  refine ⟨h.1, h.2.1.preimage (measurePreserving_add_right volume v).quasiMeasurePreserving,
    fun K hK_open hK_bdd hK_sub ↦ ?_⟩
  let K' : Set E := (· + -v) ⁻¹' K
  have hK'_open : IsOpen K' := hK_open.preimage (continuous_id.add continuous_const)
  have hK'_bdd : Bornology.IsBounded K' :=
    (isometry_add_right (-v)).antilipschitzWith.isBounded_preimage hK_bdd
  have hK'_sub : K' ⊆ Ω := fun x hx ↦ by
    have hmem : x + -v ∈ (· + v) ⁻¹' Ω := hK_sub hx
    simpa [mem_preimage, add_assoc] using hmem
  have hK_eq : (· + v) ⁻¹' K' = K := by ext x; simp [K']
  rw [← hK_eq]
  exact (h.2.2 K' hK'_open hK'_bdd hK'_sub).preimage_addRight v

/-- Positive scaling law for `IsFractionalLocallyAlmostMinimal`: if `E₀` is locally `Λ`-almost
minimal on `Ω`, then `(r • ·) '' E₀` is locally `(r ^ (-s) * Λ)`-almost minimal on `(r • ·) '' Ω`
for `0 < r`. -/
theorem IsFractionalLocallyAlmostMinimal.smul {s Λ r : ℝ} (hr : 0 < r) {Ω E₀ : Set E}
    (h : IsFractionalLocallyAlmostMinimal s Λ Ω E₀) :
    IsFractionalLocallyAlmostMinimal s (r ^ (-s) * Λ) ((r • ·) '' Ω) ((r • ·) '' E₀) := by
  have himage_null {S : Set E} (hS : NullMeasurableSet S volume) :
      NullMeasurableSet ((r • ·) '' S) volume := by
    have h1 : (r • ·) '' S = (r⁻¹ • ·) ⁻¹' S := by
      ext y
      simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa [smul_smul, hr.ne'] using hx,
        fun hy ↦ ⟨r⁻¹ • y, hy, by simp [smul_smul, hr.ne']⟩⟩
    have hqmp : QuasiMeasurePreserving (r⁻¹ • · : E → E) volume volume := by
      refine ⟨(Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')).measurable.aemeasurable, ?_⟩
      rw [Measure.map_addHaar_smul _ (inv_ne_zero hr.ne')]
      exact Measure.AbsolutelyContinuous.smul_left .rfl _
    rw [h1]
    exact hS.preimage hqmp
  refine ⟨mul_nonneg (Real.rpow_nonneg hr.le _) h.1, himage_null h.2.1,
    fun K hK_open hK_bdd hK_sub ↦ ?_⟩
  let K' : Set E := (r • ·) ⁻¹' K
  have hK'_open : IsOpen K' := hK_open.preimage (continuous_const_smul r)
  have hK'_bdd : Bornology.IsBounded K' := by
    obtain ⟨R, hR⟩ := hK_bdd.subset_ball (0 : E)
    rw [Metric.isBounded_iff_subset_ball (0 : E)]
    refine ⟨r⁻¹ * max R 0 + 1, fun x hx ↦ ?_⟩
    have hrx : ‖r • x‖ < max R 0 := (mem_ball_zero_iff.mp (hR hx)).trans_le (le_max_left _ _)
    rw [norm_smul, Real.norm_of_nonneg hr.le] at hrx
    have hlt : ‖x‖ < r⁻¹ * max R 0 := by
      calc
        ‖x‖ = r⁻¹ * (r * ‖x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
        _ < r⁻¹ * max R 0 := mul_lt_mul_of_pos_left hrx (inv_pos.mpr hr)
    exact mem_ball_zero_iff.mpr (by linarith)
  have hK'_sub : K' ⊆ Ω := fun x hx ↦ by
    rcases hK_sub hx with ⟨z, hz, hzx⟩
    exact (smul_right_injective E hr.ne' hzx) ▸ hz
  have hK_eq : (r • ·) '' K' = K := by
    ext y
    simp only [K', mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
      fun hy ↦ ⟨r⁻¹ • y, by simpa [smul_smul, hr.ne'] using hy, by simp [smul_smul, hr.ne']⟩⟩
  rw [← hK_eq]
  exact (h.2.2 K' hK'_open hK'_bdd hK'_sub).smul hr

/-- Complementation preserves local fractional `Λ`-almost minimality. -/
theorem IsFractionalLocallyAlmostMinimal.compl {s Λ : ℝ} {Ω E₀ : Set E}
    (h : IsFractionalLocallyAlmostMinimal s Λ Ω E₀) :
    IsFractionalLocallyAlmostMinimal s Λ Ω E₀ᶜ :=
  ⟨h.1, h.2.1.compl, fun K hK_open hK_bdd hK_sub ↦
    (h.2.2 K hK_open hK_bdd hK_sub).compl hK_open.measurableSet.nullMeasurableSet⟩

/-- Almost-everywhere set congruence preserves local fractional `Λ`-almost minimality. -/
theorem IsFractionalLocallyAlmostMinimal.congr_ae {s Λ : ℝ} {Ω E₀ E₁ : Set E}
    (hE₁ : NullMeasurableSet E₁ volume) (hE : E₀ =ᵐ[volume] E₁)
    (h : IsFractionalLocallyAlmostMinimal s Λ Ω E₀) :
    IsFractionalLocallyAlmostMinimal s Λ Ω E₁ :=
  ⟨h.1, hE₁, fun K hK_open hK_bdd hK_sub ↦
    (h.2.2 K hK_open hK_bdd hK_sub).congr_ae hK_open.measurableSet.nullMeasurableSet
      hK_open.measurableSet.nullMeasurableSet hE₁ hE EventuallyEqSet.rfl⟩

end LocalAlmostMinimalInvariance

/-! ### Two-dimensional subgraph symmetries -/

section TwoDimSubgraphSymmetries

private lemma measurable_ofLp_fst : Measurable (fun x : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp x).1) :=
  measurable_fst.comp (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurable

private lemma measurable_ofLp_snd : Measurable (fun x : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp x).2) :=
  measurable_snd.comp (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurable

private lemma measurableSet_subgraph {u : ℝ → ℝ} (hu : Measurable u) :
    MeasurableSet {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1} :=
  measurableSet_lt measurable_ofLp_snd (hu.comp measurable_ofLp_fst)

private lemma measurable_piecewise_Ioo {a b : ℝ} {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Ioo a b)) (hw : Continuous w) (hagree : ∀ x ∉ Ioo a b, u x = w x) :
    Measurable u := by
  have hpiece : u = (Ioo a b).piecewise u w := by
    funext x
    by_cases hx : x ∈ Ioo a b <;> simp [Set.piecewise, hx, hagree]
  rw [hpiece]
  exact hu.measurable_piecewise hw.continuousOn measurableSet_Ioo

/-- The graph `{x : WithLp 2 (ℝ × ℝ) | x.2 = u x.1}` of a measurable function `u : ℝ → ℝ` has
Lebesgue measure `0`. -/
theorem volume_graph_eq_zero {u : ℝ → ℝ} (hu : Measurable u) :
    (volume : Measure (WithLp 2 (ℝ × ℝ)))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 = u (WithLp.ofLp x).1} = 0 := by
  let Φ : WithLp 2 (ℝ × ℝ) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
  have hΦ : MeasurePreserving Φ volume volume := WithLp.volume_preserving_ofLp ℝ ℝ
  let G : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = u p.1}
  have hG_meas : MeasurableSet G := by
    have heq : G = (fun p : ℝ × ℝ ↦ p.2 - u p.1) ⁻¹' ({0} : Set ℝ) := by
      ext p; simp [G, sub_eq_zero]
    rw [heq]
    exact (measurableSet_singleton 0).preimage (measurable_snd.sub (hu.comp measurable_fst))
  have hpre : Φ ⁻¹' G = {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 = u (WithLp.ofLp x).1} := by
    ext x; rfl
  rw [← hpre, hΦ.measure_preimage hG_meas.nullMeasurableSet, Measure.volume_eq_prod]
  rw [Measure.prod_apply hG_meas]
  have hslice (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' G) = 0 := by
    have heq : Prod.mk x ⁻¹' G = {u x} := by ext y; rfl
    rw [heq, Real.volume_singleton]
  simp [hslice]

/-- Vertical reflection `y ↦ -y` and complementation preserve local `Λ`-almost minimality of a
measurable subgraph on a vertical strip `(a, b) × ℝ`. -/
theorem isFractionalLocallyAlmostMinimal_subgraph_neg {s Λ a b : ℝ} {u : ℝ → ℝ}
    (hu : Measurable u)
    (hmin : IsFractionalLocallyAlmostMinimal s Λ (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}) :
    IsFractionalLocallyAlmostMinimal s Λ (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < -u (WithLp.ofLp x).1} := by
  let T : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
    { toLinearEquiv :=
        { toFun := fun x ↦ WithLp.toLp 2 ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)
          invFun := fun x ↦ WithLp.toLp 2 ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)
          map_add' := fun x y ↦ by apply WithLp.ofLp_injective; ext <;> simp [add_comm]
          map_smul' := fun r x ↦ by apply WithLp.ofLp_injective; ext <;> simp
          left_inv := fun x ↦ by apply WithLp.ofLp_injective; ext <;> simp
          right_inv := fun x ↦ by apply WithLp.ofLp_injective; ext <;> simp }
      norm_map' := fun x ↦ by
        change ‖WithLp.toLp 2 ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)‖ = ‖x‖
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
        simp }
  let hmin_compl := hmin.compl
  have hT_dom : T ⁻¹' (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ)) =
      WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ) := by
    ext x; rfl
  have hT_set_ae : T ⁻¹' ({x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ)
      =ᵐ[volume] {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < -u (WithLp.ofLp x).1} := by
    have hnull : (volume : Measure (WithLp 2 (ℝ × ℝ)))
        {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 = -u (WithLp.ofLp x).1} = 0 :=
      volume_graph_eq_zero hu.neg
    change ∀ᵐ x ∂volume,
      x ∈ T ⁻¹' ({x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ) ↔
        x ∈ {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < -u (WithLp.ofLp x).1}
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    have h1 : (WithLp.ofLp (T x)).1 = (WithLp.ofLp x).1 := rfl
    have h2 : (WithLp.ofLp (T x)).2 = -(WithLp.ofLp x).2 := rfl
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, not_lt, h1, h2] at hx ⊢
    by_contra hne
    apply hx
    exact ⟨fun h ↦ lt_of_le_of_ne (by linarith) hne, fun h ↦ by linarith⟩
  have hT_pres : MeasurePreserving T volume volume := T.measurePreserving
  have hT_min : IsFractionalLocallyAlmostMinimal s Λ (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
      (T ⁻¹' ({x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ)) := by
    refine ⟨hmin_compl.1, hmin_compl.2.1.preimage hT_pres.quasiMeasurePreserving,
      fun K hK_open hK_bdd hK_sub ↦ ?_⟩
    let K' : Set (WithLp 2 (ℝ × ℝ)) := T.symm ⁻¹' K
    have hK'_open : IsOpen K' := hK_open.preimage T.symm.continuous
    have hK'_bdd : Bornology.IsBounded K' :=
      T.symm.isometry.antilipschitzWith.isBounded_preimage hK_bdd
    have hK'_sub : K' ⊆ WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ) := fun x hx ↦ by
      have hx' := hK_sub hx
      rw [← hT_dom] at hx'
      simpa [K'] using hx'
    have hK_eq : T ⁻¹' K' = K := by ext x; simp [K']
    have hmin_K' := hmin_compl.2.2 K' hK'_open hK'_bdd hK'_sub
    rcases hmin_K' with ⟨hΛ, hE₀, hPer, hmin_K'⟩
    have hPerT : fractionalPerimeter s
        (T ⁻¹' ({x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ)) K < ⊤ := by
      have hemb := T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      have hnl : ∀ A B : Set (WithLp 2 (ℝ × ℝ)),
          nonlocalInteraction s (T ⁻¹' A) (T ⁻¹' B) = nonlocalInteraction s A B := by
        intro A B
        rw [nonlocalInteraction_def, nonlocalInteraction_def,
          ← hT_pres.setLIntegral_comp_preimage_emb hemb _ B]
        refine lintegral_congr fun y ↦ ?_
        rw [← hT_pres.setLIntegral_comp_preimage_emb hemb _ A]
        refine lintegral_congr fun x ↦ ?_
        rw [← T.norm_map (x - y), map_sub]
      rw [← hK_eq, fractionalPerimeter_def, ← preimage_inter, ← preimage_compl,
        ← preimage_sdiff, ← preimage_inter, hnl, hnl, ← fractionalPerimeter_def]
      exact hPer
    refine ⟨hΛ, hE₀.preimage hT_pres.quasiMeasurePreserving, hPerT, fun F hF hagree ↦ ?_⟩
    let F' : Set (WithLp 2 (ℝ × ℝ)) := T.symm ⁻¹' F
    have hF' : NullMeasurableSet F' volume :=
      hF.preimage T.symm.measurePreserving.quasiMeasurePreserving
    have hpreF : T ⁻¹' F' = F := by ext x; simp [F']
    have hagree' : F' \ K' =
        ({x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ) \ K' := by
      ext x
      simp only [F', K', Set.mem_sdiff]
      have hx : x = T (T.symm x) := (T.apply_symm_apply x).symm
      constructor
      · rintro ⟨hxF, hxK⟩
        have h1 : T.symm x ∈ F \ K := ⟨hxF, by simpa [← hx] using hxK⟩
        rw [hagree] at h1
        exact ⟨by simpa [mem_preimage, ← hx] using h1.1, hxK⟩
      · rintro ⟨hxE, hxK⟩
        have h1 : T.symm x ∈
            (T ⁻¹' ({x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ)) \ K :=
          ⟨by simpa [mem_preimage, ← hx] using hxE, by simpa [← hx] using hxK⟩
        rw [← hagree] at h1
        exact ⟨h1.1, hxK⟩
    have hemb := T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hnl : ∀ A B : Set (WithLp 2 (ℝ × ℝ)),
        nonlocalInteraction s (T ⁻¹' A) (T ⁻¹' B) = nonlocalInteraction s A B := by
      intro A B
      rw [nonlocalInteraction_def, nonlocalInteraction_def,
        ← hT_pres.setLIntegral_comp_preimage_emb hemb _ B]
      refine lintegral_congr fun y ↦ ?_
      rw [← hT_pres.setLIntegral_comp_preimage_emb hemb _ A]
      refine lintegral_congr fun x ↦ ?_
      rw [← T.norm_map (x - y), map_sub]
    have hPer_eq (S : Set (WithLp 2 (ℝ × ℝ))) :
        fractionalPerimeter s (T ⁻¹' S) (T ⁻¹' K') = fractionalPerimeter s S K' := by
      rw [fractionalPerimeter_def, fractionalPerimeter_def, ← preimage_inter, ← preimage_compl,
        ← preimage_sdiff, ← preimage_inter, hnl, hnl]
    have hsym : (T ⁻¹' ({x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ)) ∆ F =
        T ⁻¹' (({x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ) ∆ F') := by
      rw [← hpreF]; ext x; simp
    have hvol : volume
        ((T ⁻¹' ({x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ)) ∆ F) =
        volume (({x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}ᶜ) ∆ F') := by
      rw [hsym, hT_pres.measure_preimage (hE₀.symmDiff hF')]
    rw [← hK_eq, hPer_eq, hvol, ← hpreF, hPer_eq]
    exact hmin_K' F' hF' hagree'
  exact hT_min.congr_ae (measurableSet_subgraph hu.neg).nullMeasurableSet hT_set_ae

/-- Affine rescaling from `(a, b)` to `(0, 1)` preserves local fractional almost minimality of a
subgraph, multiplying the penalty parameter `Λ` by `(b - a) ^ s`. -/
theorem isFractionalLocallyAlmostMinimal_subgraph_rescale {s Λ a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ}
    (hmin : IsFractionalLocallyAlmostMinimal s Λ (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}) :
    IsFractionalLocallyAlmostMinimal s ((b - a) ^ s * Λ) (WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) |
        (WithLp.ofLp x).2 < (b - a)⁻¹ * u (a + (b - a) * (WithLp.ofLp x).1)} := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hLinv : 0 < L⁻¹ := inv_pos.mpr hL
  let v : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (a, 0)
  have h1 := hmin.preimage_addRight v
  have h2 := h1.smul hLinv
  have hdom : (L⁻¹ • ·) '' ((· + v) ⁻¹' (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))) =
      WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ univ) := by
    ext x
    simp only [mem_image, mem_preimage, mem_prod, mem_Ioo, mem_univ, and_true]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      have hfst : (WithLp.ofLp (L⁻¹ • y)).1 = L⁻¹ * (WithLp.ofLp y).1 := rfl
      have hadd : (WithLp.ofLp (y + v)).1 = (WithLp.ofLp y).1 + a := rfl
      rw [hadd] at hy1 hy2
      rw [hfst]
      exact ⟨mul_pos hLinv (by linarith), by
        rw [inv_mul_lt_iff₀ hL]; linarith⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨L • x, ?_, by simp [smul_smul, hL.ne']⟩
      have hfst : (WithLp.ofLp (L • x + v)).1 = L * (WithLp.ofLp x).1 + a := rfl
      rw [hfst]
      exact ⟨by nlinarith, by nlinarith⟩
  have hset : (L⁻¹ • ·) '' ((· + v) ⁻¹'
        {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}) =
      {x : WithLp 2 (ℝ × ℝ) |
        (WithLp.ofLp x).2 < L⁻¹ * u (a + L * (WithLp.ofLp x).1)} := by
    ext x
    simp only [mem_image, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1' : (WithLp.ofLp (L⁻¹ • y)).1 = L⁻¹ * (WithLp.ofLp y).1 := rfl
      have h2' : (WithLp.ofLp (L⁻¹ • y)).2 = L⁻¹ * (WithLp.ofLp y).2 := rfl
      have hadd1 : (WithLp.ofLp (y + v)).1 = (WithLp.ofLp y).1 + a := rfl
      have hadd2 : (WithLp.ofLp (y + v)).2 = (WithLp.ofLp y).2 := add_zero _
      rw [hadd1, hadd2] at hy
      rw [h1', h2', show a + L * (L⁻¹ * (WithLp.ofLp y).1) = (WithLp.ofLp y).1 + a by
        rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul, add_comm]]
      exact mul_lt_mul_of_pos_left hy hLinv
    · intro hx
      refine ⟨L • x, ?_, by simp [smul_smul, hL.ne']⟩
      have hadd1 : (WithLp.ofLp (L • x + v)).1 = L * (WithLp.ofLp x).1 + a := rfl
      have hadd2 : (WithLp.ofLp (L • x + v)).2 = L * (WithLp.ofLp x).2 := add_zero _
      rw [hadd1, hadd2, add_comm (L * (WithLp.ofLp x).1) a]
      have hmul := mul_lt_mul_of_pos_left hx hL
      rwa [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
  have hexp : L⁻¹ ^ (-s) = L ^ s := by
    rw [Real.inv_rpow hL.le, Real.rpow_neg hL.le, inv_inv]
  rwa [hdom, hset, hexp] at h2

end TwoDimSubgraphSymmetries

/-! ### Two-dimensional nonlocal kernel bounds on strips -/

section TwoDimKernelBounds

private lemma finrank_withLp2_real_prod :
    Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma norm_withLp_ofLp_sub_eq_sqrt {p q : WithLp 2 (ℝ × ℝ)} :
    ‖p - q‖ = √(((WithLp.ofLp p).1 - (WithLp.ofLp q).1) ^ 2 +
      ((WithLp.ofLp p).2 - (WithLp.ofLp q).2) ^ 2) := by
  have hsub : p - q = WithLp.toLp 2
      ((WithLp.ofLp p).1 - (WithLp.ofLp q).1, (WithLp.ofLp p).2 - (WithLp.ofLp q).2) := by
    apply WithLp.ofLp_injective; ext <;> rfl
  rw [hsub, WithLp.prod_norm_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private lemma measurable_kernel2D (s : ℝ) :
    Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (ENNReal.ofReal √((z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2))⁻¹ ^ (2 + s) := by
  fun_prop

/-- Coordinate formula for `nonlocalInteraction` on preimages in `WithLp 2 (ℝ × ℝ)`. -/
theorem nonlocalInteraction_withLp_eq (s : ℝ) (A B : Set (ℝ × ℝ)) :
    nonlocalInteraction s ((WithLp.ofLp (p := 2)) ⁻¹' A) ((WithLp.ofLp (p := 2)) ⁻¹' B) =
      ∫⁻ q in B, ∫⁻ p in A,
        (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) := by
  let Φ : WithLp 2 (ℝ × ℝ) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
  have hΦ : MeasurePreserving Φ volume volume := WithLp.volume_preserving_ofLp ℝ ℝ
  rw [nonlocalInteraction_def, finrank_withLp2_real_prod, Nat.cast_ofNat]
  have hpreA : (WithLp.ofLp (p := 2)) ⁻¹' A = Φ ⁻¹' A := rfl
  have hpreB : (WithLp.ofLp (p := 2)) ⁻¹' B = Φ ⁻¹' B := rfl
  rw [hpreA, hpreB, ← hΦ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding _ B]
  refine lintegral_congr fun q ↦ ?_
  rw [← hΦ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding _ A]
  refine lintegral_congr fun p ↦ ?_
  have h1 : Φ p = WithLp.ofLp p := rfl
  have h2 : Φ q = WithLp.ofLp q := rfl
  rw [norm_withLp_ofLp_sub_eq_sqrt, h1, h2]

private lemma lintegral_Ioi_rpow_neg_eq {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (-p)) = ENNReal.ofReal (a ^ (1 - p) / (p - 1)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-p)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_Ioi_rpow_of_lt (by linarith) ha]
    congr 1
    rw [show -p + 1 = -(p - 1) by ring, show 1 - p = -(p - 1) by ring, div_neg, neg_div, neg_neg]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (ha.le.trans ht.le) _

private lemma lintegral_Ioo_zero_one_rpow_neg_eq {s : ℝ} (_hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-s)) = ENNReal.ofReal ((1 - s)⁻¹) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-s)) (Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    have hpos : 0 < -s + 1 := by linarith
    rw [Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero, one_div]
    congr 1; ring_nf
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _

private lemma inv_ofReal_rpow_eq_ofReal_neg {r e : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal r)⁻¹ ^ e = ENNReal.ofReal (r ^ (-e)) := by
  rw [← ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hr),
    Real.inv_rpow hr.le, Real.rpow_neg hr.le]

private lemma lintegral_sqrt_sq_add_sq_le {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (a : ℝ) :
    ∫⁻ y : ℝ, (ENNReal.ofReal √(d ^ 2 + (a - y) ^ 2))⁻¹ ^ (2 + s) ≤
      ENNReal.ofReal ((2 + 2 / (1 + s)) * d ^ (-(1 + s))) := by
  have hpres := volume.measurePreserving_sub_left a
  rw [← hpres.lintegral_comp_emb (Homeomorph.subLeft a).measurableEmbedding]
  simp only [sub_sub_cancel]
  let f : ℝ → ℝ≥0∞ := fun u ↦ (ENNReal.ofReal √(d ^ 2 + u ^ 2))⁻¹ ^ (2 + s)
  let f₁ : ℝ → ℝ≥0∞ := (Icc (-d) d).indicator fun _ ↦ ENNReal.ofReal (d ^ (-(2 + s)))
  let f₂ : ℝ → ℝ≥0∞ := (Ioi d).indicator fun u ↦ ENNReal.ofReal (u ^ (-(2 + s)))
  let f₃ : ℝ → ℝ≥0∞ := (Iio (-d)).indicator fun u ↦ ENNReal.ofReal ((-u) ^ (-(2 + s)))
  have hpt (u : ℝ) : f u ≤ f₁ u + f₂ u + f₃ u := by
    have hsqrt_pos : 0 < √(d ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [show f u = ENNReal.ofReal ((√(d ^ 2 + u ^ 2)) ^ (-(2 + s))) from
      inv_ofReal_rpow_eq_ofReal_neg hsqrt_pos]
    rcases le_or_gt (|u|) d with hu | hu
    · have hmem : u ∈ Icc (-d) d := abs_le.mp hu
      have hge : d ≤ √(d ^ 2 + u ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg u])
      have hle : (√(d ^ 2 + u ^ 2)) ^ (-(2 + s)) ≤ d ^ (-(2 + s)) :=
        Real.rpow_le_rpow_of_nonpos hd hge (by linarith)
      calc
        ENNReal.ofReal ((√(d ^ 2 + u ^ 2)) ^ (-(2 + s)))
            ≤ ENNReal.ofReal (d ^ (-(2 + s))) := ENNReal.ofReal_le_ofReal hle
        _ = f₁ u := by simp only [f₁, indicator_of_mem hmem]
        _ ≤ f₁ u + f₂ u + f₃ u := le_add_of_le_of_nonneg (le_self_add) bot_le
    · rcases lt_abs.mp hu with hgt | hneg
      · have hge : u ≤ √(d ^ 2 + u ^ 2) :=
          Real.le_sqrt_of_sq_le (by linarith [sq_nonneg d])
        have hle : (√(d ^ 2 + u ^ 2)) ^ (-(2 + s)) ≤ u ^ (-(2 + s)) :=
          Real.rpow_le_rpow_of_nonpos (hd.trans hgt) hge (by linarith)
        calc
          ENNReal.ofReal ((√(d ^ 2 + u ^ 2)) ^ (-(2 + s)))
              ≤ ENNReal.ofReal (u ^ (-(2 + s))) := ENNReal.ofReal_le_ofReal hle
          _ = f₂ u := by simp only [f₂, indicator_of_mem (mem_Ioi.mpr hgt)]
          _ ≤ f₁ u + f₂ u + f₃ u := le_add_of_le_of_nonneg (le_add_of_nonneg_left bot_le) bot_le
      · have hlt : u < -d := by linarith
        have hupos : 0 < -u := by linarith
        have hge : -u ≤ √(d ^ 2 + u ^ 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [neg_sq]
          linarith [sq_nonneg d]
        have hle : (√(d ^ 2 + u ^ 2)) ^ (-(2 + s)) ≤ (-u) ^ (-(2 + s)) :=
          Real.rpow_le_rpow_of_nonpos hupos hge (by linarith)
        calc
          ENNReal.ofReal ((√(d ^ 2 + u ^ 2)) ^ (-(2 + s)))
              ≤ ENNReal.ofReal ((-u) ^ (-(2 + s))) := ENNReal.ofReal_le_ofReal hle
          _ = f₃ u := by simp only [f₃, indicator_of_mem (mem_Iio.mpr hlt)]
          _ ≤ f₁ u + f₂ u + f₃ u := le_add_of_nonneg_left bot_le
  have hm₁ : Measurable f₁ := measurable_const.indicator measurableSet_Icc
  have hm₂ : Measurable f₂ := (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioi
  have hm₃ : Measurable f₃ :=
    (measurable_neg.pow_const _).ennreal_ofReal.indicator measurableSet_Iio
  have hf₁ : ∫⁻ u : ℝ, f₁ u = ENNReal.ofReal (2 * d ^ (-(1 + s))) := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
    congr 1
    have hpow : d * d ^ (-(2 + s)) = d ^ (-(1 + s)) := by
      calc
        d * d ^ (-(2 + s)) = d ^ (1 : ℝ) * d ^ (-(2 + s)) := by rw [Real.rpow_one]
        _ = d ^ ((1 : ℝ) + -(2 + s)) := (Real.rpow_add hd _ _).symm
        _ = d ^ (-(1 + s)) := by ring_nf
    calc
      d ^ (-(2 + s)) * (d - -d) = 2 * (d * d ^ (-(2 + s))) := by ring
      _ = 2 * d ^ (-(1 + s)) := by rw [hpow]
  have hf₂ : ∫⁻ u : ℝ, f₂ u = ENNReal.ofReal (d ^ (-(1 + s)) / (1 + s)) := by
    rw [lintegral_indicator measurableSet_Ioi, lintegral_Ioi_rpow_neg_eq (by linarith) hd]
    congr 1
    rw [show 1 - (2 + s) = -(1 + s) by ring, show 2 + s - 1 = 1 + s by ring]
  have hf₃ : ∫⁻ u : ℝ, f₃ u = ENNReal.ofReal (d ^ (-(1 + s)) / (1 + s)) := by
    rw [lintegral_indicator measurableSet_Iio]
    have hneg := (volume : Measure ℝ).measurePreserving_neg
    have hpre : (fun u : ℝ ↦ -u) ⁻¹' Iio (-d) = Ioi d := by ext u; simp
    rw [← hneg.setLIntegral_comp_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding _ (Iio (-d)), hpre]
    simp only [neg_neg]
    rw [lintegral_Ioi_rpow_neg_eq (by linarith) hd]
    congr 1
    rw [show 1 - (2 + s) = -(1 + s) by ring, show 2 + s - 1 = 1 + s by ring]
  calc
    ∫⁻ u : ℝ, f u ≤ ∫⁻ u : ℝ, f₁ u + f₂ u + f₃ u := lintegral_mono hpt
    _ = (∫⁻ u : ℝ, f₁ u) + (∫⁻ u : ℝ, f₂ u) + (∫⁻ u : ℝ, f₃ u) := by
        rw [lintegral_add_left' (f := fun u ↦ f₁ u + f₂ u) (hm₁.add hm₂).aemeasurable f₃,
          lintegral_add_left' hm₁.aemeasurable f₂]
    _ = ENNReal.ofReal ((2 + 2 / (1 + s)) * d ^ (-(1 + s))) := by
        rw [hf₁, hf₂, hf₃, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma lintegral_Ioi_sum_min_norm_le {s C : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hC : 0 ≤ C) :
    ∫⁻ δ in Ioi (0 : ℝ), ∫⁻ τ in Ioi (0 : ℝ),
        (if τ + δ ≤ 1 then ENNReal.ofReal ((2 + 2 / (1 + s)) * (τ + δ) ^ (-(1 + s)))
          else ENNReal.ofReal (C * (τ + δ) ^ (-(2 + s)))) ≤
      ENNReal.ofReal (C / (s * (1 + s)) + (2 + 2 / (1 + s)) / (s * (1 - s)) + C / (1 + s)) := by
  let Φ : ℝ → ℝ≥0∞ := fun u ↦
    if u ≤ 1 then ENNReal.ofReal ((2 + 2 / (1 + s)) * u ^ (-(1 + s)))
    else ENNReal.ofReal (C * u ^ (-(2 + s)))
  have hshift (δ : ℝ) : (∫⁻ τ in Ioi (0 : ℝ), Φ (τ + δ)) = ∫⁻ u in Ioi δ, Φ u := by
    have hpres := measurePreserving_add_right (volume : Measure ℝ) δ
    have hemb := (Homeomorph.addRight δ).measurableEmbedding
    have hpre : (· + δ) ⁻¹' Ioi δ = Ioi (0 : ℝ) := by ext τ; simp
    rw [← hpre, ← hpres.setLIntegral_comp_preimage_emb hemb Φ (Ioi δ)]
  change ∫⁻ δ in Ioi (0 : ℝ), ∫⁻ τ in Ioi (0 : ℝ), Φ (τ + δ) ≤ _
  simp_rw [hshift]
  have hsplit : (Ioi (0 : ℝ)) = Ioo 0 1 ∪ Ici 1 := by
    ext δ; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun h ↦ lt_or_ge δ 1 |>.imp (fun h1 ↦ ⟨h, h1⟩) id,
      fun h ↦ h.elim And.left fun h1 ↦ zero_lt_one.trans_le h1⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) := Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_ge h2
  rw [hsplit, lintegral_union measurableSet_Ici hdisj]
  have h_ge : ∫⁻ δ in Ici (1 : ℝ), ∫⁻ u in Ioi δ, Φ u ≤ ENNReal.ofReal (C / (s * (1 + s))) := by
    have hinner : ∀ δ ∈ Ici (1 : ℝ),
        ∫⁻ u in Ioi δ, Φ u ≤ ENNReal.ofReal (C / (1 + s) * δ ^ (-(1 + s))) := by
      intro δ hδ
      have hδpos : 0 < δ := zero_lt_one.trans_le hδ
      have hcongr : ∀ᵐ u ∂(volume.restrict (Ioi δ)),
          Φ u = ENNReal.ofReal C * ENNReal.ofReal (u ^ (-(2 + s))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hnot : ¬ u ≤ 1 := not_le.mpr (lt_of_le_of_lt hδ hu)
        simp only [Φ, hnot, ↓reduceIte, ENNReal.ofReal_mul hC]
      rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop),
        lintegral_Ioi_rpow_neg_eq (by linarith) hδpos, ← ENNReal.ofReal_mul hC]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [show 1 - (2 + s) = -(1 + s) by ring, show (2 + s) - 1 = 1 + s by ring]
      ring
    calc
      ∫⁻ δ in Ici (1 : ℝ), ∫⁻ u in Ioi δ, Φ u
          ≤ ∫⁻ δ in Ici (1 : ℝ),
              ENNReal.ofReal (C / (1 + s)) * ENNReal.ofReal (δ ^ (-(1 + s))) := by
            refine setLIntegral_mono' measurableSet_Ici fun δ hδ ↦ (hinner δ hδ).trans_eq ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (C / (1 + s)) * ∫⁻ δ in Ioi (1 : ℝ), ENNReal.ofReal (δ ^ (-(1 + s))) := by
            rw [lintegral_const_mul _ (by fun_prop), Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      _ = ENNReal.ofReal (C / (s * (1 + s))) := by
            rw [lintegral_Ioi_rpow_neg_eq (by linarith) zero_lt_one, Real.one_rpow,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [show (1 + s) - 1 = s by ring]
            field_simp
  have h_lt : ∫⁻ δ in Ioo (0 : ℝ) 1, ∫⁻ u in Ioi δ, Φ u ≤
      ENNReal.ofReal ((2 + 2 / (1 + s)) / (s * (1 - s)) + C / (1 + s)) := by
    have hinner : ∀ δ ∈ Ioo (0 : ℝ) 1, ∫⁻ u in Ioi δ, Φ u ≤
        ENNReal.ofReal ((2 + 2 / (1 + s)) / s) * ENNReal.ofReal (δ ^ (-s)) +
          ENNReal.ofReal (C / (1 + s)) := by
      intro δ hδ
      have hsub : Ioi δ ⊆ Ioc δ 1 ∪ Ioi 1 := fun u hu ↦ by
        rcases le_or_gt u 1 with h1 | h1
        · exact Or.inl ⟨hu, h1⟩
        · exact Or.inr h1
      have hp1 : ∫⁻ u in Ioc δ 1, Φ u ≤
          ENNReal.ofReal ((2 + 2 / (1 + s)) / s) * ENNReal.ofReal (δ ^ (-s)) := by
        have hcongr : ∀ᵐ u ∂(volume.restrict (Ioc δ 1)),
            Φ u = ENNReal.ofReal (2 + 2 / (1 + s)) * ENNReal.ofReal (u ^ (-(1 + s))) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          simp only [Φ, hu.2, ↓reduceIte, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + 2 / (1 + s))]
        rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop)]
        have hle1 : ∫⁻ u in Ioc δ 1, ENNReal.ofReal (u ^ (-(1 + s))) ≤
            ∫⁻ u in Ioi δ, ENNReal.ofReal (u ^ (-(1 + s))) :=
          lintegral_mono_set Ioc_subset_Ioi_self
        refine (show ENNReal.ofReal (2 + 2 / (1 + s)) *
            ∫⁻ u in Ioc δ 1, ENNReal.ofReal (u ^ (-(1 + s))) ≤
          ENNReal.ofReal (2 + 2 / (1 + s)) *
            ∫⁻ u in Ioi δ, ENNReal.ofReal (u ^ (-(1 + s))) by gcongr).trans_eq ?_
        rw [lintegral_Ioi_rpow_neg_eq (by linarith) hδ.1, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show 1 - (1 + s) = -s by ring, show (1 + s) - 1 = s by ring]
        ring
      have hp2 : ∫⁻ u in Ioi (1 : ℝ), Φ u ≤ ENNReal.ofReal (C / (1 + s)) := by
        have hcongr : ∀ᵐ u ∂(volume.restrict (Ioi 1)),
            Φ u = ENNReal.ofReal C * ENNReal.ofReal (u ^ (-(2 + s))) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          simp only [Φ, not_le.mpr hu, ↓reduceIte, ENNReal.ofReal_mul hC]
        rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop),
          lintegral_Ioi_rpow_neg_eq (by linarith) zero_lt_one, Real.one_rpow,
          ← ENNReal.ofReal_mul hC]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        rw [show (2 + s) - 1 = 1 + s by ring]; ring
      exact ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)).trans (add_le_add hp1 hp2)
    calc
      ∫⁻ δ in Ioo (0 : ℝ) 1, ∫⁻ u in Ioi δ, Φ u
          ≤ ∫⁻ δ in Ioo (0 : ℝ) 1,
              (ENNReal.ofReal ((2 + 2 / (1 + s)) / s) * ENNReal.ofReal (δ ^ (-s)) +
                ENNReal.ofReal (C / (1 + s))) :=
            setLIntegral_mono' measurableSet_Ioo hinner
      _ = ENNReal.ofReal ((2 + 2 / (1 + s)) / s) *
              (∫⁻ δ in Ioo (0 : ℝ) 1, ENNReal.ofReal (δ ^ (-s))) +
            ENNReal.ofReal (C / (1 + s)) * volume (Ioo (0 : ℝ) 1) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
              setLIntegral_const]
      _ = ENNReal.ofReal ((2 + 2 / (1 + s)) / (s * (1 - s)) + C / (1 + s)) := by
            rw [lintegral_Ioo_zero_one_rpow_neg_eq hs0 hs1, Real.volume_Ioo, sub_zero,
              ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; field_simp
  calc
    (∫⁻ δ in Ioo (0 : ℝ) 1, ∫⁻ u in Ioi δ, Φ u) + ∫⁻ δ in Ici 1, ∫⁻ u in Ioi δ, Φ u
        ≤ ENNReal.ofReal ((2 + 2 / (1 + s)) / (s * (1 - s)) + C / (1 + s)) +
            ENNReal.ofReal (C / (s * (1 + s))) := add_le_add h_lt h_ge
    _ = ENNReal.ofReal (C / (s * (1 + s)) + (2 + 2 / (1 + s)) / (s * (1 - s)) + C / (1 + s)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma measurableSet_image_ofLp {A : Set (WithLp 2 (ℝ × ℝ))} (hA : MeasurableSet A) :
    MeasurableSet (WithLp.ofLp '' A) := by
  have heq : WithLp.ofLp '' A = (MeasurableEquiv.toLp 2 (ℝ × ℝ)) ⁻¹' A := by
    ext p
    simp only [mem_image, mem_preimage, MeasurableEquiv.toLp_apply]
    exact ⟨fun ⟨x, hx, hxp⟩ ↦ hxp ▸ hx, fun hp ↦ ⟨WithLp.toLp 2 p, hp, rfl⟩⟩
  rw [heq]
  exact (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable hA

private lemma volume_image_ofLp {A : Set (WithLp 2 (ℝ × ℝ))} (hA : MeasurableSet A) :
    volume (WithLp.ofLp '' A) = volume A := by
  let Φ : WithLp 2 (ℝ × ℝ) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm
  have hΦ : MeasurePreserving Φ volume volume := WithLp.volume_preserving_ofLp ℝ ℝ
  have hpre : A = Φ ⁻¹' (WithLp.ofLp '' A) := by
    ext x
    change x ∈ A ↔ WithLp.ofLp x ∈ WithLp.ofLp '' A
    simp only [mem_image]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ WithLp.ofLp_injective 2 hyx ▸ hy⟩
  conv_rhs => rw [hpre]
  exact (hΦ.measure_preimage (measurableSet_image_ofLp hA).nullMeasurableSet).symm

/-- Far-field exterior interaction bound for measurable subsets `A ⊆ (0, 1) × ℝ` against
`([-R, R]ᶜ) × ℝ` when `2 ≤ R`. -/
theorem nonlocalInteraction_box_far_le {s R : ℝ} (hs : 0 < s) (hR : 2 ≤ R)
    {A : Set (WithLp 2 (ℝ × ℝ))} (hAm : MeasurableSet A)
    (hA : A ⊆ WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ univ)) :
    nonlocalInteraction s A (WithLp.ofLp ⁻¹' ((Icc (-R) R)ᶜ ×ˢ univ)) ≤
      ENNReal.ofReal (2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s)) * volume A := by
  let A' : Set (ℝ × ℝ) := WithLp.ofLp '' A
  have hA'm : MeasurableSet A' := measurableSet_image_ofLp hAm
  have hA' : A = (WithLp.ofLp (p := 2)) ⁻¹' A' := by
    ext x
    simp only [A', mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ WithLp.ofLp_injective 2 hyx ▸ hy⟩
  have hA'sub : A' ⊆ Ioo 0 1 ×ˢ univ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hA hx
  rw [hA', nonlocalInteraction_withLp_eq]
  have hswap :
      ∫⁻ q in (Icc (-R) R)ᶜ ×ˢ univ, ∫⁻ p in A',
          (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) =
        ∫⁻ p in A', ∫⁻ q in (Icc (-R) R)ᶜ ×ˢ univ,
          (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_lintegral_swap ((measurable_kernel2D s).comp measurable_swap).aemeasurable
  rw [hswap]
  have hpt : ∀ p ∈ A',
      ∫⁻ q in (Icc (-R) R)ᶜ ×ˢ univ,
          (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) ≤
        ENNReal.ofReal (2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s)) := by
    intro p hp
    have hp1 : p.1 ∈ Ioo (0 : ℝ) 1 := (hA'sub hp).1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    swap
    · exact ((measurable_kernel2D s).comp (measurable_const.prodMk measurable_id)).aemeasurable
    have hsplit : (Icc (-R) R)ᶜ = Iio (-R) ∪ Ioi R := by
      ext x
      simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
      exact ⟨fun h ↦ (lt_or_ge x (-R)).imp_right fun hx ↦ not_le.mp fun hxR ↦ h ⟨hx, hxR⟩,
        fun h ⟨h1, h2⟩ ↦ h.elim (fun hx ↦ by linarith) (fun hx ↦ by linarith)⟩
    have hinner (x' : ℝ) (hx' : x' ∈ (Icc (-R) R)ᶜ) :
        (∫⁻ y' : ℝ, (ENNReal.ofReal √((p.1 - x') ^ 2 + (p.2 - y') ^ 2))⁻¹ ^ (2 + s)) ≤
          ENNReal.ofReal ((2 + 2 / (1 + s)) * |p.1 - x'| ^ (-(1 + s))) := by
      have hne : p.1 ≠ x' := by
        intro heq
        apply hx'
        rw [← heq]
        exact ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
      have hd : 0 < |p.1 - x'| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hres := lintegral_sqrt_sq_add_sq_le hs hd p.2
      rwa [sq_abs] at hres
    have hslice_le :
        ∫⁻ x' in (Icc (-R) R)ᶜ, ∫⁻ y' in univ,
            (ENNReal.ofReal √((p.1 - x') ^ 2 + (p.2 - y') ^ 2))⁻¹ ^ (2 + s) ≤
          ENNReal.ofReal (2 + 2 / (1 + s)) *
            ∫⁻ x' in Iio (-R) ∪ Ioi R, ENNReal.ofReal (|p.1 - x'| ^ (-(1 + s))) := by
      simp only [Measure.restrict_univ]
      calc
        ∫⁻ x' in (Icc (-R) R)ᶜ, ∫⁻ y' : ℝ,
            (ENNReal.ofReal √((p.1 - x') ^ 2 + (p.2 - y') ^ 2))⁻¹ ^ (2 + s)
            ≤ ∫⁻ x' in (Icc (-R) R)ᶜ,
                ENNReal.ofReal ((2 + 2 / (1 + s)) * |p.1 - x'| ^ (-(1 + s))) :=
              setLIntegral_mono' measurableSet_Icc.compl fun x' hx' ↦ hinner x' hx'
        _ = ENNReal.ofReal (2 + 2 / (1 + s)) *
              ∫⁻ x' in Iio (-R) ∪ Ioi R, ENNReal.ofReal (|p.1 - x'| ^ (-(1 + s))) := by
              rw [hsplit]
              simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + 2 / (1 + s))]
              exact lintegral_const_mul _ (by fun_prop)
    have hdisj : Disjoint (Iio (-R)) (Ioi R) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2, hR]
    have h_ioi : ∫⁻ x' in Ioi R, ENNReal.ofReal (|p.1 - x'| ^ (-(1 + s))) ≤
        ENNReal.ofReal ((R - 1) ^ (-s) / s) := by
      have hpres := volume.measurePreserving_sub_left p.1
      have hemb := (Homeomorph.subLeft p.1).measurableEmbedding
      have hsub : Ioi R ⊆ (fun x' ↦ p.1 - x') ⁻¹' Iio (-(R - 1)) := fun x' hx' ↦ by
        simp only [mem_preimage, mem_Iio]; linarith [hp1.2, mem_Ioi.mp hx']
      have h1 : ∫⁻ x' in Ioi R, ENNReal.ofReal (|p.1 - x'| ^ (-(1 + s))) ≤
          ∫⁻ u in Iio (-(R - 1)), ENNReal.ofReal (|u| ^ (-(1 + s))) := by
        refine (lintegral_mono_set hsub).trans_eq ?_
        exact hpres.setLIntegral_comp_preimage_emb hemb
          (fun u ↦ ENNReal.ofReal (|u| ^ (-(1 + s)))) (Iio (-(R - 1)))
      refine h1.trans_eq ?_
      have hneg := (volume : Measure ℝ).measurePreserving_neg
      have hpre : (fun u : ℝ ↦ -u) ⁻¹' Iio (-(R - 1)) = Ioi (R - 1) := by ext u; simp
      rw [← hneg.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        _ (Iio (-(R - 1))), hpre]
      have hcongr : ∀ᵐ u ∂(volume.restrict (Ioi (R - 1))),
          ENNReal.ofReal (|-u| ^ (-(1 + s))) = ENNReal.ofReal (u ^ (-(1 + s))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [abs_neg, abs_of_pos (lt_trans (by linarith) hu)]
      rw [lintegral_congr_ae hcongr, lintegral_Ioi_rpow_neg_eq (by linarith) (by linarith)]
      congr 1
      rw [show 1 - (1 + s) = -s by ring, show 1 + s - 1 = s by ring]
    have h_iio : ∫⁻ x' in Iio (-R), ENNReal.ofReal (|p.1 - x'| ^ (-(1 + s))) ≤
        ENNReal.ofReal ((R - 1) ^ (-s) / s) := by
      have hpres := volume.measurePreserving_sub_left p.1
      have hemb := (Homeomorph.subLeft p.1).measurableEmbedding
      have hsub : Iio (-R) ⊆ (fun x' ↦ p.1 - x') ⁻¹' Ioi (R - 1) := fun x' hx' ↦ by
        simp only [mem_preimage, mem_Ioi]; linarith [hp1.1, mem_Iio.mp hx']
      have h1 : ∫⁻ x' in Iio (-R), ENNReal.ofReal (|p.1 - x'| ^ (-(1 + s))) ≤
          ∫⁻ u in Ioi (R - 1), ENNReal.ofReal (|u| ^ (-(1 + s))) := by
        refine (lintegral_mono_set hsub).trans_eq ?_
        exact hpres.setLIntegral_comp_preimage_emb hemb
          (fun u ↦ ENNReal.ofReal (|u| ^ (-(1 + s)))) (Ioi (R - 1))
      refine h1.trans_eq ?_
      have hcongr : ∀ᵐ u ∂(volume.restrict (Ioi (R - 1))),
          ENNReal.ofReal (|u| ^ (-(1 + s))) = ENNReal.ofReal (u ^ (-(1 + s))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [abs_of_pos (lt_trans (by linarith) hu)]
      rw [lintegral_congr_ae hcongr, lintegral_Ioi_rpow_neg_eq (by linarith) (by linarith)]
      congr 1
      rw [show 1 - (1 + s) = -s by ring, show 1 + s - 1 = s by ring]
    have hR1 : 0 < R - 1 := by linarith
    have hsum : ∫⁻ x' in Iio (-R) ∪ Ioi R, ENNReal.ofReal (|p.1 - x'| ^ (-(1 + s))) ≤
        ENNReal.ofReal (2 * ((R - 1) ^ (-s) / s)) := by
      rw [lintegral_union measurableSet_Ioi hdisj]
      calc
        (∫⁻ x' in Iio (-R), ENNReal.ofReal (|p.1 - x'| ^ (-(1 + s)))) +
            ∫⁻ x' in Ioi R, ENNReal.ofReal (|p.1 - x'| ^ (-(1 + s)))
            ≤ ENNReal.ofReal ((R - 1) ^ (-s) / s) + ENNReal.ofReal ((R - 1) ^ (-s) / s) :=
              add_le_add h_iio h_ioi
        _ = ENNReal.ofReal (2 * ((R - 1) ^ (-s) / s)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    refine hslice_le.trans ?_
    refine (show ENNReal.ofReal (2 + 2 / (1 + s)) *
        ∫⁻ x' in Iio (-R) ∪ Ioi R, ENNReal.ofReal (|p.1 - x'| ^ (-(1 + s))) ≤
      ENNReal.ofReal (2 + 2 / (1 + s)) *
        ENNReal.ofReal (2 * ((R - 1) ^ (-s) / s)) by gcongr).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hvolA : volume A' = volume ((WithLp.ofLp (p := 2)) ⁻¹' A') := by
    rw [← hA']
    exact volume_image_ofLp hAm
  calc
    ∫⁻ p in A', ∫⁻ q in (Icc (-R) R)ᶜ ×ˢ univ,
        (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s)
        ≤ ∫⁻ _ in A', ENNReal.ofReal (2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s)) :=
          setLIntegral_mono' hA'm hpt
    _ = ENNReal.ofReal (2 * (2 + 2 / (1 + s)) / s * (R - 1) ^ (-s)) *
          volume ((WithLp.ofLp (p := 2)) ⁻¹' A') := by
          rw [setLIntegral_const, hvolA]

private lemma measurable_lintegral_kernel2D_right (s : ℝ) (B : Set (ℝ × ℝ)) :
    Measurable fun p : ℝ × ℝ ↦
      ∫⁻ q in B, (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) :=
  (measurable_kernel2D s).lintegral_prod_right'

private lemma lintegral_Iio_rpow_neg_shift {p M δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    ∫⁻ y' in Iic (M - δ), ENNReal.ofReal ((M - y') ^ (-p)) =
      ENNReal.ofReal (δ ^ (1 - p) / (p - 1)) := by
  have hpres := volume.measurePreserving_sub_left M
  have hemb := (Homeomorph.subLeft M).measurableEmbedding
  have hpre : (fun y' : ℝ ↦ M - y') ⁻¹' Ici δ = Iic (M - δ) := by
    ext y'; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
  rw [← hpre, hpres.setLIntegral_comp_preimage_emb hemb (fun u ↦ ENNReal.ofReal (u ^ (-p))) (Ici δ),
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, lintegral_Ioi_rpow_neg_eq hp hδ]

private lemma lintegral_Ici_rpow_neg_shift {p M y : ℝ} (hp : 1 < p) (hy : y < M) :
    ∫⁻ y' in Ici M, ENNReal.ofReal ((y' - y) ^ (-p)) =
      ENNReal.ofReal ((M - y) ^ (1 - p) / (p - 1)) := by
  have hpres := measurePreserving_sub_right (volume : Measure ℝ) y
  have hemb := (Homeomorph.subRight y).measurableEmbedding
  have hpre : (fun y' : ℝ ↦ y' - y) ⁻¹' Ici (M - y) = Ici M := by
    ext y'; simp only [mem_preimage, mem_Ici]; constructor <;> intro h <;> linarith
  rw [← hpre, hpres.setLIntegral_comp_preimage_emb hemb (fun u ↦ ENNReal.ofReal (u ^ (-p)))
    (Ici (M - y)), Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    lintegral_Ioi_rpow_neg_eq hp (sub_pos.mpr hy)]

private lemma lintegral_Ioo_sub_rpow_neg {s M δ : ℝ} (_hs0 : 0 < s) (hs1 : s < 1) (hδ : 0 < δ) :
    ∫⁻ y in Ioo (M - δ) M, ENNReal.ofReal ((M - y) ^ (-s)) =
      ENNReal.ofReal (δ ^ (1 - s) / (1 - s)) := by
  have hpres := volume.measurePreserving_sub_left M
  have hemb := (Homeomorph.subLeft M).measurableEmbedding
  have hpre : (fun y : ℝ ↦ M - y) ⁻¹' Ioo 0 δ = Ioo (M - δ) M := by
    ext y; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;>
      exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  rw [← hpre, hpres.setLIntegral_comp_preimage_emb hemb (fun u ↦ ENNReal.ofReal (u ^ (-s)))
    (Ioo 0 δ)]
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-s)) (Ioo (0 : ℝ) δ) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mpr (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hδ.le,
      integral_rpow (Or.inl (by linarith))]
    have hpos : 0 < -s + 1 := by linarith
    rw [Real.zero_rpow hpos.ne', sub_zero]
    congr 1
    rw [show -s + 1 = 1 - s by ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Real.rpow_nonneg hu.1.le _

/-- Vertical strip-to-slab interaction bound for `S ×ˢ (M, ∞)` against `[a, b] ×ˢ (-∞, M]`. -/
theorem nonlocalInteraction_strip_slab_le {s M a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a ≤ b) {S : Set ℝ} (hSm : MeasurableSet S) :
    nonlocalInteraction s ((WithLp.ofLp (p := 2)) ⁻¹' (S ×ˢ Ioi M))
        ((WithLp.ofLp (p := 2)) ⁻¹' (Icc a b ×ˢ Iic M)) ≤
      ENNReal.ofReal ((b - a) / (s * (1 + s)) +
        (2 + 2 / (1 + s)) / (s * (1 - s)) + (b - a) / (1 + s)) * volume S := by
  let C : ℝ := b - a
  have hC : 0 ≤ C := sub_nonneg.mpr hab
  rw [nonlocalInteraction_withLp_eq]
  have hswap :
      ∫⁻ q in Icc a b ×ˢ Iic M, ∫⁻ p in S ×ˢ Ioi M,
          (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) =
        ∫⁻ p in S ×ˢ Ioi M, ∫⁻ q in Icc a b ×ˢ Iic M,
          (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
    exact lintegral_lintegral_swap ((measurable_kernel2D s).comp measurable_swap).aemeasurable
  have hsplit :
      ∫⁻ p in S ×ˢ Ioi M, ∫⁻ q in Icc a b ×ˢ Iic M,
          (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) =
        ∫⁻ x in S, ∫⁻ y in Ioi M, ∫⁻ q in Icc a b ×ˢ Iic M,
          (ENNReal.ofReal √((x - q.1) ^ 2 + (y - q.2) ^ 2))⁻¹ ^ (2 + s) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    simp_rw [← Measure.volume_eq_prod]
    exact (measurable_lintegral_kernel2D_right s (Icc a b ×ˢ Iic M)).aemeasurable
  rw [hswap, hsplit]
  have hx_bound : ∀ x ∈ S,
      ∫⁻ y in Ioi M, ∫⁻ q in Icc a b ×ˢ Iic M,
          (ENNReal.ofReal √((x - q.1) ^ 2 + (y - q.2) ^ 2))⁻¹ ^ (2 + s) ≤
        ENNReal.ofReal (C / (s * (1 + s)) + (2 + 2 / (1 + s)) / (s * (1 - s)) + C / (1 + s)) := by
    intro x _
    have hy_pres := measurePreserving_add_right (volume : Measure ℝ) M
    have hy_emb := (Homeomorph.addRight M).measurableEmbedding
    have hy_pre : (· + M) ⁻¹' Ioi M = Ioi (0 : ℝ) := by ext τ; simp
    have hy_shift :
        (∫⁻ y in Ioi M, ∫⁻ q in Icc a b ×ˢ Iic M,
          (ENNReal.ofReal √((x - q.1) ^ 2 + (y - q.2) ^ 2))⁻¹ ^ (2 + s)) =
        ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ q in Icc a b ×ˢ Iic M,
          (ENNReal.ofReal √((x - q.1) ^ 2 + (τ + M - q.2) ^ 2))⁻¹ ^ (2 + s) := by
      rw [← hy_pre]
      exact (hy_pres.setLIntegral_comp_preimage_emb hy_emb
        (fun y ↦ ∫⁻ q in Icc a b ×ˢ Iic M,
          (ENNReal.ofReal √((x - q.1) ^ 2 + (y - q.2) ^ 2))⁻¹ ^ (2 + s)) (Ioi M)).symm
    rw [hy_shift]
    have hinner (τ : ℝ) (hτ : τ ∈ Ioi (0 : ℝ)) :
        (∫⁻ q in Icc a b ×ˢ Iic M,
          (ENNReal.ofReal √((x - q.1) ^ 2 + (τ + M - q.2) ^ 2))⁻¹ ^ (2 + s)) ≤
        ∫⁻ δ in Ioi (0 : ℝ),
          if τ + δ ≤ 1 then ENNReal.ofReal ((2 + 2 / (1 + s)) * (τ + δ) ^ (-(1 + s)))
          else ENNReal.ofReal (C * (τ + δ) ^ (-(2 + s))) := by
      have hprod :
          (∫⁻ q in Icc a b ×ˢ Iic M,
            (ENNReal.ofReal √((x - q.1) ^ 2 + (τ + M - q.2) ^ 2))⁻¹ ^ (2 + s)) =
          ∫⁻ y' in Iic M, ∫⁻ x' in Icc a b,
            (ENNReal.ofReal √((x - x') ^ 2 + (τ + M - y') ^ 2))⁻¹ ^ (2 + s) := by
        have hm : Measurable fun q : ℝ × ℝ ↦
            (ENNReal.ofReal √((x - q.1) ^ 2 + (τ + M - q.2) ^ 2))⁻¹ ^ (2 + s) := by fun_prop
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact lintegral_prod_symm _ hm.aemeasurable
      rw [hprod]
      have hy'_pres := volume.measurePreserving_sub_left M
      have hy'_emb := (Homeomorph.subLeft M).measurableEmbedding
      have hy'_pre : (fun y' : ℝ ↦ M - y') ⁻¹' Ici (0 : ℝ) = Iic M := by
        ext y'; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
      have heq_y' :
          (∫⁻ y' in Iic M, ∫⁻ x' in Icc a b,
            (ENNReal.ofReal √((x - x') ^ 2 + (τ + M - y') ^ 2))⁻¹ ^ (2 + s)) =
          ∫⁻ δ in Ioi (0 : ℝ), ∫⁻ x' in Icc a b,
            (ENNReal.ofReal √((x - x') ^ 2 + (τ + δ) ^ 2))⁻¹ ^ (2 + s) := by
        simp_rw [add_sub_assoc]
        rw [← hy'_pre, hy'_pres.setLIntegral_comp_preimage_emb hy'_emb
          (fun δ ↦ ∫⁻ x' in Icc a b,
            (ENNReal.ofReal √((x - x') ^ 2 + (τ + δ) ^ 2))⁻¹ ^ (2 + s)) (Ici 0),
          Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      rw [heq_y']
      refine setLIntegral_mono' measurableSet_Ioi fun δ hδ ↦ ?_
      have hd : 0 < τ + δ := add_pos hτ hδ
      rcases le_or_gt (τ + δ) 1 with hle | hgt
      · simp only [hle, ↓reduceIte]
        calc
          ∫⁻ x' in Icc a b, (ENNReal.ofReal √((x - x') ^ 2 + (τ + δ) ^ 2))⁻¹ ^ (2 + s)
              ≤ ∫⁻ x' : ℝ, (ENNReal.ofReal √((τ + δ) ^ 2 + (x - x') ^ 2))⁻¹ ^ (2 + s) := by
                refine (lintegral_mono_set (subset_univ _)).trans_eq ?_
                rw [Measure.restrict_univ]
                refine lintegral_congr fun x' ↦ ?_
                rw [add_comm ((x - x') ^ 2)]
          _ ≤ ENNReal.ofReal ((2 + 2 / (1 + s)) * (τ + δ) ^ (-(1 + s))) :=
                lintegral_sqrt_sq_add_sq_le hs0 hd x
      · simp only [hgt.not_ge, ↓reduceIte]
        have hpt_x' (x' : ℝ) :
            (ENNReal.ofReal √((x - x') ^ 2 + (τ + δ) ^ 2))⁻¹ ^ (2 + s) ≤
              ENNReal.ofReal ((τ + δ) ^ (-(2 + s))) := by
          have hsqrt_pos : 0 < √((x - x') ^ 2 + (τ + δ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
          rw [inv_ofReal_rpow_eq_ofReal_neg hsqrt_pos]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hd ?_ (by linarith))
          exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (x - x')])
        calc
          ∫⁻ x' in Icc a b, (ENNReal.ofReal √((x - x') ^ 2 + (τ + δ) ^ 2))⁻¹ ^ (2 + s)
              ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal ((τ + δ) ^ (-(2 + s))) :=
                lintegral_mono hpt_x'
          _ = ENNReal.ofReal (C * (τ + δ) ^ (-(2 + s))) := by
                rw [setLIntegral_const, Real.volume_Icc,
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), mul_comm]
    refine (setLIntegral_mono' measurableSet_Ioi hinner).trans ?_
    refine (le_of_eq ?_).trans (lintegral_Ioi_sum_min_norm_le hs0 hs1 hC)
    exact lintegral_congr fun τ ↦ lintegral_congr fun δ ↦ by rw [add_comm τ δ]
  calc
    ∫⁻ x in S, ∫⁻ y in Ioi M, ∫⁻ q in Icc a b ×ˢ Iic M,
        (ENNReal.ofReal √((x - q.1) ^ 2 + (y - q.2) ^ 2))⁻¹ ^ (2 + s)
        ≤ ∫⁻ _ in S, ENNReal.ofReal (C / (s * (1 + s)) +
            (2 + 2 / (1 + s)) / (s * (1 - s)) + C / (1 + s)) :=
          setLIntegral_mono' hSm hx_bound
    _ = ENNReal.ofReal ((b - a) / (s * (1 + s)) +
            (2 + 2 / (1 + s)) / (s * (1 - s)) + (b - a) / (1 + s)) * volume S := by
          rw [setLIntegral_const]

/-- Top-slice horizontal interaction bound on `(0, 1) × (-∞, M)` against `S ×ˢ [M, ∞)` when
`volume S ≤ δ`. -/
theorem nonlocalInteraction_top_slice_le {s M δ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hδ0 : 0 < δ) {S : Set ℝ} (hSm : MeasurableSet S) (hS_le : volume S ≤ ENNReal.ofReal δ) :
    nonlocalInteraction s ((WithLp.ofLp (p := 2)) ⁻¹' (Ioo 0 1 ×ˢ Iio M))
        ((WithLp.ofLp (p := 2)) ⁻¹' (S ×ˢ Ici M)) ≤
      ENNReal.ofReal (((2 + 2 / (1 + s)) / (s * (1 - s)) + 1 / (s * (1 + s))) * δ ^ (1 - s)) := by
  have hsplit : Ioo (0 : ℝ) 1 ×ˢ Iio M ⊆
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (M - δ) M) ∪ (Ioo (0 : ℝ) 1 ×ˢ Iic (M - δ)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases le_or_gt y (M - δ) with hle | hgt
    · exact Or.inr ⟨hx, hle⟩
    · exact Or.inl ⟨hx, ⟨hgt, hy⟩⟩
  have hmono :
      nonlocalInteraction s ((WithLp.ofLp (p := 2)) ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Iio M))
          ((WithLp.ofLp (p := 2)) ⁻¹' (S ×ˢ Ici M)) ≤
        nonlocalInteraction s ((WithLp.ofLp (p := 2)) ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (M - δ) M))
            ((WithLp.ofLp (p := 2)) ⁻¹' (S ×ˢ Ici M)) +
          nonlocalInteraction s ((WithLp.ofLp (p := 2)) ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Iic (M - δ)))
            ((WithLp.ofLp (p := 2)) ⁻¹' (S ×ˢ Ici M)) := by
    have hpre : (WithLp.ofLp (p := 2)) ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Iio M) ⊆
        (WithLp.ofLp (p := 2)) ⁻¹'
          ((Ioo (0 : ℝ) 1 ×ˢ Ioo (M - δ) M) ∪ (Ioo (0 : ℝ) 1 ×ˢ Iic (M - δ))) :=
      preimage_mono hsplit
    refine (nonlocalInteraction_mono (E := WithLp 2 (ℝ × ℝ)) hpre Subset.rfl).trans ?_
    rw [preimage_union]
    exact nonlocalInteraction_union_left _ _ _ _
  have htop :
      nonlocalInteraction s ((WithLp.ofLp (p := 2)) ⁻¹' (Ioo 0 1 ×ˢ Ioo (M - δ) M))
          ((WithLp.ofLp (p := 2)) ⁻¹' (S ×ˢ Ici M)) ≤
        ENNReal.ofReal ((2 + 2 / (1 + s)) / (s * (1 - s)) * δ ^ (1 - s)) := by
    refine (nonlocalInteraction_mono Subset.rfl
      (preimage_mono (prod_mono_left (subset_univ S)))).trans ?_
    rw [nonlocalInteraction_withLp_eq]
    have hswap :
        ∫⁻ q in univ ×ˢ Ici M, ∫⁻ p in Ioo 0 1 ×ˢ Ioo (M - δ) M,
            (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) =
          ∫⁻ p in Ioo 0 1 ×ˢ Ioo (M - δ) M, ∫⁻ q in univ ×ˢ Ici M,
            (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
      exact lintegral_lintegral_swap ((measurable_kernel2D s).comp measurable_swap).aemeasurable
    have hprod :
        ∫⁻ p in Ioo 0 1 ×ˢ Ioo (M - δ) M, ∫⁻ q in univ ×ˢ Ici M,
            (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) =
          ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (M - δ) M, ∫⁻ y' in Ici M, ∫⁻ x' : ℝ,
            (ENNReal.ofReal √((x - x') ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      swap
      · exact (measurable_lintegral_kernel2D_right s (univ ×ˢ Ici M)).aemeasurable
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      rw [← Measure.prod_restrict, Measure.restrict_univ]
      exact lintegral_prod_symm _
        (((measurable_kernel2D s).comp (measurable_const.prodMk measurable_id)).aemeasurable)
    rw [hswap, hprod]
    have hpt (x : ℝ) (y : ℝ) (hy : y ∈ Ioo (M - δ) M) :
        (∫⁻ y' in Ici M, ∫⁻ x' : ℝ,
            (ENNReal.ofReal √((x - x') ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)) ≤
          ENNReal.ofReal ((2 + 2 / (1 + s)) / s * (M - y) ^ (-s)) := by
      have hslice (y' : ℝ) (hy' : y' ∈ Ici M) :
          (∫⁻ x' : ℝ, (ENNReal.ofReal √((x - x') ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)) ≤
            ENNReal.ofReal ((2 + 2 / (1 + s)) * (y' - y) ^ (-(1 + s))) := by
        have hd : 0 < y' - y := sub_pos.mpr (lt_of_lt_of_le hy.2 hy')
        have hres := lintegral_sqrt_sq_add_sq_le hs0 hd x
        refine le_of_eq ?_ |>.trans hres
        refine lintegral_congr fun x' ↦ ?_
        rw [add_comm ((x - x') ^ 2), ← neg_sub y' y, neg_sq]
      calc
        ∫⁻ y' in Ici M, ∫⁻ x' : ℝ, (ENNReal.ofReal √((x - x') ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)
            ≤ ∫⁻ y' in Ici M, ENNReal.ofReal ((2 + 2 / (1 + s)) * (y' - y) ^ (-(1 + s))) :=
              setLIntegral_mono' measurableSet_Ici hslice
        _ = ENNReal.ofReal (2 + 2 / (1 + s)) *
              ∫⁻ y' in Ici M, ENNReal.ofReal ((y' - y) ^ (-(1 + s))) := by
              simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + 2 / (1 + s))]
              exact lintegral_const_mul _
                (((measurable_id.sub measurable_const).pow_const _).ennreal_ofReal)
        _ = ENNReal.ofReal ((2 + 2 / (1 + s)) / s * (M - y) ^ (-s)) := by
              rw [lintegral_Ici_rpow_neg_shift (by linarith) hy.2,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [show 1 - (1 + s) = -s by ring, show (1 + s) - 1 = s by ring]
              ring
    have hx_bound (x : ℝ) :
        (∫⁻ y in Ioo (M - δ) M, ∫⁻ y' in Ici M, ∫⁻ x' : ℝ,
            (ENNReal.ofReal √((x - x') ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)) ≤
          ENNReal.ofReal ((2 + 2 / (1 + s)) / (s * (1 - s)) * δ ^ (1 - s)) := by
      calc
        ∫⁻ y in Ioo (M - δ) M, ∫⁻ y' in Ici M, ∫⁻ x' : ℝ,
            (ENNReal.ofReal √((x - x') ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)
            ≤ ∫⁻ y in Ioo (M - δ) M, ENNReal.ofReal ((2 + 2 / (1 + s)) / s * (M - y) ^ (-s)) :=
              setLIntegral_mono' measurableSet_Ioo (hpt x)
        _ = ENNReal.ofReal ((2 + 2 / (1 + s)) / s) *
              ∫⁻ y in Ioo (M - δ) M, ENNReal.ofReal ((M - y) ^ (-s)) := by
              simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 + 2 / (1 + s)) / s)]
              exact lintegral_const_mul _
                (((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal)
        _ = ENNReal.ofReal ((2 + 2 / (1 + s)) / (s * (1 - s)) * δ ^ (1 - s)) := by
              rw [lintegral_Ioo_sub_rpow_neg hs0 hs1 hδ0, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp
    calc
      ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (M - δ) M, ∫⁻ y' in Ici M, ∫⁻ x' : ℝ,
          (ENNReal.ofReal √((x - x') ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)
          ≤ ∫⁻ _ in Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((2 + 2 / (1 + s)) / (s * (1 - s)) * δ ^ (1 - s)) :=
            setLIntegral_mono' measurableSet_Ioo fun x _ ↦ hx_bound x
      _ = ENNReal.ofReal ((2 + 2 / (1 + s)) / (s * (1 - s)) * δ ^ (1 - s)) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  have hbot :
      nonlocalInteraction s ((WithLp.ofLp (p := 2)) ⁻¹' (Ioo 0 1 ×ˢ Iic (M - δ)))
          ((WithLp.ofLp (p := 2)) ⁻¹' (S ×ˢ Ici M)) ≤
        ENNReal.ofReal (1 / (s * (1 + s)) * δ ^ (1 - s)) := by
    rw [nonlocalInteraction_withLp_eq]
    have hprod :
        ∫⁻ q in S ×ˢ Ici M, ∫⁻ p in Ioo 0 1 ×ˢ Iic (M - δ),
            (ENNReal.ofReal √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))⁻¹ ^ (2 + s) =
          ∫⁻ x' in S, ∫⁻ y' in Ici M, ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Iic (M - δ),
            (ENNReal.ofReal √((x - x') ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      swap
      · exact (measurable_kernel2D s).lintegral_prod_left'.aemeasurable
      refine lintegral_congr fun x' ↦ lintegral_congr fun y' ↦ ?_
      rw [← Measure.prod_restrict, lintegral_prod]
      exact ((measurable_kernel2D s).comp (measurable_id.prodMk measurable_const)).aemeasurable
    rw [hprod]
    have hpt (x' : ℝ) (y' : ℝ) (hy' : y' ∈ Ici M) (x : ℝ) (y : ℝ) (hy : y ∈ Iic (M - δ)) :
        (ENNReal.ofReal √((x - x') ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s) ≤
          ENNReal.ofReal ((y' - y) ^ (-(2 + s))) := by
      have hdy : 0 < y' - y := by linarith [mem_Ici.mp hy', mem_Iic.mp hy]
      have hsqrt_pos : 0 < √((x - x') ^ 2 + (y - y') ^ 2) :=
        Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_ne_zero (sub_ne_zero.mpr (by linarith))))
      rw [inv_ofReal_rpow_eq_ofReal_neg hsqrt_pos]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hdy ?_ (by linarith))
      refine Real.le_sqrt_of_sq_le ?_
      rw [← neg_sub y y', neg_sq]
      linarith [sq_nonneg (x - x')]
    have hswap_y :
        (∫⁻ x' in S, ∫⁻ y' in Ici M, ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Iic (M - δ),
            (ENNReal.ofReal √((x - x') ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)) ≤
          ∫⁻ x' in S, ∫⁻ y' in Ici M, ∫⁻ _ in Ioo (0 : ℝ) 1, ∫⁻ y in Iic (M - δ),
            ENNReal.ofReal ((y' - y) ^ (-(2 + s))) := by
      refine setLIntegral_mono' hSm fun x' _ ↦ setLIntegral_mono' measurableSet_Ici fun y' hy' ↦ ?_
      exact setLIntegral_mono' measurableSet_Ioo fun x _ ↦
        setLIntegral_mono' measurableSet_Iic fun y hy ↦ hpt x' y' hy' x y hy
    refine hswap_y.trans ?_
    have hconst (y' : ℝ) :
        (∫⁻ _ in Ioo (0 : ℝ) 1, ∫⁻ y in Iic (M - δ), ENNReal.ofReal ((y' - y) ^ (-(2 + s)))) =
          ∫⁻ y in Iic (M - δ), ENNReal.ofReal ((y' - y) ^ (-(2 + s))) := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    have hy'y_eq :
        (∫⁻ y' in Ici M, ∫⁻ _ in Ioo (0 : ℝ) 1,
            ∫⁻ y in Iic (M - δ), ENNReal.ofReal ((y' - y) ^ (-(2 + s)))) =
          ∫⁻ y in Iic (M - δ), ∫⁻ y' in Ici M,
            ENNReal.ofReal ((y' - y) ^ (-(2 + s))) := by
      simp_rw [hconst]
      exact lintegral_lintegral_swap
        (((measurable_fst.sub measurable_snd).pow_const _).ennreal_ofReal).aemeasurable
    simp_rw [hy'y_eq]
    have hy_bound (y : ℝ) (hy : y ∈ Iic (M - δ)) :
        (∫⁻ y' in Ici M, ENNReal.ofReal ((y' - y) ^ (-(2 + s)))) ≤
          ENNReal.ofReal ((M - y) ^ (-(1 + s)) / (1 + s)) := by
      have hylt : y < M := by linarith [mem_Iic.mp hy]
      rw [lintegral_Ici_rpow_neg_shift (by linarith) hylt]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      rw [show 1 - (2 + s) = -(1 + s) by ring, show (2 + s) - 1 = 1 + s by ring]
    have houter :
        (∫⁻ y in Iic (M - δ), ∫⁻ y' in Ici M, ENNReal.ofReal ((y' - y) ^ (-(2 + s)))) ≤
          ENNReal.ofReal (δ ^ (-s) / (s * (1 + s))) := by
      calc
        ∫⁻ y in Iic (M - δ), ∫⁻ y' in Ici M, ENNReal.ofReal ((y' - y) ^ (-(2 + s)))
            ≤ ∫⁻ y in Iic (M - δ), ENNReal.ofReal ((M - y) ^ (-(1 + s)) / (1 + s)) :=
              setLIntegral_mono' measurableSet_Iic hy_bound
        _ = ENNReal.ofReal (1 / (1 + s)) *
              ∫⁻ y in Iic (M - δ), ENNReal.ofReal ((M - y) ^ (-(1 + s))) := by
              have heq (y : ℝ) : ENNReal.ofReal ((M - y) ^ (-(1 + s)) / (1 + s)) =
                  ENNReal.ofReal (1 / (1 + s)) * ENNReal.ofReal ((M - y) ^ (-(1 + s))) := by
                rw [← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, one_div, mul_comm]
              simp_rw [heq]
              exact lintegral_const_mul _ (by fun_prop)
        _ = ENNReal.ofReal (δ ^ (-s) / (s * (1 + s))) := by
              rw [lintegral_Iio_rpow_neg_shift (by linarith) hδ0,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [show 1 - (1 + s) = -s by ring, show (1 + s) - 1 = s by ring]
              field_simp
    calc
      ∫⁻ _ in S, ∫⁻ y in Iic (M - δ), ∫⁻ y' in Ici M, ENNReal.ofReal ((y' - y) ^ (-(2 + s)))
          ≤ ∫⁻ _ in S, ENNReal.ofReal (δ ^ (-s) / (s * (1 + s))) :=
            setLIntegral_mono' hSm fun _ _ ↦ houter
      _ = ENNReal.ofReal (δ ^ (-s) / (s * (1 + s))) * volume S := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (δ ^ (-s) / (s * (1 + s))) * ENNReal.ofReal δ := by
            gcongr
      _ = ENNReal.ofReal (1 / (s * (1 + s)) * δ ^ (1 - s)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hδ0, Real.rpow_one]
            ring
  calc
    nonlocalInteraction s ((WithLp.ofLp (p := 2)) ⁻¹' (Ioo 0 1 ×ˢ Iio M))
        ((WithLp.ofLp (p := 2)) ⁻¹' (S ×ˢ Ici M))
        ≤ ENNReal.ofReal ((2 + 2 / (1 + s)) / (s * (1 - s)) * δ ^ (1 - s)) +
            ENNReal.ofReal (1 / (s * (1 + s)) * δ ^ (1 - s)) := hmono.trans (add_le_add htop hbot)
    _ = ENNReal.ofReal (((2 + 2 / (1 + s)) / (s * (1 - s)) + 1 / (s * (1 + s))) * δ ^ (1 - s)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

end TwoDimKernelBounds

end MeasureTheory

end

