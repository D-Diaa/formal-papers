module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Geometry.Manifold.RegularValue.Level
public import TauCeti.Geometry.Manifold.Sard.Basic

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Parametric Sard Transversality on Finite-Dimensional Real Spaces

This module establishes parametric Sard transversality for smooth families `φ : E → F → G`
defined on an open product `V ×ˢ U` of finite-dimensional real normed spaces: if `0 : G` is a
regular value of the joint map `Function.uncurry φ` on `V ×ˢ U`, then the set of parameters
`a ∈ V` for which `0` fails to be a regular value of the slice `φ a` on `U` is a null set in the
sense of Sard (`TauCeti.IsNullSet`) and has zero Lebesgue/Haar measure in `V`, so regular
parameters are dense and almost everywhere present in `V`.

## Main declarations

- `ContMDiff.isNullSet_not_isRegularValue_param`: the set of parameters `a ∈ V` for which `0` is
  not a regular value of `φ a` on `U` is a null set (`TauCeti.IsNullSet`).
- `ContMDiff.dense_isRegularValue_param`: parameters `a ∈ V` for which `0` is a regular value of
  `φ a` on `U` are dense in `V`.
- `MeasureTheory.ae_isRegularValue_param`: for `volume`-almost every `a ∈ V`, `0` is a regular
  value of `φ a` on `U`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace ContMDiff

section ParametricSard

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private lemma contMDiffAt_uncurry_opens
    {V : Set E} (hV : IsOpen V) {U : Set F} (hU : IsOpen U) {φ : E → F → G}
    (hφ : ContDiffOn ℝ ⊤ (Function.uncurry φ) (V ×ˢ U))
    (p : (⟨V ×ˢ U, hV.prod hU⟩ : TopologicalSpace.Opens (E × F))) :
    ContMDiffAt 𝓘(ℝ, E × F) 𝓘(ℝ, G) ⊤
      (fun q : (⟨V ×ˢ U, hV.prod hU⟩ : TopologicalSpace.Opens (E × F)) ↦
        Function.uncurry φ q.1) p :=
  (hφ.contMDiffOn.contMDiffAt ((hV.prod hU).mem_nhds p.2)).comp p (contMDiff_subtype_val p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private lemma isRegularValue_uncurry_opens
    {V : Set E} (hV : IsOpen V) {U : Set F} (hU : IsOpen U) {φ : E → F → G}
    (hreg : ∀ a ∈ V, ∀ u ∈ U, φ a u = 0 →
      Function.Surjective (fderiv ℝ (Function.uncurry φ) (a, u))) :
    TauCeti.IsRegularValue 𝓘(ℝ, E × F) 𝓘(ℝ, G)
      (fun p : (⟨V ×ˢ U, hV.prod hU⟩ : TopologicalSpace.Opens (E × F)) ↦
        Function.uncurry φ p.1) 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro p hp
  rw [TauCeti.isRegularPoint_iff]
  intro g
  obtain ⟨v, hv⟩ := hreg p.1.1 p.2.1 p.1.2 p.2.2 hp g
  refine ⟨v, ?_⟩
  exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply
    (I := 𝓘(ℝ, G)) (J := 𝓘(ℝ, E × F)) (f := Function.uncurry φ) v).trans
    (by rw [mfderiv_eq_fderiv]; exact hv)

private lemma not_isRegularPoint_fst_of_not_surjective_slice
    {V : Set E} (hV : IsOpen V) {U : Set F} (hU : IsOpen U) {φ : E → F → G}
    (hφ : ContDiffOn ℝ ⊤ (Function.uncurry φ) (V ×ˢ U))
    (hreg : ∀ a ∈ V, ∀ u ∈ U, φ a u = 0 →
      Function.Surjective (fderiv ℝ (Function.uncurry φ) (a, u)))
    {a : E} (haV : a ∈ V) {u : F} (huU : u ∈ U) (hφau : φ a u = 0)
    (hnsurj : ¬ Function.Surjective (fderiv ℝ (φ a) u)) :
    let M : TopologicalSpace.Opens (E × F) := ⟨V ×ˢ U, hV.prod hU⟩
    let fM : M → G := fun p ↦ Function.uncurry φ p.1
    let d := Module.finrank ℝ (E × F) - Module.finrank ℝ G
    let := TauCeti.regularLevelChartedSpace (n := d)
      (fun x _ ↦ (contMDiffAt_uncurry_opens hV hU hφ x).of_le le_top)
      (isRegularValue_uncurry_opens hV hU hreg) rfl
    ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E)
      (fun w : {p : M // fM p = 0} ↦ w.1.1.1) ⟨⟨(a, u), ⟨haV, huU⟩⟩, hφau⟩ := by
  intro M fM d
  have hfM : ∀ x : M, ContMDiffAt 𝓘(ℝ, E × F) 𝓘(ℝ, G) ⊤ fM x :=
    contMDiffAt_uncurry_opens hV hU hφ
  have hregM : TauCeti.IsRegularValue 𝓘(ℝ, E × F) 𝓘(ℝ, G) fM 0 :=
    isRegularValue_uncurry_opens hV hU hreg
  let := TauCeti.regularLevelChartedSpace (n := d)
    (fun x _ ↦ (hfM x).of_le le_top) hregM rfl
  have : IsManifold 𝓘(ℝ, Fin d → ℝ) ⊤ {p : M // fM p = 0} :=
    TauCeti.isManifold_regularLevel le_top (fun x _ ↦ hfM x) hregM rfl
  have : IsManifold 𝓘(ℝ, Fin d → ℝ) 1 {p : M // fM p = 0} :=
    IsManifold.of_le le_top
  let z : {p : M // fM p = 0} := ⟨⟨(a, u), ⟨haV, huU⟩⟩, hφau⟩
  intro _ hz
  apply hnsurj
  intro g
  obtain ⟨⟨δa, δu⟩, hδ⟩ := hreg a haV u huU hφau g
  rw [TauCeti.isRegularPoint_iff] at hz
  obtain ⟨w, hw⟩ := hz δa
  set v : TangentSpace 𝓘(ℝ, E × F) z.1 :=
    mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E × F)
      (Subtype.val : {p : M // fM p = 0} → M) z w
  have hsub_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E × F)
      (Subtype.val : {p : M // fM p = 0} → M) z :=
    ((TauCeti.isSmoothEmbedding_coe_regularLevel le_top
      (fun x _ ↦ hfM x) hregM rfl).contMDiff z).mdifferentiableAt WithTop.top_ne_zero
  have hfst_md : MDifferentiableAt 𝓘(ℝ, E × F) 𝓘(ℝ, E)
      (fun p : M ↦ p.1.1) z.1 :=
    (((ContinuousLinearMap.fst ℝ E F).contMDiff z.1.1).comp z.1
      (contMDiff_subtype_val z.1)).mdifferentiableAt WithTop.top_ne_zero
  have hv1 : v.1 = δa := by
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℝ)) (I' := 𝓘(ℝ, E × F))
      (I'' := 𝓘(ℝ, E)) z hfst_md hsub_md
    have h1 := DFunLike.congr_fun hcomp w
    have h2 : mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, E) (fun p : M ↦ p.1.1) z.1 v = v.1 := by
      change mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, E)
        ((ContinuousLinearMap.fst ℝ E F) ∘ (Subtype.val : M → E × F)) z.1 v = v.1
      rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply (J := 𝓘(ℝ, E × F)) v,
        mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
    exact (h2.symm.trans h1.symm).trans hw
  have hv_ker : v ∈ (mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, G) fM z.1).ker := by
    rw [← TauCeti.range_mfderiv_coe_regularLevel
      (fun x _ ↦ (hfM x).of_le le_top) hregM rfl z]
    exact ⟨w, rfl⟩
  let vEF : E × F := v
  have hvEF1 : vEF.1 = δa := hv1
  have hv_fderiv : fderiv ℝ (Function.uncurry φ) (a, u) vEF = 0 := by
    have h0 : mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, G) fM z.1 v = 0 := hv_ker
    change mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, G)
      ((Function.uncurry φ) ∘ (Subtype.val : M → E × F)) z.1 v = 0 at h0
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply (J := 𝓘(ℝ, E × F)) v,
      mfderiv_eq_fderiv] at h0
    exact h0
  refine ⟨δu - vEF.2, ?_⟩
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (a, u) :=
    (hφ.differentiableOn WithTop.top_ne_zero).differentiableAt
      ((hV.prod hU).mem_nhds ⟨haV, huU⟩)
  have hmk_has : HasFDerivAt (fun y : F ↦ (a, y))
      ((0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)) u :=
    (hasFDerivAt_const a u).prodMk (hasFDerivAt_id u)
  have hslice_eq : φ a = (Function.uncurry φ) ∘ (fun y : F ↦ (a, y)) := rfl
  rw [hslice_eq, fderiv_comp u hφ_diff hmk_has.differentiableAt, hmk_has.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply]
  have hsub_vec : ((0 : E), δu - vEF.2) = (δa, δu) - vEF :=
    Prod.ext (by simp [hvEF1]) rfl
  rw [hsub_vec, map_sub, hδ, hv_fderiv, sub_zero]

/-- **Parametric Sard transversality (null critical parameter set).** Let `φ : E → F → G` be a
smooth family on an open product `V ×ˢ U` of finite-dimensional real normed spaces. If `0 : G` is a
regular value of the joint map `Function.uncurry φ` on `V ×ˢ U`, then the set of parameters `a ∈ V`
for which `0` is not a regular value of the slice `φ a` on `U` is a null set in `E`. -/
theorem isNullSet_not_isRegularValue_param
    [MeasurableSpace E] [BorelSpace E]
    {V : Set E} (hV : IsOpen V) {U : Set F} (hU : IsOpen U) {φ : E → F → G}
    (hφ : ContDiffOn ℝ ⊤ (Function.uncurry φ) (V ×ˢ U))
    (hreg : ∀ a ∈ V, ∀ u ∈ U, φ a u = 0 →
      Function.Surjective (fderiv ℝ (Function.uncurry φ) (a, u))) :
    TauCeti.IsNullSet 𝓘(ℝ, E)
      {a ∈ V | ¬ ∀ u ∈ U, φ a u = 0 → Function.Surjective (fderiv ℝ (φ a) u)} := by
  let M : TopologicalSpace.Opens (E × F) := ⟨V ×ˢ U, hV.prod hU⟩
  let fM : M → G := fun p ↦ Function.uncurry φ p.1
  have hfM : ∀ x : M, ContMDiffAt 𝓘(ℝ, E × F) 𝓘(ℝ, G) ⊤ fM x :=
    contMDiffAt_uncurry_opens hV hU hφ
  have hregM : TauCeti.IsRegularValue 𝓘(ℝ, E × F) 𝓘(ℝ, G) fM 0 :=
    isRegularValue_uncurry_opens hV hU hreg
  let d := Module.finrank ℝ (E × F) - Module.finrank ℝ G
  let := TauCeti.regularLevelChartedSpace (n := d) (fun x _ ↦ (hfM x).of_le le_top) hregM rfl
  have : IsManifold 𝓘(ℝ, Fin d → ℝ) ⊤ {p : M // fM p = 0} :=
    TauCeti.isManifold_regularLevel le_top (fun x _ ↦ hfM x) hregM rfl
  let π : {p : M // fM p = 0} → E := fun z ↦ z.1.1.1
  have hπ : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ⊤ π := fun z ↦
    ((ContinuousLinearMap.fst ℝ E F).contMDiff z.1.1).comp z
      ((contMDiff_subtype_val z.1).comp z
        ((TauCeti.isSmoothEmbedding_coe_regularLevel le_top
          (fun x _ ↦ hfM x) hregM rfl).contMDiff z))
  have hsard : TauCeti.IsNullSet 𝓘(ℝ, E)
      (π '' {z : {p : M // fM p = 0} |
        ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) π z}) :=
    hπ.isNullSet_image_criticalPoints le_top
  refine hsard.mono ?_
  rintro a ⟨haV, hnot⟩
  push Not at hnot
  obtain ⟨u, huU, hφau, hnsurj⟩ := hnot
  refine ⟨⟨⟨(a, u), ⟨haV, huU⟩⟩, hφau⟩, ?_, rfl⟩
  exact not_isRegularPoint_fst_of_not_surjective_slice hV hU hφ hreg haV huU hφau hnsurj

/-- **Parametric Sard transversality (density of regular parameters).** Under the hypotheses of
`ContMDiff.isNullSet_not_isRegularValue_param`, the parameters `a ∈ V` for which `0` is a regular
value of `φ a` on `U` are dense in `V`. -/
theorem dense_isRegularValue_param
    {V : Set E} (hV : IsOpen V) {U : Set F} (hU : IsOpen U) {φ : E → F → G}
    (hφ : ContDiffOn ℝ ⊤ (Function.uncurry φ) (V ×ˢ U))
    (hreg : ∀ a ∈ V, ∀ u ∈ U, φ a u = 0 →
      Function.Surjective (fderiv ℝ (Function.uncurry φ) (a, u))) :
    V ⊆ closure {a ∈ V | ∀ u ∈ U, φ a u = 0 → Function.Surjective (fderiv ℝ (φ a) u)} := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hnull := isNullSet_not_isRegularValue_param hV hU hφ hreg
  have hdense : Dense {a ∈ V | ¬ ∀ u ∈ U, φ a u = 0 → Function.Surjective (fderiv ℝ (φ a) u)}ᶜ :=
    hnull.dense_compl
  have heq : {a ∈ V | ∀ u ∈ U, φ a u = 0 → Function.Surjective (fderiv ℝ (φ a) u)} =
      V ∩ {a ∈ V | ¬ ∀ u ∈ U, φ a u = 0 → Function.Surjective (fderiv ℝ (φ a) u)}ᶜ := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    tauto
  rw [heq]
  exact hdense.open_subset_closure_inter hV

end ParametricSard

end ContMDiff

namespace MeasureTheory

/-- **Parametric Sard transversality (almost everywhere regular parameters).** For a smooth family
`φ : E → F → G` on an open product `V ×ˢ U` of finite-dimensional real normed spaces, if `0 : G`
is a regular value of `Function.uncurry φ` on `V ×ˢ U`, then for `volume`-almost every `a ∈ V`,
`0` is a regular value of the slice `φ a` on `U`. -/
theorem ae_isRegularValue_param
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {V : Set E} (hV : IsOpen V) {U : Set F} (hU : IsOpen U) {φ : E → F → G}
    (hφ : ContDiffOn ℝ ⊤ (Function.uncurry φ) (V ×ˢ U))
    (hreg : ∀ a ∈ V, ∀ u ∈ U, φ a u = 0 →
      Function.Surjective (fderiv ℝ (Function.uncurry φ) (a, u))) :
    ∀ᵐ a ∂volume.restrict V,
      ∀ u ∈ U, φ a u = 0 → Function.Surjective (fderiv ℝ (φ a) u) := by
  have hnull := ContMDiff.isNullSet_not_isRegularValue_param hV hU hφ hreg
  rw [ae_restrict_iff' hV.measurableSet]
  have hvol :
      volume {a ∈ V | ¬ ∀ u ∈ U, φ a u = 0 → Function.Surjective (fderiv ℝ (φ a) u)} = 0 := by
    have h0 := hnull.chartwise (0 : E) (volume : Measure E)
    simpa using h0
  rw [ae_iff]
  refine measure_mono_null (fun a ha ↦ ?_) hvol
  simp only [mem_ofPred_eq, Classical.not_imp] at ha
  exact ⟨ha.1, ha.2⟩

end MeasureTheory
