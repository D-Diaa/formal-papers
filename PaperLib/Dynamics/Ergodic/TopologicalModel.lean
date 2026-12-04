module

public import PaperLib.Dynamics.Ergodic.MixingCriterion
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity

import Mathlib.Topology.MetricSpace.Basic

/-!
# Full-Measure Isomorphism, Semi-Simplicity, Uniformity, and Topological Models

This module develops full-measure subset isomorphism for measure-preserving transformations,
semi-simple and uniform topological dynamical systems, and topological models (uniquely ergodic,
strictly ergodic, uniform, and strictly uniform) on canonical `Mathlib` and `PaperLib` carriers:

1. **Full-measure subset isomorphism**: `MeasureTheory.IsFullMeasureIsomorphic` characterizes two
   transformations `(X, μ, T)` and `(Y, ν, S)` admitting full-measure forward-invariant measurable
   subsets `X₀ ⊆ X` and `Y₀ ⊆ Y` together with a measure-preserving measurable equivalence
   `e : X₀ ≃ᵐ Y₀` intertwining the restricted maps; proved to be an equivalence relation (`refl`,
   `symm`, `trans`) bridging to `MeasureTheory.IsMeasurablyIsomorphic` and preserving ergodicity,
   weak mixing, strong mixing, and measure preservation.
2. **Semi-simplicity and uniform Birkhoff convergence**: `Dynamics.IsSemiSimple` (every point
   belongs to a minimal closed forward-invariant subset), `MeasureTheory.IsUniform` (uniform
   convergence of Birkhoff averages for every `f ∈ C(X, ℝ)`), and `MeasureTheory.IsStrictlyUniform`
   (uniform and semi-simple), together with Furstenberg–Oxtoby implications from unique and strict
   ergodicity.
3. **Topological, uniquely ergodic, strictly ergodic, uniform, and strictly uniform models**:
   `MeasureTheory.IsTopologicalModel`, `MeasureTheory.IsUniquelyErgodicModel`,
   `MeasureTheory.IsStrictlyErgodicModel`, `MeasureTheory.IsUniformModel`, and
   `MeasureTheory.IsStrictlyUniformModel`, their stability under `IsFullMeasureIsomorphic`, model
   hierarchy implications, and necessary measure-preservation and ergodicity conditions.

## Main declarations

* `MeasureTheory.IsFullMeasureIsomorphic`, `MeasureTheory.IsFullMeasureIsomorphic.refl`,
  `MeasureTheory.IsFullMeasureIsomorphic.symm`, `MeasureTheory.IsFullMeasureIsomorphic.trans`,
  `MeasureTheory.IsFullMeasureIsomorphic.isMeasurablyIsomorphic`,
  `MeasureTheory.IsFullMeasureIsomorphic.ergodic_iff`: full-measure subset isomorphism equivalence
  relation and spectral/ergodic invariance.
* `Dynamics.IsSemiSimple`, `MeasureTheory.IsUniform`, `MeasureTheory.IsStrictlyUniform`,
  `MeasureTheory.IsUniquelyErgodic.isUniform`, `MeasureTheory.IsStrictlyErgodic.isStrictlyUniform`:
  semi-simplicity, uniform Birkhoff convergence, and Furstenberg–Oxtoby bridges.
* `MeasureTheory.IsTopologicalModel`, `MeasureTheory.IsUniquelyErgodicModel`,
  `MeasureTheory.IsStrictlyErgodicModel`, `MeasureTheory.IsUniformModel`,
  `MeasureTheory.IsStrictlyUniformModel`,
  `MeasureTheory.IsStrictlyErgodicModel.isStrictlyUniformModel`,
  `MeasureTheory.IsTopologicalModel.ergodic_of_isUniquelyErgodicModel`: topological model hierarchy
  and obstructions.
-/

@[expose] public section

open Filter Set Function
open scoped Topology ENNReal

namespace Dynamics

section SemiSimple

variable {X : Type*} [TopologicalSpace X]

/-- A transformation `T : X → X` on a topological space `X` is semi-simple if every point `x : X`
belongs to some minimal closed forward-invariant subset `M ⊆ X` (`Dynamics.IsMinimalSubset T M`). -/
def IsSemiSimple (T : X → X) : Prop :=
  ∀ x : X, ∃ M : Set X, IsMinimalSubset T M ∧ x ∈ M

/-- Definitional unfolding of `Dynamics.IsSemiSimple`. -/
lemma isSemiSimple_def (T : X → X) :
    IsSemiSimple T = ∀ x : X, ∃ M : Set X, IsMinimalSubset T M ∧ x ∈ M :=
  rfl

/-- Logical characterization of `Dynamics.IsSemiSimple`. -/
@[simp, grind =]
lemma isSemiSimple_iff {T : X → X} :
    IsSemiSimple T ↔ ∀ x : X, ∃ M : Set X, IsMinimalSubset T M ∧ x ∈ M :=
  Iff.rfl

/-- If the ambient space `Set.univ` is a minimal subset for `T`, then `T` is semi-simple. -/
theorem IsMinimalSubset.isSemiSimple_of_univ {T : X → X}
    (h : IsMinimalSubset T (Set.univ : Set X)) : IsSemiSimple T := fun x ↦
  ⟨Set.univ, h, mem_univ x⟩

/-- On a `T1Space`, the identity transformation `id : X → X` is semi-simple, with every point `x`
lying in the minimal singleton `{x}`. -/
theorem isSemiSimple_id [T1Space X] : IsSemiSimple (id : X → X) := fun x ↦ by
  refine ⟨{x}, ?_, mem_singleton x⟩
  rw [isMinimalSubset_iff]
  refine ⟨singleton_nonempty x, isClosed_singleton, mapsTo_id _, fun K hK hKne _ _ ↦ ?_⟩
  rcases hKne with ⟨y, hy⟩
  have hyx : y = x := mem_singleton_iff.mp (hK hy)
  exact Subset.antisymm hK (singleton_subset_iff.mpr (hyx ▸ hy))

end SemiSimple

end Dynamics

namespace MeasureTheory

/-! ### Full-measure subset isomorphism -/

section FullMeasureIsomorphism

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Two transformations `(X, μ, T)` and `(Y, ν, S)` are full-measure isomorphic if there exist
measurable forward-invariant full-measure subsets `X₀ ⊆ X` and `Y₀ ⊆ Y` (`μ X₀ᶜ = 0`, `ν Y₀ᶜ = 0`)
and a measure-preserving measurable equivalence `e : X₀ ≃ᵐ Y₀` with respect to the subtype pullback
measures intertwining `T|_{X₀}` and `S|_{Y₀}`. -/
def IsFullMeasureIsomorphic (T : X → X) (μ : Measure X) (S : Y → Y) (ν : Measure Y) : Prop :=
  ∃ (X₀ : Set X) (Y₀ : Set Y),
    MeasurableSet X₀ ∧ MeasurableSet Y₀ ∧ μ X₀ᶜ = 0 ∧ ν Y₀ᶜ = 0 ∧
      ∃ (hTX₀ : MapsTo T X₀ X₀) (hSY₀ : MapsTo S Y₀ Y₀) (e : X₀ ≃ᵐ Y₀),
        MeasurePreserving e (Measure.comap Subtype.val μ) (Measure.comap Subtype.val ν) ∧
          ∀ x : X₀, e (hTX₀.restrict T X₀ X₀ x) = hSY₀.restrict S Y₀ Y₀ (e x)

/-- Definitional unfolding of `MeasureTheory.IsFullMeasureIsomorphic`. -/
lemma isFullMeasureIsomorphic_def (T : X → X) (μ : Measure X) (S : Y → Y) (ν : Measure Y) :
    IsFullMeasureIsomorphic T μ S ν =
      ∃ (X₀ : Set X) (Y₀ : Set Y),
        MeasurableSet X₀ ∧ MeasurableSet Y₀ ∧ μ X₀ᶜ = 0 ∧ ν Y₀ᶜ = 0 ∧
          ∃ (hTX₀ : MapsTo T X₀ X₀) (hSY₀ : MapsTo S Y₀ Y₀) (e : X₀ ≃ᵐ Y₀),
            MeasurePreserving e (Measure.comap Subtype.val μ) (Measure.comap Subtype.val ν) ∧
              ∀ x : X₀, e (hTX₀.restrict T X₀ X₀ x) = hSY₀.restrict S Y₀ Y₀ (e x) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsFullMeasureIsomorphic`. -/
@[simp, grind =]
lemma isFullMeasureIsomorphic_iff {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y} :
    IsFullMeasureIsomorphic T μ S ν ↔
      ∃ (X₀ : Set X) (Y₀ : Set Y),
        MeasurableSet X₀ ∧ MeasurableSet Y₀ ∧ μ X₀ᶜ = 0 ∧ ν Y₀ᶜ = 0 ∧
          ∃ (hTX₀ : MapsTo T X₀ X₀) (hSY₀ : MapsTo S Y₀ Y₀) (e : X₀ ≃ᵐ Y₀),
            MeasurePreserving e (Measure.comap Subtype.val μ) (Measure.comap Subtype.val ν) ∧
              ∀ x : X₀, e (hTX₀.restrict T X₀ X₀ x) = hSY₀.restrict S Y₀ Y₀ (e x) :=
  Iff.rfl

private lemma measurableEmbedding_of_comp {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β} {g : β → γ} (hg : MeasurableEmbedding g) (hgf : MeasurableEmbedding (g ∘ f)) :
    MeasurableEmbedding f :=
  ⟨hgf.injective.of_comp, hg.measurable_comp_iff.mp hgf.measurable,
    fun _ hs ↦ hg.measurableSet_image.mp (by rw [← image_comp]; exact hgf.measurableSet_image' hs)⟩

private lemma measurePreserving_comap_of_comp {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β} {g : β → γ} {μ : Measure α} {ρ : Measure γ}
    (hf : Measurable f) (hg : MeasurableEmbedding g) (h : MeasurePreserving (g ∘ f) μ ρ) :
    MeasurePreserving f μ (Measure.comap g ρ) :=
  ⟨hf, by rw [← hg.comap_map (μ.map f), Measure.map_map hg.measurable hf, h.map_eq]⟩

private lemma measurePreserving_subtype_coe_of_compl_eq_zero (μ : Measure X)
    {s : Set X} (hs : MeasurableSet s) (hμ : μ sᶜ = 0) :
    MeasurePreserving (Subtype.val : s → X) (Measure.comap Subtype.val μ) μ :=
  ⟨measurable_subtype_coe, by
    rw [map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)]⟩

/-- Every everywhere-defined measure-preserving measurable equivalence intertwining `T` and `S`
induces a full-measure isomorphism `IsFullMeasureIsomorphic T μ S ν`. -/
theorem IsFullMeasureIsomorphic.of_measurableEquiv {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    (hconj : Semiconj e T S) :
    IsFullMeasureIsomorphic T μ S ν := by
  refine ⟨univ, univ, .univ, .univ, by simp, by simp, mapsTo_univ T univ, mapsTo_univ S univ, ?_⟩
  let euX : (univ : Set X) ≃ᵐ X := MeasurableEquiv.Set.univ X
  let euY : (univ : Set Y) ≃ᵐ Y := MeasurableEquiv.Set.univ Y
  refine ⟨(euX.trans e).trans euY.symm, ?_, fun x ↦ Subtype.ext (hconj x.1)⟩
  exact ((measurePreserving_subtype_coe_of_compl_eq_zero ν .univ (by simp)).symm euY).comp
    (he.comp (measurePreserving_subtype_coe_of_compl_eq_zero μ .univ (by simp)))

/-- `IsFullMeasureIsomorphic` is reflexive. -/
theorem IsFullMeasureIsomorphic.refl (T : X → X) (μ : Measure X) :
    IsFullMeasureIsomorphic T μ T μ :=
  of_measurableEquiv (MeasurableEquiv.refl X) (MeasurePreserving.id μ) fun _ ↦ rfl

/-- `IsFullMeasureIsomorphic` is symmetric. -/
theorem IsFullMeasureIsomorphic.symm {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    (h : IsFullMeasureIsomorphic T μ S ν) :
    IsFullMeasureIsomorphic S ν T μ := by
  rcases h with ⟨X₀, Y₀, hX₀, hY₀, hμ, hν, hTX₀, hSY₀, e, he, hconj⟩
  refine ⟨Y₀, X₀, hY₀, hX₀, hν, hμ, hSY₀, hTX₀, e.symm, he.symm e, fun y ↦ ?_⟩
  have h1 := hconj (e.symm y)
  rw [e.apply_symm_apply] at h1
  simpa only [e.symm_apply_apply] using congrArg e.symm h1.symm

private structure SubtypeEmbeddingIso (T : X → X) (μ : Measure X) (S : Y → Y) (ν : Measure Y) where
  domain : Set X
  measurableSet_domain : MeasurableSet domain
  measure_compl_domain : μ domainᶜ = 0
  mapsTo_domain : MapsTo T domain domain
  toFun : domain → Y
  measurableEmbedding : MeasurableEmbedding toFun
  measure_compl_range : ν (range toFun)ᶜ = 0
  measurePreserving : MeasurePreserving toFun (Measure.comap Subtype.val μ) ν
  conj (x : domain) : toFun (mapsTo_domain.restrict T domain domain x) = S (toFun x)

private noncomputable def subtypeEmbeddingIsoOfEquiv {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} {X₀ : Set X} {Y₀ : Set Y}
    (hX₀ : MeasurableSet X₀) (hY₀ : MeasurableSet Y₀)
    (hμ : μ X₀ᶜ = 0) (hν : ν Y₀ᶜ = 0) (hTX₀ : MapsTo T X₀ X₀) (hSY₀ : MapsTo S Y₀ Y₀)
    (e : X₀ ≃ᵐ Y₀)
    (he : MeasurePreserving e (Measure.comap Subtype.val μ) (Measure.comap Subtype.val ν))
    (hconj : ∀ x : X₀, e (hTX₀.restrict T X₀ X₀ x) = hSY₀.restrict S Y₀ Y₀ (e x)) :
    SubtypeEmbeddingIso T μ S ν where
  domain := X₀
  measurableSet_domain := hX₀
  measure_compl_domain := hμ
  mapsTo_domain := hTX₀
  toFun := Subtype.val ∘ e
  measurableEmbedding := (MeasurableEmbedding.subtype_coe hY₀).comp e.measurableEmbedding
  measure_compl_range := by
    have h_range : range (Subtype.val ∘ (e : X₀ → Y₀)) = Y₀ := by
      rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
    rwa [h_range]
  measurePreserving := (measurePreserving_subtype_coe_of_compl_eq_zero ν hY₀ hν).comp he
  conj x := congrArg Subtype.val (hconj x)

private theorem SubtypeEmbeddingIso.isFullMeasureIsomorphic {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} (E : SubtypeEmbeddingIso T μ S ν) :
    IsFullMeasureIsomorphic T μ S ν := by
  have hY₀ : MeasurableSet (range E.toFun) := E.measurableEmbedding.measurableSet_range
  have hSY₀ : MapsTo S (range E.toFun) (range E.toFun) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨E.mapsTo_domain.restrict T E.domain E.domain x, E.conj x⟩
  refine ⟨E.domain, range E.toFun, E.measurableSet_domain, hY₀, E.measure_compl_domain,
    E.measure_compl_range, E.mapsTo_domain, hSY₀, ?_⟩
  let e : E.domain ≃ᵐ range E.toFun := E.measurableEmbedding.equivRange
  have h_comp : (Subtype.val : range E.toFun → Y) ∘ e = E.toFun := funext fun x ↦ by simp [e]
  exact ⟨e, measurePreserving_comap_of_comp e.measurable
    (MeasurableEmbedding.subtype_coe hY₀) (h_comp.symm ▸ E.measurePreserving),
    fun x ↦ Subtype.ext (by simpa [e] using E.conj x)⟩

private noncomputable def SubtypeEmbeddingIso.trans {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} {R : Z → Z} {ρ : Measure Z}
    (E₁ : SubtypeEmbeddingIso T μ S ν) (E₂ : SubtypeEmbeddingIso S ν R ρ) :
    SubtypeEmbeddingIso T μ R ρ := by
  let X₁ : Set X := Subtype.val '' (E₁.toFun ⁻¹' E₂.domain)
  have hmem : ∀ {x : X}, x ∈ X₁ ↔ ∃ hx : x ∈ E₁.domain, E₁.toFun ⟨x, hx⟩ ∈ E₂.domain :=
    fun {x} ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨⟨x, hx⟩, hy, rfl⟩⟩
  have hX₁ : MeasurableSet X₁ :=
    (MeasurableEmbedding.subtype_coe E₁.measurableSet_domain).measurableSet_image.mpr
      (E₁.measurableEmbedding.measurable E₂.measurableSet_domain)
  have hX₁_null : μ X₁ᶜ = 0 := by
    have h_sub : X₁ᶜ ⊆ E₁.domainᶜ ∪ Subtype.val '' (E₁.toFun ⁻¹' E₂.domainᶜ) := fun x hx ↦ by
      by_cases hx₁ : x ∈ E₁.domain
      · exact Or.inr ⟨⟨x, hx₁⟩, fun hx₂ ↦ hx (hmem.mpr ⟨hx₁, hx₂⟩), rfl⟩
      · exact Or.inl hx₁
    have h_img_null : μ (Subtype.val '' (E₁.toFun ⁻¹' E₂.domainᶜ)) = 0 := by
      rw [← comap_subtype_coe_apply E₁.measurableSet_domain,
        E₁.measurePreserving.measure_preimage E₂.measurableSet_domain.compl.nullMeasurableSet]
      exact E₂.measure_compl_domain
    exact measure_mono_null h_sub (measure_union_null E₁.measure_compl_domain h_img_null)
  have hX₁_inv : MapsTo T X₁ X₁ := fun x hx ↦ by
    rcases hmem.mp hx with ⟨hx₁, hx₂⟩
    refine hmem.mpr ⟨E₁.mapsTo_domain hx₁, ?_⟩
    change E₁.toFun (E₁.mapsTo_domain.restrict T E₁.domain E₁.domain ⟨x, hx₁⟩) ∈ E₂.domain
    rw [E₁.conj]
    exact E₂.mapsTo_domain hx₂
  let j₁ : X₁ → E₁.domain := fun x ↦ ⟨x.1, (hmem.mp x.2).1⟩
  let j₂ : X₁ → E₂.domain := fun x ↦ ⟨E₁.toFun (j₁ x), (hmem.mp x.2).2⟩
  have hj₁_emb : MeasurableEmbedding j₁ :=
    measurableEmbedding_of_comp (MeasurableEmbedding.subtype_coe E₁.measurableSet_domain)
      (MeasurableEmbedding.subtype_coe hX₁)
  have hj₁_mp : MeasurePreserving j₁ (Measure.comap Subtype.val μ) (Measure.comap Subtype.val μ) :=
    measurePreserving_comap_of_comp hj₁_emb.measurable
      (MeasurableEmbedding.subtype_coe E₁.measurableSet_domain)
      (measurePreserving_subtype_coe_of_compl_eq_zero μ hX₁ hX₁_null)
  have hj₂_emb : MeasurableEmbedding j₂ :=
    measurableEmbedding_of_comp (MeasurableEmbedding.subtype_coe E₂.measurableSet_domain)
      (E₁.measurableEmbedding.comp hj₁_emb)
  have hj₂_mp : MeasurePreserving j₂ (Measure.comap Subtype.val μ) (Measure.comap Subtype.val ν) :=
    measurePreserving_comap_of_comp hj₂_emb.measurable
      (MeasurableEmbedding.subtype_coe E₂.measurableSet_domain)
      (E₁.measurePreserving.comp hj₁_mp)
  have h_range_null : ρ (range (E₂.toFun ∘ j₂))ᶜ = 0 := by
    have h_sub : (range (E₂.toFun ∘ j₂))ᶜ ⊆
        (range E₂.toFun)ᶜ ∪ E₂.toFun '' (Subtype.val ⁻¹' (range E₁.toFun)ᶜ) := fun z hz ↦ by
      by_cases hz₂ : z ∈ range E₂.toFun
      · rcases hz₂ with ⟨y, rfl⟩
        refine Or.inr ⟨y, ?_, rfl⟩
        rintro ⟨x, hx⟩
        have hx' : x.1 ∈ X₁ := ⟨x, show E₁.toFun x ∈ E₂.domain from hx.symm ▸ y.2, rfl⟩
        exact hz ⟨⟨x.1, hx'⟩, congrArg E₂.toFun (Subtype.ext hx)⟩
      · exact Or.inl hz₂
    have h_comap : Measure.comap E₂.toFun ρ = Measure.comap Subtype.val ν :=
      (congrArg (Measure.comap E₂.toFun) E₂.measurePreserving.map_eq.symm).trans
        (E₂.measurableEmbedding.comap_map _)
    have h_img_null : ρ (E₂.toFun '' (Subtype.val ⁻¹' (range E₁.toFun)ᶜ)) = 0 := by
      rw [← E₂.measurableEmbedding.comap_apply, h_comap,
        comap_subtype_coe_apply E₂.measurableSet_domain]
      exact measure_mono_null (image_preimage_subset _ _) E₁.measure_compl_range
    exact measure_mono_null h_sub (measure_union_null E₂.measure_compl_range h_img_null)
  exact {
    domain := X₁
    measurableSet_domain := hX₁
    measure_compl_domain := hX₁_null
    mapsTo_domain := hX₁_inv
    toFun := E₂.toFun ∘ j₂
    measurableEmbedding := E₂.measurableEmbedding.comp hj₂_emb
    measure_compl_range := h_range_null
    measurePreserving := E₂.measurePreserving.comp hj₂_mp
    conj := fun x ↦ by
      have hj₂_conj : j₂ (hX₁_inv.restrict T X₁ X₁ x) =
          E₂.mapsTo_domain.restrict S E₂.domain E₂.domain (j₂ x) := Subtype.ext (E₁.conj (j₁ x))
      change E₂.toFun (j₂ (hX₁_inv.restrict T X₁ X₁ x)) = R (E₂.toFun (j₂ x))
      rw [hj₂_conj, E₂.conj] }

/-- `IsFullMeasureIsomorphic` is transitive. -/
theorem IsFullMeasureIsomorphic.trans {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    {R : Z → Z} {ρ : Measure Z}
    (h₁ : IsFullMeasureIsomorphic T μ S ν) (h₂ : IsFullMeasureIsomorphic S ν R ρ) :
    IsFullMeasureIsomorphic T μ R ρ := by
  rcases h₁ with ⟨X₀, Y₀, hX₀, hY₀, hμ, hν, hTX₀, hSY₀, e₁, he₁, hc₁⟩
  rcases h₂ with ⟨Y₁, Z₁, hY₁, hZ₁, hν₁, hρ, hSY₁, hRZ₁, e₂, he₂, hc₂⟩
  exact ((subtypeEmbeddingIsoOfEquiv hX₀ hY₀ hμ hν hTX₀ hSY₀ e₁ he₁ hc₁).trans
    (subtypeEmbeddingIsoOfEquiv hY₁ hZ₁ hν₁ hρ hSY₁ hRZ₁ e₂ he₂ hc₂)).isFullMeasureIsomorphic

/-- Total-mass preservation under `IsFullMeasureIsomorphic`: `μ Set.univ = ν Set.univ`. -/
theorem IsFullMeasureIsomorphic.measure_univ_eq {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} (h : IsFullMeasureIsomorphic T μ S ν) :
    μ Set.univ = ν Set.univ := by
  rcases h with ⟨X₀, Y₀, hX₀, hY₀, hμ, hν, _, _, e, he, _⟩
  have h1 : μ Set.univ = (Measure.comap (Subtype.val : X₀ → X) μ) Set.univ := by
    rw [comap_subtype_coe_apply hX₀, image_univ, Subtype.range_coe,
      ← measure_add_measure_compl hX₀, hμ, add_zero]
  have h2 : ν Set.univ = (Measure.comap (Subtype.val : Y₀ → Y) ν) Set.univ := by
    rw [comap_subtype_coe_apply hY₀, image_univ, Subtype.range_coe,
      ← measure_add_measure_compl hY₀, hν, add_zero]
  have h3 : (Measure.comap (Subtype.val : X₀ → X) μ) Set.univ =
      (Measure.comap (Subtype.val : Y₀ → Y) ν) Set.univ := by
    rw [← he.measure_preimage MeasurableSet.univ.nullMeasurableSet, preimage_univ]
  exact h1.trans (h3.trans h2.symm)

/-- If `μ ≠ 0` and `(T, μ)` is full-measure isomorphic to `(S, ν)`, then both `X` and `Y` are
nonempty. -/
theorem IsFullMeasureIsomorphic.nonempty_and_nonempty_of_ne_zero {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} (hμ : μ ≠ 0) (h : IsFullMeasureIsomorphic T μ S ν) :
    Nonempty X ∧ Nonempty Y := by
  have huniv_ne : μ Set.univ ≠ 0 := fun h0 ↦ hμ (Measure.measure_univ_eq_zero.mp h0)
  have hν_univ_ne : ν Set.univ ≠ 0 := h.measure_univ_eq ▸ huniv_ne
  refine ⟨?_, ?_⟩
  · by_contra hX
    have : IsEmpty X := not_nonempty_iff.mp hX
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty] at huniv_ne
    exact huniv_ne rfl
  · by_contra hY
    have : IsEmpty Y := not_nonempty_iff.mp hY
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set Y), measure_empty] at hν_univ_ne
    exact hν_univ_ne rfl

/-- When `Nonempty X ↔ Nonempty Y`, full-measure subset isomorphism implies mod-0 measurable
isomorphism `IsMeasurablyIsomorphic T μ S ν`. -/
theorem IsFullMeasureIsomorphic.isMeasurablyIsomorphic (hXY : Nonempty X ↔ Nonempty Y)
    {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    (h : IsFullMeasureIsomorphic T μ S ν) :
    IsMeasurablyIsomorphic T μ S ν := by
  rcases h with ⟨X₀, Y₀, hX₀, hY₀, hμ, hν, hTX₀, hSY₀, e, he, hconj⟩
  exact IsMeasurablyIsomorphic.of_measurableEquiv_fullMeasure hXY hX₀ hY₀ hμ hν hTX₀ hSY₀ e he
    fun x ↦ congrArg Subtype.val (hconj x)

/-- If `(T, μ)` and `(S, ν)` are full-measure isomorphic, `T` is measurable, and `(S, ν)` is
measure-preserving, then `(T, μ)` is measure-preserving. -/
theorem IsFullMeasureIsomorphic.measurePreserving_of_measurable {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} (h : IsFullMeasureIsomorphic T μ S ν) (hT : Measurable T)
    (hS : MeasurePreserving S ν ν) : MeasurePreserving T μ μ := by
  rcases h with ⟨X₀, Y₀, hX₀, hY₀, hμ, hν, hTX₀, hSY₀, e, he, hconj⟩
  refine ⟨hT, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hT hA]
  have hS_sub : MeasurePreserving (hSY₀.restrict S Y₀ Y₀)
      (Measure.comap Subtype.val ν) (Measure.comap Subtype.val ν) := by
    refine measurePreserving_comap_of_comp
      ((hS.measurable.comp measurable_subtype_coe).subtype_mk)
      (MeasurableEmbedding.subtype_coe hY₀) ?_
    have hcomp : (Subtype.val : Y₀ → Y) ∘ hSY₀.restrict S Y₀ Y₀ = S ∘ Subtype.val := rfl
    rw [hcomp]
    exact hS.comp (measurePreserving_subtype_coe_of_compl_eq_zero ν hY₀ hν)
  have hT_sub : MeasurePreserving (hTX₀.restrict T X₀ X₀)
      (Measure.comap Subtype.val μ) (Measure.comap Subtype.val μ) := by
    have heq : hTX₀.restrict T X₀ X₀ = e.symm ∘ hSY₀.restrict S Y₀ Y₀ ∘ e := funext fun x ↦ by
      rw [Function.comp_apply, Function.comp_apply, ← hconj x, e.symm_apply_apply]
    rw [heq]
    exact (he.symm e).comp (hS_sub.comp he)
  have hA_sub : MeasurableSet (Subtype.val ⁻¹' A : Set X₀) := measurable_subtype_coe hA
  have h1 : μ (T ⁻¹' A) = μ ((T ⁻¹' A) ∩ X₀) := by
    have hsub : (T ⁻¹' A) \ X₀ ⊆ X₀ᶜ := fun _ hx ↦ hx.2
    rw [← measure_inter_add_sdiff (T ⁻¹' A) hX₀, measure_mono_null hsub hμ, add_zero]
  have h2 : μ A = μ (A ∩ X₀) := by
    have hsub : A \ X₀ ⊆ X₀ᶜ := fun _ hx ↦ hx.2
    rw [← measure_inter_add_sdiff A hX₀, measure_mono_null hsub hμ, add_zero]
  have h3 : (Measure.comap Subtype.val μ) ((hTX₀.restrict T X₀ X₀) ⁻¹' (Subtype.val ⁻¹' A)) =
      μ ((T ⁻¹' A) ∩ X₀) := by
    rw [comap_subtype_coe_apply hX₀]
    congr 1
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨a, ha, hTa, hax⟩ ↦ hax ▸ ⟨hTa, ha⟩, fun ⟨hTx, hx⟩ ↦ ⟨x, hx, hTx, rfl⟩⟩
  have h4 : (Measure.comap (Subtype.val : X₀ → X) μ) (Subtype.val ⁻¹' A) = μ (A ∩ X₀) := by
    rw [comap_subtype_coe_apply hX₀]
    congr 1
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨a, ha, haA, hax⟩ ↦ hax ▸ ⟨haA, ha⟩, fun ⟨hxA, hx⟩ ↦ ⟨x, hx, hxA, rfl⟩⟩
  rw [h1, ← h3, hT_sub.measure_preimage hA_sub.nullMeasurableSet, h4, ← h2]

/-- Ergodicity is invariant under `IsFullMeasureIsomorphic` for measure-preserving maps. -/
theorem IsFullMeasureIsomorphic.ergodic_iff {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (h : IsFullMeasureIsomorphic T μ S ν) :
    Ergodic T μ ↔ Ergodic S ν := by
  by_cases hμ0 : μ = 0
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [← h.measure_univ_eq, hμ0]
      simp)
    subst hμ0 hν0
    refine ⟨fun _ ↦ ⟨hS, ⟨fun s _ _ ↦ by simp⟩⟩,
      fun _ ↦ ⟨hT, ⟨fun s _ _ ↦ by simp⟩⟩⟩
  · obtain ⟨hX, hY⟩ := h.nonempty_and_nonempty_of_ne_zero hμ0
    exact (h.isMeasurablyIsomorphic ⟨fun _ ↦ hY, fun _ ↦ hX⟩).ergodic_iff hT hS

/-- Weak mixing is invariant under `IsFullMeasureIsomorphic` for measure-preserving probability
transformations. -/
theorem IsFullMeasureIsomorphic.isWeaklyMixing_iff {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (h : IsFullMeasureIsomorphic T μ S ν) :
    IsWeaklyMixing T μ ↔ IsWeaklyMixing S ν :=
  (h.isMeasurablyIsomorphic ⟨fun _ ↦ nonempty_of_isProbabilityMeasure ν,
    fun _ ↦ nonempty_of_isProbabilityMeasure μ⟩).isWeaklyMixing_iff hT hS

/-- Strong mixing is invariant under `IsFullMeasureIsomorphic` for measure-preserving probability
transformations. -/
theorem IsFullMeasureIsomorphic.isStronglyMixing_iff {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (h : IsFullMeasureIsomorphic T μ S ν) :
    IsStronglyMixing T μ ↔ IsStronglyMixing S ν :=
  (h.isMeasurablyIsomorphic ⟨fun _ ↦ nonempty_of_isProbabilityMeasure ν,
    fun _ ↦ nonempty_of_isProbabilityMeasure μ⟩).isStronglyMixing_iff hT hS

end FullMeasureIsomorphism

/-! ### Uniform and strictly uniform topological dynamical systems -/

section UniformSystems

variable {X : Type*} [TopologicalSpace X]

/-- A transformation `T : X → X` on a topological space `X` is uniform if for every continuous
observable `f : C(X, ℝ)`, the Birkhoff averages `birkhoffAverage ℝ T f n` converge uniformly on `X`
to some limit function `g : X → ℝ` as `n → ∞`. -/
def IsUniform (T : X → X) : Prop :=
  ∀ f : C(X, ℝ), ∃ g : X → ℝ, TendstoUniformly (fun n x ↦ birkhoffAverage ℝ T f n x) g atTop

/-- Definitional unfolding of `MeasureTheory.IsUniform`. -/
lemma isUniform_def (T : X → X) :
    IsUniform T =
      ∀ f : C(X, ℝ), ∃ g : X → ℝ, TendstoUniformly (fun n x ↦ birkhoffAverage ℝ T f n x) g atTop :=
  rfl

/-- Logical characterization of `MeasureTheory.IsUniform`. -/
@[simp, grind =]
lemma isUniform_iff {T : X → X} :
    IsUniform T ↔
      ∀ f : C(X, ℝ), ∃ g : X → ℝ, TendstoUniformly (fun n x ↦ birkhoffAverage ℝ T f n x) g atTop :=
  Iff.rfl

/-- A transformation `T : X → X` on a topological space `X` is strictly uniform if it is both
uniform (`MeasureTheory.IsUniform T`) and semi-simple (`Dynamics.IsSemiSimple T`). -/
def IsStrictlyUniform (T : X → X) : Prop :=
  IsUniform T ∧ Dynamics.IsSemiSimple T

/-- Definitional unfolding of `MeasureTheory.IsStrictlyUniform`. -/
lemma isStrictlyUniform_def (T : X → X) :
    IsStrictlyUniform T = (IsUniform T ∧ Dynamics.IsSemiSimple T) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsStrictlyUniform`. -/
@[simp, grind =]
lemma isStrictlyUniform_iff {T : X → X} :
    IsStrictlyUniform T ↔ IsUniform T ∧ Dynamics.IsSemiSimple T :=
  Iff.rfl

/-- Every strictly uniform transformation is uniform. -/
theorem IsStrictlyUniform.isUniform {T : X → X} (h : IsStrictlyUniform T) : IsUniform T :=
  h.1

/-- Every strictly uniform transformation is semi-simple. -/
theorem IsStrictlyUniform.isSemiSimple {T : X → X} (h : IsStrictlyUniform T) :
    Dynamics.IsSemiSimple T :=
  h.2

/-- The identity transformation `id : X → X` on any topological space `X` is uniform, with Birkhoff
averages equal to `f` for all `n ≥ 1`. -/
theorem isUniform_id : IsUniform (id : X → X) := fun f ↦ by
  refine ⟨f, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn x
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have havg : birkhoffAverage ℝ (id : X → X) f n x = f x := by
    simp [birkhoffAverage, birkhoffSum, hn0]
  simpa [havg] using hε

/-- On a `T1Space`, the identity transformation `id : X → X` is strictly uniform. -/
theorem isStrictlyUniform_id [T1Space X] : IsStrictlyUniform (id : X → X) :=
  ⟨isUniform_id, Dynamics.isSemiSimple_id⟩

/-- By Furstenberg–Oxtoby uniform convergence, every uniquely ergodic continuous map on a compact
Hausdorff Borel space is uniform. -/
theorem IsUniquelyErgodic.isUniform [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) (h : IsUniquelyErgodic T) : IsUniform T := fun f ↦ by
  have : Nonempty X := h.nonempty
  exact ⟨fun _ ↦ ∫ x, f x ∂h.uniqueErgodicMeasure,
    h.tendstoUniformly_birkhoffAverage_integral hT f⟩

/-- Every strictly ergodic transformation on a compact Hausdorff Borel space is strictly uniform. -/
theorem IsStrictlyErgodic.isStrictlyUniform [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} (h : IsStrictlyErgodic T) : IsStrictlyUniform T :=
  ⟨h.isUniquelyErgodic.isUniform h.continuous, h.isMinimalSubset_univ.isSemiSimple_of_univ⟩

end UniformSystems

/-! ### Topological, uniquely ergodic, strictly ergodic, uniform, and strictly uniform models -/

section TopologicalModels

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A transformation `S : Y → Y` on a measurable space `Y` is a topological (full-measure) model
for `(X, μ, T)` if `Y` carries an `S`-invariant probability measure `ν` such that `(X, μ, T)` and
`(Y, ν, S)` are full-measure isomorphic (`IsFullMeasureIsomorphic T μ S ν`). -/
def IsTopologicalModel (T : X → X) (μ : Measure X) (S : Y → Y) : Prop :=
  ∃ ν : Measure Y, MeasurePreserving S ν ν ∧ IsProbabilityMeasure ν ∧
    IsFullMeasureIsomorphic T μ S ν

/-- Definitional unfolding of `MeasureTheory.IsTopologicalModel`. -/
lemma isTopologicalModel_def (T : X → X) (μ : Measure X) (S : Y → Y) :
    IsTopologicalModel T μ S =
      ∃ ν : Measure Y, MeasurePreserving S ν ν ∧ IsProbabilityMeasure ν ∧
        IsFullMeasureIsomorphic T μ S ν :=
  rfl

/-- Logical characterization of `MeasureTheory.IsTopologicalModel`. -/
@[simp, grind =]
lemma isTopologicalModel_iff {T : X → X} {μ : Measure X} {S : Y → Y} :
    IsTopologicalModel T μ S ↔
      ∃ ν : Measure Y, MeasurePreserving S ν ν ∧ IsProbabilityMeasure ν ∧
        IsFullMeasureIsomorphic T μ S ν :=
  Iff.rfl

/-- A transformation `S : Y → Y` is a uniquely ergodic model for `(X, μ, T)` if `S` is a
topological model for `(X, μ, T)` and `S` is uniquely ergodic. -/
def IsUniquelyErgodicModel (T : X → X) (μ : Measure X) (S : Y → Y) : Prop :=
  IsTopologicalModel T μ S ∧ IsUniquelyErgodic S

/-- Definitional unfolding of `MeasureTheory.IsUniquelyErgodicModel`. -/
lemma isUniquelyErgodicModel_def (T : X → X) (μ : Measure X) (S : Y → Y) :
    IsUniquelyErgodicModel T μ S = (IsTopologicalModel T μ S ∧ IsUniquelyErgodic S) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsUniquelyErgodicModel`. -/
@[simp, grind =]
lemma isUniquelyErgodicModel_iff {T : X → X} {μ : Measure X} {S : Y → Y} :
    IsUniquelyErgodicModel T μ S ↔ IsTopologicalModel T μ S ∧ IsUniquelyErgodic S :=
  Iff.rfl

/-- Every uniquely ergodic model is a topological model. -/
theorem IsUniquelyErgodicModel.isTopologicalModel {T : X → X} {μ : Measure X} {S : Y → Y}
    (h : IsUniquelyErgodicModel T μ S) : IsTopologicalModel T μ S :=
  h.1

/-- The model transformation of a uniquely ergodic model is uniquely ergodic. -/
theorem IsUniquelyErgodicModel.isUniquelyErgodic {T : X → X} {μ : Measure X} {S : Y → Y}
    (h : IsUniquelyErgodicModel T μ S) : IsUniquelyErgodic S :=
  h.2

/-- A transformation `S : Y → Y` on a topological measurable space `Y` is a strictly ergodic model
for `(X, μ, T)` if `S` is a topological model for `(X, μ, T)` and `S` is strictly ergodic. -/
def IsStrictlyErgodicModel [TopologicalSpace Y] (T : X → X) (μ : Measure X) (S : Y → Y) : Prop :=
  IsTopologicalModel T μ S ∧ IsStrictlyErgodic S

/-- Definitional unfolding of `MeasureTheory.IsStrictlyErgodicModel`. -/
lemma isStrictlyErgodicModel_def [TopologicalSpace Y] (T : X → X) (μ : Measure X) (S : Y → Y) :
    IsStrictlyErgodicModel T μ S = (IsTopologicalModel T μ S ∧ IsStrictlyErgodic S) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsStrictlyErgodicModel`. -/
@[simp, grind =]
lemma isStrictlyErgodicModel_iff [TopologicalSpace Y] {T : X → X} {μ : Measure X} {S : Y → Y} :
    IsStrictlyErgodicModel T μ S ↔ IsTopologicalModel T μ S ∧ IsStrictlyErgodic S :=
  Iff.rfl

/-- Every strictly ergodic model is a topological model. -/
theorem IsStrictlyErgodicModel.isTopologicalModel [TopologicalSpace Y] {T : X → X} {μ : Measure X}
    {S : Y → Y} (h : IsStrictlyErgodicModel T μ S) : IsTopologicalModel T μ S :=
  h.1

/-- The model transformation of a strictly ergodic model is strictly ergodic. -/
theorem IsStrictlyErgodicModel.isStrictlyErgodic [TopologicalSpace Y] {T : X → X} {μ : Measure X}
    {S : Y → Y} (h : IsStrictlyErgodicModel T μ S) : IsStrictlyErgodic S :=
  h.2

/-- Every strictly ergodic model is a uniquely ergodic model. -/
theorem IsStrictlyErgodicModel.isUniquelyErgodicModel [TopologicalSpace Y] {T : X → X}
    {μ : Measure X} {S : Y → Y} (h : IsStrictlyErgodicModel T μ S) :
    IsUniquelyErgodicModel T μ S :=
  ⟨h.isTopologicalModel, h.isStrictlyErgodic.isUniquelyErgodic⟩

/-- A transformation `S : Y → Y` on a topological measurable space `Y` is a uniform model for
`(X, μ, T)` if `S` is a topological model for `(X, μ, T)` and `S` is uniform. -/
def IsUniformModel [TopologicalSpace Y] (T : X → X) (μ : Measure X) (S : Y → Y) : Prop :=
  IsTopologicalModel T μ S ∧ IsUniform S

/-- Definitional unfolding of `MeasureTheory.IsUniformModel`. -/
lemma isUniformModel_def [TopologicalSpace Y] (T : X → X) (μ : Measure X) (S : Y → Y) :
    IsUniformModel T μ S = (IsTopologicalModel T μ S ∧ IsUniform S) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsUniformModel`. -/
@[simp, grind =]
lemma isUniformModel_iff [TopologicalSpace Y] {T : X → X} {μ : Measure X} {S : Y → Y} :
    IsUniformModel T μ S ↔ IsTopologicalModel T μ S ∧ IsUniform S :=
  Iff.rfl

/-- Every uniform model is a topological model. -/
theorem IsUniformModel.isTopologicalModel [TopologicalSpace Y] {T : X → X} {μ : Measure X}
    {S : Y → Y} (h : IsUniformModel T μ S) : IsTopologicalModel T μ S :=
  h.1

/-- The model transformation of a uniform model is uniform. -/
theorem IsUniformModel.isUniform [TopologicalSpace Y] {T : X → X} {μ : Measure X} {S : Y → Y}
    (h : IsUniformModel T μ S) : IsUniform S :=
  h.2

/-- A transformation `S : Y → Y` on a topological measurable space `Y` is a strictly uniform model
for `(X, μ, T)` if `S` is a topological model for `(X, μ, T)` and `S` is strictly uniform. -/
def IsStrictlyUniformModel [TopologicalSpace Y] (T : X → X) (μ : Measure X) (S : Y → Y) : Prop :=
  IsTopologicalModel T μ S ∧ IsStrictlyUniform S

/-- Definitional unfolding of `MeasureTheory.IsStrictlyUniformModel`. -/
lemma isStrictlyUniformModel_def [TopologicalSpace Y] (T : X → X) (μ : Measure X) (S : Y → Y) :
    IsStrictlyUniformModel T μ S = (IsTopologicalModel T μ S ∧ IsStrictlyUniform S) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsStrictlyUniformModel`. -/
@[simp, grind =]
lemma isStrictlyUniformModel_iff [TopologicalSpace Y] {T : X → X} {μ : Measure X} {S : Y → Y} :
    IsStrictlyUniformModel T μ S ↔ IsTopologicalModel T μ S ∧ IsStrictlyUniform S :=
  Iff.rfl

/-- Every strictly uniform model is a topological model. -/
theorem IsStrictlyUniformModel.isTopologicalModel [TopologicalSpace Y] {T : X → X} {μ : Measure X}
    {S : Y → Y} (h : IsStrictlyUniformModel T μ S) : IsTopologicalModel T μ S :=
  h.1

/-- The model transformation of a strictly uniform model is strictly uniform. -/
theorem IsStrictlyUniformModel.isStrictlyUniform [TopologicalSpace Y] {T : X → X} {μ : Measure X}
    {S : Y → Y} (h : IsStrictlyUniformModel T μ S) : IsStrictlyUniform S :=
  h.2

/-- Every strictly uniform model is a uniform model. -/
theorem IsStrictlyUniformModel.isUniformModel [TopologicalSpace Y] {T : X → X} {μ : Measure X}
    {S : Y → Y} (h : IsStrictlyUniformModel T μ S) : IsUniformModel T μ S :=
  ⟨h.isTopologicalModel, h.isStrictlyUniform.isUniform⟩

/-- On a compact Hausdorff Borel space, every uniquely ergodic continuous model is a uniform
model. -/
theorem IsUniquelyErgodicModel.isUniformModel [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [BorelSpace Y] {T : X → X} {μ : Measure X} {S : Y → Y} (hS : Continuous S)
    (h : IsUniquelyErgodicModel T μ S) : IsUniformModel T μ S :=
  ⟨h.isTopologicalModel, h.isUniquelyErgodic.isUniform hS⟩

/-- On a compact Hausdorff Borel space, every strictly ergodic model is a strictly uniform model. -/
theorem IsStrictlyErgodicModel.isStrictlyUniformModel [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [BorelSpace Y] {T : X → X} {μ : Measure X} {S : Y → Y}
    (h : IsStrictlyErgodicModel T μ S) : IsStrictlyUniformModel T μ S :=
  ⟨h.isTopologicalModel, h.isStrictlyErgodic.isStrictlyUniform⟩

/-- Every measure-preserving probability transformation `(X, μ, T)` has itself as a topological
model. -/
theorem isTopologicalModel_self {T : X → X} (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving T μ μ) : IsTopologicalModel T μ T :=
  ⟨μ, hmp, inferInstance, IsFullMeasureIsomorphic.refl T μ⟩

/-- Every uniquely ergodic measure-preserving probability transformation `(X, μ, T)` is a uniquely
ergodic model for itself. -/
theorem IsUniquelyErgodic.isUniquelyErgodicModel_self {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hmp : MeasurePreserving T μ μ) (h : IsUniquelyErgodic T) :
    IsUniquelyErgodicModel T μ T :=
  ⟨isTopologicalModel_self μ hmp, h⟩

/-- Every strictly ergodic measure-preserving probability transformation `(X, μ, T)` is a strictly
ergodic model for itself. -/
theorem IsStrictlyErgodic.isStrictlyErgodicModel_self [TopologicalSpace X] {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hmp : MeasurePreserving T μ μ)
    (h : IsStrictlyErgodic T) : IsStrictlyErgodicModel T μ T :=
  ⟨isTopologicalModel_self μ hmp, h⟩

/-- Every strictly uniform measure-preserving probability transformation `(X, μ, T)` is a strictly
uniform model for itself. -/
theorem IsStrictlyUniform.isStrictlyUniformModel_self [TopologicalSpace X] {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hmp : MeasurePreserving T μ μ)
    (h : IsStrictlyUniform T) : IsStrictlyUniformModel T μ T :=
  ⟨isTopologicalModel_self μ hmp, h⟩

/-- Being a topological model is invariant on the left under `IsFullMeasureIsomorphic`. -/
theorem IsFullMeasureIsomorphic.isTopologicalModel_iff {T₁ : X → X} {μ₁ : Measure X}
    {T₂ : Y → Y} {μ₂ : Measure Y} (h : IsFullMeasureIsomorphic T₁ μ₁ T₂ μ₂) (S : Z → Z) :
    IsTopologicalModel T₁ μ₁ S ↔ IsTopologicalModel T₂ μ₂ S :=
  ⟨fun ⟨ν, hmp, hprob, hiso⟩ ↦ ⟨ν, hmp, hprob, h.symm.trans hiso⟩,
    fun ⟨ν, hmp, hprob, hiso⟩ ↦ ⟨ν, hmp, hprob, h.trans hiso⟩⟩

/-- Being a uniquely ergodic model is invariant on the left under `IsFullMeasureIsomorphic`. -/
theorem IsFullMeasureIsomorphic.isUniquelyErgodicModel_iff {T₁ : X → X} {μ₁ : Measure X}
    {T₂ : Y → Y} {μ₂ : Measure Y} (h : IsFullMeasureIsomorphic T₁ μ₁ T₂ μ₂) (S : Z → Z) :
    IsUniquelyErgodicModel T₁ μ₁ S ↔ IsUniquelyErgodicModel T₂ μ₂ S :=
  and_congr_left' (h.isTopologicalModel_iff S)

/-- Being a strictly ergodic model is invariant on the left under `IsFullMeasureIsomorphic`. -/
theorem IsFullMeasureIsomorphic.isStrictlyErgodicModel_iff [TopologicalSpace Z]
    {T₁ : X → X} {μ₁ : Measure X} {T₂ : Y → Y} {μ₂ : Measure Y}
    (h : IsFullMeasureIsomorphic T₁ μ₁ T₂ μ₂) (S : Z → Z) :
    IsStrictlyErgodicModel T₁ μ₁ S ↔ IsStrictlyErgodicModel T₂ μ₂ S :=
  and_congr_left' (h.isTopologicalModel_iff S)

/-- Being a uniform model is invariant on the left under `IsFullMeasureIsomorphic`. -/
theorem IsFullMeasureIsomorphic.isUniformModel_iff [TopologicalSpace Z]
    {T₁ : X → X} {μ₁ : Measure X} {T₂ : Y → Y} {μ₂ : Measure Y}
    (h : IsFullMeasureIsomorphic T₁ μ₁ T₂ μ₂) (S : Z → Z) :
    IsUniformModel T₁ μ₁ S ↔ IsUniformModel T₂ μ₂ S :=
  and_congr_left' (h.isTopologicalModel_iff S)

/-- Being a strictly uniform model is invariant on the left under `IsFullMeasureIsomorphic`. -/
theorem IsFullMeasureIsomorphic.isStrictlyUniformModel_iff [TopologicalSpace Z]
    {T₁ : X → X} {μ₁ : Measure X} {T₂ : Y → Y} {μ₂ : Measure Y}
    (h : IsFullMeasureIsomorphic T₁ μ₁ T₂ μ₂) (S : Z → Z) :
    IsStrictlyUniformModel T₁ μ₁ S ↔ IsStrictlyUniformModel T₂ μ₂ S :=
  and_congr_left' (h.isTopologicalModel_iff S)

/-- If a measurable map `T : X → X` admits a topological model `S : Y → Y`, then `μ` is a
`T`-invariant probability measure (`MeasurePreserving T μ μ` and `IsProbabilityMeasure μ`). -/
theorem IsTopologicalModel.measurePreserving_and_isProbabilityMeasure {T : X → X} {μ : Measure X}
    {S : Y → Y} (hT : Measurable T) (h : IsTopologicalModel T μ S) :
    MeasurePreserving T μ μ ∧ IsProbabilityMeasure μ := by
  rcases h with ⟨ν, hS_mp, hν_prob, hiso⟩
  have : IsProbabilityMeasure ν := hν_prob
  refine ⟨hiso.measurePreserving_of_measurable hT hS_mp, ⟨?_⟩⟩
  rw [hiso.measure_univ_eq, measure_univ]

/-- If a measurable map `T : X → X` admits a topological model `S : Y → Y`, then `T` preserves
`μ`. -/
theorem IsTopologicalModel.measurePreserving_of_measurable {T : X → X} {μ : Measure X} {S : Y → Y}
    (hT : Measurable T) (h : IsTopologicalModel T μ S) : MeasurePreserving T μ μ :=
  (h.measurePreserving_and_isProbabilityMeasure hT).1

/-- If a measure-preserving map `(X, μ, T)` admits a uniquely ergodic model `S : Y → Y`, then
`(T, μ)` is ergodic. -/
theorem IsTopologicalModel.ergodic_of_isUniquelyErgodicModel {T : X → X} {μ : Measure X}
    {S : Y → Y} (hT : MeasurePreserving T μ μ) (h : IsUniquelyErgodicModel T μ S) :
    Ergodic T μ := by
  rcases h with ⟨⟨ν, hS_mp, hν_prob, hiso⟩, hue⟩
  have : IsProbabilityMeasure ν := hν_prob
  exact (hiso.ergodic_iff hT hS_mp).mpr (hue.ergodic_of_measurePreserving hS_mp)

end TopologicalModels

end MeasureTheory

end
