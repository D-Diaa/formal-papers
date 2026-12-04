module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GraphCompactification
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectionReduction

/-!
# Base Reductions for Local Semipositivity of Model Metrics

Provides initial reductions for proving `gubler_local_semipositivity`:
- preservation of `IsLocallyGloballySemipositive` under positive tensor powers and pullbacks;
- reduction of a `ℚ`-model metric to an algebraic model metric on an integral proper flat model;
- derivation of `IsContinuousSemipositive K m` from `IsVerticallyNefOver`;
- unconditional proof of vertical nefness (and hence `IsContinuousSemipositive`) when
  `X.varietyDim K = 0`.
-/

public section

universe u

open CategoryTheory
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry

namespace AlgebraicGeometry

section LocalNefBase

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Positive tensor powers preserve locally globally semipositive metrics. -/
theorem isLocallyGloballySemipositive_pow {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hloc : IsLocallyGloballySemipositive K m) {k : ℕ} (hk : 0 < k) :
    IsLocallyGloballySemipositive K (m.pow k) := by
  obtain ⟨hprop, hloc'⟩ := (isLocallyGloballySemipositive_iff K m).mp hloc
  refine (isLocallyGloballySemipositive_iff K (m.pow k)).mpr ⟨hprop, fun p ↦ ?_⟩
  obtain ⟨V, mp, hopen, hpV, hsp, heq⟩ := hloc' p
  refine ⟨V, mp.pow k, hopen, hpV, hsp.pow hk, fun q hq ↦ ?_⟩
  rw [ContinuousMetric.relPotential_pow]
  simp [heq q hq]

/-- If `m.pow k` (`k > 0`) is induced by a vertically nef invertible sheaf `ℒ` on a proper flat
model `𝒳`, then `m` is a semipositive model metric and hence continuously semipositive. -/
theorem isContinuousSemipositive_of_isVerticallyNefOver {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {L : InvertibleSheaf X}
    {m : ContinuousMetric K L} {k : ℕ} (hk : 0 < k) {ℒ : InvertibleSheaf 𝒳}
    {e : (InvertibleSheaf.pullback j).obj ℒ ≅ L.npow k}
    (hind : IsInducedByModel h𝒳 ℒ e (m.pow k)) (hnef : IsVerticallyNefOver K 𝒳 ℒ) :
    IsContinuousSemipositive K m := by
  have halg : IsAlgebraicSemipositiveModelMetric K (m.pow k) :=
    ⟨𝒳, inferInstance, j, h𝒳, ℒ, e, hnef, hind⟩
  have hsp_pow : IsSemipositiveModelMetric K (m.pow k) :=
    halg.isSemipositiveModelMetric
  exact IsSemipositiveModelMetric.isContinuousSemipositive
    ((isSemipositiveModelMetric_pow_iff m hk).mp hsp_pow)

/-- Any `ℚ`-model metric on a proper variety `X` has a positive tensor power induced by an
invertible sheaf on an *integral* proper flat model of `X`. -/
theorem exists_integral_algebraicModelMetric {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsModelMetric K m) :
    ∃ (k : ℕ) (_ : 0 < k) (𝒳 : Scheme.{u})
      (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K)))) (_ : IsIntegral 𝒳)
      (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
      (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L.npow k),
      IsInducedByModel h𝒳 ℒ e (m.pow k) := by
  obtain ⟨k, hk, 𝒳₀, _, j₀, h𝒳₀, ℒ₀, e₀, hind₀⟩ := hm
  obtain ⟨𝒳, hOv, hInt, j, h𝒳, π, _, hover, hj⟩ :=
    exists_common_integral_model K (fun _ : Unit ↦ 𝒳₀) (fun _ ↦ inferInstance)
      (fun _ ↦ j₀) (fun _ ↦ h𝒳₀)
  obtain ⟨e, hind⟩ := hind₀.pullback_self h𝒳₀ h𝒳 (π ()) (hover ()) (hj ())
  exact ⟨k, hk, 𝒳, hOv, hInt, j, h𝒳,
    (InvertibleSheaf.pullback (π ())).obj ℒ₀, e, hind⟩

/-- When `X` has dimension `0`, any invertible sheaf on an integral proper flat model `𝒳` of `X`
is automatically vertically nef, because every point of the special fiber has residue-field
transcendence degree `0`. -/
theorem isVerticallyNefOver_of_varietyDim_eq_zero {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X] [IsIntegral 𝒳]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h0 : X.varietyDim K = 0)
    (ℒ : InvertibleSheaf 𝒳) :
    IsVerticallyNefOver K 𝒳 ℒ := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  rw [isVerticallyNefOver_iff]
  intro C _ _ _ _ hdimC f hf
  let ξ : 𝒳 := f (genericPoint C)
  have hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R := by
    change (f ≫ (𝒳 ↘ Spec (.of R))) (genericPoint C) = IsLocalRing.closedPoint R
    rw [hf, Scheme.Hom.comp_apply]
    have hpt : (C ↘ Spec (.of κ)) (genericPoint C) = IsLocalRing.closedPoint κ :=
      Subsingleton.elim _ _
    rw [hpt]
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
  obtain ⟨V, _, _, ιV, _, _, _, hgenV, hdimV⟩ :=
    let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
    exists_integral_specialFiber_component K 𝒳 hξ
  have hle0 : (let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg κ (𝒳.residueField ξ)) ≤ (X.varietyDim K : Cardinal) :=
    trdeg_residueField_le_varietyDim_of_model K h𝒳 hξ
  rw [h0] at hle0
  have hdimV0 : V.varietyDim κ = 0 := by
    have hcard : (V.varietyDim κ : Cardinal) ≤ (0 : ℕ) := by
      rw [hdimV, Nat.cast_zero]
      exact hle0
    exact Nat.le_zero.mp (Nat.cast_le.mp hcard)
  have hsubV : Subsingleton V := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mp hdimV0
  have hclosed_range : IsClosed (Set.range ιV) := ιV.isClosedEmbedding.isClosed_range
  have hξ_mem : ξ ∈ Set.range ιV := ⟨genericPoint V, hgenV⟩
  have hclosed_ξ : closure ({ξ} : Set 𝒳) = Set.range ιV := by
    apply subset_antisymm
    · exact hclosed_range.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hξ_mem)
    · rintro _ ⟨v, rfl⟩
      rw [Subsingleton.elim v (genericPoint V), hgenV]
      exact subset_closure (Set.mem_singleton ξ)
  have hsub_ξ : Set.range ιV = {ξ} := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      rw [Subsingleton.elim v (genericPoint V), hgenV]
      exact rfl
    · rintro rfl
      exact hξ_mem
  have hsp_ξ : ∀ c : C, ξ ⤳ f c := fun c ↦ (genericPoint_specializes c).map f.continuous
  have hconst : ∀ c : C, f c = ξ := fun c ↦ by
    have hmem : f c ∈ closure ({ξ} : Set 𝒳) := specializes_iff_mem_closure.mp (hsp_ξ c)
    rw [hclosed_ξ, hsub_ξ, Set.mem_singleton_iff] at hmem
    exact hmem
  let Z : TopologicalSpace.Closeds 𝒳 := ⟨closure {ξ}, isClosed_closure⟩
  let I : 𝒳.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hle_ker : I.subschemeι.ker ≤ f.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    refine Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset f ?_
    rintro _ ⟨c, rfl⟩
    rw [hconst c]
    exact subset_closure (Set.mem_singleton ξ)
  let f' : C ⟶ I.subscheme := IsClosedImmersion.lift I.subschemeι f hle_ker
  have hf'_comp : f' ≫ I.subschemeι = f := IsClosedImmersion.lift_fac I.subschemeι f hle_ker
  have hsubI : Subsingleton I.subscheme := by
    refine ⟨fun a b ↦ I.subschemeι.isClosedEmbedding.injective ?_⟩
    have ha : I.subschemeι a ∈ closure ({ξ} : Set 𝒳) := by
      have : I.subschemeι a ∈ Set.range I.subschemeι := ⟨a, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at this
    have hb : I.subschemeι b ∈ closure ({ξ} : Set 𝒳) := by
      have : I.subschemeι b ∈ Set.range I.subschemeι := ⟨b, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at this
    rw [hclosed_ξ, hsub_ξ, Set.mem_singleton_iff] at ha hb
    exact ha.trans hb.symm
  let t₀ : I.subscheme := genericPoint I.subscheme
  have ht₀ : ∀ y : I.subscheme, y ⤳ t₀ := fun y ↦ by
    rw [Subsingleton.elim y t₀]
  rw [LineBundleClass.intersectionNumber_eq_zero_of_eq_comp κ f f' I.subschemeι
    hf'_comp.symm ht₀ (LineBundleClass.mk ℒ)]

/-- For a `0`-dimensional proper variety `X` over `K`, any model metric on an invertible sheaf `L`
is automatically continuously semipositive. -/
theorem isContinuousSemipositive_of_varietyDim_eq_zero {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [hX : X.IsProperVarietyOver K] [IsIntegral X] {L : InvertibleSheaf X}
    {m : ContinuousMetric K L} (hm : IsModelMetric K m) (h0 : X.varietyDim K = 0) :
    IsContinuousSemipositive K m := by
  have : IsProper (X ↘ Spec (.of K)) := hX.toIsProper
  obtain ⟨k, hk, 𝒳, _, _, j, h𝒳, ℒ, e, hind⟩ :=
    exists_integral_algebraicModelMetric K hm
  exact isContinuousSemipositive_of_isVerticallyNefOver K hk hind
    (isVerticallyNefOver_of_varietyDim_eq_zero K h𝒳 h0 ℒ)

/-- Locally globally semipositive metrics pull back along any `K`-morphism `φ : Y ⟶ X` from
an integral proper `K`-variety `Y` to a `K`-scheme `X` with compact analytification. -/
theorem IsLocallyGloballySemipositive.pullback {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)]
    [IsIntegral Y] [IsProper (Y ↘ Spec (.of K))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsLocallyGloballySemipositive K m) :
    IsLocallyGloballySemipositive K (m.pullback φ) := by
  refine (isLocallyGloballySemipositive_iff K (m.pullback φ)).mpr ⟨inferInstance, fun q ↦ ?_⟩
  obtain ⟨V, mp, hopen, hpV, hsp, heq⟩ :=
    ((isLocallyGloballySemipositive_iff K m).mp hm).2 (φ.berkovichMap K q)
  refine ⟨φ.berkovichMap K ⁻¹' V, mp.pullback φ,
    hopen.preimage (φ.berkovichMap K).continuous, hpV, ?_, fun q' hq' ↦ ?_⟩
  · exact _root_.AlgebraicGeometry.IsContinuousSemipositive.pullback_of_algebraic
      φ (fun h ↦ h.pullback φ) hsp
  · rw [ContinuousMetric.relPotential_pullback, ContinuousMap.comp_apply]
    exact heq (φ.berkovichMap K q') hq'

end LocalNefBase

end AlgebraicGeometry
