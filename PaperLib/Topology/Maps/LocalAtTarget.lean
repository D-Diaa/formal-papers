module

public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Topology.Maps.Proper.LocalAtTarget

import Mathlib.Topology.WithTopology
import TauCeti.Topology.Maps.OpenQuotient

/-!
# Target and Source Locality for Quotient, Closed, and Proper Maps

This module bridges and extends `Mathlib.Topology.LocalAtTarget` and
`TauCeti.Topology.Maps.Proper.LocalAtTarget` across four directions:

1. **Restriction to closed subsets of the target**: complementing
   `Topology.IsCoinducing.restrictPreimage_of_isOpen` and
   `Topology.IsQuotientMap.restrictPreimage_isOpen`, coinducing maps and quotient maps remain
   coinducing and quotient maps upon restricting to the preimage of any closed subset of the
   target.
2. **Target locality over open covers and open neighborhoods**: surjectivity and injectivity can be
   checked on restrictions over any open cover of the target without topological assumptions on the
   domain; for a continuous map `f : X → Y`, `Topology.IsCoinducing`, `Topology.IsQuotientMap`, and
   `IsOpenQuotientMap` are local on the target both for indexed open covers and for pointwise open
   neighborhoods (paralleling `TopologicalSpace.IsOpenCover.isProperMap_iff_restrictPreimage` and
   `Continuous.isProperMap_of_locally`).
3. **Source locality over open covers and finite closed covers**: continuity is local on the source
   for open covers (`TopologicalSpace.IsOpenCover.continuous_iff_comp`), and `Continuous`,
   `IsClosedMap`, and `IsProperMap` are all local on the source for finite closed covers of
   arbitrary topological spaces without any separation axioms.
4. **Sharpness counterexamples on nontrivial carriers**:
   - Without global continuity of `f`, every restriction of the identity bijection
     `indiscreteToDiscreteInt : WithTopology ℤ ⊤ → ℤ` over the discrete singleton open cover
     `singletonOpenInt` is a homeomorphism (and hence proper, open quotient, and quotient), while
     the global map is discontinuous and not proper.
   - Without finiteness of the source closed cover, the decaying map `invNatAbsSucc : ℤ → ℝ`
     (`n ↦ 1 / (|n| + 1)`) is continuous and restricts to a proper map on every member of the
     locally finite closed singleton cover `n ↦ {n}`, yet is neither a closed map nor a proper map.

## Main declarations

- `Topology.IsCoinducing.restrictPreimage_of_isClosed`,
  `Topology.IsQuotientMap.restrictPreimage_isClosed`: closed-subset target restriction for
  coinducing maps and quotient maps.
- `TopologicalSpace.IsOpenCover.surjective_iff_restrictPreimage`,
  `TopologicalSpace.IsOpenCover.injective_iff_restrictPreimage`: set-theoretic target locality over
  an open cover.
- `TopologicalSpace.IsOpenCover.isCoinducing_iff_restrictPreimage`,
  `TopologicalSpace.IsOpenCover.isQuotientMap_iff_restrictPreimage`,
  `TopologicalSpace.IsOpenCover.isOpenQuotientMap_iff_restrictPreimage`,
  `TopologicalSpace.IsOpenCover.isProperMap_iff_continuous_and_restrictPreimage`: target open-cover
  locality for coinducing, quotient, open quotient, and proper maps.
- `Continuous.isCoinducing_of_locally`, `Continuous.isQuotientMap_of_locally`,
  `Continuous.isOpenQuotientMap_of_locally`: pointwise target-neighborhood criteria for continuous
  maps.
- `TopologicalSpace.IsOpenCover.continuous_iff_comp`: open-cover source locality for continuity.
- `continuous_iff_comp_of_finite_isClosed_iUnion_eq_univ`,
  `isClosedMap_iff_comp_of_finite_isClosed_iUnion_eq_univ`,
  `isProperMap_iff_comp_of_finite_isClosed_iUnion_eq_univ`: finite closed-cover source locality for
  continuous, closed, and proper maps without separation hypotheses.
- `singletonOpenInt`, `singletonOpenInt_def`, `coe_singletonOpenInt`, `mem_singletonOpenInt`,
  `isOpenCover_singletonOpenInt`, `indiscreteToDiscreteInt`, `indiscreteToDiscreteInt_def`,
  `indiscreteToDiscreteInt_apply`, `isHomeomorph_restrictPreimage_indiscreteToDiscreteInt`,
  `isProperMap_restrictPreimage_indiscreteToDiscreteInt`,
  `isOpenQuotientMap_restrictPreimage_indiscreteToDiscreteInt`,
  `isQuotientMap_restrictPreimage_indiscreteToDiscreteInt`,
  `not_continuous_indiscreteToDiscreteInt`, `not_isProperMap_indiscreteToDiscreteInt`,
  `exists_isOpenCover_isHomeomorph_restrictPreimage_not_continuous`,
  `exists_isOpenCover_isProperMap_restrictPreimage_not_isProperMap`: target continuity sharpness
  witnesses on `WithTopology ℤ ⊤ → ℤ`.
- `invNatAbsSucc`, `invNatAbsSucc_def`, `invNatAbsSucc_apply`, `invNatAbsSucc_pos`,
  `locallyFinite_singleton_int`, `continuous_invNatAbsSucc`,
  `isProperMap_invNatAbsSucc_comp_singleton`, `not_isClosedMap_invNatAbsSucc`,
  `not_isProperMap_invNatAbsSucc`,
  `exists_locallyFinite_isClosed_cover_isProperMap_comp_not_isClosedMap`: source finiteness
  sharpness witnesses on `ℤ → ℝ`.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

/-! ### Restriction to closed subsets of the target -/

section RestrictClosed

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `f : X → Y` is coinducing and `s ⊆ Y` is closed, then the restriction
`s.restrictPreimage f : f ⁻¹' s → s` is coinducing. -/
theorem Topology.IsCoinducing.restrictPreimage_of_isClosed {f : X → Y} (hf : IsCoinducing f)
    {s : Set Y} (hs : IsClosed s) : IsCoinducing (s.restrictPreimage f) := by
  refine .of_isClosed_preimage_iff_isClosed fun t ↦ ?_
  rw [hs.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed, ← hf.isClosed_preimage,
    (hs.preimage hf.continuous).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    image_val_preimage_restrictPreimage]

/-- If `f : X → Y` is a quotient map and `s ⊆ Y` is closed, then the restriction
`s.restrictPreimage f : f ⁻¹' s → s` is a quotient map. -/
theorem Topology.IsQuotientMap.restrictPreimage_isClosed {f : X → Y} (hf : IsQuotientMap f)
    {s : Set Y} (hs : IsClosed s) : IsQuotientMap (s.restrictPreimage f) :=
  (isQuotientMap_iff _).2
    ⟨hf.isCoinducing.restrictPreimage_of_isClosed hs, hf.surjective.restrictPreimage s⟩

end RestrictClosed

/-! ### Target locality over open covers and open neighborhoods -/

section SetTheoreticLocalAtTarget

variable {X Y ι : Type*} [TopologicalSpace Y] {f : X → Y} {U : ι → Opens Y}

/-- Surjectivity of a map `f : X → Y` can be checked on restrictions over any open cover of `Y`,
without any topological structure on `X`. -/
theorem TopologicalSpace.IsOpenCover.surjective_iff_restrictPreimage (hU : IsOpenCover U) :
    Function.Surjective f ↔ ∀ i, Function.Surjective ((U i : Set Y).restrictPreimage f) :=
  surjective_iff_surjective_of_iUnion_eq_univ hU.iSup_set_eq_univ

/-- Injectivity of a map `f : X → Y` can be checked on restrictions over any open cover of `Y`,
without any topological structure on `X`. -/
theorem TopologicalSpace.IsOpenCover.injective_iff_restrictPreimage (hU : IsOpenCover U) :
    Function.Injective f ↔ ∀ i, Function.Injective ((U i : Set Y).restrictPreimage f) :=
  injective_iff_injective_of_iUnion_eq_univ hU.iSup_set_eq_univ

end SetTheoreticLocalAtTarget

section TopologicalLocalAtTarget

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {U : ι → Opens Y}

/-- A continuous map `f : X → Y` is coinducing if and only if its restrictions over an open cover
of `Y` are coinducing. -/
theorem TopologicalSpace.IsOpenCover.isCoinducing_iff_restrictPreimage
    (hU : IsOpenCover U) (hf : Continuous f) :
    IsCoinducing f ↔ ∀ i, IsCoinducing ((U i : Set Y).restrictPreimage f) := by
  refine ⟨fun h i ↦ h.restrictPreimage_of_isOpen (U i).isOpen,
    fun H ↦ .of_isOpen_preimage_iff_isOpen fun s ↦ ⟨fun hfs ↦ ?_, fun hs ↦ hs.preimage hf⟩⟩
  rw [hU.isOpen_iff_coe_preimage]
  intro i
  rw [← (H i).isOpen_preimage]
  exact hfs.preimage continuous_subtype_val

/-- A continuous map `f : X → Y` is a quotient map if and only if its restrictions over an open
cover of `Y` are quotient maps. -/
theorem TopologicalSpace.IsOpenCover.isQuotientMap_iff_restrictPreimage
    (hU : IsOpenCover U) (hf : Continuous f) :
    IsQuotientMap f ↔ ∀ i, IsQuotientMap ((U i : Set Y).restrictPreimage f) := by
  simp_rw [isQuotientMap_iff, forall_and, ← hU.isCoinducing_iff_restrictPreimage hf,
    ← hU.surjective_iff_restrictPreimage]

/-- A continuous map `f : X → Y` is an open quotient map if and only if its restrictions over an
open cover of `Y` are open quotient maps. -/
theorem TopologicalSpace.IsOpenCover.isOpenQuotientMap_iff_restrictPreimage
    (hU : IsOpenCover U) (hf : Continuous f) :
    IsOpenQuotientMap f ↔ ∀ i, IsOpenQuotientMap ((U i : Set Y).restrictPreimage f) := by
  simp_rw [IsOpenQuotientMap.iff_isOpenMap_isQuotientMap, forall_and]
  exact and_congr hU.isOpenMap_iff_restrictPreimage (hU.isQuotientMap_iff_restrictPreimage hf)

/-- Without assuming continuity in advance, a map `f : X → Y` is proper if and only if `f` is
continuous and its restrictions over an open cover of `Y` are proper. -/
theorem TopologicalSpace.IsOpenCover.isProperMap_iff_continuous_and_restrictPreimage
    (hU : IsOpenCover U) :
    IsProperMap f ↔ Continuous f ∧ ∀ i, IsProperMap ((U i : Set Y).restrictPreimage f) :=
  ⟨fun hf ↦ ⟨hf.continuous, (hU.isProperMap_iff_restrictPreimage hf.continuous).mp hf⟩,
    fun ⟨hf, h⟩ ↦ (hU.isProperMap_iff_restrictPreimage hf).mpr h⟩

/-- A continuous map `f : X → Y` is coinducing if every target point admits an open neighborhood
over which the restriction of `f` is coinducing. -/
theorem Continuous.isCoinducing_of_locally (hf : Continuous f)
    (h : ∀ y : Y, ∃ V : Opens Y, y ∈ V ∧ IsCoinducing ((V : Set Y).restrictPreimage f)) :
    IsCoinducing f := by
  choose V hy hV using h
  exact ((IsOpenCover.of_sets (fun y ↦ (V y).isOpen)
    (iUnion_eq_univ_iff.2 fun y ↦ ⟨y, hy y⟩)).isCoinducing_iff_restrictPreimage hf).2 hV

/-- A continuous map `f : X → Y` is a quotient map if every target point admits an open
neighborhood over which the restriction of `f` is a quotient map. -/
theorem Continuous.isQuotientMap_of_locally (hf : Continuous f)
    (h : ∀ y : Y, ∃ V : Opens Y, y ∈ V ∧ IsQuotientMap ((V : Set Y).restrictPreimage f)) :
    IsQuotientMap f := by
  choose V hy hV using h
  exact ((IsOpenCover.of_sets (fun y ↦ (V y).isOpen)
    (iUnion_eq_univ_iff.2 fun y ↦ ⟨y, hy y⟩)).isQuotientMap_iff_restrictPreimage hf).2 hV

/-- A continuous map `f : X → Y` is an open quotient map if every target point admits an open
neighborhood over which the restriction of `f` is an open quotient map. -/
theorem Continuous.isOpenQuotientMap_of_locally (hf : Continuous f)
    (h : ∀ y : Y, ∃ V : Opens Y, y ∈ V ∧ IsOpenQuotientMap ((V : Set Y).restrictPreimage f)) :
    IsOpenQuotientMap f := by
  choose V hy hV using h
  exact ((IsOpenCover.of_sets (fun y ↦ (V y).isOpen)
    (iUnion_eq_univ_iff.2 fun y ↦ ⟨y, hy y⟩)).isOpenQuotientMap_iff_restrictPreimage hf).2 hV

end TopologicalLocalAtTarget

/-! ### Source locality over open covers and finite closed covers -/

section OpenCoverLocalAtSource

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {U : ι → Opens X}

/-- Continuity of `f : X → Y` is local on the source over any open cover of `X`. -/
theorem TopologicalSpace.IsOpenCover.continuous_iff_comp (hU : IsOpenCover U) :
    Continuous f ↔ ∀ i, Continuous (f ∘ ((↑) : U i → X)) := by
  refine ⟨fun hf i ↦ hf.comp continuous_subtype_val, fun hf ↦ continuous_def.2 fun V hV ↦ ?_⟩
  rw [hU.isOpen_iff_coe_preimage]
  exact fun i ↦ hV.preimage (hf i)

end OpenCoverLocalAtSource

section FiniteClosedCoverLocalAtSource

variable {X Y : Type*} {ι : Sort*} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]
  {C : ι → Set X} {f : X → Y}

private lemma isClosed_iff_coe_preimage_of_finite_isClosed_iUnion_eq_univ
    (hC : ∀ i, IsClosed (C i)) (hcov : ⋃ i, C i = Set.univ) {s : Set X} :
    IsClosed s ↔ ∀ i, IsClosed ((↑) ⁻¹' s : Set (C i)) := by
  refine ⟨fun hs i ↦ hs.preimage continuous_subtype_val, fun hs ↦ ?_⟩
  have hsub (i : ι) : IsClosed (C i ∩ s) := by
    rw [← Subtype.image_preimage_coe]
    exact (hC i).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp (hs i)
  have heq : (⋃ i, C i ∩ s) = s := by
    rw [← iUnion_inter, hcov, univ_inter]
  exact heq ▸ isClosed_iUnion_of_finite hsub

/-- Over a finite closed cover `⋃ i, C i = Set.univ` of an arbitrary topological space `X`, a map
`f : X → Y` is continuous if and only if its restriction `f ∘ (↑)` to each `C i` is continuous. -/
theorem continuous_iff_comp_of_finite_isClosed_iUnion_eq_univ
    (hC : ∀ i, IsClosed (C i)) (hcov : ⋃ i, C i = Set.univ) :
    Continuous f ↔ ∀ i, Continuous (f ∘ ((↑) : C i → X)) := by
  refine ⟨fun hf i ↦ hf.comp continuous_subtype_val,
    fun hf ↦ continuous_iff_isClosed.2 fun s hs ↦ ?_⟩
  rw [isClosed_iff_coe_preimage_of_finite_isClosed_iUnion_eq_univ hC hcov]
  exact fun i ↦ hs.preimage (hf i)

/-- Over a finite closed cover `⋃ i, C i = Set.univ` of an arbitrary topological space `X`, a map
`f : X → Y` is a closed map if and only if its restriction `f ∘ (↑)` to each `C i` is a closed map.
No separation axioms are needed on `X` or `Y`. -/
theorem isClosedMap_iff_comp_of_finite_isClosed_iUnion_eq_univ
    (hC : ∀ i, IsClosed (C i)) (hcov : ⋃ i, C i = Set.univ) :
    IsClosedMap f ↔ ∀ i, IsClosedMap (f ∘ ((↑) : C i → X)) := by
  refine ⟨fun hf i ↦ hf.comp (hC i).isClosedEmbedding_subtypeVal.isClosedMap, fun hf s hs ↦ ?_⟩
  have himg : f '' s = ⋃ i, (f ∘ ((↑) : C i → X)) '' ((↑) ⁻¹' s) := by
    calc
      f '' s = f '' ((⋃ i, C i) ∩ s) := by rw [hcov, univ_inter]
      _ = f '' (⋃ i, C i ∩ s) := by rw [iUnion_inter]
      _ = ⋃ i, f '' (C i ∩ s) := image_iUnion
      _ = ⋃ i, (f ∘ ((↑) : C i → X)) '' ((↑) ⁻¹' s) := by
        simp_rw [image_comp, Subtype.image_preimage_coe]
  rw [himg]
  exact isClosed_iUnion_of_finite fun i ↦ hf i _ (hs.preimage continuous_subtype_val)

/-- Over a finite closed cover `⋃ i, C i = Set.univ` of an arbitrary topological space `X`, a map
`f : X → Y` is proper if and only if its restriction `f ∘ (↑)` to each `C i` is proper.
No separation axioms are needed on `X` or `Y`. -/
theorem isProperMap_iff_comp_of_finite_isClosed_iUnion_eq_univ
    (hC : ∀ i, IsClosed (C i)) (hcov : ⋃ i, C i = Set.univ) :
    IsProperMap f ↔ ∀ i, IsProperMap (f ∘ ((↑) : C i → X)) := by
  refine ⟨fun hf i ↦ hf.comp (hC i).isProperMap_subtypeVal, fun hf ↦ ?_⟩
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨(continuous_iff_comp_of_finite_isClosed_iUnion_eq_univ hC hcov).2
      (fun i ↦ (hf i).continuous),
    (isClosedMap_iff_comp_of_finite_isClosed_iUnion_eq_univ hC hcov).2
      (fun i ↦ (hf i).isClosedMap),
    fun y ↦ ?_⟩
  have hfib : f ⁻¹' {y} = ⋃ i, ((↑) : C i → X) '' ((f ∘ ((↑) : C i → X)) ⁻¹' {y}) := by
    calc
      f ⁻¹' {y} = (⋃ i, C i) ∩ f ⁻¹' {y} := by rw [hcov, univ_inter]
      _ = ⋃ i, C i ∩ f ⁻¹' {y} := iUnion_inter _ _
      _ = ⋃ i, ((↑) : C i → X) '' ((f ∘ ((↑) : C i → X)) ⁻¹' {y}) := by
        simp_rw [preimage_comp, Subtype.image_preimage_coe]
  rw [hfib]
  exact isCompact_iUnion fun i ↦
    ((hf i).isCompact_preimage isCompact_singleton).image continuous_subtype_val

end FiniteClosedCoverLocalAtSource

/-! ### Sharpness counterexamples on nontrivial carriers -/

section TargetContinuitySharpness

/-- The bundled singleton open subset `{n}` of the discrete space `ℤ`. -/
def singletonOpenInt (n : ℤ) : Opens ℤ :=
  ⟨{n}, isOpen_discrete {n}⟩

/-- Explicit definition formula for `singletonOpenInt`. -/
theorem singletonOpenInt_def (n : ℤ) : singletonOpenInt n = ⟨{n}, isOpen_discrete {n}⟩ :=
  rfl

/-- The underlying set of `singletonOpenInt n` is `{n}`. -/
@[simp, grind =]
theorem coe_singletonOpenInt (n : ℤ) : (singletonOpenInt n : Set ℤ) = {n} :=
  rfl

/-- An integer `m` belongs to `singletonOpenInt n` if and only if `m = n`. -/
@[simp, grind =]
theorem mem_singletonOpenInt {m n : ℤ} : m ∈ singletonOpenInt n ↔ m = n :=
  Iff.rfl

/-- The singleton open sets `{n}` (`n : ℤ`) form an open cover of discrete `ℤ`. -/
theorem isOpenCover_singletonOpenInt : IsOpenCover singletonOpenInt :=
  IsOpenCover.of_sets (fun n ↦ isOpen_discrete {n}) (iUnion_eq_univ_iff.2 fun n ↦ ⟨n, rfl⟩)

/-- The identity bijection from `ℤ` equipped with the indiscrete topology `⊤` to `ℤ` equipped with
its standard discrete topology. -/
def indiscreteToDiscreteInt : WithTopology ℤ ⊤ → ℤ :=
  WithTopology.ofTopology

/-- Explicit definition formula for `indiscreteToDiscreteInt`. -/
theorem indiscreteToDiscreteInt_def :
    indiscreteToDiscreteInt = WithTopology.ofTopology :=
  rfl

/-- Evaluation of `indiscreteToDiscreteInt` unwraps `WithTopology.ofTopology`. -/
@[simp, grind =]
theorem indiscreteToDiscreteInt_apply (x : WithTopology ℤ ⊤) :
    indiscreteToDiscreteInt x = x.ofTopology :=
  rfl

/-- Over each singleton open `singletonOpenInt n` of discrete `ℤ`, the preimage restriction of
`indiscreteToDiscreteInt` is a bijection between one-point spaces and hence a homeomorphism. -/
theorem isHomeomorph_restrictPreimage_indiscreteToDiscreteInt (n : ℤ) :
    IsHomeomorph ((singletonOpenInt n : Set ℤ).restrictPreimage indiscreteToDiscreteInt) := by
  have hsub : Subsingleton (indiscreteToDiscreteInt ⁻¹' (singletonOpenInt n : Set ℤ)) :=
    (coe_singletonOpenInt n ▸ subsingleton_singleton.preimage
      (WithTopology.ofTopology_injective ⊤)).coe_sort
  rw [isHomeomorph_iff_isEmbedding_surjective]
  exact ⟨.of_subsingleton _, (WithTopology.ofTopology_surjective ⊤).restrictPreimage _⟩

/-- Every restriction of `indiscreteToDiscreteInt` over `singletonOpenInt n` is proper. -/
theorem isProperMap_restrictPreimage_indiscreteToDiscreteInt (n : ℤ) :
    IsProperMap ((singletonOpenInt n : Set ℤ).restrictPreimage indiscreteToDiscreteInt) :=
  (isHomeomorph_restrictPreimage_indiscreteToDiscreteInt n).isProperMap

/-- Every restriction of `indiscreteToDiscreteInt` over `singletonOpenInt n` is an open quotient
map. -/
theorem isOpenQuotientMap_restrictPreimage_indiscreteToDiscreteInt (n : ℤ) :
    IsOpenQuotientMap ((singletonOpenInt n : Set ℤ).restrictPreimage indiscreteToDiscreteInt) :=
  (isHomeomorph_restrictPreimage_indiscreteToDiscreteInt n).isOpenQuotientMap

/-- Every restriction of `indiscreteToDiscreteInt` over `singletonOpenInt n` is a quotient map. -/
theorem isQuotientMap_restrictPreimage_indiscreteToDiscreteInt (n : ℤ) :
    IsQuotientMap ((singletonOpenInt n : Set ℤ).restrictPreimage indiscreteToDiscreteInt) :=
  (isHomeomorph_restrictPreimage_indiscreteToDiscreteInt n).isQuotientMap

/-- The bijection `indiscreteToDiscreteInt : WithTopology ℤ ⊤ → ℤ` is not globally continuous. -/
theorem not_continuous_indiscreteToDiscreteInt : ¬ Continuous indiscreteToDiscreteInt := by
  intro hc
  have hop : IsOpen (indiscreteToDiscreteInt ⁻¹' ({0} : Set ℤ)) :=
    (isOpen_discrete {0}).preimage hc
  rw [WithTopology.isOpen_iff ⊤, TopologicalSpace.isOpen_top_iff] at hop
  rcases hop with hemp | huniv
  · exact notMem_empty (0 : ℤ) (hemp ▸ rfl)
  · have h1 : (1 : ℤ) ∈ WithTopology.toTopology ⊤ ⁻¹' (indiscreteToDiscreteInt ⁻¹' ({0} : Set ℤ)) :=
      huniv ▸ mem_univ 1
    exact Int.one_ne_zero h1

/-- Despite every restriction over `singletonOpenInt` being proper, `indiscreteToDiscreteInt` is
not proper. -/
theorem not_isProperMap_indiscreteToDiscreteInt : ¬ IsProperMap indiscreteToDiscreteInt := by
  rw [isOpenCover_singletonOpenInt.isProperMap_iff_continuous_and_restrictPreimage]
  exact fun h ↦ not_continuous_indiscreteToDiscreteInt h.1

/-- Target continuity sharpness witness: there exist nontrivial topological spaces `X` and `Y`, an
open cover `U` of `Y`, and a map `f : X → Y` whose restriction over every `U i` is a homeomorphism
(and hence an open quotient map and a quotient map), yet `f` is not continuous. -/
theorem exists_isOpenCover_isHomeomorph_restrictPreimage_not_continuous :
    ∃ (X Y ι : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : Nontrivial X)
      (_ : Nontrivial Y) (U : ι → Opens Y) (f : X → Y),
      IsOpenCover U ∧
        (∀ i, IsHomeomorph ((U i : Set Y).restrictPreimage f)) ∧
        (∀ i, IsOpenQuotientMap ((U i : Set Y).restrictPreimage f)) ∧
        (∀ i, IsQuotientMap ((U i : Set Y).restrictPreimage f)) ∧
        ¬ Continuous f :=
  ⟨WithTopology ℤ ⊤, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    singletonOpenInt, indiscreteToDiscreteInt, isOpenCover_singletonOpenInt,
    isHomeomorph_restrictPreimage_indiscreteToDiscreteInt,
    isOpenQuotientMap_restrictPreimage_indiscreteToDiscreteInt,
    isQuotientMap_restrictPreimage_indiscreteToDiscreteInt,
    not_continuous_indiscreteToDiscreteInt⟩

/-- Target continuity sharpness corollary for `IsProperMap`: without global continuity of `f`,
`TopologicalSpace.IsOpenCover.isProperMap_iff_restrictPreimage` fails even when every restriction
over an open cover of the target is proper. -/
theorem exists_isOpenCover_isProperMap_restrictPreimage_not_isProperMap :
    ∃ (X Y ι : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : Nontrivial X)
      (_ : Nontrivial Y) (U : ι → Opens Y) (f : X → Y),
      IsOpenCover U ∧
        (∀ i, IsProperMap ((U i : Set Y).restrictPreimage f)) ∧
        ¬ IsProperMap f :=
  ⟨WithTopology ℤ ⊤, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    singletonOpenInt, indiscreteToDiscreteInt, isOpenCover_singletonOpenInt,
    isProperMap_restrictPreimage_indiscreteToDiscreteInt,
    not_isProperMap_indiscreteToDiscreteInt⟩

end TargetContinuitySharpness

section SourceFinitenessSharpness

/-- The decaying map `n ↦ 1 / ((n.natAbs : ℝ) + 1)` from discrete `ℤ` into `ℝ`, whose denominator
is bounded below by `1` at every integer. -/
noncomputable def invNatAbsSucc : ℤ → ℝ :=
  fun n ↦ 1 / ((n.natAbs : ℝ) + 1)

/-- Explicit definition formula for `invNatAbsSucc`. -/
theorem invNatAbsSucc_def : invNatAbsSucc = fun n : ℤ ↦ 1 / ((n.natAbs : ℝ) + 1) :=
  rfl

/-- Simp-normal-form evaluation of `invNatAbsSucc` at `n : ℤ`. -/
@[simp, grind =]
theorem invNatAbsSucc_apply (n : ℤ) : invNatAbsSucc n = ((n.natAbs : ℝ) + 1)⁻¹ :=
  one_div _

/-- Every value of `invNatAbsSucc` is strictly positive. -/
theorem invNatAbsSucc_pos (n : ℤ) : 0 < invNatAbsSucc n := by
  rw [invNatAbsSucc_apply]
  positivity

/-- The closed singleton cover `n ↦ {n}` of discrete `ℤ` is locally finite. -/
theorem locallyFinite_singleton_int : LocallyFinite (fun n : ℤ ↦ ({n} : Set ℤ)) := by
  intro m
  refine ⟨{m}, (isOpen_discrete {m}).mem_nhds rfl, (finite_singleton m).subset ?_⟩
  rintro n ⟨k, rfl : k = n, hk : k = m⟩
  exact hk

/-- The map `invNatAbsSucc : ℤ → ℝ` is globally continuous because `ℤ` is discrete. -/
theorem continuous_invNatAbsSucc : Continuous invNatAbsSucc :=
  continuous_of_discreteTopology

/-- On every singleton `{n}` (`n : ℤ`), the restriction of `invNatAbsSucc` is proper. -/
theorem isProperMap_invNatAbsSucc_comp_singleton (n : ℤ) :
    IsProperMap (invNatAbsSucc ∘ ((↑) : ({n} : Set ℤ) → ℤ)) :=
  (continuous_invNatAbsSucc.comp continuous_subtype_val).isProperMap

/-- The map `invNatAbsSucc : ℤ → ℝ` is not a closed map because its range accumulates at `0`
without containing `0`. -/
theorem not_isClosedMap_invNatAbsSucc : ¬ IsClosedMap invNatAbsSucc := by
  intro hcl
  have hrange : IsClosed (Set.range invNatAbsSucc) := hcl.isClosed_range
  have hcl0 : (0 : ℝ) ∈ closure (Set.range invNatAbsSucc) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨k, hk⟩ := exists_nat_gt u⁻¹
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hval : invNatAbsSucc (k : ℤ) = ((k : ℝ) + 1)⁻¹ := by
      simp only [invNatAbsSucc_apply, Int.natAbs_natCast]
    have hlt : invNatAbsSucc (k : ℤ) < u := by
      rw [hval, inv_lt_comm₀ hk1 hu]
      linarith
    exact ⟨invNatAbsSucc (k : ℤ),
      hlu ⟨lt_trans hl (invNatAbsSucc_pos (k : ℤ)), hlt⟩, mem_range_self (k : ℤ)⟩
  obtain ⟨n, hn⟩ := hrange.closure_eq ▸ hcl0
  exact (invNatAbsSucc_pos n).ne' hn

/-- The map `invNatAbsSucc : ℤ → ℝ` is not proper. -/
theorem not_isProperMap_invNatAbsSucc : ¬ IsProperMap invNatAbsSucc :=
  fun h ↦ not_isClosedMap_invNatAbsSucc h.isClosedMap

/-- Source finiteness sharpness witness: there exist nontrivial topological spaces `X` and `Y`, a
locally finite closed cover `C` of `X`, and a continuous map `f : X → Y` whose restriction to every
`C i` is proper, yet `f` is neither a closed map nor a proper map. -/
theorem exists_locallyFinite_isClosed_cover_isProperMap_comp_not_isClosedMap :
    ∃ (X Y ι : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : Nontrivial X)
      (_ : Nontrivial Y) (C : ι → Set X) (f : X → Y),
      LocallyFinite C ∧
        (∀ i, IsClosed (C i)) ∧
        (⋃ i, C i = Set.univ) ∧
        Continuous f ∧
        (∀ i, IsProperMap (f ∘ ((↑) : C i → X))) ∧
        ¬ IsClosedMap f ∧
        ¬ IsProperMap f :=
  ⟨ℤ, ℝ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    fun n : ℤ ↦ {n}, invNatAbsSucc, locallyFinite_singleton_int,
    fun _ ↦ isClosed_discrete _, iUnion_eq_univ_iff.2 fun n ↦ ⟨n, rfl⟩,
    continuous_invNatAbsSucc, isProperMap_invNatAbsSucc_comp_singleton,
    not_isClosedMap_invNatAbsSucc, not_isProperMap_invNatAbsSucc⟩

end SourceFinitenessSharpness

end
