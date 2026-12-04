module

public import Mathlib.Topology.CantorBendixson
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Cantor-Bendixson Derivatives, Rank, and Scattered Compacta

This file develops reusable Cantor-Bendixson derivative and rank theory on top of
`Mathlib.Topology.CantorBendixson`, `Mathlib.Topology.DerivedSet`, `Mathlib.Topology.Perfect`,
and `Mathlib.Topology.MetricSpace.Perfect`, proved under standard Lean axioms.

## Main declarations

### Isolated points and functoriality of Cantor-Bendixson derivatives
* `PaperLib.CantorBendixson.mem_relDerivedSet_iff_not_isOpen_singleton`: a point of `s` lies in
  `relDerivedSet s` if and only if it is not isolated in the subspace `s`.
* `PaperLib.CantorBendixson.isOpen_singleton_subspace_iff`: characterization of isolated points of
  `s` via ambient open neighborhoods.
* `PaperLib.CantorBendixson.relDerivedSet_eq_sdiff_isolated`: `relDerivedSet s` is `s` minus its
  isolated points.
* `PaperLib.CantorBendixson.isClosed_preimage_relDerivedSet`: `relDerivedSet s` is closed in the
  subspace `s`.
* `PaperLib.CantorBendixson.isOpen_singleton_subspace_of_subset`: isolated points of a superset
  remain isolated in any subset containing them.
* `PaperLib.Topology.IsEmbedding.image_relDerivedSet`,
  `PaperLib.Topology.IsEmbedding.image_iteratedDerivedSet`,
  `PaperLib.Topology.IsEmbedding.image_perfectKernel`: topological embeddings commute with relative
  derived sets, transfinite Cantor-Bendixson derivatives, and perfect kernels.
* `PaperLib.Topology.IsOpenEmbedding.preimage_relDerivedSet`,
  `PaperLib.Topology.IsOpenEmbedding.preimage_iteratedDerivedSet`,
  `PaperLib.Topology.IsOpenEmbedding.preimage_perfectKernel`: open embeddings commute with preimages
  of relative derived sets, transfinite derivatives, and perfect kernels.
* `PaperLib.CantorBendixson.image_val_relDerivedSet_univ`,
  `PaperLib.CantorBendixson.image_val_iteratedDerivedSet_univ`,
  `PaperLib.CantorBendixson.image_val_perfectKernel_univ`: subspace specializations of embedding
  invariance.
* `PaperLib.Homeomorph.image_relDerivedSet`, `PaperLib.Homeomorph.relDerivedSetHomeomorph`,
  `PaperLib.Homeomorph.relDerivedSetSubspaceHomeomorph`,
  `PaperLib.Homeomorph.image_iteratedDerivedSet`, `PaperLib.Homeomorph.image_perfectKernel`:
  homeomorphism invariance and induced homeomorphisms on derived subspaces.

### Cantor-Bendixson rank
* `PaperLib.CantorBendixson.cbRank`: the Cantor-Bendixson rank `sInf {a | sᵈ[a + 1] = sᵈ[a]}` of a
  subset `s` of a topological space.
* `PaperLib.CantorBendixson.cbRank_def`,
  `PaperLib.CantorBendixson.iteratedDerivedSet_cbRank_succ`,
  `PaperLib.CantorBendixson.cbRank_le_iff`, `PaperLib.CantorBendixson.lt_cbRank_iff`,
  `PaperLib.CantorBendixson.cbRank_eq_iff`,
  `PaperLib.CantorBendixson.perfectKernel_eq_iteratedDerivedSet_cbRank`,
  `PaperLib.CantorBendixson.iteratedDerivedSet_eq_perfectKernel_of_le`,
  `PaperLib.CantorBendixson.iteratedDerivedSet_nonempty_of_lt_cbRank`,
  `PaperLib.CantorBendixson.cbRank_eq_zero_iff`, `PaperLib.CantorBendixson.cbRank_empty`,
  `PaperLib.CantorBendixson.cbRank_singleton`, `PaperLib.Topology.IsEmbedding.cbRank_image`,
  `PaperLib.CantorBendixson.cbRank_subtype_univ`, `PaperLib.Homeomorph.cbRank_image`,
  `PaperLib.CantorBendixson.cbRank_le_of_iteratedDerivedSet_empty`,
  `PaperLib.CantorBendixson.cbRank_eq_of_empty_of_forall_lt_nonempty`.

### Countability and compact scattered sets
* `PaperLib.CantorBendixson.countable_of_isClosed_of_perfectKernel_eq_empty`,
  `PaperLib.CantorBendixson.perfectKernel_eq_empty_of_isClosed_of_countable`,
  `PaperLib.CantorBendixson.countable_iff_perfectKernel_eq_empty`: a closed subset of a Polish
  space is countable if and only if its perfect kernel is empty.
* `PaperLib.CantorBendixson.not_isSuccLimit_cbRank_of_isCompact`,
  `PaperLib.CantorBendixson.cbRank_eq_zero_or_exists_succ_of_isCompact`: a compact closed subset
  with empty perfect kernel cannot have a limit ordinal Cantor-Bendixson rank.

### Domain-authentic witnesses
* `PaperLib.CantorBendixson.cbRank_univ_natBool`: the Cantor space `ℕ → Bool` has
  Cantor-Bendixson rank `0`.
* `PaperLib.CantorBendixson.cbRank_singleton_zero_real`: the singleton `{0} ⊆ ℝ` has
  Cantor-Bendixson rank `1`.
* `PaperLib.CantorBendixson.cbRank_harmonic_zero`: `{0} ∪ {1 / (n + 1) | n : ℕ} ⊆ ℝ` has
  Cantor-Bendixson rank `2`.

## References
* Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer-Verlag, 1995, DOI `10.1007/978-1-4612-4190-4`.
* Ryszard Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
* R. Daniel Mauldin, *The boundedness of the Cantor-Bendixson order of some analytic sets*,
  Pacific Journal of Mathematics 74 (1978), 167–177, DOI `10.2140/pjm.1978.74.167`.
-/

public section

open Filter Set Topology
open scoped CantorBendixson Topology

universe u v

namespace PaperLib

namespace CantorBendixson

/-! ### Isolated points and relative derived sets -/

section Isolated

variable {X : Type u} [TopologicalSpace X]

/-- A point of a subset `s` belongs to `relDerivedSet s` if and only if its singleton is not open
in the subspace topology on `s`. -/
theorem mem_relDerivedSet_iff_not_isOpen_singleton {s : Set X} {x : s} :
    (x : X) ∈ relDerivedSet s ↔ ¬ IsOpen ({x} : Set s) := by
  rw [relDerivedSet_apply, mem_inter_iff, and_iff_left x.2, mem_derivedSet,
    accPt_principal_iff_nhdsWithin, isOpen_singleton_iff_punctured_nhds,
    nhds_ne_subtype_eq_bot_iff, ← nhdsWithin_inter', ← sdiff_eq_compl_inter, neBot_iff]

/-- A singleton `{x}` in a subspace `s` is open if and only if there is an ambient open set whose
intersection with `s` equals `{(x : X)}`. -/
theorem isOpen_singleton_subspace_iff {s : Set X} {x : s} :
    IsOpen ({x} : Set s) ↔ ∃ U : Set X, IsOpen U ∧ U ∩ s = {(x : X)} := by
  rw [isOpen_induced_iff]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext y
    constructor
    · rintro ⟨hyU, hys⟩
      have hy : (⟨y, hys⟩ : s) ∈ (Subtype.val : s → X) ⁻¹' U := hyU
      rw [h, mem_singleton_iff] at hy
      exact congrArg Subtype.val hy
    · rintro rfl
      have hx : x ∈ (Subtype.val : s → X) ⁻¹' U := by rw [h]; rfl
      exact ⟨hx, x.2⟩
  · ext ⟨y, hys⟩
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hyU
      have hy : y ∈ U ∩ s := ⟨hyU, hys⟩
      rw [h, mem_singleton_iff] at hy
      exact Subtype.ext hy
    · intro hyx
      have hx : (x : X) ∈ U ∩ s := by rw [h]; rfl
      have hy : y = (x : X) := congrArg Subtype.val hyx
      rw [hy]
      exact hx.1

/-- The relative derived set of `s` is obtained from `s` by removing the points that are isolated
in the subspace `s`. -/
theorem relDerivedSet_eq_sdiff_isolated (s : Set X) :
    relDerivedSet s = s \ Subtype.val '' {x : s | IsOpen ({x} : Set s)} := by
  ext y
  by_cases hys : y ∈ s
  · let x : s := ⟨y, hys⟩
    have hmem : y ∈ Subtype.val '' {z : s | IsOpen ({z} : Set s)} ↔ IsOpen ({x} : Set s) := by
      constructor
      · rintro ⟨z, hz, hzy⟩
        have hzx : z = x := Subtype.ext hzy
        rwa [← hzx]
      · intro hx
        exact ⟨x, hx, rfl⟩
    change (x : X) ∈ relDerivedSet s ↔ _
    rw [mem_relDerivedSet_iff_not_isOpen_singleton, Set.mem_sdiff, and_iff_right hys, hmem]
  · simp [hys]

/-- The relative derived set `relDerivedSet s` is closed in the subspace topology on `s`. -/
theorem isClosed_preimage_relDerivedSet (s : Set X) :
    IsClosed ((Subtype.val : s → X) ⁻¹' relDerivedSet s) := by
  rw [← isOpen_compl_iff]
  have hcompl : ((Subtype.val : s → X) ⁻¹' relDerivedSet s)ᶜ =
      ⋃ x ∈ {z : s | IsOpen ({z} : Set s)}, ({x} : Set s) := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_relDerivedSet_iff_not_isOpen_singleton, not_not,
      mem_iUnion, mem_ofPred_eq, mem_singleton_iff, exists_prop]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨_, hi, hxi⟩ ↦ hxi ▸ hi⟩
  rw [hcompl]
  exact isOpen_biUnion fun x hx ↦ hx

/-- If a point of `s ⊆ t` is isolated in `t`, then it is isolated in `s`. -/
theorem isOpen_singleton_subspace_of_subset {s t : Set X} (hst : s ⊆ t) {x : s}
    (hx : IsOpen ({(⟨x.1, hst x.2⟩ : t)} : Set t)) : IsOpen ({x} : Set s) := by
  by_contra hnot
  have hmem : (x : X) ∈ relDerivedSet s := mem_relDerivedSet_iff_not_isOpen_singleton.mpr hnot
  have hmemt : ((⟨x.1, hst x.2⟩ : t) : X) ∈ relDerivedSet t := relDerivedSet.monotone hst hmem
  exact mem_relDerivedSet_iff_not_isOpen_singleton.mp hmemt hx

end Isolated

/-! ### Embeddings, open embeddings, subspaces, and homeomorphisms -/

section Functoriality

private lemma image_iInter_of_injective {ι : Sort*} [Nonempty ι] {α : Type v} {β : Type u}
    {f : α → β} (hf : Function.Injective f) (g : ι → Set α) :
    f '' ⋂ i, g i = ⋂ i, f '' g i := by
  refine subset_antisymm (image_iInter_subset g f) fun y hy ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x, _, rfl⟩ := (mem_iInter.mp hy) i₀
  refine ⟨x, mem_iInter.mpr fun i ↦ ?_, rfl⟩
  obtain ⟨x', hx', hxx'⟩ := (mem_iInter.mp hy) i
  rwa [← hf hxx']

/-- A topological embedding preserves accumulation points of images of sets. -/
private lemma accPt_image_iff_of_isEmbedding {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (hf : Topology.IsEmbedding f)
    (s : Set Y) (y : Y) :
    AccPt (f y) (𝓟 (f '' s)) ↔ AccPt y (𝓟 s) := by
  rw [accPt_principal_iff_nhdsWithin, accPt_principal_iff_nhdsWithin, ← image_singleton,
    ← Set.image_sdiff hf.injective, ← hf.map_nhdsWithin_eq, Filter.map_neBot_iff]

end Functoriality

end CantorBendixson

namespace Topology.IsEmbedding

/-- A topological embedding commutes with `relDerivedSet` under direct image. -/
theorem image_relDerivedSet {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (hf : Topology.IsEmbedding f)
    (s : Set Y) : f '' relDerivedSet s = relDerivedSet (f '' s) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hyacc, hys⟩, rfl⟩
    exact ⟨(CantorBendixson.accPt_image_iff_of_isEmbedding hf s y).mpr hyacc, ⟨y, hys, rfl⟩⟩
  · rintro ⟨hxacc, ⟨y, hys, rfl⟩⟩
    exact ⟨y, ⟨(CantorBendixson.accPt_image_iff_of_isEmbedding hf s y).mp hxacc, hys⟩, rfl⟩

/-- A topological embedding between spaces in the same universe commutes with every transfinite
Cantor-Bendixson derivative `sᵈ[a]`. -/
theorem image_iteratedDerivedSet {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (hf : Topology.IsEmbedding f)
    (s : Set Y) (a : Ordinal.{u}) : f '' sᵈ[a] = (f '' s)ᵈ[a] := by
  induction a using Ordinal.limitRecOn with
  | zero => simp only [iteratedDerivedSet_zero]
  | add_one a ih =>
    rw [iteratedDerivedSet_succ, iteratedDerivedSet_succ, ← ih, image_relDerivedSet hf]
  | limit a ha ih =>
    have hiio : ∀ {α : Type u} (g : Ordinal.{u} → Set α),
        (⋂ b < a, g b) = ⋂ b : Set.Iio a, g b.1 := fun _ ↦ by ext; simp
    rw [iteratedDerivedSet_limit ha, iteratedDerivedSet_limit ha, hiio, hiio]
    have : Nonempty (Set.Iio a) := ⟨⟨0, ha.bot_lt⟩⟩
    rw [CantorBendixson.image_iInter_of_injective hf.injective]
    refine iInter_congr fun b ↦ ih b.1 b.2

/-- A topological embedding between spaces in the same universe commutes with `perfectKernel` under
direct image. -/
theorem image_perfectKernel {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (hf : Topology.IsEmbedding f)
    (s : Set Y) : f '' perfectKernel s = perfectKernel (f '' s) := by
  obtain ⟨a, ha⟩ := iteratedDerivedSet_mem_fixedPoints s
  have hfix : (f '' s)ᵈ[a] ∈ Function.fixedPoints relDerivedSet := by
    rw [Function.mem_fixedPoints_iff, ← image_iteratedDerivedSet hf, ← image_relDerivedSet hf,
      Function.mem_fixedPoints_iff.mp ha]
  rw [perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints ha,
    perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints hfix,
    image_iteratedDerivedSet hf]

end Topology.IsEmbedding

namespace Topology.IsOpenEmbedding

/-- An open embedding commutes with `relDerivedSet` under preimage. -/
theorem preimage_relDerivedSet {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (hf : Topology.IsOpenEmbedding f)
    (t : Set X) : f ⁻¹' relDerivedSet t = relDerivedSet (f ⁻¹' t) := by
  ext y
  simp only [mem_preimage, relDerivedSet_apply, mem_inter_iff, mem_derivedSet,
    ← Filter.comap_principal, hf.accPt_comap_iff]

/-- An open embedding between spaces in the same universe commutes with every transfinite
Cantor-Bendixson derivative `tᵈ[a]` under preimage. -/
theorem preimage_iteratedDerivedSet {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (hf : Topology.IsOpenEmbedding f)
    (t : Set X) (a : Ordinal.{u}) : f ⁻¹' tᵈ[a] = (f ⁻¹' t)ᵈ[a] := by
  induction a using Ordinal.limitRecOn with
  | zero => simp only [iteratedDerivedSet_zero]
  | add_one a ih =>
    rw [iteratedDerivedSet_succ, iteratedDerivedSet_succ, ← ih, preimage_relDerivedSet hf]
  | limit a ha ih =>
    rw [iteratedDerivedSet_limit ha, iteratedDerivedSet_limit ha]
    simp only [preimage_iInter]
    refine iInter₂_congr fun b hb ↦ ih b hb

/-- An open embedding between spaces in the same universe commutes with `perfectKernel` under
preimage. -/
theorem preimage_perfectKernel {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (hf : Topology.IsOpenEmbedding f)
    (t : Set X) : f ⁻¹' perfectKernel t = perfectKernel (f ⁻¹' t) := by
  obtain ⟨a, ha⟩ := iteratedDerivedSet_mem_fixedPoints t
  have hfix : (f ⁻¹' t)ᵈ[a] ∈ Function.fixedPoints relDerivedSet := by
    rw [Function.mem_fixedPoints_iff, ← preimage_iteratedDerivedSet hf,
      ← preimage_relDerivedSet hf, Function.mem_fixedPoints_iff.mp ha]
  rw [perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints ha,
    perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints hfix,
    preimage_iteratedDerivedSet hf]

end Topology.IsOpenEmbedding

namespace CantorBendixson

/-- The image of the intrinsic relative derived set of a subspace `s` under `Subtype.val` equals
`relDerivedSet s`. -/
theorem image_val_relDerivedSet_univ {X : Type u} [TopologicalSpace X] (s : Set X) :
    Subtype.val '' relDerivedSet (Set.univ : Set s) = relDerivedSet s := by
  simpa using PaperLib.Topology.IsEmbedding.image_relDerivedSet
    _root_.Topology.IsEmbedding.subtypeVal (Set.univ : Set s)

/-- The image of the `a`-th intrinsic Cantor-Bendixson derivative of a subspace `s` under
`Subtype.val` equals `sᵈ[a]`. -/
theorem image_val_iteratedDerivedSet_univ {X : Type u} [TopologicalSpace X] (s : Set X)
    (a : Ordinal.{u}) : Subtype.val '' (Set.univ : Set s)ᵈ[a] = sᵈ[a] := by
  simpa using PaperLib.Topology.IsEmbedding.image_iteratedDerivedSet
    _root_.Topology.IsEmbedding.subtypeVal (Set.univ : Set s) a

/-- The image of the intrinsic perfect kernel of a subspace `s` under `Subtype.val` equals
`perfectKernel s`. -/
theorem image_val_perfectKernel_univ {X : Type u} [TopologicalSpace X] (s : Set X) :
    Subtype.val '' _root_.perfectKernel (Set.univ : Set s) = _root_.perfectKernel s := by
  simpa using PaperLib.Topology.IsEmbedding.image_perfectKernel
    _root_.Topology.IsEmbedding.subtypeVal (Set.univ : Set s)

end CantorBendixson

namespace Homeomorph

/-- A homeomorphism commutes with `relDerivedSet` under direct image. -/
theorem image_relDerivedSet {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (s : Set X) :
    e '' relDerivedSet s = relDerivedSet (e '' s) :=
  PaperLib.Topology.IsEmbedding.image_relDerivedSet e.isEmbedding s

/-- A homeomorphism `e : X ≃ₜ Y` restricts to a homeomorphism between the relative derived
subspaces `relDerivedSet s` and `relDerivedSet (e '' s)`. -/
@[expose]
def relDerivedSetSubspaceHomeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (s : Set X) :
    relDerivedSet s ≃ₜ relDerivedSet (e '' s) :=
  e.subtype fun x ↦ by
    rw [← image_relDerivedSet e s, e.injective.mem_set_image]

theorem relDerivedSetSubspaceHomeomorph_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (s : Set X) (x : relDerivedSet s) :
    ((relDerivedSetSubspaceHomeomorph e s x : relDerivedSet (e '' s)) : Y) = e x :=
  rfl

theorem relDerivedSetSubspaceHomeomorph_symm_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (s : Set X)
    (y : relDerivedSet (e '' s)) :
    (((relDerivedSetSubspaceHomeomorph e s).symm y : relDerivedSet s) : X) = e.symm y :=
  rfl

/-- A homeomorphism `e : X ≃ₜ Y` restricts to a homeomorphism between the ambient derived spaces
`relDerivedSet (Set.univ : Set X)` and `relDerivedSet (Set.univ : Set Y)`. -/
@[expose]
def relDerivedSetHomeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    relDerivedSet (_root_.Set.univ : Set X) ≃ₜ relDerivedSet (_root_.Set.univ : Set Y) :=
  e.subtype fun x ↦ by
    have h := image_relDerivedSet e (_root_.Set.univ : Set X)
    rw [Set.image_univ, e.range_coe] at h
    rw [← h, e.injective.mem_set_image]

theorem relDerivedSetHomeomorph_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (x : relDerivedSet (_root_.Set.univ : Set X)) :
    ((relDerivedSetHomeomorph e x : relDerivedSet (_root_.Set.univ : Set Y)) : Y) = e x :=
  rfl

theorem relDerivedSetHomeomorph_symm_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (y : relDerivedSet (_root_.Set.univ : Set Y)) :
    (((relDerivedSetHomeomorph e).symm y : relDerivedSet (_root_.Set.univ : Set X)) : X) =
      e.symm y :=
  rfl

/-- A homeomorphism between spaces in the same universe commutes with every transfinite
Cantor-Bendixson derivative `sᵈ[a]`. -/
theorem image_iteratedDerivedSet {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (s : Set X) (a : Ordinal.{u}) :
    e '' sᵈ[a] = (e '' s)ᵈ[a] :=
  PaperLib.Topology.IsEmbedding.image_iteratedDerivedSet e.isEmbedding s a

/-- A homeomorphism between spaces in the same universe commutes with `perfectKernel` under direct
image. -/
theorem image_perfectKernel {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (s : Set X) :
    e '' perfectKernel s = perfectKernel (e '' s) :=
  PaperLib.Topology.IsEmbedding.image_perfectKernel e.isEmbedding s

end Homeomorph

namespace CantorBendixson

/-! ### Cantor-Bendixson rank -/

section Rank

variable {X : Type u} [TopologicalSpace X]

/-- The Cantor-Bendixson rank of a subset `s` of a topological space, defined as the least ordinal
`a` at which the iterated relative derived-set sequence stabilizes (`sᵈ[a + 1] = sᵈ[a]`). -/
@[expose]
noncomputable def cbRank (s : Set X) : Ordinal.{u} :=
  sInf {a : Ordinal.{u} | sᵈ[a + 1] = sᵈ[a]}

/-- Definitional unfolding of `cbRank`. -/
theorem cbRank_def (s : Set X) :
    cbRank s = sInf {a : Ordinal.{u} | sᵈ[a + 1] = sᵈ[a]} :=
  rfl

private lemma stabilizing_nonempty (s : Set X) :
    {a : Ordinal.{u} | sᵈ[a + 1] = sᵈ[a]}.Nonempty := by
  obtain ⟨a, ha⟩ := _root_.iteratedDerivedSet_mem_fixedPoints s
  refine ⟨a, ?_⟩
  change sᵈ[a + 1] = sᵈ[a]
  rw [_root_.iteratedDerivedSet_succ, Function.mem_fixedPoints_iff.mp ha]

/-- The iterated relative derived-set sequence stabilizes at `cbRank s`. -/
theorem iteratedDerivedSet_cbRank_succ (s : Set X) :
    sᵈ[cbRank s + 1] = sᵈ[cbRank s] :=
  csInf_mem (stabilizing_nonempty s)

/-- The perfect kernel of `s` is attained at stage `cbRank s`. -/
theorem perfectKernel_eq_iteratedDerivedSet_cbRank (s : Set X) :
    _root_.perfectKernel s = sᵈ[cbRank s] :=
  _root_.perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints
    (_root_.mem_fixedPoints_of_iteratedDerivedSet_succ_eq (iteratedDerivedSet_cbRank_succ s))

/-- Every iterated relative derived set at or beyond `cbRank s` equals `perfectKernel s`. -/
theorem iteratedDerivedSet_eq_perfectKernel_of_le {s : Set X} {a : Ordinal.{u}}
    (h : cbRank s ≤ a) : sᵈ[a] = _root_.perfectKernel s := by
  refine subset_antisymm ?_ (_root_.perfectKernel_subset_iteratedDerivedSet s a)
  rw [perfectKernel_eq_iteratedDerivedSet_cbRank]
  exact _root_.iteratedDerivedSet_antitone s h

/-- The Cantor-Bendixson rank is at most `a` if and only if `sᵈ[a + 1] = sᵈ[a]`. -/
theorem cbRank_le_iff {s : Set X} {a : Ordinal.{u}} :
    cbRank s ≤ a ↔ sᵈ[a + 1] = sᵈ[a] := by
  refine ⟨fun h ↦ ?_, fun ha ↦ csInf_le' ha⟩
  rw [iteratedDerivedSet_eq_perfectKernel_of_le (h.trans (Order.le_succ a |>.trans_eq
    (Order.succ_eq_add_one a))), iteratedDerivedSet_eq_perfectKernel_of_le h]

/-- An ordinal `a` is strictly below `cbRank s` if and only if `sᵈ[a + 1] ≠ sᵈ[a]`. -/
theorem lt_cbRank_iff {s : Set X} {a : Ordinal.{u}} :
    a < cbRank s ↔ sᵈ[a + 1] ≠ sᵈ[a] := by
  rw [← not_le, cbRank_le_iff]

/-- Characterization of `cbRank s = a`: `s` stabilizes at `a` and at no strictly smaller ordinal. -/
theorem cbRank_eq_iff {s : Set X} {a : Ordinal.{u}} :
    cbRank s = a ↔ sᵈ[a + 1] = sᵈ[a] ∧ ∀ b < a, sᵈ[b + 1] ≠ sᵈ[b] := by
  constructor
  · rintro rfl
    exact ⟨iteratedDerivedSet_cbRank_succ s, fun b hb ↦ lt_cbRank_iff.mp hb⟩
  · rintro ⟨ha, hlt⟩
    exact le_antisymm (cbRank_le_iff.mpr ha)
      (le_of_not_gt fun h ↦ hlt _ h (iteratedDerivedSet_cbRank_succ s))

/-- Every iterated relative derived set strictly before `cbRank s` is nonempty. -/
theorem iteratedDerivedSet_nonempty_of_lt_cbRank {s : Set X} {a : Ordinal.{u}}
    (h : a < cbRank s) : (sᵈ[a]).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h0
  have hsucc : sᵈ[a + 1] = ∅ := by
    rw [_root_.iteratedDerivedSet_succ, h0]
    exact subset_empty_iff.mp relDerivedSet_subset
  exact lt_cbRank_iff.mp h (hsucc.trans h0.symm)

/-- A subset has Cantor-Bendixson rank `0` if and only if it is preperfect. -/
theorem cbRank_eq_zero_iff {s : Set X} : cbRank s = 0 ↔ Preperfect s := by
  rw [← nonpos_iff_eq_zero, cbRank_le_iff, _root_.iteratedDerivedSet_succ,
    _root_.iteratedDerivedSet_zero, eq_comm, preperfect_iff_eq_relDerivedSet]

/-- The empty set has Cantor-Bendixson rank `0`. -/
@[simp]
theorem cbRank_empty : cbRank (∅ : Set X) = 0 :=
  cbRank_eq_zero_iff.mpr fun _ h ↦ h.elim

/-- Every singleton `{x}` in a topological space has Cantor-Bendixson rank `1`. -/
theorem cbRank_singleton (x : X) : cbRank ({x} : Set X) = 1 := by
  have hrel : relDerivedSet ({x} : Set X) = ∅ := by
    ext y
    simp only [relDerivedSet_apply, mem_inter_iff, mem_derivedSet, mem_singleton_iff,
      mem_empty_iff_false, iff_false, not_and]
    rintro hacc rfl
    rw [accPt_principal_iff_nhdsWithin, Set.sdiff_self, nhdsWithin_empty] at hacc
    exact hacc.ne rfl
  rw [cbRank_eq_iff]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rw [_root_.iteratedDerivedSet_succ, ← zero_add (1 : Ordinal.{u}),
      _root_.iteratedDerivedSet_succ, _root_.iteratedDerivedSet_zero, hrel]
    exact subset_empty_iff.mp relDerivedSet_subset
  · have hb0 : b = 0 := nonpos_iff_eq_zero.mp <|
      Order.le_of_lt_succ (b := (0 : Ordinal.{u})) (by simpa [Order.succ_eq_add_one] using hb)
    subst hb0
    rw [zero_add, ← zero_add (1 : Ordinal.{u}), _root_.iteratedDerivedSet_succ,
      _root_.iteratedDerivedSet_zero, hrel]
    exact (Set.singleton_ne_empty x).symm

end Rank

end CantorBendixson

namespace Topology.IsEmbedding

/-- A topological embedding between spaces in the same universe preserves `cbRank` under direct
image. -/
theorem cbRank_image {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : Topology.IsEmbedding f) (s : Set Y) :
    CantorBendixson.cbRank (f '' s) = CantorBendixson.cbRank s := by
  rw [CantorBendixson.cbRank_def, CantorBendixson.cbRank_def]
  congr 1
  ext a
  simp only [mem_ofPred_eq, ← image_iteratedDerivedSet hf, hf.injective.image_injective.eq_iff]

end Topology.IsEmbedding

namespace CantorBendixson

/-- The intrinsic Cantor-Bendixson rank of a subspace `s` equals the ambient Cantor-Bendixson
rank of `s`. -/
theorem cbRank_subtype_univ {X : Type u} [TopologicalSpace X] (s : Set X) :
    cbRank (Set.univ : Set s) = cbRank s := by
  have h := PaperLib.Topology.IsEmbedding.cbRank_image
    _root_.Topology.IsEmbedding.subtypeVal (Set.univ : Set s)
  simpa using h.symm

end CantorBendixson

namespace Homeomorph

/-- A homeomorphism between spaces in the same universe preserves `cbRank` under direct image. -/
theorem cbRank_image {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : Set X) : CantorBendixson.cbRank (e '' s) = CantorBendixson.cbRank s :=
  PaperLib.Topology.IsEmbedding.cbRank_image e.isEmbedding s

end Homeomorph

namespace CantorBendixson

section Rank

variable {X : Type u} [TopologicalSpace X]

/-- If the `a`-th iterated relative derived set of `s` is empty, then `cbRank s ≤ a`. -/
theorem cbRank_le_of_iteratedDerivedSet_empty {s : Set X} {a : Ordinal.{u}}
    (h0 : sᵈ[a] = ∅) : cbRank s ≤ a := by
  rw [cbRank_le_iff, _root_.iteratedDerivedSet_succ, h0]
  exact subset_empty_iff.mp relDerivedSet_subset

/-- If `sᵈ[a] = ∅` and `sᵈ[b]` is nonempty for every `b < a`, then `cbRank s = a`. -/
theorem cbRank_eq_of_empty_of_forall_lt_nonempty {s : Set X} {a : Ordinal.{u}}
    (h0 : sᵈ[a] = ∅) (hpos : ∀ b < a, (sᵈ[b]).Nonempty) : cbRank s = a := by
  refine le_antisymm (cbRank_le_of_iteratedDerivedSet_empty h0) ?_
  refine le_of_not_gt fun hlt ↦ ?_
  have hne : (sᵈ[cbRank s]).Nonempty := hpos _ hlt
  have hsub : sᵈ[cbRank s] ⊆ ∅ := by
    rw [← h0, ← perfectKernel_eq_iteratedDerivedSet_cbRank]
    exact _root_.perfectKernel_subset_iteratedDerivedSet s a
  exact hne.ne_empty (subset_empty_iff.mp hsub)

end Rank

/-! ### Countability characterization for closed subsets of Polish spaces -/

section PolishCountability

variable {X : Type u} [TopologicalSpace X]

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hg fun n ↦ !(g n n)
  have hkk : g k k = !(g k k) := congrFun hk k
  cases h : g k k <;> simp [h] at hkk

/-- A closed subset of a second-countable topological space whose perfect kernel is empty is
countable. -/
theorem countable_of_isClosed_of_perfectKernel_eq_empty [SecondCountableTopology X]
    {s : Set X} (hs : IsClosed s) (hker : _root_.perfectKernel s = ∅) : s.Countable := by
  by_contra hunc
  obtain ⟨D, hD, hDne, hDs⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hs hunc
  have hsub : D ⊆ ∅ := hker ▸ hD.subset_perfectKernel hDs
  exact hDne.ne_empty (subset_empty_iff.mp hsub)

/-- A countable closed subset of a Polish space has empty perfect kernel. -/
theorem perfectKernel_eq_empty_of_isClosed_of_countable [PolishSpace X]
    {s : Set X} (hs : IsClosed s) (hc : s.Countable) : _root_.perfectKernel s = ∅ := by
  by_contra hne
  have hne' : (_root_.perfectKernel s).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨f, hrange, _, hinj⟩ := (_root_.perfect_perfectKernel hs).exists_nat_bool_injection hne'
  have hrc : (Set.range f).Countable := hc.mono (hrange.trans (_root_.perfectKernel_subset s))
  have hcb : Countable (Set.range f) := hrc.to_subtype
  have hinj' : Function.Injective (Set.rangeFactorization f) :=
    fun a b h ↦ hinj (congrArg Subtype.val h)
  exact not_countable_nat_bool (Function.Injective.countable hinj')

/-- A closed subset of a Polish space is countable if and only if its perfect kernel is empty. -/
theorem countable_iff_perfectKernel_eq_empty [PolishSpace X]
    {s : Set X} (hs : IsClosed s) : s.Countable ↔ _root_.perfectKernel s = ∅ :=
  ⟨perfectKernel_eq_empty_of_isClosed_of_countable hs,
    countable_of_isClosed_of_perfectKernel_eq_empty hs⟩

end PolishCountability

/-! ### Compact scattered sets -/

section CompactScattered

variable {X : Type u} [TopologicalSpace X]

/-- A compact closed subset whose perfect kernel is empty cannot have a limit ordinal
Cantor-Bendixson rank. -/
theorem not_isSuccLimit_cbRank_of_isCompact {s : Set X}
    (hcomp : IsCompact s) (hclosed : IsClosed s) (hker : _root_.perfectKernel s = ∅) :
    ¬ Order.IsSuccLimit (cbRank s) := by
  intro hlim
  have : Nonempty (Set.Iio (cbRank s)) := ⟨⟨0, hlim.bot_lt⟩⟩
  have hdir : Directed (· ⊇ ·) (fun b : Set.Iio (cbRank s) ↦ sᵈ[b.1]) := by
    intro b₁ b₂
    refine ⟨⟨max b₁.1 b₂.1, mem_Iio.mpr (max_lt b₁.2 b₂.2)⟩, ?_, ?_⟩
    · exact _root_.iteratedDerivedSet_antitone s (le_max_left b₁.1 b₂.1)
    · exact _root_.iteratedDerivedSet_antitone s (le_max_right b₁.1 b₂.1)
  have hne : ∀ b : Set.Iio (cbRank s), (sᵈ[b.1]).Nonempty :=
    fun b ↦ iteratedDerivedSet_nonempty_of_lt_cbRank b.2
  have hcl : ∀ b : Set.Iio (cbRank s), IsClosed sᵈ[b.1] :=
    fun b ↦ _root_.isClosed_iteratedDerivedSet hclosed b.1
  have hcp : ∀ b : Set.Iio (cbRank s), IsCompact sᵈ[b.1] := fun b ↦
    hcomp.of_isClosed_subset (hcl b)
      (by simpa using _root_.iteratedDerivedSet_antitone s (zero_le : 0 ≤ b.1))
  have hinter : (⋂ b : Set.Iio (cbRank s), sᵈ[b.1]).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hdir hne hcp hcl
  have hiio : (⋂ b : Set.Iio (cbRank s), sᵈ[b.1]) = ⋂ b < cbRank s, sᵈ[b] := by ext; simp
  rw [hiio, ← _root_.iteratedDerivedSet_limit hlim, ← perfectKernel_eq_iteratedDerivedSet_cbRank,
    hker] at hinter
  exact hinter.ne_empty rfl

/-- A compact closed subset with empty perfect kernel has Cantor-Bendixson rank either `0` or a
successor ordinal `β + 1`. -/
theorem cbRank_eq_zero_or_exists_succ_of_isCompact {s : Set X}
    (hcomp : IsCompact s) (hclosed : IsClosed s) (hker : _root_.perfectKernel s = ∅) :
    cbRank s = 0 ∨ ∃ β : Ordinal.{u}, cbRank s = β + 1 := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit (cbRank s) with h0 | ⟨β, hβ⟩ | hlim
  · exact Or.inl h0
  · exact Or.inr ⟨β, by simpa [Order.succ_eq_add_one] using hβ.symm⟩
  · exact (not_isSuccLimit_cbRank_of_isCompact hcomp hclosed hker hlim).elim

end CompactScattered

/-! ### Domain-authentic witnesses -/

section Witnesses

/-- The Cantor space `ℕ → Bool` is perfect and therefore has Cantor-Bendixson rank `0`. -/
theorem cbRank_univ_natBool : cbRank (Set.univ : Set (ℕ → Bool)) = 0 := by
  rw [cbRank_eq_zero_iff, preperfect_iff_nhds]
  intro x _ U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hIt⟩ := hU
  let N : ℕ := I.sup id + 1
  have hN : ∀ i ∈ I, i ≠ N := fun i hi ↦
    ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  classical
  let y : ℕ → Bool := Function.update x N (!x N)
  refine ⟨y, ⟨hIt fun i hi ↦ ?_, trivial⟩, ?_⟩
  · have hyi : y i = x i := Function.update_of_ne (hN i hi) (!x N) x
    rw [hyi]
    exact mem_of_mem_nhds (ht i)
  · intro hyx
    have hval : y N = x N := congrFun hyx N
    simp only [y, Function.update_self] at hval
    cases hx : x N <;> simp [hx] at hval

/-- The singleton `{0} ⊆ ℝ` has Cantor-Bendixson rank `1`. -/
theorem cbRank_singleton_zero_real : cbRank ({0} : Set ℝ) = 1 :=
  cbRank_singleton (0 : ℝ)

/-- The compact scattered sequence `{0} ∪ {1 / (n + 1) | n : ℕ} ⊆ ℝ` has Cantor-Bendixson
rank `2`. -/
theorem cbRank_harmonic_zero :
    cbRank ({0} ∪ Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))) = 2 := by
  set s : Set ℝ := {0} ∪ Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
  have hrel : relDerivedSet s = {0} := by
    ext x
    constructor
    · rintro ⟨hacc, hxs⟩
      rw [mem_singleton_iff]
      rcases hxs with rfl | ⟨n, rfl⟩
      · rfl
      · exfalso
        let a : ℝ := 1 / ((n : ℝ) + 1)
        let lo : ℝ := 1 / ((n : ℝ) + 2)
        let hi : ℝ := a + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
        have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlo_lt : lo < a := by
          dsimp only [lo, a]
          rw [div_lt_div_iff₀ hpos2 hpos1]
          linarith
        have ha_lt : a < hi := by
          dsimp only [hi]
          linarith [show (0 : ℝ) < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) by positivity]
        have hmemU : Set.Ioo lo hi ∈ 𝓝 a := isOpen_Ioo.mem_nhds ⟨hlo_lt, ha_lt⟩
        obtain ⟨y, ⟨⟨hy_lo, hy_hi⟩, hys⟩, hne⟩ := accPt_iff_nhds.mp hacc _ hmemU
        rcases hys with rfl | ⟨m, rfl⟩
        · have hlo_pos : (0 : ℝ) < lo := by positivity
          linarith
        · rcases lt_trichotomy m n with hmn | rfl | hmn
          · have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmn
            have hnpos : (0 : ℝ) < (n : ℝ) := by
              have : 0 < n := Nat.zero_le m |>.trans_lt hmn
              exact_mod_cast this
            have h1 : hi < 1 / (n : ℝ) := by
              have hhi_eq : hi = ((n : ℝ) + 3) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
                dsimp only [hi, a]
                field_simp
                ring
              rw [hhi_eq, div_lt_div_iff₀ (by positivity) hnpos]
              nlinarith
            have h2 : 1 / (n : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) hm_le
            linarith
          · exact hne rfl
          · have hnm : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
              have : n + 2 ≤ m + 1 := Nat.succ_le_succ (Nat.succ_le_of_lt hmn)
              exact_mod_cast this
            have h1 : 1 / ((m : ℝ) + 1) ≤ lo :=
              one_div_le_one_div_of_le hpos2 hnm
            linarith
    · rintro rfl
      refine ⟨?_, Or.inl rfl⟩
      rw [mem_derivedSet, accPt_iff_nhds]
      intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨1 / ((n : ℝ) + 1), ⟨hball ?_, Or.inr ⟨n, rfl⟩⟩, by positivity⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact hn
  have hs1 : sᵈ[1] = {0} := by
    rw [← zero_add (1 : Ordinal.{0}), _root_.iteratedDerivedSet_succ,
      _root_.iteratedDerivedSet_zero, hrel]
  have hs2 : sᵈ[2] = ∅ := by
    have h2 : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
    rw [h2, _root_.iteratedDerivedSet_succ, hs1]
    ext y
    simp only [relDerivedSet_apply, mem_inter_iff, mem_derivedSet, mem_singleton_iff,
      mem_empty_iff_false, iff_false, not_and]
    rintro hacc rfl
    rw [accPt_principal_iff_nhdsWithin, Set.sdiff_self, nhdsWithin_empty] at hacc
    exact hacc.ne rfl
  refine cbRank_eq_of_empty_of_forall_lt_nonempty hs2 fun b hb ↦ ?_
  have hb' : b < ((2 : ℕ) : Ordinal.{0}) := by simpa using hb
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hb'.trans (Ordinal.natCast_lt_omega0 2))
  have hk : k < 2 := by exact_mod_cast hb'
  interval_cases k
  · exact ⟨0, by simp [_root_.iteratedDerivedSet_zero, s]⟩
  · exact ⟨0, by simp [hs1]⟩

end Witnesses

end CantorBendixson

end PaperLib
