module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Maps.Basic
public import PaperLib.Topology.Constructions.Quotient.Saturation

import PaperLib.Topology.Constructions.Quotient.SaturatedSeparation

/-!
# Saturated Subsets and Topological Quotient Maps

A subset `S` of the domain `X` of a map `π : X → Y` is *`π`-saturated*
(`PaperLib.Set.IsSaturated π S`) when `S` is saturated with respect to the kernel equivalence
relation `Setoid.ker π` (unified with `PaperLib.Setoid.IsSaturated` from
`PaperLib.Topology.Constructions.Quotient.Saturation`), equivalently when `π ⁻¹' (π '' S) = S` or
when `S = π ⁻¹' T` for some subset `T ⊆ Y`. Saturated subsets form a complete Boolean subalgebra of
`Set X` under set operations, reflect membership and disjointness across direct images, commute
with binary intersections and set differences along `π`, and commute with complements when `π` is
surjective.

For maps between topological spaces, saturated subsets govern quotient topologies: a map
`π : X → Y` is a topological quotient map (`Topology.IsQuotientMap π`) if and only if `π` is
continuous, surjective, and sends every open (or every closed) `π`-saturated subset of `X` to an
open (respectively closed) subset of `Y`. Moreover, quotient maps restrict to quotient maps over
closed subsets of the target (complementing Mathlib's open-target restriction and
`PaperLib.Topology.Maps.LocalAtTarget`'s open-cover locality).

## Main definitions

* `PaperLib.Set.IsSaturated`: abbreviation `PaperLib.Setoid.IsSaturated (Setoid.ker π) S` asserting
  that `S : Set X` is closed under fibres of `π : X → Y`, with `PaperLib.Set.isSaturated_def` and
  `PaperLib.Set.isSaturated_iff`.
* `PaperLib.Set.realSqMap`: the real squaring map `x ↦ x ^ 2` used to construct concrete
  non-vacuity and non-tautology witnesses for `PaperLib.Set.IsSaturated`.

## Main results

* `PaperLib.Set.isSaturated_iff_preimage_image_eq`,
  `PaperLib.Set.IsSaturated.preimage_image_eq`,
  `PaperLib.Set.isSaturated_iff_exists_preimage`: preimage-image and fibre-pullback
  characterizations of saturated subsets (delegating to `PaperLib.Setoid.IsSaturated`).
* `PaperLib.Set.isSaturated_empty`, `PaperLib.Set.isSaturated_univ`,
  `PaperLib.Set.isSaturated_preimage`, `PaperLib.Set.IsSaturated.union`,
  `PaperLib.Set.IsSaturated.inter`, `PaperLib.Set.IsSaturated.compl`,
  `PaperLib.Set.IsSaturated.diff`, `PaperLib.Set.isSaturated_iUnion`,
  `PaperLib.Set.isSaturated_iInter`, `PaperLib.Set.isSaturated_biUnion`,
  `PaperLib.Set.isSaturated_biInter`, `PaperLib.Set.isSaturated_sUnion`,
  `PaperLib.Set.isSaturated_sInter`: closure of saturated subsets under Boolean and
  complete-lattice set operations.
* `PaperLib.Set.isSaturated_of_injective`, `PaperLib.Set.IsSaturated.of_comp`,
  `PaperLib.Set.isSaturated_comp_iff_of_injective`: saturation under injective maps and
  post-composition.
* `PaperLib.Set.IsSaturated.mem_image_iff`, `PaperLib.Set.IsSaturated.disjoint_image_iff`,
  `PaperLib.Set.IsSaturated.image_inter`, `PaperLib.Set.IsSaturated.image_diff`,
  `PaperLib.Set.IsSaturated.image_compl`: direct-image laws for saturated subsets.
* `PaperLib.Topology.isQuotientMap_iff_isOpen_image_isSaturated`,
  `PaperLib.Topology.isQuotientMap_iff_isClosed_image_isSaturated`,
  `PaperLib.Topology.IsQuotientMap.isOpen_image_iff_of_isSaturated`,
  `PaperLib.Topology.IsQuotientMap.isClosed_image_iff_of_isSaturated`: characterizations of
  topological quotient maps via open and closed saturated subsets.
* `PaperLib.Topology.IsQuotientMap.restrictPreimage_of_isClosed`: closed-target restriction
  (complementing Mathlib's `Topology.IsQuotientMap.restrictPreimage_isOpen`; see
  `PaperLib.Topology.Maps.LocalAtTarget` for open-cover target locality).
* `PaperLib.Set.realSqMap_def`, `PaperLib.Set.realSqMap_apply`,
  `PaperLib.Set.isSaturated_Icc_neg_one_one_realSqMap`,
  `PaperLib.Set.not_isSaturated_Icc_zero_one_realSqMap`,
  `PaperLib.Set.exists_nontrivial_isSaturated`,
  `PaperLib.Set.exists_nontrivial_not_isSaturated`: concrete witnesses on `ℝ` via `x ↦ x ^ 2`
  establishing non-vacuity and non-tautology of `PaperLib.Set.IsSaturated`.

## References

* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000 (ISBN 0-13-181629-2).
* N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley, 1966.
* R. Engelking, *General Topology*, Heldermann Verlag, 1989 (ISBN 3-88538-006-4).
* B. J. Day and G. M. Kelly, *On topological quotient maps preserved by pullbacks or products*,
  Math. Proc. Cambridge Philos. Soc. 67 (1970), 553–558 (DOI 10.1017/s0305004100045850).
-/

public section

namespace PaperLib.Set

open _root_.Set

section Saturated

variable {X Y : Type*} {π : X → Y} {S S₁ S₂ : Set X}

/-- A subset `S` of `X` is `π`-saturated with respect to a map `π : X → Y` if every fibre of `π`
meeting `S` is contained in `S`: defined as `PaperLib.Setoid.IsSaturated (Setoid.ker π) S`. -/
abbrev IsSaturated (π : X → Y) (S : Set X) : Prop :=
  PaperLib.Setoid.IsSaturated (Setoid.ker π) S

/-- Definitional unfolding of `PaperLib.Set.IsSaturated` onto `PaperLib.Setoid.IsSaturated`. -/
lemma isSaturated_def (π : X → Y) (S : Set X) :
    IsSaturated π S = PaperLib.Setoid.IsSaturated (Setoid.ker π) S :=
  rfl

/-- Pointwise fibre-invariance characterization of `PaperLib.Set.IsSaturated`. -/
lemma isSaturated_iff :
    IsSaturated π S ↔ ∀ ⦃x x' : X⦄, x ∈ S → π x' = π x → x' ∈ S := by
  rw [isSaturated_def, PaperLib.Setoid.isSaturated_iff]
  exact ⟨fun h _ _ hx hπ ↦ h (Setoid.ker_def.mpr (eq_comm.mp hπ)) hx,
    fun h _ _ hπ hx ↦ h hx (eq_comm.mp (Setoid.ker_def.mp hπ))⟩

/-- A subset `S` of `X` is `π`-saturated if and only if pulling back its direct image `π '' S`
along `π` recovers `S`. -/
lemma isSaturated_iff_preimage_image_eq :
    IsSaturated π S ↔ π ⁻¹' (π '' S) = S :=
  PaperLib.Setoid.isSaturated_ker_iff_preimage_image_eq π S

/-- If `S` is `π`-saturated, then the preimage of `π '' S` under `π` equals `S`. -/
lemma IsSaturated.preimage_image_eq (hS : IsSaturated π S) :
    π ⁻¹' (π '' S) = S :=
  PaperLib.Setoid.IsSaturated.preimage_image_of_ker hS

/-- A subset `S` of `X` is `π`-saturated if and only if `S` is the preimage under `π` of some
subset `T` of `Y`. -/
lemma isSaturated_iff_exists_preimage :
    IsSaturated π S ↔ ∃ T : Set Y, π ⁻¹' T = S :=
  PaperLib.Setoid.isSaturated_ker_iff_exists_preimage π S

/-- The empty subset of `X` is `π`-saturated for any map `π : X → Y`. -/
lemma isSaturated_empty (π : X → Y) : IsSaturated π (∅ : Set X) :=
  PaperLib.Setoid.isSaturated_empty (Setoid.ker π)

/-- The whole domain `Set.univ` is `π`-saturated for any map `π : X → Y`. -/
lemma isSaturated_univ (π : X → Y) : IsSaturated π (univ : Set X) :=
  PaperLib.Setoid.isSaturated_univ (Setoid.ker π)

/-- Every preimage `π ⁻¹' T` of a subset `T` of `Y` is `π`-saturated. -/
lemma isSaturated_preimage (π : X → Y) (T : Set Y) : IsSaturated π (π ⁻¹' T) :=
  PaperLib.Setoid.isSaturated_ker_preimage π T

/-- The union of two `π`-saturated subsets of `X` is `π`-saturated. -/
lemma IsSaturated.union (hS₁ : IsSaturated π S₁) (hS₂ : IsSaturated π S₂) :
    IsSaturated π (S₁ ∪ S₂) :=
  PaperLib.Setoid.IsSaturated.union hS₁ hS₂

/-- The intersection of two `π`-saturated subsets of `X` is `π`-saturated. -/
lemma IsSaturated.inter (hS₁ : IsSaturated π S₁) (hS₂ : IsSaturated π S₂) :
    IsSaturated π (S₁ ∩ S₂) :=
  PaperLib.Setoid.IsSaturated.inter hS₁ hS₂

/-- The complement of a `π`-saturated subset of `X` is `π`-saturated. -/
lemma IsSaturated.compl (hS : IsSaturated π S) : IsSaturated π Sᶜ :=
  PaperLib.Setoid.IsSaturated.compl hS

/-- The set difference of two `π`-saturated subsets of `X` is `π`-saturated. -/
lemma IsSaturated.diff (hS₁ : IsSaturated π S₁) (hS₂ : IsSaturated π S₂) :
    IsSaturated π (S₁ \ S₂) :=
  PaperLib.Setoid.IsSaturated.sdiff hS₁ hS₂

/-- Any indexed union of `π`-saturated subsets of `X` is `π`-saturated. -/
lemma isSaturated_iUnion {ι : Sort*} {F : ι → Set X} (hF : ∀ i, IsSaturated π (F i)) :
    IsSaturated π (⋃ i, F i) :=
  PaperLib.Setoid.isSaturated_iUnion (Setoid.ker π) hF

/-- Any indexed intersection of `π`-saturated subsets of `X` is `π`-saturated. -/
lemma isSaturated_iInter {ι : Sort*} {F : ι → Set X} (hF : ∀ i, IsSaturated π (F i)) :
    IsSaturated π (⋂ i, F i) :=
  PaperLib.Setoid.isSaturated_iInter (Setoid.ker π) hF

/-- Any bounded indexed union of `π`-saturated subsets of `X` is `π`-saturated. -/
lemma isSaturated_biUnion {ι : Type*} {I : Set ι} {F : ι → Set X}
    (hF : ∀ i ∈ I, IsSaturated π (F i)) :
    IsSaturated π (⋃ i ∈ I, F i) :=
  isSaturated_iUnion fun i ↦ isSaturated_iUnion fun hi ↦ hF i hi

/-- Any bounded indexed intersection of `π`-saturated subsets of `X` is `π`-saturated. -/
lemma isSaturated_biInter {ι : Type*} {I : Set ι} {F : ι → Set X}
    (hF : ∀ i ∈ I, IsSaturated π (F i)) :
    IsSaturated π (⋂ i ∈ I, F i) :=
  isSaturated_iInter fun i ↦ isSaturated_iInter fun hi ↦ hF i hi

/-- The union of any family of `π`-saturated subsets of `X` is `π`-saturated. -/
lemma isSaturated_sUnion {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, IsSaturated π A) :
    IsSaturated π (⋃₀ 𝒜) :=
  PaperLib.Setoid.isSaturated_sUnion (Setoid.ker π) h𝒜

/-- The intersection of any family of `π`-saturated subsets of `X` is `π`-saturated. -/
lemma isSaturated_sInter {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, IsSaturated π A) :
    IsSaturated π (⋂₀ 𝒜) :=
  PaperLib.Setoid.isSaturated_sInter (Setoid.ker π) h𝒜

/-- When `π : X → Y` is injective, every subset `S` of `X` is `π`-saturated. -/
lemma isSaturated_of_injective (hπ : Function.Injective π) (S : Set X) :
    IsSaturated π S :=
  fun _ _ heq hx ↦ hπ heq ▸ hx

/-- Any subset `S` saturated with respect to a composite `g ∘ π` is saturated with respect to
`π`. -/
lemma IsSaturated.of_comp {Z : Type*} {g : Y → Z} (hS : IsSaturated (g ∘ π) S) :
    IsSaturated π S :=
  PaperLib.Setoid.IsSaturated.anti (fun _ _ h ↦ congrArg g h) hS

/-- Post-composing `π` with an injective map `g : Y → Z` preserves and reflects saturation. -/
lemma isSaturated_comp_iff_of_injective {Z : Type*} {g : Y → Z} (hg : Function.Injective g) :
    IsSaturated (g ∘ π) S ↔ IsSaturated π S :=
  ⟨IsSaturated.of_comp, fun hS ↦ PaperLib.Setoid.IsSaturated.anti (fun _ _ h ↦ hg h) hS⟩

/-- For a `π`-saturated subset `S`, `π x` belongs to the image `π '' S` if and only if `x ∈ S`. -/
lemma IsSaturated.mem_image_iff {x : X} (hS : IsSaturated π S) :
    π x ∈ π '' S ↔ x ∈ S := by
  rw [← mem_preimage, IsSaturated.preimage_image_eq hS]

/-- If `S₁` is `π`-saturated, then the direct images `π '' S₁` and `π '' S₂` are disjoint if and
only if `S₁` and `S₂` are disjoint (without requiring `S₂` to be `π`-saturated). -/
lemma IsSaturated.disjoint_image_iff (hS₁ : IsSaturated π S₁) :
    Disjoint (π '' S₁) (π '' S₂) ↔ Disjoint S₁ S₂ :=
  PaperLib.Setoid.IsSaturated.disjoint_image_iff_of_ker hS₁

/-- If `S₁` is `π`-saturated, direct image along `π` distributes over `S₁ ∩ S₂` (without requiring
`S₂` to be `π`-saturated). -/
lemma IsSaturated.image_inter (hS₁ : IsSaturated π S₁) :
    π '' (S₁ ∩ S₂) = π '' S₁ ∩ π '' S₂ := by
  have hEq : S₁ ∩ S₂ = π ⁻¹' (π '' S₁) ∩ S₂ :=
    congrArg (· ∩ S₂) (IsSaturated.preimage_image_eq hS₁).symm
  rw [hEq, image_preimage_inter]

/-- If `S₂` is `π`-saturated, direct image along `π` distributes over the set difference `S₁ \ S₂`
(without requiring `S₁` to be `π`-saturated). -/
lemma IsSaturated.image_diff (hS₂ : IsSaturated π S₂) :
    π '' (S₁ \ S₂) = π '' S₁ \ π '' S₂ := by
  have hEq : S₁ \ S₂ = S₁ \ π ⁻¹' (π '' S₂) :=
    congrArg (S₁ \ ·) (IsSaturated.preimage_image_eq hS₂).symm
  rw [hEq, image_sdiff_preimage]

/-- If `S` is `π`-saturated and `π` is surjective, the direct image of `Sᶜ` under `π` equals the
complement `(π '' S)ᶜ`. -/
lemma IsSaturated.image_compl (hS : IsSaturated π S) (hπ : Function.Surjective π) :
    π '' Sᶜ = (π '' S)ᶜ := by
  have hcompl : Sᶜ = π ⁻¹' (π '' S)ᶜ := by
    rw [preimage_compl, IsSaturated.preimage_image_eq hS]
  rw [hcompl, hπ.image_preimage]

end Saturated

end PaperLib.Set

namespace PaperLib.Topology

open _root_.Topology PaperLib.Set _root_.Set

section QuotientSaturated

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} {U W : Set X}

/-- Under a topological quotient map `π : X → Y`, the image `π '' U` of a `π`-saturated subset `U`
is open in `Y` if and only if `U` is open in `X`. -/
theorem IsQuotientMap.isOpen_image_iff_of_isSaturated (hπ : IsQuotientMap π)
    (hU : IsSaturated π U) : IsOpen (π '' U) ↔ IsOpen U :=
  PaperLib.Setoid.IsSaturated.isOpen_image_iff hπ hU

/-- Under a topological quotient map `π : X → Y`, the image `π '' W` of a `π`-saturated subset `W`
is closed in `Y` if and only if `W` is closed in `X`. -/
theorem IsQuotientMap.isClosed_image_iff_of_isSaturated (hπ : IsQuotientMap π)
    (hW : IsSaturated π W) : IsClosed (π '' W) ↔ IsClosed W :=
  PaperLib.Setoid.IsSaturated.isClosed_image_iff hπ hW

/-- A map `π : X → Y` between topological spaces is a quotient map if and only if `π` is
continuous, surjective, and maps every open `π`-saturated subset of `X` to an open subset of `Y`. -/
theorem isQuotientMap_iff_isOpen_image_isSaturated :
    IsQuotientMap π ↔
      Continuous π ∧ Function.Surjective π ∧
        ∀ U : Set X, IsOpen U → IsSaturated π U → IsOpen (π '' U) := by
  constructor
  · intro hπ
    exact ⟨hπ.continuous, hπ.surjective,
      fun U hUo hUs ↦ (IsQuotientMap.isOpen_image_iff_of_isSaturated hπ hUs).mpr hUo⟩
  · rintro ⟨hcont, hsurj, himg⟩
    rw [isQuotientMap_iff]
    refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩, hsurj⟩
    · rw [← hsurj.image_preimage s]
      exact himg (π ⁻¹' s) hs (isSaturated_preimage π s)
    · exact hs.preimage hcont

/-- A map `π : X → Y` between topological spaces is a quotient map if and only if `π` is
continuous, surjective, and maps every closed `π`-saturated subset of `X` to a closed subset of
`Y`. -/
theorem isQuotientMap_iff_isClosed_image_isSaturated :
    IsQuotientMap π ↔
      Continuous π ∧ Function.Surjective π ∧
        ∀ W : Set X, IsClosed W → IsSaturated π W → IsClosed (π '' W) := by
  constructor
  · intro hπ
    exact ⟨hπ.continuous, hπ.surjective,
      fun W hWc hWs ↦ (IsQuotientMap.isClosed_image_iff_of_isSaturated hπ hWs).mpr hWc⟩
  · rintro ⟨hcont, hsurj, himg⟩
    rw [isQuotientMap_iff_isClosed]
    refine ⟨hsurj, fun s ↦ ⟨fun hs ↦ hs.preimage hcont, fun hs ↦ ?_⟩⟩
    rw [← hsurj.image_preimage s]
    exact himg (π ⁻¹' s) hs (isSaturated_preimage π s)

/-- Restricting a topological quotient map `π : X → Y` to the preimage `π ⁻¹' V → V` of a closed
subset `V` of `Y` yields a topological quotient map. -/
theorem IsQuotientMap.restrictPreimage_of_isClosed (hπ : IsQuotientMap π) {V : Set Y}
    (hV : IsClosed V) : IsQuotientMap (V.restrictPreimage π) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨hπ.surjective.restrictPreimage V, fun u ↦ ?_⟩
  rw [hV.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    ← hπ.isCoinducing.isClosed_preimage,
    (hV.preimage hπ.continuous).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    image_val_preimage_restrictPreimage]

end QuotientSaturated

end PaperLib.Topology

namespace PaperLib.Set

open _root_.Set

section Witnesses

/-- The real squaring map `x ↦ x ^ 2`, whose fibres over positive values are symmetric pairs
`{-a, a}`. -/
noncomputable def realSqMap (x : ℝ) : ℝ :=
  x ^ 2

/-- Function-level unfolding of `PaperLib.Set.realSqMap`. -/
lemma realSqMap_def : realSqMap = fun x : ℝ ↦ x ^ 2 := by
  rfl

/-- Pointwise evaluation of `PaperLib.Set.realSqMap`. -/
@[simp, grind =]
lemma realSqMap_apply (x : ℝ) : realSqMap x = x ^ 2 := by
  rfl

/-- The symmetric unit interval `[-1, 1]` in `ℝ` is saturated with respect to
`PaperLib.Set.realSqMap`. -/
theorem isSaturated_Icc_neg_one_one_realSqMap :
    IsSaturated realSqMap (Icc (-1 : ℝ) 1) := by
  intro x x' hsq hx
  rw [Setoid.ker_def, realSqMap_apply, realSqMap_apply, sq_eq_sq_iff_abs_eq_abs] at hsq
  exact abs_le.mp (hsq.symm.trans_le (abs_le.mpr hx))

/-- The asymmetric unit interval `[0, 1]` in `ℝ` is not saturated with respect to
`PaperLib.Set.realSqMap`, since `1 ∈ [0, 1]` and `(-1) ^ 2 = 1 ^ 2` whereas `-1 ∉ [0, 1]`. -/
theorem not_isSaturated_Icc_zero_one_realSqMap :
    ¬ IsSaturated realSqMap (Icc (0 : ℝ) 1) := by
  intro hsat
  have hmem : (-1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    hsat (by simp [Setoid.ker_def, realSqMap_apply]) ⟨zero_le_one, le_rfl⟩
  exact not_le_of_gt (neg_neg_of_pos zero_lt_one) hmem.1

/-- Non-vacuity witness for `PaperLib.Set.IsSaturated`: there exist nontrivial types `X` and `Y`, a
map `π : X → Y`, and a proper nonempty `π`-saturated subset `S` of `X`. -/
theorem exists_nontrivial_isSaturated :
    ∃ (X Y : Type) (π : X → Y) (S : Set X),
      Nontrivial X ∧ Nontrivial Y ∧ S.Nonempty ∧ S ≠ univ ∧ IsSaturated π S := by
  refine ⟨ℝ, ℝ, realSqMap, Icc (-1 : ℝ) 1, inferInstance, inferInstance,
    ⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩, ?_, isSaturated_Icc_neg_one_one_realSqMap⟩
  intro hEq
  have hmem : (2 : ℝ) ∈ Icc (-1 : ℝ) 1 := hEq.symm ▸ mem_univ (2 : ℝ)
  exact not_le_of_gt one_lt_two hmem.2

/-- Non-tautology witness for `PaperLib.Set.IsSaturated`: there exist nontrivial types `X` and `Y`,
a map `π : X → Y`, and a proper nonempty subset `S` of `X` that is not `π`-saturated. -/
theorem exists_nontrivial_not_isSaturated :
    ∃ (X Y : Type) (π : X → Y) (S : Set X),
      Nontrivial X ∧ Nontrivial Y ∧ S.Nonempty ∧ S ≠ univ ∧ ¬ IsSaturated π S := by
  refine ⟨ℝ, ℝ, realSqMap, Icc (0 : ℝ) 1, inferInstance, inferInstance,
    ⟨0, le_rfl, zero_le_one⟩, ?_, not_isSaturated_Icc_zero_one_realSqMap⟩
  intro hEq
  have hmem : (2 : ℝ) ∈ Icc (0 : ℝ) 1 := hEq.symm ▸ mem_univ (2 : ℝ)
  exact not_le_of_gt one_lt_two hmem.2

end Witnesses

end PaperLib.Set
