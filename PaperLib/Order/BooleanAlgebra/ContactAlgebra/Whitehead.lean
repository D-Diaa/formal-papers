module

public import PaperLib.Order.BooleanAlgebra.ContactAlgebra.Grzegorczyk
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Separation.Connected

import Mathlib.Order.Zorn

/-!
# Whitehead Abstractive Sets, Whitehead Points, and the Biacino–Gerla–Gruszczyński Theorem

This module develops Whitehead's point-free construction of spatial points via **abstractive sets**
in Boolean contact algebras (Whitehead 1929; Biacino–Gerla 1996; Gruszczyński–Pietruszczak 2008)
and proves the **Biacino–Gerla–Gruszczyński coincidence theorem** identifying Whitehead points and
Grzegorczyk points (`WhiteheadPoint C ≃ GrzPoint C`) in atomless ccc Boolean contact algebras
satisfying dense interpolation `(DV6)`, density `(DV7)`, and the connectedness axiom `(C5)`:

1. **Whitehead abstractive sets (`PaperLib.BooleanContactAlgebra.IsAbstractive`)**:
   nonempty `⊥`-free chains under `wellInsideOfContact C` (`≪`) with no `≤`-minimum element,
   total comparability `le_total`, strict descending predecessors `exists_lt` and
   `exists_wellInside`, atomless separation `exists_disjoint_wellInside_of_not_isAtom`, the
   inclusion `IsGRepresentative.isAbstractive` in atomless BCAs with `(DV7)`, and atomlessness of
   `TopologicalSpace.RegularOpen X` for Hausdorff spaces without isolated points
   (`PaperLib.TopologicalSpace.RegularOpen.forall_not_isAtom`).
2. **Covering, similarity, geometrical objects, and Whitehead points**:
   the mereological covering preorder `PaperLib.BooleanContactAlgebra.Covers`, similarity
   equivalence `PaperLib.BooleanContactAlgebra.IsSimilar`, the partially ordered quotient of
   geometrical objects `PaperLib.BooleanContactAlgebra.GeometricalObject`
   (`[A₁] ≤ [A₂] ↔ Covers A₂ A₁`), Whitehead representatives
   `PaperLib.BooleanContactAlgebra.IsWhiteheadRepresentative`, and Whitehead points
   `PaperLib.BooleanContactAlgebra.IsWhiteheadPoint` /
   `PaperLib.BooleanContactAlgebra.WhiteheadPoint` characterized as minimal geometrical objects
   (`isWhiteheadPoint_iff_minimal`), together with covering symmetry
   `IsGRepresentative.covers_symm` and `IsGRepresentative.isWhiteheadRepresentative`.
3. **$\omega$-abstractive sets, Biacino–Gerla–Gruszczyński coincidence, and Euclidean realization**:
   countable cofinal chains `PaperLib.BooleanContactAlgebra.IsOmegaAbstractive`, the non-tangential
   connectedness characterization `(C5) ↔ (C5*)`
   (`satisfiesConnectednessAxiom_iff_strict_lt_of_wellInside`), upgrade of $\omega$-abstractive
   W-representatives to G-representatives (`IsOmegaAbstractive.isGRepresentative_of_whitehead`),
   ccc cofinal chain extraction (`IsAbstractive.isOmegaAbstractive_of_hasCCC`), the coincidence
   theorem `isGRepresentative_iff_isWhiteheadRepresentative`, the point equivalence and
   homeomorphism `whiteheadPointEquivGrzPoint` / `whiteheadPointHomeomorph` inducing concentricity
   on `WhiteheadPoint C`, and full Euclidean realization on `EuclideanSpace ℝ (Fin n)`
   (`[NeZero n]`) alongside the `n = 0` atomic obstruction.

## Main declarations

- `PaperLib.BooleanContactAlgebra.IsAbstractive`,
  `PaperLib.BooleanContactAlgebra.isAbstractive_def`,
  `PaperLib.BooleanContactAlgebra.isAbstractive_iff`,
  `PaperLib.BooleanContactAlgebra.IsAbstractive.nonempty`,
  `PaperLib.BooleanContactAlgebra.IsAbstractive.bot_notMem`,
  `PaperLib.BooleanContactAlgebra.IsAbstractive.linear`,
  `PaperLib.BooleanContactAlgebra.IsAbstractive.no_min`,
  `PaperLib.BooleanContactAlgebra.IsAbstractive.le_total`,
  `PaperLib.BooleanContactAlgebra.IsAbstractive.exists_lt`,
  `PaperLib.BooleanContactAlgebra.IsAbstractive.exists_wellInside`
- `PaperLib.BooleanContactAlgebra.forall_not_isAtom_iff`,
  `PaperLib.BooleanContactAlgebra.exists_disjoint_wellInside_of_not_isAtom`,
  `PaperLib.BooleanContactAlgebra.IsGRepresentative.isAbstractive`,
  `PaperLib.TopologicalSpace.RegularOpen.forall_not_isAtom`
- `PaperLib.BooleanContactAlgebra.Covers`, `PaperLib.BooleanContactAlgebra.covers_def`,
  `PaperLib.BooleanContactAlgebra.covers_iff`, `PaperLib.BooleanContactAlgebra.covers_refl`,
  `PaperLib.BooleanContactAlgebra.covers_trans`, `PaperLib.BooleanContactAlgebra.covers_of_subset`
- `PaperLib.BooleanContactAlgebra.IsSimilar`, `PaperLib.BooleanContactAlgebra.isSimilar_def`,
  `PaperLib.BooleanContactAlgebra.isSimilar_iff`, `PaperLib.BooleanContactAlgebra.isSimilar_refl`,
  `PaperLib.BooleanContactAlgebra.isSimilar_symm`,
  `PaperLib.BooleanContactAlgebra.isSimilar_trans`
- `PaperLib.BooleanContactAlgebra.AbstractiveSet`,
  `PaperLib.BooleanContactAlgebra.abstractiveSetoid`,
  `PaperLib.BooleanContactAlgebra.GeometricalObject`,
  `PaperLib.BooleanContactAlgebra.GeometricalObject.mk`,
  `PaperLib.BooleanContactAlgebra.GeometricalObject.instPartialOrder`,
  `PaperLib.BooleanContactAlgebra.GeometricalObject.coversRel_iff_le`
- `PaperLib.BooleanContactAlgebra.IsWhiteheadRepresentative`,
  `PaperLib.BooleanContactAlgebra.isWhiteheadRepresentative_def`,
  `PaperLib.BooleanContactAlgebra.isWhiteheadRepresentative_iff`,
  `PaperLib.BooleanContactAlgebra.IsWhiteheadRepresentative.isSimilar_of_covers`,
  `PaperLib.BooleanContactAlgebra.IsWhiteheadRepresentative.of_isSimilar`,
  `PaperLib.BooleanContactAlgebra.IsWhiteheadPoint`,
  `PaperLib.BooleanContactAlgebra.isWhiteheadPoint_iff_minimal`,
  `PaperLib.BooleanContactAlgebra.WhiteheadPoint`
- `PaperLib.BooleanContactAlgebra.IsGRepresentative.exists_not_contact_of_not_covers`,
  `PaperLib.BooleanContactAlgebra.IsGRepresentative.inf_ne_bot_of_covers`,
  `PaperLib.BooleanContactAlgebra.IsGRepresentative.covers_symm`,
  `PaperLib.BooleanContactAlgebra.IsGRepresentative.isWhiteheadRepresentative`
- `PaperLib.BooleanContactAlgebra.IsOmegaAbstractive`,
  `PaperLib.BooleanContactAlgebra.isOmegaAbstractive_def`,
  `PaperLib.BooleanContactAlgebra.isOmegaAbstractive_iff`,
  `PaperLib.BooleanContactAlgebra.wellInsideOfContact_inf_left_right`,
  `PaperLib.BooleanContactAlgebra.satisfiesConnectednessAxiom_iff_strict_lt_of_wellInside`,
  `PaperLib.BooleanContactAlgebra.IsOmegaAbstractive.isGRepresentative_of_whitehead`,
  `PaperLib.BooleanContactAlgebra.IsAbstractive.isOmegaAbstractive_of_hasCCC`,
  `PaperLib.BooleanContactAlgebra.isGRepresentative_iff_isWhiteheadRepresentative`,
  `PaperLib.BooleanContactAlgebra.WhiteheadPoint.basicSet`,
  `PaperLib.BooleanContactAlgebra.WhiteheadPoint.instTopologicalSpace`,
  `PaperLib.BooleanContactAlgebra.whiteheadPointEquivGrzPoint`,
  `PaperLib.BooleanContactAlgebra.whiteheadPointHomeomorph`,
  `PaperLib.BooleanContactAlgebra.WhiteheadPoint.isConcentricSpace`,
  `PaperLib.BooleanContactAlgebra.euclideanSpaceWhiteheadHomeomorph`,
  `PaperLib.BooleanContactAlgebra.euclideanSpace_regularOpen_whitehead_realization`,
  `PaperLib.BooleanContactAlgebra.isEmpty_whiteheadPoint_euclideanSpace_zero`
-/

public section

/-! ### Whitehead abstractive sets and atomless contact algebras -/

namespace PaperLib.BooleanContactAlgebra

section AbstractiveSets

variable {B : Type*} [BooleanAlgebra B]

/-- A subset `A : Set B` is a **Whitehead abstractive set** with respect to `C : B → B → Prop`
if `A` is nonempty, `⊥ ∉ A`, any two elements of `A` are equal or comparable under
`wellInsideOfContact C`, and `A` has no `≤`-minimum element. -/
@[expose] def IsAbstractive (C : B → B → Prop) (A : Set B) : Prop :=
  A.Nonempty ∧
  ⊥ ∉ A ∧
  (∀ u ∈ A, ∀ v ∈ A, u = v ∨ wellInsideOfContact C u v ∨ wellInsideOfContact C v u) ∧
  ¬ (∃ x ∈ A, ∀ y ∈ A, x ≤ y)

/-- Definitional unfolding of `PaperLib.BooleanContactAlgebra.IsAbstractive`. -/
lemma isAbstractive_def (C : B → B → Prop) (A : Set B) :
    IsAbstractive C A = (A.Nonempty ∧ ⊥ ∉ A ∧
      (∀ u ∈ A, ∀ v ∈ A, u = v ∨ wellInsideOfContact C u v ∨ wellInsideOfContact C v u) ∧
      ¬ (∃ x ∈ A, ∀ y ∈ A, x ≤ y)) := rfl

/-- Characterization of `PaperLib.BooleanContactAlgebra.IsAbstractive`. -/
@[grind =]
theorem isAbstractive_iff {C : B → B → Prop} {A : Set B} :
    IsAbstractive C A ↔ A.Nonempty ∧ ⊥ ∉ A ∧
      (∀ u ∈ A, ∀ v ∈ A, u = v ∨ wellInsideOfContact C u v ∨ wellInsideOfContact C v u) ∧
      ¬ (∃ x ∈ A, ∀ y ∈ A, x ≤ y) := Iff.rfl

/-- Every Whitehead abstractive set is nonempty. -/
lemma IsAbstractive.nonempty {C : B → B → Prop} {A : Set B}
    (hA : IsAbstractive C A) : A.Nonempty := hA.1

/-- No Whitehead abstractive set contains `⊥`. -/
lemma IsAbstractive.bot_notMem {C : B → B → Prop} {A : Set B}
    (hA : IsAbstractive C A) : ⊥ ∉ A := hA.2.1

/-- Any two members of a Whitehead abstractive set are equal or `≪`-comparable. -/
lemma IsAbstractive.linear {C : B → B → Prop} {A : Set B}
    (hA : IsAbstractive C A) :
    ∀ u ∈ A, ∀ v ∈ A, u = v ∨ wellInsideOfContact C u v ∨ wellInsideOfContact C v u :=
  hA.2.2.1

/-- No Whitehead abstractive set possesses a `≤`-minimum element. -/
lemma IsAbstractive.no_min {C : B → B → Prop} {A : Set B}
    (hA : IsAbstractive C A) : ¬ (∃ x ∈ A, ∀ y ∈ A, x ≤ y) := hA.2.2.2

/-- Every member of a Whitehead abstractive set is nonzero. -/
lemma IsAbstractive.ne_bot {C : B → B → Prop} {A : Set B}
    (hA : IsAbstractive C A) {u : B} (hu : u ∈ A) : u ≠ ⊥ :=
  fun h ↦ hA.bot_notMem (h ▸ hu)

/-- Under `[IsContactRelation C]`, any two elements of a Whitehead abstractive set are
comparable under `≤`. -/
lemma IsAbstractive.le_total {C : B → B → Prop} [IsContactRelation C] {A : Set B}
    (hA : IsAbstractive C A) {u v : B} (hu : u ∈ A) (hv : v ∈ A) : u ≤ v ∨ v ≤ u := by
  rcases hA.linear u hu v hv with rfl | huv | hvu
  · exact Or.inl le_rfl
  · exact Or.inl (le_of_wellInsideOfContact huv)
  · exact Or.inr (le_of_wellInsideOfContact hvu)

/-- Under `[IsContactRelation C]`, every member of a Whitehead abstractive set strictly
dominates another member. -/
lemma IsAbstractive.exists_lt {C : B → B → Prop} [IsContactRelation C] {A : Set B}
    (hA : IsAbstractive C A) {u : B} (hu : u ∈ A) : ∃ v ∈ A, v < u := by
  have hnot : ¬ ∀ y ∈ A, u ≤ y := fun hall ↦ hA.no_min ⟨u, hu, hall⟩
  push Not at hnot
  obtain ⟨v, hvA, hnuv⟩ := hnot
  exact ⟨v, hvA, lt_of_le_not_ge ((hA.le_total hu hvA).resolve_left hnuv) hnuv⟩

/-- Under `[IsContactRelation C]`, every member of a Whitehead abstractive set dominates a
member well-inside it. -/
lemma IsAbstractive.exists_wellInside {C : B → B → Prop} [IsContactRelation C] {A : Set B}
    (hA : IsAbstractive C A) {u : B} (hu : u ∈ A) :
    ∃ v ∈ A, wellInsideOfContact C v u := by
  obtain ⟨v, hvA, hvu⟩ := hA.exists_lt hu
  rcases hA.linear u hu v hvA with rfl | huv | hvu_wi
  · exact False.elim (hvu.ne rfl)
  · exact False.elim (hvu.not_ge (le_of_wellInsideOfContact huv))
  · exact ⟨v, hvA, hvu_wi⟩

end AbstractiveSets

section AtomlessAndGRepresentative

variable {B : Type*} [BooleanAlgebra B]

/-- A Boolean algebra is atomless (`∀ a : B, ¬ IsAtom a`) if and only if every nonzero element
strictly dominates another nonzero element. -/
theorem forall_not_isAtom_iff :
    (∀ a : B, ¬ IsAtom a) ↔ ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ y < x := by
  refine ⟨fun hatom x hx ↦ ?_, fun hlt a ha ↦ ?_⟩
  · have hna : ¬ IsAtom x := hatom x
    simp only [IsAtom, not_and, not_forall] at hna
    obtain ⟨y, hyx, hyne⟩ := hna hx
    exact ⟨y, hyne, hyx⟩
  · obtain ⟨y, hyne, hya⟩ := hlt a ha.ne_bot
    exact hyne (ha.2 y hya)

/-- In an atomless Boolean contact algebra satisfying `(DV7)`, every nonzero element `x` admits
two nonzero non-tangential parts `u ≪ x` and `v ≪ x` that are not in contact (`¬ C u v`). -/
theorem exists_disjoint_wellInside_of_not_isAtom {C : B → B → Prop} [IsContactRelation C]
    (hatomless : ∀ a : B, ¬ IsAtom a)
    (hDV7 : ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInsideOfContact C y x)
    {x : B} (hx : x ≠ ⊥) :
    ∃ u v : B, u ≠ ⊥ ∧ v ≠ ⊥ ∧
      wellInsideOfContact C u x ∧ wellInsideOfContact C v x ∧ ¬ C u v := by
  obtain ⟨w, hwne, hwx⟩ := forall_not_isAtom_iff.mp hatomless x hx
  have hxwne : x \ w ≠ ⊥ := fun hbot ↦ hwx.not_ge (sdiff_eq_bot_iff.mp hbot)
  obtain ⟨u, hune, huw⟩ := hDV7 w hwne
  obtain ⟨v, hvne, hvxw⟩ := hDV7 (x \ w) hxwne
  refine ⟨u, v, hune, hvne, wellInsideOfContact_mono le_rfl huw hwx.le,
    wellInsideOfContact_mono le_rfl hvxw sdiff_le, ?_⟩
  have hwvc : w ≤ vᶜ :=
    (le_compl_iff_disjoint_right.mpr disjoint_sdiff_self_right).trans
      (compl_le_compl (le_of_wellInsideOfContact hvxw))
  have huvc : wellInsideOfContact C u vᶜ := wellInsideOfContact_mono le_rfl huw hwvc
  rw [wellInsideOfContact_iff, compl_compl] at huvc
  exact huvc

/-- In an atomless Boolean contact algebra satisfying `(DV7)`, every Grzegorczyk representative
is a Whitehead abstractive set. -/
theorem IsGRepresentative.isAbstractive {C : B → B → Prop} [IsContactRelation C]
    (hatomless : ∀ a : B, ¬ IsAtom a)
    (hDV7 : ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInsideOfContact C y x)
    {Q : Set B} (hQ : IsGRepresentative C Q) :
    IsAbstractive C Q := by
  refine ⟨hQ.nonempty, hQ.bot_notMem, hQ.linear, ?_⟩
  rintro ⟨z, hzQ, hzmin⟩
  obtain ⟨u, v, hune, hvne, hux, hvx, hnuv⟩ :=
    exists_disjoint_wellInside_of_not_isAtom hatomless hDV7 (hQ.ne_bot hzQ)
  have huz : u ≤ z := le_of_wellInsideOfContact hux
  have hvz : v ≤ z := le_of_wellInsideOfContact hvx
  refine hnuv (hQ.contact_of_forall_inf_ne_bot fun y hyQ ↦ ?_)
  exact ⟨fun hbot ↦ hune (le_bot_iff.mp (hbot ▸ le_inf (huz.trans (hzmin y hyQ)) le_rfl)),
    fun hbot ↦ hvne (le_bot_iff.mp (hbot ▸ le_inf (hvz.trans (hzmin y hyQ)) le_rfl))⟩

end AtomlessAndGRepresentative

end PaperLib.BooleanContactAlgebra

namespace PaperLib.TopologicalSpace

open scoped Topology

/-- In any Hausdorff space `X` without isolated points (`∀ x : X, Filter.NeBot (𝓝[≠] x)`), the
complete Boolean algebra `TopologicalSpace.RegularOpen X` is atomless. -/
theorem RegularOpen.forall_not_isAtom {X : Type*} [_root_.TopologicalSpace X] [T2Space X]
    [∀ x : X, Filter.NeBot (𝓝[≠] x)] :
    ∀ U : _root_.TopologicalSpace.RegularOpen X, ¬ IsAtom U := by
  intro U hU
  have hUne : (U : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun hemp ↦ hU.1 (_root_.TopologicalSpace.RegularOpen.ext hemp)
  obtain ⟨x, hxU⟩ := hUne
  have hmem : ((U : Set X) ∩ {x}ᶜ) ∈ 𝓝[≠] x :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hxU)) self_mem_nhdsWithin
  obtain ⟨y, hyU, hyx⟩ := Filter.nonempty_of_mem hmem
  obtain ⟨O₁, O₂, hO₁, hO₂, hxO₁, hyO₂, hdisj⟩ := t2_separation (Ne.symm hyx)
  let V : _root_.TopologicalSpace.RegularOpen X :=
    _root_.TopologicalSpace.RegularOpen.ofSet ((U : Set X) ∩ O₁)
  have hVne : V ≠ ⊥ := by
    intro hbot
    have hxV : x ∈ (V : Set X) :=
      (U.isOpen.inter hO₁).subset_interior_closure ⟨hxU, hxO₁⟩
    rw [hbot, _root_.TopologicalSpace.RegularOpen.coe_bot] at hxV
    exact hxV
  have hVU : V ≤ U := by
    change (V : Set X) ⊆ (U : Set X)
    rw [_root_.TopologicalSpace.RegularOpen.coe_ofSet]
    nth_rw 2 [← U.interior_closure_coe]
    exact interior_mono (closure_mono Set.inter_subset_left)
  rcases hU.le_iff.mp hVU with hbot | hVU_eq
  · exact hVne hbot
  · have hyV : y ∈ (V : Set X) := hVU_eq ▸ hyU
    have hycl : y ∈ closure O₁ :=
      closure_mono (Set.inter_subset_right (s := (U : Set X)) (t := O₁)) (interior_subset hyV)
    exact Set.disjoint_right.mp (hdisj.closure_left hO₂) hyO₂ hycl

end PaperLib.TopologicalSpace

/-! ### Covering, similarity, geometrical objects, and Whitehead points -/

namespace PaperLib.BooleanContactAlgebra

section CoveringAndSimilarity

variable {B : Type*} [Preorder B]

/-- Mereological covering relation between subsets of a preorder `B`: `A₁` **covers** `A₂` if
every member of `A₁` dominates some member of `A₂`. -/
@[expose] def Covers (A₁ A₂ : Set B) : Prop :=
  ∀ x ∈ A₁, ∃ y ∈ A₂, y ≤ x

/-- Definitional unfolding of `PaperLib.BooleanContactAlgebra.Covers`. -/
lemma covers_def (A₁ A₂ : Set B) :
    Covers A₁ A₂ = (∀ x ∈ A₁, ∃ y ∈ A₂, y ≤ x) := rfl

/-- Characterization of `PaperLib.BooleanContactAlgebra.Covers`. -/
@[grind =]
theorem covers_iff {A₁ A₂ : Set B} :
    Covers A₁ A₂ ↔ ∀ x ∈ A₁, ∃ y ∈ A₂, y ≤ x := Iff.rfl

/-- Reflexivity of `PaperLib.BooleanContactAlgebra.Covers`. -/
lemma covers_refl (A : Set B) : Covers A A :=
  fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- Transitivity of `PaperLib.BooleanContactAlgebra.Covers`. -/
lemma covers_trans {A₁ A₂ A₃ : Set B} (h₁₂ : Covers A₁ A₂) (h₂₃ : Covers A₂ A₃) :
    Covers A₁ A₃ := fun x hx ↦
  let ⟨y, hy, hyx⟩ := h₁₂ x hx
  let ⟨z, hz, hzy⟩ := h₂₃ y hy
  ⟨z, hz, hzy.trans hyx⟩

/-- Subset inclusion implies covering: `A₁ ⊆ A₂ → Covers A₁ A₂`. -/
lemma covers_of_subset {A₁ A₂ : Set B} (h : A₁ ⊆ A₂) : Covers A₁ A₂ :=
  fun x hx ↦ ⟨x, h hx, le_rfl⟩

/-- Mutual covering (**similarity**) between subsets of a preorder `B`:
`IsSimilar A₁ A₂ ↔ Covers A₁ A₂ ∧ Covers A₂ A₁`. -/
@[expose] def IsSimilar (A₁ A₂ : Set B) : Prop :=
  Covers A₁ A₂ ∧ Covers A₂ A₁

/-- Definitional unfolding of `PaperLib.BooleanContactAlgebra.IsSimilar`. -/
lemma isSimilar_def (A₁ A₂ : Set B) :
    IsSimilar A₁ A₂ = (Covers A₁ A₂ ∧ Covers A₂ A₁) := rfl

/-- Characterization of `PaperLib.BooleanContactAlgebra.IsSimilar`. -/
@[simp, grind =]
theorem isSimilar_iff {A₁ A₂ : Set B} :
    IsSimilar A₁ A₂ ↔ Covers A₁ A₂ ∧ Covers A₂ A₁ := Iff.rfl

/-- Reflexivity of `PaperLib.BooleanContactAlgebra.IsSimilar`. -/
lemma isSimilar_refl (A : Set B) : IsSimilar A A :=
  ⟨covers_refl A, covers_refl A⟩

/-- Symmetry of `PaperLib.BooleanContactAlgebra.IsSimilar`. -/
lemma isSimilar_symm {A₁ A₂ : Set B} (h : IsSimilar A₁ A₂) : IsSimilar A₂ A₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `PaperLib.BooleanContactAlgebra.IsSimilar`. -/
lemma isSimilar_trans {A₁ A₂ A₃ : Set B} (h₁₂ : IsSimilar A₁ A₂) (h₂₃ : IsSimilar A₂ A₃) :
    IsSimilar A₁ A₃ :=
  ⟨covers_trans h₁₂.1 h₂₃.1, covers_trans h₂₃.2 h₁₂.2⟩

end CoveringAndSimilarity

section GeometricalObjectsAndPoints

variable {B : Type*} [BooleanAlgebra B]

/-- The subtype of Whitehead abstractive sets of `(B, C)`. -/
abbrev AbstractiveSet (C : B → B → Prop) : Type _ :=
  {A : Set B // IsAbstractive C A}

/-- Similarity setoid on `AbstractiveSet C`. -/
@[expose] def abstractiveSetoid (C : B → B → Prop) : Setoid (AbstractiveSet C) where
  r A₁ A₂ := IsSimilar A₁.1 A₂.1
  iseqv := ⟨fun A ↦ isSimilar_refl A.1, fun h ↦ isSimilar_symm h,
    fun h₁₂ h₂₃ ↦ isSimilar_trans h₁₂ h₂₃⟩

/-- A **geometrical object** of `(B, C)` is a similarity equivalence class of Whitehead
abstractive sets (`Quotient (abstractiveSetoid C)`). -/
@[expose] def GeometricalObject (C : B → B → Prop) : Type _ :=
  Quotient (abstractiveSetoid C)

namespace GeometricalObject

/-- Canonical quotient projection from `AbstractiveSet C` to `GeometricalObject C`. -/
@[expose] def mk {C : B → B → Prop} (A : AbstractiveSet C) : GeometricalObject C :=
  Quotient.mk (abstractiveSetoid C) A

/-- Partial order on `GeometricalObject C`: `[A₁] ≤ [A₂] ↔ Covers A₂ A₁` (`[A₂] ⊵ [A₁]`). -/
instance instPartialOrder (C : B → B → Prop) : PartialOrder (GeometricalObject C) where
  le := Quotient.lift₂ (fun A₁ A₂ : AbstractiveSet C ↦ Covers A₂.1 A₁.1)
    fun _ _ _ _ h₁ h₂ ↦ propext
      ⟨fun h ↦ covers_trans h₂.2 (covers_trans h h₁.1),
       fun h ↦ covers_trans h₂.1 (covers_trans h h₁.2)⟩
  le_refl := Quotient.ind fun A ↦ covers_refl A.1
  le_trans p q r := by
    induction p using Quotient.ind with
    | _ A₁ =>
      induction q using Quotient.ind with
      | _ A₂ =>
        induction r using Quotient.ind with
        | _ A₃ => exact fun h₁₂ h₂₃ ↦ covers_trans h₂₃ h₁₂
  le_antisymm := Quotient.ind₂ fun _ _ h₁₂ h₂₁ ↦ Quotient.sound ⟨h₂₁, h₁₂⟩

/-- Order characterization in `GeometricalObject C`:
`Covers A₂.1 A₁.1 ↔ GeometricalObject.mk A₁ ≤ GeometricalObject.mk A₂`. -/
@[grind =]
theorem coversRel_iff_le {C : B → B → Prop} (A₁ A₂ : AbstractiveSet C) :
    Covers A₂.1 A₁.1 ↔ mk A₁ ≤ mk A₂ :=
  Iff.rfl

end GeometricalObject

/-- An abstractive set `A : Set B` is a **Whitehead representative** (W-representative) if every
abstractive set covered by `A` also covers `A`. -/
@[expose] def IsWhiteheadRepresentative (C : B → B → Prop) (A : Set B) : Prop :=
  IsAbstractive C A ∧ ∀ A' : Set B, IsAbstractive C A' → Covers A A' → Covers A' A

/-- Definitional unfolding of `PaperLib.BooleanContactAlgebra.IsWhiteheadRepresentative`. -/
lemma isWhiteheadRepresentative_def (C : B → B → Prop) (A : Set B) :
    IsWhiteheadRepresentative C A =
      (IsAbstractive C A ∧ ∀ A' : Set B, IsAbstractive C A' → Covers A A' → Covers A' A) := rfl

/-- Characterization of `PaperLib.BooleanContactAlgebra.IsWhiteheadRepresentative`. -/
@[grind =]
theorem isWhiteheadRepresentative_iff {C : B → B → Prop} {A : Set B} :
    IsWhiteheadRepresentative C A ↔
      IsAbstractive C A ∧ ∀ A' : Set B, IsAbstractive C A' → Covers A A' → Covers A' A :=
  Iff.rfl

/-- Every Whitehead representative is an abstractive set. -/
lemma IsWhiteheadRepresentative.isAbstractive {C : B → B → Prop} {A : Set B}
    (hA : IsWhiteheadRepresentative C A) : IsAbstractive C A := hA.1

/-- Any abstractive set covered by a Whitehead representative is similar to it. -/
lemma IsWhiteheadRepresentative.isSimilar_of_covers {C : B → B → Prop} {A : Set B}
    (hA : IsWhiteheadRepresentative C A) {A' : Set B} (hA' : IsAbstractive C A')
    (hcov : Covers A A') : IsSimilar A A' :=
  ⟨hcov, hA.2 A' hA' hcov⟩

/-- Being a Whitehead representative is invariant under similarity of abstractive sets. -/
lemma IsWhiteheadRepresentative.of_isSimilar {C : B → B → Prop} {A : Set B}
    (hA : IsWhiteheadRepresentative C A) (A' : Set B) (hA' : IsAbstractive C A')
    (hsim : IsSimilar A A') : IsWhiteheadRepresentative C A' :=
  ⟨hA', fun A'' hA'' hcov ↦
    covers_trans (hA.2 A'' hA'' (covers_trans hsim.1 hcov)) hsim.1⟩

/-- A geometrical object `p : GeometricalObject C` is a **Whitehead point** if its
representative abstractive sets are Whitehead representatives. -/
@[expose] def IsWhiteheadPoint {C : B → B → Prop} (p : GeometricalObject C) : Prop :=
  Quotient.liftOn p (fun A ↦ IsWhiteheadRepresentative C A.1) fun A₁ A₂ hsim ↦
    propext ⟨fun h₁ ↦ h₁.of_isSimilar A₂.1 A₂.2 hsim,
      fun h₂ ↦ h₂.of_isSimilar A₁.1 A₁.2 (isSimilar_symm hsim)⟩

/-- Characterization of `IsWhiteheadPoint` on quotient classes. -/
@[simp, grind =]
theorem isWhiteheadPoint_mk {C : B → B → Prop} (A : AbstractiveSet C) :
    IsWhiteheadPoint (GeometricalObject.mk A) ↔ IsWhiteheadRepresentative C A.1 :=
  Iff.rfl

/-- A geometrical object `p` is a Whitehead point if and only if it is `≤`-minimal in
`GeometricalObject C` (`∀ q : GeometricalObject C, q ≤ p → p ≤ q`). -/
theorem isWhiteheadPoint_iff_minimal {C : B → B → Prop} {p : GeometricalObject C} :
    IsWhiteheadPoint p ↔ ∀ q : GeometricalObject C, q ≤ p → p ≤ q := by
  induction p using Quotient.inductionOn with
  | _ A =>
    change IsWhiteheadRepresentative C A.1 ↔
      ∀ q : GeometricalObject C, q ≤ GeometricalObject.mk A → GeometricalObject.mk A ≤ q
    refine ⟨fun hA q hqp ↦ ?_, fun hmin ↦ ⟨A.2, fun A' hA' hcov ↦ ?_⟩⟩
    · induction q using Quotient.inductionOn with
      | _ A' =>
        exact (GeometricalObject.coversRel_iff_le A A').mp
          (hA.2 A'.1 A'.2 ((GeometricalObject.coversRel_iff_le A' A).mpr hqp))
    · let A'₀ : AbstractiveSet C := ⟨A', hA'⟩
      exact (GeometricalObject.coversRel_iff_le A A'₀).mpr
        (hmin (GeometricalObject.mk A'₀)
          ((GeometricalObject.coversRel_iff_le A'₀ A).mp hcov))

/-- The subtype of **Whitehead points** of `(B, C)`. -/
@[expose] def WhiteheadPoint (C : B → B → Prop) : Type _ :=
  {p : GeometricalObject C // IsWhiteheadPoint p}

namespace WhiteheadPoint

/-- Extensionality for `WhiteheadPoint C`. -/
@[ext]
theorem ext {C : B → B → Prop} {p q : WhiteheadPoint C} (h : p.1 = q.1) : p = q :=
  Subtype.ext h

/-- Construct a `WhiteheadPoint C` from an abstractive set `A` and a proof that `A.1` is a
Whitehead representative. -/
@[expose] def mk {C : B → B → Prop} (A : AbstractiveSet C) (hA : IsWhiteheadRepresentative C A.1) :
    WhiteheadPoint C :=
  ⟨GeometricalObject.mk A, hA⟩

end WhiteheadPoint

end GeometricalObjectsAndPoints

section GRepresentativeWhitehead

variable {B : Type*} [BooleanAlgebra B] {C : B → B → Prop} [IsContactRelation C]

private def ofAbstractive {A : Set B} (hA : IsAbstractive C A) : _root_.Order.PFilter B :=
  _root_.Order.IsPFilter.toPFilter <| _root_.Order.IsPFilter.of_def (F := {y : B | ∃ x ∈ A, x ≤ y})
    (let ⟨x, hx⟩ := hA.nonempty; ⟨x, x, hx, le_rfl⟩)
    (fun y₁ ⟨x₁, hx₁, hx₁y₁⟩ y₂ ⟨x₂, hx₂, hx₂y₂⟩ ↦ (hA.le_total hx₁ hx₂).elim
      (fun h12 ↦ ⟨y₁ ⊓ y₂, ⟨x₁, hx₁, le_inf hx₁y₁ (h12.trans hx₂y₂)⟩, inf_le_left, inf_le_right⟩)
      (fun h21 ↦ ⟨y₁ ⊓ y₂, ⟨x₂, hx₂, le_inf (h21.trans hx₁y₁) hx₂y₂⟩, inf_le_left, inf_le_right⟩))
    (fun hyz ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy.trans hyz⟩)

private lemma isRound_ofAbstractive {A : Set B} (hA : IsAbstractive C A) :
    PaperLib.Order.PFilter.IsRound (wellInsideOfContact C) (ofAbstractive hA) := by
  intro y ⟨x, hxA, hxy⟩
  obtain ⟨v, hvA, hvx⟩ := hA.exists_wellInside hxA
  exact ⟨v, ⟨v, hvA, le_rfl⟩, wellInsideOfContact_mono le_rfl hvx hxy⟩

private lemma isProper_ofAbstractive {A : Set B} (hA : IsAbstractive C A) :
    (ofAbstractive hA).IsProper := by
  rw [_root_.Order.PFilter.isProper_iff_bot_notMem]
  rintro ⟨x, hxA, hxbot⟩
  exact hA.bot_notMem (le_bot_iff.mp hxbot ▸ hxA)

/-- If a G-representative `Q₁` fails to cover a G-representative `Q₂`, then some element of `Q₁`
is not in contact with some element of `Q₂`. -/
theorem IsGRepresentative.exists_not_contact_of_not_covers {Q₁ Q₂ : Set B}
    (hQ₁ : IsGRepresentative C Q₁) (hQ₂ : IsGRepresentative C Q₂)
    (hncov : ¬ Covers Q₁ Q₂) :
    ∃ x ∈ Q₁, ∃ y ∈ Q₂, ¬ C x y := by
  rw [covers_iff] at hncov
  push Not at hncov
  obtain ⟨x, hxQ₁, hxQ₂⟩ := hncov
  obtain ⟨x₁, hx₁Q₁, hx₁x⟩ := hQ₁.exists_wellInside x hxQ₁
  obtain ⟨x₂, hx₂Q₁, hx₂x₁⟩ := hQ₁.exists_wellInside x₁ hx₁Q₁
  by_cases hinf : ∃ y ∈ Q₂, y ⊓ x₁ = ⊥
  · obtain ⟨y, hyQ₂, hyx₁⟩ := hinf
    refine ⟨x₂, hx₂Q₁, y, hyQ₂, fun hc ↦ ?_⟩
    exact hx₂x₁ (contact_mono_right hc (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hyx₁)))
  · push Not at hinf
    refine False.elim (hx₁x (hQ₂.contact_of_forall_inf_ne_bot fun y hyQ₂ ↦ ⟨hinf y hyQ₂, ?_⟩))
    intro hyxc
    exact hxQ₂ y hyQ₂ (sdiff_eq_bot_iff.mp (by rw [sdiff_eq]; exact hyxc))

/-- If a G-representative `Q₁` covers a G-representative `Q₂`, then every element of `Q₁` meets
every element of `Q₂` (`x ⊓ y ≠ ⊥`). -/
theorem IsGRepresentative.inf_ne_bot_of_covers {Q₁ Q₂ : Set B}
    (_hQ₁ : IsGRepresentative C Q₁) (hQ₂ : IsGRepresentative C Q₂)
    (hcov : Covers Q₁ Q₂) :
    ∀ x ∈ Q₁, ∀ y ∈ Q₂, x ⊓ y ≠ ⊥ := by
  intro x hxQ₁ y hyQ₂
  obtain ⟨y', hy'Q₂, hy'x⟩ := hcov x hxQ₁
  rcases hQ₂.le_total hyQ₂ hy'Q₂ with hyy' | hy'y
  · exact fun hbot ↦ hQ₂.ne_bot hyQ₂
      (le_bot_iff.mp (hbot ▸ le_inf (hyy'.trans hy'x) le_rfl))
  · exact fun hbot ↦ hQ₂.ne_bot hy'Q₂
      (le_bot_iff.mp (hbot ▸ le_inf hy'x hy'y))

/-- Covering between Grzegorczyk representatives is symmetric: `Covers Q₁ Q₂ → Covers Q₂ Q₁`. -/
theorem IsGRepresentative.covers_symm {Q₁ Q₂ : Set B}
    (hQ₁ : IsGRepresentative C Q₁) (hQ₂ : IsGRepresentative C Q₂)
    (hcov : Covers Q₁ Q₂) : Covers Q₂ Q₁ := by
  by_contra hncov
  obtain ⟨y, hyQ₂, x, hxQ₁, hnc⟩ := hQ₂.exists_not_contact_of_not_covers hQ₁ hncov
  exact hnc (contact_symm (contact_of_inf_ne_bot (hQ₁.inf_ne_bot_of_covers hQ₂ hcov x hxQ₁ y hyQ₂)))

/-- In an atomless Boolean contact algebra satisfying `(DV7)`, every Grzegorczyk representative
is a Whitehead representative. -/
theorem IsGRepresentative.isWhiteheadRepresentative
    (hatomless : ∀ a : B, ¬ IsAtom a)
    (hDV7 : ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInsideOfContact C y x)
    {Q : Set B} (hQ : IsGRepresentative C Q) :
    IsWhiteheadRepresentative C Q := by
  refine ⟨hQ.isAbstractive hatomless hDV7, fun A hA hQA ↦ ?_⟩
  let F : _root_.Order.PFilter B := PaperLib.Order.PFilter.ofGRepresentative hQ
  let G : _root_.Order.PFilter B := ofAbstractive hA
  have hFG : F ≤ G := fun y ⟨x, hxQ, hxy⟩ ↦
    let ⟨z, hzA, hzx⟩ := hQA x hxQ
    ⟨z, hzA, hzx.trans hxy⟩
  have hEq : F = G :=
    (isGrzPoint_ofGRepresentative hQ).isDeVriesEnd.eq_of_le
      (isRound_ofAbstractive hA) (isProper_ofAbstractive hA) hFG
  intro y hyA
  have hyF : y ∈ F := hEq ▸ (⟨y, hyA, le_rfl⟩ : y ∈ G)
  exact (PaperLib.Order.PFilter.mem_ofGRepresentative_iff hQ y).mp hyF

/-- Construct a `WhiteheadPoint C` from a Grzegorczyk representative in an atomless BCA with
`(DV7)`. -/
@[expose] def WhiteheadPoint.ofGRepresentative
    (hatomless : ∀ a : B, ¬ IsAtom a)
    (hDV7 : ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInsideOfContact C y x)
    {Q : Set B} (hQ : IsGRepresentative C Q) :
    WhiteheadPoint C :=
  WhiteheadPoint.mk ⟨Q, hQ.isAbstractive hatomless hDV7⟩
    (hQ.isWhiteheadRepresentative hatomless hDV7)

/-- Underlying geometrical object of `WhiteheadPoint.ofGRepresentative`. -/
@[simp, grind =]
lemma WhiteheadPoint.coe_ofGRepresentative
    (hatomless : ∀ a : B, ¬ IsAtom a)
    (hDV7 : ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInsideOfContact C y x)
    {Q : Set B} (hQ : IsGRepresentative C Q) :
    (WhiteheadPoint.ofGRepresentative hatomless hDV7 hQ).1 =
      GeometricalObject.mk ⟨Q, hQ.isAbstractive hatomless hDV7⟩ :=
  rfl

end GRepresentativeWhitehead

end PaperLib.BooleanContactAlgebra

/-! ### $\omega$-Abstractive sets, Biacino–Gerla–Gruszczyński theorem, and Euclidean realization -/

namespace PaperLib.BooleanContactAlgebra

section OmegaAbstractiveAndConnectedness

variable {B : Type*} [BooleanAlgebra B]

/-- An abstractive set `A : Set B` is **$\omega$-abstractive** if it is similar to the range of
a `≪`-descending sequence `f : ℕ → B` whose range is itself abstractive. -/
@[expose] def IsOmegaAbstractive (C : B → B → Prop) (A : Set B) : Prop :=
  IsAbstractive C A ∧ ∃ f : ℕ → B,
    (∀ n : ℕ, wellInsideOfContact C (f (n + 1)) (f n)) ∧
    IsAbstractive C (Set.range f) ∧
    IsSimilar A (Set.range f)

/-- Definitional unfolding of `PaperLib.BooleanContactAlgebra.IsOmegaAbstractive`. -/
lemma isOmegaAbstractive_def (C : B → B → Prop) (A : Set B) :
    IsOmegaAbstractive C A = (IsAbstractive C A ∧ ∃ f : ℕ → B,
      (∀ n : ℕ, wellInsideOfContact C (f (n + 1)) (f n)) ∧
      IsAbstractive C (Set.range f) ∧
      IsSimilar A (Set.range f)) := rfl

/-- Characterization of `PaperLib.BooleanContactAlgebra.IsOmegaAbstractive`. -/
@[grind =]
theorem isOmegaAbstractive_iff {C : B → B → Prop} {A : Set B} :
    IsOmegaAbstractive C A ↔ IsAbstractive C A ∧ ∃ f : ℕ → B,
      (∀ n : ℕ, wellInsideOfContact C (f (n + 1)) (f n)) ∧
      IsAbstractive C (Set.range f) ∧
      IsSimilar A (Set.range f) := Iff.rfl

/-- Every $\omega$-abstractive set is abstractive. -/
lemma IsOmegaAbstractive.isAbstractive {C : B → B → Prop} {A : Set B}
    (hA : IsOmegaAbstractive C A) : IsAbstractive C A := hA.1

/-- Bilateral meet compatibility of `wellInsideOfContact`: `x ≪ u → y ≪ v → x ⊓ y ≪ u ⊓ v`. -/
theorem wellInsideOfContact_inf_left_right {C : B → B → Prop} [IsContactRelation C]
    {x y u v : B} (hxu : wellInsideOfContact C x u) (hyv : wellInsideOfContact C y v) :
    wellInsideOfContact C (x ⊓ y) (u ⊓ v) :=
  wellInsideOfContact_inf
    (wellInsideOfContact_mono inf_le_left hxu le_rfl)
    (wellInsideOfContact_mono inf_le_right hyv le_rfl)

/-- Non-tangential characterization `(C5) ↔ (C5*)` of the connectedness axiom:
`SatisfiesConnectednessAxiom C` holds if and only if `x ≪ y` implies `x < y` whenever
`x ∉ {⊥, ⊤}`. -/
theorem satisfiesConnectednessAxiom_iff_strict_lt_of_wellInside {C : B → B → Prop}
    [IsContactRelation C] :
    SatisfiesConnectednessAxiom C ↔
      ∀ x y : B, x ≠ ⊥ → x ≠ ⊤ → wellInsideOfContact C x y → x < y := by
  refine ⟨fun hconn x y hxbot hxtop hxy ↦ ?_, fun hlt x hxbot hxtop ↦ ?_⟩
  · refine lt_of_le_of_ne (le_of_wellInsideOfContact hxy) fun heq ↦ ?_
    subst heq
    exact (wellInsideOfContact_iff.mp hxy) (hconn x hxbot hxtop)
  · by_contra hnc
    exact (hlt x x hxbot hxtop (wellInsideOfContact_iff.mpr hnc)).ne rfl

private lemma wellInside_seq_antitone {C : B → B → Prop} [IsContactRelation C]
    {g : ℕ → B} (hg : ∀ n : ℕ, wellInsideOfContact C (g (n + 1)) (g n)) :
    ∀ {m n : ℕ}, m < n → wellInsideOfContact C (g n) (g m) := by
  intro m n hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  induction d with
  | zero => exact hg m
  | succ d ih =>
    exact wellInsideOfContact_mono
      (le_of_wellInsideOfContact (hg (m + d + 1))) (ih (by omega)) le_rfl

private lemma exists_wellInside_chain_between {C : B → B → Prop}
    (hDV6 : ∀ x y : B, wellInsideOfContact C x y →
      ∃ z : B, wellInsideOfContact C x z ∧ wellInsideOfContact C z y)
    {x z : B} (hxz : wellInsideOfContact C x z) :
    ∃ w : ℕ → B, (∀ n : ℕ, wellInsideOfContact C x (w n)) ∧
      wellInsideOfContact C (w 0) z ∧
      (∀ n : ℕ, wellInsideOfContact C (w (n + 1)) (w n)) := by
  let S : Type _ := {u : B // wellInsideOfContact C x u}
  let step : S → S := fun u ↦
    ⟨(hDV6 x u.1 u.2).choose, (hDV6 x u.1 u.2).choose_spec.1⟩
  let seq : ℕ → S := Nat.rec
    ⟨(hDV6 x z hxz).choose, (hDV6 x z hxz).choose_spec.1⟩
    fun _ u ↦ step u
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2, (hDV6 x z hxz).choose_spec.2, fun n ↦ ?_⟩
  exact (hDV6 x (seq n).1 (seq n).2).choose_spec.2

/-- In a Boolean contact algebra satisfying dense interpolation `(DV6)` and the connectedness
axiom `(C5)`, every $\omega$-abstractive Whitehead representative is a Grzegorczyk
representative. -/
theorem IsOmegaAbstractive.isGRepresentative_of_whitehead {C : B → B → Prop} [IsContactRelation C]
    (hDV6 : ∀ x y : B, wellInsideOfContact C x y →
      ∃ z : B, wellInsideOfContact C x z ∧ wellInsideOfContact C z y)
    (hconn : SatisfiesConnectednessAxiom C)
    {A : Set B} (hAomega : IsOmegaAbstractive C A) (hAW : IsWhiteheadRepresentative C A) :
    IsGRepresentative C A := by
  obtain ⟨hA, f, hfstep, hfrange, hsim⟩ := hAomega
  have hQ'W : IsWhiteheadRepresentative C (Set.range f) :=
    hAW.of_isSimilar (Set.range f) hfrange hsim
  refine ⟨hA.nonempty, hA.bot_notMem, hA.linear, fun u hu ↦ hA.exists_wellInside hu, ?_⟩
  intro x y hxy
  have hfnxy : ∀ n : ℕ, f n ⊓ x ≠ ⊥ ∧ f n ⊓ y ≠ ⊥ := by
    intro n
    obtain ⟨u, huA, huf⟩ := hsim.2 (f n) ⟨n, rfl⟩
    obtain ⟨hux, huy⟩ := hxy u huA
    exact ⟨fun hbot ↦ hux (le_bot_iff.mp (hbot ▸ inf_le_inf_right x huf)),
      fun hbot ↦ huy (le_bot_iff.mp (hbot ▸ inf_le_inf_right y huf))⟩
  by_contra hnc
  have hxyc : wellInsideOfContact C x yᶜ :=
    wellInsideOfContact_iff.mpr (by simpa only [compl_compl] using hnc)
  obtain ⟨w, hxw, hw0, hwstep⟩ := exists_wellInside_chain_between hDV6 hxyc
  let v : ℕ → B := fun n ↦ f n ⊓ w n
  have hvstep : ∀ n : ℕ, wellInsideOfContact C (v (n + 1)) (v n) :=
    fun n ↦ wellInsideOfContact_inf_left_right (hfstep n) (hwstep n)
  have hvne : ∀ n : ℕ, v n ≠ ⊥ := fun n hbot ↦
    (hfnxy n).1 (le_bot_iff.mp (hbot ▸ inf_le_inf_left (f n) (le_of_wellInsideOfContact (hxw n))))
  have hyne : y ≠ ⊥ := fun hybot ↦ (hfnxy 0).2 (by rw [hybot, inf_bot_eq])
  have hycntop : yᶜ ≠ ⊤ := compl_eq_top.not.mpr hyne
  have hwle : ∀ n : ℕ, w n ≤ yᶜ := by
    intro n
    induction n with
    | zero => exact le_of_wellInsideOfContact hw0
    | succ n ih => exact (le_of_wellInsideOfContact (hwstep n)).trans ih
  have hvntop : ∀ n : ℕ, v n ≠ ⊤ := fun n hvtop ↦
    hycntop (top_le_iff.mp (hvtop ▸ inf_le_right.trans (hwle n)))
  have hvlt : ∀ n : ℕ, v (n + 1) < v n := fun n ↦
    (satisfiesConnectednessAxiom_iff_strict_lt_of_wellInside.mp hconn)
      (v (n + 1)) (v n) (hvne (n + 1)) (hvntop (n + 1)) (hvstep n)
  have hR : IsAbstractive C (Set.range v) := by
    refine ⟨⟨v 0, 0, rfl⟩, ?_, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      exact hvne n hn
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · exact Or.inr (Or.inr (wellInside_seq_antitone hvstep hmn))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (wellInside_seq_antitone hvstep hnm))
    · rintro ⟨_, ⟨n, rfl⟩, hnmin⟩
      exact (hvlt n).not_ge (hnmin (v (n + 1)) ⟨n + 1, rfl⟩)
  have hcovQR : Covers (Set.range f) (Set.range v) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨v n, ⟨n, rfl⟩, inf_le_left⟩
  have hcovRQ : Covers (Set.range v) (Set.range f) := hQ'W.2 (Set.range v) hR hcovQR
  obtain ⟨_, ⟨n, rfl⟩, hfnv0⟩ := hcovRQ (v 0) ⟨0, rfl⟩
  have hfny : wellInsideOfContact C (f n) yᶜ :=
    wellInsideOfContact_mono (hfnv0.trans inf_le_right) hw0 le_rfl
  exact (wellInsideOfContact_iff.mp hfny)
    (by simpa only [compl_compl] using contact_of_inf_ne_bot (hfnxy n).2)

end OmegaAbstractiveAndConnectedness

section CCCAndCoincidence

variable {B : Type*} [BooleanAlgebra B]

private lemma exists_countable_cofinal_of_hasCCC {C : B → B → Prop} [IsContactRelation C]
    (hccc : _root_.Forcing.HasCCC {b : B // b ≠ ⊥}) {A : Set B} (hA : IsAbstractive C A) :
    ∃ S : Set B, S ⊆ A ∧ S.Countable ∧ ∀ u ∈ A, ∃ v ∈ S, v ≤ u := by
  classical
  let α : Type _ := {S : Set B // S ⊆ A ∧ ∀ T ⊆ S, T.Nonempty → ∃ m ∈ T, ∀ x ∈ T, x ≤ m}
  let r : α → α → Prop := fun S₁ S₂ ↦
    S₁.1 ⊆ S₂.1 ∧ ∀ x ∈ S₁.1, ∀ y ∈ S₂.1 \ S₁.1, y < x
  have htrans : ∀ {a b c : α}, r a b → r b c → r a c := by
    intro a b c hab hbc
    refine ⟨hab.1.trans hbc.1, fun x hx y ⟨hyc, hya⟩ ↦ ?_⟩
    by_cases hyb : y ∈ b.1
    · exact hab.2 x hx y ⟨hyb, hya⟩
    · exact hbc.2 x (hab.1 hx) y ⟨hyc, hyb⟩
  have hub : ∀ c : Set α, IsChain r c → ∃ ub : α, ∀ a ∈ c, r a ub := by
    intro c hc
    let U : Set B := ⋃ S ∈ c, S.1
    have hUA : U ⊆ A := Set.iUnion₂_subset fun S _ ↦ S.2.1
    have hUwo : ∀ T ⊆ U, T.Nonempty → ∃ m ∈ T, ∀ x ∈ T, x ≤ m := by
      intro T hTU ⟨t₀, ht₀⟩
      obtain ⟨S₀, hS₀c, ht₀S₀⟩ := Set.mem_iUnion₂.mp (hTU ht₀)
      obtain ⟨m, hmTS₀, hmmax⟩ := S₀.2.2 (T ∩ S₀.1) Set.inter_subset_right ⟨t₀, ht₀, ht₀S₀⟩
      refine ⟨m, hmTS₀.1, fun y hyT ↦ ?_⟩
      obtain ⟨S₁, hS₁c, hyS₁⟩ := Set.mem_iUnion₂.mp (hTU hyT)
      rcases eq_or_ne S₀ S₁ with rfl | hne
      · exact hmmax y ⟨hyT, hyS₁⟩
      · rcases hc hS₀c hS₁c hne with h01 | h10
        · by_cases hyS₀ : y ∈ S₀.1
          · exact hmmax y ⟨hyT, hyS₀⟩
          · exact (h01.2 m hmTS₀.2 y ⟨hyS₁, hyS₀⟩).le
        · exact hmmax y ⟨hyT, h10.1 hyS₁⟩
    refine ⟨⟨U, hUA, hUwo⟩, fun S hSc ↦ ⟨Set.subset_biUnion_of_mem hSc, ?_⟩⟩
    intro x hxS y ⟨hyU, hyS⟩
    obtain ⟨S₁, hS₁c, hyS₁⟩ := Set.mem_iUnion₂.mp hyU
    have hne : S ≠ S₁ := fun h ↦ hyS (h ▸ hyS₁)
    have hSS₁ : r S S₁ := (hc hSc hS₁c hne).resolve_right fun h10 ↦ hyS (h10.1 hyS₁)
    exact hSS₁.2 x hxS y ⟨hyS₁, hyS⟩
  obtain ⟨S, hSmax⟩ := exists_maximal_of_chains_bounded hub htrans
  have hcof : ∀ u ∈ A, ∃ v ∈ S.1, v ≤ u := by
    intro u huA
    by_contra hno
    push Not at hno
    have hltS : ∀ v ∈ S.1, u < v := fun v hvS ↦
      lt_of_le_not_ge ((hA.le_total huA (S.2.1 hvS)).resolve_right (hno v hvS)) (hno v hvS)
    have hS'wo : ∀ T ⊆ insert u S.1, T.Nonempty → ∃ m ∈ T, ∀ x ∈ T, x ≤ m := by
      intro T hT hTne
      by_cases hTS : (T ∩ S.1).Nonempty
      · obtain ⟨m, hmTS, hmmax⟩ := S.2.2 (T ∩ S.1) Set.inter_subset_right hTS
        refine ⟨m, hmTS.1, fun x hxT ↦ ?_⟩
        rcases hT hxT with rfl | hxS
        · exact (hltS m hmTS.2).le
        · exact hmmax x ⟨hxT, hxS⟩
      · obtain ⟨t₀, ht₀⟩ := hTne
        have ht₀u : t₀ = u := (hT ht₀).resolve_right fun ht₀S ↦ hTS ⟨t₀, ht₀, ht₀S⟩
        refine ⟨u, ht₀u ▸ ht₀, fun x hxT ↦ ?_⟩
        have hxu : x = u := (hT hxT).resolve_right fun hxS ↦ hTS ⟨x, hxT, hxS⟩
        exact hxu ▸ le_rfl
    let S' : α := ⟨insert u S.1, Set.insert_subset_iff.mpr ⟨huA, S.2.1⟩, hS'wo⟩
    have hrSS' : r S S' := ⟨Set.subset_insert u S.1, fun x hxS y ⟨hyS', hyS⟩ ↦
      (hyS'.resolve_right hyS) ▸ hltS x hxS⟩
    have huS : u ∈ S.1 := (hSmax S' hrSS').1 (Set.mem_insert u S.1)
    exact (hltS u huS).ne rfl
  let S₀ : Set B := {x ∈ S.1 | ∃ y ∈ S.1, y < x}
  let S₁ : Set B := S.1 \ S₀
  have hS₁sub : S₁.Subsingleton := by
    intro x hx y hy
    have hnotx : ¬ ∃ z ∈ S.1, z < x := fun ⟨z, hzS, hzx⟩ ↦ hx.2 ⟨hx.1, z, hzS, hzx⟩
    have hnoty : ¬ ∃ z ∈ S.1, z < y := fun ⟨z, hzS, hzy⟩ ↦ hy.2 ⟨hy.1, z, hzS, hzy⟩
    rcases hA.le_total (S.2.1 hx.1) (S.2.1 hy.1) with hxy | hyx
    · rcases lt_or_eq_of_le hxy with hlt | rfl
      · exact False.elim (hnoty ⟨x, hx.1, hlt⟩)
      · rfl
    · rcases lt_or_eq_of_le hyx with hgt | rfl
      · exact False.elim (hnotx ⟨y, hy.1, hgt⟩)
      · rfl
  have hex_pred : ∀ x : S₀, ∃ s ∈ S.1, s < x.1 ∧ ∀ y ∈ S.1, y < x.1 → y ≤ s := by
    rintro ⟨x, hxS, y₀, hy₀S, hy₀x⟩
    obtain ⟨s, ⟨hsS, hsx⟩, hsmax⟩ :=
      S.2.2 {y ∈ S.1 | y < x} (fun _ h ↦ h.1) ⟨y₀, hy₀S, hy₀x⟩
    exact ⟨s, hsS, hsx, fun y hyS hyx ↦ hsmax y ⟨hyS, hyx⟩⟩
  choose s hsS hsx hsmax using hex_pred
  let P : Type _ := {b : B // b ≠ ⊥}
  let φ : S₀ → P := fun x ↦ ⟨x.1 \ s x, fun hbot ↦
    (hsx x).not_ge (sdiff_eq_bot_iff.mp hbot)⟩
  have hdisj : ∀ x₁ x₂ : S₀, x₁ ≠ x₂ → (φ x₁).1 ⊓ (φ x₂).1 = ⊥ := by
    have hlt_disj : ∀ x₁ x₂ : S₀, x₂.1 < x₁.1 → (φ x₁).1 ⊓ (φ x₂).1 = ⊥ := by
      intro x₁ x₂ h21
      have h2s : x₂.1 ≤ s x₁ := hsmax x₁ x₂.1 x₂.2.1 h21
      rw [← le_bot_iff]
      have hs1 : x₁.1 \ s x₁ ≤ (s x₁)ᶜ := by rw [sdiff_eq]; exact inf_le_right
      calc (x₁.1 \ s x₁) ⊓ (x₂.1 \ s x₂)
          ≤ (s x₁)ᶜ ⊓ x₂.1 := inf_le_inf hs1 sdiff_le
        _ ≤ (s x₁)ᶜ ⊓ s x₁ := inf_le_inf_left (s x₁)ᶜ h2s
        _ = ⊥ := compl_inf_self (s x₁)
    intro x₁ x₂ hne
    rcases hA.le_total (S.2.1 x₁.2.1) (S.2.1 x₂.2.1) with h12 | h21
    · rcases lt_or_eq_of_le h12 with hlt | heq
      · rw [inf_comm]; exact hlt_disj x₂ x₁ hlt
      · exact False.elim (hne (Subtype.ext heq))
    · rcases lt_or_eq_of_le h21 with hgt | heq
      · exact hlt_disj x₁ x₂ hgt
      · exact False.elim (hne (Subtype.ext heq.symm))
  have hφinj : Function.Injective φ := by
    intro x₁ x₂ heq
    by_contra hne
    have hbot : (φ x₁).1 = ⊥ := by
      have h := hdisj x₁ x₂ hne
      rw [← heq, inf_idem] at h
      exact h
    exact (φ x₁).2 hbot
  have hanti : IsAntichain (_root_.Forcing.Compat (P := P)) (Set.range φ) := by
    rw [_root_.Forcing.isAntichain_compat_iff]
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne ⟨w, hw₁, hw₂⟩
    have hne' : x₁ ≠ x₂ := fun h ↦ hne (congrArg φ h)
    exact w.2 (le_bot_iff.mp ((le_inf hw₁ hw₂).trans (hdisj x₁ x₂ hne').le))
  have hrange_cnt : Countable (Set.range φ) := Set.countable_coe_iff.mpr (hccc.countable hanti)
  have hS₀_cnt : S₀.Countable := by
    rw [← Set.countable_coe_iff]
    exact (Set.rangeFactorization_injective.mpr hφinj).countable
  have hSunion : S.1 = S₀ ∪ S₁ := by
    ext x
    exact ⟨fun hx ↦ by_cases (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨hx, h⟩),
      fun h ↦ h.elim (fun hx ↦ hx.1) (fun hx ↦ hx.1)⟩
  exact ⟨S.1, S.2.1, hSunion ▸ hS₀_cnt.union hS₁sub.countable, hcof⟩

/-- In any Boolean contact algebra `(B, C)` whose nonzero forcing poset `{b : B // b ≠ ⊥}`
satisfies the countable chain condition (`Forcing.HasCCC`), every Whitehead abstractive set
is $\omega$-abstractive. -/
theorem IsAbstractive.isOmegaAbstractive_of_hasCCC {C : B → B → Prop} [IsContactRelation C]
    (hccc : _root_.Forcing.HasCCC {b : B // b ≠ ⊥}) {A : Set B} (hA : IsAbstractive C A) :
    IsOmegaAbstractive C A := by
  classical
  obtain ⟨S, hSA, hScnt, hcof⟩ := exists_countable_cofinal_of_hasCCC hccc hA
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  obtain ⟨s₀, hs₀S, _⟩ := hcof a₀ ha₀
  have hSne : Nonempty S := ⟨⟨s₀, hs₀S⟩⟩
  have hSsub_cnt : Countable S := hScnt.to_subtype
  obtain ⟨c, hc⟩ := exists_surjective_nat S
  have hex_next : ∀ cur : A, ∀ t : S, ∃ nxt : A,
      wellInsideOfContact C nxt.1 cur.1 ∧ nxt.1 < cur.1 ∧ nxt.1 ≤ t.1 := by
    intro cur t
    obtain ⟨w, hwA, hwlt⟩ := hA.exists_lt cur.2
    have hwcur : wellInsideOfContact C w cur.1 := by
      rcases hA.linear cur.1 cur.2 w hwA with heq | hcurw | hwcur
      · exact False.elim (hwlt.ne heq.symm)
      · exact False.elim (hwlt.not_ge (le_of_wellInsideOfContact hcurw))
      · exact hwcur
    let m : B := if w ≤ t.1 then w else t.1
    have hmA : m ∈ A := by
      dsimp [m]
      split_ifs
      · exact hwA
      · exact hSA t.2
    have hmw : m ≤ w := by
      dsimp [m]
      split_ifs with hwt
      · exact le_rfl
      · exact (hA.le_total hwA (hSA t.2)).resolve_left hwt
    have hmt : m ≤ t.1 := by
      dsimp [m]
      split_ifs with hwt
      · exact hwt
      · exact le_rfl
    exact ⟨⟨m, hmA⟩, wellInsideOfContact_mono hmw hwcur le_rfl, hmw.trans_lt hwlt, hmt⟩
  let seq : ℕ → A := Nat.rec ⟨(c 0).1, hSA (c 0).2⟩
    fun n cur ↦ Classical.choose (hex_next cur (c (n + 1)))
  let f : ℕ → B := fun n ↦ (seq n).1
  have hfprop : ∀ n : ℕ, wellInsideOfContact C (f (n + 1)) (f n) ∧
      f (n + 1) < f n ∧ f (n + 1) ≤ (c (n + 1)).1 :=
    fun n ↦ Classical.choose_spec (hex_next (seq n) (c (n + 1)))
  have hfstep : ∀ n : ℕ, wellInsideOfContact C (f (n + 1)) (f n) :=
    fun n ↦ (hfprop n).1
  have hfrange : IsAbstractive C (Set.range f) := by
    refine ⟨⟨f 0, 0, rfl⟩, ?_, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      exact hA.bot_notMem (hn ▸ (seq n).2)
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · exact Or.inr (Or.inr (wellInside_seq_antitone hfstep hmn))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (wellInside_seq_antitone hfstep hnm))
    · rintro ⟨_, ⟨n, rfl⟩, hnmin⟩
      exact (hfprop n).2.1.not_ge (hnmin (f (n + 1)) ⟨n + 1, rfl⟩)
  have hsim : IsSimilar A (Set.range f) := by
    refine ⟨fun u huA ↦ ?_, covers_of_subset (Set.range_subset_iff.mpr fun n ↦ (seq n).2)⟩
    obtain ⟨v, hvS, hvu⟩ := hcof u huA
    obtain ⟨k, hk⟩ := hc ⟨v, hvS⟩
    have hk' : (c k).1 = v := congrArg Subtype.val hk
    cases k with
    | zero =>
      refine ⟨f 0, ⟨0, rfl⟩, le_trans ?_ hvu⟩
      change (c 0).1 ≤ v
      exact hk'.le
    | succ m =>
      exact ⟨f (m + 1), ⟨m + 1, rfl⟩, ((hfprop m).2.2.trans hk'.le).trans hvu⟩
  exact ⟨hA, f, hfstep, hfrange, hsim⟩

/-- **Biacino–Gerla–Gruszczyński Representative Coincidence**: in an atomless Boolean contact
algebra `(B, C)` satisfying the countable chain condition, dense interpolation `(DV6)`, density
`(DV7)`, and the connectedness axiom `(C5)`, Grzegorczyk representatives and Whitehead
representatives coincide (`IsGRepresentative C Q ↔ IsWhiteheadRepresentative C Q`). -/
theorem isGRepresentative_iff_isWhiteheadRepresentative {C : B → B → Prop} [IsContactRelation C]
    (hatomless : ∀ a : B, ¬ IsAtom a)
    (hDV6 : ∀ x y : B, wellInsideOfContact C x y →
      ∃ z : B, wellInsideOfContact C x z ∧ wellInsideOfContact C z y)
    (hDV7 : ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInsideOfContact C y x)
    (hconn : SatisfiesConnectednessAxiom C)
    (hccc : _root_.Forcing.HasCCC {b : B // b ≠ ⊥})
    (Q : Set B) :
    IsGRepresentative C Q ↔ IsWhiteheadRepresentative C Q :=
  ⟨fun hQ ↦ hQ.isWhiteheadRepresentative hatomless hDV7,
   fun hQ ↦ (hQ.isAbstractive.isOmegaAbstractive_of_hasCCC hccc).isGRepresentative_of_whitehead
     hDV6 hconn hQ⟩

end CCCAndCoincidence

/-- Similarity of subsets preserves existence of a lower bound below `x`. -/
lemma exists_le_congr_of_isSimilar {B : Type*} [BooleanAlgebra B]
    {A₁ A₂ : Set B} (hsim : IsSimilar A₁ A₂) (x : B) :
    (∃ u ∈ A₁, u ≤ x) ↔ ∃ u ∈ A₂, u ≤ x :=
  ⟨fun ⟨u, hu, hux⟩ ↦ let ⟨v, hv, hvu⟩ := hsim.1 u hu; ⟨v, hv, hvu.trans hux⟩,
   fun ⟨u, hu, hux⟩ ↦ let ⟨v, hv, hvu⟩ := hsim.2 u hu; ⟨v, hv, hvu.trans hux⟩⟩

namespace WhiteheadPoint

section Topology

variable {B : Type*} [BooleanAlgebra B] (C : B → B → Prop)

/-- Basic open subset `WhiteheadPoint.basicSet C x` of `WhiteheadPoint C`, consisting of all
Whitehead points `[A]` whose representatives contain a member `u ≤ x`. -/
@[expose] def basicSet (x : B) : Set (WhiteheadPoint C) :=
  {p | Quotient.liftOn p.1 (fun A ↦ ∃ u ∈ A.1, u ≤ x)
    fun _ _ hsim ↦ propext (exists_le_congr_of_isSimilar hsim x)}

/-- Membership characterization for `WhiteheadPoint.basicSet` on quotient classes. -/
@[simp, grind =]
lemma mem_basicSet_mk {C : B → B → Prop} (A : AbstractiveSet C)
    (hA : IsWhiteheadRepresentative C A.1) (x : B) :
    WhiteheadPoint.mk A hA ∈ basicSet C x ↔ ∃ u ∈ A.1, u ≤ x :=
  Iff.rfl

/-- The canonical topology on `WhiteheadPoint C`, generated by `Set.range (basicSet C)`. -/
instance instTopologicalSpace : _root_.TopologicalSpace (WhiteheadPoint C) :=
  _root_.TopologicalSpace.generateFrom (Set.range (basicSet C))

/-- Every basic set `WhiteheadPoint.basicSet C x` is open in `WhiteheadPoint C`. -/
theorem isOpen_basicSet (x : B) : IsOpen (basicSet C x) :=
  _root_.TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, rfl⟩

end Topology

end WhiteheadPoint

section PointEquivalenceAndHomeomorph

variable {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) [IsContactRelation C]

/-- **Biacino–Gerla–Gruszczyński Point Equivalence**: in an atomless ccc Boolean contact algebra
`(B, C)` satisfying `(DV6)`, `(DV7)`, and `(C5)`, the Whitehead point space `WhiteheadPoint C` is
canonically equivalent to the Grzegorczyk point space `GrzPoint C`. -/
noncomputable def whiteheadPointEquivGrzPoint
    (hatomless : ∀ a : B, ¬ IsAtom a)
    (hDV6 : ∀ x y : B, wellInsideOfContact C x y →
      ∃ z : B, wellInsideOfContact C x z ∧ wellInsideOfContact C z y)
    (hDV7 : ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInsideOfContact C y x)
    (hconn : SatisfiesConnectednessAxiom C)
    (hccc : _root_.Forcing.HasCCC {b : B // b ≠ ⊥}) :
    WhiteheadPoint C ≃ GrzPoint C where
  toFun p :=
    Quotient.hrecOn (motive := fun q : GeometricalObject C ↦ IsWhiteheadPoint q → GrzPoint C)
      p.1
      (fun A hA ↦ GrzPoint.ofGRepresentative
        ((isGRepresentative_iff_isWhiteheadRepresentative
          hatomless hDV6 hDV7 hconn hccc A.1).mpr hA))
      (fun A₁ A₂ hsim ↦ by
        refine Function.hfunext
          (propext ⟨fun h₁ ↦ h₁.of_isSimilar A₂.1 A₂.2 hsim,
            fun h₂ ↦ h₂.of_isSimilar A₁.1 A₁.2 (isSimilar_symm hsim)⟩)
          fun h₁ h₂ _ ↦ heq_of_eq ?_
        exact (GrzPoint.ofGRepresentative_eq_iff_mutual_cover _ _).mpr hsim)
      p.2
  invFun G :=
    WhiteheadPoint.ofGRepresentative hatomless hDV7 G.isGrzPoint.choose_spec.1
  left_inv p := by
    rcases p with ⟨q, hq⟩
    induction q using Quotient.ind with
    | _ A =>
      have hAG : IsGRepresentative C A.1 :=
        (isGRepresentative_iff_isWhiteheadRepresentative
          hatomless hDV6 hDV7 hconn hccc A.1).mpr hq
      let G : GrzPoint C := GrzPoint.ofGRepresentative hAG
      let Q : Set B := G.isGrzPoint.choose
      have hQ : IsGRepresentative C Q := G.isGrzPoint.choose_spec.1
      have hGQ : (G : Set B) = {y : B | ∃ x ∈ Q, x ≤ y} := G.isGrzPoint.choose_spec.2
      have hEqG : G = GrzPoint.ofGRepresentative hQ := by
        refine GrzPoint.ext (SetLike.ext fun y ↦ ?_)
        change y ∈ (G : Set B) ↔ y ∈ GrzPoint.ofGRepresentative hQ
        rw [hGQ, GrzPoint.mem_ofGRepresentative]
        rfl
      have hsim : IsSimilar A.1 Q :=
        (GrzPoint.ofGRepresentative_eq_iff_mutual_cover hAG hQ).mp hEqG
      exact WhiteheadPoint.ext (Quotient.sound (isSimilar_symm hsim))
  right_inv G := by
    let Q : Set B := G.isGrzPoint.choose
    have hQ : IsGRepresentative C Q := G.isGrzPoint.choose_spec.1
    have hGQ : (G : Set B) = {y : B | ∃ x ∈ Q, x ≤ y} := G.isGrzPoint.choose_spec.2
    exact GrzPoint.ext (SetLike.ext fun y ↦ by
      change y ∈ GrzPoint.ofGRepresentative _ ↔ y ∈ G
      rw [GrzPoint.mem_ofGRepresentative, ← SetLike.mem_coe, hGQ]
      rfl)

/-- Membership in `whiteheadPointEquivGrzPoint` coincides with membership in
`WhiteheadPoint.basicSet`. -/
@[simp, grind =]
lemma mem_whiteheadPointEquivGrzPoint_iff
    (hatomless : ∀ a : B, ¬ IsAtom a)
    (hDV6 : ∀ x y : B, wellInsideOfContact C x y →
      ∃ z : B, wellInsideOfContact C x z ∧ wellInsideOfContact C z y)
    (hDV7 : ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInsideOfContact C y x)
    (hconn : SatisfiesConnectednessAxiom C)
    (hccc : _root_.Forcing.HasCCC {b : B // b ≠ ⊥})
    (p : WhiteheadPoint C) (x : B) :
    x ∈ whiteheadPointEquivGrzPoint C hatomless hDV6 hDV7 hconn hccc p ↔
      p ∈ WhiteheadPoint.basicSet C x := by
  rcases p with ⟨q, hq⟩
  induction q using Quotient.ind with
  | _ A => rfl

/-- Topological homeomorphism `WhiteheadPoint C ≃ₜ GrzPoint C` induced by
`whiteheadPointEquivGrzPoint`. -/
noncomputable def whiteheadPointHomeomorph
    (hatomless : ∀ a : B, ¬ IsAtom a)
    (hDV6 : ∀ x y : B, wellInsideOfContact C x y →
      ∃ z : B, wellInsideOfContact C x z ∧ wellInsideOfContact C z y)
    (hDV7 : ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ wellInsideOfContact C y x)
    (hconn : SatisfiesConnectednessAxiom C)
    (hccc : _root_.Forcing.HasCCC {b : B // b ≠ ⊥}) :
    WhiteheadPoint C ≃ₜ GrzPoint C where
  toEquiv := whiteheadPointEquivGrzPoint C hatomless hDV6 hDV7 hconn hccc
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨x, rfl⟩
    change IsOpen (whiteheadPointEquivGrzPoint C hatomless hDV6 hDV7 hconn hccc ⁻¹'
      GrzPoint.basicSet C x)
    have hpre : whiteheadPointEquivGrzPoint C hatomless hDV6 hDV7 hconn hccc ⁻¹'
        GrzPoint.basicSet C x = WhiteheadPoint.basicSet C x :=
      Set.ext fun p ↦ mem_whiteheadPointEquivGrzPoint_iff
        C hatomless hDV6 hDV7 hconn hccc p x
    rw [hpre]
    exact WhiteheadPoint.isOpen_basicSet C x
  continuous_invFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨x, rfl⟩
    change IsOpen ((whiteheadPointEquivGrzPoint C hatomless hDV6 hDV7 hconn hccc).symm ⁻¹'
      WhiteheadPoint.basicSet C x)
    have hpre : (whiteheadPointEquivGrzPoint C hatomless hDV6 hDV7 hconn hccc).symm ⁻¹'
        WhiteheadPoint.basicSet C x = GrzPoint.basicSet C x := by
      ext G
      rw [Set.mem_preimage, ← mem_whiteheadPointEquivGrzPoint_iff
        C hatomless hDV6 hDV7 hconn hccc, Equiv.apply_symm_apply]
      rfl
    rw [hpre]
    exact GrzPoint.isOpen_basicSet C x

end PointEquivalenceAndHomeomorph

/-- Under the Biacino–Gerla–Gruszczyński hypotheses on a Grzegorczyk contact algebra `(B, C)`,
`WhiteheadPoint C` is a concentric topological space (`TopologicalSpace.IsConcentricSpace`). -/
theorem WhiteheadPoint.isConcentricSpace {B : Type*} [BooleanAlgebra B]
    (C : B → B → Prop) [IsGrzegorczykContact C]
    (hatomless : ∀ a : B, ¬ IsAtom a)
    (hDV6 : ∀ x y : B, wellInsideOfContact C x y →
      ∃ z : B, wellInsideOfContact C x z ∧ wellInsideOfContact C z y)
    (hconn : SatisfiesConnectednessAxiom C)
    (hccc : _root_.Forcing.HasCCC {b : B // b ≠ ⊥}) :
    _root_.TopologicalSpace.IsConcentricSpace (WhiteheadPoint C) :=
  (whiteheadPointHomeomorph C hatomless hDV6
    (fun _ hx ↦ exists_ne_bot_wellInside_of_isGrzegorczykContact hx)
    hconn hccc).isConcentricSpace_iff.mpr inferInstance

/-- Equivalence between `wellInsideOfContact` and `TopologicalSpace.RegularOpen.wellInside` for the
contact relation induced by `RegularOpen.wellInside`. -/
lemma regularOpen_wellInsideOfContact_iff {X : Type*} [_root_.TopologicalSpace X]
    {U V : _root_.TopologicalSpace.RegularOpen X} :
    wellInsideOfContact
        (PaperLib.Order.DeVries.contactOfWellInside
          (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := X)))
        U V ↔
      PaperLib.TopologicalSpace.RegularOpen.wellInside U V := by
  rw [wellInsideOfContact_iff, PaperLib.Order.DeVries.contactOfWellInside_iff, compl_compl,
    not_not]

section EuclideanRealization

open scoped Topology

/-- Canonical homeomorphism between `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) and the Whitehead
point space `WhiteheadPoint C` of its regular open contact algebra. -/
noncomputable def euclideanSpaceWhiteheadHomeomorph (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) ≃ₜ
      WhiteheadPoint (PaperLib.Order.DeVries.contactOfWellInside
        (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := EuclideanSpace ℝ (Fin n)))) := by
  let X := EuclideanSpace ℝ (Fin n)
  let C := PaperLib.Order.DeVries.contactOfWellInside
    (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := X))
  have hconc : _root_.TopologicalSpace.IsConcentricSpace X :=
    _root_.TopologicalSpace.isConcentricSpace_euclideanSpace n
  have hsuslin : _root_.TopologicalSpace.HasSuslinProperty X :=
    _root_.TopologicalSpace.HasSuslinProperty.of_secondCountableTopology X
  have hgrz : IsGrzegorczykContact C :=
    PaperLib.TopologicalSpace.RegularOpen.isGrzegorczykContact
  have hnt : Nontrivial X :=
    ⟨⟨(WithLp.equiv 2 (Fin n → ℝ)).symm fun _ ↦ 1, 0,
      fun h ↦ one_ne_zero (congrFun (congrArg (WithLp.equiv 2 (Fin n → ℝ)) h) 0)⟩⟩
  have hneBot : ∀ x : X, Filter.NeBot (𝓝[≠] x) := fun x ↦
    @ConnectedSpace.neBot_nhdsWithin_compl_of_nontrivial_of_t1space X _ _ hnt _ x
  have hatomless : ∀ U : _root_.TopologicalSpace.RegularOpen X, ¬ IsAtom U :=
    PaperLib.TopologicalSpace.RegularOpen.forall_not_isAtom (X := X)
  have hDV6 : ∀ U V : _root_.TopologicalSpace.RegularOpen X, wellInsideOfContact C U V →
      ∃ W : _root_.TopologicalSpace.RegularOpen X,
        wellInsideOfContact C U W ∧ wellInsideOfContact C W V := by
    intro U V hUV
    rw [regularOpen_wellInsideOfContact_iff] at hUV
    obtain ⟨W, hUW, hWV⟩ := PaperLib.TopologicalSpace.RegularOpen.exists_wellInside_between hUV
    exact ⟨W, regularOpen_wellInsideOfContact_iff.mpr hUW,
      regularOpen_wellInsideOfContact_iff.mpr hWV⟩
  have hDV7 : ∀ U : _root_.TopologicalSpace.RegularOpen X, U ≠ ⊥ →
      ∃ V : _root_.TopologicalSpace.RegularOpen X, V ≠ ⊥ ∧ wellInsideOfContact C V U :=
    fun _ hU ↦ exists_ne_bot_wellInside_of_isGrzegorczykContact hU
  have hconn : SatisfiesConnectednessAxiom C :=
    (PaperLib.TopologicalSpace.RegularCloseds.contactIsoRegularOpen X)
      |>.satisfiesConnectednessAxiom_iff.mpr
      (PaperLib.TopologicalSpace.RegularCloseds.satisfiesConnectednessAxiom_iff_connectedSpace.mpr
        inferInstance)
  have hccc : _root_.Forcing.HasCCC {U : _root_.TopologicalSpace.RegularOpen X // U ≠ ⊥} :=
    PaperLib.Forcing.hasCCC_nonzero_of_hasSuslinProperty hsuslin
  exact (PaperLib.TopologicalSpace.grzPointHomeomorph X hsuslin).trans
    (whiteheadPointHomeomorph C hatomless hDV6 hDV7 hconn hccc).symm

/-- **Euclidean Realization of Whitehead Points**: for every positive dimension `n : ℕ`
(`[NeZero n]`), `TopologicalSpace.RegularOpen (EuclideanSpace ℝ (Fin n))` is an atomless
complete Grzegorczyk contact algebra satisfying `(DV6)`, `(DV7)`, `SatisfiesConnectednessAxiom`,
and `Forcing.HasCCC`, its Grzegorczyk and Whitehead representatives coincide
(`IsGRepresentative C ↔ IsWhiteheadRepresentative C`), and `WhiteheadPoint C` is nonempty and
homeomorphic to `EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanSpace_regularOpen_whitehead_realization (n : ℕ) [NeZero n] :
    let X := EuclideanSpace ℝ (Fin n)
    let C := PaperLib.Order.DeVries.contactOfWellInside
      (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := X))
    (∀ U : _root_.TopologicalSpace.RegularOpen X, ¬ IsAtom U) ∧
      IsGrzegorczykContact C ∧
      (∀ U V : _root_.TopologicalSpace.RegularOpen X, wellInsideOfContact C U V →
        ∃ W : _root_.TopologicalSpace.RegularOpen X,
          wellInsideOfContact C U W ∧ wellInsideOfContact C W V) ∧
      (∀ U : _root_.TopologicalSpace.RegularOpen X, U ≠ ⊥ →
        ∃ V : _root_.TopologicalSpace.RegularOpen X, V ≠ ⊥ ∧ wellInsideOfContact C V U) ∧
      SatisfiesConnectednessAxiom C ∧
      _root_.Forcing.HasCCC {U : _root_.TopologicalSpace.RegularOpen X // U ≠ ⊥} ∧
      (∀ Q : Set (_root_.TopologicalSpace.RegularOpen X),
        IsGRepresentative C Q ↔ IsWhiteheadRepresentative C Q) ∧
      Nonempty (WhiteheadPoint C) ∧
      Nonempty (X ≃ₜ WhiteheadPoint C) := by
  let X := EuclideanSpace ℝ (Fin n)
  let C := PaperLib.Order.DeVries.contactOfWellInside
    (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := X))
  have hconc : _root_.TopologicalSpace.IsConcentricSpace X :=
    _root_.TopologicalSpace.isConcentricSpace_euclideanSpace n
  have hsuslin : _root_.TopologicalSpace.HasSuslinProperty X :=
    _root_.TopologicalSpace.HasSuslinProperty.of_secondCountableTopology X
  have hgrz : IsGrzegorczykContact C :=
    PaperLib.TopologicalSpace.RegularOpen.isGrzegorczykContact
  have hnt : Nontrivial X :=
    ⟨⟨(WithLp.equiv 2 (Fin n → ℝ)).symm fun _ ↦ 1, 0,
      fun h ↦ one_ne_zero (congrFun (congrArg (WithLp.equiv 2 (Fin n → ℝ)) h) 0)⟩⟩
  have hneBot : ∀ x : X, Filter.NeBot (𝓝[≠] x) := fun x ↦
    @ConnectedSpace.neBot_nhdsWithin_compl_of_nontrivial_of_t1space X _ _ hnt _ x
  have hatomless : ∀ U : _root_.TopologicalSpace.RegularOpen X, ¬ IsAtom U :=
    PaperLib.TopologicalSpace.RegularOpen.forall_not_isAtom (X := X)
  have hDV6 : ∀ U V : _root_.TopologicalSpace.RegularOpen X, wellInsideOfContact C U V →
      ∃ W : _root_.TopologicalSpace.RegularOpen X,
        wellInsideOfContact C U W ∧ wellInsideOfContact C W V := by
    intro U V hUV
    rw [regularOpen_wellInsideOfContact_iff] at hUV
    obtain ⟨W, hUW, hWV⟩ := PaperLib.TopologicalSpace.RegularOpen.exists_wellInside_between hUV
    exact ⟨W, regularOpen_wellInsideOfContact_iff.mpr hUW,
      regularOpen_wellInsideOfContact_iff.mpr hWV⟩
  have hDV7 : ∀ U : _root_.TopologicalSpace.RegularOpen X, U ≠ ⊥ →
      ∃ V : _root_.TopologicalSpace.RegularOpen X, V ≠ ⊥ ∧ wellInsideOfContact C V U :=
    fun _ hU ↦ exists_ne_bot_wellInside_of_isGrzegorczykContact hU
  have hconn : SatisfiesConnectednessAxiom C :=
    (PaperLib.TopologicalSpace.RegularCloseds.contactIsoRegularOpen X)
      |>.satisfiesConnectednessAxiom_iff.mpr
      (PaperLib.TopologicalSpace.RegularCloseds.satisfiesConnectednessAxiom_iff_connectedSpace.mpr
        inferInstance)
  have hccc : _root_.Forcing.HasCCC {U : _root_.TopologicalSpace.RegularOpen X // U ≠ ⊥} :=
    PaperLib.Forcing.hasCCC_nonzero_of_hasSuslinProperty hsuslin
  have hcoinc : ∀ Q : Set (_root_.TopologicalSpace.RegularOpen X),
      IsGRepresentative C Q ↔ IsWhiteheadRepresentative C Q :=
    isGRepresentative_iff_isWhiteheadRepresentative hatomless hDV6 hDV7 hconn hccc
  have hhomeo : X ≃ₜ WhiteheadPoint C := euclideanSpaceWhiteheadHomeomorph n
  exact ⟨hatomless, hgrz, hDV6, hDV7, hconn, hccc, hcoinc, ⟨hhomeo 0⟩, ⟨hhomeo⟩⟩

/-- Boundary sharpness for dimension `n = 0`: on the singleton space `EuclideanSpace ℝ (Fin 0)`,
`RegularOpen` is atomic (`IsAtom ⊤`), `GrzPoint C` is nonempty, whereas `WhiteheadPoint C` is
empty (`IsEmpty (WhiteheadPoint C)`). -/
theorem isEmpty_whiteheadPoint_euclideanSpace_zero :
    let X := EuclideanSpace ℝ (Fin 0)
    let C := PaperLib.Order.DeVries.contactOfWellInside
      (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := X))
    IsAtom (⊤ : _root_.TopologicalSpace.RegularOpen X) ∧
      Nonempty (GrzPoint C) ∧
      IsEmpty (WhiteheadPoint C) := by
  let X := EuclideanSpace ℝ (Fin 0)
  let C := PaperLib.Order.DeVries.contactOfWellInside
    (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := X))
  have hconc : _root_.TopologicalSpace.IsConcentricSpace X :=
    _root_.TopologicalSpace.isConcentricSpace_euclideanSpace 0
  have hgrz : IsGrzegorczykContact C :=
    PaperLib.TopologicalSpace.RegularOpen.isGrzegorczykContact
  have hsub : Subsingleton X :=
    ⟨fun x y ↦ (WithLp.equiv 2 (Fin 0 → ℝ)).injective (Subsingleton.elim _ _)⟩
  have hdich : ∀ U : _root_.TopologicalSpace.RegularOpen X, U = ⊥ ∨ U = ⊤ := by
    intro U
    rcases Set.eq_empty_or_nonempty (U : Set X) with hemp | ⟨x, hx⟩
    · exact Or.inl (_root_.TopologicalSpace.RegularOpen.ext hemp)
    · refine Or.inr (_root_.TopologicalSpace.RegularOpen.ext (Set.eq_univ_of_forall fun y ↦ ?_))
      rwa [Subsingleton.elim y x]
  have hatom : IsAtom (⊤ : _root_.TopologicalSpace.RegularOpen X) := by
    refine ⟨top_ne_bot, fun U hU ↦ (hdich U).resolve_right hU.ne⟩
  have hgrz_ne : Nonempty (GrzPoint C) :=
    GrzPoint.nonempty_iff_nontrivial.mpr inferInstance
  have hwhite_empty : IsEmpty (WhiteheadPoint C) := by
    refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    induction p using Quotient.inductionOn with
    | _ A =>
      have hA : IsAbstractive C A.1 := hp.isAbstractive
      obtain ⟨x, hxA⟩ := hA.nonempty
      have hxtop : x = ⊤ := (hdich x).resolve_left (hA.ne_bot hxA)
      refine hA.no_min ⟨x, hxA, fun y hyA ↦ ?_⟩
      rw [hxtop, (hdich y).resolve_left (hA.ne_bot hyA)]
  exact ⟨hatom, hgrz_ne, hwhite_empty⟩

end EuclideanRealization

end PaperLib.BooleanContactAlgebra
