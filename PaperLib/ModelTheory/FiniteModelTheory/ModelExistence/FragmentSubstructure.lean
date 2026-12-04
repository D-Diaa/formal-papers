module

public import Mathlib.ModelTheory.ElementarySubstructures
public import TauCeti.ModelTheory.ModelExistence.DirectedUnion
public import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
public import TauCeti.ModelTheory.ModelExistence.FragmentType
public import TauCeti.ModelTheory.ModelExistence.LowenheimSkolem

import TauCeti.ModelTheory.ModelExistence.DirectLimit

/-!
# Fragment-Elementary Substructures, Witness Hulls, One-Sided Preservation, and Direct Limits

Let `A` be a fragment of `L_{ω₁ω}` and `M` an `L`-structure. This module develops bundled
`A`-elementary substructures of `M` (`FirstOrder.Language.Fragment.ElementarySubstructure`),
bundled `A`-elementary witness hulls (`FirstOrder.Language.Fragment.elementaryHull`), one-sided
preservation and `NegationClosed` equivalences with sharp `[Nontrivial]` counterexamples on
`Fin 2` over `Language.empty`, and fragment types and partial-type omission in direct limits of
`A`-elementary embeddings (`FirstOrder.Language.DirectLimit.fragmentType_of`,
`FirstOrder.Language.DirectLimit.omitsType_iff`,
`FirstOrder.Language.DirectLimit.omitsType_of_cofinal`,
`FirstOrder.Language.DirectLimit.omitsType_iff_cofinal`).

## Main declarations

* `FirstOrder.Language.Fragment.ElementarySubstructure`, `ElementarySubstructure.inclusion`,
  `ElementarySubstructure.restrict`, `ElementarySubstructure.directedSup`,
  `ElementarySubstructure.chainSup`, `ElementarySubstructure.equivFirstOrder`,
  `ElementarySubstructure.toElementarySubstructure`, `ElementarySubstructure.toElementaryEmbedding`.
* `FirstOrder.Language.Fragment.elementaryHull`, `Fragment.lift_mk_elementaryHull_le`,
  `Fragment.lift_mk_elementaryHull_le_max`, `Fragment.instCountableElementaryHull`,
  `Fragment.FormationClosed.lift_mk_elementaryHull_le_max`.
* `FirstOrder.Language.aElementary_iff_forall_realize_imp`,
  `FirstOrder.Language.aElementary_iff_forall_fragmentType_subset`,
  `FirstOrder.Language.Fragment.NegationClosed.fragmentType_subset_iff`,
  `FirstOrder.Language.Fragment.NegationClosed.aElementary_iff_forall_realize_comp_imp`,
  `FirstOrder.Language.Fragment.NegationClosed.aElementary_iff_forall_fragmentType_comp_subset`,
  `FirstOrder.Language.Fragment.NegationClosed.aElementary_tfae`,
  `FirstOrder.Language.Fragment.emptySingletonZeroSubstructure`,
  `FirstOrder.Language.Fragment.allEqualFragment`,
  `FirstOrder.Language.Fragment.notAllEqualFragment`.
* `FirstOrder.Language.DirectLimit.exists_tuple_of`, `DirectLimit.fragmentType_of`,
  `FirstOrder.Language.DirectLimit.omitsType_iff`, `DirectLimit.omitsType_of_cofinal`,
  `FirstOrder.Language.DirectLimit.omitsType_iff_cofinal`.
-/

@[expose] public section

open Cardinal

universe u v w w' wι

namespace FirstOrder.Language

section SubstructureFirstOrder

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- `S : L.Substructure M` is first-order elementary iff `S.subtype` is
`(Fragment.firstOrder L)`-elementary. -/
@[simp, grind =] theorem Substructure.aElementary_firstOrder_subtype_iff {S : L.Substructure M} :
    AElementary (Fragment.firstOrder L) S.subtype ↔ S.IsElementary := aElementary_firstOrder_iff

end SubstructureFirstOrder

namespace Fragment

/-! ### Bundled `A`-elementary substructures -/

section ElementarySubstructure

variable {L : Language.{u, v}}

/-- An **`A`-elementary substructure** of `M` relative to `A : Fragment L` is a substructure
`S : L.Substructure M` whose inclusion `S.subtype : S ↪[L] M` is `A`-elementary. -/
structure ElementarySubstructure (A : Fragment L) (M : Type w) [L.Structure M] where
  /-- The underlying `L`-substructure of `M`. -/
  toSubstructure : L.Substructure M
  /-- The canonical inclusion of `toSubstructure` into `M` is `A`-elementary. -/
  aElementary' : AElementary A toSubstructure.subtype

namespace ElementarySubstructure

variable {M : Type w} [L.Structure M] {A B C : Fragment L}

attribute [coe] toSubstructure

/-- Coercion from an `A`-elementary substructure to its underlying `L`-substructure. -/
instance instCoeOutSubstructure : CoeOut (A.ElementarySubstructure M) (L.Substructure M) :=
  ⟨toSubstructure⟩

/-- `A`-elementary substructures are `SetLike` via the carrier of their underlying substructure. -/
instance instSetLike : SetLike (A.ElementarySubstructure M) M where
  coe S := S.toSubstructure.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr; exact SetLike.coe_injective h

/-- `A`-elementary substructures are partially ordered by carrier inclusion. -/
instance instPartialOrder : PartialOrder (A.ElementarySubstructure M) :=
  .ofSetLike (A.ElementarySubstructure M)

/-- Induced `L`-structure on the carrier subtype of an `A`-elementary substructure. -/
instance inducedStructure (S : A.ElementarySubstructure M) : L.Structure S :=
  Substructure.inducedStructure (S := S.toSubstructure)

/-- Forgetting `A`-elementarity to the underlying `L`-substructure is injective. -/
theorem toSubstructure_injective :
    Function.Injective (toSubstructure : A.ElementarySubstructure M → L.Substructure M) := by
  intro S₁ S₂ h; cases S₁; cases S₂; congr

/-- Two `A`-elementary substructures have the same underlying `L`-substructure iff they are
equal. -/
@[simp, grind =] theorem toSubstructure_inj {S₁ S₂ : A.ElementarySubstructure M} :
    (S₁ : L.Substructure M) = (S₂ : L.Substructure M) ↔ S₁ = S₂ := toSubstructure_injective.eq_iff

/-- Two `A`-elementary substructures are equal iff they have the same elements. -/
@[ext] theorem ext {S₁ S₂ : A.ElementarySubstructure M} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- The underlying set of `(S : L.Substructure M)` equals `(S : Set M)`. -/
@[simp] theorem coe_toSubstructure (S : A.ElementarySubstructure M) :
    ((S : L.Substructure M) : Set M) = (S : Set M) := rfl

/-- Membership in `(S : L.Substructure M)` coincides with membership in `S`. -/
@[simp, grind =] theorem mem_toSubstructure {S : A.ElementarySubstructure M} {x : M} :
    x ∈ (S : L.Substructure M) ↔ x ∈ S := Iff.rfl

/-- The `carrier` field of `(S : L.Substructure M)` equals `(S : Set M)`. -/
@[simp] theorem carrier_toSubstructure (S : A.ElementarySubstructure M) :
    (S : L.Substructure M).carrier = (S : Set M) := rfl

/-- Order characterization on `A.ElementarySubstructure M` by carrier inclusion. -/
theorem le_def {S₁ S₂ : A.ElementarySubstructure M} : S₁ ≤ S₂ ↔ (S₁ : Set M) ⊆ (S₂ : Set M) :=
  Iff.rfl

/-- Coercing to `L.Substructure M` reflects and preserves `(· ≤ ·)`. -/
@[simp, grind =] theorem toSubstructure_le_toSubstructure {S₁ S₂ : A.ElementarySubstructure M} :
    (S₁ : L.Substructure M) ≤ (S₂ : L.Substructure M) ↔ S₁ ≤ S₂ := Iff.rfl

/-- Coercing to `L.Substructure M` reflects and preserves `(· < ·)`. -/
@[simp, grind =] theorem toSubstructure_lt_toSubstructure {S₁ S₂ : A.ElementarySubstructure M} :
    (S₁ : L.Substructure M) < (S₂ : L.Substructure M) ↔ S₁ < S₂ := Iff.rfl

/-- The subtype inclusion of `(S : L.Substructure M)` into `M` is `A`-elementary. -/
@[simp] theorem aElementary_toSubstructure (S : A.ElementarySubstructure M) :
    AElementary A (S : L.Substructure M).subtype := S.aElementary'

/-- Canonical `L`-embedding of `S : A.ElementarySubstructure M` into `M`. -/
def subtype (S : A.ElementarySubstructure M) : S ↪[L] M := S.toSubstructure.subtype

/-- Definitional unfolding of `ElementarySubstructure.subtype`. -/
theorem subtype_def (S : A.ElementarySubstructure M) : S.subtype = (S : L.Substructure M).subtype :=
  rfl

/-- Evaluating `S.subtype` on `x : S` returns the underlying element `(x : M)`. -/
@[simp, grind =] theorem subtype_apply (S : A.ElementarySubstructure M) (x : S) :
    S.subtype x = x := rfl

/-- Coercing `S.subtype` to a function yields `Subtype.val`. -/
@[simp] theorem coe_subtype (S : A.ElementarySubstructure M) :
    ⇑S.subtype = (Subtype.val : S → M) := rfl

/-- The canonical embedding `S.subtype` is injective. -/
theorem subtype_injective (S : A.ElementarySubstructure M) : Function.Injective S.subtype :=
  Subtype.coe_injective

/-- The canonical inclusion `S.subtype : S ↪[L] M` is `A`-elementary. -/
@[simp] theorem aElementary_subtype (S : A.ElementarySubstructure M) : AElementary A S.subtype :=
  S.aElementary'

/-- `⊤ : L.Substructure M` is `A`-elementary in `M` via `(Substructure.topEquiv).symm.aElementary A`
and two-out-of-three without unfolding `AElementary`. -/
theorem aElementary_top_subtype (A : Fragment L) :
    AElementary A (⊤ : L.Substructure M).subtype := by
  have he := (Substructure.topEquiv (L := L) (M := M)).symm.aElementary A
  have hcomp :
      (Substructure.topEquiv (L := L) (M := M)).symm.toEmbedding.comp
        (⊤ : L.Substructure M).subtype = Embedding.refl L (⊤ : L.Substructure M) := by ext x; rfl
  exact he.of_comp (hcomp.symm ▸ AElementary.refl A)

/-- `M`, viewed as `⊤`, is an `A`-elementary substructure of `M`. -/
instance instTop : Top (A.ElementarySubstructure M) := ⟨⟨⊤, aElementary_top_subtype A⟩⟩

/-- `⊤` is the greatest `A`-elementary substructure of `M`. -/
instance instOrderTop : OrderTop (A.ElementarySubstructure M) := ⟨fun _ x _ ↦ Set.mem_univ x⟩

/-- `A.ElementarySubstructure M` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (A.ElementarySubstructure M) := ⟨⊤⟩

/-- The underlying `L`-substructure of `⊤ : A.ElementarySubstructure M` is `⊤`. -/
@[simp] theorem toSubstructure_top : ((⊤ : A.ElementarySubstructure M) : L.Substructure M) = ⊤ :=
  rfl

/-- The underlying set of `⊤ : A.ElementarySubstructure M` is `Set.univ`. -/
@[simp, norm_cast] theorem coe_top : ((⊤ : A.ElementarySubstructure M) : Set M) = Set.univ := rfl

/-- Every element of `M` belongs to `⊤ : A.ElementarySubstructure M`. -/
@[simp] theorem mem_top (x : M) : x ∈ (⊤ : A.ElementarySubstructure M) := Set.mem_univ x

/-! ### Inclusions, contravariant restriction, and semantic reflection -/

/-- Canonical `L`-embedding `S₁ ↪[L] S₂` attached to `S₁ ≤ S₂` in `A.ElementarySubstructure M`. -/
def inclusion {S₁ S₂ : A.ElementarySubstructure M} (h : S₁ ≤ S₂) : S₁ ↪[L] S₂ :=
  Substructure.inclusion h

/-- Definitional unfolding of `ElementarySubstructure.inclusion`. -/
theorem inclusion_def {S₁ S₂ : A.ElementarySubstructure M} (h : S₁ ≤ S₂) :
    inclusion h = Substructure.inclusion h := rfl

/-- Coercing `inclusion h x` to `M` recovers `(x : M)`. -/
@[simp, grind =] theorem inclusion_apply {S₁ S₂ : A.ElementarySubstructure M} (h : S₁ ≤ S₂)
    (x : S₁) : (inclusion h x : M) = x := rfl

/-- Coercing `inclusion h` to a function yields `Set.inclusion h`. -/
@[simp] theorem coe_inclusion {S₁ S₂ : A.ElementarySubstructure M} (h : S₁ ≤ S₂) :
    ⇑(inclusion h) = Set.inclusion h := rfl

/-- The inclusion of `S` into itself is `Embedding.refl L S`. -/
@[simp] theorem inclusion_rfl (S : A.ElementarySubstructure M) :
    inclusion (le_refl S) = Embedding.refl L S := rfl

/-- Inclusions compose functorially with transitivity of `(· ≤ ·)`. -/
@[simp] theorem inclusion_comp_inclusion {S₁ S₂ S₃ : A.ElementarySubstructure M}
    (h₁₂ : S₁ ≤ S₂) (h₂₃ : S₂ ≤ S₃) :
    (inclusion h₂₃).comp (inclusion h₁₂) = inclusion (h₁₂.trans h₂₃) := rfl

/-- Composing `S₂.subtype` with `inclusion h` yields `S₁.subtype`. -/
@[simp] theorem subtype_comp_inclusion {S₁ S₂ : A.ElementarySubstructure M} (h : S₁ ≤ S₂) :
    S₂.subtype.comp (inclusion h) = S₁.subtype := rfl

/-- **Two-out-of-three.** For `S₁ ≤ S₂` in `A.ElementarySubstructure M`, `inclusion h` is
`A`-elementary. -/
theorem aElementary_inclusion {S₁ S₂ : A.ElementarySubstructure M} (h : S₁ ≤ S₂) :
    AElementary A (inclusion h) :=
  S₂.aElementary_subtype.of_comp ((subtype_comp_inclusion h).symm ▸ S₁.aElementary_subtype)

/-- Contravariant order-embedding restriction along `A ≤ B`. -/
def restrict (hAB : A ≤ B) : B.ElementarySubstructure M ↪o A.ElementarySubstructure M :=
  ⟨⟨fun S ↦ ⟨S.toSubstructure, S.aElementary_subtype.mono hAB⟩,
    fun _ _ h ↦ ext fun x ↦ SetLike.ext_iff.1 h x⟩, Iff.rfl⟩

/-- Definitional unfolding of `ElementarySubstructure.restrict`. -/
theorem restrict_def (hAB : A ≤ B) : restrict (M := M) hAB =
    ⟨⟨fun S ↦ ⟨S.toSubstructure, S.aElementary_subtype.mono hAB⟩,
      fun _ _ h ↦ ext fun x ↦ SetLike.ext_iff.1 h x⟩, Iff.rfl⟩ := rfl

/-- Evaluation of `ElementarySubstructure.restrict` on `S : B.ElementarySubstructure M`. -/
theorem restrict_apply (hAB : A ≤ B) (S : B.ElementarySubstructure M) :
    S.restrict hAB = ⟨S.toSubstructure, S.aElementary_subtype.mono hAB⟩ := rfl

/-- Restricting `S` along `A ≤ B` preserves its underlying `L`-substructure. -/
@[simp] theorem toSubstructure_restrict (hAB : A ≤ B) (S : B.ElementarySubstructure M) :
    ((S.restrict hAB : A.ElementarySubstructure M) : L.Substructure M) = S := rfl

/-- Restricting `S` along `A ≤ B` preserves its underlying carrier set. -/
@[simp] theorem coe_restrict (hAB : A ≤ B) (S : B.ElementarySubstructure M) :
    ((S.restrict hAB : A.ElementarySubstructure M) : Set M) = S := rfl

/-- Membership in `S.restrict hAB` coincides with membership in `S`. -/
@[simp, grind =] theorem mem_restrict (hAB : A ≤ B) {S : B.ElementarySubstructure M} {x : M} :
    x ∈ S.restrict hAB ↔ x ∈ S := Iff.rfl

/-- Restriction along `A ≤ B` is injective. -/
theorem restrict_injective (hAB : A ≤ B) :
    Function.Injective (restrict hAB : B.ElementarySubstructure M → A.ElementarySubstructure M) :=
  (restrict hAB).injective

/-- Restriction along `A ≤ B` preserves and reflects `(· ≤ ·)`. -/
@[grind =] theorem restrict_le_restrict_iff (hAB : A ≤ B) {S₁ S₂ : B.ElementarySubstructure M} :
    S₁.restrict hAB ≤ S₂.restrict hAB ↔ S₁ ≤ S₂ := Iff.rfl

/-- Restriction along `A ≤ B` preserves and reflects `(· < ·)`. -/
@[grind =] theorem restrict_lt_restrict_iff (hAB : A ≤ B) {S₁ S₂ : B.ElementarySubstructure M} :
    S₁.restrict hAB < S₂.restrict hAB ↔ S₁ < S₂ := Iff.rfl

/-- Restricting along `le_refl A` is the identity order embedding. -/
@[simp] theorem restrict_rfl : restrict (M := M) (le_refl A) = RelEmbedding.refl (· ≤ ·) := rfl

/-- Restriction composes contravariantly with transitivity of fragment inclusion. -/
@[simp] theorem restrict_comp_restrict (hAB : A ≤ B) (hBC : B ≤ C) :
    (restrict (M := M) hBC).trans (restrict hAB) = restrict (hAB.trans hBC) := by ext S x; rfl

/-- Pointwise composition of `ElementarySubstructure.restrict`. -/
@[simp] theorem restrict_restrict (hAB : A ≤ B) (hBC : B ≤ C) (S : C.ElementarySubstructure M) :
    (S.restrict hBC).restrict hAB = S.restrict (hAB.trans hBC) := rfl

/-- Restricting `⊤ : B.ElementarySubstructure M` along `A ≤ B` yields `⊤`. -/
@[simp] theorem restrict_top (hAB : A ≤ B) : (⊤ : B.ElementarySubstructure M).restrict hAB = ⊤ :=
  rfl

/-- A formula in `A` holds at `S.subtype ∘ a` in `M` iff it holds at `a` in `S`. -/
theorem realize_iff (S : A.ElementarySubstructure M) {n : ℕ} {φ : L.BoundedFormulaω Empty n}
    (hφ : (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) (a : Fin n → S) :
    φ.Realize Empty.elim (S.subtype ∘ a) ↔ φ.Realize (M := S) Empty.elim a :=
  S.aElementary_subtype.realize_iff hφ a

/-- A sentence in `A` holds in `S` iff it holds in `M`. -/
theorem realize_sentenceInf_iff (S : A.ElementarySubstructure M) {φ : L.Sentenceω}
    (hφ : (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    SentenceInf.Realize φ S ↔ SentenceInf.Realize φ M :=
  (S.aElementary_subtype.realize_sentenceInf_iff hφ).symm

/-- `S` models an `L_{ω₁ω}` theory `T` contained in `A` iff `M` models `T`. -/
theorem theoryω_model_iff (S : A.ElementarySubstructure M) {T : L.Theoryω}
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    T.Model S ↔ T.Model M := (S.aElementary_subtype.theoryω_model_iff hT).symm

/-- `S.subtype` preserves `fragmentType` relative to `A`. -/
theorem fragmentType_subtype (S : A.ElementarySubstructure M) {n : ℕ} (a : Fin n → S) :
    fragmentType A M (S.subtype ∘ a) = fragmentType A S a :=
  S.aElementary_subtype.fragmentType_comp a

/-- The subtype coercion `((↑) : S → M)` preserves `fragmentType` relative to `A`. -/
@[simp] theorem fragmentType_coe_comp (S : A.ElementarySubstructure M) {n : ℕ} (a : Fin n → S) :
    fragmentType A M (((↑) : S → M) ∘ a) = fragmentType A S a := S.fragmentType_subtype a

/-- `S.subtype` preserves `truthAssignment` relative to `A`. -/
theorem truthAssignment_subtype (S : A.ElementarySubstructure M) {n : ℕ} (a : Fin n → S) :
    A.truthAssignment M (S.subtype ∘ a) = A.truthAssignment S a :=
  S.aElementary_subtype.truthAssignment_comp a

/-- The subtype coercion `((↑) : S → M)` preserves `truthAssignment` relative to `A`. -/
@[simp] theorem truthAssignment_coe_comp (S : A.ElementarySubstructure M) {n : ℕ} (a : Fin n → S) :
    A.truthAssignment M (((↑) : S → M) ∘ a) = A.truthAssignment S a := S.truthAssignment_subtype a

/-- Partial-type omission in `A` reflects from `M` to `S : A.ElementarySubstructure M`. -/
theorem omitsType (S : A.ElementarySubstructure M) {n : ℕ} {p : Set (L.BoundedFormulaω Empty n)}
    (hp : ∀ φ ∈ p, (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) (hM : OmitsType M p) :
    OmitsType S p := OmitsType.of_aElementary S.aElementary_subtype hp hM

/-! ### Directed suprema and chains of `A`-elementary substructures -/

section DirectedSup

variable {ι : Type*} [Nonempty ι]

/-- Directed supremum of a nonempty directed family `S : ι → A.ElementarySubstructure M`. -/
def directedSup (S : ι → A.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) :
    A.ElementarySubstructure M :=
  ⟨⨆ i, (S i : L.Substructure M), aElementary_iSup hdir fun i ↦ (S i).aElementary_subtype⟩

/-- Definitional unfolding of `ElementarySubstructure.directedSup`. -/
theorem directedSup_def (S : ι → A.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) :
    directedSup S hdir =
      ⟨⨆ i, (S i : L.Substructure M), aElementary_iSup hdir fun i ↦ (S i).aElementary_subtype⟩ :=
  rfl

/-- The underlying `L`-substructure of `directedSup S hdir` is `⨆ i, (S i : L.Substructure M)`. -/
@[simp] theorem toSubstructure_directedSup (S : ι → A.ElementarySubstructure M)
    (hdir : Directed (· ≤ ·) S) :
    ((directedSup S hdir : A.ElementarySubstructure M) : L.Substructure M) =
      ⨆ i, (S i : L.Substructure M) := rfl

/-- An element `x : M` belongs to `directedSup S hdir` iff it belongs to some `S i`. -/
theorem mem_directedSup_iff {S : ι → A.ElementarySubstructure M}
    (hdir : Directed (· ≤ ·) S) {x : M} : x ∈ directedSup S hdir ↔ ∃ i, x ∈ S i :=
  Substructure.mem_iSup_of_directed hdir

/-- The underlying set of `directedSup S hdir` is the union `⋃ i, (S i : Set M)`. -/
@[simp, norm_cast] theorem coe_directedSup (S : ι → A.ElementarySubstructure M)
    (hdir : Directed (· ≤ ·) S) :
    ((directedSup S hdir : A.ElementarySubstructure M) : Set M) = ⋃ i, (S i : Set M) :=
  Set.ext fun _ ↦ (mem_directedSup_iff hdir).trans Set.mem_iUnion.symm

/-- Each member `S i` lies below `directedSup S hdir`. -/
theorem le_directedSup {S : ι → A.ElementarySubstructure M} (hdir : Directed (· ≤ ·) S) (i : ι) :
    S i ≤ directedSup S hdir := le_iSup (fun j ↦ (S j : L.Substructure M)) i

/-- `directedSup S hdir` lies below any upper bound of `S`. -/
theorem directedSup_le {S : ι → A.ElementarySubstructure M} (hdir : Directed (· ≤ ·) S)
    {T : A.ElementarySubstructure M} (h : ∀ i, S i ≤ T) : directedSup S hdir ≤ T :=
  toSubstructure_le_toSubstructure.1 (iSup_le fun i ↦ toSubstructure_le_toSubstructure.2 (h i))

/-- `directedSup S hdir ≤ T` iff `S i ≤ T` for every `i`. -/
theorem directedSup_le_iff {S : ι → A.ElementarySubstructure M}
    (hdir : Directed (· ≤ ·) S) {T : A.ElementarySubstructure M} :
    directedSup S hdir ≤ T ↔ ∀ i, S i ≤ T :=
  ⟨fun h i ↦ (le_directedSup hdir i).trans h, directedSup_le hdir⟩

/-- `directedSup S hdir` is the least upper bound of `Set.range S` in
`A.ElementarySubstructure M`. -/
theorem isLUB_range_directedSup (S : ι → A.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) :
    IsLUB (Set.range S) (directedSup S hdir) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact le_directedSup hdir i,
    fun _ hT ↦ directedSup_le hdir fun i ↦ hT ⟨i, rfl⟩⟩

/-- Each `S i` is `A`-elementary in `directedSup S hdir`. -/
theorem aElementary_inclusion_directedSup (S : ι → A.ElementarySubstructure M)
    (hdir : Directed (· ≤ ·) S) (i : ι) : AElementary A (inclusion (le_directedSup hdir i)) :=
  aElementary_inclusion (le_directedSup hdir i)

/-- Partial-type omission in `A` passes to `directedSup S hdir`. -/
theorem omitsType_directedSup {S : ι → A.ElementarySubstructure M} (hdir : Directed (· ≤ ·) S)
    {n : ℕ} {p : Set (L.BoundedFormulaω Empty n)}
    (hp : ∀ φ ∈ p, (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A)
    (hS : ∀ i, OmitsType (S i) p) : OmitsType (directedSup S hdir) p :=
  OmitsType.iSup hdir (fun i ↦ (S i).aElementary_subtype) hp hS

/-- Chain specialization of `directedSup` over a nonempty directed preorder. -/
def chainSup [Preorder ι] [IsDirectedOrder ι] (S : ι → A.ElementarySubstructure M)
    (hmono : Monotone S) : A.ElementarySubstructure M := directedSup S hmono.directed_le

/-- Definitional unfolding of `ElementarySubstructure.chainSup` via `directedSup`. -/
theorem chainSup_def [Preorder ι] [IsDirectedOrder ι] (S : ι → A.ElementarySubstructure M)
    (hmono : Monotone S) : chainSup S hmono = directedSup S hmono.directed_le := rfl

/-- The underlying `L`-substructure of `chainSup S hmono` is `⨆ i, (S i : L.Substructure M)`. -/
@[simp] theorem toSubstructure_chainSup [Preorder ι] [IsDirectedOrder ι]
    (S : ι → A.ElementarySubstructure M) (hmono : Monotone S) :
    ((chainSup S hmono : A.ElementarySubstructure M) : L.Substructure M) =
      ⨆ i, (S i : L.Substructure M) := rfl

/-- An element `x : M` belongs to `chainSup S hmono` iff it belongs to some `S i`. -/
theorem mem_chainSup_iff [Preorder ι] [IsDirectedOrder ι]
    {S : ι → A.ElementarySubstructure M} (hmono : Monotone S) {x : M} :
    x ∈ chainSup S hmono ↔ ∃ i, x ∈ S i := mem_directedSup_iff hmono.directed_le

/-- The underlying set of `chainSup S hmono` is the union `⋃ i, (S i : Set M)`. -/
@[simp, norm_cast] theorem coe_chainSup [Preorder ι] [IsDirectedOrder ι]
    (S : ι → A.ElementarySubstructure M) (hmono : Monotone S) :
    ((chainSup S hmono : A.ElementarySubstructure M) : Set M) = ⋃ i, (S i : Set M) :=
  coe_directedSup S hmono.directed_le

/-- `chainSup S hmono` is the least upper bound of `Set.range S` in `A.ElementarySubstructure M`. -/
theorem isLUB_range_chainSup [Preorder ι] [IsDirectedOrder ι]
    (S : ι → A.ElementarySubstructure M) (hmono : Monotone S) :
    IsLUB (Set.range S) (chainSup S hmono) := isLUB_range_directedSup S hmono.directed_le

end DirectedSup

/-! ### Exact order isomorphism with Mathlib's `FirstOrder.Language.ElementarySubstructure` -/

/-- Exact carrier-preserving order isomorphism between `(Fragment.firstOrder L)`-elementary
substructures of `M` and Mathlib's `L.ElementarySubstructure M`. -/
def equivFirstOrder :
    (Fragment.firstOrder L).ElementarySubstructure M ≃o L.ElementarySubstructure M where
  toFun S := ⟨S.toSubstructure, aElementary_firstOrder_iff.1 S.aElementary_subtype⟩
  invFun S := ⟨S.toSubstructure, S.subtype.aElementary_firstOrder⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- `equivFirstOrder` preserves the underlying `L`-substructure. -/
@[simp] theorem toSubstructure_equivFirstOrder_apply
    (S : (Fragment.firstOrder L).ElementarySubstructure M) :
    (equivFirstOrder S : L.Substructure M) = S := rfl

/-- `equivFirstOrder.symm` preserves the underlying `L`-substructure. -/
@[simp] theorem toSubstructure_equivFirstOrder_symm_apply (S : L.ElementarySubstructure M) :
    ((equivFirstOrder.symm S : (Fragment.firstOrder L).ElementarySubstructure M) :
      L.Substructure M) = S := rfl

/-- `equivFirstOrder` preserves the underlying carrier set. -/
@[simp] theorem coe_equivFirstOrder_apply (S : (Fragment.firstOrder L).ElementarySubstructure M) :
    ((equivFirstOrder S : L.ElementarySubstructure M) : Set M) = S := rfl

/-- `equivFirstOrder.symm` preserves the underlying carrier set. -/
@[simp] theorem coe_equivFirstOrder_symm_apply (S : L.ElementarySubstructure M) :
    ((equivFirstOrder.symm S : (Fragment.firstOrder L).ElementarySubstructure M) : Set M) = S := rfl

/-- Membership in `equivFirstOrder S` coincides with membership in `S`. -/
@[simp, grind =] theorem mem_equivFirstOrder_iff
    {S : (Fragment.firstOrder L).ElementarySubstructure M} {x : M} :
    x ∈ equivFirstOrder S ↔ x ∈ S := Iff.rfl

/-- Membership in `equivFirstOrder.symm S` coincides with membership in `S`. -/
@[simp, grind =] theorem mem_equivFirstOrder_symm_iff {S : L.ElementarySubstructure M} {x : M} :
    x ∈ equivFirstOrder.symm S ↔ x ∈ S := Iff.rfl

/-- `equivFirstOrder` sends `⊤` to `⊤`. -/
@[simp] theorem equivFirstOrder_top :
    equivFirstOrder (⊤ : (Fragment.firstOrder L).ElementarySubstructure M) = ⊤ := rfl

/-- `equivFirstOrder.symm` sends `⊤` to `⊤`. -/
@[simp] theorem equivFirstOrder_symm_top :
    equivFirstOrder.symm (⊤ : L.ElementarySubstructure M) = ⊤ := rfl

/-- Bundles `S : A.ElementarySubstructure M` as `L.ElementarySubstructure M` when
`Fragment.firstOrder L ≤ A`. -/
def toElementarySubstructure (S : A.ElementarySubstructure M) (hA : Fragment.firstOrder L ≤ A) :
    L.ElementarySubstructure M := equivFirstOrder (S.restrict hA)

/-- Definitional unfolding of `ElementarySubstructure.toElementarySubstructure`. -/
theorem toElementarySubstructure_def (S : A.ElementarySubstructure M)
    (hA : Fragment.firstOrder L ≤ A) :
    S.toElementarySubstructure hA = equivFirstOrder (S.restrict hA) := rfl

/-- `S.toElementarySubstructure hA` has the same underlying `L`-substructure as `S`. -/
@[simp] theorem toSubstructure_toElementarySubstructure (S : A.ElementarySubstructure M)
    (hA : Fragment.firstOrder L ≤ A) : (S.toElementarySubstructure hA : L.Substructure M) = S := rfl

/-- `S.toElementarySubstructure hA` has the same underlying carrier set as `S`. -/
@[simp] theorem coe_toElementarySubstructure (S : A.ElementarySubstructure M)
    (hA : Fragment.firstOrder L ≤ A) :
    ((S.toElementarySubstructure hA : L.ElementarySubstructure M) : Set M) = S := rfl

/-- Membership in `S.toElementarySubstructure hA` coincides with membership in `S`. -/
@[simp, grind =] theorem mem_toElementarySubstructure_iff {S : A.ElementarySubstructure M}
    (hA : Fragment.firstOrder L ≤ A) {x : M} : x ∈ S.toElementarySubstructure hA ↔ x ∈ S := Iff.rfl

/-- Every `A`-elementary substructure of a nonempty `M` is nonempty when
`Fragment.firstOrder L ≤ A`. -/
theorem nonempty_of_firstOrder_le [Nonempty M] (S : A.ElementarySubstructure M)
    (hA : Fragment.firstOrder L ≤ A) : Nonempty S :=
  inferInstanceAs (Nonempty (S.toElementarySubstructure hA))

/-- Bundles `S.subtype` as `S ↪ₑ[L] M` when `Fragment.firstOrder L ≤ A`. -/
def toElementaryEmbedding (S : A.ElementarySubstructure M) (hA : Fragment.firstOrder L ≤ A) :
    S ↪ₑ[L] M := S.aElementary_subtype.toElementaryEmbedding hA

/-- Definitional unfolding of `ElementarySubstructure.toElementaryEmbedding`. -/
theorem toElementaryEmbedding_def (S : A.ElementarySubstructure M)
    (hA : Fragment.firstOrder L ≤ A) :
    S.toElementaryEmbedding hA = S.aElementary_subtype.toElementaryEmbedding hA := rfl

/-- Coercing `S.toElementaryEmbedding hA` to a function yields `Subtype.val`. -/
@[simp] theorem coe_toElementaryEmbedding (S : A.ElementarySubstructure M)
    (hA : Fragment.firstOrder L ≤ A) :
    ⇑(S.toElementaryEmbedding hA) = (Subtype.val : S → M) :=
  S.aElementary_subtype.coe_toElementaryEmbedding hA

/-- Evaluating `S.toElementaryEmbedding hA` on `x : S` returns `(x : M)`. -/
@[simp, grind =] theorem toElementaryEmbedding_apply (S : A.ElementarySubstructure M)
    (hA : Fragment.firstOrder L ≤ A) (x : S) : S.toElementaryEmbedding hA x = x :=
  congrFun (coe_toElementaryEmbedding S hA) x

/-- The underlying `L`-embedding of `S.toElementaryEmbedding hA` is `S.subtype`. -/
@[simp] theorem toElementaryEmbedding_toEmbedding (S : A.ElementarySubstructure M)
    (hA : Fragment.firstOrder L ≤ A) : (S.toElementaryEmbedding hA).toEmbedding = S.subtype :=
  S.aElementary_subtype.toElementaryEmbedding_toEmbedding hA

end ElementarySubstructure

end ElementarySubstructure

/-! ### Bundled `A`-elementary witness hull (`A.elementaryHull X`) -/

section ElementaryHull

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The **`A`-elementary witness hull** of `X : Set M`: `A.witnessHull X` bundled as an
`A`-elementary substructure of `M`. -/
def elementaryHull (A : Fragment L) (X : Set M) : A.ElementarySubstructure M :=
  ⟨A.witnessHull X, A.aElementary_witnessHull X⟩

/-- Definitional unfolding of `Fragment.elementaryHull`. -/
theorem elementaryHull_def (A : Fragment L) (X : Set M) :
    A.elementaryHull X = ⟨A.witnessHull X, A.aElementary_witnessHull X⟩ := rfl

/-- The underlying `L`-substructure of `A.elementaryHull X` is `A.witnessHull X`. -/
@[simp] theorem toSubstructure_elementaryHull (A : Fragment L) (X : Set M) :
    ((A.elementaryHull X : A.ElementarySubstructure M) : L.Substructure M) = A.witnessHull X := rfl

/-- The underlying carrier set of `A.elementaryHull X` is `(A.witnessHull X : Set M)`. -/
@[simp] theorem coe_elementaryHull (A : Fragment L) (X : Set M) :
    ((A.elementaryHull X : A.ElementarySubstructure M) : Set M) = (A.witnessHull X : Set M) := rfl

/-- An element `m : M` belongs to `A.elementaryHull X` iff it lies in the substructure closure of
some finite witness-hull stage `A.hullStage X k`. -/
theorem mem_elementaryHull_iff {A : Fragment L} {X : Set M} {m : M} :
    m ∈ A.elementaryHull X ↔ ∃ k, m ∈ Substructure.closure L (A.hullStage X k) := A.mem_witnessHull

/-- `A.elementaryHull X` contains its seed `X`. -/
theorem subset_elementaryHull (A : Fragment L) (X : Set M) : X ⊆ (A.elementaryHull X : Set M) :=
  A.subset_witnessHull X

/-- If `X` is nonempty, `A.elementaryHull X` is nonempty. -/
theorem nonempty_elementaryHull (A : Fragment L) {X : Set M} (hX : X.Nonempty) :
    Nonempty (A.elementaryHull X) := let ⟨x, hx⟩ := hX; ⟨⟨x, A.subset_elementaryHull X hx⟩⟩

/-- A sentence `φ` in `A` holds in `A.elementaryHull X` iff it holds in `M`. -/
theorem realize_sentenceInf_elementaryHull_iff (A : Fragment L) (X : Set M) {φ : L.Sentenceω}
    (hφ : (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    SentenceInf.Realize φ (A.elementaryHull X) ↔ SentenceInf.Realize φ M :=
  (A.elementaryHull X).realize_sentenceInf_iff hφ

/-- `A.elementaryHull X` models an `L_{ω₁ω}` theory `T` in `A` iff `M` models `T`. -/
theorem theoryω_model_elementaryHull_iff (A : Fragment L) (X : Set M) {T : L.Theoryω}
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    T.Model (A.elementaryHull X) ↔ T.Model M := (A.elementaryHull X).theoryω_model_iff hT

/-- Partial-type omission in `A` passes from `M` to `A.elementaryHull X`. -/
theorem omitsType_elementaryHull (A : Fragment L) (X : Set M) {n : ℕ}
    {p : Set (L.BoundedFormulaω Empty n)}
    (hp : ∀ φ ∈ p, (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) (hM : OmitsType M p) :
    OmitsType (A.elementaryHull X) p := (A.elementaryHull X).omitsType hp hM

/-- Infinite-cardinal upper bound on `A.elementaryHull X` in `max u v w`. -/
theorem lift_mk_elementaryHull_le {A : Fragment L} {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ)
    (hA : lift.{w} #A ≤ κ) (hF : lift.{max v w} #(Σ n, L.Functions n) ≤ κ) {X : Set M}
    (hX : lift.{max u v} #X ≤ κ) : lift.{max u v} #(A.elementaryHull X) ≤ κ :=
  A.lift_mk_witnessHull_le hκ hA hF hX

/-- Explicit `max ℵ₀ (max |X| (max |A| |Σ n, L.Functions n|))` bound on `A.elementaryHull X`. -/
theorem lift_mk_elementaryHull_le_max (A : Fragment L) (X : Set M) :
    lift.{max u v} #(A.elementaryHull X) ≤
      max ℵ₀ (max (lift.{max u v} #X)
        (max (lift.{w} #A) (lift.{max v w} #(Σ n, L.Functions n)))) :=
  lift_mk_elementaryHull_le (le_max_left _ _)
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_left _ _).trans (le_max_right _ _))

/-- **Formation-closed hull bound.** When `A` is formation-closed, `A.elementaryHull X` has at most
`max |X| |A|` elements. -/
theorem FormationClosed.lift_mk_elementaryHull_le_max {A : Fragment L} (hA : A.FormationClosed)
    (X : Set M) :
    lift.{max u v} #(A.elementaryHull X) ≤ max (lift.{max u v} #X) (lift.{w} #A) := by
  refine (A.lift_mk_elementaryHull_le_max X).trans <|
    max_le ?_ <| max_le (le_max_left _ _) <| max_le (le_max_right _ _) ?_
  · have h := lift_le.{w}.2 hA.aleph0_le_mk; rw [lift_aleph0] at h; exact h.trans (le_max_right _ _)
  · have h := lift_le.{w}.2 hA.lift_mk_functions_le
    rw [lift_lift] at h; exact h.trans (le_max_right _ _)

/-- Countable instance for `A.elementaryHull X` when `Σ n, L.Functions n`, `A`, and `X` are
countable. -/
instance instCountableElementaryHull (A : Fragment L) (X : Set M)
    [Countable (Σ n, L.Functions n)] [Countable A] [Countable X] :
    Countable (A.elementaryHull X) := by
  rw [← mk_le_aleph0_iff, ← lift_le_aleph0.{w, max u v}]
  refine lift_mk_elementaryHull_le le_rfl ?_ ?_ ?_ <;> exact lift_le_aleph0.2 mk_le_aleph0

/-- `Set.Countable` form of `instCountableElementaryHull`. -/
theorem countable_elementaryHull_of_countable [Countable (Σ n, L.Functions n)]
    {A : Fragment L} (hA : (A : Set (Σ n, L.BoundedFormulaω Empty n)).Countable) {X : Set M}
    (hX : X.Countable) : Countable (A.elementaryHull X) :=
  let _ : Countable A := hA.to_subtype; let _ : Countable X := hX.to_subtype; inferInstance

/-- Countability of `A.elementaryHull X` for a countable formation-closed fragment `A`. -/
theorem FormationClosed.countable_elementaryHull_of_countable {A : Fragment L}
    (hA : A.FormationClosed) (hc : (A : Set (Σ n, L.BoundedFormulaω Empty n)).Countable)
    {X : Set M} (hX : X.Countable) : Countable (A.elementaryHull X) :=
  let _ : Countable (Σ n, L.Functions n) := hA.countable_functions hc
  Fragment.countable_elementaryHull_of_countable hc hX

end ElementaryHull

end Fragment

/-! ### One-sided preservation, `NegationClosed` equivalences, and sharp counterexamples -/

section OneSidedPreservation

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
  {A : Fragment L}

/-- **Forward preservation characterizes `A`-elementarity on every fragment.** -/
theorem aElementary_iff_forall_realize_imp {f : N ↪[L] M} :
    AElementary A f ↔
      ∀ {n : ℕ} (φ : L.BoundedFormulaω Empty n),
        (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
          ∀ a : Fin n → N, φ.Realize Empty.elim a → φ.Realize Empty.elim (f ∘ a) := by
  rw [aElementary_iff]
  refine ⟨fun h _ φ hφ a ha ↦ (h φ hφ a).2 ha, fun hfwd _ φ ↦ ?_⟩
  have hv : (Empty.elim : Empty → M) = f ∘ (Empty.elim : Empty → N) := Subsingleton.elim _ _
  induction φ with
  | falsum => exact fun _ _ ↦ Iff.rfl
  | equal t₁ t₂ =>
    intro _ a; simp only [BoundedFormulaInf.realize_equal, hv, ← Sum.comp_elim,
      HomClass.realize_term, f.injective.eq_iff]
  | rel R ts =>
    intro _ a; simp only [BoundedFormulaInf.realize_rel, hv, ← Sum.comp_elim, HomClass.realize_term]
    exact f.map_rel R _
  | imp φ ψ ihφ ihψ =>
    intro hmem a; simp only [BoundedFormulaInf.realize_imp]
    exact imp_congr (ihφ (A.imp_left_mem hmem) a) (ihψ (A.imp_right_mem hmem) a)
  | all φ ih =>
    intro hmem a; refine ⟨fun hm ↦ ?_, hfwd (.all φ) hmem a⟩
    rw [BoundedFormulaInf.realize_all] at hm ⊢; intro b
    have hsnoc : (Fin.snoc (f ∘ a) (f b) : Fin _ → M) = f ∘ Fin.snoc a b :=
      (Fin.comp_snoc f a b).symm
    exact (ih (A.all_mem hmem) (Fin.snoc a b)).1 (hsnoc ▸ hm (f b))
  | iSup φs ih =>
    intro hmem a; simp only [BoundedFormulaInf.realize_iSup]
    exact exists_congr fun k ↦ ih k (A.iSup_mem hmem k) a
  | iInf φs ih =>
    intro hmem a; simp only [BoundedFormulaInf.realize_iInf]
    exact forall_congr' fun k ↦ ih k (A.iInf_mem hmem k) a

/-- Forward inclusion of `A`-fragment types along `f` is equivalent to forward preservation of
realization for all formulas in `A`. -/
theorem forall_fragmentType_subset_iff {f : N ↪[L] M} :
    (∀ (n : ℕ) (a : Fin n → N), fragmentType A N a ⊆ fragmentType A M (f ∘ a)) ↔
      ∀ {n : ℕ} (φ : L.BoundedFormulaω Empty n),
        (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
          ∀ a : Fin n → N, φ.Realize Empty.elim a → φ.Realize Empty.elim (f ∘ a) :=
  ⟨fun h _ _ hφ a ha ↦ (mem_fragmentType.1 (h _ a (mem_fragmentType.2 ⟨hφ, ha⟩))).2,
    fun h _ a _ hφ ↦ let ⟨hA, ha⟩ := mem_fragmentType.1 hφ; mem_fragmentType.2 ⟨hA, h _ hA a ha⟩⟩

/-- Backward inclusion of `A`-fragment types along `f` is equivalent to backward reflection of
realization for all formulas in `A`. -/
theorem forall_fragmentType_comp_subset_iff {f : N ↪[L] M} :
    (∀ (n : ℕ) (a : Fin n → N), fragmentType A M (f ∘ a) ⊆ fragmentType A N a) ↔
      ∀ {n : ℕ} (φ : L.BoundedFormulaω Empty n),
        (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
          ∀ a : Fin n → N, φ.Realize Empty.elim (f ∘ a) → φ.Realize Empty.elim a :=
  ⟨fun h _ _ hφ a hm ↦ (mem_fragmentType.1 (h _ a (mem_fragmentType.2 ⟨hφ, hm⟩))).2,
    fun h _ a _ hφ ↦ let ⟨hA, hm⟩ := mem_fragmentType.1 hφ; mem_fragmentType.2 ⟨hA, h _ hA a hm⟩⟩

/-- `AElementary A f` iff `fragmentType A N a ⊆ fragmentType A M (f ∘ a)` for all `n` and `a`. -/
theorem aElementary_iff_forall_fragmentType_subset {f : N ↪[L] M} :
    AElementary A f ↔
      ∀ (n : ℕ) (a : Fin n → N), fragmentType A N a ⊆ fragmentType A M (f ∘ a) :=
  aElementary_iff_forall_realize_imp.trans forall_fragmentType_subset_iff.symm

namespace Fragment.NegationClosed

/-- **Maximality of `A`-types on negation-closed fragments.** -/
theorem fragmentType_subset_iff (hA : A.NegationClosed) {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    fragmentType A M a ⊆ fragmentType A N b ↔ fragmentType A M a = fragmentType A N b := by
  refine ⟨fun h ↦ h.antisymm fun φ hφ ↦ ?_, fun h ↦ h.subset⟩
  obtain ⟨hφA, hφb⟩ := mem_fragmentType.1 hφ
  refine mem_fragmentType.2 ⟨hφA, ?_⟩
  by_contra hφa
  have hnot := h (mem_fragmentType.2 ⟨hA.not_mem hφA, BoundedFormulaInf.realize_not.2 hφa⟩)
  exact BoundedFormulaInf.realize_not.1 (mem_fragmentType.1 hnot).2 hφb

/-- **Backward reflection characterizes `A`-elementarity on negation-closed fragments.** -/
theorem aElementary_iff_forall_realize_comp_imp (hA : A.NegationClosed) {f : N ↪[L] M} :
    AElementary A f ↔
      ∀ {n : ℕ} (φ : L.BoundedFormulaω Empty n),
        (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
          ∀ a : Fin n → N, φ.Realize Empty.elim (f ∘ a) → φ.Realize Empty.elim a := by
  rw [aElementary_iff]
  refine ⟨fun h _ φ hφ a hm ↦ (h φ hφ a).1 hm, fun hbwd _ φ hφ a ↦ ⟨hbwd φ hφ a, fun ha ↦ ?_⟩⟩
  by_contra hm
  exact BoundedFormulaInf.realize_not.1
    (hbwd φ.not (hA.not_mem hφ) a (BoundedFormulaInf.realize_not.2 hm)) ha

/-- Under `A.NegationClosed`, `AElementary A f` iff `fragmentType A M (f ∘ a) ⊆ fragmentType A N a`
for all `n` and `a`. -/
theorem aElementary_iff_forall_fragmentType_comp_subset (hA : A.NegationClosed) {f : N ↪[L] M} :
    AElementary A f ↔
      ∀ (n : ℕ) (a : Fin n → N), fragmentType A M (f ∘ a) ⊆ fragmentType A N a :=
  hA.aElementary_iff_forall_realize_comp_imp.trans forall_fragmentType_comp_subset_iff.symm

/-- **Five-way `TFAE` for `A`-elementarity under `NegationClosed`.** -/
theorem aElementary_tfae (hA : A.NegationClosed) (f : N ↪[L] M) :
    [AElementary A f,
     ∀ {n : ℕ} (φ : L.BoundedFormulaω Empty n),
       (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
         ∀ a : Fin n → N, φ.Realize Empty.elim a → φ.Realize Empty.elim (f ∘ a),
     ∀ {n : ℕ} (φ : L.BoundedFormulaω Empty n),
       (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
         ∀ a : Fin n → N, φ.Realize Empty.elim (f ∘ a) → φ.Realize Empty.elim a,
     ∀ (n : ℕ) (a : Fin n → N), fragmentType A N a ⊆ fragmentType A M (f ∘ a),
     ∀ (n : ℕ) (a : Fin n → N), fragmentType A M (f ∘ a) ⊆ fragmentType A N a].TFAE := by
  tfae_have 1 ↔ 2 := aElementary_iff_forall_realize_imp
  tfae_have 1 ↔ 3 := hA.aElementary_iff_forall_realize_comp_imp
  tfae_have 2 ↔ 4 := forall_fragmentType_subset_iff.symm
  tfae_have 3 ↔ 5 := forall_fragmentType_comp_subset_iff.symm
  tfae_finish

end Fragment.NegationClosed

end OneSidedPreservation

/-! ### Sharp `[Nontrivial]` witnesses and counterexamples on `Fin 2` over `Language.empty` -/

namespace Fragment

section Counterexamples

/-- Canonical unique `Language.empty`-structure on `Fin 2`. -/
local instance instEmptyStructureFinTwo : Language.empty.Structure (Fin 2) :=
  Language.emptyStructure

/-- The singleton substructure `{0 : Fin 2}` of `Fin 2` over `Language.empty`. -/
def emptySingletonZeroSubstructure : Language.empty.Substructure (Fin 2) :=
  Substructure.closure Language.empty {(0 : Fin 2)}

/-- Definitional unfolding of `emptySingletonZeroSubstructure`. -/
theorem emptySingletonZeroSubstructure_def :
    emptySingletonZeroSubstructure = Substructure.closure Language.empty {(0 : Fin 2)} := rfl

/-- The underlying set of `emptySingletonZeroSubstructure` is `{(0 : Fin 2)}`. -/
@[simp, norm_cast] theorem coe_emptySingletonZeroSubstructure :
    (emptySingletonZeroSubstructure : Set (Fin 2)) = {(0 : Fin 2)} :=
  Substructure.closure_eq_of_isRelational Language.empty {(0 : Fin 2)}

/-- An element `x : Fin 2` belongs to `emptySingletonZeroSubstructure` iff `x = 0`. -/
@[simp, grind =] theorem mem_emptySingletonZeroSubstructure {x : Fin 2} :
    x ∈ emptySingletonZeroSubstructure ↔ x = 0 := by
  rw [← SetLike.mem_coe, coe_emptySingletonZeroSubstructure, Set.mem_singleton_iff]

/-- Positive `[Nontrivial]` witness for `ElementarySubstructure` on `Fin 2`. -/
theorem nontrivial_top_elementarySubstructure_fin_two (A : Fragment Language.empty) :
    Nontrivial (⊤ : A.ElementarySubstructure (Fin 2)) :=
  ⟨⟨0, ElementarySubstructure.mem_top 0⟩, ⟨1, ElementarySubstructure.mem_top 1⟩,
    Subtype.coe_ne_coe.1 (by decide : (0 : Fin 2) ≠ 1)⟩

/-- Non-negation-closed fragment `A₁` on `Language.empty` generated by `∀ x₁, x₀ = x₁`. -/
def allEqualFragment : Fragment Language.empty :=
  Fragment.generated
    {⟨1, (BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).all⟩}

/-- Definitional unfolding of `allEqualFragment`. -/
theorem allEqualFragment_def : allEqualFragment =
    Fragment.generated
      {⟨1, (BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).all⟩} := rfl

private def allEqualExplicitFragment : Fragment Language.empty where
  toSet :=
    {⟨1, (BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).all⟩,
     ⟨2, BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))⟩}
  imp_left_mem' h := by rcases h with h | h <;> injection h with hn hφ <;> subst hn <;> cases hφ
  imp_right_mem' h := by rcases h with h | h <;> injection h with hn hφ <;> subst hn <;> cases hφ
  all_mem' h := by
    rcases h with h | h <;> injection h with hn hφ <;> subst hn <;> cases hφ; exact Or.inr rfl
  iInf_mem' h := by rcases h with h | h <;> injection h with hn hφ <;> subst hn <;> cases hφ
  iSup_mem' h := by rcases h with h | h <;> injection h with hn hφ <;> subst hn <;> cases hφ

/-- Explicit two-element membership characterization of `allEqualFragment`. -/
@[simp, grind =] theorem mem_allEqualFragment_iff
    {p : Σ n, Language.empty.BoundedFormulaω Empty n} :
    p ∈ allEqualFragment ↔
      p = ⟨1, (BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).all⟩ ∨
        p = ⟨2, BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))⟩ := by
  have h_eq : allEqualFragment = allEqualExplicitFragment :=
    le_antisymm (Fragment.generated_le_iff.2 (Set.singleton_subset_iff.2 (Or.inl rfl))) <| by
      rintro q (rfl | rfl)
      · exact Fragment.subset_generated _ rfl
      · exact allEqualFragment.all_mem (Fragment.subset_generated _ rfl)
  rw [h_eq]; exact Iff.rfl

/-- `allEqualFragment` is not negation-closed. -/
theorem not_negationClosed_allEqualFragment : ¬ allEqualFragment.NegationClosed := by
  intro hnc
  have hbot := mem_allEqualFragment_iff.1 (hnc.bot_mem (mem_allEqualFragment_iff.2 (Or.inl rfl)))
  rw [BoundedFormulaInf.bot_def] at hbot
  rcases hbot with h | h
  · injection h with _ hφ; cases hφ
  · injection h with hn _; cases hn

private theorem realize_allEqual_on_singletonZero (a : Fin 1 → emptySingletonZeroSubstructure) :
    ((BoundedFormulaInf.equal (Term.var (Sum.inr 0))
      (Term.var (Sum.inr 1)) : Language.empty.BoundedFormulaω Empty 2).all).Realize
      Empty.elim a := by
  rw [BoundedFormulaInf.realize_all]; intro y
  simp only [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr]
  have h0 : @Fin.snoc 1 (fun _ ↦ ↥emptySingletonZeroSubstructure) a y 0 = a 0 := rfl
  have h1 : @Fin.snoc 1 (fun _ ↦ ↥emptySingletonZeroSubstructure) a y 1 = y := rfl
  rw [h0, h1]
  exact Subtype.ext ((mem_emptySingletonZeroSubstructure.1 (a 0).2).trans
    (mem_emptySingletonZeroSubstructure.1 y.2).symm)

/-- Backward reflection holds for all members of `allEqualFragment` along `{0} ↪ Fin 2`. -/
theorem realize_of_realize_subtype_allEqualFragment
    {n : ℕ} (φ : Language.empty.BoundedFormulaω Empty n)
    (hφ : (⟨n, φ⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈ allEqualFragment)
    (a : Fin n → emptySingletonZeroSubstructure)
    (h : φ.Realize Empty.elim (emptySingletonZeroSubstructure.subtype ∘ a)) :
    φ.Realize Empty.elim a := by
  rcases mem_allEqualFragment_iff.1 hφ with h1 | h2
  · injection h1 with hn hφ1; subst hn; cases hφ1; exact realize_allEqual_on_singletonZero a
  · injection h2 with hn hφ2; subst hn; cases hφ2
    simpa only [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr,
      Function.comp_apply, Substructure.coe_subtype, Subtype.coe_inj] using h

/-- Backward `fragmentType` inclusion holds for all tuples along `{0} ↪ Fin 2` on
`allEqualFragment`. -/
theorem fragmentType_subtype_subset_allEqualFragment (n : ℕ)
    (a : Fin n → emptySingletonZeroSubstructure) :
    fragmentType allEqualFragment (Fin 2) (emptySingletonZeroSubstructure.subtype ∘ a) ⊆
      fragmentType allEqualFragment emptySingletonZeroSubstructure a :=
  (forall_fragmentType_comp_subset_iff (f := emptySingletonZeroSubstructure.subtype)).2
    (fun φ hφ b hb ↦ realize_of_realize_subtype_allEqualFragment φ hφ b hb) n a

/-- Yet `{0} ↪ Fin 2` is not `allEqualFragment`-elementary (`NegationClosed` is essential for
backward reflection). -/
theorem not_aElementary_allEqualFragment_emptySingletonZeroSubstructure :
    ¬ AElementary allEqualFragment emptySingletonZeroSubstructure.subtype := by
  intro hae
  let z : emptySingletonZeroSubstructure := ⟨0, mem_emptySingletonZeroSubstructure.2 rfl⟩
  have hm := (hae.realize_iff (mem_allEqualFragment_iff.2 (Or.inl rfl)) (fun _ ↦ z)).2
    (realize_allEqual_on_singletonZero fun _ ↦ z)
  have h1 := BoundedFormulaInf.realize_all.1 hm 1
  simp only [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr] at h1
  have h0 : @Fin.snoc 1 (fun _ ↦ Fin 2)
      (⇑emptySingletonZeroSubstructure.subtype ∘ fun _ : Fin 1 ↦ z) 1 0 = 0 := rfl
  have hlast : @Fin.snoc 1 (fun _ ↦ Fin 2)
      (⇑emptySingletonZeroSubstructure.subtype ∘ fun _ : Fin 1 ↦ z) 1 1 = 1 := rfl
  rw [h0, hlast] at h1; exact (by decide : (0 : Fin 2) ≠ 1) h1

/-- Negative `[Nontrivial]` witness on `Fin 2`: `{0 : Fin 2}` is not
`(Fragment.firstOrder Language.empty)`-elementary in `Fin 2`. -/
theorem not_aElementary_firstOrder_emptySingletonZeroSubstructure :
    ¬ AElementary (Fragment.firstOrder Language.empty) emptySingletonZeroSubstructure.subtype := by
  intro hae
  have hle : allEqualFragment ≤ Fragment.firstOrder Language.empty := by
    rw [allEqualFragment_def, Fragment.generated_le_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    simpa only [BoundedFormula.toInf_all, BoundedFormula.toInf_equal] using
      Fragment.toOmega_mem_firstOrder
        ((BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).all)
  exact not_aElementary_allEqualFragment_emptySingletonZeroSubstructure (hae.mono hle)

/-- No `(Fragment.firstOrder Language.empty)`-elementary substructure of `Fin 2` has carrier
`{0 : Fin 2}`. -/
theorem not_exists_firstOrder_elementarySubstructure_eq_singleton_zero :
    ¬ ∃ S : (Fragment.firstOrder Language.empty).ElementarySubstructure (Fin 2),
      (S : Set (Fin 2)) = {0} := by
  rintro ⟨S, hS⟩
  have hsub : S.toSubstructure = emptySingletonZeroSubstructure :=
    SetLike.coe_injective (hS.trans coe_emptySingletonZeroSubstructure.symm)
  exact not_aElementary_firstOrder_emptySingletonZeroSubstructure (hsub ▸ S.aElementary_subtype)

/-- Non-negation-closed fragment on `Language.empty` generated by `(∀ x₁, x₀ = x₁).not`
(`∃ x₁, x₀ ≠ x₁`). -/
def notAllEqualFragment : Fragment Language.empty :=
  Fragment.generated
    {⟨1, (BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).all.not⟩}

/-- Definitional unfolding of `notAllEqualFragment`. -/
theorem notAllEqualFragment_def : notAllEqualFragment =
    Fragment.generated
      {⟨1, (BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).all.not⟩} := rfl

/-- Forward preservation holds on the generator `(∀ x₁, x₀ = x₁).not` of `notAllEqualFragment`
along `{0} ↪ Fin 2`. -/
theorem realize_subtype_of_realize_notAllEqual_generator
    (a : Fin 1 → emptySingletonZeroSubstructure)
    (ha : ((BoundedFormulaInf.equal (Term.var (Sum.inr 0))
      (Term.var (Sum.inr 1)) : Language.empty.BoundedFormulaω Empty 2).all.not).Realize
      Empty.elim a) :
    ((BoundedFormulaInf.equal (Term.var (Sum.inr 0))
      (Term.var (Sum.inr 1)) : Language.empty.BoundedFormulaω Empty 2).all.not).Realize
      Empty.elim (emptySingletonZeroSubstructure.subtype ∘ a) :=
  False.elim (BoundedFormulaInf.realize_not.1 ha (realize_allEqual_on_singletonZero a))

/-- Yet `{0} ↪ Fin 2` is not `notAllEqualFragment`-elementary: forward preservation on generators
does not lift to `Fragment.generated`. -/
theorem not_aElementary_notAllEqualFragment_emptySingletonZeroSubstructure :
    ¬ AElementary notAllEqualFragment emptySingletonZeroSubstructure.subtype := by
  intro hae
  have hle : allEqualFragment ≤ notAllEqualFragment := by
    rw [allEqualFragment_def, Fragment.generated_le_iff, Set.singleton_subset_iff]
    exact notAllEqualFragment.imp_left_mem (Fragment.subset_generated _ rfl)
  exact not_aElementary_allEqualFragment_emptySingletonZeroSubstructure (hae.mono hle)

/-- The three-formula set `{∃ x₁, x₀ ≠ x₁, x₀ ≠ x₁, x₀ = x₁}` (closed under subformulas in
existential-primitive syntax, prior to closing under `imp_left` on desugared `BoundedFormulaInf.ex`)
for which forward preservation holds on every formula along `{0} ↪ Fin 2` while two-sided
preservation fails at `∃ x₁, x₀ ≠ x₁` (contrast `aElementary_iff_forall_realize_imp` once closed to
a `Fragment`). -/
def existsNeFormulaSet : Set (Σ n, Language.empty.BoundedFormulaω Empty n) :=
  {⟨1, (BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).not.ex⟩,
   ⟨2, (BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).not⟩,
   ⟨2, BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))⟩}

/-- Every formula in `existsNeFormulaSet` is preserved forward along `{0} ↪ Fin 2`, yet
`∃ x₁, x₀ ≠ x₁` in `existsNeFormulaSet` fails backward reflection from `Fin 2` to `{0}`. -/
theorem forward_preserved_and_not_reflected_existsNeFormulaSet :
    (∀ {n : ℕ} (φ : Language.empty.BoundedFormulaω Empty n),
      (⟨n, φ⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈ existsNeFormulaSet →
        ∀ a : Fin n → emptySingletonZeroSubstructure,
          φ.Realize Empty.elim a →
            φ.Realize Empty.elim (emptySingletonZeroSubstructure.subtype ∘ a)) ∧
      ∃ (n : ℕ) (φ : Language.empty.BoundedFormulaω Empty n),
        (⟨n, φ⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈ existsNeFormulaSet ∧
          ∃ a : Fin n → emptySingletonZeroSubstructure,
            φ.Realize Empty.elim (emptySingletonZeroSubstructure.subtype ∘ a) ∧
              ¬ φ.Realize Empty.elim a := by
  refine ⟨fun {n} φ hφ a ha ↦ ?_, ?_⟩
  · rcases hφ with h | h | h
    · injection h with hn hψ; subst hn; cases hψ
      rcases BoundedFormulaInf.realize_ex.1 ha with ⟨y, hy⟩
      rw [BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_equal, Term.realize_var,
        Term.realize_var, Sum.elim_inr, Sum.elim_inr] at hy
      have h0 : @Fin.snoc 1 (fun _ ↦ ↥emptySingletonZeroSubstructure) a y 0 = a 0 := rfl
      have h1 : @Fin.snoc 1 (fun _ ↦ ↥emptySingletonZeroSubstructure) a y 1 = y := rfl
      rw [h0, h1] at hy
      exact False.elim (hy (Subtype.ext ((mem_emptySingletonZeroSubstructure.1 (a 0).2).trans
        (mem_emptySingletonZeroSubstructure.1 y.2).symm)))
    · injection h with hn hψ; subst hn; cases hψ
      simpa only [BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_equal, Term.realize_var,
        Sum.elim_inr, Function.comp_apply, Substructure.coe_subtype, Subtype.coe_inj] using ha
    · injection h with hn hψ; subst hn; cases hψ
      simpa only [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr,
        Function.comp_apply, Substructure.coe_subtype, Subtype.coe_inj] using ha
  · let z : emptySingletonZeroSubstructure := ⟨0, mem_emptySingletonZeroSubstructure.2 rfl⟩
    refine ⟨1, (BoundedFormulaInf.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).not.ex,
      Or.inl rfl, fun _ ↦ z, BoundedFormulaInf.realize_ex.2 ⟨1, ?_⟩, fun ha ↦ ?_⟩
    · rw [BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_equal, Term.realize_var,
        Term.realize_var, Sum.elim_inr, Sum.elim_inr]
      have h0 : @Fin.snoc 1 (fun _ ↦ Fin 2)
          (⇑emptySingletonZeroSubstructure.subtype ∘ fun _ : Fin 1 ↦ z) 1 0 = 0 := rfl
      have h1 : @Fin.snoc 1 (fun _ ↦ Fin 2)
          (⇑emptySingletonZeroSubstructure.subtype ∘ fun _ : Fin 1 ↦ z) 1 1 = 1 := rfl
      rw [h0, h1]; decide
    · rcases BoundedFormulaInf.realize_ex.1 ha with ⟨y, hy⟩
      rw [BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_equal, Term.realize_var,
        Term.realize_var, Sum.elim_inr, Sum.elim_inr] at hy
      have h0 : @Fin.snoc 1 (fun _ ↦ ↥emptySingletonZeroSubstructure) (fun _ ↦ z) y 0 = z := rfl
      have h1 : @Fin.snoc 1 (fun _ ↦ ↥emptySingletonZeroSubstructure) (fun _ ↦ z) y 1 = y := rfl
      rw [h0, h1] at hy
      exact hy (Subtype.ext (mem_emptySingletonZeroSubstructure.1 y.2).symm)

end Counterexamples

end Fragment

/-! ### Fragment types and partial-type omission in covering cocones and `DirectLimit` -/

section DirectLimit

variable {L : Language.{u, v}} {ι : Type wι} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {G : ι → Type w} [∀ i, L.Structure (G i)] {f : ∀ i j, i ≤ j → G i ↪[L] G j}
  {M : Type w'} [L.Structure M] {A : Fragment L}

private theorem exists_tuple_of_cocone {α : Type*} [Finite α]
    (g : ∀ i, G i ↪[L] M) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (hcover : ∀ x, ∃ i y, g i y = x) (a : α → M) :
    ∃ (k : ι) (b : α → G k), g k ∘ b = a := by
  choose idx val hval using fun t ↦ hcover (a t)
  obtain ⟨k, hk⟩ := Finite.bddAbove_range idx
  exact ⟨k, fun t ↦ f (idx t) k (hk ⟨t, rfl⟩) (val t),
    funext fun t ↦ (hg (idx t) k (hk ⟨t, rfl⟩) (val t)).trans (hval t)⟩

private theorem omitsType_iff_of_cocone
    (g : ∀ i, G i ↪[L] M) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (hcover : ∀ x, ∃ i y, g i y = x) (hf : ∀ i j hij, AElementary A (f i j hij))
    {n : ℕ} {p : Set (L.BoundedFormulaω Empty n)}
    (hp : ∀ φ ∈ p, (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    OmitsType M p ↔ ∀ i, OmitsType (G i) p := by
  refine ⟨fun hM i ↦ OmitsType.of_aElementary (aElementary_of_cocone g hg hcover hf i) hp hM,
    fun hG ↦ omitsType_iff.2 fun a ↦ ?_⟩
  obtain ⟨k, b, rfl⟩ := exists_tuple_of_cocone (f := f) g hg hcover a
  obtain ⟨φ, hφp, hφb⟩ := omitsType_iff.1 (hG k) b
  exact ⟨φ, hφp, fun hr ↦ hφb (((aElementary_of_cocone g hg hcover hf k).realize_iff
    (hp φ hφp) b).1 hr)⟩

namespace DirectLimit

variable [DirectedSystem G fun i j h ↦ f i j h]

/-- Every `Finite`-indexed tuple (in particular every `a : Fin n → DirectLimit G f`) lifts to
`DirectLimit.of L ι G f k ∘ b` at a single stage `k : ι`. -/
theorem exists_tuple_of {α : Type*} [Finite α] (a : α → DirectLimit G f) :
    ∃ (k : ι) (b : α → G k), DirectLimit.of L ι G f k ∘ b = a :=
  exists_tuple_of_cocone (f := f) (DirectLimit.of L ι G f)
    (fun _ _ hij _ ↦ DirectLimit.of_f (hij := hij)) DirectLimit.exists_of a

/-- `DirectLimit.of` preserves `fragmentType` relative to `A` along `A`-elementary transitions. -/
@[simp] theorem fragmentType_of (hf : ∀ i j hij, AElementary A (f i j hij)) (i : ι) {n : ℕ}
    (a : Fin n → G i) :
    fragmentType A (DirectLimit G f) (DirectLimit.of L ι G f i ∘ a) = fragmentType A (G i) a :=
  (aElementary_directLimit_of hf i).fragmentType_comp a

/-- `DirectLimit.of` preserves `truthAssignment` along `A`-elementary transitions. -/
@[simp] theorem truthAssignment_of (hf : ∀ i j hij, AElementary A (f i j hij)) (i : ι) {n : ℕ}
    (a : Fin n → G i) : A.truthAssignment (DirectLimit G f) (DirectLimit.of L ι G f i ∘ a) =
      A.truthAssignment (G i) a :=
  (aElementary_directLimit_of hf i).truthAssignment_comp a

/-- **Partial-type omission in direct limits of `A`-elementary embeddings.** `DirectLimit G f`
omits a partial type `p` in `A` iff every stage `G i` omits `p`. -/
theorem omitsType_iff (hf : ∀ i j hij, AElementary A (f i j hij)) {n : ℕ}
    {p : Set (L.BoundedFormulaω Empty n)}
    (hp : ∀ φ ∈ p, (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    OmitsType (DirectLimit G f) p ↔ ∀ i, OmitsType (G i) p :=
  omitsType_iff_of_cocone (DirectLimit.of L ι G f)
    (fun _ _ hij _ ↦ DirectLimit.of_f (hij := hij)) DirectLimit.exists_of hf hp

/-- **Cofinal partial-type omission in direct limits.** If for every `i` some `k ≥ i` has `G k`
omitting a partial type `p` in `A`, then `DirectLimit G f` omits `p`. -/
theorem omitsType_of_cofinal (hf : ∀ i j hij, AElementary A (f i j hij)) {n : ℕ}
    {p : Set (L.BoundedFormulaω Empty n)}
    (hp : ∀ φ ∈ p, (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A)
    (hcof : ∀ i, ∃ k, i ≤ k ∧ OmitsType (G k) p) : OmitsType (DirectLimit G f) p :=
  (omitsType_iff hf hp).2 fun i ↦
    let ⟨k, hik, hk⟩ := hcof i; OmitsType.of_aElementary (hf i k hik) hp hk

/-- `DirectLimit G f` omits a partial type `p` in `A` along `A`-elementary transitions iff for
every `i` there exists `k ≥ i` such that `G k` omits `p`. -/
theorem omitsType_iff_cofinal (hf : ∀ i j hij, AElementary A (f i j hij)) {n : ℕ}
    {p : Set (L.BoundedFormulaω Empty n)}
    (hp : ∀ φ ∈ p, (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    OmitsType (DirectLimit G f) p ↔ ∀ i, ∃ k, i ≤ k ∧ OmitsType (G k) p :=
  ⟨fun hM i ↦ ⟨i, le_rfl, (omitsType_iff hf hp).1 hM i⟩, omitsType_of_cofinal hf hp⟩

end DirectLimit

end DirectLimit

end FirstOrder.Language
