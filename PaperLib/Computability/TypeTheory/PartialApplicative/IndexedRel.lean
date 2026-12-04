module

public import PaperLib.Computability.TypeTheory.PartialApplicative.Basic
public import PaperLib.Order.Category.BinRel

/-!
# Realizability Indexed Relations on Partial Applicative Structures

Develops the contravariant realizability indexed-relation functor
`PaperLib.Computability.PartialApplicative.indexedRel` from `(Type v)ᵒᵖ` into
`CategoryTheory.BinRelCat` associated with a partial applicative structure
`P : PaperLib.Computability.PartialApplicative R` under standard Lean axioms, following the
categorical realizability framework of Hyland, Johnstone, and Pitts and van Oosten. We define the
internal implication set `PartialApplicative.impSet`, unindexed and $I$-indexed entailment
relations `PartialApplicative.entails` and `PartialApplicative.indexedEntails`, the uniform
realizability predicate `PartialApplicative.Realizes`, singleton-fiber relation and `BinRelCat`
isomorphisms, preorder lifts `(Type v)ᵒᵖ ⥤ Preord` whenever `P` admits a left identity and
composition of represented partial functions (in particular for partial combinatory algebras and
monoid PASs), and concrete witnesses on `pi2 Bool` and Engeler's graph-model PCA.

## Main definitions

- `PaperLib.Computability.PartialApplicative.impSet`,
  `PaperLib.Computability.PartialApplicative.entails`,
  `PaperLib.Computability.PartialApplicative.Realizes`,
  `PaperLib.Computability.PartialApplicative.indexedEntails`: realizability implication sets,
  unindexed and $I$-indexed entailment relations, and uniform realizability witnesses.
- `PaperLib.Computability.PartialApplicative.indexedRel`: contravariant functor
  `(Type v)ᵒᵖ ⥤ BinRelCat.{max u v}` sending `I` to `(I → Set R, P.indexedEntails I)` and
  `f : J → I` to precomposition `(· ∘ f)`.
- `PartialApplicative.uniqueFiberEquiv`, `PartialApplicative.punitFiberEquiv`,
  `PartialApplicative.uliftPUnitFiberEquiv`, `PartialApplicative.punitFiberIso`: relation and
  `BinRelCat` isomorphisms identifying unindexed entailment `P.entails` on `Set R` with the
  singleton-indexed fiber over `PUnit`.

## Main results

- `PartialApplicative.HasId.isReflexive_indexedRel_obj`,
  `PartialApplicative.HasComp.isTransitive_indexedRel_obj`,
  `PartialApplicative.exists_comp_preordToBinRelCat_of_hasId_of_hasComp`,
  `PartialApplicative.IsPCA.exists_comp_preordToBinRelCat`,
  `PartialApplicative.IsMonoidPAS.exists_comp_preordToBinRelCat`: fiberwise reflexivity and
  transitivity from `HasId` and `HasComp` and strict functorial factorization of `P.indexedRel`
  through `Preord.toBinRelCat`.
- `PartialApplicative.pi2_indexedEntails_iff`, `PartialApplicative.pi2_bool_indexedEntails_iff`,
  `PartialApplicative.ofMul_engeler_factors_preord_not_isAntisymmetric`: pointwise-inclusion
  realizability on `pi2` and non-antisymmetric preorderal realizability on Engeler's PCA.

## References

- J. M. E. Hyland, P. T. Johnstone, and A. M. Pitts, *Tripos theory*, Mathematical Proceedings
  of the Cambridge Philosophical Society, 1980, DOI 10.1017/s0305004100057534.
- J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in Logic and
  the Foundations of Mathematics 152, Elsevier, 2008, ISBN 978-0-444-51584-1.
- L. Birkedal and J. van Oosten, *Relative and modified relative realizability*, Annals of Pure
  and Applied Logic 118 (1–2), 2002, pp. 115–132, DOI 10.1016/s0168-0072(01)00122-1.
- S. C. Kleene, *On the interpretation of intuitionistic number theory*, Journal of Symbolic
  Logic 10 (4), 1945, pp. 109–124, DOI 10.2307/2269016.
- E. Engeler, *Algebras and combinators*, Algebra Universalis, 1981, DOI 10.1007/bf02483849.
-/

public section

universe u v

namespace PaperLib.Computability.PartialApplicative

section ImplicationAndEntailment

variable {R : Type u} (P : PartialApplicative R)

/-- The implication set $A \Rightarrow B$ of realizers $r \in R$ mapping every $a \in A$ inside
`P` to a defined element of $B$. -/
def impSet (A B : Set R) : Set R :=
  {r : R | ∀ a ∈ A, ∃ b ∈ B, b ∈ P.papp r a}

lemma impSet_def (A B : Set R) :
    P.impSet A B = {r : R | ∀ a ∈ A, ∃ b ∈ B, b ∈ P.papp r a} := by rfl

@[grind =]
lemma mem_impSet_iff {A B : Set R} {r : R} :
    r ∈ P.impSet A B ↔ ∀ a ∈ A, ∃ b ∈ B, b ∈ P.papp r a := Iff.rfl

/-- Unindexed entailment $A \vdash B$ on `Set R`, holding when `P.impSet A B` is nonempty. -/
def entails (A B : Set R) : Prop :=
  (P.impSet A B).Nonempty

lemma entails_def (A B : Set R) : P.entails A B = (P.impSet A B).Nonempty := by rfl

@[grind =]
lemma entails_iff {A B : Set R} :
    P.entails A B ↔ ∃ r : R, ∀ a ∈ A, ∃ b ∈ B, b ∈ P.papp r a := Iff.rfl

/-- Uniform realizability predicate $r \Vdash (\varphi \vdash_I \psi)$: $r$ lies in
$\bigcap_{i \in I} (\varphi(i) \Rightarrow \psi(i))$. -/
def Realizes {I : Type v} (r : R) (φ ψ : I → Set R) : Prop :=
  ∀ i : I, r ∈ P.impSet (φ i) (ψ i)

lemma realizes_def {I : Type v} (r : R) (φ ψ : I → Set R) :
    P.Realizes r φ ψ = ∀ i : I, r ∈ P.impSet (φ i) (ψ i) := by rfl

@[grind =]
lemma realizes_iff {I : Type v} {r : R} {φ ψ : I → Set R} :
    P.Realizes r φ ψ ↔ ∀ i : I, ∀ a ∈ φ i, ∃ b ∈ ψ i, b ∈ P.papp r a := Iff.rfl

/-- Intersection-membership characterization of `PartialApplicative.Realizes`. -/
lemma realizes_iff_mem_iInter {I : Type v} {r : R} {φ ψ : I → Set R} :
    P.Realizes r φ ψ ↔ r ∈ ⋂ i : I, P.impSet (φ i) (ψ i) := by
  simp [Realizes, Set.mem_iInter]

/-- $I$-indexed entailment $\varphi \vdash_I \psi$ on `I → Set R`, holding when some $r \in R$
uniformly realizes $\varphi(i) \Rightarrow \psi(i)$ for all $i \in I$. -/
def indexedEntails (I : Type v) (φ ψ : I → Set R) : Prop :=
  ∃ r : R, P.Realizes r φ ψ

lemma indexedEntails_def (I : Type v) (φ ψ : I → Set R) :
    P.indexedEntails I φ ψ = ∃ r : R, P.Realizes r φ ψ := by rfl

/-- Intersection nonemptiness characterization of `PartialApplicative.indexedEntails`. -/
lemma indexedEntails_iff_nonempty_iInter {I : Type v} {φ ψ : I → Set R} :
    P.indexedEntails I φ ψ ↔ (⋂ i : I, P.impSet (φ i) (ψ i)).Nonempty := by
  simp [indexedEntails, Set.Nonempty, realizes_iff_mem_iInter]

@[grind =]
lemma indexedEntails_iff {I : Type v} {φ ψ : I → Set R} :
    P.indexedEntails I φ ψ ↔ ∃ r : R, ∀ i : I, ∀ a ∈ φ i, ∃ b ∈ ψ i, b ∈ P.papp r a := Iff.rfl

/-- Pointwise consequence: if $\varphi \vdash_I \psi$, then $\varphi(i) \vdash \psi(i)$ at every
index $i \in I$. -/
lemma indexedEntails.apply {P : PartialApplicative R} {I : Type v} {φ ψ : I → Set R}
    (h : P.indexedEntails I φ ψ) (i : I) : P.entails (φ i) (ψ i) :=
  let ⟨r, hr⟩ := h
  ⟨r, hr i⟩

/-- Reindexing monotonicity: if $r \Vdash (\varphi \vdash_I \psi)$ and $f : J \to I$, then
$r \Vdash (\varphi \circ f \vdash_J \psi \circ f)$. -/
lemma Realizes.comp {P : PartialApplicative R} {I : Type v} {J : Type v} {r : R} {φ ψ : I → Set R}
    (h : P.Realizes r φ ψ) (f : J → I) : P.Realizes r (φ ∘ f) (ψ ∘ f) :=
  fun j ↦ h (f j)

/-- Reindexing monotonicity for `indexedEntails`. -/
lemma indexedEntails.comp {P : PartialApplicative R} {I : Type v} {J : Type v} {φ ψ : I → Set R}
    (h : P.indexedEntails I φ ψ) (f : J → I) : P.indexedEntails J (φ ∘ f) (ψ ∘ f) :=
  let ⟨r, hr⟩ := h
  ⟨r, hr.comp f⟩

/-- Reindexing an indexed family along `f : J → I` enlarges the intersection of realizers
$\bigcap_{i \in I} (\varphi(i) \Rightarrow \psi(i)) \subseteq
\bigcap_{j \in J} (\varphi(f(j)) \Rightarrow \psi(f(j)))$. -/
lemma reindexing_impSet_subset {I J : Type v} (f : J → I) (φ ψ : I → Set R) :
    (⋂ i : I, P.impSet (φ i) (ψ i)) ⊆ ⋂ j : J, P.impSet (φ (f j)) (ψ (f j)) := by
  intro r hr
  rw [Set.mem_iInter] at hr ⊢
  exact fun j ↦ hr (f j)

/-- Singleton-set entailment $\{a\} \vdash \{b\}$ holds if and only if some $r \in R$ satisfies
$b \in r \cdot a$. -/
lemma entails_singleton_iff {a b : R} :
    P.entails {a} {b} ↔ ∃ r : R, b ∈ P.papp r a := by
  simp only [entails_iff, Set.mem_singleton_iff, forall_eq, exists_eq_left]

/-- Empty antecedent `∅ ⊢ B` holds as soon as the carrier `R` is nonempty. -/
lemma empty_entails [Nonempty R] (B : Set R) : P.entails ∅ B :=
  let ⟨r⟩ := ‹Nonempty R›
  ⟨r, fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)⟩

/-- Empty antecedent function `fun _ ↦ ∅` entails every `ψ : I → Set R` when `R` is nonempty. -/
lemma empty_indexedEntails [Nonempty R] {I : Type v} (ψ : I → Set R) :
    P.indexedEntails I (fun _ ↦ ∅) ψ :=
  let ⟨r⟩ := ‹Nonempty R›
  ⟨r, fun _ _ hmem ↦ False.elim (Set.notMem_empty _ hmem)⟩

/-- If `A ⊢ ∅`, then `A = ∅`. -/
lemma eq_empty_of_entails_empty {A : Set R} (h : P.entails A ∅) : A = ∅ := by
  obtain ⟨_, hr⟩ := h
  ext a
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ha
  obtain ⟨_, hmem, _⟩ := hr a ha
  exact hmem

/-- Left antimonotonicity and right monotonicity of `impSet` with respect to subset inclusion. -/
lemma impSet_mono {A₁ A₂ B₁ B₂ : Set R} (hA : A₂ ⊆ A₁) (hB : B₁ ⊆ B₂) :
    P.impSet A₁ B₁ ⊆ P.impSet A₂ B₂ := by
  intro r hr a ha
  obtain ⟨b, hb, hrb⟩ := hr a (hA ha)
  exact ⟨b, hB hb, hrb⟩

/-- Left antimonotonicity and right monotonicity of `entails` with respect to subset inclusion. -/
lemma entails.mono {A₁ A₂ B₁ B₂ : Set R} (h : P.entails A₁ B₁) (hA : A₂ ⊆ A₁) (hB : B₁ ⊆ B₂) :
    P.entails A₂ B₂ :=
  let ⟨r, hr⟩ := h
  ⟨r, P.impSet_mono hA hB hr⟩

/-- Left identity realizes inclusion `A ⊆ B` as `A ⊢ B`. -/
lemma HasId.entails_of_subset (hId : P.HasId) {A B : Set R} (hAB : A ⊆ B) : P.entails A B :=
  let ⟨i, hi⟩ := P.hasId_iff.mp hId
  ⟨i, fun a ha ↦ ⟨a, hAB ha, hi a⟩⟩

/-- Left identity realizes pointwise inclusion `∀ i, φ i ⊆ ψ i` as `φ ⊢_I ψ`. -/
lemma HasId.indexedEntails_of_forall_subset (hId : P.HasId) {I : Type v} {φ ψ : I → Set R}
    (h : ∀ i : I, φ i ⊆ ψ i) : P.indexedEntails I φ ψ :=
  let ⟨i, hi⟩ := P.hasId_iff.mp hId
  ⟨i, fun j a ha ↦ ⟨a, h j ha, hi a⟩⟩

end ImplicationAndEntailment

section IndexedRelFunctor

open CategoryTheory Opposite

variable {R : Type u}

/-- The $\mathbf{Type}$-indexed binary relation $\pi_P : (\mathrm{Type}\ v)^{\mathrm{op}} \to
\mathbf{BinRelCat}$ sending each index type `I` to `(I → Set R, P.indexedEntails I)` and each
map `f : J → I` to precomposition `(· ∘ f)`. -/
@[expose] def indexedRel (P : PartialApplicative R) : (Type v)ᵒᵖ ⥤ BinRelCat.{max u v} where
  obj I := BinRelCat.of (I.unop → Set R) (P.indexedEntails I.unop)
  map f := BinRelCat.ofHom ⟨fun φ ↦ φ ∘ f.unop, fun h ↦ h.comp f.unop⟩
  map_id _ := BinRelCat.ext fun _ ↦ rfl
  map_comp _ _ := BinRelCat.ext fun _ ↦ rfl

/-- Object carrier of `P.indexedRel.obj I`. -/
lemma indexedRel_obj_carrier (P : PartialApplicative R) (I : (Type v)ᵒᵖ) :
    ((P.indexedRel.obj I) : Type (max u v)) = (I.unop → Set R) := rfl

/-- Object relation of `P.indexedRel.obj I`. -/
lemma indexedRel_obj_rel (P : PartialApplicative R) (I : (Type v)ᵒᵖ) :
    (P.indexedRel.obj I).rel = P.indexedEntails I.unop := rfl

/-- Morphism evaluation of `(P.indexedRel.map f)`. -/
@[simp]
lemma indexedRel_map_apply (P : PartialApplicative R) {I J : (Type v)ᵒᵖ} (f : I ⟶ J)
    (φ : I.unop → Set R) : P.indexedRel.map f φ = φ ∘ f.unop := rfl

/-- For any single-element type `α` (`Unique α`), `(Set R, P.entails)` is relation-isomorphic to
`(α → Set R, P.indexedEntails α)`. -/
def uniqueFiberEquiv (P : PartialApplicative R) (α : Type v) [Unique α] :
    P.entails ≃r P.indexedEntails α where
  toFun A _ := A
  invFun φ := φ default
  left_inv _ := rfl
  right_inv φ := funext fun i ↦ congrArg φ (Unique.eq_default i).symm
  map_rel_iff' {_ _} :=
    ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr default⟩,
     fun ⟨r, hr⟩ ↦ ⟨r, fun _ ↦ hr⟩⟩

/-- Relation isomorphism between `(Set R, P.entails)` and
`(PUnit → Set R, P.indexedEntails PUnit)`. -/
def punitFiberEquiv (P : PartialApplicative R) :
    P.entails ≃r P.indexedEntails PUnit.{v + 1} :=
  P.uniqueFiberEquiv PUnit.{v + 1}

/-- Relation isomorphism between `(ULift.{v} (Set R), fun A B ↦ P.entails A.down B.down)` and
the `PUnit.{v + 1}`-indexed fiber `(PUnit.{v + 1} → Set R, P.indexedEntails PUnit.{v + 1})`,
putting both carriers in `Type (max u v)` for `BinRelCat.{max u v}`. -/
def uliftPUnitFiberEquiv (P : PartialApplicative R) :
    (fun A B : ULift.{v} (Set R) ↦ P.entails A.down B.down) ≃r P.indexedEntails PUnit.{v + 1} where
  toFun A _ := A.down
  invFun φ := ULift.up (φ PUnit.unit)
  left_inv _ := rfl
  right_inv _ := funext fun _ ↦ rfl
  map_rel_iff' {_ _} :=
    ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr PUnit.unit⟩,
     fun ⟨r, hr⟩ ↦ ⟨r, fun _ ↦ hr⟩⟩

/-- Isomorphism in `BinRelCat.{max u v}` between `BinRelCat.of (ULift.{v} (Set R)) ...` and
`P.indexedRel.obj (op PUnit.{v + 1})`. -/
def punitFiberIso (P : PartialApplicative R) :
    BinRelCat.of (ULift.{v} (Set R)) (fun A B ↦ P.entails A.down B.down) ≅
      P.indexedRel.obj (op PUnit.{v + 1}) :=
  BinRelCat.Iso.mk P.uliftPUnitFiberEquiv

/-- Unindexed entailment `P.entails A B` coincides with `P.indexedEntails PUnit` on constant
functions. -/
lemma entails_iff_indexedEntails_punit (P : PartialApplicative R) (A B : Set R) :
    P.entails A B ↔ P.indexedEntails PUnit.{v + 1} (fun _ ↦ A) (fun _ ↦ B) :=
  (P.punitFiberEquiv.map_rel_iff).symm

end IndexedRelFunctor

section PreorderFactorizationAndWitnesses

open CategoryTheory Opposite

variable {R : Type u}

/-- If `P` admits a left identity (`HasId`), then every fiber `P.indexedRel.obj I` is reflexive. -/
theorem HasId.isReflexive_indexedRel_obj {P : PartialApplicative R} (hId : P.HasId)
    (I : (Type v)ᵒᵖ) : (P.indexedRel.obj I).IsReflexive := by
  rw [BinRelCat.isReflexive_iff]
  exact fun φ ↦ HasId.indexedEntails_of_forall_subset P hId fun _ _ hx ↦ hx

/-- If `P` is closed under represented composition (`HasComp`), then every fiber
`P.indexedRel.obj I` is transitive. -/
theorem HasComp.isTransitive_indexedRel_obj {P : PartialApplicative R} (hComp : P.HasComp)
    (I : (Type v)ᵒᵖ) : (P.indexedRel.obj I).IsTransitive := by
  rw [BinRelCat.isTransitive_iff]
  intro φ ψ ρ ⟨r, hr⟩ ⟨s, hs⟩
  obtain ⟨t, ht⟩ := P.hasComp_iff.mp hComp r s
  refine ⟨t, fun i a ha ↦ ?_⟩
  obtain ⟨c, hc, hrc⟩ := hr i a ha
  obtain ⟨d, hd, hsd⟩ := hs i c hc
  have hcomp : d ∈ (P.rep s).comp (P.rep r) a :=
    (Part.mem_bind_iff (f := P.rep r a) (g := P.rep s) (b := d)).mpr
      ⟨c, by rwa [P.rep_apply], by rwa [P.rep_apply]⟩
  rw [ht, P.rep_apply] at hcomp
  exact ⟨d, hd, hcomp⟩

/-- Whenever `P` satisfies `HasId` and `HasComp`, its indexed relation `P.indexedRel` lifts
strictly along `Preord.toBinRelCat` to a contravariant indexed preorder `(Type v)ᵒᵖ ⥤ Preord`. -/
theorem exists_comp_preordToBinRelCat_of_hasId_of_hasComp {P : PartialApplicative R}
    (hId : P.HasId) (hComp : P.HasComp) :
    ∃ G : (Type v)ᵒᵖ ⥤ Preord.{max u v}, G ⋙ Preord.toBinRelCat = P.indexedRel.{u, v} :=
  (BinRelCat.exists_comp_preordToBinRelCat_eq_iff P.indexedRel).mpr fun I ↦
    ⟨hId.isReflexive_indexedRel_obj I, hComp.isTransitive_indexedRel_obj I⟩

/-- For any partial combinatory algebra `P`, the realizability indexed relation `P.indexedRel`
factors strictly through `Preord.toBinRelCat`. -/
theorem IsPCA.exists_comp_preordToBinRelCat {P : PartialApplicative R} (hPCA : P.IsPCA) :
    ∃ G : (Type v)ᵒᵖ ⥤ Preord.{max u v}, G ⋙ Preord.toBinRelCat = P.indexedRel.{u, v} :=
  exists_comp_preordToBinRelCat_of_hasId_of_hasComp hPCA.hasId hPCA.hasComp

/-- For any monoid partial applicative structure `P`, the indexed relation `P.indexedRel` factors
strictly through `Preord.toBinRelCat`. -/
theorem IsMonoidPAS.exists_comp_preordToBinRelCat {P : PartialApplicative R}
    (hMon : P.IsMonoidPAS) :
    ∃ G : (Type v)ᵒᵖ ⥤ Preord.{max u v}, G ⋙ Preord.toBinRelCat = P.indexedRel.{u, v} := by
  have ⟨hTot, hAssoc, _, hId⟩ := P.isMonoidPAS_iff.mp hMon
  exact exists_comp_preordToBinRelCat_of_hasId_of_hasComp hId
    (hTot.hasComp_of_isAssoc hAssoc)

/-- On `pi2 R` for any nonempty carrier `R`, `I`-indexed entailment coincides with pointwise
subset inclusion `∀ i, φ i ⊆ ψ i`. -/
theorem pi2_indexedEntails_iff [Nonempty R] (I : Type v) (φ ψ : I → Set R) :
    (pi2 R).indexedEntails I φ ψ ↔ ∀ i : I, φ i ⊆ ψ i := by
  constructor
  · rintro ⟨_, hr⟩ i a ha
    obtain ⟨b, hb, hrb⟩ := hr i a ha
    rw [pi2_papp, Part.mem_some_iff] at hrb
    rwa [← hrb]
  · intro hsub
    obtain ⟨r₀⟩ := ‹Nonempty R›
    exact ⟨r₀, fun i a ha ↦ ⟨a, hsub i ha, by rw [pi2_papp]; exact Part.mem_some a⟩⟩

/-- On the second-projection PAS `pi2 Bool`, `I`-indexed entailment coincides with pointwise
subset inclusion `∀ i, φ i ⊆ ψ i`. -/
theorem pi2_bool_indexedEntails_iff (I : Type v) (φ ψ : I → Set Bool) :
    (pi2 Bool).indexedEntails I φ ψ ↔ ∀ i : I, φ i ⊆ ψ i :=
  pi2_indexedEntails_iff I φ ψ

section EngelerWitness

open scoped EngelerBasis

/-- On Engeler's graph-model PCA `P = ofMul (Set (EngelerBasis ℕ))`, `P.indexedRel` factors
strictly through `Preord.toBinRelCat` while `(P.indexedRel.obj (op PUnit)).IsAntisymmetric` is
false. -/
theorem ofMul_engeler_factors_preord_not_isAntisymmetric :
    (∃ G : (Type v)ᵒᵖ ⥤ Preord.{v},
      G ⋙ Preord.toBinRelCat = (ofMul (Set (EngelerBasis ℕ))).indexedRel.{0, v}) ∧
    ¬ ((ofMul (Set (EngelerBasis ℕ))).indexedRel.{0, v}.obj
      (op PUnit.{v + 1})).IsAntisymmetric := by
  let R₀ := Set (EngelerBasis ℕ)
  let P : PartialApplicative R₀ := ofMul R₀
  have hPCA : P.IsPCA := ofMul_engeler_isPCA ℕ
  refine ⟨hPCA.exists_comp_preordToBinRelCat, fun hAnti ↦ ?_⟩
  rw [BinRelCat.isAntisymmetric_iff] at hAnti
  obtain ⟨x, y, hxy⟩ := exists_pair_ne R₀
  obtain ⟨hK, _⟩ := P.isPCA_iff.mp hPCA
  obtain ⟨cx, hcx⟩ := P.hasConst_iff.mp hK.hasConst x
  obtain ⟨cy, hcy⟩ := P.hasConst_iff.mp hK.hasConst y
  have h₁ : P.indexedEntails PUnit.{v + 1} (fun _ ↦ {x}) (fun _ ↦ {y}) :=
    ⟨cy, fun _ a _ ↦ ⟨y, rfl, hcy a⟩⟩
  have h₂ : P.indexedEntails PUnit.{v + 1} (fun _ ↦ {y}) (fun _ ↦ {x}) :=
    ⟨cx, fun _ b _ ↦ ⟨x, rfl, hcx b⟩⟩
  have hEq : (fun _ : PUnit.{v + 1} ↦ ({x} : Set R₀)) = fun _ ↦ {y} :=
    hAnti (fun _ ↦ {x}) (fun _ ↦ {y}) h₁ h₂
  exact hxy (Set.singleton_eq_singleton_iff.mp (congrFun hEq PUnit.unit))

end EngelerWitness

end PreorderFactorizationAndWitnesses

end PaperLib.Computability.PartialApplicative

end
