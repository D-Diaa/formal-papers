module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.ModelTheory.PartialEquiv

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Group

/-!
# Group Extensions, Free Extensions, Relational Weight, and Weak Substructures

This module develops the foundational model-theoretic constructions for finite extensions of
relational structures along families of partial automorphisms:

1. **Sequential composition of partial equivalences and word actions**:
   `FirstOrder.Language.PartialEquiv.refl`, `FirstOrder.Language.PartialEquiv.trans`,
   `FirstOrder.Language.partialLetter`, and `FirstOrder.Language.wordAct` sequentially compose
   partial `L`-equivalences along words in `List (ι × Bool)`, respecting concatenation and formal
   word inversion (`FreeGroup.invRev`).
2. **Group extensions, free extensions, and finite-quotient projections**:
   for a relational language `L`, an `L`-structure `A`, a family `P : ι → (A ≃ₚ[L] A)` of partial
   automorphisms, and a group homomorphism `ψ : FreeGroup ι →* G`, `groupExtensionSetoid A P ψ`
   generates the identifications `(x, ψ (of i) * g) ~ (P i x, g)`, defining the quotient structure
   `GroupExtension A P ψ` with seed homomorphism `groupExtension.seedHom`, right-translation
   automorphisms `groupExtension.rightMul` extending each `P i`, functorial maps
   `groupExtension.map`, the free extension `FreeExtension A P`, quotient extensions
   `QuotientExtension A P N`, and the canonical quotient homomorphism `quotientProj A P N`.
3. **Word-action characterization of the free extension (under standard Lean axioms)**:
   `groupExtensionSetoid_id_iff` characterizes the free-extension equivalence relation along reduced
   words `(g * h⁻¹).toWord` via `wordAct`, yielding copy-wise injectivity
   (`freeExtension_mk_inj_on_copy`), seed injectivity (`freeExtension_seedHom_injective`),
   copy-wise relation reflection (`relMap_freeExtension_copy_iff`), and the full induced seed
   embedding `freeExtension.seedEmb : A ↪[L] FreeExtension A P`.
4. **Relational weight and weak substructures**:
   `relWeight L U` counts isolated elements plus satisfied relation tuples of a finite relational
   structure `U`, with upper bound `relWeight_le_two_mul_sq_add_four` for at most two binary
   relations; `WeakSubstructure L B` bundles a subset equipped with a weaker `L`-structure, its
   canonical inclusion homomorphism `WeakSubstructure.subtypeHom`, and the full induced substructure
   `WeakSubstructure.ofSubset` with embedding `WeakSubstructure.ofSubsetEmbedding`.

## Main declarations

* `FirstOrder.Language.PartialEquiv.refl`, `FirstOrder.Language.PartialEquiv.trans`
* `FirstOrder.Language.partialLetter`, `FirstOrder.Language.wordAct`
* `FirstOrder.Language.GroupExtensionStep`, `FirstOrder.Language.groupExtensionSetoid`,
  `FirstOrder.Language.GroupExtension`, `FirstOrder.Language.groupExtension.mk`,
  `FirstOrder.Language.groupExtension.seedHom`, `FirstOrder.Language.groupExtension.rightMul`,
  `FirstOrder.Language.rightMul_seedHom_of_mem_dom`,
  `FirstOrder.Language.rightMul_inv_seedHom_of_mem_cod`,
  `FirstOrder.Language.groupExtension.map`
* `FirstOrder.Language.FreeExtension`, `FirstOrder.Language.QuotientExtension`,
  `FirstOrder.Language.quotientProj`, `FirstOrder.Language.quotientSeedHom`
* `FirstOrder.Language.groupExtensionSetoid_id_iff`,
  `FirstOrder.Language.freeExtension_mk_inj_on_copy`,
  `FirstOrder.Language.freeExtension_seedHom_injective`,
  `FirstOrder.Language.relMap_freeExtension_copy_iff`,
  `FirstOrder.Language.freeExtension.seedEmb`
* `FirstOrder.Language.IsIsolated`, `FirstOrder.Language.relWeight`,
  `FirstOrder.Language.relWeight_def`, `FirstOrder.Language.relWeight_le_two_mul_sq`,
  `FirstOrder.Language.relWeight_le_two_mul_sq_add_four`
* `FirstOrder.Language.WeakSubstructure`, `FirstOrder.Language.WeakSubstructure.subtypeHom`,
  `FirstOrder.Language.WeakSubstructure.ofSubset`,
  `FirstOrder.Language.WeakSubstructure.ofSubsetEmbedding`,
  `FirstOrder.Language.WeakSubstructure.embeddingOfOfSubsetSection`
-/

@[expose] public section

universe u v w w' w''

namespace FirstOrder.Language

open Structure

/-! ### 1. Sequential composition of partial equivalences and word actions -/

namespace PartialEquiv

section Trans

variable {L : Language.{u, v}} {M : Type*} {N : Type*} {P : Type*} {Q : Type*}
variable [L.Structure M] [L.Structure N] [L.Structure P] [L.Structure Q]

variable (L M) in
/-- The identity partial `L`-equivalence on `M`, with domain and codomain `⊤`. -/
def refl : M ≃ₚ[L] M where
  dom := ⊤
  cod := ⊤
  toEquiv := Equiv.refl L (⊤ : L.Substructure M)

theorem dom_refl : (PartialEquiv.refl L M).dom = ⊤ :=
  rfl

theorem cod_refl : (PartialEquiv.refl L M).cod = ⊤ :=
  rfl

@[simp]
theorem refl_apply (x : (PartialEquiv.refl L M).dom) :
    ((PartialEquiv.refl L M).toEquiv x : M) = x.1 :=
  rfl

theorem refl_toEquiv_coe {x : M} (hx : x ∈ (PartialEquiv.refl L M).dom) :
    ((PartialEquiv.refl L M).toEquiv ⟨x, hx⟩ : M) = x :=
  rfl

@[simp]
theorem refl_symm : (PartialEquiv.refl L M).symm = PartialEquiv.refl L M :=
  rfl

/-- Sequential composition of two partial `L`-equivalences `f : M ≃ₚ[L] N` and `g : N ≃ₚ[L] P`,
applying `f` first and `g` second on `{x ∈ f.dom | f x ∈ g.dom}`. -/
noncomputable def trans (f : M ≃ₚ[L] N) (g : N ≃ₚ[L] P) : M ≃ₚ[L] P :=
  g.comp (f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)) inf_le_right

theorem trans_def (f : M ≃ₚ[L] N) (g : N ≃ₚ[L] P) :
    f.trans g = g.comp (f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)) inf_le_right :=
  rfl

private theorem dom_trans (f : M ≃ₚ[L] N) (g : N ≃ₚ[L] P) :
    (f.trans g).dom = (f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)).dom :=
  dom_comp g (f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)) inf_le_right

private theorem mem_cod_trans_aux (f : M ≃ₚ[L] N) (g : N ≃ₚ[L] P) (z : P) :
    z ∈ (f.trans g).cod ↔
      ∃ y : (f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)).cod,
        (g.toEquiv (Substructure.inclusion
          (inf_le_right : (f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)).cod ≤ g.dom)
          y) : P) = z :=
  mem_cod_comp g (f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)) inf_le_right

theorem mem_dom_trans_iff (f : M ≃ₚ[L] N) (g : N ≃ₚ[L] P) (x : M) :
    x ∈ (f.trans g).dom ↔ ∃ hx : x ∈ f.dom, (f.toEquiv ⟨x, hx⟩ : N) ∈ g.dom := by
  rw [dom_trans]
  have hle : f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod) ≤ f := codRestrict_le f _
  constructor
  · intro hx
    refine ⟨dom_le_dom hle hx, ?_⟩
    have heq :
        ((f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)).toEquiv ⟨x, hx⟩ : N) =
          (f.toEquiv ⟨x, dom_le_dom hle hx⟩ : N) :=
      (toEquiv_apply_of_le hle hx).symm
    rw [← heq]
    exact ((f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)).toEquiv ⟨x, hx⟩).2.2
  · rintro ⟨hx, hgfx⟩
    let y : ↥(f.cod ⊓ g.dom) := ⟨f.toEquiv ⟨x, hx⟩, ⟨(f.toEquiv ⟨x, hx⟩).2, hgfx⟩⟩
    refine ⟨y, ?_⟩
    exact congrArg Subtype.val (f.toEquiv.symm_apply_apply ⟨x, hx⟩)

theorem mem_cod_trans_iff (f : M ≃ₚ[L] N) (g : N ≃ₚ[L] P) (z : P) :
    z ∈ (f.trans g).cod ↔ ∃ hz : z ∈ g.cod, (g.toEquiv.symm ⟨z, hz⟩ : N) ∈ f.cod := by
  rw [mem_cod_trans_aux]
  constructor
  · rintro ⟨y, hy⟩
    have hge : (g.toEquiv ⟨y.1, y.2.2⟩ : P) = z := by simpa using hy
    have hz : z ∈ g.cod := by
      rw [← hge]
      exact (g.toEquiv ⟨y.1, y.2.2⟩).2
    refine ⟨hz, ?_⟩
    have hgy : g.toEquiv ⟨y.1, y.2.2⟩ = ⟨z, hz⟩ := Subtype.ext hge
    have hsymm : (g.toEquiv.symm ⟨z, hz⟩ : N) = y.1 := by
      rw [← hgy, g.toEquiv.symm_apply_apply]
    rw [hsymm]
    exact y.2.1
  · rintro ⟨hz, hgz⟩
    let y : ↥(f.cod ⊓ g.dom) := ⟨g.toEquiv.symm ⟨z, hz⟩, ⟨hgz, (g.toEquiv.symm ⟨z, hz⟩).2⟩⟩
    exact ⟨y, by simp [y]⟩

theorem trans_apply_of_mem {f : M ≃ₚ[L] N} {g : N ≃ₚ[L] P} {x : M}
    (hx : x ∈ (f.trans g).dom) (hfx : x ∈ f.dom) (hgfx : (f.toEquiv ⟨x, hfx⟩ : N) ∈ g.dom) :
    ((f.trans g).toEquiv ⟨x, hx⟩ : P) = (g.toEquiv ⟨(f.toEquiv ⟨x, hfx⟩ : N), hgfx⟩ : P) := by
  have hle : f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod) ≤ f := codRestrict_le f _
  have hx' : x ∈ (f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)).dom :=
    (dom_trans f g).le hx
  have hval :
      ((f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)).toEquiv ⟨x, hx'⟩ : N) =
        (f.toEquiv ⟨x, hfx⟩ : N) :=
    (toEquiv_apply_of_le hle hx').symm
  have happ :=
    comp_apply g (f.codRestrict (inf_le_left : f.cod ⊓ g.dom ≤ f.cod)) inf_le_right ⟨x, hx⟩
  change ((f.trans g).toEquiv ⟨x, hx⟩ : P) = _ at happ
  rw [happ]
  exact congrArg (fun y : g.dom ↦ (g.toEquiv y : P))
    (Subtype.ext (by simp only [Substructure.coe_inclusion]; exact hval))

@[simp]
theorem trans_refl (f : M ≃ₚ[L] N) : f.trans (PartialEquiv.refl L N) = f := by
  refine PartialEquiv.ext ?_ ?_
  · ext x
    simp [mem_dom_trans_iff, dom_refl]
  · intro x hx
    have hfx : x ∈ f.dom := ((mem_dom_trans_iff f (PartialEquiv.refl L N) x).1 hx).1
    have htop : (f.toEquiv ⟨x, hfx⟩ : N) ∈ (PartialEquiv.refl L N).dom := Substructure.mem_top _
    have happ := trans_apply_of_mem hx hfx htop
    dsimp only [Substructure.coe_subtype]
    rw [happ, refl_toEquiv_coe]

@[simp]
theorem refl_trans (f : M ≃ₚ[L] N) : (PartialEquiv.refl L M).trans f = f := by
  refine PartialEquiv.ext ?_ ?_
  · ext x
    rw [mem_dom_trans_iff]
    constructor
    · rintro ⟨hx₀, hfx⟩
      simpa [refl_toEquiv_coe hx₀] using hfx
    · intro hfx
      exact ⟨Substructure.mem_top x, hfx⟩
  · intro x hx
    have hx₀ : x ∈ (PartialEquiv.refl L M).dom := Substructure.mem_top x
    have hfx : x ∈ f.dom := by
      simpa [refl_toEquiv_coe] using ((mem_dom_trans_iff (PartialEquiv.refl L M) f x).1 hx).2
    have happ := trans_apply_of_mem hx hx₀ hfx
    dsimp only [Substructure.coe_subtype]
    rw [happ]
    congr 2

theorem trans_assoc (f : M ≃ₚ[L] N) (g : N ≃ₚ[L] P) (h : P ≃ₚ[L] Q) :
    (f.trans g).trans h = f.trans (g.trans h) := by
  refine PartialEquiv.ext ?_ ?_
  · ext x
    simp only [mem_dom_trans_iff]
    constructor
    · rintro ⟨⟨hfx, hgfx⟩, hhgfx⟩
      refine ⟨hfx, hgfx, ?_⟩
      rwa [← trans_apply_of_mem ((mem_dom_trans_iff f g x).2 ⟨hfx, hgfx⟩) hfx hgfx]
    · rintro ⟨hfx, hgfx, hgh⟩
      have hfgx : x ∈ (f.trans g).dom := (mem_dom_trans_iff f g x).2 ⟨hfx, hgfx⟩
      refine ⟨⟨hfx, hgfx⟩, ?_⟩
      rwa [trans_apply_of_mem hfgx hfx hgfx]
  · intro x hx
    obtain ⟨hfgx, hhgfx⟩ := (mem_dom_trans_iff (f.trans g) h x).1 hx
    obtain ⟨hfx, hgfx⟩ := (mem_dom_trans_iff f g x).1 hfgx
    have hhgfx' : (g.toEquiv ⟨(f.toEquiv ⟨x, hfx⟩ : N), hgfx⟩ : P) ∈ h.dom := by
      rwa [← trans_apply_of_mem hfgx hfx hgfx]
    have hghx : (f.toEquiv ⟨x, hfx⟩ : N) ∈ (g.trans h).dom :=
      (mem_dom_trans_iff g h _).2 ⟨hgfx, hhgfx'⟩
    have hx' : x ∈ (f.trans (g.trans h)).dom := (mem_dom_trans_iff f (g.trans h) x).2 ⟨hfx, hghx⟩
    calc
      (((f.trans g).trans h).toEquiv ⟨x, hx⟩ : Q)
          = (h.toEquiv ⟨((f.trans g).toEquiv ⟨x, hfgx⟩ : P), hhgfx⟩ : Q) :=
        trans_apply_of_mem hx hfgx hhgfx
      _ = (h.toEquiv ⟨(g.toEquiv ⟨(f.toEquiv ⟨x, hfx⟩ : N), hgfx⟩ : P), hhgfx'⟩ : Q) :=
        congrArg (fun y : h.dom ↦ (h.toEquiv y : Q))
          (Subtype.ext (trans_apply_of_mem hfgx hfx hgfx))
      _ = ((g.trans h).toEquiv ⟨(f.toEquiv ⟨x, hfx⟩ : N), hghx⟩ : Q) :=
        (trans_apply_of_mem hghx hgfx hhgfx').symm
      _ = ((f.trans (g.trans h)).toEquiv ⟨x, hx'⟩ : Q) :=
        (trans_apply_of_mem hx' hfx hghx).symm

@[simp]
theorem trans_symm (f : M ≃ₚ[L] N) (g : N ≃ₚ[L] P) :
    (f.trans g).symm = g.symm.trans f.symm := by
  have hdom : (f.trans g).symm.dom = (g.symm.trans f.symm).dom := by
    ext z
    simp only [mem_dom_trans_iff]
    exact mem_cod_trans_iff f g z
  refine PartialEquiv.ext hdom fun z hz ↦ ?_
  have hz' : z ∈ (g.symm.trans f.symm).dom := hdom ▸ hz
  obtain ⟨hzg, hzfc⟩ := (mem_dom_trans_iff g.symm f.symm z).1 hz'
  let x : M := ((f.trans g).symm.toEquiv ⟨z, hz⟩ : M)
  have hx : x ∈ (f.trans g).dom := ((f.trans g).symm.toEquiv ⟨z, hz⟩).2
  have hfgx_eq : ((f.trans g).toEquiv ⟨x, hx⟩ : P) = z :=
    congrArg Subtype.val ((f.trans g).toEquiv.apply_symm_apply ⟨z, hz⟩)
  obtain ⟨hfx, hgfx⟩ := (mem_dom_trans_iff f g x).1 hx
  have hg_eq : (g.toEquiv ⟨(f.toEquiv ⟨x, hfx⟩ : N), hgfx⟩ : P) = z := by
    rw [← trans_apply_of_mem hx hfx hgfx]
    exact hfgx_eq
  have hgsymm_eq : (g.symm.toEquiv ⟨z, hzg⟩ : N) = (f.toEquiv ⟨x, hfx⟩ : N) := by
    have hsub : g.toEquiv ⟨(f.toEquiv ⟨x, hfx⟩ : N), hgfx⟩ = ⟨z, hzg⟩ := Subtype.ext hg_eq
    have hsym := congrArg g.toEquiv.symm hsub
    simp only [Equiv.symm_apply_apply] at hsym
    exact congrArg Subtype.val hsym.symm
  have hfsymm_eq : (f.symm.toEquiv ⟨(g.symm.toEquiv ⟨z, hzg⟩ : N), hzfc⟩ : M) = x := by
    have hsub : f.toEquiv ⟨x, hfx⟩ = ⟨(g.symm.toEquiv ⟨z, hzg⟩ : N), hzfc⟩ :=
      Subtype.ext hgsymm_eq.symm
    have hsym := congrArg f.toEquiv.symm hsub
    simp only [Equiv.symm_apply_apply] at hsym
    exact congrArg Subtype.val hsym.symm
  change x = ((g.symm.trans f.symm).toEquiv ⟨z, hz'⟩ : M)
  exact (trans_apply_of_mem hz' hzg hzfc).trans hfsymm_eq |>.symm

end Trans

end PartialEquiv

section WordAct

variable {L : Language.{u, v}} {A : Type w} [L.Structure A] {ι : Type w'}

/-- Partial `L`-automorphism associated to a signed generator `(i, b) : ι × Bool`:
`P i` if `b = true`, and `(P i).symm` if `b = false`. -/
def partialLetter (P : ι → (A ≃ₚ[L] A)) (a : ι × Bool) : A ≃ₚ[L] A :=
  cond a.2 (P a.1) (P a.1).symm

@[simp]
theorem partialLetter_true (P : ι → (A ≃ₚ[L] A)) (i : ι) :
    partialLetter P (i, true) = P i :=
  rfl

@[simp]
theorem partialLetter_false (P : ι → (A ≃ₚ[L] A)) (i : ι) :
    partialLetter P (i, false) = (P i).symm :=
  rfl

@[simp]
theorem partialLetter_symm (P : ι → (A ≃ₚ[L] A)) (a : ι × Bool) :
    (partialLetter P a).symm = partialLetter P (a.1, !a.2) := by
  cases a with
  | mk i b => cases b <;> rfl

/-- Sequential composition of the partial `L`-automorphisms in `P` along a word
`w : List (ι × Bool)`. -/
noncomputable def wordAct (P : ι → (A ≃ₚ[L] A)) : List (ι × Bool) → (A ≃ₚ[L] A)
  | [] => PartialEquiv.refl L A
  | a :: w => (partialLetter P a).trans (wordAct P w)

@[simp]
theorem wordAct_nil (P : ι → (A ≃ₚ[L] A)) :
    wordAct P [] = PartialEquiv.refl L A :=
  rfl

@[simp]
theorem wordAct_cons (P : ι → (A ≃ₚ[L] A)) (a : ι × Bool) (w : List (ι × Bool)) :
    wordAct P (a :: w) = (partialLetter P a).trans (wordAct P w) :=
  rfl

theorem wordAct_singleton (P : ι → (A ≃ₚ[L] A)) (a : ι × Bool) :
    wordAct P [a] = partialLetter P a := by
  simp [wordAct]

@[simp]
theorem wordAct_append (P : ι → (A ≃ₚ[L] A)) (w₁ w₂ : List (ι × Bool)) :
    wordAct P (w₁ ++ w₂) = (wordAct P w₁).trans (wordAct P w₂) := by
  induction w₁ with
  | nil => simp
  | cons a w₁ ih => simp [ih, PartialEquiv.trans_assoc]

@[simp]
theorem wordAct_invRev (P : ι → (A ≃ₚ[L] A)) (w : List (ι × Bool)) :
    wordAct P (FreeGroup.invRev w) = (wordAct P w).symm := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [FreeGroup.invRev_cons, wordAct_append, ih, wordAct_cons, PartialEquiv.trans_symm]
    congr 1
    simp [FreeGroup.invRev]

end WordAct

/-! ### 2. Group extensions, free extensions, and quotient extensions -/

section GroupExtension

/-- Elementary identification step on `A × G`: identifies `(x, ψ (of i) * g)` with `(P i x, g)`
for every `x ∈ (P i).dom`. -/
inductive GroupExtensionStep {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) :
    (A × G) → (A × G) → Prop
  | step (i : ι) (x : A) (hx : x ∈ (P i).dom) (g : G) :
      GroupExtensionStep A P ψ (x, ψ (FreeGroup.of i) * g) (((P i).toEquiv ⟨x, hx⟩ : A), g)

/-- Equivalence relation generated by `GroupExtensionStep` on `A × G`. -/
def groupExtensionSetoid {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) :
    Setoid (A × G) :=
  Relation.EqvGen.setoid (GroupExtensionStep A P ψ)

/-- The group extension of an `L`-structure `A` along partial automorphisms `P` via
`ψ : FreeGroup ι →* G`. -/
def GroupExtension {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) :
    Type (max w w'') :=
  Quotient (groupExtensionSetoid A P ψ)

/-- Canonical quotient map `A × G → GroupExtension A P ψ`. -/
def groupExtension.mk {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) :
    A × G → GroupExtension A P ψ :=
  Quotient.mk (groupExtensionSetoid A P ψ)

/-- Induction principle on `GroupExtension A P ψ` along pairs `(a, g) : A × G`. -/
@[elab_as_elim]
theorem groupExtension.ind {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) {G : Type w''} [Group G] (ψ : FreeGroup ι →* G)
    {motive : GroupExtension A P ψ → Prop}
    (h : ∀ (a : A) (g : G), motive (groupExtension.mk A P ψ (a, g)))
    (x : GroupExtension A P ψ) :
    motive x :=
  Quotient.ind (fun p ↦ h p.1 p.2) x

theorem groupExtension.mk_eq_iff {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) {G : Type w''} [Group G] (ψ : FreeGroup ι →* G)
    {p q : A × G} :
    groupExtension.mk A P ψ p = groupExtension.mk A P ψ q ↔
      groupExtensionSetoid A P ψ p q :=
  Quotient.eq

/-- Elementary identification equality in `GroupExtension A P ψ`: for `x ∈ (P i).dom`,
`[(x, ψ (of i) * g)] = [(P i x, g)]`. -/
theorem groupExtension.mk_step {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) {G : Type w''} [Group G] (ψ : FreeGroup ι →* G)
    {i : ι} {x : A} (hx : x ∈ (P i).dom) (g : G) :
    groupExtension.mk A P ψ (x, ψ (FreeGroup.of i) * g) =
      groupExtension.mk A P ψ (((P i).toEquiv ⟨x, hx⟩ : A), g) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (GroupExtensionStep.step i x hx g))

/-- Finiteness of `GroupExtension A P ψ` when `A` and `G` are finite. -/
instance instFiniteGroupExtension {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) {G : Type w''} [Group G] (ψ : FreeGroup ι →* G)
    [Finite A] [Finite G] :
    Finite (GroupExtension A P ψ) :=
  Quotient.finite _

/-- Nonemptiness of `GroupExtension A P ψ` when `A` is nonempty. -/
instance instNonemptyGroupExtension {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) {G : Type w''} [Group G] (ψ : FreeGroup ι →* G)
    [Nonempty A] :
    Nonempty (GroupExtension A P ψ) :=
  ⟨groupExtension.mk A P ψ (Classical.arbitrary A, 1)⟩

/-- Canonical relational `L`-structure on `GroupExtension A P ψ`: a tuple lies in `RelMap r` iff
it is a translate `(a j, g)` of a tuple `a` satisfying `RelMap r a` in `A`. -/
instance instStructureGroupExtension {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) :
    L.Structure (GroupExtension A P ψ) where
  funMap {_} f := isEmptyElim f
  RelMap {k} r t :=
    ∃ (g : G) (a : Fin k → A),
      Structure.RelMap r a ∧ ∀ j : Fin k, t j = groupExtension.mk A P ψ (a j, g)

theorem relMap_groupExtension_iff {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G)
    {k : ℕ} (r : L.Relations k) (t : Fin k → GroupExtension A P ψ) :
    Structure.RelMap r t ↔
      ∃ (g : G) (a : Fin k → A),
        Structure.RelMap r a ∧ ∀ j : Fin k, t j = groupExtension.mk A P ψ (a j, g) :=
  Iff.rfl

/-- Canonical seed homomorphism `A →[L] GroupExtension A P ψ`, sending `a ↦ [(a, 1)]`. -/
def groupExtension.seedHom {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) :
    A →[L] GroupExtension A P ψ where
  toFun a := groupExtension.mk A P ψ (a, 1)
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} _ a ha := ⟨1, a, ha, fun _ ↦ rfl⟩

@[simp]
theorem groupExtension.seedHom_apply {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) (a : A) :
    groupExtension.seedHom A P ψ a = groupExtension.mk A P ψ (a, 1) :=
  rfl

/-- Right multiplication on `G` preserves `groupExtensionSetoid A P ψ`. -/
theorem groupExtension.rightMul_sound {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) {G : Type w''} [Group G] (ψ : FreeGroup ι →* G)
    (g : G) (p q : A × G) (h : groupExtensionSetoid A P ψ p q) :
    groupExtensionSetoid A P ψ (p.1, p.2 * g) (q.1, q.2 * g) := by
  induction h with
  | rel _ _ hstep =>
    cases hstep with
    | step i x hx h₀ =>
      change Relation.EqvGen (GroupExtensionStep A P ψ) _ _
      simpa [mul_assoc] using
        Relation.EqvGen.rel _ _ (GroupExtensionStep.step i x hx (h₀ * g))
  | refl _ =>
    change Relation.EqvGen (GroupExtensionStep A P ψ) _ _
    exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
    change Relation.EqvGen (GroupExtensionStep A P ψ) _ _
    exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ =>
    change Relation.EqvGen (GroupExtensionStep A P ψ) _ _
    exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Right multiplication by `g : G` on the second coordinate, as an `L`-automorphism of
`GroupExtension A P ψ`. -/
def groupExtension.rightMul {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) (g : G) :
    GroupExtension A P ψ ≃[L] GroupExtension A P ψ where
  toFun := Quotient.map (fun p ↦ (p.1, p.2 * g))
    fun _ _ h ↦ groupExtension.rightMul_sound A P ψ g _ _ h
  invFun := Quotient.map (fun p ↦ (p.1, p.2 * g⁻¹))
    fun _ _ h ↦ groupExtension.rightMul_sound A P ψ g⁻¹ _ _ h
  left_inv x := by
    induction x using Quotient.ind with
    | _ p =>
      change Quotient.map _ _ (Quotient.map _ _ (Quotient.mk _ p)) = Quotient.mk _ p
      simp [Quotient.map_mk, mul_assoc]
  right_inv x := by
    induction x using Quotient.ind with
    | _ p =>
      change Quotient.map _ _ (Quotient.map _ _ (Quotient.mk _ p)) = Quotient.mk _ p
      simp [Quotient.map_mk, mul_assoc]
  map_fun' {_} f := isEmptyElim f
  map_rel' {k} r t := by
    constructor
    · rintro ⟨h, a, ha, ht⟩
      refine ⟨h * g⁻¹, a, ha, fun j ↦ ?_⟩
      have hj := congrArg
        (Quotient.map (fun p ↦ (p.1, p.2 * g⁻¹))
          (fun _ _ h' ↦ groupExtension.rightMul_sound A P ψ g⁻¹ _ _ h'))
        (ht j)
      change Quotient.map _ _ (Quotient.map _ _ (t j)) = _ at hj
      have hr : Quotient.map (fun p ↦ (p.1, p.2 * g⁻¹))
          (fun _ _ h' ↦ groupExtension.rightMul_sound A P ψ g⁻¹ _ _ h')
          (Quotient.map (fun p ↦ (p.1, p.2 * g))
            (fun _ _ h' ↦ groupExtension.rightMul_sound A P ψ g _ _ h') (t j)) = t j := by
        induction t j using Quotient.ind with
        | _ p =>
          change Quotient.map _ _ (Quotient.map _ _ (Quotient.mk _ p)) = Quotient.mk _ p
          simp [Quotient.map_mk, mul_assoc]
      rw [hr] at hj
      have htj : Quotient.map (fun p ↦ (p.1, p.2 * g⁻¹))
          (fun _ _ h' ↦ groupExtension.rightMul_sound A P ψ g⁻¹ _ _ h')
          (groupExtension.mk A P ψ (a j, h)) =
          groupExtension.mk A P ψ (a j, h * g⁻¹) := rfl
      exact hj.trans htj
    · rintro ⟨h, a, ha, ht⟩
      refine ⟨h * g, a, ha, fun j ↦ ?_⟩
      change Quotient.map (fun p ↦ (p.1, p.2 * g)) _ (t j) = _
      rw [ht j]
      rfl

@[simp]
theorem groupExtension.rightMul_mk {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) (g : G) (a : A) (h : G) :
    groupExtension.rightMul A P ψ g (groupExtension.mk A P ψ (a, h)) =
      groupExtension.mk A P ψ (a, h * g) :=
  rfl

@[simp]
theorem groupExtension.rightMul_one {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) :
    groupExtension.rightMul A P ψ 1 = Equiv.refl L (GroupExtension A P ψ) := by
  ext x
  induction x using groupExtension.ind with
  | h a h₀ => simp

@[simp]
theorem groupExtension.rightMul_symm {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) (g : G) :
    (groupExtension.rightMul A P ψ g).symm = groupExtension.rightMul A P ψ g⁻¹ := by
  ext x
  induction x using groupExtension.ind with
  | h a h₀ => rfl

theorem groupExtension.rightMul_rightMul {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G)
    (g₁ g₂ : G) (x : GroupExtension A P ψ) :
    groupExtension.rightMul A P ψ g₂ (groupExtension.rightMul A P ψ g₁ x) =
      groupExtension.rightMul A P ψ (g₁ * g₂) x := by
  induction x using groupExtension.ind with
  | h a h₀ => simp [mul_assoc]

theorem groupExtension.rightMul_seedHom {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G) (g : G) (a : A) :
    groupExtension.rightMul A P ψ g (groupExtension.seedHom A P ψ a) =
      groupExtension.mk A P ψ (a, g) := by
  simp

/-- Characterization of `RelMap` in `GroupExtension A P ψ` as `G`-translates of seed tuples. -/
theorem relMap_groupExtension_iff_rightMul {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G)
    {k : ℕ} (r : L.Relations k) (t : Fin k → GroupExtension A P ψ) :
    Structure.RelMap r t ↔
      ∃ (g : G) (a : Fin k → A),
        Structure.RelMap r a ∧
          ∀ j : Fin k,
            t j = groupExtension.rightMul A P ψ g (groupExtension.seedHom A P ψ (a j)) := by
  simp only [groupExtension.rightMul_seedHom]
  exact relMap_groupExtension_iff A P ψ r t

/-- On `x ∈ (P i).dom`, right multiplication by `ψ (FreeGroup.of i)` extends `P i` on the
embedded seed `seedHom`. -/
theorem rightMul_seedHom_of_mem_dom {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G)
    {i : ι} {x : A} (hx : x ∈ (P i).dom) :
    groupExtension.rightMul A P ψ (ψ (FreeGroup.of i)) (groupExtension.seedHom A P ψ x) =
      groupExtension.seedHom A P ψ ((P i).toEquiv ⟨x, hx⟩) := by
  simp only [groupExtension.seedHom_apply, groupExtension.rightMul_mk, one_mul]
  simpa using groupExtension.mk_step A P ψ hx 1

/-- On `y ∈ (P i).cod`, right multiplication by `(ψ (FreeGroup.of i))⁻¹` extends `(P i).symm` on
the embedded seed `seedHom`. -/
theorem rightMul_inv_seedHom_of_mem_cod {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G : Type w''} [Group G] (ψ : FreeGroup ι →* G)
    {i : ι} {y : A} (hy : y ∈ (P i).cod) :
    groupExtension.rightMul A P ψ (ψ (FreeGroup.of i))⁻¹ (groupExtension.seedHom A P ψ y) =
      groupExtension.seedHom A P ψ ((P i).toEquiv.symm ⟨y, hy⟩) := by
  have hx : ((P i).toEquiv.symm ⟨y, hy⟩ : A) ∈ (P i).dom := ((P i).toEquiv.symm ⟨y, hy⟩).2
  have hdom := rightMul_seedHom_of_mem_dom A P ψ hx
  simp only [Subtype.coe_eta, Equiv.apply_symm_apply] at hdom
  rw [← hdom, groupExtension.rightMul_rightMul, mul_inv_cancel,
    groupExtension.rightMul_one, Equiv.refl_apply]

end GroupExtension

section GroupExtensionMap

/-- Compatible group homomorphisms `φ : G₁ →* G₂` preserve `groupExtensionSetoid`. -/
theorem groupExtension.map_sound {L : Language.{u, v}}
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ψ₁ : FreeGroup ι →* G₁} {ψ₂ : FreeGroup ι →* G₂}
    (φ : G₁ →* G₂) (hφ : φ.comp ψ₁ = ψ₂)
    (p q : A × G₁) (h : groupExtensionSetoid A P ψ₁ p q) :
    groupExtensionSetoid A P ψ₂ (p.1, φ p.2) (q.1, φ q.2) := by
  induction h with
  | rel _ _ hstep =>
    cases hstep with
    | step i x hx g =>
      have hi : φ (ψ₁ (FreeGroup.of i)) = ψ₂ (FreeGroup.of i) :=
        DFunLike.congr_fun hφ (FreeGroup.of i)
      change Relation.EqvGen (GroupExtensionStep A P ψ₂) _ _
      rw [map_mul, hi]
      exact Relation.EqvGen.rel _ _ (GroupExtensionStep.step i x hx (φ g))
  | refl _ =>
    change Relation.EqvGen (GroupExtensionStep A P ψ₂) _ _
    exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
    change Relation.EqvGen (GroupExtensionStep A P ψ₂) _ _
    exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ =>
    change Relation.EqvGen (GroupExtensionStep A P ψ₂) _ _
    exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Functorial `L`-homomorphism `GroupExtension A P ψ₁ →[L] GroupExtension A P ψ₂` induced by a
compatible group homomorphism `φ : G₁ →* G₂` satisfying `φ ∘ ψ₁ = ψ₂`. -/
def groupExtension.map {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ψ₁ : FreeGroup ι →* G₁} {ψ₂ : FreeGroup ι →* G₂}
    (φ : G₁ →* G₂) (hφ : φ.comp ψ₁ = ψ₂) :
    GroupExtension A P ψ₁ →[L] GroupExtension A P ψ₂ where
  toFun := Quotient.map (fun p ↦ (p.1, φ p.2))
    fun _ _ h ↦ groupExtension.map_sound A P φ hφ _ _ h
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} r t h := by
    obtain ⟨g, a, ha, ht⟩ := (relMap_groupExtension_iff A P ψ₁ r t).1 h
    refine (relMap_groupExtension_iff A P ψ₂ r _).2 ⟨φ g, a, ha, fun j ↦ ?_⟩
    change Quotient.map (fun p ↦ (p.1, φ p.2)) _ (t j) = _
    rw [ht j]
    rfl

@[simp]
theorem groupExtension.map_mk {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ψ₁ : FreeGroup ι →* G₁} {ψ₂ : FreeGroup ι →* G₂}
    (φ : G₁ →* G₂) (hφ : φ.comp ψ₁ = ψ₂) (a : A) (g : G₁) :
    groupExtension.map A P φ hφ (groupExtension.mk A P ψ₁ (a, g)) =
      groupExtension.mk A P ψ₂ (a, φ g) :=
  rfl

theorem groupExtension.map_seedHom {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ψ₁ : FreeGroup ι →* G₁} {ψ₂ : FreeGroup ι →* G₂}
    (φ : G₁ →* G₂) (hφ : φ.comp ψ₁ = ψ₂) (a : A) :
    groupExtension.map A P φ hφ (groupExtension.seedHom A P ψ₁ a) =
      groupExtension.seedHom A P ψ₂ a := by
  simp

@[simp]
theorem groupExtension.map_rightMul {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ψ₁ : FreeGroup ι →* G₁} {ψ₂ : FreeGroup ι →* G₂}
    (φ : G₁ →* G₂) (hφ : φ.comp ψ₁ = ψ₂) (g : G₁) (x : GroupExtension A P ψ₁) :
    groupExtension.map A P φ hφ (groupExtension.rightMul A P ψ₁ g x) =
      groupExtension.rightMul A P ψ₂ (φ g) (groupExtension.map A P φ hφ x) := by
  induction x using groupExtension.ind with
  | h a h₀ => simp [map_mul]

/-- Surjectivity of `groupExtension.map` when the underlying group homomorphism `φ` is surjective.
-/
theorem groupExtension.map_surjective {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ψ₁ : FreeGroup ι →* G₁} {ψ₂ : FreeGroup ι →* G₂}
    (φ : G₁ →* G₂) (hφ : φ.comp ψ₁ = ψ₂) (hsurj : Function.Surjective φ) :
    Function.Surjective (groupExtension.map A P φ hφ) := by
  intro y
  induction y using groupExtension.ind with
  | h a g₂ =>
    obtain ⟨g, hg⟩ := hsurj g₂
    exact ⟨groupExtension.mk A P ψ₁ (a, g), by simp [hg]⟩

end GroupExtensionMap

section FreeAndQuotient

/-- The free extension `GroupExtension A P (MonoidHom.id (FreeGroup ι))` of `A` along `P`. -/
abbrev FreeExtension {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) : Type (max w w') :=
  GroupExtension A P (MonoidHom.id (FreeGroup ι))

/-- The finite-quotient extension `GroupExtension A P (QuotientGroup.mk' N)` for a normal subgroup
`N ◁ FreeGroup ι`. -/
abbrev QuotientExtension {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) (N : Subgroup (FreeGroup ι)) [N.Normal] :
    Type (max w w') :=
  GroupExtension A P (QuotientGroup.mk' N)

/-- The canonical quotient homomorphism `FreeExtension A P →[L] QuotientExtension A P N`. -/
def quotientProj {L : Language.{u, v}} [L.IsRelational] (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) (N : Subgroup (FreeGroup ι)) [N.Normal] :
    FreeExtension A P →[L] QuotientExtension A P N :=
  groupExtension.map A P (QuotientGroup.mk' N) rfl

theorem quotientProj_def {L : Language.{u, v}} [L.IsRelational] (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) (N : Subgroup (FreeGroup ι)) [N.Normal] :
    quotientProj A P N = groupExtension.map A P (QuotientGroup.mk' N) rfl :=
  rfl

@[simp]
theorem quotientProj_mk {L : Language.{u, v}} [L.IsRelational] (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) (N : Subgroup (FreeGroup ι)) [N.Normal]
    (a : A) (g : FreeGroup ι) :
    quotientProj A P N (groupExtension.mk A P (MonoidHom.id (FreeGroup ι)) (a, g)) =
      groupExtension.mk A P (QuotientGroup.mk' N) (a, QuotientGroup.mk' N g) :=
  rfl

/-- The canonical quotient projection `quotientProj A P N` is surjective. -/
theorem quotientProj_surjective {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    (N : Subgroup (FreeGroup ι)) [N.Normal] :
    Function.Surjective (quotientProj A P N) :=
  groupExtension.map_surjective A P (QuotientGroup.mk' N) rfl (QuotientGroup.mk'_surjective N)

/-- The canonical seed homomorphism `A →[L] QuotientExtension A P N`. -/
def quotientSeedHom {L : Language.{u, v}} [L.IsRelational] (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) (N : Subgroup (FreeGroup ι)) [N.Normal] :
    A →[L] QuotientExtension A P N :=
  groupExtension.seedHom A P (QuotientGroup.mk' N)

theorem quotientSeedHom_def {L : Language.{u, v}} [L.IsRelational] (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) (N : Subgroup (FreeGroup ι)) [N.Normal] :
    quotientSeedHom A P N = groupExtension.seedHom A P (QuotientGroup.mk' N) :=
  rfl

@[simp]
theorem quotientSeedHom_apply {L : Language.{u, v}} [L.IsRelational] (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) (N : Subgroup (FreeGroup ι)) [N.Normal] (a : A) :
    quotientSeedHom A P N a = groupExtension.mk A P (QuotientGroup.mk' N) (a, 1) :=
  rfl

theorem quotientProj_seedHom {L : Language.{u, v}} [L.IsRelational] (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) (N : Subgroup (FreeGroup ι)) [N.Normal] (a : A) :
    quotientProj A P N (groupExtension.seedHom A P (MonoidHom.id (FreeGroup ι)) a) =
      quotientSeedHom A P N a :=
  rfl

@[simp]
theorem quotientProj_rightMul {L : Language.{u, v}} [L.IsRelational] (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) (N : Subgroup (FreeGroup ι)) [N.Normal]
    (g : FreeGroup ι) (x : FreeExtension A P) :
    quotientProj A P N (groupExtension.rightMul A P (MonoidHom.id (FreeGroup ι)) g x) =
      groupExtension.rightMul A P (QuotientGroup.mk' N) (QuotientGroup.mk' N g)
        (quotientProj A P N x) :=
  groupExtension.map_rightMul A P (QuotientGroup.mk' N) rfl g x

/-- Upgrades an injective, relation-reflecting homomorphism of relational `L`-structures to an
`L`-embedding. -/
def Embedding.ofHomOfRelational {L : Language.{u, v}} [L.IsRelational]
    {M N : Type*} [L.Structure M] [L.Structure N]
    (f : M →[L] N) (hinj : Function.Injective f)
    (hrefl : ∀ {k : ℕ} (r : L.Relations k) (t : Fin k → M),
      Structure.RelMap r (f ∘ t) → Structure.RelMap r t) : M ↪[L] N where
  toFun := f
  inj' := hinj
  map_fun' {_} fn := isEmptyElim fn
  map_rel' {_} r t := ⟨hrefl r t, f.map_rel r t⟩

@[simp]
theorem Embedding.ofHomOfRelational_apply {L : Language.{u, v}} [L.IsRelational]
    {M N : Type*} [L.Structure M] [L.Structure N]
    (f : M →[L] N) (hinj : Function.Injective f)
    (hrefl : ∀ {k : ℕ} (r : L.Relations k) (t : Fin k → M),
      Structure.RelMap r (f ∘ t) → Structure.RelMap r t) (x : M) :
    Embedding.ofHomOfRelational f hinj hrefl x = f x :=
  rfl

@[simp]
theorem Embedding.toHom_ofHomOfRelational {L : Language.{u, v}} [L.IsRelational]
    {M N : Type*} [L.Structure M] [L.Structure N]
    (f : M →[L] N) (hinj : Function.Injective f)
    (hrefl : ∀ {k : ℕ} (r : L.Relations k) (t : Fin k → M),
      Structure.RelMap r (f ∘ t) → Structure.RelMap r t) :
    (Embedding.ofHomOfRelational f hinj hrefl).toHom = f :=
  rfl

end FreeAndQuotient

/-! ### 3. Word-action characterization of the free extension -/

section WordCharacterization

private theorem partialEquiv_congr_apply {L : Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] {f g : M ≃ₚ[L] N} (h : f = g) {x : M} (hx : x ∈ f.dom) :
    (f.toEquiv ⟨x, hx⟩ : N) = (g.toEquiv ⟨x, h ▸ hx⟩ : N) := by
  subst h
  rfl

private theorem partialEquiv_symm_apply_of_eq {L : Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] {f : M ≃ₚ[L] N} {x : M} {y : N}
    (hx : x ∈ f.dom) (hy : y ∈ f.symm.dom) (hxy : (f.toEquiv ⟨x, hx⟩ : N) = y) :
    (f.symm.toEquiv ⟨y, hy⟩ : M) = x := by
  have hsub : f.toEquiv ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext hxy
  have hsym := congrArg f.toEquiv.symm hsub
  simp only [Equiv.symm_apply_apply] at hsym
  exact congrArg Subtype.val hsym.symm

private theorem freeGroup_reduce_append_split {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (w₁ w₂ : List (α × Bool)), w₁.length ≤ n →
      FreeGroup.IsReduced w₁ → FreeGroup.IsReduced w₂ →
      ∃ u v z : List (α × Bool),
        w₁ = u ++ v ∧ w₂ = FreeGroup.invRev v ++ z ∧ FreeGroup.reduce (w₁ ++ w₂) = u ++ z
  | 0, [], w₂, _, _, h₂ =>
    ⟨[], [], w₂, rfl, rfl, by simpa using h₂.reduce_eq⟩
  | 0, _ :: _, _, hlen, _, _ => by simp at hlen
  | n + 1, [], w₂, _, _, h₂ =>
    ⟨[], [], w₂, rfl, rfl, by simpa using h₂.reduce_eq⟩
  | n + 1, c :: rest, [], _, h₁, _ =>
    ⟨c :: rest, [], [], by simp, rfl, by simpa using h₁.reduce_eq⟩
  | n + 1, c :: rest, b :: z₁, hlen, h₁, h₂ => by
    let w₁ : List (α × Bool) := c :: rest
    have hne : w₁ ≠ [] := List.cons_ne_nil c rest
    obtain ⟨u₁, a, hw₁⟩ := List.eq_nil_or_concat w₁ |>.resolve_left hne
    have h₁' : FreeGroup.IsReduced (u₁ ++ [a]) := by simpa [w₁, hw₁] using h₁
    have hu₁ : FreeGroup.IsReduced u₁ := h₁'.left_of_append
    have hz₁ : FreeGroup.IsReduced z₁ := h₂.tail
    by_cases hcancel : a.1 = b.1 ∧ a.2 = !b.2
    · have hb : b = (a.1, !a.2) := by
        ext
        · exact hcancel.1.symm
        · simp [hcancel.2]
      have hred_step : FreeGroup.Red.Step ((u₁ ++ [a]) ++ (b :: z₁)) (u₁ ++ z₁) := by
        simpa [List.append_assoc, hb] using
          (FreeGroup.Red.Step.not (L₁ := u₁) (L₂ := z₁) (x := a.1) (b := a.2))
      have hlen_u₁ : u₁.length ≤ n := by
        have hl : (u₁ ++ [a]).length ≤ n + 1 := by simpa [w₁, hw₁] using hlen
        simp only [List.length_append, List.length_singleton] at hl
        omega
      obtain ⟨u, v₁, z, hu, hz, hred⟩ :=
        freeGroup_reduce_append_split n u₁ z₁ hlen_u₁ hu₁ hz₁
      refine ⟨u, v₁ ++ [a], z, ?_, ?_, ?_⟩
      · change w₁ = u ++ (v₁ ++ [a])
        rw [hw₁, List.concat_eq_append, hu, List.append_assoc]
      · simp [FreeGroup.invRev, hb, hz]
      · change FreeGroup.reduce (w₁ ++ (b :: z₁)) = u ++ z
        rw [hw₁, List.concat_eq_append, FreeGroup.reduce.Step.eq hred_step, hred]
    · have hchain : FreeGroup.IsReduced ((u₁ ++ [a]) ++ (b :: z₁)) := by
        rw [FreeGroup.IsReduced, List.isChain_append]
        refine ⟨h₁', h₂, ?_⟩
        intro x hx y hy
        simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy
        intro hfst
        by_contra hne'
        exact hcancel ⟨hfst, Bool.eq_not_iff.mpr hne'⟩
      have hred_eq : FreeGroup.reduce (w₁ ++ (b :: z₁)) = w₁ ++ (b :: z₁) := by
        rw [hw₁, List.concat_eq_append]
        exact hchain.reduce_eq
      exact ⟨w₁, [], b :: z₁, by simp [w₁], rfl, hred_eq⟩

private theorem groupExtensionSetoid_of_wordAct
    {L : Language.{u, v}} {A : Type w} [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) :
    ∀ (w : List (ι × Bool)) (x z : A) (k : FreeGroup ι)
      (hx : x ∈ (wordAct P w).dom),
      ((wordAct P w).toEquiv ⟨x, hx⟩ : A) = z →
      groupExtensionSetoid A P (MonoidHom.id (FreeGroup ι)) (x, FreeGroup.mk w * k) (z, k)
  | [], x, z, k, hx, hxz => by
    have hzx : x = z := by
      rw [← hxz, partialEquiv_congr_apply (wordAct_nil P) hx, PartialEquiv.refl_toEquiv_coe]
    subst hzx
    change Relation.EqvGen (GroupExtensionStep A P (MonoidHom.id (FreeGroup ι))) _ _
    simp only [← FreeGroup.one_eq_mk, one_mul]
    exact Relation.EqvGen.refl _
  | (i, b) :: rest, x, z, k, hx, hxz => by
    have hx_tr : x ∈ ((partialLetter P (i, b)).trans (wordAct P rest)).dom := by
      simpa [wordAct_cons] using hx
    obtain ⟨hx₁, hx₂⟩ :=
      (PartialEquiv.mem_dom_trans_iff (partialLetter P (i, b)) (wordAct P rest) x).1 hx_tr
    let y : A := ((partialLetter P (i, b)).toEquiv ⟨x, hx₁⟩ : A)
    have hyz : ((wordAct P rest).toEquiv ⟨y, hx₂⟩ : A) = z := by
      have hcongr := partialEquiv_congr_apply (wordAct_cons P (i, b) rest) hx
      have happ := PartialEquiv.trans_apply_of_mem hx_tr hx₁ hx₂
      exact (happ.symm.trans hcongr.symm).trans hxz
    have ih := groupExtensionSetoid_of_wordAct P rest y z k hx₂ hyz
    have hhead :
        groupExtensionSetoid A P (MonoidHom.id (FreeGroup ι))
          (x, FreeGroup.mk ((i, b) :: rest) * k) (y, FreeGroup.mk rest * k) := by
      have hmk : FreeGroup.mk ((i, b) :: rest) * k =
          FreeGroup.mk [(i, b)] * (FreeGroup.mk rest * k) := by
        rw [← mul_assoc, FreeGroup.mul_mk, List.singleton_append]
      rw [hmk]
      cases b with
      | true =>
        change groupExtensionSetoid A P (MonoidHom.id (FreeGroup ι))
          (x, FreeGroup.of i * (FreeGroup.mk rest * k))
          (((P i).toEquiv ⟨x, hx₁⟩ : A), FreeGroup.mk rest * k)
        exact Relation.EqvGen.rel _ _ (GroupExtensionStep.step i x hx₁ (FreeGroup.mk rest * k))
      | false =>
        have hx_cod : x ∈ (P i).cod := hx₁
        have hy_dom : y ∈ (P i).dom := ((P i).toEquiv.symm ⟨x, hx_cod⟩).2
        have hyx : ((P i).toEquiv ⟨y, hy_dom⟩ : A) = x := by
          have : y = ((P i).toEquiv.symm ⟨x, hx_cod⟩ : A) := rfl
          simp [this]
        have hstep := Relation.EqvGen.rel _ _
          (GroupExtensionStep.step (ψ := MonoidHom.id (FreeGroup ι))
            i y hy_dom ((FreeGroup.of i)⁻¹ * (FreeGroup.mk rest * k)))
        have hinv : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
          simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
        have hmul : FreeGroup.of i * ((FreeGroup.of i)⁻¹ * (FreeGroup.mk rest * k)) =
            FreeGroup.mk rest * k := by group
        simp only [MonoidHom.id_apply] at hstep
        rw [hmul, hyx] at hstep
        rw [hinv]
        exact Relation.EqvGen.symm _ _ hstep
    exact Relation.EqvGen.trans _ _ _ hhead ih

/-- Characterization of `groupExtensionSetoid A P (MonoidHom.id (FreeGroup ι))`:
`(x, g)` and `(y, h)` are equivalent iff `x` lies in the domain of `wordAct P (g * h⁻¹).toWord`
and maps to `y`. -/
theorem groupExtensionSetoid_id_iff {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) [DecidableEq ι] (p q : A × FreeGroup ι) :
    groupExtensionSetoid A P (MonoidHom.id (FreeGroup ι)) p q ↔
      ∃ hdom : p.1 ∈ (wordAct P (p.2 * q.2⁻¹).toWord).dom,
        ((wordAct P (p.2 * q.2⁻¹).toWord).toEquiv ⟨p.1, hdom⟩ : A) = q.1 := by
  let R : (A × FreeGroup ι) → (A × FreeGroup ι) → Prop := fun a b ↦
    ∃ hdom : a.1 ∈ (wordAct P (a.2 * b.2⁻¹).toWord).dom,
      ((wordAct P (a.2 * b.2⁻¹).toWord).toEquiv ⟨a.1, hdom⟩ : A) = b.1
  change Relation.EqvGen (GroupExtensionStep A P (MonoidHom.id (FreeGroup ι))) p q ↔ R p q
  constructor
  · intro hpq
    have heqv : Equivalence R := by
      refine ⟨?_, ?_, ?_⟩
      · intro a
        have h1 : (a.2 * a.2⁻¹).toWord = [] := by simp
        have heq : wordAct P (a.2 * a.2⁻¹).toWord = PartialEquiv.refl L A := by
          rw [h1, wordAct_nil]
        have hdom : a.1 ∈ (wordAct P (a.2 * a.2⁻¹).toWord).dom := by
          rw [heq, PartialEquiv.dom_refl]
          exact Substructure.mem_top _
        refine ⟨hdom, ?_⟩
        exact partialEquiv_congr_apply heq hdom
      · intro a b ⟨ha, hab⟩
        have hinv : (b.2 * a.2⁻¹).toWord = FreeGroup.invRev (a.2 * b.2⁻¹).toWord := by
          rw [show b.2 * a.2⁻¹ = (a.2 * b.2⁻¹)⁻¹ by group, FreeGroup.toWord_inv]
        have hweq : wordAct P (b.2 * a.2⁻¹).toWord = (wordAct P (a.2 * b.2⁻¹).toWord).symm := by
          rw [hinv, wordAct_invRev]
        have hb : b.1 ∈ (wordAct P (a.2 * b.2⁻¹).toWord).symm.dom := by
          change b.1 ∈ (wordAct P (a.2 * b.2⁻¹).toWord).cod
          rw [← hab]
          exact ((wordAct P (a.2 * b.2⁻¹).toWord).toEquiv ⟨a.1, ha⟩).2
        have hb' : b.1 ∈ (wordAct P (b.2 * a.2⁻¹).toWord).dom := by rwa [hweq]
        refine ⟨hb', ?_⟩
        rw [partialEquiv_congr_apply hweq hb']
        exact partialEquiv_symm_apply_of_eq ha hb hab
      · intro a b c ⟨hab, hab_eq⟩ ⟨hbc, hbc_eq⟩
        let w₁ := (a.2 * b.2⁻¹).toWord
        let w₂ := (b.2 * c.2⁻¹).toWord
        obtain ⟨u, v, z, hw₁, hw₂, hred⟩ :=
          freeGroup_reduce_append_split w₁.length w₁ w₂ le_rfl
            FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
        have hw₃ : (a.2 * c.2⁻¹).toWord = u ++ z := by
          rw [show a.2 * c.2⁻¹ = (a.2 * b.2⁻¹) * (b.2 * c.2⁻¹) by group, FreeGroup.toWord_mul]
          exact hred
        have heq₁ : wordAct P (a.2 * b.2⁻¹).toWord = (wordAct P u).trans (wordAct P v) := by
          change wordAct P w₁ = _
          rw [hw₁, wordAct_append]
        have hab' : a.1 ∈ ((wordAct P u).trans (wordAct P v)).dom := by rwa [← heq₁]
        obtain ⟨hx_u, hx_v⟩ :=
          (PartialEquiv.mem_dom_trans_iff (wordAct P u) (wordAct P v) a.1).1 hab'
        let x' : A := ((wordAct P u).toEquiv ⟨a.1, hx_u⟩ : A)
        have hxv_eq : ((wordAct P v).toEquiv ⟨x', hx_v⟩ : A) = b.1 := by
          have h1 := partialEquiv_congr_apply heq₁ hab
          have h2 := PartialEquiv.trans_apply_of_mem hab' hx_u hx_v
          exact (h2.symm.trans h1.symm).trans hab_eq
        have heq₂ : wordAct P (b.2 * c.2⁻¹).toWord =
            (wordAct P (FreeGroup.invRev v)).trans (wordAct P z) := by
          change wordAct P w₂ = _
          rw [hw₂, wordAct_append]
        have hbc' : b.1 ∈ ((wordAct P (FreeGroup.invRev v)).trans (wordAct P z)).dom := by
          rwa [← heq₂]
        obtain ⟨hy_v, hy_z⟩ :=
          (PartialEquiv.mem_dom_trans_iff (wordAct P (FreeGroup.invRev v)) (wordAct P z) b.1).1 hbc'
        have hy_vsym : b.1 ∈ (wordAct P v).symm.dom := by rwa [← wordAct_invRev]
        have hy_eq_x' : ((wordAct P (FreeGroup.invRev v)).toEquiv ⟨b.1, hy_v⟩ : A) = x' := by
          rw [partialEquiv_congr_apply (wordAct_invRev P v) hy_v]
          exact partialEquiv_symm_apply_of_eq hx_v hy_vsym hxv_eq
        have hxz_dom : x' ∈ (wordAct P z).dom := by simpa [hy_eq_x'] using hy_z
        have hxz_eq : ((wordAct P z).toEquiv ⟨x', hxz_dom⟩ : A) = c.1 := by
          have h1 := partialEquiv_congr_apply heq₂ hbc
          have h2 := PartialEquiv.trans_apply_of_mem hbc' hy_v hy_z
          have h3 : ((wordAct P z).toEquiv ⟨x', hxz_dom⟩ : A) =
              ((wordAct P z).toEquiv ⟨((wordAct P (FreeGroup.invRev v)).toEquiv ⟨b.1, hy_v⟩ : A),
                hy_z⟩ : A) :=
            congrArg (fun y : (wordAct P z).dom ↦ ((wordAct P z).toEquiv y : A))
              (Subtype.ext hy_eq_x'.symm)
          exact (h3.trans h2.symm).trans (h1.symm.trans hbc_eq)
        have heq₃ : wordAct P (a.2 * c.2⁻¹).toWord = (wordAct P u).trans (wordAct P z) := by
          rw [hw₃, wordAct_append]
        have hac_dom : a.1 ∈ (wordAct P (a.2 * c.2⁻¹).toWord).dom := by
          rw [heq₃]
          exact (PartialEquiv.mem_dom_trans_iff (wordAct P u) (wordAct P z) a.1).2 ⟨hx_u, hxz_dom⟩
        have hac_dom' : a.1 ∈ ((wordAct P u).trans (wordAct P z)).dom := by rwa [← heq₃]
        refine ⟨hac_dom, ?_⟩
        rw [partialEquiv_congr_apply heq₃ hac_dom,
          PartialEquiv.trans_apply_of_mem hac_dom' hx_u hxz_dom]
        exact hxz_eq
    have _ : IsEquiv (A × FreeGroup ι) R := heqv.isEquiv
    refine Relation.EqvGen.eqvGen_le (r' := R) ?_ p q hpq
    rintro _ _ ⟨i, x, hx, g⟩
    have hword : (FreeGroup.of i * g * g⁻¹).toWord = [(i, true)] := by simp
    have heq : wordAct P (FreeGroup.of i * g * g⁻¹).toWord = P i := by
      rw [hword, wordAct_singleton, partialLetter_true]
    have hdom : x ∈ (wordAct P (FreeGroup.of i * g * g⁻¹).toWord).dom := by rwa [heq]
    refine ⟨hdom, ?_⟩
    exact partialEquiv_congr_apply heq hdom
  · rintro ⟨hdom, heq⟩
    have hmul : p.2 = FreeGroup.mk (p.2 * q.2⁻¹).toWord * q.2 := by
      rw [FreeGroup.mk_toWord, mul_assoc, inv_mul_cancel, mul_one]
    have hstep := groupExtensionSetoid_of_wordAct P (p.2 * q.2⁻¹).toWord p.1 q.1 q.2 hdom heq
    change groupExtensionSetoid A P (MonoidHom.id (FreeGroup ι)) p q
    simpa [← hmul] using hstep

/-- Every copy `A × {g}` embeds injectively into `FreeExtension A P`. -/
theorem freeExtension_mk_inj_on_copy {L : Language.{u, v}} (A : Type w) [L.Structure A]
    {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) (g : FreeGroup ι) :
    Function.Injective (fun x : A ↦ groupExtension.mk A P (MonoidHom.id (FreeGroup ι)) (x, g)) := by
  classical
  intro x y hxy
  rw [groupExtension.mk_eq_iff, groupExtensionSetoid_id_iff] at hxy
  obtain ⟨hdom, heq⟩ := hxy
  have heqw : wordAct P (g * g⁻¹).toWord = PartialEquiv.refl L A := by
    have h1 : (g * g⁻¹).toWord = [] := by simp
    rw [h1, wordAct_nil]
  rw [partialEquiv_congr_apply heqw hdom, PartialEquiv.refl_toEquiv_coe] at heq
  exact heq

/-- The canonical seed homomorphism `A →[L] FreeExtension A P` is injective. -/
theorem freeExtension_seedHom_injective {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) :
    Function.Injective (groupExtension.seedHom A P (MonoidHom.id (FreeGroup ι))) :=
  freeExtension_mk_inj_on_copy A P 1

/-- Every copy `A × {g}` in `FreeExtension A P` reflects all `L`-relations from `FreeExtension A P`
to `A`. -/
@[simp]
theorem relMap_freeExtension_copy_iff {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    {k : ℕ} (r : L.Relations k) (t : Fin k → A) (g : FreeGroup ι) :
    Structure.RelMap r (fun j ↦ groupExtension.mk A P (MonoidHom.id (FreeGroup ι)) (t j, g)) ↔
      Structure.RelMap r t := by
  classical
  constructor
  · intro hrel
    obtain ⟨h, a, ha, ht⟩ := (relMap_groupExtension_iff A P (MonoidHom.id (FreeGroup ι)) r _).1 hrel
    have hpair : ∀ j : Fin k,
        ∃ hdom : a j ∈ (wordAct P (h * g⁻¹).toWord).dom,
          ((wordAct P (h * g⁻¹).toWord).toEquiv ⟨a j, hdom⟩ : A) = t j := by
      intro j
      exact (groupExtensionSetoid_id_iff A P (a j, h) (t j, g)).1
        ((groupExtension.mk_eq_iff A P (MonoidHom.id (FreeGroup ι))).1 (ht j).symm)
    let φ : A ≃ₚ[L] A := wordAct P (h * g⁻¹).toWord
    let a' : Fin k → φ.dom := fun j ↦ ⟨a j, (hpair j).1⟩
    have ha_sub : RelMap r ((Substructure.subtype φ.dom) ∘ a') := ha
    have ha' : RelMap r a' := ((Substructure.subtype φ.dom).map_rel r a').1 ha_sub
    have hφt : φ.toEmbedding ∘ a' = t := by
      ext j
      exact (hpair j).2
    rw [← hφt]
    exact (φ.toEmbedding.map_rel r a').2 ha'
  · intro ht
    exact (relMap_groupExtension_iff A P (MonoidHom.id (FreeGroup ι)) r _).2
      ⟨g, t, ht, fun _ ↦ rfl⟩

/-- The canonical full induced `L`-embedding `A ↪[L] FreeExtension A P`. -/
def freeExtension.seedEmb {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) :
    A ↪[L] FreeExtension A P :=
  Embedding.ofHomOfRelational
    (groupExtension.seedHom A P (MonoidHom.id (FreeGroup ι)))
    (freeExtension_seedHom_injective A P)
    (fun r t ht ↦ (relMap_freeExtension_copy_iff A P r t 1).1 ht)

@[simp]
theorem freeExtension.seedEmb_apply {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) (a : A) :
    freeExtension.seedEmb A P a =
      groupExtension.mk A P (MonoidHom.id (FreeGroup ι)) (a, 1) :=
  rfl

@[simp]
theorem freeExtension.seedEmb_toHom {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A)) :
    (freeExtension.seedEmb A P).toHom =
      groupExtension.seedHom A P (MonoidHom.id (FreeGroup ι)) :=
  rfl

end WordCharacterization

/-! ### 4. Relational weight and weak substructures -/

section RelWeight

variable (L : Language.{u, v}) {U : Type*} [L.Structure U]

/-- Predicate asserting that an element `x : U` occurs in no satisfied relation tuple of `L`. -/
def IsIsolated (x : U) : Prop :=
  ∀ {k : ℕ} (r : L.Relations k) (t : Fin k → U), Structure.RelMap r t → ∀ j : Fin k, t j ≠ x

theorem isIsolated_def (x : U) :
    IsIsolated L x ↔
      ∀ {k : ℕ} (r : L.Relations k) (t : Fin k → U),
        Structure.RelMap r t → ∀ j : Fin k, t j ≠ x :=
  Iff.rfl

theorem not_isIsolated_iff (x : U) :
    ¬ IsIsolated L x ↔
      ∃ (k : ℕ) (r : L.Relations k) (t : Fin k → U) (j : Fin k),
        Structure.RelMap r t ∧ t j = x := by
  simp [IsIsolated]

variable (U)

/-- The relational weight of a finite relational `L`-structure `U`: the number of isolated
elements of `U` (occurring in no satisfied relation tuple) plus the total number of satisfied
relation tuples `((k, r), t)` with `RelMap r t`. -/
noncomputable def relWeight : ℕ :=
  Nat.card {x : U // IsIsolated L x} +
    Nat.card {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2}

theorem relWeight_def :
    relWeight L U =
      Nat.card {x : U // IsIsolated L x} +
        Nat.card {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2} :=
  rfl

@[simp]
theorem relWeight_eq_zero_of_isEmpty [IsEmpty U] [IsEmpty (L.Relations 0)] :
    relWeight L U = 0 := by
  rw [relWeight_def]
  have h1 : IsEmpty {x : U // IsIsolated L x} := inferInstance
  have h2 :
      IsEmpty {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2} := by
    refine ⟨fun ⟨⟨⟨k, r⟩, t⟩, _⟩ ↦ ?_⟩
    cases k with
    | zero => exact isEmptyElim r
    | succ m => exact isEmptyElim (t 0)
  simp [Nat.card_of_isEmpty]

@[simp]
theorem relWeight_of_isAlgebraic [L.IsAlgebraic] :
    relWeight L U = Nat.card U := by
  rw [relWeight_def]
  have hiso : ∀ x : U, IsIsolated L x := fun x {k} r ↦ isEmptyElim r
  have h1 : Nat.card {x : U // IsIsolated L x} = Nat.card U :=
    Nat.card_congr (Equiv.subtypeUnivEquiv hiso)
  have h2 :
      IsEmpty {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2} :=
    ⟨fun ⟨⟨⟨_, r⟩, _⟩, _⟩ ↦ isEmptyElim r⟩
  simp [h1, Nat.card_of_isEmpty]

/-- Any nonempty finite relational structure has strictly positive relational weight. -/
theorem relWeight_pos [Finite (Σ k, L.Relations k)] [Finite U] [Nonempty U] :
    0 < relWeight L U := by
  classical
  rw [relWeight_def]
  obtain ⟨u₀⟩ := ‹Nonempty U›
  by_cases hu : IsIsolated L u₀
  · have _ : Nonempty {x : U // IsIsolated L x} := ⟨⟨u₀, hu⟩⟩
    exact Nat.add_pos_left Nat.card_pos _
  · obtain ⟨k, r, t, _, hrel, _⟩ := (not_isIsolated_iff L u₀).1 hu
    have _ : Nonempty
        {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2} :=
      ⟨⟨⟨⟨k, r⟩, t⟩, hrel⟩⟩
    exact Nat.add_pos_right _ Nat.card_pos

/-- Relational weight is invariant under `L`-isomorphism. -/
theorem relWeight_congr {V : Type*} [L.Structure V] (e : U ≃[L] V) :
    relWeight L U = relWeight L V := by
  rw [relWeight_def, relWeight_def]
  have hiso : ∀ x : U, IsIsolated L x ↔ IsIsolated L (e x) := by
    intro x
    constructor
    · intro hx k r t ht j hj
      have ht' : Structure.RelMap r (e.symm ∘ t) := by
        have : e ∘ (e.symm ∘ t) = t := by ext i; simp
        exact (e.map_rel r (e.symm ∘ t)).1 (this.symm ▸ ht)
      exact hx r (e.symm ∘ t) ht' j (by simp [hj])
    · intro hx k r t ht j hj
      have ht' : Structure.RelMap r (e ∘ t) := (e.map_rel r t).2 ht
      exact hx r (e ∘ t) ht' j (by simp [hj])
  have e₁ : {x : U // IsIsolated L x} ≃ {y : V // IsIsolated L y} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, (hiso x).1 hx⟩
      invFun := fun ⟨y, hy⟩ ↦
        ⟨e.symm y, (hiso (e.symm y)).2 (by rw [e.apply_symm_apply]; exact hy)⟩
      left_inv := fun ⟨x, _⟩ ↦ by simp
      right_inv := fun ⟨y, _⟩ ↦ by simp }
  have e₂ :
      {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2} ≃
      {q : Σ (kr : Σ k, L.Relations k), Fin kr.1 → V // Structure.RelMap q.1.2 q.2} :=
    { toFun := fun ⟨⟨kr, t⟩, ht⟩ ↦ ⟨⟨kr, e ∘ t⟩, (e.map_rel kr.2 t).2 ht⟩
      invFun := fun ⟨⟨kr, t⟩, ht⟩ ↦
        ⟨⟨kr, e.symm ∘ t⟩, (e.map_rel kr.2 (e.symm ∘ t)).1 (by
          have : e ∘ (e.symm ∘ t) = t := by ext i; simp
          simpa [this] using ht)⟩
      left_inv := fun ⟨⟨kr, t⟩, _⟩ ↦ by
        refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_)))
        simp
      right_inv := fun ⟨⟨kr, t⟩, _⟩ ↦ by
        refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_)))
        simp }
  rw [Nat.card_congr e₁, Nat.card_congr e₂]

/-- For a finite relational structure in a signature with at most two binary relation symbols and no
relations of other arities, `relWeight L U ≤ 2 * (Nat.card U) ^ 2`. -/
theorem relWeight_le_two_mul_sq [Finite (Σ k, L.Relations k)] [Finite U]
    (h_ne : ∀ k ≠ 2, IsEmpty (L.Relations k)) (h_card : Nat.card (L.Relations 2) ≤ 2) :
    relWeight L U ≤ 2 * (Nat.card U) ^ 2 := by
  classical
  rw [relWeight_def]
  let r : ℕ := Nat.card {x : U // IsIsolated L x}
  let a : ℕ := Nat.card {x : U // ¬ IsIsolated L x}
  have hsum : r + a = Nat.card U := by
    rw [← Nat.card_sum]
    refine Nat.card_congr ?_
    exact
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun x ↦ if hx : IsIsolated L x then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
        left_inv := by rintro (⟨x, hx⟩ | ⟨x, hx⟩) <;> simp [hx]
        right_inv := fun x ↦ by by_cases hx : IsIsolated L x <;> simp [hx] }
  let injTuple :
      {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2} →
        L.Relations 2 × ({x : U // ¬ IsIsolated L x} × {x : U // ¬ IsIsolated L x}) :=
    fun ⟨⟨⟨k, rel⟩, t⟩, ht⟩ ↦
      if hk : k = 2 then
        let rel₂ : L.Relations 2 := hk ▸ rel
        let t₂ : Fin 2 → U := hk ▸ t
        have ht₂ : Structure.RelMap rel₂ t₂ := by subst hk; exact ht
        have h0 : ¬ IsIsolated L (t₂ 0) :=
          (not_isIsolated_iff L (t₂ 0)).2 ⟨2, rel₂, t₂, 0, ht₂, rfl⟩
        have h1 : ¬ IsIsolated L (t₂ 1) :=
          (not_isIsolated_iff L (t₂ 1)).2 ⟨2, rel₂, t₂, 1, ht₂, rfl⟩
        (rel₂, ⟨⟨t₂ 0, h0⟩, ⟨t₂ 1, h1⟩⟩)
      else
        (h_ne k hk).elim rel
  have hinj : Function.Injective injTuple := by
    rintro ⟨⟨⟨k₁, rel₁⟩, t₁⟩, ht₁⟩ ⟨⟨⟨k₂, rel₂⟩, t₂⟩, ht₂⟩ h
    rcases eq_or_ne k₁ 2 with rfl | hk₁
    · rcases eq_or_ne k₂ 2 with rfl | hk₂
      · simp only [injTuple, ↓reduceDIte, Prod.mk.injEq, Subtype.mk.injEq] at h
        obtain ⟨hrel, h0, h1⟩ := h
        subst hrel
        have ht_eq : t₁ = t₂ := funext fun j ↦ match j with
          | ⟨0, _⟩ => h0
          | ⟨1, _⟩ => h1
        subst ht_eq
        rfl
      · exact False.elim ((h_ne k₂ hk₂).elim rel₂)
    · exact False.elim ((h_ne k₁ hk₁).elim rel₁)
  have _ : Finite (L.Relations 2) :=
    Finite.of_injective (fun rel ↦ ⟨2, rel⟩ : L.Relations 2 → Σ k, L.Relations k)
      (fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.1 h).2)
  have htuples :
      Nat.card {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2} ≤
        2 * a ^ 2 := by
    have hle := Nat.card_le_card_of_injective injTuple hinj
    simp only [Nat.card_prod] at hle
    change Nat.card
      {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2} ≤
        Nat.card (L.Relations 2) * (a * a) at hle
    calc
      Nat.card {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2}
          ≤ Nat.card (L.Relations 2) * (a * a) := hle
      _ ≤ 2 * (a * a) := Nat.mul_le_mul_right _ h_card
      _ = 2 * a ^ 2 := by ring
  have hr_le : r ≤ r ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) r
  change r +
      Nat.card {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2} ≤
        2 * (Nat.card U) ^ 2
  calc
    r + Nat.card {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2}
        ≤ r + 2 * a ^ 2 := Nat.add_le_add_left htuples r
    _ ≤ r ^ 2 + 2 * a ^ 2 := Nat.add_le_add_right hr_le (2 * a ^ 2)
    _ ≤ (r ^ 2 + (r ^ 2 + 4 * r * a)) + 2 * a ^ 2 :=
      Nat.add_le_add_right (Nat.le_add_right _ _) (2 * a ^ 2)
    _ = 2 * (r + a) ^ 2 := by ring
    _ = 2 * (Nat.card U) ^ 2 := by rw [hsum]

/-- Uniform quadratic-plus-four bound `relWeight L U ≤ 2 * (Nat.card U) ^ 2 + 4` for finite
structures over at most two binary relations (guaranteeing a strictly positive bound even when `U`
is empty). -/
theorem relWeight_le_two_mul_sq_add_four [Finite (Σ k, L.Relations k)] [Finite U]
    (h_ne : ∀ k ≠ 2, IsEmpty (L.Relations k)) (h_card : Nat.card (L.Relations 2) ≤ 2) :
    relWeight L U ≤ 2 * (Nat.card U) ^ 2 + 4 :=
  (relWeight_le_two_mul_sq L U h_ne h_card).trans (Nat.le_add_right _ 4)

end RelWeight

section WeakSubstructure

/-- A weak substructure of a relational `L`-structure `B` consists of a subset `carrier ⊆ B`
equipped with an `L`-structure whose satisfied relation tuples are all satisfied in `B`. -/
structure WeakSubstructure (L : Language.{u, v}) (B : Type*) [L.IsRelational] [L.Structure B] where
  /-- The underlying subset of `B`. -/
  carrier : Set B
  /-- The weak `L`-structure on `carrier`. -/
  str : L.Structure carrier
  /-- Every satisfied relation tuple in `carrier` maps to a satisfied tuple in `B`. -/
  map_rel : ∀ {k : ℕ} (r : L.Relations k) (t : Fin k → carrier),
    @Structure.RelMap L carrier str k r t → Structure.RelMap r (Subtype.val ∘ t)

namespace WeakSubstructure

variable {L : Language.{u, v}} {B : Type*} [L.IsRelational] [L.Structure B]

/-- Coercion from a weak substructure `U` to its carrier subtype `{b : B // b ∈ U.carrier}`. -/
instance instCoeSort : CoeSort (L.WeakSubstructure B) (Type _) :=
  ⟨fun U ↦ U.carrier⟩

/-- The `L`-structure carried by a weak substructure `U`. -/
instance instStructure (U : L.WeakSubstructure B) : L.Structure U :=
  U.str

/-- Extensionality for `WeakSubstructure`: two weak substructures with the same carrier and
equivalent relation interpretations are equal. -/
@[ext (iff := false)]
theorem ext {U V : L.WeakSubstructure B} (hc : U.carrier = V.carrier)
    (hrel : ∀ {k : ℕ} (r : L.Relations k) (t : Fin k → U.carrier),
      @Structure.RelMap L U.carrier U.str k r t ↔
        @Structure.RelMap L V.carrier V.str k r (fun j ↦ ⟨(t j).1, hc ▸ (t j).2⟩)) :
    U = V := by
  rcases U with ⟨cU, sU, mU⟩
  rcases V with ⟨cV, sV, mV⟩
  dsimp only at hc hrel
  subst hc
  congr 1
  ext
  · case funMap n f _ => exact isEmptyElim f
  · case RelMap k r t =>
    have h := hrel r t
    have heq : (fun j : Fin k ↦ (⟨(t j).1, (t j).2⟩ : cU)) = t := funext fun j ↦ Subtype.eta _ _
    simpa [heq] using propext h

/-- The canonical inclusion homomorphism `U →[L] B` from a weak substructure `U` to `B`. -/
def subtypeHom (U : L.WeakSubstructure B) : U →[L] B where
  toFun := Subtype.val
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} r t ht := U.map_rel r t ht

@[simp]
theorem subtypeHom_apply (U : L.WeakSubstructure B) (u : U) :
    U.subtypeHom u = u.1 :=
  rfl

/-- The canonical inclusion homomorphism `U.subtypeHom` is injective. -/
theorem subtypeHom_injective (U : L.WeakSubstructure B) :
    Function.Injective U.subtypeHom :=
  Subtype.coe_injective

variable (L) in
/-- The full induced weak substructure of `B` supported on a subset `S : Set B`. -/
def ofSubset (S : Set B) : L.WeakSubstructure B where
  carrier := S
  str :=
    { funMap := fun {_} ↦ isEmptyElim
      RelMap := fun {_} r t ↦ Structure.RelMap r (Subtype.val ∘ t) }
  map_rel := fun _ _ h ↦ h

theorem ofSubset_carrier (S : Set B) : (ofSubset L S).carrier = S :=
  rfl

@[simp]
theorem relMap_ofSubset {S : Set B} {k : ℕ} (r : L.Relations k) (t : Fin k → ofSubset L S) :
    Structure.RelMap r t ↔ Structure.RelMap r (Subtype.val ∘ t) :=
  Iff.rfl

variable (L) in
/-- The canonical full induced `L`-embedding `(ofSubset L S) ↪[L] B`. -/
def ofSubsetEmbedding (S : Set B) : ofSubset L S ↪[L] B where
  toFun := Subtype.val
  inj' := Subtype.coe_injective
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} _ _ := Iff.rfl

@[simp]
theorem ofSubsetEmbedding_apply {S : Set B} (u : ofSubset L S) :
    ofSubsetEmbedding L S u = u.1 :=
  rfl

@[simp]
theorem toHom_ofSubsetEmbedding (S : Set B) :
    (ofSubsetEmbedding L S).toHom = subtypeHom (ofSubset L S) :=
  rfl

/-- Any homomorphism `φ : ofSubset L S →[L] T` that is a right inverse to a homomorphism
`π : T →[L] B` upgrades to an induced `L`-embedding `ofSubset L S ↪[L] T`. -/
def embeddingOfOfSubsetSection {T : Type*} [L.Structure T]
    (π : T →[L] B) {S : Set B} (φ : ofSubset L S →[L] T)
    (hsec : ∀ u : ofSubset L S, π (φ u) = u.1) :
    ofSubset L S ↪[L] T :=
  Embedding.ofHomOfRelational φ
    (fun u₁ u₂ h ↦ Subtype.ext (by rw [← hsec u₁, ← hsec u₂, h]))
    (fun r t ht ↦ by
      have hπ := π.map_rel r (φ ∘ t) ht
      have heq : π ∘ φ ∘ t = Subtype.val ∘ t := by ext j; exact hsec (t j)
      rw [heq] at hπ
      exact (relMap_ofSubset r t).2 hπ)

@[simp]
theorem embeddingOfOfSubsetSection_apply {T : Type*} [L.Structure T]
    (π : T →[L] B) {S : Set B} (φ : ofSubset L S →[L] T)
    (hsec : ∀ u : ofSubset L S, π (φ u) = u.1) (u : ofSubset L S) :
    embeddingOfOfSubsetSection π φ hsec u = φ u :=
  rfl

@[simp]
theorem toHom_embeddingOfOfSubsetSection {T : Type*} [L.Structure T]
    (π : T →[L] B) {S : Set B} (φ : ofSubset L S →[L] T)
    (hsec : ∀ u : ofSubset L S, π (φ u) = u.1) :
    (embeddingOfOfSubsetSection π φ hsec).toHom = φ :=
  rfl

end WeakSubstructure

end WeakSubstructure

end FirstOrder.Language
