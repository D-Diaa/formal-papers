/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Saturation.ElementaryChain

import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation
import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Substructure
import TauCeti.ModelTheory.Substructures

/-!
# Tarski–Vaught Criteria, Directed Elementary Chains, and Robinson–Tarski Amalgamation

This module develops foundational results on elementary substructures, directed elementary chains,
and Robinson–Tarski elementary amalgamation over an arbitrary single-sorted first-order language
`L : FirstOrder.Language.{u, v}`, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.ModelTheory.Substructures.SatisfiesTarskiVaught`: the Tarski–Vaught witness condition
  for a substructure `S : L.Substructure M`.
* `PaperLib.ModelTheory.Substructures.tarskiVaughtSubstructure`: bundles a substructure satisfying
  `SatisfiesTarskiVaught` as an `L.ElementarySubstructure M`.
* `PaperLib.ModelTheory.Substructures.directedElementaryChainLift`: universal elementary colimit
  factorization out of `FirstOrder.Language.DirectLimit.ofElementary`.
* `PaperLib.ModelTheory.Substructures.elementarySubstructureSup`,
  `PaperLib.ModelTheory.Substructures.elementarySubstructureSupInclusion`: directed union (`iSup`)
  of a nonempty directed family of elementary substructures and its elementary stage inclusions.

## Main results

* `PaperLib.ModelTheory.Substructures.tarskiVaught_elementarySubstructure_iff`,
  `PaperLib.ModelTheory.Substructures.tarskiVaught_elementarySubstructure_formula_iff`,
  `PaperLib.ModelTheory.Substructures.tarskiVaught_elementaryEmbedding_iff`,
  `PaperLib.ModelTheory.Substructures.tarskiVaught_elementaryEmbedding_formula_iff`,
  `PaperLib.ModelTheory.Substructures.tarskiVaught_elementaryEmbedding_exists_iff`:
  bounded-formula and formula forms of the Tarski–Vaught criterion for substructures and embeddings.
* `PaperLib.ModelTheory.Substructures.directedElementaryChainLift_of`,
  `PaperLib.ModelTheory.Substructures.directedElementaryChainLift_comp_of`,
  `PaperLib.ModelTheory.Substructures.directedElementaryChainLift_unique`: evaluation,
  commutativity, and uniqueness for `directedElementaryChainLift`.
* `PaperLib.ModelTheory.Substructures.isElementary_iSup_of_directed`,
  `PaperLib.ModelTheory.Substructures.le_elementarySubstructureSup`,
  `PaperLib.ModelTheory.Substructures.elementarySubstructureSup_le`: elementarity and lattice
  bounds for directed unions of elementary substructures.
* `PaperLib.ModelTheory.Substructures.elementaryAmalgamation`,
  `PaperLib.ModelTheory.Substructures.elementaryAmalgamation_substructure`,
  `PaperLib.ModelTheory.Substructures.elementaryAmalgamation_elementarySubstructures`:
  Robinson–Tarski elementary amalgamation in embedding, substructure, and isomorphic-substructure
  forms.
* `PaperLib.ModelTheory.Substructures.exists_substructure_not_elementary_of_failed_tarskiVaught`:
  sharpness counterexample showing a nontrivial substructure failing `SatisfiesTarskiVaught` is not
  elementary.

## References

* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990, §§3.1–3.2.
* W. Hodges, *Model Theory*, Cambridge University Press, 1993, §§2.5, 6.4,
  ISBN 978-0-521-30442-9, doi:10.1017/CBO9780511551574.
* D. Marker, *Model Theory: An Introduction*, Springer, 2002, §§2.3, 3.1.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Cambridge University
  Press, §2.3, doi:10.1017/CBO9781139015417.

## Tags

model theory, Tarski-Vaught test, elementary substructure, elementary chain, amalgamation
-/

public section

namespace PaperLib.ModelTheory.Substructures

open _root_.FirstOrder _root_.FirstOrder.Language

universe u v w w₀ w₁ w₂

/-! ## 1. Tarski–Vaught Criteria -/

section TarskiVaught

variable {L : Language.{u, v}} {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]

private lemma exists_boundedFormula_snoc_of_elementaryEmbedding
    {A : Type w₀} {B : Type w₁} [L.Structure A] [L.Structure B]
    (e : A ↪ₑ[L] B) (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → A) (a : B)
    (ha : φ.Realize default (Fin.snoc (e ∘ x) a : _ → B)) :
    ∃ b : A, φ.Realize default (Fin.snoc (e ∘ x) (e b) : _ → B) := by
  have hB : φ.ex.Realize default (e ∘ x) := BoundedFormula.realize_ex.mpr ⟨a, ha⟩
  have hmap := e.map_boundedFormula φ.ex default x
  rw [Unique.eq_default (e ∘ default)] at hmap
  obtain ⟨b, hb⟩ := BoundedFormula.realize_ex.mp (hmap.mp hB)
  refine ⟨b, ?_⟩
  have hmap' := e.map_boundedFormula φ default (Fin.snoc x b)
  rw [Unique.eq_default (e ∘ default), Fin.comp_snoc] at hmap'
  exact hmap'.mpr hb

private lemma exists_formula_snoc_iff_boundedFormula
    {A : Type w₀} {B : Type w₁} [L.Structure B] (g : A → B) :
    (∀ (n : ℕ) (φ : L.Formula (Fin (n + 1))) (x : Fin n → A) (a : B),
      φ.Realize (Fin.snoc (g ∘ x) a) →
        ∃ b : A, φ.Realize (Fin.snoc (g ∘ x) (g b))) ↔
      ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → A) (a : B),
        φ.Realize default (Fin.snoc (g ∘ x) a : _ → B) →
          ∃ b : A, φ.Realize default (Fin.snoc (g ∘ x) (g b) : _ → B) := by
  refine ⟨fun h n φ x a ha ↦ ?_, fun h n φ x a ha ↦ ?_⟩
  · let ψ : L.Formula (Fin (n + 1)) := Formula.relabel (Sum.elim Empty.elim id) φ.toFormula
    have hψ : ∀ y : Fin (n + 1) → B, ψ.Realize y ↔ φ.Realize default y := by
      intro y
      rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
      exact Eq.to_iff (congrArg₂ φ.Realize (funext fun e ↦ e.elim) rfl)
    obtain ⟨b, hb⟩ := h n ψ x a ((hψ _).mpr ha)
    exact ⟨b, (hψ _).mp hb⟩
  · let φ' : L.BoundedFormula Empty (n + 1) :=
      BoundedFormula.relabel (Sum.inr : Fin (n + 1) → Empty ⊕ Fin (n + 1)) φ
    have ha' : φ'.Realize default (Fin.snoc (g ∘ x) a) :=
      (φ.realize_relabel_sumInr (v := default)).mpr ha
    obtain ⟨b, hb⟩ := h n φ' x a ha'
    exact ⟨b, (φ.realize_relabel_sumInr (v := default)).mp hb⟩

/-- The Tarski–Vaught witness condition for a substructure `S : L.Substructure M`: every
existential witness in `M` for a bounded formula with parameters in `S` can be replaced by a
witness in `S`. -/
@[expose] def SatisfiesTarskiVaught (S : L.Substructure M) : Prop :=
  ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → S) (a : M),
    φ.Realize default (Fin.snoc ((↑) ∘ x) a : _ → M) →
      ∃ b : S, φ.Realize default (Fin.snoc ((↑) ∘ x) (b : M) : _ → M)

/-- Characterization of `SatisfiesTarskiVaught` via bounded-formula witness reflection. -/
theorem satisfiesTarskiVaught_iff {S : L.Substructure M} :
    SatisfiesTarskiVaught S ↔
      ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → S) (a : M),
        φ.Realize default (Fin.snoc ((↑) ∘ x) a : _ → M) →
          ∃ b : S, φ.Realize default (Fin.snoc ((↑) ∘ x) (b : M) : _ → M) :=
  Iff.rfl

/-- **Tarski–Vaught Test for Substructures (Bounded-Formula Form)**: a substructure
`S : L.Substructure M` is elementary if and only if it satisfies `SatisfiesTarskiVaught S`. -/
theorem tarskiVaught_elementarySubstructure_iff (S : L.Substructure M) :
    S.IsElementary ↔ SatisfiesTarskiVaught S := by
  refine ⟨fun hS n φ x a ha ↦ ?_, S.isElementary_of_exists⟩
  let E : L.ElementarySubstructure M := ⟨S, hS⟩
  let xE : Fin n → E := fun i ↦ ⟨(x i).1, (x i).2⟩
  obtain ⟨b, hb⟩ := exists_boundedFormula_snoc_of_elementaryEmbedding E.subtype n φ xE a ha
  exact ⟨⟨b.1, b.2⟩, hb⟩

/-- **Tarski–Vaught Test for Substructures (Formula Form)**: a substructure
`S : L.Substructure M` is elementary if and only if every witness in `M` for an
`(n + 1)`-variable formula with `n` parameters in `S` can be chosen inside `S`. -/
theorem tarskiVaught_elementarySubstructure_formula_iff (S : L.Substructure M) :
    S.IsElementary ↔
      ∀ (n : ℕ) (φ : L.Formula (Fin (n + 1))) (x : Fin n → S) (a : M),
        φ.Realize (Fin.snoc ((↑) ∘ x) a) →
          ∃ b : S, φ.Realize (Fin.snoc ((↑) ∘ x) (b : M)) := by
  rw [tarskiVaught_elementarySubstructure_iff, satisfiesTarskiVaught_iff]
  exact (exists_formula_snoc_iff_boundedFormula (L := L) ((↑) : S → M)).symm

/-- Constructs an `L.ElementarySubstructure M` from a substructure `S : L.Substructure M`
satisfying the Tarski–Vaught criterion. -/
@[expose] def tarskiVaughtSubstructure (S : L.Substructure M) (htv : SatisfiesTarskiVaught S) :
    L.ElementarySubstructure M :=
  S.toElementarySubstructure htv

/-- The underlying substructure of `tarskiVaughtSubstructure S htv` is `S`. -/
@[simp]
theorem tarskiVaughtSubstructure_toSubstructure (S : L.Substructure M)
    (htv : SatisfiesTarskiVaught S) :
    (tarskiVaughtSubstructure S htv : L.Substructure M) = S :=
  rfl

/-- Membership in `tarskiVaughtSubstructure S htv` coincides with membership in `S`. -/
@[simp]
theorem mem_tarskiVaughtSubstructure (S : L.Substructure M) (htv : SatisfiesTarskiVaught S)
    {x : M} :
    x ∈ tarskiVaughtSubstructure S htv ↔ x ∈ S :=
  Iff.rfl

/-- The underlying set of `tarskiVaughtSubstructure S htv` is `(S : Set M)`. -/
@[simp]
theorem coe_tarskiVaughtSubstructure (S : L.Substructure M) (htv : SatisfiesTarskiVaught S) :
    (tarskiVaughtSubstructure S htv : Set M) = (S : Set M) :=
  rfl

/-- **Tarski–Vaught Test for Embeddings (Bounded-Formula Form)**: an `L`-embedding `f : M ↪[L] N`
preserves and reflects all formulas if and only if every witness in `N` for a bounded formula over
`f ∘ x` can be replaced by a witness of the form `f b` with `b : M`. -/
theorem tarskiVaught_elementaryEmbedding_iff (f : M ↪[L] N) :
    (∀ {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → M),
        φ.Realize (f ∘ x) ↔ φ.Realize x) ↔
      ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → M) (a : N),
        φ.Realize default (Fin.snoc (f ∘ x) a : _ → N) →
          ∃ b : M, φ.Realize default (Fin.snoc (f ∘ x) (f b) : _ → N) := by
  refine ⟨fun hf n φ x a ha ↦ ?_, f.isElementary_of_exists⟩
  exact exists_boundedFormula_snoc_of_elementaryEmbedding ⟨f, fun _ φ x ↦ hf φ x⟩ n φ x a ha

/-- **Tarski–Vaught Test for Embeddings (Formula Form)**: an `L`-embedding `f : M ↪[L] N` is
elementary if and only if every witness in `N` for a formula `φ : L.Formula (Fin (n + 1))` over
`f ∘ x` can be pulled back to `f b` with `b : M`. -/
theorem tarskiVaught_elementaryEmbedding_formula_iff (f : M ↪[L] N) :
    (∀ {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → M),
        φ.Realize (f ∘ x) ↔ φ.Realize x) ↔
      ∀ (n : ℕ) (φ : L.Formula (Fin (n + 1))) (x : Fin n → M) (a : N),
        φ.Realize (Fin.snoc (f ∘ x) a) →
          ∃ b : M, φ.Realize (Fin.snoc (f ∘ x) (f b)) := by
  rw [tarskiVaught_elementaryEmbedding_iff]
  exact (exists_formula_snoc_iff_boundedFormula (L := L) f).symm

/-- An `L`-embedding `f : M ↪[L] N` upgrades to an elementary embedding `M ↪ₑ[L] N` if and only
if it satisfies the Tarski–Vaught criterion. -/
theorem tarskiVaught_elementaryEmbedding_exists_iff (f : M ↪[L] N) :
    (∃ e : M ↪ₑ[L] N, e.toEmbedding = f) ↔
      ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → M) (a : N),
        φ.Realize default (Fin.snoc (f ∘ x) a : _ → N) →
          ∃ b : M, φ.Realize default (Fin.snoc (f ∘ x) (f b) : _ → N) := by
  rw [← tarskiVaught_elementaryEmbedding_iff]
  refine ⟨fun ⟨e, he⟩ n φ x ↦ ?_, fun h ↦ ⟨⟨f, fun _ φ x ↦ h φ x⟩, rfl⟩⟩
  have hcoe : (e : M → N) = f := by rw [← ElementaryEmbedding.coe_toEmbedding, he]
  rw [← hcoe]
  exact e.map_formula φ x

end TarskiVaught

/-! ## 2. Directed Elementary Chains, Colimits, and Unions -/

section DirectedElementaryChains

variable {L : Language.{u, v}}

/-- Universal colimit factorization in the category of elementary embeddings: any compatible
cocone of elementary embeddings `g : ∀ i, G i ↪ₑ[L] P` factors uniquely through an elementary
embedding out of the elementary direct limit. -/
noncomputable def directedElementaryChainLift
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h ↦ (f i j h).toEmbedding]
    {P : Type w₁} [L.Structure P]
    (g : ∀ i, G i ↪ₑ[L] P)
    (hg : ∀ i j (hij : i ≤ j) (x : G i), g j (f i j hij x) = g i x) :
    Language.DirectLimit G (fun i j h ↦ (f i j h).toEmbedding) ↪ₑ[L] P where
  toFun := Language.DirectLimit.lift L ι G (fun i j h ↦ (f i j h).toEmbedding)
    (fun i ↦ (g i).toEmbedding) hg
  map_formula' := by
    intro n φ z
    obtain ⟨i, y, rfl⟩ := Language.DirectLimit.exists_tuple_ofElementary G f z
    have hcomp :
        (Language.DirectLimit.lift L ι G (fun i j h ↦ (f i j h).toEmbedding)
            (fun i ↦ (g i).toEmbedding) hg ∘
          (Language.DirectLimit.ofElementary L ι G f i ∘ y)) = g i ∘ y := by
      funext k
      exact Language.DirectLimit.lift_of (L := L) (ι := ι) (G := G)
        (f := fun i j h ↦ (f i j h).toEmbedding) (g := fun i ↦ (g i).toEmbedding) hg (y k)
    rw [hcomp, (g i).map_formula φ y,
      (Language.DirectLimit.ofElementary L ι G f i).map_formula φ y]

/-- Evaluation of `directedElementaryChainLift` on stage images
`Language.DirectLimit.ofElementary`. -/
theorem directedElementaryChainLift_of
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h ↦ (f i j h).toEmbedding]
    {P : Type w₁} [L.Structure P]
    (g : ∀ i, G i ↪ₑ[L] P)
    (hg : ∀ i j (hij : i ≤ j) (x : G i), g j (f i j hij x) = g i x)
    (i : ι) (x : G i) :
    directedElementaryChainLift G f g hg (Language.DirectLimit.ofElementary L ι G f i x) =
      g i x :=
  Language.DirectLimit.lift_of (L := L) (ι := ι) (G := G)
    (f := fun i j h ↦ (f i j h).toEmbedding) (g := fun i ↦ (g i).toEmbedding) hg x

/-- Composition law
`(directedElementaryChainLift G f g hg).comp (Language.DirectLimit.ofElementary L ι G f i) = g i`.
-/
@[simp]
theorem directedElementaryChainLift_comp_of
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h ↦ (f i j h).toEmbedding]
    {P : Type w₁} [L.Structure P]
    (g : ∀ i, G i ↪ₑ[L] P)
    (hg : ∀ i j (hij : i ≤ j) (x : G i), g j (f i j hij x) = g i x)
    (i : ι) :
    (directedElementaryChainLift G f g hg).comp (Language.DirectLimit.ofElementary L ι G f i) =
      g i := by
  ext x
  exact directedElementaryChainLift_of G f g hg i x

/-- Uniqueness of the universal elementary colimit factorization `directedElementaryChainLift`. -/
theorem directedElementaryChainLift_unique
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h ↦ (f i j h).toEmbedding]
    {P : Type w₁} [L.Structure P]
    (g : ∀ i, G i ↪ₑ[L] P)
    (hg : ∀ i j (hij : i ≤ j) (x : G i), g j (f i j hij x) = g i x)
    {h : Language.DirectLimit G (fun i j h ↦ (f i j h).toEmbedding) ↪ₑ[L] P}
    (hh : ∀ i, h.comp (Language.DirectLimit.ofElementary L ι G f i) = g i) :
    h = directedElementaryChainLift G f g hg := by
  ext z
  obtain ⟨i, x, rfl⟩ := Language.DirectLimit.exists_of z
  rw [← Language.DirectLimit.ofElementary_apply G f i x, directedElementaryChainLift_of]
  exact DFunLike.congr_fun (hh i) x

/-- The supremum `⨆ i, (S i : L.Substructure M)` of a nonempty directed family of elementary
substructures is an elementary substructure. -/
theorem isElementary_iSup_of_directed {ι : Type*} [Nonempty ι] {M : Type w} [L.Structure M]
    (S : ι → L.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) :
    (⨆ i, (S i : L.Substructure M)).IsElementary := by
  have hdirS : Directed (· ≤ ·) (fun i ↦ (S i : L.Substructure M)) :=
    fun i j ↦ hdir i j
  rw [tarskiVaught_elementarySubstructure_iff, satisfiesTarskiVaught_iff]
  intro n φ x a ha
  obtain ⟨j, hxS⟩ := Substructure.exists_forall_mem_of_directed hdirS x
  let x' : Fin n → S j := fun k ↦ ⟨(x k : M), hxS k⟩
  have htv := (tarskiVaught_elementarySubstructure_iff (S j : L.Substructure M)).mp
    (S j).isElementary
  obtain ⟨b, hb⟩ := htv n φ x' a ha
  exact ⟨⟨(b : M), le_iSup (fun i ↦ (S i : L.Substructure M)) j b.2⟩, hb⟩

/-- Directed union (`iSup`) of a nonempty directed family of elementary substructures. -/
@[expose] def elementarySubstructureSup {ι : Type*} [Nonempty ι] {M : Type w} [L.Structure M]
    (S : ι → L.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) :
    L.ElementarySubstructure M :=
  ⟨⨆ i, (S i : L.Substructure M), isElementary_iSup_of_directed S hdir⟩

/-- The underlying substructure of `elementarySubstructureSup` is
`⨆ i, (S i : L.Substructure M)`. -/
@[simp]
theorem elementarySubstructureSup_toSubstructure {ι : Type*} [Nonempty ι] {M : Type w}
    [L.Structure M] (S : ι → L.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) :
    (elementarySubstructureSup S hdir : L.Substructure M) =
      ⨆ i, (S i : L.Substructure M) :=
  rfl

/-- Membership in `elementarySubstructureSup S hdir` is membership in some stage `S i`. -/
@[simp]
theorem mem_elementarySubstructureSup {ι : Type*} [Nonempty ι] {M : Type w} [L.Structure M]
    (S : ι → L.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) {x : M} :
    x ∈ elementarySubstructureSup S hdir ↔ ∃ i, x ∈ S i :=
  Substructure.mem_iSup_of_directed (fun i j ↦ hdir i j)

/-- Every stage `S i` is contained in `elementarySubstructureSup S hdir`. -/
theorem le_elementarySubstructureSup {ι : Type*} [Nonempty ι] {M : Type w} [L.Structure M]
    (S : ι → L.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) (i : ι) :
    S i ≤ elementarySubstructureSup S hdir :=
  le_iSup (fun j ↦ (S j : L.Substructure M)) i

/-- `elementarySubstructureSup S hdir` is the least upper bound of `S` among elementary
substructures. -/
theorem elementarySubstructureSup_le {ι : Type*} [Nonempty ι] {M : Type w} [L.Structure M]
    (S : ι → L.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S)
    {T : L.ElementarySubstructure M} (hT : ∀ i, S i ≤ T) :
    elementarySubstructureSup S hdir ≤ T :=
  show (⨆ i, (S i : L.Substructure M)) ≤ (T : L.Substructure M) from iSup_le hT

/-- Elementary inclusion embedding from a stage `S i` into `elementarySubstructureSup S hdir`. -/
@[expose] def elementarySubstructureSupInclusion {ι : Type*} [Nonempty ι] {M : Type w}
    [L.Structure M] (S : ι → L.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) (i : ι) :
    S i ↪ₑ[L] elementarySubstructureSup S hdir where
  toFun := fun x ↦ ⟨x.1, le_elementarySubstructureSup S hdir i x.2⟩
  map_formula' := by
    intro n φ x
    have h1 := (elementarySubstructureSup S hdir).subtype.map_formula φ
      (fun k ↦ ⟨(x k).1, le_elementarySubstructureSup S hdir i (x k).2⟩)
    have h2 := (S i).subtype.map_formula φ x
    exact h1.symm.trans h2

/-- Pointwise evaluation of `elementarySubstructureSupInclusion`. -/
@[simp, grind =]
theorem elementarySubstructureSupInclusion_apply {ι : Type*} [Nonempty ι] {M : Type w}
    [L.Structure M] (S : ι → L.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) (i : ι)
    (x : S i) :
    elementarySubstructureSupInclusion S hdir i x =
      ⟨x.1, le_elementarySubstructureSup S hdir i x.2⟩ :=
  rfl

/-- Ambient-structure coercion of `elementarySubstructureSupInclusion S hdir i x` equals
`(x : M)`. -/
theorem coe_elementarySubstructureSupInclusion_apply {ι : Type*} [Nonempty ι] {M : Type w}
    [L.Structure M] (S : ι → L.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) (i : ι)
    (x : S i) :
    ((elementarySubstructureSupInclusion S hdir i x : elementarySubstructureSup S hdir) : M) =
      (x : M) :=
  rfl

/-- Compatibility of `elementarySubstructureSupInclusion` with the ambient subtype embeddings
into `M`. -/
@[simp]
theorem subtype_comp_elementarySubstructureSupInclusion {ι : Type*} [Nonempty ι] {M : Type w}
    [L.Structure M] (S : ι → L.ElementarySubstructure M) (hdir : Directed (· ≤ ·) S) (i : ι) :
    (elementarySubstructureSup S hdir).subtype.comp (elementarySubstructureSupInclusion S hdir i) =
      (S i).subtype := by
  ext x
  rfl

end DirectedElementaryChains

/-! ## 3. Robinson–Tarski Elementary Amalgamation -/

section ElementaryAmalgamation

variable {L : Language.{u, v}}

private lemma list_unit_eq_replicate (Δ : List Unit) :
    Δ = List.replicate Δ.length () := by
  induction Δ with
  | nil => rfl
  | cons s t ih =>
    cases s
    simpa [List.replicate] using congrArg (List.cons ()) ih

@[instance_reducible]
private def unitSingleStructure {L : Language.{u, v}} (N' : Unit → Type w)
    (inst' : (MSLanguage.ofSingleSorted L).MSStructure N') : L.Structure (N' ()) where
  funMap := fun {n} F x ↦
    @MSLanguage.MSStructure.funMap Unit (MSLanguage.ofSingleSorted L) N' inst'
      n (fun _ ↦ ()) () F x
  RelMap := fun {n} R x ↦
    x ∈ @MSLanguage.MSStructure.relMap Unit (MSLanguage.ofSingleSorted L) N' inst'
      n (fun _ ↦ ()) R

private def msUnitEquivConst {L : Language.{u, v}} (N' : Unit → Type w)
    (inst' : (MSLanguage.ofSingleSorted L).MSStructure N') :
    @MSLanguage.Equiv Unit (MSLanguage.ofSingleSorted L) N' (fun _ : Unit ↦ N' ()) inst'
      (@MSLanguage.MSStructure.ofSingleSorted L (N' ()) (unitSingleStructure N' inst')) :=
  @MSLanguage.Equiv.mk Unit (MSLanguage.ofSingleSorted L) N' (fun _ : Unit ↦ N' ()) inst'
    (@MSLanguage.MSStructure.ofSingleSorted L (N' ()) (unitSingleStructure N' inst'))
    (fun s ↦ match s with | () => _root_.Equiv.refl (N' ()))
    (by
      intro n σ s F x
      cases s
      have hσ : σ = fun _ ↦ () := funext fun i ↦ Subsingleton.elim (σ i) ()
      subst hσ
      rfl)
    (by
      intro n σ R x
      have hσ : σ = fun _ ↦ () := funext fun i ↦ Subsingleton.elim (σ i) ()
      subst hσ
      rfl)

private lemma realize_ofSingleSorted_mapVars_iff
    {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L).MSFormula
      (MSLanguage.BVar (List.replicate n ())))
    (eVar : ∀ s : Unit, MSLanguage.BVar (List.replicate n ()) s ≃ Fin n)
    (v : ∀ s : Unit, MSLanguage.BVar (List.replicate n ()) s → M)
    (aFin : Fin n → M)
    (hagree : ∀ (s : Unit) (u : MSLanguage.BVar (List.replicate n ()) s),
      v s u = aFin (eVar s u)) :
    φ.Realize (M := fun _ : Unit ↦ M) v ↔
      (MSLanguage.MSFormula.equivSingleSorted
        (φ.mapVars (fun ⦃s⦄ x ↦ x.elim (fun u ↦ Sum.inl (eVar s u))
          (fun u ↦ nomatch u)))).Realize aFin := by
  rw [MSLanguage.MSFormula.realize_equivSingleSorted]
  change φ.Realize (M := fun _ : Unit ↦ M) v ↔
    (φ.mapVars _).Realize (M := fun _ : Unit ↦ M) (fun _ i ↦ aFin i)
      MSLanguage.BVar.elimNil
  rw [MSLanguage.MSBoundedFormula.realize_mapVars]
  refine Eq.to_iff (congrArg₂ (MSLanguage.MSBoundedFormula.Realize φ)
    (funext fun s ↦ funext fun u ↦ hagree s u)
    (funext fun _ ↦ funext fun u ↦ nomatch u))

/-- **Robinson–Tarski Elementary Amalgamation Theorem**: given elementary embeddings
`f : M₀ ↪ₑ[L] M₁` and `g : M₀ ↪ₑ[L] M₂`, there exist an `L`-structure `N` in
`Type (max u v w₁ w₂)` and elementary embeddings `h₁ : M₁ ↪ₑ[L] N`, `h₂ : M₂ ↪ₑ[L] N` satisfying
`h₁.comp f = h₂.comp g`. -/
theorem elementaryAmalgamation {M₀ : Type w₀} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₀] [L.Structure M₁] [L.Structure M₂]
    (f : M₀ ↪ₑ[L] M₁) (g : M₀ ↪ₑ[L] M₂) :
    ∃ (N : Type (max u v w₁ w₂)) (inst : L.Structure N)
      (h₁ : @ElementaryEmbedding L M₁ N _ inst)
      (h₂ : @ElementaryEmbedding L M₂ N _ inst),
      @ElementaryEmbedding.comp L M₀ M₁ N _ _ inst h₁ f =
        @ElementaryEmbedding.comp L M₀ M₂ N _ _ inst h₂ g := by
  classical
  -- Step 1: encode `f(M₀) ⊆ M₁` into `M₂` as a partial elementary map in the `Unit`-sorted view.
  let L' := MSLanguage.ofSingleSorted L
  let M₁' : Unit → Type w₁ := fun _ ↦ M₁
  let M₂' : Unit → Type w₂ := fun _ ↦ M₂
  let A : ∀ _ : Unit, Set M₁ := fun _ ↦ Set.range f
  let p : ∀ s : Unit, ↥(A s) → M₂' s := fun _ y ↦ g (Classical.choose y.2)
  have hp : MSLanguage.IsPartialElementary L' p := by
    intro Δ φ v
    have hΔ : Δ = List.replicate Δ.length () := list_unit_eq_replicate Δ
    generalize hn : Δ.length = n at hΔ
    subst hΔ
    let eVar : ∀ s : Unit, MSLanguage.BVar (List.replicate n ()) s ≃ Fin n :=
      fun s ↦ MSLanguage.BVar.replicateEquivFin n s
    let aFin : Fin n → M₀ :=
      fun i ↦ Classical.choose (v () ((eVar ()).symm i)).2
    have hfa : ∀ (s : Unit) (u : MSLanguage.BVar (List.replicate n ()) s),
        (v s u).1 = f (aFin (eVar s u)) := by
      intro s u
      cases s
      have hspec := Classical.choose_spec (v () ((eVar ()).symm (eVar () u))).2
      simpa [aFin] using hspec.symm
    have hpa : ∀ (s : Unit) (u : MSLanguage.BVar (List.replicate n ()) s),
        p s (v s u) = g (aFin (eVar s u)) := by
      intro s u
      cases s
      change g (Classical.choose (v () u).2) =
        g (Classical.choose (v () ((eVar ()).symm (eVar () u))).2)
      simp
    let φ' : L'.MSFormula (fun _ : Unit ↦ Fin n) :=
      φ.mapVars (fun ⦃s⦄ x ↦ x.elim (fun u ↦ Sum.inl (eVar s u)) (fun u ↦ nomatch u))
    let φ₀ : L.Formula (Fin n) := MSLanguage.MSFormula.equivSingleSorted φ'
    have hM₁ : φ.Realize (M := M₁') (fun s u ↦ (v s u).1) ↔ φ₀.Realize (f ∘ aFin) :=
      realize_ofSingleSorted_mapVars_iff φ eVar (fun s u ↦ (v s u).1) (f ∘ aFin) hfa
    have hM₂ : φ.Realize (M := M₂') (fun s u ↦ p s (v s u)) ↔ φ₀.Realize (g ∘ aFin) :=
      realize_ofSingleSorted_mapVars_iff φ eVar (fun s u ↦ p s (v s u)) (g ∘ aFin) hpa
    exact hM₁.trans ((f.map_formula φ₀ aFin).trans ((g.map_formula φ₀ aFin).symm.trans hM₂.symm))
  -- Step 2: apply multi-sorted elementary amalgamation and pass back to the single-sorted view.
  obtain ⟨N', inst', j, f', hcomm⟩ := MSLanguage.exists_elementary_amalgamation (L := L') hp
  let N : Type (max u v w₁ w₂) := N' ()
  let instN : L.Structure N := unitSingleStructure N' inst'
  let instN' : L'.MSStructure N' := inst'
  let eN := msUnitEquivConst N' inst'
  let f'_el : MSLanguage.ElementaryEmbedding L' M₁' (fun _ : Unit ↦ N) :=
    eN.toElementaryEmbedding.comp f'
  let j_el : MSLanguage.ElementaryEmbedding L' M₂' (fun _ : Unit ↦ N) :=
    eN.toElementaryEmbedding.comp j
  let h₁ : M₁ ↪ₑ[L] N := MSLanguage.ElementaryEmbedding.equivSingleSorted f'_el
  let h₂ : M₂ ↪ₑ[L] N := MSLanguage.ElementaryEmbedding.equivSingleSorted j_el
  -- Step 3: deduce commutation on `M₀` from pointwise agreement on `f(M₀)`.
  refine ⟨N, instN, h₁, h₂, ?_⟩
  ext a
  have ha_mem : f a ∈ A () := ⟨a, rfl⟩
  have hchoose : Classical.choose ha_mem = a := f.injective (Classical.choose_spec ha_mem)
  have hc := hcomm () ⟨f a, ha_mem⟩
  change f' () (f a) = j () (g (Classical.choose ha_mem)) at hc
  rw [hchoose] at hc
  exact hc

/-- Substructure form of elementary amalgamation: an elementary substructure
`S : L.ElementarySubstructure M₁` equipped with an elementary embedding `g : S ↪ₑ[L] M₂`
amalgamates `M₁` and `M₂` over `S`. -/
theorem elementaryAmalgamation_substructure {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂]
    (S : L.ElementarySubstructure M₁) (g : S ↪ₑ[L] M₂) :
    ∃ (N : Type (max u v w₁ w₂)) (inst : L.Structure N)
      (h₁ : @ElementaryEmbedding L M₁ N _ inst)
      (h₂ : @ElementaryEmbedding L M₂ N _ inst),
      ∀ x : S, h₁ (x : M₁) = h₂ (g x) := by
  obtain ⟨N, inst, h₁, h₂, hcomm⟩ := elementaryAmalgamation S.subtype g
  refine ⟨N, inst, h₁, h₂, fun x ↦ ?_⟩
  simpa [ElementaryEmbedding.comp_apply] using DFunLike.congr_fun hcomm x

/-- Symmetric substructure form of elementary amalgamation: two elementary substructures
`S₁ : L.ElementarySubstructure M₁` and `S₂ : L.ElementarySubstructure M₂` identified via an
`L`-isomorphism `e : S₁ ≃[L] S₂` amalgamate `M₁` and `M₂`. -/
theorem elementaryAmalgamation_elementarySubstructures {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂]
    (S₁ : L.ElementarySubstructure M₁) (S₂ : L.ElementarySubstructure M₂)
    (e : S₁ ≃[L] S₂) :
    ∃ (N : Type (max u v w₁ w₂)) (inst : L.Structure N)
      (h₁ : @ElementaryEmbedding L M₁ N _ inst)
      (h₂ : @ElementaryEmbedding L M₂ N _ inst),
      ∀ x : S₁, h₁ (x : M₁) = h₂ (e x : M₂) :=
  elementaryAmalgamation_substructure S₁ (S₂.subtype.comp e.toElementaryEmbedding)

end ElementaryAmalgamation

/-! ## 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def emptyEquivOfEquiv {M N : Type*} (e : M ≃ N) :
    @Language.Equiv Language.empty M N Language.emptyStructure Language.emptyStructure :=
  let _ : Language.empty.Structure M := Language.emptyStructure
  let _ : Language.empty.Structure N := Language.emptyStructure
  { toEquiv := e
    map_fun' := fun f ↦ f.elim
    map_rel' := fun r ↦ r.elim }

private def emptySubstructure (M : Type*) (s : Set M) :
    @Language.Substructure Language.empty M Language.emptyStructure :=
  let _ : Language.empty.Structure M := Language.emptyStructure
  { carrier := s
    fun_mem := fun f ↦ f.elim }

private lemma emptyEquivOfEquiv_realize_snoc {M : Type*} (σ : M ≃ M)
    {n : ℕ} (φ : Language.empty.BoundedFormula Empty (n + 1)) (v : Fin n → M) (a b : M)
    (ha_eq : σ a = b) (hv_eq : ∀ k : Fin n, σ (v k) = v k)
    (ha : @BoundedFormula.Realize Language.empty M Language.emptyStructure Empty (n + 1) φ
      default (Fin.snoc v a)) :
    @BoundedFormula.Realize Language.empty M Language.emptyStructure Empty (n + 1) φ
      default (Fin.snoc v b) := by
  let _ : Language.empty.Structure M := Language.emptyStructure
  let eσ : M ≃[Language.empty] M := emptyEquivOfEquiv σ
  have hsnoc : eσ ∘ Fin.snoc v a = Fin.snoc v b := by
    funext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [Function.comp_apply, Fin.snoc_last]
      exact ha_eq
    · simp only [Function.comp_apply, Fin.snoc_castSucc]
      exact hv_eq k
  have hmap := eσ.toElementaryEmbedding.map_boundedFormula φ default (Fin.snoc v a)
  rw [Subsingleton.elim (eσ.toElementaryEmbedding ∘ default) default] at hmap
  change φ.Realize default (eσ ∘ Fin.snoc v a) ↔ _ at hmap
  rw [hsnoc] at hmap
  exact hmap.mpr ha

private lemma empty_isElementary_of_infinite {M : Type*} {s : Set M} (hs : s.Infinite) :
    let _ : Language.empty.Structure M := Language.emptyStructure
    (emptySubstructure M s).IsElementary := by
  classical
  let _ : Language.empty.Structure M := Language.emptyStructure
  rw [tarskiVaught_elementarySubstructure_iff, satisfiesTarskiVaught_iff]
  intro n φ x a ha
  by_cases hmem : a ∈ s
  · exact ⟨⟨a, hmem⟩, ha⟩
  · let used : Set M := Set.range (fun k : Fin n ↦ (x k : M))
    have hfin : used.Finite := Set.finite_range _
    obtain ⟨b, hbs, hbnot⟩ := (hs.sdiff hfin).nonempty
    let σ : M ≃ M := _root_.Equiv.swap a b
    refine ⟨⟨b, hbs⟩, emptyEquivOfEquiv_realize_snoc σ φ ((↑) ∘ x) a b
      (_root_.Equiv.swap_apply_left a b) (fun k ↦ ?_) ha⟩
    have hxa : (x k : M) ≠ a := fun h ↦ hmem (h ▸ (x k).2)
    have hxb : (x k : M) ≠ b := fun h ↦ hbnot ⟨k, h⟩
    exact _root_.Equiv.swap_apply_of_ne_of_ne hxa hxb

private def natSuccEmptyEmb :
    @Language.Embedding Language.empty ℕ ℕ Language.emptyStructure Language.emptyStructure :=
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  { toFun := Nat.succ
    inj' := Nat.succ_injective
    map_fun' := fun f ↦ f.elim
    map_rel' := fun r ↦ r.elim }

private def natSuccElementaryEmb :
    @ElementaryEmbedding Language.empty ℕ ℕ Language.emptyStructure Language.emptyStructure :=
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  natSuccEmptyEmb.toElementaryEmbedding fun n φ x a ha ↦ by
    classical
    cases a with
    | succ b => exact ⟨b, ha⟩
    | zero =>
      let bound : ℕ := (Finset.univ.image (fun k : Fin n ↦ (x k) + 1)).sup id + 1
      let σ : ℕ ≃ ℕ := _root_.Equiv.swap 0 (bound + 1)
      refine ⟨bound, emptyEquivOfEquiv_realize_snoc σ φ (natSuccEmptyEmb ∘ x) 0
        (natSuccEmptyEmb bound) (_root_.Equiv.swap_apply_left 0 (bound + 1))
        (fun k ↦ ?_) ha⟩
      have hne0 : natSuccEmptyEmb (x k) ≠ 0 := Nat.succ_ne_zero (x k)
      have hle : x k + 1 ≤ (Finset.univ.image (fun j : Fin n ↦ x j + 1)).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      have hneb : natSuccEmptyEmb (x k) ≠ bound + 1 := by
        change x k + 1 ≠ bound + 1
        omega
      exact _root_.Equiv.swap_apply_of_ne_of_ne hne0 hneb

-- Concrete non-vacuity check: proper `ℕ`-chain of elementary substructures in `ℤ` with
-- `elementarySubstructureSup S hdir = ⊤` and proper elementary self-embedding `Nat.succ` on `ℕ`.
example :
    let _ : Language.empty.Structure ℤ := Language.emptyStructure
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    ∃ (S : ℕ → Language.empty.ElementarySubstructure ℤ) (hdir : Directed (· ≤ ·) S),
      (∀ n, S n < S (n + 1)) ∧
      elementarySubstructureSup S hdir = ⊤ ∧
      ∃ (e : ℕ ↪ₑ[Language.empty] ℕ), ¬ Function.Surjective e := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let Ssub : ℕ → Language.empty.Substructure ℤ :=
    fun n ↦ emptySubstructure ℤ {k : ℤ | (-(n : ℤ)) ≤ k}
  have hinf : ∀ n : ℕ, ({k : ℤ | (-(n : ℤ)) ≤ k}).Infinite := fun n ↦
    Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ (m : ℤ))
      (fun _ _ h ↦ Int.ofNat.inj h) (fun m ↦ by change (-(n : ℤ)) ≤ (m : ℤ); omega)
  let S : ℕ → Language.empty.ElementarySubstructure ℤ :=
    fun n ↦ ⟨Ssub n, empty_isElementary_of_infinite (hinf n)⟩
  have hmono : Monotone S := fun m n hmn k hk ↦ by
    change (-(n : ℤ)) ≤ k
    change (-(m : ℤ)) ≤ k at hk
    omega
  have hdir : Directed (· ≤ ·) S := hmono.directed_le
  refine ⟨S, hdir, ?_, ?_, natSuccElementaryEmb, ?_⟩
  · intro n
    refine lt_of_le_of_ne (hmono (Nat.le_succ n)) fun hEq ↦ ?_
    have hmem : (-(n + 1 : ℤ)) ∈ S (n + 1) := by
      change (-((n + 1 : ℕ) : ℤ)) ≤ -(n + 1 : ℤ)
      omega
    rw [← hEq] at hmem
    change (-(n : ℤ)) ≤ -(n + 1 : ℤ) at hmem
    omega
  · apply SetLike.ext
    intro k
    simp only [mem_elementarySubstructureSup, ElementarySubstructure.mem_top, iff_true]
    exact ⟨k.natAbs, by change (-(k.natAbs : ℤ)) ≤ k; omega⟩
  · intro hsurj
    obtain ⟨m, hm⟩ := hsurj 0
    exact Nat.succ_ne_zero m hm

-- Concrete non-vacuity check: two proper elementary self-embeddings of `ℕ` (`k ↦ k + 1` and
-- `k ↦ k + 2`) admit a nontrivial elementary amalgam `N`.
example :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    ∃ (f g : ℕ ↪ₑ[Language.empty] ℕ)
      (N : Type) (inst : Language.empty.Structure N)
      (h₁ : @ElementaryEmbedding Language.empty ℕ N Language.emptyStructure inst)
      (h₂ : @ElementaryEmbedding Language.empty ℕ N Language.emptyStructure inst),
      Nontrivial N ∧ ¬ Function.Surjective f ∧ ¬ Function.Surjective g ∧
      @ElementaryEmbedding.comp Language.empty ℕ ℕ N
          Language.emptyStructure Language.emptyStructure inst h₁ f =
        @ElementaryEmbedding.comp Language.empty ℕ ℕ N
          Language.emptyStructure Language.emptyStructure inst h₂ g := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let f : ℕ ↪ₑ[Language.empty] ℕ := natSuccElementaryEmb
  let g : ℕ ↪ₑ[Language.empty] ℕ := natSuccElementaryEmb.comp natSuccElementaryEmb
  obtain ⟨N, inst, h₁, h₂, hcomm⟩ := elementaryAmalgamation f g
  refine ⟨f, g, N, inst, h₁, h₂, ⟨⟨h₁ 0, h₁ 1, fun h ↦ Nat.zero_ne_one (h₁.injective h)⟩⟩,
    ?_, ?_, hcomm⟩
  · intro hs; obtain ⟨m, hm⟩ := hs 0; exact Nat.succ_ne_zero m hm
  · intro hs; obtain ⟨m, hm⟩ := hs 0; exact Nat.succ_ne_zero (m + 1) hm

/-- **Negative Sharpness Witness (Tarski–Vaught Criterion)**: in `Language.empty`, the nontrivial
substructure `S = {0, 1}` of `ℕ` fails the Tarski–Vaught witness condition (for the formula
`y ≠ x₀ ∧ y ≠ x₁` at `(0, 1)` witnessed by `2 : ℕ`) and is therefore not elementary. -/
theorem exists_substructure_not_elementary_of_failed_tarskiVaught :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    ∃ (S : Language.empty.Substructure ℕ),
      Nontrivial S ∧ Nontrivial ℕ ∧ ¬ SatisfiesTarskiVaught S ∧ ¬ S.IsElementary := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let S : Language.empty.Substructure ℕ := emptySubstructure ℕ {0, 1}
  have hnotTV : ¬ SatisfiesTarskiVaught S := by
    intro htv
    let x0 : Language.empty.Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 0)
    let x1 : Language.empty.Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 1)
    let y : Language.empty.Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 2)
    let φ : Language.empty.BoundedFormula Empty 3 := (∼(y =' x0)) ⊓ (∼(y =' x1))
    let p : Fin 2 → S := ![⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩]
    have ha : φ.Realize default (Fin.snoc ((↑) ∘ p) (2 : ℕ)) := by
      simp only [φ, x0, x1, y, p, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
      decide
    obtain ⟨⟨b, hb⟩, hreal⟩ := htv 2 φ p 2 ha
    simp only [φ, x0, x1, y, p, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at hreal
    rcases hb with rfl | rfl
    · exact hreal.1 rfl
    · exact hreal.2 rfl
  refine ⟨S, ⟨⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩, by decide⟩⟩, inferInstance, hnotTV, ?_⟩
  rw [tarskiVaught_elementarySubstructure_iff]
  exact hnotTV

end Witnesses

end PaperLib.ModelTheory.Substructures
