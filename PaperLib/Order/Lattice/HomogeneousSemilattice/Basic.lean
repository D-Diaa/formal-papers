/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.HomogeneousSemilattice.Defs

import PaperLib.ModelTheory.BackAndForth.Fraisse

/-!
# The Universal Homogeneous Meet-Semilattice and the Droste–Kuske–Truss Classification

Fraïssé-theoretic construction and uniqueness of the countable universal homogeneous
meet-semilattice, characterization of semilinear orders by the absence of diamonds, finite Boolean
cube embeddings in homogeneous meet-semilattices with diamonds, and the Droste–Kuske–Truss
classification theorem for countable nontrivial homogeneous meet-semilattices.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Order.Lattice.IsFiniteSemilatticeInf`: predicate characterizing finite models of
  `FirstOrder.Language.semilatticeInf` arising from a `SemilatticeInf`.
* `PaperLib.Order.Lattice.emptyEmbeddingSemilatticeInf`: canonical `PEmpty` embedding into any
  `FirstOrder.Language.semilatticeInf` structure.
* `PaperLib.Order.Lattice.IsUniversalHomogeneousSemilattice`: countable nonempty homogeneous
  meet-semilattices embedding all finite meet-semilattices.
* `PaperLib.Order.Lattice.semilatticeInfDirectLimit`: induced `SemilatticeInf` on a `ℕ`-indexed
  direct limit of finite meet-semilattices.
* `PaperLib.Order.Lattice.UniversalHomogeneousSemilattice`: canonical countable universal
  homogeneous meet-semilattice.
* `PaperLib.Order.Lattice.IsInfDiamond`, `PaperLib.Order.Lattice.HasInfDiamond`: diamond
  configurations `(δ, α, γ, β)` in meet-semilattices.
* `PaperLib.Order.Lattice.IsSemilinearOrder`, `PaperLib.Order.Lattice.veeSubsemilattice`:
  semilinear orders and the three-element vee `{∅, {0}, {1}}` in `Finset (Fin 2)`.
* `PaperLib.Order.Lattice.SubsemilatticeInf.ofClawTop`: bounded `m`-claw sub-meet-semilattice
  `{bot, top} ∪ Set.range b`.

## Main results

* `PaperLib.Order.Lattice.isFraisse_isFiniteSemilatticeInf`: finite meet-semilattices form a
  Fraïssé class in `FirstOrder.Language.semilatticeInf`.
* `PaperLib.Order.Lattice.IsUniversalHomogeneousSemilattice.iff_isFraisseLimit`,
  `PaperLib.Order.Lattice.IsUniversalHomogeneousSemilattice.nonempty_orderIso`,
  `PaperLib.Order.Lattice.exists_isUniversalHomogeneousSemilattice`: Fraïssé-limit
  characterization, countable uniqueness, and existence of universal homogeneous meet-semilattices.
* `PaperLib.Order.Lattice.isSemilinearOrder_iff_not_hasInfDiamond`: a meet-semilattice is a
  semilinear order if and only if it has incomparable elements and no diamond.
* `PaperLib.Order.Lattice.IsHomogeneousSemilattice.exists_orderIso_perm_claw`,
  `PaperLib.Order.Lattice.IsHomogeneousSemilattice.nonempty_finset_infEmbedding_of_hasInfDiamond`:
  extension of claw atom permutations and finite Boolean cube embeddings in homogeneous diamond
  models.
* `PaperLib.Order.Lattice.isUniversalHomogeneousSemilattice_iff_hasInfDiamond`: a countable
  homogeneous meet-semilattice is universal if and only if it contains a diamond.
* `PaperLib.Order.Lattice.droste_kuske_truss_classification`: every countable nontrivial
  homogeneous meet-semilattice is order-isomorphic to `ℚ`, a semilinear order, or
  `UniversalHomogeneousSemilattice` (exclusively).

## References

* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press, Ch. 7, ISBN
  0521587131.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  Cambridge University Press, Ch. 2, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4, MR1902334.
* [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel, Ch. I,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in Logic,
  Ch. 4, doi:10.1017/cbo9781139015417.

## Tags

homogeneous semilattice, Fraisse limit, semilinear order, diamond, Droste-Kuske-Truss
-/

public section

open scoped InfEmbedding

namespace PaperLib.Order.Lattice

section FraisseUniversalSemilattice

open CategoryTheory FirstOrder Set

@[ext]
private structure SemilatticeCopy (β : Type*) where
  val : β

private def semilatticeCopyEquiv (β : Type*) : β ≃ SemilatticeCopy β :=
  ⟨SemilatticeCopy.mk, SemilatticeCopy.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma finTwo_eta {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | i
  · rfl
  · rfl
  · omega

/-- Finite `FirstOrder.Language.semilatticeInf` models arising from a `SemilatticeInf`. -/
def IsFiniteSemilatticeInf (M : Type*) [inst : Language.semilatticeInf.Structure M] : Prop :=
  Finite M ∧ ∃ s : SemilatticeInf M, @Language.instStructureSemilatticeInf M s = inst

/-- Characterization of `IsFiniteSemilatticeInf`. -/
lemma isFiniteSemilatticeInf_iff {M : Type*} [inst : Language.semilatticeInf.Structure M] :
    IsFiniteSemilatticeInf M ↔
      Finite M ∧ ∃ s : SemilatticeInf M, @Language.instStructureSemilatticeInf M s = inst :=
  Iff.rfl

/-- Every `IsFiniteSemilatticeInf` model has a finite carrier. -/
lemma IsFiniteSemilatticeInf.finite {M : Type*} [Language.semilatticeInf.Structure M]
    (h : IsFiniteSemilatticeInf M) : Finite M :=
  h.1

/-- Every `IsFiniteSemilatticeInf` model arises from a `SemilatticeInf` structure. -/
lemma IsFiniteSemilatticeInf.exists_semilatticeInf {M : Type*}
    [inst : Language.semilatticeInf.Structure M] (h : IsFiniteSemilatticeInf M) :
    ∃ s : SemilatticeInf M, @Language.instStructureSemilatticeInf M s = inst :=
  h.2

/-- Every finite meet-semilattice with its canonical `semilatticeInf` structure satisfies
`IsFiniteSemilatticeInf`. -/
lemma isFiniteSemilatticeInf_of_finite (M : Type*) [SemilatticeInf M] [Finite M] :
    IsFiniteSemilatticeInf M :=
  isFiniteSemilatticeInf_iff.mpr ⟨inferInstance, ⟨inferInstance, rfl⟩⟩

/-- Positive nontrivial witness for `IsFiniteSemilatticeInf` on `Bool`. -/
theorem isFiniteSemilatticeInf_bool : IsFiniteSemilatticeInf Bool :=
  isFiniteSemilatticeInf_of_finite Bool

/-- Negative nontrivial witness for `IsFiniteSemilatticeInf` on `ℚ`. -/
theorem not_isFiniteSemilatticeInf_rat : ¬ IsFiniteSemilatticeInf ℚ :=
  fun h ↦ Rat.isHomogeneousSemilattice.infinite.not_finite h.finite

/-- Commutativity of the binary meet symbol in `IsFiniteSemilatticeInf`. -/
theorem IsFiniteSemilatticeInf.inf_comm {M : Type*} [Language.semilatticeInf.Structure M]
    (h : IsFiniteSemilatticeInf M) (a b : M) :
    Language.Structure.funMap (L := Language.semilatticeInf) Language.SemilatticeInfFunc.inf
        ![a, b] =
      Language.Structure.funMap (L := Language.semilatticeInf) Language.SemilatticeInfFunc.inf
        ![b, a] := by
  obtain ⟨_, _, rfl⟩ := h
  exact _root_.inf_comm a b

/-- Associativity of the binary meet symbol in `IsFiniteSemilatticeInf`. -/
theorem IsFiniteSemilatticeInf.inf_assoc {M : Type*} [Language.semilatticeInf.Structure M]
    (h : IsFiniteSemilatticeInf M) (a b c : M) :
    Language.Structure.funMap (L := Language.semilatticeInf) Language.SemilatticeInfFunc.inf
        ![Language.Structure.funMap (L := Language.semilatticeInf)
          Language.SemilatticeInfFunc.inf ![a, b], c] =
      Language.Structure.funMap (L := Language.semilatticeInf) Language.SemilatticeInfFunc.inf
        ![a, Language.Structure.funMap (L := Language.semilatticeInf)
          Language.SemilatticeInfFunc.inf ![b, c] ] := by
  obtain ⟨_, _, rfl⟩ := h
  exact _root_.inf_assoc a b c

/-- Idempotence of the binary meet symbol in `IsFiniteSemilatticeInf`. -/
theorem IsFiniteSemilatticeInf.inf_idem {M : Type*} [Language.semilatticeInf.Structure M]
    (h : IsFiniteSemilatticeInf M) (a : M) :
    Language.Structure.funMap (L := Language.semilatticeInf) Language.SemilatticeInfFunc.inf
        ![a, a] = a := by
  obtain ⟨_, _, rfl⟩ := h
  exact _root_.inf_idem a

private lemma semilatticeInf_structure_eq {M : Type*}
    (s₁ s₂ : Language.semilatticeInf.Structure M)
    (h : ∀ a b : M,
      @Language.Structure.funMap _ M s₁ _ Language.SemilatticeInfFunc.inf ![a, b] =
        @Language.Structure.funMap _ M s₂ _ Language.SemilatticeInfFunc.inf ![a, b]) :
    s₁ = s₂ := by
  rcases s₁ with ⟨f₁, r₁⟩
  rcases s₂ with ⟨f₂, r₂⟩
  congr
  · funext n F v
    cases F
    rw [finTwo_eta v]
    exact h (v 0) (v 1)
  · funext _ R _
    exact R.elim

/-- Equational characterization of `IsFiniteSemilatticeInf`. -/
theorem isFiniteSemilatticeInf_iff_comm_assoc_idem {M : Type*}
    [inst : Language.semilatticeInf.Structure M] :
    IsFiniteSemilatticeInf M ↔ Finite M ∧
      (∀ a b : M,
        Language.Structure.funMap (L := Language.semilatticeInf)
          Language.SemilatticeInfFunc.inf ![a, b] =
        Language.Structure.funMap (L := Language.semilatticeInf)
          Language.SemilatticeInfFunc.inf ![b, a]) ∧
      (∀ a b c : M,
        Language.Structure.funMap (L := Language.semilatticeInf) Language.SemilatticeInfFunc.inf
          ![Language.Structure.funMap (L := Language.semilatticeInf)
            Language.SemilatticeInfFunc.inf ![a, b], c] =
        Language.Structure.funMap (L := Language.semilatticeInf) Language.SemilatticeInfFunc.inf
          ![a, Language.Structure.funMap (L := Language.semilatticeInf)
            Language.SemilatticeInfFunc.inf ![b, c] ]) ∧
      (∀ a : M,
        Language.Structure.funMap (L := Language.semilatticeInf)
          Language.SemilatticeInfFunc.inf ![a, a] = a) := by
  refine ⟨fun h ↦ ⟨h.1, h.inf_comm, h.inf_assoc, h.inf_idem⟩, fun ⟨hFin, hc, ha, hi⟩ ↦ ⟨hFin, ?_⟩⟩
  let semM := @SemilatticeInf.mk' M
    ⟨fun a b ↦ Language.Structure.funMap (L := Language.semilatticeInf)
      Language.SemilatticeInfFunc.inf ![a, b]⟩
    hc ha hi
  exact ⟨semM, semilatticeInf_structure_eq _ _ fun _ _ ↦ rfl⟩

private lemma isFiniteSemilatticeInf_of_fg_embedding {N Y : Type*}
    [instN : Language.semilatticeInf.Structure N] [SemilatticeInf Y]
    (hfg : Language.Structure.FG Language.semilatticeInf N)
    (e : N ↪[Language.semilatticeInf] Y) : IsFiniteSemilatticeInf N := by
  let minN : Min N :=
    ⟨fun a b ↦ Language.Structure.funMap (L := Language.semilatticeInf)
      Language.SemilatticeInfFunc.inf ![a, b]⟩
  have he2 : ∀ a b : N, e (minN.min a b) = e a ⊓ e b := fun a b ↦ by
    have hv : (e ∘ ![a, b]) = ![e a, e b] := finTwo_eta (e ∘ ![a, b])
    exact (e.map_fun Language.SemilatticeInfFunc.inf ![a, b]).trans (congrArg _ hv)
  let semN : SemilatticeInf N := @SemilatticeInf.mk' N minN
    (fun a b ↦ e.injective ((he2 a b).trans ((_root_.inf_comm (e a) (e b)).trans (he2 b a).symm)))
    (fun a b c ↦ e.injective (by rw [he2, he2, he2, he2, _root_.inf_assoc]))
    (fun a ↦ e.injective ((he2 a a).trans (_root_.inf_idem (e a))))
  have hstr : @Language.instStructureSemilatticeInf N semN = instN :=
    semilatticeInf_structure_eq _ _ fun _ _ ↦ rfl
  rcases hfg with ⟨s, hs⟩
  rw [← hstr] at hs
  have htop : @SubsemilatticeInf.closure N semN (s : Set N) = ⊤ :=
    (@SubsemilatticeInf.equivSubstructure N semN).injective (SetLike.ext fun x ↦ by
      rw [@SubsemilatticeInf.equivSubstructure_closure N semN, hs]
      simp)
  have : Finite (@SubsemilatticeInf.closure N semN (s : Set N)) :=
    @SubsemilatticeInf.finite_closure N semN (s : Set N) s.finite_toSet
  have hc : ((@SubsemilatticeInf.closure N semN (s : Set N) : Set N)).Finite := Set.toFinite _
  rw [htop, @SubsemilatticeInf.coe_top N semN] at hc
  exact ⟨finite_univ_iff.mp hc, semN, hstr⟩

private lemma exists_nonempty_amalgamation_isFiniteSemilatticeInf.{w}
    {M N P : Bundled.{w} Language.semilatticeInf.Structure}
    (MN : M ↪[Language.semilatticeInf] N) (MP : M ↪[Language.semilatticeInf] P)
    (hM : IsFiniteSemilatticeInf M) (hN : IsFiniteSemilatticeInf N)
    (hP : IsFiniteSemilatticeInf P) :
    ∃ (Q : Bundled.{w} Language.semilatticeInf.Structure)
      (NQ : N ↪[Language.semilatticeInf] Q) (PQ : P ↪[Language.semilatticeInf] Q),
      IsFiniteSemilatticeInf Q ∧ Nonempty Q ∧ NQ.comp MN = PQ.comp MP := by
  rcases M with ⟨α, strA⟩
  rcases N with ⟨β₁, str₁⟩
  rcases P with ⟨β₂, str₂⟩
  obtain ⟨_, semA, hstrA⟩ := hM
  obtain ⟨hF₁, sem₁, hstr₁⟩ := hN
  obtain ⟨hF₂, sem₂, hstr₂⟩ := hP
  dsimp at MN MP hF₁ hF₂ semA sem₁ sem₂ hstrA hstr₁ hstr₂
  revert MN MP
  subst hstrA hstr₁ hstr₂
  intro MN MP
  obtain ⟨C, semC, finC, neC, f₁, f₂, hcomm⟩ :=
    @InfEmbedding.exists_amalgamation_finite.{w} α β₁ β₂ semA sem₁ sem₂ _ _
      ((@InfEmbedding.equivFirstOrderEmbedding α β₁ semA sem₁).symm MN)
      ((@InfEmbedding.equivFirstOrderEmbedding α β₂ semA sem₂).symm MP)
  exact ⟨@Bundled.mk _ C (@Language.instStructureSemilatticeInf C semC),
    @InfEmbedding.equivFirstOrderEmbedding β₁ C sem₁ semC f₁,
    @InfEmbedding.equivFirstOrderEmbedding β₂ C sem₂ semC f₂,
    @isFiniteSemilatticeInf_of_finite C semC finC, neC,
    Language.Embedding.ext fun x ↦ show f₁ (MN x) = f₂ (MP x) from DFunLike.congr_fun hcomm x⟩

/-- Unique embedding of `PEmpty` into any `FirstOrder.Language.semilatticeInf` model. -/
@[expose]
def emptyEmbeddingSemilatticeInf.{w} (M : Type w) [Language.semilatticeInf.Structure M] :
    PEmpty.{w + 1} ↪[Language.semilatticeInf] M :=
  ⟨⟨isEmptyElim, isEmptyElim⟩, fun F v ↦ by cases F; exact isEmptyElim (v 0), fun r _ ↦ r.elim⟩

/-- Finite meet-semilattices form a Fraïssé class in `FirstOrder.Language.semilatticeInf`. -/
theorem isFraisse_isFiniteSemilatticeInf.{w} : Language.IsFraisse
    {M : Bundled.{w} Language.semilatticeInf.Structure | IsFiniteSemilatticeInf M} where
  is_nonempty :=
    ⟨⟨ULift.{w, 0} Bool, inferInstance⟩, isFiniteSemilatticeInf_of_finite (ULift.{w, 0} Bool)⟩
  FG M hM := by
    have : Finite M := hM.1
    obtain ⟨s, hs⟩ := (Set.toFinite (univ : Set M)).exists_finset_coe
    exact ⟨s, eq_top_iff.mpr fun x _ ↦
      Language.Substructure.subset_closure (L := Language.semilatticeInf) (hs ▸ mem_univ x)⟩
  is_essentially_countable := by
    classical
    let Rep := Σ n : ℕ, SubsemilatticeInf (Finset (Fin n))
    have : ∀ n : ℕ, Countable (SubsemilatticeInf (Finset (Fin n))) :=
      fun _ ↦ SetLike.coe_injective.countable
    let mkQ : Rep → Quotient Language.equivSetoid := fun ⟨_, S⟩ ↦
      Quotient.mk' ⟨ULift.{w} S, Language.instStructureSemilatticeInf (ULift.{w} S)⟩
    refine (Set.countable_range mkQ).mono ?_
    rintro _ ⟨⟨α, str⟩, ⟨hFα, semα, hstr⟩, rfl⟩
    dsimp at hFα semα hstr
    subst hstr
    have fα : Fintype α := Fintype.ofFinite α
    let emb1 : @InfEmbedding α (Finset α) semα.toMin _ :=
      @InfEmbedding.principalIdeal α semα fα (Classical.decEq α) (Classical.decRel _)
    let emb := @InfEmbedding.trans α (Finset α) (Finset (Fin fα.card)) semα.toMin _ _
      emb1 (InfEmbedding.finsetMap fα.equivFin.toEmbedding)
    let S := (@InfEmbedding.toInfHom _ _ semα.toMin _ emb).range
    let isoUL : S ≃o ULift.{w} S := OrderIso.ofMapInf Equiv.ulift.symm fun _ _ ↦ rfl
    exact ⟨⟨fα.card, S⟩, Quotient.sound ⟨(@OrderIso.equivFirstOrderEquiv α _
      semα inferInstance ((@InfEmbedding.equivRange α _ semα _ emb).trans isoUL)).symm⟩⟩
  hereditary M hM N hN := by
    rcases M with ⟨α, strM⟩
    obtain ⟨_, semM, hstr⟩ := hM
    rcases hN with ⟨hfg, ⟨e⟩⟩
    dsimp at semM hstr e
    revert e
    rw [← hstr]
    intro e
    exact @isFiniteSemilatticeInf_of_fg_embedding N α _ semM hfg e
  jointEmbedding M₁ hM₁ M₂ hM₂ :=
    let ⟨Q, NQ, PQ, hQ, _, _⟩ := exists_nonempty_amalgamation_isFiniteSemilatticeInf
      (M := ⟨PEmpty.{w + 1}, inferInstance⟩) (emptyEmbeddingSemilatticeInf M₁)
      (emptyEmbeddingSemilatticeInf M₂) (isFiniteSemilatticeInf_of_finite PEmpty.{w + 1}) hM₁ hM₂
    ⟨Q, hQ, ⟨NQ⟩, ⟨PQ⟩⟩
  amalgamation _ _ _ MN MP hM hN hP :=
    let ⟨Q, NQ, PQ, hQ, _, hcomm⟩ :=
      exists_nonempty_amalgamation_isFiniteSemilatticeInf MN MP hM hN hP
    ⟨Q, NQ, PQ, hQ, hcomm⟩

/-- Countable nonempty homogeneous meet-semilattice embedding all finite meet-semilattices. -/
def IsUniversalHomogeneousSemilattice (Y : Type*) [SemilatticeInf Y] : Prop :=
  Countable Y ∧ Nonempty Y ∧ IsHomogeneousSemilattice Y ∧
    ∀ (Z : Type) [SemilatticeInf Z] [Finite Z], Nonempty (Z ↪ₘ Y)

/-- Characterization of `IsUniversalHomogeneousSemilattice`. -/
lemma isUniversalHomogeneousSemilattice_iff {Y : Type*} [SemilatticeInf Y] :
    IsUniversalHomogeneousSemilattice Y ↔ Countable Y ∧ Nonempty Y ∧ IsHomogeneousSemilattice Y ∧
      ∀ (Z : Type) [SemilatticeInf Z] [Finite Z], Nonempty (Z ↪ₘ Y) :=
  Iff.rfl

namespace IsUniversalHomogeneousSemilattice

variable {Y : Type*} [SemilatticeInf Y]

/-- Every universal homogeneous meet-semilattice is countable. -/
lemma countable (hY : IsUniversalHomogeneousSemilattice Y) : Countable Y :=
  hY.1

/-- Every universal homogeneous meet-semilattice is nonempty. -/
lemma nonempty (hY : IsUniversalHomogeneousSemilattice Y) : Nonempty Y :=
  hY.2.1

/-- Every universal homogeneous meet-semilattice is homogeneous. -/
lemma isHomogeneousSemilattice (hY : IsUniversalHomogeneousSemilattice Y) :
    IsHomogeneousSemilattice Y :=
  hY.2.2.1

/-- Universe-polymorphic finite universality: embeds every finite meet-semilattice `Z : Type*`. -/
theorem nonempty_infEmbedding (hY : IsUniversalHomogeneousSemilattice Y) (Z : Type*)
    [SemilatticeInf Z] [Finite Z] : Nonempty (Z ↪ₘ Y) := by
  classical
  have : Fintype Z := Fintype.ofFinite Z
  let e : Z ≃ SemilatticeCopy (Fin (Fintype.card Z)) :=
    (Fintype.equivFin Z).trans (semilatticeCopyEquiv _)
  let semC : SemilatticeInf (SemilatticeCopy (Fin (Fintype.card Z))) := e.symm.semilatticeInf
  have hF : Finite (SemilatticeCopy (Fin (Fintype.card Z))) := Finite.of_equiv Z e
  let iso : @OrderIso Z (SemilatticeCopy (Fin (Fintype.card Z))) _ semC.toLE :=
    @OrderIso.ofMapInf Z _ _ semC e fun a b ↦ by
      change e (a ⊓ b) = e (e.symm (e a) ⊓ e.symm (e b))
      simp
  exact ⟨(@OrderIso.toInfEmbedding Z _ _ semC iso).trans (@hY.2.2.2 _ semC hF).some⟩

/-- Order-isomorphic meet-semilattices are universal homogeneous simultaneously. -/
theorem iff_of_orderIso {Z : Type*} [SemilatticeInf Z] (e : Y ≃o Z) :
    IsUniversalHomogeneousSemilattice Y ↔ IsUniversalHomogeneousSemilattice Z := by
  rw [isUniversalHomogeneousSemilattice_iff, isUniversalHomogeneousSemilattice_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Countable Y := h.1
    exact ⟨e.symm.injective.countable, e.toEquiv.nonempty_congr.mp h.2.1,
      e.isHomogeneousSemilattice_iff.mp h.2.2.1,
      fun W _ _ ↦ ⟨(h.2.2.2 W).some.trans e.toInfEmbedding⟩⟩
  · have : Countable Z := h.1
    exact ⟨e.injective.countable, e.toEquiv.nonempty_congr.mpr h.2.1,
      e.isHomogeneousSemilattice_iff.mpr h.2.2.1,
      fun W _ _ ↦ ⟨(h.2.2.2 W).some.trans e.symm.toInfEmbedding⟩⟩

/-- Equivalence of `IsUniversalHomogeneousSemilattice` with `FirstOrder.Language.IsFraisseLimit`. -/
theorem iff_isFraisseLimit.{w} {U : Type w} [SemilatticeInf U] :
    IsUniversalHomogeneousSemilattice U ↔ ∃ (_ : Countable U), Nonempty U ∧ Language.IsFraisseLimit
        {M : Bundled.{w} Language.semilatticeInf.Structure | IsFiniteSemilatticeInf M} U := by
  refine ⟨fun hU ↦ ⟨hU.countable, hU.nonempty, @Language.IsFraisseLimit.mk _ _ U _ _ hU.countable
      (isHomogeneousSemilattice_iff_isUltrahomogeneous.mp hU.isHomogeneousSemilattice) ?_⟩,
    fun ⟨hC, hNE, hFL⟩ ↦ ⟨hC, hNE,
      isHomogeneousSemilattice_iff_isUltrahomogeneous.mpr hFL.ultrahomogeneous, fun Z _ _ ↦ ?_⟩⟩
  · ext M
    refine ⟨fun ⟨hfg, ⟨e⟩⟩ ↦ isFiniteSemilatticeInf_of_fg_embedding hfg e, fun hM ↦ ?_⟩
    rcases M with ⟨α, str⟩
    have hFG := isFraisse_isFiniteSemilatticeInf.FG ⟨α, str⟩ hM
    obtain ⟨_, semα, hstr⟩ := hM
    dsimp at semα hstr
    subst hstr
    exact ⟨hFG, ⟨@InfEmbedding.equivFirstOrderEmbedding α U semα _
      (@nonempty_infEmbedding U _ hU α semα inferInstance).some⟩⟩
  · have hmem : (⟨ULift.{w, 0} Z, inferInstance⟩ :
        Bundled.{w} Language.semilatticeInf.Structure) ∈ Language.semilatticeInf.age U :=
      hFL.age.symm ▸ isFiniteSemilatticeInf_of_finite (ULift.{w, 0} Z)
    let eUp : Z ↪ₘ ULift.{w, 0} Z := ⟨ULift.up, fun _ _ ↦ rfl, ULift.up_injective⟩
    exact ⟨eUp.trans (InfEmbedding.equivFirstOrderEmbedding.symm hmem.2.some)⟩

/-- Countable uniqueness: any two universal homogeneous meet-semilattices are order-isomorphic. -/
theorem nonempty_orderIso {Y₁ Y₂ : Type*} [SemilatticeInf Y₁] [SemilatticeInf Y₂]
    (h₁ : IsUniversalHomogeneousSemilattice Y₁) (h₂ : IsUniversalHomogeneousSemilattice Y₂) :
    Nonempty (Y₁ ≃o Y₂) := by
  have : Countable Y₁ := h₁.countable
  have : Countable Y₂ := h₂.countable
  obtain ⟨f₁, hf₁⟩ := exists_injective_nat Y₁
  obtain ⟨f₂, hf₂⟩ := exists_injective_nat Y₂
  let eC₁ : Y₁ ≃ SemilatticeCopy (Set.range f₁) :=
    (Equiv.ofInjective f₁ hf₁).trans (semilatticeCopyEquiv _)
  let eC₂ : Y₂ ≃ SemilatticeCopy (Set.range f₂) :=
    (Equiv.ofInjective f₂ hf₂).trans (semilatticeCopyEquiv _)
  let sem₁ : SemilatticeInf (SemilatticeCopy (Set.range f₁)) := eC₁.symm.semilatticeInf
  let sem₂ : SemilatticeInf (SemilatticeCopy (Set.range f₂)) := eC₂.symm.semilatticeInf
  have : Countable (SemilatticeCopy (Set.range f₁)) := eC₁.symm.injective.countable
  have : Countable (SemilatticeCopy (Set.range f₂)) := eC₂.symm.injective.countable
  let iso₁ := @OrderIso.ofMapInf Y₁ _ _ sem₁ eC₁ fun a b ↦ by
    change eC₁ (a ⊓ b) = eC₁ (eC₁.symm (eC₁ a) ⊓ eC₁.symm (eC₁ b))
    simp
  let iso₂ := @OrderIso.ofMapInf Y₂ _ _ sem₂ eC₂ fun a b ↦ by
    change eC₂ (a ⊓ b) = eC₂ (eC₂.symm (eC₂ a) ⊓ eC₂.symm (eC₂ b))
    simp
  obtain ⟨_, _, hF₁⟩ := @iff_isFraisseLimit.{0} _ sem₁ |>.mp
    ((@iff_of_orderIso Y₁ _ _ sem₁ iso₁).mp h₁)
  obtain ⟨_, _, hF₂⟩ := @iff_isFraisseLimit.{0} _ sem₂ |>.mp
    ((@iff_of_orderIso Y₂ _ _ sem₂ iso₂).mp h₂)
  obtain ⟨φ⟩ := hF₁.nonempty_equiv hF₂
  exact ⟨iso₁.trans (((@OrderIso.equivFirstOrderEquiv _ _ sem₁ sem₂).symm φ).trans iso₂.symm)⟩

/-- Finite extension property for finite sub-meet-semilattices of `Y`. -/
theorem exists_infEmbedding_extending (hY : IsUniversalHomogeneousSemilattice Y)
    (Z : SubsemilatticeInf Y) [Finite Z] {Z' : Type*} [SemilatticeInf Z'] [Finite Z']
    (θ : Z ↪ₘ Z') : ∃ ψ : Z' ↪ₘ Y, ∀ z : Z, ψ (θ z) = z := by
  obtain ⟨φ⟩ := hY.nonempty_infEmbedding Z'
  let f : Z ↪ₘ Y := θ.trans φ
  have : Finite f.toInfHom.range := (Set.finite_range f).to_subtype
  obtain ⟨χ, hχ⟩ := hY.isHomogeneousSemilattice f.toInfHom.range Z f.equivRange.symm
  refine ⟨φ.trans χ.toInfEmbedding, fun z ↦ ?_⟩
  have hz := hχ (f.equivRange z)
  rwa [OrderIso.symm_apply_apply] at hz

/-- Disjoint-complement form of the finite extension lemma for `Z : SubsemilatticeInf Y`. -/
theorem exists_disjoint_union_subsemilatticeInf (hY : IsUniversalHomogeneousSemilattice Y)
    (Z : SubsemilatticeInf Y) [Finite Z] {Z' : Type*} [SemilatticeInf Z'] [Finite Z']
    (θ : Z ↪ₘ Z') : ∃ (X : Set Y) (W : SubsemilatticeInf Y),
      X ⊆ (Z : Set Y)ᶜ ∧ (W : Set Y) = (Z : Set Y) ∪ X ∧ Nonempty (W ≃o Z') := by
  obtain ⟨ψ, hψ⟩ := hY.exists_infEmbedding_extending Z θ
  have hsub : (Z : Set Y) ⊆ Set.range ψ := fun y hy ↦ ⟨θ ⟨y, hy⟩, hψ ⟨y, hy⟩⟩
  exact ⟨Set.range ψ \ (Z : Set Y), ψ.toInfHom.range, fun _ hx ↦ hx.2,
    (Set.union_sdiff_cancel hsub).symm, ⟨ψ.equivRange.symm⟩⟩

end IsUniversalHomogeneousSemilattice

/-- Induced `SemilatticeInf` on a `ℕ`-indexed direct limit of finite meet-semilattices. -/
@[expose, instance_reducible]
noncomputable def semilatticeInfDirectLimit.{w}
    (G : ℕ → {X : Bundled.{w} Language.semilatticeInf.Structure //
      IsFiniteSemilatticeInf X ∧ Nonempty X})
    (f : ∀ i j : ℕ, i ≤ j → (G i).1 ↪[Language.semilatticeInf] (G j).1)
    [DirectedSystem (fun n ↦ (G n).1) fun i j h ↦ f i j h] :
    SemilatticeInf (Language.DirectLimit (fun n ↦ (G n).1) f) := by
  let minDL : Min (Language.DirectLimit (fun n ↦ (G n).1) f) :=
    ⟨fun a b ↦ Language.Structure.funMap (L := Language.semilatticeInf)
      Language.SemilatticeInfFunc.inf ![a, b]⟩
  have hmap : ∀ (i : ℕ) (a b : (G i).1),
      Language.DirectLimit.of Language.semilatticeInf ℕ (fun n ↦ (G n).1) f i
        (Language.Structure.funMap (L := Language.semilatticeInf)
          Language.SemilatticeInfFunc.inf ![a, b]) =
        minDL.min (Language.DirectLimit.of Language.semilatticeInf ℕ (fun n ↦ (G n).1) f i a)
          (Language.DirectLimit.of Language.semilatticeInf ℕ (fun n ↦ (G n).1) f i b) :=
    fun i a b ↦ by
      let of_i := Language.DirectLimit.of Language.semilatticeInf ℕ (fun n ↦ (G n).1) f i
      have hv2 : (of_i ∘ ![a, b]) = ![of_i a, of_i b] := finTwo_eta (of_i ∘ ![a, b])
      exact (of_i.map_fun Language.SemilatticeInfFunc.inf ![a, b]).trans (congrArg _ hv2)
  refine @SemilatticeInf.mk' (Language.DirectLimit (fun n ↦ (G n).1) f) minDL
    (fun a b ↦ ?_) (fun a b c ↦ ?_) (fun a ↦ ?_)
  · classical
    obtain ⟨i, y, hy⟩ :=
      Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq (fun n ↦ (G n).1) f ![a, b]
    have h := congr_arg (Language.DirectLimit.of Language.semilatticeInf ℕ (fun n ↦ (G n).1) f i)
      ((G i).2.1.inf_comm (y 0) (y 1))
    rw [hmap, hmap] at h
    simpa [minDL, (congr_fun hy 0).symm, (congr_fun hy 1).symm] using h
  · classical
    obtain ⟨i, y, hy⟩ :=
      Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq (fun n ↦ (G n).1) f ![a, b, c]
    have h := congr_arg (Language.DirectLimit.of Language.semilatticeInf ℕ (fun n ↦ (G n).1) f i)
      ((G i).2.1.inf_assoc (y 0) (y 1) (y 2))
    rw [hmap, hmap, hmap, hmap] at h
    simpa [minDL, (congr_fun hy 0).symm, (congr_fun hy 1).symm, (congr_fun hy 2).symm] using h
  · obtain ⟨i, x, rfl⟩ := Language.DirectLimit.exists_of a
    have h := congr_arg (Language.DirectLimit.of Language.semilatticeInf ℕ (fun n ↦ (G n).1) f i)
      ((G i).2.1.inf_idem x)
    rwa [hmap] at h

/-- Existence of the countable universal homogeneous meet-semilattice, which is nontrivial. -/
theorem exists_isUniversalHomogeneousSemilattice.{w} :
    ∃ (U : Type w) (_ : SemilatticeInf U) (_ : Nontrivial U),
      IsUniversalHomogeneousSemilattice U := by
  let L := Language.semilatticeInf
  let K : Set (Bundled.{w} L.Structure) := {M | IsFiniteSemilatticeInf M}
  have : Language.IsFraisse K := isFraisse_isFiniteSemilatticeInf.{w}
  have : Subsingleton (Σ l, L.Functions l) := ⟨by rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩; rfl⟩
  let Ubun := Language.fraisseLimit L K
  let U : Type w := Ubun.α
  let strU : L.Structure U := Ubun.str
  have hAge : L.age U = K := Language.fraisseLimit_age
  have hCountU : Countable U := Language.instCountableFraisseLimit
  -- Step 1: Extract the binary meet laws on `U` from finitely generated substructures in `K`.
  let minU : Min U :=
    ⟨fun a b ↦ Language.Structure.funMap (L := L) Language.SemilatticeInfFunc.inf ![a, b]⟩
  have hsub_map : ∀ {S : L.Substructure U} (x y : S),
      ((Language.Structure.funMap (L := L) Language.SemilatticeInfFunc.inf ![x, y] : S) : U) =
        minU.min x.1 y.1 := fun {S} x y ↦ by
    have hv : (S.subtype ∘ ![x, y]) = ![x.1, y.1] := finTwo_eta (S.subtype ∘ ![x, y])
    exact (S.subtype.map_fun Language.SemilatticeInfFunc.inf ![x, y]).trans (congrArg _ hv)
  have hAge_fin : ∀ {s : Set U}, s.Finite →
      IsFiniteSemilatticeInf (Language.Substructure.closure L s) := fun {s} hs ↦ by
    have hmem : Bundled.mk (Language.Substructure.closure L s) ∈ K :=
      hAge ▸ Language.age.fg_substructure (L := L) (Language.Substructure.fg_closure hs)
    exact hmem
  have hcomm : ∀ a b : U, minU.min a b = minU.min b a := fun a b ↦ by
    let S := Language.Substructure.closure L ({a, b} : Set U)
    have ha : a ∈ S := Language.Substructure.subset_closure (by simp)
    have hb : b ∈ S := Language.Substructure.subset_closure (by simp)
    have hS : IsFiniteSemilatticeInf S := hAge_fin (Set.toFinite _)
    have hEq := congrArg Subtype.val (hS.inf_comm ⟨a, ha⟩ ⟨b, hb⟩)
    simpa [hsub_map] using hEq
  have hassoc : ∀ a b c : U, minU.min (minU.min a b) c = minU.min a (minU.min b c) :=
    fun a b c ↦ by
      let S := Language.Substructure.closure L ({a, b, c} : Set U)
      have ha : a ∈ S := Language.Substructure.subset_closure (by simp)
      have hb : b ∈ S := Language.Substructure.subset_closure (by simp)
      have hc : c ∈ S := Language.Substructure.subset_closure (by simp)
      have hab : minU.min a b ∈ S := S.fun_mem Language.SemilatticeInfFunc.inf ![a, b]
        (Fin.cases ha (Fin.cases hb fun i ↦ Fin.elim0 i))
      have hbc : minU.min b c ∈ S := S.fun_mem Language.SemilatticeInfFunc.inf ![b, c]
        (Fin.cases hb (Fin.cases hc fun i ↦ Fin.elim0 i))
      have hS : IsFiniteSemilatticeInf S := hAge_fin (Set.toFinite _)
      have h1 : Language.Structure.funMap (L := L) Language.SemilatticeInfFunc.inf
          ![(⟨a, ha⟩ : S), ⟨b, hb⟩] = ⟨minU.min a b, hab⟩ :=
        Subtype.ext (hsub_map ⟨a, ha⟩ ⟨b, hb⟩)
      have h2 : Language.Structure.funMap (L := L) Language.SemilatticeInfFunc.inf
          ![(⟨b, hb⟩ : S), ⟨c, hc⟩] = ⟨minU.min b c, hbc⟩ :=
        Subtype.ext (hsub_map ⟨b, hb⟩ ⟨c, hc⟩)
      have hEq := congrArg Subtype.val (hS.inf_assoc ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩)
      rw [h1, h2, hsub_map, hsub_map] at hEq
      exact hEq
  have hidem : ∀ a : U, minU.min a a = a := fun a ↦ by
    let S := Language.Substructure.closure L ({a} : Set U)
    have ha : a ∈ S := Language.Substructure.subset_closure (by simp)
    have hS : IsFiniteSemilatticeInf S := hAge_fin (Set.toFinite _)
    have hEq := congrArg Subtype.val (hS.inf_idem ⟨a, ha⟩)
    simpa [hsub_map] using hEq
  -- Step 2: Match the induced `SemilatticeInf` structure with `fraisseLimit`.
  let semU : SemilatticeInf U := @SemilatticeInf.mk' U minU hcomm hassoc hidem
  have hStrU : @Language.instStructureSemilatticeInf U semU = strU :=
    semilatticeInf_structure_eq _ _ fun _ _ ↦ rfl
  have hFL₀ : @Language.IsFraisseLimit L K U strU inferInstance hCountU :=
    Language.isFraisseLimit_fraisseLimit
  have hFL : @Language.IsFraisseLimit L K U
      (@Language.instStructureSemilatticeInf U semU) inferInstance hCountU :=
    hStrU ▸ hFL₀
  have hNonemptyU : Nonempty U := by
    have hmem : (⟨ULift.{w, 0} Bool, inferInstance⟩ : Bundled.{w} L.Structure) ∈ L.age U :=
      hAge.symm ▸ isFiniteSemilatticeInf_of_finite (ULift.{w, 0} Bool)
    exact ⟨hmem.2.some ⟨true⟩⟩
  have hUnivU : @IsUniversalHomogeneousSemilattice U semU :=
    (@IsUniversalHomogeneousSemilattice.iff_isFraisseLimit.{w} U semU).mpr
      ⟨hCountU, hNonemptyU, hFL⟩
  obtain ⟨eB⟩ := @IsUniversalHomogeneousSemilattice.nonempty_infEmbedding U semU hUnivU Bool _ _
  exact ⟨U, semU, (@InfEmbedding.inj' Bool U _ semU.toMin eB).nontrivial, hUnivU⟩

/-- Canonical countable universal homogeneous meet-semilattice `U`. -/
@[expose]
noncomputable def UniversalHomogeneousSemilattice : Type :=
  exists_isUniversalHomogeneousSemilattice.{0}.choose

namespace UniversalHomogeneousSemilattice

/-- Meet-semilattice structure on `UniversalHomogeneousSemilattice`. -/
@[instance_reducible]
noncomputable instance instSemilatticeInf : SemilatticeInf UniversalHomogeneousSemilattice :=
  exists_isUniversalHomogeneousSemilattice.{0}.choose_spec.choose

/-- `UniversalHomogeneousSemilattice` has at least two distinct elements. -/
instance instNontrivial : Nontrivial UniversalHomogeneousSemilattice :=
  exists_isUniversalHomogeneousSemilattice.{0}.choose_spec.choose_spec.choose

/-- `UniversalHomogeneousSemilattice` is a countable universal homogeneous meet-semilattice. -/
theorem isUniversalHomogeneousSemilattice :
    IsUniversalHomogeneousSemilattice UniversalHomogeneousSemilattice :=
  exists_isUniversalHomogeneousSemilattice.{0}.choose_spec.choose_spec.choose_spec

/-- `UniversalHomogeneousSemilattice` is countable. -/
instance instCountable : Countable UniversalHomogeneousSemilattice :=
  isUniversalHomogeneousSemilattice.countable

end UniversalHomogeneousSemilattice

end FraisseUniversalSemilattice

section SemilinearOrders

open Set

/-- Diamond configuration `(δ, α, γ, β)` with incomparable `α, γ ≤ δ` and `α ⊓ γ = β`. -/
def IsInfDiamond {Y : Type*} [SemilatticeInf Y] (δ α γ β : Y) : Prop :=
  ¬ α ≤ γ ∧ ¬ γ ≤ α ∧ α ≤ δ ∧ γ ≤ δ ∧ α ⊓ γ = β

/-- Characterization of `IsInfDiamond`. -/
lemma isInfDiamond_iff {Y : Type*} [SemilatticeInf Y] {δ α γ β : Y} :
    IsInfDiamond δ α γ β ↔ ¬ α ≤ γ ∧ ¬ γ ≤ α ∧ α ≤ δ ∧ γ ≤ δ ∧ α ⊓ γ = β :=
  Iff.rfl

namespace IsInfDiamond

variable {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z] {δ α γ β : Y}

/-- Left-right incomparability `¬ α ≤ γ` in a diamond `(δ, α, γ, β)`. -/
lemma not_le_right (h : IsInfDiamond δ α γ β) : ¬ α ≤ γ :=
  h.1

/-- Right-left incomparability `¬ γ ≤ α` in a diamond `(δ, α, γ, β)`. -/
lemma not_le_left (h : IsInfDiamond δ α γ β) : ¬ γ ≤ α :=
  h.2.1

/-- Upper bound `α ≤ δ` in a diamond `(δ, α, γ, β)`. -/
lemma left_le_top (h : IsInfDiamond δ α γ β) : α ≤ δ :=
  h.2.2.1

/-- Upper bound `γ ≤ δ` in a diamond `(δ, α, γ, β)`. -/
lemma right_le_top (h : IsInfDiamond δ α γ β) : γ ≤ δ :=
  h.2.2.2.1

/-- Meet identity `α ⊓ γ = β` in a diamond `(δ, α, γ, β)`. -/
lemma inf_eq (h : IsInfDiamond δ α γ β) : α ⊓ γ = β :=
  h.2.2.2.2

/-- Symmetry of a diamond in `α` and `γ`. -/
theorem symm (h : IsInfDiamond δ α γ β) : IsInfDiamond δ γ α β :=
  ⟨h.not_le_left, h.not_le_right, h.right_le_top, h.left_le_top, inf_comm γ α ▸ h.inf_eq⟩

/-- In a diamond `(δ, α, γ, β)`, the bottom element satisfies `β < α`. -/
lemma lt_left (h : IsInfDiamond δ α γ β) : β < α :=
  lt_of_le_of_ne (h.inf_eq ▸ inf_le_left)
    fun heq ↦ h.not_le_right (inf_eq_left.mp (h.inf_eq.trans heq))

/-- In a diamond `(δ, α, γ, β)`, the bottom element satisfies `β < γ`. -/
lemma lt_right (h : IsInfDiamond δ α γ β) : β < γ :=
  h.symm.lt_left

/-- In a diamond `(δ, α, γ, β)`, the left element satisfies `α < δ`. -/
lemma left_lt_top (h : IsInfDiamond δ α γ β) : α < δ :=
  lt_of_le_of_ne h.left_le_top fun heq ↦ h.not_le_left (heq ▸ h.right_le_top)

/-- In a diamond `(δ, α, γ, β)`, the right element satisfies `γ < δ`. -/
lemma right_lt_top (h : IsInfDiamond δ α γ β) : γ < δ :=
  h.symm.left_lt_top

/-- In a diamond `(δ, α, γ, β)`, the bottom element satisfies `β < δ`. -/
lemma bot_lt_top (h : IsInfDiamond δ α γ β) : β < δ :=
  h.lt_left.trans h.left_lt_top

/-- Meet-embeddings preserve diamonds. -/
theorem map (h : IsInfDiamond δ α γ β) (f : Y ↪ₘ Z) : IsInfDiamond (f δ) (f α) (f γ) (f β) :=
  ⟨mt f.map_le_map_iff.mp h.not_le_right, mt f.map_le_map_iff.mp h.not_le_left,
    f.map_le_map_iff.mpr h.left_le_top, f.map_le_map_iff.mpr h.right_le_top,
    (map_inf f α γ).symm.trans (congr_arg f h.inf_eq)⟩

end IsInfDiamond

/-- Positive nontrivial witness for `IsInfDiamond` in `Bool × Bool`. -/
theorem isInfDiamond_bool_prod :
    IsInfDiamond (true, true) (true, false) (false, true) (false, false) := by
  rw [isInfDiamond_iff]
  decide

/-- Negative nontrivial witness for `IsInfDiamond` in `ℚ`. -/
theorem not_isInfDiamond_rat (δ α γ β : ℚ) : ¬ IsInfDiamond δ α γ β :=
  fun h ↦ (le_total α γ).elim h.not_le_right h.not_le_left

/-- A meet-semilattice `Y` *has a diamond* if it contains four elements forming a diamond. -/
def HasInfDiamond (Y : Type*) [SemilatticeInf Y] : Prop :=
  ∃ δ α γ β : Y, IsInfDiamond δ α γ β

/-- Characterization of `HasInfDiamond`. -/
lemma hasInfDiamond_iff {Y : Type*} [SemilatticeInf Y] :
    HasInfDiamond Y ↔ ∃ δ α γ β : Y, IsInfDiamond δ α γ β :=
  Iff.rfl

/-- Positive nontrivial witness: `Bool × Bool` has a diamond. -/
theorem hasInfDiamond_bool_prod : HasInfDiamond (Bool × Bool) :=
  hasInfDiamond_iff.mpr ⟨_, _, _, _, isInfDiamond_bool_prod⟩

private lemma not_hasInfDiamond_of_linearOrder (M : Type*) [LinearOrder M] : ¬ HasInfDiamond M :=
  fun ⟨_, α, γ, _, h⟩ ↦ (le_total α γ).elim h.not_le_right h.not_le_left

/-- Negative nontrivial witness: `ℚ` contains no diamond. -/
theorem not_hasInfDiamond_rat : ¬ HasInfDiamond ℚ :=
  not_hasInfDiamond_of_linearOrder ℚ

/-- Order-isomorphic meet-semilattices have diamonds simultaneously. -/
theorem OrderIso.hasInfDiamond_iff {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z]
    (e : Y ≃o Z) : HasInfDiamond Y ↔ HasInfDiamond Z :=
  ⟨fun ⟨δ, α, γ, β, h⟩ ↦ ⟨e δ, e α, e γ, e β, h.map e.toInfEmbedding⟩,
    fun ⟨δ, α, γ, β, h⟩ ↦ ⟨e.symm δ, e.symm α, e.symm γ, e.symm β, h.map e.symm.toInfEmbedding⟩⟩

/-- Every universal homogeneous meet-semilattice contains a diamond. -/
theorem IsUniversalHomogeneousSemilattice.hasInfDiamond {U : Type*} [SemilatticeInf U]
    (hU : IsUniversalHomogeneousSemilattice U) : HasInfDiamond U :=
  let ⟨f⟩ := hU.nonempty_infEmbedding (Bool × Bool)
  ⟨_, _, _, _, isInfDiamond_bool_prod.map f⟩

/-- Negative nontrivial witness: `ℚ` is not a universal homogeneous meet-semilattice. -/
theorem not_isUniversalHomogeneousSemilattice_rat : ¬ IsUniversalHomogeneousSemilattice ℚ :=
  fun h ↦ not_hasInfDiamond_rat h.hasInfDiamond

/-- Nonlinear meet-semilattice in which every principal ideal `Set.Iic δ` is a chain. -/
def IsSemilinearOrder (Y : Type*) [SemilatticeInf Y] : Prop :=
  (∃ α γ : Y, ¬ α ≤ γ ∧ ¬ γ ≤ α) ∧ ∀ ⦃δ α γ : Y⦄, α ≤ δ → γ ≤ δ → α ≤ γ ∨ γ ≤ α

/-- Characterization of `IsSemilinearOrder`. -/
lemma isSemilinearOrder_iff {Y : Type*} [SemilatticeInf Y] :
    IsSemilinearOrder Y ↔
      (∃ α γ : Y, ¬ α ≤ γ ∧ ¬ γ ≤ α) ∧ ∀ ⦃δ α γ : Y⦄, α ≤ δ → γ ≤ δ → α ≤ γ ∨ γ ≤ α :=
  Iff.rfl

/-- Every semilinear order contains a pair of incomparable elements. -/
lemma IsSemilinearOrder.exists_incomparable {Y : Type*} [SemilatticeInf Y]
    (h : IsSemilinearOrder Y) : ∃ α γ : Y, ¬ α ≤ γ ∧ ¬ γ ≤ α :=
  h.1

/-- Any two elements below a common upper bound in a semilinear order are comparable. -/
lemma IsSemilinearOrder.le_or_ge_of_le_of_le {Y : Type*} [SemilatticeInf Y]
    (h : IsSemilinearOrder Y) {δ α γ : Y} (hα : α ≤ δ) (hγ : γ ≤ δ) : α ≤ γ ∨ γ ≤ α :=
  h.2 hα hγ

/-- `IsSemilinearOrder Y` holds iff `Y` has incomparable elements and no diamond. -/
theorem isSemilinearOrder_iff_not_hasInfDiamond {Y : Type*} [SemilatticeInf Y] :
    IsSemilinearOrder Y ↔ (∃ α γ : Y, ¬ α ≤ γ ∧ ¬ γ ≤ α) ∧ ¬ HasInfDiamond Y := by
  refine ⟨fun ⟨hinc, hlin⟩ ↦ ⟨hinc, fun ⟨δ, α, γ, _, h⟩ ↦
    (hlin h.left_le_top h.right_le_top).elim h.not_le_right h.not_le_left⟩,
    fun ⟨hinc, hnoD⟩ ↦ ⟨hinc, fun δ α γ hα hγ ↦ ?_⟩⟩
  by_contra h
  push Not at h
  exact hnoD ⟨δ, α, γ, α ⊓ γ, h.1, h.2, hα, hγ, rfl⟩

/-- Every principal ideal `Set.Iic δ` of a semilinear order is a chain. -/
theorem IsSemilinearOrder.isChain_Iic {Y : Type*} [SemilatticeInf Y]
    (h : IsSemilinearOrder Y) (δ : Y) : IsChain (· ≤ ·) (Iic δ) :=
  fun _ hα _ hγ _ ↦ h.le_or_ge_of_le_of_le hα hγ

/-- Three-element vee `{∅, {0}, {1}}` in `Finset (Fin 2)` as a `SubsemilatticeInf`. -/
@[expose]
def veeSubsemilattice : SubsemilatticeInf (Finset (Fin 2)) :=
  ⟨{s : Finset (Fin 2) | s.card ≤ 1},
    fun _ hs _ _ ↦ (Finset.card_le_card Finset.inter_subset_left).trans hs⟩

/-- Carrier set of `veeSubsemilattice` is `{s : Finset (Fin 2) | s.card ≤ 1}`. -/
@[simp, norm_cast, grind =]
lemma coe_veeSubsemilattice :
    (veeSubsemilattice : Set (Finset (Fin 2))) = {s : Finset (Fin 2) | s.card ≤ 1} :=
  rfl

/-- Membership in `veeSubsemilattice` holds iff `s.card ≤ 1`. -/
@[simp, grind =]
lemma mem_veeSubsemilattice {s : Finset (Fin 2)} :
    s ∈ veeSubsemilattice ↔ s.card ≤ 1 :=
  Iff.rfl

/-- Explicit enumeration `(veeSubsemilattice : Set (Finset (Fin 2))) = {∅, {0}, {1}}`. -/
theorem coe_veeSubsemilattice_eq :
    (veeSubsemilattice : Set (Finset (Fin 2))) = {∅, {0}, {1}} := by
  ext s
  simp only [SetLike.mem_coe, mem_veeSubsemilattice, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hs ↦ ?_, by rintro (rfl | rfl | rfl) <;> simp⟩
  rcases Finset.card_le_one_iff_subset_singleton.mp hs with ⟨⟨_ | _ | n, hn⟩, hx⟩
  · rcases Finset.subset_singleton_iff.mp hx with rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl)]
  · rcases Finset.subset_singleton_iff.mp hx with rfl | rfl
    exacts [.inl rfl, .inr (.inr rfl)]
  · omega

namespace SubsemilatticeInf

/-- `veeSubsemilattice` is nontrivial. -/
instance instNontrivialVeeSubsemilattice : Nontrivial veeSubsemilattice :=
  ⟨⟨{0}, mem_veeSubsemilattice.mpr (Finset.card_singleton 0).le⟩,
    ⟨{1}, mem_veeSubsemilattice.mpr (Finset.card_singleton 1).le⟩,
    fun h ↦ Fin.zero_ne_one (Finset.singleton_injective (Subtype.ext_iff.mp h))⟩

end SubsemilatticeInf

/-- Positive nontrivial witness: `veeSubsemilattice` is a semilinear order. -/
theorem isSemilinearOrder_veeSubsemilattice : IsSemilinearOrder veeSubsemilattice := by
  rw [isSemilinearOrder_iff]
  refine ⟨⟨⟨{0}, mem_veeSubsemilattice.mpr (Finset.card_singleton 0).le⟩,
    ⟨{1}, mem_veeSubsemilattice.mpr (Finset.card_singleton 1).le⟩,
    fun h ↦ Fin.zero_ne_one (Finset.mem_singleton.mp (h (Finset.mem_singleton_self 0))),
    fun h ↦ Fin.zero_ne_one (Finset.mem_singleton.mp (h (Finset.mem_singleton_self 1))).symm⟩, ?_⟩
  rintro ⟨u, hu⟩ ⟨s, _⟩ ⟨t, _⟩ hsu htu
  rw [← Subtype.coe_le_coe] at hsu htu ⊢
  by_cases hs : s = ∅
  · exact .inl (hs ▸ Finset.empty_subset t)
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hu_eq : u = {x} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hsu hx, fun y hy ↦ Finset.card_le_one.mp hu y hy x (hsu hx)⟩
    have hs_eq : s = {x} :=
      Finset.Subset.antisymm (hu_eq ▸ hsu) (Finset.singleton_subset_iff.mpr hx)
    exact .inr (hs_eq.symm ▸ hu_eq ▸ htu)

private lemma not_isSemilinearOrder_of_linearOrder (M : Type*) [LinearOrder M] :
    ¬ IsSemilinearOrder M :=
  fun ⟨⟨α, γ, h₁, h₂⟩, _⟩ ↦ (le_total α γ).elim h₁ h₂

/-- Negative nontrivial witness: `ℚ` is not a semilinear order. -/
theorem not_isSemilinearOrder_rat : ¬ IsSemilinearOrder ℚ :=
  not_isSemilinearOrder_of_linearOrder ℚ

/-- Negative nontrivial witness: `Bool × Bool` is not a semilinear order. -/
theorem not_isSemilinearOrder_bool_prod : ¬ IsSemilinearOrder (Bool × Bool) :=
  fun h ↦ (isSemilinearOrder_iff_not_hasInfDiamond.mp h).2 hasInfDiamond_bool_prod

/-- Order-isomorphic meet-semilattices are semilinear orders simultaneously. -/
theorem OrderIso.isSemilinearOrder_iff {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z]
    (e : Y ≃o Z) : IsSemilinearOrder Y ↔ IsSemilinearOrder Z := by
  rw [isSemilinearOrder_iff_not_hasInfDiamond, isSemilinearOrder_iff_not_hasInfDiamond,
    OrderIso.hasInfDiamond_iff e]
  exact and_congr ⟨fun ⟨α, γ, h₁, h₂⟩ ↦ ⟨e α, e γ, mt e.le_iff_le.mp h₁, mt e.le_iff_le.mp h₂⟩,
    fun ⟨α, γ, h₁, h₂⟩ ↦ ⟨e.symm α, e.symm γ, mt e.symm.le_iff_le.mp h₁,
      mt e.symm.le_iff_le.mp h₂⟩⟩ Iff.rfl

end SemilinearOrders

section DrosteKuskeTrussClassification

open Set

namespace SubsemilatticeInf

/-- Sub-meet-semilattice `{bot, top} ∪ range b` of a bounded `m`-claw `b`. -/
@[expose]
def ofClawTop {Y : Type*} [SemilatticeInf Y] {m : ℕ} {bot top : Y}
    (b : Fin m → Y) (hbot : ∀ i, bot < b i) (htop : ∀ i, b i < top)
    (horth : ∀ i j, i ≠ j → b i ⊓ b j = bot) (hbt : bot < top) : SubsemilatticeInf Y :=
  ⟨insert bot (insert top (range b)), fun x hx y hy ↦ by
    rcases hx with hx | hx | ⟨i, hx⟩ <;> rcases hy with hy | hy | ⟨j, hy⟩
    exacts [by rw [hx, hy]; exact .inl (inf_idem bot),
      by rw [hx, hy]; exact .inl (inf_eq_left.mpr hbt.le),
      by rw [hx, ← hy]; exact .inl (inf_eq_left.mpr (hbot j).le),
      by rw [hx, hy]; exact .inl (inf_eq_right.mpr hbt.le),
      by rw [hx, hy]; exact .inr (.inl (inf_idem top)),
      by rw [hx, ← hy]; exact .inr (.inr ⟨j, (inf_eq_right.mpr (htop j).le).symm⟩),
      by rw [← hx, hy]; exact .inl (inf_eq_right.mpr (hbot i).le),
      by rw [← hx, hy]; exact .inr (.inr ⟨i, (inf_eq_left.mpr (htop i).le).symm⟩),
      by
        rw [← hx, ← hy]
        exact if hij : i = j then .inr (.inr ⟨i, hij ▸ (inf_idem (b i)).symm⟩)
          else .inl (horth i j hij)]⟩

/-- Carrier set of `SubsemilatticeInf.ofClawTop` is `insert bot (insert top (range b))`. -/
@[simp, norm_cast, grind =]
lemma coe_ofClawTop {Y : Type*} [SemilatticeInf Y] {m : ℕ} {bot top : Y}
    (b : Fin m → Y) (hbot : ∀ i, bot < b i) (htop : ∀ i, b i < top)
    (horth : ∀ i j, i ≠ j → b i ⊓ b j = bot) (hbt : bot < top) :
    (ofClawTop b hbot htop horth hbt : Set Y) = insert bot (insert top (range b)) :=
  rfl

/-- Membership characterization for `SubsemilatticeInf.ofClawTop`. -/
@[simp, grind =]
lemma mem_ofClawTop {Y : Type*} [SemilatticeInf Y] {m : ℕ} {bot top x : Y}
    (b : Fin m → Y) (hbot : ∀ i, bot < b i) (htop : ∀ i, b i < top)
    (horth : ∀ i j, i ≠ j → b i ⊓ b j = bot) (hbt : bot < top) :
    x ∈ ofClawTop b hbot htop horth hbt ↔ x = bot ∨ x = top ∨ ∃ i, b i = x := by
  rw [← SetLike.mem_coe, coe_ofClawTop, mem_insert_iff, mem_insert_iff, mem_range]

/-- The bounded `m`-claw sub-meet-semilattice `SubsemilatticeInf.ofClawTop` is finite. -/
instance instFiniteOfClawTop {Y : Type*} [SemilatticeInf Y] {m : ℕ} {bot top : Y}
    (b : Fin m → Y) (hbot : ∀ i, bot < b i) (htop : ∀ i, b i < top)
    (horth : ∀ i j, i ≠ j → b i ⊓ b j = bot) (hbt : bot < top) :
    Finite (ofClawTop b hbot htop horth hbt) :=
  (((finite_range b).insert top).insert bot).to_subtype

end SubsemilatticeInf

namespace IsHomogeneousSemilattice

variable {Y : Type*} [SemilatticeInf Y]

private noncomputable def clawPermFun {m : ℕ} {bot top : Y} {b : Fin m → Y}
    {hbot : ∀ i, bot < b i} {htop : ∀ i, b i < top}
    {horth : ∀ i j, i ≠ j → b i ⊓ b j = bot} {hbt : bot < top}
    (σ : Equiv.Perm (Fin m)) (x : SubsemilatticeInf.ofClawTop b hbot htop horth hbt) :
    SubsemilatticeInf.ofClawTop b hbot htop horth hbt := by
  classical
  exact if hx_bot : x.1 = bot then ⟨bot, .inl rfl⟩
    else if hx_top : x.1 = top then ⟨top, .inr (.inl rfl)⟩
    else ⟨b (σ (Classical.choose (x.2.resolve_left hx_bot |>.resolve_left hx_top))),
      .inr (.inr (mem_range_self _))⟩

private lemma clawPermFun_bot {m : ℕ} {bot top : Y} {b : Fin m → Y}
    {hbot : ∀ i, bot < b i} {htop : ∀ i, b i < top}
    {horth : ∀ i j, i ≠ j → b i ⊓ b j = bot} {hbt : bot < top}
    (σ : Equiv.Perm (Fin m)) {x : SubsemilatticeInf.ofClawTop b hbot htop horth hbt}
    (hx : x.1 = bot) : (clawPermFun σ x : Y) = bot := by
  simp [clawPermFun, hx]

private lemma clawPermFun_top {m : ℕ} {bot top : Y} {b : Fin m → Y}
    {hbot : ∀ i, bot < b i} {htop : ∀ i, b i < top}
    {horth : ∀ i j, i ≠ j → b i ⊓ b j = bot} {hbt : bot < top}
    (σ : Equiv.Perm (Fin m)) {x : SubsemilatticeInf.ofClawTop b hbot htop horth hbt}
    (hx : x.1 = top) : (clawPermFun σ x : Y) = top := by
  simp [clawPermFun, hx, hbt.ne']

private lemma clawPermFun_atom {m : ℕ} {bot top : Y} {b : Fin m → Y}
    {hbot : ∀ i, bot < b i} {htop : ∀ i, b i < top}
    {horth : ∀ i j, i ≠ j → b i ⊓ b j = bot} {hbt : bot < top}
    (hinj : Function.Injective b) (σ : Equiv.Perm (Fin m)) (i : Fin m)
    {x : SubsemilatticeInf.ofClawTop b hbot htop horth hbt} (hx : x.1 = b i) :
    (clawPermFun σ x : Y) = b (σ i) := by
  simp only [clawPermFun, hx, (hbot i).ne', (htop i).ne, ↓reduceDIte]
  exact congrArg (b ∘ σ) (hinj (Classical.choose_spec (⟨i, rfl⟩ : b i ∈ range b)))

/-- Every permutation `π` of the coatoms of a bounded `m`-claw `{bot, top} ∪ range b` in a
homogeneous meet-semilattice extends to a global automorphism fixing `bot` and `top`. -/
theorem exists_orderIso_perm_claw (hY : IsHomogeneousSemilattice Y) {m : ℕ} {bot top : Y}
    (b : Fin m → Y) (hbot : ∀ i, bot < b i) (htop : ∀ i, b i < top)
    (horth : ∀ i j, i ≠ j → b i ⊓ b j = bot) (hbt : bot < top) (π : Equiv.Perm (Fin m)) :
    ∃ τ : Y ≃o Y, τ bot = bot ∧ τ top = top ∧ ∀ i : Fin m, τ (b i) = b (π i) := by
  classical
  let S := SubsemilatticeInf.ofClawTop b hbot htop horth hbt
  -- Step 1: Verify atom injectivity, antichain comparability, and global bounds on `S`.
  have hinj : Function.Injective b := fun i j hij ↦ by
    by_contra hne
    exact (hbot j).ne' ((inf_idem (b j)).symm.trans (hij ▸ horth i j hne))
  have hb_le_iff : ∀ i j : Fin m, b i ≤ b j ↔ i = j := fun i j ↦
    ⟨fun hle ↦ by
      by_contra hne
      exact (hbot i).ne' ((inf_eq_left.mpr hle).symm.trans (horth i j hne)),
      fun h ↦ h ▸ le_rfl⟩
  have hle_all : ∀ x : S, bot ≤ x.1 ∧ x.1 ≤ top := by
    rintro ⟨x, hx | hx | ⟨i, hx⟩⟩
    exacts [⟨hx.ge, hx ▸ hbt.le⟩, ⟨hx ▸ hbt.le, hx.le⟩, ⟨hx ▸ (hbot i).le, hx ▸ (htop i).le⟩]
  -- Step 2: Check inverse and monotonicity laws for `clawPermFun`.
  have hinv : ∀ (σ : Equiv.Perm (Fin m)) (x : S), clawPermFun σ.symm (clawPermFun σ x) = x :=
    fun σ x ↦ Subtype.ext (by
      rcases x.2 with hx | hx | ⟨i, hx⟩
      · rw [clawPermFun_bot σ.symm (clawPermFun_bot σ hx), hx]
      · rw [clawPermFun_top σ.symm (clawPermFun_top σ hx), hx]
      · rw [clawPermFun_atom hinj σ.symm (σ i) (clawPermFun_atom hinj σ i hx.symm),
          σ.symm_apply_apply, hx])
  have hmono : ∀ σ : Equiv.Perm (Fin m), Monotone (clawPermFun (hbot := hbot) (htop := htop)
      (horth := horth) (hbt := hbt) σ) := fun σ x y hxy ↦ by
    rw [← Subtype.coe_le_coe] at hxy ⊢
    rcases x.2 with hx | hx | ⟨i, hx⟩
    · rw [clawPermFun_bot σ hx]
      exact (hle_all _).1
    · rw [hx] at hxy
      rw [clawPermFun_top σ hx, clawPermFun_top σ (le_antisymm (hle_all y).2 hxy)]
    · rcases y.2 with hy | hy | ⟨j, hy⟩
      · rw [← hx, hy] at hxy
        exact False.elim ((hbot i).not_ge hxy)
      · rw [clawPermFun_atom hinj σ i hx.symm, clawPermFun_top σ hy]
        exact (htop (σ i)).le
      · rw [← hx, ← hy] at hxy
        rw [clawPermFun_atom hinj σ i hx.symm, clawPermFun_atom hinj σ j hy.symm,
          (hb_le_iff i j).mp hxy]
  -- Step 3: Build the finite automorphism on `S` and extend globally by homogeneity.
  let φ : S ≃o S := _root_.OrderIso.ofHomInv ⟨clawPermFun π, hmono π⟩
    ⟨clawPermFun π.symm, hmono π.symm⟩ (OrderHom.ext _ _ (funext (hinv π.symm)))
    (OrderHom.ext _ _ (funext (hinv π)))
  obtain ⟨τ, hτ⟩ := hY S S φ
  exact ⟨τ, (hτ ⟨bot, .inl rfl⟩).trans (clawPermFun_bot π rfl),
    (hτ ⟨top, .inr (.inl rfl)⟩).trans (clawPermFun_top π rfl),
    fun i ↦ (hτ ⟨b i, .inr (.inr ⟨i, rfl⟩)⟩).trans (clawPermFun_atom hinj π i rfl)⟩

/-- A homogeneous meet-semilattice with a diamond is upward-directed. -/
theorem exists_ge_ge_of_hasInfDiamond (hY : IsHomogeneousSemilattice Y) (hD : HasInfDiamond Y)
    (x y : Y) : ∃ z : Y, x ≤ z ∧ y ≤ z := by
  by_cases hxy : x ≤ y
  · exact ⟨y, hxy, le_rfl⟩
  by_cases hyx : y ≤ x
  · exact ⟨x, le_rfl, hyx⟩
  obtain ⟨δ, α, γ, _, h⟩ := hD
  obtain ⟨σ, hσα, hσγ⟩ := hY.exists_orderIso_of_incomparable h.not_le_right h.not_le_left hxy hyx
  exact ⟨σ δ, hσα ▸ σ.le_iff_le.mpr h.left_le_top, hσγ ▸ σ.le_iff_le.mpr h.right_le_top⟩

private lemma claw_succ_orth {m : ℕ} {bot : Y} {b : Fin (m + 2) → Y} {u v : Y}
    (hbot : ∀ i, bot < b i) (horth : ∀ i j, i ≠ j → b i ⊓ b j = bot)
    (hu_bot : bot < u) (hv_bot : bot < v) (hu_b0 : u < b 0) (hv_b0 : v < b 0)
    (huv : u ⊓ v = bot) :
    let b' : Fin (m + 3) → Y := Fin.cons u (Fin.cons v (fun k : Fin (m + 1) ↦ b k.succ))
    ∀ i j : Fin (m + 3), i ≠ j → b' i ⊓ b' j = bot := by
  intro b' i j
  revert j
  refine Fin.cases ?_ (Fin.cases ?_ fun i' ↦ ?_) i
  · refine Fin.cases (fun h ↦ False.elim (h rfl)) (Fin.cases (fun _ ↦ huv) fun j' _ ↦ ?_)
    exact le_antisymm
      ((inf_le_inf_right _ hu_b0.le).trans (horth 0 j'.succ (Fin.succ_ne_zero j').symm).le)
      (le_inf hu_bot.le (hbot j'.succ).le)
  · refine Fin.cases (fun _ ↦ inf_comm v u ▸ huv)
      (Fin.cases (fun h ↦ False.elim (h rfl)) fun j' _ ↦ ?_)
    exact le_antisymm
      ((inf_le_inf_right _ hv_b0.le).trans (horth 0 j'.succ (Fin.succ_ne_zero j').symm).le)
      (le_inf hv_bot.le (hbot j'.succ).le)
  · refine Fin.cases (fun _ ↦ le_antisymm
        ((inf_le_inf_left _ hu_b0.le).trans (horth i'.succ 0 (Fin.succ_ne_zero i')).le)
        (le_inf (hbot i'.succ).le hu_bot.le))
      (Fin.cases (fun _ ↦ le_antisymm
        ((inf_le_inf_left _ hv_b0.le).trans (horth i'.succ 0 (Fin.succ_ne_zero i')).le)
        (le_inf (hbot i'.succ).le hv_bot.le))
        fun j' hij' ↦ horth i'.succ j'.succ fun h ↦ hij' (congr_arg Fin.succ h))

private lemma exists_claw_with_coatom (hY : IsHomogeneousSemilattice Y) (hD : HasInfDiamond Y)
    (m : ℕ) : ∃ (bot top D : Y) (b : Fin (m + 2) → Y),
      bot < top ∧ D < top ∧ (∀ i, bot < b i) ∧ (∀ i, b i < top) ∧
      (∀ i j, i ≠ j → b i ⊓ b j = bot) ∧ (∀ i : Fin (m + 1), b i.castSucc < D) ∧
      D ⊓ b (Fin.last (m + 1)) = bot := by
  obtain ⟨δ₀, α₀, γ₀, β₀, h₀⟩ := hD
  have : Nontrivial Y := ⟨⟨β₀, δ₀, h₀.bot_lt_top.ne⟩⟩
  have : DenselyOrdered Y := hY.denselyOrdered
  induction m with
  | zero =>
    obtain ⟨b₀, hβb₀, hb₀α⟩ := exists_between h₀.lt_left
    have horth₀ : b₀ ⊓ γ₀ = β₀ := le_antisymm
      ((inf_le_inf_right γ₀ hb₀α.le).trans h₀.inf_eq.le) (le_inf hβb₀.le h₀.lt_right.le)
    refine ⟨β₀, δ₀, α₀, ![b₀, γ₀], h₀.bot_lt_top, h₀.left_lt_top,
      Fin.cases hβb₀ (Fin.cases h₀.lt_right fun i ↦ Fin.elim0 i),
      Fin.cases (hb₀α.trans h₀.left_lt_top) (Fin.cases h₀.right_lt_top fun i ↦ Fin.elim0 i),
      ?_, Fin.cases hb₀α fun i ↦ Fin.elim0 i, h₀.inf_eq⟩
    exact Fin.cases (Fin.cases (fun h ↦ False.elim (h rfl))
        (Fin.cases (fun _ ↦ horth₀) fun k ↦ Fin.elim0 k))
      (Fin.cases (Fin.cases (fun _ ↦ inf_comm γ₀ b₀ ▸ horth₀)
        (Fin.cases (fun h ↦ False.elim (h rfl)) fun k ↦ Fin.elim0 k)) fun k ↦ Fin.elim0 k)
  | succ m ih =>
    obtain ⟨bot, top, D, b, hbt, hDt, hbot, htop, horth, hbD, hDb⟩ := ih
    obtain ⟨σ, hσβ, hσδ⟩ := hY.exists_orderIso_of_lt_of_lt h₀.bot_lt_top (hbot 0)
    let u := σ α₀
    let v := σ γ₀
    have hu_bot : bot < u := by simpa [u, hσβ] using σ.lt_iff_lt.mpr h₀.lt_left
    have hv_bot : bot < v := by simpa [v, hσβ] using σ.lt_iff_lt.mpr h₀.lt_right
    have hu_b0 : u < b 0 := by simpa [u, hσδ] using σ.lt_iff_lt.mpr h₀.left_lt_top
    have hv_b0 : v < b 0 := by simpa [v, hσδ] using σ.lt_iff_lt.mpr h₀.right_lt_top
    have huv : u ⊓ v = bot := by
      have h := _root_.OrderIso.map_inf σ α₀ γ₀
      rw [h₀.inf_eq, hσβ] at h
      exact h.symm
    let b' : Fin (m + 3) → Y := Fin.cons u (Fin.cons v (fun k : Fin (m + 1) ↦ b k.succ))
    refine ⟨bot, top, D, b', hbt, hDt,
      Fin.cases hu_bot (Fin.cases hv_bot fun k ↦ hbot k.succ),
      Fin.cases (hu_b0.trans (htop 0)) (Fin.cases (hv_b0.trans (htop 0)) fun k ↦ htop k.succ),
      claw_succ_orth hbot horth hu_bot hv_bot hu_b0 hv_b0 huv, ?_, ?_⟩
    · refine Fin.cases (hu_b0.trans (hbD 0)) (Fin.cases (hv_b0.trans (hbD 0)) fun k ↦ ?_)
      rw [show (k.succ.succ).castSucc = k.castSucc.succ.succ from Fin.ext rfl]
      dsimp only [b']
      rw [Fin.cons_succ, Fin.cons_succ, show k.castSucc.succ = k.succ.castSucc from Fin.ext rfl]
      exact hbD k.succ
    · rw [show (Fin.last (m + 2) : Fin (m + 3)) = ((Fin.last m).succ).succ from Fin.ext rfl]
      dsimp only [b']
      rw [Fin.cons_succ, Fin.cons_succ]
      rwa [show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext rfl]

/-- Every finite Boolean cube `Finset (Fin n)` embeds into a homogeneous diamond model. -/
theorem nonempty_finset_infEmbedding_of_hasInfDiamond (hY : IsHomogeneousSemilattice Y)
    (hD : HasInfDiamond Y) (n : ℕ) : Nonempty (Finset (Fin n) ↪ₘ Y) := by
  classical
  -- Step 1: Build an `(n + 2)`-claw with an internal coatom `D` and transpose `D` to all positions.
  obtain ⟨bot, top, D, b, hbt, _, hbot, htop, horth, hbD, hDb⟩ :=
    exists_claw_with_coatom hY hD n
  let L := Fin.last (n + 1)
  choose τ hτ_bot _ hτ_b using fun j : Fin (n + 2) ↦
    exists_orderIso_perm_claw hY b hbot htop horth hbt (Equiv.swap j L)
  let C : Fin (n + 2) → Y := fun j ↦ τ j D
  have hC_orth : ∀ j : Fin (n + 2), C j ⊓ b j = bot := fun j ↦ by
    have hbj : τ j (b L) = b j := by simpa [L] using hτ_b j L
    rw [← hbj, ← _root_.OrderIso.map_inf, hDb, hτ_bot j]
  have hb_lt_C : ∀ j k : Fin (n + 2), k ≠ j → b j < C k := fun j k hkj ↦ by
    let i := Equiv.swap k L j
    have hi_ne_L : i ≠ L := fun hiL ↦ hkj (by
      have h := congr_arg (Equiv.swap k L) hiL
      simpa [i, Equiv.swap_apply_self, Equiv.swap_apply_right] using h.symm)
    obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.mpr hi_ne_L
    have hτi : τ k (b i'.castSucc) = b j := by
      rw [hi', hτ_b k]
      simp [i]
    simpa [C, hτi] using (τ k).lt_iff_lt.mpr (hbD i')
  -- Step 2: Map `s : Finset (Fin (n + 2))` to `top ⊓ ⋂_{k ∉ s} C k` and verify meet preservation.
  let tSet : Finset (Fin (n + 2)) → Finset Y := fun s ↦ insert top ((Finset.univ \ s).image C)
  let gBig : Finset (Fin (n + 2)) → Y := fun s ↦ (tSet s).inf' (Finset.insert_nonempty _ _) id
  have hgBig_mono : ∀ ⦃s r : Finset (Fin (n + 2))⦄, s ⊆ r → gBig s ≤ gBig r := fun s r hsr ↦ by
    refine Finset.le_inf' _ _ fun y hy ↦ Finset.inf'_le id ?_
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact Finset.mem_insert_self _ _
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy'
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ k, fun hks ↦ (Finset.mem_sdiff.mp hk).2 (hsr hks)⟩, rfl⟩)
  have hgBig_inf : ∀ s r : Finset (Fin (n + 2)), gBig (s ∩ r) = gBig s ⊓ gBig r := fun s r ↦ by
    refine le_antisymm
      (le_inf (hgBig_mono Finset.inter_subset_left) (hgBig_mono Finset.inter_subset_right))
      (Finset.le_inf' _ _ fun y hy ↦ ?_)
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact inf_le_of_left_le (Finset.inf'_le id (Finset.mem_insert_self _ _))
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy'
      by_cases hks : k ∈ s
      · have hkr : k ∉ r := fun hr ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_inter.mpr ⟨hks, hr⟩)
        exact inf_le_of_right_le (Finset.inf'_le id (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkr⟩, rfl⟩)))
      · exact inf_le_of_left_le (Finset.inf'_le id (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hks⟩, rfl⟩)))
  -- Step 3: Separate subsets via the claw atoms `b j` and restrict to `Fin n`.
  have hgBig_inj : Function.Injective gBig := fun s r hsr ↦ by
    have hsub : ∀ u v : Finset (Fin (n + 2)), gBig u ≤ gBig v → u ⊆ v := fun u v huv j hju ↦ by
      by_contra hjv
      have hbj_le : b j ≤ gBig {j} := Finset.le_inf' _ _ fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (htop j).le
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy'
          exact (hb_lt_C j k (by simpa using (Finset.mem_sdiff.mp hk).2)).le
      have hbj_Cj : b j ≤ C j := (hbj_le.trans (hgBig_mono
        (Finset.singleton_subset_iff.mpr hju))).trans (huv.trans (Finset.inf'_le id
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjv⟩, rfl⟩))))
      exact (hbot j).ne' ((inf_eq_right.mpr hbj_Cj).symm.trans (hC_orth j))
    exact Finset.Subset.antisymm (hsub s r hsr.le) (hsub r s hsr.ge)
  exact ⟨(InfEmbedding.finsetMap (Fin.castLEEmb (Nat.le_add_right n 2))).trans
    ⟨gBig, hgBig_inf, hgBig_inj⟩⟩

/-- Every countable homogeneous meet-semilattice containing a diamond is universal. -/
theorem isUniversalHomogeneousSemilattice_of_hasInfDiamond [Countable Y]
    (hY : IsHomogeneousSemilattice Y) (hD : HasInfDiamond Y) :
    IsUniversalHomogeneousSemilattice Y := by
  classical
  have ⟨δ, _, _, _, _⟩ := hD
  refine ⟨inferInstance, ⟨δ⟩, hY, fun Z _ _ ↦ ?_⟩
  have : Fintype Z := Fintype.ofFinite Z
  exact ⟨((InfEmbedding.principalIdeal Z).trans (InfEmbedding.finsetMap
    (Fintype.equivFin Z).toEmbedding)).trans
      (nonempty_finset_infEmbedding_of_hasInfDiamond hY hD (Fintype.card Z)).some⟩

end IsHomogeneousSemilattice

/-- A countable homogeneous meet-semilattice is universal iff it contains a diamond. -/
theorem isUniversalHomogeneousSemilattice_iff_hasInfDiamond {Y : Type*} [SemilatticeInf Y]
    [Countable Y] (hY : IsHomogeneousSemilattice Y) :
    IsUniversalHomogeneousSemilattice Y ↔ HasInfDiamond Y :=
  ⟨fun h ↦ h.hasInfDiamond,
    fun h ↦ IsHomogeneousSemilattice.isUniversalHomogeneousSemilattice_of_hasInfDiamond hY h⟩

/-- Droste–Kuske–Truss trichotomy for countable nontrivial homogeneous meet-semilattices. -/
theorem droste_kuske_truss_classification {Y U : Type*} [SemilatticeInf Y] [Countable Y]
    [Nontrivial Y] [SemilatticeInf U] (hU : IsUniversalHomogeneousSemilattice U)
    (hY : IsHomogeneousSemilattice Y) :
    Nonempty (Y ≃o ℚ) ∨ IsSemilinearOrder Y ∨ Nonempty (Y ≃o U) := by
  classical
  by_cases hlin : ∀ α γ : Y, α ≤ γ ∨ γ ≤ α
  · refine .inl ?_
    let linY : LinearOrder Y :=
      { (inferInstance : SemilatticeInf Y).toPartialOrder with
        le_total := hlin, toDecidableLE := Classical.decRel _, min := (· ⊓ ·)
        min_def := fun a b ↦ by
          split_ifs with hab
          · exact inf_eq_left.mpr hab
          · exact inf_eq_right.mpr ((hlin a b).resolve_left hab) }
    exact @nonempty_orderIso_rat_of_countable_denseLinearOrder Y linY inferInstance
      hY.denselyOrdered hY.noMinOrder hY.noMaxOrder inferInstance
  · push Not at hlin
    exact if hD : HasInfDiamond Y then
      .inr (.inr ((IsHomogeneousSemilattice.isUniversalHomogeneousSemilattice_of_hasInfDiamond
        hY hD).nonempty_orderIso hU))
    else .inr (.inl (isSemilinearOrder_iff_not_hasInfDiamond.mpr ⟨hlin, hD⟩))

/-- Mutual exclusivity: no meet-semilattice order-isomorphic to `ℚ` is a semilinear order. -/
theorem not_orderIso_rat_and_isSemilinearOrder {Y : Type*} [SemilatticeInf Y] :
    ¬ (Nonempty (Y ≃o ℚ) ∧ IsSemilinearOrder Y) :=
  fun ⟨⟨e⟩, h⟩ ↦ not_isSemilinearOrder_rat ((OrderIso.isSemilinearOrder_iff e).mp h)

/-- Mutual exclusivity: no meet-semilattice order-isomorphic to `ℚ` is order-isomorphic to `U`. -/
theorem not_orderIso_rat_and_orderIso_universal {Y U : Type*} [SemilatticeInf Y]
    [SemilatticeInf U] (hU : IsUniversalHomogeneousSemilattice U) :
    ¬ (Nonempty (Y ≃o ℚ) ∧ Nonempty (Y ≃o U)) :=
  fun ⟨⟨eQ⟩, ⟨eU⟩⟩ ↦ not_hasInfDiamond_rat
    ((OrderIso.hasInfDiamond_iff eQ).mp ((OrderIso.hasInfDiamond_iff eU).mpr hU.hasInfDiamond))

/-- Mutual exclusivity: no semilinear order is order-isomorphic to `U`. -/
theorem not_isSemilinearOrder_and_orderIso_universal {Y U : Type*} [SemilatticeInf Y]
    [SemilatticeInf U] (hU : IsUniversalHomogeneousSemilattice U) :
    ¬ (IsSemilinearOrder Y ∧ Nonempty (Y ≃o U)) :=
  fun ⟨hS, ⟨eU⟩⟩ ↦ (isSemilinearOrder_iff_not_hasInfDiamond.mp hS).2
    ((OrderIso.hasInfDiamond_iff eU).mpr hU.hasInfDiamond)

end DrosteKuskeTrussClassification

-- Sanity checks exercising `droste_kuske_truss_classification` on `ℚ` and
-- `UniversalHomogeneousSemilattice`.
example :
    (Nonempty (ℚ ≃o ℚ) ∨ IsSemilinearOrder ℚ ∨
      Nonempty (ℚ ≃o UniversalHomogeneousSemilattice)) ∧
    ¬ (Nonempty (veeSubsemilattice ≃o ℚ) ∧ IsSemilinearOrder veeSubsemilattice) :=
  ⟨droste_kuske_truss_classification
      UniversalHomogeneousSemilattice.isUniversalHomogeneousSemilattice
      Rat.isHomogeneousSemilattice,
    not_orderIso_rat_and_isSemilinearOrder⟩

end PaperLib.Order.Lattice
