/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.ProductBilattice

/-!
# Antitone Polarity Relations and Galois-Closed Concept Pairs

Given two complete lattices $L_1$ and $L_2$, an **antitone polarity relation** (or **Birkhoff
polarity bilattice**) `PaperLib.ProductBilattice.IsPolarityRelation B` is a subset
$B \subseteq L_1 \times_{\preceq} L_2$ of the twisted product bilattice containing $\bot$ and
$\top$, downward hereditary in both coordinates, and closed under arbitrary suprema in each
coordinate at fixed value of the other coordinate.

This module develops right and left polar operators (`PaperLib.ProductBilattice.rightPolar`,
`PaperLib.ProductBilattice.leftPolar`), antitone polarity relations
(`PaperLib.ProductBilattice.IsPolarityRelation`) and their complete lower-cornered sublattice
structure, knowledge-meet closure, and polar Galois connection, Galois closure maps
(`PaperLib.ProductBilattice.polarPairLeft`, `PaperLib.ProductBilattice.polarPairRight`,
`PaperLib.ProductBilattice.polarClosure`), and the formal concept set
`PaperLib.ProductBilattice.closedPairs` ($\Omega_B$), including linear ordering over complete linear
orders and separation witnesses.

All definitions and results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProductBilattice.rightPolar`, `PaperLib.ProductBilattice.leftPolar`: right and left
  polar operators of a subset $B \subseteq L_1 \times_{\preceq} L_2$.
- `PaperLib.ProductBilattice.IsPolarityRelation`: antitone Birkhoff polarity relations.
- `PaperLib.ProductBilattice.polarPairLeft`, `PaperLib.ProductBilattice.polarPairRight`,
  `PaperLib.ProductBilattice.polarClosure`, `PaperLib.ProductBilattice.closedPairs`: Galois
  closure operators and the set $\Omega_B$ of Galois-closed concept pairs.

## Main results

- `PaperLib.ProductBilattice.IsPolarityRelation.isCompleteLowerCorneredSublattice`,
  `PaperLib.ProductBilattice.IsPolarityRelation.isLowerCorneredSublattice`,
  `PaperLib.ProductBilattice.IsPolarityRelation.klInf_mem`: complete lower-cornered sublattice and
  binary knowledge-meet closure of antitone polarity relations.
- `PaperLib.ProductBilattice.IsPolarityRelation.galoisConnection_rightPolar_leftPolar`: polar
  Galois connection induced by an antitone polarity relation.
- `PaperLib.ProductBilattice.IsPolarityRelation.le_total_of_mem_closedPairs_left`,
  `PaperLib.ProductBilattice.IsPolarityRelation.le_total_of_mem_closedPairs_right`: linear ordering
  of $\Omega_B$ when either factor is a complete linear order.

## References

- G. Birkhoff, *Lattice Theory*, Amer. Math. Soc. Colloq. Publ., Vol. **25**, American Mathematical
  Society, 1940.
- F. Bou, R. Jansana, and U. Rivieccio, *Varieties of interlaced bilattices*, Algebra Universalis
  **66** (2011), 115–141, `doi:10.1007/s00012-011-0151-2`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `ISBN 0-521-78451-4`, `doi:10.1017/cbo9780511809088`, `MR1902334`.

## Tags

polarity relation, Galois connection, formal concept, bilattice, lower-cornered sublattice
-/

public section

namespace PaperLib

namespace ProductBilattice

section PolarOperators

variable {L₁ L₂ : Type*}

/-- Right polar map $\varphi_B(p) = \sup \{q \in L_2 \mid \langle p, q \rangle \in B\}$. -/
@[expose] def rightPolar [SupSet L₂] (B : Set (ProductBilattice L₁ L₂)) (p : L₁) : L₂ :=
  sSup {q : L₂ | (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B}

/-- Left polar map $\psi_B(q) = \sup \{p \in L_1 \mid \langle p, q \rangle \in B\}$. -/
@[expose] def leftPolar [SupSet L₁] (B : Set (ProductBilattice L₁ L₂)) (q : L₂) : L₁ :=
  sSup {p : L₁ | (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B}

/-- Pointwise evaluation formula for `ProductBilattice.rightPolar`. -/
@[grind =] lemma rightPolar_apply [SupSet L₂] (B : Set (ProductBilattice L₁ L₂)) (p : L₁) :
    rightPolar B p = sSup {q : L₂ | (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B} := rfl

/-- Pointwise evaluation formula for `ProductBilattice.leftPolar`. -/
@[grind =] lemma leftPolar_apply [SupSet L₁] (B : Set (ProductBilattice L₁ L₂)) (q : L₂) :
    leftPolar B q = sSup {p : L₁ | (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B} := rfl

/-- Definitional unfolding of `ProductBilattice.rightPolar`. -/
lemma rightPolar_def [SupSet L₂] (B : Set (ProductBilattice L₁ L₂)) :
    rightPolar B = fun p ↦ sSup {q : L₂ | (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B} := rfl

/-- Definitional unfolding of `ProductBilattice.leftPolar`. -/
lemma leftPolar_def [SupSet L₁] (B : Set (ProductBilattice L₁ L₂)) :
    leftPolar B = fun q ↦ sSup {p : L₁ | (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B} := rfl

/-- If $\langle p, q \rangle \in B$, then $q \le \varphi_B(p)$. -/
lemma le_rightPolar_of_mem [CompleteLattice L₂] {B : Set (ProductBilattice L₁ L₂)}
    {p : L₁} {q : L₂} (h : (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B) : q ≤ rightPolar B p := le_sSup h

/-- If $\langle p, q \rangle \in B$, then $p \le \psi_B(q)$. -/
lemma le_leftPolar_of_mem [CompleteLattice L₁] {B : Set (ProductBilattice L₁ L₂)}
    {p : L₁} {q : L₂} (h : (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B) : p ≤ leftPolar B q := le_sSup h

/-- Upper-bound characterization of `ProductBilattice.rightPolar B p`. -/
lemma rightPolar_le_iff [CompleteLattice L₂] {B : Set (ProductBilattice L₁ L₂)} {p : L₁} {b : L₂} :
    rightPolar B p ≤ b ↔ ∀ q, (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B → q ≤ b := sSup_le_iff

/-- Upper-bound characterization of `ProductBilattice.leftPolar B q`. -/
lemma leftPolar_le_iff [CompleteLattice L₁] {B : Set (ProductBilattice L₁ L₂)} {q : L₂} {a : L₁} :
    leftPolar B q ≤ a ↔ ∀ p, (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B → p ≤ a := sSup_le_iff

/-- The right polar of the empty relation is constantly $\bot$. -/
@[simp, grind =] lemma rightPolar_empty [CompleteLattice L₂] (p : L₁) :
    rightPolar (∅ : Set (ProductBilattice L₁ L₂)) p = ⊥ := by simp [rightPolar]

/-- The left polar of the empty relation is constantly $\bot$. -/
@[simp, grind =] lemma leftPolar_empty [CompleteLattice L₁] (q : L₂) :
    leftPolar (∅ : Set (ProductBilattice L₁ L₂)) q = ⊥ := by simp [leftPolar]

/-- The right polar of `Set.univ` is constantly $\top$. -/
@[simp, grind =] lemma rightPolar_univ [CompleteLattice L₂] (p : L₁) :
    rightPolar (Set.univ : Set (ProductBilattice L₁ L₂)) p = ⊤ := by simp [rightPolar]

/-- The left polar of `Set.univ` is constantly $\top$. -/
@[simp, grind =] lemma leftPolar_univ [CompleteLattice L₁] (q : L₂) :
    leftPolar (Set.univ : Set (ProductBilattice L₁ L₂)) q = ⊤ := by simp [leftPolar]

end PolarOperators

section PolarityRelations

variable {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]

/-- A subset $B \subseteq L_1 \times_{\preceq} L_2$ of the twisted product bilattice of two
complete lattices is an **antitone polarity relation** (or **Birkhoff polarity bilattice**) if
$\bot, \top \in B$, $B$ is downward hereditary in both coordinates, and $B$ is closed under
arbitrary suprema in each coordinate at fixed value of the other coordinate. -/
@[expose] def IsPolarityRelation (B : Set (ProductBilattice L₁ L₂)) : Prop :=
  ⊥ ∈ B ∧ ⊤ ∈ B ∧
    (∀ ⦃p p' : L₁⦄ ⦃q q' : L₂⦄, p' ≤ p → q' ≤ q → ⟨p, q⟩ ∈ B → ⟨p', q'⟩ ∈ B) ∧
    (∀ ⦃S : Set L₁⦄ (q : L₂), (∀ p ∈ S, (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B) →
      ⟨sSup S, q⟩ ∈ B) ∧
    ∀ (p : L₁) ⦃T : Set L₂⦄, (∀ q ∈ T, (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B) →
      ⟨p, sSup T⟩ ∈ B

/-- Definitional unfolding of `ProductBilattice.IsPolarityRelation`. -/
lemma isPolarityRelation_iff {B : Set (ProductBilattice L₁ L₂)} :
    IsPolarityRelation B ↔
      ⊥ ∈ B ∧ ⊤ ∈ B ∧
        (∀ ⦃p p' : L₁⦄ ⦃q q' : L₂⦄, p' ≤ p → q' ≤ q → ⟨p, q⟩ ∈ B → ⟨p', q'⟩ ∈ B) ∧
        (∀ ⦃S : Set L₁⦄ (q : L₂), (∀ p ∈ S, (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B) →
          ⟨sSup S, q⟩ ∈ B) ∧
        ∀ (p : L₁) ⦃T : Set L₂⦄, (∀ q ∈ T, (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B) →
          ⟨p, sSup T⟩ ∈ B := Iff.rfl

/-- An antitone polarity relation contains $\bot$. -/
lemma IsPolarityRelation.bot_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsPolarityRelation B) :
    (⊥ : ProductBilattice L₁ L₂) ∈ B := hB.1

/-- An antitone polarity relation contains $\top$. -/
lemma IsPolarityRelation.top_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsPolarityRelation B) :
    (⊤ : ProductBilattice L₁ L₂) ∈ B := hB.2.1

/-- Downward heredity of an antitone polarity relation in both coordinates. -/
lemma IsPolarityRelation.mem_of_le {B : Set (ProductBilattice L₁ L₂)} (hB : IsPolarityRelation B)
    {p p' : L₁} {q q' : L₂} (hp : p' ≤ p) (hq : q' ≤ q) (h : ⟨p, q⟩ ∈ B) :
    ⟨p', q'⟩ ∈ B := hB.2.2.1 hp hq h

/-- Closure of an antitone polarity relation under arbitrary suprema in the first coordinate. -/
lemma IsPolarityRelation.sSup_fst_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {S : Set L₁} (q : L₂)
    (hS : ∀ p ∈ S, (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B) : ⟨sSup S, q⟩ ∈ B := hB.2.2.2.1 q hS

/-- Closure of an antitone polarity relation under arbitrary suprema in the second coordinate. -/
lemma IsPolarityRelation.sSup_snd_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p : L₁) {T : Set L₂}
    (hT : ∀ q ∈ T, (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B) : ⟨p, sSup T⟩ ∈ B := hB.2.2.2.2 p hT

/-- Every pair $\langle \bot, q \rangle$ belongs to an antitone polarity relation $B$. -/
lemma IsPolarityRelation.bot_fst_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (q : L₂) :
    (⟨⊥, q⟩ : ProductBilattice L₁ L₂) ∈ B := hB.mem_of_le le_rfl le_top hB.bot_mem

/-- Every pair $\langle p, \bot \rangle$ belongs to an antitone polarity relation $B$. -/
lemma IsPolarityRelation.bot_snd_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p : L₁) :
    (⟨p, ⊥⟩ : ProductBilattice L₁ L₂) ∈ B := hB.mem_of_le le_top le_rfl hB.top_mem

/-- The lower corner $\langle \bot, \bot \rangle$ belongs to any antitone polarity relation $B$. -/
lemma IsPolarityRelation.lowerCorner_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : (lowerCorner : ProductBilattice L₁ L₂) ∈ B := hB.bot_fst_mem ⊥

/-- Closure of an antitone polarity relation under indexed suprema in the first coordinate. -/
lemma IsPolarityRelation.iSup_fst_mem {ι : Sort*} {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p : ι → L₁) (q : L₂)
    (hp : ∀ i, (⟨p i, q⟩ : ProductBilattice L₁ L₂) ∈ B) : ⟨⨆ i, p i, q⟩ ∈ B := by
  rw [iSup]; exact hB.sSup_fst_mem q (by rintro _ ⟨i, rfl⟩; exact hp i)

/-- Closure of an antitone polarity relation under indexed suprema in the second coordinate. -/
lemma IsPolarityRelation.iSup_snd_mem {ι : Sort*} {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p : L₁) (q : ι → L₂)
    (hq : ∀ j, (⟨p, q j⟩ : ProductBilattice L₁ L₂) ∈ B) : ⟨p, ⨆ j, q j⟩ ∈ B := by
  rw [iSup]; exact hB.sSup_snd_mem p (by rintro _ ⟨j, rfl⟩; exact hq j)

/-- Constructor for `IsPolarityRelation` from indexed join closure on `Subtype` families. -/
lemma IsPolarityRelation.of_iSup {B : Set (ProductBilattice L₁ L₂)}
    (hbot : (⊥ : ProductBilattice L₁ L₂) ∈ B) (htop : (⊤ : ProductBilattice L₁ L₂) ∈ B)
    (hdown : ∀ ⦃p p' : L₁⦄ ⦃q q' : L₂⦄, p' ≤ p → q' ≤ q → ⟨p, q⟩ ∈ B → ⟨p', q'⟩ ∈ B)
    (hiSup₁ : ∀ (S : Set L₁) (p : ↥S → L₁) (q : L₂),
      (∀ i, (⟨p i, q⟩ : ProductBilattice L₁ L₂) ∈ B) → ⟨⨆ i, p i, q⟩ ∈ B)
    (hiSup₂ : ∀ (p : L₁) (T : Set L₂) (q : ↥T → L₂),
      (∀ j, (⟨p, q j⟩ : ProductBilattice L₁ L₂) ∈ B) → ⟨p, ⨆ j, q j⟩ ∈ B) :
    IsPolarityRelation B := by
  refine ⟨hbot, htop, hdown, fun S q hS ↦ ?_, fun p T hT ↦ ?_⟩
  · rw [sSup_eq_iSup']; exact hiSup₁ S Subtype.val q fun ⟨x, hx⟩ ↦ hS x hx
  · rw [sSup_eq_iSup']; exact hiSup₂ p T Subtype.val fun ⟨y, hy⟩ ↦ hT y hy

/-- Every antitone polarity relation is a complete lower-cornered sublattice of
`ProductBilattice L₁ L₂`. -/
theorem IsPolarityRelation.isCompleteLowerCorneredSublattice {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : IsCompleteLowerCorneredSublattice B := by
  refine ⟨hB.lowerCorner_mem, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · rw [sSup_def]; refine hB.sSup_fst_mem _ ?_
    rintro _ ⟨x, hx, rfl⟩; exact hB.mem_of_le le_rfl (sInf_le ⟨x, hx, rfl⟩) (hS hx)
  · rw [sInf_def]; refine hB.sSup_snd_mem _ ?_
    rintro _ ⟨x, hx, rfl⟩; exact hB.mem_of_le (sInf_le ⟨x, hx, rfl⟩) le_rfl (hS hx)

/-- Every antitone polarity relation is a lower-cornered sublattice of
`ProductBilattice L₁ L₂`. -/
theorem IsPolarityRelation.isLowerCorneredSublattice {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : IsLowerCorneredSublattice B :=
  hB.isCompleteLowerCorneredSublattice.isLowerCorneredSublattice

/-- Closure of an antitone polarity relation under binary knowledge meet `klInf`. -/
lemma IsPolarityRelation.klInf_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (_hy : y ∈ B) :
    klInf x y ∈ B :=
  hB.mem_of_le inf_le_left inf_le_left hx

/-- The full carrier `Set.univ` is an antitone polarity relation on `ProductBilattice L₁ L₂`. -/
lemma isPolarityRelation_univ : IsPolarityRelation (Set.univ : Set (ProductBilattice L₁ L₂)) :=
  ⟨trivial, trivial, fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- The intersection of two antitone polarity relations is an antitone polarity relation. -/
lemma IsPolarityRelation.inter {B₁ B₂ : Set (ProductBilattice L₁ L₂)}
    (h₁ : IsPolarityRelation B₁) (h₂ : IsPolarityRelation B₂) : IsPolarityRelation (B₁ ∩ B₂) :=
  ⟨⟨h₁.bot_mem, h₂.bot_mem⟩, ⟨h₁.top_mem, h₂.top_mem⟩,
    fun _ _ _ _ hp hq h ↦ ⟨h₁.mem_of_le hp hq h.1, h₂.mem_of_le hp hq h.2⟩,
    fun _ q hS ↦ ⟨h₁.sSup_fst_mem q fun p hp ↦ (hS p hp).1,
      h₂.sSup_fst_mem q fun p hp ↦ (hS p hp).2⟩,
    fun p _ hT ↦ ⟨h₁.sSup_snd_mem p fun q hq ↦ (hT q hq).1,
      h₂.sSup_snd_mem p fun q hq ↦ (hT q hq).2⟩⟩

/-- Arbitrary indexed intersections of antitone polarity relations are polarity relations. -/
lemma isPolarityRelation_iInter {ι : Sort*} {B : ι → Set (ProductBilattice L₁ L₂)}
    (hB : ∀ i, IsPolarityRelation (B i)) : IsPolarityRelation (⋂ i, B i) :=
  ⟨Set.mem_iInter.mpr fun i ↦ (hB i).bot_mem, Set.mem_iInter.mpr fun i ↦ (hB i).top_mem,
    fun _ _ _ _ hp hq h ↦ Set.mem_iInter.mpr fun i ↦
      (hB i).mem_of_le hp hq (Set.mem_iInter.mp h i),
    fun _ q hS ↦ Set.mem_iInter.mpr fun i ↦
      (hB i).sSup_fst_mem q fun p hp ↦ Set.mem_iInter.mp (hS p hp) i,
    fun p _ hT ↦ Set.mem_iInter.mpr fun i ↦
      (hB i).sSup_snd_mem p fun q hq ↦ Set.mem_iInter.mp (hT q hq) i⟩

/-- For an antitone polarity relation $B$, $\langle p, \varphi_B(p) \rangle \in B$. -/
lemma IsPolarityRelation.rightPolar_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p : L₁) :
    (⟨p, rightPolar B p⟩ : ProductBilattice L₁ L₂) ∈ B := hB.sSup_snd_mem p fun _ hq ↦ hq

/-- For an antitone polarity relation $B$, $\langle \psi_B(q), q \rangle \in B$. -/
lemma IsPolarityRelation.leftPolar_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (q : L₂) :
    (⟨leftPolar B q, q⟩ : ProductBilattice L₁ L₂) ∈ B := hB.sSup_fst_mem q fun _ hp ↦ hp

/-- Membership via `rightPolar`: $\langle p, q \rangle \in B \iff q \le \varphi_B(p)$. -/
theorem IsPolarityRelation.mem_iff_le_rightPolar {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {p : L₁} {q : L₂} :
    (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B ↔ q ≤ rightPolar B p :=
  ⟨le_rightPolar_of_mem, fun hq ↦ hB.mem_of_le le_rfl hq (hB.rightPolar_mem p)⟩

/-- Membership via `leftPolar`: $\langle p, q \rangle \in B \iff p \le \psi_B(q)$. -/
theorem IsPolarityRelation.mem_iff_le_leftPolar {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {p : L₁} {q : L₂} :
    (⟨p, q⟩ : ProductBilattice L₁ L₂) ∈ B ↔ p ≤ leftPolar B q :=
  ⟨le_leftPolar_of_mem, fun hp ↦ hB.mem_of_le hp le_rfl (hB.leftPolar_mem q)⟩

end PolarityRelations

section PolarityGalois

variable {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]

/-- Antitone Galois adjunction $q \le \varphi_B(p) \iff p \le \psi_B(q)$. -/
theorem IsPolarityRelation.le_rightPolar_iff_le_leftPolar {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {p : L₁} {q : L₂} :
    q ≤ rightPolar B p ↔ p ≤ leftPolar B q :=
  hB.mem_iff_le_rightPolar.symm.trans hB.mem_iff_le_leftPolar

/-- Bundled `GaloisConnection` from $L_1$ to $L_2^{\mathrm{op}}$ formed by `rightPolar` and
`leftPolar` of an antitone polarity relation. -/
theorem IsPolarityRelation.galoisConnection_rightPolar_leftPolar
    {B : Set (ProductBilattice L₁ L₂)} (hB : IsPolarityRelation B) :
    GaloisConnection (OrderDual.toDual ∘ rightPolar B) (leftPolar B ∘ OrderDual.ofDual) :=
  fun p q ↦ hB.le_rightPolar_iff_le_leftPolar (p := p) (q := OrderDual.ofDual q)

/-- Bundled `GaloisConnection` from $L_2$ to $L_1^{\mathrm{op}}$ formed by `leftPolar` and
`rightPolar` of an antitone polarity relation. -/
theorem IsPolarityRelation.galoisConnection_leftPolar_rightPolar
    {B : Set (ProductBilattice L₁ L₂)} (hB : IsPolarityRelation B) :
    GaloisConnection (OrderDual.toDual ∘ leftPolar B) (rightPolar B ∘ OrderDual.ofDual) :=
  fun q p ↦ (hB.le_rightPolar_iff_le_leftPolar (p := OrderDual.ofDual p) (q := q)).symm

/-- Antitonicity of `rightPolar` for an antitone polarity relation. -/
theorem IsPolarityRelation.rightPolar_anti {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : Antitone (rightPolar B) :=
  hB.galoisConnection_rightPolar_leftPolar.monotone_l

/-- Antitonicity of `leftPolar` for an antitone polarity relation. -/
theorem IsPolarityRelation.leftPolar_anti {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : Antitone (leftPolar B) :=
  hB.galoisConnection_leftPolar_rightPolar.monotone_l

/-- Evaluation of `rightPolar` at $\bot$: $\varphi_B(\bot) = \top$. -/
@[grind =] theorem IsPolarityRelation.rightPolar_bot {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : rightPolar B ⊥ = ⊤ :=
  top_unique (le_rightPolar_of_mem hB.bot_mem)

/-- Evaluation of `leftPolar` at $\bot$: $\psi_B(\bot) = \top$. -/
@[grind =] theorem IsPolarityRelation.leftPolar_bot {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : leftPolar B ⊥ = ⊤ :=
  top_unique (le_leftPolar_of_mem hB.top_mem)

/-- `rightPolar` sends arbitrary indexed joins in $L_1$ to indexed meets in $L_2$. -/
theorem IsPolarityRelation.rightPolar_iSup {ι : Sort*} {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p : ι → L₁) :
    rightPolar B (⨆ i, p i) = ⨅ i, rightPolar B (p i) :=
  hB.galoisConnection_rightPolar_leftPolar.l_iSup

/-- `leftPolar` sends arbitrary indexed joins in $L_2$ to indexed meets in $L_1$. -/
theorem IsPolarityRelation.leftPolar_iSup {ι : Sort*} {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (q : ι → L₂) :
    leftPolar B (⨆ j, q j) = ⨅ j, leftPolar B (q j) :=
  hB.galoisConnection_leftPolar_rightPolar.l_iSup

/-- `rightPolar` sends binary joins in $L_1$ to binary meets in $L_2$. -/
theorem IsPolarityRelation.rightPolar_sup {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p₁ p₂ : L₁) :
    rightPolar B (p₁ ⊔ p₂) = rightPolar B p₁ ⊓ rightPolar B p₂ :=
  hB.galoisConnection_rightPolar_leftPolar.l_sup

/-- `leftPolar` sends binary joins in $L_2$ to binary meets in $L_1$. -/
theorem IsPolarityRelation.leftPolar_sup {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (q₁ q₂ : L₂) :
    leftPolar B (q₁ ⊔ q₂) = leftPolar B q₁ ⊓ leftPolar B q₂ :=
  hB.galoisConnection_leftPolar_rightPolar.l_sup

/-- Extensive inflation on $L_1$: $p \le \psi_B(\varphi_B(p))$. -/
theorem IsPolarityRelation.le_leftPolar_rightPolar {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p : L₁) :
    p ≤ leftPolar B (rightPolar B p) := hB.galoisConnection_rightPolar_leftPolar.le_u_l p

/-- Extensive inflation on $L_2$: $q \le \varphi_B(\psi_B(q))$. -/
theorem IsPolarityRelation.le_rightPolar_leftPolar {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (q : L₂) :
    q ≤ rightPolar B (leftPolar B q) := hB.galoisConnection_leftPolar_rightPolar.le_u_l q

/-- Triple polar identity $\varphi_B(\psi_B(\varphi_B(p))) = \varphi_B(p)$. -/
@[grind =] theorem IsPolarityRelation.rightPolar_leftPolar_rightPolar
    {B : Set (ProductBilattice L₁ L₂)} (hB : IsPolarityRelation B) (p : L₁) :
    rightPolar B (leftPolar B (rightPolar B p)) = rightPolar B p :=
  hB.galoisConnection_rightPolar_leftPolar.l_u_l_eq_l p

/-- Triple polar identity $\psi_B(\varphi_B(\psi_B(q))) = \psi_B(q)$. -/
@[grind =] theorem IsPolarityRelation.leftPolar_rightPolar_leftPolar
    {B : Set (ProductBilattice L₁ L₂)} (hB : IsPolarityRelation B) (q : L₂) :
    leftPolar B (rightPolar B (leftPolar B q)) = leftPolar B q :=
  hB.galoisConnection_leftPolar_rightPolar.l_u_l_eq_l q

/-- Evaluation of $\psi_B(\varphi_B(\top)) = \top$. -/
@[grind =] theorem IsPolarityRelation.leftPolar_rightPolar_top {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : leftPolar B (rightPolar B ⊤) = ⊤ :=
  top_unique (hB.le_leftPolar_rightPolar ⊤)

/-- Evaluation of $\varphi_B(\psi_B(\top)) = \top$. -/
@[grind =] theorem IsPolarityRelation.rightPolar_leftPolar_top {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : rightPolar B (leftPolar B ⊤) = ⊤ :=
  top_unique (hB.le_rightPolar_leftPolar ⊤)

/-- Level-set formula $\psi_B(\varphi_B(p)) = \sup \{p' \mid \varphi_B(p') = \varphi_B(p)\}$. -/
theorem IsPolarityRelation.leftPolar_rightPolar_eq_sSup {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p : L₁) :
    leftPolar B (rightPolar B p) = sSup {p' : L₁ | rightPolar B p' = rightPolar B p} := by
  refine le_antisymm (le_sSup (hB.rightPolar_leftPolar_rightPolar p)) (sSup_le fun p' hp' ↦ ?_)
  exact (hB.le_leftPolar_rightPolar p').trans_eq (by rw [hp'])

/-- Level-set formula $\varphi_B(\psi_B(q)) = \sup \{q' \mid \psi_B(q') = \psi_B(q)\}$. -/
theorem IsPolarityRelation.rightPolar_leftPolar_eq_sSup {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (q : L₂) :
    rightPolar B (leftPolar B q) = sSup {q' : L₂ | leftPolar B q' = leftPolar B q} := by
  refine le_antisymm (le_sSup (hB.leftPolar_rightPolar_leftPolar q)) (sSup_le fun q' hq' ↦ ?_)
  exact (hB.le_rightPolar_leftPolar q').trans_eq (by rw [hq'])

/-- Bilattice supremum representation $\langle \psi_B(q), q \rangle =
\sup \{x \in B \mid q \le x.\mathrm{snd}\}$. -/
theorem IsPolarityRelation.sup_mem_eq {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (q : L₂) :
    (⟨leftPolar B q, q⟩ : ProductBilattice L₁ L₂) =
      sSup {x : ProductBilattice L₁ L₂ | x ∈ B ∧ q ≤ x.snd} := by
  symm
  refine IsLUB.sSup_eq ⟨fun x hx ↦ ⟨?_, hx.2⟩, fun y hy ↦ hy ⟨hB.leftPolar_mem q, le_rfl⟩⟩
  exact le_leftPolar_of_mem (hB.mem_of_le le_rfl hx.2 hx.1)

/-- Bilattice infimum representation of $\langle \psi_B(q), \varphi_B(\psi_B(q)) \rangle$. -/
theorem IsPolarityRelation.inf_closed_eq {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (q : L₂) :
    (⟨leftPolar B q, rightPolar B (leftPolar B q)⟩ : ProductBilattice L₁ L₂) =
      sInf {x : ProductBilattice L₁ L₂ |
        ∃ q' : L₂, leftPolar B q' = leftPolar B q ∧ x = ⟨leftPolar B q', q'⟩} := by
  symm; apply IsGLB.sInf_eq
  refine ⟨?_, fun y hy ↦ ⟨(hy ⟨q, rfl, rfl⟩).1, ?_⟩⟩
  · rintro _ ⟨q', hq', rfl⟩
    exact ⟨le_of_eq hq'.symm, (hB.le_rightPolar_leftPolar q').trans_eq (by rw [hq'])⟩
  · rw [hB.rightPolar_leftPolar_eq_sSup]
    exact sSup_le fun q' hq' ↦ (hy ⟨q', hq', rfl⟩).2

end PolarityGalois

section ClosedPairs

variable {L₁ L₂ : Type*} [SupSet L₁] [SupSet L₂]

/-- Left-indexed Galois closure pair $\omega_B^{\mathrm{L}}(p) =
\langle \psi_B(\varphi_B(p)), \varphi_B(p) \rangle$. -/
@[expose] def polarPairLeft (B : Set (ProductBilattice L₁ L₂)) (p : L₁) : ProductBilattice L₁ L₂ :=
  ⟨leftPolar B (rightPolar B p), rightPolar B p⟩

/-- Right-indexed Galois closure pair $\omega_B^{\mathrm{R}}(q) =
\langle \psi_B(q), \varphi_B(\psi_B(q)) \rangle$. -/
@[expose] def polarPairRight (B : Set (ProductBilattice L₁ L₂)) (q : L₂) :
    ProductBilattice L₁ L₂ :=
  ⟨leftPolar B q, rightPolar B (leftPolar B q)⟩

/-- Galois closure map $\omega_B(\langle p, q \rangle) =
\langle \psi_B(\varphi_B(p)), \varphi_B(p) \rangle$. -/
@[expose] def polarClosure (B : Set (ProductBilattice L₁ L₂)) (x : ProductBilattice L₁ L₂) :
    ProductBilattice L₁ L₂ := polarPairLeft B x.fst

/-- Definitional unfolding of `ProductBilattice.polarPairLeft`. -/
lemma polarPairLeft_def (B : Set (ProductBilattice L₁ L₂)) (p : L₁) :
    polarPairLeft B p = ⟨leftPolar B (rightPolar B p), rightPolar B p⟩ := rfl

/-- Definitional unfolding of `ProductBilattice.polarPairRight`. -/
lemma polarPairRight_def (B : Set (ProductBilattice L₁ L₂)) (q : L₂) :
    polarPairRight B q = ⟨leftPolar B q, rightPolar B (leftPolar B q)⟩ := rfl

/-- Definitional unfolding of `ProductBilattice.polarClosure`. -/
lemma polarClosure_def (B : Set (ProductBilattice L₁ L₂)) :
    polarClosure B = fun x ↦ polarPairLeft B x.fst := rfl

/-- First coordinate of `ProductBilattice.polarPairLeft B p`. -/
@[simp, grind =] lemma fst_polarPairLeft (B : Set (ProductBilattice L₁ L₂)) (p : L₁) :
    (polarPairLeft B p).fst = leftPolar B (rightPolar B p) := rfl

/-- Second coordinate of `ProductBilattice.polarPairLeft B p`. -/
@[simp, grind =] lemma snd_polarPairLeft (B : Set (ProductBilattice L₁ L₂)) (p : L₁) :
    (polarPairLeft B p).snd = rightPolar B p := rfl

/-- First coordinate of `ProductBilattice.polarPairRight B q`. -/
@[simp, grind =] lemma fst_polarPairRight (B : Set (ProductBilattice L₁ L₂)) (q : L₂) :
    (polarPairRight B q).fst = leftPolar B q := rfl

/-- Second coordinate of `ProductBilattice.polarPairRight B q`. -/
@[simp, grind =] lemma snd_polarPairRight (B : Set (ProductBilattice L₁ L₂)) (q : L₂) :
    (polarPairRight B q).snd = rightPolar B (leftPolar B q) := rfl

/-- Pointwise evaluation of `ProductBilattice.polarClosure`. -/
@[simp, grind =]
lemma polarClosure_apply (B : Set (ProductBilattice L₁ L₂)) (x : ProductBilattice L₁ L₂) :
    polarClosure B x = polarPairLeft B x.fst := rfl

/-- Set $\Omega_B = \{\langle p, q \rangle \in B \mid p = \psi_B(q) \land q = \varphi_B(p)\}$ of
**Galois-closed pairs** (formal concepts) of $B$. -/
@[expose] def closedPairs (B : Set (ProductBilattice L₁ L₂)) : Set (ProductBilattice L₁ L₂) :=
  {x : ProductBilattice L₁ L₂ | x ∈ B ∧ x.fst = leftPolar B x.snd ∧ x.snd = rightPolar B x.fst}

/-- Definitional unfolding of `ProductBilattice.closedPairs`. -/
lemma closedPairs_def (B : Set (ProductBilattice L₁ L₂)) :
    closedPairs B = {x : ProductBilattice L₁ L₂ |
      x ∈ B ∧ x.fst = leftPolar B x.snd ∧ x.snd = rightPolar B x.fst} := rfl

/-- Membership characterization for `ProductBilattice.closedPairs B`. -/
lemma mem_closedPairs_iff {B : Set (ProductBilattice L₁ L₂)} {x : ProductBilattice L₁ L₂} :
    x ∈ closedPairs B ↔ x ∈ B ∧ x.fst = leftPolar B x.snd ∧ x.snd = rightPolar B x.fst := Iff.rfl

/-- Every Galois-closed pair lies in $B$: $\Omega_B \subseteq B$. -/
theorem closedPairs_subset (B : Set (ProductBilattice L₁ L₂)) :
    closedPairs B ⊆ B := fun _ hx ↦ hx.1

/-- On $\Omega_B$, equality of pairs is equivalent to equality of their first coordinates. -/
theorem eq_iff_fst_eq_of_mem_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ closedPairs B) (hy : y ∈ closedPairs B) :
    x = y ↔ x.fst = y.fst :=
  ⟨congrArg fst, fun h ↦ ProductBilattice.ext h (by rw [hx.2.2, hy.2.2, h])⟩

/-- On $\Omega_B$, equality of pairs is equivalent to equality of their second coordinates. -/
theorem eq_iff_snd_eq_of_mem_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ closedPairs B) (hy : y ∈ closedPairs B) :
    x = y ↔ x.snd = y.snd :=
  ⟨congrArg snd, fun h ↦ ProductBilattice.ext (by rw [hx.2.1, hy.2.1, h]) h⟩

end ClosedPairs

section ClosedPairsPolarity

variable {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]

/-- For an antitone polarity relation $B$, membership $x \in B$ in `closedPairs B` is automatic
from $p = \psi_B(q)$ and $q = \varphi_B(p)$. -/
theorem IsPolarityRelation.mem_closedPairs_iff {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {x : ProductBilattice L₁ L₂} :
    x ∈ closedPairs B ↔ x.fst = leftPolar B x.snd ∧ x.snd = rightPolar B x.fst := by
  refine ⟨fun h ↦ h.2, fun ⟨h₁, h₂⟩ ↦ ⟨?_, h₁, h₂⟩⟩
  rcases x with ⟨p, q⟩; dsimp at h₁; rw [h₁]; exact hB.leftPolar_mem q

/-- Every left-indexed Galois pair $\omega_B^{\mathrm{L}}(p)$ lies in $B$. -/
theorem IsPolarityRelation.polarPairLeft_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p : L₁) :
    polarPairLeft B p ∈ B := hB.leftPolar_mem (rightPolar B p)

/-- Every right-indexed Galois pair $\omega_B^{\mathrm{R}}(q)$ lies in $B$. -/
theorem IsPolarityRelation.polarPairRight_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (q : L₂) :
    polarPairRight B q ∈ B := hB.rightPolar_mem (leftPolar B q)

/-- Every left-indexed Galois pair $\omega_B^{\mathrm{L}}(p)$ lies in $\Omega_B$. -/
theorem IsPolarityRelation.polarPairLeft_mem_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p : L₁) : polarPairLeft B p ∈ closedPairs B :=
  ⟨hB.polarPairLeft_mem p, rfl, (hB.rightPolar_leftPolar_rightPolar p).symm⟩

/-- Every right-indexed Galois pair $\omega_B^{\mathrm{R}}(q)$ lies in $\Omega_B$. -/
theorem IsPolarityRelation.polarPairRight_mem_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (q : L₂) : polarPairRight B q ∈ closedPairs B :=
  ⟨hB.polarPairRight_mem q, (hB.leftPolar_rightPolar_leftPolar q).symm, rfl⟩

/-- For any $x \in L_1 \times_{\preceq} L_2$, its Galois closure $\omega_B(x)$ lies in
$\Omega_B$. -/
theorem IsPolarityRelation.polarClosure_mem_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (x : ProductBilattice L₁ L₂) :
    polarClosure B x ∈ closedPairs B := hB.polarPairLeft_mem_closedPairs x.fst

/-- Compatibility $\omega_B^{\mathrm{R}}(\varphi_B(p)) = \omega_B^{\mathrm{L}}(p)$. -/
theorem IsPolarityRelation.polarPairRight_rightPolar {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (p : L₁) :
    polarPairRight B (rightPolar B p) = polarPairLeft B p :=
  ProductBilattice.ext rfl (hB.rightPolar_leftPolar_rightPolar p)

/-- Compatibility $\omega_B^{\mathrm{L}}(\psi_B(q)) = \omega_B^{\mathrm{R}}(q)$. -/
theorem IsPolarityRelation.polarPairLeft_leftPolar {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (q : L₂) :
    polarPairLeft B (leftPolar B q) = polarPairRight B q :=
  ProductBilattice.ext (hB.leftPolar_rightPolar_leftPolar q) rfl

/-- Idempotence of `polarClosure` on `ProductBilattice L₁ L₂`. -/
theorem IsPolarityRelation.polarClosure_idem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) (x : ProductBilattice L₁ L₂) :
    polarClosure B (polarClosure B x) = polarClosure B x := ProductBilattice.ext
    (congrArg (leftPolar B) (hB.rightPolar_leftPolar_rightPolar x.fst))
    (hB.rightPolar_leftPolar_rightPolar x.fst)

/-- $\Omega_B$ coincides with the range of $\omega_B^{\mathrm{L}}$. -/
theorem IsPolarityRelation.closedPairs_eq_range_polarPairLeft {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : closedPairs B = Set.range (polarPairLeft B) := by
  ext x
  refine ⟨fun hx ↦ ⟨x.fst, ProductBilattice.ext ?_ hx.2.2.symm⟩, ?_⟩
  · rw [fst_polarPairLeft, ← hx.2.2, ← hx.2.1]
  · rintro ⟨p, rfl⟩; exact hB.polarPairLeft_mem_closedPairs p

/-- $\Omega_B$ coincides with the range of $\omega_B^{\mathrm{R}}$. -/
theorem IsPolarityRelation.closedPairs_eq_range_polarPairRight {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : closedPairs B = Set.range (polarPairRight B) := by
  ext x
  refine ⟨fun hx ↦ ⟨x.snd, ProductBilattice.ext hx.2.1.symm ?_⟩, ?_⟩
  · rw [snd_polarPairRight, ← hx.2.1, ← hx.2.2]
  · rintro ⟨q, rfl⟩; exact hB.polarPairRight_mem_closedPairs q

/-- $\Omega_B$ coincides with the range of `polarClosure B`. -/
theorem IsPolarityRelation.closedPairs_eq_range_polarClosure {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : closedPairs B = Set.range (polarClosure B) := by
  rw [hB.closedPairs_eq_range_polarPairLeft]; ext x
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨⟨p, ⊥⟩, hp⟩, fun ⟨y, hy⟩ ↦ ⟨y.fst, hy⟩⟩

/-- Monotonicity of `polarPairLeft` into `ProductBilattice L₁ L₂`. -/
theorem IsPolarityRelation.polarPairLeft_mono {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : Monotone (polarPairLeft B) :=
  fun _ _ hp ↦ ⟨hB.leftPolar_anti (hB.rightPolar_anti hp), hB.rightPolar_anti hp⟩

/-- Antitonicity of `polarPairRight` into `ProductBilattice L₁ L₂`. -/
theorem IsPolarityRelation.polarPairRight_anti {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : Antitone (polarPairRight B) :=
  fun _ _ hq ↦ ⟨hB.leftPolar_anti hq, hB.rightPolar_anti (hB.leftPolar_anti hq)⟩

/-- Monotonicity of `polarClosure` on `ProductBilattice L₁ L₂`. -/
theorem IsPolarityRelation.polarClosure_mono {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : Monotone (polarClosure B) :=
  fun _ _ h ↦ hB.polarPairLeft_mono h.1

/-- Evaluation $\omega_B(\bot) = \langle \psi_B(\top), \top \rangle$. -/
theorem IsPolarityRelation.polarClosure_bot {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : polarClosure B ⊥ = ⟨leftPolar B ⊤, ⊤⟩ := by
  ext <;> simp [hB.rightPolar_bot]

/-- Evaluation $\omega_B^{\mathrm{R}}(\bot) = \langle \top, \varphi_B(\top) \rangle$. -/
theorem IsPolarityRelation.polarPairRight_bot {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) : polarPairRight B ⊥ = ⟨⊤, rightPolar B ⊤⟩ := by
  ext <;> simp [hB.leftPolar_bot]

/-- The pair $\langle \psi_B(\top), \top \rangle$ belongs to $\Omega_B$. -/
theorem IsPolarityRelation.bot_closedPairs_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) :
    (⟨leftPolar B ⊤, ⊤⟩ : ProductBilattice L₁ L₂) ∈ closedPairs B := by
  rw [← hB.polarClosure_bot]; exact hB.polarClosure_mem_closedPairs ⊥

/-- The pair $\langle \top, \varphi_B(\top) \rangle$ belongs to $\Omega_B$. -/
theorem IsPolarityRelation.top_closedPairs_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) :
    (⟨⊤, rightPolar B ⊤⟩ : ProductBilattice L₁ L₂) ∈ closedPairs B := by
  rw [← hB.polarPairRight_bot]; exact hB.polarPairRight_mem_closedPairs ⊥

/-- The pair $\langle \psi_B(\top), \top \rangle$ is the $\preceq$-minimum of $\Omega_B$. -/
theorem IsPolarityRelation.bot_closedPairs_le {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {x : ProductBilattice L₁ L₂} (hx : x ∈ closedPairs B) :
    (⟨leftPolar B ⊤, ⊤⟩ : ProductBilattice L₁ L₂) ≤ x :=
  ⟨hx.2.1 ▸ hB.leftPolar_anti le_top, le_top⟩

/-- The pair $\langle \top, \varphi_B(\top) \rangle$ is the $\preceq$-maximum of $\Omega_B$. -/
theorem IsPolarityRelation.le_top_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {x : ProductBilattice L₁ L₂} (hx : x ∈ closedPairs B) :
    x ≤ (⟨⊤, rightPolar B ⊤⟩ : ProductBilattice L₁ L₂) :=
  ⟨le_top, hx.2.2 ▸ hB.rightPolar_anti le_top⟩

/-- On $\Omega_B$, $x \le y \iff x.\mathrm{fst} \le y.\mathrm{fst}$. -/
theorem IsPolarityRelation.le_iff_fst_le_of_mem_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {x y : ProductBilattice L₁ L₂}
    (hx : x ∈ closedPairs B) (hy : y ∈ closedPairs B) : x ≤ y ↔ x.fst ≤ y.fst :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [hx.2.2, hy.2.2]; exact hB.rightPolar_anti h⟩⟩

/-- On $\Omega_B$, $x \le y \iff y.\mathrm{snd} \le x.\mathrm{snd}$. -/
theorem IsPolarityRelation.le_iff_snd_ge_of_mem_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {x y : ProductBilattice L₁ L₂}
    (hx : x ∈ closedPairs B) (hy : y ∈ closedPairs B) : x ≤ y ↔ y.snd ≤ x.snd :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [hx.2.1, hy.2.1]; exact hB.leftPolar_anti h, h⟩⟩

/-- On $\Omega_B$, $x < y \iff x.\mathrm{fst} < y.\mathrm{fst}$. -/
theorem IsPolarityRelation.lt_iff_fst_lt_of_mem_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {x y : ProductBilattice L₁ L₂}
    (hx : x ∈ closedPairs B) (hy : y ∈ closedPairs B) : x < y ↔ x.fst < y.fst := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge,
    hB.le_iff_fst_le_of_mem_closedPairs hx hy, hB.le_iff_fst_le_of_mem_closedPairs hy hx]

/-- On $\Omega_B$, $x < y \iff y.\mathrm{snd} < x.\mathrm{snd}$. -/
theorem IsPolarityRelation.lt_iff_snd_gt_of_mem_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {x y : ProductBilattice L₁ L₂}
    (hx : x ∈ closedPairs B) (hy : y ∈ closedPairs B) : x < y ↔ y.snd < x.snd := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge,
    hB.le_iff_snd_ge_of_mem_closedPairs hx hy, hB.le_iff_snd_ge_of_mem_closedPairs hy hx]

/-- When $x, y \in \Omega_B$ satisfy $x < y$, the first coordinate increases strictly. -/
theorem IsPolarityRelation.fst_lt_of_lt_of_mem_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {x y : ProductBilattice L₁ L₂}
    (hx : x ∈ closedPairs B) (hy : y ∈ closedPairs B) (hxy : x < y) :
    x.fst < y.fst := (hB.lt_iff_fst_lt_of_mem_closedPairs hx hy).mp hxy

/-- When $x, y \in \Omega_B$ satisfy $x < y$, the second coordinate decreases strictly. -/
theorem IsPolarityRelation.snd_gt_of_lt_of_mem_closedPairs {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsPolarityRelation B) {x y : ProductBilattice L₁ L₂}
    (hx : x ∈ closedPairs B) (hy : y ∈ closedPairs B) (hxy : x < y) :
    y.snd < x.snd := (hB.lt_iff_snd_gt_of_mem_closedPairs hx hy).mp hxy

end ClosedPairsPolarity

section LinearClosedPairs

/-- If $L_1$ is a complete linear order, then $\Omega_B$ is totally ordered under $\preceq$. -/
theorem IsPolarityRelation.le_total_of_mem_closedPairs_left
    {L₁ L₂ : Type*} [CompleteLinearOrder L₁] [CompleteLattice L₂]
    {B : Set (ProductBilattice L₁ L₂)} (hB : IsPolarityRelation B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ closedPairs B) (hy : y ∈ closedPairs B) :
    x ≤ y ∨ y ≤ x := by
  rw [hB.le_iff_fst_le_of_mem_closedPairs hx hy, hB.le_iff_fst_le_of_mem_closedPairs hy hx]
  exact le_total x.fst y.fst

/-- If $L_2$ is a complete linear order, then $\Omega_B$ is totally ordered under $\preceq$. -/
theorem IsPolarityRelation.le_total_of_mem_closedPairs_right
    {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLinearOrder L₂]
    {B : Set (ProductBilattice L₁ L₂)} (hB : IsPolarityRelation B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ closedPairs B) (hy : y ∈ closedPairs B) :
    x ≤ y ∨ y ≤ x := by
  rw [hB.le_iff_snd_ge_of_mem_closedPairs hx hy, hB.le_iff_snd_ge_of_mem_closedPairs hy hx]
  exact le_total y.snd x.snd

end LinearClosedPairs

section NonVacuityWitnesses

private def disjointPolaritySet : Set (ProductBilattice (Set ℕ) (Set ℕ)) :=
  {x | Disjoint x.fst x.snd}

private lemma isPolarityRelation_disjointPolaritySet : IsPolarityRelation disjointPolaritySet :=
  ⟨by simp [disjointPolaritySet], by simp [disjointPolaritySet],
    fun _ _ _ _ hp hq h ↦ h.mono hp hq,
    fun _ _ hS ↦ by simpa [disjointPolaritySet, Set.sSup_eq_sUnion, Set.disjoint_sUnion_left]
      using hS,
    fun _ _ hT ↦ by simpa [disjointPolaritySet, Set.sSup_eq_sUnion, Set.disjoint_sUnion_right]
      using hT⟩

private lemma disjointPolaritySet_nonempty : disjointPolaritySet.Nonempty :=
  ⟨⊥, isPolarityRelation_disjointPolaritySet.bot_mem⟩

private lemma disjointPolaritySet_ne_univ : disjointPolaritySet ≠ Set.univ := fun h ↦ by
  have hmem : (⟨{0}, {0}⟩ : ProductBilattice (Set ℕ) (Set ℕ)) ∈ disjointPolaritySet :=
    h.symm ▸ Set.mem_univ _
  exact Set.disjoint_iff.mp hmem ⟨Set.mem_singleton 0, Set.mem_singleton 0⟩

private def diagPolaritySet : Set (ProductBilattice (Set ℕ) (Set ℕ)) :=
  {x | x = ⊥ ∨ x = ⊤ ∨ x.fst = x.snd}

private lemma not_isLowerCorneredSublattice_diagPolaritySet :
    ¬IsLowerCorneredSublattice diagPolaritySet := fun hB ↦ by
  have h0 : (⟨{0}, {0}⟩ : ProductBilattice (Set ℕ) (Set ℕ)) ∈ diagPolaritySet := .inr (.inr rfl)
  have h1 : (⟨{1}, {1}⟩ : ProductBilattice (Set ℕ) (Set ℕ)) ∈ diagPolaritySet := .inr (.inr rfl)
  rcases hB.sup_mem h0 h1 with hbot | htop | heq
  · have h : (0 : ℕ) ∈ (⟨{0}, {0}⟩ ⊔ ⟨{1}, {1}⟩ : ProductBilattice (Set ℕ) (Set ℕ)).fst := by simp
    rw [hbot] at h; exact h
  · have h : (2 : ℕ) ∈ (⊤ : ProductBilattice (Set ℕ) (Set ℕ)).fst := trivial
    rw [← htop] at h; simp at h
  · have h : (0 : ℕ) ∈ (⟨{0}, {0}⟩ ⊔ ⟨{1}, {1}⟩ : ProductBilattice (Set ℕ) (Set ℕ)).fst := by simp
    rw [heq] at h; simp at h

/-- Positive nontriviality witness for `IsPolarityRelation` on nontrivial complete lattices. -/
theorem exists_nontrivial_isPolarityRelation :
    ∃ (L₁ L₂ : Type) (_ : CompleteLattice L₁) (_ : CompleteLattice L₂) (_ : Nontrivial L₁)
      (_ : Nontrivial L₂) (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty) (_ : B ≠ Set.univ),
      IsPolarityRelation B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    disjointPolaritySet, disjointPolaritySet_nonempty, disjointPolaritySet_ne_univ,
    isPolarityRelation_disjointPolaritySet⟩

/-- Negative non-tautology witness for `IsPolarityRelation` on nontrivial complete lattices. -/
theorem exists_not_isPolarityRelation :
    ∃ (L₁ L₂ : Type) (_ : CompleteLattice L₁) (_ : CompleteLattice L₂) (_ : Nontrivial L₁)
      (_ : Nontrivial L₂) (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty),
      ¬IsPolarityRelation B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    diagPolaritySet, ⟨⊥, Or.inl rfl⟩,
    fun h ↦ not_isLowerCorneredSublattice_diagPolaritySet h.isLowerCorneredSublattice⟩

/-- Positive nontriviality witness for `closedPairs` distinct from both $\bot$ and $\top$. -/
theorem exists_nontrivial_mem_closedPairs :
    ∃ (L₁ L₂ : Type) (_ : CompleteLattice L₁) (_ : CompleteLattice L₂) (_ : Nontrivial L₁)
      (_ : Nontrivial L₂) (B : Set (ProductBilattice L₁ L₂)) (_ : IsPolarityRelation B)
      (x : ProductBilattice L₁ L₂) (_ : x ≠ ⊥) (_ : x ≠ ⊤), x ∈ closedPairs B := by
  refine ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    disjointPolaritySet, isPolarityRelation_disjointPolaritySet, ⟨{0}, ({0} : Set ℕ)ᶜ⟩,
    fun h ↦ by have h1 := congrArg fst h; simp at h1,
    fun h ↦ by have h2 := congrArg snd h; simp at h2, ?_⟩
  rw [isPolarityRelation_disjointPolaritySet.mem_closedPairs_iff]
  refine ⟨?_, ?_⟩
  · symm; refine le_antisymm (sSup_le fun p hp ↦ ?_)
      (le_sSup (disjoint_compl_right : Disjoint ({0} : Set ℕ) ({0} : Set ℕ)ᶜ))
    exact compl_compl ({0} : Set ℕ) ▸ le_compl_iff_disjoint_right.mpr hp
  · symm; exact le_antisymm (sSup_le fun _ hq ↦ le_compl_iff_disjoint_left.mpr hq)
      (le_sSup (disjoint_compl_right : Disjoint ({0} : Set ℕ) ({0} : Set ℕ)ᶜ))

/-- Negative non-tautology witness: an element of $B$ need not belong to `closedPairs B`. -/
theorem exists_mem_not_mem_closedPairs :
    ∃ (L₁ L₂ : Type) (_ : CompleteLattice L₁) (_ : CompleteLattice L₂) (_ : Nontrivial L₁)
      (_ : Nontrivial L₂) (B : Set (ProductBilattice L₁ L₂)) (_ : IsPolarityRelation B)
      (x : ProductBilattice L₁ L₂) (_ : x ∈ B), x ∉ closedPairs B := by
  refine ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    disjointPolaritySet, isPolarityRelation_disjointPolaritySet, lowerCorner,
    isPolarityRelation_disjointPolaritySet.lowerCorner_mem, fun h ↦ ?_⟩
  have h2 : (⊥ : Set ℕ) = rightPolar disjointPolaritySet ⊥ := h.2.2
  rw [isPolarityRelation_disjointPolaritySet.rightPolar_bot] at h2
  exact (h2.symm ▸ trivial : (0 : ℕ) ∈ (⊥ : Set ℕ))

end NonVacuityWitnesses

end ProductBilattice

end PaperLib
