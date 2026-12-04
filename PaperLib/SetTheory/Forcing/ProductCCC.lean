/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Forcing.ChainCondition

/-!
# Product c.c.c. Forcing and the c.c.c. Countable Covering Lemma

This module formalizes Kunen's countable covering lemma for c.c.c. forcing preorders and Kunen's
characterization of when a product forcing preorder $\mathbb{P} \times \mathbb{Q}$ satisfies the
countable chain condition (Kunen, *Set Theory: An Introduction to Independence Proofs*, Chapter VII,
Lemma 5.5, and Chapter VIII, Lemma 5.3). All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Maximal antichains inside a subset**: via Zorn's lemma, every subset $S \subseteq \mathbb{P}$
   contains a forcing antichain $A \subseteq S$ maximal in $S$
   (`Forcing.exists_maxAntichain_compat_subset`).
2. **Countable covering for c.c.c. forcing**: for a single-valued forcing relation
   $R : \mathbb{P} \to \iota \to Y \to \mathrm{Prop}$ (where compatible conditions cannot force
   distinct values for the same index), we define the possible-range sets
   `Forcing.possibleRange R` and `Forcing.possibleRangeBelow p₀ R`. Under `[HasCCC P]` and
   `[Countable ι]`, every possible range is countable
   (`Forcing.countable_possibleRange_of_hasCCC`,
   `Forcing.countable_possibleRangeBelow_of_hasCCC`), yielding the c.c.c. countable covering lemma
   (`Forcing.exists_countable_cover_of_hasCCC`, `Forcing.exists_countable_cover_nat_of_hasCCC`),
   together with its regular $\kappa$-c.c. generalization
   (`Forcing.card_possibleRange_lt_of_hasChainCondition`).
3. **Check-names for subsets of $\check{\mathbb{Q}}$**: a $\mathbb{P}$-name for a subset of
   $\check{\mathbb{Q}}$ is represented by a set $A \subseteq \mathbb{P} \times \mathbb{Q}$. We
   define the forcing relation $p \Vdash \check{q} \in A$ (`Forcing.ForcesMemCheck`), forcing
   that $A$ is an antichain in $\check{\mathbb{Q}}$ (`Forcing.ForcesAntichainCheck`, together with
   its direct pairwise characterization `Forcing.forcesAntichainCheck_iff_pairs`), forcing that $A$
   is countable via a $\mathbb{P}$-name for a surjection from $\omega$
   (`Forcing.ForcesCountableCheck`), and ground-model countable covering
   (`Forcing.ForcesCoveredByCountable`). Using the c.c.c. countable covering lemma, we prove that
   `ForcesCountableCheck` and `ForcesCoveredByCountable` coincide whenever `[HasCCC P]`
   (`Forcing.forcesCountableCheck_iff_forcesCoveredByCountable`).
4. **Kunen's product c.c.c. characterization**: defining `Forcing.ForcesCheckCCC p₀ Q`
   ($p_0 \Vdash_{\mathbb{P}} \text{``}\check{\mathbb{Q}}\text{ is c.c.c.''}$), we prove:
   - `Forcing.HasCCC.forcesCheckCCC`: `HasCCC (P × Q) → ∀ p₀ : P, ForcesCheckCCC p₀ Q`;
   - `Forcing.hasCCC_prod_iff_forall_forcesCheckCCC`: under `[HasCCC P]`,
     `HasCCC (P × Q) ↔ ∀ p₀ : P, ForcesCheckCCC p₀ Q`;
   - `Forcing.hasCCC_prod_iff_forcesCheckCCC_top`: under `[OrderTop P]` and `[HasCCC P]`,
     `HasCCC (P × Q) ↔ ForcesCheckCCC (⊤ : P) Q`;
   - `Forcing.hasCCC_prod_iff_and_forcesCheckCCC_top`: under `[OrderTop P]` and `[Nonempty Q]`,
     `HasCCC (P × Q) ↔ HasCCC P ∧ ForcesCheckCCC (⊤ : P) Q`.
5. **Concrete `[Nontrivial]` witnesses**: `BinaryTreeCond` forces `BinaryTreeCond` to be c.c.c.
   (`Forcing.forcesCheckCCC_top_binaryTreeCond`), whereas `BinaryTreeCond` does not force the
   nonzero power-set poset `{s : Set (Set ℕ) // s ≠ ⊥}` to be c.c.c.
   (`Forcing.not_forcesCheckCCC_top_binaryTreeCond_nonzeroPowerset`).

## Main definitions

- `Forcing.possibleRange`, `Forcing.possibleRangeBelow`: global and localized sets of ground-model
  candidate values forced by a relation `R : P → ι → Y → Prop`.
- `Forcing.ForcesMemCheck`, `Forcing.ForcesAntichainCheck`, `Forcing.ForcesCountableCheck`,
  `Forcing.ForcesCoveredByCountable`: check-name forcing predicates for subsets of $\check{Q}$.
- `Forcing.ForcesCheckCCC`: predicate expressing that $p_0$ forces $\check{Q}$ to satisfy c.c.c.

## Main results

- `Forcing.exists_maxAntichain_compat_subset`: Zorn existence of maximal antichains inside any
  subset `S ⊆ P`.
- `Forcing.countable_candidateValues_of_hasCCC`, `Forcing.countable_possibleRange_of_hasCCC`,
  `Forcing.countable_possibleRangeBelow_of_hasCCC`, `Forcing.exists_countable_cover_of_hasCCC`,
  `Forcing.exists_countable_cover_nat_of_hasCCC`,
  `Forcing.card_possibleRange_lt_of_hasChainCondition`: c.c.c. countable covering lemma and its
  regular $\kappa$-c.c. cardinal generalization.
- `Forcing.forcesAntichainCheck_iff_pairs`,
  `Forcing.forcesCountableCheck_iff_forcesCoveredByCountable`,
  `Forcing.forcesCheckCCC_iff_forcesCoveredByCountable`: pairwise check-antichain characterization
  and equivalence between forced countability and ground countable covering under `[HasCCC P]`.
- `Forcing.HasCCC.fst`, `Forcing.HasCCC.snd`, `Forcing.HasCCC.forcesCheckCCC`,
  `Forcing.hasCCC_prod_iff_forall_forcesCheckCCC`, `Forcing.hasCCC_prod_iff_forcesCheckCCC_top`,
  `Forcing.hasCCC_prod_iff_and_forcesCheckCCC_top`: Kunen's product c.c.c. characterization.
- `Forcing.forcesCheckCCC_top_binaryTreeCond`,
  `Forcing.not_forcesCheckCCC_top_binaryTreeCond_nonzeroPowerset`: positive and negative nontrivial
  witnesses on `BinaryTreeCond` and `{s : Set (Set ℕ) // s ≠ ⊥}`.

## References

- K. Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics **102**, North-Holland, 1980, Chapter VII, Lemma 5.5 and
  Chapter VIII, Lemma 5.3, `doi:10.1016/s0049-237x(08)x7037-5`, ISBN `978-0-444-85400-1`.
- W. W. Comfort and S. Negrepontis, *Chain Conditions in Topology*, Cambridge Tracts in Mathematics
  **79**, Cambridge University Press, 1982, `doi:10.1017/cbo9780511897337`.
- S. Todorcevic, *Partition Problems in Topology*, Contemporary Mathematics **84**, American
  Mathematical Society, 1989, `doi:10.1090/conm/084`.

## Tags

forcing, countable chain condition, product forcing, countable covering lemma
-/

public section

open Set
open scoped Cardinal

universe u v w

namespace Forcing

/-! ### Private countability and product projection helpers -/

section Helpers

private lemma countable_of_injective_range_antichain {α : Type*} {R : Type*} [Preorder R]
    [HasCCC R] {S : Set α} (f : S → R) (hf_inj : Function.Injective f)
    (hf_anti : IsAntichain (Compat (P := R)) (range f)) : S.Countable := by
  have : Countable (range f) := (HasCCC.countable hf_anti).to_subtype
  exact Set.countable_coe_iff.mp (Set.rangeFactorization_injective.mpr hf_inj).countable

private lemma hasCCC_of_injective_compat_reflecting {R₁ R₂ : Type*} [Preorder R₁] [Preorder R₂]
    (hR₂ : HasCCC R₂) (ι : R₁ → R₂) (hι : Function.Injective ι)
    (hcompat : ∀ {a b : R₁}, Compat (ι a) (ι b) → Compat a b) : HasCCC R₁ where
  countable_of_isAntichain _ hA :=
    Set.countable_of_injective_of_countable_image hι.injOn
      (hR₂.countable (hA.image ι fun {_ _} hc ↦ hcompat hc))

end Helpers

/-! ### Maximal antichains inside a subset -/

section MaximalAntichainSubset

variable {P : Type u} [Preorder P]

/-- Every subset `S ⊆ P` of a forcing preorder contains a forcing antichain `A ⊆ S` that is
maximal inside `S`: every condition in `S` is compatible with some condition in `A`. -/
theorem exists_maxAntichain_compat_subset (S : Set P) :
    ∃ A ⊆ S, IsAntichain (Compat (P := P)) A ∧ ∀ p ∈ S, ∃ a ∈ A, Compat p a := by
  let C : Set (Set P) := {A : Set P | A ⊆ S ∧ IsAntichain (Compat (P := P)) A}
  have hchain : ∀ c ⊆ C, IsChain (· ⊆ ·) c → ∃ ub ∈ C, ∀ A ∈ c, A ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset fun A hAc ↦ (hc hAc).1, ?_⟩, fun A hAc ↦ subset_sUnion_of_mem hAc⟩
    intro x ⟨A, hAc, hxA⟩ y ⟨B, hBc, hyB⟩ hxy
    rcases hch.total hAc hBc with hAB | hBA
    · exact (hc hBc).2 (hAB hxA) hyB hxy
    · exact (hc hAc).2 hxA (hBA hyB) hxy
  obtain ⟨A, hAC, hAmax⟩ := zorn_subset C hchain
  refine ⟨A, hAC.1, hAC.2, fun p hpS ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hpA : p ∉ A := fun hpA ↦ hno p hpA (Compat.refl p)
  have hins : insert p A ∈ C :=
    ⟨insert_subset hpS hAC.1, hAC.2.insert_of_symm fun b hb _ hpb ↦ hno b hb hpb⟩
  exact hpA (hAmax hins (subset_insert p A) (mem_insert p A))

end MaximalAntichainSubset

/-! ### Countable covering lemma for c.c.c. forcing -/

section PossibleRange

variable {P : Type u}

/-- The set of all ground-model values `y : Y` that some condition `p : P` relates to some index
`i : ι` under a forcing relation `R : P → ι → Y → Prop`. -/
@[expose] def possibleRange {ι : Type v} {Y : Type w} (R : P → ι → Y → Prop) : Set Y :=
  ⋃ i : ι, candidateValues R i

theorem possibleRange_def {ι : Type v} {Y : Type w} (R : P → ι → Y → Prop) :
    possibleRange R = ⋃ i : ι, candidateValues R i :=
  rfl

@[simp, grind =]
theorem mem_possibleRange_iff {ι : Type v} {Y : Type w} {R : P → ι → Y → Prop} {y : Y} :
    y ∈ possibleRange R ↔ ∃ (p : P) (i : ι), R p i y := by
  simp only [possibleRange, mem_iUnion, mem_candidateValues_iff]
  exact ⟨fun ⟨i, p, h⟩ ↦ ⟨p, i, h⟩, fun ⟨p, i, h⟩ ↦ ⟨i, p, h⟩⟩

end PossibleRange

section CountableCovering

variable {P : Type u} [Preorder P]

/-- The set of all ground-model values `y : Y` that some strengthening `p ≤ p₀` relates to some
index `i : ι` under a forcing relation `R : P → ι → Y → Prop`. -/
@[expose] def possibleRangeBelow {ι : Type v} {Y : Type w} (p₀ : P) (R : P → ι → Y → Prop) :
    Set Y :=
  {y : Y | ∃ p ≤ p₀, ∃ i : ι, R p i y}

theorem possibleRangeBelow_def {ι : Type v} {Y : Type w} (p₀ : P) (R : P → ι → Y → Prop) :
    possibleRangeBelow p₀ R = {y : Y | ∃ p ≤ p₀, ∃ i : ι, R p i y} :=
  rfl

@[simp, grind =]
theorem mem_possibleRangeBelow_iff {ι : Type v} {Y : Type w} {p₀ : P}
    {R : P → ι → Y → Prop} {y : Y} :
    y ∈ possibleRangeBelow p₀ R ↔ ∃ p ≤ p₀, ∃ i : ι, R p i y :=
  Iff.rfl

/-- Every ground-model value forced below `p₀ : P` belongs to the global possible range
`Forcing.possibleRange R`. -/
theorem possibleRangeBelow_subset_possibleRange {ι : Type v} {Y : Type w} (p₀ : P)
    (R : P → ι → Y → Prop) : possibleRangeBelow p₀ R ⊆ possibleRange R := by
  rintro y ⟨p, -, i, h⟩
  exact mem_possibleRange_iff.mpr ⟨p, i, h⟩

/-- Universe-polymorphic c.c.c. candidate bounding: if `[HasCCC P]` and `R : P → ι → Y → Prop` is
single-valued up to compatibility at `i`, then `candidateValues R i` is countable. -/
theorem countable_candidateValues_of_hasCCC [HasCCC P] {ι : Type v} {Y : Type w}
    {R : P → ι → Y → Prop} {i : ι}
    (hR : ∀ ⦃p q : P⦄ ⦃y₁ y₂ : Y⦄, R p i y₁ → R q i y₂ → y₁ ≠ y₂ → ¬ Compat p q) :
    (candidateValues R i).Countable := by
  let f : candidateValues R i → P := fun y ↦ Classical.choose (mem_candidateValues_iff.mp y.2)
  have hf : ∀ y : candidateValues R i, R (f y) i y.1 :=
    fun y ↦ Classical.choose_spec (mem_candidateValues_iff.mp y.2)
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ heq
    by_contra hne
    exact hR (hf y₁) (hf y₂) (Subtype.coe_ne_coe.mpr hne) (heq ▸ Compat.refl (f y₁))
  have hanti : IsAntichain (Compat (P := P)) (range f) := by
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hne
    exact hR (hf y₁) (hf y₂) (Subtype.coe_ne_coe.mpr fun h ↦ hne (congrArg f h))
  exact countable_of_injective_range_antichain f hf_inj hanti

/-- Under `[HasCCC P]` and `[Countable ι]`, the possible range of any compatible-single-valued
forcing relation `R : P → ι → Y → Prop` is countable. -/
theorem countable_possibleRange_of_hasCCC [HasCCC P] {ι : Type v} [Countable ι] {Y : Type w}
    {R : P → ι → Y → Prop}
    (hR : ∀ ⦃p q : P⦄ ⦃i : ι⦄ ⦃y₁ y₂ : Y⦄, R p i y₁ → R q i y₂ → y₁ ≠ y₂ → ¬ Compat p q) :
    (possibleRange R).Countable :=
  countable_iUnion fun _ ↦ countable_candidateValues_of_hasCCC fun _ _ _ _ hp hq hy ↦ hR hp hq hy

/-- Localized c.c.c. possible-range countability below a condition `p₀ : P`. -/
theorem countable_possibleRangeBelow_of_hasCCC [HasCCC P] {ι : Type v} [Countable ι] {Y : Type w}
    (p₀ : P) {R : P → ι → Y → Prop}
    (hR : ∀ ⦃p q : P⦄, p ≤ p₀ → q ≤ p₀ →
      ∀ ⦃i : ι⦄ ⦃y₁ y₂ : Y⦄, R p i y₁ → R q i y₂ → y₁ ≠ y₂ → ¬ Compat p q) :
    (possibleRangeBelow p₀ R).Countable := by
  let R' : P → ι → Y → Prop := fun p i y ↦ p ≤ p₀ ∧ R p i y
  have hR' : ∀ ⦃p q : P⦄ ⦃i : ι⦄ ⦃y₁ y₂ : Y⦄, R' p i y₁ → R' q i y₂ → y₁ ≠ y₂ → ¬ Compat p q :=
    fun _ _ _ _ _ hp hq hy ↦ hR hp.1 hq.1 hp.2 hq.2 hy
  have heq : possibleRangeBelow p₀ R = possibleRange R' := by
    ext y
    simp only [mem_possibleRangeBelow_iff, mem_possibleRange_iff, R']
    exact ⟨fun ⟨p, hp, i, h⟩ ↦ ⟨p, i, hp, h⟩, fun ⟨p, i, hp, h⟩ ↦ ⟨p, hp, i, h⟩⟩
  rw [heq]
  exact countable_possibleRange_of_hasCCC hR'

/-- **Kunen's c.c.c. Countable Covering Lemma**: if `P` satisfies `[HasCCC P]`, `ι` is countable,
and `R : P → ι → Y → Prop` is compatible-single-valued below `p₀ : P`, then there exists a
countable ground-model subset `C : Set Y` covering every value `y` forced by any strengthening
`p ≤ p₀` for any `i : ι`. -/
theorem exists_countable_cover_of_hasCCC [HasCCC P] {ι : Type v} [Countable ι] {Y : Type w}
    (p₀ : P) {R : P → ι → Y → Prop}
    (hR : ∀ ⦃p q : P⦄, p ≤ p₀ → q ≤ p₀ →
      ∀ ⦃i : ι⦄ ⦃y₁ y₂ : Y⦄, R p i y₁ → R q i y₂ → y₁ ≠ y₂ → ¬ Compat p q) :
    ∃ C : Set Y, C.Countable ∧ ∀ ⦃p : P⦄, p ≤ p₀ → ∀ ⦃i : ι⦄ ⦃y : Y⦄, R p i y → y ∈ C :=
  ⟨possibleRangeBelow p₀ R, countable_possibleRangeBelow_of_hasCCC p₀ hR,
    fun _ hp _ _ h ↦ ⟨_, hp, _, h⟩⟩

/-- Specialization of Kunen's c.c.c. countable covering lemma to `ℕ`-indexed names. -/
theorem exists_countable_cover_nat_of_hasCCC [HasCCC P] {Y : Type w} (p₀ : P)
    {R : P → ℕ → Y → Prop}
    (hR : ∀ ⦃p q : P⦄, p ≤ p₀ → q ≤ p₀ →
      ∀ ⦃n : ℕ⦄ ⦃y₁ y₂ : Y⦄, R p n y₁ → R q n y₂ → y₁ ≠ y₂ → ¬ Compat p q) :
    ∃ C : Set Y, C.Countable ∧ ∀ ⦃p : P⦄, p ≤ p₀ → ∀ ⦃n : ℕ⦄ ⦃y : Y⦄, R p n y → y ∈ C :=
  exists_countable_cover_of_hasCCC p₀ hR

/-- Regular `κ`-c.c. covering bound for `possibleRange`: if `P` satisfies the `κ`-chain condition
with `κ` regular and `#ι < κ`, then `#(possibleRange R) < κ`. -/
theorem card_possibleRange_lt_of_hasChainCondition {ι Y : Type u} {κ : Cardinal.{u}}
    [HasChainCondition P κ] (hκ : κ.IsRegular) (hι : #ι < κ) {R : P → ι → Y → Prop}
    (hR : ∀ ⦃p q : P⦄ ⦃i : ι⦄ ⦃y₁ y₂ : Y⦄, R p i y₁ → R q i y₂ → y₁ ≠ y₂ → ¬ Compat p q) :
    #(possibleRange R) < κ :=
  card_iUnion_candidateValues_lt hκ hι hR

end CountableCovering

/-! ### Check-names for subsets of $\check{\mathbb{Q}}$ and forced c.c.c. -/

section CheckNameMem

variable {P : Type u} [Preorder P] {Q : Type v}

/-- Given a `P`-name `A : Set (P × Q)` for a subset of `Q̌`, a condition `p : P` forces
`q̌ ∈ A` if the conditions extending some `p'` with `(p', q) ∈ A` are dense below `p`. -/
@[expose] def ForcesMemCheck (A : Set (P × Q)) (p : P) (q : Q) : Prop :=
  IsDenseBelow p {r : P | ∃ p' : P, r ≤ p' ∧ (p', q) ∈ A}

theorem forcesMemCheck_def (A : Set (P × Q)) (p : P) (q : Q) :
    ForcesMemCheck A p q = IsDenseBelow p {r : P | ∃ p' : P, r ≤ p' ∧ (p', q) ∈ A} :=
  rfl

@[grind =]
theorem forcesMemCheck_iff {A : Set (P × Q)} {p : P} {q : Q} :
    ForcesMemCheck A p q ↔ ∀ r ≤ p, ∃ s ≤ r, ∃ p' : P, s ≤ p' ∧ (p', q) ∈ A :=
  Iff.rfl

/-- Downward persistence of `Forcing.ForcesMemCheck`. -/
theorem ForcesMemCheck.of_le {A : Set (P × Q)} {p p' : P} {q : Q}
    (hle : p' ≤ p) (h : ForcesMemCheck A p q) : ForcesMemCheck A p' q :=
  h.mono_cond hle

/-- If `(p', q) ∈ A` and `p ≤ p'`, then `p` forces `q̌ ∈ A`. -/
theorem forcesMemCheck_of_mem_of_le {A : Set (P × Q)} {p p' : P} {q : Q}
    (hle : p ≤ p') (hmem : (p', q) ∈ A) : ForcesMemCheck A p q :=
  fun r hrp ↦ ⟨r, le_rfl, p', hrp.trans hle, hmem⟩

/-- Direct membership `(p, q) ∈ A` implies `ForcesMemCheck A p q`. -/
theorem forcesMemCheck_of_mem {A : Set (P × Q)} {p : P} {q : Q} (hmem : (p, q) ∈ A) :
    ForcesMemCheck A p q :=
  forcesMemCheck_of_mem_of_le le_rfl hmem

/-- Density locality of `Forcing.ForcesMemCheck`: if conditions forcing `q̌ ∈ A` are dense below
`p`, then `p` itself forces `q̌ ∈ A`. -/
theorem forcesMemCheck_of_isDenseBelow {A : Set (P × Q)} {p : P} {q : Q}
    (hd : IsDenseBelow p {r : P | ForcesMemCheck A r q}) : ForcesMemCheck A p q := by
  intro r hrp
  obtain ⟨s, hsr, hs⟩ := hd r hrp
  obtain ⟨t, hts, p', htp', hmem⟩ := hs s le_rfl
  exact ⟨t, hts.trans hsr, p', htp', hmem⟩

/-- A condition `p₀ : P` forces a `P`-name `A : Set (P × Q)` to be countable if densely below `p₀`
there exists a compatible-single-valued forcing relation `R : P → ℕ → Q → Prop` (a `P`-name for a
partial map `ω → Q̌`) densely covering `A`. -/
@[expose] def ForcesCountableCheck (p₀ : P) (A : Set (P × Q)) : Prop :=
  IsDenseBelow p₀ {r : P |
    ∃ R : P → ℕ → Q → Prop,
      (∀ ⦃p₁ p₂ : P⦄, p₁ ≤ r → p₂ ≤ r →
        ∀ ⦃n : ℕ⦄ ⦃q₁ q₂ : Q⦄, R p₁ n q₁ → R p₂ n q₂ → q₁ ≠ q₂ → ¬ Compat p₁ p₂) ∧
      ∀ ⦃p : P⦄, p ≤ r → ∀ ⦃q : Q⦄, ForcesMemCheck A p q →
        IsDenseBelow p {s : P | ∃ n : ℕ, R s n q}}

theorem forcesCountableCheck_def (p₀ : P) (A : Set (P × Q)) :
    ForcesCountableCheck p₀ A =
      IsDenseBelow p₀ {r : P |
        ∃ R : P → ℕ → Q → Prop,
          (∀ ⦃p₁ p₂ : P⦄, p₁ ≤ r → p₂ ≤ r →
            ∀ ⦃n : ℕ⦄ ⦃q₁ q₂ : Q⦄, R p₁ n q₁ → R p₂ n q₂ → q₁ ≠ q₂ → ¬ Compat p₁ p₂) ∧
          ∀ ⦃p : P⦄, p ≤ r → ∀ ⦃q : Q⦄, ForcesMemCheck A p q →
            IsDenseBelow p {s : P | ∃ n : ℕ, R s n q}} :=
  rfl

@[grind =]
theorem forcesCountableCheck_iff {p₀ : P} {A : Set (P × Q)} :
    ForcesCountableCheck p₀ A ↔
      IsDenseBelow p₀ {r : P |
        ∃ R : P → ℕ → Q → Prop,
          (∀ ⦃p₁ p₂ : P⦄, p₁ ≤ r → p₂ ≤ r →
            ∀ ⦃n : ℕ⦄ ⦃q₁ q₂ : Q⦄, R p₁ n q₁ → R p₂ n q₂ → q₁ ≠ q₂ → ¬ Compat p₁ p₂) ∧
          ∀ ⦃p : P⦄, p ≤ r → ∀ ⦃q : Q⦄, ForcesMemCheck A p q →
            IsDenseBelow p {s : P | ∃ n : ℕ, R s n q}} :=
  Iff.rfl

/-- Ground-model countable covering of a `P`-name `A : Set (P × Q)` below `p₀ : P`: there exists a
countable ground-model set `C : Set Q` containing every `q : Q` forced into `A` by any `p ≤ p₀`. -/
@[expose] def ForcesCoveredByCountable (p₀ : P) (A : Set (P × Q)) : Prop :=
  ∃ C : Set Q, C.Countable ∧ ∀ ⦃p : P⦄, p ≤ p₀ → ∀ ⦃q : Q⦄, ForcesMemCheck A p q → q ∈ C

theorem forcesCoveredByCountable_def (p₀ : P) (A : Set (P × Q)) :
    ForcesCoveredByCountable p₀ A =
      ∃ C : Set Q, C.Countable ∧ ∀ ⦃p : P⦄, p ≤ p₀ → ∀ ⦃q : Q⦄, ForcesMemCheck A p q → q ∈ C :=
  rfl

@[grind =]
theorem forcesCoveredByCountable_iff {p₀ : P} {A : Set (P × Q)} :
    ForcesCoveredByCountable p₀ A ↔
      ∃ C : Set Q, C.Countable ∧ ∀ ⦃p : P⦄, p ≤ p₀ → ∀ ⦃q : Q⦄, ForcesMemCheck A p q → q ∈ C :=
  Iff.rfl

/-- Every ground-model countable cover witnesses `Forcing.ForcesCountableCheck` (without any chain
condition on `P`). -/
theorem ForcesCoveredByCountable.forcesCountableCheck {p₀ : P} {A : Set (P × Q)}
    (hcov : ForcesCoveredByCountable p₀ A) : ForcesCountableCheck p₀ A := by
  obtain ⟨C, hC_count, hC_cov⟩ := hcov
  intro p hp0
  refine ⟨p, le_rfl, ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ _ _ ↦ False, fun _ _ _ _ _ _ _ h ↦ h.elim, fun p' hp' q hq ↦ ?_⟩
    exact (hC_cov (hp'.trans hp0) hq).elim
  · obtain ⟨e, he⟩ := hC_count.exists_eq_range hne
    refine ⟨fun _ n q ↦ e n = q, fun _ _ _ _ _ _ _ h1 h2 hneq _ ↦ hneq (h1.symm.trans h2), ?_⟩
    intro p' hp' q hq s _
    have hqC : q ∈ range e := he ▸ hC_cov (hp'.trans hp0) hq
    obtain ⟨n, hn⟩ := hqC
    exact ⟨s, le_rfl, n, hn⟩

/-- **Check-Name Countable Covering Equivalence**: under `[HasCCC P]`, a condition `p₀ : P` forces
a `P`-name `A : Set (P × Q)` to be countable if and only if `A` is covered below `p₀` by a
countable ground-model subset of `Q`. -/
theorem forcesCountableCheck_iff_forcesCoveredByCountable [HasCCC P] {p₀ : P} {A : Set (P × Q)} :
    ForcesCountableCheck p₀ A ↔ ForcesCoveredByCountable p₀ A := by
  refine ⟨fun hcount ↦ ?_, ForcesCoveredByCountable.forcesCountableCheck⟩
  let S : Set P := {r : P | r ≤ p₀ ∧
    ∃ R : P → ℕ → Q → Prop,
      (∀ ⦃p₁ p₂ : P⦄, p₁ ≤ r → p₂ ≤ r →
        ∀ ⦃n : ℕ⦄ ⦃q₁ q₂ : Q⦄, R p₁ n q₁ → R p₂ n q₂ → q₁ ≠ q₂ → ¬ Compat p₁ p₂) ∧
      ∀ ⦃p : P⦄, p ≤ r → ∀ ⦃q : Q⦄, ForcesMemCheck A p q →
        IsDenseBelow p {s : P | ∃ n : ℕ, R s n q}}
  obtain ⟨M, hMS, hManti, hMmax⟩ := exists_maxAntichain_compat_subset S
  have hMcount : Countable M := (HasCCC.countable hManti).to_subtype
  let cov : M → Set Q := fun r ↦ possibleRangeBelow r.1 (Classical.choose (hMS r.2).2)
  have hcov_count : ∀ r : M, (cov r).Countable := fun r ↦
    countable_possibleRangeBelow_of_hasCCC r.1 (Classical.choose_spec (hMS r.2).2).1
  refine ⟨⋃ r : M, cov r, @countable_iUnion Q M cov hMcount hcov_count, ?_⟩
  intro p hp0 q hq
  obtain ⟨r', hr'p, hr'ex⟩ := hcount p hp0
  have hr'S : r' ∈ S := ⟨hr'p.trans hp0, hr'ex⟩
  obtain ⟨r, hrM, u, hur', hur⟩ := hMmax r' hr'S
  have huq : ForcesMemCheck A u q := hq.of_le (hur'.trans hr'p)
  have hdense := (Classical.choose_spec (hMS hrM).2).2 hur huq
  obtain ⟨s, hsu, n, hRs⟩ := hdense u le_rfl
  exact mem_iUnion.mpr ⟨⟨r, hrM⟩, s, hsu.trans hur, n, hRs⟩

end CheckNameMem

section CheckNames

variable {P : Type u} [Preorder P] {Q : Type v} [Preorder Q]

/-- A condition `p₀ : P` forces a `P`-name `A : Set (P × Q)` to be a forcing antichain in `Q̌` if
no strengthening `p ≤ p₀` forces two distinct compatible elements of `Q` into `A`. -/
@[expose] def ForcesAntichainCheck (p₀ : P) (A : Set (P × Q)) : Prop :=
  ∀ ⦃p : P⦄, p ≤ p₀ → ∀ ⦃q₁ q₂ : Q⦄,
    ForcesMemCheck A p q₁ → ForcesMemCheck A p q₂ → q₁ ≠ q₂ → ¬ Compat q₁ q₂

theorem forcesAntichainCheck_def (p₀ : P) (A : Set (P × Q)) :
    ForcesAntichainCheck p₀ A =
      ∀ ⦃p : P⦄, p ≤ p₀ → ∀ ⦃q₁ q₂ : Q⦄,
        ForcesMemCheck A p q₁ → ForcesMemCheck A p q₂ → q₁ ≠ q₂ → ¬ Compat q₁ q₂ :=
  rfl

@[grind =]
theorem forcesAntichainCheck_iff {p₀ : P} {A : Set (P × Q)} :
    ForcesAntichainCheck p₀ A ↔
      ∀ ⦃p : P⦄, p ≤ p₀ → ∀ ⦃q₁ q₂ : Q⦄,
        ForcesMemCheck A p q₁ → ForcesMemCheck A p q₂ → q₁ ≠ q₂ → ¬ Compat q₁ q₂ :=
  Iff.rfl

/-- Direct pairwise characterization of `Forcing.ForcesAntichainCheck`: `p₀` forces `A` to be an
antichain in `Q̌` if and only if whenever `(p₁, q₁), (p₂, q₂) ∈ A` with `q₁ ≠ q₂` and `p₁, p₂`
have a common strengthening below `p₀`, the conditions `q₁, q₂` are incompatible in `Q`. -/
theorem forcesAntichainCheck_iff_pairs {p₀ : P} {A : Set (P × Q)} :
    ForcesAntichainCheck p₀ A ↔
      ∀ ⦃p₁ p₂ : P⦄ ⦃q₁ q₂ : Q⦄, (p₁, q₁) ∈ A → (p₂, q₂) ∈ A →
        (∃ r ≤ p₀, r ≤ p₁ ∧ r ≤ p₂) → q₁ ≠ q₂ → ¬ Compat q₁ q₂ := by
  constructor
  · intro h p₁ p₂ q₁ q₂ h1 h2 ⟨r, hr0, hr1, hr2⟩ hne
    exact h hr0 (forcesMemCheck_of_mem_of_le hr1 h1) (forcesMemCheck_of_mem_of_le hr2 h2) hne
  · intro h p hp0 q₁ q₂ hq₁ hq₂ hne
    obtain ⟨r₁, hr₁p, p₁, hr₁p₁, hmem₁⟩ := hq₁ p le_rfl
    obtain ⟨r₂, hr₂r₁, p₂, hr₂p₂, hmem₂⟩ := hq₂ r₁ hr₁p
    exact h hmem₁ hmem₂ ⟨r₂, (hr₂r₁.trans hr₁p).trans hp0, hr₂r₁.trans hr₁p₁, hr₂p₂⟩ hne

/-- Every forcing antichain `B ⊆ P × Q` viewed as a `P`-name is forced by every `p₀ : P` to be an
antichain in `Q̌`. -/
theorem forcesAntichainCheck_of_isAntichain_prod {B : Set (P × Q)}
    (hB : IsAntichain (Compat (P := P × Q)) B) (p₀ : P) :
    ForcesAntichainCheck p₀ B := by
  rw [forcesAntichainCheck_iff_pairs]
  intro p₁ p₂ q₁ q₂ h1 h2 ⟨r, _, hr1, hr2⟩ hne hcompatQ
  have hne_pair : (p₁, q₁) ≠ (p₂, q₂) := fun heq ↦ hne (congrArg Prod.snd heq)
  exact hB h1 h2 hne_pair (compat_prod_iff.mpr ⟨⟨r, hr1, hr2⟩, hcompatQ⟩)

end CheckNames

section ForcesCheckCCCDef

variable {P : Type u} [Preorder P]

/-- A condition `p₀ : P` forces `Q̌` to satisfy the countable chain condition if every `P`-name
`A : Set (P × Q)` forced by `p₀` to be an antichain in `Q̌` is forced by `p₀` to be countable. -/
@[expose] def ForcesCheckCCC (p₀ : P) (Q : Type v) [Preorder Q] : Prop :=
  ∀ A : Set (P × Q), ForcesAntichainCheck p₀ A → ForcesCountableCheck p₀ A

theorem forcesCheckCCC_def (p₀ : P) (Q : Type v) [Preorder Q] :
    ForcesCheckCCC p₀ Q =
      ∀ A : Set (P × Q), ForcesAntichainCheck p₀ A → ForcesCountableCheck p₀ A :=
  rfl

variable {Q : Type v} [Preorder Q]

@[grind =]
theorem forcesCheckCCC_iff {p₀ : P} :
    ForcesCheckCCC p₀ Q ↔
      ∀ A : Set (P × Q), ForcesAntichainCheck p₀ A → ForcesCountableCheck p₀ A :=
  Iff.rfl

/-- Downward persistence of `Forcing.ForcesCheckCCC`: if `p₀` forces `Q̌` to be c.c.c. and
`p₁ ≤ p₀`, then `p₁` forces `Q̌` to be c.c.c. -/
theorem ForcesCheckCCC.of_le {p₀ p₁ : P} (hle : p₁ ≤ p₀) (h : ForcesCheckCCC p₀ Q) :
    ForcesCheckCCC p₁ Q := by
  intro A hA
  let A' : Set (P × Q) := {x : P × Q | x.1 ≤ p₁ ∧ ForcesMemCheck A x.1 x.2}
  have hmem_iff : ∀ ⦃p : P⦄, p ≤ p₁ → ∀ ⦃q : Q⦄,
      ForcesMemCheck A' p q ↔ ForcesMemCheck A p q := by
    intro p hp1 q
    constructor
    · intro h' r hrp
      obtain ⟨s, hsr, p', hsp', -, hp'mem⟩ := h' r hrp
      obtain ⟨t, hts, p'', htp'', hmem⟩ := (hp'mem.of_le hsp') s le_rfl
      exact ⟨t, hts.trans hsr, p'', htp'', hmem⟩
    · intro h'
      exact forcesMemCheck_of_mem ⟨hp1, h'⟩
  have hA' : ForcesAntichainCheck p₀ A' := by
    rw [forcesAntichainCheck_iff_pairs]
    intro r₁ r₂ q₁ q₂ h1 h2 ⟨u, _, hur₁, hur₂⟩ hne
    exact hA (hur₁.trans h1.1) (h1.2.of_le hur₁) (h2.2.of_le hur₂) hne
  have hcount : ForcesCountableCheck p₀ A' := h A' hA'
  intro p hp1
  obtain ⟨r, hrp, R, hR_sv, hR_cov⟩ := hcount p (hp1.trans hle)
  refine ⟨r, hrp, R, hR_sv, fun p' hp' q hq ↦ ?_⟩
  exact hR_cov hp' ((hmem_iff (hp'.trans (hrp.trans hp1))).mpr hq)

/-- Under `[HasCCC P]`, `ForcesCheckCCC p₀ Q` is equivalent to ground-model countable covering of
every `P`-name forced by `p₀` to be an antichain in `Q̌`. -/
theorem forcesCheckCCC_iff_forcesCoveredByCountable [HasCCC P] {p₀ : P} :
    ForcesCheckCCC p₀ Q ↔
      ∀ A : Set (P × Q), ForcesAntichainCheck p₀ A → ForcesCoveredByCountable p₀ A := by
  simp only [forcesCheckCCC_iff, forcesCountableCheck_iff_forcesCoveredByCountable]

end ForcesCheckCCCDef

/-! ### Kunen's product c.c.c. forcing theorem -/

section ProductCCC

variable {P : Type u} [Preorder P] {Q : Type v} [Preorder Q]

/-- If `P × Q` satisfies c.c.c. and `Q` is nonempty, then `P` satisfies c.c.c. -/
theorem HasCCC.fst [Nonempty Q] (hPQ : HasCCC (P × Q)) : HasCCC P :=
  let ⟨q₀⟩ := ‹Nonempty Q›
  hasCCC_of_injective_compat_reflecting hPQ (fun p ↦ (p, q₀))
    (fun _ _ h ↦ (Prod.mk.inj h).1) (fun h ↦ (compat_prod_iff.mp h).1)

/-- If `P × Q` satisfies c.c.c. and `P` is nonempty, then `Q` satisfies c.c.c. -/
theorem HasCCC.snd [Nonempty P] (hPQ : HasCCC (P × Q)) : HasCCC Q :=
  let ⟨p₀⟩ := ‹Nonempty P›
  hasCCC_of_injective_compat_reflecting hPQ (fun q ↦ (p₀, q))
    (fun _ _ h ↦ (Prod.mk.inj h).2) (fun h ↦ (compat_prod_iff.mp h).2)

/-- Forward direction of Kunen's product c.c.c. theorem (without any hypotheses on `P` or `Q`):
if `P × Q` satisfies c.c.c., then every `p₀ : P` forces `Q̌` to be c.c.c. -/
theorem HasCCC.forcesCheckCCC (hPQ : HasCCC (P × Q)) (p₀ : P) : ForcesCheckCCC p₀ Q := by
  let _ := hPQ
  intro A hA
  apply ForcesCoveredByCountable.forcesCountableCheck
  let C : Set Q := {q : Q | ∃ p ≤ p₀, ForcesMemCheck A p q}
  refine ⟨C, ?_, fun p hp0 q hq ↦ ⟨p, hp0, hq⟩⟩
  let f : C → P := fun q ↦ Classical.choose q.2
  have hf_le : ∀ q : C, f q ≤ p₀ := fun q ↦ (Classical.choose_spec q.2).1
  have hf_mem : ∀ q : C, ForcesMemCheck A (f q) q.1 := fun q ↦ (Classical.choose_spec q.2).2
  let g : C → P × Q := fun q ↦ (f q, q.1)
  have hg_inj : Function.Injective g := fun _ _ h ↦ Subtype.ext (congrArg Prod.snd h)
  have hB_anti : IsAntichain (Compat (P := P × Q)) (range g) := by
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne hcompat
    have hq_ne : q₁.1 ≠ q₂.1 := fun h ↦ hne (congrArg g (Subtype.ext h))
    obtain ⟨⟨r, hr₁, hr₂⟩, hcompatQ⟩ := compat_prod_iff.mp hcompat
    exact hA (hr₁.trans (hf_le q₁)) ((hf_mem q₁).of_le hr₁) ((hf_mem q₂).of_le hr₂) hq_ne hcompatQ
  exact countable_of_injective_range_antichain g hg_inj hB_anti

/-- **Kunen's Product c.c.c. Theorem (Top-Free Form)**: if `P` satisfies `[HasCCC P]`, then
`P × Q` satisfies c.c.c. if and only if every condition `p₀ : P` forces `Q̌` to be c.c.c. -/
theorem hasCCC_prod_iff_forall_forcesCheckCCC [HasCCC P] :
    HasCCC (P × Q) ↔ ∀ p₀ : P, ForcesCheckCCC p₀ Q := by
  refine ⟨fun hPQ p₀ ↦ hPQ.forcesCheckCCC p₀, fun hforce ↦ ⟨fun B hB ↦ ?_⟩⟩
  -- Step 1: Choose a countable maximal antichain `M` in `P` and ground covers for `m ∈ M`.
  obtain ⟨M, hMmax⟩ := exists_maxAntichain_compat (P := P)
  have hManti : IsAntichain (Compat (P := P)) M := hMmax.1
  have hMpred : IsPredense M := (isMaxAntichain_compat_iff.mp hMmax).2
  have hMcount : M.Countable := HasCCC.countable hManti
  have hcov : ∀ p₀ : P, ∃ C : Set Q, C.Countable ∧
      ∀ ⦃p : P⦄, p ≤ p₀ → ∀ ⦃q : Q⦄, ForcesMemCheck B p q → q ∈ C := fun p₀ ↦
    forcesCountableCheck_iff_forcesCoveredByCountable.mp
      (hforce p₀ B (forcesAntichainCheck_of_isAntichain_prod hB p₀))
  -- Step 2: Every second coordinate of `B` lies in the countable union `C = ⋃ m ∈ M, C_m`.
  let C : Set Q := ⋃ p₀ ∈ M, Classical.choose (hcov p₀)
  have hC_count : C.Countable :=
    hMcount.biUnion fun p₀ _ ↦ (Classical.choose_spec (hcov p₀)).1
  have hB_snd : ∀ x ∈ B, x.2 ∈ C := by
    intro ⟨p, q⟩ hmem
    obtain ⟨p₀, hp₀M, r, hrp, hrp₀⟩ := hMpred p
    have hr_mem : ForcesMemCheck B r q := forcesMemCheck_of_mem_of_le hrp hmem
    exact mem_biUnion hp₀M ((Classical.choose_spec (hcov p₀)).2 hrp₀ hr_mem)
  -- Step 3: Each fiber `{x ∈ B | x.2 = q}` projects onto an antichain in `P`, hence is countable.
  have hfiber_count : ∀ q ∈ C, ({x ∈ B | x.2 = q}).Countable := by
    intro q _
    let F : Set P := {p : P | (p, q) ∈ B}
    have hF_anti : IsAntichain (Compat (P := P)) F := by
      intro p₁ hp₁ p₂ hp₂ hne hcompatP
      exact hB hp₁ hp₂ (fun h ↦ hne (congrArg Prod.fst h))
        (compat_prod_iff.mpr ⟨hcompatP, Compat.refl q⟩)
    have hF_count : F.Countable := HasCCC.countable hF_anti
    have heq : {x ∈ B | x.2 = q} = (fun p ↦ (p, q)) '' F := by
      ext ⟨p, q'⟩
      constructor
      · rintro ⟨hmem, rfl⟩
        exact ⟨p, hmem, rfl⟩
      · rintro ⟨p', hmem, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨hmem, rfl⟩
    rw [heq]
    exact hF_count.image (fun p ↦ (p, q))
  -- Step 4: Cover `B` by the countable union of its countable fibers over `C`.
  have hB_sub : B ⊆ ⋃ q ∈ C, {x ∈ B | x.2 = q} := fun x hx ↦
    mem_biUnion (hB_snd x hx) ⟨hx, rfl⟩
  exact (hC_count.biUnion hfiber_count).mono hB_sub

/-- **Kunen's Product c.c.c. Theorem (Top Condition Form)**: if `P` has a greatest element `⊤`
and satisfies `[HasCCC P]`, then `P × Q` satisfies c.c.c. if and only if `⊤` forces `Q̌` to be
c.c.c. -/
theorem hasCCC_prod_iff_forcesCheckCCC_top [OrderTop P] [HasCCC P] :
    HasCCC (P × Q) ↔ ForcesCheckCCC (⊤ : P) Q := by
  rw [hasCCC_prod_iff_forall_forcesCheckCCC]
  exact ⟨fun h ↦ h ⊤, fun h p₀ ↦ h.of_le le_top⟩

/-- **Kunen's Product c.c.c. Theorem (Full Equivalence)**: if `P` has a greatest element `⊤` and
`Q` is nonempty, then `P × Q` satisfies c.c.c. if and only if `P` satisfies c.c.c. and `⊤` forces
`Q̌` to be c.c.c. -/
theorem hasCCC_prod_iff_and_forcesCheckCCC_top [OrderTop P] [Nonempty Q] :
    HasCCC (P × Q) ↔ HasCCC P ∧ ForcesCheckCCC (⊤ : P) Q := by
  constructor
  · intro hPQ
    exact ⟨hPQ.fst, hPQ.forcesCheckCCC ⊤⟩
  · rintro ⟨hP, htop⟩
    exact (@hasCCC_prod_iff_forcesCheckCCC_top P _ Q _ _ hP).mpr htop

end ProductCCC

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive witness: `BinaryTreeCond` (Cohen forcing on `{0, 1}^{<ω}`, which is nontrivial and
c.c.c.) forces `BinaryTreeCond` to be c.c.c. -/
theorem forcesCheckCCC_top_binaryTreeCond :
    ForcesCheckCCC (⊤ : BinaryTreeCond) BinaryTreeCond :=
  hasCCC_prod_iff_forcesCheckCCC_top.mp (inferInstance : HasCCC (BinaryTreeCond × BinaryTreeCond))

/-- Negative witness: `BinaryTreeCond` does not force the nontrivial nonzero power-set poset
`{s : Set (Set ℕ) // s ≠ ⊥}` to be c.c.c. -/
theorem not_forcesCheckCCC_top_binaryTreeCond_nonzeroPowerset :
    ¬ ForcesCheckCCC (⊤ : BinaryTreeCond) {s : Set (Set ℕ) // s ≠ ⊥} := by
  rw [← hasCCC_prod_iff_forcesCheckCCC_top]
  intro hPQ
  exact not_hasCCC_nonzeroPowerset_set_nat hPQ.snd

end Witnesses

end Forcing
