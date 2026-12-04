module

public import PaperLib.Topology.Sets.IdealTopology.LocalFunction
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# $\sigma$-Ideals and Ideal Cardinal Invariants

This module develops countably additive set ideals (`Order.Ideal.IsSigmaIdeal`) and the four
standard cardinal invariants of a set ideal `I : Order.Ideal (Set X)` on an arbitrary universe-`u`
type `X`:

1. **$\sigma$-ideals (`Order.Ideal.IsSigmaIdeal`)**: closure under countable unions (`⋃₀ 𝒜 ∈ I`
   for countable `𝒜` with all members in `I`), indexed `⋃ i, f i ∈ I` helpers, and closure
   verification for `PaperLib.Order.Ideal.countable X`, `⊥`, `⊤`, and `Order.Ideal.principal S`.
2. **Cardinal invariants of an ideal**:
   - `Order.Ideal.idealAdd I` ($\mathrm{add}(\mathcal{I})$): least cardinality of a subfamily
     `𝒜 ⊆ I` with `⋃₀ 𝒜 ∉ I`;
   - `Order.Ideal.idealNon I` ($\mathrm{non}(\mathcal{I})$): least cardinality of a subset
     `A ⊆ X` with `A ∉ I`;
   - `Order.Ideal.idealCov I` ($\mathrm{cov}(\mathcal{I})$): least cardinality of a subfamily
     `𝒜 ⊆ I` covering `X`;
   - `Order.Ideal.idealCof I` ($\mathrm{cof}(\mathcal{I})$): least cardinality of a cofinal
     subfamily `𝒜 ⊆ I`.
3. **Guards, attainment, inequalities, and evaluations**: `BddBelow` and `Nonempty` guards for the
   defining cardinal sets, attainment witnesses, `idealAdd ≤ idealCov`, `idealAdd ≤ idealCof`,
   `idealNon ≤ idealCof`, `1 ≤ idealCof` together with the dichotomy
   `idealCof I = 1 ∨ ℵ₀ ≤ idealCof I`, `ℵ₁ ≤ idealAdd` for $\sigma$-ideals, and evaluations on
   `PaperLib.Order.Ideal.countable`, `Order.Ideal.principal`, `⊥`, and `⊤`.
4. **Concrete examples**: evaluations and examples on $\mathbb{R}$ and $\mathbb{N}$.

## Main declarations

- `Order.Ideal.IsSigmaIdeal`, `Order.Ideal.isSigmaIdeal_def`, `Order.Ideal.isSigmaIdeal_iff`,
  `Order.Ideal.IsSigmaIdeal.sUnion_mem`, `Order.Ideal.IsSigmaIdeal.iUnion_mem`,
  `Order.Ideal.isSigmaIdeal_countable`.
- `Order.Ideal.idealAdd`, `Order.Ideal.idealNon`, `Order.Ideal.idealCov`,
  `Order.Ideal.idealCof` and their `_def` / guard / attainment / bound theorems.
- `Order.Ideal.one_le_idealCof`, `Order.Ideal.idealCof_eq_one_or_aleph0_le`,
  `Order.Ideal.idealAdd_le_idealCov`, `Order.Ideal.idealAdd_le_idealCof`,
  `Order.Ideal.idealNon_le_idealCof`, `Order.Ideal.IsSigmaIdeal.aleph_one_le_idealAdd`.
- `Order.Ideal.idealNon_countable`, `Order.Ideal.idealCov_countable`,
  `Order.Ideal.idealCof_principal`, `Order.Ideal.idealNon_bot`, `Order.Ideal.idealCov_top`.
-/

public section

open Set
open scoped Cardinal

universe u

namespace Order.Ideal

section SigmaIdeal

variable {X : Type u}

/-- A set ideal `I : Order.Ideal (Set X)` is a **$\sigma$-ideal** if it is closed under countable
unions: whenever `𝒜 ⊆ I` is countable, `⋃₀ 𝒜 ∈ I`. -/
@[expose]
def IsSigmaIdeal (I : Order.Ideal (Set X)) : Prop :=
  ∀ 𝒜 : Set (Set X), 𝒜.Countable → (∀ A ∈ 𝒜, A ∈ I) → ⋃₀ 𝒜 ∈ I

/-- Definitional unfolding of `Order.Ideal.IsSigmaIdeal`. -/
lemma isSigmaIdeal_def (I : Order.Ideal (Set X)) :
    IsSigmaIdeal I =
      (∀ 𝒜 : Set (Set X), 𝒜.Countable → (∀ A ∈ 𝒜, A ∈ I) → ⋃₀ 𝒜 ∈ I) :=
  rfl

/-- Characterization of `Order.Ideal.IsSigmaIdeal`. -/
lemma isSigmaIdeal_iff {I : Order.Ideal (Set X)} :
    IsSigmaIdeal I ↔ ∀ 𝒜 : Set (Set X), 𝒜.Countable → (∀ A ∈ 𝒜, A ∈ I) → ⋃₀ 𝒜 ∈ I :=
  Iff.rfl

/-- Closure of a $\sigma$-ideal under countable `sUnion`. -/
theorem IsSigmaIdeal.sUnion_mem {I : Order.Ideal (Set X)} (hI : IsSigmaIdeal I)
    {𝒜 : Set (Set X)} (hcnt : 𝒜.Countable) (h𝒜 : ∀ A ∈ 𝒜, A ∈ I) : ⋃₀ 𝒜 ∈ I :=
  hI 𝒜 hcnt h𝒜

/-- Closure of a $\sigma$-ideal under countable `biUnion`. -/
theorem IsSigmaIdeal.biUnion_mem {ι : Type*} {I : Order.Ideal (Set X)} (hI : IsSigmaIdeal I)
    {s : Set ι} (hs : s.Countable) {f : ι → Set X} (hf : ∀ i ∈ s, f i ∈ I) :
    (⋃ i ∈ s, f i) ∈ I := by
  have heq : (⋃ i ∈ s, f i) = ⋃₀ (f '' s) := by
    ext x
    simp
  rw [heq]
  refine hI.sUnion_mem (hs.image f) ?_
  rintro _ ⟨i, hi, rfl⟩
  exact hf i hi

/-- Closure of a $\sigma$-ideal under countable indexed `iUnion`. -/
theorem IsSigmaIdeal.iUnion_mem {ι : Type*} [Countable ι] {I : Order.Ideal (Set X)}
    (hI : IsSigmaIdeal I) {f : ι → Set X} (hf : ∀ i : ι, f i ∈ I) : (⋃ i : ι, f i) ∈ I := by
  rw [← Set.sUnion_range]
  refine hI.sUnion_mem (Set.countable_range f) ?_
  rintro _ ⟨i, rfl⟩
  exact hf i

/-- Any $\sigma$-ideal containing every singleton contains `PaperLib.Order.Ideal.countable X`. -/
theorem IsSigmaIdeal.countable_le {I : Order.Ideal (Set X)} (hI : IsSigmaIdeal I)
    (hsing : ∀ x : X, ({x} : Set X) ∈ I) : PaperLib.Order.Ideal.countable X ≤ I := by
  intro A hA
  have hcnt : Countable A := (PaperLib.Order.Ideal.mem_countable.mp hA).to_subtype
  have heq : A = ⋃ x : A, ({x.1} : Set X) := by
    ext y
    simp
  rw [heq]
  exact hI.iUnion_mem fun x ↦ hsing x.1

/-- The countable ideal `PaperLib.Order.Ideal.countable X` is a $\sigma$-ideal on every type
`X`. -/
theorem isSigmaIdeal_countable (X : Type u) :
    IsSigmaIdeal (PaperLib.Order.Ideal.countable X) := by
  intro 𝒜 hcnt h𝒜
  rw [PaperLib.Order.Ideal.mem_countable]
  exact hcnt.sUnion fun A hA ↦ PaperLib.Order.Ideal.mem_countable.mp (h𝒜 A hA)

/-- The bottom ideal `⊥` is a $\sigma$-ideal on every type `X`. -/
theorem isSigmaIdeal_bot (X : Type u) : IsSigmaIdeal (⊥ : Order.Ideal (Set X)) := by
  intro 𝒜 _ h𝒜
  have hemp : ⋃₀ 𝒜 = ∅ := by
    ext x
    simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A hA hxA
    have hA_bot : A = ∅ := by
      have hA_mem := h𝒜 A hA
      rwa [← Order.Ideal.principal_bot, mem_principal, Set.bot_eq_empty, Set.subset_empty_iff]
        at hA_mem
    rw [hA_bot] at hxA
    exact hxA
  rw [hemp]
  exact (⊥ : Order.Ideal (Set X)).bot_mem

/-- The top ideal `⊤` is a $\sigma$-ideal on every type `X`. -/
theorem isSigmaIdeal_top (X : Type u) : IsSigmaIdeal (⊤ : Order.Ideal (Set X)) :=
  fun _ _ _ ↦ trivial

/-- Every principal ideal `Order.Ideal.principal S` is a $\sigma$-ideal. -/
theorem isSigmaIdeal_principal (S : Set X) : IsSigmaIdeal (Order.Ideal.principal S) := by
  intro 𝒜 _ h𝒜
  rw [mem_principal]
  exact Set.sUnion_subset fun A hA ↦ mem_principal.mp (h𝒜 A hA)

end SigmaIdeal

section IdealInvariantsDefs

variable {X : Type u}

/-- The **additivity** $\mathrm{add}(\mathcal{I})$ of a set ideal `I : Order.Ideal (Set X)`: the
minimum cardinality of a subfamily `𝒜 ⊆ I` whose union does not belong to `I`. -/
@[expose]
noncomputable def idealAdd (I : Order.Ideal (Set X)) : Cardinal.{u} :=
  sInf {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 ∉ I)}

lemma idealAdd_def (I : Order.Ideal (Set X)) :
    idealAdd I = sInf {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 ∉ I)} :=
  rfl

/-- The **uniformity** $\mathrm{non}(\mathcal{I})$ of a set ideal `I : Order.Ideal (Set X)`: the
minimum cardinality of a subset `A ⊆ X` not belonging to `I`. -/
@[expose]
noncomputable def idealNon (I : Order.Ideal (Set X)) : Cardinal.{u} :=
  sInf {#A | (A : Set X) (_ : A ∉ I)}

lemma idealNon_def (I : Order.Ideal (Set X)) :
    idealNon I = sInf {#A | (A : Set X) (_ : A ∉ I)} :=
  rfl

/-- The **covering number** $\mathrm{cov}(\mathcal{I})$ of a set ideal `I : Order.Ideal (Set X)`:
the minimum cardinality of a subfamily `𝒜 ⊆ I` whose union equals `Set.univ`. -/
@[expose]
noncomputable def idealCov (I : Order.Ideal (Set X)) : Cardinal.{u} :=
  sInf {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 = Set.univ)}

lemma idealCov_def (I : Order.Ideal (Set X)) :
    idealCov I = sInf {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 = Set.univ)} :=
  rfl

/-- The **cofinality** $\mathrm{cof}(\mathcal{I})$ of a set ideal `I : Order.Ideal (Set X)`: the
minimum cardinality of a cofinal subfamily `𝒜 ⊆ I`. -/
@[expose]
noncomputable def idealCof (I : Order.Ideal (Set X)) : Cardinal.{u} :=
  sInf {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B)}

lemma idealCof_def (I : Order.Ideal (Set X)) :
    idealCof I =
      sInf {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B)} :=
  rfl

private lemma bddBelow_idealAdd_set (I : Order.Ideal (Set X)) :
    BddBelow {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 ∉ I)} :=
  OrderBot.bddBelow _

private lemma bddBelow_idealNon_set (I : Order.Ideal (Set X)) :
    BddBelow {#A | (A : Set X) (_ : A ∉ I)} :=
  OrderBot.bddBelow _

private lemma bddBelow_idealCov_set (I : Order.Ideal (Set X)) :
    BddBelow {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 = Set.univ)} :=
  OrderBot.bddBelow _

private lemma bddBelow_idealCof_set (I : Order.Ideal (Set X)) :
    BddBelow {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B)} :=
  OrderBot.bddBelow _

/-- Nonemptiness of the defining set for `Order.Ideal.idealAdd`. -/
theorem nonempty_idealAdd_set_iff (I : Order.Ideal (Set X)) :
    {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 ∉ I)}.Nonempty ↔
      ⋃₀ (I : Set (Set X)) ∉ I := by
  constructor
  · rintro ⟨_, 𝒜, ⟨h𝒜, hnot⟩, rfl⟩ hmem
    exact hnot (I.lower (Set.sUnion_subset_sUnion h𝒜) hmem)
  · intro hnot
    exact ⟨#(I : Set (Set X)), (I : Set (Set X)), ⟨fun _ hA ↦ hA, hnot⟩, rfl⟩

/-- Nonemptiness of the defining set for `Order.Ideal.idealNon`. -/
theorem nonempty_idealNon_set_iff (I : Order.Ideal (Set X)) :
    {#A | (A : Set X) (_ : A ∉ I)}.Nonempty ↔ I.IsProper := by
  rw [isProper_iff_top_notMem, Set.top_eq_univ]
  constructor
  · rintro ⟨_, A, hA, rfl⟩ huniv
    exact hA (I.lower (Set.subset_univ A) huniv)
  · intro huniv
    exact ⟨#(Set.univ : Set X), Set.univ, huniv, rfl⟩

/-- Nonemptiness of the defining set for `Order.Ideal.idealCov`. -/
theorem nonempty_idealCov_set_iff (I : Order.Ideal (Set X)) :
    {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 = Set.univ)}.Nonempty ↔
      ∀ x : X, ({x} : Set X) ∈ I := by
  constructor
  · rintro ⟨_, 𝒜, ⟨h𝒜, huniv⟩, rfl⟩ x
    have hx : x ∈ ⋃₀ 𝒜 := huniv.symm ▸ Set.mem_univ x
    rcases Set.mem_sUnion.mp hx with ⟨A, hA, hxA⟩
    exact I.lower (Set.singleton_subset_iff.mpr hxA) (h𝒜 A hA)
  · intro hsing
    refine ⟨#(Set.range fun x : X ↦ ({x} : Set X)),
      Set.range fun x : X ↦ ({x} : Set X), ⟨?_, ?_⟩, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact hsing x
    · ext x
      simp

/-- The defining set for `Order.Ideal.idealCof` is always nonempty. -/
theorem nonempty_idealCof_set (I : Order.Ideal (Set X)) :
    {#𝒜 | (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, A ∈ I) ∧ ∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B)}.Nonempty :=
  ⟨#(I : Set (Set X)), (I : Set (Set X)), ⟨fun _ hA ↦ hA, fun A hA ↦ ⟨A, hA, le_rfl⟩⟩, rfl⟩

end IdealInvariantsDefs

section IdealInvariantsAPI

variable {X : Type u} {I : Order.Ideal (Set X)}

/-- Any family `𝒜 ⊆ I` with `⋃₀ 𝒜 ∉ I` bounds `idealAdd I ≤ #𝒜`. -/
lemma idealAdd_le_of_sUnion_notMem {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, A ∈ I)
    (hnot : ⋃₀ 𝒜 ∉ I) : idealAdd I ≤ #𝒜 :=
  csInf_le (bddBelow_idealAdd_set I) ⟨𝒜, ⟨h𝒜, hnot⟩, rfl⟩

/-- Any subset `A ∉ I` bounds `idealNon I ≤ #A`. -/
lemma idealNon_le_of_notMem {A : Set X} (hA : A ∉ I) : idealNon I ≤ #A :=
  csInf_le (bddBelow_idealNon_set I) ⟨A, hA, rfl⟩

/-- Any subset of cardinality strictly less than `idealNon I` belongs to `I`. -/
theorem mem_of_card_lt_idealNon {A : Set X} (h : #A < idealNon I) : A ∈ I := by
  by_contra hnot
  exact not_le_of_gt h (idealNon_le_of_notMem hnot)

/-- For any proper ideal `I`, there exists `A ∉ I` realizing `idealNon I`. -/
theorem exists_notMem_card_eq_idealNon (hI : I.IsProper) :
    ∃ A : Set X, A ∉ I ∧ #A = idealNon I :=
  let ⟨A, hA, hcard⟩ := csInf_mem ((nonempty_idealNon_set_iff I).mpr hI); ⟨A, hA, hcard⟩

/-- Any cover `𝒜 ⊆ I` with `⋃₀ 𝒜 = Set.univ` bounds `idealCov I ≤ #𝒜`. -/
lemma idealCov_le_of_sUnion_eq_univ {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, A ∈ I)
    (hcov : ⋃₀ 𝒜 = Set.univ) : idealCov I ≤ #𝒜 :=
  csInf_le (bddBelow_idealCov_set I) ⟨𝒜, ⟨h𝒜, hcov⟩, rfl⟩

/-- If every singleton belongs to `I`, there exists a covering subfamily `𝒜 ⊆ I` realizing
`idealCov I`. -/
theorem exists_sUnion_eq_univ_card_eq_idealCov (hsing : ∀ x : X, ({x} : Set X) ∈ I) :
    ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = idealCov I :=
  let ⟨𝒜, h𝒜, hcard⟩ := csInf_mem ((nonempty_idealCov_set_iff I).mpr hsing)
  ⟨𝒜, h𝒜.1, h𝒜.2, hcard⟩

/-- Any subfamily `𝒜 ⊆ I` of cardinality strictly less than `idealCov I` does not cover
`Set.univ`. -/
theorem sUnion_ne_univ_of_card_lt_idealCov {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, A ∈ I)
    (hcard : #𝒜 < idealCov I) : ⋃₀ 𝒜 ≠ Set.univ := by
  intro hcov
  exact not_le_of_gt hcard (idealCov_le_of_sUnion_eq_univ h𝒜 hcov)

/-- Any cofinal subfamily `𝒜 ⊆ I` bounds `idealCof I ≤ #𝒜`. -/
lemma idealCof_le_of_cofinal {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, A ∈ I)
    (hcof : ∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B) : idealCof I ≤ #𝒜 :=
  csInf_le (bddBelow_idealCof_set I) ⟨𝒜, ⟨h𝒜, hcof⟩, rfl⟩

/-- Every ideal `I : Order.Ideal (Set X)` admits a cofinal subfamily `𝒜 ⊆ I` realizing
`idealCof I`. -/
theorem exists_cofinal_card_eq_idealCof (I : Order.Ideal (Set X)) :
    ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ (∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B) ∧ #𝒜 = idealCof I :=
  let ⟨𝒜, h𝒜, hcard⟩ := csInf_mem (nonempty_idealCof_set I)
  ⟨𝒜, h𝒜.1, h𝒜.2, hcard⟩

/-- Every ideal satisfies `1 ≤ idealCof I`. -/
theorem one_le_idealCof (I : Order.Ideal (Set X)) : 1 ≤ idealCof I := by
  obtain ⟨𝒜, -, hcof, hcard⟩ := exists_cofinal_card_eq_idealCof I
  obtain ⟨B, hB, -⟩ := hcof ∅ I.bot_mem
  have : Nonempty 𝒜 := ⟨⟨B, hB⟩⟩
  rw [← hcard, Cardinal.one_le_iff_pos, pos_iff_ne_zero]
  exact Cardinal.mk_ne_zero _

/-- For every ideal `I : Order.Ideal (Set X)`, either `idealCof I = 1` (if `I` is principal) or
`ℵ₀ ≤ idealCof I`. -/
theorem idealCof_eq_one_or_aleph0_le (I : Order.Ideal (Set X)) :
    idealCof I = 1 ∨ ℵ₀ ≤ idealCof I := by
  by_cases hinf : ℵ₀ ≤ idealCof I
  · exact Or.inr hinf
  · left
    refine le_antisymm ?_ (one_le_idealCof I)
    obtain ⟨𝒜, h𝒜, hcof, hcard⟩ := exists_cofinal_card_eq_idealCof I
    have hfin : 𝒜.Finite := Cardinal.lt_aleph0_iff_finite.mp (hcard.symm ▸ not_le.mp hinf)
    have hmem : ⋃₀ 𝒜 ∈ I := by
      have hs : ∀ s : Finset (Set X), (∀ A ∈ s, A ∈ I) → (⋃ A ∈ (s : Set (Set X)), A) ∈ I := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simpa using I.bot_mem
        | @insert A s _ ih =>
          intro hsub
          rw [Finset.coe_insert, Set.biUnion_insert]
          exact I.sup_mem (hsub A (Finset.mem_insert_self A s))
            (ih fun B hB ↦ hsub B (Finset.mem_insert_of_mem hB))
      have heq : ⋃₀ 𝒜 = ⋃ A ∈ (hfin.toFinset : Set (Set X)), A := by
        ext x
        simp
      rw [heq]
      exact hs hfin.toFinset fun A hA ↦ h𝒜 A (hfin.mem_toFinset.mp hA)
    have hcof_sing : ∀ A ∈ I, ∃ B ∈ ({⋃₀ 𝒜} : Set (Set X)), A ⊆ B := by
      intro A hA
      obtain ⟨B, hB𝒜, hAB⟩ := hcof A hA
      exact ⟨⋃₀ 𝒜, Set.mem_singleton _, hAB.trans (Set.subset_sUnion_of_mem hB𝒜)⟩
    have hle := idealCof_le_of_cofinal (𝒜 := {⋃₀ 𝒜})
      (fun _ h ↦ (Set.mem_singleton_iff.mp h).symm ▸ hmem) hcof_sing
    simpa using hle

/-- Whenever `I` is proper and covers `X` (so singletons belong to `I`),
`idealAdd I ≤ idealCov I`. -/
theorem idealAdd_le_idealCov (hI : I.IsProper) (hsing : ∀ x : X, ({x} : Set X) ∈ I) :
    idealAdd I ≤ idealCov I := by
  obtain ⟨𝒜, h𝒜, hcov, hcard⟩ := exists_sUnion_eq_univ_card_eq_idealCov hsing
  rw [← hcard]
  exact idealAdd_le_of_sUnion_notMem h𝒜 (by
    rw [hcov]
    exact (isProper_iff_top_notMem.mp hI))

/-- Whenever `⋃₀ (I : Set (Set X)) ∉ I`, `idealAdd I ≤ idealCof I`. -/
theorem idealAdd_le_idealCof (hnot : ⋃₀ (I : Set (Set X)) ∉ I) :
    idealAdd I ≤ idealCof I := by
  obtain ⟨𝒜, h𝒜, hcof, hcard⟩ := exists_cofinal_card_eq_idealCof I
  have heq : ⋃₀ 𝒜 = ⋃₀ (I : Set (Set X)) := by
    refine Set.Subset.antisymm (Set.sUnion_subset_sUnion h𝒜) ?_
    rintro x ⟨A, hA, hxA⟩
    obtain ⟨B, hB𝒜, hAB⟩ := hcof A hA
    exact Set.mem_sUnion.mpr ⟨B, hB𝒜, hAB hxA⟩
  rw [← hcard]
  exact idealAdd_le_of_sUnion_notMem h𝒜 (heq ▸ hnot)

/-- Whenever `I` is proper, `idealNon I ≤ idealCof I`. -/
theorem idealNon_le_idealCof (hI : I.IsProper) :
    idealNon I ≤ idealCof I := by
  obtain ⟨𝒜, h𝒜, hcof, hcard⟩ := exists_cofinal_card_eq_idealCof I
  have hne : ∀ B : 𝒜, (B.1ᶜ).Nonempty := fun B ↦ by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have huniv : Set.univ ∈ I := hemp ▸ h𝒜 B.1 B.2
    exact (isProper_iff_top_notMem.mp hI) huniv
  choose f hf using hne
  have hnot : Set.range f ∉ I := by
    intro hmem
    obtain ⟨B, hB𝒜, hsub⟩ := hcof (Set.range f) hmem
    exact hf ⟨B, hB𝒜⟩ (hsub ⟨⟨B, hB𝒜⟩, rfl⟩)
  exact (idealNon_le_of_notMem hnot).trans (Cardinal.mk_range_le.trans_eq hcard)

/-- For any $\sigma$-ideal `I` with `⋃₀ (I : Set (Set X)) ∉ I`, `ℵ₁ ≤ idealAdd I`. -/
theorem IsSigmaIdeal.aleph_one_le_idealAdd (hσ : IsSigmaIdeal I)
    (hnot : ⋃₀ (I : Set (Set X)) ∉ I) : Cardinal.aleph 1 ≤ idealAdd I := by
  rw [← Cardinal.succ_aleph0, Order.succ_le_iff]
  refine lt_of_not_ge fun hle ↦ ?_
  obtain ⟨𝒜, ⟨h𝒜, h𝒜not⟩, hcard⟩ := csInf_mem ((nonempty_idealAdd_set_iff I).mpr hnot)
  have hcnt_sub : Countable 𝒜 := Cardinal.mk_le_aleph0_iff.mp (hcard ▸ hle)
  have hcnt : 𝒜.Countable := Set.countable_coe_iff.mp hcnt_sub
  exact h𝒜not (hσ.sUnion_mem hcnt h𝒜)

/-- Every ideal containing all singletons satisfies `idealCov I ≤ #X`. -/
theorem idealCov_le_mk (hsing : ∀ x : X, ({x} : Set X) ∈ I) : idealCov I ≤ #X := by
  refine (idealCov_le_of_sUnion_eq_univ
    (𝒜 := Set.range fun x : X ↦ ({x} : Set X)) ?_ ?_).trans Cardinal.mk_range_le
  · rintro _ ⟨x, rfl⟩; exact hsing x
  · ext x; simp

/-- For `PaperLib.Order.Ideal.countable X` on an uncountable type `X`,
`idealNon (PaperLib.Order.Ideal.countable X) = ℵ₁`. -/
theorem idealNon_countable (X : Type u) [Uncountable X] :
    idealNon (PaperLib.Order.Ideal.countable X) = Cardinal.aleph 1 := by
  refine le_antisymm ?_ ?_
  · have hge : Cardinal.aleph 1 ≤ #(Set.univ : Set X) := by
      rw [Cardinal.mk_univ, ← Cardinal.succ_aleph0, Order.succ_le_iff, Cardinal.aleph0_lt_mk_iff]
      exact inferInstance
    obtain ⟨A, -, hAcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hge
    have hnot : A ∉ PaperLib.Order.Ideal.countable X := by
      rw [PaperLib.Order.Ideal.mem_countable]
      intro hcnt
      have hle : #A ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hcnt.to_subtype
      rw [hAcard] at hle
      exact not_le_of_gt Cardinal.aleph0_lt_aleph_one hle
    exact (idealNon_le_of_notMem hnot).trans_eq hAcard
  · rw [← Cardinal.succ_aleph0, Order.succ_le_iff]
    refine lt_of_not_ge fun hle ↦ ?_
    obtain ⟨A, hAnot, hAcard⟩ := exists_notMem_card_eq_idealNon
      (PaperLib.Order.Ideal.isProper_countable_iff.mpr (inferInstance : Uncountable X))
    exact hAnot (PaperLib.Order.Ideal.mem_countable.mpr
      (Cardinal.mk_le_aleph0_iff.mp (hAcard ▸ hle)))

/-- For `PaperLib.Order.Ideal.countable X` on an uncountable type `X`,
`idealCov (PaperLib.Order.Ideal.countable X) = #X`. -/
theorem idealCov_countable (X : Type u) [Uncountable X] :
    idealCov (PaperLib.Order.Ideal.countable X) = #X := by
  refine le_antisymm
    (idealCov_le_mk fun x ↦ PaperLib.Order.Ideal.mem_countable.mpr (Set.countable_singleton x)) ?_
  by_contra! hlt
  obtain ⟨𝒜, h𝒜, hcov, hcard⟩ := exists_sUnion_eq_univ_card_eq_idealCov
    fun x ↦ PaperLib.Order.Ideal.mem_countable.mpr (Set.countable_singleton x)
  have hle_univ : #X ≤ #𝒜 * ℵ₀ := by
    calc
      #X = #(Set.univ : Set X) := Cardinal.mk_univ.symm
      _ = #(⋃₀ 𝒜) := by rw [hcov]
      _ ≤ #(Σ A : 𝒜, A.1) := by
        refine Cardinal.mk_le_of_surjective (f := fun p : Σ A : 𝒜, A.1 ↦
          (⟨p.2.1, Set.mem_sUnion.mpr ⟨p.1.1, p.1.2, p.2.2⟩⟩ : ⋃₀ 𝒜)) fun ⟨x, hx⟩ ↦ ?_
        rcases Set.mem_sUnion.mp hx with ⟨A, hA𝒜, hxA⟩
        exact ⟨⟨⟨A, hA𝒜⟩, ⟨x, hxA⟩⟩, rfl⟩
      _ = Cardinal.sum (fun A : 𝒜 ↦ #A.1) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : 𝒜 ↦ (ℵ₀ : Cardinal.{u})) :=
        Cardinal.sum_le_sum _ _ fun A ↦ Cardinal.mk_le_aleph0_iff.mpr
          (PaperLib.Order.Ideal.mem_countable.mp (h𝒜 A.1 A.2))
      _ = #𝒜 * ℵ₀ := by simp
  rw [hcard] at hle_univ
  by_cases h𝒜fin : idealCov (PaperLib.Order.Ideal.countable X) < ℵ₀
  · have hmul : idealCov (PaperLib.Order.Ideal.countable X) * ℵ₀ ≤ ℵ₀ :=
      (mul_le_mul' h𝒜fin.le le_rfl).trans_eq Cardinal.aleph0_mul_aleph0
    have hltX : ℵ₀ < #X := Cardinal.aleph0_lt_mk_iff.mpr inferInstance
    exact not_le_of_gt hltX (hle_univ.trans hmul)
  · have hmul :
        idealCov (PaperLib.Order.Ideal.countable X) * ℵ₀ =
          idealCov (PaperLib.Order.Ideal.countable X) :=
      (Cardinal.mul_eq_max_of_aleph0_le_left (not_lt.mp h𝒜fin) Cardinal.aleph0_ne_zero).trans
        (max_eq_left (not_lt.mp h𝒜fin))
    rw [hmul] at hle_univ
    exact not_le_of_gt hlt hle_univ

/-- Every principal ideal `Order.Ideal.principal S` has `idealCof (principal S) = 1`. -/
@[simp]
theorem idealCof_principal (S : Set X) : idealCof (Order.Ideal.principal S) = 1 := by
  refine le_antisymm ?_ (one_le_idealCof _)
  have hle := idealCof_le_of_cofinal (I := Order.Ideal.principal S) (𝒜 := {S})
    (fun _ h ↦ (Set.mem_singleton_iff.mp h).symm ▸ (mem_principal.mpr le_rfl))
    fun A hA ↦ ⟨S, Set.mem_singleton S, mem_principal.mp hA⟩
  simpa using hle

/-- On a nonempty type `X`, `idealNon (⊥ : Order.Ideal (Set X)) = 1`. -/
@[simp]
theorem idealNon_bot [Nonempty X] : idealNon (⊥ : Order.Ideal (Set X)) = 1 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hbot_iff : ∀ A : Set X, A ∈ (⊥ : Order.Ideal (Set X)) ↔ A = ∅ := fun A ↦ by
    rw [← Order.Ideal.principal_bot, mem_principal, Set.bot_eq_empty, Set.subset_empty_iff]
  have hprop : (⊥ : Order.Ideal (Set X)).IsProper := by
    rw [isProper_iff_top_notMem, Set.top_eq_univ, hbot_iff]
    exact Set.univ_nonempty.ne_empty
  refine le_antisymm ?_ ?_
  · have hnot : ({x} : Set X) ∉ (⊥ : Order.Ideal (Set X)) := by
      rw [hbot_iff]
      exact Set.singleton_ne_empty x
    simpa using idealNon_le_of_notMem hnot
  · refine le_csInf ((nonempty_idealNon_set_iff (⊥ : Order.Ideal (Set X))).mpr hprop) ?_
    rintro κ ⟨A, hAnot, rfl⟩
    have hne : A.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hAnot (hemp ▸ (⊥ : Order.Ideal (Set X)).bot_mem)
    have : Nonempty A := hne.to_subtype
    rw [Cardinal.one_le_iff_pos, pos_iff_ne_zero]
    exact Cardinal.mk_ne_zero _

/-- For the top ideal `⊤` on a nonempty type `X`, `idealCov (⊤ : Order.Ideal (Set X)) = 1`. -/
@[simp]
theorem idealCov_top [Nonempty X] : idealCov (⊤ : Order.Ideal (Set X)) = 1 := by
  refine le_antisymm ?_ ?_
  · have hle := idealCov_le_of_sUnion_eq_univ (I := (⊤ : Order.Ideal (Set X))) (𝒜 := {Set.univ})
      (fun _ _ ↦ trivial) (Set.sUnion_singleton Set.univ)
    simpa using hle
  · refine le_csInf ((nonempty_idealCov_set_iff (⊤ : Order.Ideal (Set X))).mpr
      fun _ ↦ trivial) ?_
    rintro κ ⟨𝒜, ⟨-, hcov⟩, rfl⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨A, hA, -⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ x)
    have : Nonempty 𝒜 := ⟨⟨A, hA⟩⟩
    rw [Cardinal.one_le_iff_pos, pos_iff_ne_zero]
    exact Cardinal.mk_ne_zero _

end IdealInvariantsAPI

section Witnesses

/-- Positive witness: `Order.Ideal.countable ℝ` is a $\sigma$-ideal on $\mathbb{R}$. -/
theorem isSigmaIdeal_countable_real : IsSigmaIdeal (PaperLib.Order.Ideal.countable ℝ) :=
  isSigmaIdeal_countable ℝ

/-- Negative witness: `Order.Ideal.finite ℕ` is not a $\sigma$-ideal on $\mathbb{N}$. -/
theorem not_isSigmaIdeal_finite_nat : ¬ IsSigmaIdeal (PaperLib.Order.Ideal.finite ℕ) := by
  intro h
  have huniv : (⋃ n : ℕ, ({n} : Set ℕ)) ∈ PaperLib.Order.Ideal.finite ℕ :=
    h.iUnion_mem fun n ↦ PaperLib.Order.Ideal.mem_finite.mpr (Set.finite_singleton n)
  rw [PaperLib.Order.Ideal.mem_finite] at huniv
  have heq : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by
    ext n
    simp
  rw [heq] at huniv
  exact Set.infinite_univ huniv

/-- Non-triviality witness: on $\mathbb{R}$, `idealNon (⊥ : Order.Ideal (Set ℝ)) = 1`. -/
theorem idealNon_bot_real : idealNon (⊥ : Order.Ideal (Set ℝ)) = 1 :=
  idealNon_bot

/-- Concrete evaluation on $\mathbb{R}$: `idealCov (Order.Ideal.countable ℝ) = 𝔠`. -/
theorem idealCov_countable_real : idealCov (PaperLib.Order.Ideal.countable ℝ) = 𝔠 :=
  (idealCov_countable ℝ).trans Cardinal.mk_real

end Witnesses

end Order.Ideal
