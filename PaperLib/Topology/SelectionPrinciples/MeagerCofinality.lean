module

public import PaperLib.Topology.SelectionPrinciples.ContinuumCardinals

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Cofinality of the Meager Ideal $\mathrm{cof}(\mathcal{M})$

This module defines the cofinality of the meager ideal $\mathrm{cof}(\mathcal{M})$ on $\mathbb{R}$
(`Cardinal.cofMeager`) as the minimum cardinality of a cofinal basis of meager subsets of
$\mathbb{R}$, establishes attainment (`Cardinal.exists_meagre_basis_card_eq_cofMeager`) and
threshold characterizations, and proves the standard Cichoń-diagram inequalities
$\aleph_1 \le \mathrm{cov}(\mathcal{M}) \le \mathrm{cof}(\mathcal{M}) \le \mathfrak{c}$
together with $\mathrm{cof}(\mathcal{M}) = \aleph_1$ under the Continuum Hypothesis.

## Main declarations

- `Cardinal.cofMeager`, `Cardinal.cofMeager_def`
- `Cardinal.bddBelow_setOf_card_meagre_basis`, `Cardinal.nonempty_setOf_card_meagre_basis`
- `Cardinal.exists_meagre_basis_card_eq_cofMeager`, `Cardinal.cofMeager_le_of_meagre_basis`
- `Cardinal.lt_cofMeager_iff`, `Cardinal.exists_meagre_not_subset_of_card_lt_cofMeager`
- `Cardinal.covMeager_le_cofMeager`, `Cardinal.aleph_one_le_cofMeager`,
  `Cardinal.cofMeager_le_continuum`
- `Cardinal.ContinuumHypothesis.cofMeager_eq_aleph_one`
-/

public section

open Set
open scoped Cardinal Topology

namespace Cardinal

section CofMeager

/-- **Cofinality of the meager ideal** $\mathrm{cof}(\mathcal{M})$: the minimum cardinality of a
collection `ℬ` of meager subsets of `ℝ` such that every meager subset of `ℝ` is contained in
some member of `ℬ`. -/
noncomputable def cofMeager : Cardinal.{0} :=
  sInf {#ℬ | (ℬ : Set (Set ℝ)) (_ : (∀ M ∈ ℬ, IsMeagre M) ∧ ∀ N : Set ℝ, IsMeagre N →
    ∃ M ∈ ℬ, N ⊆ M)}

theorem cofMeager_def :
    cofMeager =
      sInf {#ℬ | (ℬ : Set (Set ℝ)) (_ : (∀ M ∈ ℬ, IsMeagre M) ∧ ∀ N : Set ℝ, IsMeagre N →
        ∃ M ∈ ℬ, N ⊆ M)} := by
  rfl

/-- The set of cardinalities of cofinal meager bases of `ℝ` is bounded below. -/
theorem bddBelow_setOf_card_meagre_basis :
    BddBelow {#ℬ | (ℬ : Set (Set ℝ)) (_ : (∀ M ∈ ℬ, IsMeagre M) ∧ ∀ N : Set ℝ, IsMeagre N →
      ∃ M ∈ ℬ, N ⊆ M)} :=
  OrderBot.bddBelow _

/-- The set of cardinalities of cofinal meager bases of `ℝ` is nonempty (witnessed by the family
of all meager subsets of `ℝ`). -/
theorem nonempty_setOf_card_meagre_basis :
    ({#ℬ | (ℬ : Set (Set ℝ)) (_ : (∀ M ∈ ℬ, IsMeagre M) ∧ ∀ N : Set ℝ, IsMeagre N →
      ∃ M ∈ ℬ, N ⊆ M)} :
      Set Cardinal.{0}).Nonempty :=
  ⟨#{M : Set ℝ | IsMeagre M}, {M : Set ℝ | IsMeagre M},
    ⟨fun _ hM ↦ hM, fun N hN ↦ ⟨N, hN, Subset.rfl⟩⟩, rfl⟩

/-- Attainment of `Cardinal.cofMeager`: there exists a cofinal meager basis `ℬ` of `ℝ` with
`#ℬ = cofMeager`. -/
theorem exists_meagre_basis_card_eq_cofMeager :
    ∃ ℬ : Set (Set ℝ),
      (∀ M ∈ ℬ, IsMeagre M) ∧ (∀ N : Set ℝ, IsMeagre N → ∃ M ∈ ℬ, N ⊆ M) ∧ #ℬ = cofMeager :=
  let ⟨ℬ, ⟨hM, hbas⟩, hcard⟩ := csInf_mem nonempty_setOf_card_meagre_basis
  ⟨ℬ, hM, hbas, hcard⟩

/-- Every cofinal meager basis `ℬ` of `ℝ` has cardinality at least `cofMeager`. -/
theorem cofMeager_le_of_meagre_basis {ℬ : Set (Set ℝ)} (hM : ∀ M ∈ ℬ, IsMeagre M)
    (hbas : ∀ N : Set ℝ, IsMeagre N → ∃ M ∈ ℬ, N ⊆ M) : cofMeager ≤ #ℬ :=
  csInf_le bddBelow_setOf_card_meagre_basis ⟨ℬ, ⟨hM, hbas⟩, rfl⟩

/-- Threshold characterization of `Cardinal.cofMeager`: `κ < cofMeager` if and only if no family
of at most `κ` meager subsets of `ℝ` is cofinal in the meager ideal. -/
theorem lt_cofMeager_iff {κ : Cardinal.{0}} :
    κ < cofMeager ↔
      ∀ ℬ : Set (Set ℝ), #ℬ ≤ κ → (∀ M ∈ ℬ, IsMeagre M) →
        ∃ N : Set ℝ, IsMeagre N ∧ ∀ M ∈ ℬ, ¬ N ⊆ M := by
  refine ⟨fun hlt ℬ hle hM ↦ ?_, fun h ↦ by_contra fun hle ↦ ?_⟩
  · by_contra! hall
    exact not_le_of_gt hlt ((cofMeager_le_of_meagre_basis hM hall).trans hle)
  · obtain ⟨ℬ, hM, hbas, hcard⟩ := exists_meagre_basis_card_eq_cofMeager
    obtain ⟨N, hN, hnot⟩ := h ℬ (hcard ▸ le_of_not_gt hle) hM
    obtain ⟨M, hMℬ, hNM⟩ := hbas N hN
    exact hnot M hMℬ hNM

/-- Any family `ℬ` of meager subsets of `ℝ` with `#ℬ < cofMeager` fails to contain some meager
subset of `ℝ`. -/
theorem exists_meagre_not_subset_of_card_lt_cofMeager {ℬ : Set (Set ℝ)}
    (hcard : #ℬ < cofMeager) (hM : ∀ M ∈ ℬ, IsMeagre M) :
    ∃ N : Set ℝ, IsMeagre N ∧ ∀ M ∈ ℬ, ¬ N ⊆ M :=
  (lt_cofMeager_iff.mp hcard) ℬ le_rfl hM

/-- The covering number of the meager ideal is at most its cofinality:
`covMeager ≤ cofMeager`. -/
theorem covMeager_le_cofMeager : covMeager ≤ cofMeager := by
  obtain ⟨ℬ, hM, hbas, hcard⟩ := exists_meagre_basis_card_eq_cofMeager
  have hcov : ⋃₀ ℬ = Set.univ := eq_univ_of_forall fun x ↦ by
    have hnd : IsNowhereDense ({x} : Set ℝ) := by
      rw [IsNowhereDense, isClosed_singleton.closure_eq, interior_singleton]
    obtain ⟨M, hMℬ, hxM⟩ := hbas {x} hnd.isMeagre
    exact mem_sUnion.mpr ⟨M, hMℬ, hxM rfl⟩
  exact (covMeager_le_of_meagre_cover hM hcov).trans_eq hcard

/-- The cofinality of the meager ideal is uncountable: `ℵ₁ ≤ cofMeager`. -/
theorem aleph_one_le_cofMeager : Cardinal.aleph 1 ≤ cofMeager :=
  aleph_one_le_covMeager.trans covMeager_le_cofMeager

private lemma card_closed_real_le_continuum : #{F : Set ℝ | IsClosed F} ≤ 𝔠 := by
  let B := TopologicalSpace.countableBasis ℝ
  have hB_cnt : B.Countable := TopologicalSpace.countable_countableBasis ℝ
  have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis ℝ
  let openOfSub : Set B → Set ℝ := fun S ↦ ⋃ U ∈ S, U.1
  have hopen_surj : ∀ W : Set ℝ, IsOpen W → ∃ S : Set B, openOfSub S = W := by
    intro W hW
    obtain ⟨T, hTB, rfl⟩ := hB_basis.open_eq_sUnion hW
    refine ⟨{U : B | U.1 ∈ T}, ?_⟩
    ext x
    simp only [openOfSub, mem_iUnion, mem_sUnion, exists_prop, Subtype.exists, mem_ofPred_eq]
    exact ⟨fun ⟨U, _, hUT, hxU⟩ ↦ ⟨U, hUT, hxU⟩, fun ⟨U, hUT, hxU⟩ ↦ ⟨U, hTB hUT, hUT, hxU⟩⟩
  let closedOfSub : Set B → Set ℝ := fun S ↦ (openOfSub S)ᶜ
  have hsub : {F : Set ℝ | IsClosed F} ⊆ range closedOfSub := by
    intro F hF
    obtain ⟨S, hS⟩ := hopen_surj Fᶜ hF.isOpen_compl
    exact ⟨S, by simp [closedOfSub, hS]⟩
  calc
    #{F : Set ℝ | IsClosed F} ≤ #(range closedOfSub) := mk_le_mk_of_subset hsub
    _ ≤ #(Set B) := mk_range_le
    _ = (2 : Cardinal.{0}) ^ #B := mk_set
    _ ≤ (2 : Cardinal.{0}) ^ ℵ₀ :=
      power_le_power_left (by norm_num) (le_aleph0_iff_set_countable.mpr hB_cnt)
    _ = 𝔠 := two_power_aleph0

/-- The cofinality of the meager ideal is at most the continuum: `cofMeager ≤ 𝔠`. -/
theorem cofMeager_le_continuum : cofMeager ≤ 𝔠 := by
  let Cl := {F : Set ℝ | IsClosed F}
  let hull : (ℕ → Cl) → Set ℝ := fun C ↦ ⋃ n : ℕ, (C n).1
  let ℬ : Set (Set ℝ) := {M : Set ℝ | IsMeagre M ∧ M ∈ range hull}
  have hM : ∀ M ∈ ℬ, IsMeagre M := fun _ h ↦ h.1
  have hbas : ∀ N : Set ℝ, IsMeagre N → ∃ M ∈ ℬ, N ⊆ M := by
    intro N hN
    obtain ⟨S, hSnd, hScnt, hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hN
    rcases S.eq_empty_or_nonempty with rfl | hne
    · let C : ℕ → Cl := fun _ ↦ ⟨∅, isClosed_empty⟩
      refine ⟨hull C, ⟨?_, ⟨C, rfl⟩⟩, ?_⟩
      · have hemp : hull C = ∅ := by simp [hull, C]
        rw [hemp]
        exact IsMeagre.empty
      · have hN0 : N ⊆ ∅ := by simpa using hsub
        exact hN0.trans (empty_subset _)
    · obtain ⟨g, rfl⟩ := hScnt.exists_eq_range hne
      let C : ℕ → Cl := fun n ↦ ⟨closure (g n), isClosed_closure⟩
      refine ⟨hull C, ⟨?_, ⟨C, rfl⟩⟩, fun x hx ↦ ?_⟩
      · exact isMeagre_iUnion fun n ↦ (hSnd (g n) ⟨n, rfl⟩).closure.isMeagre
      · obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := mem_sUnion.mp (hsub hx)
        exact mem_iUnion.mpr ⟨n, subset_closure hxn⟩
  have hsubℬ : ℬ ⊆ range hull := fun _ h ↦ h.2
  have hcard_le : #ℬ ≤ 𝔠 := by
    calc
      #ℬ ≤ #(range hull) := mk_le_mk_of_subset hsubℬ
      _ ≤ #(ℕ → Cl) := mk_range_le
      _ = #Cl ^ ℵ₀ := by simp
      _ ≤ 𝔠 ^ ℵ₀ := power_le_power_right card_closed_real_le_continuum
      _ = ((2 : Cardinal.{0}) ^ ℵ₀) ^ ℵ₀ := by rw [two_power_aleph0]
      _ = (2 : Cardinal.{0}) ^ (ℵ₀ * ℵ₀) := power_mul.symm
      _ = (2 : Cardinal.{0}) ^ ℵ₀ := by rw [aleph0_mul_aleph0]
      _ = 𝔠 := two_power_aleph0
  exact (cofMeager_le_of_meagre_basis hM hbas).trans hcard_le

/-- Under the Continuum Hypothesis, `cofMeager = ℵ₁`. -/
theorem ContinuumHypothesis.cofMeager_eq_aleph_one (hCH : ContinuumHypothesis) :
    cofMeager = Cardinal.aleph 1 :=
  le_antisymm (cofMeager_le_continuum.trans_eq (continuumHypothesis_iff.mp hCH))
    aleph_one_le_cofMeager

end CofMeager

end Cardinal
