module

public import PaperLib.AlgebraicGeometry.Scheme.ConfigSpace.RelativePower
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Divisibility
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-!
# Fulton--MacPherson Nested Screens, Screen Diagonals, and Stratum Blowup Centers

In Fulton and MacPherson's wonderful compactification `X[I]` of the configuration space of
`I`-marked points on a separated scheme `f : X ⟶ S`, boundary strata are indexed by rooted trees of
infinitesimal *screens* recording relative scales of simultaneous point collisions. Combinatorially,
such a tree corresponds to a *Fulton--MacPherson nested screen*
(`PaperLib.AlgebraicGeometry.IsNestedScreen`):
a finite family `𝒮` of finite subsets of `I` of cardinality at least `2` whose members are pairwise
disjoint or comparable under inclusion. We prove closure under subfamilies and injective reindexing
together with the sharp subtraction-free dual-tree codimension bound `𝒮.card + 1 ≤ U.card` for any
nested screen supported in a nonempty finite subset `U` (and unconditionally whenever `𝒮` is
nonempty), witnessed on `Fin 3` by the maximal two-step chain `twoStepChainThree = {{0, 1},
{0, 1, 2}}` and contrasted with the non-nested overlapping family `overlappingThree = {{0, 1},
{1, 2}}`.

For any subset `A : Set I`, the *collapsed marking set*
`PaperLib.AlgebraicGeometry.screenQuotient A = Option {i : I // i ∉ A}` collapses `A` to `none` via
`PaperLib.AlgebraicGeometry.screenQuotMap A`. When `I` is finite, each finite screen `A : Finset I`
induces the *screen diagonal*
`PaperLib.AlgebraicGeometry.screenDiagonal f A : X^{I / A}_S ⟶ X^I_S` via
`PaperLib.AlgebraicGeometry.relConfigDiag`, its *screen ideal sheaf*
`PaperLib.AlgebraicGeometry.screenIdeal f A = (screenDiagonal f A).ker`, and for any finite family
`𝒮 : Finset (Finset I)` the *nested-screen stratum ideal sheaf*
`PaperLib.AlgebraicGeometry.nestedScreenIdeal f 𝒮 = 𝒮.sup (screenIdeal f)`. Nonempty screens give
monomorphic (and, for separated `f`, closed-immersion) screen diagonals characterized on `T`-points
by coordinate agreement across `A`, with `screenIdeal` monotone in nonempty screens and
`nestedScreenIdeal f twoStepChainThree = screenIdeal f {0, 1, 2}`.

Bridging directly to `TauCeti`'s scheme-theoretic blowup `Scheme.IdealSheafData.blowup`, the stratum
blowup `PaperLib.AlgebraicGeometry.nestedScreenBlowupProj f 𝒮 : Bl_{ℐ_𝒮}(X^I_S) ⟶ X^I_S` is an
isomorphism over every open subscheme disjoint from `(nestedScreenIdeal f 𝒮).support` (in
particular over its complement) and pulls `nestedScreenIdeal f 𝒮` back to an effective Cartier
divisor, whereas on any nonempty configuration scheme the empty-screen stratum ideal `⊥` is not
effective Cartier and its blowup projection is not an isomorphism. On `(𝔸¹_K)^3_K` over any field
`K`, rational triple sections separate the strict filtration `⊥ < ℐ_{0, 1} < ℐ_{0, 1, 2} < ⊤`.

## Main definitions

* `PaperLib.AlgebraicGeometry.IsNestedScreen`,
  `PaperLib.AlgebraicGeometry.twoStepChainThree`,
  `PaperLib.AlgebraicGeometry.overlappingThree`: Fulton--MacPherson nested screen predicate and
  concrete positive/negative `Fin 3` families.
* `PaperLib.AlgebraicGeometry.screenQuotient`,
  `PaperLib.AlgebraicGeometry.screenQuotMap`: collapsed marking set `I / A` and canonical quotient
  map `q_A : I → I / A` for arbitrary subsets `A : Set I`.
* `PaperLib.AlgebraicGeometry.screenDiagonal`, `PaperLib.AlgebraicGeometry.screenIdeal`,
  `PaperLib.AlgebraicGeometry.nestedScreenIdeal`: screen diagonal morphisms `Δ_A`, screen ideal
  sheaves `ℐ_A`, and nested-screen stratum ideal sheaves `ℐ_𝒮`.
* `PaperLib.AlgebraicGeometry.nestedScreenBlowup`,
  `PaperLib.AlgebraicGeometry.nestedScreenBlowupProj`: stratum blowup scheme and projection over
  `X^I_S`.
* `PaperLib.AlgebraicGeometry.affineLineTripleSection`: ordered `K`-rational triple section of
  `(𝔸¹_K)^3_K`.

## Main results

* `PaperLib.AlgebraicGeometry.IsNestedScreen.subset`,
  `PaperLib.AlgebraicGeometry.IsNestedScreen.map`,
  `PaperLib.AlgebraicGeometry.IsNestedScreen.card_add_one_le_card_of_subset`,
  `PaperLib.AlgebraicGeometry.IsNestedScreen.card_add_one_le_card_of_nonempty`,
  `PaperLib.AlgebraicGeometry.IsNestedScreen.card_add_one_le_fintypeCard`: hereditary closure,
  pushforward along injections, and sharp subtraction-free dual-tree codimension bounds.
* `PaperLib.AlgebraicGeometry.isClosedImmersion_screenDiagonal`,
  `PaperLib.AlgebraicGeometry.exists_factor_screenDiagonal_iff`,
  `PaperLib.AlgebraicGeometry.screenIdeal_mono`,
  `PaperLib.AlgebraicGeometry.nestedScreenIdeal_twoStepChainThree`: closed-immersion property,
  `T`-point factorization, screen-inclusion monotonicity, and two-step chain absorption.
* `PaperLib.AlgebraicGeometry.isIso_nestedScreenBlowupProj_restrict_of_disjoint_support`,
  `PaperLib.AlgebraicGeometry.instIsIsoNestedScreenBlowupProjRestrictComplSupport`,
  `PaperLib.AlgebraicGeometry.isEffectiveCartier_comap_nestedScreenBlowupProj`,
  `PaperLib.AlgebraicGeometry.not_isEffectiveCartier_nestedScreenIdeal_empty`,
  `PaperLib.AlgebraicGeometry.not_isIso_nestedScreenBlowupProj_empty`: stratum blowup away from
  collisions, exceptional Cartier divisor, and non-isomorphism of the empty-screen blowup on
  nonempty spaces.
* `PaperLib.AlgebraicGeometry.bot_lt_screenIdeal_pair_affineLine`,
  `PaperLib.AlgebraicGeometry.screenIdeal_pair_lt_triple_affineLine`,
  `PaperLib.AlgebraicGeometry.screenIdeal_triple_lt_top_affineLine`,
  `PaperLib.AlgebraicGeometry.not_isIso_nestedScreenBlowupProj_empty_affineLine`: strict diagonal
  ideal chain and empty-screen blowup witness on `(𝔸¹_K)^3_K` over any field `K`.

## References

* W. Fulton and R. MacPherson, *A Compactification of Configuration Spaces*,
  Annals of Mathematics (1994), `doi:10.2307/2946631`.
* R. Hartshorne, *Algebraic Geometry*, Springer (1977), `doi:10.1007/978-1-4757-3849-0`.
* S. Keel, *Intersection theory of moduli space of stable n-pointed curves of genus zero*,
  Transactions of the American Mathematical Society (1992), `doi:10.1090/s0002-9947-1992-1034665-0`.
-/

public section

open CategoryTheory Limits Finset

universe u

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### 1. Fulton--MacPherson Nested Screen Combinatorics -/

section NestedScreenCombinatorics

/-- A finite family `𝒮` of finite subsets of a marking type `I` is a Fulton--MacPherson *nested
screen* if every member `A ∈ 𝒮` has cardinality at least `2` and every pair `A, B ∈ 𝒮` is either
disjoint or comparable under inclusion. -/
class IsNestedScreen {I : Type*} (𝒮 : Finset (Finset I)) : Prop where
  /-- Every screen in a nested screen family contains at least two markings. -/
  two_le_card : ∀ A ∈ 𝒮, 2 ≤ A.card
  /-- Any two screens in a nested screen family are disjoint or comparable under inclusion. -/
  disjoint_or_subset : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

/-- Definitional characterization of `PaperLib.AlgebraicGeometry.IsNestedScreen`. -/
@[grind =]
theorem isNestedScreen_iff {I : Type*} {𝒮 : Finset (Finset I)} :
    IsNestedScreen 𝒮 ↔
      (∀ A ∈ 𝒮, 2 ≤ A.card) ∧
        ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A :=
  ⟨fun h ↦ ⟨h.two_le_card, h.disjoint_or_subset⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every subset in a Fulton--MacPherson nested screen has cardinality at least `2`. -/
lemma IsNestedScreen.two_le_card_of_mem {I : Type*} {𝒮 : Finset (Finset I)}
    (h𝒮 : IsNestedScreen 𝒮) {A : Finset I} (hA : A ∈ 𝒮) : 2 ≤ A.card :=
  h𝒮.two_le_card A hA

/-- Any two subsets in a Fulton--MacPherson nested screen are disjoint or comparable under
inclusion. -/
lemma IsNestedScreen.disjoint_or_subset_of_mem {I : Type*} {𝒮 : Finset (Finset I)}
    (h𝒮 : IsNestedScreen 𝒮) {A B : Finset I} (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A :=
  h𝒮.disjoint_or_subset A hA B hB

/-- Every screen in a Fulton--MacPherson nested screen is nonempty. -/
lemma IsNestedScreen.nonempty_of_mem {I : Type*} {𝒮 : Finset (Finset I)}
    (h𝒮 : IsNestedScreen 𝒮) {A : Finset I} (hA : A ∈ 𝒮) : A.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) (h𝒮.two_le_card_of_mem hA))

/-- The empty family `∅` is vacuously a Fulton--MacPherson nested screen on any marking type `I`. -/
instance instIsNestedScreenEmpty (I : Type*) : IsNestedScreen (∅ : Finset (Finset I)) where
  two_le_card _ h := False.elim (notMem_empty _ h)
  disjoint_or_subset _ h _ _ := False.elim (notMem_empty _ h)

/-- A singleton family `{A}` is a Fulton--MacPherson nested screen if and only if `2 ≤ A.card`. -/
lemma isNestedScreen_singleton_iff {I : Type*} {A : Finset I} :
    IsNestedScreen ({A} : Finset (Finset I)) ↔ 2 ≤ A.card := by
  rw [isNestedScreen_iff]
  refine ⟨fun h ↦ h.1 A (mem_singleton_self A), fun h ↦ ⟨?_, ?_⟩⟩
  · intro B hB
    rwa [mem_singleton.mp hB]
  · intro B hB C hC
    rw [mem_singleton.mp hB, mem_singleton.mp hC]
    exact Or.inr (Or.inl Subset.rfl)

/-- Every subfamily `𝒯 ⊆ 𝒮` of a Fulton--MacPherson nested screen `𝒮` is a nested screen. -/
theorem IsNestedScreen.subset {I : Type*} {𝒮 𝒯 : Finset (Finset I)}
    (h𝒮 : IsNestedScreen 𝒮) (h : 𝒯 ⊆ 𝒮) : IsNestedScreen 𝒯 where
  two_le_card A hA := h𝒮.two_le_card A (h hA)
  disjoint_or_subset A hA B hB := h𝒮.disjoint_or_subset A (h hA) B (h hB)

/-- Every injective map `e : I ↪ J` carries a Fulton--MacPherson nested screen `𝒮` on `I` to a
nested screen on `J`. -/
theorem IsNestedScreen.map {I J : Type*} {𝒮 : Finset (Finset I)}
    (h𝒮 : IsNestedScreen 𝒮) (e : I ↪ J) :
    IsNestedScreen (𝒮.map (Finset.mapEmbedding e).toEmbedding) where
  two_le_card A' hA' := by
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hA'
    change 2 ≤ (A.map e).card
    rw [card_map]
    exact h𝒮.two_le_card A hA
  disjoint_or_subset A' hA' B' hB' := by
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hA'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hB'
    change Disjoint (A.map e) (B.map e) ∨ A.map e ⊆ B.map e ∨ B.map e ⊆ A.map e
    rcases h𝒮.disjoint_or_subset A hA B hB with hd | hAB | hBA
    · exact Or.inl ((disjoint_map e).mpr hd)
    · exact Or.inr (Or.inl (map_subset_map.mpr hAB))
    · exact Or.inr (Or.inr (map_subset_map.mpr hBA))

/-- Decidable instance for `PaperLib.AlgebraicGeometry.IsNestedScreen` when `I` has decidable
equality. -/
@[instance_reducible]
def instDecidableIsNestedScreen {I : Type*} [DecidableEq I] (𝒮 : Finset (Finset I)) :
    Decidable (IsNestedScreen 𝒮) :=
  decidable_of_iff _ isNestedScreen_iff.symm

attribute [local instance] instDecidableIsNestedScreen

private lemma exists_min_card_screen {I : Type*} {𝒮 : Finset (Finset I)} (hne : 𝒮.Nonempty) :
    ∃ A₀ ∈ 𝒮, ∀ B ∈ 𝒮, B ⊆ A₀ → B = A₀ := by
  obtain ⟨A₀, hA₀, hmin⟩ := exists_min_image 𝒮 card hne
  exact ⟨A₀, hA₀, fun B hB hBA ↦ eq_of_subset_of_card_le hBA (hmin B hB)⟩

private lemma card_add_one_le_card_aux {I : Type*} :
    ∀ (m : ℕ) {U : Finset I} {𝒮 : Finset (Finset I)},
      𝒮.card = m → U.Nonempty → (∀ A ∈ 𝒮, A ⊆ U) → IsNestedScreen 𝒮 →
        𝒮.card + 1 ≤ U.card
  | 0, U, _, hm, hU_ne, _, _ => by
    have hU_pos : 1 ≤ U.card := card_pos.mpr hU_ne
    omega
  | m + 1, U, 𝒮, hm, _, hsub, h𝒮 => by
    classical
    have hne : 𝒮.Nonempty := card_pos.mp (by omega)
    obtain ⟨A₀, hA₀, hmin⟩ := exists_min_card_screen hne
    have hA₀_card : 2 ≤ A₀.card := h𝒮.two_le_card_of_mem hA₀
    obtain ⟨a₀, b₀, ha₀, hb₀, hab⟩ := one_lt_card_iff.mp (by omega : 1 < A₀.card)
    let R := A₀.erase a₀
    have hbR : b₀ ∈ R := mem_erase.mpr ⟨hab.symm, hb₀⟩
    have hRU : R ⊆ U := (erase_subset a₀ A₀).trans (hsub A₀ hA₀)
    have hU_card : (U \ R).card + R.card = U.card := card_sdiff_add_card_eq_card hRU
    have hR_pos : 1 ≤ R.card := card_pos.mpr ⟨b₀, hbR⟩
    have hB_cases : ∀ B ∈ 𝒮.erase A₀, Disjoint B A₀ ∨ A₀ ⊂ B := by
      intro B hB
      rcases mem_erase.mp hB with ⟨hBA_ne, hB_mem⟩
      rcases h𝒮.disjoint_or_subset_of_mem hB_mem hA₀ with hdisj | hBA | hAB
      · exact Or.inl hdisj
      · exact False.elim (hBA_ne (hmin B hB_mem hBA))
      · exact Or.inr (ssubset_of_subset_of_ne hAB hBA_ne.symm)
    have hinj : Set.InjOn (fun B : Finset I ↦ B \ R) (𝒮.erase A₀ : Set (Finset I)) := by
      intro B₁ hB₁ B₂ hB₂ heq
      dsimp only at heq
      have h1 := hB_cases B₁ hB₁
      have h2 := hB_cases B₂ hB₂
      have ha₀_not_R : a₀ ∉ R := notMem_erase a₀ A₀
      rcases h1 with hd1 | hs1 <;> rcases h2 with hd2 | hs2
      · have e1 : B₁ \ R = B₁ :=
          Finset.sdiff_eq_self_iff_disjoint.mpr (hd1.mono_right (erase_subset _ _))
        have e2 : B₂ \ R = B₂ :=
          Finset.sdiff_eq_self_iff_disjoint.mpr (hd2.mono_right (erase_subset _ _))
        exact e1.symm.trans (heq.trans e2)
      · exfalso
        have ha2 : a₀ ∈ B₂ \ R := mem_sdiff.mpr ⟨hs2.1 ha₀, ha₀_not_R⟩
        rw [← heq] at ha2
        exact disjoint_left.mp hd1 (mem_sdiff.mp ha2).1 ha₀
      · exfalso
        have ha1 : a₀ ∈ B₁ \ R := mem_sdiff.mpr ⟨hs1.1 ha₀, ha₀_not_R⟩
        rw [heq] at ha1
        exact disjoint_left.mp hd2 (mem_sdiff.mp ha1).1 ha₀
      · have u1 : (B₁ \ R) ∪ R = B₁ := sdiff_union_of_subset ((erase_subset _ _).trans hs1.1)
        have u2 : (B₂ \ R) ∪ R = B₂ := sdiff_union_of_subset ((erase_subset _ _).trans hs2.1)
        rw [← u1, heq, u2]
    let 𝒮' := (𝒮.erase A₀).image (fun B ↦ B \ R)
    have hcard_erase : (𝒮.erase A₀).card + 1 = 𝒮.card := card_erase_add_one hA₀
    have hcard_S' : 𝒮'.card = m := by
      rw [card_image_of_injOn hinj]
      omega
    have hsub_S' : ∀ C ∈ 𝒮', C ⊆ U \ R := by
      intro C hC
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hC
      exact sdiff_subset_sdiff (hsub B (mem_of_mem_erase hB)) Subset.rfl
    have hS'_nested : IsNestedScreen 𝒮' := by
      refine ⟨?_, ?_⟩
      · intro C hC
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hC
        rcases hB_cases B hB with hd | hs
        · rw [Finset.sdiff_eq_self_iff_disjoint.mpr (hd.mono_right (erase_subset _ _))]
          exact h𝒮.two_le_card_of_mem (mem_of_mem_erase hB)
        · obtain ⟨x, hxB, hxA⟩ := exists_of_ssubset hs
          have hxR : x ∉ R := fun hx ↦ hxA (mem_of_mem_erase hx)
          have ha_mem : a₀ ∈ B \ R := mem_sdiff.mpr ⟨hs.1 ha₀, notMem_erase a₀ A₀⟩
          have hx_mem : x ∈ B \ R := mem_sdiff.mpr ⟨hxB, hxR⟩
          have hax : a₀ ≠ x := fun h ↦ hxA (h ▸ ha₀)
          exact one_lt_card_iff.mpr ⟨a₀, x, ha_mem, hx_mem, hax⟩
      · intro C₁ hC₁ C₂ hC₂
        obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hC₁
        obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp hC₂
        rcases h𝒮.disjoint_or_subset_of_mem (mem_of_mem_erase hB₁) (mem_of_mem_erase hB₂) with
          hd | hs12 | hs21
        · exact Or.inl (hd.mono sdiff_subset sdiff_subset)
        · exact Or.inr (Or.inl (sdiff_subset_sdiff hs12 Subset.rfl))
        · exact Or.inr (Or.inr (sdiff_subset_sdiff hs21 Subset.rfl))
    have haU : a₀ ∈ U \ R := mem_sdiff.mpr ⟨hsub A₀ hA₀ ha₀, notMem_erase a₀ A₀⟩
    have ih := card_add_one_le_card_aux m hcard_S' ⟨a₀, haU⟩ hsub_S' hS'_nested
    omega

/-- Sharp subtraction-free codimension bound on a nonempty finite subset `U : Finset I`: any
Fulton--MacPherson nested screen `𝒮` whose members are contained in `U` satisfies
`𝒮.card + 1 ≤ U.card`. -/
theorem IsNestedScreen.card_add_one_le_card_of_subset {I : Type*} {U : Finset I}
    {𝒮 : Finset (Finset I)} (h𝒮 : IsNestedScreen 𝒮) (hU_ne : U.Nonempty)
    (hU : ∀ A ∈ 𝒮, A ⊆ U) : 𝒮.card + 1 ≤ U.card :=
  card_add_one_le_card_aux 𝒮.card rfl hU_ne hU h𝒮

/-- Unconditional codimension bound for a nonempty Fulton--MacPherson nested screen `𝒮`: if every
`A ∈ 𝒮` is contained in a finite subset `U : Finset I`, then `𝒮.card + 1 ≤ U.card`. -/
theorem IsNestedScreen.card_add_one_le_card_of_nonempty {I : Type*} {U : Finset I}
    {𝒮 : Finset (Finset I)} (h𝒮 : IsNestedScreen 𝒮) (hne : 𝒮.Nonempty)
    (hU : ∀ A ∈ 𝒮, A ⊆ U) : 𝒮.card + 1 ≤ U.card := by
  obtain ⟨A, hA⟩ := hne
  exact h𝒮.card_add_one_le_card_of_subset ((h𝒮.nonempty_of_mem hA).mono (hU A hA)) hU

/-- Sharp dual-tree edge bound on a nonempty `Fintype` marking set `I`: every Fulton--MacPherson
nested screen `𝒮` on `I` satisfies `𝒮.card + 1 ≤ Fintype.card I`. -/
theorem IsNestedScreen.card_add_one_le_fintypeCard {I : Type*} [Fintype I] [Nonempty I]
    {𝒮 : Finset (Finset I)} (h𝒮 : IsNestedScreen 𝒮) : 𝒮.card + 1 ≤ Fintype.card I := by
  simpa using
    h𝒮.card_add_one_le_card_of_subset (U := Finset.univ) Finset.univ_nonempty
      fun _ _ ↦ subset_univ _

/-- Sharp dual-tree edge bound on a nonempty finite marking type `I`: every Fulton--MacPherson
nested screen `𝒮` on `I` satisfies `𝒮.card + 1 ≤ Nat.card I`. -/
theorem IsNestedScreen.card_add_one_le_natCard {I : Type*} [Finite I] [Nonempty I]
    {𝒮 : Finset (Finset I)} (h𝒮 : IsNestedScreen 𝒮) : 𝒮.card + 1 ≤ Nat.card I := by
  cases nonempty_fintype I
  simpa [Nat.card_eq_fintype_card] using h𝒮.card_add_one_le_fintypeCard

/-- The maximal two-step nested screen `{{0, 1}, {0, 1, 2}}` on `Fin 3`. -/
@[expose] def twoStepChainThree : Finset (Finset (Fin 3)) :=
  {{0, 1}, {0, 1, 2}}

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.twoStepChainThree`. -/
lemma twoStepChainThree_def :
    twoStepChainThree = ({{0, 1}, {0, 1, 2}} : Finset (Finset (Fin 3))) := rfl

/-- Membership characterization for `PaperLib.AlgebraicGeometry.twoStepChainThree`. -/
@[simp, grind =]
lemma mem_twoStepChainThree_iff {A : Finset (Fin 3)} :
    A ∈ twoStepChainThree ↔ A = {0, 1} ∨ A = {0, 1, 2} := by
  simp [twoStepChainThree]

/-- `PaperLib.AlgebraicGeometry.twoStepChainThree` has cardinality `2`. -/
@[simp]
lemma card_twoStepChainThree : twoStepChainThree.card = 2 := by
  decide

/-- On `Fin 3`, `PaperLib.AlgebraicGeometry.twoStepChainThree` attains the upper bound
`twoStepChainThree.card + 1 = Fintype.card (Fin 3)`. -/
theorem card_twoStepChainThree_add_one :
    twoStepChainThree.card + 1 = Fintype.card (Fin 3) := by
  decide

/-- The two-step chain `{{0, 1}, {0, 1, 2}}` on `Fin 3` is a Fulton--MacPherson nested screen. -/
scoped instance instIsNestedScreenTwoStepChainThree : IsNestedScreen twoStepChainThree := by
  rw [isNestedScreen_iff, twoStepChainThree_def]
  decide

/-- The overlapping pair `{{0, 1}, {1, 2}}` of incomparable subsets on `Fin 3`. -/
@[expose] def overlappingThree : Finset (Finset (Fin 3)) :=
  {{0, 1}, {1, 2}}

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.overlappingThree`. -/
lemma overlappingThree_def :
    overlappingThree = ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) := rfl

/-- Membership characterization for `PaperLib.AlgebraicGeometry.overlappingThree`. -/
@[simp, grind =]
lemma mem_overlappingThree_iff {A : Finset (Fin 3)} :
    A ∈ overlappingThree ↔ A = {0, 1} ∨ A = {1, 2} := by
  simp [overlappingThree]

/-- The overlapping family `{{0, 1}, {1, 2}}` on `Fin 3` is not a Fulton--MacPherson nested
screen. -/
theorem not_isNestedScreen_overlappingThree : ¬ IsNestedScreen overlappingThree := by
  rw [isNestedScreen_iff, overlappingThree_def]
  decide

/-- Positive non-vacuity witness: there exists a nontrivial finite marking type `I` and a nonempty
screen family `𝒮` on `I` satisfying `PaperLib.AlgebraicGeometry.IsNestedScreen`. -/
theorem exists_isNestedScreen :
    ∃ (I : Type) (_ : Nontrivial I) (𝒮 : Finset (Finset I)),
      𝒮.Nonempty ∧ IsNestedScreen 𝒮 :=
  ⟨Fin 3, inferInstance, twoStepChainThree, ⟨{0, 1}, by simp⟩, inferInstance⟩

/-- Negative non-tautology witness: there exists a nontrivial finite marking type `I` and a family
`𝒮` of subsets of size at least `2` violating `PaperLib.AlgebraicGeometry.IsNestedScreen`. -/
theorem exists_not_isNestedScreen :
    ∃ (I : Type) (_ : Nontrivial I) (𝒮 : Finset (Finset I)),
      (∀ A ∈ 𝒮, 2 ≤ A.card) ∧ ¬ IsNestedScreen 𝒮 :=
  ⟨Fin 3, inferInstance, overlappingThree, by rw [overlappingThree_def]; decide,
    not_isNestedScreen_overlappingThree⟩

end NestedScreenCombinatorics

/-! ### 2. Screen Diagonals and Stratum Ideal Sheaves -/

section ScreenDiagonalsAndStrata

/-- The collapsed marking set `I / A = {*} ⊔ (I \ A)` associated to a subset `A : Set I`,
collapsing `A` to `none` and retaining outside markings `some ⟨i, hi⟩`. -/
abbrev screenQuotient {I : Type*} (A : Set I) : Type _ :=
  Option {i : I // i ∉ A}

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.screenQuotient`. -/
lemma screenQuotient_def {I : Type*} (A : Set I) :
    screenQuotient A = Option {i : I // i ∉ A} := rfl

/-- When `I` is finite, `PaperLib.AlgebraicGeometry.screenQuotient A` is finite for every subset
`A : Set I`. -/
instance instFiniteScreenQuotient {I : Type*} [Finite I] (A : Set I) :
    Finite (screenQuotient A) :=
  inferInstance

/-- `PaperLib.AlgebraicGeometry.screenQuotient A` is always nonempty via the collapsed point
`none`. -/
instance instNonemptyScreenQuotient {I : Type*} (A : Set I) :
    Nonempty (screenQuotient A) :=
  ⟨none⟩

/-- The canonical screen quotient map `q_A : I → I / A` sending `i ∈ A` to `none` and `i ∉ A` to
`some ⟨i, hi⟩`. -/
@[expose] noncomputable def screenQuotMap {I : Type*} (A : Set I) (i : I) :
    screenQuotient A := by
  classical exact if hi : i ∈ A then none else some ⟨i, hi⟩

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.screenQuotMap`. -/
lemma screenQuotMap_def {I : Type*} (A : Set I) (i : I) :
    screenQuotMap A i =
      @dite _ (i ∈ A) (Classical.propDecidable _) (fun _ ↦ none) (fun hi ↦ some ⟨i, hi⟩) := rfl

/-- Evaluation of `PaperLib.AlgebraicGeometry.screenQuotMap A` at a marking `i ∈ A` gives
`none`. -/
@[simp, grind =]
lemma screenQuotMap_of_mem {I : Type*} {A : Set I} {i : I} (hi : i ∈ A) :
    screenQuotMap A i = none := by
  classical simp [screenQuotMap, hi]

/-- Evaluation of `PaperLib.AlgebraicGeometry.screenQuotMap A` at `i ∉ A` gives
`some ⟨i, hi⟩`. -/
@[simp, grind =]
lemma screenQuotMap_of_notMem {I : Type*} {A : Set I} {i : I} (hi : i ∉ A) :
    screenQuotMap A i = some ⟨i, hi⟩ := by
  classical simp [screenQuotMap, hi]

/-- Whenever `A : Set I` is nonempty, `PaperLib.AlgebraicGeometry.screenQuotMap A` is
surjective. -/
theorem surjective_screenQuotMap {I : Type*} {A : Set I} (hA : A.Nonempty) :
    Function.Surjective (screenQuotMap A) := by
  rintro (none | ⟨i, hi⟩)
  · obtain ⟨a, ha⟩ := hA
    exact ⟨a, screenQuotMap_of_mem ha⟩
  · exact ⟨i, screenQuotMap_of_notMem hi⟩

/-- Two markings `i₁, i₂ : I` have the same image under
`PaperLib.AlgebraicGeometry.screenQuotMap A` if and only if both belong to `A` or `i₁ = i₂`. -/
lemma screenQuotMap_eq_iff {I : Type*} (A : Set I) (i₁ i₂ : I) :
    screenQuotMap A i₁ = screenQuotMap A i₂ ↔ (i₁ ∈ A ∧ i₂ ∈ A) ∨ i₁ = i₂ := by
  by_cases h1 : i₁ ∈ A <;> by_cases h2 : i₂ ∈ A
  · simp [h1, h2]
  · rw [screenQuotMap_of_mem h1, screenQuotMap_of_notMem h2]
    refine ⟨fun h ↦ (nomatch h), ?_⟩
    rintro (⟨_, h⟩ | rfl)
    · exact False.elim (h2 h)
    · exact False.elim (h2 h1)
  · rw [screenQuotMap_of_notMem h1, screenQuotMap_of_mem h2]
    refine ⟨fun h ↦ (nomatch h), ?_⟩
    rintro (⟨h, _⟩ | rfl)
    · exact False.elim (h1 h)
    · exact False.elim (h1 h2)
  · rw [screenQuotMap_of_notMem h1, screenQuotMap_of_notMem h2, Option.some.injEq,
      Subtype.mk.injEq]
    simp [h1, h2]

/-- The screen diagonal morphism `Δ_A : X^{I / A}_S ⟶ X^I_S` associated to a finite subset
`A : Finset I` of a finite marking type `I`, defined as `relConfigDiag f (screenQuotMap ↑A)`. -/
@[expose] noncomputable def screenDiagonal {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (A : Finset I) :
    relConfigSpace f (screenQuotient (A : Set I)) ⟶ relConfigSpace f I :=
  relConfigDiag f (screenQuotMap (A : Set I))

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.screenDiagonal`. -/
lemma screenDiagonal_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I] (A : Finset I) :
    screenDiagonal f A = relConfigDiag f (screenQuotMap (A : Set I)) := rfl

/-- Postcomposing `screenDiagonal f A` with the `i`-th projection gives projection
`screenQuotMap ↑A i`. -/
@[simp, grind =, reassoc]
lemma screenDiagonal_proj {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (A : Finset I) (i : I) :
    screenDiagonal f A ≫ relConfigProj f I i =
      relConfigProj f (screenQuotient (A : Set I)) (screenQuotMap (A : Set I) i) :=
  relConfigDiag_proj f (screenQuotMap (A : Set I)) i

/-- `screenDiagonal f A` is a morphism over `S`. -/
@[simp, grind =, reassoc]
lemma screenDiagonal_hom {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I] (A : Finset I) :
    screenDiagonal f A ≫ relConfigHom f I = relConfigHom f (screenQuotient (A : Set I)) :=
  relConfigDiag_hom f (screenQuotMap (A : Set I))

/-- For any nonempty screen `A : Finset I`, `PaperLib.AlgebraicGeometry.screenDiagonal f A` is a
monomorphism unconditionally on `f : X ⟶ S`. -/
theorem mono_screenDiagonal {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {A : Finset I} (hA : A.Nonempty) :
    Mono (screenDiagonal f A) :=
  mono_relConfigDiag f (surjective_screenQuotMap (Finset.coe_nonempty.mpr hA))

/-- Over a separated morphism `f : X ⟶ S`, every nonempty screen `A : Finset I` induces a closed
immersion `screenDiagonal f A : X^{I / A}_S ↪ X^I_S`. -/
theorem isClosedImmersion_screenDiagonal {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    {I : Type*} [Finite I] {A : Finset I} (hA : A.Nonempty) :
    IsClosedImmersion (screenDiagonal f A) :=
  isClosedImmersion_relConfigDiag f (surjective_screenQuotMap (Finset.coe_nonempty.mpr hA))

/-- Typeclass instance registering `IsClosedImmersion (screenDiagonal f A)` when `[IsSeparated f]`
and `[Fact A.Nonempty]`. -/
instance instIsClosedImmersionScreenDiagonal {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    {I : Type*} [Finite I] (A : Finset I) [Fact A.Nonempty] :
    IsClosedImmersion (screenDiagonal f A) :=
  isClosedImmersion_screenDiagonal f Fact.out

/-- Functor-of-points characterization of `PaperLib.AlgebraicGeometry.screenDiagonal`: for a
nonempty screen `A : Finset I` and arbitrary `f : X ⟶ S`, a morphism `t : T ⟶ X^I_S` factors
through `screenDiagonal f A` if and only if
`t ≫ relConfigProj f I i₁ = t ≫ relConfigProj f I i₂` for all `i₁, i₂ ∈ A`. -/
theorem exists_factor_screenDiagonal_iff {S X T : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {A : Finset I} (hA : A.Nonempty) (t : T ⟶ relConfigSpace f I) :
    (∃ u : T ⟶ relConfigSpace f (screenQuotient (A : Set I)), u ≫ screenDiagonal f A = t) ↔
      ∀ i₁ ∈ A, ∀ i₂ ∈ A, t ≫ relConfigProj f I i₁ = t ≫ relConfigProj f I i₂ := by
  rw [screenDiagonal_def,
    exists_factor_relConfigDiag_iff f (surjective_screenQuotMap (Finset.coe_nonempty.mpr hA)) t]
  constructor
  · intro h i₁ hi₁ i₂ hi₂
    exact h i₁ i₂ ((screenQuotMap_eq_iff (A : Set I) i₁ i₂).mpr
      (Or.inl ⟨Finset.mem_coe.mpr hi₁, Finset.mem_coe.mpr hi₂⟩))
  · intro h i₁ i₂ hq
    rcases (screenQuotMap_eq_iff (A : Set I) i₁ i₂).mp hq with ⟨hi₁, hi₂⟩ | rfl
    · exact h i₁ (Finset.mem_coe.mp hi₁) i₂ (Finset.mem_coe.mp hi₂)
    · rfl

/-- The quasi-coherent screen ideal sheaf `ℐ_A := ker(Δ_A)` on `X^I_S` cutting out the screen
diagonal of `A : Finset I`. -/
@[expose] noncomputable def screenIdeal {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (A : Finset I) : (relConfigSpace f I).IdealSheafData :=
  (screenDiagonal f A).ker

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.screenIdeal`. -/
lemma screenIdeal_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I] (A : Finset I) :
    screenIdeal f A = (screenDiagonal f A).ker := rfl

/-- Inclusion `A ⊆ B` of nonempty screens reverses diagonal subschemes (`Δ_B` factors through
`Δ_A`) and preserves screen ideal sheaves (`screenIdeal f A ≤ screenIdeal f B`). -/
theorem screenIdeal_mono {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {A B : Finset I} (hA : A.Nonempty) (hAB : A ⊆ B) :
    screenIdeal f A ≤ screenIdeal f B := by
  have hfac : ∀ i₁ ∈ A, ∀ i₂ ∈ A,
      screenDiagonal f B ≫ relConfigProj f I i₁ = screenDiagonal f B ≫ relConfigProj f I i₂ := by
    intro i₁ hi₁ i₂ hi₂
    rw [screenDiagonal_proj, screenDiagonal_proj,
      screenQuotMap_of_mem (Finset.mem_coe.mpr (hAB hi₁)),
      screenQuotMap_of_mem (Finset.mem_coe.mpr (hAB hi₂))]
  obtain ⟨u, hu⟩ := (exists_factor_screenDiagonal_iff f hA (screenDiagonal f B)).mpr hfac
  rw [screenIdeal_def, screenIdeal_def, ← hu]
  exact Scheme.Hom.le_ker_comp u (screenDiagonal f A)

/-- The nested-screen stratum ideal sheaf `ℐ_𝒮 := ⨆_{A ∈ 𝒮} ℐ_A` on `X^I_S` associated to a finite
family `𝒮 : Finset (Finset I)` of screens. -/
@[expose] noncomputable def nestedScreenIdeal {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (𝒮 : Finset (Finset I)) : (relConfigSpace f I).IdealSheafData :=
  𝒮.sup (screenIdeal f)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.nestedScreenIdeal`. -/
lemma nestedScreenIdeal_def {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (𝒮 : Finset (Finset I)) :
    nestedScreenIdeal f 𝒮 = 𝒮.sup (screenIdeal f) := rfl

/-- The stratum ideal sheaf of the empty screen family `∅` is `⊥`. -/
@[simp, grind =]
lemma nestedScreenIdeal_empty {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Finite I] :
    nestedScreenIdeal f (∅ : Finset (Finset I)) = ⊥ :=
  Finset.sup_empty

/-- The stratum ideal sheaf of a singleton screen family `{A}` is `screenIdeal f A`. -/
@[simp, grind =]
lemma nestedScreenIdeal_singleton {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    (A : Finset I) :
    nestedScreenIdeal f ({A} : Finset (Finset I)) = screenIdeal f A :=
  Finset.sup_singleton

/-- The stratum ideal sheaf of a union `𝒮₁ ∪ 𝒮₂` is the supremum of the two stratum ideal
sheaves. -/
@[simp, grind =]
lemma nestedScreenIdeal_union {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    [DecidableEq I] (𝒮₁ 𝒮₂ : Finset (Finset I)) :
    nestedScreenIdeal f (𝒮₁ ∪ 𝒮₂) = nestedScreenIdeal f 𝒮₁ ⊔ nestedScreenIdeal f 𝒮₂ :=
  Finset.sup_union

/-- Every member screen `A ∈ 𝒮` has `screenIdeal f A ≤ nestedScreenIdeal f 𝒮`. -/
lemma le_nestedScreenIdeal_of_mem {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {𝒮 : Finset (Finset I)} {A : Finset I} (hA : A ∈ 𝒮) :
    screenIdeal f A ≤ nestedScreenIdeal f 𝒮 :=
  Finset.le_sup hA

/-- Enlarging a screen family `𝒮 ⊆ 𝒯` enlarges
`PaperLib.AlgebraicGeometry.nestedScreenIdeal`. -/
theorem nestedScreenIdeal_subset_mono {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Finite I]
    {𝒮 𝒯 : Finset (Finset I)} (h : 𝒮 ⊆ 𝒯) :
    nestedScreenIdeal f 𝒮 ≤ nestedScreenIdeal f 𝒯 :=
  Finset.sup_mono h

/-- On `Fin 3`, the stratum ideal sheaf of `PaperLib.AlgebraicGeometry.twoStepChainThree` equals
the deepest screen ideal `screenIdeal f {0, 1, 2}`. -/
theorem nestedScreenIdeal_twoStepChainThree {S X : Scheme.{u}} (f : X ⟶ S) :
    nestedScreenIdeal f twoStepChainThree = screenIdeal f ({0, 1, 2} : Finset (Fin 3)) := by
  rw [twoStepChainThree_def]
  change nestedScreenIdeal f ({({0, 1} : Finset (Fin 3))} ∪ {{0, 1, 2}}) = _
  rw [nestedScreenIdeal_union, nestedScreenIdeal_singleton, nestedScreenIdeal_singleton]
  exact sup_eq_right.mpr (screenIdeal_mono f ⟨0, by decide⟩ (by decide))

end ScreenDiagonalsAndStrata

/-! ### 3. Stratum Blowup Away from Collisions and Exceptional Divisor -/

section StratumBlowup

/-- The scheme-theoretic blowup `Bl_{ℐ_𝒮}(X^I_S)` of `relConfigSpace f I` along the nested-screen
stratum ideal sheaf `PaperLib.AlgebraicGeometry.nestedScreenIdeal f 𝒮`. -/
noncomputable abbrev nestedScreenBlowup {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
    [Finite I] (𝒮 : Finset (Finset I)) : Scheme.{u} :=
  (nestedScreenIdeal f 𝒮).blowup

/-- The canonical blowup projection `π_𝒮 : Bl_{ℐ_𝒮}(X^I_S) ⟶ X^I_S` along
`PaperLib.AlgebraicGeometry.nestedScreenIdeal f 𝒮`. -/
noncomputable abbrev nestedScreenBlowupProj {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
    [Finite I] (𝒮 : Finset (Finset I)) :
    nestedScreenBlowup f 𝒮 ⟶ relConfigSpace f I :=
  (nestedScreenIdeal f 𝒮).blowupToBase

/-- Away from the collision locus `(nestedScreenIdeal f 𝒮).support`, the stratum blowup projection
`nestedScreenBlowupProj f 𝒮` restricts to an isomorphism over every disjoint open `W`. -/
theorem isIso_nestedScreenBlowupProj_restrict_of_disjoint_support {S X : Scheme.{u}} (f : X ⟶ S)
    {I : Type*} [Finite I] (𝒮 : Finset (Finset I)) {W : (relConfigSpace f I).Opens}
    (hW : Disjoint (W : Set (relConfigSpace f I))
      ((nestedScreenIdeal f 𝒮).support : Set (relConfigSpace f I))) :
    IsIso (nestedScreenBlowupProj f 𝒮 ∣_ W) :=
  (nestedScreenIdeal f 𝒮).isIso_blowupToBase_restrict_of_disjoint_support hW

/-- Over the open complement `(nestedScreenIdeal f 𝒮).support.compl` of the stratum support, the
blowup projection `nestedScreenBlowupProj f 𝒮` restricts to an isomorphism. -/
instance instIsIsoNestedScreenBlowupProjRestrictComplSupport {S X : Scheme.{u}} (f : X ⟶ S)
    {I : Type*} [Finite I] (𝒮 : Finset (Finset I)) :
    IsIso (nestedScreenBlowupProj f 𝒮 ∣_ (nestedScreenIdeal f 𝒮).support.compl) :=
  (nestedScreenIdeal f 𝒮).isIso_blowupToBase_restrict_compl_support

/-- The inverse image ideal sheaf `(nestedScreenIdeal f 𝒮).comap (nestedScreenBlowupProj f 𝒮)` of
the stratum center is an effective Cartier divisor on `nestedScreenBlowup f 𝒮`. -/
theorem isEffectiveCartier_comap_nestedScreenBlowupProj {S X : Scheme.{u}} (f : X ⟶ S)
    {I : Type*} [Finite I] (𝒮 : Finset (Finset I)) :
    ((nestedScreenIdeal f 𝒮).comap (nestedScreenBlowupProj f 𝒮)).IsEffectiveCartier :=
  (nestedScreenIdeal f 𝒮).isEffectiveCartier_comap_blowupToBase

/-- Whenever `relConfigSpace f I` is nonempty, the empty-screen stratum ideal sheaf
`nestedScreenIdeal f ∅ = ⊥` is not an effective Cartier divisor on `relConfigSpace f I`. -/
theorem not_isEffectiveCartier_nestedScreenIdeal_empty {S X : Scheme.{u}} (f : X ⟶ S)
    {I : Type*} [Finite I] [Nonempty (relConfigSpace f I)] :
    ¬ (nestedScreenIdeal f (∅ : Finset (Finset I))).IsEffectiveCartier := by
  rw [nestedScreenIdeal_empty]
  exact Scheme.IdealSheafData.not_isEffectiveCartier_bot (relConfigSpace f I)

/-- Whenever `relConfigSpace f I` is nonempty, the blowup projection
`nestedScreenBlowupProj f ∅ : Bl_⊥(X^I_S) ⟶ X^I_S` along the empty screen family is not an
isomorphism. -/
theorem not_isIso_nestedScreenBlowupProj_empty {S X : Scheme.{u}} (f : X ⟶ S)
    {I : Type*} [Finite I] [Nonempty (relConfigSpace f I)] :
    ¬ IsIso (nestedScreenBlowupProj f (∅ : Finset (Finset I))) := by
  rw [Scheme.IdealSheafData.isIso_blowupToBase_iff]
  exact not_isEffectiveCartier_nestedScreenIdeal_empty f

end StratumBlowup

/-! ### 4. Strict Diagonal Filtration on `(𝔸¹_K)^3_K` -/

section AffineLineFiltration

/-- The ordered triple section `(c_0, c_1, c_2) : Spec K ⟶ (𝔸¹_K)^3_K` over `Spec K` associated to
a triple `c : Fin 3 → K` over a field `K`. -/
@[expose] noncomputable def affineLineTripleSection (K : Type u) [Field K] (c : Fin 3 → K) :
    Spec (.of K) ⟶
      relConfigSpace (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)) (Fin 3) :=
  relConfigLift (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
    (𝟙 (Spec (.of K))) (fun i ↦ affineLinePoint K (c i)) (fun i ↦ affineLinePoint_over K (c i))

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.affineLineTripleSection`. -/
lemma affineLineTripleSection_def (K : Type u) [Field K] (c : Fin 3 → K) :
    affineLineTripleSection K c =
      relConfigLift (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
        (𝟙 (Spec (.of K))) (fun i ↦ affineLinePoint K (c i))
        (fun i ↦ affineLinePoint_over K (c i)) := rfl

/-- Postcomposing `affineLineTripleSection K c` with the `i`-th projection gives
`affineLinePoint K (c i)`. -/
@[simp, grind =, reassoc]
lemma affineLineTripleSection_proj (K : Type u) [Field K] (c : Fin 3 → K) (i : Fin 3) :
    affineLineTripleSection K c ≫
      relConfigProj (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)) (Fin 3) i =
        affineLinePoint K (c i) :=
  relConfigLift_proj _ _ _ _ i

/-- `affineLineTripleSection K c` is a section of `relConfigHom` over `Spec K`. -/
@[simp, grind =, reassoc]
lemma affineLineTripleSection_hom (K : Type u) [Field K] (c : Fin 3 → K) :
    affineLineTripleSection K c ≫
      relConfigHom (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)) (Fin 3) =
        𝟙 (Spec (.of K)) :=
  relConfigLift_hom _ _ _ _

/-- Over any field `K`, the pair screen ideal sheaf `ℐ_{0, 1}` on `(𝔸¹_K)^3_K` satisfies
`⊥ < screenIdeal f {0, 1}`, witnessed by the `K`-point `(0, 1, 1)`. -/
theorem bot_lt_screenIdeal_pair_affineLine (K : Type u) [Field K] :
    (⊥ : (relConfigSpace (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
      (Fin 3)).IdealSheafData) <
      screenIdeal (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
        ({0, 1} : Finset (Fin 3)) := by
  let f := (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
  have hA₁ : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, by decide⟩
  have : IsClosedImmersion (screenDiagonal f ({0, 1} : Finset (Fin 3))) :=
    isClosedImmersion_screenDiagonal f hA₁
  refine lt_of_le_of_ne bot_le fun heq ↦ ?_
  let t := affineLineTripleSection K ![0, 1, 1]
  have hnot : ¬ ∃ u, u ≫ screenDiagonal f ({0, 1} : Finset (Fin 3)) = t := by
    rw [exists_factor_screenDiagonal_iff f hA₁]
    intro hall
    have h01 := hall 0 (by decide) 1 (by decide)
    rw [affineLineTripleSection_proj, affineLineTripleSection_proj] at h01
    exact affineLinePoint_ne_of_ne K zero_ne_one h01
  have hle : (screenDiagonal f ({0, 1} : Finset (Fin 3))).ker ≤ t.ker := by
    rw [← screenIdeal_def, ← heq]
    exact bot_le
  exact hnot ⟨IsClosedImmersion.lift _ _ hle, IsClosedImmersion.lift_fac _ _ hle⟩

/-- Over any field `K`, the two-step chain `{{0, 1}, {0, 1, 2}}` on `(𝔸¹_K)^3_K` satisfies the
strict inclusion `screenIdeal f {0, 1} < screenIdeal f {0, 1, 2}`, witnessed by the `K`-point
`(0, 0, 1)`. -/
theorem screenIdeal_pair_lt_triple_affineLine (K : Type u) [Field K] :
    screenIdeal (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
        ({0, 1} : Finset (Fin 3)) <
      screenIdeal (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
        ({0, 1, 2} : Finset (Fin 3)) := by
  let f := (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
  have hA₁ : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, by decide⟩
  have hA₂ : ({0, 1, 2} : Finset (Fin 3)).Nonempty := ⟨0, by decide⟩
  have : IsClosedImmersion (screenDiagonal f ({0, 1, 2} : Finset (Fin 3))) :=
    isClosedImmersion_screenDiagonal f hA₂
  refine lt_of_le_of_ne (screenIdeal_mono f hA₁ (by decide)) fun heq ↦ ?_
  let t := affineLineTripleSection K ![0, 0, 1]
  have hfac₁ : ∃ u, u ≫ screenDiagonal f ({0, 1} : Finset (Fin 3)) = t := by
    rw [exists_factor_screenDiagonal_iff f hA₁]
    intro i₁ hi₁ i₂ hi₂
    rw [affineLineTripleSection_proj, affineLineTripleSection_proj]
    have hc : (![0, 0, 1] : Fin 3 → K) i₁ = (![0, 0, 1] : Fin 3 → K) i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> simp at hi₁ hi₂ ⊢
    rw [hc]
  obtain ⟨u₁, hu₁⟩ := hfac₁
  have hle₁ : screenIdeal f ({0, 1} : Finset (Fin 3)) ≤ t.ker := by
    rw [screenIdeal_def, ← hu₁]
    exact Scheme.Hom.le_ker_comp u₁ _
  have hnot₂ : ¬ ∃ u, u ≫ screenDiagonal f ({0, 1, 2} : Finset (Fin 3)) = t := by
    rw [exists_factor_screenDiagonal_iff f hA₂]
    intro hall
    have h02 := hall 0 (by decide) 2 (by decide)
    rw [affineLineTripleSection_proj, affineLineTripleSection_proj] at h02
    exact affineLinePoint_ne_of_ne K zero_ne_one h02
  have hle₂ : (screenDiagonal f ({0, 1, 2} : Finset (Fin 3))).ker ≤ t.ker := by
    rw [← screenIdeal_def, ← heq]
    exact hle₁
  exact hnot₂ ⟨IsClosedImmersion.lift _ _ hle₂, IsClosedImmersion.lift_fac _ _ hle₂⟩

/-- Over any field `K`, the deep screen ideal sheaf `ℐ_{0, 1, 2}` on `(𝔸¹_K)^3_K` is strictly
smaller than `⊤`, witnessed by the diagonal `K`-point `(0, 0, 0)`. -/
theorem screenIdeal_triple_lt_top_affineLine (K : Type u) [Field K] :
    screenIdeal (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
      ({0, 1, 2} : Finset (Fin 3)) < ⊤ := by
  let f := (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
  have hA₂ : ({0, 1, 2} : Finset (Fin 3)).Nonempty := ⟨0, by decide⟩
  refine lt_of_le_of_ne le_top ?_
  let t := affineLineTripleSection K ![0, 0, 0]
  have hfac₂ : ∃ u, u ≫ screenDiagonal f ({0, 1, 2} : Finset (Fin 3)) = t := by
    rw [exists_factor_screenDiagonal_iff f hA₂]
    intro i₁ _ i₂ _
    rw [affineLineTripleSection_proj, affineLineTripleSection_proj]
    have hc : (![0, 0, 0] : Fin 3 → K) i₁ = (![0, 0, 0] : Fin 3 → K) i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> rfl
    rw [hc]
  obtain ⟨u₂, _⟩ := hfac₂
  rw [screenIdeal_def]
  exact fun htop ↦
    ((Scheme.Hom.ker_eq_top_iff_isEmpty _).mp htop).false (u₂ (Nonempty.some inferInstance))

/-- Over any field `K`, the blowup morphism `Bl_{ℐ_∅}((𝔸¹_K)^3_K) ⟶ (𝔸¹_K)^3_K` along the empty
screen family is not an isomorphism. -/
theorem not_isIso_nestedScreenBlowupProj_empty_affineLine (K : Type u) [Field K] :
    ¬ IsIso
      (nestedScreenBlowupProj
        (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
        (∅ : Finset (Finset (Fin 3)))) := by
  let f := (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
  have : Nonempty (relConfigSpace f (Fin 3)) :=
    ⟨affineLineTripleSection K ![0, 0, 0] (Nonempty.some inferInstance)⟩
  exact not_isIso_nestedScreenBlowupProj_empty f

end AffineLineFiltration

end PaperLib.AlgebraicGeometry
