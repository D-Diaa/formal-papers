/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.PGroup

import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Maximal Avoiding Subextensions and Quigley's Lemma

This module formalizes, unconditionally under standard Lean axioms, Zorn's-lemma maximal
intermediate fields `M ≤ Ω` omitting a fixed element `α : Ω`, scalar-restriction equivalences,
monolithicity characterizations via `M⟮α⟯ ≤ E`, perfection of `M` inside an algebraically closed
field `Ω` when `α` is separable over `M` (without assuming `Algebra.IsAlgebraic K Ω`), cyclic
prime-degree Galois structure of `M⟮α⟯ / M`, Quigley's prime-power degree theorem for finite normal
extensions above `M`, and concrete rational realizations in `AlgebraicClosure ℚ`.

## Main results

* `PaperLib.IntermediateField.exists_maximal_notMem`,
  `PaperLib.IntermediateField.exists_maximal_notMem_of_notMem_bot`: Zorn existence of intermediate
  fields omitting `α`.
* `PaperLib.IntermediateField.maximal_notMem_bot_iff`,
  `PaperLib.IntermediateField.maximal_notMem_bot_of_maximal_notMem`,
  `PaperLib.IntermediateField.maximal_notMem_bot_iff_forall_ne_bot_adjoin_le`,
  `PaperLib.IntermediateField.maximal_notMem_iff_forall_ne_bot_adjoin_le`: scalar-restriction and
  monolithicity characterizations of maximal avoiding subextensions.
* `PaperLib.IntermediateField.adjoin_le_of_ne_bot_of_maximal_notMem_bot`,
  `PaperLib.IntermediateField.eq_bot_or_mem_of_maximal_notMem_bot`,
  `PaperLib.IntermediateField.adjoin_le_of_ne_bot_of_maximal_notMem`,
  `PaperLib.IntermediateField.eq_bot_or_mem_of_maximal_notMem`,
  `PaperLib.IntermediateField.finrank_adjoin_dvd_of_ne_bot_of_maximal_notMem_bot`,
  `PaperLib.IntermediateField.finrank_adjoin_dvd_of_ne_bot_of_maximal_notMem`,
  `PaperLib.IntermediateField.one_lt_finrank_adjoin_of_maximal_notMem_bot_of_isIntegral`,
  `PaperLib.IntermediateField.one_lt_finrank_adjoin_of_maximal_notMem_bot`: containment, degree
  divisibility, and nontrivial degree bounds.
* `PaperLib.IntermediateField.perfectField_of_maximal_notMem_bot_of_isSeparable`,
  `PaperLib.IntermediateField.perfectField_of_maximal_notMem_of_isSeparable`,
  `PaperLib.IntermediateField.isSeparable_of_maximal_notMem_of_isSeparable`: perfection of maximal
  avoiding subextensions (without algebraicity of `Ω / K`) and separability of algebraic `Ω / M`.
* `PaperLib.IntermediateField.isPGroup_aut_of_maximal_notMem_bot_of_isSeparable`,
  `PaperLib.IntermediateField.isPGroup_aut_of_maximal_notMem_of_isSeparable`,
  `PaperLib.IntermediateField.exists_normal_finrank_minFac_of_maximal_notMem_bot`,
  `PaperLib.IntermediateField.prime_finrank_adjoin_of_maximal_notMem_bot_of_isSeparable`,
  `PaperLib.IntermediateField.prime_finrank_adjoin_of_maximal_notMem_of_isSeparable`,
  `PaperLib.IntermediateField.normal_adjoin_of_maximal_notMem_bot_of_isSeparable`,
  `PaperLib.IntermediateField.normal_adjoin_of_maximal_notMem_of_isSeparable`,
  `PaperLib.IntermediateField.isGalois_adjoin_of_maximal_notMem_bot_of_isSeparable`,
  `PaperLib.IntermediateField.isGalois_adjoin_of_maximal_notMem_of_isSeparable`,
  `PaperLib.IntermediateField.isCyclic_aut_adjoin_of_maximal_notMem_bot_of_isSeparable`,
  `PaperLib.IntermediateField.isCyclic_aut_adjoin_of_maximal_notMem_of_isSeparable`: `p`-group
  Galois structure and cyclic prime-degree Galois minimal step in the separable algebraic case.
* `PaperLib.IntermediateField.exists_finrank_eq_pow_of_maximal_notMem_bot_of_isSeparable`,
  `PaperLib.IntermediateField.exists_finrank_eq_pow_of_maximal_notMem_of_isSeparable`: Quigley's
  prime-power degree theorem.
* `PaperLib.IntermediateField.exists_maximal_notMem_sq_eq_two_rat`,
  `PaperLib.IntermediateField.not_maximal_notMem_bot_of_sq_eq_two_rat`: concrete realization and
  non-maximality of `ℚ` in `AlgebraicClosure ℚ`.

## References

* [N. Jacobson, *Basic algebra. II*][jacobson1989] (1989), W. H. Freeman and Company, New York, ISBN
  0-7167-1933-9, MR1009787.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. V--VI,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

intermediate field, Zorn's lemma, maximal avoiding subextension, perfect field, Quigley's theorem
-/

public section

namespace PaperLib.IntermediateField

open _root_.IntermediateField

section ZornAndMonolithicity

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- For any intermediate field `L` of `Ω / K` and `α : Ω` with `α ∉ L`, there exists an
intermediate field `M ≥ L` of `Ω / K` maximal omitting `α`. -/
theorem exists_maximal_notMem (L : IntermediateField K Ω) {α : Ω} (hα : α ∉ L) :
    ∃ M : IntermediateField K Ω,
      L ≤ M ∧ Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M := by
  refine zorn_le_nonempty₀ {E : IntermediateField K Ω | α ∉ E} (fun c hcs hc y hy ↦ ?_) L hα
  refine ⟨sSup c, fun hα_mem ↦ ?_, fun _ hz ↦ le_sSup hz⟩
  have hmem : α ∈ (sSup c).toSubfield := hα_mem
  rw [sSup_toSubfield c ⟨y, hy⟩, Subfield.mem_sSup_of_directedOn (Set.Nonempty.image _ ⟨y, hy⟩)
    (hc.directedOn.mono_comp fun _ _ h ↦ h)] at hmem
  rcases hmem with ⟨_, ⟨E, hEc, rfl⟩, hαE⟩
  exact hcs hEc hαE

/-- For any `α : Ω` outside `⊥`, there exists an intermediate field `M` of `Ω / K` maximal
omitting `α`. -/
theorem exists_maximal_notMem_of_notMem_bot {α : Ω} (hα : α ∉ (⊥ : IntermediateField K Ω)) :
    ∃ M : IntermediateField K Ω, Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M :=
  let ⟨M, _, hM⟩ := exists_maximal_notMem (⊥ : IntermediateField K Ω) hα
  ⟨M, hM⟩

/-- An intermediate field `M` of `Ω / K` is maximal omitting `α` if and only if `⊥` is maximal
among intermediate fields of `Ω / M` omitting `α`. -/
theorem maximal_notMem_bot_iff {M : IntermediateField K Ω} {α : Ω} :
    Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M ↔
      Maximal (fun E : IntermediateField M Ω ↦ α ∉ E) ⊥ := by
  have hmem_bot : α ∈ (⊥ : IntermediateField M Ω) ↔ α ∈ M := by
    rw [← mem_restrictScalars K, restrictScalars_bot_eq_self]
  refine ⟨fun hM ↦ ⟨fun h ↦ hM.prop (hmem_bot.mp h), fun E hE _ ↦ le_of_eq ?_⟩,
    fun hbot ↦ ⟨fun h ↦ hbot.prop (hmem_bot.mpr h), fun E hE hME ↦ le_of_eq ?_⟩⟩
  · apply restrictScalars_injective K
    rw [restrictScalars_bot_eq_self]
    exact hM.eq_of_ge hE fun x hx ↦ E.algebraMap_mem ⟨x, hx⟩
  · have hE' : α ∉ extendScalars hME := fun h ↦ hE ((mem_extendScalars hME).mp h)
    have hres := congrArg (restrictScalars K) (le_antisymm (hbot.2 hE' bot_le) bot_le)
    rwa [extendScalars_restrictScalars, restrictScalars_bot_eq_self] at hres

/-- If `M` is maximal among intermediate fields of `Ω / K` omitting `α`, then `⊥` is maximal
among intermediate fields of `Ω / M` omitting `α`. -/
theorem maximal_notMem_bot_of_maximal_notMem {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M) :
    Maximal (fun E : IntermediateField M Ω ↦ α ∉ E) ⊥ :=
  maximal_notMem_bot_iff.mp hM

/-- The base intermediate field `⊥` of `Ω / K` is maximal omitting `α` if and only if `α ∉ ⊥`
and every nontrivial intermediate field `E ≠ ⊥` contains `K⟮α⟯`. -/
theorem maximal_notMem_bot_iff_forall_ne_bot_adjoin_le {α : Ω} :
    Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥ ↔
      α ∉ (⊥ : IntermediateField K Ω) ∧ ∀ E : IntermediateField K Ω, E ≠ ⊥ → K⟮α⟯ ≤ E := by
  refine ⟨fun hM ↦ ⟨hM.prop, fun E hE ↦ adjoin_simple_le_iff.mpr ?_⟩,
    fun ⟨hα, hall⟩ ↦ ⟨hα, fun E hE _ ↦ ?_⟩⟩
  · by_contra hαE
    exact hE (le_antisymm (hM.2 hαE bot_le) bot_le)
  · by_contra hne
    exact hE (hall E (fun h ↦ hne (le_of_eq h)) (mem_adjoin_simple_self K α))

/-- An intermediate field `M` of `Ω / K` is maximal omitting `α` if and only if `α ∉ M` and every
nontrivial `E ≠ ⊥` of `Ω / M` contains `M⟮α⟯`. -/
theorem maximal_notMem_iff_forall_ne_bot_adjoin_le {M : IntermediateField K Ω} {α : Ω} :
    Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M ↔
      α ∉ M ∧ ∀ E : IntermediateField M Ω, E ≠ ⊥ → M⟮α⟯ ≤ E := by
  rw [maximal_notMem_bot_iff, maximal_notMem_bot_iff_forall_ne_bot_adjoin_le,
    ← mem_restrictScalars K (E := (⊥ : IntermediateField M Ω)), restrictScalars_bot_eq_self]

/-- If `⊥` is maximal in `Ω / K` omitting `α`, then every `E ≠ ⊥` contains `K⟮α⟯`. -/
theorem adjoin_le_of_ne_bot_of_maximal_notMem_bot {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥)
    {E : IntermediateField K Ω} (hE : E ≠ ⊥) : K⟮α⟯ ≤ E :=
  (maximal_notMem_bot_iff_forall_ne_bot_adjoin_le.mp hM).2 E hE

/-- If `⊥` is maximal in `Ω / K` omitting `α`, then every intermediate field `E` of `Ω / K`
satisfies `E = ⊥` or `α ∈ E`. -/
theorem eq_bot_or_mem_of_maximal_notMem_bot {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥)
    (E : IntermediateField K Ω) : E = ⊥ ∨ α ∈ E := by
  rw [or_iff_not_imp_left, ← adjoin_simple_le_iff]
  exact adjoin_le_of_ne_bot_of_maximal_notMem_bot hM

/-- If `M` is maximal in `Ω / K` omitting `α`, then every `E ≠ ⊥` of `Ω / M` contains `M⟮α⟯`. -/
theorem adjoin_le_of_ne_bot_of_maximal_notMem {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M)
    {E : IntermediateField M Ω} (hE : E ≠ ⊥) : M⟮α⟯ ≤ E :=
  adjoin_le_of_ne_bot_of_maximal_notMem_bot (maximal_notMem_bot_of_maximal_notMem hM) hE

/-- If `M` is maximal in `Ω / K` omitting `α`, then every intermediate field `E` of `Ω / M`
satisfies `E = ⊥` or `α ∈ E`. -/
theorem eq_bot_or_mem_of_maximal_notMem {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M)
    (E : IntermediateField M Ω) : E = ⊥ ∨ α ∈ E :=
  eq_bot_or_mem_of_maximal_notMem_bot (maximal_notMem_bot_of_maximal_notMem hM) E

/-- If `⊥` is maximal in `Ω / K` omitting `α`, then `[K⟮α⟯ : K] ∣ [E : K]` for every nontrivial
intermediate field `E ≠ ⊥` of `Ω / K`. -/
theorem finrank_adjoin_dvd_of_ne_bot_of_maximal_notMem_bot {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥)
    {E : IntermediateField K Ω} (hE : E ≠ ⊥) :
    Module.finrank K K⟮α⟯ ∣ Module.finrank K E :=
  finrank_dvd_of_le_right (adjoin_le_of_ne_bot_of_maximal_notMem_bot hM hE)

/-- If `M` is maximal in `Ω / K` omitting `α`, then `[M⟮α⟯ : M] ∣ [E : M]` for every nontrivial
intermediate field `E ≠ ⊥` of `Ω / M`. -/
theorem finrank_adjoin_dvd_of_ne_bot_of_maximal_notMem {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M)
    {E : IntermediateField M Ω} (hE : E ≠ ⊥) :
    Module.finrank M M⟮α⟯ ∣ Module.finrank M E :=
  finrank_adjoin_dvd_of_ne_bot_of_maximal_notMem_bot (maximal_notMem_bot_of_maximal_notMem hM) hE

/-- If `⊥` is maximal in `Ω / K` omitting `α` and `α` is integral over `K`, then
`1 < [K⟮α⟯ : K]`. -/
theorem one_lt_finrank_adjoin_of_maximal_notMem_bot_of_isIntegral {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥) (hα : IsIntegral K α) :
    1 < Module.finrank K K⟮α⟯ := by
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have hpos : 0 < Module.finrank K K⟮α⟯ := Module.finrank_pos
  have hne : Module.finrank K K⟮α⟯ ≠ 1 := fun h1 ↦
    hM.prop (finrank_eq_one_iff.mp h1 ▸ mem_adjoin_simple_self K α)
  omega

/-- If `Ω / K` is algebraic and `⊥` is maximal in `Ω / K` omitting `α`, then
`1 < [K⟮α⟯ : K]`. -/
theorem one_lt_finrank_adjoin_of_maximal_notMem_bot [Algebra.IsAlgebraic K Ω] {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥) :
    1 < Module.finrank K K⟮α⟯ :=
  one_lt_finrank_adjoin_of_maximal_notMem_bot_of_isIntegral hM (Algebra.IsIntegral.isIntegral α)

end ZornAndMonolithicity

section SeparableAndQuigley

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- Inside an algebraically closed field `Ω`, if `⊥` is maximal in `Ω / K` omitting `α` and `α`
is separable over `K`, then `K` is perfect (without assuming `Ω / K` is algebraic). -/
theorem perfectField_of_maximal_notMem_bot_of_isSeparable {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥) (hα : IsSeparable K α) :
    PerfectField K := by
  have hα_sep : α ∈ separableClosure K Ω := mem_separableClosure_iff.mpr hα
  have hα_not_perf : α ∉ perfectClosure K Ω := fun h ↦
    hM.prop (by rw [← separableClosure_inf_perfectClosure K Ω]; exact ⟨hα_sep, h⟩)
  exact perfectField_of_perfectClosure_eq_bot K Ω (le_antisymm (hM.2 hα_not_perf bot_le) bot_le)

/-- Inside an algebraically closed field `Ω`, if `M` is maximal in `Ω / K` omitting `α` and `α`
is separable over `M`, then `M` is perfect (without assuming `Ω / K` is algebraic). -/
theorem perfectField_of_maximal_notMem_of_isSeparable {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M) (hα : IsSeparable M α) :
    PerfectField M :=
  perfectField_of_maximal_notMem_bot_of_isSeparable (maximal_notMem_bot_of_maximal_notMem hM) hα

variable [Algebra.IsAlgebraic K Ω]

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `M` is maximal omitting a
separable element `α` over `M`, then `Ω / M` is separable. -/
theorem isSeparable_of_maximal_notMem_of_isSeparable {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M) (hα : IsSeparable M α) :
    Algebra.IsSeparable M Ω := by
  have : PerfectField M := perfectField_of_maximal_notMem_of_isSeparable hM hα
  infer_instance

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `⊥` is maximal omitting a
separable `α : Ω`, then `Gal(N/K)` is a `p`-group for every finite normal `N` of `Ω / K`, where
`p` is the smallest prime factor of `[K⟮α⟯ : K]`. -/
theorem isPGroup_aut_of_maximal_notMem_bot_of_isSeparable {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥) (hα : IsSeparable K α)
    (N : IntermediateField K Ω) [FiniteDimensional K N] [Normal K N] :
    IsPGroup (Module.finrank K K⟮α⟯).minFac Gal(N/K) := by
  -- Step 1: Set `q` to be the smallest prime factor of `[K⟮α⟯ : K]`, and use perfection of `K`
  -- to make `N / K` Galois.
  let q := (Module.finrank K K⟮α⟯).minFac
  have h1lt : 1 < Module.finrank K K⟮α⟯ := one_lt_finrank_adjoin_of_maximal_notMem_bot hM
  have : Fact q.Prime := ⟨Nat.minFac_prime h1lt.ne'⟩
  have : PerfectField K := perfectField_of_maximal_notMem_bot_of_isSeparable hM hα
  have : IsGalois K N := ⟨⟩
  -- Step 2: Take a Sylow `q`-subgroup `P ≤ Gal(N/K)`. If its fixed field `E` were nontrivial,
  -- `[K⟮α⟯ : K] ∣ [E : K] = P.index` would violate Sylow's index condition.
  let P : Sylow q Gal(N/K) := Classical.arbitrary (Sylow q Gal(N/K))
  let E₀ : IntermediateField K N := fixedField (P : Subgroup Gal(N/K))
  let E : IntermediateField K Ω := lift E₀
  have hfin_E : Module.finrank K E = (P : Subgroup Gal(N/K)).index := by
    rw [← (liftAlgEquiv E₀).toLinearEquiv.finrank_eq, finrank_eq_fixingSubgroup_index N E₀,
      fixingSubgroup_fixedField]
  have hE_bot : E = ⊥ := by
    by_contra hE_ne
    have hdvd := finrank_adjoin_dvd_of_ne_bot_of_maximal_notMem_bot hM hE_ne
    exact P.not_dvd_index ((Nat.minFac_dvd _).trans (hfin_E ▸ hdvd))
  -- Step 3: Conclude `P = ⊤`, so `Gal(N/K)` is a `q`-group.
  have hP_top : (P : Subgroup Gal(N/K)) = ⊤ := Subgroup.index_eq_one.mp
    (by rw [← hfin_E, hE_bot, _root_.IntermediateField.finrank_bot])
  exact (P.isPGroup.of_equiv (MulEquiv.subgroupCongr hP_top)).of_equiv Subgroup.topEquiv

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `M` is maximal omitting an
element `α` separable over `M`, then `Gal(N/M)` is a `p`-group for every finite normal `N` of
`Ω / M`, where `p` is the smallest prime factor of `[M⟮α⟯ : M]`. -/
theorem isPGroup_aut_of_maximal_notMem_of_isSeparable {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M) (hα : IsSeparable M α)
    (N : IntermediateField M Ω) [FiniteDimensional M N] [Normal M N] :
    IsPGroup (Module.finrank M M⟮α⟯).minFac Gal(N/M) :=
  isPGroup_aut_of_maximal_notMem_bot_of_isSeparable
    (maximal_notMem_bot_of_maximal_notMem hM) hα N

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `⊥` is maximal omitting a
separable `α : Ω`, there exists a normal intermediate field `E` of `Ω / K` whose degree `[E : K]`
equals the smallest prime factor of `[K⟮α⟯ : K]`. -/
theorem exists_normal_finrank_minFac_of_maximal_notMem_bot {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥) (hα : IsSeparable K α) :
    ∃ E : IntermediateField K Ω,
      Module.finrank K E = (Module.finrank K K⟮α⟯).minFac ∧ Normal K E := by
  -- Step 1: Form the normal closure `N₀` of `K⟮α⟯` in `Ω`. It is finite Galois over `K` with a
  -- `q`-group (hence nilpotent) Galois group whose order is divisible by `q`.
  let q := (Module.finrank K K⟮α⟯).minFac
  have h1lt : 1 < Module.finrank K K⟮α⟯ := one_lt_finrank_adjoin_of_maximal_notMem_bot hM
  have : Fact q.Prime := ⟨Nat.minFac_prime h1lt.ne'⟩
  have : PerfectField K := perfectField_of_maximal_notMem_bot_of_isSeparable hM hα
  have : Normal K Ω := ⟨fun _ ↦ IsAlgClosed.splits _⟩
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  let N₀ : IntermediateField K Ω := normalClosure K K⟮α⟯ Ω
  have : IsGalois K N₀ := ⟨⟩
  have : Group.IsNilpotent Gal(N₀/K) :=
    (isPGroup_aut_of_maximal_notMem_bot_of_isSeparable hM hα N₀).isNilpotent
  have hN₀_ne : N₀ ≠ ⊥ := fun hbot ↦
    hM.prop (hbot ▸ le_normalClosure K⟮α⟯ (mem_adjoin_simple_self K α))
  have hq_dvd_card : q ∣ Nat.card Gal(N₀/K) := by
    rw [IsGalois.card_aut_eq_finrank K N₀]
    exact (Nat.minFac_dvd _).trans (finrank_adjoin_dvd_of_ne_bot_of_maximal_notMem_bot hM hN₀_ne)
  -- Step 2: Nilpotency yields a normal subgroup `H ◁ Gal(N₀/K)` of index `q`, whose fixed field
  -- lifts to the desired normal degree-`q` extension `E`.
  obtain ⟨H, hH_ind, hH_norm⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hq_dvd_card
  let E₀ : IntermediateField K N₀ := fixedField H
  have : IsGalois K E₀ :=
    have := hH_norm
    IsGalois.of_fixedField_normal_subgroup H
  refine ⟨lift E₀, ?_, Normal.of_algEquiv (liftAlgEquiv E₀)⟩
  rw [← (liftAlgEquiv E₀).toLinearEquiv.finrank_eq, finrank_eq_fixingSubgroup_index N₀ E₀,
    fixingSubgroup_fixedField, hH_ind]

private lemma adjoin_eq_normal_minFac_of_maximal_notMem_bot {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥) (hα : IsSeparable K α) :
    (Module.finrank K K⟮α⟯).Prime ∧ Normal K K⟮α⟯ := by
  set q := (Module.finrank K K⟮α⟯).minFac
  have h1lt : 1 < Module.finrank K K⟮α⟯ := one_lt_finrank_adjoin_of_maximal_notMem_bot hM
  have hq : q.Prime := Nat.minFac_prime h1lt.ne'
  obtain ⟨E, hfin_E, hE_norm⟩ :
      ∃ E : IntermediateField K Ω, Module.finrank K E = q ∧ Normal K E :=
    exists_normal_finrank_minFac_of_maximal_notMem_bot hM hα
  have hE_ne : E ≠ ⊥ := fun hbot ↦
    hq.ne_one (by rw [← hfin_E, hbot, _root_.IntermediateField.finrank_bot])
  have : FiniteDimensional K E := FiniteDimensional.of_finrank_pos (hfin_E ▸ hq.pos)
  have hdvd_q : Module.finrank K K⟮α⟯ ∣ q :=
    hfin_E ▸ finrank_adjoin_dvd_of_ne_bot_of_maximal_notMem_bot hM hE_ne
  have hfin_eq_q : Module.finrank K K⟮α⟯ = q := ((hq.dvd_iff_eq h1lt.ne').mp hdvd_q).symm
  have hKα_eq_E : K⟮α⟯ = E := eq_of_le_of_finrank_eq
    (adjoin_le_of_ne_bot_of_maximal_notMem_bot hM hE_ne) (hfin_eq_q.trans hfin_E.symm)
  exact ⟨hfin_eq_q ▸ hq, hKα_eq_E ▸ hE_norm⟩

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `⊥` is maximal omitting a
separable `α : Ω`, then `[K⟮α⟯ : K]` is prime. -/
theorem prime_finrank_adjoin_of_maximal_notMem_bot_of_isSeparable {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥) (hα : IsSeparable K α) :
    (Module.finrank K K⟮α⟯).Prime :=
  (adjoin_eq_normal_minFac_of_maximal_notMem_bot hM hα).1

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `M` is maximal omitting an
element `α` separable over `M`, then `[M⟮α⟯ : M]` is prime. -/
theorem prime_finrank_adjoin_of_maximal_notMem_of_isSeparable {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M) (hα : IsSeparable M α) :
    (Module.finrank M M⟮α⟯).Prime :=
  prime_finrank_adjoin_of_maximal_notMem_bot_of_isSeparable
    (maximal_notMem_bot_of_maximal_notMem hM) hα

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `⊥` is maximal omitting a
separable `α : Ω`, then `K⟮α⟯ / K` is normal. -/
theorem normal_adjoin_of_maximal_notMem_bot_of_isSeparable {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥) (hα : IsSeparable K α) :
    Normal K K⟮α⟯ :=
  (adjoin_eq_normal_minFac_of_maximal_notMem_bot hM hα).2

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `M` is maximal omitting an
element `α` separable over `M`, then `M⟮α⟯ / M` is normal. -/
theorem normal_adjoin_of_maximal_notMem_of_isSeparable {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M) (hα : IsSeparable M α) :
    Normal M M⟮α⟯ :=
  normal_adjoin_of_maximal_notMem_bot_of_isSeparable
    (maximal_notMem_bot_of_maximal_notMem hM) hα

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `⊥` is maximal omitting a
separable `α : Ω`, then `K⟮α⟯ / K` is Galois. -/
theorem isGalois_adjoin_of_maximal_notMem_bot_of_isSeparable {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥) (hα : IsSeparable K α) :
    IsGalois K K⟮α⟯ := by
  have : PerfectField K := perfectField_of_maximal_notMem_bot_of_isSeparable hM hα
  have : Normal K K⟮α⟯ := normal_adjoin_of_maximal_notMem_bot_of_isSeparable hM hα
  exact ⟨⟩

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `M` is maximal omitting an
element `α` separable over `M`, then `M⟮α⟯ / M` is Galois. -/
theorem isGalois_adjoin_of_maximal_notMem_of_isSeparable {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M) (hα : IsSeparable M α) :
    IsGalois M M⟮α⟯ :=
  isGalois_adjoin_of_maximal_notMem_bot_of_isSeparable
    (maximal_notMem_bot_of_maximal_notMem hM) hα

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `⊥` is maximal omitting a
separable `α : Ω`, then `Gal(K⟮α⟯/K)` is cyclic. -/
theorem isCyclic_aut_adjoin_of_maximal_notMem_bot_of_isSeparable {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥) (hα : IsSeparable K α) :
    IsCyclic Gal(K⟮α⟯/K) := by
  have : Fact (Module.finrank K K⟮α⟯).Prime :=
    ⟨prime_finrank_adjoin_of_maximal_notMem_bot_of_isSeparable hM hα⟩
  have : IsGalois K K⟮α⟯ := isGalois_adjoin_of_maximal_notMem_bot_of_isSeparable hM hα
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  exact isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank K K⟮α⟯)

/-- Inside an algebraically closed algebraic extension `Ω / K`, if `M` is maximal omitting an
element `α` separable over `M`, then `Gal(M⟮α⟯/M)` is cyclic. -/
theorem isCyclic_aut_adjoin_of_maximal_notMem_of_isSeparable {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M) (hα : IsSeparable M α) :
    IsCyclic Gal(M⟮α⟯/M) :=
  isCyclic_aut_adjoin_of_maximal_notMem_bot_of_isSeparable
    (maximal_notMem_bot_of_maximal_notMem hM) hα

/-- **Quigley's prime-power degree theorem (base case)**: inside an algebraically closed algebraic
extension `Ω / K`, if `⊥` is maximal omitting a separable `α : Ω`, then every finite normal `N` of
`Ω / K` satisfies `[N : K] = [K⟮α⟯ : K] ^ k` for some `k : ℕ`. -/
theorem exists_finrank_eq_pow_of_maximal_notMem_bot_of_isSeparable {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) ⊥) (hα : IsSeparable K α)
    (N : IntermediateField K Ω) [FiniteDimensional K N] [Normal K N] :
    ∃ k : ℕ, Module.finrank K N = (Module.finrank K K⟮α⟯) ^ k := by
  have hq : (Module.finrank K K⟮α⟯).Prime :=
    prime_finrank_adjoin_of_maximal_notMem_bot_of_isSeparable hM hα
  have : Fact (Module.finrank K K⟮α⟯).Prime := ⟨hq⟩
  have : PerfectField K := perfectField_of_maximal_notMem_bot_of_isSeparable hM hα
  have : IsGalois K N := ⟨⟩
  have hPGroup : IsPGroup (Module.finrank K K⟮α⟯) Gal(N/K) :=
    hq.minFac_eq ▸ isPGroup_aut_of_maximal_notMem_bot_of_isSeparable hM hα N
  rw [← IsGalois.card_aut_eq_finrank K N]
  exact hPGroup.exists_card_eq

/-- **Quigley's prime-power degree theorem**: inside an algebraically closed algebraic extension
`Ω / K`, if `M` is maximal omitting an element `α` separable over `M`, then every finite normal `N`
of `Ω / M` satisfies `[N : M] = [M⟮α⟯ : M] ^ k` for some `k : ℕ`. -/
theorem exists_finrank_eq_pow_of_maximal_notMem_of_isSeparable {M : IntermediateField K Ω} {α : Ω}
    (hM : Maximal (fun E : IntermediateField K Ω ↦ α ∉ E) M) (hα : IsSeparable M α)
    (N : IntermediateField M Ω) [FiniteDimensional M N] [Normal M N] :
    ∃ k : ℕ, Module.finrank M N = (Module.finrank M M⟮α⟯) ^ k :=
  exists_finrank_eq_pow_of_maximal_notMem_bot_of_isSeparable
    (maximal_notMem_bot_of_maximal_notMem hM) hα N

end SeparableAndQuigley

section RationalRealizations

private lemma exists_root_sq_eq_nat_algClosure_rat (n : ℕ) :
    ∃ r : AlgebraicClosure ℚ, r ^ 2 = (n : AlgebraicClosure ℚ) := by
  have hdeg : ((Polynomial.X : Polynomial ℚ) ^ 2 - (n : Polynomial ℚ)).degree ≠ 0 := by
    rw [← Polynomial.C_eq_natCast, Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) _ hdeg
  exact ⟨r, by simpa only [map_sub, map_pow, Polynomial.aeval_X, map_natCast, sub_eq_zero] using hr⟩

private lemma notMem_bot_of_sq_eq_two_rat {r : AlgebraicClosure ℚ} (hr : r ^ 2 = 2) :
    r ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
  rw [← _root_.IntermediateField.adjoin_simple_eq_bot_iff,
    TauCeti.IntermediateField.adjoin_simple_eq_bot_iff_isSquare (a := (2 : ℚ))
      (by simpa using hr)]
  norm_num

/-- Concrete rational realization in `AlgebraicClosure ℚ`: there exist `r` with `r ^ 2 = 2` and
an intermediate field `M` of `AlgebraicClosure ℚ / ℚ` maximal omitting `r`, with `r` separable
over `M`, `[M⟮r⟯ : M]` prime, and `M⟮r⟯ / M` normal. -/
theorem exists_maximal_notMem_sq_eq_two_rat :
    ∃ (r : AlgebraicClosure ℚ) (M : IntermediateField ℚ (AlgebraicClosure ℚ)),
      r ^ 2 = 2 ∧ Maximal (fun E : IntermediateField ℚ (AlgebraicClosure ℚ) ↦ r ∉ E) M ∧
        IsSeparable M r ∧ (Module.finrank M M⟮r⟯).Prime ∧ Normal M M⟮r⟯ := by
  obtain ⟨r, hr⟩ := exists_root_sq_eq_nat_algClosure_rat 2
  have hr' : r ^ 2 = 2 := by simpa using hr
  obtain ⟨M, hM⟩ := exists_maximal_notMem_of_notMem_bot (notMem_bot_of_sq_eq_two_rat hr')
  have hsep : IsSeparable M r := Algebra.IsSeparable.isSeparable M r
  exact ⟨r, M, hr', hM, hsep, prime_finrank_adjoin_of_maximal_notMem_of_isSeparable hM hsep,
    normal_adjoin_of_maximal_notMem_of_isSeparable hM hsep⟩

/-- Non-maximality of `ℚ` inside `AlgebraicClosure ℚ`: for any `r` with `r ^ 2 = 2`, `r ∉ ⊥`
yet `⊥` is not maximal among intermediate fields of `AlgebraicClosure ℚ / ℚ` omitting `r`. -/
theorem not_maximal_notMem_bot_of_sq_eq_two_rat {r : AlgebraicClosure ℚ} (hr : r ^ 2 = 2) :
    r ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ∧
      ¬ Maximal (fun E : IntermediateField ℚ (AlgebraicClosure ℚ) ↦ r ∉ E) ⊥ := by
  refine ⟨notMem_bot_of_sq_eq_two_rat hr, fun hmax ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_root_sq_eq_nat_algClosure_rat 3
  have hr_alg : r ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 2 := by simpa using hr
  have hs_alg : s ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 3 := by simpa using hs
  have hfin_r : Module.finrank ℚ ℚ⟮r⟯ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr_alg (by norm_num)
  have hfin_s : Module.finrank ℚ ℚ⟮s⟯ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hs_alg (by norm_num)
  have hs_ne_bot : (ℚ⟮s⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, _root_.IntermediateField.finrank_bot] at hfin_s
    omega
  have : FiniteDimensional ℚ ℚ⟮s⟯ := FiniteDimensional.of_finrank_pos (by omega)
  have heq : (ℚ⟮r⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) = ℚ⟮s⟯ :=
    eq_of_le_of_finrank_eq (adjoin_le_of_ne_bot_of_maximal_notMem_bot hmax hs_ne_bot)
      (hfin_r.trans hfin_s.symm)
  have hnot_sq6 : ¬ IsSquare ((2 : ℚ) * 3) := by norm_num
  exact hnot_sq6 (TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq hr_alg hs_alg heq)

-- Sanity check: in the `AlgebraicClosure ℚ` realization, `[M⟮r⟯ : M] = 2`, and every finite normal
-- extension above `M` has degree a power of `2`.
example :
    ∃ (r : AlgebraicClosure ℚ) (M : IntermediateField ℚ (AlgebraicClosure ℚ)),
      Maximal (fun E : IntermediateField ℚ (AlgebraicClosure ℚ) ↦ r ∉ E) M ∧
        Module.finrank M M⟮r⟯ = 2 ∧
        ∀ (N : IntermediateField M (AlgebraicClosure ℚ)) [FiniteDimensional M N] [Normal M N],
          ∃ k : ℕ, Module.finrank M N = 2 ^ k := by
  obtain ⟨r, M, hr2, hM, hsep, -, -⟩ := exists_maximal_notMem_sq_eq_two_rat
  have hsq_mem : r ^ 2 ∈ M := by
    rw [hr2]
    exact ofNat_mem M 2
  have hfin : Module.finrank M M⟮r⟯ = 2 :=
    _root_.IntermediateField.finrank_adjoin_simple_eq_two_of_sq_mem_notMem M hsq_mem hM.prop
  refine ⟨r, M, hM, hfin, fun N _ _ ↦ ?_⟩
  simpa [hfin] using exists_finrank_eq_pow_of_maximal_notMem_of_isSeparable hM hsep N

end RationalRealizations

end PaperLib.IntermediateField
