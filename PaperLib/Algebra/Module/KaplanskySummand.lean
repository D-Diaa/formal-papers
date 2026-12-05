/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Kaplansky's Theorem for $\lambda$-Generated Direct Summands

This module develops the cardinality-bounded generation API (`IsCardGenerated`) for modules over
associative unital semirings and proves Kaplansky's theorem for arbitrary infinite cardinals
$\lambda \ge \aleph_0$, together with a sharpness counterexample at $\lambda = 1$:

1. **Cardinality-bounded module generation (`PaperLib.Algebra.Module.IsCardGenerated`)**:
   equivalent characterizations via $\le \lambda$-indexed generating families and free quotients,
   monotonicity in $\lambda$, identification of $\le \aleph_0$-generation with countable generation,
   inclusion of finitely generated modules, closure under surjective $R$-linear maps, isomorphisms,
   retracts, direct summands, and $\le \lambda$-indexed direct sums.
2. **Coordinate submodules and invariant extensions**: coordinate submodules `coordSubmodule`
   along an isomorphism `M ≃ₗ[R] ⨁ i, G i`, their lattice and support properties, support
   containment for $\le \lambda$-generated submodules, and the $\omega$-step invariant extension
   and successor-step splitting lemmas.
3. **Kaplansky's theorem (`PaperLib.Algebra.Module.kaplansky_lambda_summand_internal`,
   `PaperLib.Algebra.Module.kaplansky_lambda_summand_retract`,
   `PaperLib.Algebra.Module.kaplansky_countable_summand`)**: for any associative unital ring `R`
   and infinite cardinal $\lambda \ge \aleph_0$, every direct summand of a direct sum of
   $\le \lambda$-generated left `R`-modules is isomorphic to a direct sum of $\le \lambda$-generated
   left `R`-modules (and internally decomposes as such a direct sum).
4. **Sharpness at $\lambda = 1$**: over $\mathbb{Z}[\sqrt{-5}]$, the non-principal ideal
   $(2, 1 + \sqrt{-5})$ is a direct summand of $R \times R$ yet is not isomorphic to any direct
   sum of $\le 1$-generated modules.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Algebra.Module.IsCardGenerated`
- `PaperLib.Algebra.Module.coordSubmodule`
- `PaperLib.Algebra.Module.IsCoordInvariant`

## Main results

- `PaperLib.Algebra.Module.isCardGenerated_tfae`,
  `PaperLib.Algebra.Module.isCardGenerated_aleph0_iff_countable`,
  `PaperLib.Algebra.Module.IsCardGenerated.directSum`
- `PaperLib.Algebra.Module.exists_subset_coordSubmodule_of_isCardGenerated`
- `PaperLib.Algebra.Module.exists_invariant_extend`,
  `PaperLib.Algebra.Module.exists_step_split`
- `PaperLib.Algebra.Module.kaplansky_lambda_summand_internal`,
  `PaperLib.Algebra.Module.kaplansky_lambda_summand_retract`,
  `PaperLib.Algebra.Module.kaplansky_lambda_summand_prod`,
  `PaperLib.Algebra.Module.kaplansky_countable_summand`
- `PaperLib.Algebra.Module.not_nonempty_linearEquiv_directSum_one_generated_zsqrtd_neg_five`

## References

- I. Kaplansky, *Projective modules*, Ann. of Math. **68** (1958), 372–377, Theorem 1,
  doi:10.2307/1970252.

## Tags

Kaplansky theorem, projective modules, direct summand, countably generated, infinite cardinal
-/

public section

namespace PaperLib.Algebra.Module

open scoped Cardinal DirectSum

section CardGenerated

universe u v w v₁ v₂ ι

/-- A left `R`-semimodule `M` over an associative unital semiring `R` is **at most `lam`-generated**
(`IsCardGenerated R M lam`) if there exists a generating subset `S : Set M` of cardinality at most
`lam` (up to universe lifting). -/
@[expose] def IsCardGenerated (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M]
    [Module R M] (lam : Cardinal.{w}) : Prop :=
  ∃ S : Set M, Cardinal.lift.{w, v} #S ≤ Cardinal.lift.{v, w} lam ∧ Submodule.span R S = ⊤

/-- Definitional expansion of `IsCardGenerated`. -/
theorem isCardGenerated_def (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M]
    [Module R M] (lam : Cardinal.{w}) :
    IsCardGenerated R M lam =
      (∃ S : Set M, Cardinal.lift.{w, v} #S ≤ Cardinal.lift.{v, w} lam ∧
        Submodule.span R S = ⊤) :=
  rfl

private lemma card_finset_lt_aleph0 {α : Type*} (s : Finset α) :
    #(s : Set α) < Cardinal.aleph0 :=
  Cardinal.lt_aleph0_iff_finite.mpr (Finset.finite_toSet s).to_subtype

private lemma card_aleph0_le_lift {lam : Cardinal.{w}} (hlam : Cardinal.aleph0 ≤ lam) :
    (Cardinal.aleph0 : Cardinal.{max ι w}) ≤ Cardinal.lift.{ι, w} lam := by
  simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{ι}.mpr hlam

private lemma card_range_le_of_le {α : Type v₁} {β : Type v₂} {lam : Cardinal.{w}}
    (f : α → β) (hα : Cardinal.lift.{w, v₁} #α ≤ Cardinal.lift.{v₁, w} lam) :
    Cardinal.lift.{w, v₂} #(Set.range f) ≤ Cardinal.lift.{v₂, w} lam := by
  have h1 : Cardinal.lift.{max w v₁, v₂} #(Set.range f) ≤
      Cardinal.lift.{max v₂ w, v₁} #α := by
    simpa only [Cardinal.lift_lift] using
      Cardinal.lift_le.{w}.mpr (Cardinal.mk_range_le_lift (f := f))
  have h2 : Cardinal.lift.{max v₂ w, v₁} #α ≤ Cardinal.lift.{max v₁ v₂, w} lam := by
    simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{v₂}.mpr hα
  exact Cardinal.lift_le.{v₁, max v₂ w}.mp (by simpa only [Cardinal.lift_lift] using h1.trans h2)

private lemma card_sigma_le_of_le {J : Type ι} {S : J → Type v₁} {lam : Cardinal.{w}}
    (hlam : Cardinal.aleph0 ≤ lam)
    (hJ : Cardinal.lift.{w, ι} #J ≤ Cardinal.lift.{ι, w} lam)
    (hS : ∀ j : J, Cardinal.lift.{w, v₁} #(S j) ≤ Cardinal.lift.{v₁, w} lam) :
    Cardinal.lift.{w, max ι v₁} #(Σ j : J, S j) ≤ Cardinal.lift.{max ι v₁, w} lam := by
  rw [Cardinal.mk_sigma, Cardinal.lift_sum]
  have hsum : (Cardinal.sum fun j : J ↦ Cardinal.lift.{w, v₁} #(S j)) ≤
      Cardinal.sum fun _ : J ↦ Cardinal.lift.{v₁, w} lam := Cardinal.sum_le_sum _ _ hS
  rw [Cardinal.sum_const] at hsum
  have hJ' : Cardinal.lift.{max v₁ w, ι} #J ≤ Cardinal.lift.{max v₁ ι, w} lam := by
    simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{v₁}.mpr hJ
  have hmul :
      Cardinal.lift.{max v₁ w, ι} #J *
          Cardinal.lift.{ι, max v₁ w} (Cardinal.lift.{v₁, w} lam) ≤
        Cardinal.lift.{max v₁ ι, w} lam * Cardinal.lift.{max v₁ ι, w} lam :=
    mul_le_mul' hJ' (by simp only [Cardinal.lift_lift, le_rfl])
  rw [Cardinal.mul_eq_self (card_aleph0_le_lift hlam)] at hmul
  simpa only [Cardinal.lift_lift] using hsum.trans hmul

/-- Helper: a surjective `R`-linear map `(J →₀ R) →ₗ[R] M` from an arbitrary index universe yields
a generating subset of `M` bounded by `#J`. -/
theorem IsCardGenerated.of_exists_surjective {R : Type u} {M : Type v} {J : Type ι}
    [Semiring R] [AddCommMonoid M] [Module R M] {lam : Cardinal.{w}}
    (hJ : Cardinal.lift.{w, ι} #J ≤ Cardinal.lift.{ι, w} lam)
    (Φ : (J →₀ R) →ₗ[R] M) (hΦ : Function.Surjective Φ) :
    IsCardGenerated R M lam := by
  let g : J → M := fun j ↦ Φ (Finsupp.single j 1)
  refine ⟨Set.range g, card_range_le_of_le g hJ, eq_top_iff.mpr fun m _ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hΦ m
  have hc : c = c.sum (fun j r ↦ r • Finsupp.single j (1 : R)) := by ext j; simp
  rw [hc, map_finsuppSum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  dsimp only; rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Helper: a generating family `g : J → M` from an arbitrary index universe yields a surjective
`R`-linear map `(J →₀ R) →ₗ[R] M` and hence `IsCardGenerated R M lam`. -/
theorem IsCardGenerated.of_exists_fun {R : Type u} {M : Type v} {J : Type ι}
    [Semiring R] [AddCommMonoid M] [Module R M] {lam : Cardinal.{w}}
    (hJ : Cardinal.lift.{w, ι} #J ≤ Cardinal.lift.{ι, w} lam)
    (g : J → M) (hg : Submodule.span R (Set.range g) = ⊤) :
    IsCardGenerated R M lam :=
  IsCardGenerated.of_exists_surjective hJ (Finsupp.linearCombination R g) fun m ↦
    (by rw [Finsupp.range_linearCombination, hg]; trivial :
      m ∈ LinearMap.range (Finsupp.linearCombination R g))

/-- Equivalent characterizations of `≤ lam`-generated `R`-semimodules via generating subsets,
indexed generating families, and surjections from free semimodules `J →₀ R`. -/
theorem isCardGenerated_tfae (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M]
    [Module R M] (lam : Cardinal.{w}) :
    [IsCardGenerated R M lam,
     ∃ (J : Type v) (g : J → M),
       Cardinal.lift.{w, v} #J ≤ Cardinal.lift.{v, w} lam ∧ Submodule.span R (Set.range g) = ⊤,
     ∃ (J : Type v) (Φ : (J →₀ R) →ₗ[R] M),
       Cardinal.lift.{w, v} #J ≤ Cardinal.lift.{v, w} lam ∧ Function.Surjective Φ].TFAE := by
  tfae_have 1 → 2 := fun ⟨S, hS, hspan⟩ ↦
    ⟨S, Subtype.val, hS, by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hspan⟩
  tfae_have 2 → 3 := fun ⟨J, g, hJ, hspan⟩ ↦ ⟨J, Finsupp.linearCombination R g, hJ,
    fun m ↦ by rw [← LinearMap.mem_range, Finsupp.range_linearCombination, hspan]; trivial⟩
  tfae_have 3 → 1 := fun ⟨_, Φ, hJ, hΦ⟩ ↦ IsCardGenerated.of_exists_surjective hJ Φ hΦ
  tfae_finish

/-- Characterization of `IsCardGenerated R M lam` via `lam`-bounded indexed families. -/
theorem isCardGenerated_iff_exists_fun (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M]
    [Module R M] (lam : Cardinal.{w}) :
    IsCardGenerated R M lam ↔
      ∃ (J : Type v) (g : J → M),
        Cardinal.lift.{w, v} #J ≤ Cardinal.lift.{v, w} lam ∧ Submodule.span R (Set.range g) = ⊤ :=
  (isCardGenerated_tfae R M lam).out 1 2

/-- Characterization of `IsCardGenerated R M lam` via surjections from `J →₀ R`. -/
theorem isCardGenerated_iff_exists_surjective (R : Type u) (M : Type v) [Semiring R]
    [AddCommMonoid M] [Module R M] (lam : Cardinal.{w}) :
    IsCardGenerated R M lam ↔
      ∃ (J : Type v) (Φ : (J →₀ R) →ₗ[R] M),
        Cardinal.lift.{w, v} #J ≤ Cardinal.lift.{v, w} lam ∧ Function.Surjective Φ :=
  (isCardGenerated_tfae R M lam).out 1 3

/-- Monotonicity of `IsCardGenerated` in the cardinal bound. -/
theorem IsCardGenerated.mono {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module R M] {lam₁ lam₂ : Cardinal.{w}} (hle : lam₁ ≤ lam₂)
    (h : IsCardGenerated R M lam₁) : IsCardGenerated R M lam₂ :=
  let ⟨S, hS, hspan⟩ := h
  ⟨S, hS.trans (Cardinal.lift_le.mpr hle), hspan⟩

/-- Over any semiring `R`, `≤ ℵ₀`-generation coincides with countable generation. -/
theorem isCardGenerated_aleph0_iff_countable (R : Type u) (M : Type v) [Semiring R]
    [AddCommMonoid M] [Module R M] :
    IsCardGenerated R M (Cardinal.aleph0 : Cardinal.{w}) ↔
      ∃ S : Set M, S.Countable ∧ Submodule.span R S = ⊤ := by
  constructor
  · rintro ⟨S, hS, hspan⟩; refine ⟨S, ?_, hspan⟩
    rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
    exact Cardinal.lift_le.mp (by simpa only [Cardinal.lift_aleph0] using hS :
      Cardinal.lift.{w, v} #S ≤ Cardinal.lift.{w, v} (Cardinal.aleph0 : Cardinal.{v}))
  · rintro ⟨S, hS, hspan⟩
    exact ⟨S, by simpa only [Cardinal.lift_aleph0] using
      Cardinal.lift_le.{w}.mpr (Cardinal.mk_le_aleph0_iff.mpr hS.to_subtype), hspan⟩

/-- Every finitely generated left `R`-semimodule is `≤ lam`-generated for any infinite cardinal
`lam ≥ ℵ₀`. -/
theorem IsCardGenerated.of_finite {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module R M] [Module.Finite R M] {lam : Cardinal.{w}} (hlam : Cardinal.aleph0 ≤ lam) :
    IsCardGenerated R M lam := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  have h1 : Cardinal.lift.{w, 0} #(Fin n) ≤
      Cardinal.lift.{0, w} (Cardinal.aleph0 : Cardinal.{w}) := by
    have hfin : #(Fin n) < Cardinal.aleph0 := by simp [Cardinal.natCast_lt_aleph0]
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{w}.mpr hfin.le
  exact IsCardGenerated.of_exists_fun (h1.trans (Cardinal.lift_le.{0}.mpr hlam)) s hs

/-- `≤ lam`-generation is preserved under surjective `R`-linear maps. -/
theorem IsCardGenerated.map {R : Type u} {M : Type v₁} {N : Type v₂} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {lam : Cardinal.{w}}
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (hM : IsCardGenerated R M lam) :
    IsCardGenerated R N lam := by
  obtain ⟨S, hS, hspan⟩ := hM
  refine ⟨f '' S, ?_, ?_⟩
  · rw [Set.image_eq_range]; exact card_range_le_of_le (fun s : S ↦ f s.1) hS
  · rw [← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top]; exact hf

/-- `≤ lam`-generation is invariant under `R`-linear isomorphism. -/
theorem isCardGenerated_congr {R : Type u} {M : Type v₁} {N : Type v₂} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {lam : Cardinal.{w}}
    (e : M ≃ₗ[R] N) :
    IsCardGenerated R M lam ↔ IsCardGenerated R N lam :=
  ⟨fun h ↦ h.map e.toLinearMap e.surjective, fun h ↦ h.map e.symm.toLinearMap e.symm.surjective⟩

/-- Every retract of a `≤ lam`-generated left `R`-semimodule is `≤ lam`-generated. -/
theorem IsCardGenerated.of_retract {R : Type u} {M : Type v₁} {P : Type v₂} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P] {lam : Cardinal.{w}}
    (ι : P →ₗ[R] M) (π : M →ₗ[R] P) (hcomp : π.comp ι = LinearMap.id)
    (hM : IsCardGenerated R M lam) : IsCardGenerated R P lam :=
  hM.map π fun p ↦ ⟨ι p, by simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
    (LinearMap.congr_fun hcomp p)⟩

/-- Every internal direct summand of a `≤ lam`-generated left `R`-module over a ring `R` is
`≤ lam`-generated. -/
theorem IsCardGenerated.of_isCompl {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] {lam : Cardinal.{w}} {P Q : Submodule R M} (hPQ : IsCompl P Q)
    (hM : IsCardGenerated R M lam) : IsCardGenerated R P lam :=
  hM.map (P.projectionOnto Q hPQ) (Submodule.projectionOnto_surjective hPQ)

/-- A `≤ lam`-indexed direct sum of `≤ lam`-generated left `R`-semimodules is `≤ lam`-generated
whenever `lam ≥ ℵ₀` is infinite. -/
theorem IsCardGenerated.directSum {R : Type u} {J : Type ι} {G : J → Type v} [Semiring R]
    [∀ j, AddCommMonoid (G j)] [∀ j, Module R (G j)] {lam : Cardinal.{w}}
    (hlam : Cardinal.aleph0 ≤ lam)
    (hJ : Cardinal.lift.{w, ι} #J ≤ Cardinal.lift.{ι, w} lam)
    (hG : ∀ j : J, IsCardGenerated R (G j) lam) :
    IsCardGenerated R (⨁ j : J, G j) lam := by
  classical
  choose S hS hspan using hG
  refine IsCardGenerated.of_exists_fun (card_sigma_le_of_le hlam hJ hS)
    (fun p : (Σ j : J, S j) ↦ DirectSum.lof R J G p.1 p.2.1) ?_
  rw [Submodule.eq_top_iff']
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of j g =>
    have hg : g ∈ Submodule.span R (S j) := hspan j ▸ trivial
    induction hg using Submodule.span_induction with
    | mem s hs => exact Submodule.subset_span ⟨⟨j, ⟨s, hs⟩⟩, rfl⟩
    | zero => simp only [map_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => simp only [map_add]; exact add_mem hx hy
    | smul r _ _ hx => exact (DirectSum.lof R J G j).map_smul r _ ▸ Submodule.smul_mem _ r hx
  | add _ _ hx hy => exact add_mem hx hy

end CardGenerated

section CoordSubmodule

universe u ι v₁ v₂ w

variable {R : Type u} {I : Type ι} {G : I → Type v₁} {M : Type v₂}
  [Ring R] [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)] [AddCommGroup M] [Module R M]

/-- Given an `R`-linear isomorphism `eM : M ≃ₗ[R] ⨁ i, G i` and a subset `J : Set I`,
`coordSubmodule eM J` is the submodule of `M` consisting of elements whose coordinates outside `J`
vanish. -/
@[expose] def coordSubmodule (eM : M ≃ₗ[R] ⨁ i, G i) (J : Set I) : Submodule R M where
  carrier := {m : M | ∀ i, i ∉ J → eM m i = 0}
  zero_mem' i _ := by simp
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' r a ha i hi := by simp [DirectSum.smul_apply, ha i hi]

/-- An element `m` belongs to `coordSubmodule eM J` iff all coordinates of `eM m` outside `J`
vanish. -/
theorem mem_coordSubmodule_iff (eM : M ≃ₗ[R] ⨁ i, G i) (J : Set I) (m : M) :
    m ∈ coordSubmodule eM J ↔ ∀ i, i ∉ J → eM m i = 0 :=
  Iff.rfl

/-- An element `m` belongs to `coordSubmodule eM J` iff the support of `eM m` is contained in
`J`. -/
theorem mem_coordSubmodule_iff_support_subset [DecidableEq I]
    [∀ i (x : G i), Decidable (x ≠ 0)] (eM : M ≃ₗ[R] ⨁ i, G i) (J : Set I) (m : M) :
    m ∈ coordSubmodule eM J ↔ ↑(eM m).support ⊆ J := by
  simp only [mem_coordSubmodule_iff, Set.subset_def, Finset.mem_coe, DFinsupp.mem_support_iff,
    ne_eq]
  constructor
  · intro h i hi; by_contra hiJ; exact hi (h i hiJ)
  · intro h i hiJ; by_contra hne; exact hiJ (h i hne)

/-- Expresses `coordSubmodule eM J` as the preimage under `eM` of the supremum of coordinate
summands indexed by `J`. -/
theorem coordSubmodule_eq_iSup_comap [DecidableEq I]
    (eM : M ≃ₗ[R] ⨁ i, G i) (J : Set I) :
    coordSubmodule eM J =
      (⨆ i ∈ J, LinearMap.range (DirectSum.lof R I G i)).comap eM.toLinearMap := by
  classical
  apply le_antisymm
  · intro m hm
    rw [Submodule.mem_comap, LinearEquiv.coe_coe]
    have hsum : eM m = ∑ i ∈ (eM m).support, DirectSum.lof R I G i (eM m i) := by
      simpa only [DirectSum.lof_eq_of] using (DirectSum.sum_support_of (eM m)).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hiJ : i ∈ J := (mem_coordSubmodule_iff_support_subset eM J m).mp hm hi
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiJ ⟨eM m i, rfl⟩)
  · intro m hm
    rw [Submodule.mem_comap, LinearEquiv.coe_coe] at hm
    have hle : (⨆ i ∈ J, LinearMap.range (DirectSum.lof R I G i)) ≤
        (coordSubmodule eM J).map eM.toLinearMap := by
      refine iSup₂_le fun i hi ↦ ?_
      rintro _ ⟨g, rfl⟩
      refine ⟨eM.symm (DirectSum.lof R I G i g), ?_, eM.apply_symm_apply _⟩
      intro k hk
      simp only [LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, DirectSum.of_apply]
      split_ifs with hki
      · subst hki; exact False.elim (hk hi)
      · rfl
    obtain ⟨m', hm', hmm'⟩ := hle hm
    exact eM.injective hmm' ▸ hm'

/-- The coordinate submodule on the empty set is `⊥`. -/
@[simp]
theorem coordSubmodule_empty (eM : M ≃ₗ[R] ⨁ i, G i) :
    coordSubmodule eM ∅ = ⊥ := by
  ext m
  simp only [mem_coordSubmodule_iff, Set.mem_empty_iff_false, not_false_eq_true,
    forall_true_left, Submodule.mem_bot]
  constructor
  · intro h; apply eM.injective; ext i; simp [h i]
  · rintro rfl i; simp

/-- The coordinate submodule on `Set.univ` is `⊤`. -/
@[simp]
theorem coordSubmodule_univ (eM : M ≃ₗ[R] ⨁ i, G i) :
    coordSubmodule eM Set.univ = ⊤ := by
  ext m
  simp [mem_coordSubmodule_iff]

/-- Monotonicity of `coordSubmodule` with respect to subset inclusion. -/
theorem coordSubmodule_mono (eM : M ≃ₗ[R] ⨁ i, G i) {J₁ J₂ : Set I} (h : J₁ ⊆ J₂) :
    coordSubmodule eM J₁ ≤ coordSubmodule eM J₂ :=
  fun _ hm i hi ↦ hm i fun hi₁ ↦ hi (h hi₁)

/-- Arbitrary unions of coordinate subsets correspond to suprema of coordinate submodules. -/
theorem coordSubmodule_iUnion {α : Sort*} (eM : M ≃ₗ[R] ⨁ i, G i) (J : α → Set I) :
    coordSubmodule eM (⋃ a, J a) = ⨆ a, coordSubmodule eM (J a) := by
  classical
  apply le_antisymm
  · intro m hm
    have hm' : m ∈ (⨆ i ∈ ⋃ a, J a, LinearMap.range (DirectSum.lof R I G i)).comap
        eM.toLinearMap := by
      rwa [← coordSubmodule_eq_iSup_comap]
    rw [Submodule.mem_comap, LinearEquiv.coe_coe] at hm'
    have hle : (⨆ i ∈ ⋃ a, J a, LinearMap.range (DirectSum.lof R I G i)) ≤
        (⨆ a, coordSubmodule eM (J a)).map eM.toLinearMap := by
      refine iSup₂_le fun i hi ↦ ?_
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hi
      rintro _ ⟨g, rfl⟩
      refine ⟨eM.symm (DirectSum.lof R I G i g), ?_, eM.apply_symm_apply _⟩
      refine Submodule.mem_iSup_of_mem a fun k hk ↦ ?_
      simp only [LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, DirectSum.of_apply]
      split_ifs with hki
      · subst hki; exact False.elim (hk ha)
      · rfl
    obtain ⟨m', hm', hmm'⟩ := hle hm'
    exact eM.injective hmm' ▸ hm'
  · exact iSup_le fun a ↦ coordSubmodule_mono eM (Set.subset_iUnion J a)

/-- Binary unions of coordinate subsets correspond to joins of coordinate submodules. -/
theorem coordSubmodule_union (eM : M ≃ₗ[R] ⨁ i, G i) (J₁ J₂ : Set I) :
    coordSubmodule eM (J₁ ∪ J₂) = coordSubmodule eM J₁ ⊔ coordSubmodule eM J₂ := by
  have hun : J₁ ∪ J₂ = ⋃ b : Bool, cond b J₁ J₂ := by
    ext i; simp [Bool.exists_bool, or_comm]
  rw [hun, coordSubmodule_iUnion]
  refine le_antisymm (iSup_le fun b ↦ by cases b <;> [exact le_sup_right; exact le_sup_left]) ?_
  exact sup_le (le_iSup (fun b ↦ coordSubmodule eM (cond b J₁ J₂)) true)
    (le_iSup (fun b ↦ coordSubmodule eM (cond b J₁ J₂)) false)

/-- Disjoint coordinate subsets give disjoint coordinate submodules. -/
theorem disjoint_coordSubmodule (eM : M ≃ₗ[R] ⨁ i, G i) {J₁ J₂ : Set I}
    (h : Disjoint J₁ J₂) :
    Disjoint (coordSubmodule eM J₁) (coordSubmodule eM J₂) := by
  rw [Submodule.disjoint_def]
  intro m hm₁ hm₂
  apply eM.injective
  ext i
  simp only [map_zero, DirectSum.zero_apply]
  by_cases hi₁ : i ∈ J₁
  · exact hm₂ i (Set.disjoint_left.mp h hi₁)
  · exact hm₁ i hi₁

/-- Complementary coordinate subsets give complementary coordinate submodules of `M`. -/
theorem isCompl_coordSubmodule_compl (eM : M ≃ₗ[R] ⨁ i, G i) (J : Set I) :
    IsCompl (coordSubmodule eM J) (coordSubmodule eM Jᶜ) :=
  ⟨disjoint_coordSubmodule eM disjoint_compl_right, by
    rw [codisjoint_iff, ← coordSubmodule_union, Set.union_compl_self, coordSubmodule_univ]⟩

/-- Canonical `R`-linear isomorphism between `coordSubmodule eM J` and `⨁ j : J, G j.val`. -/
noncomputable def coordSubmoduleEquiv [DecidableEq I] (eM : M ≃ₗ[R] ⨁ i, G i) (J : Set I) :
    coordSubmodule eM J ≃ₗ[R] ⨁ j : J, G j.val := by
  classical
  let toDSFull : (⨁ i, G i) →ₗ[R] ⨁ j : J, G j.val :=
    DirectSum.toModule R I (⨁ j : J, G j.val) fun i ↦
      if hi : i ∈ J then DirectSum.lof R J (fun j : J ↦ G j.val) ⟨i, hi⟩ else 0
  let toDS : coordSubmodule eM J →ₗ[R] ⨁ j : J, G j.val :=
    toDSFull.comp (eM.toLinearMap.comp (coordSubmodule eM J).subtype)
  let fromDSFull : (⨁ j : J, G j.val) →ₗ[R] ⨁ i, G i :=
    DirectSum.toModule R J (⨁ i, G i) fun j ↦ DirectSum.lof R I G j.val
  let fromDS : (⨁ j : J, G j.val) →ₗ[R] coordSubmodule eM J :=
    LinearMap.codRestrict (coordSubmodule eM J) (eM.symm.toLinearMap.comp fromDSFull) fun y ↦ by
      induction y using DirectSum.induction_on with
      | zero => simp
      | of j g =>
        intro k hk
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, fromDSFull,
          LinearEquiv.apply_symm_apply]
        rw [← DirectSum.lof_eq_of (R := R) J (fun j : J ↦ G j.val) j, DirectSum.toModule_lof,
          DirectSum.lof_eq_of, DirectSum.of_apply]
        split_ifs with hjk
        · subst hjk; exact False.elim (hk j.property)
        · rfl
      | add _ _ hx hy => simpa only [map_add] using (coordSubmodule eM J).add_mem hx hy
  refine LinearEquiv.ofLinearMap toDS fromDS ?_ ?_
  · ext j g
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toDS, fromDS, LinearMap.codRestrict_apply,
      Submodule.coe_subtype, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, fromDSFull,
      DirectSum.toModule_lof, toDSFull, j.property, ↓reduceDIte]
  · apply LinearMap.ext; rintro ⟨m, hm⟩; ext1
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toDS, fromDS, LinearMap.codRestrict_apply,
      Submodule.coe_subtype, LinearEquiv.coe_coe]
    apply eM.injective
    simp only [LinearEquiv.apply_symm_apply]
    have hsum : eM m = ∑ i ∈ (eM m).support, DirectSum.lof R I G i (eM m i) := by
      simpa only [DirectSum.lof_eq_of] using (DirectSum.sum_support_of (eM m)).symm
    conv_lhs => rhs; rhs; rw [hsum]
    simp only [map_sum]
    conv_rhs => rw [hsum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiJ : i ∈ J := (mem_coordSubmodule_iff_support_subset eM J m).mp hm hi
    simp only [toDSFull, fromDSFull, DirectSum.toModule_lof, hiJ, ↓reduceDIte]

/-- Support containment: every `≤ lam`-generated submodule `C` of `M` is contained in
`coordSubmodule eM T` for some subset `T : Set I` of cardinality at most `lam` (when `lam ≥ ℵ₀`). -/
theorem exists_subset_coordSubmodule_of_isCardGenerated
    (eM : M ≃ₗ[R] ⨁ i, G i) {lam : Cardinal.{w}} (hlam : Cardinal.aleph0 ≤ lam)
    (C : Submodule R M) (hC : IsCardGenerated R C lam) :
    ∃ T : Set I, Cardinal.lift.{w, ι} #T ≤ Cardinal.lift.{ι, w} lam ∧
      C ≤ coordSubmodule eM T := by
  classical
  obtain ⟨S, hS, hspan⟩ := hC
  let f : (Σ s : S, ↥((eM s.1.1).support : Set I)) → I := fun p ↦ p.2.1
  let T : Set I := Set.range f
  have hT_eq : T = ⋃ s : S, ↑(eM s.1.1).support := by
    ext i; simp [T, f]
  refine ⟨T, ?_, ?_⟩
  · refine card_range_le_of_le f (card_sigma_le_of_le hlam hS fun s ↦ ?_)
    have h1 : Cardinal.lift.{w, ι} #(↥((eM s.1.1).support : Set I)) ≤
        Cardinal.lift.{ι, w} (Cardinal.aleph0 : Cardinal.{w}) := by
      simpa only [Cardinal.lift_aleph0] using
        Cardinal.lift_le.{w}.mpr (card_finset_lt_aleph0 _).le
    exact h1.trans (Cardinal.lift_le.{ι}.mpr hlam)
  · rw [hT_eq]
    have hmem : ∀ x : C, x ∈ Submodule.span R S →
        x.1 ∈ coordSubmodule eM (⋃ s : S, ↑(eM s.1.1).support) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem s hs =>
        rw [mem_coordSubmodule_iff_support_subset]
        intro i hi
        exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hi⟩
      | zero => exact zero_mem _
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | smul r _ _ ha => exact Submodule.smul_mem _ r ha
    intro c hc
    exact hmem ⟨c, hc⟩ (by rw [hspan]; trivial)

end CoordSubmodule

section InvariantExtension

universe u ι v₁ v₂ w

variable {R : Type u} {I : Type ι} {G : I → Type v₁} {M : Type v₂}
  [Ring R] [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)] [AddCommGroup M] [Module R M]

private lemma projection_mem {P Q : Submodule R M} (hPQ : IsCompl P Q) (x : M) :
    P.projection Q hPQ x ∈ P :=
  Submodule.coe_projectionOnto_apply hPQ x ▸ (P.projectionOnto Q hPQ x).2

private lemma projection_add_symm {P Q : Submodule R M} (hPQ : IsCompl P Q) (x : M) :
    P.projection Q hPQ x + Q.projection P hPQ.symm x = x := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp (hPQ.codisjoint.eq_top ▸ trivial : x ∈ P ⊔ Q)
  simp only [map_add, Submodule.projection_apply_left hPQ ⟨p, hp⟩,
    Submodule.projection_apply_right hPQ ⟨q, hq⟩, add_zero,
    Submodule.projection_apply_right hPQ.symm ⟨p, hp⟩,
    Submodule.projection_apply_left hPQ.symm ⟨q, hq⟩, zero_add]

private lemma isCompl_range_ker_of_comp {X Y : Type*} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (ι : Y →ₗ[R] X) (σ : X →ₗ[R] Y)
    (hcomp : σ.comp ι = LinearMap.id) :
    IsCompl (LinearMap.range ι) (LinearMap.ker σ) := by
  rw [isCompl_iff]; constructor
  · rw [Submodule.disjoint_def]; rintro _ ⟨y, rfl⟩ hy
    rw [LinearMap.mem_ker] at hy
    have hy0 : y = 0 := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, hy] using
        (LinearMap.congr_fun hcomp y).symm
    simp [hy0]
  · rw [codisjoint_iff, Submodule.eq_top_iff']; intro x
    rw [(add_sub_cancel (ι (σ x)) x).symm]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨σ x, rfl⟩) (Submodule.mem_sup_right ?_)
    rw [LinearMap.mem_ker, map_sub]
    have hider : σ (ι (σ x)) = σ x := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hcomp (σ x)
    rw [hider, sub_self]

private def submoduleComapSubtypeEquiv {S T : Submodule R M} (h : S ≤ T) :
    S.comap T.subtype ≃ₗ[R] S where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma isCompl_comap_subtype {A B C : Submodule R M}
    (hAB : Disjoint A B) (hsup : A ⊔ B = C) :
    IsCompl (A.comap C.subtype) (B.comap C.subtype) := by
  rw [isCompl_iff]; constructor
  · rw [Submodule.disjoint_def]; rintro ⟨a, _⟩ haA haB; ext1
    exact (Submodule.disjoint_def.mp hAB) a haA haB
  · rw [codisjoint_iff, Submodule.eq_top_iff']; rintro ⟨a, ha⟩
    obtain ⟨a₀, ha₀, b, hb, hab⟩ := Submodule.mem_sup.mp (hsup ▸ ha)
    have heq : (⟨a, ha⟩ : C) =
        ⟨a₀, hsup ▸ Submodule.mem_sup_left ha₀⟩ + ⟨b, hsup ▸ Submodule.mem_sup_right hb⟩ :=
      Subtype.ext hab.symm
    exact heq ▸ Submodule.add_mem _ (Submodule.mem_sup_left ha₀) (Submodule.mem_sup_right hb)

/-- A coordinate subset `J : Set I` is **`(P, Q)`-invariant** (`IsCoordInvariant eM hPQ J`) if
the projection onto `P` along `Q` preserves `coordSubmodule eM J`. -/
@[expose] def IsCoordInvariant (eM : M ≃ₗ[R] ⨁ i, G i) {P Q : Submodule R M}
    (hPQ : IsCompl P Q) (J : Set I) : Prop :=
  ∀ m ∈ coordSubmodule eM J, P.projection Q hPQ m ∈ coordSubmodule eM J

/-- Definitional expansion of `IsCoordInvariant`. -/
theorem isCoordInvariant_def (eM : M ≃ₗ[R] ⨁ i, G i) {P Q : Submodule R M}
    (hPQ : IsCompl P Q) (J : Set I) :
    IsCoordInvariant eM hPQ J =
      (∀ m ∈ coordSubmodule eM J, P.projection Q hPQ m ∈ coordSubmodule eM J) :=
  rfl

/-- `J` is `(P, Q)`-invariant if and only if the complementary projection onto `Q` along `P`
preserves `coordSubmodule eM J`. -/
theorem isCoordInvariant_iff_projQ (eM : M ≃ₗ[R] ⨁ i, G i) {P Q : Submodule R M}
    (hPQ : IsCompl P Q) (J : Set I) :
    IsCoordInvariant eM hPQ J ↔
      ∀ m ∈ coordSubmodule eM J, Q.projection P hPQ.symm m ∈ coordSubmodule eM J :=
  ⟨fun h m hm ↦ (eq_sub_of_add_eq' (projection_add_symm hPQ m)).symm ▸
      (coordSubmodule eM J).sub_mem hm (h m hm),
    fun h m hm ↦ (eq_sub_of_add_eq (projection_add_symm hPQ m)).symm ▸
      (coordSubmodule eM J).sub_mem hm (h m hm)⟩

/-- The empty coordinate subset is `(P, Q)`-invariant. -/
theorem isCoordInvariant_empty (eM : M ≃ₗ[R] ⨁ i, G i) {P Q : Submodule R M}
    (hPQ : IsCompl P Q) : IsCoordInvariant eM hPQ ∅ := fun m hm ↦ by
  rw [coordSubmodule_empty, Submodule.mem_bot] at hm ⊢; rw [hm, map_zero]

/-- Arbitrary unions of `(P, Q)`-invariant coordinate subsets are `(P, Q)`-invariant. -/
theorem isCoordInvariant_iUnion {α : Sort*} (eM : M ≃ₗ[R] ⨁ i, G i) {P Q : Submodule R M}
    (hPQ : IsCompl P Q) (J : α → Set I) (hJ : ∀ a, IsCoordInvariant eM hPQ (J a)) :
    IsCoordInvariant eM hPQ (⋃ a, J a) := by
  have hle : coordSubmodule eM (⋃ a, J a) ≤
      (coordSubmodule eM (⋃ a, J a)).comap (P.projection Q hPQ) := by
    rw [coordSubmodule_iUnion]
    exact iSup_le fun a m hm ↦ Submodule.mem_iSup_of_mem a (hJ a m hm)
  exact fun m hm ↦ hle hm

private lemma card_union_le_of_le {A B : Set I} {lam : Cardinal.{w}}
    (hlam : Cardinal.aleph0 ≤ lam)
    (hA : Cardinal.lift.{w, ι} #A ≤ Cardinal.lift.{ι, w} lam)
    (hB : Cardinal.lift.{w, ι} #B ≤ Cardinal.lift.{ι, w} lam) :
    Cardinal.lift.{w, ι} #(A ∪ B : Set I) ≤ Cardinal.lift.{ι, w} lam := by
  have hunion : Cardinal.lift.{w, ι} #(A ∪ B : Set I) ≤
      Cardinal.lift.{w, ι} #A + Cardinal.lift.{w, ι} #B := by
    simpa only [Cardinal.lift_add] using Cardinal.lift_le.{w}.mpr (Cardinal.mk_union_le A B)
  have h2le : (2 : Cardinal.{max ι w}) ≤ Cardinal.lift.{ι, w} lam :=
    (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ Cardinal.aleph0) :
      (2 : Cardinal.{max ι w}) ≤ Cardinal.aleph0).trans (card_aleph0_le_lift hlam)
  have hmul : 2 * Cardinal.lift.{ι, w} lam ≤
      Cardinal.lift.{ι, w} lam * Cardinal.lift.{ι, w} lam := mul_le_mul' h2le le_rfl
  rw [Cardinal.mul_eq_self (card_aleph0_le_lift hlam)] at hmul
  exact hunion.trans ((add_le_add hA hB).trans ((two_mul _).symm.trans_le hmul))

/-- **Invariant extension lemma**: given a `(P, Q)`-invariant coordinate subset `J₀ : Set I`
and an element `x : M`, there exists `ΔJ ⊆ J₀ᶜ` with `#ΔJ ≤ lam` such that `x ∈ M(J₀ ∪ ΔJ)`
and `J₀ ∪ ΔJ` is `(P, Q)`-invariant. -/
theorem exists_invariant_extend {lam : Cardinal.{w}} (hlam : Cardinal.aleph0 ≤ lam)
    (hG : ∀ i : I, IsCardGenerated R (G i) lam)
    (eM : M ≃ₗ[R] ⨁ i, G i) {P Q : Submodule R M} (hPQ : IsCompl P Q)
    {J₀ : Set I} (hJ₀ : IsCoordInvariant eM hPQ J₀) (x : M) :
    ∃ ΔJ : Set I, ΔJ ⊆ J₀ᶜ ∧
      Cardinal.lift.{w, ι} #ΔJ ≤ Cardinal.lift.{ι, w} lam ∧
      x ∈ coordSubmodule eM (J₀ ∪ ΔJ) ∧
      IsCoordInvariant eM hPQ (J₀ ∪ ΔJ) := by
  classical
  let A₀ : Submodule R M := coordSubmodule eM J₀
  let B₀ : Submodule R M := coordSubmodule eM J₀ᶜ
  have hAB : IsCompl A₀ B₀ := isCompl_coordSubmodule_compl eM J₀
  let πB₀ : M →ₗ[R] M := B₀.projection A₀ hAB.symm
  let πP : M →ₗ[R] M := P.projection Q hPQ
  let K₀ : Set I := ↑(eM (πB₀ x)).support
  have hK₀_sub : K₀ ⊆ J₀ᶜ :=
    (mem_coordSubmodule_iff_support_subset eM J₀ᶜ (πB₀ x)).mp (projection_mem hAB.symm x)
  have hK₀_card : Cardinal.lift.{w, ι} #K₀ ≤ Cardinal.lift.{ι, w} lam :=
    (by simpa only [Cardinal.lift_aleph0] using
      Cardinal.lift_le.{w}.mpr (card_finset_lt_aleph0 _).le :
        Cardinal.lift.{w, ι} #K₀ ≤ Cardinal.lift.{ι, w} (Cardinal.aleph0 : Cardinal.{w})).trans
      (Cardinal.lift_le.{ι}.mpr hlam)
  have hstep : ∀ S : {S : Set I // S ⊆ J₀ᶜ ∧ Cardinal.lift.{w, ι} #S ≤ Cardinal.lift.{ι, w} lam},
      ∃ S' : {S : Set I // S ⊆ J₀ᶜ ∧ Cardinal.lift.{w, ι} #S ≤ Cardinal.lift.{ι, w} lam},
        ∀ z ∈ coordSubmodule eM S.1, πB₀ (πP z) ∈ coordSubmodule eM S'.1 := by
    rintro ⟨S, hS_sub, hS_card⟩
    have hMS_gen : IsCardGenerated R (coordSubmodule eM S) lam :=
      (isCardGenerated_congr (coordSubmoduleEquiv eM S)).mpr
        (IsCardGenerated.directSum hlam hS_card fun j ↦ hG j.1)
    let C : Submodule R M := (coordSubmodule eM S).map (πB₀.comp πP)
    let fC : coordSubmodule eM S →ₗ[R] C :=
      ((πB₀.comp πP).comp (coordSubmodule eM S).subtype).codRestrict C fun z ↦ ⟨z.1, z.2, rfl⟩
    obtain ⟨T, hT_card, hCT⟩ := exists_subset_coordSubmodule_of_isCardGenerated eM hlam C
      (hMS_gen.map fC fun ⟨_, z, hz, rfl⟩ ↦ ⟨⟨z, hz⟩, rfl⟩)
    have hTJ_card : Cardinal.lift.{w, ι} #(T ∩ J₀ᶜ : Set I) ≤ Cardinal.lift.{ι, w} lam :=
      (Cardinal.lift_le.{w}.mpr (Cardinal.mk_le_mk_of_subset Set.inter_subset_left)).trans hT_card
    refine ⟨⟨S ∪ (T ∩ J₀ᶜ), Set.union_subset hS_sub Set.inter_subset_right,
      card_union_le_of_le hlam hS_card hTJ_card⟩, fun z hz i hi ↦ ?_⟩
    by_cases hiJ : i ∈ J₀ᶜ
    · exact hCT ⟨z, hz, rfl⟩ i fun h ↦ hi (Or.inr ⟨h, hiJ⟩)
    · exact projection_mem hAB.symm (πP z) i hiJ
  choose stepFn hstepFn using hstep
  let K : ℕ → {S : Set I // S ⊆ J₀ᶜ ∧ Cardinal.lift.{w, ι} #S ≤ Cardinal.lift.{ι, w} lam} :=
    Nat.rec ⟨K₀, hK₀_sub, hK₀_card⟩ fun _ cur ↦ stepFn cur
  let fΔ : (Σ n : ℕ, ↥(K n).1) → I := fun p ↦ p.2.1
  let ΔJ : Set I := Set.range fΔ
  have hΔ_eq : ΔJ = ⋃ n : ℕ, (K n).1 := by ext i; simp [ΔJ, fΔ]
  refine ⟨ΔJ, hΔ_eq ▸ Set.iUnion_subset fun n ↦ (K n).2.1,
    card_range_le_of_le fΔ (card_sigma_le_of_le hlam
      (by simpa only [Cardinal.lift_aleph0, Cardinal.mk_nat] using Cardinal.lift_le.{0}.mpr hlam)
      fun n ↦ (K n).2.2), ?_, ?_⟩
  · rw [hΔ_eq, ← projection_add_symm hAB x, coordSubmodule_union]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (projection_mem hAB x))
      (Submodule.mem_sup_right (coordSubmodule_mono eM (Set.subset_iUnion (fun n ↦ (K n).1) 0) ?_))
    exact (mem_coordSubmodule_iff_support_subset eM K₀ (πB₀ x)).mpr Set.Subset.rfl
  · rw [hΔ_eq]
    have hle : coordSubmodule eM (J₀ ∪ ⋃ n : ℕ, (K n).1) ≤
        (coordSubmodule eM (J₀ ∪ ⋃ n : ℕ, (K n).1)).comap πP := by
      rw [coordSubmodule_union, coordSubmodule_iUnion]
      refine sup_le (fun a ha ↦ Submodule.mem_sup_left (hJ₀ a ha)) (iSup_le fun n z hz ↦ ?_)
      rw [Submodule.mem_comap, ← projection_add_symm hAB (πP z)]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (projection_mem hAB _))
        (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (n + 1) (hstepFn (K n) z hz)))
    exact fun m hm ↦ hle hm

private lemma exists_invariant_proj_split {A₀ A₁ P Q : Submodule R M}
    (hPQ : IsCompl P Q) (hA₀₁ : A₀ ≤ A₁) (ρM : A₁ →ₗ[R] M)
    (hρM_mem : ∀ a : A₁, ρM a ∈ A₀)
    (hρM_self : ∀ (a : M) (_ha₀ : a ∈ A₀) (ha₁ : a ∈ A₁), ρM ⟨a, ha₁⟩ = a)
    (hP_inv : ∀ a ∈ A₀, P.projection Q hPQ a ∈ A₀) :
    ∃ K' : Submodule R M,
      K' ≤ A₁ ⊓ P ∧ Disjoint (A₀ ⊓ P) K' ∧ (A₀ ⊓ P) ⊔ K' = A₁ ⊓ P := by
  let σ : ↥(A₁ ⊓ P) →ₗ[R] ↥(A₀ ⊓ P) :=
    { toFun := fun p ↦ ⟨P.projection Q hPQ (ρM ⟨p.1, p.2.1⟩), hP_inv _ (hρM_mem _),
        projection_mem hPQ _⟩
      map_add' := fun x y ↦ by
        ext1
        change P.projection Q hPQ (ρM (⟨x.1, x.2.1⟩ + ⟨y.1, y.2.1⟩)) =
          P.projection Q hPQ (ρM ⟨x.1, x.2.1⟩) + P.projection Q hPQ (ρM ⟨y.1, y.2.1⟩)
        rw [map_add, map_add]
      map_smul' := fun r x ↦ by
        ext1
        change P.projection Q hPQ (ρM (r • ⟨x.1, x.2.1⟩)) =
          r • P.projection Q hPQ (ρM ⟨x.1, x.2.1⟩)
        rw [map_smul, map_smul] }
  let ισ : ↥(A₀ ⊓ P) →ₗ[R] ↥(A₁ ⊓ P) := Submodule.inclusion (inf_le_inf_right P hA₀₁)
  have hcomp : σ.comp ισ = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨p, hp₀, hpP⟩; ext1
    simp only [LinearMap.comp_apply, LinearMap.id_apply, σ, ισ, LinearMap.coe_mk,
      AddHom.coe_mk, Submodule.coe_inclusion]
    rw [hρM_self p hp₀ (hA₀₁ hp₀)]
    exact Submodule.projection_apply_left hPQ ⟨p, hpP⟩
  have hcompl := isCompl_range_ker_of_comp ισ σ hcomp
  let K' : Submodule R M := (LinearMap.ker σ).map (A₁ ⊓ P).subtype
  have hK'_le : K' ≤ A₁ ⊓ P := Submodule.map_subtype_le _ _
  refine ⟨K', hK'_le, ?_, le_antisymm (sup_le (inf_le_inf_right P hA₀₁) hK'_le) ?_⟩
  · rw [Submodule.disjoint_def]; rintro m hm ⟨k, hk, rfl⟩
    exact congrArg Subtype.val
      ((Submodule.disjoint_def.mp hcompl.disjoint) _ ⟨⟨k.1, hm⟩, rfl⟩ hk)
  · intro m hm
    have htop : (⟨m, hm⟩ : ↥(A₁ ⊓ P)) ∈ LinearMap.range ισ ⊔ LinearMap.ker σ :=
      hcompl.codisjoint.eq_top ▸ trivial
    obtain ⟨_, ⟨⟨p, hp⟩, rfl⟩, k, hk, hsum⟩ := Submodule.mem_sup.mp htop
    have heq : m = p + k.1 := (congrArg Subtype.val hsum).symm
    exact heq ▸ Submodule.add_mem _ (Submodule.mem_sup_left hp)
      (Submodule.mem_sup_right ⟨k, hk, rfl⟩)

private lemma inf_sup_inf_eq_of_isCoordInvariant (eM : M ≃ₗ[R] ⨁ i, G i)
    {P Q : Submodule R M} (hPQ : IsCompl P Q) {J : Set I} (hJ : IsCoordInvariant eM hPQ J) :
    coordSubmodule eM J = (coordSubmodule eM J ⊓ P) ⊔ (coordSubmodule eM J ⊓ Q) := by
  refine le_antisymm (fun a ha ↦ ?_) (sup_le inf_le_left inf_le_left)
  rw [← projection_add_symm hPQ a]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hJ a ha, projection_mem hPQ a⟩)
    (Submodule.mem_sup_right ⟨(isCoordInvariant_iff_projQ eM hPQ J).mp hJ a ha,
      projection_mem hPQ.symm a⟩)

/-- **Successor-step splitting lemma**: if `J₀` and `ΔJ` are disjoint with `#ΔJ ≤ lam` and both
`J₀` and `J₀ ∪ ΔJ` are `(P, Q)`-invariant, then `(M(J₀) ∩ P)` admits a `≤ lam`-generated complement
`K` inside `(M(J₀ ∪ ΔJ) ∩ P)`. -/
theorem exists_step_split {lam : Cardinal.{w}} (hlam : Cardinal.aleph0 ≤ lam)
    (hG : ∀ i : I, IsCardGenerated R (G i) lam)
    (eM : M ≃ₗ[R] ⨁ i, G i) {P Q : Submodule R M} (hPQ : IsCompl P Q)
    {J₀ ΔJ : Set I} (hdisj : Disjoint J₀ ΔJ)
    (hΔJ : Cardinal.lift.{w, ι} #ΔJ ≤ Cardinal.lift.{ι, w} lam)
    (hJ₀ : IsCoordInvariant eM hPQ J₀) (hJ₁ : IsCoordInvariant eM hPQ (J₀ ∪ ΔJ)) :
    ∃ K : Submodule R P,
      IsCardGenerated R K lam ∧
      Disjoint ((coordSubmodule eM J₀).comap P.subtype) K ∧
      (coordSubmodule eM J₀).comap P.subtype ⊔ K =
        (coordSubmodule eM (J₀ ∪ ΔJ)).comap P.subtype := by
  classical
  let A₀ : Submodule R M := coordSubmodule eM J₀
  let B : Submodule R M := coordSubmodule eM ΔJ
  let A₁ : Submodule R M := coordSubmodule eM (J₀ ∪ ΔJ)
  have hA₀₁ : A₀ ≤ A₁ := coordSubmodule_mono eM Set.subset_union_left
  have hA₁_eq : A₁ = A₀ ⊔ B := coordSubmodule_union eM J₀ ΔJ
  let A₀' : Submodule R A₁ := A₀.comap A₁.subtype
  let B' : Submodule R A₁ := B.comap A₁.subtype
  have hA₀'B' : IsCompl A₀' B' :=
    isCompl_comap_subtype (disjoint_coordSubmodule eM hdisj) hA₁_eq.symm
  let ρM : A₁ →ₗ[R] M := A₁.subtype.comp (A₀'.subtype.comp (A₀'.projectionOnto B' hA₀'B'))
  have hρM_mem : ∀ a : A₁, ρM a ∈ A₀ := fun a ↦ (A₀'.projectionOnto B' hA₀'B' a).2
  have hρM_self : ∀ (a : M) (ha₀ : a ∈ A₀) (ha₁ : a ∈ A₁), ρM ⟨a, ha₁⟩ = a := fun a ha₀ ha₁ ↦
    congrArg Subtype.val (congrArg Subtype.val
      (Submodule.projectionOnto_apply_left hA₀'B' ⟨⟨a, ha₁⟩, ha₀⟩))
  obtain ⟨K', hK'_le, hK'_disj, hK'_sup⟩ :=
    exists_invariant_proj_split hPQ hA₀₁ ρM hρM_mem hρM_self hJ₀
  obtain ⟨L', hL'_le, hL'_disj, hL'_sup⟩ :=
    exists_invariant_proj_split hPQ.symm hA₀₁ ρM hρM_mem hρM_self
      ((isCoordInvariant_iff_projQ eM hPQ J₀).mp hJ₀)
  have hA₀_decomp : A₀ = (A₀ ⊓ P) ⊔ (A₀ ⊓ Q) := inf_sup_inf_eq_of_isCoordInvariant eM hPQ hJ₀
  have hA₁_decomp : A₁ = (A₁ ⊓ P) ⊔ (A₁ ⊓ Q) := inf_sup_inf_eq_of_isCoordInvariant eM hPQ hJ₁
  have hA₀KL_sup : A₀ ⊔ (K' ⊔ L') = A₁ := calc
    A₀ ⊔ (K' ⊔ L') = ((A₀ ⊓ P) ⊔ (A₀ ⊓ Q)) ⊔ (K' ⊔ L') := by nth_rw 1 [hA₀_decomp]
    _ = ((A₀ ⊓ P) ⊔ K') ⊔ ((A₀ ⊓ Q) ⊔ L') := by ac_rfl
    _ = (A₁ ⊓ P) ⊔ (A₁ ⊓ Q) := by rw [hK'_sup, hL'_sup]
    _ = A₁ := hA₁_decomp.symm
  have hA₀KL_disj : Disjoint A₀ (K' ⊔ L') := by
    rw [Submodule.disjoint_def]
    intro a ha haKL
    obtain ⟨k, hk, l, hl, hkl⟩ := Submodule.mem_sup.mp haKL
    have hkP : k ∈ P := (hK'_le hk).2
    have hlQ : l ∈ Q := (hL'_le hl).2
    have hpa : P.projection Q hPQ a = k := by
      rw [← hkl, map_add, Submodule.projection_apply_left hPQ ⟨k, hkP⟩,
        Submodule.projection_apply_right hPQ ⟨l, hlQ⟩, add_zero]
    have hqa : Q.projection P hPQ.symm a = l := by
      rw [← hkl, map_add, Submodule.projection_apply_right hPQ.symm ⟨k, hkP⟩,
        Submodule.projection_apply_left hPQ.symm ⟨l, hlQ⟩, zero_add]
    have hk0 : k = 0 := (Submodule.disjoint_def.mp hK'_disj) k ⟨hpa ▸ hJ₀ a ha, hkP⟩ hk
    have hl0 : l = 0 := (Submodule.disjoint_def.mp hL'_disj) l
      ⟨hqa ▸ (isCoordInvariant_iff_projQ eM hPQ J₀).mp hJ₀ a ha, hlQ⟩ hl
    rw [← hkl, hk0, hl0, add_zero]
  have hKL_le_A₁ : K' ⊔ L' ≤ A₁ := sup_le (hK'_le.trans inf_le_left) (hL'_le.trans inf_le_left)
  have hA₀'KL' : IsCompl A₀' ((K' ⊔ L').comap A₁.subtype) :=
    isCompl_comap_subtype hA₀KL_disj hA₀KL_sup
  have hB_gen : IsCardGenerated R B lam :=
    (isCardGenerated_congr (coordSubmoduleEquiv eM ΔJ)).mpr
      (IsCardGenerated.directSum hlam hΔJ fun j ↦ hG j.1)
  have hKL_equiv_B : (K' ⊔ L' : Submodule R M) ≃ₗ[R] B :=
    (submoduleComapSubtypeEquiv hKL_le_A₁).symm.trans
      ((Submodule.quotientEquivOfIsCompl A₀' _ hA₀'KL').symm.trans
        ((Submodule.quotientEquivOfIsCompl A₀' B' hA₀'B').trans
          (submoduleComapSubtypeEquiv (hA₁_eq ▸ le_sup_right))))
  have hKL_gen : IsCardGenerated R (K' ⊔ L' : Submodule R M) lam :=
    (isCardGenerated_congr hKL_equiv_B).mpr hB_gen
  have hK'L'_disj : Disjoint K' L' :=
    hPQ.disjoint.mono (hK'_le.trans inf_le_right) (hL'_le.trans inf_le_right)
  have hK'_gen : IsCardGenerated R K' lam :=
    (isCardGenerated_congr (submoduleComapSubtypeEquiv le_sup_left)).mp
      (hKL_gen.of_isCompl (isCompl_comap_subtype hK'L'_disj rfl))
  refine ⟨K'.comap P.subtype,
    (isCardGenerated_congr (submoduleComapSubtypeEquiv (hK'_le.trans inf_le_right))).mpr hK'_gen,
    ?_, le_antisymm (sup_le (fun p hp ↦ coordSubmodule_mono eM Set.subset_union_left hp)
      fun p hp ↦ (hK'_le hp).1) fun p hp ↦ ?_⟩
  · rw [Submodule.disjoint_def]; rintro ⟨p, hp⟩ hp₀ hpK; ext1
    exact (Submodule.disjoint_def.mp hK'_disj) p ⟨hp₀, hp⟩ hpK
  · have hp_in : p.1 ∈ (A₀ ⊓ P) ⊔ K' := hK'_sup ▸ ⟨hp, p.2⟩
    obtain ⟨a, ha, k, hk, hak⟩ := Submodule.mem_sup.mp hp_in
    have heq : p = ⟨a, ha.2⟩ + ⟨k, (hK'_le hk).2⟩ := Subtype.ext hak.symm
    exact heq ▸ Submodule.add_mem _ (Submodule.mem_sup_left ha.1) (Submodule.mem_sup_right hk)

end InvariantExtension

section KaplanskyTheorem

universe u ι v₁ v₂ v₃ w

private lemma iSupIndep_of_forall_finset_supIndep {R : Type u} {M : Type v₂} {κ : Type v₃}
    [Ring R] [AddCommGroup M] [Module R M] (K : κ → Submodule R M)
    (hfin : ∀ F : Finset κ, F.SupIndep K) : iSupIndep K := by
  classical
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hsup
  have hsup' : x ∈ ⨆ j : {j : κ // j ≠ i}, K j.1 := by simpa only [iSup_subtype'] using hsup
  obtain ⟨f, hf⟩ :=
    (Submodule.mem_iSup_iff_exists_dfinsupp (fun j : {j : κ // j ≠ i} ↦ K j.1) x).mp hsup'
  let F : Finset κ := f.support.image Subtype.val
  have hiF : i ∉ F := by
    simp only [F, Finset.mem_image, DFinsupp.mem_support_iff, ne_eq, not_exists, not_and]
    exact fun j _ hji ↦ j.2 hji
  have hxF : x ∈ F.sup K := by
    rw [← hf, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
    exact Submodule.sum_mem _ fun j hj ↦
      Finset.le_sup (f := K) (Finset.mem_image_of_mem Subtype.val hj) (f j).2
  have hdisj : Disjoint (K i) (((insert i F).erase i).sup K) :=
    (Finset.supIndep_iff_disjoint_erase.mp (hfin (insert i F))) i (Finset.mem_insert_self i F)
  rw [Finset.erase_insert hiF] at hdisj
  exact (Submodule.disjoint_def.mp hdisj) x hx hxF

section TransfiniteChain

variable {R : Type u} {I : Type ι} {G : I → Type v₁} {M : Type v₂}
  [Ring R] [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)] [AddCommGroup M] [Module R M]
  {lam : Cardinal.{w}} (hlam : Cardinal.aleph0 ≤ lam) (hG : ∀ i : I, IsCardGenerated R (G i) lam)
  (eM : M ≃ₗ[R] ⨁ i, G i) {P Q : Submodule R M} (hPQ : IsCompl P Q)

private noncomputable def coordInvStep (α : Ordinal.{v₂})
    (cur : {J : Set I // IsCoordInvariant eM hPQ J}) :
    {J : Set I // IsCoordInvariant eM hPQ J} :=
  if hα : α < Ordinal.type (WellOrderingRel : M → M → Prop) then
    let hEx := exists_invariant_extend hlam hG eM hPQ cur.2
      (Ordinal.enum (WellOrderingRel : M → M → Prop) ⟨α, hα⟩)
    ⟨cur.1 ∪ Classical.choose hEx, (Classical.choose_spec hEx).2.2.2⟩
  else cur

private noncomputable def coordInvRec :
    Ordinal.{v₂} → {J : Set I // IsCoordInvariant eM hPQ J} :=
  fun o ↦ Ordinal.limitRecOn o
    ⟨∅, isCoordInvariant_empty eM hPQ⟩
    (fun α cur ↦ coordInvStep hlam hG eM hPQ α cur)
    (fun o _ rec ↦
      ⟨⋃ β : {β : Ordinal.{v₂} // β < o}, (rec β.1 β.2).1,
        isCoordInvariant_iUnion eM hPQ _ fun β ↦ (rec β.1 β.2).2⟩)

private lemma coordInvRec_zero : (coordInvRec hlam hG eM hPQ 0).1 = ∅ := by
  simp only [coordInvRec, Ordinal.limitRecOn_zero]

private lemma coordInvRec_add_one (α : Ordinal.{v₂}) :
    coordInvRec hlam hG eM hPQ (α + 1) =
      coordInvStep hlam hG eM hPQ α (coordInvRec hlam hG eM hPQ α) := by
  simp only [coordInvRec, Ordinal.limitRecOn_add_one]

private lemma coordInvRec_limit {o : Ordinal.{v₂}} (ho : Order.IsSuccLimit o) :
    (coordInvRec hlam hG eM hPQ o).1 =
      ⋃ β : {β : Ordinal.{v₂} // β < o}, (coordInvRec hlam hG eM hPQ β.1).1 := by
  simp only [coordInvRec, Ordinal.limitRecOn_limit o _ _ _ ho]

private lemma coordInvRec_mono {α β : Ordinal.{v₂}} (h : α ≤ β) :
    (coordInvRec hlam hG eM hPQ α).1 ⊆ (coordInvRec hlam hG eM hPQ β).1 := by
  suffices ∀ (b a : Ordinal.{v₂}), a ≤ b →
      (coordInvRec hlam hG eM hPQ a).1 ⊆ (coordInvRec hlam hG eM hPQ b).1 from this β α h
  intro b
  refine Ordinal.limitRecOn b ?_ ?_ ?_
  · intro a ha; rw [le_antisymm ha zero_le]
  · intro γ ih a ha
    rcases eq_or_lt_of_le ha with rfl | hlt
    · exact Set.Subset.rfl
    · refine (ih a (Order.lt_add_one_iff.mp hlt)).trans ?_
      rw [coordInvRec_add_one]; dsimp only [coordInvStep]
      split_ifs
      · exact Set.subset_union_left
      · exact Set.Subset.rfl
  · intro o ho _ a ha
    rcases eq_or_lt_of_le ha with rfl | hlt
    · exact Set.Subset.rfl
    · rw [coordInvRec_limit hlam hG eM hPQ ho]
      exact Set.subset_iUnion
        (fun δ : {δ : Ordinal.{v₂} // δ < o} ↦ (coordInvRec hlam hG eM hPQ δ.1).1) ⟨a, hlt⟩

end TransfiniteChain

/-- **Kaplansky's theorem for `≤ lam`-generated direct summands (internal form)**:
for any associative unital ring `R`, any infinite cardinal `lam ≥ ℵ₀`, any family `(G_i)_{i ∈ I}`
of `≤ lam`-generated left `R`-modules, and any internal direct-sum decomposition `M = P ⊕ Q` of a
module `M ≃ₗ[R] ⨁ i, G i`, `P` admits an internal direct-sum decomposition into `≤ lam`-generated
`R`-submodules `K_α ≤ P` (and hence `P ≃ₗ[R] ⨁ α, K α`). -/
theorem kaplansky_lambda_summand_internal {R : Type u} {I : Type ι} {G : I → Type v₁}
    {M : Type v₂} [Ring R] [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    [AddCommGroup M] [Module R M] {lam : Cardinal.{w}} (hlam : Cardinal.aleph0 ≤ lam)
    (hG : ∀ i : I, IsCardGenerated R (G i) lam)
    (eM : M ≃ₗ[R] ⨁ i, G i) {P Q : Submodule R M} (hPQ : IsCompl P Q) :
    ∃ (κ : Type v₂) (K : κ → Submodule R P),
      (∀ α : κ, IsCardGenerated R (K α) lam) ∧
      (∀ [DecidableEq κ], DirectSum.IsInternal K) ∧
      Nonempty (P ≃ₗ[R] ⨁ α : κ, K α) := by
  classical
  let θ : Ordinal.{v₂} := Ordinal.type (WellOrderingRel : M → M → Prop)
  let JRec := coordInvRec hlam hG eM hPQ
  have hJRec_top : coordSubmodule eM (JRec θ).1 = ⊤ := by
    rw [Submodule.eq_top_iff']; intro m
    let α : Ordinal.{v₂} := Ordinal.typein (WellOrderingRel : M → M → Prop) m
    have hα : α < θ := Ordinal.typein_lt_type _ m
    have hm_succ : m ∈ coordSubmodule eM (JRec (α + 1)).1 := by
      change m ∈ coordSubmodule eM (coordInvRec hlam hG eM hPQ (α + 1)).1
      rw [coordInvRec_add_one]; dsimp only [coordInvStep]; rw [dite_eq_left hα]
      have hm_enum := (Classical.choose_spec (exists_invariant_extend hlam hG eM hPQ
        (coordInvRec hlam hG eM hPQ α).2
        (Ordinal.enum (WellOrderingRel : M → M → Prop) ⟨α, hα⟩))).2.2.1
      conv_rhs => rw [← Ordinal.enum_typein (WellOrderingRel : M → M → Prop) m]
      exact hm_enum
    exact coordSubmodule_mono eM (coordInvRec_mono hlam hG eM hPQ (Order.add_one_le_iff.mpr hα))
      hm_succ
  have hsplit : ∀ m : M, ∃ Km : Submodule R P,
      IsCardGenerated R Km lam ∧
      Disjoint ((coordSubmodule eM (JRec (Ordinal.typein WellOrderingRel m)).1).comap P.subtype)
        Km ∧
      (coordSubmodule eM (JRec (Ordinal.typein WellOrderingRel m)).1).comap P.subtype ⊔ Km =
        (coordSubmodule eM (JRec (Ordinal.typein WellOrderingRel m + 1)).1).comap P.subtype := by
    intro m
    let α : Ordinal.{v₂} := Ordinal.typein (WellOrderingRel : M → M → Prop) m
    have hα : α < θ := Ordinal.typein_lt_type _ m
    let hEx := exists_invariant_extend hlam hG eM hPQ (JRec α).2
      (Ordinal.enum (WellOrderingRel : M → M → Prop) ⟨α, hα⟩)
    let ΔJ := Classical.choose hEx
    have hΔJ_spec := Classical.choose_spec hEx
    have hdisj : Disjoint (JRec α).1 ΔJ :=
      Set.subset_compl_iff_disjoint_left.mp hΔJ_spec.1
    have hJ1_eq : (JRec (α + 1)).1 = (JRec α).1 ∪ ΔJ := by
      change (coordInvRec hlam hG eM hPQ (α + 1)).1 = _
      rw [coordInvRec_add_one]; dsimp only [coordInvStep]; rw [dite_eq_left hα]
    rw [hJ1_eq]
    exact exists_step_split hlam hG eM hPQ hdisj hΔJ_spec.2.1 (JRec α).2 hΔJ_spec.2.2.2
  choose K hK_gen hK_disj hK_sup using hsplit
  have hsup_eq : ∀ β : Ordinal.{v₂}, β ≤ θ →
      (⨆ (m : M) (_ : Ordinal.typein (WellOrderingRel : M → M → Prop) m < β), K m) =
        (coordSubmodule eM (JRec β).1).comap P.subtype := by
    intro β
    refine Ordinal.limitRecOn β ?_ ?_ ?_
    · intro _
      have h0 : (JRec 0).1 = ∅ := coordInvRec_zero hlam hG eM hPQ
      simp only [h0, coordSubmodule_empty, Submodule.comap_bot, Submodule.ker_subtype]
      rw [eq_bot_iff]
      exact iSup₂_le fun m hm ↦ False.elim (not_lt_zero hm)
    · intro γ ih hγ1
      have hγ : γ < θ := Order.add_one_le_iff.mp hγ1
      let m₀ : M := Ordinal.enum (WellOrderingRel : M → M → Prop) ⟨γ, hγ⟩
      have hm₀ : Ordinal.typein (WellOrderingRel : M → M → Prop) m₀ = γ :=
        Ordinal.typein_enum _ hγ
      have hlhs :
          (⨆ (m : M) (_ : Ordinal.typein (WellOrderingRel : M → M → Prop) m < γ + 1), K m) =
            (⨆ (m : M) (_ : Ordinal.typein (WellOrderingRel : M → M → Prop) m < γ), K m) ⊔
              K m₀ := by
        apply le_antisymm
        · refine iSup₂_le fun m hm ↦ ?_
          rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hm) with hlt | heq
          · exact le_sup_of_le_left (le_iSup₂_of_le m hlt le_rfl)
          · have hm_eq : m = m₀ := (Ordinal.typein_inj WellOrderingRel).mp (heq.trans hm₀.symm)
            subst hm_eq
            exact le_sup_right
        · refine sup_le ?_ (le_iSup₂_of_le m₀ (hm₀ ▸ Order.lt_succ γ) le_rfl)
          exact iSup₂_le fun m hm ↦ le_iSup₂_of_le m (hm.trans (Order.lt_succ γ)) le_rfl
      rw [hlhs, ih hγ.le]
      have hK_sup' := hK_sup m₀
      rwa [hm₀] at hK_sup'
    · intro o ho ih hoθ
      apply le_antisymm
      · refine iSup₂_le fun m hm ↦ ?_
        have hle_succ : K m ≤
            (coordSubmodule eM (JRec (Ordinal.typein WellOrderingRel m + 1)).1).comap
              P.subtype := by
          rw [← hK_sup m]
          exact le_sup_right
        refine hle_succ.trans fun p hp ↦ ?_
        exact coordSubmodule_mono eM
          (coordInvRec_mono hlam hG eM hPQ (Order.IsSuccLimit.add_one_lt ho hm).le) hp
      · intro p hp
        have hp' : p.1 ∈ coordSubmodule eM (JRec o).1 := hp
        change p.1 ∈ coordSubmodule eM (coordInvRec hlam hG eM hPQ o).1 at hp'
        rw [coordInvRec_limit hlam hG eM hPQ ho, coordSubmodule_iUnion] at hp'
        have hdir : Directed (· ≤ ·)
            (fun γ : {γ : Ordinal.{v₂} // γ < o} ↦ coordSubmodule eM (JRec γ.1).1) := by
          intro γ₁ γ₂
          refine ⟨⟨max γ₁.1 γ₂.1, max_lt γ₁.2 γ₂.2⟩,
            coordSubmodule_mono eM (coordInvRec_mono hlam hG eM hPQ (le_max_left _ _)),
            coordSubmodule_mono eM (coordInvRec_mono hlam hG eM hPQ (le_max_right _ _))⟩
        have : Nonempty {γ : Ordinal.{v₂} // γ < o} := ⟨⟨0, ho.pos⟩⟩
        obtain ⟨⟨γ, hγ⟩, hpγ⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hp'
        have hpγ' : p ∈ (coordSubmodule eM (JRec γ).1).comap P.subtype := hpγ
        rw [← ih γ hγ (hγ.le.trans hoθ)] at hpγ'
        have hle :
            (⨆ (m : M) (_ : Ordinal.typein (WellOrderingRel : M → M → Prop) m < γ), K m) ≤
              ⨆ (m : M) (_ : Ordinal.typein (WellOrderingRel : M → M → Prop) m < o), K m :=
          iSup₂_le fun m hm ↦ le_iSup₂_of_le m (hm.trans hγ) le_rfl
        exact hle hpγ'
  have htop_K : iSup K = ⊤ := by
    have hθ := hsup_eq θ le_rfl
    rw [hJRec_top, Submodule.comap_top] at hθ
    rw [← hθ]
    refine le_antisymm ?_ (iSup₂_le fun m _ ↦ le_iSup K m)
    exact iSup_le fun m ↦ le_iSup₂_of_le m (Ordinal.typein_lt_type _ m) le_rfl
  have hfin_indep : ∀ F : Finset M, F.SupIndep K := by
    intro F
    induction hn : F.card using Nat.strong_induction_on generalizing F with
    | ind n ih =>
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · exact Finset.supIndep_empty K
      · obtain ⟨mmax, hmem, hmax⟩ := F.exists_max_image (Ordinal.typein WellOrderingRel) hFne
        have hcard : (F.erase mmax).card < n := hn ▸ Finset.card_erase_lt_of_mem hmem
        have ih_erase : (F.erase mmax).SupIndep K := ih _ hcard (F.erase mmax) rfl
        have hdisj_max : Disjoint (K mmax) ((F.erase mmax).sup K) := by
          refine (hK_disj mmax).symm.mono_right ?_
          rw [← hsup_eq _ (Ordinal.typein_lt_type _ mmax).le]
          refine Finset.sup_le fun m hm ↦ ?_
          have hne : m ≠ mmax := (Finset.mem_erase.mp hm).1
          have hle := hmax m (Finset.mem_erase.mp hm).2
          have hlt : Ordinal.typein (WellOrderingRel : M → M → Prop) m <
              Ordinal.typein (WellOrderingRel : M → M → Prop) mmax :=
            lt_of_le_of_ne hle fun h ↦ hne ((Ordinal.typein_inj WellOrderingRel).mp h)
          exact le_iSup₂_of_le m hlt le_rfl
        have hinsert := ih_erase.insert hdisj_max
        rwa [Finset.insert_erase hmem] at hinsert
  have hindep : iSupIndep K := iSupIndep_of_forall_finset_supIndep K hfin_indep
  refine ⟨M, K, hK_gen, ?_, ?_⟩
  · intro _
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep htop_K
  · exact ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap K)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep htop_K)).symm⟩

/-- **Kaplansky's theorem for `≤ lam`-generated direct summands (retraction form)**:
every retract `P` of a module `M ≃ₗ[R] ⨁ i, G i` (where each `G i` is `≤ lam`-generated and
`lam ≥ ℵ₀`) admits an internal direct-sum decomposition into `≤ lam`-generated submodules
`K α ≤ P` and is isomorphic to `⨁ α, K α`. -/
theorem kaplansky_lambda_summand_retract {R : Type u} {I : Type ι} {G : I → Type v₁}
    {M : Type v₂} {P : Type v₃} [Ring R] [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] {lam : Cardinal.{w}}
    (hlam : Cardinal.aleph0 ≤ lam) (hG : ∀ i : I, IsCardGenerated R (G i) lam)
    (eM : M ≃ₗ[R] ⨁ i, G i) (ιP : P →ₗ[R] M) (πP : M →ₗ[R] P)
    (hcomp : πP.comp ιP = LinearMap.id) :
    ∃ (κ : Type v₂) (K : κ → Submodule R P),
      (∀ α : κ, IsCardGenerated R (K α) lam) ∧
      (∀ [DecidableEq κ], DirectSum.IsInternal K) ∧
      Nonempty (P ≃ₗ[R] ⨁ α : κ, K α) := by
  classical
  let P' : Submodule R M := LinearMap.range ιP
  let Q' : Submodule R M := LinearMap.ker πP
  have hPQ' : IsCompl P' Q' := isCompl_range_ker_of_comp ιP πP hcomp
  let eP : P ≃ₗ[R] P' := LinearEquiv.ofInjective ιP
    (Function.HasLeftInverse.injective ⟨πP, LinearMap.congr_fun hcomp⟩)
  obtain ⟨κ, K', hK'_gen, hK'_int, _⟩ := kaplansky_lambda_summand_internal hlam hG eM hPQ'
  let K : κ → Submodule R P := fun α ↦ (K' α).map eP.symm.toLinearMap
  obtain ⟨hindep', htop'⟩ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top K').mp hK'_int
  have htop : iSup K = ⊤ := by
    have heq : iSup K = (iSup K').map eP.symm.toLinearMap := by simp only [K, Submodule.map_iSup]
    rw [heq, htop', Submodule.map_top, LinearEquiv.range]
  have hindep : iSupIndep K := by
    rw [iSupIndep_def]; intro α
    have hdisj' := iSupIndep_def.mp hindep' α
    rw [Submodule.disjoint_def] at hdisj' ⊢
    intro p hp hsup
    have hp' : eP p ∈ K' α := by
      obtain ⟨y, hy, hyx⟩ := hp
      exact ((eP.apply_symm_apply y).symm.trans (congrArg eP hyx)).symm ▸ hy
    have hsup' : eP p ∈ ⨆ β ≠ α, K' β := by
      have hmap : (⨆ β ≠ α, K β) = (⨆ β ≠ α, K' β).map eP.symm.toLinearMap := by
        simp only [K, Submodule.map_iSup]
      rw [hmap] at hsup
      obtain ⟨y, hy, hyx⟩ := hsup
      exact ((eP.apply_symm_apply y).symm.trans (congrArg eP hyx)).symm ▸ hy
    exact eP.injective (by simpa only [map_zero] using hdisj' (eP p) hp' hsup')
  refine ⟨κ, K, fun α ↦ (isCardGenerated_congr (eP.symm.submoduleMap (K' α))).mp (hK'_gen α),
    ?_, ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap K)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep htop)).symm⟩⟩
  intro _
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep htop

/-- **Kaplansky's theorem for `≤ lam`-generated direct summands (external product form)**:
if `(P × Q) ≃ₗ[R] M` with `M ≃ₗ[R] ⨁ i, G i` where each `G i` is `≤ lam`-generated and
`lam ≥ ℵ₀`, then `P` decomposes internally as a direct sum of `≤ lam`-generated submodules and is
isomorphic to their direct sum. -/
theorem kaplansky_lambda_summand_prod {R : Type u} {I : Type ι} {G : I → Type v₁}
    {M : Type v₂} {P Q : Type v₃} [Ring R] [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    {lam : Cardinal.{w}} (hlam : Cardinal.aleph0 ≤ lam)
    (hG : ∀ i : I, IsCardGenerated R (G i) lam)
    (eM : M ≃ₗ[R] ⨁ i, G i) (ePQ : (P × Q) ≃ₗ[R] M) :
    ∃ (κ : Type v₂) (K : κ → Submodule R P),
      (∀ α : κ, IsCardGenerated R (K α) lam) ∧
      (∀ [DecidableEq κ], DirectSum.IsInternal K) ∧
      Nonempty (P ≃ₗ[R] ⨁ α : κ, K α) := by
  let ιP : P →ₗ[R] M := ePQ.toLinearMap.comp (LinearMap.inl R P Q)
  let πP : M →ₗ[R] P := (LinearMap.fst R P Q).comp ePQ.symm.toLinearMap
  exact kaplansky_lambda_summand_retract hlam hG eM ιP πP (by ext p; simp [ιP, πP])

/-- **Kaplansky's theorem (countably generated case, internal form)**: every internal direct
summand `P` of a direct sum `⨁ i, G i` of countably generated left `R`-modules decomposes
internally as a direct sum of countably generated submodules and is isomorphic to their direct
sum. -/
theorem kaplansky_countable_summand_internal {R : Type u} {I : Type ι} {G : I → Type v₁}
    {M : Type v₂} [Ring R] [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    [AddCommGroup M] [Module R M]
    (hG : ∀ i : I, ∃ S : Set (G i), S.Countable ∧ Submodule.span R S = ⊤)
    (eM : M ≃ₗ[R] ⨁ i, G i) {P Q : Submodule R M} (hPQ : IsCompl P Q) :
    ∃ (κ : Type v₂) (K : κ → Submodule R P),
      (∀ α : κ, ∃ S : Set (K α), S.Countable ∧ Submodule.span R S = ⊤) ∧
      (∀ [DecidableEq κ], DirectSum.IsInternal K) ∧
      Nonempty (P ≃ₗ[R] ⨁ α : κ, K α) := by
  obtain ⟨κ, K, hK_gen, hK_int, hK_iso⟩ := kaplansky_lambda_summand_internal
    (le_rfl : (Cardinal.aleph0 : Cardinal.{0}) ≤ Cardinal.aleph0)
    (fun i ↦ (isCardGenerated_aleph0_iff_countable R (G i)).mpr (hG i)) eM hPQ
  exact ⟨κ, K, fun α ↦ (isCardGenerated_aleph0_iff_countable R (K α)).mp (hK_gen α),
    hK_int, hK_iso⟩

/-- **Kaplansky's theorem (countably generated case)**: every direct summand `P` of a direct sum
`⨁ i, G i` of countably generated left `R`-modules is isomorphic to a direct sum of countably
generated left `R`-modules. -/
theorem kaplansky_countable_summand {R : Type u} {I : Type ι} {G : I → Type v₁}
    {M : Type v₂} {P : Type v₃} [Ring R] [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (hG : ∀ i : I, ∃ S : Set (G i), S.Countable ∧ Submodule.span R S = ⊤)
    (eM : M ≃ₗ[R] ⨁ i, G i) (ιP : P →ₗ[R] M) (πP : M →ₗ[R] P)
    (hcomp : πP.comp ιP = LinearMap.id) :
    ∃ (κ : Type v₂) (K : κ → Submodule R P),
      (∀ α : κ, ∃ S : Set (K α), S.Countable ∧ Submodule.span R S = ⊤) ∧
      (∀ [DecidableEq κ], DirectSum.IsInternal K) ∧
      Nonempty (P ≃ₗ[R] ⨁ α : κ, K α) := by
  obtain ⟨κ, K, hK_gen, hK_int, hK_iso⟩ := kaplansky_lambda_summand_retract
    (le_rfl : (Cardinal.aleph0 : Cardinal.{0}) ≤ Cardinal.aleph0)
    (fun i ↦ (isCardGenerated_aleph0_iff_countable R (G i)).mpr (hG i)) eM ιP πP hcomp
  exact ⟨κ, K, fun α ↦ (isCardGenerated_aleph0_iff_countable R (K α)).mp (hK_gen α),
    hK_int, hK_iso⟩

end KaplanskyTheorem

section FiniteSharpness

universe u v

private lemma zsqrtd_neg_five_noZeroDivisors : NoZeroDivisors (Zsqrtd (-5)) := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  have hnorm : a.norm * b.norm = 0 := by rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero]
  rcases mul_eq_zero.mp hnorm with ha | hb
  · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by norm_num) a).mp ha)
  · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).mp hb)

/-- The non-principal ideal `(2, 1 + √-5)` in `ℤ[√-5]` used for the `λ = 1` sharpness
counterexample. -/
@[expose] def kaplanskyCounterexampleIdeal : Ideal (Zsqrtd (-5)) :=
  Ideal.span {(2 : Zsqrtd (-5)), ⟨1, 1⟩}

private lemma exists_two_mul_eq_conj_mul {z : Zsqrtd (-5)}
    (hz : z ∈ kaplanskyCounterexampleIdeal) :
    ∃ w : Zsqrtd (-5), 2 * w = ⟨1, -1⟩ * z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨⟨1, -1⟩, by ring⟩
    · refine ⟨3, ?_⟩; ext <;> norm_num
  | zero => exact ⟨0, by ring⟩
  | add _ _ _ _ hw₁ hw₂ =>
    obtain ⟨w₁, hw₁⟩ := hw₁; obtain ⟨w₂, hw₂⟩ := hw₂
    exact ⟨w₁ + w₂, by rw [mul_add, hw₁, hw₂, mul_add]⟩
  | smul r x _ hw =>
    obtain ⟨w, hw⟩ := hw
    exact ⟨r * w, by
      change 2 * (r * w) = ⟨1, -1⟩ * (r * x)
      calc 2 * (r * w) = r * (2 * w) := by ring
        _ = r * (⟨1, -1⟩ * x) := by rw [hw]
        _ = ⟨1, -1⟩ * (r * x) := by ring⟩

private lemma one_notMem_kaplanskyCounterexampleIdeal :
    (1 : Zsqrtd (-5)) ∉ kaplanskyCounterexampleIdeal := by
  have heven : ∀ z ∈ kaplanskyCounterexampleIdeal, (2 : ℤ) ∣ z.re - z.im := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl <;> [exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩]
    | zero => exact ⟨0, by norm_num⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨kx, hkx⟩ := hx; obtain ⟨ky, hky⟩ := hy
      exact ⟨kx + ky, by simp only [Zsqrtd.re_add, Zsqrtd.im_add]; linarith⟩
    | smul r x _ hx =>
      obtain ⟨k, hk⟩ := hx
      refine ⟨r.re * k - r.im * k - 3 * r.im * x.im, ?_⟩
      change (r * x).re - (r * x).im = 2 * (r.re * k - r.im * k - 3 * r.im * x.im)
      have hxre : x.re = x.im + 2 * k := by linarith
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; rw [hxre]; ring
  intro h1
  obtain ⟨k, hk⟩ := heven 1 h1
  simp only [Zsqrtd.re_one, Zsqrtd.im_one, sub_zero] at hk; omega

private lemma kaplanskyCounterexampleIdeal_indecomposable
    {A B : Submodule (Zsqrtd (-5)) kaplanskyCounterexampleIdeal} (hAB : IsCompl A B) :
    A = ⊥ ∨ B = ⊥ := by
  have : NoZeroDivisors (Zsqrtd (-5)) := zsqrtd_neg_five_noZeroDivisors
  by_contra hne; rw [not_or] at hne
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.1
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.2
  have heq : (b.1 : Zsqrtd (-5)) • a = (a.1 : Zsqrtd (-5)) • b := by
    ext1; change b.1 * a.1 = a.1 * b.1; ring
  have hbot : (b.1 : Zsqrtd (-5)) • a ∈ A ⊓ B := ⟨A.smul_mem b.1 ha, heq ▸ B.smul_mem a.1 hb⟩
  rw [hAB.disjoint.eq_bot, Submodule.mem_bot] at hbot
  rcases mul_eq_zero.mp (congrArg Subtype.val hbot) with hb1 | ha1
  · exact hb0 (Subtype.ext hb1)
  · exact ha0 (Subtype.ext ha1)

/-- Sharpness of the infinitude hypothesis: `ℤ[√-5]` is `≤ 1`-generated, and the ideal
`kaplanskyCounterexampleIdeal = (2, 1 + √-5)` is a retract of `ℤ[√-5] × ℤ[√-5]`. -/
theorem kaplansky_finite_sharpness_retract :
    IsCardGenerated (Zsqrtd (-5)) (Zsqrtd (-5)) (1 : Cardinal.{0}) ∧
      ∃ (ι : kaplanskyCounterexampleIdeal →ₗ[Zsqrtd (-5)] Zsqrtd (-5) × Zsqrtd (-5))
        (π : Zsqrtd (-5) × Zsqrtd (-5) →ₗ[Zsqrtd (-5)] kaplanskyCounterexampleIdeal),
        π.comp ι = LinearMap.id := by
  constructor
  · refine ⟨{(1 : Zsqrtd (-5))}, by simp, ?_⟩
    rw [Submodule.eq_top_iff']; exact fun r ↦ Submodule.mem_span_singleton.mpr ⟨r, by simp⟩
  · have : NoZeroDivisors (Zsqrtd (-5)) := zsqrtd_neg_five_noZeroDivisors
    have htwo_ne : (2 : Zsqrtd (-5)) ≠ 0 := fun h ↦ by
      have hre : (2 : Zsqrtd (-5)).re = 0 := congrArg Zsqrtd.re h; norm_num at hre
    let f2Fun : kaplanskyCounterexampleIdeal → Zsqrtd (-5) :=
      fun z ↦ Classical.choose (exists_two_mul_eq_conj_mul z.2)
    have hf2_spec : ∀ z : kaplanskyCounterexampleIdeal, 2 * f2Fun z = ⟨1, -1⟩ * z.1 :=
      fun z ↦ Classical.choose_spec (exists_two_mul_eq_conj_mul z.2)
    let f2 : kaplanskyCounterexampleIdeal →ₗ[Zsqrtd (-5)] Zsqrtd (-5) :=
      { toFun := f2Fun
        map_add' := fun x y ↦ mul_left_cancel₀ htwo_ne (by
          rw [mul_add, hf2_spec, hf2_spec, hf2_spec]
          change ⟨1, -1⟩ * (x.1 + y.1) = ⟨1, -1⟩ * x.1 + ⟨1, -1⟩ * y.1; ring)
        map_smul' := fun r x ↦ mul_left_cancel₀ htwo_ne (by
          change 2 * f2Fun (r • x) = 2 * (r * f2Fun x)
          rw [hf2_spec]
          calc ⟨1, -1⟩ * (r * x.1) = r * (⟨1, -1⟩ * x.1) := by ring
            _ = r * (2 * f2Fun x) := by rw [hf2_spec]
            _ = 2 * (r * f2Fun x) := by ring) }
    let ι : kaplanskyCounterexampleIdeal →ₗ[Zsqrtd (-5)] Zsqrtd (-5) × Zsqrtd (-5) :=
      { toFun := fun z ↦ (-z.1, f2 z)
        map_add' := fun _ _ ↦ by
          ext1 <;> simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, neg_add]
        map_smul' := fun _ _ ↦ by
          ext1 <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul,
            Submodule.coe_smul, RingHom.id_apply, mul_neg] }
    let π : Zsqrtd (-5) × Zsqrtd (-5) →ₗ[Zsqrtd (-5)] kaplanskyCounterexampleIdeal :=
      { toFun := fun p ↦
          ⟨2 * p.1 + ⟨1, 1⟩ * p.2,
            Ideal.add_mem _
              (Ideal.mul_mem_right p.1 _ (Ideal.subset_span (Set.mem_insert _ _)))
              (Ideal.mul_mem_right p.2 _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))⟩
        map_add' := fun x y ↦ by
          ext1
          change 2 * (x.1 + y.1) + ⟨1, 1⟩ * (x.2 + y.2) =
            (2 * x.1 + ⟨1, 1⟩ * x.2) + (2 * y.1 + ⟨1, 1⟩ * y.2)
          ring
        map_smul' := fun r x ↦ by
          ext1; change 2 * (r * x.1) + ⟨1, 1⟩ * (r * x.2) = r * (2 * x.1 + ⟨1, 1⟩ * x.2); ring }
    refine ⟨ι, π, ?_⟩
    apply LinearMap.ext; intro z; ext1; apply mul_left_cancel₀ htwo_ne
    change 2 * (2 * (-z.1) + ⟨1, 1⟩ * f2 z) = 2 * z.1
    have h6 : (-4 : Zsqrtd (-5)) + ⟨1, 1⟩ * ⟨1, -1⟩ = 2 := by ext <;> norm_num
    calc 2 * (2 * (-z.1) + ⟨1, 1⟩ * f2 z) = -4 * z.1 + ⟨1, 1⟩ * (2 * f2 z) := by ring
      _ = -4 * z.1 + ⟨1, 1⟩ * (⟨1, -1⟩ * z.1) := by rw [show f2 z = f2Fun z from rfl, hf2_spec]
      _ = (-4 + (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩) * z.1 := by ring
      _ = 2 * z.1 := by rw [h6]

/-- The ideal `kaplanskyCounterexampleIdeal = (2, 1 + √-5)` in `ℤ[√-5]` is not isomorphic to any
direct sum of `≤ 1`-generated `ℤ[√-5]`-modules. -/
theorem not_nonempty_linearEquiv_directSum_one_generated_zsqrtd_neg_five
    {κ : Type u} {D : κ → Type v} [∀ α, AddCommGroup (D α)] [∀ α, Module (Zsqrtd (-5)) (D α)]
    (hD : ∀ α : κ, IsCardGenerated (Zsqrtd (-5)) (D α) (1 : Cardinal.{0})) :
    ¬ Nonempty (kaplanskyCounterexampleIdeal ≃ₗ[Zsqrtd (-5)] ⨁ α : κ, D α) := by
  classical
  rintro ⟨φ⟩
  let z₂ : kaplanskyCounterexampleIdeal := ⟨2, Ideal.subset_span (Set.mem_insert _ _)⟩
  have hz₂_ne : z₂ ≠ 0 := fun h ↦ by
    have hre : ((2 : Zsqrtd (-5))).re = (0 : Zsqrtd (-5)).re :=
      congrArg Zsqrtd.re (congrArg Subtype.val h)
    norm_num at hre
  have hex : ∃ α₀ : κ, (φ z₂) α₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hz₂_ne
    exact φ.injective (by simp only [map_zero]; ext α; exact hall α)
  obtain ⟨α₀, hα₀⟩ := hex
  let idDS := LinearEquiv.refl (Zsqrtd (-5)) (⨁ α : κ, D α)
  let A_ds : Submodule (Zsqrtd (-5)) (⨁ α : κ, D α) := coordSubmodule idDS {α₀}
  let B_ds : Submodule (Zsqrtd (-5)) (⨁ α : κ, D α) := coordSubmodule idDS ({α₀}ᶜ)
  have hAB_ds : IsCompl A_ds B_ds := isCompl_coordSubmodule_compl idDS {α₀}
  let A : Submodule (Zsqrtd (-5)) kaplanskyCounterexampleIdeal := A_ds.comap φ.toLinearMap
  let B : Submodule (Zsqrtd (-5)) kaplanskyCounterexampleIdeal := B_ds.comap φ.toLinearMap
  have hAB : IsCompl A B := by
    rw [isCompl_iff]; constructor
    · rw [Submodule.disjoint_def]; intro x hxA hxB
      exact φ.injective
        (by rw [map_zero]; exact (Submodule.disjoint_def.mp hAB_ds.disjoint) (φ x) hxA hxB)
    · rw [codisjoint_iff, Submodule.eq_top_iff']; intro x
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Submodule.mem_sup.mp (hAB_ds.codisjoint.eq_top ▸ trivial : φ x ∈ A_ds ⊔ B_ds)
      have hsum : x = φ.symm a + φ.symm b :=
        φ.injective (by rw [map_add, φ.apply_symm_apply, φ.apply_symm_apply, hab])
      rw [hsum]
      refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      · simpa only [A, Submodule.mem_comap, LinearEquiv.coe_coe, φ.apply_symm_apply] using ha
      · simpa only [B, Submodule.mem_comap, LinearEquiv.coe_coe, φ.apply_symm_apply] using hb
  have hA_ne : A ≠ ⊥ := by
    intro hA_bot
    let y : ⨁ α, D α := DirectSum.lof (Zsqrtd (-5)) κ D α₀ ((φ z₂) α₀)
    have hy_mem_Ads : y ∈ A_ds := fun α hα ↦ by
      simp only [idDS, LinearEquiv.refl_apply, y, DirectSum.lof_eq_of, DirectSum.of_apply]
      split_ifs with h
      · subst h; exact False.elim (hα rfl)
      · rfl
    have hy_mem : φ.symm y ∈ A := by
      simpa only [A, Submodule.mem_comap, LinearEquiv.coe_coe, φ.apply_symm_apply] using hy_mem_Ads
    rw [hA_bot, Submodule.mem_bot] at hy_mem
    have hy0 : y = 0 := by simpa only [map_zero, φ.apply_symm_apply] using congrArg φ hy_mem
    have hyα₀ : y α₀ = 0 := congrArg (fun f : ⨁ α, D α ↦ f α₀) hy0
    simp only [y, DirectSum.lof_eq_of, DirectSum.of_apply, ↓reduceDIte] at hyα₀
    exact hα₀ hyα₀
  have hA_top : A = ⊤ := by
    rw [← hAB.codisjoint.eq_top,
      (kaplanskyCounterexampleIdeal_indecomposable hAB).resolve_left hA_ne, sup_bot_eq]
  let e_A_ds : D α₀ ≃ₗ[Zsqrtd (-5)] A_ds :=
    { toFun := fun d ↦ ⟨DirectSum.lof (Zsqrtd (-5)) κ D α₀ d, fun α hα ↦ by
        simp only [idDS, LinearEquiv.refl_apply, DirectSum.lof_eq_of, DirectSum.of_apply]
        split_ifs with h
        · subst h; exact False.elim (hα rfl)
        · rfl⟩
      invFun := fun f ↦ f.1 α₀
      left_inv := fun d ↦ by simp [DirectSum.lof_eq_of]
      right_inv := fun ⟨f, hf⟩ ↦ by
        ext1; ext α; simp only [DirectSum.lof_eq_of, DirectSum.of_apply]
        split_ifs with h
        · subst h; rfl
        · exact (hf α (by simpa [eq_comm] using h)).symm
      map_add' := fun _ _ ↦ by ext1; simp [map_add]
      map_smul' := fun _ _ ↦ by ext1; simp [map_smul] }
  let e_p_A : kaplanskyCounterexampleIdeal ≃ₗ[Zsqrtd (-5)] A :=
    Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ A hA_top.symm)
  let e_A_Ads : A ≃ₗ[Zsqrtd (-5)] A_ds :=
    { toFun := fun x ↦ ⟨φ x.1, x.2⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by
        simpa only [A, Submodule.mem_comap, LinearEquiv.coe_coe, φ.apply_symm_apply] using y.2⟩
      left_inv := fun x ↦ by ext1; exact φ.symm_apply_apply x.1
      right_inv := fun y ↦ by ext1; exact φ.apply_symm_apply y.1
      map_add' := fun _ _ ↦ by ext1; simp [map_add]
      map_smul' := fun _ _ ↦ by ext1; simp [map_smul] }
  obtain ⟨S, hS_card, hS_span⟩ :=
    (isCardGenerated_congr (e_p_A.trans (e_A_Ads.trans e_A_ds.symm))).mpr (hD α₀)
  have hS_sub : S.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp
    (by simpa only [Cardinal.lift_id] using hS_card)
  have hS_ne : S.Nonempty := by
    by_contra hS_emp
    rw [Set.not_nonempty_iff_eq_empty] at hS_emp
    rw [hS_emp, Submodule.span_empty] at hS_span
    have hz₂_top : z₂ ∈ (⊤ : Submodule (Zsqrtd (-5)) kaplanskyCounterexampleIdeal) := trivial
    rw [← hS_span, Submodule.mem_bot] at hz₂_top
    exact hz₂_ne hz₂_top
  obtain ⟨g, hg⟩ := hS_ne
  rw [hS_sub.eq_singleton_of_mem hg] at hS_span
  let z1p : kaplanskyCounterexampleIdeal :=
    ⟨⟨1, 1⟩, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (by rw [hS_span]; trivial : z₂ ∈ _)
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp (by rw [hS_span]; trivial : z1p ∈ _)
  have hdvd4 : g.1.norm ∣ 4 := ⟨u.norm, by
    have hn := congrArg Zsqrtd.norm (congrArg Subtype.val hu)
    change (u * g.1).norm = (2 : Zsqrtd (-5)).norm at hn
    rw [Zsqrtd.norm_mul] at hn
    have h4 : (2 : Zsqrtd (-5)).norm = 4 := by norm_num [Zsqrtd.norm_def]
    linarith⟩
  have hdvd6 : g.1.norm ∣ 6 := ⟨v.norm, by
    have hn := congrArg Zsqrtd.norm (congrArg Subtype.val hv)
    change (v * g.1).norm = (⟨1, 1⟩ : Zsqrtd (-5)).norm at hn
    rw [Zsqrtd.norm_mul] at hn
    have h6 : (⟨1, 1⟩ : Zsqrtd (-5)).norm = 6 := by norm_num [Zsqrtd.norm_def]
    linarith⟩
  have hdvd2 : g.1.norm ∣ 2 := by simpa using dvd_sub hdvd6 hdvd4
  have hnorm_nonneg : 0 ≤ g.1.norm := Zsqrtd.norm_nonneg (by norm_num) g.1
  have hnorm_ne0 : g.1.norm ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd2; norm_num at hdvd2
  have hnorm_le2 : g.1.norm ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2
  have hnorm_def : g.1.norm = g.1.re * g.1.re + 5 * g.1.im * g.1.im := by
    rw [Zsqrtd.norm_def]; ring
  have hnorm_eq1 : g.1.norm = 1 := by
    have hne2 : g.1.norm ≠ 2 := fun h2 ↦ by
      rw [hnorm_def] at h2
      have him0 : g.1.im = 0 := by nlinarith
      rw [him0] at h2
      have : g.1.re ≤ 1 ∨ 2 ≤ g.1.re := by omega
      rcases this with hle1 | hge2
      · rcases (by omega : g.1.re ≤ -2 ∨ -1 ≤ g.1.re) with hlem2 | hge_m1 <;> nlinarith
      · nlinarith
    omega
  rw [hnorm_def] at hnorm_eq1
  have him0 : g.1.im = 0 := by nlinarith
  rw [him0] at hnorm_eq1
  have hre : g.1.re = 1 ∨ g.1.re = -1 := by
    rcases mul_eq_zero.mp (by linarith : (g.1.re - 1) * (g.1.re + 1) = 0) with h | h <;> omega
  have h1_mem : (1 : Zsqrtd (-5)) ∈ kaplanskyCounterexampleIdeal := by
    rcases hre with hre1 | hrem1
    · exact (by ext <;> simp [hre1, him0] : g.1 = 1) ▸ g.2
    · exact (by ext <;> simp [hrem1, him0] : (-g).1 = 1) ▸ (-g).2
  exact one_notMem_kaplanskyCounterexampleIdeal h1_mem

/-- Combined sharpness statement at `λ = 1`: over `ℤ[√-5]`, the direct sum `⨁ _ : Fin 2, ℤ[√-5]`
is a direct sum of `≤ 1`-generated modules admitting `kaplanskyCounterexampleIdeal` as a direct
summand, yet `kaplanskyCounterexampleIdeal` is not isomorphic to any direct sum of
`≤ 1`-generated `ℤ[√-5]`-modules. -/
theorem kaplansky_finite_sharpness :
    (∃ (ι : kaplanskyCounterexampleIdeal →ₗ[Zsqrtd (-5)] ⨁ _ : Fin 2, Zsqrtd (-5))
        (π : (⨁ _ : Fin 2, Zsqrtd (-5)) →ₗ[Zsqrtd (-5)] kaplanskyCounterexampleIdeal),
        π.comp ι = LinearMap.id) ∧
      (∀ _ : Fin 2, IsCardGenerated (Zsqrtd (-5)) (Zsqrtd (-5)) (1 : Cardinal.{0})) ∧
      ∀ {κ : Type} {D : κ → Type} [∀ α, AddCommGroup (D α)] [∀ α, Module (Zsqrtd (-5)) (D α)],
        (∀ α : κ, IsCardGenerated (Zsqrtd (-5)) (D α) (1 : Cardinal.{0})) →
        ¬ Nonempty (kaplanskyCounterexampleIdeal ≃ₗ[Zsqrtd (-5)] ⨁ α : κ, D α) := by
  obtain ⟨hgen, ι₀, π₀, hcomp₀⟩ := kaplansky_finite_sharpness_retract
  let eProd : (Zsqrtd (-5) × Zsqrtd (-5)) ≃ₗ[Zsqrtd (-5)] ⨁ _ : Fin 2, Zsqrtd (-5) :=
    ({ toFun := fun p i ↦ if i = 0 then p.1 else p.2
       invFun := fun f ↦ (f 0, f 1)
       left_inv := fun ⟨_, _⟩ ↦ rfl
       right_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
       map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
       map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl } :
        (Zsqrtd (-5) × Zsqrtd (-5)) ≃ₗ[Zsqrtd (-5)] (Fin 2 → Zsqrtd (-5))).trans
      (DirectSum.linearEquivFunOnFintype (Zsqrtd (-5)) (Fin 2) (fun _ ↦ Zsqrtd (-5))).symm
  refine ⟨⟨eProd.toLinearMap.comp ι₀, π₀.comp eProd.symm.toLinearMap, ?_⟩, fun _ ↦ hgen,
    fun hD ↦ not_nonempty_linearEquiv_directSum_one_generated_zsqrtd_neg_five hD⟩
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.id_apply]
  exact LinearMap.congr_fun hcomp₀ x

example :
    ∃ (κ : Type) (K : κ → Submodule ℤ (⨁ _ : Fin 2, ℤ)),
      (∀ α : κ, IsCardGenerated ℤ (K α) (Cardinal.aleph0 : Cardinal.{0})) ∧
      (∀ [DecidableEq κ], DirectSum.IsInternal K) ∧
      Nonempty ((⨁ _ : Fin 2, ℤ) ≃ₗ[ℤ] ⨁ α : κ, K α) :=
  kaplansky_lambda_summand_retract le_rfl (fun _ ↦ IsCardGenerated.of_finite le_rfl)
    (LinearEquiv.refl ℤ _) LinearMap.id LinearMap.id rfl

end FiniteSharpness

end PaperLib.Algebra.Module
