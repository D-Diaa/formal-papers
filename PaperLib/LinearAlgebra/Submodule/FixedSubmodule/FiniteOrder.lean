/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.FixedSubmodule.FiniteOrder

import Mathlib.Data.ZMod.Basic

/-!
# Periodic Endomorphisms, Cyclic Norms, Tate Defects, and Maschke Splitting

This module develops the unnormalized cyclic norm `LinearMap.fixedNorm` of a periodic endomorphism
`f ^ n = 1`, its induced coinvariant factorization, `n`-torsion annihilation on both Tate defect
subquotients, and the constructive Maschke invariant–coboundary direct-sum decomposition when
`(n : R)` is invertible:

1. **Cyclic norm identities and Tate defect annihilation**: equivariance `fixedNorm_comp_self`,
   idempotent-up-to-`n` relation `subtype_comp_fixedNorm_sq`, coboundary telescoping
   `nsmul_sub_coe_fixedNorm_mem_range_sub_id`, annihilation of `range (f - id)` by `fixedNorm`,
   `n`-annihilation of both Tate subquotients (`nsmul_mem_range_fixedNorm`,
   `nsmul_quotient_range_fixedNorm_eq_zero`, `nsmul_mem_range_sub_id_of_mem_ker_fixedNorm`, and
   `nsmul_eq_zero_of_mem_fixedSubmodule_of_mem_range_sub_id`), the descended coinvariant norm
   `coinvariantFixedNorm` with mutual `n • id` composite identities, and period multiplicativity
   `fixedNorm_mul`.
2. **Maschke invariant–coboundary splitting under `[Invertible (n : R)]`**: normalized averaging
   retraction `fixedNormRetraction` and idempotent `fixedNormIdempotent`, exact kernel and range
   identifications `range_fixedNormIdempotent`, `range_fixedNorm_of_invertible`,
   `ker_fixedNormIdempotent`, `ker_fixedNormRetraction`, and `ker_fixedNorm_of_invertible`, lattice
   complementarity `isCompl_fixedSubmodule_range_sub_id_of_invertible`, constructive product
   decomposition `fixedSubmoduleProdRangeSubIdEquiv`, and constructive invariant–coinvariant
   equivalence `fixedSubmoduleCoinvariantEquivOfInvertible`.
3. **Modular failure in characteristic two and rational splitting**: over `ZMod 2`, the coordinate
   swap on `ZMod 2 × ZMod 2` has coinciding nonzero proper fixed and coboundary subspaces (failing
   both disjointness and codisjointness) yet surjective `fixedNorm`, whereas `id` with exponent `2`
   on `ZMod 2` exhibits simultaneous nonzero Tate defects; over `ℚ × ℚ`, the coordinate swap
   satisfies `IsCompl`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.LinearMap.coinvariantFixedNorm`: induced cyclic norm on the coinvariant quotient
  `M ⧸ range (f - LinearMap.id)`.
- `PaperLib.LinearMap.fixedNormRetraction`: normalized cyclic averaging retraction
  `⅟(n : R) • f.fixedNorm hn : M →ₗ[R] f.fixedSubmodule`.
- `PaperLib.LinearMap.fixedNormIdempotent`: normalized cyclic averaging idempotent on `M`.
- `PaperLib.LinearMap.fixedSubmoduleProdRangeSubIdEquiv`: constructive Maschke direct-sum
  decomposition `M ≃ₗ[R] f.fixedSubmodule × range (f - LinearMap.id)`.
- `PaperLib.LinearMap.fixedSubmoduleCoinvariantEquivOfInvertible`: constructive
  invariant–coinvariant isomorphism `f.fixedSubmodule ≃ₗ[R] (M ⧸ range (f - LinearMap.id))` for
  invertible periods.

## Main results

- `PaperLib.LinearMap.fixedNorm_comp_self`, `PaperLib.LinearMap.fixedNorm_apply_self`,
  `PaperLib.LinearMap.subtype_comp_fixedNorm_sq`, `PaperLib.LinearMap.nsmul_mem_range_fixedNorm`,
  `PaperLib.LinearMap.nsmul_quotient_range_fixedNorm_eq_zero`,
  `PaperLib.LinearMap.nsmul_sub_coe_fixedNorm_mem_range_sub_id`,
  `PaperLib.LinearMap.range_sub_id_le_ker_fixedNorm`,
  `PaperLib.LinearMap.nsmul_mem_range_sub_id_of_mem_ker_fixedNorm`,
  `PaperLib.LinearMap.nsmul_eq_zero_of_mem_fixedSubmodule_of_mem_range_sub_id`: cyclic norm
  identities and Tate defect `n`-torsion bounds.
- `PaperLib.LinearMap.coinvariantFixedNorm_comp_mkQ_comp_subtype`,
  `PaperLib.LinearMap.mkQ_comp_subtype_comp_coinvariantFixedNorm`,
  `PaperLib.LinearMap.fixedNorm_mul`: coinvariant norm composites and period multiplicativity.
- `PaperLib.LinearMap.sub_fixedNormIdempotent_mem_range_sub_id`,
  `PaperLib.LinearMap.isCompl_fixedSubmodule_range_sub_id_of_invertible`: Maschke projection
  decompositions and direct-sum complementarity for invertible periods.
- `PaperLib.LinearMap.fixedSubmodule_prodComm_zmod_two_eq_range_sub_id`,
  `PaperLib.LinearMap.not_isCompl_fixedSubmodule_range_sub_id_prodComm_zmod_two`,
  `PaperLib.LinearMap.surjective_fixedNorm_prodComm_zmod_two`,
  `PaperLib.LinearMap.range_fixedNorm_id_two_zmod_two_eq_bot`,
  `PaperLib.LinearMap.ker_fixedNorm_id_two_zmod_two_ne_range_sub_id`,
  `PaperLib.LinearMap.isCompl_fixedSubmodule_range_sub_id_prodComm_rat`: modular counterexamples
  and characteristic-zero splitting example.

## References

* [H. Cartan and S. Eilenberg, *Homological Algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Princeton, NJ, Ch. XII, Sections 1--2, 7, MR77480.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. XVIII, Sections 1--2,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

fixed submodule, cyclic norm, coinvariants, Tate defect, Maschke splitting
-/

public section

open LinearMap

namespace PaperLib.LinearMap

/-! ### Cyclic Norm Identities and Tate Defect Annihilation -/

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (f : M →ₗ[R] M) {n : ℕ}

/-- Precomposing the cyclic norm `f.fixedNorm hn` with `f` leaves `f.fixedNorm hn` unchanged. -/
theorem fixedNorm_comp_self (hn : f ^ n = 1) :
    f.fixedNorm hn ∘ₗ f = f.fixedNorm hn := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [comp_apply, coe_fixedNorm, coe_fixedNorm]
  cases n with
  | zero => simp
  | succ m =>
    have hstep : ∀ i, (f ^ i) (f x) = (f ^ (i + 1)) x := fun i ↦ by
      rw [pow_succ, mul_apply_eq_comp]
    simp_rw [hstep]
    rw [Finset.sum_range_succ, hn, one_apply_eq_self, Finset.sum_range_succ', pow_zero,
      one_apply_eq_self, add_comm]

/-- Evaluating `f.fixedNorm hn` at `f x` equals `f.fixedNorm hn x`. -/
theorem fixedNorm_apply_self (hn : f ^ n = 1) (x : M) :
    f.fixedNorm hn (f x) = f.fixedNorm hn x :=
  DFunLike.congr_fun (fixedNorm_comp_self f hn) x

/-- The ambient cyclic norm endomorphism `f.fixedSubmodule.subtype ∘ₗ f.fixedNorm hn` satisfies
`(ι_f ∘ N_{f,n}) ^ 2 = n • (ι_f ∘ N_{f,n})`. -/
theorem subtype_comp_fixedNorm_sq (hn : f ^ n = 1) :
    (f.fixedSubmodule.subtype ∘ₗ f.fixedNorm hn) ^ 2 =
      n • (f.fixedSubmodule.subtype ∘ₗ f.fixedNorm hn) := by
  rw [sq, Module.End.mul_eq_comp, comp_assoc, ← comp_assoc (f.fixedNorm hn),
    fixedNorm_comp_subtype]
  ext x
  simp [Finset.smul_sum]

/-- Every `n`-multiple `n • v` of a fixed vector `v : f.fixedSubmodule` belongs to
`range (f.fixedNorm hn)`. -/
theorem nsmul_mem_range_fixedNorm (hn : f ^ n = 1) (v : f.fixedSubmodule) :
    n • v ∈ range (f.fixedNorm hn) :=
  ⟨v, f.fixedNorm_coe hn v⟩

/-- Multiplicativity of the cyclic norm across period multiples: if `f ^ m = 1`, then
`f ^ (m * k) = 1` and `f.fixedNorm hmk = k • f.fixedNorm hm`. -/
theorem fixedNorm_mul {m k : ℕ} (hm : f ^ m = 1)
    (hmk : f ^ (m * k) = 1 := by rw [pow_mul, hm, one_pow]) :
    f.fixedNorm hmk = k • f.fixedNorm hm := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [coe_fixedNorm, LinearMap.smul_apply, Submodule.coe_smul_of_tower, coe_fixedNorm]
  have hsum : ∀ j : ℕ, ∑ i ∈ Finset.range (m * j), (f ^ i) x =
      j • ∑ i ∈ Finset.range m, (f ^ i) x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, add_smul, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [add_comm (m * j) r, pow_add, mul_apply_eq_comp, pow_mul, hm, one_pow,
        one_apply_eq_self]
  exact hsum k

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (f : M →ₗ[R] M) {n : ℕ}

/-- Every element of the invariant Tate defect quotient `f.fixedSubmodule ⧸ range (f.fixedNorm hn)`
is annihilated by `n`. -/
theorem nsmul_quotient_range_fixedNorm_eq_zero (hn : f ^ n = 1)
    (q : f.fixedSubmodule ⧸ range (f.fixedNorm hn)) :
    n • q = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact nsmul_mem_range_fixedNorm f hn v

private lemma pow_apply_sub_self_mem_range_sub_id (i : ℕ) (x : M) :
    (f ^ i) x - x ∈ range (f - LinearMap.id) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hsplit : (f ^ (i + 1)) x - x =
        (f - LinearMap.id : M →ₗ[R] M) ((f ^ i) x) + ((f ^ i) x - x) := by
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, id_apply]
      abel
    rw [hsplit]
    exact add_mem (mem_range_self _ _) ih

/-- Explicit telescoping identity `n • x - (f.fixedNorm hn x : M) = -∑ i ∈ range n, (f^i x - x)`. -/
theorem nsmul_sub_coe_fixedNorm_eq (hn : f ^ n = 1) (x : M) :
    n • x - (f.fixedNorm hn x : M) = -∑ i ∈ Finset.range n, ((f ^ i) x - x) := by
  rw [coe_fixedNorm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, neg_sub]

/-- **Coboundary decomposition of `n • x`**: for every `x : M`, `n • x - (f.fixedNorm hn x : M)`
belongs to `range (f - id)`. -/
theorem nsmul_sub_coe_fixedNorm_mem_range_sub_id (hn : f ^ n = 1) (x : M) :
    n • x - (f.fixedNorm hn x : M) ∈ range (f - LinearMap.id) := by
  rw [nsmul_sub_coe_fixedNorm_eq]
  exact neg_mem (Submodule.sum_mem _ fun i _ ↦ pow_apply_sub_self_mem_range_sub_id f i x)

/-- The coboundary submodule `range (f - id)` is contained in `ker (f.fixedNorm hn)`. -/
theorem range_sub_id_le_ker_fixedNorm (hn : f ^ n = 1) :
    range (f - LinearMap.id) ≤ ker (f.fixedNorm hn) := by
  rintro _ ⟨x, rfl⟩
  rw [mem_ker, LinearMap.sub_apply, id_apply, map_sub, fixedNorm_apply_self, sub_self]

/-- Every `x ∈ ker (f.fixedNorm hn)` satisfies `n • x ∈ range (f - id)`; hence `n` annihilates the
coinvariant Tate defect `ker (f.fixedNorm hn) ⧸ range (f - id)`. -/
theorem nsmul_mem_range_sub_id_of_mem_ker_fixedNorm (hn : f ^ n = 1) {x : M}
    (hx : x ∈ ker (f.fixedNorm hn)) :
    n • x ∈ range (f - LinearMap.id) := by
  have hmem := nsmul_sub_coe_fixedNorm_mem_range_sub_id f hn x
  rw [mem_ker.mp hx, ZeroMemClass.coe_zero, sub_zero] at hmem
  exact hmem

/-- Every vector lying in the intersection `f.fixedSubmodule ⊓ range (f - id)` is `n`-torsion
(`n • x = 0`). -/
theorem nsmul_eq_zero_of_mem_fixedSubmodule_of_mem_range_sub_id (hn : f ^ n = 1) {x : M}
    (hfix : x ∈ f.fixedSubmodule) (hcob : x ∈ range (f - LinearMap.id)) :
    n • x = 0 := by
  have hker : f.fixedNorm hn x = 0 := range_sub_id_le_ker_fixedNorm f hn hcob
  have hval : (f.fixedNorm hn x : M) = n • x := by
    simpa [Submodule.coe_smul_of_tower] using
      congrArg Subtype.val (f.fixedNorm_coe hn ⟨x, hfix⟩)
  rw [← hval, hker, ZeroMemClass.coe_zero]

/-- Induced $R$-linear cyclic norm $\overline{N}_{f,n} : M / \mathrm{im}(f - \mathrm{id}_M) \to M^f$
on the coinvariant quotient. -/
def coinvariantFixedNorm (hn : f ^ n = 1) :
    (M ⧸ range (f - LinearMap.id)) →ₗ[R] f.fixedSubmodule :=
  (range (f - LinearMap.id)).liftQ (f.fixedNorm hn) (range_sub_id_le_ker_fixedNorm f hn)

/-- Definitional expression for `coinvariantFixedNorm` via `Submodule.liftQ`. -/
theorem coinvariantFixedNorm_def (hn : f ^ n = 1) :
    coinvariantFixedNorm f hn =
      (range (f - LinearMap.id)).liftQ (f.fixedNorm hn) (range_sub_id_le_ker_fixedNorm f hn) := by
  rfl

/-- Evaluating `coinvariantFixedNorm` on a quotient coset `Submodule.Quotient.mk x` yields
`f.fixedNorm hn x`. -/
@[simp, grind =]
theorem coinvariantFixedNorm_mk (hn : f ^ n = 1) (x : M) :
    coinvariantFixedNorm f hn (Submodule.Quotient.mk x) = f.fixedNorm hn x := by
  rfl

/-- Precomposing `coinvariantFixedNorm` with the quotient projection recovers `f.fixedNorm hn`. -/
@[simp]
theorem coinvariantFixedNorm_comp_mkQ (hn : f ^ n = 1) :
    coinvariantFixedNorm f hn ∘ₗ (range (f - LinearMap.id)).mkQ = f.fixedNorm hn := by
  ext x
  rfl

/-- The composite `M^f → M → M_f → M^f` equals `n • id`. -/
theorem coinvariantFixedNorm_comp_mkQ_comp_subtype (hn : f ^ n = 1) :
    coinvariantFixedNorm f hn ∘ₗ (range (f - LinearMap.id)).mkQ ∘ₗ f.fixedSubmodule.subtype =
      n • LinearMap.id := by
  rw [← comp_assoc, coinvariantFixedNorm_comp_mkQ, fixedNorm_comp_subtype]

/-- The composite `M_f → M^f → M → M_f` equals `n • id`. -/
theorem mkQ_comp_subtype_comp_coinvariantFixedNorm (hn : f ^ n = 1) :
    ((range (f - LinearMap.id)).mkQ ∘ₗ f.fixedSubmodule.subtype) ∘ₗ coinvariantFixedNorm f hn =
      n • LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [comp_apply, comp_apply, coinvariantFixedNorm_mk, Submodule.coe_subtype,
    Submodule.mkQ_apply, LinearMap.smul_apply, id_apply, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq]
  simpa only [neg_sub] using neg_mem (nsmul_sub_coe_fixedNorm_mem_range_sub_id f hn x)

end CommRing

/-! ### Maschke Invariant–Coboundary Splitting for Invertible Periods -/

section MaschkeCommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (f : M →ₗ[R] M) {n : ℕ}

/-- Normalized cyclic averaging retraction $\pi_{f,n} = n^{-1} N_{f,n} : M \to M^f$ when `(n : R)`
is invertible. -/
def fixedNormRetraction (hn : f ^ n = 1) [Invertible (n : R)] :
    M →ₗ[R] f.fixedSubmodule :=
  ⅟(n : R) • f.fixedNorm hn

/-- Definitional expression for `fixedNormRetraction` as `⅟(n : R) • f.fixedNorm hn`. -/
theorem fixedNormRetraction_def (hn : f ^ n = 1) [Invertible (n : R)] :
    fixedNormRetraction f hn = ⅟(n : R) • f.fixedNorm hn := by
  rfl

/-- Pointwise formula for `fixedNormRetraction`. -/
@[grind =]
theorem fixedNormRetraction_apply (hn : f ^ n = 1) [Invertible (n : R)] (x : M) :
    fixedNormRetraction f hn x = ⅟(n : R) • f.fixedNorm hn x := by
  rfl

/-- Ambient value of `fixedNormRetraction f hn x` as the normalized sum of iterates. -/
@[simp, grind =]
theorem coe_fixedNormRetraction_apply (hn : f ^ n = 1) [Invertible (n : R)] (x : M) :
    (fixedNormRetraction f hn x : M) = ⅟(n : R) • ∑ i ∈ Finset.range n, (f ^ i) x := by
  rw [fixedNormRetraction_apply, Submodule.coe_smul, coe_fixedNorm]

/-- `fixedNormRetraction` fixes every vector in `f.fixedSubmodule`. -/
@[simp]
theorem fixedNormRetraction_coe (hn : f ^ n = 1) [Invertible (n : R)] (v : f.fixedSubmodule) :
    fixedNormRetraction f hn v = v := by
  rw [fixedNormRetraction_apply, fixedNorm_coe, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    invOf_mul_self, one_smul]

/-- `fixedNormRetraction` is an $R$-linear retraction of `f.fixedSubmodule.subtype`. -/
@[simp]
theorem fixedNormRetraction_comp_subtype (hn : f ^ n = 1) [Invertible (n : R)] :
    fixedNormRetraction f hn ∘ₗ f.fixedSubmodule.subtype = LinearMap.id := by
  ext v
  exact congrArg Subtype.val (fixedNormRetraction_coe f hn v)

/-- `fixedNormRetraction` is surjective onto `f.fixedSubmodule`. -/
theorem surjective_fixedNormRetraction (hn : f ^ n = 1) [Invertible (n : R)] :
    Function.Surjective (fixedNormRetraction f hn) :=
  fun v ↦ ⟨v, fixedNormRetraction_coe f hn v⟩

/-- `fixedNormRetraction` is invariant under precomposition by `f`. -/
theorem fixedNormRetraction_comp_self (hn : f ^ n = 1) [Invertible (n : R)] :
    fixedNormRetraction f hn ∘ₗ f = fixedNormRetraction f hn := by
  rw [fixedNormRetraction_def, smul_comp, fixedNorm_comp_self]

/-- Normalized cyclic averaging idempotent $P_{f,n} = \iota_f \circ \pi_{f,n} : M \to M$. -/
def fixedNormIdempotent (hn : f ^ n = 1) [Invertible (n : R)] : M →ₗ[R] M :=
  f.fixedSubmodule.subtype ∘ₗ fixedNormRetraction f hn

/-- Definitional expression for `fixedNormIdempotent` as `f.fixedSubmodule.subtype ∘ₗ
fixedNormRetraction f hn`. -/
theorem fixedNormIdempotent_def (hn : f ^ n = 1) [Invertible (n : R)] :
    fixedNormIdempotent f hn = f.fixedSubmodule.subtype ∘ₗ fixedNormRetraction f hn := by
  rfl

/-- Pointwise value of `fixedNormIdempotent` as the ambient coercion of `fixedNormRetraction`. -/
@[grind =]
theorem fixedNormIdempotent_apply (hn : f ^ n = 1) [Invertible (n : R)] (x : M) :
    fixedNormIdempotent f hn x = (fixedNormRetraction f hn x : M) := by
  rfl

/-- `fixedNormIdempotent` is an idempotent endomorphism (`P ^ 2 = P`). -/
theorem isIdempotentElem_fixedNormIdempotent (hn : f ^ n = 1) [Invertible (n : R)] :
    IsIdempotentElem (fixedNormIdempotent f hn) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp, fixedNormIdempotent_def, comp_assoc,
    ← comp_assoc (fixedNormRetraction f hn), fixedNormRetraction_comp_subtype, id_comp]

/-- Postcomposing `fixedNormIdempotent` with `f` recovers `fixedNormIdempotent`. -/
theorem comp_fixedNormIdempotent (hn : f ^ n = 1) [Invertible (n : R)] :
    f ∘ₗ fixedNormIdempotent f hn = fixedNormIdempotent f hn := by
  ext x
  exact (fixedNormRetraction f hn x).property

/-- Precomposing `fixedNormIdempotent` with `f` recovers `fixedNormIdempotent`. -/
theorem fixedNormIdempotent_comp (hn : f ^ n = 1) [Invertible (n : R)] :
    fixedNormIdempotent f hn ∘ₗ f = fixedNormIdempotent f hn := by
  rw [fixedNormIdempotent_def, comp_assoc, fixedNormRetraction_comp_self]

/-- `fixedNormIdempotent` commutes with `f`. -/
theorem commute_fixedNormIdempotent (hn : f ^ n = 1) [Invertible (n : R)] :
    Commute f (fixedNormIdempotent f hn) := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    comp_fixedNormIdempotent, fixedNormIdempotent_comp]

/-- When `(n : R)` is invertible, `range (fixedNormIdempotent f hn) = f.fixedSubmodule`. -/
@[simp]
theorem range_fixedNormIdempotent (hn : f ^ n = 1) [Invertible (n : R)] :
    range (fixedNormIdempotent f hn) = f.fixedSubmodule := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (fixedNormRetraction f hn y).property
  · intro hx
    exact ⟨x, congrArg Subtype.val (fixedNormRetraction_coe f hn ⟨x, hx⟩)⟩

/-- When `(n : R)` is invertible, `f.fixedNorm hn` is surjective onto `f.fixedSubmodule`. -/
theorem range_fixedNorm_of_invertible (hn : f ^ n = 1) [Invertible (n : R)] :
    range (f.fixedNorm hn) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  refine ⟨⅟(n : R) • (v : M), ?_⟩
  rw [map_smul, fixedNorm_coe, ← Nat.cast_smul_eq_nsmul R, smul_smul, invOf_mul_self, one_smul]

end MaschkeCommSemiring

section MaschkeCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (f : M →ₗ[R] M) {n : ℕ}

/-- When `(n : R)` is invertible, `ker (f.fixedNorm hn) = range (f - id)`. -/
theorem ker_fixedNorm_of_invertible (hn : f ^ n = 1) [Invertible (n : R)] :
    ker (f.fixedNorm hn) = range (f - LinearMap.id) := by
  refine le_antisymm ?_ (range_sub_id_le_ker_fixedNorm f hn)
  intro x hx
  have hnsmul : (n : R) • x ∈ range (f - LinearMap.id) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem_range_sub_id_of_mem_ker_fixedNorm f hn hx
  have hx_eq : ⅟(n : R) • ((n : R) • x) = x := by
    rw [smul_smul, invOf_mul_self, one_smul]
  rw [← hx_eq]
  exact Submodule.smul_mem _ _ hnsmul

/-- When `(n : R)` is invertible, `ker (fixedNormRetraction f hn) = range (f - id)`. -/
@[simp]
theorem ker_fixedNormRetraction (hn : f ^ n = 1) [Invertible (n : R)] :
    ker (fixedNormRetraction f hn) = range (f - LinearMap.id) := by
  rw [← ker_fixedNorm_of_invertible f hn]
  ext x
  rw [mem_ker, mem_ker, fixedNormRetraction_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  have hmul := congrArg ((n : R) • ·) h
  simpa only [smul_smul, mul_invOf_self, one_smul, smul_zero] using hmul

/-- When `(n : R)` is invertible, `ker (fixedNormIdempotent f hn) = range (f - id)`. -/
@[simp]
theorem ker_fixedNormIdempotent (hn : f ^ n = 1) [Invertible (n : R)] :
    ker (fixedNormIdempotent f hn) = range (f - LinearMap.id) := by
  rw [← ker_fixedNormRetraction f hn]
  ext x
  rw [mem_ker, mem_ker, fixedNormIdempotent_apply, Subtype.ext_iff, ZeroMemClass.coe_zero]

/-- For every `x : M`, the coboundary projection `x - fixedNormIdempotent f hn x` belongs to
`range (f - id)`. -/
theorem sub_fixedNormIdempotent_mem_range_sub_id (hn : f ^ n = 1) [Invertible (n : R)] (x : M) :
    x - fixedNormIdempotent f hn x ∈ range (f - LinearMap.id) := by
  have hmem := Submodule.smul_mem (range (f - LinearMap.id)) (⅟(n : R))
    (nsmul_sub_coe_fixedNorm_mem_range_sub_id f hn x)
  have hrew : ⅟(n : R) • (n • x - (f.fixedNorm hn x : M)) = x - fixedNormIdempotent f hn x := by
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul R, smul_smul, invOf_mul_self, one_smul,
      fixedNormIdempotent_apply, fixedNormRetraction_apply, Submodule.coe_smul]
  rwa [hrew] at hmem

/-- **Maschke invariant–coboundary splitting**: if `f ^ n = 1` and `(n : R)` is invertible, then
`f.fixedSubmodule` and `range (f - id)` are complementary direct summands of `M`. -/
theorem isCompl_fixedSubmodule_range_sub_id_of_invertible (hn : f ^ n = 1) [Invertible (n : R)] :
    IsCompl f.fixedSubmodule (range (f - LinearMap.id)) := by
  rw [← ker_fixedNormRetraction f hn]
  exact LinearMap.isCompl_of_proj (fixedNormRetraction_coe f hn)

/-- Constructive Maschke direct-sum decomposition
$M \simeq_R M^f \times \mathrm{im}(f - \mathrm{id}_M)$ sending $x$ to
$(\pi_{f,n}(x),\, x - P_{f,n}(x))$ and $(v, w)$ to $\iota_f(v) + w$. -/
def fixedSubmoduleProdRangeSubIdEquiv (hn : f ^ n = 1) [Invertible (n : R)] :
    M ≃ₗ[R] f.fixedSubmodule × range (f - LinearMap.id) where
  toFun x := (fixedNormRetraction f hn x,
    ⟨x - fixedNormIdempotent f hn x, sub_fixedNormIdempotent_mem_range_sub_id f hn x⟩)
  invFun vw := (vw.1 : M) + (vw.2 : M)
  left_inv x := add_sub_cancel _ _
  right_inv := by
    rintro ⟨v, w⟩
    have hw_ker : fixedNormRetraction f hn (w : M) = 0 := by
      rw [← mem_ker, ker_fixedNormRetraction]
      exact w.property
    have hfst : fixedNormRetraction f hn ((v : M) + (w : M)) = v := by
      rw [map_add, fixedNormRetraction_coe, hw_ker, add_zero]
    ext
    · exact congrArg Subtype.val hfst
    · simp [fixedNormIdempotent_apply, hfst]
  map_add' x y := by
    ext
    · simp
    · simp only [map_add, Submodule.coe_add, Prod.snd_add]
      abel
  map_smul' r x := by
    ext
    · simp
    · simp [smul_sub]

/-- Definitional formula for `fixedSubmoduleProdRangeSubIdEquiv`. -/
theorem fixedSubmoduleProdRangeSubIdEquiv_def (hn : f ^ n = 1) [Invertible (n : R)] (x : M) :
    fixedSubmoduleProdRangeSubIdEquiv f hn x =
      (fixedNormRetraction f hn x,
        ⟨x - fixedNormIdempotent f hn x, sub_fixedNormIdempotent_mem_range_sub_id f hn x⟩) := by
  rfl

/-- First coordinate of `fixedSubmoduleProdRangeSubIdEquiv f hn x`. -/
@[simp, grind =]
theorem fixedSubmoduleProdRangeSubIdEquiv_apply_fst (hn : f ^ n = 1) [Invertible (n : R)]
    (x : M) :
    (fixedSubmoduleProdRangeSubIdEquiv f hn x).1 = fixedNormRetraction f hn x := by
  rfl

/-- Ambient second coordinate of `fixedSubmoduleProdRangeSubIdEquiv f hn x`. -/
@[simp, grind =]
theorem coe_fixedSubmoduleProdRangeSubIdEquiv_apply_snd (hn : f ^ n = 1) [Invertible (n : R)]
    (x : M) :
    ((fixedSubmoduleProdRangeSubIdEquiv f hn x).2 : M) = x - fixedNormIdempotent f hn x := by
  rfl

/-- Inverse evaluation of `fixedSubmoduleProdRangeSubIdEquiv`. -/
@[simp, grind =]
theorem fixedSubmoduleProdRangeSubIdEquiv_symm_apply (hn : f ^ n = 1) [Invertible (n : R)]
    (vw : f.fixedSubmodule × range (f - LinearMap.id)) :
    (fixedSubmoduleProdRangeSubIdEquiv f hn).symm vw = (vw.1 : M) + (vw.2 : M) := by
  rfl

/-- Constructive $R$-linear isomorphism $M^f \simeq_R M / \mathrm{im}(f - \mathrm{id}_M)$ when
`f ^ n = 1` and `(n : R)` is invertible, with inverse `⅟(n : R) • coinvariantFixedNorm f hn`. -/
def fixedSubmoduleCoinvariantEquivOfInvertible (hn : f ^ n = 1) [Invertible (n : R)] :
    f.fixedSubmodule ≃ₗ[R] (M ⧸ range (f - LinearMap.id)) :=
  LinearEquiv.ofLinearMap
    ((range (f - LinearMap.id)).mkQ ∘ₗ f.fixedSubmodule.subtype)
    (⅟(n : R) • coinvariantFixedNorm f hn)
    (by
      rw [comp_smul, mkQ_comp_subtype_comp_coinvariantFixedNorm, ← Nat.cast_smul_eq_nsmul R,
        smul_smul, invOf_mul_self, one_smul])
    (by
      rw [smul_comp, coinvariantFixedNorm_comp_mkQ_comp_subtype,
        ← Nat.cast_smul_eq_nsmul R, smul_smul, invOf_mul_self, one_smul])

/-- Underlying linear map of `fixedSubmoduleCoinvariantEquivOfInvertible`. -/
theorem fixedSubmoduleCoinvariantEquivOfInvertible_def (hn : f ^ n = 1) [Invertible (n : R)] :
    (fixedSubmoduleCoinvariantEquivOfInvertible f hn).toLinearMap =
      (range (f - LinearMap.id)).mkQ ∘ₗ f.fixedSubmodule.subtype := by
  rfl

/-- Forward evaluation of `fixedSubmoduleCoinvariantEquivOfInvertible` on a fixed vector `v`. -/
@[simp, grind =]
theorem fixedSubmoduleCoinvariantEquivOfInvertible_apply (hn : f ^ n = 1) [Invertible (n : R)]
    (v : f.fixedSubmodule) :
    fixedSubmoduleCoinvariantEquivOfInvertible f hn v = Submodule.Quotient.mk (v : M) := by
  rfl

/-- Inverse evaluation of `fixedSubmoduleCoinvariantEquivOfInvertible` on a coinvariant coset. -/
@[simp, grind =]
theorem fixedSubmoduleCoinvariantEquivOfInvertible_symm_apply (hn : f ^ n = 1)
    [Invertible (n : R)] (q : M ⧸ range (f - LinearMap.id)) :
    (fixedSubmoduleCoinvariantEquivOfInvertible f hn).symm q =
      ⅟(n : R) • coinvariantFixedNorm f hn q := by
  rfl

end MaschkeCommRing

/-! ### Characteristic-Two Counterexamples and Rational Maschke Splitting -/

section CounterexamplesAndWitnesses

private lemma prodComm_sq_eq_one (R : Type*) [Semiring R] :
    ((LinearEquiv.prodComm R R R).toLinearMap) ^ 2 = 1 := by
  apply LinearMap.ext
  rintro ⟨x₁, x₂⟩
  simp [sq]

/-- Over `ZMod 2`, the coordinate swap `S(x₁, x₂) = (x₂, x₁)` on `ZMod 2 × ZMod 2` has identical
fixed submodule and coboundary submodule `S.fixedSubmodule = range (S - id)` (the diagonal line). -/
theorem fixedSubmodule_prodComm_zmod_two_eq_range_sub_id :
    (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap.fixedSubmodule =
      range ((LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap - LinearMap.id) := by
  ext ⟨x₁, x₂⟩
  rw [mem_fixedSubmodule_iff, mem_range]
  constructor
  · intro hfix
    have hx : x₂ = x₁ := congrArg Prod.fst hfix
    rw [hx]
    refine ⟨(0, x₁), ?_⟩
    apply Prod.ext
    · simp
    · simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearEquiv.prodComm_apply,
        Prod.swap_prod_mk, id_apply, Prod.snd_sub]
      rw [sub_eq_add_neg, zero_add, CharTwo.neg_eq]
  · rintro ⟨⟨a, b⟩, hab⟩
    have ha : b - a = x₁ := congrArg Prod.fst hab
    have hb : a - b = x₂ := congrArg Prod.snd hab
    subst ha hb
    have hswap : b - a = a - b := by
      rw [sub_eq_add_neg, sub_eq_add_neg, CharTwo.neg_eq, CharTwo.neg_eq, add_comm]
    exact Prod.ext hswap.symm hswap

/-- Over `ZMod 2`, the fixed subspace and coboundary subspace of the coordinate swap on
`ZMod 2 × ZMod 2` fail disjointness (`M^S ⊓ range (S - id) ≠ ⊥`). -/
theorem not_disjoint_fixedSubmodule_range_sub_id_prodComm_zmod_two :
    ¬ Disjoint (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap.fixedSubmodule
        (range ((LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap - LinearMap.id)) := by
  rw [← fixedSubmodule_prodComm_zmod_two_eq_range_sub_id, disjoint_self, Submodule.eq_bot_iff]
  push Not
  exact ⟨(1, 1), rfl, by decide⟩

/-- Over `ZMod 2`, the fixed subspace and coboundary subspace of the coordinate swap on
`ZMod 2 × ZMod 2` fail codisjointness (`M^S ⊔ range (S - id) ≠ ⊤`). -/
theorem not_codisjoint_fixedSubmodule_range_sub_id_prodComm_zmod_two :
    ¬ Codisjoint (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap.fixedSubmodule
        (range ((LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap - LinearMap.id)) := by
  rw [← fixedSubmodule_prodComm_zmod_two_eq_range_sub_id, codisjoint_self, Submodule.eq_top_iff']
  push Not
  refine ⟨(1, 0), ?_⟩
  rw [mem_fixedSubmodule_iff]
  decide

/-- Over `ZMod 2`, Maschke splitting fails for the order-`2` coordinate swap on
`ZMod 2 × ZMod 2`. -/
theorem not_isCompl_fixedSubmodule_range_sub_id_prodComm_zmod_two :
    ¬ IsCompl (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap.fixedSubmodule
        (range ((LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap - LinearMap.id)) :=
  fun h ↦ not_disjoint_fixedSubmodule_range_sub_id_prodComm_zmod_two h.disjoint

/-- Despite `2 = 0` in `ZMod 2`, the order-`2` cyclic norm of the coordinate swap on
`ZMod 2 × ZMod 2` is surjective onto the fixed subspace (`M^S / im(N_{S,2}) = 0`). -/
theorem surjective_fixedNorm_prodComm_zmod_two :
    Function.Surjective
      (((LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap).fixedNorm (n := 2)
        (by apply LinearMap.ext; rintro ⟨x₁, x₂⟩; simp [sq])) := by
  rintro ⟨⟨a, b⟩, hfix⟩
  have hab : b = a := congrArg Prod.fst (mem_fixedSubmodule_iff.mp hfix)
  refine ⟨(a, 0), ?_⟩
  apply Subtype.ext
  rw [coe_fixedNorm, Finset.sum_range_succ, Finset.sum_range_one]
  simp [hab]

/-- Viewing `id : ZMod 2 →ₗ[ZMod 2] ZMod 2` as periodic of exponent `2`, its cyclic norm has zero
image (`range (fixedNorm _) = ⊥`) inside `id.fixedSubmodule = ⊤` (nonzero invariant Tate defect). -/
theorem range_fixedNorm_id_two_zmod_two_eq_bot
    (hid2 : (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) ^ 2 = 1 := by
      rw [← Module.End.one_eq_id, one_pow]) :
    range ((LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2).fixedNorm hid2) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  rw [Submodule.mem_bot]
  apply Subtype.ext
  rw [coe_fixedNorm, Finset.sum_range_succ, Finset.sum_range_one]
  simpa using CharTwo.add_self_eq_zero x

/-- Viewing `id : ZMod 2 →ₗ[ZMod 2] ZMod 2` as periodic of exponent `2`, `ker (fixedNorm _) ≠
range (id - id)` (nonzero coinvariant Tate defect). -/
theorem ker_fixedNorm_id_two_zmod_two_ne_range_sub_id
    (hid2 : (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) ^ 2 = 1 := by
      rw [← Module.End.one_eq_id, one_pow]) :
    ker ((LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2).fixedNorm hid2) ≠
      range ((LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) - LinearMap.id) := by
  rw [sub_self, range_zero]
  intro h
  have h1 : (1 : ZMod 2) ∈ ker ((LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2).fixedNorm hid2) := by
    rw [mem_ker]
    apply Subtype.ext
    rw [coe_fixedNorm, Finset.sum_range_succ, Finset.sum_range_one]
    decide
  rw [h, Submodule.mem_bot] at h1
  exact one_ne_zero h1

/-- Positive characteristic-zero Maschke splitting example over `ℚ`: for the order-`2` coordinate
swap on `ℚ × ℚ`, the fixed subspace and coboundary subspace are complementary direct summands. -/
theorem isCompl_fixedSubmodule_range_sub_id_prodComm_rat :
    IsCompl (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap.fixedSubmodule
      (range ((LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap - LinearMap.id)) := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact isCompl_fixedSubmodule_range_sub_id_of_invertible
    (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap (prodComm_sq_eq_one ℚ)

end CounterexamplesAndWitnesses

end PaperLib.LinearMap
