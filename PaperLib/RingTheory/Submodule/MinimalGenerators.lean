/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Coeff

/-!
# Inclusion-Minimal Generating Sets of Submodules and Ideals

This module develops reusable infrastructure for inclusion-minimal (irredundant) generating sets of
submodules over semirings and ideals in rings, establishing proper-subset characterizations,
invariance under linear and ring equivalences, finiteness over finitely generated and Noetherian
modules, finite minimal extraction, span-rank bounds, linear independence over base fields,
submodule/linear-map/ring-homomorphism separation criteria, minimal generation of the unit ideal by
dual products of pairwise coprime non-units, and irreducible-divisor factorizations over principal
ideal domains. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Submodule.IsMinimalGeneratingSet`: predicate stating that no `x ∈ S` lies in
  `Submodule.span R (S \ {x})`.
* `PaperLib.Submodule.IsMinimalGeneratingSetFor`: predicate stating that `Submodule.span R S = p`
  and `S` is an inclusion-minimal generating set over `R`.

## Main results

* `PaperLib.Submodule.isMinimalGeneratingSet_iff`,
  `PaperLib.Submodule.isMinimalGeneratingSet_iff_forall_ssubset`,
  `PaperLib.Submodule.isMinimalGeneratingSet_iff_forall_subset_span_eq`: proper-subset and
  subset-rigidity characterizations of inclusion-minimal generating sets.
* `PaperLib.Submodule.isMinimalGeneratingSetFor_iff`,
  `PaperLib.Submodule.IsMinimalGeneratingSetFor.span_eq`,
  `PaperLib.Submodule.IsMinimalGeneratingSetFor.isMinimalGeneratingSet`: basic projections for
  minimal generating sets of a given submodule.
* `PaperLib.Submodule.isMinimalGeneratingSet_empty`,
  `PaperLib.Submodule.IsMinimalGeneratingSet.zero_notMem`,
  `PaperLib.Submodule.isMinimalGeneratingSet_singleton_iff`,
  `PaperLib.Submodule.IsMinimalGeneratingSet.subset`: structural properties of minimal generating
  sets.
* `PaperLib.Submodule.IsMinimalGeneratingSet.image_linearEquiv`,
  `PaperLib.Submodule.isMinimalGeneratingSet_image_linearEquiv_iff`,
  `PaperLib.Submodule.IsMinimalGeneratingSet.image_ringEquiv`,
  `PaperLib.Submodule.isMinimalGeneratingSet_image_ringEquiv_iff`: invariance under linear
  equivalences and ring isomorphisms.
* `PaperLib.Submodule.IsMinimalGeneratingSet.finite_of_fg`,
  `PaperLib.Submodule.IsMinimalGeneratingSet.finite_of_isNoetherian`,
  `PaperLib.Submodule.FG.exists_finset_subset_isMinimalGeneratingSetFor`,
  `PaperLib.Submodule.IsMinimalGeneratingSetFor.spanRank_le_card`,
  `PaperLib.Submodule.IsMinimalGeneratingSetFor.spanFinrank_le_ncard`: finiteness, minimal finite
  extraction from spanning sets, and span-rank comparison bounds.
* `PaperLib.LinearIndepOn.isMinimalGeneratingSet`,
  `PaperLib.Submodule.IsMinimalGeneratingSet.linearIndepOn`: sufficiency of linear independence
  over nontrivial semirings, and `K`-linear independence of minimal ideal generating sets in any
  `K`-algebra over a field `K`.
* `PaperLib.Submodule.isMinimalGeneratingSet_image_of_exists_submodule`,
  `PaperLib.Submodule.isMinimalGeneratingSet_range_of_exists_submodule`,
  `PaperLib.Submodule.isMinimalGeneratingSet_finsetImage_of_exists_submodule`,
  `PaperLib.Submodule.isMinimalGeneratingSet_image_of_exists_linearMap`,
  `PaperLib.Submodule.isMinimalGeneratingSet_range_of_exists_linearMap`,
  `PaperLib.Submodule.isMinimalGeneratingSet_finsetImage_of_exists_linearMap`,
  `PaperLib.Ideal.isMinimalGeneratingSet_image_of_exists_ringHom`,
  `PaperLib.Ideal.isMinimalGeneratingSet_range_of_exists_ringHom`,
  `PaperLib.Ideal.isMinimalGeneratingSet_finsetImage_of_exists_ringHom`: submodule, linear-map, and
  ring-homomorphism separation criteria.
* `PaperLib.Submodule.isMinimalGeneratingSetFor_top_pair_two_three_int`,
  `PaperLib.Submodule.not_isMinimalGeneratingSet_one_two_int`,
  `PaperLib.Submodule.spanFinrank_lt_ncard_pair_two_three_int`,
  `PaperLib.Submodule.linearIndepOn_one_X_rat`,
  `PaperLib.Submodule.not_isMinimalGeneratingSet_one_X_rat`,
  `PaperLib.Submodule.linearIndepOn_and_not_isMinimalGeneratingSet_one_X_rat`: separation examples
  on `{2, 3}, {1, 2} ⊂ ℤ` and `{1, X} ⊂ ℚ[X]`.
* `PaperLib.Ideal.isMinimalGeneratingSetFor_top_image_prod_erase_of_pairwise_isCoprime`,
  `PaperLib.Ideal.isMinimalGeneratingSetFor_top_finsetImage_prod_erase_of_pairwise_isCoprime`:
  dual products of pairwise coprime non-units minimally generate the unit ideal `⊤`.
* `PaperLib.Ideal.exists_irreducible_divisors_of_isMinimalGeneratingSet`: over a PID, any finite
  inclusion-minimal ideal generating set of cardinality `≥ 2` factors through a nonzero generator
  with unit-ideal cofactors separated by pairwise non-associated irreducibles.

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  doi:10.1017/cbo9781139171762, ISBN 978-0-521-25916-3.
* [F. W. Anderson, K. R. Fuller, *Rings and Categories of Modules*][anderson-fuller1992] (1992),
  2nd ed., Graduate Texts in Mathematics, vol. 13, Springer, doi:10.1007/978-1-4612-4418-9,
  ISBN 978-0-387-97845-1.
* [N. Bourbaki, *Algebra I: Chapters 1–3*][bourbaki1998] (1998), Elements of Mathematics, Springer,
  ISBN 978-3-540-64243-5.
* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*][eisenbud1995] (1995),
  Graduate Texts in Mathematics, vol. 150, Springer, doi:10.1007/978-1-4612-5350-1,
  ISBN 978-3-540-78122-6.
* [M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah-macdonald] (1969),
  Addison-Wesley, MR0242802.

## Tags

submodule, ideal, minimal generating set, irredundant generating set, Noetherian module,
coprime elements, principal ideal domain
-/

public section

open Cardinal

namespace PaperLib

namespace Submodule

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

variable (R) in
/-- A subset `S : Set M` of an `R`-module `M` is an inclusion-minimal generating set if no element
of `S` lies in the `R`-linear span of the remaining elements `S \ {x}`. -/
@[expose]
def IsMinimalGeneratingSet (S : Set M) : Prop :=
  ∀ x ∈ S, x ∉ _root_.Submodule.span R (S \ {x})

/-- Characterization of `PaperLib.Submodule.IsMinimalGeneratingSet` by non-membership in the span
of the remaining elements. -/
theorem isMinimalGeneratingSet_iff {S : Set M} :
    IsMinimalGeneratingSet R S ↔ ∀ x ∈ S, x ∉ _root_.Submodule.span R (S \ {x}) := Iff.rfl

/-- `S : Set M` is an inclusion-minimal generating set over `R` if and only if every proper subset
`T ⊂ S` has strictly smaller `R`-linear span than `S`. -/
theorem isMinimalGeneratingSet_iff_forall_ssubset {S : Set M} :
    IsMinimalGeneratingSet R S ↔
      ∀ T ⊂ S, _root_.Submodule.span R T ≠ _root_.Submodule.span R S := by
  rw [isMinimalGeneratingSet_iff]
  refine ⟨fun hS T hTS hspan ↦ ?_, fun h x hxS hxmem ↦ ?_⟩
  · obtain ⟨x, hxS, hxT⟩ := Set.exists_of_ssubset hTS
    have hle : _root_.Submodule.span R T ≤ _root_.Submodule.span R (S \ {x}) :=
      _root_.Submodule.span_mono fun y hyT ↦ ⟨hTS.subset hyT, fun hyx ↦ hxT (hyx ▸ hyT)⟩
    exact hS x hxS (hle (hspan.symm ▸ _root_.Submodule.subset_span hxS))
  · have hssub : S \ {x} ⊂ S := ⟨Set.sdiff_subset, fun hsub ↦ (hsub hxS).2 rfl⟩
    refine h (S \ {x}) hssub
      (le_antisymm (_root_.Submodule.span_mono Set.sdiff_subset)
        (_root_.Submodule.span_le.mpr fun y hyS ↦ ?_))
    by_cases hyx : y = x
    · exact hyx ▸ hxmem
    · exact _root_.Submodule.subset_span ⟨hyS, hyx⟩

/-- `S : Set M` is an inclusion-minimal generating set over `R` if and only if no proper subset
`T ⊆ S` spans the same `R`-submodule as `S`. -/
theorem isMinimalGeneratingSet_iff_forall_subset_span_eq {S : Set M} :
    IsMinimalGeneratingSet R S ↔
      ∀ T ⊆ S, _root_.Submodule.span R T = _root_.Submodule.span R S → T = S := by
  rw [isMinimalGeneratingSet_iff_forall_ssubset]
  refine ⟨fun h T hTS hspan ↦ ?_, fun h T hTS hspan ↦ hTS.ne (h T hTS.subset hspan)⟩
  by_contra hne
  exact h T (lt_of_le_of_ne hTS hne) hspan

variable (R) in
/-- `S : Set M` is an inclusion-minimal generating set for a submodule `p : Submodule R M` if
`Submodule.span R S = p` and `S` is inclusion-minimal over `R`. -/
@[expose]
def IsMinimalGeneratingSetFor (S : Set M) (p : _root_.Submodule R M) : Prop :=
  _root_.Submodule.span R S = p ∧ IsMinimalGeneratingSet R S

/-- Characterization of `PaperLib.Submodule.IsMinimalGeneratingSetFor` as spanning `p` and being
an inclusion-minimal generating set. -/
theorem isMinimalGeneratingSetFor_iff {S : Set M} {p : _root_.Submodule R M} :
    IsMinimalGeneratingSetFor R S p ↔
      _root_.Submodule.span R S = p ∧ IsMinimalGeneratingSet R S := Iff.rfl

/-- An inclusion-minimal generating set for `p` spans `p`. -/
theorem IsMinimalGeneratingSetFor.span_eq {S : Set M} {p : _root_.Submodule R M}
    (h : IsMinimalGeneratingSetFor R S p) : _root_.Submodule.span R S = p := h.1

/-- An inclusion-minimal generating set for `p` is an inclusion-minimal generating set. -/
theorem IsMinimalGeneratingSetFor.isMinimalGeneratingSet {S : Set M} {p : _root_.Submodule R M}
    (h : IsMinimalGeneratingSetFor R S p) : IsMinimalGeneratingSet R S := h.2

variable (R) in
/-- The empty subset of `M` is vacuously an inclusion-minimal generating set. -/
@[simp]
theorem isMinimalGeneratingSet_empty : IsMinimalGeneratingSet R (∅ : Set M) := by
  rw [isMinimalGeneratingSet_iff]
  simp

/-- Zero never belongs to an inclusion-minimal generating set of a submodule. -/
theorem IsMinimalGeneratingSet.zero_notMem {S : Set M} (hS : IsMinimalGeneratingSet R S) :
    (0 : M) ∉ S := fun h0 ↦ hS 0 h0 (_root_.Submodule.zero_mem _)

/-- A singleton `{x}` is an inclusion-minimal generating set over `R` if and only if its span is
nonzero. -/
theorem isMinimalGeneratingSet_singleton_iff {x : M} :
    IsMinimalGeneratingSet R ({x} : Set M) ↔ _root_.Submodule.span R ({x} : Set M) ≠ ⊥ := by
  rw [isMinimalGeneratingSet_iff]
  simp

/-- Every subset of an inclusion-minimal generating set is again an inclusion-minimal generating
set. -/
theorem IsMinimalGeneratingSet.subset {S T : Set M} (hS : IsMinimalGeneratingSet R S)
    (hTS : T ⊆ S) : IsMinimalGeneratingSet R T :=
  isMinimalGeneratingSet_iff.mpr fun x hxT hxmem ↦
    isMinimalGeneratingSet_iff.mp hS x (hTS hxT)
      (_root_.Submodule.span_mono (Set.sdiff_subset_sdiff_left hTS) hxmem)

/-- `R`-linear equivalences preserve inclusion-minimal submodule generating sets under set image.
-/
theorem IsMinimalGeneratingSet.image_linearEquiv {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {S : Set M} (hS : IsMinimalGeneratingSet R S) :
    IsMinimalGeneratingSet R (e '' S) := by
  rw [isMinimalGeneratingSet_iff] at hS ⊢
  rintro _ ⟨x, hxS, rfl⟩ hmem
  apply hS x hxS
  have himg : (e '' S) \ {e x} = (e : M →ₗ[R] M') '' (S \ {x}) := by
    rw [← Set.image_singleton, ← Set.image_sdiff e.injective]
    rfl
  rw [himg, ← _root_.Submodule.map_span] at hmem
  rcases hmem with ⟨y, hy, hye⟩
  exact e.injective hye ▸ hy

/-- An `R`-linear equivalence preserves and reflects inclusion-minimal submodule generating sets.
-/
theorem isMinimalGeneratingSet_image_linearEquiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') {S : Set M} :
    IsMinimalGeneratingSet R (e '' S) ↔ IsMinimalGeneratingSet R S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_linearEquiv e⟩
  have hpre : e.symm '' (e '' S) = S := by
    ext x
    simp
  exact hpre ▸ h.image_linearEquiv e.symm

/-- Ring isomorphisms preserve inclusion-minimal ideal generating sets under set image. -/
theorem IsMinimalGeneratingSet.image_ringEquiv {T : Type*} [Semiring T] (e : R ≃+* T) {S : Set R}
    (hS : IsMinimalGeneratingSet R S) : IsMinimalGeneratingSet T (e '' S) := by
  rw [isMinimalGeneratingSet_iff] at hS ⊢
  rintro _ ⟨x, hxS, rfl⟩ hmem
  apply hS x hxS
  have himg : (e '' S) \ {e x} = e '' (S \ {x}) := by
    rw [← Set.image_singleton, ← Set.image_sdiff e.injective]
  change e x ∈ _root_.Ideal.span ((e '' S) \ {e x}) at hmem
  rw [himg, ← _root_.Ideal.map_span] at hmem
  rcases (_root_.Ideal.mem_map_iff_of_surjective (e : R →+* T) e.surjective).mp hmem with
    ⟨y, hy, hye⟩
  exact e.injective hye ▸ hy

/-- A ring isomorphism preserves and reflects inclusion-minimal ideal generating sets. -/
theorem isMinimalGeneratingSet_image_ringEquiv_iff {T : Type*} [Semiring T] (e : R ≃+* T)
    {S : Set R} : IsMinimalGeneratingSet T (e '' S) ↔ IsMinimalGeneratingSet R S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_ringEquiv e⟩
  have hpre : e.symm '' (e '' S) = S := by
    ext x
    simp
  exact hpre ▸ h.image_ringEquiv e.symm

/-- Every inclusion-minimal generating set of a finitely generated submodule is finite. -/
theorem IsMinimalGeneratingSet.finite_of_fg {S : Set M} (hS : IsMinimalGeneratingSet R S)
    (hfg : (_root_.Submodule.span R S).FG) : S.Finite := by
  obtain ⟨T, hTS, hspan⟩ := (_root_.Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  exact isMinimalGeneratingSet_iff_forall_subset_span_eq.mp hS T hTS hspan.symm ▸ T.finite_toSet

/-- In a Noetherian module, every inclusion-minimal generating set is finite. -/
theorem IsMinimalGeneratingSet.finite_of_isNoetherian [IsNoetherian R M] {S : Set M}
    (hS : IsMinimalGeneratingSet R S) : S.Finite :=
  hS.finite_of_fg (IsNoetherian.noetherian (_root_.Submodule.span R S))

/-- Every spanning set `S` of a finitely generated submodule `p` contains a finite subset `T`
that is an inclusion-minimal generating set for `p`. -/
theorem FG.exists_finset_subset_isMinimalGeneratingSetFor {p : _root_.Submodule R M} (hp : p.FG)
    {S : Set M} (hspan : _root_.Submodule.span R S = p) :
    ∃ T : Finset M, (T : Set M) ⊆ S ∧ IsMinimalGeneratingSetFor R (T : Set M) p := by
  classical
  obtain ⟨T₀, hT₀S, hT₀span⟩ :=
    (_root_.Submodule.fg_span_iff_fg_span_finset_subset S).mp (hspan.symm ▸ hp)
  have hT₀p : _root_.Submodule.span R (T₀ : Set M) = p := hT₀span.symm.trans hspan
  clear hT₀span hspan
  induction T₀ using Finset.strongInduction with
  | H U ih =>
    by_cases hmin : IsMinimalGeneratingSet R (U : Set M)
    · exact ⟨U, hT₀S, hT₀p, hmin⟩
    · rw [isMinimalGeneratingSet_iff] at hmin
      push Not at hmin
      obtain ⟨x, hxU, hxspan⟩ := hmin
      have hxU' : x ∈ U := Finset.mem_coe.mp hxU
      have herase_sub : ((U.erase x : Finset M) : Set M) ⊆ S := by
        rw [Finset.coe_erase]
        exact Set.sdiff_subset.trans hT₀S
      have herase_span : _root_.Submodule.span R ((U.erase x : Finset M) : Set M) = p := by
        rw [Finset.coe_erase]
        refine le_antisymm ((_root_.Submodule.span_mono Set.sdiff_subset).trans hT₀p.le) ?_
        rw [← hT₀p, _root_.Submodule.span_le]
        intro y hyU
        by_cases hyx : y = x
        · exact hyx ▸ hxspan
        · exact _root_.Submodule.subset_span ⟨hyU, hyx⟩
      exact ih (U.erase x) (Finset.erase_ssubset hxU') herase_sub herase_span

/-- The `spanRank` of `p` is bounded above by the cardinality of any inclusion-minimal generating
set for `p`. -/
theorem IsMinimalGeneratingSetFor.spanRank_le_card {S : Set M} {p : _root_.Submodule R M}
    (h : IsMinimalGeneratingSetFor R S p) : p.spanRank ≤ #S :=
  h.1 ▸ _root_.Submodule.spanRank_span_le_card S

/-- The `spanFinrank` of `p` is bounded above by `S.ncard` for every inclusion-minimal generating
set `S` for `p`; when `p` is finitely generated, `S` is automatically finite by
`PaperLib.Submodule.IsMinimalGeneratingSet.finite_of_fg`, while when `¬ p.FG`,
`p.spanFinrank = 0`. -/
theorem IsMinimalGeneratingSetFor.spanFinrank_le_ncard {S : Set M} {p : _root_.Submodule R M}
    (h : IsMinimalGeneratingSetFor R S p) : p.spanFinrank ≤ S.ncard := by
  by_cases hp : p.FG
  · have hfin : S.Finite := h.2.finite_of_fg (h.1.symm ▸ hp)
    exact h.1 ▸ _root_.Submodule.spanFinrank_span_le_ncard_of_finite hfin
  · rw [_root_.Submodule.spanFinrank_of_not_fg hp]
    exact Nat.zero_le _

end Semiring

section Algebra

/-- In any `K`-algebra `A` over a field `K`, every inclusion-minimal ideal generating set
`S : Set A` is `K`-linearly independent. -/
theorem IsMinimalGeneratingSet.linearIndepOn {K A : Type*} [Field K] [Semiring A] [Algebra K A]
    {S : Set A} (hS : IsMinimalGeneratingSet A S) : _root_.LinearIndepOn K id S := by
  classical
  rw [linearIndepOn_iffₛ]; intro f hf g hg heq; by_contra hne
  let L : (A →₀ K) →ₗ[K] A := Finsupp.linearCombination K (id : A → A)
  let l : A →₀ K := f - g
  obtain ⟨x, hx_supp⟩ := Finsupp.support_nonempty_iff.mpr (sub_ne_zero.mpr hne : l ≠ 0)
  have hlx : l x ≠ 0 := Finsupp.mem_support_iff.mp hx_supp
  have hl_mem : l ∈ Finsupp.supported K K S := sub_mem hf hg
  have hLl : L l = 0 := by
    have h1 : L l + L g = L g := by rw [← map_add, sub_add_cancel]; exact heq
    calc L l = L l + L (g + -g) := by rw [add_neg_cancel, map_zero, add_zero]
      _ = (L l + L g) + L (-g) := by rw [map_add, add_assoc]
      _ = 0 := by rw [h1, ← map_add, add_neg_cancel, map_zero]
  let m : A →₀ K := -((l x)⁻¹ • l.erase x)
  have hsingle : Finsupp.single x (1 : K) = (l x)⁻¹ • l + m := by
    have hsmul := congrArg ((l x)⁻¹ • ·) (Finsupp.single_add_erase x l).symm
    rw [smul_add, Finsupp.smul_single', inv_mul_cancel₀ hlx] at hsmul
    rw [hsmul, add_neg_cancel_right]
  have hx_eq : x = L m := by
    have hL1 : L (Finsupp.single x (1 : K)) = x := by simp [L]
    rw [← hL1, hsingle, map_add, map_smul, hLl, smul_zero, zero_add]
  have hm_supp : m ∈ Finsupp.supported K K (S \ {x}) := by
    rw [Finsupp.mem_supported]; intro y hy
    have hy_ne : l.erase x y ≠ 0 := fun h0 ↦ (Finsupp.mem_support_iff.mp hy) (by simp [m, h0])
    have hyx : y ≠ x := by intro rfl; exact hy_ne Finsupp.erase_same
    rw [Finsupp.erase_ne hyx] at hy_ne
    exact ⟨hl_mem (Finsupp.mem_support_iff.mpr hy_ne), hyx⟩
  have hspan_eq : _root_.Submodule.span K (S \ {x}) =
      _root_.Submodule.map L (Finsupp.supported K K (S \ {x})) := by
    simpa [L] using
      (Finsupp.span_image_eq_map_linearCombination (R := K) (v := (id : A → A)) (S \ {x}))
  have hx_spanK : x ∈ _root_.Submodule.span K (S \ {x}) := hspan_eq ▸ ⟨m, hm_supp, hx_eq.symm⟩
  exact isMinimalGeneratingSet_iff.mp hS x (hl_mem hx_supp)
    (_root_.Submodule.span_le_restrictScalars K A (S \ {x}) hx_spanK)

end Algebra

section SeparationCriteria

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Submodule separation criterion**: if for every index `i ∈ s` there exists an `R`-submodule
`Q` of `M` containing `f j` for all `j ∈ s` with `j ≠ i` while excluding `f i`, then `f` is
injective on `s` and `f '' s` is an inclusion-minimal generating set over `R`. -/
theorem isMinimalGeneratingSet_image_of_exists_submodule {s : Set ι} {f : ι → M}
    (hsep : ∀ i ∈ s, ∃ Q : _root_.Submodule R M, (∀ j ∈ s, j ≠ i → f j ∈ Q) ∧ f i ∉ Q) :
    Set.InjOn f s ∧ IsMinimalGeneratingSet R (f '' s) := by
  have hinj : Set.InjOn f s := by
    intro i hi j hj hfij
    by_contra hij
    obtain ⟨Q, hQ_other, hQ_self⟩ := hsep i hi
    exact hQ_self (hfij ▸ hQ_other j hj (Ne.symm hij))
  refine ⟨hinj, isMinimalGeneratingSet_iff.mpr ?_⟩
  rintro _ ⟨i, hi, rfl⟩ hmem
  obtain ⟨Q, hQ_other, hQ_self⟩ := hsep i hi
  have hle : _root_.Submodule.span R ((f '' s) \ {f i}) ≤ Q := by
    rw [_root_.Submodule.span_le]
    rintro _ ⟨⟨j, hj, rfl⟩, hne⟩
    exact hQ_other j hj fun hji ↦ hne (congrArg f hji)
  exact hQ_self (hle hmem)

/-- Global-range specialization of
`PaperLib.Submodule.isMinimalGeneratingSet_image_of_exists_submodule`. -/
theorem isMinimalGeneratingSet_range_of_exists_submodule {f : ι → M}
    (hsep : ∀ i : ι, ∃ Q : _root_.Submodule R M, (∀ j : ι, j ≠ i → f j ∈ Q) ∧ f i ∉ Q) :
    Function.Injective f ∧ IsMinimalGeneratingSet R (Set.range f) := by
  have h := isMinimalGeneratingSet_image_of_exists_submodule (R := R) (s := Set.univ) (f := f)
    fun i _ ↦ by
      obtain ⟨Q, hQ1, hQ2⟩ := hsep i
      exact ⟨Q, fun j _ hj ↦ hQ1 j hj, hQ2⟩
  rwa [Set.injOn_univ, Set.image_univ] at h

/-- Finite-set cardinality specialization of
`PaperLib.Submodule.isMinimalGeneratingSet_image_of_exists_submodule`. -/
theorem isMinimalGeneratingSet_finsetImage_of_exists_submodule [DecidableEq M] {s : Finset ι}
    {f : ι → M}
    (hsep : ∀ i ∈ s, ∃ Q : _root_.Submodule R M, (∀ j ∈ s, j ≠ i → f j ∈ Q) ∧ f i ∉ Q) :
    (s.image f).card = s.card ∧ IsMinimalGeneratingSet R ((s.image f : Finset M) : Set M) := by
  have h := isMinimalGeneratingSet_image_of_exists_submodule (R := R) (s := (s : Set ι)) (f := f)
    hsep
  rw [← Finset.coe_image] at h
  exact ⟨Finset.card_image_of_injOn h.1, h.2⟩

/-- **Linear-map separation criterion**: if for every `i ∈ s` there exists an `R`-linear map
`φ : M →ₗ[R] N i` vanishing on `f j` for all `j ∈ s` with `j ≠ i` and nonvanishing at `f i`, then
`f` is injective on `s` and `f '' s` is an inclusion-minimal generating set over `R`. -/
theorem isMinimalGeneratingSet_image_of_exists_linearMap {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] {s : Set ι} {f : ι → M}
    (hsep : ∀ i ∈ s, ∃ φ : M →ₗ[R] N i, (∀ j ∈ s, j ≠ i → φ (f j) = 0) ∧ φ (f i) ≠ 0) :
    Set.InjOn f s ∧ IsMinimalGeneratingSet R (f '' s) := by
  refine isMinimalGeneratingSet_image_of_exists_submodule fun i hi ↦ ?_
  obtain ⟨φ, hφ_zero, hφ_ne⟩ := hsep i hi
  exact ⟨LinearMap.ker φ, fun j hj hij ↦ LinearMap.mem_ker.mpr (hφ_zero j hj hij),
    fun hmem ↦ hφ_ne (LinearMap.mem_ker.mp hmem)⟩

/-- Global-range specialization of
`PaperLib.Submodule.isMinimalGeneratingSet_image_of_exists_linearMap`. -/
theorem isMinimalGeneratingSet_range_of_exists_linearMap {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] {f : ι → M}
    (hsep : ∀ i : ι, ∃ φ : M →ₗ[R] N i, (∀ j : ι, j ≠ i → φ (f j) = 0) ∧ φ (f i) ≠ 0) :
    Function.Injective f ∧ IsMinimalGeneratingSet R (Set.range f) := by
  have h := isMinimalGeneratingSet_image_of_exists_linearMap (R := R) (N := N) (s := Set.univ)
    (f := f) fun i _ ↦ by
      obtain ⟨φ, h1, h2⟩ := hsep i
      exact ⟨φ, fun j _ hj ↦ h1 j hj, h2⟩
  rwa [Set.injOn_univ, Set.image_univ] at h

/-- Finite-set cardinality specialization of
`PaperLib.Submodule.isMinimalGeneratingSet_image_of_exists_linearMap`. -/
theorem isMinimalGeneratingSet_finsetImage_of_exists_linearMap [DecidableEq M] {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] {s : Finset ι} {f : ι → M}
    (hsep : ∀ i ∈ s, ∃ φ : M →ₗ[R] N i, (∀ j ∈ s, j ≠ i → φ (f j) = 0) ∧ φ (f i) ≠ 0) :
    (s.image f).card = s.card ∧ IsMinimalGeneratingSet R ((s.image f : Finset M) : Set M) := by
  have h := isMinimalGeneratingSet_image_of_exists_linearMap (R := R) (N := N) (s := (s : Set ι))
    (f := f) hsep
  rw [← Finset.coe_image] at h
  exact ⟨Finset.card_image_of_injOn h.1, h.2⟩

end SeparationCriteria

section Witnesses

/-- Positive witness: `{2, 3}` is an inclusion-minimal generating set for `⊤ : Submodule ℤ ℤ`. -/
theorem isMinimalGeneratingSetFor_top_pair_two_three_int :
    IsMinimalGeneratingSetFor ℤ ({(2 : ℤ), 3} : Set ℤ) ⊤ := by
  refine ⟨_root_.Submodule.eq_top_iff'.mpr fun n ↦ ?_,
    isMinimalGeneratingSet_iff.mpr fun x hx hmem ↦ ?_⟩
  · have h2 : (2 : ℤ) ∈ _root_.Submodule.span ℤ ({(2 : ℤ), 3} : Set ℤ) :=
      _root_.Submodule.subset_span (by simp)
    have h3 : (3 : ℤ) ∈ _root_.Submodule.span ℤ ({(2 : ℤ), 3} : Set ℤ) :=
      _root_.Submodule.subset_span (by simp)
    have h1 : (1 : ℤ) ∈ _root_.Submodule.span ℤ ({(2 : ℤ), 3} : Set ℤ) := by
      simpa using add_mem (_root_.Submodule.smul_mem _ (-1 : ℤ) h2) h3
    simpa [smul_eq_mul] using _root_.Submodule.smul_mem _ n h1
  · rcases hx with rfl | rfl
    · have hle : _root_.Submodule.span ℤ (({(2 : ℤ), 3} : Set ℤ) \ {2}) ≤
          _root_.Submodule.span ℤ {(3 : ℤ)} :=
        _root_.Submodule.span_mono fun y hy ↦ by
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢; omega
      rcases _root_.Submodule.mem_span_singleton.mp (hle hmem) with ⟨k, hk⟩
      simp only [zsmul_eq_mul] at hk
      omega
    · have hle : _root_.Submodule.span ℤ (({(2 : ℤ), 3} : Set ℤ) \ {3}) ≤
          _root_.Submodule.span ℤ {(2 : ℤ)} :=
        _root_.Submodule.span_mono fun y hy ↦ by
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢; omega
      rcases _root_.Submodule.mem_span_singleton.mp (hle hmem) with ⟨k, hk⟩
      simp only [zsmul_eq_mul] at hk
      omega

/-- Negative witness: `{1, 2}` is not an inclusion-minimal `ℤ`-submodule generating set. -/
theorem not_isMinimalGeneratingSet_one_two_int :
    ¬ IsMinimalGeneratingSet ℤ ({(1 : ℤ), 2} : Set ℤ) := by
  rw [isMinimalGeneratingSet_iff]
  push Not
  refine ⟨2, by simp, ?_⟩
  have h1 : (1 : ℤ) ∈ ({(1 : ℤ), 2} : Set ℤ) \ {2} := by simp
  exact _root_.Submodule.smul_mem _ (2 : ℤ) (_root_.Submodule.subset_span h1)

/-- Separation witness on `{2, 3} ⊂ ℤ`: `{2, 3}` has cardinality `2` while
`(⊤ : Submodule ℤ ℤ).spanFinrank = 1 < 2`, and `{2, 3}` is not `ℤ`-linearly independent. -/
theorem spanFinrank_lt_ncard_pair_two_three_int :
    ({(2 : ℤ), 3} : Set ℤ).ncard = 2 ∧
      (⊤ : _root_.Submodule ℤ ℤ).spanFinrank = 1 ∧
      ¬ _root_.LinearIndepOn ℤ id ({(2 : ℤ), 3} : Set ℤ) := by
  have hrank : (⊤ : _root_.Submodule ℤ ℤ).spanFinrank = 1 :=
    _root_.Ideal.span_singleton_one (α := ℤ) ▸ _root_.Submodule.spanFinrank_singleton one_ne_zero
  refine ⟨Set.ncard_pair (by decide), hrank, fun hli ↦ ?_⟩
  have hmem3 : (3 : ℤ) ∈ ({(2 : ℤ), 3} : Set ℤ) \ {2} := by simp
  have hsmul :
      (3 : ℤ) • (2 : ℤ) ∈ _root_.Submodule.span ℤ (id '' (({(2 : ℤ), 3} : Set ℤ) \ {2})) := by
    have heq : (3 : ℤ) • (2 : ℤ) = (2 : ℤ) • (3 : ℤ) := by norm_num
    rw [Set.image_id, heq]
    exact _root_.Submodule.smul_mem _ 2 (_root_.Submodule.subset_span hmem3)
  have hzero :=
    hli.eq_zero_of_smul_mem_span (by simp : (2 : ℤ) ∈ ({(2 : ℤ), 3} : Set ℤ)) 3 hsmul
  omega

/-- `{1, Polynomial.X}` in `ℚ[X]` is `ℚ`-linearly independent. -/
theorem linearIndepOn_one_X_rat :
    _root_.LinearIndepOn ℚ id ({1, Polynomial.X} : Set (Polynomial ℚ)) := by
  refine linearIndepOn_id_pair one_ne_zero fun a ha ↦ ?_
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) ha
  simp [Polynomial.coeff_one] at hc

/-- `{1, Polynomial.X}` in `ℚ[X]` is not an inclusion-minimal ideal generating set, since
`X = X * 1 ∈ Ideal.span {1}`. -/
theorem not_isMinimalGeneratingSet_one_X_rat :
    ¬ IsMinimalGeneratingSet (Polynomial ℚ) ({1, Polynomial.X} : Set (Polynomial ℚ)) := by
  rw [isMinimalGeneratingSet_iff]
  push Not
  refine ⟨Polynomial.X, by simp, ?_⟩
  have h1ne : (1 : Polynomial ℚ) ≠ Polynomial.X := by
    intro h
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) h
    simp [Polynomial.coeff_one] at hc
  have h1mem : (1 : Polynomial ℚ) ∈ ({1, Polynomial.X} : Set (Polynomial ℚ)) \ {Polynomial.X} :=
    ⟨by simp, h1ne⟩
  have hmul := _root_.Ideal.mul_mem_left _ Polynomial.X (_root_.Ideal.subset_span h1mem)
  rwa [mul_one] at hmul

/-- Converse-failure witness on `{1, X} ⊂ ℚ[X]`: `K`-linear independence does not imply ideal
inclusion-minimality. -/
theorem linearIndepOn_and_not_isMinimalGeneratingSet_one_X_rat :
    _root_.LinearIndepOn ℚ id ({1, Polynomial.X} : Set (Polynomial ℚ)) ∧
      ¬ IsMinimalGeneratingSet (Polynomial ℚ) ({1, Polynomial.X} : Set (Polynomial ℚ)) :=
  ⟨linearIndepOn_one_X_rat, not_isMinimalGeneratingSet_one_X_rat⟩

end Witnesses

end Submodule

namespace LinearIndepOn

/-- Over a nontrivial semiring `R`, every `R`-linearly independent subset `S : Set M` is an
inclusion-minimal generating set of its `R`-linear span. -/
theorem isMinimalGeneratingSet {R M : Type*} [Semiring R] [Nontrivial R]
    [AddCommMonoid M] [Module R M] {S : Set M} (hS : _root_.LinearIndepOn R id S) :
    PaperLib.Submodule.IsMinimalGeneratingSet R S := by
  rw [PaperLib.Submodule.isMinimalGeneratingSet_iff]
  intro x hxS
  simpa using hS.notMem_span hxS

end LinearIndepOn

namespace Ideal

section RingHomSeparation

variable {R ι : Type*} [Semiring R]

/-- **Ring-homomorphism separation criterion**: if for every `i ∈ s` there exists a semiring
homomorphism `φ : R →+* B i` vanishing on `f j` for all `j ∈ s` with `j ≠ i` and nonvanishing at
`f i`, then `f` is injective on `s` and `f '' s` is an inclusion-minimal ideal generating set. -/
theorem isMinimalGeneratingSet_image_of_exists_ringHom {B : ι → Type*} [∀ i, Semiring (B i)]
    {s : Set ι} {f : ι → R}
    (hsep : ∀ i ∈ s, ∃ φ : R →+* B i, (∀ j ∈ s, j ≠ i → φ (f j) = 0) ∧ φ (f i) ≠ 0) :
    Set.InjOn f s ∧ PaperLib.Submodule.IsMinimalGeneratingSet R (f '' s) := by
  refine PaperLib.Submodule.isMinimalGeneratingSet_image_of_exists_submodule fun i hi ↦ ?_
  obtain ⟨φ, hφ_zero, hφ_ne⟩ := hsep i hi
  refine ⟨_root_.Ideal.comap φ (⊥ : _root_.Ideal (B i)), fun j hj hij ↦ ?_, fun hmem ↦ ?_⟩
  · simp [hφ_zero j hj hij]
  · exact hφ_ne (by simpa using hmem)

/-- Global-range specialization of
`PaperLib.Ideal.isMinimalGeneratingSet_image_of_exists_ringHom`. -/
theorem isMinimalGeneratingSet_range_of_exists_ringHom {B : ι → Type*} [∀ i, Semiring (B i)]
    {f : ι → R}
    (hsep : ∀ i : ι, ∃ φ : R →+* B i, (∀ j : ι, j ≠ i → φ (f j) = 0) ∧ φ (f i) ≠ 0) :
    Function.Injective f ∧ PaperLib.Submodule.IsMinimalGeneratingSet R (Set.range f) := by
  have h := isMinimalGeneratingSet_image_of_exists_ringHom (B := B) (s := Set.univ) (f := f)
    fun i _ ↦ by
      obtain ⟨φ, h1, h2⟩ := hsep i
      exact ⟨φ, fun j _ hj ↦ h1 j hj, h2⟩
  rwa [Set.injOn_univ, Set.image_univ] at h

/-- Finite-set cardinality specialization of
`PaperLib.Ideal.isMinimalGeneratingSet_image_of_exists_ringHom`. -/
theorem isMinimalGeneratingSet_finsetImage_of_exists_ringHom [DecidableEq R] {B : ι → Type*}
    [∀ i, Semiring (B i)] {s : Finset ι} {f : ι → R}
    (hsep : ∀ i ∈ s, ∃ φ : R →+* B i, (∀ j ∈ s, j ≠ i → φ (f j) = 0) ∧ φ (f i) ≠ 0) :
    (s.image f).card = s.card ∧
      PaperLib.Submodule.IsMinimalGeneratingSet R ((s.image f : Finset R) : Set R) := by
  have h := isMinimalGeneratingSet_image_of_exists_ringHom (B := B) (s := (s : Set ι)) (f := f) hsep
  rw [← Finset.coe_image] at h
  exact ⟨Finset.card_image_of_injOn h.1, h.2⟩

end RingHomSeparation

section CoprimeDualProducts

private lemma span_image_prod_erase_eq_top_of_pairwise_isCoprime {R ι : Type*} [CommRing R]
    [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty) {p : ι → R}
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (p i) (p j))) :
    _root_.Ideal.span ((fun i ↦ ∏ j ∈ s.erase i, p j) '' (s : Set ι)) = ⊤ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact (_root_.Ideal.eq_top_iff_one _).mpr (_root_.Ideal.subset_span ⟨a, by simp, by simp⟩)
  | cons a t hat _ ih =>
    rw [_root_.Ideal.eq_top_iff_one]
    set I : _root_.Ideal R := _root_.Ideal.span
      ((fun i ↦ ∏ j ∈ (t.cons a hat).erase i, p j) '' ((t.cons a hat : Finset ι) : Set ι))
    have ht_cop : Set.Pairwise (t : Set ι) (fun i j ↦ IsCoprime (p i) (p j)) :=
      hcop.mono fun x hx ↦ by simp [hx]
    have hprod_mem : (∏ j ∈ t, p j) ∈ I :=
      _root_.Ideal.subset_span ⟨a, by simp, by simp [Finset.cons_eq_insert, hat]⟩
    have hpa_mul_mem : ∀ i ∈ t, p a * (∏ j ∈ t.erase i, p j) ∈ I := fun i hi ↦ by
      refine _root_.Ideal.subset_span ⟨i, by simp [hi], ?_⟩
      have hia : i ≠ a := fun h ↦ hat (h ▸ hi)
      have herase : (t.cons a hat).erase i = insert a (t.erase i) := by
        ext k; simp only [Finset.cons_eq_insert, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hki, hk⟩ ↦ hk.elim Or.inl fun hkt ↦ Or.inr ⟨hki, hkt⟩,
          fun hk ↦ hk.elim (fun hka ↦ ⟨hka ▸ hia.symm, Or.inl hka⟩)
            fun ⟨hki, hkt⟩ ↦ ⟨hki, Or.inr hkt⟩⟩
      dsimp only
      rw [herase, Finset.prod_insert fun h ↦ hat (Finset.mem_of_mem_erase h)]
    have hcolon : _root_.Ideal.span ((fun i ↦ ∏ j ∈ t.erase i, p j) '' (t : Set ι)) ≤
        _root_.Submodule.comap (LinearMap.mulLeft R (p a)) I := by
      rw [_root_.Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; exact hpa_mul_mem i hi
    have hpa_mem : p a ∈ I := by
      simpa using hcolon (by rw [ih ht_cop]; trivial : (1 : R) ∈ _)
    have hcop_a : IsCoprime (p a) (∏ j ∈ t, p j) :=
      IsCoprime.prod_right fun j hj ↦ hcop (by simp) (by simp [hj]) fun h ↦ hat (h ▸ hj)
    rcases hcop_a with ⟨u, v, huv⟩
    exact huv ▸ add_mem (I.mul_mem_left u hpa_mem) (I.mul_mem_left v hprod_mem)

/-- Given a nonempty finite family `p : ι → R` of pairwise coprime non-units in a commutative ring,
the dual products `f i = ∏ j ∈ s.erase i, p j` are injective on `s` and form an inclusion-minimal
generating set for the unit ideal `⊤`. -/
theorem isMinimalGeneratingSetFor_top_image_prod_erase_of_pairwise_isCoprime {R ι : Type*}
    [CommRing R] [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty) {p : ι → R}
    (hunit : ∀ i ∈ s, ¬ IsUnit (p i))
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (p i) (p j))) :
    Set.InjOn (fun i ↦ ∏ j ∈ s.erase i, p j) (s : Set ι) ∧
      PaperLib.Submodule.IsMinimalGeneratingSetFor R
        ((fun i ↦ ∏ j ∈ s.erase i, p j) '' (s : Set ι)) (⊤ : _root_.Ideal R) := by
  let f : ι → R := fun i ↦ ∏ j ∈ s.erase i, p j
  have hsep : ∀ i ∈ (s : Set ι),
      ∃ Q : _root_.Submodule R R, (∀ j ∈ (s : Set ι), j ≠ i → f j ∈ Q) ∧ f i ∉ Q := by
    intro i hi
    have hi' : i ∈ s := Finset.mem_coe.mp hi
    refine ⟨_root_.Ideal.span {p i}, fun j _ hji ↦ _root_.Ideal.mem_span_singleton.mpr
      (Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨hji.symm, hi'⟩)), fun hmem ↦ ?_⟩
    have hcop_i : IsCoprime (p i) (f i) := IsCoprime.prod_right fun j hj ↦
      hcop hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
    exact hunit i hi' (hcop_i.isUnit_of_dvd' dvd_rfl (_root_.Ideal.mem_span_singleton.mp hmem))
  obtain ⟨hinj, hmin⟩ := PaperLib.Submodule.isMinimalGeneratingSet_image_of_exists_submodule hsep
  exact ⟨hinj, span_image_prod_erase_eq_top_of_pairwise_isCoprime hs hcop, hmin⟩

/-- `Finset.image` cardinality specialization of
`PaperLib.Ideal.isMinimalGeneratingSetFor_top_image_prod_erase_of_pairwise_isCoprime`. -/
theorem isMinimalGeneratingSetFor_top_finsetImage_prod_erase_of_pairwise_isCoprime {R ι : Type*}
    [CommRing R] [DecidableEq R] [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty) {p : ι → R}
    (hunit : ∀ i ∈ s, ¬ IsUnit (p i))
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (p i) (p j))) :
    (s.image (fun i ↦ ∏ j ∈ s.erase i, p j)).card = s.card ∧
      PaperLib.Submodule.IsMinimalGeneratingSetFor R
        ((s.image (fun i ↦ ∏ j ∈ s.erase i, p j) : Finset R) : Set R) (⊤ : _root_.Ideal R) := by
  obtain ⟨hinj, hfor⟩ :=
    isMinimalGeneratingSetFor_top_image_prod_erase_of_pairwise_isCoprime hs hunit hcop
  rw [← Finset.coe_image] at hfor
  exact ⟨Finset.card_image_of_injOn hinj, hfor⟩

end CoprimeDualProducts

section PrincipalIdealDomain

/-- Over a principal ideal domain `R`, if `S : Finset R` has `2 ≤ S.card` and is an
inclusion-minimal ideal generating set, then factoring out a nonzero generator `g` of
`Ideal.span S` yields cofactors `c : S → R` minimally generating `⊤` and pairwise non-associated
irreducibles `q : S → R` such that `q x ∣ c y` if and only if `y ≠ x`, hence
`(∏ y ∈ S.attach.erase x, q y) ∣ c x` for every `x : S`. -/
theorem exists_irreducible_divisors_of_isMinimalGeneratingSet {R : Type*} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] [DecidableEq R] {S : Finset R} (hcard : 2 ≤ S.card)
    (hS : PaperLib.Submodule.IsMinimalGeneratingSet R (S : Set R)) :
    ∃ (g : R) (c q : S → R),
      g ≠ 0 ∧
      _root_.Ideal.span (S : Set R) = _root_.Ideal.span {g} ∧
      (∀ x : S, (x : R) = g * c x) ∧
      PaperLib.Submodule.IsMinimalGeneratingSetFor R (Set.range c) (⊤ : _root_.Ideal R) ∧
      (∀ x : S, Irreducible (q x)) ∧
      (∀ x y : S, x ≠ y → ¬ Associated (q x) (q y)) ∧
      (∀ x y : S, y ≠ x → q x ∣ c y) ∧
      (∀ x : S, ¬ (q x ∣ c x)) ∧
      (∀ x : S, (∏ y ∈ S.attach.erase x, q y) ∣ c x) := by
  let g : R := _root_.Submodule.IsPrincipal.generator (_root_.Ideal.span (S : Set R))
  have hspan_g : _root_.Ideal.span (S : Set R) = _root_.Ideal.span {g} :=
    (_root_.Ideal.span_singleton_generator (_root_.Ideal.span (S : Set R))).symm
  have hg0 : g ≠ 0 := by
    intro hg_eq
    obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hx_mem : x ∈ _root_.Ideal.span {g} := hspan_g ▸ _root_.Ideal.subset_span hxS
    rw [hg_eq, _root_.Ideal.span_singleton_zero, _root_.Submodule.mem_bot] at hx_mem
    exact hS.zero_notMem (hx_mem ▸ hxS)
  have hdvd : ∀ x : S, g ∣ (x : R) := fun x ↦
    _root_.Ideal.mem_span_singleton.mp (hspan_g ▸ _root_.Ideal.subset_span x.2)
  let c : S → R := fun x ↦ Classical.choose (hdvd x)
  have hc_mul : ∀ x : S, (x : R) = g * c x := fun x ↦ Classical.choose_spec (hdvd x)
  have hc_inj : Function.Injective c := fun x y hxy ↦
    Subtype.ext (by rw [hc_mul x, hc_mul y, hxy])
  have hc_ne_zero : ∀ x : S, c x ≠ 0 := fun x hcx ↦
    hS.zero_notMem ((by rw [hc_mul x, hcx, mul_zero] : (x : R) = 0) ▸ x.2)
  have himg_c : (g * ·) '' Set.range c = (S : Set R) := by
    ext z; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Finset.mem_coe]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (hc_mul x).symm ▸ x.2, fun hz ↦ ⟨⟨z, hz⟩, (hc_mul ⟨z, hz⟩).symm⟩⟩
  have hspan_c : _root_.Ideal.span (Set.range c) = ⊤ := by
    rw [_root_.Ideal.eq_top_iff_one]
    have hle : _root_.Ideal.span (S : Set R) ≤
        _root_.Submodule.map (LinearMap.mulLeft R g) (_root_.Ideal.span (Set.range c)) := by
      rw [← himg_c, _root_.Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, _root_.Ideal.subset_span hu, rfl⟩
    rcases hle (hspan_g ▸ _root_.Ideal.subset_span (Set.mem_singleton g)) with ⟨u, hu, hgu⟩
    exact (mul_left_cancel₀ hg0 (by simpa using hgu) : u = 1) ▸ hu
  have hmin_c : PaperLib.Submodule.IsMinimalGeneratingSet R (Set.range c) := by
    rw [PaperLib.Submodule.isMinimalGeneratingSet_iff]; rintro _ ⟨x, rfl⟩ hmem
    have hmap_le :
        _root_.Submodule.map (LinearMap.mulLeft R g) (_root_.Ideal.span (Set.range c \ {c x})) ≤
          _root_.Ideal.span ((S : Set R) \ {(x : R)}) := by
      rw [_root_.Submodule.map_le_iff_le_comap, _root_.Submodule.span_le]
      rintro _ ⟨⟨y, rfl⟩, hne⟩
      have hyx : (y : R) ≠ (x : R) := fun heq ↦
        hne (mul_left_cancel₀ hg0 ((hc_mul y).symm.trans (heq.trans (hc_mul x))))
      change g * c y ∈ _root_.Ideal.span ((S : Set R) \ {(x : R)})
      exact (hc_mul y).symm ▸ _root_.Ideal.subset_span ⟨y.2, hyx⟩
    exact PaperLib.Submodule.isMinimalGeneratingSet_iff.mp hS x.1 x.2
      (hmap_le ⟨c x, hmem, (hc_mul x).symm⟩)
  have hex_q : ∀ x : S, ∃ qx : R,
      Irreducible qx ∧ (∀ y : S, y ≠ x → qx ∣ c y) ∧ ¬ (qx ∣ c x) := by
    intro x
    let Jx : _root_.Ideal R := _root_.Ideal.span (Set.range c \ {c x})
    let dx : R := _root_.Submodule.IsPrincipal.generator Jx
    have hJx : Jx = _root_.Ideal.span {dx} := (_root_.Ideal.span_singleton_generator Jx).symm
    have hdx_not_unit : ¬ IsUnit dx := fun hu ↦ by
      have htop : Jx = ⊤ := hJx.trans (_root_.Ideal.span_singleton_eq_top.mpr hu)
      exact PaperLib.Submodule.isMinimalGeneratingSet_iff.mp hmin_c (c x) ⟨x, rfl⟩
        (show c x ∈ Jx by rw [htop]; trivial)
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem x.2]; omega : 0 < (S.erase x.1).card)
    obtain ⟨hy0_ne, hy0_S⟩ := Finset.mem_erase.mp hy0
    let y : S := ⟨y0, hy0_S⟩
    have hyx : y ≠ x := fun h ↦ hy0_ne (congrArg Subtype.val h)
    have hdx_dvd_cy : dx ∣ c y :=
      _root_.Ideal.mem_span_singleton.mp
        (hJx ▸ _root_.Ideal.subset_span ⟨⟨y, rfl⟩, fun h ↦ hyx (hc_inj h)⟩)
    have hdx_ne : dx ≠ 0 := fun h0 ↦ hc_ne_zero y (zero_dvd_iff.mp (h0 ▸ hdx_dvd_cy))
    obtain ⟨qx, hqx_irr, hqx_dvd_dx⟩ := WfDvdMonoid.exists_irreducible_factor hdx_not_unit hdx_ne
    have hqx_other : ∀ z : S, z ≠ x → qx ∣ c z := fun z hzx ↦
      dvd_trans hqx_dvd_dx (_root_.Ideal.mem_span_singleton.mp
        (hJx ▸ _root_.Ideal.subset_span ⟨⟨z, rfl⟩, fun h ↦ hzx (hc_inj h)⟩))
    refine ⟨qx, hqx_irr, hqx_other, fun hqx_cx ↦ hqx_irr.not_isUnit ?_⟩
    rw [← _root_.Ideal.span_singleton_eq_top, ← top_le_iff, ← hspan_c, _root_.Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    change c z ∈ _root_.Ideal.span {qx}
    rw [_root_.Ideal.mem_span_singleton]
    exact if hzx : z = x then hzx ▸ hqx_cx else hqx_other z hzx
  let q : S → R := fun x ↦ Classical.choose (hex_q x)
  have hq_spec := fun x : S ↦ Classical.choose_spec (hex_q x)
  have hq_not_assoc : ∀ x y : S, x ≠ y → ¬ Associated (q x) (q y) := fun x y hxy hassoc ↦
    (hq_spec y).2.2 (dvd_trans hassoc.symm.dvd ((hq_spec x).2.1 y hxy.symm))
  have hq_prod_dvd : ∀ x : S, (∏ y ∈ S.attach.erase x, q y) ∣ c x := fun x ↦
    Finset.prod_dvd_of_coprime
      (fun y _ z _ hyz ↦ (hq_spec y).1.coprime_iff_not_dvd.mpr fun hdvd ↦
        hq_not_assoc y z hyz ((hq_spec y).1.associated_of_dvd (hq_spec z).1 hdvd))
      (fun y hy ↦ (hq_spec y).2.1 x (Finset.ne_of_mem_erase hy).symm)
  exact ⟨g, c, q, hg0, hspan_g, hc_mul, ⟨hspan_c, hmin_c⟩, fun x ↦ (hq_spec x).1, hq_not_assoc,
    fun x y hyx ↦ (hq_spec x).2.1 y hyx, fun x ↦ (hq_spec x).2.2, hq_prod_dvd⟩

end PrincipalIdealDomain

end Ideal

end PaperLib
