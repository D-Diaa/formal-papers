/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import TauCeti.Algebra.MonoidAlgebra.Augmentation

/-!
# Invariant Basis Number, Rank Conditions, and Cuntz–Leavitt Decompositions

Over an associative unital semiring $R$, Cohn's hierarchy separates `StrongRankCondition R`,
`RankCondition R`, `InvariantBasisNumber R`, and `Nontrivial R`. This module develops arbitrary
cardinal rank invariance and noncommutative separations across Cohn's hierarchy, proved
unconditionally under standard Lean axioms:

1. **Arbitrary-cardinal isomorphism invariance, epimorphic bounds, and cancellation**:
   under `[InvariantBasisNumber R]` alone, isomorphism of free left `R`-modules of arbitrary rank is
   equivalent to equality of basis cardinalities, short exact sequences of free modules over rings
   satisfy `#ιM = #ιK + #ιQ`, and finitely generated free summands cancel (contrasted with countable
   absorption over `ℤ`); under `[RankCondition R]` alone, existence of a surjective linear map
   `(ι →₀ R) →ₗ[R] (κ →₀ R)` is unconditionally equivalent to `#κ ≤ #ι`.
2. **Suffix-free word codes and free monoid algebra separation**:
   for `x₀ ≠ x₁` in `X`, `PaperLib.FreeMonoid.suffixCode x₀ x₁ n = of x₁ * of x₀ ^ n` yields an
   injective left `R`-linear embedding `PaperLib.MonoidAlgebra.freeMonoidInfiniteEmbed` of
   `ℕ →₀ R` into `R = MonoidAlgebra k (FreeMonoid X)`, showing that when `[RankCondition k]` and
   `[Nontrivial X]`, `R` satisfies `RankCondition` and `InvariantBasisNumber` yet fails
   `StrongRankCondition`.
3. **Cuntz–Leavitt families and countable endomorphism collapse**:
   a Cuntz–Leavitt family `PaperLib.Semiring.IsLeavittFamily u v` induces `R ≃ₗ[R] (ι → R)` and rank
   collapse `R ≃ₗ[R] (Fin (1 + q * (Fintype.card ι - 1)) → R)`; realized by Euclidean modular shifts
   on `Module.End K (ℕ →₀ K)`, it collapses all positive finite free ranks while preserving
   `E^0 ≄ E^1` when `[Nontrivial K]`.

## Main definitions

* `PaperLib.FreeMonoid.suffixCode`: the suffix-free word sequence `x₁ x₀^n` in `FreeMonoid X`.
* `PaperLib.MonoidAlgebra.freeMonoidInfiniteEmbed`, `PaperLib.MonoidAlgebra.freeMonoidFinEmbed`:
  left `R`-linear embeddings of `ℕ →₀ R` and `Fin m → R` into `R = MonoidAlgebra k (FreeMonoid X)`.
* `PaperLib.Semiring.IsLeavittFamily`, `PaperLib.Semiring.leavittToPi`,
  `PaperLib.Semiring.leavittFromPi`, `PaperLib.Semiring.IsLeavittFamily.linearEquivPi`:
  Cuntz–Leavitt families and the induced isomorphism `R ≃ₗ[R] (ι → R)`.
* `PaperLib.Module.modShiftIncl`, `PaperLib.Module.modShiftRetract`: Euclidean modular shift
  endomorphisms on `ℕ →₀ K`.

## Main results

* `PaperLib.Finsupp.nonempty_linearEquiv_iff_lift_mk_eq`,
  `PaperLib.Finsupp.nonempty_linearEquiv_iff_mk_eq`,
  `PaperLib.Finsupp.nonempty_linearEquiv_iff_nonempty_equiv`,
  `PaperLib.Module.Basis.nonempty_linearEquiv_iff_lift_mk_eq`,
  `PaperLib.Module.Basis.nonempty_linearEquiv_iff_mk_eq`,
  `PaperLib.Module.Free.nonempty_linearEquiv_iff_lift_mk_chooseBasisIndex_eq`,
  `PaperLib.Module.Free.nonempty_linearEquiv_iff_mk_chooseBasisIndex_eq`: arbitrary-cardinal
  isomorphism classification of free modules under `[InvariantBasisNumber R]`.
* `PaperLib.Module.Basis.lift_mk_eq_add_of_exact`, `PaperLib.Module.Basis.mk_eq_add_of_exact`,
  `PaperLib.Module.Basis.card_eq_add_of_exact`,
  `PaperLib.Module.Free.nonempty_prod_linearEquiv_iff`,
  `PaperLib.Module.Free.nonempty_int_prod_nat_finsupp_linearEquiv_and_not_linearEquiv`: rank
  additivity on short exact sequences, finite-free cancellation, and countable absorption over `ℤ`.
* `PaperLib.Finsupp.exists_surjective_linearMap_iff_lift_mk_le`,
  `PaperLib.Finsupp.exists_surjective_linearMap_iff_mk_le`,
  `PaperLib.Module.Basis.exists_surjective_linearMap_iff_lift_mk_le`,
  `PaperLib.Module.Basis.exists_surjective_linearMap_iff_mk_le`,
  `PaperLib.Module.Free.exists_surjective_linearMap_iff_lift_mk_chooseBasisIndex_le`,
  `PaperLib.Module.Free.exists_surjective_linearMap_iff_mk_chooseBasisIndex_le`: unconditional
  cardinal criterion for surjective linear maps under `[RankCondition R]`.
* `PaperLib.FreeMonoid.mul_suffixCode_eq_iff`,
  `PaperLib.MonoidAlgebra.freeMonoidInfiniteEmbed_injective`,
  `PaperLib.MonoidAlgebra.rankCondition_freeMonoid`,
  `PaperLib.MonoidAlgebra.invariantBasisNumber_freeMonoid`,
  `PaperLib.MonoidAlgebra.not_strongRankCondition_freeMonoid`,
  `PaperLib.MonoidAlgebra.rankCondition_and_not_strongRankCondition_freeMonoid_rat_fin_two`:
  free monoid algebra separation between `RankCondition` and `StrongRankCondition`.
* `PaperLib.Semiring.IsLeavittFamily.nonempty_linearEquiv_fin_add_mul`,
  `PaperLib.Semiring.IsLeavittFamily.not_invariantBasisNumber`,
  `PaperLib.Semiring.IsLeavittFamily.not_rankCondition`,
  `PaperLib.Semiring.IsLeavittFamily.not_strongRankCondition`,
  `PaperLib.Semiring.not_exists_isLeavittFamily_fin_two_int`: Leavitt rank collapse and failure of
  invariant basis number.
* `PaperLib.Module.isLeavittFamily_modShift`,
  `PaperLib.Module.nonempty_fin_end_nat_finsupp_linearEquiv`,
  `PaperLib.Module.not_nonempty_fin_zero_linearEquiv_fin_one_end_nat_finsupp`,
  `PaperLib.Module.not_invariantBasisNumber_end_nat_finsupp`: modular shift realization on
  `Module.End K (ℕ →₀ K)`.

## References

* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics 189,
  Ch. 1, Section 1, doi:10.1007/978-1-4612-0525-8.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch. 4
  & Ch. 5, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

invariant basis number, rank condition, strong rank condition, free module, Leavitt family,
suffix-free code, free monoid algebra
-/

public section

namespace PaperLib

open Cardinal

universe u v v' vK vM vQ w w' wK wM wQ

/-! ### Arbitrary-cardinal isomorphism invariance, epimorphic bounds, and cancellation -/

namespace Finsupp

section InvariantBasisNumber

variable {R : Type u} [Semiring R] [InvariantBasisNumber R]

/-- Over a semiring `R` with invariant basis number, two finitely supported free left `R`-modules
`ι →₀ R` and `κ →₀ R` of arbitrary (possibly infinite) rank are `R`-linearly isomorphic if and only
if their index types have equal lifted cardinality. -/
theorem nonempty_linearEquiv_iff_lift_mk_eq {ι : Type w} {κ : Type w'} :
    Nonempty ((ι →₀ R) ≃ₗ[R] (κ →₀ R)) ↔
      Cardinal.lift.{w'} #ι = Cardinal.lift.{w} #κ :=
  ⟨fun ⟨e⟩ ↦ mk_eq_mk_of_basis ((Finsupp.basisSingleOne (R := R) (ι := ι)).map e)
    (Finsupp.basisSingleOne (R := R) (ι := κ)),
   fun h ↦ let ⟨σ⟩ := Cardinal.lift_mk_eq'.mp h; ⟨Finsupp.domLCongr σ⟩⟩

/-- Over a semiring `R` with invariant basis number, two finitely supported free left `R`-modules
indexed by types in the same universe are `R`-linearly isomorphic iff `#ι = #κ`. -/
theorem nonempty_linearEquiv_iff_mk_eq {ι κ : Type w} :
    Nonempty ((ι →₀ R) ≃ₗ[R] (κ →₀ R)) ↔ #ι = #κ := by
  simpa using nonempty_linearEquiv_iff_lift_mk_eq (R := R) (ι := ι) (κ := κ)

/-- Over a semiring `R` with invariant basis number, `ι →₀ R` and `κ →₀ R` are `R`-linearly
isomorphic if and only if `ι` and `κ` are in bijection. -/
theorem nonempty_linearEquiv_iff_nonempty_equiv {ι : Type w} {κ : Type w'} :
    Nonempty ((ι →₀ R) ≃ₗ[R] (κ →₀ R)) ↔ Nonempty (ι ≃ κ) := by
  rw [nonempty_linearEquiv_iff_lift_mk_eq, Cardinal.lift_mk_eq']

end InvariantBasisNumber

section RankCondition

variable {R : Type u} [Semiring R] [RankCondition R]

/-- Over a semiring `R` satisfying the rank condition, there exists a surjective left `R`-linear
homomorphism `(ι →₀ R) →ₗ[R] (κ →₀ R)` between finitely supported free modules over arbitrary
(possibly empty or infinite) index types `ι` and `κ` iff `#κ ≤ #ι` after universe lifting. -/
theorem exists_surjective_linearMap_iff_lift_mk_le {ι : Type w} {κ : Type w'} :
    (∃ f : (ι →₀ R) →ₗ[R] (κ →₀ R), Function.Surjective f) ↔
      Cardinal.lift.{w} #κ ≤ Cardinal.lift.{w'} #ι := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    let bκ : Module.Basis κ R (κ →₀ R) := Finsupp.basisSingleOne
    let S : Set (κ →₀ R) := Set.range (fun i : ι ↦ f (Finsupp.single i 1))
    have hspan : Submodule.span R S = ⊤ := by
      refine top_unique fun y _ ↦ ?_
      obtain ⟨x, rfl⟩ := hf y
      have hmem : ∀ z : ι →₀ R, f z ∈ Submodule.span R S := fun z ↦ by
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add x₁ x₂ hx₁ hx₂ => rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
        | single i r =>
          rw [← Finsupp.smul_single_one i r, map_smul]
          exact Submodule.smul_mem _ r (Submodule.subset_span ⟨i, rfl⟩)
      exact hmem x
    have hle : #(Set.range bκ) ≤ #S := bκ.le_span hspan
    have hS : Cardinal.lift.{w} #S ≤ Cardinal.lift.{max u w'} #ι :=
      Cardinal.mk_range_le_lift (f := fun i : ι ↦ f (Finsupp.single i 1))
    have hκ_eq :
        Cardinal.lift.{max (max u w') w} #κ = Cardinal.lift.{max w' w} #(Set.range bκ) := by
      simpa [Cardinal.lift_lift] using
        congrArg Cardinal.lift.{w} (Cardinal.mk_range_eq_of_injective bκ.injective).symm
    have hκ_le_S : Cardinal.lift.{max w' w} #(Set.range bκ) ≤ Cardinal.lift.{max w' w} #S :=
      Cardinal.lift_le.mpr hle
    have hS_le_ι : Cardinal.lift.{max w' w} #S ≤ Cardinal.lift.{max (max u w') w'} #ι := by
      simpa [Cardinal.lift_lift] using (Cardinal.lift_le.{w'}).mpr hS
    rw [← Cardinal.lift_le.{max u w'}]
    simpa [Cardinal.lift_lift] using (hκ_eq.trans_le hκ_le_S).trans hS_le_ι
  · intro hle
    by_cases hκ : IsEmpty κ
    · exact ⟨0, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    · have : Nonempty κ := not_isEmpty_iff.mp hκ
      obtain ⟨η⟩ := Cardinal.lift_mk_le'.mp hle
      classical
      let ρ : ι → κ := Function.invFun η
      have hρ : Function.LeftInverse ρ η := Function.leftInverse_invFun η.injective
      refine ⟨Finsupp.lmapDomain R R ρ, fun y ↦ ⟨Finsupp.embDomain η y, ?_⟩⟩
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
      | single k r => simp [Finsupp.embDomain_single, Finsupp.lmapDomain_apply, hρ k]

/-- Over a semiring `R` satisfying the rank condition, there exists a surjective left `R`-linear
homomorphism `(ι →₀ R) →ₗ[R] (κ →₀ R)` for `ι, κ` in the same universe iff `#κ ≤ #ι`. -/
theorem exists_surjective_linearMap_iff_mk_le {ι κ : Type w} :
    (∃ f : (ι →₀ R) →ₗ[R] (κ →₀ R), Function.Surjective f) ↔ #κ ≤ #ι := by
  simpa using exists_surjective_linearMap_iff_lift_mk_le (R := R) (ι := ι) (κ := κ)

end RankCondition

end Finsupp

namespace Module

open _root_.Module

namespace Basis

section InvariantBasisNumber

variable {R : Type u} [Semiring R] [InvariantBasisNumber R]

/-- Over a semiring `R` with invariant basis number, the index type of any `R`-basis `b` of a free
module `M` has the same lifted cardinality as `Module.Free.ChooseBasisIndex R M`. -/
theorem lift_mk_eq_lift_mk_chooseBasisIndex {M : Type v} [AddCommMonoid M] [Module R M]
    [Module.Free R M] {ι : Type w} (b : Basis ι R M) :
    Cardinal.lift.{v} #ι = Cardinal.lift.{w} #(Module.Free.ChooseBasisIndex R M) :=
  mk_eq_mk_of_basis b (Module.Free.chooseBasis R M)

/-- Over a semiring `R` with invariant basis number, the index type of any `R`-basis `b` in the
same universe as `M` has the same cardinality as `Module.Free.ChooseBasisIndex R M`. -/
theorem mk_eq_mk_chooseBasisIndex {M : Type v} [AddCommMonoid M] [Module R M]
    [Module.Free R M] {ι : Type v} (b : Basis ι R M) :
    #ι = #(Module.Free.ChooseBasisIndex R M) :=
  mk_eq_mk_of_basis' b (Module.Free.chooseBasis R M)

/-- Over a semiring `R` with invariant basis number, two left `R`-modules `M` and `N` equipped with
`R`-bases `bM : Basis ι R M` and `bN : Basis κ R N` are `R`-linearly isomorphic iff `#ι` and `#κ`
have equal lifted cardinality. -/
theorem nonempty_linearEquiv_iff_lift_mk_eq {M : Type v} {N : Type v'}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {ι : Type w} {κ : Type w'} (bM : Basis ι R M) (bN : Basis κ R N) :
    Nonempty (M ≃ₗ[R] N) ↔ Cardinal.lift.{w'} #ι = Cardinal.lift.{w} #κ := by
  rw [← Finsupp.nonempty_linearEquiv_iff_lift_mk_eq (R := R) (ι := ι) (κ := κ)]
  exact ⟨fun ⟨e⟩ ↦ ⟨bM.repr.symm.trans (e.trans bN.repr)⟩,
    fun ⟨e⟩ ↦ ⟨bM.repr.trans (e.trans bN.repr.symm)⟩⟩

/-- Over a semiring `R` with invariant basis number, two left `R`-modules `M` and `N` equipped with
`R`-bases indexed in the same universe are `R`-linearly isomorphic iff `#ι = #κ`. -/
theorem nonempty_linearEquiv_iff_mk_eq {M : Type v} {N : Type v'}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {ι κ : Type w} (bM : Basis ι R M) (bN : Basis κ R N) :
    Nonempty (M ≃ₗ[R] N) ↔ #ι = #κ := by
  simpa using nonempty_linearEquiv_iff_lift_mk_eq bM bN

end InvariantBasisNumber

section ExactRank

variable {R : Type u} [Ring R] [InvariantBasisNumber R]
  {K : Type vK} {M : Type vM} {Q : Type vQ}
  [AddCommGroup K] [AddCommGroup M] [AddCommGroup Q]
  [Module R K] [Module R M] [Module R Q]

/-- Over an associative unital ring `R` with invariant basis number, if
`0 → K →[f] M →[g] Q → 0` is a short exact sequence of left `R`-modules equipped with `R`-bases
`bK : Basis ιK R K`, `bM : Basis ιM R M`, and `bQ : Basis ιQ R Q`, then `#ιM = #ιK + #ιQ` after
universe lifting. -/
theorem lift_mk_eq_add_of_exact {ιK : Type wK} {ιM : Type wM} {ιQ : Type wQ}
    (bK : Basis ιK R K) (bM : Basis ιM R M) (bQ : Basis ιQ R Q) {f : K →ₗ[R] M} {g : M →ₗ[R] Q}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Cardinal.lift.{max wK wQ} #ιM =
      Cardinal.lift.{wM} (Cardinal.lift.{wQ} #ιK + Cardinal.lift.{wK} #ιQ) := by
  have : Projective R Q := Projective.of_basis bQ
  obtain ⟨s, hs⟩ := projective_lifting_property g LinearMap.id hg
  simpa [Cardinal.mk_sum] using
    mk_eq_mk_of_basis (bM.map (hfg.splitSurjectiveEquiv hf ⟨s, hs⟩).1) (bK.prod bQ)

/-- Over an associative unital ring `R` with invariant basis number, a short exact sequence
`0 → K →[f] M →[g] Q → 0` of left `R`-modules with bases in a common universe satisfies
`#ιM = #ιK + #ιQ`. -/
theorem mk_eq_add_of_exact {ιK ιM ιQ : Type wM}
    (bK : Basis ιK R K) (bM : Basis ιM R M) (bQ : Basis ιQ R Q) {f : K →ₗ[R] M} {g : M →ₗ[R] Q}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    #ιM = #ιK + #ιQ := by
  simpa using lift_mk_eq_add_of_exact bK bM bQ hf hfg hg

/-- Over an associative unital ring `R` with invariant basis number, a short exact sequence
`0 → K →[f] M →[g] Q → 0` of finite free left `R`-modules with finite bases satisfies
`Fintype.card ιM = Fintype.card ιK + Fintype.card ιQ`. -/
theorem card_eq_add_of_exact {ιK : Type wK} {ιM : Type wM} {ιQ : Type wQ}
    [Fintype ιK] [Fintype ιM] [Fintype ιQ]
    (bK : Basis ιK R K) (bM : Basis ιM R M) (bQ : Basis ιQ R Q) {f : K →ₗ[R] M} {g : M →ₗ[R] Q}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Fintype.card ιM = Fintype.card ιK + Fintype.card ιQ := by
  have h := lift_mk_eq_add_of_exact bK bM bQ hf hfg hg
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, ← Nat.cast_add, Nat.cast_inj] at h
  exact h

end ExactRank

section RankCondition

variable {R : Type u} [Semiring R] [RankCondition R]

/-- Over a semiring `R` satisfying the rank condition, for any two left `R`-modules `M` and `N`
equipped with `R`-bases `bM : Basis ι R M` and `bN : Basis κ R N`, there exists a surjective left
`R`-linear map `M →ₗ[R] N` iff `#κ ≤ #ι` after universe lifting. -/
theorem exists_surjective_linearMap_iff_lift_mk_le {M : Type v} {N : Type v'}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {ι : Type w} {κ : Type w'} (bM : Basis ι R M) (bN : Basis κ R N) :
    (∃ f : M →ₗ[R] N, Function.Surjective f) ↔
      Cardinal.lift.{w} #κ ≤ Cardinal.lift.{w'} #ι := by
  rw [← Finsupp.exists_surjective_linearMap_iff_lift_mk_le (R := R) (ι := ι) (κ := κ)]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨bN.repr.toLinearMap.comp (f.comp bM.repr.symm.toLinearMap),
      bN.repr.surjective.comp (hf.comp bM.repr.symm.surjective)⟩,
    fun ⟨f, hf⟩ ↦ ⟨bN.repr.symm.toLinearMap.comp (f.comp bM.repr.toLinearMap),
      bN.repr.symm.surjective.comp (hf.comp bM.repr.surjective)⟩⟩

/-- Over a semiring `R` satisfying the rank condition, for any two left `R`-modules `M` and `N`
equipped with `R`-bases in the same universe, there exists a surjective left `R`-linear map
`M →ₗ[R] N` iff `#κ ≤ #ι`. -/
theorem exists_surjective_linearMap_iff_mk_le {M : Type v} {N : Type v'}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {ι κ : Type w} (bM : Basis ι R M) (bN : Basis κ R N) :
    (∃ f : M →ₗ[R] N, Function.Surjective f) ↔ #κ ≤ #ι := by
  simpa using exists_surjective_linearMap_iff_lift_mk_le bM bN

end RankCondition

end Basis

namespace Free

open _root_.Module.Free

section InvariantBasisNumber

variable {R : Type u} [Semiring R] [InvariantBasisNumber R]

/-- Over a semiring `R` with invariant basis number, two free left `R`-modules `M` and `N` of
arbitrary rank are `R`-linearly isomorphic iff their chosen basis index types have equal lifted
cardinality. -/
theorem nonempty_linearEquiv_iff_lift_mk_chooseBasisIndex_eq
    {M : Type v} {N : Type v'} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Module.Free R M] [Module.Free R N] :
    Nonempty (M ≃ₗ[R] N) ↔
      Cardinal.lift.{v'} #(ChooseBasisIndex R M) =
        Cardinal.lift.{v} #(ChooseBasisIndex R N) :=
  Basis.nonempty_linearEquiv_iff_lift_mk_eq (chooseBasis R M) (chooseBasis R N)

/-- Over a semiring `R` with invariant basis number, two free left `R`-modules `M` and `N` in the
same universe are `R`-linearly isomorphic iff `#(ChooseBasisIndex R M) = #(ChooseBasisIndex R N)`.
-/
theorem nonempty_linearEquiv_iff_mk_chooseBasisIndex_eq
    {M N : Type v} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Module.Free R M] [Module.Free R N] :
    Nonempty (M ≃ₗ[R] N) ↔ #(ChooseBasisIndex R M) = #(ChooseBasisIndex R N) :=
  Basis.nonempty_linearEquiv_iff_mk_eq (chooseBasis R M) (chooseBasis R N)

/-- **Finite-free cancellation under invariant basis number**: for arbitrary (possibly infinite
rank) free left `R`-modules `M` and `N` and any finitely generated free left `R`-module `F` over a
semiring `R` with invariant basis number, `(M × F) ≃ₗ[R] (N × F)` holds iff `M ≃ₗ[R] N`. -/
theorem nonempty_prod_linearEquiv_iff {M : Type vM} {N : Type vQ} {F : Type vK}
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid F]
    [Module R M] [Module R N] [Module R F]
    [Module.Free R M] [Module.Free R N] [Module.Free R F] [Module.Finite R F] :
    Nonempty ((M × F) ≃ₗ[R] (N × F)) ↔ Nonempty (M ≃ₗ[R] N) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨e.prodCongr (LinearEquiv.refl R F)⟩⟩
  let bM := chooseBasis R M
  let bN := chooseBasis R N
  let bF := chooseBasis R F
  have hb := mk_eq_mk_of_basis ((bM.prod bF).map e) (bN.prod bF)
  simp only [Cardinal.mk_sum, Cardinal.mk_fintype, Cardinal.lift_add, Cardinal.lift_natCast,
    Cardinal.lift_lift] at hb
  have heq : Cardinal.lift.{vQ} #(ChooseBasisIndex R M) =
      Cardinal.lift.{vM} #(ChooseBasisIndex R N) :=
    (Cardinal.lift_umax_eq.{vM, vQ, vK}).mp
      (Cardinal.eq_of_add_eq_add_right hb Cardinal.natCast_lt_aleph0)
  obtain ⟨σ⟩ := Cardinal.lift_mk_eq'.mp heq
  exact ⟨bM.equiv bN σ⟩

end InvariantBasisNumber

section CountableNonCancellation

/-- Countably infinite free direct summands fail to cancel even over `ℤ`: `ℕ →₀ ℤ` absorbs both
`ℤ` and `ℤ × ℤ` so that `(ℤ × (ℕ →₀ ℤ)) ≃ₗ[ℤ] ((ℤ × ℤ) × (ℕ →₀ ℤ))`, whereas `ℤ ≄ ℤ × ℤ`. -/
theorem nonempty_int_prod_nat_finsupp_linearEquiv_and_not_linearEquiv :
    Nonempty ((ℤ × (ℕ →₀ ℤ)) ≃ₗ[ℤ] ((ℤ × ℤ) × (ℕ →₀ ℤ))) ∧
      ¬ Nonempty (ℤ ≃ₗ[ℤ] (ℤ × ℤ)) := by
  refine ⟨?_, fun ⟨e⟩ ↦ ?_⟩
  · let b1 : Basis (Unit ⊕ ℕ) ℤ (ℤ × (ℕ →₀ ℤ)) :=
      (Basis.singleton Unit ℤ).prod Finsupp.basisSingleOne
    let b2 : Basis ((Unit ⊕ Unit) ⊕ ℕ) ℤ ((ℤ × ℤ) × (ℕ →₀ ℤ)) :=
      ((Basis.singleton Unit ℤ).prod (Basis.singleton Unit ℤ)).prod Finsupp.basisSingleOne
    let σ1 : Unit ⊕ ℕ ≃ ℕ := (Equiv.sumComm Unit ℕ).trans Equiv.natSumPUnitEquivNat
    let σ2 : (Unit ⊕ Unit) ⊕ ℕ ≃ ℕ :=
      ((Equiv.sumAssoc Unit Unit ℕ).trans (Equiv.sumCongr (Equiv.refl Unit) σ1)).trans σ1
    exact ⟨b1.equiv b2 (σ1.trans σ2.symm)⟩
  · let b1 : Basis Unit ℤ ℤ := Basis.singleton Unit ℤ
    have h := mk_eq_mk_of_basis (b1.map e) (b1.prod b1)
    simp at h

end CountableNonCancellation

section RankCondition

variable {R : Type u} [Semiring R] [RankCondition R]

/-- Over a semiring `R` satisfying the rank condition, for any two free left `R`-modules `M` and
`N`, there exists a surjective left `R`-linear map `M →ₗ[R] N` iff the lifted cardinality of
`ChooseBasisIndex R N` is at most that of `ChooseBasisIndex R M`. -/
theorem exists_surjective_linearMap_iff_lift_mk_chooseBasisIndex_le
    {M : Type v} {N : Type v'} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Module.Free R M] [Module.Free R N] :
    (∃ f : M →ₗ[R] N, Function.Surjective f) ↔
      Cardinal.lift.{v} #(ChooseBasisIndex R N) ≤
        Cardinal.lift.{v'} #(ChooseBasisIndex R M) :=
  Basis.exists_surjective_linearMap_iff_lift_mk_le (chooseBasis R M) (chooseBasis R N)

/-- Over a semiring `R` satisfying the rank condition, for any two free left `R`-modules `M` and
`N` in the same universe, there exists a surjective left `R`-linear map `M →ₗ[R] N` iff
`#(ChooseBasisIndex R N) ≤ #(ChooseBasisIndex R M)`. -/
theorem exists_surjective_linearMap_iff_mk_chooseBasisIndex_le
    {M N : Type v} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Module.Free R M] [Module.Free R N] :
    (∃ f : M →ₗ[R] N, Function.Surjective f) ↔
      #(ChooseBasisIndex R N) ≤ #(ChooseBasisIndex R M) :=
  Basis.exists_surjective_linearMap_iff_mk_le (chooseBasis R M) (chooseBasis R N)

end RankCondition

end Free

end Module

/-! ### Suffix-free word codes and free monoid algebra separation -/

namespace FreeMonoid

/-- The suffix-free code word $w_n = x_1 x_0^n$ in `FreeMonoid X` attached to letters `x₀, x₁ : X`
and an exponent `n : ℕ`. -/
def suffixCode {X : Type*} (x₀ x₁ : X) (n : ℕ) : FreeMonoid X :=
  FreeMonoid.of x₁ * FreeMonoid.of x₀ ^ n

/-- Definitional unfolding of `suffixCode x₀ x₁ n` as `FreeMonoid.of x₁ * FreeMonoid.of x₀ ^ n`. -/
theorem suffixCode_def {X : Type*} (x₀ x₁ : X) (n : ℕ) :
    suffixCode x₀ x₁ n = FreeMonoid.of x₁ * FreeMonoid.of x₀ ^ n := by rfl

/-- At exponent `0`, `suffixCode x₀ x₁ 0` is the single-letter word `FreeMonoid.of x₁`. -/
@[simp, grind =]
theorem suffixCode_zero {X : Type*} (x₀ x₁ : X) :
    suffixCode x₀ x₁ 0 = FreeMonoid.of x₁ := by simp [suffixCode_def]

/-- Step recurrence for suffix-free code words: incrementing the exponent right-multiplies
`suffixCode x₀ x₁ n` by `FreeMonoid.of x₀`. -/
theorem suffixCode_succ {X : Type*} (x₀ x₁ : X) (n : ℕ) :
    suffixCode x₀ x₁ (n + 1) = suffixCode x₀ x₁ n * FreeMonoid.of x₀ := by
  rw [suffixCode_def, suffixCode_def, pow_succ, mul_assoc]

private lemma mul_of_eq_mul_of_iff {X : Type*} {u v : FreeMonoid X} {a b : X} :
    u * FreeMonoid.of a = v * FreeMonoid.of b ↔ u = v ∧ a = b := by
  simp [FreeMonoid.ext_iff]

/-- When `x₀ ≠ x₁` in `X`, right multiplication by `suffixCode x₀ x₁` in `FreeMonoid X` separates
all prefixes and exponents: `u * suffixCode x₀ x₁ m = v * suffixCode x₀ x₁ n ↔ u = v ∧ m = n`. -/
theorem mul_suffixCode_eq_iff {X : Type*} {x₀ x₁ : X} (hx : x₀ ≠ x₁)
    (u v : FreeMonoid X) (m n : ℕ) :
    u * suffixCode x₀ x₁ m = v * suffixCode x₀ x₁ n ↔ u = v ∧ m = n := by
  refine ⟨?_, fun ⟨hu, hmn⟩ ↦ by rw [hu, hmn]⟩
  induction m generalizing n u v with
  | zero =>
    cases n with
    | zero => rw [suffixCode_zero]; exact fun h ↦ ⟨(mul_of_eq_mul_of_iff.mp h).1, rfl⟩
    | succ n' =>
      rw [suffixCode_zero, suffixCode_succ, ← mul_assoc]
      exact fun h ↦ False.elim (hx (mul_of_eq_mul_of_iff.mp h).2.symm)
  | succ m' ih =>
    cases n with
    | zero =>
      rw [suffixCode_zero, suffixCode_succ, ← mul_assoc]
      exact fun h ↦ False.elim (hx (mul_of_eq_mul_of_iff.mp h).2)
    | succ n' =>
      rw [suffixCode_succ, suffixCode_succ, ← mul_assoc, ← mul_assoc]
      intro h
      obtain ⟨huv, rfl⟩ := ih u v n' (mul_of_eq_mul_of_iff.mp h).1
      exact ⟨huv, rfl⟩

end FreeMonoid

namespace MonoidAlgebra

open _root_.MonoidAlgebra

section FreeMonoidEmbedDefs

/-- For a semiring `k` and letters `x₀, x₁ : X`, the left `R`-linear map `(ℕ →₀ R) →ₗ[R] R`
(where `R = MonoidAlgebra k (FreeMonoid X)`) sending the `n`-th standard basis element to
`single (FreeMonoid.suffixCode x₀ x₁ n) 1`. -/
noncomputable def freeMonoidInfiniteEmbed (k : Type*) [Semiring k] {X : Type*} (x₀ x₁ : X) :
    (ℕ →₀ MonoidAlgebra k (FreeMonoid X)) →ₗ[MonoidAlgebra k (FreeMonoid X)]
      MonoidAlgebra k (FreeMonoid X) :=
  Finsupp.linearCombination (MonoidAlgebra k (FreeMonoid X))
    (fun n ↦ MonoidAlgebra.single (FreeMonoid.suffixCode x₀ x₁ n) (1 : k))

/-- Finite-coordinate restriction `(Fin m → R) →ₗ[R] R` of `freeMonoidInfiniteEmbed` sending `w` to
`∑ i : Fin m, w i * single (FreeMonoid.suffixCode x₀ x₁ i.val) 1`. -/
noncomputable def freeMonoidFinEmbed (k : Type*) [Semiring k] {X : Type*}
    (x₀ x₁ : X) (m : ℕ) :
    (Fin m → MonoidAlgebra k (FreeMonoid X)) →ₗ[MonoidAlgebra k (FreeMonoid X)]
      MonoidAlgebra k (FreeMonoid X) :=
  (freeMonoidInfiniteEmbed k x₀ x₁).comp
    ((Finsupp.lmapDomain (MonoidAlgebra k (FreeMonoid X)) (MonoidAlgebra k (FreeMonoid X))
      (Fin.val : Fin m → ℕ)).comp
      (Finsupp.linearEquivFunOnFinite (MonoidAlgebra k (FreeMonoid X))
        (MonoidAlgebra k (FreeMonoid X)) (Fin m)).symm.toLinearMap)

end FreeMonoidEmbedDefs

section FreeMonoidEmbedAPI

variable {k X : Type*} [Semiring k]

/-- Expansion of `freeMonoidInfiniteEmbed k x₀ x₁ a` as a finitely supported sum over `ℕ`. -/
theorem freeMonoidInfiniteEmbed_def (x₀ x₁ : X) (a : ℕ →₀ MonoidAlgebra k (FreeMonoid X)) :
    freeMonoidInfiniteEmbed k x₀ x₁ a =
      a.sum (fun n c ↦ c * MonoidAlgebra.single (FreeMonoid.suffixCode x₀ x₁ n) (1 : k)) := by rfl

/-- Evaluation of `freeMonoidInfiniteEmbed` on a single coordinate `Finsupp.single n c`. -/
@[simp, grind =]
theorem freeMonoidInfiniteEmbed_single (x₀ x₁ : X) (n : ℕ) (c : MonoidAlgebra k (FreeMonoid X)) :
    freeMonoidInfiniteEmbed k x₀ x₁ (Finsupp.single n c) =
      c * MonoidAlgebra.single (FreeMonoid.suffixCode x₀ x₁ n) (1 : k) := by
  simp [freeMonoidInfiniteEmbed]

/-- When `x₀ ≠ x₁`, the coefficient of `u * suffixCode x₀ x₁ n` in
`freeMonoidInfiniteEmbed k x₀ x₁ a` recovers the `u`-coefficient of `a n`. -/
@[simp, grind =]
theorem coeff_freeMonoidInfiniteEmbed_mul_suffixCode {x₀ x₁ : X} (hx : x₀ ≠ x₁)
    (a : ℕ →₀ MonoidAlgebra k (FreeMonoid X)) (u : FreeMonoid X) (n : ℕ) :
    (freeMonoidInfiniteEmbed k x₀ x₁ a).coeff (u * FreeMonoid.suffixCode x₀ x₁ n) =
      (a n).coeff u := by
  classical
  have hsum :
      (freeMonoidInfiniteEmbed k x₀ x₁ a).coeff (u * FreeMonoid.suffixCode x₀ x₁ n) =
        ∑ m ∈ a.support,
          (a m * MonoidAlgebra.single (FreeMonoid.suffixCode x₀ x₁ m) (1 : k)).coeff
            (u * FreeMonoid.suffixCode x₀ x₁ n) := by
    simp [freeMonoidInfiniteEmbed, Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum]
  rw [hsum]
  have hterm : ∀ m ∈ a.support,
      (a m * MonoidAlgebra.single (FreeMonoid.suffixCode x₀ x₁ m) (1 : k)).coeff
        (u * FreeMonoid.suffixCode x₀ x₁ n) = if m = n then (a n).coeff u else 0 := by
    intro m _
    by_cases hmn : m = n
    · subst hmn; simp [coeff_mul_single_mul]
    · simp only [hmn, ↓reduceIte]
      exact coeff_mul_single_of_forall_mul_ne _ _ fun v heq ↦
        hmn ((FreeMonoid.mul_suffixCode_eq_iff hx v u m n).mp heq).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' a.support n (fun _ ↦ (a n).coeff u)]
  by_cases hn : n ∈ a.support
  · simp [hn]
  · simp [hn, Finsupp.notMem_support_iff.mp hn]

/-- For distinct letters `x₀ ≠ x₁` in `X` and any semiring `k`, the left `R`-linear homomorphism
`freeMonoidInfiniteEmbed k x₀ x₁ : (ℕ →₀ R) →ₗ[R] R` (with `R = MonoidAlgebra k (FreeMonoid X)`) is
injective. -/
theorem freeMonoidInfiniteEmbed_injective {x₀ x₁ : X} (hx : x₀ ≠ x₁) :
    Function.Injective (freeMonoidInfiniteEmbed k x₀ x₁) := fun a b hab ↦ by
  ext n u
  rw [← coeff_freeMonoidInfiniteEmbed_mul_suffixCode hx a u n,
    ← coeff_freeMonoidInfiniteEmbed_mul_suffixCode hx b u n, hab]

/-- Expansion of `freeMonoidFinEmbed k x₀ x₁ m w` as a finite sum over `Fin m`. -/
theorem freeMonoidFinEmbed_def (x₀ x₁ : X) (m : ℕ) (w : Fin m → MonoidAlgebra k (FreeMonoid X)) :
    freeMonoidFinEmbed k x₀ x₁ m w =
      ∑ i : Fin m, w i * MonoidAlgebra.single (FreeMonoid.suffixCode x₀ x₁ i.val) (1 : k) := by
  let f := (Finsupp.linearEquivFunOnFinite (MonoidAlgebra k (FreeMonoid X))
    (MonoidAlgebra k (FreeMonoid X)) (Fin m)).symm w
  change freeMonoidInfiniteEmbed k x₀ x₁ (Finsupp.mapDomain Fin.val f) = _
  rw [freeMonoidInfiniteEmbed_def, Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _)
    (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum_fintype f
      (fun i c ↦ c * MonoidAlgebra.single (FreeMonoid.suffixCode x₀ x₁ i.val) (1 : k))
      (fun _ ↦ zero_mul _)]
  rfl

/-- Evaluation of `freeMonoidFinEmbed` on a single coordinate `Pi.single i c`. -/
@[simp, grind =]
theorem freeMonoidFinEmbed_single (x₀ x₁ : X) {m : ℕ} (i : Fin m)
    (c : MonoidAlgebra k (FreeMonoid X)) :
    freeMonoidFinEmbed k x₀ x₁ m (Pi.single i c) =
      c * MonoidAlgebra.single (FreeMonoid.suffixCode x₀ x₁ i.val) (1 : k) := by
  rw [freeMonoidFinEmbed_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- For distinct letters `x₀ ≠ x₁` in `X` and every `m : ℕ`, the finite coordinate map
`freeMonoidFinEmbed k x₀ x₁ m : (Fin m → R) →ₗ[R] R` is injective. -/
theorem freeMonoidFinEmbed_injective {x₀ x₁ : X} (hx : x₀ ≠ x₁) (m : ℕ) :
    Function.Injective (freeMonoidFinEmbed k x₀ x₁ m) :=
  (freeMonoidInfiniteEmbed_injective hx).comp
    ((Finsupp.mapDomain_injective Fin.val_injective).comp
      (Finsupp.linearEquivFunOnFinite _ _ _).symm.injective)

end FreeMonoidEmbedAPI

section FreeMonoidRankSeparation

/-- Over any semiring `k` satisfying the rank condition and any alphabet `X`, the free monoid
semiring `MonoidAlgebra k (FreeMonoid X)` satisfies the rank condition via augmentation. -/
theorem rankCondition_freeMonoid (k X : Type*) [Semiring k] [RankCondition k] :
    RankCondition (MonoidAlgebra k (FreeMonoid X)) := by
  rw [rankCondition_iff_matrix]
  intro n m f g hgf
  let φ := MonoidAlgebra.augmentation k (FreeMonoid X)
  exact rankCondition_iff_matrix.mp ‹RankCondition k› n m (f.map φ) (g.map φ)
    (by rw [← Matrix.map_mul, hgf, Matrix.map_one _ (map_zero _) (map_one _)])

/-- Over any semiring `k` with invariant basis number and any alphabet `X`, the free monoid
semiring `MonoidAlgebra k (FreeMonoid X)` has invariant basis number. -/
theorem invariantBasisNumber_freeMonoid (k X : Type*) [Semiring k] [InvariantBasisNumber k] :
    InvariantBasisNumber (MonoidAlgebra k (FreeMonoid X)) := by
  rw [invariantBasisNumber_iff_matrix]
  intro n m f g hfg hgf
  let φ := MonoidAlgebra.augmentation k (FreeMonoid X)
  exact invariantBasisNumber_iff_matrix.mp ‹InvariantBasisNumber k› n m (f.map φ) (g.map φ)
    (by rw [← Matrix.map_mul, hfg, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← Matrix.map_mul, hgf, Matrix.map_one _ (map_zero _) (map_one _)])

/-- Over any semiring `k` and any nontrivial alphabet `X`, the free monoid semiring
`MonoidAlgebra k (FreeMonoid X)` fails the strong rank condition. -/
theorem not_strongRankCondition_freeMonoid (k X : Type*) [Semiring k] [Nontrivial X] :
    ¬ StrongRankCondition (MonoidAlgebra k (FreeMonoid X)) := by
  intro hsrc
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne X
  let R := MonoidAlgebra k (FreeMonoid X)
  let f : (Fin 2 → R) →ₗ[R] (Fin 1 → R) :=
    (LinearEquiv.funUnique (Fin 1) R R).symm.toLinearMap.comp (freeMonoidFinEmbed k x₀ x₁ 2)
  have hf : Function.Injective f :=
    (LinearEquiv.funUnique (Fin 1) R R).symm.injective.comp (freeMonoidFinEmbed_injective hx 2)
  have hle : 2 ≤ 1 := @le_of_fin_injective R _ hsrc 2 1 f hf
  omega

/-- Concrete noncommutative separation over `ℚ` on a two-letter alphabet: the free algebra
`MonoidAlgebra ℚ (FreeMonoid (Fin 2))` satisfies `RankCondition` and `InvariantBasisNumber` yet
fails `StrongRankCondition`. -/
theorem rankCondition_and_not_strongRankCondition_freeMonoid_rat_fin_two :
    RankCondition (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) ∧
      InvariantBasisNumber (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) ∧
      ¬ StrongRankCondition (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) :=
  ⟨rankCondition_freeMonoid ℚ (Fin 2),
   invariantBasisNumber_freeMonoid ℚ (Fin 2),
   not_strongRankCondition_freeMonoid ℚ (Fin 2)⟩

end FreeMonoidRankSeparation

end MonoidAlgebra

/-! ### Cuntz–Leavitt families and isomorphism collapse -/

namespace Semiring

section ToPi

variable {ι R : Type*} [Semiring R]

/-- Left `R`-linear coordinate splitting map $\Phi_u : R \to R^\iota$ sending $r \mapsto (r u_i)_i$
associated to a family `u : ι → R`. -/
def leavittToPi (u : ι → R) : R →ₗ[R] (ι → R) where
  toFun r i := r * u i
  map_add' r₁ r₂ := by ext i; exact add_mul r₁ r₂ (u i)
  map_smul' s r := by ext i; exact mul_assoc s r (u i)

/-- Definitional unfolding of `leavittToPi u r` as `fun i ↦ r * u i`. -/
theorem leavittToPi_def (u : ι → R) (r : R) : leavittToPi u r = fun i ↦ r * u i := by rfl

/-- Coordinatewise evaluation of `leavittToPi u r` at index `i`. -/
@[simp, grind =]
theorem leavittToPi_apply (u : ι → R) (r : R) (i : ι) : leavittToPi u r i = r * u i := by rfl

end ToPi

section LeavittFamily

variable {ι R : Type*} [Fintype ι] [Semiring R]

/-- A pair of `ι`-indexed families `u, v : ι → R` in an associative unital semiring `R` over a
finite index type `ι` is a **Cuntz–Leavitt family** if `v i * u i = 1` for all `i`,
`v i * u j = 0` for all `i ≠ j`, and `∑ i, u i * v i = 1`. -/
def IsLeavittFamily (u v : ι → R) : Prop :=
  (∀ i, v i * u i = 1) ∧ (∀ i j, i ≠ j → v i * u j = 0) ∧ ∑ i, u i * v i = 1

/-- Characterization of a Cuntz–Leavitt family `(u, v)` by its orthogonality and completeness
identities. -/
theorem isLeavittFamily_iff (u v : ι → R) :
    IsLeavittFamily u v ↔
      (∀ i, v i * u i = 1) ∧ (∀ i j, i ≠ j → v i * u j = 0) ∧ ∑ i, u i * v i = 1 := by rfl

/-- Left `R`-linear coordinate synthesis map $\Psi_v : R^\iota \to R$ sending
$w \mapsto \sum_{i \in \iota} w_i v_i$ associated to a family `v : ι → R` over `[Fintype ι]`. -/
def leavittFromPi (v : ι → R) : (ι → R) →ₗ[R] R where
  toFun w := ∑ i, w i * v i
  map_add' w₁ w₂ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' s w := by simp [mul_assoc, Finset.mul_sum]

/-- Evaluation of `leavittFromPi v` on a coordinate tuple `w : ι → R`. -/
@[simp, grind =]
theorem leavittFromPi_apply (v : ι → R) (w : ι → R) :
    leavittFromPi v w = ∑ i, w i * v i := by rfl

namespace IsLeavittFamily

/-- Diagonal relation of a Cuntz–Leavitt family: `v i * u i = 1` for every `i : ι`. -/
theorem mul_self {u v : ι → R} (h : IsLeavittFamily u v) (i : ι) : v i * u i = 1 := by
  exact h.1 i

/-- Off-diagonal orthogonality of a Cuntz–Leavitt family: `v i * u j = 0` whenever `i ≠ j`. -/
theorem mul_of_ne {u v : ι → R} (h : IsLeavittFamily u v) {i j : ι} (hij : i ≠ j) :
    v i * u j = 0 := by
  exact h.2.1 i j hij

/-- Completeness identity of a Cuntz–Leavitt family: `∑ i, u i * v i = 1`. -/
theorem sum_mul {u v : ι → R} (h : IsLeavittFamily u v) : ∑ i, u i * v i = 1 := by
  exact h.2.2

/-- For a Cuntz–Leavitt family `(u, v)`, `leavittFromPi v` is a left inverse to `leavittToPi u`. -/
theorem leavittFromPi_comp_leavittToPi {u v : ι → R} (h : IsLeavittFamily u v) :
    (leavittFromPi v).comp (leavittToPi u) = LinearMap.id :=
  LinearMap.ext fun r ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, leavittToPi_apply, leavittFromPi_apply,
      mul_assoc, ← Finset.mul_sum, h.sum_mul, mul_one, LinearMap.id_coe, id_eq]

/-- For a Cuntz–Leavitt family `(u, v)`, `leavittToPi u` is a left inverse to `leavittFromPi v`. -/
theorem leavittToPi_comp_leavittFromPi {u v : ι → R} (h : IsLeavittFamily u v) :
    (leavittToPi u).comp (leavittFromPi v) = LinearMap.id :=
  LinearMap.ext fun w ↦ funext fun j ↦ by
    classical
    simp only [LinearMap.coe_comp, Function.comp_apply, leavittFromPi_apply, leavittToPi_apply,
      Finset.sum_mul, mul_assoc, LinearMap.id_coe, id_eq]
    have hterm : ∀ i ∈ Finset.univ, w i * (v i * u j) = if i = j then w j else 0 := by
      intro i _
      by_cases hij : i = j
      · subst hij; simp [h.mul_self i]
      · simp [hij, h.mul_of_ne hij]
    rw [Finset.sum_congr rfl hterm]
    simp

/-- A Cuntz–Leavitt family `(u, v)` indexed by a finite type `ι` induces an explicit left `R`-linear
isomorphism `R ≃ₗ[R] (ι → R)` with forward map `leavittToPi u` and inverse `leavittFromPi v`. -/
def linearEquivPi {u v : ι → R} (h : IsLeavittFamily u v) : R ≃ₗ[R] (ι → R) :=
  LinearEquiv.ofLinearMap (leavittToPi u) (leavittFromPi v)
    h.leavittToPi_comp_leavittFromPi h.leavittFromPi_comp_leavittToPi

/-- Forward coordinate evaluation of `h.linearEquivPi`. -/
@[simp, grind =]
theorem linearEquivPi_apply {u v : ι → R} (h : IsLeavittFamily u v) (r : R) (i : ι) :
    h.linearEquivPi r i = r * u i := by rfl

/-- Inverse evaluation of `h.linearEquivPi`. -/
@[simp, grind =]
theorem linearEquivPi_symm_apply {u v : ι → R} (h : IsLeavittFamily u v) (w : ι → R) :
    h.linearEquivPi.symm w = ∑ i, w i * v i := by rfl

/-- Iterating a Cuntz–Leavitt splitting of size `d = Fintype.card ι ≥ 1` `q` times yields a left
`R`-linear isomorphism `R ≃ₗ[R] (Fin (1 + q * (d - 1)) → R)` for every `q : ℕ`. -/
theorem nonempty_linearEquiv_fin_add_mul {u v : ι → R} (h : IsLeavittFamily u v)
    (hd : 1 ≤ Fintype.card ι) (q : ℕ) :
    Nonempty (R ≃ₗ[R] (Fin (1 + q * (Fintype.card ι - 1)) → R)) := by
  set d := Fintype.card ι
  have e_d : R ≃ₗ[R] (Fin d → R) :=
    h.linearEquivPi.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin ι).symm)
  induction q with
  | zero =>
    have h0 : 1 + 0 * (d - 1) = 1 := by simp
    exact ⟨(LinearEquiv.funUnique (Fin 1) R R).symm.trans
      (LinearEquiv.funCongrLeft R R (finCongr h0))⟩
  | succ q ih =>
    obtain ⟨eq_q⟩ := ih
    let m := q * (d - 1)
    let splitIdx : Fin (1 + m) ≃ Fin 1 ⊕ Fin m := finSumFinEquiv.symm
    let step1 : (Fin (1 + m) → R) ≃ₗ[R] (R × (Fin m → R)) :=
      (LinearEquiv.funCongrLeft R R splitIdx.symm).trans
        ((LinearEquiv.sumArrowLequivProdArrow (Fin 1) (Fin m) R R).trans
          ((LinearEquiv.funUnique (Fin 1) R R).prodCongr (LinearEquiv.refl R (Fin m → R))))
    let step2 : (R × (Fin m → R)) ≃ₗ[R] ((Fin d → R) × (Fin m → R)) :=
      e_d.prodCongr (LinearEquiv.refl R (Fin m → R))
    have harith : d + m = 1 + (q + 1) * (d - 1) := by
      have hd1 : d = 1 + (d - 1) := by omega
      calc
        d + m = 1 + (d - 1) + q * (d - 1) := by rw [← hd1]
        _ = 1 + (q + 1) * (d - 1) := by ring
    let step3 : ((Fin d → R) × (Fin m → R)) ≃ₗ[R] (Fin (1 + (q + 1) * (d - 1)) → R) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin m) R R).symm.trans
        (LinearEquiv.funCongrLeft R R (finSumFinEquiv.trans (finCongr harith)).symm)
    exact ⟨eq_q.trans (step1.trans (step2.trans step3))⟩

/-- Any semiring admitting a Cuntz–Leavitt family of cardinality at least `2` fails the invariant
basis number property. -/
theorem not_invariantBasisNumber {u v : ι → R} (h : IsLeavittFamily u v)
    (hd : 2 ≤ Fintype.card ι) : ¬ InvariantBasisNumber R := by
  intro hibn
  let e1 : (Fin 1 → R) ≃ₗ[R] (Fin (Fintype.card ι) → R) :=
    (LinearEquiv.funUnique (Fin 1) R R).trans
      (h.linearEquivPi.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin ι).symm))
  have heq : 1 = Fintype.card ι := @eq_of_fin_equiv R _ hibn 1 (Fintype.card ι) e1
  omega

/-- Any semiring admitting a Cuntz–Leavitt family of cardinality at least `2` fails the rank
condition. -/
theorem not_rankCondition {u v : ι → R} (h : IsLeavittFamily u v)
    (hd : 2 ≤ Fintype.card ι) : ¬ RankCondition R := fun hrc ↦
  h.not_invariantBasisNumber hd (@invariantBasisNumber_of_rankCondition R _ hrc)

/-- Any semiring admitting a Cuntz–Leavitt family of cardinality at least `2` fails the strong rank
condition. -/
theorem not_strongRankCondition {u v : ι → R} (h : IsLeavittFamily u v)
    (hd : 2 ≤ Fintype.card ι) : ¬ StrongRankCondition R := fun hsrc ↦
  h.not_rankCondition hd (@rankCondition_of_strongRankCondition R _ hsrc)

end IsLeavittFamily

/-- The commutative ring `ℤ` admits no Cuntz–Leavitt family of cardinality `2`. -/
theorem not_exists_isLeavittFamily_fin_two_int :
    ¬ ∃ u v : Fin 2 → ℤ, IsLeavittFamily u v := by
  rintro ⟨u, v, huv⟩
  exact huv.not_invariantBasisNumber (by decide) inferInstance

end LeavittFamily

end Semiring

/-! ### Modular shift Cuntz–Leavitt families on countable free endomorphism semirings -/

namespace Module

section ModShiftDefs

variable (K : Type*) [Semiring K]

/-- Euclidean modular shift inclusion operator $U_r \in \mathrm{End}_K(K^{(\mathbb{N})})$ for
modulus `m + 1` and residue `r : Fin (m + 1)`, sending $e_q$ to $e_{(m + 1) q + r}$. -/
noncomputable def modShiftIncl (m : ℕ) (r : Fin (m + 1)) : Module.End K (ℕ →₀ K) :=
  Finsupp.lmapDomain K K (fun q : ℕ ↦ (m + 1) * q + r.val)

/-- Euclidean modular shift retraction operator $V_r \in \mathrm{End}_K(K^{(\mathbb{N})})$ for
modulus `m + 1` and residue `r : Fin (m + 1)`, sending $e_n$ to $e_{n / (m + 1)}$ when
`n % (m + 1) = r.val` and to `0` otherwise. -/
noncomputable def modShiftRetract (m : ℕ) (r : Fin (m + 1)) : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K (fun n : ℕ ↦
    if n % (m + 1) = r.val then Finsupp.single (n / (m + 1)) (1 : K) else 0)

end ModShiftDefs

section ModShiftAPI

variable {K : Type*} [Semiring K]

/-- Definitional unfolding of `modShiftIncl K m r x` as `Finsupp.lmapDomain`. -/
theorem modShiftIncl_def (m : ℕ) (r : Fin (m + 1)) (x : ℕ →₀ K) :
    modShiftIncl K m r x =
      Finsupp.lmapDomain K K (fun q : ℕ ↦ (m + 1) * q + r.val) x := by rfl

/-- Evaluation of `modShiftIncl K m r` on a single basis coordinate `Finsupp.single q c`. -/
@[simp, grind =]
theorem modShiftIncl_single (m : ℕ) (r : Fin (m + 1)) (q : ℕ) (c : K) :
    modShiftIncl K m r (Finsupp.single q c) =
      Finsupp.single ((m + 1) * q + r.val) c := by simp [modShiftIncl]

/-- Expansion of `modShiftRetract K m r x` as a finitely supported sum over `ℕ`. -/
theorem modShiftRetract_def (m : ℕ) (r : Fin (m + 1)) (x : ℕ →₀ K) :
    modShiftRetract K m r x =
      x.sum (fun n c ↦ c •
        if n % (m + 1) = r.val then Finsupp.single (n / (m + 1)) (1 : K) else 0) := by rfl

/-- Evaluation of `modShiftRetract K m r` on a single basis coordinate `Finsupp.single n c`. -/
@[simp, grind =]
theorem modShiftRetract_single (m : ℕ) (r : Fin (m + 1)) (n : ℕ) (c : K) :
    modShiftRetract K m r (Finsupp.single n c) =
      if n % (m + 1) = r.val then Finsupp.single (n / (m + 1)) c else 0 := by
  by_cases h : n % (m + 1) = r.val <;> simp [modShiftRetract, h]

private lemma add_mod_eq_val (m q : ℕ) (r : Fin (m + 1)) :
    ((m + 1) * q + r.val) % (m + 1) = r.val := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

private lemma add_div_eq_quot (m q : ℕ) (r : Fin (m + 1)) :
    ((m + 1) * q + r.val) / (m + 1) = q := by
  rw [Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt r.isLt, add_zero]

/-- For each residue `r : Fin (m + 1)`, `modShiftRetract K m r` is a left inverse to
`modShiftIncl K m r`. -/
@[simp, grind =]
theorem modShiftRetract_mul_modShiftIncl_self (m : ℕ) (r : Fin (m + 1)) :
    modShiftRetract K m r * modShiftIncl K m r = 1 := by
  refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    one_apply_eq_self, modShiftIncl_single, modShiftRetract_single, add_mod_eq_val, add_div_eq_quot,
    ↓reduceIte]

/-- For distinct residues `i ≠ j` in `Fin (m + 1)`, the modular shift retraction `modShiftRetract`
at `i` annihilates the modular shift inclusion `modShiftIncl` at `j`. -/
theorem modShiftRetract_mul_modShiftIncl_of_ne (m : ℕ) {i j : Fin (m + 1)} (hij : i ≠ j) :
    modShiftRetract K m i * modShiftIncl K m j = 0 := by
  have hval : j.val ≠ i.val := fun h ↦ hij (Fin.ext h.symm)
  refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    LinearMap.zero_apply, modShiftIncl_single, modShiftRetract_single, add_mod_eq_val, hval,
    ↓reduceIte]

/-- The projections `modShiftIncl K m r * modShiftRetract K m r` sum to `1` across `Fin (m + 1)`. -/
theorem sum_modShiftIncl_mul_modShiftRetract (m : ℕ) :
    ∑ r : Fin (m + 1), modShiftIncl K m r * modShiftRetract K m r = 1 := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  let r₀ : Fin (m + 1) := ⟨n % (m + 1), Nat.mod_lt n (Nat.succ_pos m)⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply,
    mul_apply_eq_comp, one_apply_eq_self]
  rw [Finset.sum_eq_single r₀]
  · simp [r₀, Nat.div_add_mod n (m + 1)]
  · intro r _ hr
    have hval : n % (m + 1) ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
    simp [hval]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ r₀))

end ModShiftAPI

section ModShiftCollapse

variable (K : Type*) [Semiring K]

/-- For every semiring `K` and every `m : ℕ`, the Euclidean modular shift operators
`modShiftIncl K m` and `modShiftRetract K m` form a Cuntz–Leavitt family of cardinality `m + 1` in
`Module.End K (ℕ →₀ K)`. -/
theorem isLeavittFamily_modShift (m : ℕ) :
    Semiring.IsLeavittFamily (modShiftIncl K m) (modShiftRetract K m) :=
  ⟨modShiftRetract_mul_modShiftIncl_self m,
   fun _ _ hij ↦ modShiftRetract_mul_modShiftIncl_of_ne m hij,
   sum_modShiftIncl_mul_modShiftRetract m⟩

/-- Over `E = Module.End K (ℕ →₀ K)` for any semiring `K`, all positive finite free ranks collapse
into a single isomorphism class: for all `a, b > 0`, `(Fin a → E) ≃ₗ[E] (Fin b → E)`. -/
theorem nonempty_fin_end_nat_finsupp_linearEquiv {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nonempty ((Fin a → Module.End K (ℕ →₀ K)) ≃ₗ[Module.End K (ℕ →₀ K)]
      (Fin b → Module.End K (ℕ →₀ K))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  exact ⟨(isLeavittFamily_modShift K m).linearEquivPi.symm.trans
    (isLeavittFamily_modShift K n).linearEquivPi⟩

/-- When `K` is nontrivial, the rank-zero free module `Fin 0 → E` over
`E = Module.End K (ℕ →₀ K)` is not isomorphic to `Fin 1 → E`. -/
theorem not_nonempty_fin_zero_linearEquiv_fin_one_end_nat_finsupp [Nontrivial K] :
    ¬ Nonempty ((Fin 0 → Module.End K (ℕ →₀ K)) ≃ₗ[Module.End K (ℕ →₀ K)]
      (Fin 1 → Module.End K (ℕ →₀ K))) := by
  rintro ⟨e⟩
  have hzero : e.symm (fun _ ↦ 1) = e.symm (fun _ ↦ 0) := Subsingleton.elim _ _
  have hone_eq_zero : (1 : Module.End K (ℕ →₀ K)) = 0 := congrFun (e.symm.injective hzero) 0
  have hsingle := congrArg (fun f : Module.End K (ℕ →₀ K) ↦ f (Finsupp.single 0 1) 0) hone_eq_zero
  simp at hsingle

/-- For any semiring `K`, the countable free endomorphism semiring `Module.End K (ℕ →₀ K)` fails the
invariant basis number property (and hence fails both the rank condition and the strong rank
condition). -/
theorem not_invariantBasisNumber_end_nat_finsupp :
    ¬ InvariantBasisNumber (Module.End K (ℕ →₀ K)) :=
  (isLeavittFamily_modShift K 1).not_invariantBasisNumber (by decide)

end ModShiftCollapse

end Module

end PaperLib

end
