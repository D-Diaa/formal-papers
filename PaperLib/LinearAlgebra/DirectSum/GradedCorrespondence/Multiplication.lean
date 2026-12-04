/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import TauCeti.LinearAlgebra.GradedCorrespondence.Trivial
public import TauCeti.RingTheory.GradedAlgebra.Trivial

import TauCeti.LinearAlgebra.GradedCorrespondence.Multiplication

/-!
# Multiplicative, Unital, and Module-Action Graded Correspondences

This module extends `TauCeti.LinearAlgebra.GradedCorrespondence.Multiplication` with compatibility
predicates for multiplicative and unital correspondences, unit degree-zero concentration, Cauchy
convolution of graded scalar actions across module correspondences, an exact necessary and
sufficient criterion for `totalTransfer` to preserve multiplication on all mixed inputs, bundled
ring and algebra homomorphisms in the subsemigroup-coideal regime, and a sharp counterexample on
the integer Laurent group ring `AddMonoidAlgebra ℤ ℤ`:

1. **Multiplicative and unital compatibility**: `PaperLib.GradedCorrespondence.IsMulCompatible` and
   `PaperLib.GradedCorrespondence.IsOneCompatible` record that the right leg sends admissible left
   lifts of homogeneous products and of `1` to products and `1` in the target, together with
   middle-operation criteria, graph correspondence characterizations, and homogeneous product
   convolution (`PaperLib.GradedCorrespondence.IsMulCompatible.transfer_mul`).
2. **Unit degree concentration and total transfer unitality**: for a unitally compatible
   correspondence into a graded semiring, the homogeneous transfer of `1` equals `1` in degree `0`
   and `0` in all nonzero degrees (`PaperLib.GradedCorrespondence.transfer_one_apply`), while
   `totalTransfer 1 = 1` holds unconditionally under `IsOneCompatible` and characterizes
   `IsOneCompatible` when `1 ≠ 0` in the target
   (`PaperLib.GradedCorrespondence.totalTransfer_one_eq_one_iff`).
3. **Graded scalar-action Cauchy convolution**: for compatible algebra and module graded
   correspondences into internally decomposed scalar and module targets, the homogeneous transfer
   of `r • u` is the finite convolution of the algebra and module transfers over their actual
   output supports (`PaperLib.GradedCorrespondence.transfer_smul`).
4. **Exact multiplicativity criterion and bundled homomorphisms**:
   `PaperLib.GradedCorrespondence.map_mul_totalTransfer_iff` characterizes global multiplicativity
   of `totalTransfer` via admissible-pair compatibility and vanishing on mixed
   inadmissible-to-admissible degree sums; in the subsemigroup-coideal regime, `totalTransfer`
   bundles into `U →+* V` (`PaperLib.GradedCorrespondence.totalTransferRingHomOfCoideal`) and
   `U →ₐ[R] V` (`PaperLib.GradedCorrespondence.totalTransferAlgHomOfCoideal`), specializing to
   `Set.univ` and degree-zero augmentations (`{0}` under zero-sum triviality and `ℕ`-gradings).
5. **Laurent group-ring counterexample and `[Nontrivial]` witnesses**:
   `PaperLib.GradedCorrespondence.laurentZeroCorr` on `AddMonoidAlgebra ℤ ℤ` at admissible set
   `{0}` satisfies `0 ∈ {0}`, additive closure, `IsMulCompatible`, and `IsOneCompatible`, yet fails
   global multiplicativity of `totalTransfer` on `t * t⁻¹ = 1`;
   `TauCeti.GradedCorrespondence.Examples.doubleGraph` on `ℚ` provides `[Nontrivial]` negative
   witnesses for both `IsMulCompatible` and `IsOneCompatible`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.GradedCorrespondence.IsMulCompatible`,
  `PaperLib.GradedCorrespondence.IsOneCompatible`: multiplicative and unital compatibility
  predicates for graded correspondences.
- `PaperLib.GradedCorrespondence.totalTransferRingHomOfCoideal`,
  `PaperLib.GradedCorrespondence.totalTransferRingHomUniv`,
  `PaperLib.GradedCorrespondence.totalTransferAugmentationRingHom`,
  `PaperLib.GradedCorrespondence.totalTransferNatAugmentationRingHom`: bundled ring
  homomorphisms `U →+* V` in the subsemigroup-coideal, universal, and augmentation regimes.
- `PaperLib.GradedCorrespondence.totalTransferAlgHomOfCoideal`,
  `PaperLib.GradedCorrespondence.totalTransferAlgHomUniv`,
  `PaperLib.GradedCorrespondence.totalTransferAugmentationAlgHom`,
  `PaperLib.GradedCorrespondence.totalTransferNatAugmentationAlgHom`: bundled `R`-algebra
  homomorphisms `U →ₐ[R] V`.
- `PaperLib.GradedCorrespondence.laurentZeroCorr`: degree-zero correspondence on
  `AddMonoidAlgebra ℤ ℤ`.

## Main results

- `PaperLib.GradedCorrespondence.isMulCompatible_of_middle_mul`,
  `PaperLib.GradedCorrespondence.isMulCompatible_graph_of_map_mul`,
  `PaperLib.GradedCorrespondence.IsMulCompatible.transfer_mul`: middle-multiplication criterion,
  graph characterization, and Cauchy convolution of homogeneous products.
- `PaperLib.GradedCorrespondence.isOneCompatible_of_middle_one`,
  `PaperLib.GradedCorrespondence.isOneCompatible_graph_of_map_one`,
  `PaperLib.GradedCorrespondence.transfer_one_apply`,
  `PaperLib.GradedCorrespondence.IsOneCompatible.totalTransfer_one`,
  `PaperLib.GradedCorrespondence.isOneCompatible_of_totalTransfer_one`,
  `PaperLib.GradedCorrespondence.totalTransfer_one_eq_one_iff`: unit degree concentration and total
  transfer unitality.
- `PaperLib.GradedCorrespondence.transfer_smul`: Cauchy convolution of graded scalar actions.
- `PaperLib.GradedCorrespondence.map_mul_totalTransfer_iff`,
  `PaperLib.GradedCorrespondence.IsMulCompatible.map_mul_totalTransfer_iff_vanish`,
  `PaperLib.GradedCorrespondence.totalTransfer_mul_of_coideal`: exact multiplicativity criteria for
  `totalTransfer` and sufficiency in the subsemigroup-coideal regime.
- `PaperLib.GradedCorrespondence.not_map_mul_totalTransfer_laurentZeroCorr`,
  `PaperLib.GradedCorrespondence.laurentZeroCorr_counterexample`,
  `PaperLib.GradedCorrespondence.not_isMulCompatible_doubleGraph`,
  `PaperLib.GradedCorrespondence.not_isOneCompatible_doubleGraph`,
  `PaperLib.GradedCorrespondence.exists_isMulCompatible_and_not_isMulCompatible`,
  `PaperLib.GradedCorrespondence.exists_isOneCompatible_and_not_isOneCompatible`: sharpness and
  nontriviality witnesses.

## References

- [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Softcover edition of the 2nd
  printing 1989, Springer-Verlag, Berlin, Ch. II–III, ISBN 3-540-64243-9, Zbl 0904.00001.
- [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. II–III, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

graded correspondence, graded ring, graded module, Cauchy convolution, ring homomorphism
-/

public section

open TauCeti
open TauCeti.GradedCorrespondence

namespace PaperLib.GradedCorrespondence

/-! ### Multiplicative compatibility -/

section MulCompatible

variable {R B U V ι κ : Type*} [Semiring R]
  [AddCommMonoid B] [Module R B]
  [AddCommMonoid U] [Module R U] [Mul U]
  [AddCommMonoid V] [Module R V] [Mul V]
  [Add ι] {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V}
  [SetLike.GradedMul 𝒰] {I : Set ι} {J : Set κ}

/-- A graded correspondence `C` is multiplicatively compatible if for all admissible left degrees
`i, j : I` whose sum `(i : ι) + (j : ι)` also lies in `I` and all homogeneous elements `a : 𝒰 i`,
`b : 𝒰 j`, the right leg maps the chosen lift of `a * b` to the product of the right-leg images of
the chosen lifts of `a` and `b`. -/
def IsMulCompatible (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) : Prop :=
  ∀ (i j : I) (hij : (i : ι) + (j : ι) ∈ I) (a : 𝒰 i) (b : 𝒰 j),
    C.right (C.liftLeft ⟨(i : ι) + (j : ι), hij⟩
      ⟨(a : U) * (b : U), SetLike.mul_mem_graded a.2 b.2⟩) =
      C.right (C.liftLeft i a) * C.right (C.liftLeft j b)

/-- Definitional unfolding of `IsMulCompatible`. -/
theorem isMulCompatible_def (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) :
    IsMulCompatible C =
      ∀ (i j : I) (hij : (i : ι) + (j : ι) ∈ I) (a : 𝒰 i) (b : 𝒰 j),
        C.right (C.liftLeft ⟨(i : ι) + (j : ι), hij⟩
          ⟨(a : U) * (b : U), SetLike.mul_mem_graded a.2 b.2⟩) =
          C.right (C.liftLeft i a) * C.right (C.liftLeft j b) :=
  (rfl)

/-- Pointwise characterization of `IsMulCompatible`. -/
theorem isMulCompatible_iff {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J} :
    IsMulCompatible C ↔
      ∀ (i j : I) (hij : (i : ι) + (j : ι) ∈ I) (a : 𝒰 i) (b : 𝒰 j),
        C.right (C.liftLeft ⟨(i : ι) + (j : ι), hij⟩
          ⟨(a : U) * (b : U), SetLike.mul_mem_graded a.2 b.2⟩) =
          C.right (C.liftLeft i a) * C.right (C.liftLeft j b) :=
  Iff.rfl

/-- Eliminate `IsMulCompatible` on admissible degrees `i, j : I` with `(i : ι) + (j : ι) ∈ I`. -/
theorem IsMulCompatible.right_liftLeft_mul {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    (hC : IsMulCompatible C) (i j : I) (hij : (i : ι) + (j : ι) ∈ I) (a : 𝒰 i) (b : 𝒰 j) :
    C.right (C.liftLeft ⟨(i : ι) + (j : ι), hij⟩
      ⟨(a : U) * (b : U), SetLike.mul_mem_graded a.2 b.2⟩) =
      C.right (C.liftLeft i a) * C.right (C.liftLeft j b) :=
  hC i j hij a b

/-- If the middle module `B` carries a multiplication such that the admissible left lifts preserve
products and the right leg preserves multiplication, then `C` is multiplicatively compatible. -/
theorem isMulCompatible_of_middle_mul [Mul B] (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hlift : ∀ (i j : I) (hij : (i : ι) + (j : ι) ∈ I) (a : 𝒰 i) (b : 𝒰 j),
      C.liftLeft ⟨(i : ι) + (j : ι), hij⟩
        ⟨(a : U) * (b : U), SetLike.mul_mem_graded a.2 b.2⟩ =
        C.liftLeft i a * C.liftLeft j b)
    (hright : ∀ x y : B, C.right (x * y) = C.right x * C.right y) :
    IsMulCompatible C := by
  intro i j hij a b
  rw [hlift i j hij a b, hright]

/-- A graph correspondence `graph 𝒰 𝒱 e` is multiplicatively compatible if and only if `e`
preserves products of homogeneous elements. -/
theorem isMulCompatible_graph_iff (e : U ≃ₗ[R] V) :
    IsMulCompatible (graph 𝒰 𝒱 e) ↔
      ∀ (i j : ι) (a : 𝒰 i) (b : 𝒰 j), e ((a : U) * (b : U)) = e a * e b := by
  rw [isMulCompatible_iff]
  constructor
  · intro h i j a b
    simpa only [graph_right, graph_liftLeft, LinearEquiv.coe_coe, Submodule.coe_subtype] using
      h ⟨i, Set.mem_univ i⟩ ⟨j, Set.mem_univ j⟩ (Set.mem_univ (i + j)) a b
  · intro h i j _ a b
    simpa only [graph_right, graph_liftLeft, LinearEquiv.coe_coe, Submodule.coe_subtype] using
      h i j a b

/-- If a linear equivalence `e : U ≃ₗ[R] V` preserves multiplication, its graph correspondence is
multiplicatively compatible. -/
theorem isMulCompatible_graph_of_map_mul (e : U ≃ₗ[R] V)
    (he : ∀ x y : U, e (x * y) = e x * e y) :
    IsMulCompatible (graph 𝒰 𝒱 e) :=
  (isMulCompatible_graph_iff (𝒱 := 𝒱) e).mpr fun _ _ a b ↦ he a b

end MulCompatible

section TransferMul

variable {R B U V ι κ : Type*} [Semiring R]
  [AddCommMonoid B] [Module R B]
  [AddCommMonoid U] [Module R U] [Mul U]
  [Semiring V] [Module R V] [Add ι] [AddMonoid κ] [DecidableEq κ]
  {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V}
  [SetLike.GradedMul 𝒰] [GradedRing 𝒱] {I : Set ι} {J : Set κ}

/-- For a multiplicatively compatible graded correspondence into an internally graded semiring,
the homogeneous transfer of an admissible product `a * b` is the finite Cauchy convolution of the
transfers of `a` and `b` over their output supports. -/
theorem IsMulCompatible.transfer_mul {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    (hC : IsMulCompatible C) (i j : I) (hij : (i : ι) + (j : ι) ∈ I) (a : 𝒰 i) (b : 𝒰 j)
    [∀ k (v : 𝒱 k), Decidable (v ≠ 0)] (k : κ) :
    (C.transfer ⟨(i : ι) + (j : ι), hij⟩ k
      ⟨(a : U) * (b : U), SetLike.mul_mem_graded a.2 b.2⟩ : V) =
      ∑ p ∈ (DirectSum.decompose 𝒱 (C.right (C.liftLeft i a))).support ×ˢ
        (DirectSum.decompose 𝒱 (C.right (C.liftLeft j b))).support
        with p.1 + p.2 = k, (C.transfer i p.1 a : V) * (C.transfer j p.2 b : V) :=
  C.transfer_mul i j hij a b (hC.right_liftLeft_mul i j hij a b) k

end TransferMul

/-! ### Unital compatibility, unit degree concentration, and `totalTransfer 1` -/

section OneCompatible

variable {R B U V ι κ : Type*} [Semiring R]
  [AddCommMonoid B] [Module R B]
  [AddCommMonoid U] [Module R U] [One U]
  [AddCommMonoid V] [Module R V] [One V]
  [Zero ι] {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V}
  [SetLike.GradedOne 𝒰] {I : Set ι} {J : Set κ}

/-- A graded correspondence `C` is unitally compatible if degree `0` is left-admissible (`0 ∈ I`)
and the right leg maps the chosen degree-zero left lift of `1` to `1 : V`. -/
def IsOneCompatible (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) : Prop :=
  ∃ h0 : (0 : ι) ∈ I, C.right (C.liftLeft ⟨0, h0⟩ ⟨1, SetLike.one_mem_graded 𝒰⟩) = 1

/-- Definitional unfolding of `IsOneCompatible`. -/
theorem isOneCompatible_def (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) :
    IsOneCompatible C =
      ∃ h0 : (0 : ι) ∈ I, C.right (C.liftLeft ⟨0, h0⟩ ⟨1, SetLike.one_mem_graded 𝒰⟩) = 1 :=
  (rfl)

/-- Existential characterization of `IsOneCompatible`. -/
theorem isOneCompatible_iff {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J} :
    IsOneCompatible C ↔
      ∃ h0 : (0 : ι) ∈ I, C.right (C.liftLeft ⟨0, h0⟩ ⟨1, SetLike.one_mem_graded 𝒰⟩) = 1 :=
  Iff.rfl

/-- If `C` is unitally compatible, then `0` belongs to the left admissible set `I`. -/
theorem IsOneCompatible.zero_mem {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    (hC : IsOneCompatible C) : (0 : ι) ∈ I :=
  hC.1

/-- If `C` is unitally compatible, the right leg maps the degree-zero lift of `1` to `1`. -/
theorem IsOneCompatible.right_liftLeft_one {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    (hC : IsOneCompatible C) (h0 : (0 : ι) ∈ I := hC.zero_mem) :
    C.right (C.liftLeft ⟨0, h0⟩ ⟨1, SetLike.one_mem_graded 𝒰⟩) = 1 :=
  hC.2

/-- If `0 ∈ I` and the middle module `B` has an element `1` preserved by both the degree-zero left
lift and the right leg, then `C` is unitally compatible. -/
theorem isOneCompatible_of_middle_one [One B] (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (h0 : (0 : ι) ∈ I)
    (hlift : C.liftLeft ⟨0, h0⟩ ⟨1, SetLike.one_mem_graded 𝒰⟩ = 1)
    (hright : C.right 1 = 1) :
    IsOneCompatible C :=
  ⟨h0, by rw [hlift, hright]⟩

/-- A graph correspondence `graph 𝒰 𝒱 e` is unitally compatible if and only if `e 1 = 1`. -/
theorem isOneCompatible_graph_iff (e : U ≃ₗ[R] V) :
    IsOneCompatible (graph 𝒰 𝒱 e) ↔ e 1 = 1 := by
  rw [isOneCompatible_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa only [graph_right, graph_liftLeft, LinearEquiv.coe_coe,
    Submodule.coe_subtype] using h,
    fun h ↦ ⟨Set.mem_univ 0, by simpa only [graph_right, graph_liftLeft, LinearEquiv.coe_coe,
      Submodule.coe_subtype] using h⟩⟩

/-- If a linear equivalence `e : U ≃ₗ[R] V` sends `1` to `1`, its graph correspondence is unitally
compatible. -/
theorem isOneCompatible_graph_of_map_one (e : U ≃ₗ[R] V) (he : e 1 = 1) :
    IsOneCompatible (graph 𝒰 𝒱 e) :=
  (isOneCompatible_graph_iff (𝒰 := 𝒰) (𝒱 := 𝒱) e).mpr he

/-- For a unitally compatible correspondence over an internally decomposed left module `U`, the
total transfer sends `1` to `1`. -/
theorem IsOneCompatible.totalTransfer_one [DecidableEq ι] [DirectSum.Decomposition 𝒰]
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J} (hC : IsOneCompatible C) :
    C.totalTransfer 1 = 1 := by
  have h1 : (1 : U) = ((⟨1, SetLike.one_mem_graded 𝒰⟩ : 𝒰 (⟨0, hC.zero_mem⟩ : I)) : U) := rfl
  rw [C.totalTransfer_apply, h1, C.liftLeftTotal_coe, hC.right_liftLeft_one]

/-- Over an internally decomposed left module `U` and a target module `V` with `1 ≠ 0`, if
`C.totalTransfer 1 = 1` then `C` is unitally compatible. -/
theorem isOneCompatible_of_totalTransfer_one [DecidableEq ι] [DirectSum.Decomposition 𝒰]
    [NeZero (1 : V)] {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J} (h : C.totalTransfer 1 = 1) :
    IsOneCompatible C := by
  by_cases h0 : (0 : ι) ∈ I
  · refine ⟨h0, ?_⟩
    have h1 : (1 : U) = ((⟨1, SetLike.one_mem_graded 𝒰⟩ : 𝒰 (⟨0, h0⟩ : I)) : U) := rfl
    rw [C.totalTransfer_apply, h1, C.liftLeftTotal_coe] at h
    exact h
  · exfalso
    rw [C.totalTransfer_apply, C.liftLeftTotal_of_not_mem h0 (SetLike.one_mem_graded 𝒰),
      map_zero] at h
    exact (NeZero.out : (1 : V) ≠ 0) h.symm

/-- Over an internally decomposed left module `U` and a target module `V` with `1 ≠ 0`, the total
transfer preserves `1` if and only if `C` is unitally compatible. -/
theorem totalTransfer_one_eq_one_iff [DecidableEq ι] [DirectSum.Decomposition 𝒰]
    [NeZero (1 : V)] {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J} :
    C.totalTransfer 1 = 1 ↔ IsOneCompatible C :=
  ⟨isOneCompatible_of_totalTransfer_one, IsOneCompatible.totalTransfer_one⟩

end OneCompatible

section OneTransfer

variable {R B U V ι κ : Type*} [Semiring R]
  [AddCommMonoid B] [Module R B]
  [AddCommMonoid U] [Module R U] [One U]
  [Semiring V] [Module R V] [Zero ι]
  {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V}
  [SetLike.GradedOne 𝒰] {I : Set ι} {J : Set κ}

/-- For a unitally compatible correspondence into an internally graded semiring `V`, the
degree-`(0, k)` homogeneous transfer of `1` equals `1` when `k = 0` and vanishes when `k ≠ 0`. -/
theorem transfer_one_apply [AddMonoid κ] [DecidableEq κ] [GradedRing 𝒱]
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    (hC : IsOneCompatible C) (h0 : (0 : ι) ∈ I) (k : κ) :
    (C.transfer ⟨0, h0⟩ k ⟨1, SetLike.one_mem_graded 𝒰⟩ : V) = if k = 0 then 1 else 0 := by
  rw [C.transfer_apply, hC.right_liftLeft_one h0]
  have h1 : (1 : V) ∈ 𝒱 0 := SetLike.one_mem_graded 𝒱
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl]
    exact DirectSum.decompose_of_mem_same 𝒱 h1
  · rw [ite_eq_right hk]
    exact DirectSum.decompose_of_mem_ne 𝒱 h1 (Ne.symm hk)

end OneTransfer

/-! ### Graded scalar-action convolution for module correspondences -/

section SMulConvolution

/-- For internally decomposed scalar and module gradings satisfying `SetLike.GradedSMul 𝒮 𝒱`,
the degree-`k` component of `x • y` is the finite Cauchy convolution of the homogeneous
components of `x` and `y` over their supports. -/
theorem coe_decompose_smul_eq_sum {R S V ν κ : Type*} [Semiring R]
    [Semiring S] [Module R S] [AddCommMonoid V] [Module R V] [Module S V]
    [DecidableEq ν] [DecidableEq κ] [VAdd ν κ]
    (𝒮 : ν → Submodule R S) [DirectSum.Decomposition 𝒮]
    (𝒱 : κ → Submodule R V) [DirectSum.Decomposition 𝒱] [SetLike.GradedSMul 𝒮 𝒱]
    [∀ β (s : 𝒮 β), Decidable (s ≠ 0)] [∀ k (v : 𝒱 k), Decidable (v ≠ 0)]
    (x : S) (y : V) (k : κ) :
    (DirectSum.decompose 𝒱 (x • y) k : V) =
      ∑ p ∈ (DirectSum.decompose 𝒮 x).support ×ˢ (DirectSum.decompose 𝒱 y).support
        with p.1 +ᵥ p.2 = k,
        (DirectSum.decompose 𝒮 x p.1 : S) • (DirectSum.decompose 𝒱 y p.2 : V) := by
  have hterm (p : ν × κ) :
      (DirectSum.decompose 𝒱
        ((DirectSum.decompose 𝒮 x p.1 : S) • (DirectSum.decompose 𝒱 y p.2 : V)) k : V) =
        if p.1 +ᵥ p.2 = k then
          (DirectSum.decompose 𝒮 x p.1 : S) • (DirectSum.decompose 𝒱 y p.2 : V)
        else 0 := by
    have hmem : (DirectSum.decompose 𝒮 x p.1 : S) • (DirectSum.decompose 𝒱 y p.2 : V) ∈
        𝒱 (p.1 +ᵥ p.2) :=
      SetLike.GradedSMul.smul_mem (DirectSum.decompose 𝒮 x p.1).2 (DirectSum.decompose 𝒱 y p.2).2
    by_cases hp : p.1 +ᵥ p.2 = k
    · rw [ite_eq_left hp]
      exact DirectSum.decompose_of_mem_same 𝒱 (hp ▸ hmem)
    · rw [ite_eq_right hp]
      exact DirectSum.decompose_of_mem_ne 𝒱 hmem hp
  have hexpand : x • y =
      ∑ p ∈ (DirectSum.decompose 𝒮 x).support ×ˢ (DirectSum.decompose 𝒱 y).support,
        (DirectSum.decompose 𝒮 x p.1 : S) • (DirectSum.decompose 𝒱 y p.2 : V) := by
    conv_lhs =>
      rw [← DirectSum.sum_support_decompose 𝒮 x, ← DirectSum.sum_support_decompose 𝒱 y]
    rw [Finset.sum_smul]
    simp_rw [Finset.smul_sum]
    rw [← Finset.sum_product']
  rw [hexpand, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
  simp_rw [hterm]
  rw [Finset.sum_filter]

variable {R Balg A S Bmod U V μ ν ι κ : Type*} [Semiring R]
  [AddCommMonoid Balg] [Module R Balg]
  [AddCommMonoid A] [Module R A]
  [Semiring S] [Module R S]
  [AddCommMonoid Bmod] [Module R Bmod]
  [AddCommMonoid U] [Module R U] [SMul A U]
  [AddCommMonoid V] [Module R V] [Module S V]
  [VAdd μ ι] [VAdd ν κ] [DecidableEq ν] [DecidableEq κ]
  {𝒜 : μ → Submodule R A} {𝒮 : ν → Submodule R S}
  {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V}
  [SetLike.GradedSMul 𝒜 𝒰]
  [DirectSum.Decomposition 𝒮] [DirectSum.Decomposition 𝒱] [SetLike.GradedSMul 𝒮 𝒱]
  {IA : Set μ} {JS : Set ν} {IU : Set ι} {JV : Set κ}

/-- **Graded scalar-action Cauchy convolution for module correspondences.** Given a graded
correspondence `Calg` on scalars and a graded correspondence `Cmod` on modules whose right legs
intertwine the chosen admissible lifts of a homogeneous scalar action `r • u`, the degree-`k`
homogeneous transfer of `r • u` is the finite convolution of the scalar transfers of `r` acting on
the module transfers of `u` over their output supports. Applying this theorem to `Calg.symm` and
`Cmod.symm` gives the reverse-crossing formula. -/
theorem transfer_smul
    (Calg : GradedCorrespondence (B := Balg) 𝒜 𝒮 IA JS)
    (Cmod : GradedCorrespondence (B := Bmod) 𝒰 𝒱 IU JV)
    (α : IA) (i : IU) (h : (α : μ) +ᵥ (i : ι) ∈ IU) (r : 𝒜 α) (u : 𝒰 i)
    (hsmul : Cmod.right (Cmod.liftLeft ⟨(α : μ) +ᵥ (i : ι), h⟩
      ⟨(r : A) • (u : U), SetLike.GradedSMul.smul_mem r.2 u.2⟩) =
      Calg.right (Calg.liftLeft α r) • Cmod.right (Cmod.liftLeft i u))
    [∀ β (s : 𝒮 β), Decidable (s ≠ 0)] [∀ k (v : 𝒱 k), Decidable (v ≠ 0)] (k : κ) :
    (Cmod.transfer ⟨(α : μ) +ᵥ (i : ι), h⟩ k
      ⟨(r : A) • (u : U), SetLike.GradedSMul.smul_mem r.2 u.2⟩ : V) =
      ∑ p ∈ (DirectSum.decompose 𝒮 (Calg.right (Calg.liftLeft α r))).support ×ˢ
        (DirectSum.decompose 𝒱 (Cmod.right (Cmod.liftLeft i u))).support
        with p.1 +ᵥ p.2 = k,
        (Calg.transfer α p.1 r : S) • (Cmod.transfer i p.2 u : V) := by
  simp only [transfer_apply, hsmul]
  exact coe_decompose_smul_eq_sum 𝒮 𝒱 _ _ k

end SMulConvolution

/-! ### Exact multiplicativity criterion and bundled ring/algebra homomorphisms -/

private lemma singleton_zero_add_mem {ι : Type*} [AddMonoid ι] :
    ∀ ⦃i j : ι⦄, i ∈ ({0} : Set ι) → j ∈ ({0} : Set ι) → i + j ∈ ({0} : Set ι) := by
  intro i j hi hj
  rw [Set.mem_singleton_iff] at hi hj ⊢
  rw [hi, hj, add_zero]

private lemma singleton_zero_coideal {ι : Type*} [Zero ι] [Add ι]
    (hzero : ∀ ⦃i j : ι⦄, i + j = 0 → i = 0 ∧ j = 0) :
    ∀ ⦃i j : ι⦄, i + j ∈ ({0} : Set ι) → i ∈ ({0} : Set ι) ∧ j ∈ ({0} : Set ι) := by
  intro i j hij
  rw [Set.mem_singleton_iff] at hij
  obtain ⟨rfl, rfl⟩ := hzero hij
  exact ⟨Set.mem_singleton 0, Set.mem_singleton 0⟩

section RingHom

variable {R B U V ι κ : Type*} [Semiring R] [AddMonoid ι] [DecidableEq ι]
  [AddCommMonoid B] [Module R B]
  [Semiring U] [Module R U] [Semiring V] [Module R V]
  {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V}
  [SetLike.GradedMonoid 𝒰] [DirectSum.Decomposition 𝒰] {I : Set ι} {J : Set κ}

private lemma totalTransfer_mul_of_not_mem (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hvanish : ∀ (i j : ι), (i ∉ I ∨ j ∉ I) → ∀ (hij : i + j ∈ I) (a : 𝒰 i) (b : 𝒰 j),
      C.right (C.liftLeft ⟨i + j, hij⟩
        ⟨(a : U) * (b : U), SetLike.mul_mem_graded a.2 b.2⟩) = 0)
    {i j : ι} (hout : i ∉ I ∨ j ∉ I) (a : 𝒰 i) (b : 𝒰 j) :
    C.totalTransfer ((a : U) * (b : U)) = C.totalTransfer (a : U) * C.totalTransfer (b : U) := by
  classical
  have hrhs : C.totalTransfer (a : U) * C.totalTransfer (b : U) = 0 := by
    rcases hout with hi | hj
    · rw [C.totalTransfer_apply (a : U), C.liftLeftTotal_coe_of_not_mem a hi, map_zero, zero_mul]
    · rw [C.totalTransfer_apply (b : U), C.liftLeftTotal_coe_of_not_mem b hj, map_zero, mul_zero]
  rw [hrhs]
  by_cases hij : i + j ∈ I
  · rw [C.totalTransfer_apply, C.liftLeftTotal_of_mem (SetLike.mul_mem_graded a.2 b.2),
      dite_eq_left hij]
    exact hvanish i j hout hij a b
  · rw [C.totalTransfer_apply, C.liftLeftTotal_of_not_mem hij (SetLike.mul_mem_graded a.2 b.2),
      map_zero]

/-- **Exact multiplicativity criterion for total transfers.** Over an internally graded left
semiring `U`, the total transfer `C.totalTransfer : U →ₗ[R] V` preserves multiplication on all
elements if and only if (1) on all admissible homogeneous pairs `a : 𝒰 i`, `b : 𝒰 j` (`i, j : I`),
`C.totalTransfer (a * b)` equals `C.right (C.liftLeft i a) * C.right (C.liftLeft j b)`, and (2)
whenever `i ∉ I` or `j ∉ I` while `i + j ∈ I`, the right leg kills the chosen `i + j` left lift of
`a * b`. -/
theorem map_mul_totalTransfer_iff (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) :
    (∀ x y : U, C.totalTransfer (x * y) = C.totalTransfer x * C.totalTransfer y) ↔
      (∀ (i j : I) (a : 𝒰 i) (b : 𝒰 j),
        C.totalTransfer ((a : U) * (b : U)) =
          C.right (C.liftLeft i a) * C.right (C.liftLeft j b)) ∧
      (∀ (i j : ι), (i ∉ I ∨ j ∉ I) → ∀ (hij : i + j ∈ I) (a : 𝒰 i) (b : 𝒰 j),
        C.right (C.liftLeft ⟨i + j, hij⟩
          ⟨(a : U) * (b : U), SetLike.mul_mem_graded a.2 b.2⟩) = 0) := by
  constructor
  · -- Step 1: Forward implication from global multiplicativity to the homogeneous conditions.
    intro hmul
    refine ⟨fun i j a b ↦ ?_, fun i j hout hij a b ↦ ?_⟩
    · have ha : C.totalTransfer (a : U) = C.right (C.liftLeft i a) := by
        rw [C.totalTransfer_apply, C.liftLeftTotal_coe]
      have hb : C.totalTransfer (b : U) = C.right (C.liftLeft j b) := by
        rw [C.totalTransfer_apply, C.liftLeftTotal_coe]
      rw [hmul, ha, hb]
    · classical
      have hlhs : C.totalTransfer ((a : U) * (b : U)) =
          C.right (C.liftLeft ⟨i + j, hij⟩
            ⟨(a : U) * (b : U), SetLike.mul_mem_graded a.2 b.2⟩) := by
        rw [C.totalTransfer_apply, C.liftLeftTotal_of_mem (SetLike.mul_mem_graded a.2 b.2),
          dite_eq_left hij]
      rw [← hlhs, hmul]
      rcases hout with hi | hj
      · rw [C.totalTransfer_apply (a : U), C.liftLeftTotal_coe_of_not_mem a hi, map_zero, zero_mul]
      · rw [C.totalTransfer_apply (b : U), C.liftLeftTotal_coe_of_not_mem b hj, map_zero, mul_zero]
  · -- Step 2: Converse via homogeneous case splitting and bilinear induction over `𝒰`.
    rintro ⟨hadm, hvanish⟩
    have hhom : ∀ {i j : ι} (a : 𝒰 i) (b : 𝒰 j),
        C.totalTransfer ((a : U) * (b : U)) = C.totalTransfer a * C.totalTransfer b := by
      intro i j a b
      classical
      by_cases hi : i ∈ I
      · by_cases hj : j ∈ I
        · have ha : C.totalTransfer (a : U) = C.right (C.liftLeft ⟨i, hi⟩ a) := by
            rw [C.totalTransfer_apply, C.liftLeftTotal_of_mem a.2, dite_eq_left hi]
          have hb : C.totalTransfer (b : U) = C.right (C.liftLeft ⟨j, hj⟩ b) := by
            rw [C.totalTransfer_apply, C.liftLeftTotal_of_mem b.2, dite_eq_left hj]
          rw [ha, hb]
          exact hadm ⟨i, hi⟩ ⟨j, hj⟩ a b
        · exact totalTransfer_mul_of_not_mem C hvanish (Or.inr hj) a b
      · exact totalTransfer_mul_of_not_mem C hvanish (Or.inl hi) a b
    intro x y
    induction x using DirectSum.Decomposition.inductionOn 𝒰 with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | @homogeneous i a =>
      induction y using DirectSum.Decomposition.inductionOn 𝒰 with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | @homogeneous j b => exact hhom a b
      | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂]

/-- When `C` is multiplicatively compatible and the left admissible set `I` is closed under
addition, `C.totalTransfer` preserves multiplication on all elements if and only if the right leg
vanishes on lifts of homogeneous products whose individual degrees are not both in `I` while their
sum lies in `I`. -/
theorem IsMulCompatible.map_mul_totalTransfer_iff_vanish
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J} (hmul : IsMulCompatible C)
    (hadd : ∀ ⦃i j : ι⦄, i ∈ I → j ∈ I → i + j ∈ I) :
    (∀ x y : U, C.totalTransfer (x * y) = C.totalTransfer x * C.totalTransfer y) ↔
      ∀ (i j : ι), (i ∉ I ∨ j ∉ I) → ∀ (hij : i + j ∈ I) (a : 𝒰 i) (b : 𝒰 j),
        C.right (C.liftLeft ⟨i + j, hij⟩
          ⟨(a : U) * (b : U), SetLike.mul_mem_graded a.2 b.2⟩) = 0 := by
  rw [map_mul_totalTransfer_iff C]
  refine and_iff_right fun i j a b ↦ ?_
  classical
  have hij : (i : ι) + (j : ι) ∈ I := hadd i.2 j.2
  rw [C.totalTransfer_apply, C.liftLeftTotal_of_mem (SetLike.mul_mem_graded a.2 b.2),
    dite_eq_left hij]
  exact hmul.right_liftLeft_mul i j hij a b

/-- In the subsemigroup-coideal regime (`I` closed under `+` and `i + j ∈ I → i ∈ I ∧ j ∈ I`),
multiplicative compatibility implies that `C.totalTransfer` preserves multiplication on all mixed
inputs. -/
theorem totalTransfer_mul_of_coideal (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hmul : IsMulCompatible C)
    (hadd : ∀ ⦃i j : ι⦄, i ∈ I → j ∈ I → i + j ∈ I)
    (hcoideal : ∀ ⦃i j : ι⦄, i + j ∈ I → i ∈ I ∧ j ∈ I) (x y : U) :
    C.totalTransfer (x * y) = C.totalTransfer x * C.totalTransfer y :=
  (hmul.map_mul_totalTransfer_iff_vanish hadd).mpr
    (fun _ _ hout hij _ _ ↦
      let ⟨hi, hj⟩ := hcoideal hij
      hout.elim (fun h ↦ (h hi).elim) (fun h ↦ (h hj).elim)) x y

/-- Bundle `C.totalTransfer` as a ring homomorphism `U →+* V` when `C` is multiplicatively and
unitally compatible and the left admissible set `I` is an additively closed coideal. -/
noncomputable def totalTransferRingHomOfCoideal (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hadd : ∀ ⦃i j : ι⦄, i ∈ I → j ∈ I → i + j ∈ I)
    (hcoideal : ∀ ⦃i j : ι⦄, i + j ∈ I → i ∈ I ∧ j ∈ I) : U →+* V where
  toFun := C.totalTransfer
  map_one' := hone.totalTransfer_one
  map_mul' := totalTransfer_mul_of_coideal C hmul hadd hcoideal
  map_zero' := map_zero C.totalTransfer
  map_add' := map_add C.totalTransfer

/-- Coercing `totalTransferRingHomOfCoideal C` to a function recovers `C.totalTransfer`. -/
@[simp, grind =]
theorem coe_totalTransferRingHomOfCoideal (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hadd : ∀ ⦃i j : ι⦄, i ∈ I → j ∈ I → i + j ∈ I)
    (hcoideal : ∀ ⦃i j : ι⦄, i + j ∈ I → i ∈ I ∧ j ∈ I) :
    ⇑(totalTransferRingHomOfCoideal C hmul hone hadd hcoideal) = C.totalTransfer :=
  (rfl)

/-- Pointwise evaluation of `totalTransferRingHomOfCoideal C`. -/
theorem totalTransferRingHomOfCoideal_apply (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hadd : ∀ ⦃i j : ι⦄, i ∈ I → j ∈ I → i + j ∈ I)
    (hcoideal : ∀ ⦃i j : ι⦄, i + j ∈ I → i ∈ I ∧ j ∈ I) (x : U) :
    totalTransferRingHomOfCoideal C hmul hone hadd hcoideal x = C.totalTransfer x :=
  (rfl)

/-- Bundle `C.totalTransfer` as a ring homomorphism `U →+* V` when all left degrees are admissible
(`I = Set.univ`) and `C` is multiplicatively and unitally compatible. -/
noncomputable def totalTransferRingHomUniv
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 (Set.univ : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) : U →+* V :=
  totalTransferRingHomOfCoideal C hmul hone (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun _ _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩)

/-- Coercing `totalTransferRingHomUniv C` to a function recovers `C.totalTransfer`. -/
@[simp, grind =]
theorem coe_totalTransferRingHomUniv
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 (Set.univ : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) :
    ⇑(totalTransferRingHomUniv C hmul hone) = C.totalTransfer :=
  (rfl)

/-- Pointwise evaluation of `totalTransferRingHomUniv C`. -/
theorem totalTransferRingHomUniv_apply
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 (Set.univ : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) (x : U) :
    totalTransferRingHomUniv C hmul hone x = C.totalTransfer x :=
  (rfl)

/-- Bundle `C.totalTransfer` as a degree-zero augmentation ring homomorphism `U →+* V` at
`I = {0}` over any additive monoid `ι` without nontrivial additive inverses of `0`
(`i + j = 0 → i = 0 ∧ j = 0`). -/
noncomputable def totalTransferAugmentationRingHom
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hzero : ∀ ⦃i j : ι⦄, i + j = 0 → i = 0 ∧ j = 0) : U →+* V :=
  totalTransferRingHomOfCoideal C hmul hone singleton_zero_add_mem (singleton_zero_coideal hzero)

/-- Coercing `totalTransferAugmentationRingHom C` to a function recovers `C.totalTransfer`. -/
@[simp, grind =]
theorem coe_totalTransferAugmentationRingHom
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hzero : ∀ ⦃i j : ι⦄, i + j = 0 → i = 0 ∧ j = 0) :
    ⇑(totalTransferAugmentationRingHom C hmul hone hzero) = C.totalTransfer :=
  (rfl)

/-- Pointwise evaluation of `totalTransferAugmentationRingHom C`. -/
theorem totalTransferAugmentationRingHom_apply
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hzero : ∀ ⦃i j : ι⦄, i + j = 0 → i = 0 ∧ j = 0) (x : U) :
    totalTransferAugmentationRingHom C hmul hone hzero x = C.totalTransfer x :=
  (rfl)

end RingHom

section NatAugmentationRingHom

variable {R B U V κ : Type*} [Semiring R]
  [AddCommMonoid B] [Module R B]
  [Semiring U] [Module R U] [Semiring V] [Module R V]
  {𝒰 : ℕ → Submodule R U} {𝒱 : κ → Submodule R V}
  [SetLike.GradedMonoid 𝒰] [DirectSum.Decomposition 𝒰] {J : Set κ}

/-- For an `ℕ`-graded semiring `U`, any multiplicatively and unitally compatible correspondence at
admissible set `({0} : Set ℕ)` induces a degree-zero augmentation ring homomorphism `U →+* V`. -/
noncomputable def totalTransferNatAugmentationRingHom
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ℕ) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) : U →+* V :=
  totalTransferAugmentationRingHom C hmul hone fun {_ _} h ↦ Nat.add_eq_zero_iff.mp h

/-- Coercing `totalTransferNatAugmentationRingHom C` to a function recovers `C.totalTransfer`. -/
@[simp, grind =]
theorem coe_totalTransferNatAugmentationRingHom
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ℕ) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) :
    ⇑(totalTransferNatAugmentationRingHom C hmul hone) = C.totalTransfer :=
  (rfl)

/-- Pointwise evaluation of `totalTransferNatAugmentationRingHom C`. -/
theorem totalTransferNatAugmentationRingHom_apply
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ℕ) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) (x : U) :
    totalTransferNatAugmentationRingHom C hmul hone x = C.totalTransfer x :=
  (rfl)

end NatAugmentationRingHom

section AlgHom

variable {R B U V ι κ : Type*} [CommSemiring R] [AddMonoid ι] [DecidableEq ι]
  [AddCommMonoid B] [Module R B]
  [Semiring U] [Algebra R U] [Semiring V] [Algebra R V]
  {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V}
  [SetLike.GradedMonoid 𝒰] [DirectSum.Decomposition 𝒰] {I : Set ι} {J : Set κ}

/-- Bundle `C.totalTransfer` as an `R`-algebra homomorphism `U →ₐ[R] V` when `C` is multiplicatively
and unitally compatible and the left admissible set `I` is an additively closed coideal. -/
noncomputable def totalTransferAlgHomOfCoideal (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hadd : ∀ ⦃i j : ι⦄, i ∈ I → j ∈ I → i + j ∈ I)
    (hcoideal : ∀ ⦃i j : ι⦄, i + j ∈ I → i ∈ I ∧ j ∈ I) : U →ₐ[R] V :=
  { totalTransferRingHomOfCoideal C hmul hone hadd hcoideal with
    commutes' := fun r ↦ by
      change C.totalTransfer (algebraMap R U r) = algebraMap R V r
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hone.totalTransfer_one,
        Algebra.algebraMap_eq_smul_one] }

/-- Coercing `totalTransferAlgHomOfCoideal C` to a function recovers `C.totalTransfer`. -/
@[simp, grind =]
theorem coe_totalTransferAlgHomOfCoideal (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hadd : ∀ ⦃i j : ι⦄, i ∈ I → j ∈ I → i + j ∈ I)
    (hcoideal : ∀ ⦃i j : ι⦄, i + j ∈ I → i ∈ I ∧ j ∈ I) :
    ⇑(totalTransferAlgHomOfCoideal C hmul hone hadd hcoideal) = C.totalTransfer :=
  (rfl)

/-- Pointwise evaluation of `totalTransferAlgHomOfCoideal C`. -/
theorem totalTransferAlgHomOfCoideal_apply (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hadd : ∀ ⦃i j : ι⦄, i ∈ I → j ∈ I → i + j ∈ I)
    (hcoideal : ∀ ⦃i j : ι⦄, i + j ∈ I → i ∈ I ∧ j ∈ I) (x : U) :
    totalTransferAlgHomOfCoideal C hmul hone hadd hcoideal x = C.totalTransfer x :=
  (rfl)

/-- Underlying `R`-linear map of `totalTransferAlgHomOfCoideal C`. -/
@[simp]
theorem toLinearMap_totalTransferAlgHomOfCoideal (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hadd : ∀ ⦃i j : ι⦄, i ∈ I → j ∈ I → i + j ∈ I)
    (hcoideal : ∀ ⦃i j : ι⦄, i + j ∈ I → i ∈ I ∧ j ∈ I) :
    (totalTransferAlgHomOfCoideal C hmul hone hadd hcoideal).toLinearMap = C.totalTransfer :=
  (rfl)

/-- Bundle `C.totalTransfer` as an `R`-algebra homomorphism `U →ₐ[R] V` when all left degrees are
admissible (`I = Set.univ`) and `C` is multiplicatively and unitally compatible. -/
noncomputable def totalTransferAlgHomUniv
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 (Set.univ : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) : U →ₐ[R] V :=
  totalTransferAlgHomOfCoideal C hmul hone (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun _ _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩)

/-- Coercing `totalTransferAlgHomUniv C` to a function recovers `C.totalTransfer`. -/
@[simp, grind =]
theorem coe_totalTransferAlgHomUniv
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 (Set.univ : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) :
    ⇑(totalTransferAlgHomUniv C hmul hone) = C.totalTransfer :=
  (rfl)

/-- Pointwise evaluation of `totalTransferAlgHomUniv C`. -/
theorem totalTransferAlgHomUniv_apply
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 (Set.univ : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) (x : U) :
    totalTransferAlgHomUniv C hmul hone x = C.totalTransfer x :=
  (rfl)

/-- Bundle `C.totalTransfer` as a degree-zero augmentation `R`-algebra homomorphism `U →ₐ[R] V` at
`I = {0}` over any additive monoid `ι` satisfying `i + j = 0 → i = 0 ∧ j = 0`. -/
noncomputable def totalTransferAugmentationAlgHom
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hzero : ∀ ⦃i j : ι⦄, i + j = 0 → i = 0 ∧ j = 0) : U →ₐ[R] V :=
  totalTransferAlgHomOfCoideal C hmul hone singleton_zero_add_mem (singleton_zero_coideal hzero)

/-- Coercing `totalTransferAugmentationAlgHom C` to a function recovers `C.totalTransfer`. -/
@[simp, grind =]
theorem coe_totalTransferAugmentationAlgHom
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hzero : ∀ ⦃i j : ι⦄, i + j = 0 → i = 0 ∧ j = 0) :
    ⇑(totalTransferAugmentationAlgHom C hmul hone hzero) = C.totalTransfer :=
  (rfl)

/-- Pointwise evaluation of `totalTransferAugmentationAlgHom C`. -/
theorem totalTransferAugmentationAlgHom_apply
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ι) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C)
    (hzero : ∀ ⦃i j : ι⦄, i + j = 0 → i = 0 ∧ j = 0) (x : U) :
    totalTransferAugmentationAlgHom C hmul hone hzero x = C.totalTransfer x :=
  (rfl)

end AlgHom

section NatAugmentationAlgHom

variable {R B U V κ : Type*} [CommSemiring R]
  [AddCommMonoid B] [Module R B]
  [Semiring U] [Algebra R U] [Semiring V] [Algebra R V]
  {𝒰 : ℕ → Submodule R U} {𝒱 : κ → Submodule R V}
  [SetLike.GradedMonoid 𝒰] [DirectSum.Decomposition 𝒰] {J : Set κ}

/-- For an `ℕ`-graded `R`-algebra `U`, any multiplicatively and unitally compatible correspondence
at admissible set `({0} : Set ℕ)` induces a degree-zero augmentation `R`-algebra homomorphism
`U →ₐ[R] V`. -/
noncomputable def totalTransferNatAugmentationAlgHom
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ℕ) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) : U →ₐ[R] V :=
  totalTransferAugmentationAlgHom C hmul hone fun {_ _} h ↦ Nat.add_eq_zero_iff.mp h

/-- Coercing `totalTransferNatAugmentationAlgHom C` to a function recovers `C.totalTransfer`. -/
@[simp, grind =]
theorem coe_totalTransferNatAugmentationAlgHom
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ℕ) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) :
    ⇑(totalTransferNatAugmentationAlgHom C hmul hone) = C.totalTransfer :=
  (rfl)

/-- Pointwise evaluation of `totalTransferNatAugmentationAlgHom C`. -/
theorem totalTransferNatAugmentationAlgHom_apply
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 ({0} : Set ℕ) J)
    (hmul : IsMulCompatible C) (hone : IsOneCompatible C) (x : U) :
    totalTransferNatAugmentationAlgHom C hmul hone x = C.totalTransfer x :=
  (rfl)

end NatAugmentationAlgHom

/-! ### Laurent group-ring counterexample and `[Nontrivial]` witnesses -/

section Counterexamples

/-- The identity-leg graded correspondence on the integer Laurent group ring
`AddMonoidAlgebra ℤ ℤ` (graded by `AddMonoidAlgebra.grade ℤ`) with admissible degree set
`({0} : Set ℤ)` on both sides. -/
noncomputable def laurentZeroCorr :
    GradedCorrespondence (B := AddMonoidAlgebra ℤ ℤ)
      (AddMonoidAlgebra.grade ℤ : ℤ → Submodule ℤ (AddMonoidAlgebra ℤ ℤ))
      (AddMonoidAlgebra.grade ℤ : ℤ → Submodule ℤ (AddMonoidAlgebra ℤ ℤ))
      ({0} : Set ℤ) ({0} : Set ℤ) where
  left := LinearMap.id
  right := LinearMap.id
  liftLeft i := (AddMonoidAlgebra.grade ℤ (i : ℤ)).subtype
  liftRight j := (AddMonoidAlgebra.grade ℤ (j : ℤ)).subtype
  left_liftLeft _ := LinearMap.id_comp _
  right_liftRight _ := LinearMap.id_comp _

/-- The left leg of `laurentZeroCorr` is the identity linear map. -/
@[simp]
theorem laurentZeroCorr_left : laurentZeroCorr.left = LinearMap.id :=
  (rfl)

/-- The right leg of `laurentZeroCorr` is the identity linear map. -/
@[simp]
theorem laurentZeroCorr_right : laurentZeroCorr.right = LinearMap.id :=
  (rfl)

/-- The admissible left lift of `laurentZeroCorr` at degree `i` is the subtype inclusion. -/
@[simp]
theorem laurentZeroCorr_liftLeft (i : ({0} : Set ℤ)) :
    laurentZeroCorr.liftLeft i = (AddMonoidAlgebra.grade ℤ (i : ℤ)).subtype :=
  (rfl)

/-- The admissible right lift of `laurentZeroCorr` at degree `j` is the subtype inclusion. -/
@[simp]
theorem laurentZeroCorr_liftRight (j : ({0} : Set ℤ)) :
    laurentZeroCorr.liftRight j = (AddMonoidAlgebra.grade ℤ (j : ℤ)).subtype :=
  (rfl)

/-- The degree-zero correspondence `laurentZeroCorr` on `AddMonoidAlgebra ℤ ℤ` is multiplicatively
compatible. -/
theorem isMulCompatible_laurentZeroCorr : IsMulCompatible laurentZeroCorr := by
  intro i j hij a b
  simp only [laurentZeroCorr_right, laurentZeroCorr_liftLeft, LinearMap.id_apply,
    Submodule.coe_subtype]

/-- The degree-zero correspondence `laurentZeroCorr` on `AddMonoidAlgebra ℤ ℤ` is unitally
compatible. -/
theorem isOneCompatible_laurentZeroCorr : IsOneCompatible laurentZeroCorr :=
  ⟨Set.mem_singleton 0, rfl⟩

/-- On any nonzero degree `n ≠ 0`, `laurentZeroCorr.totalTransfer` annihilates the monomial
`AddMonoidAlgebra.single n r`. -/
theorem laurentZeroCorr_totalTransfer_single_of_ne_zero {n : ℤ} (hn : n ≠ 0) (r : ℤ) :
    laurentZeroCorr.totalTransfer (AddMonoidAlgebra.single n r) = 0 := by
  have hnot : n ∉ ({0} : Set ℤ) := by simpa only [Set.mem_singleton_iff] using hn
  rw [laurentZeroCorr.totalTransfer_apply,
    laurentZeroCorr.liftLeftTotal_of_not_mem hnot (AddMonoidAlgebra.single_mem_grade n r),
    map_zero]

/-- On `AddMonoidAlgebra ℤ ℤ`, `laurentZeroCorr.totalTransfer` maps `t * t⁻¹`
(`single 1 1 * single (-1) 1`) to `1`. -/
theorem laurentZeroCorr_totalTransfer_single_mul_neg :
    laurentZeroCorr.totalTransfer
      (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) *
        AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ)) = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def]
  exact isOneCompatible_laurentZeroCorr.totalTransfer_one

/-- On `AddMonoidAlgebra ℤ ℤ`, the product of `laurentZeroCorr.totalTransfer` on `t` and `t⁻¹`
vanishes. -/
theorem laurentZeroCorr_totalTransfer_single_one_mul_neg_one :
    laurentZeroCorr.totalTransfer (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) *
      laurentZeroCorr.totalTransfer (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ)) = 0 := by
  rw [laurentZeroCorr_totalTransfer_single_of_ne_zero one_ne_zero, zero_mul]

/-- Despite multiplicative compatibility, unital compatibility, and additive closure of `{0}`,
`laurentZeroCorr.totalTransfer` does not preserve multiplication on `AddMonoidAlgebra ℤ ℤ`. -/
theorem not_map_mul_totalTransfer_laurentZeroCorr :
    ¬ ∀ x y : AddMonoidAlgebra ℤ ℤ,
      laurentZeroCorr.totalTransfer (x * y) =
        laurentZeroCorr.totalTransfer x * laurentZeroCorr.totalTransfer y := by
  intro h
  have h10 := h (AddMonoidAlgebra.single 1 1) (AddMonoidAlgebra.single (-1) 1)
  rw [laurentZeroCorr_totalTransfer_single_mul_neg,
    laurentZeroCorr_totalTransfer_single_one_mul_neg_one] at h10
  exact one_ne_zero h10

/-- **Sharpness of the coideal condition on `AddMonoidAlgebra ℤ ℤ`.** The admissible degree set
`({0} : Set ℤ)` contains `0` and is closed under addition, and `laurentZeroCorr` is both
multiplicatively and unitally compatible, yet `laurentZeroCorr.totalTransfer` fails to preserve
multiplication because `1 + (-1) = 0 ∈ {0}` with `1, -1 ∉ {0}`. -/
theorem laurentZeroCorr_counterexample :
    (0 : ℤ) ∈ ({0} : Set ℤ) ∧
    (∀ ⦃i j : ℤ⦄, i ∈ ({0} : Set ℤ) → j ∈ ({0} : Set ℤ) → i + j ∈ ({0} : Set ℤ)) ∧
    IsMulCompatible laurentZeroCorr ∧
    IsOneCompatible laurentZeroCorr ∧
    laurentZeroCorr.totalTransfer
      (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) *
        AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ)) = 1 ∧
    laurentZeroCorr.totalTransfer (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) *
      laurentZeroCorr.totalTransfer (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ)) = 0 ∧
    ¬ ∀ x y : AddMonoidAlgebra ℤ ℤ,
      laurentZeroCorr.totalTransfer (x * y) =
        laurentZeroCorr.totalTransfer x * laurentZeroCorr.totalTransfer y :=
  ⟨Set.mem_singleton 0, singleton_zero_add_mem, isMulCompatible_laurentZeroCorr,
    isOneCompatible_laurentZeroCorr, laurentZeroCorr_totalTransfer_single_mul_neg,
    laurentZeroCorr_totalTransfer_single_one_mul_neg_one,
    not_map_mul_totalTransfer_laurentZeroCorr⟩

/-- On the nontrivial carrier `ℚ`, the doubling graph correspondence `Examples.doubleGraph` is not
multiplicatively compatible (`2 * (1 * 1) ≠ (2 * 1) * (2 * 1)`). -/
theorem not_isMulCompatible_doubleGraph : ¬ IsMulCompatible Examples.doubleGraph := by
  intro h
  have h1 := h.right_liftLeft_mul ⟨0, Set.mem_univ 0⟩ ⟨0, Set.mem_univ 0⟩ (Set.mem_univ (0 + 0))
    Examples.unitInput Examples.unitInput
  rw [Examples.doubleGraph_def, graph_right, graph_liftLeft, graph_liftLeft] at h1
  simp only [LinearEquiv.coe_coe, Submodule.coe_subtype, Examples.coe_unitInput,
    Examples.double_apply, mul_one] at h1
  exact absurd (by exact_mod_cast h1 : (2 : ℕ) = 2 * 2) (by decide)

/-- On the nontrivial carrier `ℚ`, the doubling graph correspondence `Examples.doubleGraph` is not
unitally compatible (`2 * 1 ≠ 1`). -/
theorem not_isOneCompatible_doubleGraph : ¬ IsOneCompatible Examples.doubleGraph := by
  intro h
  have h1 := h.right_liftLeft_one (Set.mem_univ 0)
  rw [Examples.doubleGraph_def, graph_right, graph_liftLeft] at h1
  simp only [LinearEquiv.coe_coe, Submodule.coe_subtype, Examples.double_apply, mul_one] at h1
  exact absurd (by exact_mod_cast h1 : (2 : ℕ) = 1) (by decide)

/-- Non-vacuity and non-tautology witness for `IsMulCompatible` on the nontrivial carrier `ℚ`. -/
theorem exists_isMulCompatible_and_not_isMulCompatible :
    (∃ C : GradedCorrespondence (B := ℚ) (trivialGrading ℚ ℚ) (trivialGrading ℚ ℚ)
        Set.univ Set.univ, IsMulCompatible C) ∧
    (∃ C : GradedCorrespondence (B := ℚ) (trivialGrading ℚ ℚ) (trivialGrading ℚ ℚ)
        Set.univ Set.univ, ¬ IsMulCompatible C) :=
  ⟨⟨graph (trivialGrading ℚ ℚ) (trivialGrading ℚ ℚ) (LinearEquiv.refl ℚ ℚ),
    isMulCompatible_graph_of_map_mul _ fun _ _ ↦ rfl⟩,
   ⟨Examples.doubleGraph, not_isMulCompatible_doubleGraph⟩⟩

/-- Non-vacuity and non-tautology witness for `IsOneCompatible` on the nontrivial carrier `ℚ`. -/
theorem exists_isOneCompatible_and_not_isOneCompatible :
    (∃ C : GradedCorrespondence (B := ℚ) (trivialGrading ℚ ℚ) (trivialGrading ℚ ℚ)
        Set.univ Set.univ, IsOneCompatible C) ∧
    (∃ C : GradedCorrespondence (B := ℚ) (trivialGrading ℚ ℚ) (trivialGrading ℚ ℚ)
        Set.univ Set.univ, ¬ IsOneCompatible C) :=
  ⟨⟨graph (trivialGrading ℚ ℚ) (trivialGrading ℚ ℚ) (LinearEquiv.refl ℚ ℚ),
    isOneCompatible_graph_of_map_one _ rfl⟩,
   ⟨Examples.doubleGraph, not_isOneCompatible_doubleGraph⟩⟩

end Counterexamples

end PaperLib.GradedCorrespondence
