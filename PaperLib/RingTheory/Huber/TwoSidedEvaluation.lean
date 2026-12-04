/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Huber.TwoSidedSeries.ExactRow
public import PaperLib.RingTheory.Huber.TwoSidedSeries.Topology
public import TauCeti.RingTheory.Huber.AdicHom.Basic
public import TauCeti.RingTheory.Huber.WeightedEval.Hom
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Laurent.Basic

import TauCeti.RingTheory.Huber.Normed
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.RingTheory.Huber.WeightedEval.Quotient
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Adic

/-!
# Two-Sided Restricted Laurent Series: Quotient Presentation and Universal Evaluation Property

Building on `PaperLib.RingTheory.Huber.TwoSidedSeries`, this module establishes the topological
`A`-algebra isomorphism `A⟨X₀, X₁⟩ ⧸ (1 - X₀ X₁) ≃ₐ[A] A⟨X, X⁻¹⟩` for a complete Hausdorff
nonarchimedean commutative ring `A`, deduces that `A⟨X, X⁻¹⟩` inherits Huber, adic, and Tate
structures whenever `A` possesses them, and proves the universal evaluation property for continuous
ring homomorphisms `A⟨X, X⁻¹⟩ →+* B` and `A`-algebra homomorphisms `A⟨X, X⁻¹⟩ →ₐ[A] B` at units
`u ∈ Bˣ` with both `u` and `u⁻¹` power-bounded.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.RingTheory.Huber.twoSidedFromBivariate`: canonical continuous `A`-algebra homomorphism
  `A⟨X₀, X₁⟩ →ₐ[A] A⟨X, X⁻¹⟩` sending `X₀ ↦ X` and `X₁ ↦ X⁻¹`.
* `PaperLib.RingTheory.Huber.laurentQuotientToTwoSidedAlgEquiv`,
  `PaperLib.RingTheory.Huber.laurentQuotientToTwoSidedHomeomorph`: topological `A`-algebra
  isomorphism and bundled homeomorphism `A⟨X₀, X₁⟩ ⧸ (1 - X₀ X₁) ≃ₐ[A] A⟨X, X⁻¹⟩`.
* `PaperLib.RingTheory.Huber.twoSidedEvalHom`,
  `PaperLib.RingTheory.Huber.twoSidedEvalAlgHom`: universal evaluation ring and `A`-algebra
  homomorphisms `A⟨X, X⁻¹⟩ → B` sending `f` to `∑' n : ℤ, φ (f n) * uⁿ`.

## Main results

* `PaperLib.RingTheory.Huber.isWeightBounded_twoSidedPair`,
  `PaperLib.RingTheory.Huber.existsUnique_continuous_ringHom_twoSidedFromBivariate`,
  `PaperLib.RingTheory.Huber.existsUnique_continuous_algHom_twoSidedFromBivariate`,
  `PaperLib.RingTheory.Huber.continuous_twoSidedIncludeNonneg`,
  `PaperLib.RingTheory.Huber.continuous_twoSidedIncludeNonpos`,
  `PaperLib.RingTheory.Huber.twoSidedFromBivariate_weightedRename_castSuccEmb`,
  `PaperLib.RingTheory.Huber.twoSidedFromBivariate_weightedRename_succEmb`,
  `PaperLib.RingTheory.Huber.laurentIdeal_le_ker_twoSidedFromBivariate`: construction, uniqueness,
  and one-sided compatibility of the bivariate evaluation map `Ψ`.
* `PaperLib.RingTheory.Huber.twoSidedFromBivariate_surjective`,
  `PaperLib.RingTheory.Huber.image_twoSidedFromBivariate_weightedNhd`,
  `PaperLib.RingTheory.Huber.isOpenMap_twoSidedFromBivariate`,
  `PaperLib.RingTheory.Huber.isOpenQuotientMap_twoSidedFromBivariate`,
  `PaperLib.RingTheory.Huber.ker_twoSidedFromBivariate`,
  `PaperLib.RingTheory.Huber.isHomeomorph_laurentQuotientToTwoSidedAlgEquiv`: open quotient
  presentation `A⟨X₀, X₁⟩ ⧸ (1 - X₀ X₁) ≃ₐ[A] A⟨X, X⁻¹⟩` and its homeomorphism property.
* `PaperLib.RingTheory.Huber.isHuberRing_twoSidedRestrictedSubmodule`,
  `PaperLib.RingTheory.Huber.isAdicHom_algebraMap_twoSidedRestrictedSubmodule`,
  `PaperLib.RingTheory.Huber.isTateRing_twoSidedRestrictedSubmodule`: inheritance of Huber, adic,
  and Tate structures by `A⟨X, X⁻¹⟩`.
* `PaperLib.RingTheory.Huber.isBounded_range_zpow_of_isPowerBounded`,
  `PaperLib.RingTheory.Huber.zeroAtFilter_cofinite_twoSidedEvalTerm`,
  `PaperLib.RingTheory.Huber.summable_twoSidedEvalTerm`,
  `PaperLib.RingTheory.Huber.hasSum_twoSidedEvalHom`,
  `PaperLib.RingTheory.Huber.continuous_twoSidedEvalHom`,
  `PaperLib.RingTheory.Huber.existsUnique_continuous_ringHom_twoSidedRestrictedSubmodule`,
  `PaperLib.RingTheory.Huber.continuous_twoSidedEvalAlgHom`,
  `PaperLib.RingTheory.Huber.existsUnique_continuous_algHom_twoSidedRestrictedSubmodule`: universal
  evaluation property of `A⟨X, X⁻¹⟩` at units `u ∈ Bˣ` with `u` and `u⁻¹` power-bounded.

## References

* [S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis: A Systematic Approach to
  Rigid Analytic Geometry*][bosch-guntzer-remmert] (1984), Grundlehren der mathematischen
  Wissenschaften 261, Springer-Verlag, Berlin, Ch. 6, ISBN 3-540-12546-9.
* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Mathematische
  Zeitschrift **217** (1994), §2.
* [P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*][MR4446467] (2020),
  Annals of Mathematics Studies 207, Princeton University Press, Princeton, NJ, Lecture II,
  ISBN 978-0-691-20209-9, MR4446467.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (2019), arXiv:1910.05934.

## Tags

Huber ring, Tate ring, adic homomorphism, restricted Laurent series, quotient presentation,
universal evaluation property
-/

public section

open Filter Pointwise Topology
open TauCeti.Huber
open scoped TwoSidedSeries

namespace PaperLib.RingTheory.Huber

/-! ### Topological quotient presentation `A⟨X₀, X₁⟩ ⧸ (1 - X₀ X₁) ≃ₐ[A] A⟨X, X⁻¹⟩` -/

section QuotientPresentation

section NonarchimedeanPresentation

variable (A : Type*) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T0Space A]

/-- The pair `![X, X⁻¹]` in `A⟨X, X⁻¹⟩` is bounded for the unit weight family. -/
theorem isWeightBounded_twoSidedPair :
    IsWeightBounded (algebraMap A (twoSidedRestrictedSubmodule A A))
      (fun _ : Fin 2 ↦ ({1} : Set A)) ![twoSidedX A, twoSidedXInv A] := by
  rw [isWeightBounded_one_weight_iff_forall_isPowerBounded]
  intro i
  fin_cases i
  · exact isPowerBounded_twoSidedX
  · exact isPowerBounded_twoSidedXInv

/-- The canonical evaluation `A`-algebra homomorphism `Ψ : A⟨X₀, X₁⟩ →ₐ[A] A⟨X, X⁻¹⟩` sending
`X₀ ↦ X` and `X₁ ↦ X⁻¹`. -/
noncomputable def twoSidedFromBivariate :
    weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight →ₐ[A]
      twoSidedRestrictedSubmodule A A where
  __ := weightedEvalHom isWeightFamily_one_weight
    continuous_algebraMap_twoSidedRestrictedSubmodule.continuousAt
    (isWeightBounded_twoSidedPair A)
  commutes' a := by
    rw [algebraMap_weightedRestrictedSubring]
    exact weightedEvalHom_weightedC isWeightFamily_one_weight
      continuous_algebraMap_twoSidedRestrictedSubmodule.continuousAt
      (isWeightBounded_twoSidedPair A) a

/-- Unfolding equation for `(twoSidedFromBivariate A).toRingHom`. -/
theorem twoSidedFromBivariate_toRingHom_def :
    (twoSidedFromBivariate A).toRingHom =
      weightedEvalHom isWeightFamily_one_weight
        continuous_algebraMap_twoSidedRestrictedSubmodule.continuousAt
        (isWeightBounded_twoSidedPair A) := (rfl)

variable {A}

/-- `Ψ` is continuous for the restricted-series and uniform-convergence topologies. -/
@[fun_prop]
theorem continuous_twoSidedFromBivariate : Continuous (twoSidedFromBivariate A) :=
  continuous_weightedEvalHom isWeightFamily_one_weight
    continuous_algebraMap_twoSidedRestrictedSubmodule.continuousAt
    (isWeightBounded_twoSidedPair A)

/-- `Ψ` sends the constant series `weightedC a` to `algebraMap A _ a`. -/
@[simp]
theorem twoSidedFromBivariate_weightedC (a : A) :
    twoSidedFromBivariate A (weightedC _ isWeightFamily_one_weight a) =
      algebraMap A (twoSidedRestrictedSubmodule A A) a :=
  weightedEvalHom_weightedC isWeightFamily_one_weight
    continuous_algebraMap_twoSidedRestrictedSubmodule.continuousAt
    (isWeightBounded_twoSidedPair A) a

/-- `Ψ` sends the first indeterminate `X₀` (`weightedX 0`) to `X`. -/
@[simp]
theorem twoSidedFromBivariate_weightedX_zero :
    twoSidedFromBivariate A (weightedX _ isWeightFamily_one_weight 0) = twoSidedX A :=
  weightedEvalHom_weightedX isWeightFamily_one_weight
    continuous_algebraMap_twoSidedRestrictedSubmodule.continuousAt
    (isWeightBounded_twoSidedPair A) 0

/-- `Ψ` sends the second indeterminate `X₁` (`weightedX 1`) to `X⁻¹`. -/
@[simp]
theorem twoSidedFromBivariate_weightedX_one :
    twoSidedFromBivariate A (weightedX _ isWeightFamily_one_weight 1) = twoSidedXInv A :=
  weightedEvalHom_weightedX isWeightFamily_one_weight
    continuous_algebraMap_twoSidedRestrictedSubmodule.continuousAt
    (isWeightBounded_twoSidedPair A) 1

/-- Unique characterization of `Ψ : A⟨X₀, X₁⟩ →+* A⟨X, X⁻¹⟩` among continuous ring homomorphisms. -/
theorem existsUnique_continuous_ringHom_twoSidedFromBivariate :
    ∃! Ψ : weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A))
        isWeightFamily_one_weight →+* twoSidedRestrictedSubmodule A A,
      Continuous Ψ ∧
        (∀ a : A, Ψ (weightedC _ isWeightFamily_one_weight a) =
          algebraMap A (twoSidedRestrictedSubmodule A A) a) ∧
        Ψ (weightedX _ isWeightFamily_one_weight 0) = twoSidedX A ∧
        Ψ (weightedX _ isWeightFamily_one_weight 1) = twoSidedXInv A := by
  refine ⟨(twoSidedFromBivariate A).toRingHom,
    ⟨continuous_twoSidedFromBivariate, twoSidedFromBivariate_weightedC,
      twoSidedFromBivariate_weightedX_zero, twoSidedFromBivariate_weightedX_one⟩, ?_⟩
  rintro Ψ ⟨hΨ, hC, hX0, hX1⟩
  refine weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight hΨ
    continuous_twoSidedFromBivariate
    (fun a ↦ (hC a).trans (twoSidedFromBivariate_weightedC a).symm) fun i ↦ ?_
  fin_cases i
  · exact hX0.trans twoSidedFromBivariate_weightedX_zero.symm
  · exact hX1.trans twoSidedFromBivariate_weightedX_one.symm

/-- Unique characterization of `Ψ : A⟨X₀, X₁⟩ →ₐ[A] A⟨X, X⁻¹⟩` among continuous `A`-algebra
homomorphisms. -/
theorem existsUnique_continuous_algHom_twoSidedFromBivariate :
    ∃! Ψ : weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A))
        isWeightFamily_one_weight →ₐ[A] twoSidedRestrictedSubmodule A A,
      Continuous Ψ ∧
        Ψ (weightedX _ isWeightFamily_one_weight 0) = twoSidedX A ∧
        Ψ (weightedX _ isWeightFamily_one_weight 1) = twoSidedXInv A := by
  refine ⟨twoSidedFromBivariate A,
    ⟨continuous_twoSidedFromBivariate, twoSidedFromBivariate_weightedX_zero,
      twoSidedFromBivariate_weightedX_one⟩, ?_⟩
  rintro Ψ ⟨hΨ, hX0, hX1⟩
  have hring : Ψ.toRingHom = (twoSidedFromBivariate A).toRingHom := by
    refine weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight hΨ
      continuous_twoSidedFromBivariate (fun a ↦ ?_) fun i ↦ ?_
    · change Ψ (weightedC _ isWeightFamily_one_weight a) =
        twoSidedFromBivariate A (weightedC _ isWeightFamily_one_weight a)
      rw [← algebraMap_weightedRestrictedSubring, Ψ.commutes,
        algebraMap_weightedRestrictedSubring, twoSidedFromBivariate_weightedC]
    · fin_cases i
      · exact hX0.trans twoSidedFromBivariate_weightedX_zero.symm
      · exact hX1.trans twoSidedFromBivariate_weightedX_one.symm
  exact AlgHom.ext fun x ↦ RingHom.congr_fun hring x

/-- The one-sided inclusion `j_+` is continuous. -/
@[fun_prop]
theorem continuous_twoSidedIncludeNonneg : Continuous (twoSidedIncludeNonneg A) := by
  refine continuous_of_continuousAt_zero (twoSidedIncludeNonneg A).toRingHom ?_
  rw [ContinuousAt, map_zero,
    (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).tendsto_iff
      hasBasis_nhds_zero_twoSidedTopology]
  refine fun W _ ↦ ⟨W, trivial, fun g hg ↦ mem_twoSidedNhd.mpr fun n ↦ ?_⟩
  change (twoSidedIncludeNonneg A g : ℤ → A) n ∈ W.toAddSubgroup
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    rw [twoSidedIncludeNonneg_apply, coe_twoSidedIncludeNonnegLinearMap_natCast]
    simpa only [weightMul_one_weight] using mem_weightedNhd.mp hg (Finsupp.single 0 k)
  · rw [twoSidedIncludeNonneg_apply, coe_twoSidedIncludeNonnegLinearMap_of_lt_zero _ (not_le.mp hn)]
    exact W.zero_mem

/-- The nonpositive inclusion `j_-` is continuous. -/
@[fun_prop]
theorem continuous_twoSidedIncludeNonpos : Continuous (twoSidedIncludeNonpos A) := by
  have heq : (twoSidedIncludeNonpos A : _ → twoSidedRestrictedSubmodule A A) =
      ⇑(twoSidedInvolutionAlgEquiv A) ∘ ⇑(twoSidedIncludeNonneg A) :=
    funext twoSidedIncludeNonpos_apply
  rw [heq]
  exact continuous_twoSidedInvolutionAlgEquiv.comp continuous_twoSidedIncludeNonneg

/-- Restricting `Ψ` along `ζ ↦ X₀` recovers `j_+`. -/
@[simp]
theorem twoSidedFromBivariate_weightedRename_castSuccEmb
    (g : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    twoSidedFromBivariate A
        (weightedRename Fin.castSuccEmb isWeightFamily_one_weight isWeightFamily_one_weight
          (fun _ ↦ subset_rfl) g) =
      twoSidedIncludeNonneg A g := by
  have h : (twoSidedFromBivariate A).toRingHom.comp
      (weightedRename Fin.castSuccEmb isWeightFamily_one_weight isWeightFamily_one_weight
        (fun _ ↦ subset_rfl)) = (twoSidedIncludeNonneg A).toRingHom := by
    refine weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight
      (continuous_twoSidedFromBivariate.comp (continuous_weightedRename ..))
      continuous_twoSidedIncludeNonneg (fun a ↦ ?_) (fun i ↦ ?_)
    · change twoSidedFromBivariate A
        (weightedRename Fin.castSuccEmb isWeightFamily_one_weight isWeightFamily_one_weight
          (fun _ ↦ subset_rfl) (weightedC _ isWeightFamily_one_weight a)) =
        twoSidedIncludeNonneg A (weightedC _ isWeightFamily_one_weight a)
      rw [weightedRename_weightedC, twoSidedFromBivariate_weightedC,
        ← algebraMap_weightedRestrictedSubring, AlgHom.commutes]
    · fin_cases i
      change twoSidedFromBivariate A
        (weightedRename Fin.castSuccEmb isWeightFamily_one_weight isWeightFamily_one_weight
          (fun _ ↦ subset_rfl) (weightedX _ isWeightFamily_one_weight 0)) =
        twoSidedIncludeNonneg A (weightedX _ isWeightFamily_one_weight 0)
      have h0 : Fin.castSuccEmb (0 : Fin 1) = 0 := rfl
      rw [weightedRename_weightedX, h0, twoSidedFromBivariate_weightedX_zero,
        twoSidedIncludeNonneg_weightedX]
  exact congrArg (fun φ : _ →+* _ ↦ φ g) h

/-- Restricting `Ψ` along `η ↦ X₁` recovers `j_-`. -/
@[simp]
theorem twoSidedFromBivariate_weightedRename_succEmb
    (h : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    twoSidedFromBivariate A
        (weightedRename (Fin.succEmb 1) isWeightFamily_one_weight isWeightFamily_one_weight
          (fun _ ↦ subset_rfl) h) =
      twoSidedIncludeNonpos A h := by
  have heq : (twoSidedFromBivariate A).toRingHom.comp
      (weightedRename (Fin.succEmb 1) isWeightFamily_one_weight isWeightFamily_one_weight
        (fun _ ↦ subset_rfl)) = (twoSidedIncludeNonpos A).toRingHom := by
    refine weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight
      (continuous_twoSidedFromBivariate.comp (continuous_weightedRename ..))
      continuous_twoSidedIncludeNonpos (fun a ↦ ?_) (fun i ↦ ?_)
    · change twoSidedFromBivariate A
        (weightedRename (Fin.succEmb 1) isWeightFamily_one_weight isWeightFamily_one_weight
          (fun _ ↦ subset_rfl) (weightedC _ isWeightFamily_one_weight a)) =
        twoSidedIncludeNonpos A (weightedC _ isWeightFamily_one_weight a)
      rw [weightedRename_weightedC, twoSidedFromBivariate_weightedC,
        ← algebraMap_weightedRestrictedSubring, AlgHom.commutes]
    · fin_cases i
      change twoSidedFromBivariate A
        (weightedRename (Fin.succEmb 1) isWeightFamily_one_weight isWeightFamily_one_weight
          (fun _ ↦ subset_rfl) (weightedX _ isWeightFamily_one_weight 0)) =
        twoSidedIncludeNonpos A (weightedX _ isWeightFamily_one_weight 0)
      have h1 : (Fin.succEmb 1) 0 = 1 := rfl
      rw [weightedRename_weightedX, h1, twoSidedFromBivariate_weightedX_one,
        twoSidedIncludeNonpos_weightedX]
  exact congrArg (fun φ : _ →+* _ ↦ φ h) heq

/-- The Laurent ideal `(1 - X₀ X₁)` lies in the kernel of `Ψ`. -/
theorem laurentIdeal_le_ker_twoSidedFromBivariate :
    laurentIdeal A ≤ RingHom.ker (twoSidedFromBivariate A) := by
  intro u hu
  obtain ⟨w, rfl⟩ := mem_laurentIdeal A |>.mp hu
  change twoSidedFromBivariate A
    ((1 - weightedX _ isWeightFamily_one_weight 0 *
      weightedX _ isWeightFamily_one_weight 1) * w) = 0
  rw [map_mul, map_sub, map_one, map_mul, twoSidedFromBivariate_weightedX_zero,
    twoSidedFromBivariate_weightedX_one, twoSidedX_mul_twoSidedXInv, sub_self, zero_mul]

private noncomputable def twoSidedBivariateLiftFun (f : twoSidedRestrictedSubmodule A A) :
    weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight :=
  weightedRename Fin.castSuccEmb isWeightFamily_one_weight isWeightFamily_one_weight
      (fun _ ↦ subset_rfl) (twoSidedPosPart f) +
    weightedX _ isWeightFamily_one_weight 1 *
      weightedRename (Fin.succEmb 1) isWeightFamily_one_weight isWeightFamily_one_weight
        (fun _ ↦ subset_rfl) (twoSidedNegShiftPart f)

private theorem twoSidedFromBivariate_twoSidedBivariateLiftFun
    (f : twoSidedRestrictedSubmodule A A) :
    twoSidedFromBivariate A (twoSidedBivariateLiftFun f) = f := by
  simp only [twoSidedBivariateLiftFun, map_add, map_mul,
    twoSidedFromBivariate_weightedRename_castSuccEmb, twoSidedFromBivariate_weightedX_one,
    twoSidedFromBivariate_weightedRename_succEmb]
  ext n
  rw [Submodule.coe_add, Pi.add_apply, mul_comm (twoSidedXInv A), twoSidedXInv_def,
    coe_mul_twoSidedMonomial_one, sub_neg_eq_add, twoSidedIncludeNonpos_apply,
    coe_twoSidedInvolutionAlgEquiv_apply, twoSidedIncludeNonneg_apply,
    twoSidedIncludeNonneg_apply]
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, coe_twoSidedIncludeNonnegLinearMap_natCast,
      coe_twoSidedIncludeNonnegLinearMap_of_lt_zero _ (by omega : -((k : ℤ) + 1) < 0), add_zero,
      coeff_twoSidedPosPart]
    simp
  | negSucc k =>
    have hlt : Int.negSucc k < 0 := Int.negSucc_lt_zero k
    have hneg : -(Int.negSucc k + 1) = (k : ℤ) := by omega
    rw [coe_twoSidedIncludeNonnegLinearMap_of_lt_zero _ hlt, hneg,
      coe_twoSidedIncludeNonnegLinearMap_natCast, zero_add, coeff_twoSidedNegShiftPart]
    simp [Int.negSucc_eq]

private theorem twoSidedBivariateLiftFun_mem_weightedNhd {W : AddSubgroup A}
    {f : twoSidedRestrictedSubmodule A A} (hf : f ∈ twoSidedNhd W) :
    twoSidedBivariateLiftFun f ∈ weightedNhd _ isWeightFamily_one_weight W := by
  classical
  have hp : weightedRename Fin.castSuccEmb isWeightFamily_one_weight isWeightFamily_one_weight
      (fun _ ↦ subset_rfl) (twoSidedPosPart f) ∈ weightedNhd _ isWeightFamily_one_weight W := by
    refine mem_weightedNhd.mpr fun μ ↦ ?_
    rw [weightMul_one_weight, coe_weightedRename]
    by_cases hμ : μ ∈ Set.range (Finsupp.embDomain Fin.castSuccEmb)
    · obtain ⟨s, rfl⟩ := hμ
      rw [MvPowerSeries.coeff_embDomain_rename, coeff_twoSidedPosPart]
      exact mem_twoSidedNhd.mp hf (s 0 : ℤ)
    · rw [MvPowerSeries.coeff_rename_eq_zero Fin.castSuccEmb _
        (by rwa [← funext (Finsupp.embDomain_eq_mapDomain Fin.castSuccEmb)])]
      exact W.zero_mem
  have hq : weightedX _ isWeightFamily_one_weight 1 *
      weightedRename (Fin.succEmb 1) isWeightFamily_one_weight isWeightFamily_one_weight
        (fun _ ↦ subset_rfl) (twoSidedNegShiftPart f) ∈
      weightedNhd _ isWeightFamily_one_weight W := by
    refine mem_weightedNhd.mpr fun μ ↦ ?_
    rw [weightMul_one_weight, Subring.coe_mul, coe_weightedX, coe_weightedRename,
      MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
    split_ifs with hle
    · set τ : Fin 2 →₀ ℕ := μ - Finsupp.single 1 1
      by_cases hτ : τ ∈ Set.range (Finsupp.embDomain (Fin.succEmb 1))
      · obtain ⟨s, hs⟩ := hτ
        rw [← hs, MvPowerSeries.coeff_embDomain_rename, coeff_twoSidedNegShiftPart]
        exact mem_twoSidedNhd.mp hf (-((s 0 + 1 : ℕ) : ℤ))
      · rw [MvPowerSeries.coeff_rename_eq_zero (Fin.succEmb 1) _
          (by rwa [← funext (Finsupp.embDomain_eq_mapDomain (Fin.succEmb 1))])]
        exact W.zero_mem
    · exact W.zero_mem
  exact (weightedNhd _ isWeightFamily_one_weight W).add_mem hp hq

/-- `Ψ : A⟨X₀, X₁⟩ →ₐ[A] A⟨X, X⁻¹⟩` is surjective. -/
theorem twoSidedFromBivariate_surjective :
    Function.Surjective (twoSidedFromBivariate A) :=
  fun f ↦ ⟨twoSidedBivariateLiftFun f, twoSidedFromBivariate_twoSidedBivariateLiftFun f⟩

/-- For every open additive subgroup `W ⊆ A`, `Ψ` maps `W⟨X₀, X₁⟩` onto `W⟨X, X⁻¹⟩`. -/
theorem image_twoSidedFromBivariate_weightedNhd (W : OpenAddSubgroup A) :
    twoSidedFromBivariate A ''
        (weightedNhd (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight W.toAddSubgroup :
          Set (weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A))
            isWeightFamily_one_weight)) =
      (twoSidedNhd W.toAddSubgroup : Set (twoSidedRestrictedSubmodule A A)) := by
  refine Set.Subset.antisymm ?_ fun f hf ↦
    ⟨twoSidedBivariateLiftFun f, twoSidedBivariateLiftFun_mem_weightedNhd hf,
      twoSidedFromBivariate_twoSidedBivariateLiftFun f⟩
  rintro _ ⟨F, hF, rfl⟩
  refine mem_twoSidedNhd.mpr fun n ↦ ?_
  change (twoSidedFromBivariate A F : ℤ → A) n ∈ W
  have hsum := hasSum_weightedEval
    continuous_algebraMap_twoSidedRestrictedSubmodule.continuousAt
    (isWeightBounded_twoSidedPair A) (mem_weightedRestrictedSubring.mp F.2)
  let proj : twoSidedRestrictedSubmodule A A →+ A :=
    AddMonoidHom.mk' (fun g ↦ (g : ℤ → A) n) fun _ _ ↦ rfl
  have hval : twoSidedFromBivariate A F =
      weightedEval (algebraMap A (twoSidedRestrictedSubmodule A A))
        ![twoSidedX A, twoSidedXInv A] (F : MvPowerSeries (Fin 2) A) :=
    coe_weightedEvalHom isWeightFamily_one_weight
      continuous_algebraMap_twoSidedRestrictedSubmodule.continuousAt
      (isWeightBounded_twoSidedPair A) F
  have hsum_n : HasSum
      (⇑proj ∘ weightedEvalTerm (algebraMap A (twoSidedRestrictedSubmodule A A))
        ![twoSidedX A, twoSidedXInv A] (F : MvPowerSeries (Fin 2) A))
      (proj (twoSidedFromBivariate A F)) := by
    rw [hval]
    exact hsum.map proj (continuous_coeff_twoSidedRestrictedSubmodule n)
  refine W.isClosed.mem_of_tendsto hsum_n ?_
  filter_upwards with s
  refine W.toAddSubgroup.sum_mem fun ν _ ↦ ?_
  have hc : MvPowerSeries.coeff ν (F : MvPowerSeries (Fin 2) A) ∈ W.toAddSubgroup := by
    simpa only [weightMul_one_weight] using mem_weightedNhd.mp hF ν
  have hterm : weightedEvalTerm (algebraMap A (twoSidedRestrictedSubmodule A A))
      ![twoSidedX A, twoSidedXInv A] (F : MvPowerSeries (Fin 2) A) ν =
      twoSidedMonomial ((ν 0 : ℤ) - (ν 1 : ℤ))
        (MvPowerSeries.coeff ν (F : MvPowerSeries (Fin 2) A)) := by
    rw [weightedEvalTerm_def, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      twoSidedX_pow, twoSidedXInv_pow, ← twoSidedMonomial_zero_left,
      twoSidedMonomial_mul_twoSidedMonomial, zero_add, sub_eq_add_neg, mul_one]
  change proj (weightedEvalTerm (algebraMap A (twoSidedRestrictedSubmodule A A))
    ![twoSidedX A, twoSidedXInv A] (F : MvPowerSeries (Fin 2) A) ν) ∈ W.toAddSubgroup
  rw [hterm]
  exact mem_twoSidedNhd.mp (twoSidedMonomial_mem_twoSidedNhd.mpr hc) n

/-- `Ψ : A⟨X₀, X₁⟩ →ₐ[A] A⟨X, X⁻¹⟩` is an open map. -/
theorem isOpenMap_twoSidedFromBivariate :
    IsOpenMap (twoSidedFromBivariate A) := by
  refine IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr ?_
  rw [((hasBasis_nhds_zero_weightedTopology
    (isWeightFamily_one_weight (k := 2) (A := A))).map (twoSidedFromBivariate A)).ge_iff]
  intro W _
  rw [image_twoSidedFromBivariate_weightedNhd W]
  exact hasBasis_nhds_zero_twoSidedTopology.mem_of_mem (i := W) trivial

/-- `Ψ : A⟨X₀, X₁⟩ →ₐ[A] A⟨X, X⁻¹⟩` is an open quotient map. -/
theorem isOpenQuotientMap_twoSidedFromBivariate :
    IsOpenQuotientMap (twoSidedFromBivariate A) :=
  ⟨twoSidedFromBivariate_surjective, continuous_twoSidedFromBivariate,
    isOpenMap_twoSidedFromBivariate⟩

/-- The kernel of `Ψ : A⟨X₀, X₁⟩ →+* A⟨X, X⁻¹⟩` is the principal Laurent ideal `(1 - X₀ X₁)`. -/
theorem ker_twoSidedFromBivariate :
    RingHom.ker (twoSidedFromBivariate A) = laurentIdeal A := by
  refine le_antisymm (fun u hu ↦ ?_) laurentIdeal_le_ker_twoSidedFromBivariate
  obtain ⟨p, hp⟩ := laurentDiff_surjective A (Ideal.Quotient.mk (laurentIdeal A) u)
  rw [laurentDiff_apply, Ideal.Quotient.eq] at hp
  have hdiff_zero : twoSidedDiffLinearMap A p = 0 := by
    have hsub : twoSidedFromBivariate A
        (weightedRename Fin.castSuccEmb isWeightFamily_one_weight isWeightFamily_one_weight
          (fun _ ↦ subset_rfl) p.1 -
        weightedRename (Fin.succEmb 1) isWeightFamily_one_weight isWeightFamily_one_weight
          (fun _ ↦ subset_rfl) p.2 - u) = 0 :=
      laurentIdeal_le_ker_twoSidedFromBivariate hp
    have hu0 : twoSidedFromBivariate A u = 0 := hu
    rw [map_sub, map_sub, twoSidedFromBivariate_weightedRename_castSuccEmb,
      twoSidedFromBivariate_weightedRename_succEmb, hu0, sub_zero] at hsub
    ext n
    simpa only [twoSidedDiffLinearMap_apply, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_zero,
      Pi.zero_apply, twoSidedIncludeNonneg_apply, twoSidedIncludeNonpos_apply,
      coe_twoSidedInvolutionAlgEquiv_apply, twoSidedIncludeNonposLinearMap_apply,
      coe_twoSidedInvolution_apply] using
      congrArg (fun x : twoSidedRestrictedSubmodule A A ↦ (x : ℤ → A) n) hsub
  obtain ⟨a, rfl⟩ := (exact_algebraMap_twoSidedDiffLinearMap p).mp hdiff_zero
  have hl0 : laurentDiff A (algebraMap A _ a) = 0 :=
    (exact_algebraMap_laurentDiff A _).mpr ⟨a, rfl⟩
  rw [laurentDiff_apply, Ideal.Quotient.eq_zero_iff_mem] at hl0
  simpa only [sub_sub_cancel] using (laurentIdeal A).sub_mem hl0 hp

variable (A) in
/-- Topological `A`-algebra isomorphism
`A⟨X₀, X₁⟩ ⧸ (1 - X₀ X₁) ≃ₐ[A] A⟨X, X⁻¹⟩` induced by `Ψ`. -/
noncomputable def laurentQuotientToTwoSidedAlgEquiv :
    (weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight ⧸
      laurentIdeal A) ≃ₐ[A] twoSidedRestrictedSubmodule A A :=
  (Ideal.quotientEquivAlgOfEq A (ker_twoSidedFromBivariate (A := A)).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (twoSidedFromBivariate_surjective (A := A)))

variable (A) in
/-- Unfolding equation for `laurentQuotientToTwoSidedAlgEquiv`. -/
theorem laurentQuotientToTwoSidedAlgEquiv_def :
    laurentQuotientToTwoSidedAlgEquiv A =
      (Ideal.quotientEquivAlgOfEq A (ker_twoSidedFromBivariate (A := A)).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (twoSidedFromBivariate_surjective (A := A))) :=
  (rfl)

/-- Action of `laurentQuotientToTwoSidedAlgEquiv A` on a quotient class modulo `laurentIdeal A`. -/
@[simp]
theorem laurentQuotientToTwoSidedAlgEquiv_mk
    (u : weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    laurentQuotientToTwoSidedAlgEquiv A (Ideal.Quotient.mk (laurentIdeal A) u) =
      twoSidedFromBivariate A u := by
  rw [laurentQuotientToTwoSidedAlgEquiv_def, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk (twoSidedFromBivariate_surjective (A := A)) u

/-- Action of `(laurentQuotientToTwoSidedAlgEquiv A).symm` on `twoSidedFromBivariate A u`. -/
@[simp]
theorem laurentQuotientToTwoSidedAlgEquiv_symm_twoSidedFromBivariate
    (u : weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    (laurentQuotientToTwoSidedAlgEquiv A).symm (twoSidedFromBivariate A u) =
      Ideal.Quotient.mk (laurentIdeal A) u := by
  apply (laurentQuotientToTwoSidedAlgEquiv A).injective
  rw [AlgEquiv.apply_symm_apply, laurentQuotientToTwoSidedAlgEquiv_mk]

/-- The quotient isomorphism `A⟨X₀, X₁⟩ ⧸ (1 - X₀ X₁) ≃ₐ[A] A⟨X, X⁻¹⟩` is continuous. -/
@[fun_prop]
theorem continuous_laurentQuotientToTwoSidedAlgEquiv :
    Continuous (laurentQuotientToTwoSidedAlgEquiv A) := by
  rw [(QuotientRing.isOpenQuotientMap_mk (laurentIdeal A)).isQuotientMap.continuous_iff]
  have hcomp : ⇑(laurentQuotientToTwoSidedAlgEquiv A) ∘ ⇑(Ideal.Quotient.mk (laurentIdeal A)) =
      ⇑(twoSidedFromBivariate A) :=
    funext laurentQuotientToTwoSidedAlgEquiv_mk
  rw [hcomp]
  exact continuous_twoSidedFromBivariate

/-- The inverse of `laurentQuotientToTwoSidedAlgEquiv A` is continuous. -/
@[fun_prop]
theorem continuous_laurentQuotientToTwoSidedAlgEquiv_symm :
    Continuous (laurentQuotientToTwoSidedAlgEquiv A).symm := by
  rw [isOpenQuotientMap_twoSidedFromBivariate.isQuotientMap.continuous_iff]
  have hcomp : ⇑(laurentQuotientToTwoSidedAlgEquiv A).symm ∘ ⇑(twoSidedFromBivariate A) =
      ⇑(Ideal.Quotient.mk (laurentIdeal A)) :=
    funext laurentQuotientToTwoSidedAlgEquiv_symm_twoSidedFromBivariate
  rw [hcomp]
  exact (QuotientRing.isOpenQuotientMap_mk (laurentIdeal A)).continuous

variable (A) in
/-- Bundled homeomorphism `(A⟨X₀, X₁⟩ ⧸ (1 - X₀ X₁)) ≃ₜ A⟨X, X⁻¹⟩` underlying
`laurentQuotientToTwoSidedAlgEquiv A`. -/
noncomputable def laurentQuotientToTwoSidedHomeomorph :
    (weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight ⧸
      laurentIdeal A) ≃ₜ twoSidedRestrictedSubmodule A A where
  toEquiv := (laurentQuotientToTwoSidedAlgEquiv A).toEquiv
  continuous_toFun := continuous_laurentQuotientToTwoSidedAlgEquiv
  continuous_invFun := continuous_laurentQuotientToTwoSidedAlgEquiv_symm

variable (A) in
/-- The underlying equivalence of `laurentQuotientToTwoSidedHomeomorph A` is that of
`laurentQuotientToTwoSidedAlgEquiv A`. -/
theorem laurentQuotientToTwoSidedHomeomorph_def :
    (laurentQuotientToTwoSidedHomeomorph A).toEquiv =
      (laurentQuotientToTwoSidedAlgEquiv A).toEquiv := (rfl)

/-- Pointwise evaluation of `laurentQuotientToTwoSidedHomeomorph A` agrees with
`laurentQuotientToTwoSidedAlgEquiv A`. -/
@[simp]
theorem laurentQuotientToTwoSidedHomeomorph_apply
    (q : weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight ⧸
      laurentIdeal A) :
    laurentQuotientToTwoSidedHomeomorph A q = laurentQuotientToTwoSidedAlgEquiv A q := (rfl)

/-- Pointwise evaluation of `(laurentQuotientToTwoSidedHomeomorph A).symm` agrees with
`(laurentQuotientToTwoSidedAlgEquiv A).symm`. -/
@[simp]
theorem laurentQuotientToTwoSidedHomeomorph_symm_apply
    (f : twoSidedRestrictedSubmodule A A) :
    (laurentQuotientToTwoSidedHomeomorph A).symm f =
      (laurentQuotientToTwoSidedAlgEquiv A).symm f := (rfl)

/-- `laurentQuotientToTwoSidedAlgEquiv A` is a homeomorphism for the quotient and
uniform-convergence topologies. -/
theorem isHomeomorph_laurentQuotientToTwoSidedAlgEquiv :
    IsHomeomorph (laurentQuotientToTwoSidedAlgEquiv A) :=
  (laurentQuotientToTwoSidedHomeomorph A).isHomeomorph

end NonarchimedeanPresentation

section HuberAndTateInstances

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A]

/-- Whenever `A` is a complete Hausdorff Huber ring, `A⟨X, X⁻¹⟩` is a Huber ring. -/
theorem isHuberRing_twoSidedRestrictedSubmodule [IsHuberRing A] :
    IsHuberRing (twoSidedRestrictedSubmodule A A) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition
    (A := weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight)
  exact ⟨⟨P.map (twoSidedFromBivariate A).toRingHom isOpenQuotientMap_twoSidedFromBivariate⟩⟩

scoped[TwoSidedSeries] attribute [instance]
  PaperLib.RingTheory.Huber.isHuberRing_twoSidedRestrictedSubmodule

/-- Whenever `A` is a complete Hausdorff Huber ring, the canonical structure map
`A →+* A⟨X, X⁻¹⟩` is adic. -/
theorem isAdicHom_algebraMap_twoSidedRestrictedSubmodule [IsHuberRing A] :
    IsAdicHom (algebraMap A (twoSidedRestrictedSubmodule A A)) := by
  have heq : algebraMap A (twoSidedRestrictedSubmodule A A) =
      (twoSidedFromBivariate A).toRingHom.comp
        (algebraMap A (weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A))
          isWeightFamily_one_weight)) :=
    RingHom.ext fun a ↦ (AlgHom.commutes (twoSidedFromBivariate A) a).symm
  rw [heq]
  have h1 : IsAdicHom (algebraMap A (weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A))
      isWeightFamily_one_weight)) :=
    IsAdicHom.of_continuous_isOpen_map (continuous_weightedC isWeightFamily_one_weight)
      fun _ hJ ↦ isOpen_map_algebraMap_weightedRestrictedSubring hJ
  have h2 : IsAdicHom (twoSidedFromBivariate A).toRingHom :=
    IsAdicHom.of_isOpenQuotientMap isOpenQuotientMap_twoSidedFromBivariate
  exact h2.comp h1

scoped[TwoSidedSeries] attribute [instance]
  PaperLib.RingTheory.Huber.isAdicHom_algebraMap_twoSidedRestrictedSubmodule

/-- Whenever `A` is a complete Hausdorff Tate ring, `A⟨X, X⁻¹⟩` is a Tate ring. -/
theorem isTateRing_twoSidedRestrictedSubmodule [IsTateRing A] :
    IsTateRing (twoSidedRestrictedSubmodule A A) where
  toIsHuberRing := isHuberRing_twoSidedRestrictedSubmodule
  exists_isPseudoUniformizer := by
    obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
    exact ⟨algebraMap A (twoSidedRestrictedSubmodule A A) ϖ,
      hϖ.map continuous_algebraMap_twoSidedRestrictedSubmodule⟩

scoped[TwoSidedSeries] attribute [instance]
  PaperLib.RingTheory.Huber.isTateRing_twoSidedRestrictedSubmodule

end HuberAndTateInstances

end QuotientPresentation

open scoped TwoSidedSeries

/-! ### Universal evaluation property of `A⟨X, X⁻¹⟩` -/

section UniversalProperty

section TermConvergence

variable {A B : Type*} [CommRing A] [CommRing B] [TopologicalSpace B]

/-- If both `u` and `u⁻¹` are power-bounded for a unit `u ∈ Bˣ`, then the set `{uⁿ | n ∈ ℤ}` of
all integer powers of `u` is bounded in `B`. -/
theorem isBounded_range_zpow_of_isPowerBounded {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    IsBounded (Set.range fun n : ℤ ↦ ((u ^ n : Bˣ) : B)) := by
  refine ((isPowerBounded_iff.mp hu).union (isPowerBounded_iff.mp hu_inv)).subset ?_
  rintro _ ⟨n, rfl⟩
  cases n with
  | ofNat k =>
    exact Or.inl ⟨k, by simp⟩
  | negSucc k =>
    refine Or.inr ⟨k + 1, ?_⟩
    change (↑u⁻¹ : B) ^ (k + 1) = ((u ^ Int.negSucc k : Bˣ) : B)
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]

private theorem isWeightBounded_unitPair (φ : A →+* B) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    IsWeightBounded φ (fun _ : Fin 2 ↦ ({1} : Set A)) ![(u : B), (↑u⁻¹ : B)] := by
  rw [isWeightBounded_one_weight_iff_forall_isPowerBounded]
  intro i
  fin_cases i
  · exact hu
  · exact hu_inv

variable [TopologicalSpace A] [ContinuousAdd A] [ContinuousConstSMul A A]

/-- Part (a) of the universal evaluation property: for `φ : A →+* B` continuous and `u ∈ Bˣ` with
`u` and `u⁻¹` power-bounded, the term family `n ↦ φ (f n) * uⁿ` tends to `0` along `cofinite`
for every `f ∈ A⟨X, X⁻¹⟩`. -/
theorem zeroAtFilter_cofinite_twoSidedEvalTerm {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B))
    (f : twoSidedRestrictedSubmodule A A) :
    ZeroAtFilter cofinite (fun n : ℤ ↦ φ ((f : ℤ → A) n) * ((u ^ n : Bˣ) : B)) := by
  have hS := isBounded_range_zpow_of_isPowerBounded hu hu_inv
  have hfB : Tendsto (fun n : ℤ ↦ φ ((f : ℤ → A) n)) cofinite (𝓝 0) :=
    (map_zero φ ▸ hφ.tendsto 0).comp (mem_twoSidedRestrictedSubmodule.mp f.2)
  exact hS.tendsto_mul hfB (Eventually.of_forall fun n ↦ ⟨n, rfl⟩)

end TermConvergence

section Summability

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [ContinuousAdd A] [ContinuousConstSMul A A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B]

/-- Part (a) of the universal evaluation property: in a complete nonarchimedean ring `B`, the term
family `n ↦ φ (f n) * uⁿ` is summable for every `f ∈ A⟨X, X⁻¹⟩`. -/
theorem summable_twoSidedEvalTerm {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B))
    (f : twoSidedRestrictedSubmodule A A) :
    Summable (fun n : ℤ ↦ φ ((f : ℤ → A) n) * ((u ^ n : Bˣ) : B)) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (zeroAtFilter_cofinite_twoSidedEvalTerm hφ hu hu_inv f)

end Summability

section KernelHelper

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]

private theorem laurentIdeal_le_ker_weightedEvalHom_unitPair {φ : A →+* B} (hφ : Continuous φ)
    {u : Bˣ} (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    laurentIdeal A ≤ RingHom.ker
      (weightedEvalHom isWeightFamily_one_weight hφ.continuousAt
        (isWeightBounded_unitPair φ hu hu_inv)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := mem_laurentIdeal A |>.mp hx
  rw [RingHom.mem_ker, map_mul, map_sub, map_one, map_mul,
    weightedEvalHom_weightedX, weightedEvalHom_weightedX]
  simp

end KernelHelper

section HomAndUniqueness

variable {A B : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T0Space A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]

private noncomputable def twoSidedDescendedEvalHom {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    twoSidedRestrictedSubmodule A A →+* B :=
  (weightedEvalQuotientHom isWeightFamily_one_weight hφ.continuousAt
      (isWeightBounded_unitPair φ hu hu_inv)
      (laurentIdeal_le_ker_weightedEvalHom_unitPair hφ hu hu_inv)).comp
    (laurentQuotientToTwoSidedAlgEquiv A).symm.toRingHom

private theorem continuous_twoSidedDescendedEvalHom {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    Continuous (twoSidedDescendedEvalHom hφ hu hu_inv) :=
  continuous_weightedEvalQuotientHom.comp continuous_laurentQuotientToTwoSidedAlgEquiv_symm

private theorem twoSidedDescendedEvalHom_comp_twoSidedFromBivariate {φ : A →+* B}
    (hφ : Continuous φ) {u : Bˣ} (hu : IsPowerBounded (u : B))
    (hu_inv : IsPowerBounded (↑u⁻¹ : B))
    (F : weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    twoSidedDescendedEvalHom hφ hu hu_inv (twoSidedFromBivariate A F) =
      weightedEvalHom isWeightFamily_one_weight hφ.continuousAt
        (isWeightBounded_unitPair φ hu hu_inv) F := by
  simp only [twoSidedDescendedEvalHom, RingHom.comp_apply]
  change weightedEvalQuotientHom isWeightFamily_one_weight hφ.continuousAt
      (isWeightBounded_unitPair φ hu hu_inv)
      (laurentIdeal_le_ker_weightedEvalHom_unitPair hφ hu hu_inv)
      ((laurentQuotientToTwoSidedAlgEquiv A).symm (twoSidedFromBivariate A F)) = _
  rw [laurentQuotientToTwoSidedAlgEquiv_symm_twoSidedFromBivariate, weightedEvalQuotientHom_mk]

private theorem twoSidedDescendedEvalHom_algebraMap {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) (a : A) :
    twoSidedDescendedEvalHom hφ hu hu_inv (algebraMap A _ a) = φ a := by
  rw [← twoSidedFromBivariate_weightedC, twoSidedDescendedEvalHom_comp_twoSidedFromBivariate,
    weightedEvalHom_weightedC]

private theorem twoSidedDescendedEvalHom_twoSidedX {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    twoSidedDescendedEvalHom hφ hu hu_inv (twoSidedX A) = u := by
  rw [← twoSidedFromBivariate_weightedX_zero, twoSidedDescendedEvalHom_comp_twoSidedFromBivariate,
    weightedEvalHom_weightedX]
  rfl

private theorem twoSidedDescendedEvalHom_twoSidedXInv {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    twoSidedDescendedEvalHom hφ hu hu_inv (twoSidedXInv A) = ↑u⁻¹ := by
  rw [← twoSidedFromBivariate_weightedX_one, twoSidedDescendedEvalHom_comp_twoSidedFromBivariate,
    weightedEvalHom_weightedX]
  rfl

private theorem twoSidedDescendedEvalHom_twoSidedMonomial {φ : A →+* B} (hφ : Continuous φ)
    {u : Bˣ} (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B))
    (n : ℤ) (a : A) :
    twoSidedDescendedEvalHom hφ hu hu_inv (twoSidedMonomial n a) =
      φ a * ((u ^ n : Bˣ) : B) := by
  have hmon : twoSidedMonomial n a =
      algebraMap A (twoSidedRestrictedSubmodule A A) a *
        ((twoSidedXUnit A ^ n : (twoSidedRestrictedSubmodule A A)ˣ) :
          twoSidedRestrictedSubmodule A A) := by
    rw [← twoSidedMonomial_zero_left, val_twoSidedXUnit_zpow,
      twoSidedMonomial_mul_twoSidedMonomial, zero_add, mul_one]
  rw [hmon, map_mul, twoSidedDescendedEvalHom_algebraMap]
  congr 1
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, map_pow, val_twoSidedXUnit,
      twoSidedDescendedEvalHom_twoSidedX]
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, map_pow, val_twoSidedXUnit_inv,
      twoSidedDescendedEvalHom_twoSidedXInv]

private theorem hasSum_twoSidedDescendedEvalHom {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B))
    (f : twoSidedRestrictedSubmodule A A) :
    HasSum (fun n : ℤ ↦ φ ((f : ℤ → A) n) * ((u ^ n : Bˣ) : B))
      (twoSidedDescendedEvalHom hφ hu hu_inv f) := by
  classical
  let ψ := twoSidedDescendedEvalHom hφ hu hu_inv
  have hψ : Continuous ψ := continuous_twoSidedDescendedEvalHom hφ hu hu_inv
  rw [HasSum, SummationFilter.unconditional_filter, ← tendsto_sub_nhds_zero_iff,
    (NonarchimedeanAddGroup.nhds_zero_hasBasis_openAddSubgroup B).tendsto_right_iff]
  intro U₀ _
  have hψpre : ψ ⁻¹' (U₀ : Set B) ∈ 𝓝 (0 : twoSidedRestrictedSubmodule A A) :=
    hψ.continuousAt.preimage_mem_nhds
      (by simpa only [map_zero] using U₀.isOpen.mem_nhds U₀.zero_mem)
  obtain ⟨W, -, hW⟩ := hasBasis_nhds_zero_twoSidedTopology.mem_iff.mp hψpre
  have hfin := (mem_twoSidedRestrictedSubmodule_iff_finite_notMem.mp f.2) W
  filter_upwards [eventually_ge_atTop hfin.toFinset] with F hF
  have hdiff : f - ∑ n ∈ F, twoSidedMonomial n ((f : ℤ → A) n) ∈ twoSidedNhd W.toAddSubgroup := by
    rw [mem_twoSidedNhd]
    intro m
    rw [Submodule.coe_sub, Pi.sub_apply, coe_sum_twoSidedMonomial_apply]
    by_cases hm : m ∈ F
    · simp [hm, W.zero_mem]
    · have hmW : (f : ℤ → A) m ∈ W := by
        by_contra hnot
        exact hm (hF (hfin.mem_toFinset.mpr hnot))
      simpa [hm] using hmW
  have hsum_eq : ∑ b ∈ F, φ ((f : ℤ → A) b) * ((u ^ b : Bˣ) : B) =
      ψ (∑ n ∈ F, twoSidedMonomial n ((f : ℤ → A) n)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ ↦
      (twoSidedDescendedEvalHom_twoSidedMonomial hφ hu hu_inv n ((f : ℤ → A) n)).symm
  have hsub_mem : ψ (f - ∑ n ∈ F, twoSidedMonomial n ((f : ℤ → A) n)) ∈ U₀.toAddSubgroup :=
    hW hdiff
  rw [map_sub, ← hsum_eq] at hsub_mem
  have hneg : (∑ b ∈ F, φ ((f : ℤ → A) b) * ((u ^ b : Bˣ) : B)) - ψ f ∈ U₀.toAddSubgroup := by
    simpa only [neg_sub] using U₀.toAddSubgroup.neg_mem hsub_mem
  exact hneg

/-- Universal evaluation homomorphism `ψ : A⟨X, X⁻¹⟩ →+* B` sending `f` to the convergent
two-sided series `∑' n : ℤ, φ (f n) * uⁿ`, extending `φ : A →+* B` and sending `X ↦ u`. -/
noncomputable def twoSidedEvalHom {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    twoSidedRestrictedSubmodule A A →+* B where
  toFun f := ∑' n : ℤ, φ ((f : ℤ → A) n) * ((u ^ n : Bˣ) : B)
  map_one' := by
    have h1 := (hasSum_twoSidedDescendedEvalHom hφ hu hu_inv 1).tsum_eq
    rwa [map_one] at h1
  map_mul' f g := by
    rw [(hasSum_twoSidedDescendedEvalHom hφ hu hu_inv (f * g)).tsum_eq,
      (hasSum_twoSidedDescendedEvalHom hφ hu hu_inv f).tsum_eq,
      (hasSum_twoSidedDescendedEvalHom hφ hu hu_inv g).tsum_eq, map_mul]
  map_zero' := by simp
  map_add' f g := by
    rw [(hasSum_twoSidedDescendedEvalHom hφ hu hu_inv (f + g)).tsum_eq,
      (hasSum_twoSidedDescendedEvalHom hφ hu hu_inv f).tsum_eq,
      (hasSum_twoSidedDescendedEvalHom hφ hu hu_inv g).tsum_eq, map_add]

/-- Pointwise evaluation formula for `twoSidedEvalHom` as an infinite Laurent sum. -/
theorem twoSidedEvalHom_apply {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B))
    (f : twoSidedRestrictedSubmodule A A) :
    twoSidedEvalHom hφ hu hu_inv f = ∑' n : ℤ, φ ((f : ℤ → A) n) * ((u ^ n : Bˣ) : B) := (rfl)

private theorem twoSidedEvalHom_eq_descended {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    twoSidedEvalHom hφ hu hu_inv = twoSidedDescendedEvalHom hφ hu hu_inv :=
  RingHom.ext fun f ↦ (hasSum_twoSidedDescendedEvalHom hφ hu hu_inv f).tsum_eq

/-- For every `f ∈ A⟨X, X⁻¹⟩`, the terms `φ (f n) * uⁿ` have topological sum
`twoSidedEvalHom hφ hu hu_inv f`. -/
theorem hasSum_twoSidedEvalHom {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B))
    (f : twoSidedRestrictedSubmodule A A) :
    HasSum (fun n : ℤ ↦ φ ((f : ℤ → A) n) * ((u ^ n : Bˣ) : B))
      (twoSidedEvalHom hφ hu hu_inv f) := by
  rw [twoSidedEvalHom_eq_descended]
  exact hasSum_twoSidedDescendedEvalHom hφ hu hu_inv f

/-- `twoSidedEvalHom` is continuous for the uniform-convergence topology on `A⟨X, X⁻¹⟩`. -/
@[fun_prop]
theorem continuous_twoSidedEvalHom {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    Continuous (twoSidedEvalHom hφ hu hu_inv) := by
  rw [twoSidedEvalHom_eq_descended]
  exact continuous_twoSidedDescendedEvalHom hφ hu hu_inv

/-- `twoSidedEvalHom` extends `φ` on constant series `algebraMap A _ a`. -/
@[simp]
theorem twoSidedEvalHom_algebraMap {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) (a : A) :
    twoSidedEvalHom hφ hu hu_inv (algebraMap A _ a) = φ a := by
  rw [twoSidedEvalHom_eq_descended, twoSidedDescendedEvalHom_algebraMap]

/-- `twoSidedEvalHom` sends `X` to `u`. -/
@[simp]
theorem twoSidedEvalHom_twoSidedX {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    twoSidedEvalHom hφ hu hu_inv (twoSidedX A) = u := by
  rw [twoSidedEvalHom_eq_descended, twoSidedDescendedEvalHom_twoSidedX]

/-- `twoSidedEvalHom` sends `X⁻¹` to `u⁻¹`. -/
@[simp]
theorem twoSidedEvalHom_twoSidedXInv {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    twoSidedEvalHom hφ hu hu_inv (twoSidedXInv A) = ↑u⁻¹ := by
  rw [twoSidedEvalHom_eq_descended, twoSidedDescendedEvalHom_twoSidedXInv]

/-- `twoSidedEvalHom` sends the Laurent monomial `a · Xⁿ` to `φ a * uⁿ`. -/
@[simp]
theorem twoSidedEvalHom_twoSidedMonomial {φ : A →+* B} (hφ : Continuous φ) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) (n : ℤ) (a : A) :
    twoSidedEvalHom hφ hu hu_inv (twoSidedMonomial n a) = φ a * ((u ^ n : Bˣ) : B) := by
  rw [twoSidedEvalHom_eq_descended, twoSidedDescendedEvalHom_twoSidedMonomial]

/-- Universal evaluation property of `A⟨X, X⁻¹⟩`: for complete Hausdorff nonarchimedean
commutative rings `A` and `B`, a continuous ring homomorphism `φ : A →+* B`, and a unit `u ∈ Bˣ`
with `u` and `u⁻¹` power-bounded, there exists a unique continuous ring homomorphism
`ψ : A⟨X, X⁻¹⟩ →+* B` extending `φ` on `A` and sending `X ↦ u`, namely `twoSidedEvalHom`. -/
theorem existsUnique_continuous_ringHom_twoSidedRestrictedSubmodule {φ : A →+* B}
    (hφ : Continuous φ) {u : Bˣ} (hu : IsPowerBounded (u : B))
    (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    ∃! ψ : twoSidedRestrictedSubmodule A A →+* B,
      Continuous ψ ∧
        (∀ a : A, ψ (algebraMap A _ a) = φ a) ∧
        ψ (twoSidedX A) = u := by
  refine ⟨twoSidedEvalHom hφ hu hu_inv,
    ⟨continuous_twoSidedEvalHom hφ hu hu_inv,
      twoSidedEvalHom_algebraMap hφ hu hu_inv,
      twoSidedEvalHom_twoSidedX hφ hu hu_inv⟩, ?_⟩
  rintro ψ ⟨hψ, hC, hX⟩
  exact twoSidedRestrictedSubmodule_ringHom_ext_of_continuous hψ
    (continuous_twoSidedEvalHom hφ hu hu_inv)
    (fun a ↦ (hC a).trans (twoSidedEvalHom_algebraMap hφ hu hu_inv a).symm)
    (hX.trans (twoSidedEvalHom_twoSidedX hφ hu hu_inv).symm)

/-- Universal evaluation `A`-algebra homomorphism `ψ : A⟨X, X⁻¹⟩ →ₐ[A] B` sending `f` to the
convergent two-sided series `∑' n : ℤ, algebraMap A B (f n) * uⁿ`, sending `X ↦ u`. -/
noncomputable def twoSidedEvalAlgHom [Algebra A B] (hAB : Continuous (algebraMap A B)) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    twoSidedRestrictedSubmodule A A →ₐ[A] B where
  __ := twoSidedEvalHom hAB hu hu_inv
  commutes' a := twoSidedEvalHom_algebraMap hAB hu hu_inv a

/-- Coercing `twoSidedEvalAlgHom` to a ring homomorphism recovers `twoSidedEvalHom`. -/
@[simp, norm_cast]
theorem coe_twoSidedEvalAlgHom [Algebra A B] (hAB : Continuous (algebraMap A B)) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    ((twoSidedEvalAlgHom hAB hu hu_inv : twoSidedRestrictedSubmodule A A →ₐ[A] B) :
      twoSidedRestrictedSubmodule A A →+* B) = twoSidedEvalHom hAB hu hu_inv := (rfl)

/-- Pointwise evaluation of `twoSidedEvalAlgHom` coincides with `twoSidedEvalHom`. -/
@[simp]
theorem twoSidedEvalAlgHom_apply [Algebra A B] (hAB : Continuous (algebraMap A B)) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B))
    (f : twoSidedRestrictedSubmodule A A) :
    twoSidedEvalAlgHom hAB hu hu_inv f = twoSidedEvalHom hAB hu hu_inv f := (rfl)

/-- `twoSidedEvalAlgHom` is continuous for the uniform-convergence topology on `A⟨X, X⁻¹⟩`. -/
@[fun_prop]
theorem continuous_twoSidedEvalAlgHom [Algebra A B] (hAB : Continuous (algebraMap A B)) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    Continuous (twoSidedEvalAlgHom hAB hu hu_inv) :=
  continuous_twoSidedEvalHom hAB hu hu_inv

/-- `twoSidedEvalAlgHom` sends `X` to `u`. -/
theorem twoSidedEvalAlgHom_twoSidedX [Algebra A B] (hAB : Continuous (algebraMap A B)) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    twoSidedEvalAlgHom hAB hu hu_inv (twoSidedX A) = u :=
  twoSidedEvalHom_twoSidedX hAB hu hu_inv

/-- `twoSidedEvalAlgHom` sends `X⁻¹` to `u⁻¹`. -/
theorem twoSidedEvalAlgHom_twoSidedXInv [Algebra A B] (hAB : Continuous (algebraMap A B)) {u : Bˣ}
    (hu : IsPowerBounded (u : B)) (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    twoSidedEvalAlgHom hAB hu hu_inv (twoSidedXInv A) = ↑u⁻¹ :=
  twoSidedEvalHom_twoSidedXInv hAB hu hu_inv

/-- Universal evaluation property of `A⟨X, X⁻¹⟩` in the category of `A`-algebras: for complete
Hausdorff nonarchimedean commutative rings `A` and `B`, a continuous `A`-algebra structure on `B`,
and a unit `u ∈ Bˣ` with `u` and `u⁻¹` power-bounded, there exists a unique continuous `A`-algebra
homomorphism `ψ : A⟨X, X⁻¹⟩ →ₐ[A] B` sending `X ↦ u`, namely `twoSidedEvalAlgHom`. -/
theorem existsUnique_continuous_algHom_twoSidedRestrictedSubmodule [Algebra A B]
    (hAB : Continuous (algebraMap A B)) {u : Bˣ} (hu : IsPowerBounded (u : B))
    (hu_inv : IsPowerBounded (↑u⁻¹ : B)) :
    ∃! ψ : twoSidedRestrictedSubmodule A A →ₐ[A] B,
      Continuous ψ ∧ ψ (twoSidedX A) = u := by
  refine ⟨twoSidedEvalAlgHom hAB hu hu_inv,
    ⟨continuous_twoSidedEvalAlgHom hAB hu hu_inv,
      twoSidedEvalAlgHom_twoSidedX hAB hu hu_inv⟩, ?_⟩
  rintro ψ ⟨hψ, hX⟩
  have hring : ψ.toRingHom = twoSidedEvalHom hAB hu hu_inv :=
    twoSidedRestrictedSubmodule_ringHom_ext_of_continuous hψ
      (continuous_twoSidedEvalHom hAB hu hu_inv)
      (fun a ↦ (ψ.commutes a).trans (twoSidedEvalHom_algebraMap hAB hu hu_inv a).symm)
      (hX.trans (twoSidedEvalHom_twoSidedX hAB hu hu_inv).symm)
  exact AlgHom.ext fun x ↦ RingHom.congr_fun hring x

end HomAndUniqueness

end UniversalProperty

/-! ### Domain-authentic `2`-adic non-vacuity witnesses -/

section PadicWitnesses

-- Concrete Tate-ring, power-boundedness, and universal-evaluation witness over the `2`-adic
-- numbers `ℚ_[2]` and `2`-adic integers `ℤ_[2]`.
example :
    IsTateRing (twoSidedRestrictedSubmodule ℚ_[2] ℚ_[2]) ∧
      Nontrivial (twoSidedRestrictedSubmodule ℚ_[2] ℚ_[2]) ∧
      twoSidedX ℚ_[2] ≠ 1 ∧
      IsPowerBounded (twoSidedX ℚ_[2]) ∧
      ∃ u : (ℤ_[2])ˣ, (u : ℤ_[2]) ≠ 1 ∧
        IsPowerBounded (u : ℤ_[2]) ∧ IsPowerBounded (↑u⁻¹ : ℤ_[2]) ∧
        ∃! ψ : twoSidedRestrictedSubmodule ℤ_[2] ℤ_[2] →+* ℤ_[2],
          Continuous ψ ∧
            (∀ a : ℤ_[2], ψ (algebraMap ℤ_[2] _ a) = a) ∧
            ψ (twoSidedX ℤ_[2]) = u := by
  refine ⟨inferInstance, inferInstance, ?_, isPowerBounded_twoSidedX, ?_⟩
  · intro h
    have h1 := congrArg (fun f : twoSidedRestrictedSubmodule ℚ_[2] ℚ_[2] ↦ (f : ℤ → ℚ_[2]) 1) h
    rw [coe_twoSidedX, coe_one_twoSidedRestrictedSubmodule, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : ℤ) ≠ 0)] at h1
    exact one_ne_zero h1
  · let u : (ℤ_[2])ˣ := -1
    have hu_pb : IsPowerBounded (u : ℤ_[2]) :=
      isPowerBounded_iff.mpr (isBounded_of_isLinearTopology _)
    have hu_inv_pb : IsPowerBounded (↑u⁻¹ : ℤ_[2]) :=
      isPowerBounded_iff.mpr (isBounded_of_isLinearTopology _)
    have hu_ne : (u : ℤ_[2]) ≠ 1 := by
      change (-1 : ℤ_[2]) ≠ 1
      intro hneg
      have h20 : (2 : ℤ_[2]) = 0 := by linear_combination -hneg
      have hp0 : (2 : ℚ_[2]) = 0 := by simpa using congrArg (Subtype.val : ℤ_[2] → ℚ_[2]) h20
      exact (Nat.Prime.ne_zero Nat.prime_two) (by exact_mod_cast hp0)
    exact ⟨u, hu_ne, hu_pb, hu_inv_pb,
      existsUnique_continuous_ringHom_twoSidedRestrictedSubmodule
        (φ := RingHom.id ℤ_[2]) continuous_id hu_pb hu_inv_pb⟩

end PadicWitnesses

end PaperLib.RingTheory.Huber

end
