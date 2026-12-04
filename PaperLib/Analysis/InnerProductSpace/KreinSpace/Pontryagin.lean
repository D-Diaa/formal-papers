/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.KreinSpace.Regular

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Complex Pontryagin Spaces, Inertia Invariance, and Gheondea's Regularity Criterion

Theory of complex Pontryagin spaces, invariance of finite-dimensionality and inertia of
fundamental decompositions, inheritance by regular subspaces, and Gheondea's regularity criterion
for closed nondegenerate subspaces, built under standard Lean axioms on top of
`PaperLib.Analysis.InnerProductSpace.KreinSpace.Regular`:

1. **Definition and fundamental quadratic-form identities**: `PaperLib.KreinSpace.IsPontryaginSpace`
   characterizes Kreĭn spaces admitting a fundamental decomposition with at least one
   finite-dimensional summand, supported by the norm and quadratic-form identities
   `A.norm x ^ 2 = A.norm (A.posProj x) ^ 2 + A.norm (A.negProj x) ^ 2` and
   `(kreinInner x x).re = A.norm (A.posProj x) ^ 2 - A.norm (A.negProj x) ^ 2`.
2. **Semidefinite subspace bounds and inertia invariance**: if `A.negSubspace` (respectively
   `A.posSubspace`) is finite-dimensional, then every negative (respectively positive) subspace
   of `H` is finite-dimensional of dimension at most `finrank ℂ A.negSubspace` (respectively
   `finrank ℂ A.posSubspace`). Consequently, finite-dimensionality and `finrank` of
   `A.posSubspace` and `A.negSubspace` are independent of `A : AssocHilbert H`, neutral subspaces
   in a Pontryagin space are finite-dimensional and closed, Hilbert/anti-Hilbert/finite-dimensional
   Kreĭn spaces are Pontryagin spaces, and regular subspaces of a Pontryagin space inherit the
   Pontryagin property.
3. **Gheondea's regularity criterion**: in a Pontryagin space, a subspace is regular if and only
   if it is closed and nondegenerate (`IsPontryaginSpace.isRegular_of_isClosed_isNondegenerate`),
   proved via finite-rank perturbation of the identity for the Hilbert Gram operator; as a
   consequence, every closed strictly positive (or strictly negative) subspace of a Pontryagin
   space is uniformly positive (or uniformly negative).
4. **Concrete witnesses**: `WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2)` is an infinite-dimensional
   indefinite Pontryagin space, whereas `WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)`
   is a Kreĭn space that is not a Pontryagin space.

## Main declarations

* `PaperLib.KreinSpace.AssocHilbert.norm_sq_eq_norm_posProj_sq_add_norm_negProj_sq`,
  `PaperLib.KreinSpace.AssocHilbert.kreinInner_self_re_eq_norm_posProj_sq_sub_norm_negProj_sq`.
* `PaperLib.KreinSpace.IsPontryaginSpace`, `PaperLib.KreinSpace.isPontryaginSpace_def`,
  `PaperLib.KreinSpace.isPontryaginSpace_iff`,
  `PaperLib.KreinSpace.IsPontryaginSpace.iff_forall_assocHilbert`.
* `PaperLib.KreinSpace.AssocHilbert.finiteDimensional_of_kreinInner_re_nonpos`,
  `PaperLib.KreinSpace.AssocHilbert.finiteDimensional_of_kreinInner_re_nonneg`,
  `PaperLib.KreinSpace.exists_finiteDimensional_negSubspace_iff_forall`,
  `PaperLib.KreinSpace.exists_finiteDimensional_posSubspace_iff_forall`,
  `PaperLib.KreinSpace.AssocHilbert.finrank_negSubspace_eq_of_finiteDimensional`,
  `PaperLib.KreinSpace.AssocHilbert.finrank_posSubspace_eq_of_finiteDimensional`.
* `PaperLib.KreinSpace.isPontryaginSpace_ofHilbert`,
  `PaperLib.KreinSpace.isPontryaginSpace_antiSpace`,
  `PaperLib.KreinSpace.isPontryaginSpace_of_finiteDimensional`,
  `PaperLib.KreinSpace.isPontryaginSpace_ofProd_iff`,
  `PaperLib.KreinSpace.IsPontryaginSpace.finiteDimensional_of_isNeutral`,
  `PaperLib.KreinSpace.IsPontryaginSpace.isClosed_of_isNeutral`,
  `PaperLib.KreinSpace.IsPontryaginSpace.isRegular_subtype`.
* `PaperLib.KreinSpace.AssocHilbert.injective_gramOp_iff_isNondegenerate`,
  `PaperLib.KreinSpace.IsNondegenerate.isRegular_of_finiteDimensional`,
  `PaperLib.KreinSpace.IsPontryaginSpace.isRegular_of_isClosed_isNondegenerate`,
  `PaperLib.KreinSpace.IsPontryaginSpace.isRegular_iff_isClosed_and_isNondegenerate`,
  `PaperLib.KreinSpace.IsPontryaginSpace.isUniformlyPositive_of_isClosed_isStrictlyPositiveSubspace`
  ,
  `PaperLib.KreinSpace.IsPontryaginSpace.isUniformlyNegative_of_isClosed_isStrictlyNegativeSubspace`
  .
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace PaperLib

open scoped KreinSpace

universe u v

namespace KreinSpace

/-! ### 1. Fundamental Norm/Quadratic Identities and Definition of Pontryagin Spaces -/

namespace AssocHilbert

section FundamentalIdentities

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- Expression of the fundamental symmetry as `J x = x - 2 • P₋ x`. -/
theorem symmetry_eq_sub_two_smul_negProj (A : AssocHilbert H) (x : H) :
    A.symmetry x = x - (2 : ℂ) • A.negProj x := by
  rw [A.negProj_apply, smul_smul]
  have h1 : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
  rw [h1, one_smul, sub_sub_cancel]

/-- Expression of the fundamental symmetry as `J x = 2 • P₊ x - x`. -/
theorem symmetry_eq_two_smul_posProj_sub (A : AssocHilbert H) (x : H) :
    A.symmetry x = (2 : ℂ) • A.posProj x - x := by
  rw [A.posProj_apply, smul_smul]
  have h1 : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
  rw [h1, one_smul, add_sub_cancel_left]

/-- Fundamental Hilbert orthogonality between `A.posSubspace` and `A.negSubspace`. -/
theorem inner_pos_neg (A : AssocHilbert H) {x y : H}
    (hx : x ∈ A.posSubspace) (hy : y ∈ A.negSubspace) : A.inner x y = 0 := by
  rw [← A.kreinInner_eq_inner_of_mem_posSubspace hx y]
  exact A.kreinInner_pos_neg hx hy

/-- Pythagorean identity `‖x‖_A² = ‖P₊ x‖_A² + ‖P₋ x‖_A²` for the fundamental projections. -/
theorem norm_sq_eq_norm_posProj_sq_add_norm_negProj_sq (A : AssocHilbert H) (x : H) :
    A.norm x ^ 2 = A.norm (A.posProj x) ^ 2 + A.norm (A.negProj x) ^ 2 := by
  have hx : x = A.posProj x + A.negProj x := (DFunLike.congr_fun A.posProj_add_negProj x).symm
  have hp : A.posProj x ∈ A.posSubspace := A.posProj_mem_posSubspace x
  have hn : A.negProj x ∈ A.negSubspace := A.negProj_mem_negSubspace x
  have hpn : A.inner (A.posProj x) (A.negProj x) = 0 := A.inner_pos_neg hp hn
  have hnp : A.inner (A.negProj x) (A.posProj x) = 0 := by
    rw [← A.inner_conj_symm, hpn, map_zero]
  conv_lhs => rw [hx]
  rw [A.norm_sq_eq_re_inner, A.norm_sq_eq_re_inner, A.norm_sq_eq_re_inner,
    A.inner_add_left, A.inner_add_right, A.inner_add_right, hpn, hnp, add_zero, zero_add,
    Complex.add_re]

/-- Fundamental quadratic-form decomposition `Re [x, x] = ‖P₊ x‖_A² - ‖P₋ x‖_A²`. -/
theorem kreinInner_self_re_eq_norm_posProj_sq_sub_norm_negProj_sq (A : AssocHilbert H) (x : H) :
    (kreinInner x x).re = A.norm (A.posProj x) ^ 2 - A.norm (A.negProj x) ^ 2 := by
  have hx : x = A.posProj x + A.negProj x := (DFunLike.congr_fun A.posProj_add_negProj x).symm
  have hp : A.posProj x ∈ A.posSubspace := A.posProj_mem_posSubspace x
  have hn : A.negProj x ∈ A.negSubspace := A.negProj_mem_negSubspace x
  have hpn : kreinInner (A.posProj x) (A.negProj x) = 0 := A.kreinInner_pos_neg hp hn
  have hnp : kreinInner (A.negProj x) (A.posProj x) = 0 := by
    rw [← kreinInner_conj_symm, hpn, map_zero]
  conv_lhs => rw [hx]
  rw [kreinInner_add_left, kreinInner_add_right, kreinInner_add_right, hpn, hnp,
    add_zero, zero_add, A.kreinInner_eq_inner_of_mem_posSubspace hp,
    A.kreinInner_eq_neg_inner_of_mem_negSubspace hn, ← sub_eq_add_neg, Complex.sub_re,
    ← A.norm_sq_eq_re_inner, ← A.norm_sq_eq_re_inner]

end FundamentalIdentities

end AssocHilbert

section PontryaginDef

/-- A complex Kreĭn space `H` is a *Pontryagin space* if there exists an associated Hilbert
structure `A : AssocHilbert H` for which either `A.posSubspace` or `A.negSubspace` is
finite-dimensional over `ℂ`. -/
def IsPontryaginSpace (H : Type u) [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    [KreinSpace H] : Prop :=
  ∃ A : AssocHilbert H, FiniteDimensional ℂ A.posSubspace ∨ FiniteDimensional ℂ A.negSubspace

theorem isPontryaginSpace_def (H : Type u) [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    [KreinSpace H] :
    IsPontryaginSpace H =
      (∃ A : AssocHilbert H,
        FiniteDimensional ℂ A.posSubspace ∨ FiniteDimensional ℂ A.negSubspace) := by
  rfl

/-- Unfolding equivalence for `KreinSpace.IsPontryaginSpace`. -/
@[grind =] theorem isPontryaginSpace_iff {H : Type u} [AddCommGroup H] [Module ℂ H]
    [TopologicalSpace H] [KreinSpace H] :
    IsPontryaginSpace H ↔
      ∃ A : AssocHilbert H,
        FiniteDimensional ℂ A.posSubspace ∨ FiniteDimensional ℂ A.negSubspace := by
  rfl

end PontryaginDef

/-! ### 2. Semidefinite Subspace Bounds, Inertia Invariance, and Inheritance -/

namespace AssocHilbert

section SemidefiniteBounds

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- Linear map restricting `A.negProj` along any `ℂ`-linear map `j : W →ₗ[ℂ] H`. -/
private noncomputable def negProjCompLinear (A : AssocHilbert H) {W : Type*} [AddCommGroup W]
    [Module ℂ W] (j : W →ₗ[ℂ] H) : W →ₗ[ℂ] A.negSubspace :=
  (A.negProj.toLinearMap.comp j).codRestrict A.negSubspace fun w ↦
    A.negProj_mem_negSubspace (j w)

/-- Linear map restricting `A.posProj` along any `ℂ`-linear map `j : W →ₗ[ℂ] H`. -/
private noncomputable def posProjCompLinear (A : AssocHilbert H) {W : Type*} [AddCommGroup W]
    [Module ℂ W] (j : W →ₗ[ℂ] H) : W →ₗ[ℂ] A.posSubspace :=
  (A.posProj.toLinearMap.comp j).codRestrict A.posSubspace fun w ↦
    A.posProj_mem_posSubspace (j w)

private lemma injective_negProjCompLinear (A : AssocHilbert H) {W : Type*} [AddCommGroup W]
    [Module ℂ W] {j : W →ₗ[ℂ] H} (hj : Function.Injective j)
    (hW : ∀ w : W, (kreinInner (j w) (j w)).re ≤ 0) :
    Function.Injective (A.negProjCompLinear j) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hneg0 : A.negProj (j w) = 0 := congrArg Subtype.val hw
  have hre := A.kreinInner_self_re_eq_norm_posProj_sq_sub_norm_negProj_sq (j w)
  rw [hneg0, A.norm_zero] at hre
  have hpos_le : A.norm (A.posProj (j w)) ^ 2 ≤ 0 := by linarith [hW w]
  have hpos0 : A.posProj (j w) = 0 :=
    A.norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hpos_le (sq_nonneg _)))
  have hjw0 : j w = 0 := by
    have hsum : A.posProj (j w) + A.negProj (j w) = j w :=
      DFunLike.congr_fun A.posProj_add_negProj (j w)
    rw [hpos0, hneg0, add_zero] at hsum
    exact hsum.symm
  exact hj (hjw0.trans j.map_zero.symm)

private lemma injective_posProjCompLinear (A : AssocHilbert H) {W : Type*} [AddCommGroup W]
    [Module ℂ W] {j : W →ₗ[ℂ] H} (hj : Function.Injective j)
    (hW : ∀ w : W, 0 ≤ (kreinInner (j w) (j w)).re) :
    Function.Injective (A.posProjCompLinear j) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hpos0 : A.posProj (j w) = 0 := congrArg Subtype.val hw
  have hre := A.kreinInner_self_re_eq_norm_posProj_sq_sub_norm_negProj_sq (j w)
  rw [hpos0, A.norm_zero] at hre
  have hneg_le : A.norm (A.negProj (j w)) ^ 2 ≤ 0 := by linarith [hW w]
  have hneg0 : A.negProj (j w) = 0 :=
    A.norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hneg_le (sq_nonneg _)))
  have hjw0 : j w = 0 := by
    have hsum : A.posProj (j w) + A.negProj (j w) = j w :=
      DFunLike.congr_fun A.posProj_add_negProj (j w)
    rw [hpos0, hneg0, add_zero] at hsum
    exact hsum.symm
  exact hj (hjw0.trans j.map_zero.symm)

/-- If `A.negSubspace` is finite-dimensional, then every subspace `V : Submodule ℂ H` satisfying
`∀ x ∈ V, (kreinInner x x).re ≤ 0` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_of_kreinInner_re_nonpos (A : AssocHilbert H)
    [FiniteDimensional ℂ A.negSubspace] {V : Submodule ℂ H}
    (hV : ∀ x ∈ V, (kreinInner x x).re ≤ 0) :
    FiniteDimensional ℂ V :=
  FiniteDimensional.of_injective (A.negProjCompLinear V.subtype)
    (A.injective_negProjCompLinear (j := V.subtype) Subtype.val_injective fun x ↦ hV (x : H) x.2)

/-- Dimension bound `finrank ℂ V ≤ finrank ℂ A.negSubspace` for any negative subspace `V` when
`A.negSubspace` is finite-dimensional. -/
theorem finrank_le_negSubspace_of_kreinInner_re_nonpos (A : AssocHilbert H)
    [FiniteDimensional ℂ A.negSubspace] {V : Submodule ℂ H}
    (hV : ∀ x ∈ V, (kreinInner x x).re ≤ 0) :
    Module.finrank ℂ V ≤ Module.finrank ℂ A.negSubspace :=
  LinearMap.finrank_le_finrank_of_injective
    (A.injective_negProjCompLinear (j := V.subtype) Subtype.val_injective fun x ↦ hV (x : H) x.2)

/-- If `A.posSubspace` is finite-dimensional, then every subspace `V : Submodule ℂ H` satisfying
`∀ x ∈ V, 0 ≤ (kreinInner x x).re` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_of_kreinInner_re_nonneg (A : AssocHilbert H)
    [FiniteDimensional ℂ A.posSubspace] {V : Submodule ℂ H}
    (hV : ∀ x ∈ V, 0 ≤ (kreinInner x x).re) :
    FiniteDimensional ℂ V :=
  FiniteDimensional.of_injective (A.posProjCompLinear V.subtype)
    (A.injective_posProjCompLinear (j := V.subtype) Subtype.val_injective fun x ↦ hV (x : H) x.2)

/-- Dimension bound `finrank ℂ V ≤ finrank ℂ A.posSubspace` for any positive subspace `V` when
`A.posSubspace` is finite-dimensional. -/
theorem finrank_le_posSubspace_of_kreinInner_re_nonneg (A : AssocHilbert H)
    [FiniteDimensional ℂ A.posSubspace] {V : Submodule ℂ H}
    (hV : ∀ x ∈ V, 0 ≤ (kreinInner x x).re) :
    Module.finrank ℂ V ≤ Module.finrank ℂ A.posSubspace :=
  LinearMap.finrank_le_finrank_of_injective
    (A.injective_posProjCompLinear (j := V.subtype) Subtype.val_injective fun x ↦ hV (x : H) x.2)

end SemidefiniteBounds

end AssocHilbert

section InertiaInvariance

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- Finite-dimensionality of `A.negSubspace` holds for one associated Hilbert structure if and
only if it holds for every associated Hilbert structure. -/
theorem exists_finiteDimensional_negSubspace_iff_forall :
    (∃ A : AssocHilbert H, FiniteDimensional ℂ A.negSubspace) ↔
      ∀ A : AssocHilbert H, FiniteDimensional ℂ A.negSubspace :=
  ⟨fun ⟨A, _⟩ B ↦ A.finiteDimensional_of_kreinInner_re_nonpos
      (isNegativeSubspace_iff.mp
        B.isUniformlyNegative_negSubspace.isStrictlyNegativeSubspace.isNegativeSubspace),
    fun h ↦ let ⟨A⟩ := nonempty_assocHilbert H; ⟨A, h A⟩⟩

/-- Finite-dimensionality of `A.posSubspace` holds for one associated Hilbert structure if and
only if it holds for every associated Hilbert structure. -/
theorem exists_finiteDimensional_posSubspace_iff_forall :
    (∃ A : AssocHilbert H, FiniteDimensional ℂ A.posSubspace) ↔
      ∀ A : AssocHilbert H, FiniteDimensional ℂ A.posSubspace :=
  ⟨fun ⟨A, _⟩ B ↦ A.finiteDimensional_of_kreinInner_re_nonneg
      (isPositiveSubspace_iff.mp
        B.isUniformlyPositive_posSubspace.isStrictlyPositiveSubspace.isPositiveSubspace),
    fun h ↦ let ⟨A⟩ := nonempty_assocHilbert H; ⟨A, h A⟩⟩

/-- Law of inertia for negative fundamental subspaces: if `A.negSubspace` is finite-dimensional,
then every `B : AssocHilbert H` has `finrank ℂ A.negSubspace = finrank ℂ B.negSubspace`. -/
theorem AssocHilbert.finrank_negSubspace_eq_of_finiteDimensional (A B : AssocHilbert H)
    [hA : FiniteDimensional ℂ A.negSubspace] :
    Module.finrank ℂ A.negSubspace = Module.finrank ℂ B.negSubspace := by
  have : FiniteDimensional ℂ B.negSubspace :=
    exists_finiteDimensional_negSubspace_iff_forall.mp ⟨A, hA⟩ B
  exact le_antisymm
    (B.finrank_le_negSubspace_of_kreinInner_re_nonpos
      (isNegativeSubspace_iff.mp
        A.isUniformlyNegative_negSubspace.isStrictlyNegativeSubspace.isNegativeSubspace))
    (A.finrank_le_negSubspace_of_kreinInner_re_nonpos
      (isNegativeSubspace_iff.mp
        B.isUniformlyNegative_negSubspace.isStrictlyNegativeSubspace.isNegativeSubspace))

/-- Law of inertia for positive fundamental subspaces: if `A.posSubspace` is finite-dimensional,
then every `B : AssocHilbert H` has `finrank ℂ A.posSubspace = finrank ℂ B.posSubspace`. -/
theorem AssocHilbert.finrank_posSubspace_eq_of_finiteDimensional (A B : AssocHilbert H)
    [hA : FiniteDimensional ℂ A.posSubspace] :
    Module.finrank ℂ A.posSubspace = Module.finrank ℂ B.posSubspace := by
  have : FiniteDimensional ℂ B.posSubspace :=
    exists_finiteDimensional_posSubspace_iff_forall.mp ⟨A, hA⟩ B
  exact le_antisymm
    (B.finrank_le_posSubspace_of_kreinInner_re_nonneg
      (isPositiveSubspace_iff.mp
        A.isUniformlyPositive_posSubspace.isStrictlyPositiveSubspace.isPositiveSubspace))
    (A.finrank_le_posSubspace_of_kreinInner_re_nonneg
      (isPositiveSubspace_iff.mp
        B.isUniformlyPositive_posSubspace.isStrictlyPositiveSubspace.isPositiveSubspace))

/-- Norm-independence of `IsPontryaginSpace`: a Kreĭn space is a Pontryagin space if and only if
every associated Hilbert structure has a finite-dimensional positive or negative summand. -/
theorem IsPontryaginSpace.iff_forall_assocHilbert :
    IsPontryaginSpace H ↔
      ∀ A : AssocHilbert H,
        FiniteDimensional ℂ A.posSubspace ∨ FiniteDimensional ℂ A.negSubspace := by
  refine ⟨fun ⟨A, hA⟩ B ↦ ?_, fun h ↦ let ⟨A⟩ := nonempty_assocHilbert H; ⟨A, h A⟩⟩
  rcases hA with hp | hn
  · exact Or.inl (exists_finiteDimensional_posSubspace_iff_forall.mp ⟨A, hp⟩ B)
  · exact Or.inr (exists_finiteDimensional_negSubspace_iff_forall.mp ⟨A, hn⟩ B)

/-- Uniform disjunction form of `IsPontryaginSpace`. -/
theorem isPontryaginSpace_iff_forall_posSubspace_or_forall_negSubspace :
    IsPontryaginSpace H ↔
      (∀ A : AssocHilbert H, FiniteDimensional ℂ A.posSubspace) ∨
        (∀ A : AssocHilbert H, FiniteDimensional ℂ A.negSubspace) := by
  rw [← exists_finiteDimensional_posSubspace_iff_forall,
    ← exists_finiteDimensional_negSubspace_iff_forall, isPontryaginSpace_iff, exists_or]

/-- Every finite-dimensional complex Kreĭn space is a Pontryagin space. -/
@[simp] theorem isPontryaginSpace_of_finiteDimensional [FiniteDimensional ℂ H] :
    IsPontryaginSpace H :=
  let ⟨A⟩ := nonempty_assocHilbert H; ⟨A, Or.inl inferInstance⟩

/-- In a Pontryagin space, every neutral subspace is finite-dimensional over `ℂ`. -/
theorem IsPontryaginSpace.finiteDimensional_of_isNeutral (hH : IsPontryaginSpace H)
    {N : Submodule ℂ H} (hN : IsNeutral N) :
    FiniteDimensional ℂ N := by
  obtain ⟨hpos, hneg⟩ := isNeutral_iff_isPositiveSubspace_and_isNegativeSubspace.mp hN
  obtain ⟨A, hp | hn⟩ := hH
  · exact A.finiteDimensional_of_kreinInner_re_nonneg (isPositiveSubspace_iff.mp hpos)
  · exact A.finiteDimensional_of_kreinInner_re_nonpos (isNegativeSubspace_iff.mp hneg)

/-- In a Pontryagin space, every neutral subspace is automatically closed. -/
theorem IsPontryaginSpace.isClosed_of_isNeutral (hH : IsPontryaginSpace H)
    {N : Submodule ℂ H} (hN : IsNeutral N) :
    IsClosed (N : Set H) := by
  have : FiniteDimensional ℂ N := hH.finiteDimensional_of_isNeutral hN
  exact N.isClosed_of_finiteDimensional

/-- Every regular subspace of a Pontryagin space is itself a Pontryagin space in its induced
Kreĭn space structure. -/
theorem IsPontryaginSpace.isRegular_subtype (hH : IsPontryaginSpace H) {R : Submodule ℂ H}
    (hR : IsRegular R) :
    @IsPontryaginSpace R _ _ _ hR.kreinSpace := by
  let _ : KreinSpace R := hR.kreinSpace
  obtain ⟨B⟩ := @nonempty_assocHilbert R _ _ _ hR.kreinSpace
  obtain ⟨A, hp | hn⟩ := hH
  · refine ⟨B, Or.inl ?_⟩
    let j : B.posSubspace →ₗ[ℂ] H := R.subtype.comp B.posSubspace.subtype
    have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
    have hj_pos (w : B.posSubspace) : 0 ≤ (kreinInner (j w) (j w)).re := by
      change 0 ≤ (kreinInner ((w : R) : H) ((w : R) : H)).re
      rw [← hR.kreinSpace_kreinInner (w : R) (w : R)]
      exact isPositiveSubspace_iff.mp
        B.isUniformlyPositive_posSubspace.isStrictlyPositiveSubspace.isPositiveSubspace
        (w : R) w.2
    exact FiniteDimensional.of_injective (A.posProjCompLinear j)
      (A.injective_posProjCompLinear hj hj_pos)
  · refine ⟨B, Or.inr ?_⟩
    let j : B.negSubspace →ₗ[ℂ] H := R.subtype.comp B.negSubspace.subtype
    have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
    have hj_neg (w : B.negSubspace) : (kreinInner (j w) (j w)).re ≤ 0 := by
      change (kreinInner ((w : R) : H) ((w : R) : H)).re ≤ 0
      rw [← hR.kreinSpace_kreinInner (w : R) (w : R)]
      exact isNegativeSubspace_iff.mp
        B.isUniformlyNegative_negSubspace.isStrictlyNegativeSubspace.isNegativeSubspace
        (w : R) w.2
    exact FiniteDimensional.of_injective (A.negProjCompLinear j)
      (A.injective_negProjCompLinear hj hj_neg)

end InertiaInvariance

section ConstructorsAndProducts

/-- Every complex Hilbert space viewed as a Kreĭn space (`KreinSpace.ofHilbert`) is a Pontryagin
space (with trivial negative fundamental subspace). -/
theorem isPontryaginSpace_ofHilbert (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    @IsPontryaginSpace H _ _ _ (ofHilbert H) := by
  let _ : KreinSpace H := ofHilbert H
  let A : AssocHilbert H := ofSymmetryAssocHilbert H (ContinuousLinearMap.id ℂ H)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl) rfl
  have hneg : A.negSubspace = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have h1 : x = -x := A.mem_negSubspace_iff.mp hx
    have h2 : (2 : ℂ) • x = 0 := by
      rw [two_smul]; conv_lhs => enter [1]; rw [h1]
      exact neg_add_cancel x
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨A, Or.inr (by rw [hneg]; infer_instance)⟩

/-- Every complex anti-Hilbert space (`KreinSpace.antiSpace`) is a Pontryagin space (with trivial
positive fundamental subspace). -/
theorem isPontryaginSpace_antiSpace (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    @IsPontryaginSpace H _ _ _ (antiSpace H) := by
  let _ : KreinSpace H := antiSpace H
  let A : AssocHilbert H := ofSymmetryAssocHilbert H (-ContinuousLinearMap.id ℂ H)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ by simp) (by ext; simp)
  have hpos : A.posSubspace = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have h1 : -x = x := A.mem_posSubspace_iff.mp hx
    have h2 : (2 : ℂ) • x = 0 := by
      rw [two_smul]; conv_lhs => enter [1]; rw [← h1]
      exact neg_add_cancel x
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨A, Or.inl (by rw [hpos]; infer_instance)⟩

/-- Linear equivalence `(ofProdAssocHilbert H₁ H₂).posSubspace ≃ₗ[ℂ] H₁`. -/
noncomputable def ofProdPosSubspaceLinearEquiv (H₁ : Type u) (H₂ : Type v)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] :
    let _ := ofProd H₁ H₂
    (ofProdAssocHilbert H₁ H₂).posSubspace ≃ₗ[ℂ] H₁ := by
  let _ := ofProd H₁ H₂
  let A := ofProdAssocHilbert H₁ H₂
  refine
    { toFun := fun x ↦ (x : WithLp 2 (H₁ × H₂)).fst
      invFun := fun u ↦ ⟨WithLp.toLp 2 (u, (0 : H₂)), A.mem_posSubspace_iff.mpr ?_⟩
      left_inv := fun x ↦ Subtype.ext ?_
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  · change prodSymmetry H₁ H₂ (WithLp.toLp 2 (_, 0)) = WithLp.toLp 2 (_, 0)
    rw [prodSymmetry_apply]; simp
  · have hx : prodSymmetry H₁ H₂ (x : WithLp 2 (H₁ × H₂)) = (x : WithLp 2 (H₁ × H₂)) :=
      A.mem_posSubspace_iff.mp x.2
    have h2 : (2 : ℂ) • (x : WithLp 2 (H₁ × H₂)).snd = 0 := by
      have hsnd := congrArg WithLp.snd hx
      rw [prodSymmetry_apply] at hsnd
      change -(x : WithLp 2 (H₁ × H₂)).snd = (x : WithLp 2 (H₁ × H₂)).snd at hsnd
      rw [two_smul]; conv_lhs => enter [1]; rw [← hsnd]
      exact neg_add_cancel _
    have hsnd0 : (x : WithLp 2 (H₁ × H₂)).snd = 0 :=
      (smul_eq_zero.mp h2).resolve_left (by norm_num)
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl hsnd0.symm

/-- Linear equivalence `(ofProdAssocHilbert H₁ H₂).negSubspace ≃ₗ[ℂ] H₂`. -/
noncomputable def ofProdNegSubspaceLinearEquiv (H₁ : Type u) (H₂ : Type v)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] :
    let _ := ofProd H₁ H₂
    (ofProdAssocHilbert H₁ H₂).negSubspace ≃ₗ[ℂ] H₂ := by
  let _ := ofProd H₁ H₂
  let A := ofProdAssocHilbert H₁ H₂
  refine
    { toFun := fun x ↦ (x : WithLp 2 (H₁ × H₂)).snd
      invFun := fun v ↦ ⟨WithLp.toLp 2 ((0 : H₁), v), A.mem_negSubspace_iff.mpr ?_⟩
      left_inv := fun x ↦ Subtype.ext ?_
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  · change prodSymmetry H₁ H₂ (WithLp.toLp 2 (0, _)) = -WithLp.toLp 2 (0, _)
    rw [prodSymmetry_apply]; apply WithLp.ofLp_injective 2; simp
  · have hx : prodSymmetry H₁ H₂ (x : WithLp 2 (H₁ × H₂)) = -(x : WithLp 2 (H₁ × H₂)) :=
      A.mem_negSubspace_iff.mp x.2
    have h2 : (2 : ℂ) • (x : WithLp 2 (H₁ × H₂)).fst = 0 := by
      have hfst := congrArg WithLp.fst hx
      rw [prodSymmetry_apply] at hfst
      change (x : WithLp 2 (H₁ × H₂)).fst = -(x : WithLp 2 (H₁ × H₂)).fst at hfst
      rw [two_smul]; conv_lhs => enter [1]; rw [hfst]
      exact neg_add_cancel _
    have hfst0 : (x : WithLp 2 (H₁ × H₂)).fst = 0 :=
      (smul_eq_zero.mp h2).resolve_left (by norm_num)
    apply WithLp.ofLp_injective 2
    exact Prod.ext hfst0.symm rfl

/-- The indefinite product `WithLp 2 (H₁ × H₂)` (`KreinSpace.ofProd H₁ H₂`) is a Pontryagin space
if and only if `H₁` or `H₂` is finite-dimensional over `ℂ`. -/
theorem isPontryaginSpace_ofProd_iff (H₁ : Type u) (H₂ : Type v)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] :
    @IsPontryaginSpace (WithLp 2 (H₁ × H₂)) _ _ _ (ofProd H₁ H₂) ↔
      FiniteDimensional ℂ H₁ ∨ FiniteDimensional ℂ H₂ := by
  let _ := ofProd H₁ H₂
  let A := ofProdAssocHilbert H₁ H₂
  let e₁ := ofProdPosSubspaceLinearEquiv H₁ H₂
  let e₂ := ofProdNegSubspaceLinearEquiv H₁ H₂
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨A, ?_⟩⟩
  · rcases IsPontryaginSpace.iff_forall_assocHilbert.mp h A with hp | hn
    · exact Or.inl (FiniteDimensional.of_injective e₁.symm.toLinearMap e₁.symm.injective)
    · exact Or.inr (FiniteDimensional.of_injective e₂.symm.toLinearMap e₂.symm.injective)
  · rcases h with h₁ | h₂
    · exact Or.inl (FiniteDimensional.of_injective e₁.toLinearMap e₁.injective)
    · exact Or.inr (FiniteDimensional.of_injective e₂.toLinearMap e₂.injective)

end ConstructorsAndProducts

/-! ### 3. Gheondea's Regularity Criterion for Closed Nondegenerate Subspaces -/

private lemma surjective_sub_of_finiteDimensional_range {U : Type*} [AddCommGroup U] [Module ℂ U]
    (K : U →ₗ[ℂ] U) [FiniteDimensional ℂ (LinearMap.range K)]
    (hinj : Function.Injective (LinearMap.id (R := ℂ) (M := U) - K)) :
    Function.Surjective (LinearMap.id (R := ℂ) (M := U) - K) := by
  let F : Submodule ℂ U := LinearMap.range K
  have hmem (u : F) : (LinearMap.id (R := ℂ) (M := U) - K) (u : U) ∈ F := by
    change (u : U) - K (u : U) ∈ F
    exact F.sub_mem u.2 (LinearMap.mem_range_self K (u : U))
  let g : F →ₗ[ℂ] F := ((LinearMap.id (R := ℂ) (M := U) - K).comp F.subtype).codRestrict F hmem
  have hginj : Function.Injective g := fun a b hab ↦
    Subtype.ext (hinj (congrArg Subtype.val hab))
  have hgsurj : Function.Surjective g := LinearMap.surjective_of_injective hginj
  intro y
  obtain ⟨f, hf⟩ := hgsurj ⟨K y, LinearMap.mem_range_self K y⟩
  have hfval : (f : U) - K (f : U) = K y := congrArg Subtype.val hf
  refine ⟨y + (f : U), ?_⟩
  change (y + (f : U)) - K (y + (f : U)) = y
  rw [map_add]
  calc (y + (f : U)) - (K y + K (f : U))
      = y - K y + ((f : U) - K (f : U)) := by abel
    _ = y - K y + K y := by rw [hfval]
    _ = y := sub_add_cancel y (K y)

private lemma finiteDimensional_range_comp {U W V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup V] [Module ℂ V] (g : W →ₗ[ℂ] V) (h : U →ₗ[ℂ] W) :
    FiniteDimensional ℂ (LinearMap.range (g.comp h)) :=
  Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range h g)

section GheondeaRegularity

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- For a closed subspace `M`, the Hilbert Gram operator `A.gramOp M hM` is injective if and only
if `M` is nondegenerate (`M.isotropicPart = ⊥`). -/
theorem AssocHilbert.injective_gramOp_iff_isNondegenerate (A : AssocHilbert H)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) :
    Function.Injective (A.gramOp M hM) ↔ IsNondegenerate M := by
  let U := M.map A.toCarrier.toLinearMap
  have : CompleteSpace U := ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
  rw [isNondegenerate_iff_forall]
  refine ⟨fun hinj x hxM h0 ↦ ?_, fun hnd ↦ ?_⟩
  · let u : U := ⟨A.toCarrier x, Submodule.mem_map_of_mem hxM⟩
    have hu0 : A.gramOp M hM u = 0 := by
      refine ext_inner_right ℂ fun v ↦ ?_
      rw [A.inner_gramOp M hM u v, _root_.inner_zero_left]
      obtain ⟨y, hyM, hyv⟩ := v.2
      have hvy : v.val.val = y :=
        (congrArg AssocHilbert.Carrier.val hyv.symm).trans (A.val_toCarrier y)
      have hux : u.val.val = x := A.val_toCarrier x
      rw [hvy, hux]; exact h0 y hyM
    have hu_eq : u = 0 := hinj (hu0.trans (map_zero _).symm)
    exact (A.val_toCarrier x).symm.trans (congrArg (fun w : U ↦ w.val.val) hu_eq)
  · rw [injective_iff_map_eq_zero]
    intro u hu0
    obtain ⟨x, hxM, hxu⟩ := u.2
    have hux : u.val.val = x :=
      (congrArg AssocHilbert.Carrier.val hxu.symm).trans (A.val_toCarrier x)
    have hx0 : x = 0 := hnd x hxM fun y hyM ↦ by
      let v : U := ⟨A.toCarrier y, Submodule.mem_map_of_mem hyM⟩
      have hinner := A.inner_gramOp M hM u v
      rw [hu0, _root_.inner_zero_left, hux, A.val_toCarrier] at hinner
      exact hinner.symm
    apply Subtype.ext
    rw [← hxu, hx0, map_zero, Submodule.coe_zero]

/-- In any complex Kreĭn space, every finite-dimensional nondegenerate subspace is regular. -/
theorem IsNondegenerate.isRegular_of_finiteDimensional {M : Submodule ℂ H}
    [FiniteDimensional ℂ M] (hnd : IsNondegenerate M) :
    IsRegular M := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  have hM : IsClosed (M : Set H) := M.isClosed_of_finiteDimensional
  have hinj : Function.Injective (A.gramOp M hM) :=
    (A.injective_gramOp_iff_isNondegenerate hM).mpr hnd
  let U := M.map A.toCarrier.toLinearMap
  let invMap : U →ₗ[ℂ] M :=
    { toFun := fun u ↦ ⟨u.val.val, by
        obtain ⟨y, hy, hyu⟩ := u.2
        have : u.val.val = y :=
          (congrArg AssocHilbert.Carrier.val hyu.symm).trans (A.val_toCarrier y)
        rwa [this]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinv_inj : Function.Injective invMap := fun a b hab ↦
    Subtype.ext (AssocHilbert.Carrier.ext (congrArg Subtype.val hab))
  have : FiniteDimensional ℂ U := FiniteDimensional.of_injective invMap hinv_inj
  have hsurj : Function.Surjective (A.gramOp M hM).toLinearMap :=
    LinearMap.surjective_of_injective hinj
  exact (A.isRegular_iff_bijective_gramOp hM).mpr ⟨hinj, hsurj⟩

/-- **Gheondea's Regularity Criterion** (Gheondea 2022, Proposition 3.1.8). In a complex
Pontryagin space, every closed nondegenerate subspace is regular. -/
theorem IsPontryaginSpace.isRegular_of_isClosed_isNondegenerate (hH : IsPontryaginSpace H)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) (hnd : IsNondegenerate M) :
    IsRegular M := by
  obtain ⟨A, hpos | hneg⟩ := hH
  · let U := M.map A.toCarrier.toLinearMap
    have : CompleteSpace U := ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
    have hinj : Function.Injective (A.gramOp M hM) :=
      (A.injective_gramOp_iff_isNondegenerate hM).mpr hnd
    have hadj_sub (u : U) : U.subtypeL.adjoint (U.subtypeL u) = u :=
      ext_inner_right ℂ fun v ↦ by rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    have hGu (u : U) : A.gramOp M hM u = U.subtypeL.adjoint (A.symmetryCLM (U.subtypeL u)) := by
      rw [A.gramOp_def M hM]; rfl
    let hposMap : U →ₗ[ℂ] A.posSubspace :=
      A.posProjCompLinear (A.toCarrier.symm.toLinearMap.comp U.subtype)
    let gposMap : A.posSubspace →ₗ[ℂ] U :=
      (2 : ℂ) • (U.subtypeL.adjoint.toLinearMap.comp
        (A.toCarrier.toLinearMap.comp A.posSubspace.subtype))
    let Kpos : U →ₗ[ℂ] U := gposMap.comp hposMap
    have : FiniteDimensional ℂ (LinearMap.range Kpos) :=
      finiteDimensional_range_comp gposMap hposMap
    have hG_eq : -(A.gramOp M hM).toLinearMap = LinearMap.id (R := ℂ) (M := U) - Kpos := by
      ext1 u
      simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, LinearMap.sub_apply,
        LinearMap.id_apply, hGu u]
      have hsub : A.toCarrier (U.subtypeL u).val = U.subtypeL u := by
        ext; exact A.val_toCarrier _
      have hsym : A.symmetryCLM (U.subtypeL u) =
          (2 : ℂ) • A.toCarrier (A.posProj u.val.val) - U.subtypeL u := by
        rw [A.symmetryCLM_apply, A.symmetry_eq_two_smul_posProj_sub, map_sub, map_smul, hsub]; rfl
      have hKpos : Kpos u =
          (2 : ℂ) • U.subtypeL.adjoint (A.toCarrier (A.posProj u.val.val)) := by
        have hc : ((hposMap u : A.posSubspace) : H) = A.posProj u.val.val := by
          change A.posProj (A.toCarrier.symm u.val) = A.posProj u.val.val
          rw [A.toCarrier_symm_apply]
        change (2 : ℂ) • U.subtypeL.adjoint (A.toCarrier ((hposMap u : A.posSubspace) : H)) = _
        rw [hc]
      rw [hsym, map_sub, map_smul, hadj_sub, neg_sub, hKpos]
    have hinj_neg : Function.Injective (LinearMap.id (R := ℂ) (M := U) - Kpos) := by
      rw [← hG_eq]
      intro a b hab
      exact hinj (neg_inj.mp hab)
    have hsurj_neg : Function.Surjective (LinearMap.id (R := ℂ) (M := U) - Kpos) :=
      surjective_sub_of_finiteDimensional_range Kpos hinj_neg
    rw [← hG_eq] at hsurj_neg
    refine (A.isRegular_iff_bijective_gramOp hM).mpr ⟨hinj, fun y ↦ ?_⟩
    obtain ⟨u, hu⟩ := hsurj_neg (-y)
    exact ⟨u, by simpa using hu⟩
  · let U := M.map A.toCarrier.toLinearMap
    have : CompleteSpace U := ((A.isClosed_map_toCarrier_iff M).mpr hM).completeSpace_coe
    have hinj : Function.Injective (A.gramOp M hM) :=
      (A.injective_gramOp_iff_isNondegenerate hM).mpr hnd
    have hadj_sub (u : U) : U.subtypeL.adjoint (U.subtypeL u) = u :=
      ext_inner_right ℂ fun v ↦ by rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    have hGu (u : U) : A.gramOp M hM u = U.subtypeL.adjoint (A.symmetryCLM (U.subtypeL u)) := by
      rw [A.gramOp_def M hM]; rfl
    let hnegMap : U →ₗ[ℂ] A.negSubspace :=
      A.negProjCompLinear (A.toCarrier.symm.toLinearMap.comp U.subtype)
    let gnegMap : A.negSubspace →ₗ[ℂ] U :=
      (2 : ℂ) • (U.subtypeL.adjoint.toLinearMap.comp
        (A.toCarrier.toLinearMap.comp A.negSubspace.subtype))
    let Kneg : U →ₗ[ℂ] U := gnegMap.comp hnegMap
    have : FiniteDimensional ℂ (LinearMap.range Kneg) :=
      finiteDimensional_range_comp gnegMap hnegMap
    have hG_eq : (A.gramOp M hM).toLinearMap = LinearMap.id (R := ℂ) (M := U) - Kneg := by
      ext1 u
      simp only [ContinuousLinearMap.coe_coe, LinearMap.sub_apply, LinearMap.id_apply, hGu u]
      have hsub : A.toCarrier (U.subtypeL u).val = U.subtypeL u := by
        ext; exact A.val_toCarrier _
      have hsym : A.symmetryCLM (U.subtypeL u) =
          U.subtypeL u - (2 : ℂ) • A.toCarrier (A.negProj u.val.val) := by
        rw [A.symmetryCLM_apply, A.symmetry_eq_sub_two_smul_negProj, map_sub, map_smul, hsub]; rfl
      have hKneg : Kneg u =
          (2 : ℂ) • U.subtypeL.adjoint (A.toCarrier (A.negProj u.val.val)) := by
        have hc : ((hnegMap u : A.negSubspace) : H) = A.negProj u.val.val := by
          change A.negProj (A.toCarrier.symm u.val) = A.negProj u.val.val
          rw [A.toCarrier_symm_apply]
        change (2 : ℂ) • U.subtypeL.adjoint (A.toCarrier ((hnegMap u : A.negSubspace) : H)) = _
        rw [hc]
      rw [hsym, map_sub, map_smul, hadj_sub, hKneg]
    have hinj_sub : Function.Injective (LinearMap.id (R := ℂ) (M := U) - Kneg) := hG_eq ▸ hinj
    have hsurj : Function.Surjective (A.gramOp M hM) := by
      change Function.Surjective (A.gramOp M hM).toLinearMap
      rw [hG_eq]
      exact surjective_sub_of_finiteDimensional_range Kneg hinj_sub
    exact (A.isRegular_iff_bijective_gramOp hM).mpr ⟨hinj, hsurj⟩

/-- In a Pontryagin space, a subspace is regular if and only if it is closed and nondegenerate. -/
theorem IsPontryaginSpace.isRegular_iff_isClosed_and_isNondegenerate (hH : IsPontryaginSpace H)
    {M : Submodule ℂ H} :
    IsRegular M ↔ IsClosed (M : Set H) ∧ IsNondegenerate M :=
  ⟨fun h ↦ ⟨h.isClosed, h.isNondegenerate⟩,
    fun ⟨hc, hnd⟩ ↦ hH.isRegular_of_isClosed_isNondegenerate hc hnd⟩

/-- In a Pontryagin space, every closed strictly positive subspace is uniformly positive. -/
theorem IsPontryaginSpace.isUniformlyPositive_of_isClosed_isStrictlyPositiveSubspace
    (hH : IsPontryaginSpace H) {M : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (hpos : IsStrictlyPositiveSubspace M) :
    IsUniformlyPositive M := by
  have hreg : IsRegular M := hH.isRegular_of_isClosed_isNondegenerate hM hpos.isNondegenerate
  obtain ⟨Mpos, Mneg, _, _, hup, hun, _, _, hsup⟩ := hreg.exists_uniformlyDefinite_decomposition
  have hneg_bot : Mneg = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    by_contra hx0
    have hxM : x ∈ M := hsup ▸ Submodule.mem_sup_right hx
    exact absurd (isStrictlyPositiveSubspace_iff.mp hpos x hxM hx0)
      (not_lt.mpr (isStrictlyNegativeSubspace_iff.mp hun.isStrictlyNegativeSubspace x hx hx0).le)
  rw [← hsup, hneg_bot, sup_bot_eq]
  exact hup

/-- In a Pontryagin space, every closed strictly negative subspace is uniformly negative. -/
theorem IsPontryaginSpace.isUniformlyNegative_of_isClosed_isStrictlyNegativeSubspace
    (hH : IsPontryaginSpace H) {M : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (hneg : IsStrictlyNegativeSubspace M) :
    IsUniformlyNegative M := by
  have hreg : IsRegular M := hH.isRegular_of_isClosed_isNondegenerate hM hneg.isNondegenerate
  obtain ⟨Mpos, Mneg, _, _, hup, hun, _, _, hsup⟩ := hreg.exists_uniformlyDefinite_decomposition
  have hpos_bot : Mpos = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    by_contra hx0
    have hxM : x ∈ M := hsup ▸ Submodule.mem_sup_left hx
    exact absurd (isStrictlyPositiveSubspace_iff.mp hup.isStrictlyPositiveSubspace x hx hx0)
      (not_lt.mpr (isStrictlyNegativeSubspace_iff.mp hneg x hxM hx0).le)
  rw [← hsup, hpos_bot, bot_sup_eq]
  exact hun

end GheondeaRegularity

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

private theorem witness_pontryagin_indefinite_infiniteDimensional :
    let _ := ofProd ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
    IsPontryaginSpace (WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ¬ IsPositiveSubspace (⊤ : Submodule ℂ (WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2))) ∧
      ¬ IsNegativeSubspace (⊤ : Submodule ℂ (WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2))) ∧
      ¬ FiniteDimensional ℂ (WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let L2 := lp (fun _ : ℕ ↦ ℂ) 2
  let _ := ofProd ℂ L2
  let P := WithLp 2 (ℂ × L2)
  let e : ℕ → L2 := fun n ↦ lp.single 2 n (1 : ℂ)
  have he_ortho (m n : ℕ) : ⟪e m, e n⟫_ℂ = if m = n then 1 else 0 := by
    rw [lp.inner_single_left]; by_cases h : m = n
    · subst h; simp [e]
    · have h0 : e n m = 0 := lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n 1 h
      simp [h0, h]
  have he0 : ⟪e 0, e 0⟫_ℂ = 1 := by simpa using he_ortho 0 0
  refine ⟨(isPontryaginSpace_ofProd_iff ℂ L2).mpr (Or.inl inferInstance), ?_, ?_, ?_⟩
  · intro hpos
    have hy := isPositiveSubspace_iff.mp hpos (WithLp.toLp 2 ((0 : ℂ), e 0)) trivial
    rw [ofProd_kreinInner] at hy
    change 0 ≤ (⟪(0 : ℂ), (0 : ℂ)⟫_ℂ - ⟪e 0, e 0⟫_ℂ).re at hy
    rw [he0, _root_.inner_zero_left, zero_sub] at hy
    norm_num at hy
  · intro hneg
    have hx := isNegativeSubspace_iff.mp hneg (WithLp.toLp 2 ((1 : ℂ), (0 : L2))) trivial
    rw [ofProd_kreinInner] at hx
    change (⟪(1 : ℂ), (1 : ℂ)⟫_ℂ - ⟪(0 : L2), (0 : L2)⟫_ℂ).re ≤ 0 at hx
    rw [_root_.inner_zero_left, sub_zero] at hx
    norm_num at hx
  · intro hfin
    let f : ℕ → P := fun n ↦ WithLp.toLp 2 ((0 : ℂ), e n)
    have hli : LinearIndependent ℂ f := linearIndependent_iff'.mpr fun s g hg i hi ↦ by
      have hsnd : ∑ j ∈ s, g j • e j = 0 := by
        have h1 := congrArg (WithLp.sndL 2 ℂ ℂ L2) hg
        rw [map_zero, map_sum] at h1
        simpa [f] using h1
      have hinner : ⟪e i, ∑ j ∈ s, g j • e j⟫_ℂ = 0 := by rw [hsnd, inner_zero_right]
      rw [inner_sum] at hinner
      have hsimp (j : ℕ) : ⟪e i, g j • e j⟫_ℂ = if i = j then g j else 0 := by
        rw [inner_smul_right, he_ortho]; split_ifs <;> ring
      simp_rw [hsimp] at hinner
      simpa [hi] using hinner
    have hlt := hli.lt_aleph0_of_finiteDimensional
    rw [Cardinal.mk_nat] at hlt
    exact lt_irrefl _ hlt

private theorem witness_not_isPontryaginSpace_lp_prod :
    let _ := ofProd (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)
    ¬ IsPontryaginSpace (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let L2 := lp (fun _ : ℕ ↦ ℂ) 2
  let _ := ofProd L2 L2
  let A := ofProdAssocHilbert L2 L2
  let e : ℕ → L2 := fun n ↦ lp.single 2 n (1 : ℂ)
  have he_ortho (m n : ℕ) : ⟪e m, e n⟫_ℂ = if m = n then 1 else 0 := by
    rw [lp.inner_single_left]; by_cases h : m = n
    · subst h; simp [e]
    · have h0 : e n m = 0 := lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n 1 h
      simp [h0, h]
  have not_fd {M : Submodule ℂ (WithLp 2 (L2 × L2))} (f : ℕ → M)
      (hf : ∀ m n, A.inner (f m : WithLp 2 (L2 × L2)) (f n : WithLp 2 (L2 × L2)) =
        if m = n then 1 else 0) : ¬ FiniteDimensional ℂ M := fun _ ↦ by
    have hli : LinearIndependent ℂ f := linearIndependent_iff'.mpr fun s g hg i hi ↦ by
      have h0 : A.inner (f i : WithLp 2 (L2 × L2))
          (∑ j ∈ s, g j • (f j : WithLp 2 (L2 × L2))) = 0 := by
        have hval : (∑ j ∈ s, g j • (f j : WithLp 2 (L2 × L2))) = 0 := by
          simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hg
        rw [hval, A.inner_zero_right]
      have hsum (t : Finset ℕ) : A.inner (f i : WithLp 2 (L2 × L2))
          (∑ j ∈ t, g j • (f j : WithLp 2 (L2 × L2))) =
          ∑ j ∈ t, g j * A.inner (f i : WithLp 2 (L2 × L2)) (f j : WithLp 2 (L2 × L2)) := by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, A.inner_add_right, A.inner_smul_right, ih]
      rw [hsum s] at h0; simpa [hf, hi] using h0
    have hlt := hli.lt_aleph0_of_finiteDimensional
    rw [Cardinal.mk_nat] at hlt; exact lt_irrefl _ hlt
  have hinner_prod (x y : WithLp 2 (L2 × L2)) :
      A.inner x y = ⟪x.fst, y.fst⟫_ℂ + ⟪x.snd, y.snd⟫_ℂ := by
    rw [AssocHilbert.inner_def, AssocHilbert.Carrier.inner_eq, A.val_toCarrier, A.val_toCarrier]
    exact WithLp.prod_inner_apply x y
  have hnpos : ¬ FiniteDimensional ℂ A.posSubspace := not_fd
      (fun n ↦ ⟨WithLp.toLp 2 (e n, 0), A.mem_posSubspace_iff.mpr <| by
        change prodSymmetry L2 L2 (WithLp.toLp 2 (e n, 0)) = WithLp.toLp 2 (e n, 0)
        rw [prodSymmetry_apply]; simp⟩) fun m n ↦ by
    rw [hinner_prod]; simpa using he_ortho m n
  have hnneg : ¬ FiniteDimensional ℂ A.negSubspace := not_fd
      (fun n ↦ ⟨WithLp.toLp 2 (0, e n), A.mem_negSubspace_iff.mpr <| by
        change prodSymmetry L2 L2 (WithLp.toLp 2 (0, e n)) = -WithLp.toLp 2 (0, e n)
        rw [prodSymmetry_apply]; apply WithLp.ofLp_injective 2; simp⟩) fun m n ↦ by
    rw [hinner_prod]; simpa using he_ortho m n
  exact fun hP ↦ (IsPontryaginSpace.iff_forall_assocHilbert.mp hP A).elim hnpos hnneg

end Witnesses

end KreinSpace

end PaperLib
