/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ChevalleyExtract
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.BigCell.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.Basic
import TauCeti.Algebra.TensorProduct.Ideal
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree
import TauCeti.RingTheory.TensorProduct.PointSeparation
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Open Big-Cell Coordinate Isomorphism for Chevalley Group Schemes

For every valid Dynkin type `t` and every Chevalley datum `D : t.ChevalleyDatum ht`, this module
establishes the integral open big-cell isomorphism over `ℤ`:

```text
Localization.Away (chevalleyBigCellDenom D) ≃ₐ[ℤ] ChevalleyBigCellCoord t
```

where `ChevalleyBigCellCoord t = MvPolynomial (Fin t.numRoots) ℤ ⊗[ℤ]
MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ))` is the coordinate ring of the product
`U⁻ × T_D × U⁺ ≅ 𝔸^{|Φ|} × 𝔾ₘ^r`, and `chevalleyBigCellDenom D` is the product
of leading weight-block minors on `chevalleyHopfAlg D`.

## Main declarations

- `AlgebraicGeometry.Parahoric.chevalleyMatrix`, `chevalleyBigCellDenom`,
  `map_chevalleyMatrix_of_point`, `eval_chevalleyBigCellDenom_of_point`: the generic matrix on
  `chevalleyHopfAlg D`, its leading weight-block minor product `Δ`, and their pointwise evaluations.
- `AlgebraicGeometry.Parahoric.ChevalleyBigCellCoord`, `chevalleyIntDeg`,
  `chevalleyIntDeg_pos_of_posRoot`, `chevalleyIntDeg_neg_of_negRoot`: the integral coordinate ring
  of `U⁻ × T_D × U⁺` and the integer root-degree functional used to order unipotent factors.
- `AlgebraicGeometry.Parahoric.chevalleyBigCellTorusUnits`, `chevalleyBigCellNegUniv`,
  `chevalleyBigCellPosUniv`, `chevalleyBigCellUniv`, `chevalleyBigCellRawMap`,
  `isUnit_chevalleyBigCellRawMap_denom`, `chevalleyBigCellMap`: the universal big-cell point and
  induced localized algebra homomorphism.
- `AlgebraicGeometry.Parahoric.chevalleyBigCellMap_surjective`,
  `chevalleyBigCellRawMap_injective`, `chevalleyBigCellMap_injective`,
  `chevalleyBigCellAlgEquiv`, `chevalleyBigCellAlgEquiv_toAlgHom`: surjectivity, injectivity via
  `ℚ`-density, and the resulting `ℤ`-algebra equivalence.
-/

public section

open Multiplicative OrderDual TensorProduct TauCeti TauCeti.DynkinType
open TauCeti.UniversalEnvelopingAlgebra

namespace AlgebraicGeometry.Parahoric

universe v

variable {t : DynkinType} {ht : t.Valid}

/-! ### 1. Generic Matrix, Denominator, and Universal Big-Cell Point -/

/-- The generic matrix of `D` in `chevalleyHopfAlg D`. -/
noncomputable def chevalleyMatrix (D : t.ChevalleyDatum ht) :
    Matrix (Fin D.dim) (Fin D.dim) (chevalleyHopfAlg D) :=
  (GeneralLinear.genericMatrix ℤ D.dim).map
    (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra ℤ D.dim)
      (chevalleyDefiningIdeal D)).hom.toAlgHom

/-- The big-cell denominator `Δ ∈ chevalleyHopfAlg D`: the product of the leading weight-block
minors of `chevalleyMatrix D`. -/
noncomputable def chevalleyBigCellDenom (D : t.ChevalleyDatum ht) : chevalleyHopfAlg D :=
  MvPolynomial.aeval (Function.uncurry (fun r s => chevalleyMatrix D r s))
    (GeneralLinear.blockBigCellDenominator ℤ (chevalleyWeightRank D))

/-- Evaluating `chevalleyMatrix D` at the character of `g : D.points A` recovers `g` as a
matrix. -/
theorem map_chevalleyMatrix_of_point (D : t.ChevalleyDatum ht) {A : Type v} [CommRing A]
    (g : D.points A) :
    (chevalleyMatrix D).map
      ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv =
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) := by
  ext r s
  have hq := GeneralLinear.IntegralPointsPresentation.quotientPointsHom_mulEquiv_symm
    (D.pointsPresentation (CommAlgCat.of ℤ A)) g
  have hmat := congrArg (fun p => ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim p :
    Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) r s) hq
  rw [MulEquiv.apply_symm_apply] at hmat
  rw [← hmat]
  simp only [chevalleyMatrix, Matrix.map_apply]
  rw [GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply,
    ← GeneralLinear.genericMatrix_apply, CommHopfAlgCat.quotientPointsHom_apply_apply]
  rfl

/-- Evaluating `chevalleyBigCellDenom D` at `g : D.points A` gives the product of leading
weight-block minors of `g`. -/
theorem eval_chevalleyBigCellDenom_of_point (D : t.ChevalleyDatum ht) {A : Type v} [CommRing A]
    (g : D.points A) :
    ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv
      (chevalleyBigCellDenom D) =
      ∏ i : Fin D.dim,
        (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A).toSquareBlockProp
          fun j => chevalleyWeightRank D j ≤ chevalleyWeightRank D i).det := by
  let φ := ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv
  change φ (chevalleyBigCellDenom D) = _
  rw [chevalleyBigCellDenom, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hfun : (⇑φ ∘ Function.uncurry (fun r s => chevalleyMatrix D r s)) =
      Function.uncurry (fun r s => ((chevalleyMatrix D).map φ) r s) := by
    ext ⟨r, s⟩; rfl
  change MvPolynomial.aeval (⇑φ ∘ Function.uncurry (fun r s => chevalleyMatrix D r s)) _ = _
  rw [hfun, map_chevalleyMatrix_of_point]
  exact GeneralLinear.aeval_blockBigCellDenominator _

/-- The integral coordinate ring `ℤ[X_γ] ⊗ ℤ[T_1^{±1}, ..., T_r^{±1}]` of the big cell
`U⁻ × T_D × U⁺`. -/
abbrev ChevalleyBigCellCoord (t : DynkinType) : Type :=
  MvPolynomial (Fin t.numRoots) ℤ ⊗[ℤ]
    MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ))

/-- Common denominator of `t.weightDegree ht` on the standard basis of `Fin t.rank → ℤ`. -/
private noncomputable def weightDegreeCommonDen (t : DynkinType) (ht : t.Valid) : ℕ :=
  ∏ j : Fin t.rank, (t.weightDegree ht (Pi.single (M := fun _ => ℤ) j (1 : ℤ))).den

private theorem weightDegreeCommonDen_pos (t : DynkinType) (ht : t.Valid) :
    0 < weightDegreeCommonDen t ht :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

/-- Canonical positive integer root-degree functional on `Fin t.rank → ℤ`, obtained by clearing
denominators in `t.weightDegree ht`. -/
noncomputable def chevalleyIntDeg (t : DynkinType) (ht : t.Valid) :
    (Fin t.rank → ℤ) →+ ℤ where
  toFun μ := ∑ j : Fin t.rank,
    μ j * (((weightDegreeCommonDen t ht /
      (t.weightDegree ht (Pi.single (M := fun _ => ℤ) j (1 : ℤ))).den : ℕ) : ℤ) *
      (t.weightDegree ht (Pi.single (M := fun _ => ℤ) j (1 : ℤ))).num)
  map_zero' := by simp
  map_add' μ ν := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem intCast_chevalleyIntDeg (t : DynkinType) (ht : t.Valid) (μ : Fin t.rank → ℤ) :
    (chevalleyIntDeg t ht μ : ℚ) =
      (weightDegreeCommonDen t ht : ℚ) * t.weightDegree ht μ := by
  have hμ : μ = ∑ j : Fin t.rank, μ j • Pi.single (M := fun _ => ℤ) j (1 : ℤ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hμ, map_sum]
  rw [Finset.mul_sum]
  dsimp only [chevalleyIntDeg, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  let q := t.weightDegree ht (Pi.single (M := fun _ => ℤ) j (1 : ℤ))
  have hdvd : q.den ∣ weightDegreeCommonDen t ht :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hmul_den : ((weightDegreeCommonDen t ht / q.den : ℕ) : ℚ) * (q.den : ℚ) =
      (weightDegreeCommonDen t ht : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hnum : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
  calc (μ j : ℚ) * (((weightDegreeCommonDen t ht / q.den : ℕ) : ℚ) * (q.num : ℚ))
      = (μ j : ℚ) *
          (((weightDegreeCommonDen t ht / q.den : ℕ) : ℚ) * (q.den : ℚ) * q) := by
        rw [hnum]; ring
    _ = (weightDegreeCommonDen t ht : ℚ) * ((μ j : ℚ) * q) := by rw [hmul_den]; ring

/-- `chevalleyIntDeg t ht` is strictly positive on every positive root of `t`. -/
theorem chevalleyIntDeg_pos_of_posRoot (t : DynkinType) (ht : t.Valid) {γ : Fin t.numRoots}
    (hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    0 < chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ) := by
  have hq : (0 : ℚ) < (chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ) : ℚ) := by
    rw [intCast_chevalleyIntDeg]
    exact mul_pos (Nat.cast_pos.mpr (weightDegreeCommonDen_pos t ht))
      (t.weightDegree_root_pos ht hγ)
  exact_mod_cast hq

/-- `chevalleyIntDeg t ht` is strictly negative on every negative root of `t`. -/
theorem chevalleyIntDeg_neg_of_negRoot (t : DynkinType) (ht : t.Valid) {γ : Fin t.numRoots}
    (hγ : γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ) < 0 := by
  have hq : (chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ) : ℚ) < 0 := by
    rw [intCast_chevalleyIntDeg]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (weightDegreeCommonDen_pos t ht))
      (t.weightDegree_root_neg ht hγ)
  exact_mod_cast hq

/-- Sorted `Nodup` list of all positive roots of `t`, ordered by nondecreasing `chevalleyIntDeg`. -/
private noncomputable def sortedPosRoots (t : DynkinType) (ht : t.Valid) : List (Fin t.numRoots) :=
  (posRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)).toList.insertionSort
    fun γ₁ γ₂ => chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₁) ≤
      chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₂)

private theorem sortedPosRoots_nodup (t : DynkinType) (ht : t.Valid) :
    (sortedPosRoots t ht).Nodup := by
  unfold sortedPosRoots
  rw [List.Perm.nodup_iff (List.perm_insertionSort _ _)]
  exact Finset.nodup_toList _

private theorem mem_sortedPosRoots (t : DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) :
    γ ∈ sortedPosRoots t ht ↔
      γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  unfold sortedPosRoots
  rw [List.mem_insertionSort, Finset.mem_toList, mem_posRootsFinset]

private theorem sortedPosRoots_pairwise (t : DynkinType) (ht : t.Valid) :
    (sortedPosRoots t ht).Pairwise fun γ₁ γ₂ =>
      chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₁) ≤
        chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₂) :=
  List.pairwise_insertionSort _ _

/-- Sorted `Nodup` list of all negative roots of `t`, ordered by nondecreasing
`-chevalleyIntDeg`. -/
private noncomputable def sortedNegRoots (t : DynkinType) (ht : t.Valid) : List (Fin t.numRoots) :=
  (negRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)).toList.insertionSort
    fun γ₁ γ₂ => -chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₁) ≤
      -chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₂)

private theorem sortedNegRoots_nodup (t : DynkinType) (ht : t.Valid) :
    (sortedNegRoots t ht).Nodup := by
  unfold sortedNegRoots
  rw [List.Perm.nodup_iff (List.perm_insertionSort _ _)]
  exact Finset.nodup_toList _

private theorem mem_sortedNegRoots (t : DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) :
    γ ∈ sortedNegRoots t ht ↔
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  unfold sortedNegRoots
  rw [List.mem_insertionSort, Finset.mem_toList, mem_negRootsFinset]

private theorem sortedNegRoots_pairwise (t : DynkinType) (ht : t.Valid) :
    (sortedNegRoots t ht).Pairwise fun γ₁ γ₂ =>
      -chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₁) ≤
        -chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₂) :=
  List.pairwise_insertionSort _ _

/-- The universal torus coordinates in `ChevalleyBigCellCoord t`. -/
noncomputable def chevalleyBigCellTorusUnits (t : DynkinType) (i : Fin t.rank) :
    (ChevalleyBigCellCoord t)ˣ :=
  { val := 1 ⊗ₜ[ℤ] MonoidAlgebra.single (ofAdd (Finsupp.single i (1 : ℤ))) (1 : ℤ)
    inv := 1 ⊗ₜ[ℤ] MonoidAlgebra.single (ofAdd (Finsupp.single i (-1 : ℤ))) (1 : ℤ)
    val_inv := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, MonoidAlgebra.single_mul_single,
        mul_one, ← ofAdd_add, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero,
        ofAdd_zero]
      rfl
    inv_val := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, MonoidAlgebra.single_mul_single,
        mul_one, ← ofAdd_add, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero,
        ofAdd_zero]
      rfl }

/-- The universal negative unipotent point in `D.points (ChevalleyBigCellCoord t)`. -/
noncomputable def chevalleyBigCellNegUniv (D : t.ChevalleyDatum ht) :
    D.points (ChevalleyBigCellCoord t) :=
  ((sortedNegRoots t ht).map fun γ =>
    D.rootSubgroupPoints γ (ChevalleyBigCellCoord t)
      (ofAdd (MvPolynomial.X γ ⊗ₜ[ℤ]
        (1 : MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ)))))).prod

/-- The universal positive unipotent point in `D.points (ChevalleyBigCellCoord t)`. -/
noncomputable def chevalleyBigCellPosUniv (D : t.ChevalleyDatum ht) :
    D.points (ChevalleyBigCellCoord t) :=
  ((sortedPosRoots t ht).map fun γ =>
    D.rootSubgroupPoints γ (ChevalleyBigCellCoord t)
      (ofAdd (MvPolynomial.X γ ⊗ₜ[ℤ]
        (1 : MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ)))))).prod

/-- The universal big-cell point `Ω_univ = u⁻_univ * t_univ * u⁺_univ`. -/
noncomputable def chevalleyBigCellUniv (D : t.ChevalleyDatum ht) :
    D.points (ChevalleyBigCellCoord t) :=
  chevalleyBigCellNegUniv D *
    D.torusPoints (ChevalleyBigCellCoord t) (chevalleyBigCellTorusUnits t) *
    chevalleyBigCellPosUniv D

/-- Definitional factorization of `chevalleyBigCellUniv D` into negative unipotent, torus, and
positive unipotent factors. -/
theorem chevalleyBigCellUniv_eq (D : t.ChevalleyDatum ht) :
    chevalleyBigCellUniv D =
      chevalleyBigCellNegUniv D *
        D.torusPoints (ChevalleyBigCellCoord t) (chevalleyBigCellTorusUnits t) *
        chevalleyBigCellPosUniv D := by rfl

/-- The universal negative unipotent point `chevalleyBigCellNegUniv D` lies in
`chevalleyNegPoints D (ChevalleyBigCellCoord t)`. -/
theorem chevalleyBigCellNegUniv_mem (D : t.ChevalleyDatum ht) :
    chevalleyBigCellNegUniv D ∈ chevalleyNegPoints D (ChevalleyBigCellCoord t) := by
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨γ, hγ, rfl⟩ := hx
  exact rootSubgroupPoints_mem_chevalleyNegPoints D _ ((mem_sortedNegRoots t ht γ).mp hγ) _

/-- The universal positive unipotent point `chevalleyBigCellPosUniv D` lies in
`D.positivePoints (ChevalleyBigCellCoord t)`. -/
theorem chevalleyBigCellPosUniv_mem (D : t.ChevalleyDatum ht) :
    chevalleyBigCellPosUniv D ∈ D.positivePoints (ChevalleyBigCellCoord t) := by
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨γ, hγ, rfl⟩ := hx
  exact D.rootSubgroupPoints_mem_positivePoints _ ((mem_sortedPosRoots t ht γ).mp hγ) _

/-- Raw coordinate homomorphism `O(G_D, ℤ) →ₐ[ℤ] ChevalleyBigCellCoord t` attached to the
universal big-cell point `Ω_univ`. -/
noncomputable def chevalleyBigCellRawMap (D : t.ChevalleyDatum ht) :
    chevalleyHopfAlg D →ₐ[ℤ] ChevalleyBigCellCoord t :=
  ((D.pointsPresentation (CommAlgCat.of ℤ (ChevalleyBigCellCoord t))).mulEquiv.symm
    (chevalleyBigCellUniv D)).ofConv

/-- Definitional evaluation formula for `chevalleyBigCellRawMap D`. -/
theorem chevalleyBigCellRawMap_apply (D : t.ChevalleyDatum ht) (x : chevalleyHopfAlg D) :
    chevalleyBigCellRawMap D x =
      ((D.pointsPresentation (CommAlgCat.of ℤ (ChevalleyBigCellCoord t))).mulEquiv.symm
        (chevalleyBigCellUniv D)).ofConv x := by rfl

/-- The image of `chevalleyBigCellDenom D` under `chevalleyBigCellRawMap D` is a unit. -/
theorem isUnit_chevalleyBigCellRawMap_denom (D : t.ChevalleyDatum ht) :
    IsUnit (chevalleyBigCellRawMap D (chevalleyBigCellDenom D)) := by
  have hev := eval_chevalleyBigCellDenom_of_point D (chevalleyBigCellUniv D)
  change chevalleyBigCellRawMap D (chevalleyBigCellDenom D) = _ at hev
  rw [hev, IsUnit.prod_univ_iff]
  have hLDU : ∃ L M U : Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t),
      L.BlockUnitriangular (toDual ∘ chevalleyWeightRank D) ∧
      M.BlockTriangular (chevalleyWeightRank D) ∧
      M.BlockTriangular (toDual ∘ chevalleyWeightRank D) ∧
      U.BlockUnitriangular (chevalleyWeightRank D) ∧
      IsUnit M.det ∧
      ((chevalleyBigCellUniv D : Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t)) :
        Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t)) = L * M * U := by
    refine ⟨((chevalleyBigCellNegUniv D :
        Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t)) :
        Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t)),
      ((D.torusPoints (ChevalleyBigCellCoord t) (chevalleyBigCellTorusUnits t) :
        Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t)) :
        Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t)),
      ((chevalleyBigCellPosUniv D :
        Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t)) :
        Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t)),
      blockUnitriangular_chevalleyNegPoints D _ (chevalleyBigCellNegUniv_mem D),
      (blockTriangular_torusPoints D _ (chevalleyBigCellTorusUnits t)).1,
      (blockTriangular_torusPoints D _ (chevalleyBigCellTorusUnits t)).2,
      blockUnitriangular_positivePoints D _ (chevalleyBigCellPosUniv_mem D),
      ⟨Matrix.GeneralLinearGroup.det
        (D.torusPoints (ChevalleyBigCellCoord t) (chevalleyBigCellTorusUnits t) :
          Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t)), rfl⟩, ?_⟩
    simp [chevalleyBigCellUniv]
  exact (Matrix.exists_blockLDU_iff _).mpr hLDU

/-- The localized big-cell algebra homomorphism
`Localization.Away (chevalleyBigCellDenom D) →ₐ[ℤ] ChevalleyBigCellCoord t`. -/
noncomputable def chevalleyBigCellMap (D : t.ChevalleyDatum ht) :
    Localization.Away (chevalleyBigCellDenom D) →ₐ[ℤ] ChevalleyBigCellCoord t :=
  IsLocalization.Away.liftAlgHom (chevalleyBigCellDenom D)
    (f := chevalleyBigCellRawMap D) (isUnit_chevalleyBigCellRawMap_denom D)

/-- On the image of `chevalleyHopfAlg D`, `chevalleyBigCellMap D` agrees with
`chevalleyBigCellRawMap D`. -/
@[simp]
theorem chevalleyBigCellMap_algebraMap (D : t.ChevalleyDatum ht) (x : chevalleyHopfAlg D) :
    chevalleyBigCellMap D (algebraMap (chevalleyHopfAlg D) _ x) =
      chevalleyBigCellRawMap D x := by
  simp [chevalleyBigCellMap]

/-! ### 2. Surjectivity of `chevalleyBigCellMap` -/

/-- **Surjectivity of the integral big-cell map over `ℤ`.** -/
theorem chevalleyBigCellMap_surjective (D : t.ChevalleyDatum ht) :
    Function.Surjective (chevalleyBigCellMap D) := by
  let R := chevalleyHopfAlg D
  let L := Localization.Away (chevalleyBigCellDenom D)
  let b := chevalleyWeightRank D
  let S : Subring (ChevalleyBigCellCoord t) := (chevalleyBigCellMap D).range.toSubring
  have hminor_L : ∀ i : Fin D.dim,
      IsUnit (((chevalleyMatrix D).map (algebraMap R L)).toSquareBlockProp
        fun j => b j ≤ b i).det := by
    let fRL : R →ₐ[ℤ] L := IsScalarTower.toAlgHom ℤ R L
    have hprod_eq : ∏ i : Fin D.dim, (((chevalleyMatrix D).map (algebraMap R L)).toSquareBlockProp
        fun j => b j ≤ b i).det = algebraMap R L (chevalleyBigCellDenom D) := by
      rw [← GeneralLinear.aeval_blockBigCellDenominator (R := ℤ) (b := b)
        ((chevalleyMatrix D).map (algebraMap R L))]
      change MvPolynomial.aeval _ _ = fRL (MvPolynomial.aeval
        (Function.uncurry (fun r s => chevalleyMatrix D r s))
        (GeneralLinear.blockBigCellDenominator ℤ b))
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      rfl
    have hu : IsUnit (algebraMap R L (chevalleyBigCellDenom D)) :=
      IsLocalization.Away.algebraMap_isUnit (S := L) (chevalleyBigCellDenom D)
    rw [← hprod_eq] at hu
    exact IsUnit.prod_univ_iff.mp hu
  let φL : GeneralLinear.BlockBigCellCoordinateAlgebra ℤ b →ₐ[ℤ] L :=
    GeneralLinear.blockBigCellEval ((chevalleyMatrix D).map (algebraMap R L)) hminor_L
  let M_univ : Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t) :=
    (chevalleyBigCellUniv D : Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t))
  let L_univ : Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t) :=
    (chevalleyBigCellNegUniv D : Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t))
  let D_univ : Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t) :=
    (D.torusPoints (ChevalleyBigCellCoord t) (chevalleyBigCellTorusUnits t) :
      Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t))
  let U_univ : Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t) :=
    (chevalleyBigCellPosUniv D : Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t))
  have hM_eq : ((chevalleyMatrix D).map (algebraMap R L)).map (chevalleyBigCellMap D) = M_univ := by
    rw [Matrix.map_map]
    ext r s
    simp only [Matrix.map_apply, Function.comp_apply]
    rw [chevalleyBigCellMap_algebraMap]
    exact congrFun (congrFun (map_chevalleyMatrix_of_point D (chevalleyBigCellUniv D)) r) s
  have hminor_univ : ∀ i : Fin D.dim,
      IsUnit (M_univ.toSquareBlockProp fun j => b j ≤ b i).det := by
    intro i
    rw [← hM_eq]
    exact (hminor_L i).det_map_toSquareBlockProp (chevalleyBigCellMap D).toRingHom
  have hcomp : (chevalleyBigCellMap D).comp φL =
      GeneralLinear.blockBigCellEval M_univ hminor_univ := by
    rw [GeneralLinear.comp_blockBigCellEval]
    apply GeneralLinear.blockBigCell_algHom_ext
    rw [GeneralLinear.map_blockBigCellMatrix, GeneralLinear.map_blockBigCellMatrix, hM_eq]
  have hLDU_eq : M_univ = L_univ * D_univ * U_univ := by
    simp [M_univ, L_univ, D_univ, U_univ, chevalleyBigCellUniv]
  have hL_tri := blockUnitriangular_chevalleyNegPoints D _ (chevalleyBigCellNegUniv_mem D)
  have hD_tri₁ := (blockTriangular_torusPoints D _ (chevalleyBigCellTorusUnits t)).1
  have hD_tri₂ := (blockTriangular_torusPoints D _ (chevalleyBigCellTorusUnits t)).2
  have hU_tri := blockUnitriangular_positivePoints D _ (chevalleyBigCellPosUniv_mem D)
  have hneg_mem : ∀ r s : Fin D.dim, L_univ r s ∈ S := by
    have hlow := GeneralLinear.map_blockBigCellLower (R := ℤ) (b := b) M_univ hminor_univ
      (L := L_univ) (D := D_univ) (U := U_univ) hL_tri hD_tri₁ hD_tri₂ hU_tri hLDU_eq
    intro r s
    rw [← hlow, ← hcomp]
    exact ⟨φL (GeneralLinear.blockBigCellLower ℤ b r s), rfl⟩
  have hpos_mem : ∀ r s : Fin D.dim, U_univ r s ∈ S := by
    have hup := GeneralLinear.map_blockBigCellUpper (R := ℤ) (b := b) M_univ hminor_univ
      (L := L_univ) (D := D_univ) (U := U_univ) hL_tri hD_tri₁ hD_tri₂ hU_tri hLDU_eq
    intro r s
    rw [← hup, ← hcomp]
    exact ⟨φL (GeneralLinear.blockBigCellUpper ℤ b r s), rfl⟩
  have hdiag_mem : ∀ j : Fin D.dim, D_univ j j ∈ S := by
    have hd := GeneralLinear.map_blockBigCellDiag (R := ℤ) (b := b) M_univ hminor_univ
      (L := L_univ) (D := D_univ) (U := U_univ) hL_tri hD_tri₁ hD_tri₂ hU_tri hLDU_eq
    intro j
    rw [← hd, ← hcomp]
    exact ⟨φL (GeneralLinear.blockBigCellDiag ℤ b j j), rfl⟩
  have hdiag_inv_mem : ∀ j : Fin D.dim,
      (((D.torusPoints (ChevalleyBigCellCoord t) (chevalleyBigCellTorusUnits t))⁻¹ :
        Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t)) :
        Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t)) j j ∈ S := by
    have hd := GeneralLinear.map_blockBigCellDiag (R := ℤ) (b := b) M_univ hminor_univ
      (L := L_univ) (D := D_univ) (U := U_univ) hL_tri hD_tri₁ hD_tri₂ hU_tri hLDU_eq
    let f := (chevalleyBigCellMap D).comp φL
    let B := GeneralLinear.blockBigCellDiag ℤ b
    have hinv_eq : (((D.torusPoints (ChevalleyBigCellCoord t) (chevalleyBigCellTorusUnits t))⁻¹ :
        Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t)) :
        Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t)) = B⁻¹.map f := by
      have huB : IsUnit B.det := GeneralLinear.isUnit_det_blockBigCellDiag ℤ b
      have hmul : B.map f * B⁻¹.map f = 1 := by
        rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ huB,
          Matrix.map_one f (map_zero f) (map_one f)]
      have hBf : B.map f = D_univ := by rw [← hd, ← hcomp]
      rw [hBf] at hmul
      let gT : Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t) :=
        D.torusPoints (ChevalleyBigCellCoord t) (chevalleyBigCellTorusUnits t)
      have hmul_inv : ((gT⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t)) :
          Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t)) *
          (gT : Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t)) = 1 := by
        change ((gT⁻¹ * gT : Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t)) :
          Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t)) = 1
        rw [inv_mul_cancel]
        rfl
      calc ((gT⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) (ChevalleyBigCellCoord t)) :
            Matrix (Fin D.dim) (Fin D.dim) (ChevalleyBigCellCoord t))
          = ((gT⁻¹ : Matrix.GeneralLinearGroup _ _) : Matrix _ _ _) * 1 :=
            (Matrix.mul_one _).symm
        _ = ((gT⁻¹ : Matrix.GeneralLinearGroup _ _) : Matrix _ _ _) *
              (D_univ * B⁻¹.map f) := by
            rw [hmul]
        _ = (((gT⁻¹ : Matrix.GeneralLinearGroup _ _) : Matrix _ _ _) *
              (gT : Matrix _ _ _)) * B⁻¹.map f := by
            rw [Matrix.mul_assoc]
        _ = 1 * B⁻¹.map f := by rw [hmul_inv]
        _ = B⁻¹.map f := Matrix.one_mul _
    intro j
    rw [hinv_eq]
    exact ⟨φL (B⁻¹ j j), rfl⟩
  let oneT : MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ)) := 1
  have hX_pos : ∀ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht),
      MvPolynomial.X γ ⊗ₜ[ℤ] oneT ∈ S := by
    have hlist := extract_posRoot_coords_mem_subring D S (chevalleyIntDeg t ht)
      (fun γ hγ => chevalleyIntDeg_pos_of_posRoot t ht hγ)
      (sortedPosRoots_nodup t ht)
      (fun γ hγ => (mem_sortedPosRoots t ht γ).mp hγ)
      (sortedPosRoots_pairwise t ht)
      (fun γ => MvPolynomial.X γ ⊗ₜ[ℤ] 1) hpos_mem
    intro γ hγ
    exact hlist γ ((mem_sortedPosRoots t ht γ).mpr hγ)
  have hX_neg : ∀ γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht),
      MvPolynomial.X γ ⊗ₜ[ℤ] oneT ∈ S := by
    have hlist := extract_negRoot_coords_mem_subring D S (chevalleyIntDeg t ht)
      (fun γ hγ => chevalleyIntDeg_neg_of_negRoot t ht hγ)
      (sortedNegRoots_nodup t ht)
      (fun γ hγ => (mem_sortedNegRoots t ht γ).mp hγ)
      (sortedNegRoots_pairwise t ht)
      (fun γ => MvPolynomial.X γ ⊗ₜ[ℤ] 1) hneg_mem
    intro γ hγ
    exact hlist γ ((mem_sortedNegRoots t ht γ).mpr hγ)
  have hX_all : ∀ γ : Fin t.numRoots, MvPolynomial.X γ ⊗ₜ[ℤ] oneT ∈ S := by
    intro γ
    rcases mem_posRoots_or_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) γ with h | h
    · exact hX_pos γ h
    · exact hX_neg γ h
  have hT_all := torusPoints_coords_mem_subring D S (chevalleyBigCellTorusUnits t)
    hdiag_mem hdiag_inv_mem
  intro z
  change z ∈ S
  refine TensorProduct.inductionOn z ?_ (fun x y hx hy => S.add_mem hx hy)
  intro p q
  have hp_mem : p ⊗ₜ[ℤ] oneT ∈ S := by
    refine MvPolynomial.induction_on (motive := fun p => p ⊗ₜ[ℤ] oneT ∈ S) p ?_ ?_ ?_
    · intro a
      have : MvPolynomial.C a ⊗ₜ[ℤ] oneT = (a : ChevalleyBigCellCoord t) := by
        rw [eq_intCast (MvPolynomial.C (R := ℤ) (σ := Fin t.numRoots)) a, ← zsmul_one a,
          ← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def, zsmul_one]
      rw [this]; exact intCast_mem S a
    · intro p₁ p₂ h₁ h₂
      rw [TensorProduct.add_tmul]; exact S.add_mem h₁ h₂
    · intro p₁ γ hp₁
      have hone : oneT = oneT * oneT := (mul_one oneT).symm
      rw [hone, ← Algebra.TensorProduct.tmul_mul_tmul]
      exact S.mul_mem hp₁ (hX_all γ)
  have hq_mem : (1 : MvPolynomial (Fin t.numRoots) ℤ) ⊗ₜ[ℤ] q ∈ S := by
    refine MonoidAlgebra.induction_linear
      (motive := fun q => (1 : MvPolynomial (Fin t.numRoots) ℤ) ⊗ₜ[ℤ] q ∈ S)
      q (by simp [S.zero_mem]) (fun a b ha hb => by
        rw [TensorProduct.tmul_add]; exact S.add_mem ha hb) ?_
    intro m a
    have hsmul : (1 : MvPolynomial (Fin t.numRoots) ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single m a =
        (a : ChevalleyBigCellCoord t) *
          ((1 : MvPolynomial (Fin t.numRoots) ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single m 1) := by
      rw [← zsmul_eq_mul, ← TensorProduct.tmul_smul,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul]
    refine S.mul_mem (intCast_mem S a) ?_
    have hm : m = ofAdd (∑ i : Fin t.rank, Finsupp.single i (toAdd m i)) := by
      rw [Finsupp.univ_sum_single (toAdd m), ofAdd_toAdd]
    rw [hm, ofAdd_sum]
    have hprod : (1 : MvPolynomial (Fin t.numRoots) ℤ) ⊗ₜ[ℤ]
        MonoidAlgebra.single (∏ i : Fin t.rank, ofAdd (Finsupp.single i (toAdd m i))) (1 : ℤ) =
        ∏ i : Fin t.rank, ((1 : MvPolynomial (Fin t.numRoots) ℤ) ⊗ₜ[ℤ]
          MonoidAlgebra.single (ofAdd (Finsupp.single i (toAdd m i))) (1 : ℤ)) := by
      induction (Finset.univ : Finset (Fin t.rank)) using Finset.cons_induction with
      | empty => simp [Algebra.TensorProduct.one_def]; rfl
      | cons i s hi ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ← ih, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, MonoidAlgebra.single_mul_single, mul_one]
    rw [hprod]
    refine S.prod_mem fun i _ => ?_
    have hzpow : (1 : MvPolynomial (Fin t.numRoots) ℤ) ⊗ₜ[ℤ]
        MonoidAlgebra.single (ofAdd (Finsupp.single i (toAdd m i))) (1 : ℤ) =
        ((chevalleyBigCellTorusUnits t i ^ (toAdd m i) : (ChevalleyBigCellCoord t)ˣ) :
          ChevalleyBigCellCoord t) := by
      have hpow : ∀ n : ℕ, ((chevalleyBigCellTorusUnits t i : ChevalleyBigCellCoord t) ^ n) =
          1 ⊗ₜ[ℤ] MonoidAlgebra.single (ofAdd (Finsupp.single i (n : ℤ))) (1 : ℤ) := by
        intro n
        induction n with
        | zero => simp [Finsupp.single_zero, ofAdd_zero]; rfl
        | succ n ih =>
          rw [pow_succ, ih]
          change (1 ⊗ₜ[ℤ] MonoidAlgebra.single (ofAdd (Finsupp.single i (n : ℤ))) 1) *
              (1 ⊗ₜ[ℤ] MonoidAlgebra.single (ofAdd (Finsupp.single i (1 : ℤ))) 1) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, MonoidAlgebra.single_mul_single,
            mul_one, ← ofAdd_add, ← Finsupp.single_add, Nat.cast_succ]
      have hpow_neg : ∀ n : ℕ,
          (((chevalleyBigCellTorusUnits t i)⁻¹ : (ChevalleyBigCellCoord t)ˣ) :
            ChevalleyBigCellCoord t) ^ n =
          1 ⊗ₜ[ℤ] MonoidAlgebra.single (ofAdd (Finsupp.single i (-(n : ℤ)))) (1 : ℤ) := by
        intro n
        induction n with
        | zero => simp [Finsupp.single_zero, ofAdd_zero]; rfl
        | succ n ih =>
          rw [pow_succ, ih]
          change (1 ⊗ₜ[ℤ] MonoidAlgebra.single (ofAdd (Finsupp.single i (-(n : ℤ)))) 1) *
              (1 ⊗ₜ[ℤ] MonoidAlgebra.single (ofAdd (Finsupp.single i (-1 : ℤ))) 1) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, MonoidAlgebra.single_mul_single,
            mul_one, ← ofAdd_add, ← Finsupp.single_add,
            show -(n : ℤ) + (-1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring]
      cases toAdd m i with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hpow n]
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hpow_neg (n + 1)]
        congr 3
    rw [hzpow]
    cases toAdd m i with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      exact S.pow_mem (hT_all i).1 n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      exact S.pow_mem (hT_all i).2 (n + 1)
  have htmul : p ⊗ₜ[ℤ] q =
      (p ⊗ₜ[ℤ] (1 : MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ)))) *
      ((1 : MvPolynomial (Fin t.numRoots) ℤ) ⊗ₜ[ℤ] q) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [htmul]
  exact S.mul_mem hp_mem hq_mem

/-! ### 3. Injectivity of `chevalleyBigCellMap` and the Integral Isomorphism -/

/-- The subgroup of `D.points ℚ` generated by the torus and simple positive/negative roots. -/
private noncomputable def chevalleySimpleGenQ (D : t.ChevalleyDatum ht) :
    Subgroup (D.points ℚ) :=
  Subgroup.closure
    (Set.range (D.torusPoints ℚ) ∪
      (⋃ i : Fin t.rank, Set.range (D.rootSubgroupPoints (t.simpleIndex ht i) ℚ)) ∪
      (⋃ i : Fin t.rank, Set.range (D.rootSubgroupPoints
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
          (t.simpleIndex ht i)) ℚ)))

/-- Evaluation of an ambient `GL_n(ℤ)` coordinate function at a `ℚ`-point of `D`. -/
private noncomputable def evalGLQ (D : t.ChevalleyDatum ht) (g : D.points ℚ) :
    GeneralLinear.coordinateHopfAlgebra ℤ D.dim →ₐ[ℤ] ℚ :=
  ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
    (g : Matrix.GeneralLinearGroup (Fin D.dim) ℚ)).ofConv

/-- The ideal of `O(GL_n, ℤ)` vanishing on `chevalleySimpleGenQ D`. -/
private noncomputable def vanishingIdealSimpleQ (D : t.ChevalleyDatum ht) :
    Ideal (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :=
  ⨅ g : chevalleySimpleGenQ D, RingHom.ker (evalGLQ D g.1)

private theorem mem_vanishingIdealSimpleQ (D : t.ChevalleyDatum ht)
    (F : GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :
    F ∈ vanishingIdealSimpleQ D ↔ ∀ g ∈ chevalleySimpleGenQ D, evalGLQ D g F = 0 := by
  simp [vanishingIdealSimpleQ, RingHom.mem_ker]

private noncomputable def toRatTensor (Q : Type*) [CommRing Q] :
    Q →ₗ[ℤ] ℚ ⊗[ℤ] Q :=
  (LinearMap.rTensor Q (Algebra.linearMap ℤ ℚ)).comp (TensorProduct.lid ℤ Q).symm.toLinearMap

private theorem flat_ratTensor (Q : Type*) [CommRing Q] :
    Module.Flat ℤ (ℚ ⊗[ℤ] Q) := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨⟨n, hn⟩, hnx⟩ := hx
  have hn0 : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn)
  have hq : (n : ℚ) • x = 0 := by
    rw [Int.cast_smul_eq_zsmul]
    exact hnx
  exact (smul_eq_zero.mp hq).resolve_left hn0

private theorem toRatTensor_injective (Q : Type*) [CommRing Q] [Module.Flat ℤ Q] :
    Function.Injective (toRatTensor Q) :=
  (Module.Flat.rTensor_preserves_injective_linearMap (M := Q) (Algebra.linearMap ℤ ℚ)
    Int.cast_injective).comp (TensorProduct.lid ℤ Q).symm.injective

private theorem tensorMap_toRatTensor_injective (Q : Type*) [CommRing Q] [Module.Flat ℤ Q] :
    Function.Injective (TensorProduct.map (R := ℤ) (toRatTensor Q) (toRatTensor Q)) := by
  let _ : Module.Flat ℤ (ℚ ⊗[ℤ] Q) := flat_ratTensor Q
  have hcomp : TensorProduct.map (R := ℤ) (toRatTensor Q) (toRatTensor Q) =
      (LinearMap.lTensor (ℚ ⊗[ℤ] Q) (toRatTensor Q)).comp
        (LinearMap.rTensor Q (toRatTensor Q)) :=
    TensorProduct.ext' fun _ _ => rfl
  rw [hcomp]
  exact (Module.Flat.lTensor_preserves_injective_linearMap (toRatTensor Q)
    (toRatTensor_injective Q)).comp
    (Module.Flat.rTensor_preserves_injective_linearMap (toRatTensor Q) (toRatTensor_injective Q))

private theorem ratTensor_ZtoQ_injective (Q : Type*) [CommRing Q] :
    Function.Injective
      (TensorProduct.lift
          ((TensorProduct.mk ℚ (ℚ ⊗[ℤ] Q) (ℚ ⊗[ℤ] Q)).restrictScalars₁₂ ℤ ℤ) :
        (ℚ ⊗[ℤ] Q) ⊗[ℤ] (ℚ ⊗[ℤ] Q) →ₗ[ℤ]
          (ℚ ⊗[ℤ] Q) ⊗[ℚ] (ℚ ⊗[ℤ] Q)) := by
  have hnsmul : ∀ (n : ℕ) (u v : ℚ ⊗[ℤ] Q),
      (n • u) ⊗ₜ[ℤ] v = u ⊗ₜ[ℤ] (n • v) := fun n u v => by
    change ((TensorProduct.mk ℤ (ℚ ⊗[ℤ] Q) (ℚ ⊗[ℤ] Q)).flip v) (n • u) =
      (TensorProduct.mk ℤ (ℚ ⊗[ℤ] Q) (ℚ ⊗[ℤ] Q) u) (n • v)
    rw [map_nsmul, map_nsmul]; rfl
  have hzsmul : ∀ (a : ℤ) (u v : ℚ ⊗[ℤ] Q),
      (a • u) ⊗ₜ[ℤ] v = u ⊗ₜ[ℤ] (a • v) := fun a u v => by
    change ((TensorProduct.mk ℤ (ℚ ⊗[ℤ] Q) (ℚ ⊗[ℤ] Q)).flip v) (a • u) =
      (TensorProduct.mk ℤ (ℚ ⊗[ℤ] Q) (ℚ ⊗[ℤ] Q) u) (a • v)
    rw [map_zsmul, map_zsmul]; rfl
  let inv_bilin :
      (ℚ ⊗[ℤ] Q) →ₗ[ℚ] (ℚ ⊗[ℤ] Q) →ₗ[ℚ]
        (ℚ ⊗[ℤ] Q) ⊗[ℤ] (ℚ ⊗[ℤ] Q) :=
    { toFun := fun x =>
        { toFun := fun y => x ⊗ₜ[ℤ] y
          map_add' := fun y₁ y₂ => TensorProduct.tmul_add x y₁ y₂
          map_smul' := fun r y => by
            change x ⊗ₜ[ℤ] (r • y) = r • (x ⊗ₜ[ℤ] y)
            induction r using Rat.numDenCasesOn' with
            | _ a b hb =>
              rw [Rat.divInt_eq_div, Int.cast_natCast]
              have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
              have h1 : x = (b : ℚ) • ((b : ℚ)⁻¹ • x) := by
                rw [smul_smul, mul_inv_cancel₀ hbq, one_smul]
              have h2 : ((a : ℚ) / (b : ℚ)) • y = (b : ℚ)⁻¹ • ((a : ℤ) • y) := by
                rw [div_eq_inv_mul, ← smul_smul, Int.cast_smul_eq_zsmul ℚ]
              conv_lhs => rw [h1, h2]
              rw [Nat.cast_smul_eq_nsmul ℚ, hnsmul, ← Nat.cast_smul_eq_nsmul ℚ,
                smul_smul, mul_inv_cancel₀ hbq, one_smul, ← hzsmul,
                ← Int.cast_smul_eq_zsmul ℚ, smul_smul, ← div_eq_mul_inv]
              rfl }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => TensorProduct.add_tmul x₁ x₂ y
      map_smul' := fun r x => LinearMap.ext fun _ => rfl }
  have hleft : Function.LeftInverse (TensorProduct.lift inv_bilin)
      (TensorProduct.lift
        ((TensorProduct.mk ℚ (ℚ ⊗[ℤ] Q) (ℚ ⊗[ℤ] Q)).restrictScalars₁₂
          ℤ ℤ)) := by
    intro z
    refine TensorProduct.inductionOn z (fun x y => by simp [inv_bilin])
      (fun a b ha hb => by rw [map_add, map_add, ha, hb])
  exact hleft.injective

private theorem flat_int_of_forall_eval {B : Type*} [CommRing B] {ι : Type*}
    (ev : ι → B →ₐ[ℤ] ℚ) (hsepB : ∀ b : B, (∀ i, ev i b = 0) → b = 0) :
    Module.Flat ℤ B := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨⟨n, hn⟩, hnx⟩ := hx
  have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
  apply hsepB
  intro i
  have h0 : ev i (n • x) = 0 := by
    rw [← Submonoid.smul_def ⟨n, hn⟩ x, hnx, map_zero]
  rw [map_zsmul, zsmul_eq_mul, mul_eq_zero] at h0
  exact h0.resolve_left (Int.cast_ne_zero.mpr hn0)

private theorem tensor_self_eq_zero_of_forall_eval {B : Type*} [CommRing B] [alg : Algebra ℤ B]
    {ι : Type*} (ev : ι → B →ₐ[ℤ] ℚ)
    (hsepB : ∀ b : B, (∀ i, ev i b = 0) → b = 0)
    (z : @TensorProduct ℤ _ B B _ _ Algebra.toModule Algebra.toModule)
    (hz : ∀ i j, Algebra.TensorProduct.productMap (ev i) (ev j) z = 0) :
    z = 0 := by
  obtain rfl : alg = Ring.toIntAlgebra B := Subsingleton.elim _ _
  let _ : Module.Flat ℤ B := flat_int_of_forall_eval ev hsepB
  let evalQrat (i : ι) : (ℚ ⊗[ℤ] B) →ₐ[ℚ] ℚ :=
    { Algebra.TensorProduct.lift (AlgHom.id ℤ ℚ) (ev i) (fun _ _ => Commute.all _ _) with
      commutes' := fun r => by simp }
  have heval_tmul : ∀ (i : ι) (r : ℚ) (b : B), evalQrat i (r ⊗ₜ[ℤ] b) = r * ev i b := by
    intro i r b
    change Algebra.TensorProduct.lift (AlgHom.id ℤ ℚ) (ev i)
      (fun _ _ => Commute.all _ _) (r ⊗ₜ[ℤ] b) = r * ev i b
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]
  have hsep : ∀ w : ℚ ⊗[ℤ] B, (∀ i, evalQrat i w = 0) → w = 0 := by
    intro w hw
    have hden : ∃ (d : ℕ) (x : B), 0 < d ∧ (d : ℚ) • w = 1 ⊗ₜ[ℤ] x := by
      refine TensorProduct.inductionOn w ?_ ?_
      · intro r x
        induction r using Rat.numDenCasesOn' with
        | _ a b hb =>
          rw [Rat.divInt_eq_div, Int.cast_natCast]
          refine ⟨b, a • x, Nat.pos_of_ne_zero hb, ?_⟩
          have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_div_cancel₀ _ hbq,
            ← mul_one (a : ℚ), ← zsmul_eq_mul, TensorProduct.smul_tmul]
      · rintro u v ⟨d₁, x₁, hd₁, h₁⟩ ⟨d₂, x₂, hd₂, h₂⟩
        refine ⟨d₁ * d₂, (d₂ : ℤ) • x₁ + (d₁ : ℤ) • x₂,
          Nat.mul_pos hd₁ hd₂, ?_⟩
        rw [Nat.cast_mul, smul_add, mul_comm (d₁ : ℚ), mul_smul, h₁,
          mul_comm (d₂ : ℚ), mul_smul, h₂, TensorProduct.tmul_add]
        congr 1
        · rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← Int.cast_natCast d₂,
            ← mul_one ((d₂ : ℤ) : ℚ), ← zsmul_eq_mul, TensorProduct.smul_tmul]
        · rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← Int.cast_natCast d₁,
            ← mul_one ((d₁ : ℤ) : ℚ), ← zsmul_eq_mul, TensorProduct.smul_tmul]
    obtain ⟨d, x, hd, hdx⟩ := hden
    have hx0 : x = 0 := by
      apply hsepB
      intro i
      have h0 := congrArg (evalQrat i) hdx
      rw [map_smul, hw i, smul_zero, heval_tmul, one_mul] at h0
      exact h0.symm
    rw [hx0, TensorProduct.tmul_zero] at hdx
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
    exact (smul_eq_zero.mp hdx).resolve_left hdq
  apply tensorMap_toRatTensor_injective B
  rw [map_zero]
  apply ratTensor_ZtoQ_injective B
  rw [map_zero]
  apply tensor_eq_zero_of_forall_productMap_eq_zero evalQrat evalQrat hsep hsep
  intro i j
  have hcomp : ∀ u : B ⊗[ℤ] B,
      Algebra.TensorProduct.productMap (evalQrat i) (evalQrat j)
        (TensorProduct.lift
          ((TensorProduct.mk ℚ (ℚ ⊗[ℤ] B) (ℚ ⊗[ℤ] B)).restrictScalars₁₂ ℤ ℤ)
          (TensorProduct.map (R := ℤ) (toRatTensor B) (toRatTensor B) u)) =
      Algebra.TensorProduct.productMap (ev i) (ev j) u := by
    intro u
    refine TensorProduct.inductionOn u ?_ (fun a b ha hb => by simp only [map_add, ha, hb])
    intro a b
    rw [TensorProduct.map_tmul]
    change Algebra.TensorProduct.productMap (evalQrat i) (evalQrat j)
        ((1 ⊗ₜ[ℤ] a) ⊗ₜ[ℚ] (1 ⊗ₜ[ℤ] b)) =
      Algebra.TensorProduct.productMap (ev i) (ev j) (a ⊗ₜ[ℤ] b)
    rw [Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, heval_tmul, heval_tmul, one_mul, one_mul]
  rw [hcomp z]
  exact hz i j

private theorem productMap_comp_map_eq {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C]
    (q : A →ₐ[R] B) (f g : B →ₐ[R] C) (z : A ⊗[R] A) :
    Algebra.TensorProduct.productMap f g (Algebra.TensorProduct.map q q z) =
      Algebra.TensorProduct.productMap (f.comp q) (g.comp q) z :=
  TensorProduct.inductionOn z (fun a b => by simp) fun x y hx hy => by
    simp only [map_add, hx, hy]

/-- `vanishingIdealSimpleQ D` is a Hopf ideal of `O(GL_n, ℤ)` contained in
`chevalleyDefiningIdeal D`. -/
private theorem vanishingIdealSimpleQ_le_definingIdeal (D : t.ChevalleyDatum ht) :
    vanishingIdealSimpleQ D ≤ (chevalleyDefiningIdeal D).toIdeal := by
  let O := GeneralLinear.coordinateHopfAlgebra ℤ D.dim
  let J := vanishingIdealSimpleQ D
  let q : O →ₐ[ℤ] O ⧸ J := Ideal.Quotient.mkₐ ℤ J
  have hq_surj : Function.Surjective q := Ideal.Quotient.mkₐ_surjective ℤ J
  let evalQ (g : chevalleySimpleGenQ D) : (O ⧸ J) →ₐ[ℤ] ℚ :=
    Ideal.Quotient.liftₐ J (evalGLQ D g.1) fun F hF =>
      (mem_vanishingIdealSimpleQ D F).mp hF g.1 g.2
  have hsepQ : ∀ x : O ⧸ J, (∀ g : chevalleySimpleGenQ D, evalQ g x = 0) → x = 0 := by
    intro x hx
    obtain ⟨F, rfl⟩ := hq_surj x
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdealSimpleQ]
    intro g hg
    exact hx ⟨g, hg⟩
  let JHopf : HopfIdeal ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :=
    HopfIdeal.ofIdeal J
      (by
        intro F hF
        have hker : RingHom.ker q = J := Ideal.Quotient.mkₐ_ker ℤ J
        have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ℤ) (A := O) rfl
        have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ℤ) (A := O ⧸ J) rfl
        rw [← hker, ← AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal q q
          hq_surj hq_surj, RingHom.mem_ker]
        apply tensor_self_eq_zero_of_forall_eval evalQ hsepQ
        intro g h
        rw [productMap_comp_map_eq q (evalQ g) (evalQ h)]
        have hcg : (evalQ g).comp q = evalGLQ D g.1 := by ext a; rfl
        have hch : (evalQ h).comp q = evalGLQ D h.1 := by ext a; rfl
        rw [hcg, hch]
        have hmul : Algebra.TensorProduct.productMap (evalGLQ D g.1) (evalGLQ D h.1)
            (Coalgebra.comul (R := ℤ) F) = evalGLQ D (g.1 * h.1) F := by
          have h1 := AlgHom.convMul_apply
            ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
              (g.1 : Matrix.GeneralLinearGroup _ ℚ))
            ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
              (h.1 : Matrix.GeneralLinearGroup _ ℚ)) F
          rw [← map_mul] at h1
          exact h1.symm
        rw [hmul]
        exact (mem_vanishingIdealSimpleQ D F).mp hF (g.1 * h.1) (Subgroup.mul_mem _ g.2 h.2))
      (by
        intro F hF
        have h1 := (mem_vanishingIdealSimpleQ D F).mp hF 1 (Subgroup.one_mem _)
        have hone : evalGLQ D (1 : D.points ℚ) F =
            ((Bialgebra.counitAlgHom ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) F : ℤ) :
              ℚ) := by
          change ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm 1).ofConv F = _
          rw [map_one]
          rfl
        rw [hone] at h1
        simpa using h1)
      (by
        intro F hF
        rw [mem_vanishingIdealSimpleQ]
        intro g hg
        have hinv : evalGLQ D g (HopfAlgebra.antipode ℤ F) = evalGLQ D g⁻¹ F := by
          have h1 := WithConv.algHom_inv_apply
            ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
              (g : Matrix.GeneralLinearGroup (Fin D.dim) ℚ)) F
          rw [← map_inv] at h1
          exact h1.symm
        rw [hinv]
        exact (mem_vanishingIdealSimpleQ D F).mp hF g⁻¹ (Subgroup.inv_mem _ hg))
  have hle : JHopf ≤ chevalleyDefiningIdeal D := by
    rw [le_kostantToralDefiningIdeal_iff]
    refine ⟨fun idx => ?_, ?_⟩
    · intro F hF
      rw [RingHom.mem_ker]
      let p : SymmetricAlgebra ℤ ℤ :=
        (kostantRootSubgroupCoordinateMap (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
          D.representation D.lattice D.representation_mem_lattice idx
          (D.isNilpotent_representation_rootGenerator idx) D.basis).hom F
      change p = 0
      let ePoly : Polynomial ℤ →ₐ[ℤ] SymmetricAlgebra ℤ ℤ :=
        Polynomial.aeval (SymmetricAlgebra.ι ℤ ℤ 1)
      let eSym : SymmetricAlgebra ℤ ℤ →ₐ[ℤ] Polynomial ℤ :=
        SymmetricAlgebra.lift
          ((LinearMap.ringLmapEquivSelf ℤ ℤ (Polynomial ℤ)).symm Polynomial.X)
      have he_left : ∀ x : SymmetricAlgebra ℤ ℤ, ePoly (eSym x) = x := by
        intro x
        have hcomp : ePoly.comp eSym = AlgHom.id ℤ (SymmetricAlgebra ℤ ℤ) := by
          apply SymmetricAlgebra.algHom_ext
          ext
          simp [ePoly, eSym]
        exact AlgHom.congr_fun hcomp x
      have hroot_mem : ∀ a : ℚ,
          (kostantRootSubgroupMatrix (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
            D.representation D.lattice D.representation_mem_lattice idx
            (D.isNilpotent_representation_rootGenerator idx) D.basis
            ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := ℚ)).symm (ofAdd a))) ∈
            (chevalleySimpleGenQ D).map (D.points ℚ).subtype := by
        intro a
        cases idx with
        | inl i =>
          refine ⟨D.rootSubgroupPoints (t.simpleIndex ht i) ℚ (ofAdd a),
            Subgroup.subset_closure
              (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨ofAdd a, rfl⟩⟩))), ?_⟩
          rw [Subgroup.subtype_apply, D.coe_rootSubgroupPoints_simpleIndex]
        | inr i =>
          let negi := (t.simplyConnectedRootDatum ht).reflectionPerm
            (t.simpleIndex ht i) (t.simpleIndex ht i)
          refine ⟨D.rootSubgroupPoints negi ℚ (ofAdd a),
            Subgroup.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨ofAdd a, rfl⟩⟩)), ?_⟩
          rw [Subgroup.subtype_apply, D.coe_rootSubgroupPoints_reflectionPerm_simpleIndex]
      have heval0 : ∀ a : ℚ, (Polynomial.map (Int.castRingHom ℚ) (eSym p)).eval a = 0 := by
        intro a
        obtain ⟨g, hg, hgm⟩ := hroot_mem a
        have hF0 := (mem_vanishingIdealSimpleQ D F).mp (HopfIdeal.mem_toIdeal.mp hF) g hg
        let qGa : WithConv (AdditiveGroup.coordinateHopfAlgebra ℤ →ₐ[ℤ] ℚ) :=
          (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := ℚ)).symm (ofAdd a)
        have hpt := pointsMulEquiv_kostantRootSubgroupCoordinateMap (t.lieBasis ht).rootGenerator
          (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice idx
          (D.isNilpotent_representation_rootGenerator idx) D.basis (A := ℚ) qGa
        have hpt' := congrArg (GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm hpt
        rw [← GeneralLinear.pointsMulEquiv_apply, MulEquiv.symm_apply_apply] at hpt'
        have hptF := congrArg (fun r => r.ofConv F) hpt'
        have hgm' : (g : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) =
            kostantRootSubgroupMatrix _ _ _ _ _ _ _ _ qGa := hgm
        rw [← hgm'] at hptF
        have hzero_sym : qGa.ofConv p = 0 := by
          change (WithConv.toConv (qGa.ofConv.comp
            (kostantRootSubgroupCoordinateMap _ _ _ _ _ _ _ _).hom.toAlgHom)).ofConv F = 0
          rw [hptF]
          exact hF0
        have heSym1 : eSym (SymmetricAlgebra.ι ℤ ℤ 1) = Polynomial.X := by simp [eSym]
        have hcomp_eval : (Polynomial.aeval (R := ℤ) a).comp eSym = qGa.ofConv := by
          apply SymmetricAlgebra.algHom_ext
          ext
          change Polynomial.aeval (R := ℤ) a (eSym (SymmetricAlgebra.ι ℤ ℤ 1)) =
            qGa.ofConv (SymmetricAlgebra.ι ℤ ℤ 1)
          rw [heSym1, Polynomial.aeval_X, AdditiveGroup.gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd]
        have hval := AlgHom.congr_fun hcomp_eval p
        rw [AlgHom.comp_apply, Polynomial.aeval_def, ← Polynomial.eval_map] at hval
        exact hval.trans hzero_sym
      have hpolyQ : Polynomial.map (Int.castRingHom ℚ) (eSym p) = 0 :=
        Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun a _ => heval0 a)
      have hpolyZ : eSym p = 0 :=
        Polynomial.map_injective _ Int.cast_injective (by simpa using hpolyQ)
      rw [← he_left p, hpolyZ, map_zero]
    · intro F hF
      rw [RingHom.mem_ker]
      let qT : MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ)) :=
        (GeneralLinear.weightTorusCoordinateMap D.coordinateWeight).hom F
      change qT = 0
      have hevalT : ∀ s : Fin t.rank → ℚˣ,
          ((SplitTorus.pointsMulEquiv (R := ℤ) (A := ℚ)).symm s).ofConv qT = 0 := by
        intro s
        have hg : D.torusPoints ℚ s ∈ chevalleySimpleGenQ D :=
          Subgroup.subset_closure (Or.inl (Or.inl ⟨s, rfl⟩))
        have hF0 := (mem_vanishingIdealSimpleQ D F).mp (HopfIdeal.mem_toIdeal.mp hF) _ hg
        have hpt := GeneralLinear.pointsMulEquiv_mapPointsFunctor_weightTorusCoordinateMap
          (R := ℤ) D.coordinateWeight (CommAlgCat.of ℤ ℚ)
          ((SplitTorus.pointsMulEquiv (R := ℤ) (A := ℚ)).symm s)
        have hpt' :
            ((GeneralLinear.weightTorusCoordinateMap D.coordinateWeight).mapPointsFunctor.app
              (CommAlgCat.of ℤ ℚ)) ((SplitTorus.pointsMulEquiv (R := ℤ) (A := ℚ)).symm s) =
            (GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
              (diagGL fun i => torusCharacter
                (SplitTorus.pointsMulEquiv
                  ((SplitTorus.pointsMulEquiv (R := ℤ) (A := ℚ)).symm s))
                (D.coordinateWeight i)) := by
          apply (GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).injective
          rw [MulEquiv.apply_symm_apply]
          exact hpt
        have hmat : (diagGL fun i =>
              torusCharacter (SplitTorus.pointsMulEquiv
                ((SplitTorus.pointsMulEquiv (R := ℤ) (A := ℚ)).symm s))
                (D.coordinateWeight i)) =
            (D.torusPoints ℚ s : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) := by
          rw [MulEquiv.apply_symm_apply, D.coe_torusPoints, kostantTorusMatrix_apply]
        rw [hmat] at hpt'
        have hptF := congrArg (fun r => r.ofConv F) hpt'
        rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply] at hptF
        exact hptF.trans hF0
      let χ (m : Multiplicative (Fin t.rank →₀ ℤ)) : (Fin t.rank → ℚˣ) →* ℚ :=
        (Units.coeHom ℚ).comp
          { toFun := fun s => (freeAbelianCharEquiv.symm s) m
            map_one' := by simp
            map_mul' := fun s₁ s₂ => by simp }
      have hχ_inj : Function.Injective χ := by
        intro m₁ m₂ heq
        apply toAdd.injective
        ext i
        have h2 : (2 : ℚ) ≠ 0 := by norm_num
        let u2 : ℚˣ := Units.mk0 (2 : ℚ) h2
        let s : Fin t.rank → ℚˣ := fun j => if j = i then u2 else 1
        have hs := congrFun (congrArg DFunLike.coe heq) s
        have hval (m : Multiplicative (Fin t.rank →₀ ℤ)) :
            χ m s = (2 : ℚ) ^ (toAdd m i) := by
          change (((freeAbelianCharEquiv.symm s) (ofAdd (toAdd m)) : ℚˣ) : ℚ) = _
          rw [freeAbelianCharEquiv_symm_apply_ofAdd]
          have hfin : (toAdd m).prod (fun j n => s j ^ n) =
              ∏ j : Fin t.rank, s j ^ (toAdd m j) := by
            rw [Finsupp.prod_fintype _ _ (fun _ => zpow_zero _)]
          rw [hfin]
          change (Units.coeHom ℚ) (∏ j : Fin t.rank, s j ^ (toAdd m j)) = _
          rw [map_prod, Finset.prod_eq_single i]
          · simp [s, u2]
          · intro j _ hji; simp [s, hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hval m₁, hval m₂] at hs
        have hstrict : StrictMono (fun n : ℤ => (2 : ℚ) ^ n) :=
          zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)
        exact hstrict.injective hs
      have hlin := (linearIndependent_monoidHom (Fin t.rank → ℚˣ) ℚ).comp χ hχ_inj
      let cQ : Multiplicative (Fin t.rank →₀ ℤ) →₀ ℚ :=
        qT.coeff.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero
      have hcomb :
          Finsupp.linearCombination ℚ
            (fun m => (χ m : (Fin t.rank → ℚˣ) → ℚ)) cQ = 0 := by
        ext s
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hsum : ∑ m ∈ cQ.support, cQ m * χ m s =
            ((SplitTorus.pointsMulEquiv (R := ℤ) (A := ℚ)).symm s).ofConv qT := by
          have hsupp : cQ.support = qT.coeff.support :=
            Finsupp.support_mapRange_of_injective Int.cast_zero qT.coeff Int.cast_injective
          rw [hsupp]
          have hqT_sum : qT = ∑ m ∈ qT.coeff.support, MonoidAlgebra.single m (qT.coeff m) := by
            apply MonoidAlgebra.coeff_injective
            rw [MonoidAlgebra.coeff_sum]
            simpa only [MonoidAlgebra.coeff_single, Finsupp.sum] using
              (Finsupp.sum_single qT.coeff).symm
          conv_rhs => rw [hqT_sum, map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [SplitTorus.pointsMulEquiv_symm_apply, WithConv.ofConv_toConv,
            DiagonalizableGroup.point_single]
          simp [cQ, χ]
        exact hsum.trans (hevalT s)
      have hq0 := linearIndependent_iff.mp hlin _ hcomb
      apply MonoidAlgebra.coeff_injective
      ext m
      have hm := congrFun (congrArg DFunLike.coe hq0) m
      simpa only [cQ, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply,
        Int.cast_eq_zero, MonoidAlgebra.coeff_zero] using hm
  exact hle

/-- **Injectivity of `chevalleyBigCellRawMap`** via `ℚ`-density of the open big cell inside
`chevalleySimpleGenQ D`. -/
theorem chevalleyBigCellRawMap_injective (D : t.ChevalleyDatum ht) :
    Function.Injective (chevalleyBigCellRawMap D) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨F, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective
    (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) (chevalleyDefiningIdeal D) x
  have hvanish_bigCell : ∀ h ∈ chevalleyBigCell D ℚ, evalGLQ D h F = 0 := by
    let _ := Classical.decPred
      (fun γ => γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    intro h hh
    rw [mem_chevalleyBigCell_iff] at hh
    rcases hh with ⟨uNeg, huNeg, s, uPos, huPos, rfl⟩
    obtain ⟨cPos, rfl⟩ := (mem_positivePoints_iff_exists_prod D ℚ
      (sortedPosRoots_nodup t ht) (mem_sortedPosRoots t ht) uPos).mp huPos
    obtain ⟨cNeg, rfl⟩ := (mem_chevalleyNegPoints_iff_exists_prod D ℚ
      (sortedNegRoots_nodup t ht) (mem_sortedNegRoots t ht) uNeg).mp huNeg
    let cAll : Fin t.numRoots → ℚ := fun γ =>
      if γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) then cPos γ else cNeg γ
    let ev : ChevalleyBigCellCoord t →ₐ[ℤ] ℚ :=
      Algebra.TensorProduct.productMap (MvPolynomial.aeval cAll)
        ((SplitTorus.pointsMulEquiv (R := ℤ) (A := ℚ)).symm s).ofConv
    have hev_univ : (D.pointsPresentation (ChevalleyBigCellCoord t)).map
        (D.pointsPresentation ℚ) ev.toRingHom (chevalleyBigCellUniv D) =
        ((sortedNegRoots t ht).map fun γ =>
          D.rootSubgroupPoints γ ℚ (ofAdd (cNeg γ))).prod *
        D.torusPoints ℚ s *
        ((sortedPosRoots t ht).map fun γ =>
          D.rootSubgroupPoints γ ℚ (ofAdd (cPos γ))).prod := by
      rw [chevalleyBigCellUniv, map_mul, map_mul]
      congr 1
      · congr 1
        · rw [chevalleyBigCellNegUniv, map_list_prod, List.map_map]
          congr 1
          refine List.map_congr_left fun γ hγ => ?_
          dsimp only [Function.comp_def]
          rw [D.map_rootSubgroupPoints]
          have hnotpos : γ ∉ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
            rw [mem_posRoots]
            exact (mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) γ).mp
              ((mem_sortedNegRoots t ht γ).mp hγ)
          simp [ev, cAll, hnotpos]
        · rw [D.map_torusPoints]
          congr 1
          ext i
          simp [ev, chevalleyBigCellTorusUnits, SplitTorus.pointsMulEquiv_symm_apply,
            DiagonalizableGroup.point_single, freeAbelianCharEquiv_symm_apply_ofAdd]
      · rw [chevalleyBigCellPosUniv, map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun γ hγ => ?_
        dsimp only [Function.comp_def]
        rw [D.map_rootSubgroupPoints]
        have hpos : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
          (mem_sortedPosRoots t ht γ).mp hγ
        simp [ev, cAll, hpos]
    have hcomp : evalGLQ D ((D.pointsPresentation (ChevalleyBigCellCoord t)).map
        (D.pointsPresentation ℚ) ev.toRingHom (chevalleyBigCellUniv D)) F =
        ev (chevalleyBigCellRawMap D ((CommHopfAlgCat.mkQuotient _ _).hom F)) := by
      have hnat := GeneralLinear.IntegralPointsPresentation.mulEquiv_mapPoints
        (D.pointsPresentation (CommAlgCat.of ℤ (ChevalleyBigCellCoord t)))
        (D.pointsPresentation (CommAlgCat.of ℤ ℚ)) (CommAlgCat.ofHom ev)
        ((D.pointsPresentation (CommAlgCat.of ℤ (ChevalleyBigCellCoord t))).mulEquiv.symm
          (chevalleyBigCellUniv D))
      rw [MulEquiv.apply_symm_apply] at hnat
      have hsym := congrArg
        (D.pointsPresentation (CommAlgCat.of ℤ ℚ)).mulEquiv.symm hnat
      rw [MulEquiv.symm_apply_apply] at hsym
      have hquot := GeneralLinear.IntegralPointsPresentation.quotientPointsHom_mulEquiv_symm
        (D.pointsPresentation (CommAlgCat.of ℤ ℚ))
        ((D.pointsPresentation (ChevalleyBigCellCoord t)).map (D.pointsPresentation ℚ)
          ev.toRingHom (chevalleyBigCellUniv D))
      rw [evalGLQ, ← hquot]
      change (CommHopfAlgCat.quotientPointsHom _ _ (CommAlgCat.of ℤ ℚ)
        ((D.pointsPresentation (CommAlgCat.of ℤ ℚ)).mulEquiv.symm
          ((D.pointsPresentation (CommAlgCat.of ℤ (ChevalleyBigCellCoord t))).map
            (D.pointsPresentation (CommAlgCat.of ℤ ℚ)) (CommAlgCat.ofHom ev).hom
            (chevalleyBigCellUniv D)))).ofConv F = _
      rw [← hsym, CommHopfAlgCat.quotientPointsHom_apply_apply, HopfAlgebra.mapPoints_apply]
      rfl
    rw [← hev_univ, hcomp, hx, map_zero]
  let S_F : Set (D.points ℚ) := {g | ∀ h ∈ chevalleyBigCell D ℚ, evalGLQ D (g * h) F = 0}
  have h1_SF : (1 : D.points ℚ) ∈ S_F := fun h hh => by simpa using hvanish_bigCell h hh
  have hT_SF : ∀ g ∈ S_F, ∀ s : Fin t.rank → ℚˣ, g * D.torusPoints ℚ s ∈ S_F := by
    intro g hg s h hh
    rw [mem_chevalleyBigCell_iff] at hh
    rcases hh with ⟨uNeg, huNeg, s', uPos, huPos, rfl⟩
    have hconj :
        D.torusPoints ℚ s * uNeg * (D.torusPoints ℚ s)⁻¹ ∈ chevalleyNegPoints D ℚ :=
      (Subgroup.mem_normalizer_iff.mp
        (range_torusPoints_le_normalizer_chevalleyNegPoints D ℚ ⟨s, rfl⟩) uNeg).mp huNeg
    have hmem :
        D.torusPoints ℚ s * (uNeg * D.torusPoints ℚ s' * uPos) ∈ chevalleyBigCell D ℚ := by
      rw [mem_chevalleyBigCell_iff]
      exact ⟨D.torusPoints ℚ s * uNeg * (D.torusPoints ℚ s)⁻¹, hconj, s * s', uPos, huPos,
        by rw [map_mul]; group⟩
    rw [mul_assoc]
    exact hg _ hmem
  have hNeg_SF : ∀ g ∈ S_F, ∀ i : Fin t.rank, ∀ a : ℚ,
      g * D.rootSubgroupPoints
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
          (t.simpleIndex ht i)) ℚ (ofAdd a) ∈ S_F := by
    intro g hg i a h hh
    rw [mem_chevalleyBigCell_iff] at hh
    rcases hh with ⟨uNeg, huNeg, s', uPos, huPos, rfl⟩
    let α := t.simpleIndex ht i
    let negα := (t.simplyConnectedRootDatum ht).reflectionPerm α α
    have hnegα : negα ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
      rw [mem_negRoots]
      intro hpos
      have hαpos : α ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
        (mem_posRoots _ _ _).mpr
          (RootPairing.Base.isPos_of_mem_support (DynkinType.simpleIndex_mem_support i))
      have h1 := t.weightDegree_root_pos ht hαpos
      have h2 := t.weightDegree_root_pos ht ((mem_posRoots _ _ _).mpr hpos)
      have hneg : (t.simplyConnectedRootDatum ht).root negα =
          -(t.simplyConnectedRootDatum ht).root α := by simp [negα]
      rw [hneg, map_neg] at h2
      linarith
    have hmem : D.rootSubgroupPoints negα ℚ (ofAdd a) *
        (uNeg * D.torusPoints ℚ s' * uPos) ∈ chevalleyBigCell D ℚ := by
      rw [mem_chevalleyBigCell_iff]
      exact ⟨D.rootSubgroupPoints negα ℚ (ofAdd a) * uNeg,
        Subgroup.mul_mem _ (rootSubgroupPoints_mem_chevalleyNegPoints D ℚ hnegα _) huNeg,
        s', uPos, huPos, by group⟩
    rw [mul_assoc]
    exact hg _ hmem
  have hPos_SF : ∀ g ∈ S_F, ∀ i : Fin t.rank, ∀ c : ℚ,
      g * D.rootSubgroupPoints (t.simpleIndex ht i) ℚ (ofAdd c) ∈ S_F := by
    intro g hg i c h hh
    rw [mem_chevalleyBigCell_iff] at hh
    rcases hh with ⟨uNeg, huNeg, s', uPos, huPos, rfl⟩
    let α := t.simpleIndex ht i
    let negα := (t.simplyConnectedRootDatum ht).reflectionPerm α α
    obtain ⟨a, u', hu', rfl⟩ :=
      (mem_chevalleyNegPoints_iff_exists_simple_mul_diff D i ℚ uNeg).mp huNeg
    let g₁ : D.points (Polynomial ℚ) :=
      (D.pointsPresentation ℚ).map (D.pointsPresentation (Polynomial ℚ)) Polynomial.C
        (g * D.rootSubgroupPoints α ℚ (ofAdd c))
    let h₁ : D.points (Polynomial ℚ) :=
      (D.pointsPresentation ℚ).map (D.pointsPresentation (Polynomial ℚ)) Polynomial.C
        (u' * D.torusPoints ℚ s' * uPos)
    let Mpoly : D.points (Polynomial ℚ) :=
      g₁ * D.rootSubgroupPoints negα (Polynomial ℚ) (ofAdd Polynomial.X) * h₁
    let P : Polynomial ℚ :=
      ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
        (Mpoly : Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℚ))).ofConv F
    have hPeval : ∀ r : ℚ, P.eval r =
        evalGLQ D (g * D.rootSubgroupPoints α ℚ (ofAdd c) *
          D.rootSubgroupPoints negα ℚ (ofAdd r) * u' * D.torusPoints ℚ s' * uPos) F := by
      intro r
      let evr : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom r
      have hev_M :
          (D.pointsPresentation (Polynomial ℚ)).map (D.pointsPresentation ℚ) evr Mpoly =
          g * D.rootSubgroupPoints α ℚ (ofAdd c) *
            D.rootSubgroupPoints negα ℚ (ofAdd r) * u' * D.torusPoints ℚ s' * uPos := by
        have hcomp_id :
            ((D.pointsPresentation (Polynomial ℚ)).map (D.pointsPresentation ℚ) evr).comp
              ((D.pointsPresentation ℚ).map (D.pointsPresentation (Polynomial ℚ))
                Polynomial.C) = MonoidHom.id _ := by
          rw [← GeneralLinear.IntegralPointsPresentation.map_comp]
          have hcr : evr.comp Polynomial.C = RingHom.id ℚ := by ext q; simp [evr]
          rw [hcr, GeneralLinear.IntegralPointsPresentation.map_id]
        have hcomp_apply : ∀ x : D.points ℚ,
            (D.pointsPresentation (Polynomial ℚ)).map (D.pointsPresentation ℚ) evr
              ((D.pointsPresentation ℚ).map (D.pointsPresentation (Polynomial ℚ))
                Polynomial.C x) = x := fun x => by
          rw [← MonoidHom.comp_apply, hcomp_id, MonoidHom.id_apply]
        dsimp only [Mpoly, g₁, h₁]
        rw [map_mul, map_mul, hcomp_apply, hcomp_apply, D.map_rootSubgroupPoints]
        simp only [evr, Polynomial.coe_evalRingHom, Polynomial.eval_X, toAdd_ofAdd]
        group
      have hmap : evr P =
          ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
            (((D.pointsPresentation (Polynomial ℚ)).map (D.pointsPresentation ℚ) evr Mpoly :
              D.points ℚ) : Matrix.GeneralLinearGroup (Fin D.dim) ℚ)).ofConv F := by
        dsimp only [P]
        have hnat := GeneralLinear.mapValue_pointsMulEquiv_symm_apply
          (R := ℤ) (n := D.dim) evr.toIntAlgHom
          (Mpoly : Matrix.GeneralLinearGroup (Fin D.dim) (Polynomial ℚ))
        have hnatF := congrArg (fun p => p.ofConv F) hnat
        rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply] at hnatF
        rw [GeneralLinear.IntegralPointsPresentation.coe_map]
        exact hnatF
      rw [← hev_M]
      exact hmap
    have hPzero : ∀ r : ℚ, 1 + c * r ≠ 0 → P.eval r = 0 := by
      intro r hcr
      rw [hPeval r]
      let u : ℚˣ := Units.mk0 (1 + c * r) hcr
      have hgauss := chevalleyRootSubgroup_gauss_e_f D i ℚ c r u rfl
      have hu'' : D.rootSubgroupPoints α ℚ (ofAdd (c * (u⁻¹ : ℚˣ))) * u' *
          (D.rootSubgroupPoints α ℚ (ofAdd (c * (u⁻¹ : ℚˣ))))⁻¹ ∈
          negPointsDiffSimple D i ℚ :=
        (Subgroup.mem_normalizer_iff.mp
          (simpleRoot_mem_normalizer_negPointsDiffSimple D i ℚ _) u').mp hu'
      let s_u := D.simpleCorootParameter i ℚ u
      have hu''' : D.torusPoints ℚ s_u *
          (D.rootSubgroupPoints α ℚ (ofAdd (c * (u⁻¹ : ℚˣ))) * u' *
            (D.rootSubgroupPoints α ℚ (ofAdd (c * (u⁻¹ : ℚˣ))))⁻¹) *
          (D.torusPoints ℚ s_u)⁻¹ ∈ chevalleyNegPoints D ℚ :=
        (Subgroup.mem_normalizer_iff.mp
          (range_torusPoints_le_normalizer_chevalleyNegPoints D ℚ ⟨s_u, rfl⟩) _).mp
          (negPointsDiffSimple_le_chevalleyNegPoints D i ℚ hu'')
      have hposα : α ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
        (mem_posRoots _ _ _).mpr
          (RootPairing.Base.isPos_of_mem_support (DynkinType.simpleIndex_mem_support i))
      have hnegα : negα ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
        rw [mem_negRoots]
        intro hpos
        have h1 := t.weightDegree_root_pos ht hposα
        have h2 := t.weightDegree_root_pos ht ((mem_posRoots _ _ _).mpr hpos)
        have hneg : (t.simplyConnectedRootDatum ht).root negα =
            -(t.simplyConnectedRootDatum ht).root α := by simp [negα]
        rw [hneg, map_neg] at h2
        linarith
      have hpos_conj : (D.torusPoints ℚ s')⁻¹ *
          D.rootSubgroupPoints α ℚ (ofAdd (c * (u⁻¹ : ℚˣ))) * D.torusPoints ℚ s' ∈
          D.positivePoints ℚ := by
        have := (Subgroup.mem_normalizer_iff.mp
          (D.range_torusPoints_le_normalizer_positivePoints ℚ ⟨s'⁻¹, map_inv _ _⟩)
          (D.rootSubgroupPoints α ℚ (ofAdd (c * (u⁻¹ : ℚˣ))))).mp
          (D.rootSubgroupPoints_mem_positivePoints ℚ hposα _)
        simpa only [inv_inv] using this
      have hmem : D.rootSubgroupPoints α ℚ (ofAdd c) * D.rootSubgroupPoints negα ℚ (ofAdd r) *
          u' * D.torusPoints ℚ s' * uPos ∈ chevalleyBigCell D ℚ := by
        rw [mem_chevalleyBigCell_iff]
        refine ⟨D.rootSubgroupPoints negα ℚ (ofAdd (r * (u⁻¹ : ℚˣ))) *
          (D.torusPoints ℚ s_u *
            (D.rootSubgroupPoints α ℚ (ofAdd (c * (u⁻¹ : ℚˣ))) * u' *
              (D.rootSubgroupPoints α ℚ (ofAdd (c * (u⁻¹ : ℚˣ))))⁻¹) *
            (D.torusPoints ℚ s_u)⁻¹),
          Subgroup.mul_mem _ (rootSubgroupPoints_mem_chevalleyNegPoints D ℚ hnegα _) hu''',
          s_u * s',
          ((D.torusPoints ℚ s')⁻¹ *
            D.rootSubgroupPoints α ℚ (ofAdd (c * (u⁻¹ : ℚˣ))) *
            D.torusPoints ℚ s') * uPos,
          Subgroup.mul_mem _ hpos_conj huPos, ?_⟩
        rw [hgauss, D.simpleCorootPoints_eq_torusPoints, map_mul (D.torusPoints ℚ)]
        dsimp only [s_u, α, negα]
        group
      have heq_g : g * D.rootSubgroupPoints α ℚ (ofAdd c) *
          D.rootSubgroupPoints negα ℚ (ofAdd r) * u' * D.torusPoints ℚ s' * uPos =
          g * (D.rootSubgroupPoints α ℚ (ofAdd c) * D.rootSubgroupPoints negα ℚ (ofAdd r) *
            u' * D.torusPoints ℚ s' * uPos) := by group
      rw [heq_g]
      exact hg _ hmem
    have hinf : {r : ℚ | P.IsRoot r}.Infinite := by
      have hsub : ({r : ℚ | 1 + c * r ≠ 0}) ⊆ {r : ℚ | P.IsRoot r} :=
        fun r hr => hPzero r hr
      apply Set.Infinite.mono hsub
      have hfin : ({r : ℚ | 1 + c * r = 0}).Finite := by
        by_cases hc0 : c = 0
        · simp [hc0]
        · refine (Set.finite_singleton (-c⁻¹)).subset fun r hr => ?_
          rw [Set.mem_singleton_iff]
          have : c * r = -1 := eq_neg_of_add_eq_zero_right hr
          have : r = -c⁻¹ := by
            apply mul_left_cancel₀ hc0
            rw [this, mul_neg, mul_inv_cancel₀ hc0]
          exact this
      have hdiff : ((Set.univ : Set ℚ) \ {r : ℚ | 1 + c * r = 0}).Infinite :=
        Set.infinite_univ.sdiff hfin
      exact hdiff.mono fun r (hr : r ∈ (Set.univ : Set ℚ) \ {r : ℚ | 1 + c * r = 0}) => hr.2
    have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
    have ha0 : P.eval a = 0 := by rw [hP0, Polynomial.eval_zero]
    rw [hPeval a] at ha0
    have heq_a : g * D.rootSubgroupPoints α ℚ (ofAdd c) *
        (D.rootSubgroupPoints negα ℚ (ofAdd a) * u' * D.torusPoints ℚ s' * uPos) =
        g * D.rootSubgroupPoints α ℚ (ofAdd c) *
          D.rootSubgroupPoints negα ℚ (ofAdd a) * u' * D.torusPoints ℚ s' * uPos := by group
    rw [heq_a]
    exact ha0
  have hsub_SF : ∀ g ∈ chevalleySimpleGenQ D, g ∈ S_F := by
    intro g hg
    have hprod : ∀ g₁ ∈ chevalleySimpleGenQ D,
        (∀ g₂ ∈ S_F, g₂ * g₁ ∈ S_F) ∧
        (∀ g₂ ∈ S_F, g₂ * g₁⁻¹ ∈ S_F) := by
      intro g₁ hg₁
      rw [chevalleySimpleGenQ] at hg₁
      induction hg₁ using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with (⟨s, rfl⟩ | hz) | hz
        · exact ⟨fun g₂ hg₂ => hT_SF g₂ hg₂ s,
            fun g₂ hg₂ => by rw [← map_inv]; exact hT_SF g₂ hg₂ s⁻¹⟩
        · rw [Set.mem_iUnion] at hz
          obtain ⟨i, a, rfl⟩ := hz
          exact ⟨fun g₂ hg₂ => by
              rw [← ofAdd_toAdd a]; exact hPos_SF g₂ hg₂ i (toAdd a),
            fun g₂ hg₂ => by
              rw [← map_inv, ← ofAdd_toAdd a⁻¹]; exact hPos_SF g₂ hg₂ i (toAdd a⁻¹)⟩
        · rw [Set.mem_iUnion] at hz
          obtain ⟨i, a, rfl⟩ := hz
          exact ⟨fun g₂ hg₂ => by
              rw [← ofAdd_toAdd a]; exact hNeg_SF g₂ hg₂ i (toAdd a),
            fun g₂ hg₂ => by
              rw [← map_inv, ← ofAdd_toAdd a⁻¹]; exact hNeg_SF g₂ hg₂ i (toAdd a⁻¹)⟩
      | one =>
        exact ⟨fun g₂ hg₂ => by simpa using hg₂, fun g₂ hg₂ => by simpa using hg₂⟩
      | mul a b _ _ iha ihb =>
        exact ⟨fun g₂ hg₂ => by rw [← mul_assoc]; exact ihb.1 _ (iha.1 _ hg₂),
          fun g₂ hg₂ => by rw [mul_inv_rev, ← mul_assoc]; exact iha.2 _ (ihb.2 _ hg₂)⟩
      | inv a _ iha =>
        exact ⟨iha.2, fun g₂ hg₂ => by rw [inv_inv]; exact iha.1 _ hg₂⟩
    simpa using (hprod g hg).1 1 h1_SF
  have hF_vanish : F ∈ vanishingIdealSimpleQ D := by
    rw [mem_vanishingIdealSimpleQ]
    intro g hg
    have h1_big : (1 : D.points ℚ) ∈ chevalleyBigCell D ℚ := by
      rw [mem_chevalleyBigCell_iff]
      exact ⟨1, Subgroup.one_mem _, 1, 1, Subgroup.one_mem _, by simp⟩
    simpa using hsub_SF g hg 1 h1_big
  have hF_def : F ∈ chevalleyDefiningIdeal D :=
    HopfIdeal.mem_toIdeal.mp (vanishingIdealSimpleQ_le_definingIdeal D hF_vanish)
  exact (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ F).mpr hF_def

/-- **Injectivity of the localized big-cell map over `ℤ`.** -/
theorem chevalleyBigCellMap_injective (D : t.ChevalleyDatum ht) :
    Function.Injective (chevalleyBigCellMap D) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨x, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers (chevalleyBigCellDenom D)) z
  have hmul : chevalleyBigCellMap D
      (IsLocalization.mk' (Localization.Away (chevalleyBigCellDenom D)) x s) *
      chevalleyBigCellRawMap D s.1 = chevalleyBigCellRawMap D x := by
    rw [← chevalleyBigCellMap_algebraMap, ← chevalleyBigCellMap_algebraMap, ← map_mul]
    congr 1
    exact IsLocalization.mk'_spec (Localization.Away (chevalleyBigCellDenom D)) x s
  dsimp only at hz ⊢
  rw [hz, zero_mul] at hmul
  have hx0 : x = 0 := chevalleyBigCellRawMap_injective D (by simpa using hmul.symm)
  rw [hx0, IsLocalization.mk'_zero]

/-- **Integral open big-cell isomorphism over `ℤ`**: for every valid Dynkin type `t` and
Chevalley datum `D`, localizing `O(G_D, ℤ)` at the leading weight-block minor product `Δ` yields
the coordinate ring `ℤ[X_γ] ⊗ ℤ[T_1^{±1}, ..., T_r^{±1}]` of `U⁻ × T_D × U⁺`. -/
noncomputable def chevalleyBigCellAlgEquiv (D : t.ChevalleyDatum ht) :
    Localization.Away (chevalleyBigCellDenom D) ≃ₐ[ℤ] ChevalleyBigCellCoord t :=
  AlgEquiv.ofBijective (chevalleyBigCellMap D)
    ⟨chevalleyBigCellMap_injective D, chevalleyBigCellMap_surjective D⟩

/-- The underlying algebra homomorphism of `chevalleyBigCellAlgEquiv D` is
`chevalleyBigCellMap D`. -/
@[simp]
theorem chevalleyBigCellAlgEquiv_toAlgHom (D : t.ChevalleyDatum ht) :
    (chevalleyBigCellAlgEquiv D).toAlgHom = chevalleyBigCellMap D :=
  AlgEquiv.toAlgHom_ofBijective _ _

end AlgebraicGeometry.Parahoric
