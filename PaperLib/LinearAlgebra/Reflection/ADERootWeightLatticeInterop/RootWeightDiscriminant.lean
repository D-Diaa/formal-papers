/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Basic
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.LinearAlgebra.RootSystem.WeightLattice

import PaperLib.LinearAlgebra.IntegralLattice.RootLatticeDecomp
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.ZeroSum
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Dual
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.CosetMinimum
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Dynkin
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Roots
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minimum
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.LinearAlgebra.IntegralLattice.Unit
import TauCeti.LinearAlgebra.IntegralLattice.Even
import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD
import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin

/-!
# Type `A` and Type `D` Root, Weight, and Discriminant Lattice Bridges

This module unifies three classical realizations of simply-laced root and weight lattices across
`TauCeti` and `PaperLib`:

1. **Type `Aₙ` Gram-matrix and Euclidean zero-sum models**: embeds the rational Gram-matrix root
   lattice `TauCeti.IntegralLattice.typeARootLattice n` isometrically into
   `EuclideanSpace.zeroSumHyperplane (n + 1)` onto the canonical Euclidean root lattice
   `Euclidean.rootLatticeA n` via `Euclidean.rootLatticeASimpleRoot`, proves
   `Submodule.IsEvenRootLattice` for every rank `n : ℕ`, and constructs the explicit `ℤ`-linear
   isometry `typeATwoCarrierEquiv` identifying `typeARootLattice 2` with
   `Submodule.typeATwoRootLattice`.
2. **Type `Dₙ` checkerboard lattice, norm-`2` root count, and `D₃ ≅ A₃`**: embeds the rational
   checkerboard lattice `TauCeti.IntegralLattice.checkerboardLattice n` isometrically into
   `EuclideanSpace ℝ (Fin n)`, proves `Submodule.IsEvenRootLattice` for every `n ≥ 2` alongside a
   sharp rank-`1` negative witness, bridges the Conway–Sloane vector representative pairing to the
   Euclidean embedding, constructs the accidental root-lattice isometry `D₃ ≅ A₃` and its induced
   discriminant quadratic-module isometry, and establishes the universal norm-`2` representation
   number formula `2 n (n - 1)` for all `n : ℕ`.
3. **Root-pairing weight lattices, Kronecker duality, and connection indices**: bridges the
   abstract root-system connection index `[Λ_W : Λ_R] = |det C(b)|` to the quotient-group
   cardinality, couples fundamental-weight / simple-coroot Kronecker duality with the integral
   weight-lattice basis expansion, constructs all `n` explicit dual-lattice fundamental weight
   vectors in `typeARootLattice n`, and identifies the rational root-system connection indices of
   types `Aₙ` (`n ≥ 1`) and `Dₙ` (`n ≥ 4`) with the discriminant-group cardinalities `n + 1`
   and `4`.

## Main declarations

* `LinearAlgebra.ADERootWeightLatticeInterop.inner_rootLatticeASimpleRoot`,
  `LinearAlgebra.ADERootWeightLatticeInterop.norm_sq_rootLatticeASimpleRoot`: Cartan-matrix Gram
  identities for `Euclidean.rootLatticeASimpleRoot`.
* `LinearAlgebra.ADERootWeightLatticeInterop.typeARealEmbed`,
  `LinearAlgebra.ADERootWeightLatticeInterop.map_typeARealEmbed_typeARootLattice`,
  `LinearAlgebra.ADERootWeightLatticeInterop.typeARootLattice_isEvenRootLattice`: isometric
  embedding of `typeARootLattice n` onto `Euclidean.rootLatticeA n` and its even root lattice
  structure.
* `LinearAlgebra.ADERootWeightLatticeInterop.typeATwoCarrierEquiv`,
  `LinearAlgebra.ADERootWeightLatticeInterop.typeATwo_carrierEquiv_isometry`,
  `LinearAlgebra.ADERootWeightLatticeInterop.typeATwo_carrierEquiv_norm_sq`: `ℤ`-linear isometry
  identifying `typeARootLattice 2` with `Submodule.typeATwoRootLattice`.
* `LinearAlgebra.ADERootWeightLatticeInterop.checkerboardRealEmbed`,
  `LinearAlgebra.ADERootWeightLatticeInterop.checkerboardRealSubmodule`,
  `LinearAlgebra.ADERootWeightLatticeInterop.checkerboardRealSubmodule_isEvenRootLattice`,
  `LinearAlgebra.ADERootWeightLatticeInterop.not_isEvenRootLattice_checkerboardRealSubmodule_one`,
  `LinearAlgebra.ADERootWeightLatticeInterop.inner_checkerboardRealEmbed_checkerboardVector`:
  Euclidean embedding of `checkerboardLattice n`, sharp even root lattice threshold `n ≥ 2`, and
  Euclidean pairing with the Conway–Sloane vector representative.
* `LinearAlgebra.ADERootWeightLatticeInterop.typeDThreeToTypeAThreeEquiv`,
  `LinearAlgebra.ADERootWeightLatticeInterop.typeDThreeIsometryTypeAThree`,
  `LinearAlgebra.ADERootWeightLatticeInterop.typeDThree_isometric_typeAThree`,
  `LinearAlgebra.ADERootWeightLatticeInterop.typeDThreeDiscriminantQuadraticIsometry`,
  `LinearAlgebra.ADERootWeightLatticeInterop.checkerboardLattice_representationNumber_two`,
  `LinearAlgebra.ADERootWeightLatticeInterop.checkerboardLattice_isEven_normTwoRoots`: accidental
  isometry `D₃ ≅ A₃`, induced discriminant quadratic-module isometry, and norm-`2` root count
  `2 n (n - 1)` for all `n : ℕ`.
* `LinearAlgebra.ADERootWeightLatticeInterop.rootSublattice_le_weightLattice_cartanIndex`,
  `LinearAlgebra.ADERootWeightLatticeInterop.fundamentalWeight_simpleRoot_kronecker`,
  `LinearAlgebra.ADERootWeightLatticeInterop.typeAFundamentalWeightBasisVec`,
  `LinearAlgebra.ADERootWeightLatticeInterop.typeA_connectionIndex_eq_discriminantCard`,
  `LinearAlgebra.ADERootWeightLatticeInterop.typeD_connectionIndex_eq_discriminantCard`:
  weight-lattice quotient-cardinality connection index, Kronecker duality with integral weight
  expansion, explicit type `Aₙ` fundamental weight basis vectors, and connection-index /
  discriminant-group identifications.
-/

public section

open scoped InnerProductSpace

namespace LinearAlgebra.ADERootWeightLatticeInterop

/-! ## Section 1: Type-`Aₙ` Real Zero-Sum Embedding and `IsEvenRootLattice` -/

section TypeABridge

private theorem coe_rootLatticeASimpleRoot_eq_ratCast (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    (Euclidean.rootLatticeASimpleRoot n i : EuclideanSpace ℝ (Fin (n + 1))) j =
      (TauCeti.IntegralLattice.zeroSumSimpleRoot n i j : ℝ) := by
  rw [Euclidean.coe_rootLatticeASimpleRoot_apply, TauCeti.IntegralLattice.zeroSumSimpleRoot_apply]
  split_ifs <;> norm_num

/-- The Euclidean inner product of two canonical type `Aₙ` simple roots `eᵢ - eᵢ₊₁` in
`Euclidean.zeroSumHyperplane n` equals the `(i, j)`-entry of `CartanMatrix.A n`. -/
theorem inner_rootLatticeASimpleRoot (n : ℕ) (i j : Fin n) :
    ⟪Euclidean.rootLatticeASimpleRoot n i, Euclidean.rootLatticeASimpleRoot n j⟫_ℝ =
      ((CartanMatrix.A n i j : ℤ) : ℝ) := by
  change ⟪(Euclidean.rootLatticeASimpleRoot n i : EuclideanSpace ℝ (Fin (n + 1))),
    (Euclidean.rootLatticeASimpleRoot n j : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ = _
  rw [PiLp.inner_apply]
  have hdot :
      TauCeti.IntegralLattice.zeroSumSimpleRoot n i ⬝ᵥ
        TauCeti.IntegralLattice.zeroSumSimpleRoot n j =
        (CartanMatrix.A n i j : ℚ) :=
    TauCeti.IntegralLattice.zeroSumSimpleRoot_dotProduct_zeroSumSimpleRoot n i j
  have hcast :
      ((TauCeti.IntegralLattice.zeroSumSimpleRoot n i ⬝ᵥ
        TauCeti.IntegralLattice.zeroSumSimpleRoot n j : ℚ) : ℝ) =
        ((CartanMatrix.A n i j : ℤ) : ℝ) := by
    exact_mod_cast hdot
  rw [← hcast]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial, Rat.cast_sum, Rat.cast_mul,
    coe_rootLatticeASimpleRoot_eq_ratCast]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Every canonical type `Aₙ` simple root `Euclidean.rootLatticeASimpleRoot n i` has squared
Euclidean norm `2`. -/
theorem norm_sq_rootLatticeASimpleRoot (n : ℕ) (i : Fin n) :
    ‖Euclidean.rootLatticeASimpleRoot n i‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_rootLatticeASimpleRoot]
  have hdiag : CartanMatrix.A n i i = 2 := by
    have h := TauCeti.DynkinType.cartanMatrix_apply_same (.A n) i
    simpa [TauCeti.DynkinType.cartanMatrix_A] using h
  rw [hdiag]
  norm_num

/-- The canonical `ℤ`-linear isometric embedding of the ambient rational space `Fin n → ℚ` of
`typeARootLattice n` into the real zero-sum hyperplane `EuclideanSpace.zeroSumHyperplane (n + 1)`,
sending the `i`-th simple root coordinate vector to `Euclidean.rootLatticeASimpleRoot n i`. -/
noncomputable def typeARealEmbed (n : ℕ) :
    (Fin n → ℚ) →ₗ[ℤ] EuclideanSpace.zeroSumHyperplane (n + 1) where
  toFun x := ∑ i : Fin n, (x i : ℝ) • Euclidean.rootLatticeASimpleRoot n i
  map_add' x y := by
    simp only [Pi.add_apply, Rat.cast_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]

/-- Explicit expansion formula for `typeARealEmbed n` in terms of
`Euclidean.rootLatticeASimpleRoot`. -/
theorem typeARealEmbed_apply (n : ℕ) (x : Fin n → ℚ) :
    typeARealEmbed n x = ∑ i : Fin n, (x i : ℝ) • Euclidean.rootLatticeASimpleRoot n i := by rfl

/-- `typeARealEmbed n` sends the `i`-th rational simple root of `typeARootLattice n` to the `i`-th
Euclidean simple root `Euclidean.rootLatticeASimpleRoot n i`. -/
@[simp]
theorem typeARealEmbed_apply_simpleRoot (n : ℕ) (i : Fin n) :
    typeARealEmbed n (TauCeti.IntegralLattice.typeASimpleRoot n i) =
      Euclidean.rootLatticeASimpleRoot n i := by
  rw [typeARealEmbed_apply, Finset.sum_eq_single i]
  · simp [TauCeti.IntegralLattice.typeASimpleRoot_apply]
  · intro j _ hne
    simp [TauCeti.IntegralLattice.typeASimpleRoot_apply, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `typeARealEmbed n` is an exact isometry from the bilinear form of `typeARootLattice n` to the
real inner product on `EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
theorem inner_typeARealEmbed (n : ℕ) (x y : Fin n → ℚ) :
    ⟪typeARealEmbed n x, typeARealEmbed n y⟫_ℝ =
      ((TauCeti.IntegralLattice.typeARootLattice n).form x y : ℝ) := by
  rw [typeARealEmbed_apply, typeARealEmbed_apply,
    TauCeti.IntegralLattice.typeARootLattice_form_apply, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_rootLatticeASimpleRoot]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `typeARealEmbed n` transports the quadratic norm of `typeARootLattice n` to the squared
Euclidean norm. -/
theorem norm_sq_typeARealEmbed (n : ℕ) (x : Fin n → ℚ) :
    ‖typeARealEmbed n x‖ ^ 2 = ((TauCeti.IntegralLattice.typeARootLattice n).norm x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_typeARealEmbed, TauCeti.IntegralLattice.norm_apply]

/-- The real zero-sum embedding `typeARealEmbed n` is injective for every rank `n : ℕ`. -/
theorem typeARealEmbed_injective (n : ℕ) : Function.Injective (typeARealEmbed n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hnorm : ((TauCeti.IntegralLattice.typeARootLattice n).form x x : ℝ) = 0 := by
    have h0 : ‖typeARealEmbed n x‖ ^ 2 = 0 := by simp [hx]
    rw [norm_sq_typeARealEmbed, TauCeti.IntegralLattice.norm_apply] at h0
    exact h0
  have hq : (TauCeti.IntegralLattice.typeARootLattice n).form x x = 0 := by
    exact_mod_cast hnorm
  by_contra hne
  have hpos : 0 < (TauCeti.IntegralLattice.typeARootLattice n).form x x :=
    (TauCeti.IntegralLattice.isPosDef_iff _).mp
      (TauCeti.IntegralLattice.isPosDef_typeARootLattice n) x hne
  linarith

/-- The image of `(TauCeti.IntegralLattice.typeARootLattice n).carrier` under `typeARealEmbed n`
equals the canonical Euclidean type `Aₙ` root lattice `Euclidean.rootLatticeA n`. -/
theorem map_typeARealEmbed_typeARootLattice (n : ℕ) :
    Submodule.map (typeARealEmbed n) (TauCeti.IntegralLattice.typeARootLattice n).carrier =
      Euclidean.rootLatticeA n := by
  have hcarrier :
      (TauCeti.IntegralLattice.typeARootLattice n).carrier =
        Submodule.span ℤ (Set.range (TauCeti.IntegralLattice.typeASimpleRoot n)) := by
    have hspan := (TauCeti.IntegralLattice.typeASimpleRootBasis n).span_eq
    have hmap := congrArg
      (Submodule.map (TauCeti.IntegralLattice.typeARootLattice n).carrier.subtype) hspan
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp] at hmap
    have hcomp :
        (⇑(TauCeti.IntegralLattice.typeARootLattice n).carrier.subtype ∘
          ⇑(TauCeti.IntegralLattice.typeASimpleRootBasis n)) =
          TauCeti.IntegralLattice.typeASimpleRoot n := by
      ext i j
      exact congrFun (TauCeti.IntegralLattice.coe_typeASimpleRootBasis_apply n i) j
    rw [hcomp] at hmap
    exact hmap.symm
  rw [hcarrier, Submodule.map_span, ← Set.range_comp, Euclidean.rootLatticeA_def]
  have hcomp :
      (⇑(typeARealEmbed n) ∘ TauCeti.IntegralLattice.typeASimpleRoot n) =
        Euclidean.rootLatticeASimpleRoot n := by
    ext i j
    simp [Function.comp]
  rw [hcomp]

/-- For every rank `n : ℕ`, the embedded type `Aₙ` root lattice is an even integral root lattice
inside `EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
theorem typeARootLattice_isEvenRootLattice (n : ℕ) :
    (Submodule.map (typeARealEmbed n)
      (TauCeti.IntegralLattice.typeARootLattice n).carrier).IsEvenRootLattice := by
  rw [map_typeARealEmbed_typeARootLattice, Euclidean.rootLatticeA_def]
  have hspan : Submodule.span ℝ (Set.range (Euclidean.rootLatticeASimpleRoot n)) = ⊤ := by
    have hrange :
        Set.range (Euclidean.rootLatticeASimpleRoot n) =
          Set.range (Euclidean.rootLatticeARealBasis n) := by
      congr 1
      exact funext fun i ↦ (Euclidean.coe_rootLatticeARealBasis_apply n i).symm
    rw [hrange]
    exact (Euclidean.rootLatticeARealBasis n).span_eq
  refine Submodule.isEvenRootLattice_span_of_norm_sq_eq_two hspan ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact norm_sq_rootLatticeASimpleRoot n i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨CartanMatrix.A n i j, inner_rootLatticeASimpleRoot n i j⟩

/-- The `ℤ`-linear equivalence between the rational type `A₂` root lattice carrier and
`Submodule.typeATwoRootLattice` inside `EuclideanSpace.zeroSumHyperplane 3`. -/
noncomputable def typeATwoCarrierEquiv :
    TauCeti.IntegralLattice.typeARootLattice 2 ≃ₗ[ℤ] Submodule.typeATwoRootLattice :=
  LinearEquiv.ofBijective
    ({ toFun := fun x ↦
        ⟨typeARealEmbed 2 x.1, by
          rw [← Euclidean.rootLatticeA_two_eq_typeATwoRootLattice,
            ← map_typeARealEmbed_typeARootLattice 2]
          exact ⟨x.1, x.2, rfl⟩⟩
       map_add' := fun x y ↦ by
        apply Subtype.ext
        exact map_add (typeARealEmbed 2) x.1 y.1
       map_smul' := fun c x ↦ by
        apply Subtype.ext
        exact map_smul (typeARealEmbed 2) c x.1 } :
      TauCeti.IntegralLattice.typeARootLattice 2 →ₗ[ℤ] Submodule.typeATwoRootLattice)
    ⟨fun x y h ↦ by
      apply Subtype.ext
      exact typeARealEmbed_injective 2 (congrArg Subtype.val h),
     fun z ↦ by
      have hz : z.1 ∈
          Submodule.map (typeARealEmbed 2)
            (TauCeti.IntegralLattice.typeARootLattice 2).carrier := by
        rw [map_typeARealEmbed_typeARootLattice 2,
          Euclidean.rootLatticeA_two_eq_typeATwoRootLattice]
        exact z.2
      obtain ⟨x, hx, hxz⟩ := hz
      exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩⟩

/-- Coercing `typeATwoCarrierEquiv x` into `EuclideanSpace.zeroSumHyperplane 3` recovers
`typeARealEmbed 2 x`. -/
@[simp]
theorem coe_typeATwoCarrierEquiv_apply (x : TauCeti.IntegralLattice.typeARootLattice 2) :
    (typeATwoCarrierEquiv x : EuclideanSpace.zeroSumHyperplane 3) = typeARealEmbed 2 x := by rfl

/-- `typeATwoCarrierEquiv` carries the `i`-th simple root basis vector of `typeARootLattice 2` to
`Euclidean.rootLatticeASimpleRoot 2 i`. -/
theorem typeATwoCarrierEquiv_simpleRoot (i : Fin 2) :
    (typeATwoCarrierEquiv (TauCeti.IntegralLattice.typeASimpleRootBasis 2 i) :
      EuclideanSpace.zeroSumHyperplane 3) = Euclidean.rootLatticeASimpleRoot 2 i := by
  rw [coe_typeATwoCarrierEquiv_apply, TauCeti.IntegralLattice.coe_typeASimpleRootBasis_apply,
    typeARealEmbed_apply_simpleRoot]

/-- `typeATwoCarrierEquiv` is an exact isometry transporting the integer bilinear form of
`typeARootLattice 2` to the Euclidean inner product on `EuclideanSpace.zeroSumHyperplane 3`. -/
theorem typeATwo_carrierEquiv_isometry
    (x y : TauCeti.IntegralLattice.typeARootLattice 2) :
    ⟪(typeATwoCarrierEquiv x : EuclideanSpace.zeroSumHyperplane 3),
      (typeATwoCarrierEquiv y : EuclideanSpace.zeroSumHyperplane 3)⟫_ℝ =
      ((TauCeti.IntegralLattice.typeARootLattice 2).integralForm x y : ℝ) := by
  rw [coe_typeATwoCarrierEquiv_apply, coe_typeATwoCarrierEquiv_apply, inner_typeARealEmbed]
  have hq :
      (((TauCeti.IntegralLattice.typeARootLattice 2).integralForm x y : ℤ) : ℚ) =
        (TauCeti.IntegralLattice.typeARootLattice 2).form x y :=
    (TauCeti.IntegralLattice.typeARootLattice 2).integralForm_cast x y
  exact_mod_cast hq.symm

/-- `typeATwoCarrierEquiv` preserves squared norms, sending `integralNorm x` to
`‖typeATwoCarrierEquiv x‖ ^ 2`. -/
theorem typeATwo_carrierEquiv_norm_sq (x : TauCeti.IntegralLattice.typeARootLattice 2) :
    ‖(typeATwoCarrierEquiv x : EuclideanSpace.zeroSumHyperplane 3)‖ ^ 2 =
      ((TauCeti.IntegralLattice.typeARootLattice 2).integralNorm x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, typeATwo_carrierEquiv_isometry,
    TauCeti.IntegralLattice.integralNorm_apply]

end TypeABridge

/-! ## Section 2: Type-`Dₙ` Checkerboard Lattice, Norm-`2` Root Count, and `D₃ ≅ A₃` -/

section TypeDBridge

/-- The canonical `ℤ`-linear isometric embedding of `Fin n → ℚ` into `EuclideanSpace ℝ (Fin n)`
carrying the checkerboard lattice form to the Euclidean inner product. -/
noncomputable def checkerboardRealEmbed (n : ℕ) :
    (Fin n → ℚ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ (x i : ℝ))
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp [zsmul_eq_mul]

/-- The `i`-th coordinate of `checkerboardRealEmbed n x` is `(x i : ℝ)`. -/
@[simp]
theorem coe_checkerboardRealEmbed_apply (n : ℕ) (x : Fin n → ℚ) (i : Fin n) :
    checkerboardRealEmbed n x i = (x i : ℝ) := by rfl

/-- `checkerboardRealEmbed n` is an exact isometry from the bilinear form of `checkerboardLattice n`
to the Euclidean inner product on `EuclideanSpace ℝ (Fin n)`. -/
@[simp]
theorem inner_checkerboardRealEmbed (n : ℕ) (x y : Fin n → ℚ) :
    ⟪checkerboardRealEmbed n x, checkerboardRealEmbed n y⟫_ℝ =
      ((TauCeti.IntegralLattice.checkerboardLattice n).form x y : ℝ) := by
  rw [PiLp.inner_apply, TauCeti.IntegralLattice.checkerboardLattice_form_apply, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, coe_checkerboardRealEmbed_apply, Rat.cast_mul,
    mul_comm]

/-- `checkerboardRealEmbed n` transports the quadratic norm of `checkerboardLattice n` to the
squared Euclidean norm. -/
@[simp]
theorem norm_sq_checkerboardRealEmbed (n : ℕ) (x : Fin n → ℚ) :
    ‖checkerboardRealEmbed n x‖ ^ 2 =
      ((TauCeti.IntegralLattice.checkerboardLattice n).norm x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_checkerboardRealEmbed,
    TauCeti.IntegralLattice.norm_apply]

/-- The coordinatewise embedding `checkerboardRealEmbed n` is injective for every rank `n : ℕ`. -/
theorem checkerboardRealEmbed_injective (n : ℕ) :
    Function.Injective (checkerboardRealEmbed n) := by
  intro x y hxy
  ext i
  have hi : (x i : ℝ) = (y i : ℝ) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hxy
  exact_mod_cast hi

/-- Under `checkerboardRealEmbed n`, the Euclidean inner product with the Conway–Sloane vector
representative `checkerboardVector n` extracts the last coordinate `⊤ : Fin n` as a real
number. -/
theorem inner_checkerboardRealEmbed_checkerboardVector {n : ℕ} [NeZero n] (x : Fin n → ℚ) :
    ⟪checkerboardRealEmbed n x,
      checkerboardRealEmbed n (TauCeti.IntegralLattice.checkerboardVector n)⟫_ℝ = (x ⊤ : ℝ) := by
  rw [inner_checkerboardRealEmbed,
    TauCeti.IntegralLattice.checkerboardLattice_form_checkerboardVector]

/-- The real checkerboard root lattice inside `EuclideanSpace ℝ (Fin n)`, defined as the image of
`TauCeti.IntegralLattice.checkerboardCarrier n` under `checkerboardRealEmbed n`. -/
noncomputable def checkerboardRealSubmodule (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.map (checkerboardRealEmbed n) (TauCeti.IntegralLattice.checkerboardCarrier n)

/-- Definitional characterization of `checkerboardRealSubmodule n` as the `Submodule.map` of
`checkerboardCarrier n` along `checkerboardRealEmbed n`. -/
theorem checkerboardRealSubmodule_def (n : ℕ) :
    checkerboardRealSubmodule n =
      Submodule.map (checkerboardRealEmbed n) (TauCeti.IntegralLattice.checkerboardCarrier n) := by
  rfl

/-- A vector in `EuclideanSpace ℝ (Fin n)` lies in `checkerboardRealSubmodule n` if and only if
every coordinate is an integer and the coordinate sum is an even integer. -/
@[simp, grind =]
theorem mem_checkerboardRealSubmodule_iff (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ checkerboardRealSubmodule n ↔
      (∀ i : Fin n, ∃ m : ℤ, z i = m) ∧ ∃ k : ℤ, ∑ i : Fin n, z i = 2 * (k : ℝ) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hint, k, hk⟩ := (TauCeti.IntegralLattice.mem_checkerboardCarrier_iff x).mp hx
    refine ⟨fun i ↦ ?_, k, ?_⟩
    · obtain ⟨m, hm⟩ := hint i
      exact ⟨m, by simp [hm]⟩
    · have hkR : ((∑ i : Fin n, x i : ℚ) : ℝ) = ((2 * (k : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hk
      simpa [Rat.cast_sum] using hkR
  · rintro ⟨hint, k, hk⟩
    choose m hm using hint
    let x : Fin n → ℚ := fun i ↦ (m i : ℚ)
    have hsumR : ((∑ i : Fin n, m i : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
      push_cast
      simpa [hm] using hk
    have hsumZ : ∑ i : Fin n, m i = 2 * k := by exact_mod_cast hsumR
    have hx : x ∈ TauCeti.IntegralLattice.checkerboardCarrier n := by
      rw [TauCeti.IntegralLattice.mem_checkerboardCarrier_iff]
      refine ⟨fun i ↦ ⟨m i, rfl⟩, k, ?_⟩
      have hq : ((∑ i : Fin n, m i : ℤ) : ℚ) = ((2 * k : ℤ) : ℚ) := by exact_mod_cast hsumZ
      simpa [x] using hq
    refine ⟨x, hx, ?_⟩
    ext i
    simp [x, hm i]

private noncomputable def checkerboardRootGen (n : ℕ) (hn : 2 ≤ n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  insert (e i0 + e i1) (Set.range fun i : {i : Fin n // i ≠ i0} ↦ e i.1 - e i0)

private theorem checkerboardRealSubmodule_eq_span_gen {n : ℕ} (hn : 2 ≤ n) :
    checkerboardRealSubmodule n = Submodule.span ℤ (checkerboardRootGen n hn) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨hint, k, hk⟩ := (mem_checkerboardRealSubmodule_iff n z).mp hz
    choose m hm using hint
    have hsumR : ((∑ i : Fin n, m i : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
      push_cast
      simpa [hm] using hk
    have hsumZ : ∑ i : Fin n, m i = 2 * k := by exact_mod_cast hsumR
    have hmem_add : e i0 + e i1 ∈ Submodule.span ℤ (checkerboardRootGen n hn) :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hmem_diff : ∀ i : Fin n, e i - e i0 ∈ Submodule.span ℤ (checkerboardRootGen n hn) := by
      intro i
      by_cases hi : i = i0
      · subst hi; simp
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨⟨i, hi⟩, rfl⟩)
    have h2e0 : (2 : ℤ) • e i0 ∈ Submodule.span ℤ (checkerboardRootGen n hn) := by
      have heq : (2 : ℤ) • e i0 = (e i0 + e i1) - (e i1 - e i0) := by
        ext j
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul]
        ring
      rw [heq]
      exact Submodule.sub_mem _ hmem_add (hmem_diff i1)
    have hdecomp :
        z = (∑ i : Fin n, m i • (e i - e i0)) + k • ((2 : ℤ) • e i0) := by
      ext j
      have hcoord : ∀ i : Fin n, e i j = if j = i then (1 : ℝ) else 0 := fun i ↦ by
        simp [e, EuclideanSpace.basisFun_apply]
      simp only [PiLp.add_apply, WithLp.ofLp_sum, PiLp.smul_apply, PiLp.sub_apply,
        Finset.sum_apply, zsmul_eq_mul, hcoord, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
      have hfirst : ∑ i : Fin n, (m i : ℝ) * (if j = i then (1 : ℝ) else 0) = (m j : ℝ) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum_cast : (∑ i : Fin n, (m i : ℝ)) = 2 * (k : ℝ) := by
        have : ((∑ i : Fin n, m i : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by exact_mod_cast hsumZ
        simpa using this
      rw [hfirst, hsum_cast, hm j]
      push_cast
      ring
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (m i) (hmem_diff i))
      (Submodule.smul_mem _ k h2e0)
  · rw [Submodule.span_le]
    rintro z (rfl | ⟨⟨i, hi⟩, rfl⟩)
    · rw [SetLike.mem_coe, mem_checkerboardRealSubmodule_iff]
      refine ⟨fun j ↦ ⟨(if j = i0 then 1 else 0) + (if j = i1 then 1 else 0), ?_⟩, 1, ?_⟩
      · simp [i0, i1, EuclideanSpace.basisFun_apply]
      · simp [EuclideanSpace.basisFun_apply, Finset.sum_add_distrib]
        norm_num
    · rw [SetLike.mem_coe, mem_checkerboardRealSubmodule_iff]
      refine ⟨fun j ↦ ⟨(if j = i then 1 else 0) - (if j = i0 then 1 else 0), ?_⟩, 0, ?_⟩
      · simp [i0, EuclideanSpace.basisFun_apply]
      · simp [EuclideanSpace.basisFun_apply, Finset.sum_sub_distrib]

/-- For every rank `n ≥ 2`, the real checkerboard lattice `checkerboardRealSubmodule n` is an even
integral root lattice inside `EuclideanSpace ℝ (Fin n)`. -/
theorem checkerboardRealSubmodule_isEvenRootLattice {n : ℕ} (hn : 2 ≤ n) :
    (checkerboardRealSubmodule n).IsEvenRootLattice := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi1_ne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  rw [checkerboardRealSubmodule_eq_span_gen hn]
  refine Submodule.isEvenRootLattice_span_of_norm_sq_eq_two ?_ ?_ ?_
  · rw [eq_top_iff, ← e.toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hadd : e i0 + e i1 ∈ Submodule.span ℝ (checkerboardRootGen n hn) :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hdiff : ∀ j : Fin n, e j - e i0 ∈ Submodule.span ℝ (checkerboardRootGen n hn) := by
      intro j
      by_cases hj : j = i0
      · subst hj; simp
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨⟨j, hj⟩, rfl⟩)
    have he0 : e i0 ∈ Submodule.span ℝ (checkerboardRootGen n hn) := by
      have heq : e i0 = ((1 : ℝ) / 2) • ((e i0 + e i1) - (e i1 - e i0)) := by
        ext j
        simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
        ring
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hadd (hdiff i1))
    have hei : e i = (e i - e i0) + e i0 := by abel
    rw [SetLike.mem_coe, OrthonormalBasis.coe_toBasis, hei]
    exact Submodule.add_mem _ (hdiff i) he0
  · rintro z (rfl | ⟨⟨i, hi⟩, rfl⟩)
    · rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      have h01 : ⟪e i0, e i1⟫_ℝ = 0 := e.orthonormal.2 hi1_ne.symm
      have h10 : ⟪e i1, e i0⟫_ℝ = 0 := e.orthonormal.2 hi1_ne
      have h00 : ⟪e i0, e i0⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i0, one_pow]
      have h11 : ⟪e i1, e i1⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i1, one_pow]
      linarith
    · rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      have hi0 : ⟪e i, e i0⟫_ℝ = 0 := e.orthonormal.2 hi
      have h0i : ⟪e i0, e i⟫_ℝ = 0 := e.orthonormal.2 (Ne.symm hi)
      have hii : ⟪e i, e i⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
      have h00 : ⟪e i0, e i0⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i0, one_pow]
      linarith
  · intro x hx y hy
    have hsub : checkerboardRootGen n hn ⊆ (checkerboardRealSubmodule n : Set _) := by
      rw [checkerboardRealSubmodule_eq_span_gen hn]
      exact Submodule.subset_span
    obtain ⟨ux, hux, rfl⟩ :=
      Submodule.mem_map.mp (checkerboardRealSubmodule_def n ▸ hsub hx)
    obtain ⟨uy, huy, rfl⟩ :=
      Submodule.mem_map.mp (checkerboardRealSubmodule_def n ▸ hsub hy)
    rw [inner_checkerboardRealEmbed]
    choose mx hmx using ((TauCeti.IntegralLattice.mem_checkerboardCarrier_iff ux).mp hux).1
    choose my hmy using ((TauCeti.IntegralLattice.mem_checkerboardCarrier_iff uy).mp huy).1
    refine ⟨∑ i : Fin n, mx i * my i, ?_⟩
    rw [TauCeti.IntegralLattice.checkerboardLattice_form_apply]
    simp only [hmx, hmy, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Int.cast_sum, Int.cast_mul]

/-- Sharp rank-`1` negative witness: `checkerboardRealSubmodule 1 = 2 ℤ` has no vectors of squared
norm `2`, hence is not an even root lattice. -/
theorem not_isEvenRootLattice_checkerboardRealSubmodule_one :
    ¬ (checkerboardRealSubmodule 1).IsEvenRootLattice := by
  intro h
  have hempty : {α ∈ (checkerboardRealSubmodule 1 : Set (EuclideanSpace ℝ (Fin 1))) |
      ‖α‖ ^ 2 = 2} = ∅ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hα hnorm
    obtain ⟨-, k, hk⟩ := (mem_checkerboardRealSubmodule_iff 1 α).mp hα
    have h0 : α 0 = 2 * (k : ℝ) := by simpa [Fin.sum_univ_one] using hk
    have hnsq : ‖α‖ ^ 2 = (2 * (k : ℝ)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial, h0]
      ring
    rw [hnsq] at hnorm
    have hZ : (4 * k ^ 2 : ℤ) = 2 := by
      have hR : ((4 * k ^ 2 : ℤ) : ℝ) = (2 : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hR
    omega
  have hbot : checkerboardRealSubmodule 1 = ⊥ := by
    rw [h.eq_span_roots, hempty, Submodule.span_empty]
  have hmem : WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ checkerboardRealSubmodule 1 := by
    rw [mem_checkerboardRealSubmodule_iff]
    exact ⟨fun _ ↦ ⟨2, by simp⟩, 1, by simp⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hmem
  norm_num at h0

/-- The explicit rational linear equivalence `ℚ³ ≃ₗ[ℚ] ℚ³` transporting the checkerboard lattice
`D₃` onto the type `A₃` root lattice in simple-root coordinates, mapping `(0, 1, -1) ↦ e₀`,
`(1, -1, 0) ↦ e₁`, and `(0, 1, 1) ↦ e₂`. -/
def typeDThreeToTypeAThreeEquiv : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![(x 0 + x 1 - x 2) / 2, x 0, (x 0 + x 1 + x 2) / 2]
  invFun c := ![c 1, c 0 - c 1 + c 2, -c 0 + c 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a x := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv c := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Coordinate formula for the forward map `typeDThreeToTypeAThreeEquiv`. -/
@[simp]
theorem typeDThreeToTypeAThreeEquiv_apply (x : Fin 3 → ℚ) :
    typeDThreeToTypeAThreeEquiv x =
      ![(x 0 + x 1 - x 2) / 2, x 0, (x 0 + x 1 + x 2) / 2] := by rfl

/-- Coordinate formula for the inverse map `typeDThreeToTypeAThreeEquiv.symm`. -/
@[simp]
theorem typeDThreeToTypeAThreeEquiv_symm_apply (c : Fin 3 → ℚ) :
    typeDThreeToTypeAThreeEquiv.symm c = ![c 1, c 0 - c 1 + c 2, -c 0 + c 2] := by rfl

private theorem typeDThreeToTypeAThreeEquiv_map_form (x y : Fin 3 → ℚ) :
    (TauCeti.IntegralLattice.typeARootLattice 3).form
        (typeDThreeToTypeAThreeEquiv x) (typeDThreeToTypeAThreeEquiv y) =
      (TauCeti.IntegralLattice.checkerboardLattice 3).form x y := by
  rw [TauCeti.IntegralLattice.typeARootLattice_form_apply,
    TauCeti.IntegralLattice.checkerboardLattice_form_apply]
  have hA00 : CartanMatrix.A 3 0 0 = 2 := by decide
  have hA01 : CartanMatrix.A 3 0 1 = -1 := by decide
  have hA02 : CartanMatrix.A 3 0 2 = 0 := by decide
  have hA10 : CartanMatrix.A 3 1 0 = -1 := by decide
  have hA11 : CartanMatrix.A 3 1 1 = 2 := by decide
  have hA12 : CartanMatrix.A 3 1 2 = -1 := by decide
  have hA20 : CartanMatrix.A 3 2 0 = 0 := by decide
  have hA21 : CartanMatrix.A 3 2 1 = -1 := by decide
  have hA22 : CartanMatrix.A 3 2 2 = 2 := by decide
  simp [Fin.sum_univ_three, typeDThreeToTypeAThreeEquiv_apply,
    hA00, hA01, hA02, hA10, hA11, hA12, hA20, hA21, hA22]
  ring

private theorem typeDThreeToTypeAThreeEquiv_map_carrier :
    (TauCeti.IntegralLattice.checkerboardLattice 3).carrier.map
        (typeDThreeToTypeAThreeEquiv.restrictScalars ℤ).toLinearMap =
      (TauCeti.IntegralLattice.typeARootLattice 3).carrier := by
  ext c
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff]
    obtain ⟨hint, m, hm⟩ := (TauCeti.IntegralLattice.mem_checkerboardLattice_carrier_iff x).mp hx
    obtain ⟨z0, hz0⟩ := hint 0
    obtain ⟨z2, hz2⟩ := hint 2
    have hsum : x 0 + x 1 + x 2 = 2 * (m : ℚ) := by
      simpa [Fin.sum_univ_three, add_assoc] using hm
    intro i
    fin_cases i
    · refine ⟨m - z2, ?_⟩
      change ((m - z2 : ℤ) : ℚ) = (x 0 + x 1 - x 2) / 2
      push_cast
      linarith
    · refine ⟨z0, ?_⟩
      change (z0 : ℚ) = x 0
      exact hz0.symm
    · refine ⟨m, ?_⟩
      change (m : ℚ) = (x 0 + x 1 + x 2) / 2
      linarith
  · intro hc
    refine ⟨typeDThreeToTypeAThreeEquiv.symm c, ?_, typeDThreeToTypeAThreeEquiv.apply_symm_apply c⟩
    rw [TauCeti.IntegralLattice.mem_checkerboardLattice_carrier_iff]
    have hci := (TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 3 c).mp hc
    obtain ⟨z0, hz0⟩ := hci 0
    obtain ⟨z1, hz1⟩ := hci 1
    obtain ⟨z2, hz2⟩ := hci 2
    refine ⟨fun i ↦ ?_, z2, ?_⟩
    · fin_cases i
      · exact ⟨z1, by simp [hz1]⟩
      · exact ⟨z0 - z1 + z2, by simp [hz0, hz1, hz2]⟩
      · exact ⟨-z0 + z2, by simp [hz0, hz2]⟩
    · simp [Fin.sum_univ_three, typeDThreeToTypeAThreeEquiv_symm_apply, ← hz0, ← hz1, ← hz2]
      ring

/-- **Accidental root-lattice isometry `D₃ ≅ A₃`**: an explicit integral-lattice isometry from
`checkerboardLattice 3` onto `typeARootLattice 3`. -/
def typeDThreeIsometryTypeAThree :
    TauCeti.IntegralLattice.Isometry
      (TauCeti.IntegralLattice.checkerboardLattice 3)
      (TauCeti.IntegralLattice.typeARootLattice 3) where
  toLinearEquiv := typeDThreeToTypeAThreeEquiv
  map_app' x y := typeDThreeToTypeAThreeEquiv_map_form x y
  map_carrier := typeDThreeToTypeAThreeEquiv_map_carrier

/-- `typeDThreeIsometryTypeAThree` sends the three `D₃` simple roots `(0, 1, -1)`, `(1, -1, 0)`,
and `(0, 1, 1)` to the three `A₃` simple roots. -/
theorem typeDThree_simpleRoot_image :
    typeDThreeIsometryTypeAThree ![0, 1, -1] = TauCeti.IntegralLattice.typeASimpleRoot 3 0 ∧
      typeDThreeIsometryTypeAThree ![1, -1, 0] = TauCeti.IntegralLattice.typeASimpleRoot 3 1 ∧
      typeDThreeIsometryTypeAThree ![0, 1, 1] = TauCeti.IntegralLattice.typeASimpleRoot 3 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i
    change typeDThreeToTypeAThreeEquiv _ i = _
    rw [TauCeti.IntegralLattice.typeASimpleRoot_apply]
    fin_cases i <;> norm_num

/-- The checkerboard lattice `D₃` is isometric to the type `A₃` root lattice. -/
theorem typeDThree_isometric_typeAThree :
    Nonempty (TauCeti.IntegralLattice.Isometry
      (TauCeti.IntegralLattice.checkerboardLattice 3)
      (TauCeti.IntegralLattice.typeARootLattice 3)) :=
  ⟨typeDThreeIsometryTypeAThree⟩

/-- The induced isometry of finite discriminant quadratic modules between `D₃` and `A₃`. -/
noncomputable def typeDThreeDiscriminantQuadraticIsometry :
    TauCeti.FiniteQuadraticModule.Isometry
      ((TauCeti.IntegralLattice.checkerboardLattice 3).discriminantQuadraticModule
        (TauCeti.IntegralLattice.isEven_checkerboardLattice 3))
      ((TauCeti.IntegralLattice.typeARootLattice 3).discriminantQuadraticModule
        (TauCeti.IntegralLattice.isEven_typeARootLattice 3)) :=
  typeDThreeIsometryTypeAThree.discriminantQuadraticIsometry
    (TauCeti.IntegralLattice.isEven_checkerboardLattice 3)

private theorem checkerboardLattice_representationNumber_two_zero :
    (TauCeti.IntegralLattice.checkerboardLattice 0).representationNumber 2 = 0 :=
  TauCeti.IntegralLattice.representationNumber_eq_zero_of_subsingleton (by norm_num)

private theorem checkerboardLattice_representationNumber_two_one :
    (TauCeti.IntegralLattice.checkerboardLattice 1).representationNumber 2 = 0 := by
  rw [(TauCeti.IntegralLattice.isPosDef_checkerboardLattice 1).representationNumber_eq_zero_iff]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hnorm : (TauCeti.IntegralLattice.checkerboardLattice 1).norm x.1 = 2 :=
    (TauCeti.IntegralLattice.mem_vectorsOfNorm).mp hx
  obtain ⟨-, m, hm⟩ := (TauCeti.IntegralLattice.mem_checkerboardLattice_carrier_iff x.1).mp x.2
  have hx0 : x.1 0 = 2 * (m : ℚ) := by simpa [Fin.sum_univ_one] using hm
  rw [TauCeti.IntegralLattice.norm_apply, TauCeti.IntegralLattice.checkerboardLattice_form_apply,
    Fin.sum_univ_one, hx0] at hnorm
  have hZ : (4 * m ^ 2 : ℤ) = 2 := by
    have hq : ((4 * m ^ 2 : ℤ) : ℚ) = 2 := by push_cast; linarith
    exact_mod_cast hq
  omega

private theorem checkerboardLattice_representationNumber_two_two :
    (TauCeti.IntegralLattice.checkerboardLattice 2).representationNumber 2 = 4 := by
  rw [TauCeti.IntegralLattice.representationNumber_def]
  have hmk : ∀ a b : ℤ, Even (a + b) →
      (![(a : ℚ), (b : ℚ)] : Fin 2 → ℚ) ∈
        (TauCeti.IntegralLattice.checkerboardLattice 2).carrier := by
    intro a b ⟨k, hk⟩
    rw [TauCeti.IntegralLattice.mem_checkerboardLattice_carrier_iff]
    refine ⟨fun i ↦ ?_, k, ?_⟩
    · fin_cases i
      · exact ⟨a, by simp⟩
      · exact ⟨b, by simp⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hq : ((a + b : ℤ) : ℚ) = ((k + k : ℤ) : ℚ) := by exact_mod_cast hk
      push_cast at hq
      linarith
  let v1 : TauCeti.IntegralLattice.checkerboardLattice 2 :=
    ⟨![1, 1], hmk 1 1 ⟨1, by omega⟩⟩
  let v2 : TauCeti.IntegralLattice.checkerboardLattice 2 :=
    ⟨![1, -1], hmk 1 (-1) ⟨0, by omega⟩⟩
  let v3 : TauCeti.IntegralLattice.checkerboardLattice 2 :=
    ⟨![-1, 1], hmk (-1) 1 ⟨0, by omega⟩⟩
  let v4 : TauCeti.IntegralLattice.checkerboardLattice 2 :=
    ⟨![-1, -1], hmk (-1) (-1) ⟨-1, by omega⟩⟩
  have hset :
      (TauCeti.IntegralLattice.checkerboardLattice 2).vectorsOfNorm 2 = {v1, v2, v3, v4} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hnorm : (TauCeti.IntegralLattice.checkerboardLattice 2).norm x.1 = 2 :=
        (TauCeti.IntegralLattice.mem_vectorsOfNorm).mp hx
      obtain ⟨hint, -, -⟩ :=
        (TauCeti.IntegralLattice.mem_checkerboardLattice_carrier_iff x.1).mp x.2
      obtain ⟨a, ha⟩ := hint 0
      obtain ⟨b, hb⟩ := hint 1
      rw [TauCeti.IntegralLattice.norm_apply,
        TauCeti.IntegralLattice.checkerboardLattice_form_apply, Fin.sum_univ_two, ha, hb] at hnorm
      have hab : a * a + b * b = 2 := by exact_mod_cast hnorm
      have ha_le : a ≤ 1 := by nlinarith
      have ha_ge : -1 ≤ a := by nlinarith
      have hb_le : b ≤ 1 := by nlinarith
      have hb_ge : -1 ≤ b := by nlinarith
      have ha_ne : a ≠ 0 := by
        intro h0; subst h0; nlinarith
      have hb_ne : b ≠ 0 := by
        intro h0; subst h0; nlinarith
      have ha_cases : a = 1 ∨ a = -1 := by omega
      have hb_cases : b = 1 ∨ b = -1 := by omega
      rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
      · left; apply Subtype.ext; ext i; fin_cases i <;> simp [v1, ha, hb]
      · right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [v2, ha, hb]
      · right; right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [v3, ha, hb]
      · right; right; right; apply Subtype.ext; ext i; fin_cases i <;> simp [v4, ha, hb]
    · rintro (rfl | rfl | rfl | rfl) <;>
      · rw [TauCeti.IntegralLattice.mem_vectorsOfNorm, TauCeti.IntegralLattice.norm_apply,
          TauCeti.IntegralLattice.checkerboardLattice_form_apply, Fin.sum_univ_two]
        norm_num [v1, v2, v3, v4]
  rw [hset]
  have h12 : v1 ≠ v2 := fun h ↦ by
    have := congrArg (fun u : TauCeti.IntegralLattice.checkerboardLattice 2 ↦ u.1 1) h
    norm_num [v1, v2] at this
  have h13 : v1 ≠ v3 := fun h ↦ by
    have := congrArg (fun u : TauCeti.IntegralLattice.checkerboardLattice 2 ↦ u.1 0) h
    norm_num [v1, v3] at this
  have h14 : v1 ≠ v4 := fun h ↦ by
    have := congrArg (fun u : TauCeti.IntegralLattice.checkerboardLattice 2 ↦ u.1 0) h
    norm_num [v1, v4] at this
  have h23 : v2 ≠ v3 := fun h ↦ by
    have := congrArg (fun u : TauCeti.IntegralLattice.checkerboardLattice 2 ↦ u.1 0) h
    norm_num [v2, v3] at this
  have h24 : v2 ≠ v4 := fun h ↦ by
    have := congrArg (fun u : TauCeti.IntegralLattice.checkerboardLattice 2 ↦ u.1 0) h
    norm_num [v2, v4] at this
  have h34 : v3 ≠ v4 := fun h ↦ by
    have := congrArg (fun u : TauCeti.IntegralLattice.checkerboardLattice 2 ↦ u.1 1) h
    norm_num [v3, v4] at this
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
    Set.ncard_insert_of_notMem (by simp [h23, h24]),
    Set.ncard_insert_of_notMem (by simp [h34]), Set.ncard_singleton]

/-- For every rank `n : ℕ`, the checkerboard lattice `checkerboardLattice n` has exactly
`2 n (n - 1)` vectors of norm `2`. -/
theorem checkerboardLattice_representationNumber_two (n : ℕ) :
    (TauCeti.IntegralLattice.checkerboardLattice n).representationNumber 2 = 2 * n * (n - 1) := by
  match n with
  | 0 => exact checkerboardLattice_representationNumber_two_zero
  | 1 => exact checkerboardLattice_representationNumber_two_one
  | 2 => exact checkerboardLattice_representationNumber_two_two
  | 3 =>
    rw [typeDThreeIsometryTypeAThree.representationNumber_eq 2,
      TauCeti.IntegralLattice.representationNumber_typeARootLattice_two 3]
  | n + 4 =>
    have hn : 4 ≤ n + 4 := by omega
    have ht : (TauCeti.DynkinType.D (n + 4)).IsSimplyLaced :=
      TauCeti.DynkinType.isSimplyLaced_D (n + 4)
    have hv : (TauCeti.DynkinType.D (n + 4)).Valid :=
      TauCeti.DynkinType.valid_D.mpr hn
    have hiso := TauCeti.DynkinType.rootLatticeIsometryCheckerboard (n + 4) hn ht
    rw [← hiso.representationNumber_eq 2,
      (TauCeti.DynkinType.D (n + 4)).representationNumber_rootLattice_two ht hv,
      TauCeti.DynkinType.numRoots_D]

/-- Every checkerboard lattice `checkerboardLattice n` is even and has `2 n (n - 1)` norm-`2`
vectors. -/
theorem checkerboardLattice_isEven_normTwoRoots (n : ℕ) :
    (TauCeti.IntegralLattice.checkerboardLattice n).IsEven ∧
      (TauCeti.IntegralLattice.checkerboardLattice n).representationNumber 2 = 2 * n * (n - 1) :=
  ⟨TauCeti.IntegralLattice.isEven_checkerboardLattice n,
    checkerboardLattice_representationNumber_two n⟩

end TypeDBridge

/-! ## Section 3: Weight Lattice, Connection Index, and Fundamental-Weight Duality -/

section WeightLatticeBridge

/-- For any crystallographic root system `P` over a characteristic-zero commutative ring, the root
lattice lies inside the weight lattice with relative index and quotient-group cardinality both
equal to `|det C(b)|`. -/
theorem rootSublattice_le_weightLattice_cartanIndex
    {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsRootSystem]
    [P.IsCrystallographic] [DecidableEq ι] (b : P.Base) :
    P.rootSpan ℤ ≤ P.weightLattice ∧
      (P.rootSpan ℤ).toAddSubgroup.relIndex P.weightLattice.toAddSubgroup =
        b.cartanMatrix.det.natAbs ∧
      Nat.card (P.weightLattice.toAddSubgroup ⧸
        (P.rootSpan ℤ).toAddSubgroup.addSubgroupOf P.weightLattice.toAddSubgroup) =
        b.cartanMatrix.det.natAbs := by
  refine ⟨P.rootSpan_le_weightLattice, b.relIndex_rootSpan_weightLattice, ?_⟩
  rw [← AddSubgroup.index, ← AddSubgroup.relIndex, b.relIndex_rootSpan_weightLattice]

/-- Both the ambient fundamental-weight `R`-basis `b.fundamentalWeightBasis` and the integral
weight-lattice `ℤ`-basis `b.weightLatticeBasis` pair with simple coroots by the Kronecker delta,
and every integral weight `x : P.weightLattice` expands uniquely in `b.fundamentalWeightBasis`
with integer coordinates `b.weightLatticeBasis.repr x`. -/
theorem fundamentalWeight_simpleRoot_kronecker
    {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsRootSystem]
    [DecidableEq ι] (b : P.Base) :
    (∀ i j : b.support,
      P.toLinearMap (b.fundamentalWeightBasis i) (P.coroot j) = if i = j then 1 else 0) ∧
    (∀ i j : b.support,
      P.toLinearMap (b.weightLatticeBasis i : M) (P.coroot j) = if i = j then 1 else 0) ∧
    (∀ x : P.weightLattice,
      (x : M) = ∑ i : b.support, (b.weightLatticeBasis.repr x i) • b.fundamentalWeightBasis i) := by
  refine ⟨fun i j ↦ b.toLinearMap_fundamentalWeightBasis_coroot i j,
    fun i j ↦ by rw [b.coe_weightLatticeBasis, b.toLinearMap_fundamentalWeightBasis_coroot],
    fun x ↦ ?_⟩
  have hrepr := congrArg (fun u : P.weightLattice ↦ (u : M)) (b.weightLatticeBasis.sum_repr x).symm
  rw [Submodule.coe_sum] at hrepr
  refine hrepr.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Submodule.coe_smul, b.coe_weightLatticeBasis]

private def typeAZeroSumFundWeight (n : ℕ) (i : Fin n) :
    TauCeti.singleParityCheckCode ℚ (Fin (n + 1)) :=
  ⟨fun j ↦ (if j.val ≤ i.val then (1 : ℚ) else 0) - ((i.val : ℚ) + 1) / ((n : ℚ) + 1), by
    rw [TauCeti.mem_singleParityCheckCode, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard :
        ∑ j : Fin (n + 1), (if j.val ≤ i.val then (1 : ℚ) else 0) = (i.val : ℚ) + 1 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt :
          (Finset.univ.filter fun j : Fin (n + 1) ↦ j.val ≤ i.val).card = i.val + 1 := by
        have heq : (Finset.univ.filter fun j : Fin (n + 1) ↦ j.val ≤ i.val) =
            Finset.Iic i.castSucc := by
          ext j
          simp [Finset.mem_Iic, Fin.le_iff_val_le_val]
        rw [heq, Fin.card_Iic]
        simp
      rw [hfilt]
      push_cast
      rfl
    rw [hcard]
    have hden : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring⟩

/-- The `i`-th fundamental weight vector in the ambient rational space `Fin n → ℚ` of
`typeARootLattice n`, obtained by pulling back the zero-sum hyperplane fundamental weight
`wᵢ(j) = 1_{j ≤ i} - (i + 1) / (n + 1)` along `typeAIsometryZeroSumLattice n`. -/
noncomputable def typeAFundamentalWeightBasisVec (n : ℕ) (i : Fin n) : Fin n → ℚ :=
  (TauCeti.IntegralLattice.typeAIsometryZeroSumLattice n).symm (typeAZeroSumFundWeight n i)

/-- The `i`-th explicit fundamental weight vector `typeAFundamentalWeightBasisVec n i` pairs with
the `j`-th simple root `typeASimpleRoot n j` by the Kronecker delta `δ_{i, j}`. -/
@[simp]
theorem form_typeAFundamentalWeightBasisVec_simpleRoot (n : ℕ) (i j : Fin n) :
    (TauCeti.IntegralLattice.typeARootLattice n).form
        (typeAFundamentalWeightBasisVec n i) (TauCeti.IntegralLattice.typeASimpleRoot n j) =
      if i = j then 1 else 0 := by
  have hiso :=
    (TauCeti.IntegralLattice.typeAIsometryZeroSumLattice n).map_app
      (typeAFundamentalWeightBasisVec n i) (TauCeti.IntegralLattice.typeASimpleRoot n j)
  have happ :
      TauCeti.IntegralLattice.typeAIsometryZeroSumLattice n
        (typeAFundamentalWeightBasisVec n i) = typeAZeroSumFundWeight n i :=
    (TauCeti.IntegralLattice.typeAIsometryZeroSumLattice n).apply_symm_apply _
  rw [← hiso, happ,
    TauCeti.IntegralLattice.zeroSumLattice_form, TauCeti.IntegralLattice.zeroSumForm_apply,
    TauCeti.IntegralLattice.typeAIsometryZeroSumLattice_typeASimpleRoot]
  simp only [dotProduct, typeAZeroSumFundWeight, TauCeti.IntegralLattice.zeroSumSimpleRoot_apply,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  have h1 :
      ∑ k : Fin (n + 1),
        (if k = j.castSucc then
          (if k.val ≤ i.val then (1 : ℚ) else 0) - ((i.val : ℚ) + 1) / ((n : ℚ) + 1)
        else 0) =
        (if j.val ≤ i.val then (1 : ℚ) else 0) - ((i.val : ℚ) + 1) / ((n : ℚ) + 1) := by
    rw [Finset.sum_eq_single j.castSucc]
    · simp
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 :
      ∑ k : Fin (n + 1),
        (if k = j.succ then
          (if k.val ≤ i.val then (1 : ℚ) else 0) - ((i.val : ℚ) + 1) / ((n : ℚ) + 1)
        else 0) =
        (if j.val + 1 ≤ i.val then (1 : ℚ) else 0) - ((i.val : ℚ) + 1) / ((n : ℚ) + 1) := by
    rw [Finset.sum_eq_single j.succ]
    · simp
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (i.val + 1 ≤ i.val) := by omega
    simp [hnot]
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    by_cases hlt : j.val < i.val
    · have hle1 : j.val ≤ i.val := by omega
      have hle2 : j.val + 1 ≤ i.val := by omega
      simp [hij, hle1, hle2]
    · have hnot1 : ¬ (j.val ≤ i.val) := by omega
      have hnot2 : ¬ (j.val + 1 ≤ i.val) := by omega
      simp [hij, hnot1, hnot2]

/-- Every fundamental weight vector `typeAFundamentalWeightBasisVec n i` lies in the dual lattice
`(typeARootLattice n).dualCarrier`. -/
theorem typeAFundamentalWeightBasisVec_mem_dualCarrier (n : ℕ) (i : Fin n) :
    typeAFundamentalWeightBasisVec n i ∈
      (TauCeti.IntegralLattice.typeARootLattice n).dualCarrier := by
  rw [TauCeti.IntegralLattice.mem_dualCarrier_typeARootLattice_iff]
  intro j k
  have happ :
      TauCeti.IntegralLattice.typeAIsometryZeroSumLattice n
        (typeAFundamentalWeightBasisVec n i) = typeAZeroSumFundWeight n i :=
    (TauCeti.IntegralLattice.typeAIsometryZeroSumLattice n).apply_symm_apply _
  rw [happ]
  refine ⟨(if j.val ≤ i.val then 1 else 0) - (if k.val ≤ i.val then 1 else 0), ?_⟩
  simp only [typeAZeroSumFundWeight, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
  ring

/-- For `n > 0`, the `0`-th fundamental weight vector `typeAFundamentalWeightBasisVec n ⟨0, hn⟩`
coincides with `TauCeti.IntegralLattice.typeAFundamentalWeight n`. -/
theorem typeAFundamentalWeightBasisVec_zero_eq {n : ℕ} (hn : 0 < n) :
    typeAFundamentalWeightBasisVec n ⟨0, hn⟩ =
      TauCeti.IntegralLattice.typeAFundamentalWeight n := by
  apply EquivLike.injective (TauCeti.IntegralLattice.typeAIsometryZeroSumLattice n)
  ext j
  have happ :
      TauCeti.IntegralLattice.typeAIsometryZeroSumLattice n
        (typeAFundamentalWeightBasisVec n ⟨0, hn⟩) = typeAZeroSumFundWeight n ⟨0, hn⟩ :=
    (TauCeti.IntegralLattice.typeAIsometryZeroSumLattice n).apply_symm_apply _
  rw [happ,
    TauCeti.IntegralLattice.typeAIsometryZeroSumLattice_typeAFundamentalWeight_apply]
  have hle : j.val ≤ 0 ↔ j = 0 := ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ by simp [h]⟩
  simp only [typeAZeroSumFundWeight, hle, Nat.cast_zero, zero_add]

/-- For every `n ≥ 1`, the connection index `[Λ_W(Aₙ) : Λ_R(Aₙ)]` of the rational type `Aₙ` root
system coincides with the discriminant-group cardinality
`Nat.card (typeARootLattice n).DiscriminantGroup = n + 1`. -/
theorem typeA_connectionIndex_eq_discriminantCard (n : ℕ) (hn : 1 ≤ n) :
    let ht : (TauCeti.DynkinType.A n).Valid := TauCeti.DynkinType.valid_A.mpr hn
    (((TauCeti.DynkinType.A n).rationalRootSystem ht).rootSpan ℤ).toAddSubgroup.relIndex
        ((TauCeti.DynkinType.A n).rationalRootSystem ht).weightLattice.toAddSubgroup =
        Nat.card (TauCeti.IntegralLattice.typeARootLattice n).DiscriminantGroup ∧
      Nat.card (TauCeti.IntegralLattice.typeARootLattice n).DiscriminantGroup = n + 1 := by
  intro ht
  have hcard :
      Nat.card (TauCeti.IntegralLattice.typeARootLattice n).DiscriminantGroup = n + 1 :=
    TauCeti.IntegralLattice.natCard_discriminantGroup_typeARootLattice n
  have hidx :=
    (rootSublattice_le_weightLattice_cartanIndex
      ((TauCeti.DynkinType.A n).rationalBase ht)).2.1
  have hdet : ((TauCeti.DynkinType.A n).rationalBase ht).cartanMatrix.det = (n : ℤ) + 1 := by
    let e := (TauCeti.DynkinType.A n).simpleSupportEquiv ht
    have hsub :
        ((TauCeti.DynkinType.A n).rationalBase ht).cartanMatrix.submatrix e e =
          (TauCeti.DynkinType.A n).cartanMatrix := by
      ext i j
      rw [Matrix.submatrix_apply, TauCeti.DynkinType.cartanMatrix_rationalBase]
    have hdetA : (TauCeti.DynkinType.A n).cartanMatrix.det = (n : ℤ) + 1 := by
      rw [TauCeti.DynkinType.cartanMatrix_A]
      exact CartanMatrix.A_det n
    rw [← Matrix.det_submatrix_equiv_self e, hsub, hdetA]
  rw [hdet] at hidx
  have hnat : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  exact ⟨by rw [hidx, hnat, hcard], hcard⟩

/-- For every `n ≥ 4`, the connection index `[Λ_W(Dₙ) : Λ_R(Dₙ)]` of the rational type `Dₙ` root
system coincides with the discriminant-group cardinality
`Nat.card (checkerboardLattice n).DiscriminantGroup = 4`. -/
theorem typeD_connectionIndex_eq_discriminantCard (n : ℕ) (hn : 4 ≤ n) :
    let ht : (TauCeti.DynkinType.D n).Valid := TauCeti.DynkinType.valid_D.mpr hn
    (((TauCeti.DynkinType.D n).rationalRootSystem ht).rootSpan ℤ).toAddSubgroup.relIndex
        ((TauCeti.DynkinType.D n).rationalRootSystem ht).weightLattice.toAddSubgroup =
        Nat.card (TauCeti.IntegralLattice.checkerboardLattice n).DiscriminantGroup ∧
      Nat.card (TauCeti.IntegralLattice.checkerboardLattice n).DiscriminantGroup = 4 := by
  intro ht
  have : NeZero n := ⟨by omega⟩
  have hcard :
      Nat.card (TauCeti.IntegralLattice.checkerboardLattice n).DiscriminantGroup = 4 :=
    TauCeti.IntegralLattice.natCard_discriminantGroup_checkerboardLattice n
  have hidx :=
    (rootSublattice_le_weightLattice_cartanIndex
      ((TauCeti.DynkinType.D n).rationalBase ht)).2.1
  have hdet : ((TauCeti.DynkinType.D n).rationalBase ht).cartanMatrix.det = 4 := by
    let e := (TauCeti.DynkinType.D n).simpleSupportEquiv ht
    have hsub :
        ((TauCeti.DynkinType.D n).rationalBase ht).cartanMatrix.submatrix e e =
          (TauCeti.DynkinType.D n).cartanMatrix := by
      ext i j
      rw [Matrix.submatrix_apply, TauCeti.DynkinType.cartanMatrix_rationalBase]
    have hdetD : (TauCeti.DynkinType.D n).cartanMatrix.det = 4 := by
      rw [TauCeti.DynkinType.cartanMatrix_D]
      exact CartanMatrix.D_det (by omega)
    rw [← Matrix.det_submatrix_equiv_self e, hsub, hdetD]
  rw [hdet] at hidx
  exact ⟨by rw [hidx, hcard]; rfl, hcard⟩

/-! ## Section 4: Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Concrete `A₂` non-vacuity witness: the embedded `typeARootLattice 2` equals
`Submodule.typeATwoRootLattice`, is an even root lattice, has `6` norm-`2` roots, and has
discriminant-group order `3`. -/
theorem typeATwo_bridge_witness :
    Submodule.typeATwoRootLattice.IsEvenRootLattice ∧
      (TauCeti.IntegralLattice.typeARootLattice 2).representationNumber 2 = 6 ∧
      Nat.card (TauCeti.IntegralLattice.typeARootLattice 2).DiscriminantGroup = 3 :=
  ⟨by
    have h := typeARootLattice_isEvenRootLattice 2
    rwa [map_typeARealEmbed_typeARootLattice 2,
      Euclidean.rootLatticeA_two_eq_typeATwoRootLattice] at h,
   TauCeti.IntegralLattice.representationNumber_typeARootLattice_two 2,
   (typeA_connectionIndex_eq_discriminantCard 2 (by decide)).2⟩

/-- Concrete `D₃ ≅ A₃` witness: `checkerboardLattice 3` is isometric to `typeARootLattice 3`,
both have `12` norm-`2` roots, and their discriminant groups have order `4`. -/
theorem typeDThree_typeAThree_witness :
    Nonempty (TauCeti.IntegralLattice.Isometry
      (TauCeti.IntegralLattice.checkerboardLattice 3)
      (TauCeti.IntegralLattice.typeARootLattice 3)) ∧
      (TauCeti.IntegralLattice.checkerboardLattice 3).representationNumber 2 = 12 ∧
      (TauCeti.IntegralLattice.typeARootLattice 3).representationNumber 2 = 12 ∧
      Nat.card (TauCeti.IntegralLattice.checkerboardLattice 3).DiscriminantGroup = 4 :=
  ⟨typeDThree_isometric_typeAThree,
    checkerboardLattice_representationNumber_two 3,
    TauCeti.IntegralLattice.representationNumber_typeARootLattice_two 3,
    TauCeti.IntegralLattice.natCard_discriminantGroup_checkerboardLattice 3⟩

/-- Concrete `D₄` versus `D₁` sharpness witness: `checkerboardRealSubmodule 4` is an even root
lattice with `24` norm-`2` roots and connection index `4`, whereas `checkerboardRealSubmodule 1`
has `0` norm-`2` roots and fails `IsEvenRootLattice`. -/
theorem typeDFour_vs_typeDOne_witness :
    (checkerboardRealSubmodule 4).IsEvenRootLattice ∧
      ¬ (checkerboardRealSubmodule 1).IsEvenRootLattice ∧
      (TauCeti.IntegralLattice.checkerboardLattice 4).representationNumber 2 = 24 ∧
      (TauCeti.IntegralLattice.checkerboardLattice 1).representationNumber 2 = 0 ∧
      Nat.card (TauCeti.IntegralLattice.checkerboardLattice 4).DiscriminantGroup = 4 :=
  ⟨checkerboardRealSubmodule_isEvenRootLattice (by decide),
    not_isEvenRootLattice_checkerboardRealSubmodule_one,
    checkerboardLattice_representationNumber_two 4,
    checkerboardLattice_representationNumber_two 1,
    (typeD_connectionIndex_eq_discriminantCard 4 (by decide)).2⟩

end WeightLatticeBridge

end LinearAlgebra.ADERootWeightLatticeInterop
