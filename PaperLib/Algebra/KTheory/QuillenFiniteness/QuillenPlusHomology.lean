/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Module.AbelianSerreClass
public import PaperLib.GroupTheory.Abelianization.PerfectQuotient
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.PlusConstruction
public import Mathlib.Algebra.Exact.Basic

import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Low-Degree Plus-Construction Bridge and Algebraic Postnikov–Hurewicz Finiteness

This module develops the low-degree algebraic plus-construction bridge for `GL_∞(R)` and
`E_∞(R)` together with an abstract algebraic Postnikov–Hurewicz graded abelian group package
modelling Quillen's homology-to-homotopy finite-generation and rational primitive arguments
(Quillen 1973, §1 and Theorem 1; Weibel 2013, Chapter IV, §1; Serre 1953). All results are
proved unconditionally under standard Lean axioms.

1. **Low-Degree $K_1$–$K_2$–$H_*(E_\infty(R))$ Plus-Construction Bridge**:
   Identification `E_∞(R) = [GL_∞(R), GL_∞(R)]`, quotient isomorphism
   `GL_∞(R) ⧸ E_∞(R) ≃* K₁(R)`, degree-1 group homology identifications
   `H₁(GL_∞(R), ℤ) ≃+ Additive (K₁(R))` and `H₁(GL_∞(R) ⧸ E_∞(R), ℤ) ≃+ Additive (K₁(R))`,
   vanishing of `Abelianization (E_∞(R))` and `H₁(E_∞(R), ℤ)`, and the Serre rationalization
   finiteness criterion for `K₂(R)`.
2. **Algebraic Postnikov–Hurewicz Transfer and Rational Primitives**:
   Unbundled theorems `isTorsion_ker_of_ratHurewicz` (rational Hurewicz injectivity forces the
   integral Hurewicz kernel to be `ℤ`-torsion) and `finite_int_graded_of_exact_obstruction`
   (strong-induction finite-generation transfer across Postnikov obstruction exact sequences),
   together with the abstract graded algebraic package `QuillenPlusSpace` (which axiomatizes the
   graded homotopy, homology, and obstruction groups, exactness, and rational primitive
   identifications without constructing the topological space `BGL_∞(R)^+`), yielding torsion
   and finiteness of Hurewicz kernels, cardinal and `finrank` Milnor–Moore dimension bounds, and
   even-degree finiteness when rational primitives vanish.

## Main definitions

* `quotientElementarySubgroupMulEquivK1`:
  canonical isomorphism `(GL_∞(R) ⧸ E_∞(R)) ≃* K₁(R)`.
* `H1StableGLAddEquivK1`:
  degree-1 homology isomorphism `H₁(GL_∞(R), ℤ) ≃+ Additive (K₁(R))`.
* `H1QuotientElementaryAddEquivK1`:
  quotient homology isomorphism `H₁(GL_∞(R) ⧸ E_∞(R), ℤ) ≃+ Additive (K₁(R))`.
* `QuillenPlusSpace`:
  abstract algebraic Postnikov–Hurewicz graded abelian group package.
* `QuillenPlusSpace.ratHurewiczHom`:
  rationalized Hurewicz map `(ℚ ⊗[ℤ] X.K m) →ₗ[ℚ] (ℚ ⊗[ℤ] X.H m)`.

## Main results

* `elementarySubgroup_eq_commutator_stableGL`, `subsingleton_abelianization_elementarySubgroup`,
  `subsingleton_H1_elementarySubgroup`, `finite_K2_of_fg_and_ratTensor_subsingleton`:
  low-degree plus-construction bridge for `E_∞(R)`, `K₁(R)`, and `K₂(R)`.
* `isTorsion_ker_of_ratHurewicz`, `finite_int_graded_of_exact_obstruction`: unbundled rational
  Hurewicz torsion theorem and graded Postnikov finite-generation transfer.
* `QuillenPlusSpace.ratHurewiczHom_tmul`, `QuillenPlusSpace.subtype_comp_ratHurewicz`,
  `QuillenPlusSpace.ratHurewiczHom_injective`, `QuillenPlusSpace.range_ratHurewiczHom_eq_prim`,
  `QuillenPlusSpace.isTorsion_ker_hurewicz`, `QuillenPlusSpace.finite_int_K`,
  `QuillenPlusSpace.finite_ker_hurewicz`, `QuillenPlusSpace.finite_int_coker_hurewicz`,
  `QuillenPlusSpace.rank_ratTensor_K_eq_prim`, `QuillenPlusSpace.finrank_ratTensor_K_eq_prim`,
  `QuillenPlusSpace.rank_ratTensor_K_le`, `QuillenPlusSpace.finrank_ratTensor_K_le_of_finite_rat`,
  `QuillenPlusSpace.finrank_ratTensor_K_le`, `QuillenPlusSpace.isTorsion_K_of_subsingleton_prim`,
  `QuillenPlusSpace.finite_K_of_subsingleton_prim`, `QuillenPlusSpace.finite_K_even`,
  `QuillenPlusSpace.finite_K_even_of_finrank_prim_eq_zero`: rational Hurewicz properties,
  Milnor–Moore dimension bounds, and even-degree finiteness on `QuillenPlusSpace`.

## References

* D. Quillen, *Finite generation of the groups $K_i$ of rings of algebraic integers*, in
  *Algebraic K-Theory I* (Seattle, 1972), Lecture Notes in Mathematics **341**, Springer,
  Berlin, 1973, 179–198, `doi:10.1007/bfb0067056`.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. (2) **58**
  (1953), 258–294, `doi:10.2307/1969789`.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, American Mathematical Society, 2013.
-/

public section

noncomputable section

open Function Subgroup TensorProduct
open PaperLib.Algebra.Module
open PaperLib.GroupTheory.Abelianization

namespace PaperLib.Algebra.KTheory.QuillenFiniteness.QuillenPlusHomology

universe u

/-! ## 1. Low-Degree `K₁`–`K₂`–`H_*(E_∞(R))` Plus-Construction Bridge -/

section PlusBridgeK1K2

/-- **Whitehead commutator identity in the stable limit**: the elementary subgroup `E_∞(R)`
coincides with `_root_.commutator (TauCeti.StableGeneralLinearGroup R)`. -/
theorem elementarySubgroup_eq_commutator_stableGL (R : Type u) [Ring R] :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup R =
      _root_.commutator (TauCeti.StableGeneralLinearGroup R) :=
  TauCeti.StableGeneralLinearGroup.elementarySubgroup_eq_commutator

/-- Canonical group isomorphism `(GL_∞(R) ⧸ E_∞(R)) ≃* K₁(R)` identifying the stable quotient by
elementary matrices with Whitehead's `K₁(R)`. -/
def quotientElementarySubgroupMulEquivK1 (R : Type u) [Ring R] :
    (TauCeti.StableGeneralLinearGroup R ⧸
        TauCeti.StableGeneralLinearGroup.elementarySubgroup R) ≃*
      TauCeti.AlgebraicK1 R :=
  TauCeti.AlgebraicK1.quotientElementarySubgroupEquiv R

/-- **Group-homology identification of `K₁(R)`**: `H₁(GL_∞(R), ℤ) ≃+ Additive (K₁(R))`. -/
def H1StableGLAddEquivK1 (R : Type) [Ring R] :
    groupHomology.H1 (Rep.trivial ℤ (TauCeti.StableGeneralLinearGroup R) ℤ) ≃+
      Additive (TauCeti.AlgebraicK1 R) :=
  PerfectQuotient.H1TrivialIntAddEquiv (TauCeti.StableGeneralLinearGroup R)

/-- **Plus-quotient `H₁`-invariance for `GL_∞(R) ⧸ E_∞(R)`**:
`H₁(GL_∞(R) ⧸ E_∞(R), ℤ) ≃+ Additive (K₁(R))`. -/
def H1QuotientElementaryAddEquivK1 (R : Type) [Ring R] :
    groupHomology.H1
        (Rep.trivial ℤ
          (TauCeti.StableGeneralLinearGroup R ⧸
            TauCeti.StableGeneralLinearGroup.elementarySubgroup R) ℤ) ≃+
      Additive (TauCeti.AlgebraicK1 R) :=
  (PerfectQuotient.plusQuotientH1AddEquiv (TauCeti.StableGeneralLinearGroup R)
    (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)).trans (H1StableGLAddEquivK1 R)

/-- The abelianization of the stable elementary subgroup `E_∞(R)` is a subsingleton. -/
theorem subsingleton_abelianization_elementarySubgroup (R : Type u) [Ring R] :
    Subsingleton (Group.Abelianization (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)) :=
  QuotientGroup.subsingleton_iff.mpr Group.IsPerfect.commutator_eq_top

/-- Integral first homology `H₁(E_∞(R), ℤ)` vanishes for every associative unital ring `R` in
`Type`. -/
theorem subsingleton_H1_elementarySubgroup (R : Type) [Ring R] :
    Subsingleton (groupHomology.H1
      (Rep.trivial ℤ (TauCeti.StableGeneralLinearGroup.elementarySubgroup R) ℤ)) :=
  (PerfectQuotient.isPerfect_iff_subsingleton_H1 _).mp inferInstance

/-- **Milnor `K₂(R)` Finiteness Criterion**: if `Additive (AlgebraicK2 R)` is finitely generated
over `ℤ` and `ℚ ⊗[ℤ] Additive (AlgebraicK2 R)` is `Subsingleton`, then `AlgebraicK2 R` is
finite. -/
theorem finite_K2_of_fg_and_ratTensor_subsingleton (R : Type u) [Ring R]
    (hfg : Module.Finite ℤ (Additive (AlgebraicK2 R)))
    (hrat : Subsingleton (ℚ ⊗[ℤ] Additive (AlgebraicK2 R))) :
    Finite (AlgebraicK2 R) := by
  have : Finite (Additive (AlgebraicK2 R)) :=
    AbelianSerreClass.finite_iff_fg_and_subsingleton_ratTensor.mpr ⟨hfg, hrat⟩
  exact Finite.of_equiv (Additive (AlgebraicK2 R)) Additive.toMul

end PlusBridgeK1K2

/-! ## 2. Algebraic Postnikov–Hurewicz Transfer and Rational Primitives -/

section PostnikovHurewicz

open scoped nonZeroDivisors

/-- **Rational Hurewicz Kernel Torsion Theorem**: if an additive homomorphism `h : K →+ H` becomes
isomorphic over `ℚ` onto a subspace `Prim ≤ ℚ ⊗[ℤ] H` compatibly with base change `q ⊗ₜ x ↦
q ⊗ₜ h x`, then `h.ker` is a `ℤ`-torsion module. -/
theorem isTorsion_ker_of_ratHurewicz {K H : Type u} [AddCommGroup K] [AddCommGroup H]
    (h : K →+ H) (Prim : Submodule ℚ (ℚ ⊗[ℤ] H))
    (e : (ℚ ⊗[ℤ] K) ≃ₗ[ℚ] Prim)
    (he : ∀ (q : ℚ) (x : K), (e (q ⊗ₜ[ℤ] x) : ℚ ⊗[ℤ] H) = q ⊗ₜ[ℤ] h x) :
    Module.IsTorsion ℤ h.ker := by
  rintro ⟨x, hx⟩
  have hx0 : h x = 0 := hx
  have hzero_H : Prim.subtype (e ((1 : ℚ) ⊗ₜ[ℤ] x)) = 0 := by
    change (e ((1 : ℚ) ⊗ₜ[ℤ] x) : ℚ ⊗[ℤ] H) = 0
    rw [he 1 x, hx0, tmul_zero]
  have hzero_K : ((1 : ℚ) ⊗ₜ[ℤ] x : ℚ ⊗[ℤ] K) = 0 :=
    e.injective (Submodule.injective_subtype Prim (by rw [hzero_H, map_zero, map_zero]))
  obtain ⟨m, hmx⟩ :=
    (IsLocalizedModule.eq_zero_iff ℤ⁰ (TensorProduct.mk ℤ ℚ K 1)).mp hzero_K
  exact ⟨m, Subtype.ext hmx⟩

/-- **Graded Postnikov Finite-Generation Transfer**: if exactness `W_m →[obstructionMap m] K_m
→[hurewicz m] H_m` holds for all `m ≥ 1` and finite generation of `K_1, …, K_{m-1}` yields
finite generation of `W_m`, then finite generation of `H_j` for all `j ≤ m` transfers to
`Module.Finite ℤ (K m)`. -/
theorem finite_int_graded_of_exact_obstruction {K H W : ℕ → AddCommGrpCat.{u}}
    (obstructionMap : ∀ m : ℕ, W m →+ K m) (hurewicz : ∀ m : ℕ, K m →+ H m)
    (hex : ∀ m : ℕ, 1 ≤ m → Function.Exact (obstructionMap m) (hurewicz m))
    (hobs : ∀ m : ℕ, 1 ≤ m →
      (∀ j : ℕ, 1 ≤ j → j < m → Module.Finite ℤ (K j)) → Module.Finite ℤ (W m))
    {m : ℕ} (hm : 1 ≤ m) (hH : ∀ j ≤ m, Module.Finite ℤ (H j)) :
    Module.Finite ℤ (K m) := by
  induction m using Nat.strong_induction_on with
  | _ n ih =>
    have hlow : ∀ j : ℕ, 1 ≤ j → j < n → Module.Finite ℤ (K j) :=
      fun j hj1 hjn ↦ ih j hjn hj1 (fun i hij ↦ hH i (hij.trans hjn.le))
    exact AbelianSerreClass.finite_int_of_exact (obstructionMap n) (hurewicz n)
      (hex n hm) (hobs n hm hlow) (hH n le_rfl)

/-- **Abstract Algebraic Postnikov–Hurewicz Package** (`QuillenPlusSpace`): a `Type (u + 1)`
package bundling graded abelian groups `K m`, `H m`, and `W m`, Hurewicz homomorphisms `hurewicz
m : K m →+ H m`, Postnikov obstruction maps `obstructionMap m : W m →+ K m` with positive-degree
exactness and Serre finite-generation transfer, together with rational primitive subspaces
`Prim m ≤ ℚ ⊗[ℤ] H m` and coherent rational Hurewicz isomorphisms `(ℚ ⊗[ℤ] K m) ≃ₗ[ℚ] Prim m`.
This algebraic package captures the homological and rational-Hurewicz axioms used in Quillen's
finiteness and Borel's rank arguments without constructing the topological plus space
`BGL_∞(R)^+`. -/
structure QuillenPlusSpace : Type (u + 1) where
  /-- Graded homotopy / algebraic `K`-groups in degree `m`. -/
  K : ℕ → AddCommGrpCat.{u}
  /-- Graded integral homology groups in degree `m`. -/
  H : ℕ → AddCommGrpCat.{u}
  /-- Graded Postnikov obstruction groups controlling `ker(hurewicz m)`. -/
  W : ℕ → AddCommGrpCat.{u}
  /-- Integral Hurewicz homomorphisms `K m →+ H m`. -/
  hurewicz : ∀ m : ℕ, K m →+ H m
  /-- Postnikov obstruction maps `W m →+ K m`. -/
  obstructionMap : ∀ m : ℕ, W m →+ K m
  /-- Exactness of `W m → K m → H m` in every positive degree `m ≥ 1`. -/
  exact_obstruction_hurewicz : ∀ m : ℕ, 1 ≤ m → Function.Exact (obstructionMap m) (hurewicz m)
  /-- Eilenberg–MacLane Serre transfer: `Module.Finite ℤ` on `K j` (`1 ≤ j < m`) implies
  `Module.Finite ℤ (W m)`. -/
  obstruction_fg :
    ∀ m : ℕ, 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → Module.Finite ℤ (K j)) → Module.Finite ℤ (W m)
  /-- Rational primitive subspace `Prim m ≤ ℚ ⊗[ℤ] H m`. -/
  Prim : ∀ m : ℕ, Submodule ℚ (ℚ ⊗[ℤ] H m)
  /-- Rational Hurewicz isomorphism `(ℚ ⊗[ℤ] K m) ≃ₗ[ℚ] Prim m`. -/
  ratHurewicz : ∀ m : ℕ, (ℚ ⊗[ℤ] K m) ≃ₗ[ℚ] Prim m
  /-- Coherence between `ratHurewicz m` and base-changed integral `hurewicz m` on pure tensors. -/
  ratHurewicz_coe_tmul :
    ∀ (m : ℕ) (q : ℚ) (x : K m), (ratHurewicz m (q ⊗ₜ[ℤ] x) : ℚ ⊗[ℤ] H m) = q ⊗ₜ[ℤ] hurewicz m x

namespace QuillenPlusSpace

attribute [scoped simp] ratHurewicz_coe_tmul

/-- Rationalized Hurewicz `ℚ`-linear map `(ℚ ⊗[ℤ] X.K m) →ₗ[ℚ] (ℚ ⊗[ℤ] X.H m)`. -/
def ratHurewiczHom (X : QuillenPlusSpace.{u}) (m : ℕ) :
    (ℚ ⊗[ℤ] X.K m) →ₗ[ℚ] (ℚ ⊗[ℤ] X.H m) :=
  (X.hurewicz m).toIntLinearMap.baseChange ℚ

/-- Evaluation of `ratHurewiczHom` on pure tensors. -/
@[scoped simp]
theorem ratHurewiczHom_tmul (X : QuillenPlusSpace.{u}) (m : ℕ) (q : ℚ) (x : X.K m) :
    X.ratHurewiczHom m (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ] X.hurewicz m x := by rfl

/-- Composing `X.ratHurewicz m` with `(X.Prim m).subtype` recovers `X.ratHurewiczHom m`. -/
theorem subtype_comp_ratHurewicz (X : QuillenPlusSpace.{u}) (m : ℕ) :
    (X.Prim m).subtype.comp (X.ratHurewicz m).toLinearMap = X.ratHurewiczHom m :=
  TensorProduct.AlgebraTensorModule.ext fun q x ↦ X.ratHurewicz_coe_tmul m q x

/-- **Rational Hurewicz Injectivity**: `X.ratHurewiczHom m` is injective in every degree `m`. -/
theorem ratHurewiczHom_injective (X : QuillenPlusSpace.{u}) (m : ℕ) :
    Injective (X.ratHurewiczHom m) := by
  rw [← X.subtype_comp_ratHurewicz m]
  exact (Submodule.injective_subtype (X.Prim m)).comp (X.ratHurewicz m).injective

/-- The image of `X.ratHurewiczHom m` inside `ℚ ⊗[ℤ] X.H m` equals `X.Prim m`. -/
@[scoped simp]
theorem range_ratHurewiczHom_eq_prim (X : QuillenPlusSpace.{u}) (m : ℕ) :
    LinearMap.range (X.ratHurewiczHom m) = X.Prim m := by
  rw [← X.subtype_comp_ratHurewicz m, LinearMap.range_comp]
  rw [LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

/-- **Every Hurewicz kernel is `ℤ`-torsion**: `(X.hurewicz m).ker` is a `ℤ`-torsion module in
every degree `m`. -/
theorem isTorsion_ker_hurewicz (X : QuillenPlusSpace.{u}) (m : ℕ) :
    Module.IsTorsion ℤ (X.hurewicz m).ker :=
  isTorsion_ker_of_ratHurewicz (X.hurewicz m) (X.Prim m) (X.ratHurewicz m)
    (X.ratHurewicz_coe_tmul m)

/-- **Homology-to-Homotopy Finite Generation Theorem**: for every `m ≥ 1`, if `X.H j` is
finitely generated over `ℤ` for all `j ≤ m`, then `X.K m` is finitely generated over `ℤ`. -/
theorem finite_int_K (X : QuillenPlusSpace.{u}) {m : ℕ} (hm : 1 ≤ m)
    (hH : ∀ j ≤ m, Module.Finite ℤ (X.H j)) : Module.Finite ℤ (X.K m) :=
  finite_int_graded_of_exact_obstruction X.obstructionMap X.hurewicz
    X.exact_obstruction_hurewicz X.obstruction_fg hm hH

/-- Under homology finite generation up to degree `m ≥ 1`, `(X.hurewicz m).ker` is finite. -/
theorem finite_ker_hurewicz (X : QuillenPlusSpace.{u}) {m : ℕ} (hm : 1 ≤ m)
    (hH : ∀ j ≤ m, Module.Finite ℤ (X.H j)) : Finite (X.hurewicz m).ker := by
  have : Module.Finite ℤ (X.K m) := X.finite_int_K hm hH
  exact AbelianSerreClass.finite_iff_fg_and_torsion.mpr
    ⟨AbelianSerreClass.finite_int_addSubgroup (X.hurewicz m).ker, X.isTorsion_ker_hurewicz m⟩

/-- When `X.H m` is finitely generated over `ℤ`, `X.H m ⧸ (X.hurewicz m).range` is too. -/
theorem finite_int_coker_hurewicz (X : QuillenPlusSpace.{u}) {m : ℕ}
    (hHm : Module.Finite ℤ (X.H m)) : Module.Finite ℤ (X.H m ⧸ (X.hurewicz m).range) := by
  have : Module.Finite ℤ (X.H m) := hHm
  exact AbelianSerreClass.finite_int_quotient_addSubgroup (X.hurewicz m).range

/-- The cardinal `ℚ`-dimension of `ℚ ⊗[ℤ] X.K m` equals the `ℚ`-dimension of `X.Prim m`. -/
@[scoped simp]
theorem rank_ratTensor_K_eq_prim (X : QuillenPlusSpace.{u}) (m : ℕ) :
    Module.rank ℚ (ℚ ⊗[ℤ] X.K m) = Module.rank ℚ (X.Prim m) :=
  (X.ratHurewicz m).rank_eq

/-- The natural-number `ℚ`-dimension `finrank` of `ℚ ⊗[ℤ] X.K m` equals that of `X.Prim m`. -/
@[scoped simp]
theorem finrank_ratTensor_K_eq_prim (X : QuillenPlusSpace.{u}) (m : ℕ) :
    Module.finrank ℚ (ℚ ⊗[ℤ] X.K m) = Module.finrank ℚ (X.Prim m) :=
  (X.ratHurewicz m).finrank_eq

/-- **Unconditional Cardinal Milnor–Moore Dimension Bound**:
`Module.rank ℚ (ℚ ⊗[ℤ] X.K m) ≤ Module.rank ℚ (ℚ ⊗[ℤ] X.H m)`. -/
theorem rank_ratTensor_K_le (X : QuillenPlusSpace.{u}) (m : ℕ) :
    Module.rank ℚ (ℚ ⊗[ℤ] X.K m) ≤ Module.rank ℚ (ℚ ⊗[ℤ] X.H m) := by
  rw [X.rank_ratTensor_K_eq_prim m]
  exact Submodule.rank_le (X.Prim m)

/-- **Milnor–Moore `finrank` Bound (over finite-dimensional rational homology)**:
`Module.finrank ℚ (ℚ ⊗[ℤ] X.K m) ≤ Module.finrank ℚ (ℚ ⊗[ℤ] X.H m)`. -/
theorem finrank_ratTensor_K_le_of_finite_rat (X : QuillenPlusSpace.{u}) (m : ℕ)
    [Module.Finite ℚ (ℚ ⊗[ℤ] X.H m)] :
    Module.finrank ℚ (ℚ ⊗[ℤ] X.K m) ≤ Module.finrank ℚ (ℚ ⊗[ℤ] X.H m) := by
  rw [X.finrank_ratTensor_K_eq_prim m]
  exact Submodule.finrank_le (X.Prim m)

/-- **Milnor–Moore `finrank` Bound (under integral homology finite generation)**: when `X.H m` is
finitely generated over `ℤ`,
`Module.finrank ℚ (ℚ ⊗[ℤ] X.K m) ≤ Module.finrank ℚ (ℚ ⊗[ℤ] X.H m)`. -/
theorem finrank_ratTensor_K_le (X : QuillenPlusSpace.{u}) (m : ℕ)
    (hHm : Module.Finite ℤ (X.H m)) :
    Module.finrank ℚ (ℚ ⊗[ℤ] X.K m) ≤ Module.finrank ℚ (ℚ ⊗[ℤ] X.H m) := by
  have : Module.Finite ℚ (ℚ ⊗[ℤ] X.H m) := AbelianSerreClass.finite_rat_ratTensor hHm
  exact X.finrank_ratTensor_K_le_of_finite_rat m

/-- Vanishing of the primitive subspace `Subsingleton (X.Prim m)` forces `X.K m` to be
`ℤ`-torsion. -/
theorem isTorsion_K_of_subsingleton_prim (X : QuillenPlusSpace.{u}) {m : ℕ}
    (hP : Subsingleton (X.Prim m)) : Module.IsTorsion ℤ (X.K m) := by
  rw [← AbelianSerreClass.subsingleton_ratTensor_iff_isTorsion]
  exact (X.ratHurewicz m).toEquiv.subsingleton

/-- **Positive-Degree Finiteness from Vanishing Primitives**: for `m ≥ 1`, if `X.Prim m` is
`Subsingleton` and `∀ j ≤ m, Module.Finite ℤ (X.H j)`, then `Finite (X.K m)`. -/
theorem finite_K_of_subsingleton_prim (X : QuillenPlusSpace.{u}) {m : ℕ} (hm : 1 ≤ m)
    (hP : Subsingleton (X.Prim m)) (hH : ∀ j ≤ m, Module.Finite ℤ (X.H j)) : Finite (X.K m) :=
  AbelianSerreClass.finite_iff_fg_and_torsion.mpr
    ⟨X.finite_int_K hm hH, X.isTorsion_K_of_subsingleton_prim hP⟩

/-- **Even-Degree `K_{2i}` Finiteness Theorem**: for every `i ≥ 1`, whenever `X.Prim (2 * i)` is
`Subsingleton` and `∀ j ≤ 2 * i, Module.Finite ℤ (X.H j)`, `Finite (X.K (2 * i))`. -/
theorem finite_K_even (X : QuillenPlusSpace.{u}) {i : ℕ} (hi : 1 ≤ i)
    (hP : Subsingleton (X.Prim (2 * i))) (hH : ∀ j ≤ 2 * i, Module.Finite ℤ (X.H j)) :
    Finite (X.K (2 * i)) :=
  X.finite_K_of_subsingleton_prim (by omega) hP hH

/-- **`finrank = 0` Formulation of Even-Degree `K_{2i}` Finiteness**: for every `i ≥ 1`, if
`∀ j ≤ 2 * i, Module.Finite ℤ (X.H j)` and `Module.finrank ℚ (X.Prim (2 * i)) = 0`, then
`Finite (X.K (2 * i))`. -/
theorem finite_K_even_of_finrank_prim_eq_zero (X : QuillenPlusSpace.{u}) {i : ℕ} (hi : 1 ≤ i)
    (hH : ∀ j ≤ 2 * i, Module.Finite ℤ (X.H j))
    (h0 : Module.finrank ℚ (X.Prim (2 * i)) = 0) : Finite (X.K (2 * i)) := by
  have : FiniteDimensional ℚ (ℚ ⊗[ℤ] X.H (2 * i)) :=
    AbelianSerreClass.finite_rat_ratTensor (hH (2 * i) le_rfl)
  exact X.finite_K_even hi (Module.finrank_zero_iff.mp h0) hH

end QuillenPlusSpace

end PostnikovHurewicz

section NonVacuityWitness

private lemma exact_zero_id (A : Type u) [AddCommGroup A] :
    Exact (0 : PUnit.{u + 1} →+ A) (AddMonoidHom.id A) :=
  fun _ ↦ ⟨fun hy ↦ ⟨PUnit.unit, hy.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩

private lemma injective_baseChange_inl (A D : Type u) [AddCommGroup A] [AddCommGroup D] :
    Injective ((AddMonoidHom.inl A D).toIntLinearMap.baseChange ℚ) := by
  have hcomp : ((AddMonoidHom.fst A D).toIntLinearMap.baseChange ℚ).comp
      ((AddMonoidHom.inl A D).toIntLinearMap.baseChange ℚ) = LinearMap.id :=
    TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl
  exact fun x y hxy ↦ (DFunLike.congr_fun hcomp x).symm.trans <|
    (congrArg ((AddMonoidHom.fst A D).toIntLinearMap.baseChange ℚ) hxy).trans
      (DFunLike.congr_fun hcomp y)

private lemma ratTensor_eq_of_finite {B : Type} [AddCommGroup B] [Finite B] (u v : ℚ ⊗[ℤ] B) :
    u = v := by
  have : Subsingleton (ℚ ⊗[ℤ] B) :=
    (AbelianSerreClass.finite_iff_fg_and_subsingleton_ratTensor.mp inferInstance).right
  exact Subsingleton.elim u v

private def subsingletonLinearEquivBot {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Finite A] : (ℚ ⊗[ℤ] A) ≃ₗ[ℚ] (⊥ : Submodule ℚ (ℚ ⊗[ℤ] B)) :=
  LinearEquiv.ofLinearMap 0 0 (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    (LinearMap.ext fun _ ↦ ratTensor_eq_of_finite _ _)

private def intModelK : ℕ → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of ℤ
  | 1 | 2 => AddCommGrpCat.of (ZMod 2)
  | 3 => AddCommGrpCat.of (ZMod 48)
  | 5 => AddCommGrpCat.of ℤ
  | _ => AddCommGrpCat.of PUnit

private def intModelH : ℕ → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of ℤ
  | 1 | 2 => AddCommGrpCat.of (ZMod 2)
  | 3 => AddCommGrpCat.of (ZMod 12)
  | 5 => AddCommGrpCat.of (ℤ × (ℤ × ZMod 2))
  | _ => AddCommGrpCat.of PUnit

private def intModelW : ℕ → AddCommGrpCat.{0}
  | 3 => AddCommGrpCat.of (ZMod 4)
  | _ => AddCommGrpCat.of PUnit

private def zmod4ToZMod48 : ZMod 4 →+ ZMod 48 :=
  ZMod.lift 4 ⟨zmultiplesHom (ZMod 48) (12 : ZMod 48), by decide⟩

private lemma exact_zmod4_zmod48_zmod12 :
    Exact zmod4ToZMod48 (ZMod.castHom (by decide : 12 ∣ 48) (ZMod 12)).toAddMonoidHom :=
  fun y ↦ ⟨fun hy ↦ by
    have hdvd : 12 ∣ y.val :=
      (ZMod.natCast_eq_zero_iff y.val 12).mp (by simpa [ZMod.castHom_apply] using hy)
    refine ⟨(((y.val / 12 : ℕ) : ℤ) : ZMod 4), ?_⟩
    rw [zmod4ToZMod48, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul]
    change ((y.val / 12 : ℕ) : ZMod 48) * ((12 : ℕ) : ZMod 48) = y
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val],
  by
    rintro ⟨a, rfl⟩
    change (ZMod.castHom (by decide : 12 ∣ 48) (ZMod 12)) (zmod4ToZMod48 a) = 0
    have ha : a = ((a.val : ℤ) : ZMod 4) := by simp
    rw [ha, zmod4ToZMod48, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul,
      map_mul]
    have h12 : (ZMod.castHom (by decide : 12 ∣ 48) (ZMod 12)) (12 : ZMod 48) = 0 := by decide
    simp [h12]⟩

private def intModelPlusSpace : QuillenPlusSpace.{0} where
  K := intModelK
  H := intModelH
  W := intModelW
  hurewicz
    | 0 => AddMonoidHom.id ℤ
    | 1 | 2 => AddMonoidHom.id (ZMod 2)
    | 3 => (ZMod.castHom (by decide : 12 ∣ 48) (ZMod 12)).toAddMonoidHom
    | 5 => AddMonoidHom.inl ℤ (ℤ × ZMod 2)
    | 4 | _ + 6 => AddMonoidHom.id PUnit
  obstructionMap
    | 3 => zmod4ToZMod48
    | 0 | 1 | 2 | 4 | 5 | _ + 6 => 0
  exact_obstruction_hurewicz
    | 0, hm => by omega
    | 1, _ | 2, _ => exact_zero_id (ZMod 2)
    | 3, _ => exact_zmod4_zmod48_zmod12
    | 5, _ => fun _ ↦
      ⟨fun hy ↦ ⟨PUnit.unit, (Prod.mk.inj hy).left.symm⟩, fun ⟨_, h⟩ ↦ congrArg _ h.symm⟩
    | 4, _ | _ + 6, _ => exact_zero_id PUnit
  obstruction_fg
    | 3, _, _ => inferInstanceAs (Module.Finite ℤ (ZMod 4))
    | 0, hm, _ => by omega
    | 1, _, _ | 2, _, _ | 4, _, _ | 5, _, _ | _ + 6, _, _ =>
      inferInstanceAs (Module.Finite ℤ PUnit)
  Prim
    | 0 => ⊤
    | 5 => LinearMap.range ((AddMonoidHom.inl ℤ (ℤ × ZMod 2)).toIntLinearMap.baseChange ℚ)
    | 1 | 2 | 3 | 4 | _ + 6 => ⊥
  ratHurewicz
    | 0 => (Submodule.topEquiv : (⊤ : Submodule ℚ (ℚ ⊗[ℤ] ℤ)) ≃ₗ[ℚ] _).symm
    | 1 | 2 => @subsingletonLinearEquivBot (ZMod 2) (ZMod 2) _ _ inferInstance
    | 3 => @subsingletonLinearEquivBot (ZMod 48) (ZMod 12) _ _ inferInstance
    | 5 => LinearEquiv.ofInjective
        ((AddMonoidHom.inl ℤ (ℤ × ZMod 2)).toIntLinearMap.baseChange ℚ)
        (injective_baseChange_inl ℤ (ℤ × ZMod 2))
    | 4 | _ + 6 => @subsingletonLinearEquivBot PUnit PUnit _ _ inferInstance
  ratHurewicz_coe_tmul
    | 0, _, _ | 5, _, _ => rfl
    | 1, _, _ | 2, _, _ => @ratTensor_eq_of_finite (ZMod 2) _ inferInstance _ _
    | 3, _, _ => @ratTensor_eq_of_finite (ZMod 12) _ inferInstance _ _
    | 4, _, _ | _ + 6, _, _ => @ratTensor_eq_of_finite PUnit _ inferInstance _ _

private lemma finite_int_intModelPlusSpace_H : ∀ m : ℕ, Module.Finite ℤ (intModelPlusSpace.H m)
  | 0 => inferInstanceAs (Module.Finite ℤ ℤ)
  | 1 | 2 => inferInstanceAs (Module.Finite ℤ (ZMod 2))
  | 3 => inferInstanceAs (Module.Finite ℤ (ZMod 12))
  | 5 => AbelianSerreClass.finite_int_prod (inferInstanceAs (Module.Finite ℤ ℤ))
      (AbelianSerreClass.finite_int_prod (inferInstanceAs (Module.Finite ℤ ℤ))
        (inferInstanceAs (Module.Finite ℤ (ZMod 2))))
  | 4 | _ + 6 => inferInstanceAs (Module.Finite ℤ PUnit)

example :
    (∀ m : ℕ, 1 ≤ m → Module.Finite ℤ (intModelPlusSpace.K m)) ∧
      Finite (intModelPlusSpace.K 2) ∧ Finite (intModelPlusSpace.K 4) ∧
      Nontrivial (intModelPlusSpace.hurewicz 3).ker ∧
      Finite (intModelPlusSpace.hurewicz 3).ker ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] intModelPlusSpace.K 5) = 1 ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] intModelPlusSpace.H 5) = 2 ∧
      ¬ Finite (intModelPlusSpace.K 5) := by
  have hK2 : Finite (intModelPlusSpace.K 2) := intModelPlusSpace.finite_K_even (i := 1) le_rfl
    (show Subsingleton (⊥ : Submodule ℚ (ℚ ⊗[ℤ] ZMod 2)) from inferInstance)
    (fun j _ ↦ finite_int_intModelPlusSpace_H j)
  have hK4 : Finite (intModelPlusSpace.K 4) := intModelPlusSpace.finite_K_even (i := 2) (by decide)
    (show Subsingleton (⊥ : Submodule ℚ (ℚ ⊗[ℤ] PUnit)) from inferInstance)
    (fun j _ ↦ finite_int_intModelPlusSpace_H j)
  have h12_ker : (12 : ZMod 48) ∈ (intModelPlusSpace.hurewicz 3).ker := by
    change (ZMod.castHom (by decide : 12 ∣ 48) (ZMod 12)) (12 : ZMod 48) = 0
    decide
  have hker3_nt : Nontrivial (intModelPlusSpace.hurewicz 3).ker :=
    ⟨⟨0, ⟨(12 : ZMod 48), h12_ker⟩, fun h ↦ by
      have hval : (0 : ZMod 48) = 12 := congrArg Subtype.val h
      exact absurd hval (by decide)⟩⟩
  let ridQ : (ℚ ⊗[ℤ] ℤ) ≃ₗ[ℚ] ℚ := TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ
  have hfr_K5 : Module.finrank ℚ (ℚ ⊗[ℤ] intModelPlusSpace.K 5) = 1 := by
    change Module.finrank ℚ (ℚ ⊗[ℤ] ℤ) = 1
    exact ridQ.finrank_eq.trans (CommSemiring.finrank_self ℚ)
  have hfr_H5 : Module.finrank ℚ (ℚ ⊗[ℤ] intModelPlusSpace.H 5) = 2 := by
    change Module.finrank ℚ (ℚ ⊗[ℤ] (ℤ × (ℤ × ZMod 2))) = 2
    have : Subsingleton (ℚ ⊗[ℤ] ZMod 2) :=
      (AbelianSerreClass.finite_iff_fg_and_subsingleton_ratTensor.mp inferInstance).right
    let eH5 : (ℚ ⊗[ℤ] (ℤ × (ℤ × ZMod 2))) ≃ₗ[ℚ] ℚ × (ℚ × (ℚ ⊗[ℤ] ZMod 2)) :=
      (AbelianSerreClass.ratTensorProdEquiv ℤ (ℤ × ZMod 2)).trans
        (LinearEquiv.prodCongr ridQ
          ((AbelianSerreClass.ratTensorProdEquiv ℤ (ZMod 2)).trans
            (LinearEquiv.prodCongr ridQ (LinearEquiv.refl ℚ _))))
    rw [eH5.finrank_eq, Module.finrank_prod, Module.finrank_prod]
    rw [CommSemiring.finrank_self ℚ, Module.finrank_zero_of_subsingleton]
  have hnot_fin_K5 : ¬ Finite (intModelPlusSpace.K 5) := by
    rw [AbelianSerreClass.finite_iff_fg_and_finrank_ratTensor_eq_zero, hfr_K5]
    exact fun h ↦ absurd h.right (by decide)
  exact ⟨fun m hm ↦ intModelPlusSpace.finite_int_K hm (fun j _ ↦ finite_int_intModelPlusSpace_H j),
    hK2, hK4, hker3_nt,
    intModelPlusSpace.finite_ker_hurewicz (by decide) (fun j _ ↦ finite_int_intModelPlusSpace_H j),
    hfr_K5, hfr_H5, hnot_fin_K5⟩

end NonVacuityWitness

end PaperLib.Algebra.KTheory.QuillenFiniteness.QuillenPlusHomology
