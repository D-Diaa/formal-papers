module

public import PaperLib.RingTheory.Gorenstein.TracePairing
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.Node.Dimension
public import TauCeti.RingTheory.Node.Flat
public import TauCeti.RingTheory.RegularLocalRing.Node.Basic
public import TauCeti.RingTheory.RegularLocalRing.Node.EmbeddingDimension

import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.RingTheory.LocalProperties.InjectiveDimension

/-!
# Relative Gorenstein Trace Duality and Iwanaga–Gorenstein Structure of Nodal Algebras

Building on `TauCeti.NodeAlgebra`, `TauCeti.IsIwanagaGorenstein`, `Algebra.IsGorenstein`,
`Algebra.IsGorensteinTrace`, and `IsLocalRing.IsGorensteinArtin`, this module establishes:
(1) the `R[X]`-algebra structure `X ↦ coord a 0 + coord a 1`, rank-`2` basis `(1, coord a 0)`,
relative Frobenius trace `PaperLib.NodeAlgebra.relativeTrace`, Gram matrix
`Matrix.of ![![0, 1], ![1, X]]` of determinant `-1`, dual basis `(-coord a 1, 1)`, self-duality,
and `Algebra.IsGorenstein`; (2) `PaperLib.IsRegularLocalRing.isIwanagaGorenstein` and global/local
Iwanaga–Gorensteinness of `NodeAlgebra R a` over polynomial bases, fields, regular rings, and thick
DVR nodes; and (3) `2`-dimensional regular local plane-curve nodes versus
`PaperLib.SpatialTripleNode K`, a `1`-dimensional reduced Cohen–Macaulay local ring that is not
Iwanaga–Gorenstein.

## Main declarations

- `PaperLib.NodeAlgebra.sumPolyAlgebra`, `PaperLib.NodeAlgebra.adjoinRootSumAlgEquiv`,
  `PaperLib.NodeAlgebra.sumPolyBasis`, `PaperLib.NodeAlgebra.relativeTrace`,
  `PaperLib.NodeAlgebra.isGorensteinTrace_relativeTrace`,
  `PaperLib.NodeAlgebra.relativeTraceMatlisEquiv`,
  `PaperLib.NodeAlgebra.isGorenstein_sumPoly_of_isRegularRing`.
- `PaperLib.IsRegularLocalRing.isIwanagaGorenstein`,
  `PaperLib.NodeAlgebra.injectiveDimension_eq_one_of_field`,
  `PaperLib.NodeAlgebra.isIwanagaGorenstein_localization_atPrime`,
  `PaperLib.NodeAlgebra.isIwanagaGorenstein_of_isRegularRing`,
  `PaperLib.NodeAlgebra.isIwanagaGorenstein_localization_origin_of_irreducible`.
- `PaperLib.IsRegularLocalRing.isIwanagaGorenstein_quotient_of_ringKrullDim_eq_two`,
  `PaperLib.SpatialTripleNode`, `PaperLib.SpatialTripleNode.quotParamAlgEquiv`,
  `PaperLib.SpatialTripleNode.isCohenMacaulay`, `PaperLib.SpatialTripleNode.ringKrullDim_eq_one`,
  `PaperLib.SpatialTripleNode.not_isIwanagaGorenstein`.
-/

public section
namespace PaperLib
open scoped Polynomial Pointwise
open CategoryTheory IsLocalRing _root_.Ideal TauCeti

/-! ### 1. Quadratic Base Embedding, Rank-`2` Basis, and Perfect Relative Frobenius Trace -/

namespace NodeAlgebra
open TauCeti (NodeAlgebra)
open TauCeti.NodeAlgebra
noncomputable section RelativeTrace
variable {R : Type*} [CommRing R]
/-- Canonical `R[X]`-algebra structure on `NodeAlgebra R a` sending `X ↦ coord a 0 + coord a 1`. -/
scoped instance sumPolyAlgebra (a : R) : Algebra R[X] (NodeAlgebra R a) :=
  (Polynomial.aeval (coord a 0 + coord a 1)).toRingHom.toAlgebra

/-- Scalar tower `IsScalarTower R R[X] (NodeAlgebra R a)` for the coordinate-sum structure. -/
scoped instance sumPolyScalarTower (a : R) : IsScalarTower R R[X] (NodeAlgebra R a) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ (Polynomial.aeval_C (coord a 0 + coord a 1) r).symm

/-- Action of `algebraMap R[X] (NodeAlgebra R a)` via evaluation at `coord a 0 + coord a 1`. -/
theorem algebraMap_sumPoly_apply (a : R) (p : R[X]) :
    algebraMap R[X] (NodeAlgebra R a) p = Polynomial.aeval (coord a 0 + coord a 1) p := by rfl

/-- Scalar multiplication by `X : R[X]` acts as multiplication by `coord a 0 + coord a 1`. -/
@[simp, grind =] theorem X_smul_eq (a : R) (z : NodeAlgebra R a) :
    (Polynomial.X : R[X]) • z = (coord a 0 + coord a 1) * z := by
  rw [Algebra.smul_def, algebraMap_sumPoly_apply, Polynomial.aeval_X]

/-- Scalar multiplication by a constant polynomial `C r : R[X]` agrees with `r • z`. -/
@[simp, grind =] theorem C_smul_eq (a r : R) (z : NodeAlgebra R a) :
    (Polynomial.C r : R[X]) • z = r • z := by rw [← Polynomial.algebraMap_eq, algebraMap_smul]

/-- Upgrade of `adjoinRootEquiv a` to `AdjoinRoot (quadratic a) ≃ₐ[R[X]] NodeAlgebra R a`. -/
def adjoinRootSumAlgEquiv (a : R) : AdjoinRoot (quadratic a) ≃ₐ[R[X]] NodeAlgebra R a :=
  AlgEquiv.ofRingEquiv (f := (adjoinRootEquiv a).toRingEquiv) (adjoinRootEquiv_of a)

/-- Underlying ring equivalence of `adjoinRootSumAlgEquiv a`. -/
theorem adjoinRootSumAlgEquiv_def (a : R) :
    (adjoinRootSumAlgEquiv a).toRingEquiv = (adjoinRootEquiv a).toRingEquiv := by rfl

/-- Forward action of `adjoinRootSumAlgEquiv a` coincides with `adjoinRootEquiv a`. -/
@[simp, grind =] theorem adjoinRootSumAlgEquiv_apply (a : R) (z : AdjoinRoot (quadratic a)) :
    adjoinRootSumAlgEquiv a z = adjoinRootEquiv a z := by rfl

/-- Inverse action of `adjoinRootSumAlgEquiv a` coincides with `(adjoinRootEquiv a).symm`. -/
@[simp, grind =] theorem adjoinRootSumAlgEquiv_symm_apply (a : R) (z : NodeAlgebra R a) :
    (adjoinRootSumAlgEquiv a).symm z = (adjoinRootEquiv a).symm z := by rfl

private def adjoinRootBasisFinTwo (a : R) :
    Module.Basis (Fin 2) R[X] (AdjoinRoot (quadratic a)) :=
  Module.Basis.ofEquivFun
    { toFun := fun z i ↦ (AdjoinRoot.modByMonicHom (monic_quadratic a) z).coeff i
      invFun := fun c ↦ AdjoinRoot.mk (quadratic a) (∑ i : Fin 2, Polynomial.monomial i (c i))
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp
      left_inv := fun z ↦ by
        rcases subsingleton_or_nontrivial R with _ | _
        · exact @Subsingleton.elim _ (Module.subsingleton R[X] _) _ _
        · refine AdjoinRoot.induction_on _ z fun f ↦ Eq.symm <| AdjoinRoot.mk_eq_mk.mpr ?_
          have hd : (quadratic a).degree ≤ (2 : ℕ) :=
            Polynomial.degree_le_natDegree.trans_eq (congrArg Nat.cast (natDegree_quadratic a))
          simp only [AdjoinRoot.modByMonicHom_mk,
            Polynomial.sum_modByMonic_coeff (monic_quadratic a) hd]
          rw [Polynomial.modByMonic_eq_sub_mul_div, sub_sub_cancel]; exact dvd_mul_right _ _
      right_inv := fun _ ↦ funext fun _ ↦ by
        nontriviality R[X]; have : Nontrivial R := Polynomial.nontrivial_iff.mp ‹_›
        simp only [AdjoinRoot.modByMonicHom_mk]
        rw [(Polynomial.modByMonic_eq_self_iff (monic_quadratic a)).mpr, Polynomial.finsetSum_coeff]
        · simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply, Fin.val_eq_val,
            Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
        · simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
          exact ((Polynomial.degree_eq_natDegree (monic_quadratic a).ne_zero).trans
            (congrArg Nat.cast (natDegree_quadratic a))).symm ▸ Polynomial.degree_sum_fin_lt _ }

/-- Canonical rank-`2` `R[X]`-module basis `(1, coord a 0)` of `NodeAlgebra R a`. -/
def sumPolyBasis (a : R) : Module.Basis (Fin 2) R[X] (NodeAlgebra R a) :=
  (adjoinRootBasisFinTwo a).map (adjoinRootSumAlgEquiv a).toLinearEquiv

/-- The `0`-th vector of `sumPolyBasis a` equals `1`. -/
@[simp, grind =] theorem sumPolyBasis_zero (a : R) : sumPolyBasis a 0 = 1 := by
  simp [sumPolyBasis, adjoinRootBasisFinTwo, Fin.sum_univ_two]

/-- The `1`-st vector of `sumPolyBasis a` equals `coord a 0`. -/
@[simp, grind =] theorem sumPolyBasis_one (a : R) : sumPolyBasis a 1 = coord a 0 := by
  simp [sumPolyBasis, adjoinRootBasisFinTwo, Fin.sum_univ_two,
    Polynomial.monomial_one_right_eq_X_pow]

/-- `NodeAlgebra R a` is free as an `R[X]`-module via `sumPolyBasis a`. -/
scoped instance instFreeSumPoly (a : R) : Module.Free R[X] (NodeAlgebra R a) :=
  .of_basis (sumPolyBasis a)

/-- `NodeAlgebra R a` is finitely generated as an `R[X]`-module via `sumPolyBasis a`. -/
scoped instance instFiniteSumPoly (a : R) : Module.Finite R[X] (NodeAlgebra R a) :=
  .of_basis (sumPolyBasis a)

/-- Relative nodal Frobenius trace `NodeAlgebra R a →ₗ[R[X]] R[X]` (`1 ↦ 0`, `coord a 0 ↦ 1`). -/
def relativeTrace (a : R) : NodeAlgebra R a →ₗ[R[X]] R[X] := (sumPolyBasis a).coord 1

/-- Definitional characterization of `relativeTrace a` as the `1`-st coordinate of
`sumPolyBasis`. -/
theorem relativeTrace_def (a : R) : relativeTrace a = (sumPolyBasis a).coord 1 := by rfl

/-- The relative Frobenius trace of `1` equals `0`. -/
@[simp, grind =] theorem relativeTrace_one (a : R) : relativeTrace a 1 = 0 := by
  rw [relativeTrace_def, ← sumPolyBasis_zero a, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]

/-- The relative Frobenius trace of `coord a 0` equals `1`. -/
@[simp, grind =] theorem relativeTrace_coord_zero (a : R) : relativeTrace a (coord a 0) = 1 := by
  rw [relativeTrace_def, ← sumPolyBasis_one a, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same]

/-- Uniqueness of `relativeTrace a` from its values on `1` and `coord a 0`. -/
theorem eq_relativeTrace_of_apply {a : R} {φ : NodeAlgebra R a →ₗ[R[X]] R[X]}
    (h1 : φ 1 = 0) (hx : φ (coord a 0) = 1) : φ = relativeTrace a :=
  (sumPolyBasis a).ext fun i ↦ by fin_cases i <;> simp [h1, hx]

/-- The relative Frobenius trace of `coord a 1` equals `-1`. -/
@[simp, grind =] theorem relativeTrace_coord_one (a : R) : relativeTrace a (coord a 1) = -1 := by
  have h : coord a 1 = (Polynomial.X : R[X]) • (1 : NodeAlgebra R a) - coord a 0 := by
    rw [X_smul_eq, mul_one]; ring
  rw [h, map_sub, map_smul, relativeTrace_one, smul_zero, relativeTrace_coord_zero, zero_sub]

/-- Monic quadratic relation `x ^ 2 = X • x - a` satisfied by `coord a 0` over `R[X]`. -/
theorem coord_zero_sq (a : R) :
    coord a 0 ^ 2 = (Polynomial.X : R[X]) • coord a 0 - algebraMap R (NodeAlgebra R a) a := by
  rw [X_smul_eq, add_mul, mul_comm (coord a 1) (coord a 0), coord_zero_mul_coord_one]; ring

/-- The relative Frobenius trace of `coord a 0 ^ 2` equals `Polynomial.X`. -/
@[simp, grind =] theorem relativeTrace_coord_zero_sq (a : R) :
    relativeTrace a (coord a 0 ^ 2) = Polynomial.X := by
  rw [coord_zero_sq, show algebraMap R (NodeAlgebra R a) a =
      (Polynomial.C a : R[X]) • (1 : NodeAlgebra R a) by
        rw [C_smul_eq, Algebra.algebraMap_eq_smul_one],
    map_sub, map_smul, map_smul, relativeTrace_coord_zero, relativeTrace_one, smul_eq_mul, mul_one,
    smul_zero, sub_zero]

/-- The relative Frobenius trace of `coord a 1 ^ 2` equals `-Polynomial.X`. -/
@[simp, grind =] theorem relativeTrace_coord_one_sq (a : R) :
    relativeTrace a (coord a 1 ^ 2) = -Polynomial.X := by
  have h : coord a 1 ^ 2 = (Polynomial.X ^ 2 : R[X]) • (1 : NodeAlgebra R a) -
      (2 * Polynomial.X : R[X]) • coord a 0 + coord a 0 ^ 2 := by
    simp only [Algebra.smul_def, algebraMap_sumPoly_apply, map_pow, map_mul, map_ofNat,
      Polynomial.aeval_X, mul_one]; ring
  rw [h, map_add, map_sub, map_smul, map_smul, relativeTrace_one, relativeTrace_coord_zero,
    relativeTrace_coord_zero_sq, smul_zero, smul_eq_mul, mul_one]; ring

/-- The `2 × 2` Gram matrix of `Algebra.gorensteinPairing (relativeTrace a)` in `sumPolyBasis a`. -/
def relativeTraceGramMatrix (a : R) : Matrix (Fin 2) (Fin 2) R[X] :=
  Matrix.of fun i j ↦ Algebra.gorensteinPairing (relativeTrace a) (sumPolyBasis a i)
    (sumPolyBasis a j)

/-- Entrywise definitional formula for `relativeTraceGramMatrix a`. -/
theorem relativeTraceGramMatrix_def (a : R) (i j : Fin 2) : relativeTraceGramMatrix a i j =
    Algebra.gorensteinPairing (relativeTrace a) (sumPolyBasis a i) (sumPolyBasis a j) := by rfl

/-- Explicit `2 × 2` formula `![![0, 1], ![1, X]]` for `relativeTraceGramMatrix a`. -/
theorem relativeTraceGramMatrix_eq (a : R) :
    relativeTraceGramMatrix a = Matrix.of ![![0, 1], ![1, Polynomial.X]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [relativeTraceGramMatrix, ← sq]

/-- The Gram matrix of `relativeTrace a` in `sumPolyBasis a` has determinant `-1`. -/
@[simp, grind =] theorem det_relativeTraceGramMatrix (a : R) :
    (relativeTraceGramMatrix a).det = -1 := by
  rw [relativeTraceGramMatrix_eq, Matrix.det_fin_two_of]; simp

/-- The Gram determinant of `relativeTrace a` is a unit in `R[X]` over any commutative ring `R`. -/
theorem isUnit_det_relativeTraceGramMatrix (a : R) : IsUnit (relativeTraceGramMatrix a).det := by
  rw [det_relativeTraceGramMatrix]; exact isUnit_one.neg

/-- Explicit dual family `(-coord a 1, 1)` to `sumPolyBasis a = (1, coord a 0)`. -/
def sumPolyDualVec (a : R) : Fin 2 → NodeAlgebra R a := ![-coord a 1, 1]

/-- Definitional formula for `sumPolyDualVec a`. -/
theorem sumPolyDualVec_def (a : R) : sumPolyDualVec a = ![-coord a 1, 1] := by rfl

/-- The `0`-th vector of `sumPolyDualVec a` equals `-coord a 1`. -/
@[simp, grind =] theorem sumPolyDualVec_zero (a : R) : sumPolyDualVec a 0 = -coord a 1 := by rfl

/-- The `1`-st vector of `sumPolyDualVec a` equals `1`. -/
@[simp, grind =] theorem sumPolyDualVec_one (a : R) : sumPolyDualVec a 1 = 1 := by rfl

/-- Algebraic identity `-coord a 1 = -X • 1 + coord a 0` for the first dual basis vector. -/
theorem sumPolyDualVec_zero_eq_sub (a : R) :
    sumPolyDualVec a 0 = -(Polynomial.X : R[X]) • (1 : NodeAlgebra R a) + coord a 0 := by
  rw [sumPolyDualVec_zero, neg_smul, X_smul_eq, mul_one]; ring

/-- Kronecker biorthogonality between `sumPolyDualVec a` and `sumPolyBasis a`. -/
theorem gorensteinPairing_sumPolyDualVec (a : R) (i j : Fin 2) :
    Algebra.gorensteinPairing (relativeTrace a) (sumPolyDualVec a i) (sumPolyBasis a j) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp
  · rw [Algebra.gorensteinPairing_apply, sumPolyDualVec_zero_eq_sub, sumPolyBasis_one, add_mul,
      neg_smul, neg_mul, smul_mul_assoc, one_mul, ← sq, map_add, map_neg, map_smul,
      relativeTrace_coord_zero, relativeTrace_coord_zero_sq, smul_eq_mul, mul_one, neg_add_cancel]
    rfl
  · simp
  · simp

/-- **Perfect relative Frobenius trace**: `relativeTrace a` is a Gorenstein trace over `R[X]`. -/
theorem isGorensteinTrace_relativeTrace (a : R) : Algebra.IsGorensteinTrace (relativeTrace a) := by
  rw [Algebra.isGorensteinTrace_iff_bijective_gorensteinPairing]
  let invMap : (NodeAlgebra R a →ₗ[R[X]] R[X]) →ₗ[R[X]] NodeAlgebra R a :=
    { toFun := fun φ ↦ φ 1 • sumPolyDualVec a 0 + φ (coord a 0) • sumPolyDualVec a 1
      map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [mul_smul, smul_add] }
  have hcomp (i : Fin 2) : invMap (Algebra.gorensteinPairing (relativeTrace a) (sumPolyBasis a i)) =
      sumPolyBasis a i := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, invMap, LinearMap.coe_mk, AddHom.coe_mk]
    · simp only [sumPolyBasis_zero, Algebra.gorensteinPairing_apply, one_mul, relativeTrace_one,
        relativeTrace_coord_zero, zero_smul, one_smul, zero_add, sumPolyDualVec_one]
    · simp only [sumPolyBasis_one, Algebra.gorensteinPairing_apply, mul_one, ← sq,
        relativeTrace_coord_zero, relativeTrace_coord_zero_sq, one_smul, sumPolyDualVec_zero_eq_sub,
        sumPolyDualVec_one, neg_smul]; abel
  refine Function.bijective_iff_has_inverse.mpr ⟨invMap, fun z ↦ ?_, fun φ ↦ ?_⟩
  · have hz := (sumPolyBasis a).sum_repr z; conv_lhs => rw [← hz]
    rw [Fin.sum_univ_two, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hcomp 0, hcomp 1]
    rw [Fin.sum_univ_two] at hz; exact hz
  · refine (sumPolyBasis a).ext fun j ↦ ?_
    simp only [invMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, gorensteinPairing_sumPolyDualVec]
    fin_cases j <;> simp

/-- `NodeAlgebra R a`-linear self-duality via `relativeTrace a`. -/
def relativeTraceMatlisEquiv (a : R) :
    NodeAlgebra R a ≃ₗ[NodeAlgebra R a] TauCeti.MatlisDual R[X] R[X] (NodeAlgebra R a) :=
  Algebra.gorensteinTraceEquiv (isGorensteinTrace_relativeTrace a)

/-- Definitional characterization of `relativeTraceMatlisEquiv a`. -/
theorem relativeTraceMatlisEquiv_def (a : R) : relativeTraceMatlisEquiv a =
    Algebra.gorensteinTraceEquiv (isGorensteinTrace_relativeTrace a) := by rfl

/-- Evaluation of `relativeTraceMatlisEquiv a z` at `w` equals `relativeTrace a (z * w)`. -/
@[simp, grind =] theorem relativeTraceMatlisEquiv_apply (a : R) (z w : NodeAlgebra R a) :
    TauCeti.MatlisDual.equivLinearMap R[X] R[X] (NodeAlgebra R a)
        (relativeTraceMatlisEquiv a z) w = relativeTrace a (z * w) :=
  Algebra.gorensteinTraceEquiv_apply (isGorensteinTrace_relativeTrace a) z w

/-- `R[X]`-linear self-duality `NodeAlgebra R a ≃ₗ[R[X]] (NodeAlgebra R a →ₗ[R[X]] R[X])`. -/
def relativeTracePairingEquiv (a : R) :
    NodeAlgebra R a ≃ₗ[R[X]] (NodeAlgebra R a →ₗ[R[X]] R[X]) :=
  Algebra.gorensteinPairingEquiv (isGorensteinTrace_relativeTrace a)

/-- Definitional characterization of `relativeTracePairingEquiv a`. -/
theorem relativeTracePairingEquiv_def (a : R) : relativeTracePairingEquiv a =
    Algebra.gorensteinPairingEquiv (isGorensteinTrace_relativeTrace a) := by rfl

/-- Evaluation of `relativeTracePairingEquiv a z` at `w` equals `relativeTrace a (z * w)`. -/
@[simp, grind =] theorem relativeTracePairingEquiv_apply (a : R) (z w : NodeAlgebra R a) :
    relativeTracePairingEquiv a z w = relativeTrace a (z * w) :=
  Algebra.gorensteinPairingEquiv_apply (isGorensteinTrace_relativeTrace a) z w

/-- Explicit inverse formula for `(relativeTracePairingEquiv a).symm` via the dual basis. -/
@[simp, grind =] theorem relativeTracePairingEquiv_symm_apply (a : R)
    (φ : NodeAlgebra R a →ₗ[R[X]] R[X]) :
    (relativeTracePairingEquiv a).symm φ = φ 1 • (-coord a 1) + φ (coord a 0) • 1 := by
  apply (relativeTracePairingEquiv a).injective; rw [LinearEquiv.apply_symm_apply]
  refine (sumPolyBasis a).ext fun j ↦ ?_
  rw [show relativeTracePairingEquiv a (φ 1 • (-coord a 1) + φ (coord a 0) • 1) =
      φ 1 • Algebra.gorensteinPairing (relativeTrace a) (sumPolyDualVec a 0) +
        φ (coord a 0) • Algebra.gorensteinPairing (relativeTrace a) (sumPolyDualVec a 1) by
      rw [map_add, map_smul, map_smul]; rfl,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    gorensteinPairing_sumPolyDualVec, gorensteinPairing_sumPolyDualVec]
  fin_cases j <;> simp
end RelativeTrace
end NodeAlgebra

/-! ### 2. Global and Local Iwanaga–Gorensteinness of Regular Rings and Nodal Algebras -/

section RegularAndNodeIwanagaGorenstein
universe u
private theorem isIwanagaGorenstein_of_isRegularLocalRing_aux (d : ℕ) :
    ∀ (Q : Type u) [CommRing Q] [_root_.IsRegularLocalRing Q],
      ringKrullDim Q = d → TauCeti.IsIwanagaGorenstein Q := by
  induction d with
  | zero =>
    intro Q _ _ hdim
    have hm : maximalIdeal Q = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal Q).fg_of_isNoetherianRing).mp
        (by
          exact_mod_cast (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := Q)).trans hdim)
    let _ : Field Q := (isField_iff_maximalIdeal_eq.mpr hm).toField; infer_instance
  | succ d ih =>
    intro Q _ _ hdim
    obtain ⟨x, hxm, hx2, -⟩ :=
      TauCeti.IsLocalRing.exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes (R := Q)
        (by rw [hdim]; exact_mod_cast d.succ_pos)
    have hx0 : x ≠ 0 := fun h0 ↦ hx2 (h0 ▸ zero_mem _)
    have : _root_.IsRegularLocalRing (Q ⧸ Ideal.span {x}) :=
      TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hx2
    have hdrop := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
      (IsSMulRegular.of_ne_zero hx0) hxm
    rw [hdim, Nat.cast_succ, ENat.WithBot.add_one_cancel] at hdrop
    have := ih (Q ⧸ Ideal.span {x}) hdrop
    exact (TauCeti.isIwanagaGorenstein_iff_quotient_span_singleton hxm
      (IsSMulRegular.of_ne_zero hx0)).mpr inferInstance

/-- **Every regular local ring is Iwanaga–Gorenstein**. -/
theorem IsRegularLocalRing.isIwanagaGorenstein (Q : Type u) [CommRing Q]
    [_root_.IsRegularLocalRing Q] : TauCeti.IsIwanagaGorenstein Q :=
  isIwanagaGorenstein_of_isRegularLocalRing_aux (maximalIdeal Q).spanFinrank Q
    (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := Q)).symm

/-- Over a regular local ring `Q`, the self-injective dimension of `Q` equals `ringKrullDim Q`. -/
theorem IsRegularLocalRing.injectiveDimension_eq_ringKrullDim (Q : Type u) [CommRing Q]
    [_root_.IsRegularLocalRing Q] : injectiveDimension (ModuleCat.of Q Q) = ringKrullDim Q :=
  have := IsRegularLocalRing.isIwanagaGorenstein Q
  TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim

namespace NodeAlgebra
open TauCeti (NodeAlgebra)
open TauCeti.NodeAlgebra
/-- Whenever `R[X]` is Iwanaga–Gorenstein, `NodeAlgebra R a` is a Gorenstein `R[X]`-algebra. -/
scoped instance isGorenstein_sumPoly {R : Type u} [CommRing R] [TauCeti.IsIwanagaGorenstein R[X]]
    (a : R) : Algebra.IsGorenstein R[X] (NodeAlgebra R a) :=
  (isGorensteinTrace_relativeTrace a).isGorenstein

/-- Whenever `R[X]` is locally Iwanaga–Gorenstein at every prime ideal, `NodeAlgebra R a` is a
Gorenstein `R[X]`-algebra. -/
theorem isGorenstein_sumPoly_of_forall_prime {R : Type u} [CommRing R] (a : R)
    (h : ∀ (p : Ideal R[X]) [p.IsPrime], TauCeti.IsIwanagaGorenstein (Localization.AtPrime p)) :
    Algebra.IsGorenstein R[X] (NodeAlgebra R a) := by
  rw [Algebra.isGorenstein_iff_of_finite_of_projective]; intro p _
  have := h p
  exact (Algebra.isGorensteinTrace_baseChange (Localization.AtPrime p)
    (isGorensteinTrace_relativeTrace a)).isIwanagaGorenstein

/-- Over any commutative regular ring `R`, `NodeAlgebra R a` is a Gorenstein `R[X]`-algebra. -/
theorem isGorenstein_sumPoly_of_isRegularRing {R : Type u} [CommRing R] [IsRegularRing R]
    (a : R) : Algebra.IsGorenstein R[X] (NodeAlgebra R a) :=
  isGorenstein_sumPoly_of_forall_prime a fun p _ ↦ by
    have := IsRegularRing.isRegularLocalRing_localization p
    exact IsRegularLocalRing.isIwanagaGorenstein (Localization.AtPrime p)

/-- Over any field `K`, `NodeAlgebra K a` is a Gorenstein `K[X]`-algebra. -/
theorem isGorenstein_sumPoly_of_field (K : Type u) [Field K] (a : K) :
    Algebra.IsGorenstein K[X] (NodeAlgebra K a) := isGorenstein_sumPoly_of_isRegularRing a

/-- If `R[X]` is Iwanaga–Gorenstein, then `NodeAlgebra R a` is Iwanaga–Gorenstein. -/
theorem isIwanagaGorenstein_of_polynomial {R : Type u} [CommRing R]
    [TauCeti.IsIwanagaGorenstein R[X]] (a : R) : TauCeti.IsIwanagaGorenstein (NodeAlgebra R a) :=
  (isGorensteinTrace_relativeTrace a).isIwanagaGorenstein

/-- Whenever `R[X]` is Iwanaga–Gorenstein, `NodeAlgebra R a` is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay_of_polynomial {R : Type u} [CommRing R] [TauCeti.IsIwanagaGorenstein R[X]]
    (a : R) : TauCeti.Ring.IsCohenMacaulay (NodeAlgebra R a) :=
  have := isIwanagaGorenstein_of_polynomial a; inferInstance

/-- Over any field `K` and smoothing parameter `a : K`, `NodeAlgebra K a` is Iwanaga–Gorenstein. -/
scoped instance isIwanagaGorenstein_of_field {K : Type u} [Field K] (a : K) :
    TauCeti.IsIwanagaGorenstein (NodeAlgebra K a) :=
  have := TauCeti.IsIwanagaGorenstein.of_isPrincipalIdealRing K[X]
  isIwanagaGorenstein_of_polynomial a

/-- Over any field `K` and `a : K`, `NodeAlgebra K a` is a Cohen–Macaulay ring. -/
scoped instance isCohenMacaulay_of_field {K : Type u} [Field K] (a : K) :
    TauCeti.Ring.IsCohenMacaulay (NodeAlgebra K a) := inferInstance

private noncomputable def localizedSelfEquivAtPrime (A : Type u) [CommRing A] (m : Ideal A)
    [m.IsPrime] : (ModuleCat.of A A).localizedModule m.primeCompl ≃ₗ[Localization.AtPrime m]
      ModuleCat.of (Localization.AtPrime m) (Localization.AtPrime m) :=
  have := ModuleCat.localizedModule_isLocalizedModule (ModuleCat.of A A) m.primeCompl
  LinearEquiv.extendScalarsOfIsLocalization m.primeCompl (Localization.AtPrime m)
    (IsLocalizedModule.linearEquiv m.primeCompl
      ((ModuleCat.of A A).localizedModuleMkLinearMap m.primeCompl)
      (Algebra.linearMap A (Localization.AtPrime m)))

/-- Over any field `K` and `a : K`, `NodeAlgebra K a` has self-injective dimension `1`. -/
theorem injectiveDimension_eq_one_of_field {K : Type u} [Field K] (a : K) :
    injectiveDimension (ModuleCat.of (NodeAlgebra K a) (NodeAlgebra K a)) = 1 := by
  have := ModuleCat.hasInjectiveDimensionLE_self_one_of_isPrincipalIdealRing K[X]
  have hle : HasInjectiveDimensionLE (ModuleCat.of (NodeAlgebra K a) (NodeAlgebra K a)) 1 :=
    (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv (relativeTraceMatlisEquiv a) 1).mpr
      (TauCeti.MatlisDual.hasInjectiveDimensionLE (R := K[X]) (A := NodeAlgebra K a) K[X] 1)
  apply le_antisymm ((injectiveDimension_le_iff _ 1).mpr hle)
  rw [ModuleCat.injectiveDimension_eq_iSup_localizedModule_maximal]
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (NodeAlgebra K a); have := hm.isPrime
  refine le_trans ?_ (le_iSup (fun x : MaximalSpectrum (NodeAlgebra K a) ↦
    injectiveDimension ((ModuleCat.of (NodeAlgebra K a) (NodeAlgebra K a)).localizedModule
      x.asIdeal.primeCompl)) ⟨m, hm⟩)
  change (1 : WithBot ℕ∞) ≤ _
  rw [ModuleCat.injectiveDimension_eq_of_linearEquiv
      (localizedSelfEquivAtPrime (NodeAlgebra K a) m),
    TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim,
    IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
  obtain ⟨q, hq_min, hqm⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ m)
  have : q.IsPrime := hq_min.1.1
  have hlt : q < m := lt_of_le_of_ne hqm fun h_eq ↦ one_ne_zero <|
    (isPureDimensional_primeSpectrum_iff.mp (isPureDimensional_primeSpectrum a) q hq_min).symm.trans
      (ringKrullDim_eq_zero_of_isField ((Quotient.maximal_ideal_iff_isField_quotient q).mp
        (h_eq ▸ hm)))
  exact WithBot.coe_le_coe.mpr (le_trans (by simp) (Ideal.height_add_one_le_of_lt_of_isPrime hlt))

/-- Over a regular ring `R`, every localization `(NodeAlgebra R a)_p` is Iwanaga–Gorenstein. -/
theorem isIwanagaGorenstein_localization_atPrime {R : Type u} [CommRing R] [IsRegularRing R]
    (a : R) (p : Ideal (NodeAlgebra R a)) [p.IsPrime] :
    TauCeti.IsIwanagaGorenstein (Localization.AtPrime p) := by
  let q : MvPolynomial (Fin 2) R →+* NodeAlgebra R a := (NodeAlgebra.mk a).toRingHom
  let P := p.comap q; have : P.IsPrime := Ideal.IsPrime.comap q
  let Q := Localization.AtPrime P
  have : _root_.IsRegularLocalRing Q := IsRegularRing.isRegularLocalRing_localization P
  let f0 : MvPolynomial (Fin 2) R := MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a
  let f : Q := algebraMap (MvPolynomial (Fin 2) R) Q f0
  have hfP : f0 ∈ P := by
    change q f0 ∈ p
    rw [RingHom.mem_ker.mp ((NodeAlgebra.ker_mk a).symm ▸ mem_span_singleton_self f0)]
    exact p.zero_mem
  have hfm : f ∈ maximalIdeal Q := (IsLocalization.AtPrime.to_map_mem_maximal_iff Q P f0).mpr hfP
  have hf_nzd := IsLocalization.nonZeroDivisors_le_comap P.primeCompl Q
    (X_mul_X_sub_C_mem_nonZeroDivisors a)
  have hf_reg : IsSMulRegular Q f := fun u v huv ↦ sub_eq_zero.mp <|
    (mem_nonZeroDivisors_iff.mp hf_nzd).2 (u - v) (by
      have hmul : f * u = f * v := huv; linear_combination hmul)
  have : TauCeti.IsIwanagaGorenstein (Q ⧸ Ideal.span {f}) :=
    (TauCeti.isIwanagaGorenstein_iff_quotient_span_singleton hfm hf_reg).mp
      (IsRegularLocalRing.isIwanagaGorenstein Q)
  let φ : MvPolynomial (Fin 2) R →ₐ[R] Q ⧸ Ideal.span {f} :=
    (Ideal.Quotient.mkₐ R (Ideal.span {f})).comp
      (IsScalarTower.toAlgHom R (MvPolynomial (Fin 2) R) Q)
  have hφ : φ (MvPolynomial.X 0) * φ (MvPolynomial.X 1) = algebraMap R (Q ⧸ Ideal.span {f}) a := by
    have h0 : φ f0 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self f)
    simpa only [f0, map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_eq_zero]
      using h0
  let gAlg := NodeAlgebra.lift a (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) hφ
  have hcomp : gAlg.comp (NodeAlgebra.mk a) = φ := by ext i; fin_cases i <;> simp [gAlg]
  let _ := RingHom.toAlgebra (S := Q ⧸ Ideal.span {f}) gAlg.toRingHom
  have hloc := IsLocalization.of_surjective (S := Q) (S' := Q ⧸ Ideal.span {f}) P.primeCompl q
    (NodeAlgebra.mk_surjective a) (Ideal.Quotient.mk (Ideal.span {f})) Ideal.Quotient.mk_surjective
    (congrArg AlgHom.toRingHom hcomp).symm (by
      have hker : RingHom.ker q = Ideal.span {f0} := NodeAlgebra.ker_mk a
      rw [mk_ker, hker, Ideal.map_span, Set.image_singleton])
  have : IsLocalization p.primeCompl (Q ⧸ Ideal.span {f}) :=
    map_primeCompl_comap_of_surjective q (NodeAlgebra.mk_surjective a) p ▸ hloc
  exact (IsLocalization.algEquiv p.primeCompl (Q ⧸ Ideal.span {f})
    (Localization.AtPrime p)).toRingEquiv.isIwanagaGorenstein

/-- Over any regular ring `R`, every prime localization `(NodeAlgebra R a)_p` is Cohen–Macaulay. -/
theorem isCohenMacaulayModule_localization_atPrime {R : Type u} [CommRing R] [IsRegularRing R]
    (a : R) (p : Ideal (NodeAlgebra R a)) [p.IsPrime] :
    Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) :=
  have := isIwanagaGorenstein_localization_atPrime a p
  TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self

/-- Over any regular ring `R`, `NodeAlgebra R a` is globally a Cohen–Macaulay ring. -/
scoped instance isCohenMacaulay_of_isRegularRing {R : Type u} [CommRing R] [IsRegularRing R]
    (a : R) : TauCeti.Ring.IsCohenMacaulay (NodeAlgebra R a) :=
  have : IsNoetherianRing (NodeAlgebra R a) := Algebra.FiniteType.isNoetherianRing R _
  TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr
    fun p _ ↦ isCohenMacaulayModule_localization_atPrime a p

/-- Over a regular ring `R`, `injectiveDimension` of `(NodeAlgebra R a)_p` equals its Krull dim. -/
theorem injectiveDimension_localization_atPrime {R : Type u} [CommRing R] [IsRegularRing R]
    (a : R) (p : Ideal (NodeAlgebra R a)) [p.IsPrime] :
    injectiveDimension (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) =
      ringKrullDim (Localization.AtPrime p) :=
  have := isIwanagaGorenstein_localization_atPrime a p
  TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim

/-- Over a regular ring `R` with `ringKrullDim R < ⊤`, `NodeAlgebra R a` is Iwanaga–Gorenstein. -/
theorem isIwanagaGorenstein_of_isRegularRing {R : Type u} [CommRing R] [IsRegularRing R]
    (hdim : ringKrullDim R < ⊤) (a : R) : TauCeti.IsIwanagaGorenstein (NodeAlgebra R a) := by
  have : IsNoetherianRing (NodeAlgebra R a) := Algebra.FiniteType.isNoetherianRing R _
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (NodeAlgebra R a) := Module.subsingleton R (NodeAlgebra R a)
    have : Module.Injective (NodeAlgebra R a) (NodeAlgebra R a) :=
      Module.Baer.injective fun _ _ ↦ ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩
    refine TauCeti.isIwanagaGorenstein_commRing_iff.mpr ⟨inferInstance, 0, ?_⟩
    rwa [← injective_iff_hasInjectiveDimensionLE_zero, ← Module.injective_iff_injective_object]
  · obtain ⟨d0, hd0⟩ := WithBot.ne_bot_iff_exists.mp
      (mt ringKrullDim_eq_bot_iff_subsingleton.mp (not_subsingleton R))
    lift d0 to ℕ using fun htop ↦ hdim.ne (hd0.symm.trans (by simp [htop]))
    have hdimA : ringKrullDim (NodeAlgebra R a) = ((d0 + 1 : ℕ) : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_ringKrullDim_add_one, ← hd0]; norm_cast
    refine TauCeti.isIwanagaGorenstein_commRing_iff.mpr ⟨inferInstance, d0 + 1, ?_⟩
    rw [ModuleCat.hasInjectiveDimensionLE_iff_forall_maximalSpectrum]; intro m
    have := m.2.isPrime; let Am := Localization.AtPrime m.asIdeal
    have : TauCeti.IsIwanagaGorenstein Am := isIwanagaGorenstein_localization_atPrime a m.asIdeal
    have hinj_m : injectiveDimension (ModuleCat.of Am Am) ≤ ((d0 + 1 : ℕ) : WithBot ℕ∞) := by
      rw [TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim,
        IsLocalization.AtPrime.ringKrullDim_eq_height m.asIdeal Am]
      exact Ideal.height_le_ringKrullDim_of_isPrime.trans_eq hdimA
    exact (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv
      (localizedSelfEquivAtPrime (NodeAlgebra R a) m.asIdeal) (d0 + 1)).mpr
      ((injectiveDimension_le_iff (ModuleCat.of Am Am) (d0 + 1)).mp hinj_m)

/-- Over a discrete valuation ring `R`, `NodeAlgebra R a` is globally Iwanaga–Gorenstein. -/
scoped instance isIwanagaGorenstein_of_isDiscreteValuationRing {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] (a : R) :
    TauCeti.IsIwanagaGorenstein (NodeAlgebra R a) :=
  isIwanagaGorenstein_of_isRegularRing
    (by rw [IsDiscreteValuationRing.ringKrullDim_eq_one]; decide) a

/-- Specialization of global Iwanaga–Gorensteinness to `NodeAlgebra R (π ^ n)` over a DVR. -/
theorem isIwanagaGorenstein_pow_of_isDiscreteValuationRing {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (π : R) (n : ℕ) :
    TauCeti.IsIwanagaGorenstein (NodeAlgebra R (π ^ n)) := inferInstance

/-- **Thick DVR node at the closed origin**: for uniformizer `π` (`Irreducible π`) and `2 ≤ n`,
the origin of `NodeAlgebra R (π ^ n)` is `2`-dim Iwanaga–Gorenstein and non-regular. -/
theorem isIwanagaGorenstein_localization_origin_of_irreducible {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 2 ≤ n) :
    let 𝔪₀ := (((maximalIdeal R).comap
      (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) R →+* R)).map (NodeAlgebra.mk (π ^ n)))
    ∃ hPrime : 𝔪₀.IsPrime, @IsLocalRing (Localization.AtPrime 𝔪₀) _ ∧
      TauCeti.IsIwanagaGorenstein (Localization.AtPrime 𝔪₀) ∧
      ringKrullDim (Localization.AtPrime 𝔪₀) = 2 ∧
      injectiveDimension (ModuleCat.of (Localization.AtPrime 𝔪₀) (Localization.AtPrime 𝔪₀)) = 2 ∧
      (@maximalIdeal (Localization.AtPrime 𝔪₀) _
        (@Localization.AtPrime.isLocalRing _ _ 𝔪₀ hPrime)).spanFinrank = 3 ∧
      ¬ _root_.IsRegularLocalRing (Localization.AtPrime 𝔪₀) := by
  intro 𝔪₀; have hπm : π ∈ maximalIdeal R := hπ.not_isUnit
  have hPrime : 𝔪₀.IsPrime := (isPrime_map_quotient_X_mul_X_sub_C_pow_iff hπm n).mpr (by omega)
  refine ⟨hPrime, @Localization.AtPrime.isLocalRing _ _ 𝔪₀ hPrime, inferInstance,
    ringKrullDim_localization_quotient_X_mul_X_sub_C_of_isDiscreteValuationRing (π ^ n),
    TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim.trans
      (ringKrullDim_localization_quotient_X_mul_X_sub_C_of_isDiscreteValuationRing (π ^ n)),
    spanFinrank_maximalIdeal_localization_quotient_X_mul_X_sub_C_of_isDiscreteValuationRing
      (π ^ n) (pow_le_pow_right hn (pow_mem_pow hπm n)), fun hReg ↦ ?_⟩
  have := (isRegularLocalRing_localization_quotient_X_mul_X_sub_C_pow_iff_of_irreducible hπ n).mp
    hReg
  omega
end NodeAlgebra
end RegularAndNodeIwanagaGorenstein

/-! ### 3. Plane-Curve Nodal Local Rings vs. the Spatial Triple-Axis Node -/

section PlaneCurveAndSpatialTripleNode
universe u
/-- For regular local `P` and `0 ≠ f ∈ 𝔪_P ^ 2`, `P ⧸ (f)` is Iwanaga–Gorenstein, non-regular. -/
theorem IsRegularLocalRing.isIwanagaGorenstein_quotient_span_singleton_of_mem_sq
    {P : Type u} [CommRing P] [_root_.IsRegularLocalRing P] {f : P}
    (hf_sq : f ∈ maximalIdeal P ^ 2) (hf0 : f ≠ 0) :
    IsLocalRing (P ⧸ Ideal.span {f}) ∧ TauCeti.IsIwanagaGorenstein (P ⧸ Ideal.span {f}) ∧
      TauCeti.Ring.IsCohenMacaulay (P ⧸ Ideal.span {f}) ∧
      ¬ _root_.IsRegularLocalRing (P ⧸ Ideal.span {f}) := by
  have hfm : f ∈ maximalIdeal P := Ideal.pow_le_self (by decide : 2 ≠ 0) hf_sq
  have : Nontrivial (P ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (maximalIdeal.isMaximal P).ne_top
      (top_le_iff.mp (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hfm))
  have hloc : IsLocalRing (P ⧸ Ideal.span {f}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {f})) Ideal.Quotient.mk_surjective
  have hIG : TauCeti.IsIwanagaGorenstein (P ⧸ Ideal.span {f}) :=
    (TauCeti.isIwanagaGorenstein_iff_quotient_span_singleton hfm
      (IsSMulRegular.of_ne_zero hf0)).mp (IsRegularLocalRing.isIwanagaGorenstein P)
  exact ⟨hloc, hIG, inferInstance, fun hReg ↦
    ((TauCeti.IsRegularLocalRing.quotient_span_singleton_iff hfm hf0).mp hReg) hf_sq⟩

/-- **Plane-curve nodal local hypersurface**: for `2`-dim regular local `P` and `0 ≠ f ∈ 𝔪_P ^ 2`,
`P ⧸ (f)` is `1`-dim Iwanaga–Gorenstein of `spanFinrank = 2` and non-regular. -/
theorem IsRegularLocalRing.isIwanagaGorenstein_quotient_of_ringKrullDim_eq_two
    {P : Type u} [CommRing P] [_root_.IsRegularLocalRing P] (hdimP : ringKrullDim P = 2)
    {f : P} (hf_sq : f ∈ maximalIdeal P ^ 2) (hf0 : f ≠ 0) :
    ∃ hloc : IsLocalRing (P ⧸ Ideal.span {f}),
      TauCeti.IsIwanagaGorenstein (P ⧸ Ideal.span {f}) ∧
        TauCeti.Ring.IsCohenMacaulay (P ⧸ Ideal.span {f}) ∧
        ringKrullDim (P ⧸ Ideal.span {f}) = 1 ∧
        injectiveDimension (ModuleCat.of (P ⧸ Ideal.span {f}) (P ⧸ Ideal.span {f})) = 1 ∧
        (@maximalIdeal (P ⧸ Ideal.span {f}) _ hloc).spanFinrank = 2 ∧
        ¬ _root_.IsRegularLocalRing (P ⧸ Ideal.span {f}) := by
  obtain ⟨hloc, hIG, hCM, hnotReg⟩ :=
    IsRegularLocalRing.isIwanagaGorenstein_quotient_span_singleton_of_mem_sq hf_sq hf0
  have hfm : f ∈ maximalIdeal P := Ideal.pow_le_self (by decide : 2 ≠ 0) hf_sq
  have hdimA := TauCeti.ringKrullDim_quotient_span_singleton_eq_one hdimP hfm
    (mem_nonZeroDivisors_of_ne_zero hf0)
  refine ⟨hloc, hIG, hCM, hdimA,
    TauCeti.IsIwanagaGorenstein.injectiveDimension_eq_ringKrullDim.trans hdimA, ?_, hnotReg⟩
  have hspan := TauCeti.IsLocalRing.spanFinrank_map_maximalIdeal_quotient_of_le_sq
    (maximalIdeal P).fg_of_isNoetherianRing ((Ideal.span_singleton_le_iff_mem _).mpr hf_sq)
  rw [@map_maximalIdeal_of_surjective P (P ⧸ Ideal.span {f}) _ _ _ hloc _
    Ideal.Quotient.mk_surjective] at hspan
  exact hspan.trans (by
    exact_mod_cast (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := P)).trans hdimP)

noncomputable section SpatialTripleNode
variable (K : Type u) [Field K]
/-- Maximal ideal `(X 0, X 1, X 2)` at the origin of `MvPolynomial (Fin 3) K`. -/
def spatialOriginIdeal : _root_.Ideal (MvPolynomial (Fin 3) K) :=
  (maximalIdeal K).comap (MvPolynomial.constantCoeff : MvPolynomial (Fin 3) K →+* K)

/-- Definitional characterization of `spatialOriginIdeal K`. -/
theorem spatialOriginIdeal_def : spatialOriginIdeal K =
    (maximalIdeal K).comap (MvPolynomial.constantCoeff : MvPolynomial (Fin 3) K →+* K) := by rfl
namespace Ideal
/-- `spatialOriginIdeal K` is a maximal ideal of `MvPolynomial (Fin 3) K`. -/
instance instIsMaximalSpatialOriginIdeal : (spatialOriginIdeal K).IsMaximal :=
  _root_.Ideal.comap_isMaximal_of_surjective _
    fun r ↦ ⟨MvPolynomial.C r, MvPolynomial.constantCoeff_C _ r⟩
end Ideal
private def tripleGenSet : Set (MvPolynomial (Fin 3) K) :=
  {MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 * MvPolynomial.X 2,
    MvPolynomial.X 2 * MvPolynomial.X 0}

/-- Defining ideal `(X 0 * X 1, X 1 * X 2, X 2 * X 0)` in `Localization.AtPrime`. -/
def spatialTripleIdeal : _root_.Ideal (Localization.AtPrime (spatialOriginIdeal K)) :=
  (_root_.Ideal.span (tripleGenSet K)).map
    (algebraMap (MvPolynomial (Fin 3) K) (Localization.AtPrime (spatialOriginIdeal K)))

/-- **Spatial triple-axis node**: a `1`-dimensional reduced Cohen–Macaulay local ring over `K`. -/
def SpatialTripleNode : Type u :=
  Localization.AtPrime (spatialOriginIdeal K) ⧸ spatialTripleIdeal K

namespace SpatialTripleNode
/-- Commutative ring structure on `SpatialTripleNode K`. -/
instance instCommRing : CommRing (SpatialTripleNode K) :=
  inferInstanceAs (CommRing (Localization.AtPrime (spatialOriginIdeal K) ⧸ spatialTripleIdeal K))

/-- `K`-algebra structure on `SpatialTripleNode K`. -/
instance instAlgebra : Algebra K (SpatialTripleNode K) :=
  inferInstanceAs (Algebra K (Localization.AtPrime (spatialOriginIdeal K) ⧸ spatialTripleIdeal K))

private def rawQuotEquiv :
    (Localization.AtPrime (spatialOriginIdeal K) ⧸ spatialTripleIdeal K) ≃ₐ[K]
      SpatialTripleNode K := AlgEquiv.refl

/-- Quotient `K`-algebra map to `SpatialTripleNode K`. -/
def mk : Localization.AtPrime (spatialOriginIdeal K) →ₐ[K] SpatialTripleNode K :=
  (rawQuotEquiv K).toAlgHom.comp (Ideal.Quotient.mkₐ K (spatialTripleIdeal K))

/-- Surjectivity of `SpatialTripleNode.mk K`. -/
theorem mk_surjective : Function.Surjective (mk K) := Ideal.Quotient.mk_surjective

/-- Coordinate image `x_i` in `SpatialTripleNode K` for `i : Fin 3`. -/
def coord (i : Fin 3) : SpatialTripleNode K :=
  mk K (algebraMap (MvPolynomial (Fin 3) K) _ (MvPolynomial.X i))

/-- Definitional characterization of `SpatialTripleNode.coord K i`. -/
theorem coord_def (i : Fin 3) : coord K i = mk K (algebraMap (MvPolynomial (Fin 3) K)
    (Localization.AtPrime (spatialOriginIdeal K)) (MvPolynomial.X i)) := by rfl

/-- Regular parameter `s = x_0 + x_1 + x_2` in `SpatialTripleNode K`. -/
def param : SpatialTripleNode K := coord K 0 + coord K 1 + coord K 2

/-- Definitional characterization of `SpatialTripleNode.param K`. -/
theorem param_def : param K = coord K 0 + coord K 1 + coord K 2 := by rfl

private def axisEval (i : Fin 3) : MvPolynomial (Fin 3) K →ₐ[K] K[X] :=
  MvPolynomial.aeval (fun j : Fin 3 ↦ if j = i then (Polynomial.X : K[X]) else 0)

private lemma eval_zero_axisEval (i : Fin 3) (p : MvPolynomial (Fin 3) K) :
    Polynomial.eval 0 (axisEval K i p) = MvPolynomial.constantCoeff p := by
  have h : (Polynomial.aeval (0 : K)).comp (axisEval K i) = MvPolynomial.aeval (0 : Fin 3 → K) := by
    ext j; simp only [AlgHom.comp_apply, axisEval, MvPolynomial.aeval_X, Pi.zero_apply]
    split_ifs <;> simp
  simpa [MvPolynomial.aeval_zero] using AlgHom.congr_fun h p

private lemma mul_X_mem_span_tripleGenSet {i j : Fin 3} (hij : i ≠ j) :
    MvPolynomial.X i * MvPolynomial.X j ∈ Ideal.span (tripleGenSet K) := by
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact subset_span (Or.inl rfl)
  · rw [mul_comm]; exact subset_span (Or.inr (Or.inr rfl))
  · rw [mul_comm]; exact subset_span (Or.inl rfl)
  · exact subset_span (Or.inr (Or.inl rfl))
  · exact subset_span (Or.inr (Or.inr rfl))
  · rw [mul_comm]; exact subset_span (Or.inr (Or.inl rfl))

private lemma aeval_X_mul_X_mem_of_eval_zero {i j : Fin 3} (hij : j ≠ i) {g : K[X]}
    (hg : Polynomial.eval 0 g = 0) :
    Polynomial.aeval (MvPolynomial.X j) g * MvPolynomial.X i ∈ Ideal.span (tripleGenSet K) := by
  obtain ⟨h, rfl⟩ : Polynomial.X ∣ g := by simpa using Polynomial.dvd_iff_isRoot.mpr hg
  rw [map_mul, Polynomial.aeval_X,
    show MvPolynomial.X j * Polynomial.aeval (MvPolynomial.X j) h * MvPolynomial.X i =
      (MvPolynomial.X j * MvPolynomial.X i) * Polynomial.aeval (MvPolynomial.X j) h by ring]
  exact mul_mem_right _ _ (mul_X_mem_span_tripleGenSet K hij)

private def axisApprox (q : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
  MvPolynomial.C (MvPolynomial.constantCoeff q) +
    ∑ i : Fin 3, Polynomial.aeval (MvPolynomial.X i)
      (axisEval K i q - Polynomial.C (MvPolynomial.constantCoeff q))

private lemma mem_span_tripleGenSet_iff (p : MvPolynomial (Fin 3) K) :
    p ∈ Ideal.span (tripleGenSet K) ↔ ∀ i : Fin 3, axisEval K i p = 0 := by
  refine ⟨fun hp i ↦ ?_, fun hp ↦ ?_⟩
  · refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rintro _ (rfl | rfl | rfl) <;> fin_cases i <;> simp [axisEval]
  · let mkQ := Ideal.Quotient.mk (Ideal.span (tripleGenSet K))
    have hmod : ∀ q : MvPolynomial (Fin 3) K, mkQ q = mkQ (axisApprox K q) := fun q ↦
      MvPolynomial.induction_on (motive := fun q ↦ mkQ q = mkQ (axisApprox K q)) q
        (fun c ↦ by simp [axisApprox, axisEval, ← MvPolynomial.algebraMap_eq,
          ← Polynomial.algebraMap_eq])
        (fun f g hf hg ↦ by
          rw [map_add, hf, hg, ← map_add, show axisApprox K (f + g) =
            axisApprox K f + axisApprox K g by
              simp only [axisApprox, map_add, add_sub_add_comm, Finset.sum_add_distrib]; ring])
        (fun f i hf ↦ by
          rw [map_mul, hf, ← map_mul]
          have hrhs : axisApprox K (f * MvPolynomial.X i) =
              Polynomial.aeval (MvPolynomial.X i) (axisEval K i f) * MvPolynomial.X i := by
            have h0 : MvPolynomial.constantCoeff (f * MvPolynomial.X i) = 0 := by simp
            have hs : axisEval K i (f * MvPolynomial.X i) = axisEval K i f * Polynomial.X := by
              simp [axisEval]
            simp only [axisApprox, h0, map_zero, zero_add, sub_zero]
            rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [axisEval, hji.symm])
              (fun h ↦ False.elim (h (Finset.mem_univ i))), hs, map_mul, Polynomial.aeval_X]
          rw [hrhs]; simp only [axisApprox, add_mul, Finset.sum_mul, map_add, map_sum]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
            (aeval_X_mul_X_mem_of_eval_zero K hji (by simp [eval_zero_axisEval])))
            (fun h ↦ False.elim (h (Finset.mem_univ i))), ← map_add]
          congr 1; rw [map_sub, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]; ring)
    have hq := hmod p
    have hc0 : MvPolynomial.constantCoeff p = 0 := by
      simpa [hp 0] using (eval_zero_axisEval K 0 p).symm
    have hpa : axisApprox K p = 0 := by simp [axisApprox, hp, hc0]
    rw [hpa, map_zero] at hq; exact Ideal.Quotient.eq_zero_iff_mem.mp hq

/-- Primality of the coordinate ideal `(X)` in `K[X]`. -/
scoped instance isPrime_span_X_poly : (Ideal.span {Polynomial.X} : Ideal K[X]).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

private lemma primeCompl_le_comap_axisEval (i : Fin 3) :
    (spatialOriginIdeal K).primeCompl ≤
      (Ideal.span {Polynomial.X} : Ideal K[X]).primeCompl.comap (axisEval K i).toRingHom := by
  intro y hy hdvd
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (show axisEval K i y ∈ _ from hdvd)
  have hev := congrArg (Polynomial.eval 0) hq
  rw [eval_zero_axisEval, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
  have hy0 : MvPolynomial.constantCoeff y ∉ maximalIdeal K := hy
  rw [maximalIdeal_eq_bot, Ideal.mem_bot] at hy0; exact hy0 hev

private def ambientToAxisLocal (i : Fin 3) :
    Localization.AtPrime (spatialOriginIdeal K) →+*
      Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]) :=
  IsLocalization.map (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))
    (axisEval K i).toRingHom (primeCompl_le_comap_axisEval K i)

/-- Injective ring homomorphism embedding `SpatialTripleNode K` into `Fin 3 → K[X]_{(X)}`. -/
def toAxisProd :
    SpatialTripleNode K →+*
      (Fin 3 → Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])) :=
  (Ideal.Quotient.lift (spatialTripleIdeal K) (RingHom.pi (ambientToAxisLocal K)) fun z hz ↦ by
    rw [spatialTripleIdeal, Ideal.map_span] at hz
    refine Submodule.span_induction (p := fun w _ ↦ RingHom.pi (ambientToAxisLocal K) w = 0)
      ?_ (map_zero _) (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
    rintro _ ⟨g, hg, rfl⟩; ext i
    simp only [RingHom.pi_apply, Pi.zero_apply, ambientToAxisLocal,
      IsLocalization.map_eq (primeCompl_le_comap_axisEval K i) g]
    change algebraMap K[X] _ (axisEval K i g) = 0
    rw [(mem_span_tripleGenSet_iff K g).mp (subset_span hg) i, map_zero]).comp
    (rawQuotEquiv K).symm.toRingHom

/-- Injectivity of `SpatialTripleNode.toAxisProd K`. -/
theorem toAxisProd_injective : Function.Injective (toAxisProd K) := by
  intro z₁ z₂ h12
  have hz_eq : toAxisProd K (z₁ - z₂) = 0 := by rw [map_sub, h12, sub_self]
  rw [← sub_eq_zero]; obtain ⟨y, hy⟩ := mk_surjective K (z₁ - z₂); rw [← hy] at hz_eq ⊢
  obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq (spatialOriginIdeal K).primeCompl y
  have hp_mem : p ∈ Ideal.span (tripleGenSet K) := by
    rw [mem_span_tripleGenSet_iff]; intro i; have hi := congrFun hz_eq i
    change ambientToAxisLocal K i (IsLocalization.mk' _ p s) = 0 at hi
    simp only [ambientToAxisLocal, IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff] at hi
    obtain ⟨c, hc⟩ := hi
    exact mul_left_cancel₀ (fun h ↦ c.2 (by rw [h]; exact zero_mem _)) (hc.trans (mul_zero _).symm)
  change (rawQuotEquiv K) (Ideal.Quotient.mk (spatialTripleIdeal K)
    (IsLocalization.mk' _ p s)) = 0
  rw [show Ideal.Quotient.mk (spatialTripleIdeal K)
      (IsLocalization.mk' (Localization.AtPrime (spatialOriginIdeal K)) p s) = 0 by
    rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hp_mem), map_zero]

/-- `SpatialTripleNode K` is nontrivial over every field `K`. -/
instance instNontrivial : Nontrivial (SpatialTripleNode K) := (toAxisProd K).domain_nontrivial

/-- `SpatialTripleNode K` is a local ring. -/
instance instIsLocalRing : IsLocalRing (SpatialTripleNode K) :=
  IsLocalRing.of_surjective' (mk K).toRingHom (mk_surjective K)

/-- `SpatialTripleNode K` is a Noetherian ring. -/
instance instIsNoetherianRing : IsNoetherianRing (SpatialTripleNode K) :=
  isNoetherianRing_of_surjective _ _ (mk K).toRingHom (mk_surjective K)

/-- `SpatialTripleNode K` is reduced, since it embeds into `Fin 3 → K[X]_{(X)}`. -/
instance isReduced : IsReduced (SpatialTripleNode K) :=
  have : ∀ _ : Fin 3, IsDomain (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])) :=
    fun _ ↦ IsLocalization.isDomain_localization
      (Ideal.span {Polynomial.X} : Ideal K[X]).primeCompl_le_nonZeroDivisors
  isReduced_of_injective (toAxisProd K) (toAxisProd_injective K)

/-- `param K = x_0 + x_1 + x_2` lies in the maximal ideal of `SpatialTripleNode K`. -/
theorem param_mem_maximalIdeal : param K ∈ maximalIdeal (SpatialTripleNode K) := by
  have hmem : MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 ∈ spatialOriginIdeal K := by
    change MvPolynomial.constantCoeff _ ∈ maximalIdeal K; simp
  rw [← map_maximalIdeal_of_surjective (mk K).toRingHom (mk_surjective K),
    show param K = (mk K).toRingHom (algebraMap (MvPolynomial (Fin 3) K) _
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)) by simp [param, coord]]
  exact Ideal.mem_map_of_mem _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff
    (Localization.AtPrime (spatialOriginIdeal K)) (spatialOriginIdeal K) _).mpr hmem)

/-- `param K = x_0 + x_1 + x_2` is a nonzerodivisor (`IsSMulRegular`) on `SpatialTripleNode K`. -/
theorem isSMulRegular_param : IsSMulRegular (SpatialTripleNode K) (param K) := by
  intro u v huv; apply toAxisProd_injective K; ext i
  have hi : toAxisProd K (param K) i * toAxisProd K u i =
      toAxisProd K (param K) i * toAxisProd K v i := by
    simpa only [smul_eq_mul, map_mul, Pi.mul_apply] using congrFun (congrArg (toAxisProd K) huv) i
  have hs : toAxisProd K (param K) i =
      algebraMap K[X] (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X]))
        Polynomial.X := by
    rw [show param K = mk K (algebraMap (MvPolynomial (Fin 3) K) _
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)) by simp [param, coord]]
    change ambientToAxisLocal K i (algebraMap (MvPolynomial (Fin 3) K) _
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)) = _
    rw [ambientToAxisLocal, IsLocalization.map_eq (primeCompl_le_comap_axisEval K i)]
    congr 1; fin_cases i <;> simp [axisEval]
  rw [hs] at hi
  have : IsDomain (Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal K[X])) :=
    IsLocalization.isDomain_localization
      (Ideal.span {Polynomial.X} : Ideal K[X]).primeCompl_le_nonZeroDivisors
  exact mul_left_cancel₀ (fun h0 ↦ Polynomial.X_ne_zero ((IsLocalization.injective _
    (Ideal.span {Polynomial.X} : Ideal K[X]).primeCompl_le_nonZeroDivisors)
    (h0.trans (map_zero _).symm))) hi

private def polyToTrivSqZero : MvPolynomial (Fin 3) K →ₐ[K] TrivSqZeroExt K (K × K) :=
  MvPolynomial.aeval
    ![TrivSqZeroExt.inr (1, 0), TrivSqZeroExt.inr (0, 1), TrivSqZeroExt.inr (-1, -1)]

private lemma isUnit_polyToTrivSqZero_of_mem_primeCompl
    (y : (spatialOriginIdeal K).primeCompl) : IsUnit (polyToTrivSqZero K y.1) := by
  have hy0 : MvPolynomial.constantCoeff y.1 ≠ 0 := by
    have hy : MvPolynomial.constantCoeff y.1 ∉ maximalIdeal K := y.2
    rwa [maximalIdeal_eq_bot, Ideal.mem_bot] at hy
  have hcomp : (TrivSqZeroExt.fstHom K K (K × K)).comp (polyToTrivSqZero K) =
      MvPolynomial.aeval (0 : Fin 3 → K) := by ext i; fin_cases i <;> simp [polyToTrivSqZero]
  have hf : (polyToTrivSqZero K y.1).fst = MvPolynomial.constantCoeff y.1 := by
    simpa [MvPolynomial.aeval_zero] using AlgHom.congr_fun hcomp y.1
  rwa [← notMem_maximalIdeal, TrivSqZeroExt.mem_maximalIdeal_iff_fst_eq_zero, hf]

private def ambientToTrivSqZero :
    Localization.AtPrime (spatialOriginIdeal K) →ₐ[K] TrivSqZeroExt K (K × K) where
  toRingHom := IsLocalization.lift (M := (spatialOriginIdeal K).primeCompl)
    (g := (polyToTrivSqZero K).toRingHom) (isUnit_polyToTrivSqZero_of_mem_primeCompl K)
  commutes' k := by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K)
      (Localization.AtPrime (spatialOriginIdeal K))]
    simp [IsLocalization.lift_eq, MvPolynomial.algebraMap_eq]

private lemma ambientToTrivSqZero_algebraMap (p : MvPolynomial (Fin 3) K) :
    ambientToTrivSqZero K
        (algebraMap (MvPolynomial (Fin 3) K) (Localization.AtPrime (spatialOriginIdeal K)) p) =
      polyToTrivSqZero K p :=
  IsLocalization.lift_eq (M := (spatialOriginIdeal K).primeCompl)
    (isUnit_polyToTrivSqZero_of_mem_primeCompl K) p

private def nodeToTrivSqZero : SpatialTripleNode K →ₐ[K] TrivSqZeroExt K (K × K) :=
  (Ideal.Quotient.liftₐ (spatialTripleIdeal K) (ambientToTrivSqZero K) fun z hz ↦ by
    rw [spatialTripleIdeal, Ideal.map_span] at hz
    refine Submodule.span_induction (p := fun w _ ↦ ambientToTrivSqZero K w = 0)
      ?_ (map_zero _) (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
    rintro _ ⟨_, (rfl | rfl | rfl), rfl⟩ <;>
      simp [ambientToTrivSqZero_algebraMap, polyToTrivSqZero, TrivSqZeroExt.inr_mul_inr]).comp
    (rawQuotEquiv K).symm.toAlgHom

private def quotParamToTrivSqZero :
    (SpatialTripleNode K ⧸ Ideal.span {param K}) →ₐ[K] TrivSqZeroExt K (K × K) :=
  Ideal.Quotient.liftₐ (Ideal.span {param K}) (nodeToTrivSqZero K) fun w hw ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hw; rw [map_mul]
    suffices h0 : nodeToTrivSqZero K (param K) = 0 by rw [h0, mul_zero]
    rw [show param K = mk K (algebraMap (MvPolynomial (Fin 3) K) _
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)) by simp [param, coord]]
    change ambientToTrivSqZero K (algebraMap (MvPolynomial (Fin 3) K) _
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)) = 0
    rw [ambientToTrivSqZero_algebraMap]; simp only [polyToTrivSqZero, map_add]; ext <;> simp

private def quotCoord (i : Fin 3) : SpatialTripleNode K ⧸ Ideal.span {param K} :=
  Ideal.Quotient.mk (Ideal.span {param K}) (coord K i)

private lemma quotParamToTrivSqZero_coord (i : Fin 3) :
    quotParamToTrivSqZero K (quotCoord K i) = polyToTrivSqZero K (MvPolynomial.X i) :=
  ambientToTrivSqZero_algebraMap K (MvPolynomial.X i)

private lemma quotCoord_two : quotCoord K 2 = -quotCoord K 0 - quotCoord K 1 := by
  have hsum : quotCoord K 0 + quotCoord K 1 + quotCoord K 2 = 0 := by
    simp only [quotCoord, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (param K))
  linear_combination hsum

private lemma quotCoord_mul (i j : Fin 2) :
    quotCoord K i.castSucc * quotCoord K j.castSucc = 0 := by
  have hdiff (a b : Fin 3) (hab : a ≠ b) : quotCoord K a * quotCoord K b = 0 := by
    simp only [quotCoord, coord, ← map_mul]
    suffices h0 : mk K (algebraMap (MvPolynomial (Fin 3) K) _
        (MvPolynomial.X a * MvPolynomial.X b)) = 0 by rw [h0, map_zero]
    change (rawQuotEquiv K) (Ideal.Quotient.mk (spatialTripleIdeal K) _) = 0
    have hmk : Ideal.Quotient.mk (spatialTripleIdeal K)
        (algebraMap (MvPolynomial (Fin 3) K) (Localization.AtPrime (spatialOriginIdeal K))
          (MvPolynomial.X a * MvPolynomial.X b)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_map_of_mem _ (mul_X_mem_span_tripleGenSet K hab))
    rw [hmk, map_zero]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero,
    Fin.castSucc_one]
  · have h02 := hdiff 0 2 (by decide); rw [quotCoord_two] at h02
    linear_combination -h02 - hdiff 0 1 (by decide)
  · exact hdiff 0 1 (by decide)
  · exact hdiff 1 0 (by decide)
  · have h12 := hdiff 1 2 (by decide); rw [quotCoord_two] at h12
    linear_combination -h12 - hdiff 1 0 (by decide)

private def trivSqZeroToQuotParam :
    TrivSqZeroExt K (K × K) →ₐ[K] (SpatialTripleNode K ⧸ Ideal.span {param K}) :=
  TrivSqZeroExt.liftEquivOfComm
    ⟨{ toFun := fun v ↦ v.1 • quotCoord K 0 + v.2 • quotCoord K 1
       map_add' := fun _ _ ↦ by simp [add_smul]; abel
       map_smul' := fun _ _ ↦ by simp [mul_smul, smul_add] },
     fun _ _ ↦ by
       simp only [LinearMap.coe_mk, AddHom.coe_mk, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
       have h00 := quotCoord_mul K 0 0; have h01 := quotCoord_mul K 0 1
       have h10 := quotCoord_mul K 1 0; have h11 := quotCoord_mul K 1 1
       simp only [Fin.castSucc_zero, Fin.castSucc_one] at h00 h01 h10 h11
       simp [h00, h01, h10, h11]⟩

/-- `K`-algebra isomorphism `SpatialTripleNode K ⧸ (param K) ≃ₐ[K] TrivSqZeroExt K (K × K)`. -/
def quotParamAlgEquiv :
    (SpatialTripleNode K ⧸ Ideal.span {param K}) ≃ₐ[K] TrivSqZeroExt K (K × K) := by
  refine AlgEquiv.ofAlgHom (quotParamToTrivSqZero K) (trivSqZeroToQuotParam K) ?_ ?_
  · refine TrivSqZeroExt.algHom_ext fun v ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, trivSqZeroToQuotParam,
      TrivSqZeroExt.liftEquivOfComm_apply, TrivSqZeroExt.lift_apply_inr, LinearMap.coe_mk,
      AddHom.coe_mk, map_add, map_smul, quotParamToTrivSqZero_coord]
    rw [show polyToTrivSqZero K (MvPolynomial.X 0) = TrivSqZeroExt.inr (1, 0) by
        simp [polyToTrivSqZero],
      show polyToTrivSqZero K (MvPolynomial.X 1) = TrivSqZeroExt.inr (0, 1) by
        simp [polyToTrivSqZero]]
    ext <;> simp
  · apply Ideal.Quotient.algHom_ext; refine AlgHom.ext fun x ↦ ?_
    obtain ⟨w, rfl⟩ := mk_surjective K x
    let qMk := (Ideal.Quotient.mkₐ K (Ideal.span {param K})).comp (mk K)
    let ψ₁ := ((trivSqZeroToQuotParam K).comp (quotParamToTrivSqZero K)).comp qMk
    suffices hψ : ψ₁.toRingHom = qMk.toRingHom from RingHom.congr_fun hψ w
    apply IsLocalization.ringHom_ext (spatialOriginIdeal K).primeCompl
    suffices hpoly : ψ₁.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) _) =
        qMk.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) _) from
      congrArg AlgHom.toRingHom hpoly
    apply MvPolynomial.algHom_ext; intro i
    simp only [ψ₁, qMk, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk]
    change trivSqZeroToQuotParam K (quotParamToTrivSqZero K (quotCoord K i)) = quotCoord K i
    rw [quotParamToTrivSqZero_coord]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp [polyToTrivSqZero, trivSqZeroToQuotParam]
    · simp [polyToTrivSqZero, trivSqZeroToQuotParam]
    · rw [quotCoord_two]; simp [polyToTrivSqZero, trivSqZeroToQuotParam, sub_eq_add_neg]

/-- `quotParamAlgEquiv K` sends the class of `coord K 0` to `TrivSqZeroExt.inr (1, 0)`. -/
@[simp, grind =] theorem quotParamAlgEquiv_coord_zero :
    quotParamAlgEquiv K (Ideal.Quotient.mk (Ideal.span {param K}) (coord K 0)) =
      TrivSqZeroExt.inr (1, 0) := by
  change quotParamToTrivSqZero K (quotCoord K 0) = _
  simp [quotParamToTrivSqZero_coord, polyToTrivSqZero]

/-- `quotParamAlgEquiv K` sends the class of `coord K 1` to `TrivSqZeroExt.inr (0, 1)`. -/
@[simp, grind =] theorem quotParamAlgEquiv_coord_one :
    quotParamAlgEquiv K (Ideal.Quotient.mk (Ideal.span {param K}) (coord K 1)) =
      TrivSqZeroExt.inr (0, 1) := by
  change quotParamToTrivSqZero K (quotCoord K 1) = _
  simp [quotParamToTrivSqZero_coord, polyToTrivSqZero]

/-- `(quotParamAlgEquiv K).symm` sends `TrivSqZeroExt.inr v` to `v.1 • [x_0] + v.2 • [x_1]`. -/
@[simp, grind =] theorem quotParamAlgEquiv_symm_inr (v : K × K) :
    (quotParamAlgEquiv K).symm (TrivSqZeroExt.inr v) =
      v.1 • Ideal.Quotient.mk (Ideal.span {param K}) (coord K 0) +
        v.2 • Ideal.Quotient.mk (Ideal.span {param K}) (coord K 1) := by
  change trivSqZeroToQuotParam K (TrivSqZeroExt.inr v) = _
  simp [trivSqZeroToQuotParam, quotCoord]

/-- `SpatialTripleNode K ⧸ (param K)` is a local ring. -/
instance instIsLocalRingQuotParam : IsLocalRing (SpatialTripleNode K ⧸ Ideal.span {param K}) :=
  (quotParamAlgEquiv K).toRingEquiv.symm.isLocalRing

/-- `SpatialTripleNode K ⧸ (param K)` is an Artinian ring. -/
instance instIsArtinianRingQuotParam :
    IsArtinianRing (SpatialTripleNode K ⧸ Ideal.span {param K}) :=
  have := Module.Finite.equiv (quotParamAlgEquiv K).symm.toLinearEquiv
  IsArtinianRing.of_finite K (SpatialTripleNode K ⧸ Ideal.span {param K})

/-- The spatial triple-axis node `SpatialTripleNode K` has Krull dimension `1`. -/
theorem ringKrullDim_eq_one : ringKrullDim (SpatialTripleNode K) = 1 := by
  have hdrop := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
    (isSMulRegular_param K) (param_mem_maximalIdeal K)
  have hdim0 : ringKrullDim (SpatialTripleNode K ⧸ Ideal.span {param K}) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv (quotParamAlgEquiv K).toRingEquiv,
      TrivSqZeroExt.ringKrullDim_eq, ringKrullDim_eq_zero_of_field]
  rwa [hdim0, zero_add, eq_comm] at hdrop

/-- `SpatialTripleNode K` is Cohen–Macaulay as a module over itself (depth `1 = dim`). -/
theorem isCohenMacaulayModule_self :
    Module.IsCohenMacaulay (SpatialTripleNode K) (SpatialTripleNode K) := by
  have hcmC : Module.IsCohenMacaulay (SpatialTripleNode K)
      (SpatialTripleNode K ⧸ Ideal.span {param K}) :=
    (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective
      (T := SpatialTripleNode K ⧸ Ideal.span {param K}) Ideal.Quotient.mk_surjective).mpr
      Module.isCohenMacaulay_of_krullDimLE_zero
  have hspan : param K • (⊤ : Submodule (SpatialTripleNode K) (SpatialTripleNode K)) =
      Ideal.span {param K} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  exact (Module.isCohenMacaulay_quotSMulTop_iff (isSMulRegular_param K)
    (param_mem_maximalIdeal K)).mp
    ((Submodule.quotEquivOfEq _ _ hspan).symm.isCohenMacaulay_iff.mp hcmC)

/-- `SpatialTripleNode K` is a Cohen–Macaulay ring (`TauCeti.Ring.IsCohenMacaulay`). -/
instance isCohenMacaulay : TauCeti.Ring.IsCohenMacaulay (SpatialTripleNode K) :=
  TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr (isCohenMacaulayModule_self K)

/-- The Artinian quotient `SpatialTripleNode K ⧸ (param K)` has total length `3` over itself. -/
theorem length_quotParam_eq_three : Module.length (SpatialTripleNode K ⧸ Ideal.span {param K})
    (SpatialTripleNode K ⧸ Ideal.span {param K}) = 3 := by
  let e := (quotParamAlgEquiv K).toRingEquiv
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : (SpatialTripleNode K ⧸ Ideal.span {param K}) →ₛₗ[e.toRingHom] TrivSqZeroExt K (K × K) :=
    { e.toAddEquiv with map_smul' := fun r x ↦ map_mul e r x }
  rw [LinearMap.length_eq_of_bijective f e.bijective, TrivSqZeroExt.length_prod_self_eq_three]

/-- The maximal-ideal socle of `SpatialTripleNode K ⧸ (param K)` has length `2`. -/
theorem length_socle_quotParam_eq_two : Module.length (SpatialTripleNode K ⧸ Ideal.span {param K})
    ((maximalIdeal (SpatialTripleNode K ⧸ Ideal.span {param K})).socle
      (SpatialTripleNode K ⧸ Ideal.span {param K})) = 2 := by
  rw [(quotParamAlgEquiv K).toRingEquiv.length_socle_maximalIdeal_eq,
    TrivSqZeroExt.length_socle_maximalIdeal_prod_self]

/-- The Artinian quotient `SpatialTripleNode K ⧸ (param K)` is not Gorenstein Artinian. -/
theorem not_isGorensteinArtin_quotParam :
    ¬ IsLocalRing.IsGorensteinArtin (SpatialTripleNode K ⧸ Ideal.span {param K}) :=
  (quotParamAlgEquiv K).toRingEquiv.isGorensteinArtin_iff.not.mpr
    (TrivSqZeroExt.not_isGorensteinArtin_prod_self K)

/-- The Artinian quotient `SpatialTripleNode K ⧸ (param K)` is not Iwanaga–Gorenstein. -/
theorem not_isIwanagaGorenstein_quotParam :
    ¬ TauCeti.IsIwanagaGorenstein (SpatialTripleNode K ⧸ Ideal.span {param K}) :=
  (TauCeti.isIwanagaGorenstein_iff_injective_self.trans
    isGorensteinArtin_iff_injective.symm).not.mpr (not_isGorensteinArtin_quotParam K)

/-- **Negative `[Nontrivial]` witness**: `SpatialTripleNode K` is *not* Iwanaga–Gorenstein. -/
theorem not_isIwanagaGorenstein : ¬ TauCeti.IsIwanagaGorenstein (SpatialTripleNode K) :=
  (TauCeti.isIwanagaGorenstein_iff_quotient_span_singleton (param_mem_maximalIdeal K)
    (isSMulRegular_param K)).not.mpr (not_isIwanagaGorenstein_quotParam K)
end SpatialTripleNode
end SpatialTripleNode
end PlaneCurveAndSpatialTripleNode
end PaperLib
