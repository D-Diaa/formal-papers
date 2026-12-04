/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Isogeny
public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.PosDef.Northcott
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Height.NumberField

/-!
# Mordell–Weil Néron–Tate Regulator and Arakelov Height Bridge

This module bridges the Mordell–Weil Néron–Tate pairing and regulator theory of elliptic curves
(`TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic` and `Isogeny`) with
axiomatic arithmetic Chow rings (`AlgebraicGeometry.Arakelov.IsArithmeticChowRing`).

## Main declarations

- **Positive definiteness and Cauchy–Schwarz**:
  `NumberTheory.MordellWeilMontgomeryInterop.neronTatePairing_positiveDefinite_modTorsion`,
  `neronTatePairingModTorsion_self_pos`, `neronTatePairingModTorsion_self_pos_iff`,
  `neronTatePairing_cauchySchwarz`, `neronTatePairingModTorsion_cauchySchwarz` (proved without
  Northcott finiteness via `Rat.denseRange_cast`),
  `neronTateGramMatrix_dotProduct_mulVec_pos`, `neronTateGramMatrix_int_dotProduct_mulVec_pos`,
  and `neronTateGramMatrix_det_pos`.
- **Sublattice regulators and index-squared scaling**:
  `sublatticeGramMatrix`, `sublatticeRegulator`, `finrank_sublattice_eq_of_index_ne_zero`,
  `regulator_sublatticeIndex_sq_formula`, `sublatticeRegulator_smul_top`,
  `regulator_le_sublatticeRegulator`, and `sublatticeRegulator_isogeny_range`.
- **Arakelov constant-metric shifts and Mordell–Weil bridge**:
  `arakelovHeightPairing`, `arakelov_constMetric_heightShift_linear`,
  `arakelov_constMetric_bilinear_shift`, and
  `arakelov_neronTate_shift_invariant_of_chern_zero`.
- **Non-vacuity and negative sharpness witnesses**:
  `exists_arakelov_neronTate_projectiveDimTwo_witness` and
  `exists_not_positiveDefinite_without_modTorsion`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace NumberTheory.MordellWeilMontgomeryInterop

public section

open Height Matrix Module WeierstrassCurve.Affine
open AlgebraicGeometry.Arakelov
open scoped Pointwise

/-! ### Part 1: Positive Definiteness, Cauchy–Schwarz, and Gram Matrices -/

section PositiveDefiniteness

variable {F : Type*} [Field F] [AdmissibleAbsValues F] [DecidableEq F]

/-- **Positive definiteness of the descended Néron–Tate pairing**: under ellipticity and
Northcott finiteness for the canonical height, `neronTatePairingModTorsion W` is symmetric,
non-negative on the diagonal, and vanishes on `(x, x)` if and only if `x = 0`. -/
theorem neronTatePairing_positiveDefinite_modTorsion (W : WeierstrassCurve.Affine F)
    [W.toAffine.IsElliptic] [Northcott (Point.canonicalHeight (W := W))] :
    (∀ x y : PointModTorsion W,
      neronTatePairingModTorsion W x y = neronTatePairingModTorsion W y x) ∧
    (∀ x : PointModTorsion W, 0 ≤ neronTatePairingModTorsion W x x) ∧
    (∀ x : PointModTorsion W, neronTatePairingModTorsion W x x = 0 ↔ x = 0) :=
  ⟨neronTatePairingModTorsion_comm, neronTatePairingModTorsion_self_nonneg,
    neronTatePairingModTorsion_self_eq_zero_iff⟩

variable {W : WeierstrassCurve.Affine F}

/-- The diagonal Néron–Tate pairing is strictly positive on every nonzero class modulo torsion
under Northcott finiteness. -/
theorem neronTatePairingModTorsion_self_pos [W.toAffine.IsElliptic]
    [Northcott (Point.canonicalHeight (W := W))] {x : PointModTorsion W} (hx : x ≠ 0) :
    0 < neronTatePairingModTorsion W x x :=
  lt_of_le_of_ne (neronTatePairingModTorsion_self_nonneg x)
    (Ne.symm ((neronTatePairingModTorsion_self_eq_zero_iff x).not.mpr hx))

/-- Strict positivity of `neronTatePairingModTorsion W x x` characterizes `x ≠ 0` under Northcott
finiteness. -/
@[scoped simp]
theorem neronTatePairingModTorsion_self_pos_iff [W.toAffine.IsElliptic]
    [Northcott (Point.canonicalHeight (W := W))] (x : PointModTorsion W) :
    0 < neronTatePairingModTorsion W x x ↔ x ≠ 0 :=
  ⟨fun h hx ↦ by simp [hx] at h, fun hx ↦ neronTatePairingModTorsion_self_pos hx⟩

/-- **Cauchy–Schwarz inequality for the Néron–Tate pairing on points**: proved directly from
bilinearity, diagonal non-negativity on integer combinations `a • P + b • Q`, and density of `ℚ`
in `ℝ`, without assuming Northcott finiteness. -/
theorem neronTatePairing_cauchySchwarz [W.toAffine.IsElliptic] (P Q : W.Point) :
    (neronTatePairing W P Q) ^ 2 ≤ neronTatePairing W P P * neronTatePairing W Q Q := by
  let A : ℝ := neronTatePairing W P P
  let B : ℝ := neronTatePairing W P Q
  let C : ℝ := neronTatePairing W Q Q
  have hA : 0 ≤ A := by
    simpa [A, neronTatePairing_self] using P.canonicalHeight_nonneg
  have hint (a b : ℤ) :
      0 ≤ (a : ℝ) ^ 2 * A + 2 * (a : ℝ) * (b : ℝ) * B + (b : ℝ) ^ 2 * C := by
    have h0 : 0 ≤ neronTatePairing W (a • P + b • Q) (a • P + b • Q) := by
      rw [neronTatePairing_self]
      exact (a • P + b • Q).canonicalHeight_nonneg
    have hexp : neronTatePairing W (a • P + b • Q) (a • P + b • Q) =
        (a : ℝ) ^ 2 * A + 2 * (a : ℝ) * (b : ℝ) * B + (b : ℝ) ^ 2 * C := by
      simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
      rw [neronTatePairing_comm Q P]
      change (a : ℝ) * ((a : ℝ) * A + (b : ℝ) * B) + (b : ℝ) * ((a : ℝ) * B + (b : ℝ) * C) = _
      ring
    linarith
  have hrat (q : ℚ) : 0 ≤ (q : ℝ) ^ 2 * A + 2 * (q : ℝ) * B + C := by
    have hb_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    have hq := hint q.num q.den
    have hdiv : (0 : ℝ) ≤ ((q.num : ℝ) ^ 2 * A + 2 * (q.num : ℝ) * (q.den : ℝ) * B +
        ((q.den : ℤ) : ℝ) ^ 2 * C) / (q.den : ℝ) ^ 2 :=
      div_nonneg (by simpa using hq) (sq_nonneg _)
    have hcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      simpa using congrArg ((↑) : ℚ → ℝ) (Rat.num_div_den q).symm
    rw [hcast]
    have hEq : ((q.num : ℝ) / (q.den : ℝ)) ^ 2 * A + 2 * ((q.num : ℝ) / (q.den : ℝ)) * B + C =
        ((q.num : ℝ) ^ 2 * A + 2 * (q.num : ℝ) * (q.den : ℝ) * B +
          ((q.den : ℤ) : ℝ) ^ 2 * C) / (q.den : ℝ) ^ 2 := by
      field_simp [hb_ne]
      push_cast
      ring
    rw [hEq]
    exact hdiv
  have hreal (t : ℝ) : 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ 2 * A + 2 * t * B + C) := by
      fun_prop
    exact Rat.denseRange_cast.induction_on t (isClosed_le continuous_const hcont) hrat
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hlin (t : ℝ) : 0 ≤ 2 * t * B + C := by
      simpa [← hA0] using hreal t
    have hB0 : B = 0 := by
      by_contra hB
      have hneg := hlin (-(C + 1) / (2 * B))
      have hmul : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [hB]
        ring
      linarith
    change B ^ 2 ≤ A * C
    rw [hB0, ← hA0]
    norm_num
  · have hmin := hreal (-B / A)
    have hEq : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']
      ring
    rw [hEq, le_div_iff₀ hApos, zero_mul] at hmin
    linarith

/-- **Cauchy–Schwarz inequality on points modulo torsion**, holding without Northcott
finiteness. -/
theorem neronTatePairingModTorsion_cauchySchwarz [W.toAffine.IsElliptic]
    (x y : PointModTorsion W) :
    (neronTatePairingModTorsion W x y) ^ 2 ≤
      neronTatePairingModTorsion W x x * neronTatePairingModTorsion W y y := by
  induction x using Submodule.Quotient.induction_on with
  | _ P =>
    induction y using Submodule.Quotient.induction_on with
    | _ Q =>
      simpa using neronTatePairing_cauchySchwarz P Q

/-- Strict positivity of the Néron–Tate Gram quadratic form on nonzero real coordinate vectors
under Northcott finiteness. -/
theorem neronTateGramMatrix_dotProduct_mulVec_pos [W.toAffine.IsElliptic]
    [Northcott (Point.canonicalHeight (W := W))] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ (PointModTorsion W)) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (neronTateGramMatrix W b) *ᵥ x := by
  simpa using (posDef_neronTateGramMatrix W b).dotProduct_mulVec_pos hx

/-- Strict positivity of the Néron–Tate Gram quadratic form on nonzero integer coordinate vectors
under Northcott finiteness. -/
theorem neronTateGramMatrix_int_dotProduct_mulVec_pos [W.toAffine.IsElliptic]
    [Northcott (Point.canonicalHeight (W := W))] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ (PointModTorsion W)) {z : ι → ℤ} (hz : z ≠ 0) :
    0 < (fun i ↦ (z i : ℝ)) ⬝ᵥ (neronTateGramMatrix W b) *ᵥ (fun i ↦ (z i : ℝ)) := by
  rw [neronTateGramMatrix_dotProduct_mulVec]
  apply neronTatePairingModTorsion_self_pos
  intro h0
  apply hz
  ext i
  have hrep := congrArg (fun u ↦ b.equivFun u i) h0
  rw [map_zero, b.equivFun.apply_symm_apply] at hrep
  exact hrep

/-- Strict positivity of the Néron–Tate Gram matrix determinant under Northcott finiteness. -/
theorem neronTateGramMatrix_det_pos [W.toAffine.IsElliptic]
    [Northcott (Point.canonicalHeight (W := W))] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ (PointModTorsion W)) :
    0 < (neronTateGramMatrix W b).det :=
  (posDef_neronTateGramMatrix W b).det_pos

end PositiveDefiniteness

/-! ### Part 2: Sublattice Gram Matrices, Regulators, and Index-Squared Scaling -/

section SublatticeRegulator

variable {F : Type*} [Field F] [AdmissibleAbsValues F] [DecidableEq F]

omit [AdmissibleAbsValues F] in
private theorem pointModTorsion_isTorsionFree (W : WeierstrassCurve.Affine F) :
    Module.IsTorsionFree ℤ (PointModTorsion W) := by
  infer_instance

omit [AdmissibleAbsValues F] in
private theorem submodule_finite_of_finite {W : WeierstrassCurve.Affine F}
    [Module.Finite ℤ (PointModTorsion W)] (Λ' : Submodule ℤ (PointModTorsion W)) :
    Module.Finite ℤ Λ' :=
  IsNoetherian.finite ℤ Λ'

omit [AdmissibleAbsValues F] in
private theorem submodule_free_of_finite {W : WeierstrassCurve.Affine F}
    [Module.Finite ℤ (PointModTorsion W)] (Λ' : Submodule ℤ (PointModTorsion W)) :
    Module.Free ℤ Λ' := by
  have := submodule_finite_of_finite Λ'
  have := pointModTorsion_isTorsionFree W
  infer_instance

variable (W : WeierstrassCurve.Affine F)

/-- **The Gram matrix of the Néron–Tate pairing on a sublattice basis**: given a submodule
`Λ' : Submodule ℤ (PointModTorsion W)` and a basis `b'` of `Λ'`, this is the Gram matrix of the
restricted pairing `(neronTatePairingModTorsion W).compl₁₂ Λ'.subtype Λ'.subtype`. -/
noncomputable def sublatticeGramMatrix [W.toAffine.IsElliptic]
    (Λ' : Submodule ℤ (PointModTorsion W)) {ι' : Type*} (b' : Module.Basis ι' ℤ Λ') :
    Matrix ι' ι' ℝ :=
  LinearMap.toMatrix₂Aux ℤ (b' : ι' → Λ') (b' : ι' → Λ')
    ((neronTatePairingModTorsion W).compl₁₂ Λ'.subtype Λ'.subtype)

/-- Definitional unfolding of `sublatticeGramMatrix`. -/
theorem sublatticeGramMatrix_def [W.toAffine.IsElliptic]
    (Λ' : Submodule ℤ (PointModTorsion W)) {ι' : Type*} (b' : Module.Basis ι' ℤ Λ') :
    sublatticeGramMatrix W Λ' b' = LinearMap.toMatrix₂Aux ℤ (b' : ι' → Λ') (b' : ι' → Λ')
      ((neronTatePairingModTorsion W).compl₁₂ Λ'.subtype Λ'.subtype) := by
  rfl

/-- Each entry of `sublatticeGramMatrix W Λ' b'` is the descended Néron–Tate pairing of the
corresponding sublattice basis elements. -/
@[simp]
theorem sublatticeGramMatrix_apply [W.toAffine.IsElliptic]
    (Λ' : Submodule ℤ (PointModTorsion W)) {ι' : Type*} (b' : Module.Basis ι' ℤ Λ')
    (i j : ι') :
    sublatticeGramMatrix W Λ' b' i j =
      neronTatePairingModTorsion W (b' i : PointModTorsion W) (b' j : PointModTorsion W) := by
  simp [sublatticeGramMatrix_def]

/-- Evaluating the sublattice Gram matrix at integer coordinate vectors recovers the descended
Néron–Tate pairing on the corresponding elements of `Λ'`. -/
theorem sublatticeGramMatrix_dotProduct_mulVec [W.toAffine.IsElliptic]
    (Λ' : Submodule ℤ (PointModTorsion W)) {ι' : Type*} [Fintype ι']
    (b' : Module.Basis ι' ℤ Λ') (z w : ι' → ℤ) :
    (fun i ↦ (z i : ℝ)) ⬝ᵥ sublatticeGramMatrix W Λ' b' *ᵥ (fun i ↦ (w i : ℝ)) =
      neronTatePairingModTorsion W (b'.equivFun.symm z : PointModTorsion W)
        (b'.equivFun.symm w : PointModTorsion W) := by
  classical
  change _ = (neronTatePairingModTorsion W).compl₁₂ Λ'.subtype Λ'.subtype
    (b'.equivFun.symm z) (b'.equivFun.symm w)
  rw [← LinearMap.sum_repr_mul_repr_mul b' b']
  simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finsupp.single_apply, mul_comm, mul_left_comm]

/-- Reindexing a basis of `Λ'` permutes `sublatticeGramMatrix`. -/
@[simp]
theorem sublatticeGramMatrix_reindex [W.toAffine.IsElliptic]
    (Λ' : Submodule ℤ (PointModTorsion W)) {ι₁ ι₂ : Type*}
    (b' : Module.Basis ι₁ ℤ Λ') (σ : ι₁ ≃ ι₂) :
    sublatticeGramMatrix W Λ' (b'.reindex σ) =
      (sublatticeGramMatrix W Λ' b').submatrix σ.symm σ.symm := by
  ext i j
  simp

/-- The Gram matrix of a sublattice is symmetric. -/
theorem isSymm_sublatticeGramMatrix [W.toAffine.IsElliptic]
    (Λ' : Submodule ℤ (PointModTorsion W)) {ι' : Type*} (b' : Module.Basis ι' ℤ Λ') :
    (sublatticeGramMatrix W Λ' b').IsSymm := by
  ext i j
  simpa using neronTatePairingModTorsion_comm (b' j : PointModTorsion W) (b' i : PointModTorsion W)

/-- Under Northcott finiteness, the Gram matrix of any finite basis of a sublattice `Λ'` is
positive definite. -/
theorem posDef_sublatticeGramMatrix [W.toAffine.IsElliptic]
    [Northcott (Point.canonicalHeight (W := W))]
    (Λ' : Submodule ℤ (PointModTorsion W)) {ι' : Type*} [Finite ι']
    (b' : Module.Basis ι' ℤ Λ') :
    (sublatticeGramMatrix W Λ' b').PosDef := by
  let := Fintype.ofFinite ι'
  apply (isSymm_sublatticeGramMatrix W Λ' b').posDef_of_northcott
  refine ⟨fun C ↦ ?_⟩
  simp_rw [sublatticeGramMatrix_dotProduct_mulVec]
  have hinj : Function.Injective (fun z : ι' → ℤ ↦ (b'.equivFun.symm z : PointModTorsion W)) :=
    Subtype.val_injective.comp b'.equivFun.symm.injective
  exact (Northcott.finite_le (h := fun x : PointModTorsion W ↦
    neronTatePairingModTorsion W x x) C).preimage hinj.injOn

/-- The absolute determinant of `sublatticeGramMatrix W Λ' b'` is independent of the choice of
`ℤ`-basis `b'` of `Λ'`. -/
theorem abs_det_sublatticeGramMatrix_basis_change [W.toAffine.IsElliptic]
    (Λ' : Submodule ℤ (PointModTorsion W)) {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ ℤ Λ') (b₂ : Module.Basis ι₂ ℤ Λ') :
    |(sublatticeGramMatrix W Λ' b₁).det| = |(sublatticeGramMatrix W Λ' b₂).det| := by
  simp only [sublatticeGramMatrix_def]
  exact congrArg abs (LinearMap.det_toMatrix₂Aux_eq_det_toMatrix₂Aux
    ((neronTatePairingModTorsion W).compl₁₂ Λ'.subtype Λ'.subtype) b₂ b₁)

/-- **The regulator of a sublattice `Λ' ≤ PointModTorsion W`**: the absolute value of the
determinant of the Néron–Tate Gram matrix on a `ℤ`-basis of `Λ'`. -/
noncomputable def sublatticeRegulator [W.toAffine.IsElliptic]
    [Module.Finite ℤ (PointModTorsion W)]
    (Λ' : Submodule ℤ (PointModTorsion W)) : ℝ :=
  have := submodule_finite_of_finite Λ'
  have := submodule_free_of_finite Λ'
  |(sublatticeGramMatrix W Λ' (Module.finBasis ℤ Λ')).det|

/-- Definitional characterization of `sublatticeRegulator` in terms of `Module.finBasis ℤ Λ'`. -/
theorem sublatticeRegulator_def [W.toAffine.IsElliptic]
    [Module.Finite ℤ (PointModTorsion W)]
    (Λ' : Submodule ℤ (PointModTorsion W))
    [Module.Finite ℤ Λ'] [Module.Free ℤ Λ'] :
    sublatticeRegulator W Λ' = |(sublatticeGramMatrix W Λ' (Module.finBasis ℤ Λ')).det| := by
  unfold sublatticeRegulator
  exact abs_det_sublatticeGramMatrix_basis_change W Λ' _ _

/-- `sublatticeRegulator W Λ'` is computed by any finite `ℤ`-basis `b'` of `Λ'`. -/
theorem sublatticeRegulator_eq_abs_det [W.toAffine.IsElliptic]
    [Module.Finite ℤ (PointModTorsion W)]
    (Λ' : Submodule ℤ (PointModTorsion W)) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (b' : Module.Basis ι' ℤ Λ') :
    sublatticeRegulator W Λ' = |(sublatticeGramMatrix W Λ' b').det| := by
  have := submodule_finite_of_finite Λ'
  have := submodule_free_of_finite Λ'
  rw [sublatticeRegulator_def]
  exact abs_det_sublatticeGramMatrix_basis_change W Λ' _ b'

/-- The sublattice regulator of the full module `⊤` equals `regulator W`. -/
@[simp]
theorem sublatticeRegulator_top [W.toAffine.IsElliptic]
    [Module.Finite ℤ (PointModTorsion W)] :
    sublatticeRegulator W ⊤ = regulator W := by
  let b := Module.finBasis ℤ (PointModTorsion W)
  let btop : Module.Basis (Fin (Module.finrank ℤ (PointModTorsion W))) ℤ
      (⊤ : Submodule ℤ (PointModTorsion W)) :=
    b.map (Submodule.topEquiv.symm)
  rw [sublatticeRegulator_eq_abs_det W ⊤ btop, regulator_eq_abs_det_neronTateGramMatrix W b]
  congr 2
  ext i j
  simp [btop]

/-- The sublattice regulator is non-negative. -/
theorem sublatticeRegulator_nonneg [W.toAffine.IsElliptic]
    [Module.Finite ℤ (PointModTorsion W)]
    (Λ' : Submodule ℤ (PointModTorsion W)) :
    0 ≤ sublatticeRegulator W Λ' := by
  have := submodule_finite_of_finite Λ'
  have := submodule_free_of_finite Λ'
  rw [sublatticeRegulator_def]
  exact abs_nonneg _

/-- Under Northcott finiteness, the sublattice regulator is strictly positive. -/
theorem sublatticeRegulator_pos [W.toAffine.IsElliptic]
    [Module.Finite ℤ (PointModTorsion W)]
    [Northcott (Point.canonicalHeight (W := W))]
    (Λ' : Submodule ℤ (PointModTorsion W)) :
    0 < sublatticeRegulator W Λ' := by
  have := submodule_finite_of_finite Λ'
  have := submodule_free_of_finite Λ'
  rw [sublatticeRegulator_def]
  exact (posDef_sublatticeGramMatrix W Λ' (Module.finBasis ℤ Λ')).det_pos.trans_le
    (le_abs_self _)

omit [AdmissibleAbsValues F] in
/-- A finite-index sublattice `Λ' ≤ PointModTorsion W` has the same `ℤ`-rank as
`PointModTorsion W`. -/
theorem finrank_sublattice_eq_of_index_ne_zero
    [Module.Finite ℤ (PointModTorsion W)]
    {Λ' : Submodule ℤ (PointModTorsion W)} (hidx : Λ'.toAddSubgroup.index ≠ 0) :
    Module.finrank ℤ Λ' = Module.finrank ℤ (PointModTorsion W) := by
  have hle : Module.finrank ℤ Λ' ≤ Module.finrank ℤ (PointModTorsion W) :=
    Submodule.finrank_le Λ'
  let N : ℕ := Λ'.toAddSubgroup.index
  have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hidx
  let g : PointModTorsion W →ₗ[ℤ] Λ' :=
    ((N : ℤ) • (LinearMap.id : PointModTorsion W →ₗ[ℤ] PointModTorsion W)).codRestrict Λ'
      fun x ↦ by
        simpa [N, zsmul_eq_smul] using Λ'.toAddSubgroup.nsmul_index_mem x
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hval : (N : ℤ) • x = 0 := by
      simpa [g] using congrArg Subtype.val hx
    exact (smul_eq_zero.mp hval).resolve_left hN
  have := submodule_finite_of_finite Λ'
  have hge : Module.finrank ℤ (PointModTorsion W) ≤ Module.finrank ℤ Λ' :=
    LinearMap.finrank_le_finrank_of_injective hginj
  exact le_antisymm hle hge

/-- **Basis-level index-squared regulator formula**: for any finite-index sublattice `Λ'` and
any finite `ℤ`-basis `b'` of `Λ'`, `|(sublatticeGramMatrix W Λ' b').det|` equals
`[PointModTorsion W : Λ']² · regulator W`. -/
theorem abs_det_sublatticeGramMatrix_eq_index_sq_mul_regulator [W.toAffine.IsElliptic]
    [Module.Finite ℤ (PointModTorsion W)]
    {Λ' : Submodule ℤ (PointModTorsion W)} (hidx : Λ'.toAddSubgroup.index ≠ 0)
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (b' : Module.Basis ι' ℤ Λ') :
    |(sublatticeGramMatrix W Λ' b').det| =
      (Λ'.toAddSubgroup.index : ℝ) ^ 2 * regulator W := by
  have hfinrank := finrank_sublattice_eq_of_index_ne_zero W hidx
  have := submodule_finite_of_finite Λ'
  have := submodule_free_of_finite Λ'
  have hcard : Fintype.card ι' = Module.finrank ℤ (PointModTorsion W) := by
    rw [← Module.finrank_eq_card_basis b', hfinrank]
  let b : Module.Basis ι' ℤ (PointModTorsion W) :=
    (Module.finBasis ℤ (PointModTorsion W)).reindex (Fintype.equivFinOfCardEq hcard).symm
  have hgram : sublatticeGramMatrix W Λ' b' =
      ((LinearMap.toMatrix b' b Λ'.subtype).map (algebraMap ℤ ℝ))ᵀ *
        neronTateGramMatrix W b *
        (LinearMap.toMatrix b' b Λ'.subtype).map (algebraMap ℤ ℝ) := by
    rw [sublatticeGramMatrix_def, neronTateGramMatrix_eq_toMatrix₂Aux]
    exact LinearMap.toMatrix₂Aux_compl₁₂ (neronTatePairingModTorsion W)
      b b b' b' Λ'.subtype Λ'.subtype
  have hcast :
      ((LinearMap.toMatrix b' b Λ'.subtype).map (algebraMap ℤ ℝ)).det =
        ((LinearMap.toMatrix b' b Λ'.subtype).det : ℝ) := by
    rw [algebraMap_int_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast]
  have hdet := congrArg Matrix.det hgram
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hcast] at hdet
  have hrange : (LinearMap.range Λ'.subtype).toAddSubgroup = Λ'.toAddSubgroup := by
    ext x
    simp
  have hidx_eq : Λ'.toAddSubgroup.index =
      (LinearMap.toMatrix b' b Λ'.subtype).det.natAbs := by
    rw [← hrange]
    exact LinearMap.index_range_eq_natAbs_det_toMatrix b' b Λ'.subtype
  rw [hdet, regulator_eq_abs_det_neronTateGramMatrix W b, hidx_eq, Nat.cast_natAbs,
    Int.cast_abs, abs_mul, abs_mul, sq]
  ring

/-- **Index-squared formula for sublattice regulators**: when `Λ' ≤ PointModTorsion W` has
finite index, `sublatticeRegulator W Λ' = [PointModTorsion W : Λ']² · regulator W`. -/
theorem regulator_sublatticeIndex_sq_formula [W.toAffine.IsElliptic]
    [Module.Finite ℤ (PointModTorsion W)]
    {Λ' : Submodule ℤ (PointModTorsion W)} (hidx : Λ'.toAddSubgroup.index ≠ 0) :
    sublatticeRegulator W Λ' = (Λ'.toAddSubgroup.index : ℝ) ^ 2 * regulator W := by
  have := submodule_finite_of_finite Λ'
  have := submodule_free_of_finite Λ'
  rw [sublatticeRegulator_def]
  exact abs_det_sublatticeGramMatrix_eq_index_sq_mul_regulator W hidx (Module.finBasis ℤ Λ')

omit [AdmissibleAbsValues F] in
/-- Index of the scalar-multiplied lattice `(m : ℤ) • ⊤` in `PointModTorsion W`: for `m : ℕ`,
`((m : ℤ) • (⊤ : Submodule ℤ (PointModTorsion W))).toAddSubgroup.index = m ^ r`. -/
theorem index_smul_top
    [Module.Finite ℤ (PointModTorsion W)] (m : ℕ) :
    ((m : ℤ) • (⊤ : Submodule ℤ (PointModTorsion W))).toAddSubgroup.index =
      m ^ Module.finrank ℤ (PointModTorsion W) := by
  let b := Module.finBasis ℤ (PointModTorsion W)
  have hrange : LinearMap.range ((m : ℤ) • (LinearMap.id :
      PointModTorsion W →ₗ[ℤ] PointModTorsion W)) = (m : ℤ) • ⊤ := by
    ext x
    simp [Submodule.mem_smul_pointwise_iff_exists]
  have hidx := LinearMap.index_range_eq_natAbs_det_toMatrix b b
    ((m : ℤ) • (LinearMap.id : PointModTorsion W →ₗ[ℤ] PointModTorsion W))
  rw [hrange] at hidx
  rw [hidx, map_smul, LinearMap.toMatrix_id, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin, Int.natAbs_pow, Int.natAbs_natCast]

/-- **Sublattice regulator under scalar multiplication**: for `m ≠ 0`, scaling all points by `m`
multiplies the regulator by `m ^ (2 * rank)`. -/
theorem sublatticeRegulator_smul_top [W.toAffine.IsElliptic]
    [Module.Finite ℤ (PointModTorsion W)] {m : ℕ} (hm : m ≠ 0) :
    sublatticeRegulator W ((m : ℤ) • (⊤ : Submodule ℤ (PointModTorsion W))) =
      (m : ℝ) ^ (2 * Module.finrank ℤ (PointModTorsion W)) * regulator W := by
  have hidx_eq := index_smul_top W m
  have hidx_ne : ((m : ℤ) • (⊤ : Submodule ℤ (PointModTorsion W))).toAddSubgroup.index ≠ 0 := by
    rw [hidx_eq]
    exact pow_ne_zero _ hm
  rw [regulator_sublatticeIndex_sq_formula W hidx_ne, hidx_eq]
  push_cast
  rw [← pow_mul, mul_comm (Module.finrank ℤ (PointModTorsion W)) 2]

/-- A finite-index sublattice has regulator at least as large as `regulator W`. -/
theorem regulator_le_sublatticeRegulator [W.toAffine.IsElliptic]
    [Module.Finite ℤ (PointModTorsion W)]
    {Λ' : Submodule ℤ (PointModTorsion W)} (hidx : Λ'.toAddSubgroup.index ≠ 0) :
    regulator W ≤ sublatticeRegulator W Λ' := by
  rw [regulator_sublatticeIndex_sq_formula W hidx]
  have hone : (1 : ℝ) ≤ (Λ'.toAddSubgroup.index : ℝ) ^ 2 := by
    have hi : (1 : ℝ) ≤ Λ'.toAddSubgroup.index := by
      exact_mod_cast Nat.pos_of_ne_zero hidx
    nlinarith
  exact le_mul_of_one_le_left (regulator_nonneg W) hone

/-- **Sublattice regulator of an isogeny image**: for a nonzero morphism `f : Hom W₁ W₂`, the
sublattice regulator of `LinearMap.range f.pointModTorsionMap` in `PointModTorsion W₂` equals
`regulator W₁ · (deg f) ^ rank`. -/
theorem sublatticeRegulator_isogeny_range
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    [Module.Finite ℤ (PointModTorsion W₁)] [Module.Finite ℤ (PointModTorsion W₂)]
    {f : TauCeti.Isogeny.Hom W₁ W₂} (hf : f ≠ 0) :
    sublatticeRegulator W₂ (LinearMap.range f.pointModTorsionMap) =
      regulator W₁ * (f.degree : ℝ) ^ Module.finrank ℤ (PointModTorsion W₁) := by
  have hidx := TauCeti.Isogeny.Hom.index_range_pointModTorsionMap_ne_zero hf
  rw [regulator_sublatticeIndex_sq_formula W₂ hidx]
  exact (TauCeti.Isogeny.Hom.regulator_mul_degree_pow_eq_index_sq_mul_regulator hf).symm

end SublatticeRegulator

/-! ### Part 3: Arakelov Constant-Metric Shifts and Mordell–Weil Bridge -/

section ArakelovBridge

variable {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]

/-- **Arakelov height intersection pairing** $\widehat{\deg}(Z \cdot L^{n-1})$ of an arithmetic
class `Z` against an arithmetic line bundle class `L` in arithmetic dimension `n`. -/
def arakelovHeightPairing (arithDeg : R →ₗ[ℝ] ℝ) (n : ℕ) (Z L : R) : ℝ :=
  arithDeg (Z * L ^ (n - 1))

/-- Definitional unfolding of `arakelovHeightPairing`. -/
theorem arakelovHeightPairing_def (arithDeg : R →ₗ[ℝ] ℝ) (n : ℕ) (Z L : R) :
    arakelovHeightPairing arithDeg n Z L = arithDeg (Z * L ^ (n - 1)) := by
  rfl

/-- In arithmetic dimension `n = 2` (arithmetic surfaces), `arakelovHeightPairing` simplifies to
the arithmetic intersection number `arithDeg (Z * L)`. -/
@[simp]
theorem arakelovHeightPairing_dimTwo (arithDeg : R →ₗ[ℝ] ℝ) (Z L : R) :
    arakelovHeightPairing arithDeg 2 Z L = arithDeg (Z * L) := by
  simp [arakelovHeightPairing_def]

/-- Left additivity of `arakelovHeightPairing` in the cycle argument `Z`. -/
theorem arakelovHeightPairing_add_left (arithDeg : R →ₗ[ℝ] ℝ) (n : ℕ) (Z₁ Z₂ L : R) :
    arakelovHeightPairing arithDeg n (Z₁ + Z₂) L =
      arakelovHeightPairing arithDeg n Z₁ L + arakelovHeightPairing arithDeg n Z₂ L := by
  simp [arakelovHeightPairing_def, add_mul]

/-- Left `ℝ`-linearity of `arakelovHeightPairing` in the cycle argument `Z`. -/
theorem arakelovHeightPairing_smul_left (arithDeg : R →ₗ[ℝ] ℝ) (n : ℕ) (a : ℝ) (Z L : R) :
    arakelovHeightPairing arithDeg n (a • Z) L = a * arakelovHeightPairing arithDeg n Z L := by
  simp [arakelovHeightPairing_def]

section ConstantMetricLinearity

variable {dim : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
  {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}

/-- **Explicit affine-linear shift formula** for `arakelovHeightPairing` under adding a
constant-metric class `constMetric pureArchClosed c` to `L` in dimension `n ≥ 2`. -/
theorem arakelov_constMetric_heightShift_eq {n : ℕ} (hn : 2 ≤ n) (Z L : R) (c : ℝ)
    [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed] :
    arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed c) =
      arakelovHeightPairing arithDeg n Z L +
        ((n - 1 : ℕ) : ℝ) * c * complexInt (chern Z * chern L ^ (n - 2)) :=
  arithDeg_mul_add_constMetric_pow (dim := dim) hn Z L c

/-- **Arithmetic surface (`n = 2`) height shift formula**: shifting `L` by
`constMetric pureArchClosed c` shifts `arakelovHeightPairing arithDeg 2 Z L` by
`c * complexInt (chern Z)`. -/
theorem arakelov_constMetric_heightShift_dimTwo (Z L : R) (c : ℝ)
    [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed] :
    arakelovHeightPairing arithDeg 2 Z (L + constMetric pureArchClosed c) =
      arakelovHeightPairing arithDeg 2 Z L + c * complexInt (chern Z) := by
  simpa using arakelov_constMetric_heightShift_eq (dim := dim) (arithDeg := arithDeg)
    (chern := chern) (complexInt := complexInt) (pureArchClosed := pureArchClosed)
    (n := 2) (by norm_num) Z L c

/-- **Difference additivity of the constant-metric height shift** under `c₁ + c₂`. -/
theorem arakelov_constMetric_heightShift_add {n : ℕ} (hn : 2 ≤ n) (Z L : R) (c₁ c₂ : ℝ)
    [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed] :
    (arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed (c₁ + c₂)) -
        arakelovHeightPairing arithDeg n Z L) =
      (arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed c₁) -
          arakelovHeightPairing arithDeg n Z L) +
        (arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed c₂) -
          arakelovHeightPairing arithDeg n Z L) := by
  simp only [arakelov_constMetric_heightShift_eq (dim := dim) hn]
  ring

/-- **Scaling homogeneity of the constant-metric height shift** under `c ↦ a * c`. -/
theorem arakelov_constMetric_heightShift_smul {n : ℕ} (hn : 2 ≤ n) (Z L : R) (a c : ℝ)
    [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed] :
    (arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed (a * c)) -
        arakelovHeightPairing arithDeg n Z L) =
      a * (arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed c) -
        arakelovHeightPairing arithDeg n Z L) := by
  simp only [arakelov_constMetric_heightShift_eq (dim := dim) hn]
  ring

/-- **Linearity of the Arakelov height pairing under constant-metric shifts** for `n ≥ 2`:
combines the explicit affine-linear shift formula with difference additivity in `c₁ + c₂` and
homogeneity under `a * c`. -/
theorem arakelov_constMetric_heightShift_linear {n : ℕ} (hn : 2 ≤ n) (Z L : R)
    [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed] :
    (∀ c : ℝ, arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed c) =
      arakelovHeightPairing arithDeg n Z L +
        ((n - 1 : ℕ) : ℝ) * c * complexInt (chern Z * chern L ^ (n - 2))) ∧
    (∀ c₁ c₂ : ℝ,
      (arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed (c₁ + c₂)) -
          arakelovHeightPairing arithDeg n Z L) =
        (arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed c₁) -
            arakelovHeightPairing arithDeg n Z L) +
          (arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed c₂) -
            arakelovHeightPairing arithDeg n Z L)) ∧
    (∀ a c : ℝ,
      (arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed (a * c)) -
          arakelovHeightPairing arithDeg n Z L) =
        a * (arakelovHeightPairing arithDeg n Z (L + constMetric pureArchClosed c) -
          arakelovHeightPairing arithDeg n Z L)) :=
  ⟨fun c ↦ arakelov_constMetric_heightShift_eq (dim := dim) hn Z L c,
    fun c₁ c₂ ↦ arakelov_constMetric_heightShift_add (dim := dim) hn Z L c₁ c₂,
    fun a c ↦ arakelov_constMetric_heightShift_smul (dim := dim) hn Z L a c⟩

/-- **Specialized arithmetic surface (`n = 2`) constant-metric linearity package**. -/
theorem arakelov_constMetric_heightShift_linear_dimTwo (Z L : R)
    [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed] :
    (∀ c : ℝ, arakelovHeightPairing arithDeg 2 Z (L + constMetric pureArchClosed c) =
      arakelovHeightPairing arithDeg 2 Z L + c * complexInt (chern Z)) ∧
    (∀ c₁ c₂ : ℝ,
      (arakelovHeightPairing arithDeg 2 Z (L + constMetric pureArchClosed (c₁ + c₂)) -
          arakelovHeightPairing arithDeg 2 Z L) =
        (arakelovHeightPairing arithDeg 2 Z (L + constMetric pureArchClosed c₁) -
            arakelovHeightPairing arithDeg 2 Z L) +
          (arakelovHeightPairing arithDeg 2 Z (L + constMetric pureArchClosed c₂) -
            arakelovHeightPairing arithDeg 2 Z L)) ∧
    (∀ a c : ℝ,
      (arakelovHeightPairing arithDeg 2 Z (L + constMetric pureArchClosed (a * c)) -
          arakelovHeightPairing arithDeg 2 Z L) =
        a * (arakelovHeightPairing arithDeg 2 Z (L + constMetric pureArchClosed c) -
          arakelovHeightPairing arithDeg 2 Z L)) :=
  ⟨fun c ↦ arakelov_constMetric_heightShift_dimTwo (dim := dim) Z L c,
    fun c₁ c₂ ↦ arakelov_constMetric_heightShift_add (dim := dim) (by norm_num) Z L c₁ c₂,
    fun a c ↦ arakelov_constMetric_heightShift_smul (dim := dim) (by norm_num) Z L a c⟩

/-- **Bilinear constant-metric shift formula in arithmetic dimension `2`**: shifting both
arguments `Z` and `L` by constant-metric classes `(0, c₁)` and `(0, c₂)` adds
`c₁ * complexInt (chern L) + c₂ * complexInt (chern Z)` to `arithDeg (Z * L)`. -/
theorem arakelov_constMetric_bilinear_shift (Z L : R) (c₁ c₂ : ℝ)
    [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed] :
    arithDeg ((Z + constMetric pureArchClosed c₁) * (L + constMetric pureArchClosed c₂)) =
      arithDeg (Z * L) + c₁ * complexInt (chern L) + c₂ * complexInt (chern Z) := by
  have hmul : (Z + constMetric pureArchClosed c₁) * (L + constMetric pureArchClosed c₂) =
      Z * L + Z * constMetric pureArchClosed c₂ + constMetric pureArchClosed c₁ * L +
        constMetric pureArchClosed c₁ * constMetric pureArchClosed c₂ := by
    ring
  rw [hmul, constMetric_mul_constMetric (dim := dim) (arithDeg := arithDeg)
      (chern := chern) (complexInt := complexInt), add_zero]
  rw [map_add, map_add]
  have hZ : arithDeg (Z * constMetric pureArchClosed c₂) = c₂ * complexInt (chern Z) := by
    rw [constMetric_def,
      IsArithmeticChowRing.mul_pureArchClosed_apply (dim := dim) (arithDeg := arithDeg)
        (complexInt := complexInt),
      IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := dim) (chern := chern),
      mul_smul_comm, mul_one, map_smul, smul_eq_mul]
  have hL : arithDeg (constMetric pureArchClosed c₁ * L) = c₁ * complexInt (chern L) := by
    rw [constMetric_def,
      IsArithmeticChowRing.pureArchClosed_mul_right_apply (dim := dim) (arithDeg := arithDeg)
        (complexInt := complexInt),
      IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := dim) (chern := chern),
      smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  rw [hZ, hL]
  ring

/-- **Constant-metric shift invariance of the arithmetic pairing on generic-fiber degree-zero
classes**: if `Φ : PointModTorsion W →ₗ[ℤ] R` maps into `ker chern`, then shifting each `Φ x`
by an arbitrary scalar metric `constMetric pureArchClosed (s x)` leaves `arithDeg (_ * _)`
unchanged. -/
theorem arakelov_neronTate_pairing_shift_invariant_of_chern_zero
    {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} [DecidableEq F]
    (Φ : PointModTorsion W →ₗ[ℤ] R) (hChern : ∀ x : PointModTorsion W, chern (Φ x) = 0)
    (s : PointModTorsion W → ℝ) (x y : PointModTorsion W)
    [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed] :
    arithDeg ((Φ x + constMetric pureArchClosed (s x)) *
        (Φ y + constMetric pureArchClosed (s y))) =
      arithDeg (Φ x * Φ y) := by
  rw [arakelov_constMetric_bilinear_shift (dim := dim) (pureArchClosed := pureArchClosed),
    hChern x, hChern y, map_zero, mul_zero, mul_zero, add_zero, add_zero]

/-- **General scale version of Arakelov–Néron–Tate shift invariance**: if `Φ` maps into
`ker chern` and `arithDeg (Φ x * Φ y) = κ * neronTatePairingModTorsion W x y`, then arbitrary
constant-metric shifts `Φ x + constMetric pureArchClosed (s x)` preserve the pairing, the Gram
matrix `κ • neronTateGramMatrix W b`, and scale the regulator by
`|κ| ^ Module.finrank ℤ (PointModTorsion W)`. -/
theorem arakelov_neronTate_shift_invariant_of_chern_zero_scale
    {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    [AdmissibleAbsValues F] [DecidableEq F] [W.toAffine.IsElliptic]
    (Φ : PointModTorsion W →ₗ[ℤ] R) (hChern : ∀ x : PointModTorsion W, chern (Φ x) = 0)
    (κ : ℝ) (hPair : ∀ x y : PointModTorsion W,
      arithDeg (Φ x * Φ y) = κ * neronTatePairingModTorsion W x y)
    (s : PointModTorsion W → ℝ)
    [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed] :
    (∀ x y : PointModTorsion W,
      arithDeg ((Φ x + constMetric pureArchClosed (s x)) *
          (Φ y + constMetric pureArchClosed (s y))) =
        κ * neronTatePairingModTorsion W x y) ∧
    (∀ {ι : Type*} (b : Module.Basis ι ℤ (PointModTorsion W)),
      Matrix.of (fun i j ↦ arithDeg ((Φ (b i) + constMetric pureArchClosed (s (b i))) *
          (Φ (b j) + constMetric pureArchClosed (s (b j))))) =
        κ • neronTateGramMatrix W b) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Module.Finite ℤ (PointModTorsion W)]
        (b : Module.Basis ι ℤ (PointModTorsion W)),
      |(Matrix.of (fun i j ↦ arithDeg ((Φ (b i) + constMetric pureArchClosed (s (b i))) *
          (Φ (b j) + constMetric pureArchClosed (s (b j)))))).det| =
        |κ| ^ Module.finrank ℤ (PointModTorsion W) * regulator W) := by
  have hpair_fn (x y : PointModTorsion W) :
      arithDeg ((Φ x + constMetric pureArchClosed (s x)) *
          (Φ y + constMetric pureArchClosed (s y))) =
        κ * neronTatePairingModTorsion W x y := by
    rw [arakelov_neronTate_pairing_shift_invariant_of_chern_zero (dim := dim) Φ hChern s x y,
      hPair x y]
  refine ⟨hpair_fn, fun {ι} b ↦ ?_, fun {ι} _ _ _ b ↦ ?_⟩
  · ext i j
    simp [hpair_fn]
  · have hgram :
        Matrix.of (fun i j ↦ arithDeg ((Φ (b i) + constMetric pureArchClosed (s (b i))) *
            (Φ (b j) + constMetric pureArchClosed (s (b j))))) =
          κ • neronTateGramMatrix W b := by
      ext i j
      simp [hpair_fn]
    rw [hgram, Matrix.det_smul, abs_mul, abs_pow,
      regulator_eq_abs_det_neronTateGramMatrix W b, Module.finrank_eq_card_basis b]

/-- **Arakelov–Néron–Tate bridge invariance under constant-metric shifts**: when a homomorphism
`Φ : PointModTorsion W →ₗ[ℤ] R` lands in `ker chern` and agrees up to sign (`|κ| = 1`, e.g.
`κ = -1` in Faltings–Hriljac) with `neronTatePairingModTorsion W`, shifting `Φ x` by arbitrary
`constMetric pureArchClosed (s x)` preserves the Arakelov–Néron–Tate pairing, Gram matrix, and
regulator (`= regulator W`). -/
theorem arakelov_neronTate_shift_invariant_of_chern_zero
    {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    [AdmissibleAbsValues F] [DecidableEq F] [W.toAffine.IsElliptic]
    (Φ : PointModTorsion W →ₗ[ℤ] R) (hChern : ∀ x : PointModTorsion W, chern (Φ x) = 0)
    (κ : ℝ) (hκ : |κ| = 1) (hPair : ∀ x y : PointModTorsion W,
      arithDeg (Φ x * Φ y) = κ * neronTatePairingModTorsion W x y)
    (s : PointModTorsion W → ℝ)
    [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed] :
    (∀ x y : PointModTorsion W,
      arithDeg ((Φ x + constMetric pureArchClosed (s x)) *
          (Φ y + constMetric pureArchClosed (s y))) =
        κ * neronTatePairingModTorsion W x y) ∧
    (∀ {ι : Type*} (b : Module.Basis ι ℤ (PointModTorsion W)),
      Matrix.of (fun i j ↦ arithDeg ((Φ (b i) + constMetric pureArchClosed (s (b i))) *
          (Φ (b j) + constMetric pureArchClosed (s (b j))))) =
        κ • neronTateGramMatrix W b) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Module.Finite ℤ (PointModTorsion W)]
        (b : Module.Basis ι ℤ (PointModTorsion W)),
      |(Matrix.of (fun i j ↦ arithDeg ((Φ (b i) + constMetric pureArchClosed (s (b i))) *
          (Φ (b j) + constMetric pureArchClosed (s (b j)))))).det| =
        regulator W) := by
  have hmain := arakelov_neronTate_shift_invariant_of_chern_zero_scale (dim := dim)
    (complexInt := complexInt) (pureArchClosed := pureArchClosed) Φ hChern κ hPair s
  refine ⟨hmain.1, hmain.2.1, fun {ι} _ _ _ b ↦ ?_⟩
  rw [hmain.2.2 b, hκ, one_pow, one_mul]

end ConstantMetricLinearity

end ArakelovBridge

/-! ### Part 4: Non-Vacuity and Negative Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness in `ProjectiveArithChowRing 2`**: exhibits a nonzero constant-metric
shift `constMetric (projectivePureArchClosed 2) c` that genuinely shifts `arakelovHeightPairing`
by `c ≠ 0` on classes with nonzero Chern form, together with a nonzero `chern = 0` class whose
self-intersection pairing is invariant under the same constant-metric shift. -/
theorem exists_arakelov_neronTate_projectiveDimTwo_witness :
    ∃ (Z L D : ProjectiveArithChowRing 2) (c : ℝ),
      IsArithmeticChowRing 2 (projectiveArithDeg 2 0) (projectiveChern 2)
        (truncatedComplexInt 2) (projectivePureArchClosed 2) ∧
      c ≠ 0 ∧
      constMetric (projectivePureArchClosed 2) c ≠ 0 ∧
      arakelovHeightPairing (projectiveArithDeg 2 0) 2 Z
          (L + constMetric (projectivePureArchClosed 2) c) =
        arakelovHeightPairing (projectiveArithDeg 2 0) 2 Z L + c ∧
      arakelovHeightPairing (projectiveArithDeg 2 0) 2 Z
          (L + constMetric (projectivePureArchClosed 2) c) ≠
        arakelovHeightPairing (projectiveArithDeg 2 0) 2 Z L ∧
      D ≠ 0 ∧
      projectiveChern 2 D = 0 ∧
      projectiveArithDeg 2 0 D ≠ 0 ∧
      projectiveArithDeg 2 0 ((D + constMetric (projectivePureArchClosed 2) c) *
        (D + constMetric (projectivePureArchClosed 2) c)) =
        projectiveArithDeg 2 0 (D * D) := by
  let Z : ProjectiveArithChowRing 2 := projectiveHyperplaneClass 2 1
  let L : ProjectiveArithChowRing 2 := projectiveHyperplaneClass 2 1
  let D : ProjectiveArithChowRing 2 := projectivePureArchClosed 2 (truncatedHyperplane 2)
  let c : ℝ := 1
  have hInst := isArithmeticChowRing_projective 2 0
  have hone_ne : (1 : TruncatedFormRing 2) ≠ 0 := by
    intro h1
    have hH0 : truncatedHyperplane 2 ^ 1 = 0 := by
      rw [← mul_one (truncatedHyperplane 2 ^ 1), h1, mul_zero]
    have hc1 := truncatedComplexInt_hyperplane_pow (n := 2) (by norm_num)
    simp only [Nat.add_one_sub_one] at hc1
    rw [hH0, map_zero] at hc1
    norm_num at hc1
  have hcm_ne : constMetric (projectivePureArchClosed 2) c ≠ 0 := fun hcm ↦ hone_ne <| by
    simpa [constMetric_def, c] using congrArg TrivSqZeroExt.snd hcm
  have hshift := arakelov_constMetric_heightShift_dimTwo (dim := 2)
    (arithDeg := projectiveArithDeg 2 0) (chern := projectiveChern 2)
    (complexInt := truncatedComplexInt 2) (pureArchClosed := projectivePureArchClosed 2) Z L c
  have hZchern : truncatedComplexInt 2 (projectiveChern 2 Z) = 1 := by
    rw [projectiveChern_hyperplaneClass]
    simpa using truncatedComplexInt_hyperplane_pow (n := 2) (by norm_num)
  rw [hZchern, mul_one] at hshift
  have hDdeg : projectiveArithDeg 2 0 D = 1 := by
    simp only [D, projectiveArithDeg_apply, projectivePureArchClosed_apply,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero, mul_zero, zero_add]
    simpa using truncatedComplexInt_hyperplane_pow (n := 2) (by norm_num)
  have hDne : D ≠ 0 := fun hD0 ↦ by rw [hD0, map_zero] at hDdeg; norm_num at hDdeg
  have hDchern : projectiveChern 2 D = 0 := by simp [D]
  have hDshift := arakelov_constMetric_bilinear_shift (dim := 2)
    (arithDeg := projectiveArithDeg 2 0) (chern := projectiveChern 2)
    (complexInt := truncatedComplexInt 2) (pureArchClosed := projectivePureArchClosed 2) D D c c
  simp only [hDchern, map_zero, mul_zero, add_zero] at hDshift
  refine ⟨Z, L, D, c, hInst, one_ne_zero, hcm_ne, hshift, ?_, hDne, hDchern, ?_, hDshift⟩
  · rw [hshift]; simp [c]
  · rw [hDdeg]; exact one_ne_zero

/-- The congruent-number elliptic curve `y² = x³ - x` over `ℚ`, used to witness failure of
positive definiteness on `W.Point` before quotienting out torsion. -/
private def congruentNumberCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

private theorem congruentNumberCurve_isElliptic : congruentNumberCurve.toAffine.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : congruentNumberCurve.Δ = 64 := by
    simp [congruentNumberCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  exact hΔ ▸ IsUnit.mk0 64 (by norm_num)

private theorem congruentNumberCurve_nonsingular_zero :
    congruentNumberCurve.toAffine.Nonsingular 0 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  exact ⟨by norm_num [congruentNumberCurve], Or.inl (by norm_num [congruentNumberCurve])⟩

/-- **Negative sharpness witness**: there exists an elliptic curve `W` over `ℚ` satisfying
`W.IsElliptic` and `Northcott (Point.canonicalHeight (W := W))`, together with a nonzero rational
point `P ≠ 0` (`(0, 0)` on `y² = x³ - x`, a `2`-torsion point) whose Néron–Tate self-pairing
vanishes (`neronTatePairing W P P = 0`), whereas its class in `PointModTorsion W` is `0`. Thus
quotienting out the torsion subgroup is strictly necessary for positive definiteness. -/
theorem exists_not_positiveDefinite_without_modTorsion :
    ∃ (_ : AdmissibleAbsValues ℚ) (W : WeierstrassCurve.Affine ℚ) (_ : W.IsElliptic)
      (_ : Northcott (Point.canonicalHeight (W := W))) (P : W.Point),
      P ≠ 0 ∧ neronTatePairing W P P = 0 ∧
        (Submodule.Quotient.mk P : PointModTorsion W) = 0 := by
  let : AdmissibleAbsValues ℚ := inferInstance
  let : congruentNumberCurve.toAffine.IsElliptic := congruentNumberCurve_isElliptic
  let hNorth : Northcott (Point.canonicalHeight (W := congruentNumberCurve.toAffine)) :=
    inferInstance
  let P : congruentNumberCurve.toAffine.Point :=
    Point.some 0 0 congruentNumberCurve_nonsingular_zero
  have hψ : congruentNumberCurve.toAffine.polynomialY.evalEval 0 0 = 0 := by
    simp [congruentNumberCurve, WeierstrassCurve.Affine.evalEval_polynomialY]
  have htor : IsOfFinAddOrder P := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨2, by norm_num, by rw [two_nsmul]; exact
      (Point.some_add_self_eq_zero_iff congruentNumberCurve_nonsingular_zero).mpr hψ⟩
  have hnt : neronTatePairing congruentNumberCurve.toAffine P P = 0 := by
    rw [neronTatePairing_self]; exact Point.canonicalHeight_eq_zero_of_isOfFinAddOrder htor
  have hmk : (Submodule.Quotient.mk P : PointModTorsion congruentNumberCurve.toAffine) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero, ← Submodule.mem_toAddSubgroup, Submodule.torsion_int,
      AddCommGroup.mem_torsion]
    exact htor
  exact ⟨inferInstance, congruentNumberCurve.toAffine, congruentNumberCurve_isElliptic, hNorth,
    P, Point.some_ne_zero _, hnt, hmk⟩

end Witnesses

end

end NumberTheory.MordellWeilMontgomeryInterop
