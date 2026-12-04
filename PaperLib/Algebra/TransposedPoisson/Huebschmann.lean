module

public import PaperLib.Algebra.TransposedPoisson.SchoutenRinehart

import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Huebschmann's Correspondence, Schouten–Rinehart Rigidity, and Exterior Obstructions

Building on `PaperLib.Algebra.TransposedPoisson.{ExteriorAtiyah,Gerstenhaber,SchoutenRinehart}`,
this module establishes Huebschmann's bijection between bundled Lie–Rinehart structures and
Gerstenhaber brackets on exterior algebras, complete Schouten–Rinehart transposed Gerstenhaber
rigidity, low-degree exterior-annihilator obstructions, the field case, and gauge Lie–Rinehart
rigidity over arbitrary commutative rings `R` and `A`:

1. **Huebschmann's correspondence and characteristic-`2` sharpness**:
   `LieRinehartStructure.ofGerstenhaber` recovers a bundled `LieRinehartStructure R A L` from any
   degree-`1`-alternating Gerstenhaber bracket on `ExteriorAlgebra A L`, establishing the canonical
   characteristic-free equivalence `LieRinehartStructure.huebschmannEquivAlternating` and, when
   `[Invertible (2 : R)]`, the unconditional equivalence `LieRinehartStructure.huebschmannEquiv`.
   Over `ZMod 2`, `LieRinehartStructure.exists_isGerstenhaberAlgebra_zmod_two_not_alternating`
   constructs a Gerstenhaber bracket on `ExteriorAlgebra (ZMod 2) (ZMod 2 × ZMod 2)` with
   `B (ι (1, 0)) (ι (1, 0)) = ι (0, 1) ≠ 0`, proving sharpness of `[Invertible (2 : R)]` when
   `B (ι x) (ι x) = 0` is omitted.
2. **Complete Schouten–Rinehart and Huebschmann rigidity**:
   `LieRinehartStructure.huebschmann_transposedGerstenhaber_iff`,
   `LieRinehartStructure.isTransposedGerstenhaber_exterior_iff_eq_trivial`, and
   `LieRinehartAlgebra.isTransposedGerstenhaber_schoutenRinehartBracket_iff` prove that
   `schoutenRinehartBracket R A L` is transposed Gerstenhaber if and only if both the anchor and
   the Lie bracket vanish identically, and when `2` is invertible in `R`, the only transposed
   Gerstenhaber bracket on `ExteriorAlgebra A L` corresponds under Huebschmann's bijection to
   `LieRinehartStructure.trivial R A L`.
3. **Low-degree and exterior-annihilator obstructions**:
   `LieRinehartAlgebra.anchor_eq_zero_of_isTransposedGerstenhaber`,
   `LieRinehartAlgebra.exterior_obstruction_of_isTransposedGerstenhaber` (proved purely inside
   degree `1` without evaluating at `1`),
   `LieRinehartAlgebra.lie_mul_ι_eq_zero_of_isTransposedGerstenhaber`,
   `LieRinehartAlgebra.lie_eq_zero_of_mem_exteriorAnnihilator`,
   `LieRinehartAlgebra.exterior_obstruction_vanishes_of_commutator_le_exteriorAnnihilator`, and
   the field case `LieRinehartAlgebra.lie_eq_zero_of_isTransposedGerstenhaber_field` and
   `LieRinehartAlgebra.isTransposedGerstenhaber_schoutenRinehartBracket_field_iff`.
4. **Gauge Lie–Rinehart rigidity**:
   `AtiyahDerivation.ofEndA_surjective_of_forall_symbol_eq_zero`,
   `AtiyahDerivation.isTransposedGerstenhaber_atiyah_iff`, non-rigidity on free modules
   `AtiyahDerivation.not_isTransposedGerstenhaber_atiyah_fin` for `2 ≤ n` and `[Nontrivial A]`,
   and `[Nontrivial R]` witness `AtiyahDerivation.schoutenRinehartBracket_atiyah_fin_two_ne_zero`.

## Main declarations

- `LieRinehartStructure.ofGerstenhaber`, `LieRinehartStructure.ofGerstenhaber_anchor`,
  `LieRinehartStructure.ofGerstenhaber_bracket`,
  `LieRinehartStructure.ofGerstenhaber_schoutenRinehartBracket`,
  `LieRinehartStructure.huebschmannEquivAlternating`,
  `LieRinehartStructure.huebschmannEquiv`,
  `LieRinehartStructure.exists_isGerstenhaberAlgebra_zmod_two_not_alternating`.
- `LieRinehartStructure.huebschmann_transposedGerstenhaber_iff`,
  `LieRinehartStructure.isTransposedGerstenhaber_exterior_iff_eq_trivial`,
  `LieRinehartAlgebra.isTransposedGerstenhaber_schoutenRinehartBracket_iff`.
- `LieRinehartAlgebra.anchor_eq_zero_of_isTransposedGerstenhaber`,
  `LieRinehartAlgebra.exterior_obstruction_of_isTransposedGerstenhaber`,
  `LieRinehartAlgebra.lie_mul_ι_eq_zero_of_isTransposedGerstenhaber`,
  `LieRinehartAlgebra.lie_eq_zero_of_mem_exteriorAnnihilator`,
  `LieRinehartAlgebra.exterior_obstruction_vanishes_of_commutator_le_exteriorAnnihilator`,
  `LieRinehartAlgebra.lie_eq_zero_of_isTransposedGerstenhaber_field`,
  `LieRinehartAlgebra.isTransposedGerstenhaber_schoutenRinehartBracket_field_iff`.
- `AtiyahDerivation.ofEndA_surjective_of_forall_symbol_eq_zero`,
  `AtiyahDerivation.isTransposedGerstenhaber_atiyah_iff`,
  `AtiyahDerivation.not_isTransposedGerstenhaber_atiyah_fin`,
  `AtiyahDerivation.schoutenRinehartBracket_atiyah_fin_two_ne_zero`.
-/

@[expose] public section

open scoped DirectSum LieRinehartAlgebra

/-! ### 1. Huebschmann's correspondence and characteristic-`2` sharpness -/

namespace LieRinehartStructure

section Huebschmann

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]

/-- Recover a bundled `LieRinehartStructure R A L` from any Gerstenhaber bracket `B` on
`(ExteriorAlgebra A L, exteriorIntGradingR R A L)` satisfying `B (ι A x) (ι A x) = 0` for all
`x : L`, by projecting `B (ι A x) (algebraMap A _ a)` to degree `0` and `B (ι A x) (ι A y)` to
degree `1`. -/
def ofGerstenhaber
    (B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L)
    (hG : TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B)
    (halt : ∀ x : L, B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A x) = 0) :
    LieRinehartStructure R A L where
  anchor :=
    { toFun := fun x ↦
        { toFun := fun a ↦
            ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ a))
          map_add' := fun a b ↦ by simp only [map_add]
          map_smul' := fun r a ↦ by
            change ExteriorAlgebra.algebraMapInv
              (B (ExteriorAlgebra.ι A x) (algebraMap A _ (r • a))) =
              r • ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ a))
            rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R A,
              ← Algebra.smul_def r (algebraMap A (ExteriorAlgebra A L) a), map_smul,
              ← algebraMap_smul A r (B _ _), map_smul, algebraMap_smul]
          map_one_eq_zero' := by simp [hG.bracket_one_right]
          leibniz' := fun a b ↦ by
            change ExteriorAlgebra.algebraMapInv
              (B (ExteriorAlgebra.ι A x) (algebraMap A _ (a * b))) =
              a • ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ b)) +
                b • ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ a))
            rw [map_mul, hG.leibniz_right (algebraMap A _ b)
              (TauCeti.ι_mem_exteriorIntGradingR_one x)
              (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)]
            simp only [add_neg_cancel, zero_mul, Int.negOnePow_zero, one_smul, map_add, map_mul,
              ExteriorAlgebra.algebraMap_leftInverse L a,
              ExteriorAlgebra.algebraMap_leftInverse L b, smul_eq_mul]
            ring }
      map_add' := fun x y ↦ Derivation.ext fun a ↦ by
        change ExteriorAlgebra.algebraMapInv
          (B (ExteriorAlgebra.ι A (x + y)) (algebraMap A _ a)) =
          ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ a)) +
            ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A y) (algebraMap A _ a))
        rw [map_add, map_add, LinearMap.add_apply, map_add]
      map_smul' := fun a x ↦ Derivation.ext fun b ↦ by
        change ExteriorAlgebra.algebraMapInv
          (B (ExteriorAlgebra.ι A (a • x)) (algebraMap A _ b)) =
          a * ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ b))
        have hm0 : B (algebraMap A _ a) (algebraMap A _ b) ∈
            TauCeti.exteriorIntGradingR R A L (-1) := by
          simpa using hG.bracket_mem (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
            (TauCeti.algebraMap_mem_exteriorIntGradingR_zero b)
        rw [TauCeti.exteriorIntGradingR_of_neg (by omega), Submodule.mem_bot] at hm0
        rw [map_smul, Algebra.smul_def,
          hG.leibniz_left (TauCeti.algebraMap_mem_exteriorIntGradingR_zero b)
            (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
            (TauCeti.ι_mem_exteriorIntGradingR_one x),
          hm0, zero_mul, smul_zero, zero_add, map_mul,
          ExteriorAlgebra.algebraMap_leftInverse L a] }
  bracket :=
    LinearMap.mk₂ R
      (fun x y ↦
        ExteriorAlgebra.degreeOneProj A L (B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y)))
      (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply])
      (fun r x y ↦ by
        rw [← algebraMap_smul A r x, map_smul, algebraMap_smul, map_smul, LinearMap.smul_apply,
          ← algebraMap_smul A r (B _ _), map_smul, algebraMap_smul])
      (fun x y₁ y₂ ↦ by simp only [map_add])
      (fun r x y ↦ by
        rw [← algebraMap_smul A r y, map_smul, algebraMap_smul, map_smul,
          ← algebraMap_smul A r (B _ _), map_smul, algebraMap_smul])
  bracket_self x := by simp [halt x]
  bracket_jacobi x y z := by
    have hxy : B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y) =
        ExteriorAlgebra.ι A
          (ExteriorAlgebra.degreeOneProj A L
            (B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y))) := by
      refine (ExteriorAlgebra.ι_degreeOneProj_of_mem_integerGrading_one ?_).symm
      simpa [TauCeti.mem_exteriorIntGradingR_iff] using
        hG.bracket_mem (TauCeti.ι_mem_exteriorIntGradingR_one x)
          (TauCeti.ι_mem_exteriorIntGradingR_one y)
    have hyz : B (ExteriorAlgebra.ι A y) (ExteriorAlgebra.ι A z) =
        ExteriorAlgebra.ι A
          (ExteriorAlgebra.degreeOneProj A L
            (B (ExteriorAlgebra.ι A y) (ExteriorAlgebra.ι A z))) := by
      refine (ExteriorAlgebra.ι_degreeOneProj_of_mem_integerGrading_one ?_).symm
      simpa [TauCeti.mem_exteriorIntGradingR_iff] using
        hG.bracket_mem (TauCeti.ι_mem_exteriorIntGradingR_one y)
          (TauCeti.ι_mem_exteriorIntGradingR_one z)
    have hxz : B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A z) =
        ExteriorAlgebra.ι A
          (ExteriorAlgebra.degreeOneProj A L
            (B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A z))) := by
      refine (ExteriorAlgebra.ι_degreeOneProj_of_mem_integerGrading_one ?_).symm
      simpa [TauCeti.mem_exteriorIntGradingR_iff] using
        hG.bracket_mem (TauCeti.ι_mem_exteriorIntGradingR_one x)
          (TauCeti.ι_mem_exteriorIntGradingR_one z)
    have hj := hG.jacobi (TauCeti.ι_mem_exteriorIntGradingR_one x)
      (TauCeti.ι_mem_exteriorIntGradingR_one y) (TauCeti.ι_mem_exteriorIntGradingR_one z)
    simp only [LinearMap.mk₂_apply]
    rw [← hyz, ← hxy, ← hxz, ← map_add, hj]
    simp
  bracket_smul_right x y a := by
    have hxa : B (ExteriorAlgebra.ι A x) (algebraMap A _ a) =
        algebraMap A _
          (ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ a))) := by
      refine (ExteriorAlgebra.algebraMap_algebraMapInv_of_mem_integerGrading_zero ?_).symm
      simpa [TauCeti.mem_exteriorIntGradingR_iff] using
        hG.bracket_mem (TauCeti.ι_mem_exteriorIntGradingR_one x)
          (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
    change ExteriorAlgebra.degreeOneProj A L
        (B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A (a • y))) =
      a • ExteriorAlgebra.degreeOneProj A L
          (B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y)) +
        ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ a)) • y
    rw [map_smul, Algebra.smul_def,
      hG.leibniz_right (ExteriorAlgebra.ι A y) (TauCeti.ι_mem_exteriorIntGradingR_one x)
        (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a),
      add_neg_cancel, zero_mul, Int.negOnePow_zero, one_smul, hxa, ← Algebra.smul_def,
      ← Algebra.smul_def, map_add, map_smul, map_smul, ExteriorAlgebra.degreeOneProj_ι,
      ExteriorAlgebra.algebraMap_leftInverse L
        (ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ a))),
      add_comm]
  anchor_bracket x y := Derivation.ext fun a ↦ by
    have hxy : B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y) =
        ExteriorAlgebra.ι A
          (ExteriorAlgebra.degreeOneProj A L
            (B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y))) := by
      refine (ExteriorAlgebra.ι_degreeOneProj_of_mem_integerGrading_one ?_).symm
      simpa [TauCeti.mem_exteriorIntGradingR_iff] using
        hG.bracket_mem (TauCeti.ι_mem_exteriorIntGradingR_one x)
          (TauCeti.ι_mem_exteriorIntGradingR_one y)
    have hya : B (ExteriorAlgebra.ι A y) (algebraMap A _ a) =
        algebraMap A _
          (ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A y) (algebraMap A _ a))) := by
      refine (ExteriorAlgebra.algebraMap_algebraMapInv_of_mem_integerGrading_zero ?_).symm
      simpa [TauCeti.mem_exteriorIntGradingR_iff] using
        hG.bracket_mem (TauCeti.ι_mem_exteriorIntGradingR_one y)
          (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
    have hxa : B (ExteriorAlgebra.ι A x) (algebraMap A _ a) =
        algebraMap A _
          (ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ a))) := by
      refine (ExteriorAlgebra.algebraMap_algebraMapInv_of_mem_integerGrading_zero ?_).symm
      simpa [TauCeti.mem_exteriorIntGradingR_iff] using
        hG.bracket_mem (TauCeti.ι_mem_exteriorIntGradingR_one x)
          (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
    have hj := hG.jacobi (TauCeti.ι_mem_exteriorIntGradingR_one x)
      (TauCeti.ι_mem_exteriorIntGradingR_one y) (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
    change ExteriorAlgebra.algebraMapInv
      (B (ExteriorAlgebra.ι A (ExteriorAlgebra.degreeOneProj A L
        (B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y)))) (algebraMap A _ a)) =
      ExteriorAlgebra.algebraMapInv
        (B (ExteriorAlgebra.ι A x) (algebraMap A _
          (ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A y) (algebraMap A _ a))))) -
      ExteriorAlgebra.algebraMapInv
        (B (ExteriorAlgebra.ι A y) (algebraMap A _
          (ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ a)))))
    rw [← hxy, ← hya, ← hxa]
    have hj' : B (B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y)) (algebraMap A _ a) =
        B (ExteriorAlgebra.ι A x) (B (ExteriorAlgebra.ι A y) (algebraMap A _ a)) -
          B (ExteriorAlgebra.ι A y) (B (ExteriorAlgebra.ι A x) (algebraMap A _ a)) := by
      simp only [add_neg_cancel, zero_mul, Int.negOnePow_zero, one_smul] at hj
      exact eq_sub_of_add_eq hj.symm
    rw [hj', map_sub]

/-- Anchor of `ofGerstenhaber B hG halt` evaluated on `x : L` and `a : A`. -/
@[simp, grind =]
theorem ofGerstenhaber_anchor
    (B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L)
    (hG : TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B)
    (halt : ∀ x : L, B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A x) = 0)
    (x : L) (a : A) :
    (ofGerstenhaber B hG halt).anchor x a =
      ExteriorAlgebra.algebraMapInv (B (ExteriorAlgebra.ι A x) (algebraMap A _ a)) := rfl

/-- Lie bracket of `ofGerstenhaber B hG halt` evaluated on `x, y : L`. -/
@[simp, grind =]
theorem ofGerstenhaber_bracket
    (B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L)
    (hG : TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B)
    (halt : ∀ x : L, B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A x) = 0)
    (x y : L) :
    (ofGerstenhaber B hG halt).bracket x y =
      ExteriorAlgebra.degreeOneProj A L (B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A y)) := rfl

/-- Reconstruction identity: the Schouten–Rinehart bracket of `ofGerstenhaber B hG halt` equals
the original Gerstenhaber bracket `B`. -/
@[simp, grind =]
theorem ofGerstenhaber_schoutenRinehartBracket
    (B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L)
    (hG : TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B)
    (halt : ∀ x : L, B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A x) = 0) :
    (ofGerstenhaber B hG halt).schoutenRinehartBracket = B := by
  refine LieRinehartAlgebra.gerstenhaber_exterior_ext
    (ofGerstenhaber B hG halt).isGerstenhaberAlgebra_schoutenRinehartBracket hG ?_ ?_
  · intro x a
    rw [schoutenRinehartBracket_ι_algebraMap, ofGerstenhaber_anchor]
    refine ExteriorAlgebra.algebraMap_algebraMapInv_of_mem_integerGrading_zero ?_
    simpa [TauCeti.mem_exteriorIntGradingR_iff] using
      hG.bracket_mem (TauCeti.ι_mem_exteriorIntGradingR_one x)
        (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
  · intro x y
    rw [schoutenRinehartBracket_ι_ι, ofGerstenhaber_bracket]
    refine ExteriorAlgebra.ι_degreeOneProj_of_mem_integerGrading_one ?_
    simpa [TauCeti.mem_exteriorIntGradingR_iff] using
      hG.bracket_mem (TauCeti.ι_mem_exteriorIntGradingR_one x)
        (TauCeti.ι_mem_exteriorIntGradingR_one y)

variable (R A L) in
/-- **Huebschmann's correspondence (characteristic-free)**: canonical bijection between bundled
`LieRinehartStructure R A L` and Gerstenhaber brackets `B` on `ExteriorAlgebra A L` satisfying
`B (ι A x) (ι A x) = 0` for all `x : L`. -/
noncomputable def huebschmannEquivAlternating :
    LieRinehartStructure R A L ≃
      {B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L //
        TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B ∧
          ∀ x : L, B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A x) = 0} where
  toFun S :=
    ⟨S.schoutenRinehartBracket, S.isGerstenhaberAlgebra_schoutenRinehartBracket,
      S.schoutenRinehartBracket_ι_self⟩
  invFun B := ofGerstenhaber B.1 B.2.1 B.2.2
  left_inv S := by
    refine LieRinehartStructure.ext (LinearMap.ext fun x ↦ Derivation.ext fun a ↦ ?_)
      (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
    · simp
    · simp
  right_inv B := Subtype.ext (ofGerstenhaber_schoutenRinehartBracket B.1 B.2.1 B.2.2)

@[simp, grind =]
theorem coe_huebschmannEquivAlternating_apply (S : LieRinehartStructure R A L) :
    ((huebschmannEquivAlternating R A L S :
      {B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L //
        TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B ∧
          ∀ x : L, B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A x) = 0}) :
      ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L) =
      S.schoutenRinehartBracket := rfl

@[simp, grind =]
theorem huebschmannEquivAlternating_symm_apply
    (B : {B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L //
      TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B ∧
        ∀ x : L, B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A x) = 0}) :
    (huebschmannEquivAlternating R A L).symm B = ofGerstenhaber B.1 B.2.1 B.2.2 := rfl

/-- When `[Invertible (2 : R)]`, every Gerstenhaber bracket `B` on `ExteriorAlgebra A L`
automatically satisfies `B (ι A x) (ι A x) = 0` because `(1 - 1) * (1 - 1) = 0` makes degree-`1`
Koszul skew-symmetry read `B (ι A x) (ι A x) = -B (ι A x) (ι A x)`. -/
theorem gerstenhaber_ι_self_eq_zero_of_invertible_two [Invertible (2 : R)]
    {B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L}
    (hG : TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B) (x : L) :
    B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A x) = 0 := by
  have hs := hG.skew (TauCeti.ι_mem_exteriorIntGradingR_one x)
    (TauCeti.ι_mem_exteriorIntGradingR_one x)
  simp only [add_neg_cancel, mul_zero, Int.negOnePow_zero, one_smul] at hs
  have h2 : (2 : R) • B (ExteriorAlgebra.ι A x) (ExteriorAlgebra.ι A x) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hs
  simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using congrArg (⅟(2 : R) • ·) h2

variable (R A L) in
/-- **Huebschmann's correspondence (`[Invertible (2 : R)]`)**: when `2` is invertible in `R`,
`S ↦ S.schoutenRinehartBracket` is a canonical bijection between bundled
`LieRinehartStructure R A L` and all Gerstenhaber brackets on `ExteriorAlgebra A L`. -/
noncomputable def huebschmannEquiv [Invertible (2 : R)] :
    LieRinehartStructure R A L ≃
      {B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L //
        TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B} where
  toFun S := ⟨S.schoutenRinehartBracket, S.isGerstenhaberAlgebra_schoutenRinehartBracket⟩
  invFun B := ofGerstenhaber B.1 B.2 (gerstenhaber_ι_self_eq_zero_of_invertible_two B.2)
  left_inv S := by
    refine LieRinehartStructure.ext (LinearMap.ext fun x ↦ Derivation.ext fun a ↦ ?_)
      (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
    · simp
    · simp
  right_inv B := Subtype.ext (ofGerstenhaber_schoutenRinehartBracket B.1 B.2 _)

@[simp, grind =]
theorem coe_huebschmannEquiv_apply [Invertible (2 : R)] (S : LieRinehartStructure R A L) :
    ((huebschmannEquiv R A L S :
      {B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L //
        TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B}) :
      ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L) =
      S.schoutenRinehartBracket := rfl

@[simp, grind =]
theorem huebschmannEquiv_symm_apply [Invertible (2 : R)]
    (B : {B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L //
      TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B}) :
    (huebschmannEquiv R A L).symm B =
      ofGerstenhaber B.1 B.2 (gerstenhaber_ι_self_eq_zero_of_invertible_two B.2) := rfl

end Huebschmann

section CharTwoSharpness

/-- **Characteristic-`2` sharpness witness for Huebschmann's correspondence**: over `ZMod 2`, there
exists a Gerstenhaber bracket `B` on `ExteriorAlgebra (ZMod 2) (ZMod 2 × ZMod 2)` with
`B (ι (ZMod 2) (1, 0)) (ι (ZMod 2) (1, 0)) = ι (ZMod 2) (0, 1) ≠ 0`, proving that
`[Invertible (2 : R)]` cannot be dropped from `huebschmannEquiv` without the alternating hypothesis
`B (ι A x) (ι A x) = 0`. -/
theorem exists_isGerstenhaberAlgebra_zmod_two_not_alternating :
    ∃ B : ExteriorAlgebra (ZMod 2) (ZMod 2 × ZMod 2) →ₗ[ZMod 2]
        ExteriorAlgebra (ZMod 2) (ZMod 2 × ZMod 2) →ₗ[ZMod 2]
        ExteriorAlgebra (ZMod 2) (ZMod 2 × ZMod 2),
      TauCeti.IsGerstenhaberAlgebra
        (TauCeti.exteriorIntGradingR (ZMod 2) (ZMod 2) (ZMod 2 × ZMod 2)) B ∧
        B (ExteriorAlgebra.ι (ZMod 2) ((1, 0) : ZMod 2 × ZMod 2))
          (ExteriorAlgebra.ι (ZMod 2) ((1, 0) : ZMod 2 × ZMod 2)) ≠ 0 := by
  let E := ExteriorAlgebra (ZMod 2) (ZMod 2 × ZMod 2)
  let e₁ : ZMod 2 × ZMod 2 := (1, 0)
  let e₂ : ZMod 2 × ZMod 2 := (0, 1)
  let f1 : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)
  let f2 : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)
  let c : E →ₗ[ZMod 2] ZMod 2 :=
    f1.comp (ExteriorAlgebra.degreeOneProj (ZMod 2) (ZMod 2 × ZMod 2))
  let c2 : E →ₗ[ZMod 2] ZMod 2 :=
    f2.comp (ExteriorAlgebra.degreeOneProj (ZMod 2) (ZMod 2 × ZMod 2))
  have hc_alg : ∀ a : ZMod 2, c (algebraMap (ZMod 2) E a) = 0 := fun a ↦ by
    dsimp [c]
    rw [ExteriorAlgebra.degreeOneProj_algebraMap, map_zero]
  have hc_ι : ∀ v : ZMod 2 × ZMod 2, c (ExteriorAlgebra.ι (ZMod 2) v) = v.1 := fun v ↦ by
    dsimp [c]
    rw [ExteriorAlgebra.degreeOneProj_ι]
    rfl
  have hc2_ι : ∀ v : ZMod 2 × ZMod 2, c2 (ExteriorAlgebra.ι (ZMod 2) v) = v.2 := fun v ↦ by
    dsimp [c2]
    rw [ExteriorAlgebra.degreeOneProj_ι]
    rfl
  have hc_deg2 : ∀ {p : ℤ} {x : E}, 2 ≤ p →
      x ∈ TauCeti.exteriorIntGradingR (ZMod 2) (ZMod 2) (ZMod 2 × ZMod 2) p → c x = 0 := by
    intro p x hp hx
    rw [TauCeti.mem_exteriorIntGradingR_iff] at hx
    simp [c, ExteriorAlgebra.degreeOneProj_eq_zero_of_mem_integerGrading (by omega) hx]
  have hmem_deg : ∀ {p : ℤ} {x : E},
      x ∈ TauCeti.exteriorIntGradingR (ZMod 2) (ZMod 2) (ZMod 2 × ZMod 2) p →
      (p = 1 ∧ ∃ v : ZMod 2 × ZMod 2, x = ExteriorAlgebra.ι (ZMod 2) v) ∨
        (p ≠ 1 ∧ c x = 0) := by
    intro p x hx
    rcases lt_or_ge p 0 with hneg | hnonneg
    · right
      rw [TauCeti.exteriorIntGradingR_of_neg hneg, Submodule.mem_bot] at hx
      subst hx; exact ⟨by omega, by simp⟩
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hnonneg
      rcases n with _ | _ | k
      · right
        rw [Nat.cast_zero, TauCeti.mem_exteriorIntGradingR_iff, ← Nat.cast_zero,
          TauCeti.ExteriorAlgebra.integerGrading_natCast, ExteriorAlgebra.exteriorPower,
          pow_zero, Submodule.mem_one] at hx
        obtain ⟨a, rfl⟩ := hx
        exact ⟨by omega, hc_alg a⟩
      · left
        rw [Nat.cast_one, TauCeti.mem_exteriorIntGradingR_iff, ← Nat.cast_one,
          TauCeti.ExteriorAlgebra.integerGrading_natCast, ExteriorAlgebra.exteriorPower,
          pow_one] at hx
        obtain ⟨v, rfl⟩ := hx
        exact ⟨rfl, v, rfl⟩
      · right
        exact ⟨by omega, hc_deg2 (by omega) hx⟩
  let B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E :=
    LinearMap.mk₂ (ZMod 2)
      (fun x y ↦ (c x * c y) • ExteriorAlgebra.ι (ZMod 2) e₂)
      (fun _ _ _ ↦ by simp only [map_add, add_mul, add_smul])
      (fun r x y ↦ by rw [map_smul, smul_eq_mul, mul_assoc, smul_smul])
      (fun _ _ _ ↦ by simp only [map_add, mul_add, add_smul])
      (fun r x y ↦ by rw [map_smul, smul_eq_mul, mul_left_comm, smul_smul])
  have hB_apply : ∀ x y : E, B x y = (c x * c y) • ExteriorAlgebra.ι (ZMod 2) e₂ := fun _ _ ↦ rfl
  have h2E : ∀ w : E, -w = w := fun w ↦ by
    have h0 : (2 : ZMod 2) • w = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
    rw [two_smul] at h0
    exact (eq_neg_of_add_eq_zero_left h0).symm
  have h2add : ∀ w : E, w + w = 0 := fun w ↦ by
    have h0 : (2 : ZMod 2) • w = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
    rwa [two_smul] at h0
  have hc_e2 : c (ExteriorAlgebra.ι (ZMod 2) e₂) = 0 := by
    rw [hc_ι]
  have hcomm_ι : ∀ u v : ZMod 2 × ZMod 2,
      ExteriorAlgebra.ι (ZMod 2) u * ExteriorAlgebra.ι (ZMod 2) v =
        ExteriorAlgebra.ι (ZMod 2) v * ExteriorAlgebra.ι (ZMod 2) u := by
    intro u v
    have hsq : ExteriorAlgebra.ι (ZMod 2) (u + v) * ExteriorAlgebra.ι (ZMod 2) (u + v) = 0 :=
      ExteriorAlgebra.ι_sq_zero _
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
      ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
    have h0 := congrArg (· + ExteriorAlgebra.ι (ZMod 2) v * ExteriorAlgebra.ι (ZMod 2) u) hsq
    simp only [add_assoc, h2add, add_zero, zero_add] at h0
    exact h0
  have hbasis : ∀ x : E, ∃ a₀ a₁ a₂ a₁₂ : ZMod 2,
      x = a₀ • 1 + a₁ • ExteriorAlgebra.ι (ZMod 2) e₁ +
        a₂ • ExteriorAlgebra.ι (ZMod 2) e₂ +
        a₁₂ • (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      exact ⟨a, 0, 0, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | ι v =>
      refine ⟨0, v.1, v.2, 0, ?_⟩
      have hv : v = v.1 • e₁ + v.2 • e₂ := by ext <;> simp [e₁, e₂]
      conv_lhs => rw [hv]
      simp [map_add, map_smul]
    | add u v ihu ihv =>
      obtain ⟨a₀, a₁, a₂, a₁₂, rfl⟩ := ihu
      obtain ⟨b₀, b₁, b₂, b₁₂, rfl⟩ := ihv
      refine ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₁₂ + b₁₂, ?_⟩
      simp only [add_smul]
      abel
    | mul u v ihu ihv =>
      obtain ⟨a₀, a₁, a₂, a₁₂, rfl⟩ := ihu
      obtain ⟨b₀, b₁, b₂, b₁₂, rfl⟩ := ihv
      have hsq1 : ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₁ = 0 :=
        ExteriorAlgebra.ι_sq_zero e₁
      have hsq2 : ExteriorAlgebra.ι (ZMod 2) e₂ * ExteriorAlgebra.ι (ZMod 2) e₂ = 0 :=
        ExteriorAlgebra.ι_sq_zero e₂
      have h112 : ExteriorAlgebra.ι (ZMod 2) e₁ *
          (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) = 0 := by
        rw [← mul_assoc, hsq1, zero_mul]
      have h212 : ExteriorAlgebra.ι (ZMod 2) e₂ *
          (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) = 0 := by
        rw [← mul_assoc, hcomm_ι e₂ e₁, mul_assoc, hsq2, mul_zero]
      have h121 : (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) *
          ExteriorAlgebra.ι (ZMod 2) e₁ = 0 := by
        rw [mul_assoc, hcomm_ι e₂ e₁, ← mul_assoc, hsq1, zero_mul]
      have h122 : (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) *
          ExteriorAlgebra.ι (ZMod 2) e₂ = 0 := by
        rw [mul_assoc, hsq2, mul_zero]
      have h1212 : (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) *
          (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) = 0 := by
        rw [← mul_assoc, h121, zero_mul]
      refine ⟨a₀ * b₀, a₀ * b₁ + a₁ * b₀, a₀ * b₂ + a₂ * b₀,
        a₀ * b₁₂ + a₁₂ * b₀ + a₁ * b₂ + a₂ * b₁, ?_⟩
      simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hsq1, hsq2,
        h112, h212, h121, h122, h1212, hcomm_ι e₂ e₁, smul_zero, add_zero, add_smul]
      abel
  have hc_12 : c (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) = 0 := by
    refine hc_deg2 (by decide : (2 : ℤ) ≤ 2) ?_
    rw [show (2 : ℤ) = 1 + 1 by decide]
    exact SetLike.mul_mem_graded
      (TauCeti.ι_mem_exteriorIntGradingR_one (R := ZMod 2) (A := ZMod 2) e₁)
      (TauCeti.ι_mem_exteriorIntGradingR_one (R := ZMod 2) (A := ZMod 2) e₂)
  have hc_one : c (1 : E) = 0 := by
    simpa using hc_alg 1
  have hleib_e1 : ∀ y z : E,
      B (ExteriorAlgebra.ι (ZMod 2) e₁) (y * z) =
        B (ExteriorAlgebra.ι (ZMod 2) e₁) y * z + y * B (ExteriorAlgebra.ι (ZMod 2) e₁) z := by
    intro y z
    obtain ⟨a₀, a₁, a₂, a₁₂, rfl⟩ := hbasis y
    obtain ⟨b₀, b₁, b₂, b₁₂, rfl⟩ := hbasis z
    have hsq1 : ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₁ = 0 :=
      ExteriorAlgebra.ι_sq_zero e₁
    have hsq2 : ExteriorAlgebra.ι (ZMod 2) e₂ * ExteriorAlgebra.ι (ZMod 2) e₂ = 0 :=
      ExteriorAlgebra.ι_sq_zero e₂
    have h112 : ExteriorAlgebra.ι (ZMod 2) e₁ *
        (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) = 0 := by
      rw [← mul_assoc, hsq1, zero_mul]
    have h212 : ExteriorAlgebra.ι (ZMod 2) e₂ *
        (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) = 0 := by
      rw [← mul_assoc, hcomm_ι e₂ e₁, mul_assoc, hsq2, mul_zero]
    have h121 : (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) *
        ExteriorAlgebra.ι (ZMod 2) e₁ = 0 := by
      rw [mul_assoc, hcomm_ι e₂ e₁, ← mul_assoc, hsq1, zero_mul]
    have h122 : (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) *
        ExteriorAlgebra.ι (ZMod 2) e₂ = 0 := by
      rw [mul_assoc, hsq2, mul_zero]
    have h1212 : (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) *
        (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) = 0 := by
      rw [← mul_assoc, h121, zero_mul]
    have hc_e1 : c (ExteriorAlgebra.ι (ZMod 2) e₁) = 1 := by rw [hc_ι]
    simp only [hB_apply, hc_e1, one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      mul_one, hsq1, hsq2, h112, h212, h121, h122, h1212, hcomm_ι e₂ e₁, map_add, map_smul,
      hc_one, hc_e2, hc_12, smul_eq_mul, mul_zero, smul_zero, add_zero, zero_add, smul_smul,
      add_smul]
    simp only [smul_add, smul_smul]
    have hcancel : (a₁ * b₁) • (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) +
        (a₁ * b₁) • (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) = 0 :=
      h2add _
    rw [mul_comm b₀ a₁, mul_comm b₁ a₀, mul_comm b₁ a₁]
    calc (a₁ * b₀) • ExteriorAlgebra.ι (ZMod 2) e₂ + (a₀ * b₁) • ExteriorAlgebra.ι (ZMod 2) e₂
        = (a₁ * b₀) • ExteriorAlgebra.ι (ZMod 2) e₂ + (a₀ * b₁) • ExteriorAlgebra.ι (ZMod 2) e₂ +
            ((a₁ * b₁) • (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂) +
              (a₁ * b₁) • (ExteriorAlgebra.ι (ZMod 2) e₁ * ExteriorAlgebra.ι (ZMod 2) e₂)) := by
          rw [hcancel, add_zero]
      _ = _ := by abel
  refine ⟨B, ?_, ?_⟩
  · refine TauCeti.isGerstenhaberAlgebra_iff.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro p q x y hx hy
      rcases hmem_deg hx with ⟨rfl, _, _⟩ | ⟨_, h0x⟩
      · rcases hmem_deg hy with ⟨rfl, _, _⟩ | ⟨_, h0y⟩
        · rw [hB_apply, show (1 : ℤ) + 1 + (-1) = 1 by decide]
          exact Submodule.smul_mem _ _
            (TauCeti.ι_mem_exteriorIntGradingR_one (R := ZMod 2) (A := ZMod 2) e₂)
        · simp [hB_apply, h0y]
      · simp [hB_apply, h0x]
    · intro p q x y _ _
      have hu : ∀ u : ℤˣ, ∀ w : E, -(u • w) = w := fun u w ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl
        · simpa using h2E w
        · simp
      rw [hu, hB_apply, hB_apply, mul_comm]
    · intro p q r x y z _ _ _
      have hu1 : ∀ u : ℤˣ, ∀ w : E, u • w = w := fun u w ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl
        · simp
        · exact h2E w
      simp [hu1, hB_apply, map_smul, hc_e2]
    · intro p q x y z hx _
      have hu1 : ∀ u : ℤˣ, ∀ w : E, u • w = w := fun u w ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl
        · simp
        · exact h2E w
      rw [hu1]
      rcases hmem_deg hx with ⟨rfl, u, rfl⟩ | ⟨_, h0x⟩
      · have hu_eq : B (ExteriorAlgebra.ι (ZMod 2) u) =
            u.1 • B (ExteriorAlgebra.ι (ZMod 2) e₁) := by
          ext w
          simp [hB_apply, hc_ι, e₁, smul_smul]
        rw [hu_eq]
        simp only [LinearMap.smul_apply]
        rw [hleib_e1 y z, smul_add, smul_mul_assoc, mul_smul_comm]
      · simp [hB_apply, h0x]
  · intro h0
    rw [hB_apply, hc_ι] at h0
    have he1 : e₁.1 = 1 := rfl
    rw [he1, mul_one, one_smul] at h0
    have hc2_eq := congrArg c2 h0
    rw [hc2_ι, map_zero] at hc2_eq
    exact one_ne_zero hc2_eq

end CharTwoSharpness

end LieRinehartStructure

/-! ### 2. Complete Schouten–Rinehart and Huebschmann rigidity -/

namespace LieRinehartStructure

section Rigidity

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]

/-- **Huebschmann transposed Gerstenhaber rigidity (characteristic-free among Gerstenhaber
brackets)**: for any bundled `LieRinehartStructure R A L`, its Schouten–Rinehart bracket on
`ExteriorAlgebra A L` is transposed Gerstenhaber if and only if `S = trivial R A L`. -/
theorem huebschmann_transposedGerstenhaber_iff (S : LieRinehartStructure R A L) :
    TauCeti.IsTransposedGerstenhaber (TauCeti.exteriorIntGradingR R A L)
        S.schoutenRinehartBracket ↔
      S = trivial R A L := by
  rw [S.isGerstenhaberAlgebra_schoutenRinehartBracket.isTransposedGerstenhaber_iff_eq_zero]
  constructor
  · intro h0
    refine LieRinehartStructure.ext (LinearMap.ext fun x ↦ Derivation.ext fun a ↦ ?_)
      (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
    · have h := LinearMap.congr_fun
        (LinearMap.congr_fun h0 (ExteriorAlgebra.ι A x)) (algebraMap A _ a)
      rw [S.schoutenRinehartBracket_ι_algebraMap, LinearMap.zero_apply, LinearMap.zero_apply] at h
      simpa [ExteriorAlgebra.algebraMap_leftInverse L (S.anchor x a)] using
        congrArg ExteriorAlgebra.algebraMapInv h
    · have h := LinearMap.congr_fun
        (LinearMap.congr_fun h0 (ExteriorAlgebra.ι A x)) (ExteriorAlgebra.ι A y)
      rw [S.schoutenRinehartBracket_ι_ι, LinearMap.zero_apply, LinearMap.zero_apply] at h
      exact ExteriorAlgebra.ι_injective (h.trans (map_zero _).symm)
  · rintro rfl
    exact schoutenRinehartBracket_trivial R A L

/-- **Huebschmann rigidity for arbitrary degree-`-1` brackets (`[Invertible (2 : R)]`)**: when `2`
is invertible in `R`, an arbitrary `R`-bilinear bracket `B` on `ExteriorAlgebra A L` (not assumed
Gerstenhaber a priori) is transposed Gerstenhaber if and only if `B` is Gerstenhaber and
corresponds under `huebschmannEquiv` to `trivial R A L` (equivalently, `B = 0`). -/
theorem isTransposedGerstenhaber_exterior_iff_eq_trivial [Invertible (2 : R)]
    (B : ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L) :
    TauCeti.IsTransposedGerstenhaber (TauCeti.exteriorIntGradingR R A L) B ↔
      ∃ hG : TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B,
        (huebschmannEquiv R A L).symm ⟨B, hG⟩ = trivial R A L := by
  change TauCeti.IsGradedTransposedPoisson (TauCeti.exteriorIntGradingR R A L) (-1) B ↔ _
  rw [TauCeti.isGradedTransposedPoisson_exterior_iff_eq_zero_of_neg (by omega : (-1 : ℤ) < 0)]
  constructor
  · rintro rfl
    refine ⟨TauCeti.isGerstenhaberAlgebra_zero _, ?_⟩
    apply (huebschmannEquiv R A L).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (schoutenRinehartBracket_trivial R A L).symm
  · rintro ⟨hG, htriv⟩
    have h := congrArg (fun S ↦ ((huebschmannEquiv R A L S :
        {B // TauCeti.IsGerstenhaberAlgebra (TauCeti.exteriorIntGradingR R A L) B}) :
      ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L →ₗ[R] ExteriorAlgebra A L)) htriv
    simpa [Equiv.apply_symm_apply] using h

end Rigidity

end LieRinehartStructure

namespace LieRinehartAlgebra

section Rigidity

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieAlgebra R L] [LieRinehartAlgebra R A L]

/-- **Complete Schouten–Rinehart rigidity (characteristic-free)**: on any Lie–Rinehart algebra
`(R, A, L)` over arbitrary commutative rings `R` and `A`,
`(ExteriorAlgebra A L, ∧, [·, ·]_SR)` is a transposed Gerstenhaber algebra if and only if
`⁅x, a⁆ = 0` for all `x : L`, `a : A` and `⁅x, y⁆ = 0` for all `x, y : L`. -/
theorem isTransposedGerstenhaber_schoutenRinehartBracket_iff :
    TauCeti.IsTransposedGerstenhaber (TauCeti.exteriorIntGradingR R A L)
        (schoutenRinehartBracket R A L) ↔
      (∀ (x : L) (a : A), ⁅x, a⁆ = 0) ∧ (∀ x y : L, ⁅x, y⁆ = 0) := by
  rw [schoutenRinehartBracket_def,
    (LieRinehartStructure.ofLieRinehartAlgebra R A L).huebschmann_transposedGerstenhaber_iff,
    LieRinehartStructure.ext_iff]
  constructor
  · rintro ⟨hanc, hbr⟩
    refine ⟨fun x a ↦ ?_, fun x y ↦ ?_⟩
    · exact Derivation.congr_fun (LinearMap.congr_fun hanc x) a
    · exact LinearMap.congr_fun (LinearMap.congr_fun hbr x) y
  · rintro ⟨hanc, hbr⟩
    exact ⟨LinearMap.ext fun x ↦ Derivation.ext (hanc x),
      LinearMap.ext fun x ↦ LinearMap.ext (hbr x)⟩

end Rigidity

/-! ### 3. Low-degree and exterior-annihilator obstructions, and the field case -/

section LowDegreeObstructions

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieAlgebra R L] [LieRinehartAlgebra R A L]

/-- **Degree-`0` anchor obstruction**: if `schoutenRinehartBracket R A L` is transposed
Gerstenhaber, then the anchor vanishes (`⁅x, a⁆ = 0` for all `x : L`, `a : A`), proved directly
from the degree-`0`/degree-`1` transposed Leibniz identity
`2 a [1, ι x] = [a, ι x] + [1, a ι x]`. -/
theorem anchor_eq_zero_of_isTransposedGerstenhaber
    (hTG : TauCeti.IsTransposedGerstenhaber (TauCeti.exteriorIntGradingR R A L)
      (schoutenRinehartBracket R A L))
    (x : L) (a : A) : ⁅x, a⁆ = 0 := by
  have hG := isGerstenhaberAlgebra_schoutenRinehartBracket R A L
  have htl := hTG.transposed_leibniz (SetLike.one_mem_graded _)
    (TauCeti.ι_mem_exteriorIntGradingR_one x)
    (TauCeti.algebraMap_mem_exteriorIntGradingR_zero a)
  rw [hG.bracket_one_left, mul_zero, smul_zero, mul_one, zero_mul, Int.negOnePow_zero, one_smul,
    ← Algebra.smul_def, ← map_smul, hG.bracket_one_left, add_zero,
    schoutenRinehartBracket_algebraMap_ι, eq_comm, neg_eq_zero] at htl
  have hinv := congrArg ExteriorAlgebra.algebraMapInv htl
  rwa [ExteriorAlgebra.algebraMap_leftInverse L ⁅x, a⁆, map_zero] at hinv

/-- **Degree-`1` exterior obstruction (proved purely inside degree `1`, without evaluating at
`1`)**: if `schoutenRinehartBracket R A L` satisfies the transposed Gerstenhaber identity on
degree-`1` generators, then `ι A ⁅z, y⁆ * ι A x + ι A ⁅x, z⁆ * ι A y = 0` in
`ExteriorAlgebra A L` for all `x, y, z : L`, in every characteristic. -/
theorem exterior_obstruction_of_isTransposedGerstenhaber
    (hTG : TauCeti.IsTransposedGerstenhaber (TauCeti.exteriorIntGradingR R A L)
      (schoutenRinehartBracket R A L))
    (x y z : L) :
    ExteriorAlgebra.ι A ⁅z, y⁆ * ExteriorAlgebra.ι A x +
      ExteriorAlgebra.ι A ⁅x, z⁆ * ExteriorAlgebra.ι A y = 0 := by
  have hG := isGerstenhaberAlgebra_schoutenRinehartBracket R A L
  have hx := TauCeti.ι_mem_exteriorIntGradingR_one (R := R) (A := A) x
  have hy := TauCeti.ι_mem_exteriorIntGradingR_one (R := R) (A := A) y
  have hz := TauCeti.ι_mem_exteriorIntGradingR_one (R := R) (A := A) z
  have htl := hTG.transposed_leibniz hx hy hz
  rw [add_neg_cancel, mul_zero, Int.negOnePow_zero, one_smul,
    hG.leibniz_left hy hz hx, hG.leibniz_right (ExteriorAlgebra.ι A y) hx hz,
    sub_self, add_neg_cancel, zero_mul, mul_zero, Int.negOnePow_zero, one_smul, one_smul,
    schoutenRinehartBracket_ι_ι, schoutenRinehartBracket_ι_ι, schoutenRinehartBracket_ι_ι,
    two_nsmul] at htl
  calc
    ExteriorAlgebra.ι A ⁅z, y⁆ * ExteriorAlgebra.ι A x +
        ExteriorAlgebra.ι A ⁅x, z⁆ * ExteriorAlgebra.ι A y
      = ((ExteriorAlgebra.ι A ⁅z, y⁆ * ExteriorAlgebra.ι A x +
            ExteriorAlgebra.ι A z * ExteriorAlgebra.ι A ⁅x, y⁆) +
          (ExteriorAlgebra.ι A ⁅x, z⁆ * ExteriorAlgebra.ι A y +
            ExteriorAlgebra.ι A z * ExteriorAlgebra.ι A ⁅x, y⁆)) -
        (ExteriorAlgebra.ι A z * ExteriorAlgebra.ι A ⁅x, y⁆ +
          ExteriorAlgebra.ι A z * ExteriorAlgebra.ι A ⁅x, y⁆) := by abel
    _ = 0 := sub_eq_zero.mpr htl.symm

/-- **Pairwise degree-`1` wedge vanishing**: if `schoutenRinehartBracket R A L` is transposed
Gerstenhaber, then `ι A ⁅x, y⁆ * ι A x = 0` and `ι A ⁅x, y⁆ * ι A y = 0` in
`ExteriorAlgebra A L` for all `x, y : L` (derived solely from the degree-`1` obstruction). -/
theorem lie_mul_ι_eq_zero_of_isTransposedGerstenhaber
    (hTG : TauCeti.IsTransposedGerstenhaber (TauCeti.exteriorIntGradingR R A L)
      (schoutenRinehartBracket R A L))
    (x y : L) :
    ExteriorAlgebra.ι A ⁅x, y⁆ * ExteriorAlgebra.ι A x = 0 ∧
      ExteriorAlgebra.ι A ⁅x, y⁆ * ExteriorAlgebra.ι A y = 0 := by
  refine ⟨?_, ?_⟩
  · have h := exterior_obstruction_of_isTransposedGerstenhaber hTG x y x
    simpa [lie_self] using h
  · have h := exterior_obstruction_of_isTransposedGerstenhaber hTG x y y
    simpa [lie_self] using h

end LowDegreeObstructions

section ExteriorAnnihilatorSharpness

variable {A L : Type*} [CommRing A] [LieRing L] [Module A L]

/-- **Exterior-annihilator vanishing criterion**: if `L` is exteriorly nondegenerate over `A`,
any commutator `⁅x, y⁆` belonging to `ExteriorAlgebra.exteriorAnnihilator A L` vanishes. -/
theorem lie_eq_zero_of_mem_exteriorAnnihilator
    (hnd : ExteriorAlgebra.IsExteriorlyNondegenerate A L) {x y : L}
    (hmem : ⁅x, y⁆ ∈ ExteriorAlgebra.exteriorAnnihilator A L) :
    ⁅x, y⁆ = 0 :=
  (ExteriorAlgebra.isExteriorlyNondegenerate_iff A L).mp hnd ⁅x, y⁆
    (ExteriorAlgebra.mem_exteriorAnnihilator_iff.mp hmem)

/-- **Sharpness of the degree-`1` exterior obstruction**: whenever every commutator `⁅u, v⁆`
lies in `ExteriorAlgebra.exteriorAnnihilator A L`, the degree-`1` exterior obstruction
`ι A ⁅z, y⁆ * ι A x + ι A ⁅x, z⁆ * ι A y` vanishes identically for all `x, y, z : L`. -/
theorem exterior_obstruction_vanishes_of_commutator_le_exteriorAnnihilator
    (hcomm : ∀ u v : L, ⁅u, v⁆ ∈ ExteriorAlgebra.exteriorAnnihilator A L) (x y z : L) :
    ExteriorAlgebra.ι A ⁅z, y⁆ * ExteriorAlgebra.ι A x +
      ExteriorAlgebra.ι A ⁅x, z⁆ * ExteriorAlgebra.ι A y = 0 := by
  rw [ExteriorAlgebra.mem_exteriorAnnihilator_iff.mp (hcomm z y) x,
    ExteriorAlgebra.mem_exteriorAnnihilator_iff.mp (hcomm x z) y, add_zero]

end ExteriorAnnihilatorSharpness

section FieldCase

/-- **Field case (`A = R = K`, proved purely from the degree-`1` obstruction)**: for any Lie
algebra `L` over a field `K`, if `(ExteriorAlgebra K L, ∧, [·, ·]_SR)` is transposed
Gerstenhaber (or merely satisfies `ι K ⁅x, y⁆ * ι K x = 0` and
`ι K ⁅x, y⁆ * ι K y = 0`), then `⁅x, y⁆ = 0` for all `x, y : L`. -/
theorem lie_eq_zero_of_isTransposedGerstenhaber_field {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L]
    (hTG : TauCeti.IsTransposedGerstenhaber
      (TauCeti.exteriorIntGradingR K K (LieRinehartAlgebra.Trivial K L))
      (schoutenRinehartBracket K K (LieRinehartAlgebra.Trivial K L)))
    (x y : L) : ⁅x, y⁆ = 0 := by
  let tx : LieRinehartAlgebra.Trivial K L := ⟨x⟩
  let ty : LieRinehartAlgebra.Trivial K L := ⟨y⟩
  obtain ⟨hx0, hy0⟩ := lie_mul_ι_eq_zero_of_isTransposedGerstenhaber hTG tx ty
  by_cases hli : LinearIndependent K ![x, y]
  · have hli' : LinearIndependent K ![tx, ty] := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro g hg i
      refine hli g ?_ i
      rw [Fin.sum_univ_two] at hg ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg ⊢
      have hg' : g 0 • x + g 1 • y = 0 := congrArg LieRinehartAlgebra.Trivial.toLie hg
      simpa using hg'
    have hx_li : LinearIndependent K (fun _ : Fin 1 ↦ tx) :=
      hli'.comp (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun a b _ ↦ Subsingleton.elim a b)
    have hy_li : LinearIndependent K (fun _ : Fin 1 ↦ ty) :=
      hli'.comp (fun _ : Fin 1 ↦ (1 : Fin 2)) (fun a b _ ↦ Subsingleton.elim a b)
    set ω : LieRinehartAlgebra.Trivial K L := ⁅tx, ty⁆
    have hωx : ω ∈ Submodule.span K (Set.range (fun _ : Fin 1 ↦ tx)) := by
      rw [TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hx_li ω]
      change ExteriorAlgebra.ι K ω *
          ExteriorAlgebra.ιMulti K 1 (fun _ : Fin 1 ↦ tx) = 0
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      simpa using hx0
    have hωy : ω ∈ Submodule.span K (Set.range (fun _ : Fin 1 ↦ ty)) := by
      rw [TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hy_li ω]
      change ExteriorAlgebra.ι K ω *
          ExteriorAlgebra.ιMulti K 1 (fun _ : Fin 1 ↦ ty) = 0
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      simpa using hy0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by simpa [Set.range_const] using hωx)
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (by simpa [Set.range_const] using hωy)
    have hcomb : c • tx + (-d) • ty = 0 := by
      rw [hc, neg_smul, hd, add_neg_cancel]
    have hc0 : c = 0 := (Fintype.linearIndependent_iff.mp hli') ![c, -d]
      (by simpa [Fin.sum_univ_two] using hcomb) 0
    have hω0 : ω = 0 := by rw [← hc, hc0, zero_smul]
    exact congrArg LieRinehartAlgebra.Trivial.toLie hω0
  · rw [Fintype.linearIndependent_iff] at hli
    push Not at hli
    obtain ⟨g, hg, i, hgi⟩ := hli
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
    fin_cases i
    · have hgi0 : g 0 ≠ 0 := hgi
      have hx_eq : x = -((g 0)⁻¹ • (g 1 • y)) := by
        have h1 : g 0 • x = -(g 1 • y) := eq_neg_of_add_eq_zero_left hg
        have h2 := congrArg ((g 0)⁻¹ • ·) h1
        rwa [smul_smul, inv_mul_cancel₀ hgi0, one_smul, smul_neg] at h2
      rw [hx_eq, neg_lie, smul_lie, smul_lie, lie_self, smul_zero, smul_zero, neg_zero]
    · have hgi1 : g 1 ≠ 0 := hgi
      have hy_eq : y = -((g 1)⁻¹ • (g 0 • x)) := by
        have h1 : g 1 • y = -(g 0 • x) := eq_neg_of_add_eq_zero_right hg
        have h2 := congrArg ((g 1)⁻¹ • ·) h1
        rwa [smul_smul, inv_mul_cancel₀ hgi1, one_smul, smul_neg] at h2
      rw [hy_eq, lie_neg, lie_smul, lie_smul, lie_self, smul_zero, smul_zero, neg_zero]

/-- **Field case equivalence (`A = R = K`)**: for any Lie algebra `L` over a field `K` (viewed
as `LieRinehartAlgebra.Trivial K L`), `(ExteriorAlgebra K L, ∧, [·, ·]_SR)` is transposed
Gerstenhaber if and only if `L` is abelian (`IsLieAbelian L`). -/
theorem isTransposedGerstenhaber_schoutenRinehartBracket_field_iff {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] :
    TauCeti.IsTransposedGerstenhaber
        (TauCeti.exteriorIntGradingR K K (LieRinehartAlgebra.Trivial K L))
        (schoutenRinehartBracket K K (LieRinehartAlgebra.Trivial K L)) ↔
      IsLieAbelian L := by
  constructor
  · intro hTG
    exact ⟨fun x y ↦ lie_eq_zero_of_isTransposedGerstenhaber_field hTG x y⟩
  · intro hAb
    rw [schoutenRinehartBracket_trivial_eq_zero K L]
    exact TauCeti.isTransposedGerstenhaber_zero _

end FieldCase

end LieRinehartAlgebra

/-! ### 4. Gauge Lie–Rinehart rigidity and `[Nontrivial R]` separation witnesses -/

namespace AtiyahDerivation

section GaugeRigidity

variable {R A E : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]

/-- Every Atiyah derivation with zero symbol comes from `ofEndA : Module.End A E →ₗ[A] _`; in
particular, if every `D : AtiyahDerivation R A E` has `D.symbol = 0`, then `ofEndA` is
surjective (`𝔇(E) = End_A(E)`). -/
theorem ofEndA_surjective_of_forall_symbol_eq_zero
    (hsym : ∀ D : AtiyahDerivation R A E, D.symbol = 0) :
    Function.Surjective (ofEndA (R := R) (A := A) (E := E)) := by
  intro D
  refine ⟨{ toFun := D
            map_add' := D.map_add
            map_smul' := fun a e ↦ by
              simp [D.leibniz, hsym D] }, ?_⟩
  exact AtiyahDerivation.ext (fun _ ↦ rfl) (fun a ↦ by simp [hsym D])

/-- **Gauge Lie–Rinehart rigidity**: for any `(R, A)`-module `E`, the Schouten–Rinehart bracket
on `ExteriorAlgebra A (AtiyahDerivation R A E)` is transposed Gerstenhaber if and only if
every `D : AtiyahDerivation R A E` has `D.symbol = 0` and `Module.End A E` is commutative. -/
theorem isTransposedGerstenhaber_atiyah_iff :
    TauCeti.IsTransposedGerstenhaber
        (TauCeti.exteriorIntGradingR R A (AtiyahDerivation R A E))
        (LieRinehartAlgebra.schoutenRinehartBracket R A (AtiyahDerivation R A E)) ↔
      (∀ D : AtiyahDerivation R A E, D.symbol = 0) ∧
        ∀ φ ψ : Module.End A E, φ * ψ = ψ * φ := by
  rw [LieRinehartAlgebra.isTransposedGerstenhaber_schoutenRinehartBracket_iff]
  constructor
  · rintro ⟨hanc, hbr⟩
    refine ⟨fun D ↦ Derivation.ext fun a ↦ hanc D a, fun φ ψ ↦ ?_⟩
    ext e
    have h := congrArg (· e) (hbr (ofEndA (R := R) φ) (ofEndA (R := R) ψ))
    exact sub_eq_zero.mp h
  · rintro ⟨hsym, hcomm⟩
    refine ⟨fun D a ↦ by simp [hsym D], fun D₁ D₂ ↦ ?_⟩
    obtain ⟨φ, rfl⟩ := ofEndA_surjective_of_forall_symbol_eq_zero hsym D₁
    obtain ⟨ψ, rfl⟩ := ofEndA_surjective_of_forall_symbol_eq_zero hsym D₂
    exact AtiyahDerivation.ext
      (fun e ↦ sub_eq_zero.mpr (LinearMap.congr_fun (hcomm φ ψ) e))
      (fun _ ↦ by simp)

end GaugeRigidity

section GaugeFreeWitnesses

/-- **Non-rigidity on rank-`n` free modules (`n ≥ 2`)**: for any nontrivial commutative
`R`-algebra `A` and `2 ≤ n`, `ExteriorAlgebra A (AtiyahDerivation R A (Fin n → A))` is never
transposed Gerstenhaber under `schoutenRinehartBracket`. -/
theorem not_isTransposedGerstenhaber_atiyah_fin (R A : Type*) [CommRing R] [CommRing A]
    [Nontrivial A] [Algebra R A] {n : ℕ} (hn : 2 ≤ n) :
    ¬ TauCeti.IsTransposedGerstenhaber
        (TauCeti.exteriorIntGradingR R A (AtiyahDerivation R A (Fin n → A)))
        (LieRinehartAlgebra.schoutenRinehartBracket R A (AtiyahDerivation R A (Fin n → A))) := by
  rw [isTransposedGerstenhaber_atiyah_iff]
  rintro ⟨_, hcomm⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let e₀₁ : Module.End A (Fin n → A) :=
    (LinearMap.single A (fun _ : Fin n ↦ A) i₀).comp (LinearMap.proj i₁)
  let e₁₀ : Module.End A (Fin n → A) :=
    (LinearMap.single A (fun _ : Fin n ↦ A) i₁).comp (LinearMap.proj i₀)
  have h := congrArg (· i₀)
    (LinearMap.congr_fun (hcomm e₀₁ e₁₀) (Pi.single i₀ (1 : A)))
  simp only [mul_apply_eq_comp, e₀₁, e₁₀, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
    Pi.single_eq_of_ne hne.symm] at h
  exact one_ne_zero h

/-- **`[Nontrivial R]` witness for the gauge Schouten–Rinehart bracket**: over any nontrivial
commutative ring `R`, `schoutenRinehartBracket R R (AtiyahDerivation R R (Fin 2 → R)) ≠ 0`. -/
theorem schoutenRinehartBracket_atiyah_fin_two_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    LieRinehartAlgebra.schoutenRinehartBracket R R (AtiyahDerivation R R (Fin 2 → R)) ≠ 0 := by
  intro h0
  apply not_isTransposedGerstenhaber_atiyah_fin R R (le_refl 2)
  rw [h0]
  exact TauCeti.isTransposedGerstenhaber_zero _

end GaugeFreeWitnesses

end AtiyahDerivation
