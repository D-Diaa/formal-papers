/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.JetBundle.PdeSymmetry
public import Mathlib.Algebra.Lie.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-!
# Lie Algebra of Smooth Scalar PDE Point Vector Fields and Coordinate Prolongations

Canonical real Lie algebra `Manifold.SmoothScalarPdeVectorField` of `C^∞` scalar PDE point vector
fields on `(Fin p → ℝ) × ℝ`, its faithful linear embedding into `Manifold.ScalarPdeVectorField`,
canonical symmetry generators (`coordTrans`, `fieldTrans`, `fieldScale`) and their Lie brackets,
global `C^2` Clairaut symmetry lemmas for `indepPartial` and `depPartial`, and explicit coordinate
expansions for first- and second-order Olver prolongations of smooth point vector fields.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Manifold.SmoothScalarPdeVectorField`, `Manifold.SmoothScalarPdeVectorField.ofSmooth`,
  `Manifold.SmoothScalarPdeVectorField.coeLinearMap`.
- `Manifold.SmoothScalarPdeVectorField.coordTrans`,
  `Manifold.SmoothScalarPdeVectorField.fieldTrans`,
  `Manifold.SmoothScalarPdeVectorField.fieldScale`.

## Main results

- `Manifold.SmoothScalarPdeVectorField.instLieRing`,
  `Manifold.SmoothScalarPdeVectorField.instLieAlgebra`,
  `Manifold.SmoothScalarPdeVectorField.coeLinearMap_injective`.
- `Manifold.SmoothScalarPdeVectorField.bracket_coordTrans_coordTrans`,
  `Manifold.SmoothScalarPdeVectorField.bracket_coordTrans_fieldTrans`,
  `Manifold.SmoothScalarPdeVectorField.bracket_coordTrans_fieldScale`,
  `Manifold.SmoothScalarPdeVectorField.bracket_fieldTrans_fieldScale`.
- `Manifold.indepPartial_comm_of_contDiff`,
  `Manifold.indepPartial_depPartial_comm_of_contDiff`,
  `Manifold.pdeTotalDeriv2_pdeTotalDeriv1_eq_coord`.
- `Manifold.SmoothScalarPdeVectorField.prolong1_eq_coord`,
  `Manifold.SmoothScalarPdeVectorField.prolong2_eq_coord`,
  `Manifold.SmoothScalarPdeVectorField.prolong1_of_u1_eq_zero`,
  `Manifold.SmoothScalarPdeVectorField.prolong2_of_u1_u2_eq_zero`,
  `Manifold.SmoothScalarPdeVectorField.prolong1_eq_zero_of_zero`,
  `Manifold.SmoothScalarPdeVectorField.prolong2_eq_zero_of_zero`.

## References

- Peter J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Graduate Texts
  in Mathematics 107, Springer-Verlag, New York, 1993. doi:10.1007/978-1-4612-4350-2
- David J. Saunders, *The Geometry of Jet Bundles*, Cambridge University Press, 1989.
  doi:10.1017/cbo9780511526411
- John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2012. doi:10.1007/978-1-4419-9982-5
- Iosif S. Krasil'shchik and Alexandre M. Vinogradov, *Nonlocal trends in the geometry of
  differential equations: Symmetries, conservation laws, and Bäcklund transformations*, Acta
  Applicandae Mathematicae **15** (1989), 161–209. doi:10.1007/bf00131935

## Tags

jet bundle, Lie point symmetry, smooth vector field, Olver prolongation, Clairaut symmetry
-/

public section

open Filter Topology
open ContinuousLinearMap (comp_apply proj_apply coe_fst' coe_snd')
open scoped ContDiff

namespace Manifold

/-! ### 1. Lie algebra of smooth scalar PDE point vector fields -/

/-- A smooth (`C^∞`) scalar PDE point vector field `∑ i, ξ^i(z, u) ∂_{z^i} + η(z, u) ∂_u` on
`(Fin p → ℝ) × ℝ`. -/
@[ext] structure SmoothScalarPdeVectorField (p : ℕ) extends ScalarPdeVectorField p where
  /-- Smoothness (`C^∞`) of the underlying scalar PDE point vector field on `ℝ^p × ℝ`. -/
  isSmooth : toScalarPdeVectorField.IsSmooth

namespace SmoothScalarPdeVectorField
variable {p : ℕ}

instance instCoeScalarPdeVectorField :
    Coe (SmoothScalarPdeVectorField p) (ScalarPdeVectorField p) :=
  ⟨SmoothScalarPdeVectorField.toScalarPdeVectorField⟩

/-- Two smooth scalar PDE point vector fields are equal if their underlying
`ScalarPdeVectorField p` values are equal. -/
theorem ext_toScalarPdeVectorField {X Y : SmoothScalarPdeVectorField p}
    (h : X.toScalarPdeVectorField = Y.toScalarPdeVectorField) : X = Y :=
  SmoothScalarPdeVectorField.ext
    (congrArg ScalarPdeVectorField.xi h) (congrArg ScalarPdeVectorField.eta h)

/-- Injectivity of the forgetful map from `SmoothScalarPdeVectorField p` to
`ScalarPdeVectorField p`. -/
theorem toScalarPdeVectorField_injective :
    Function.Injective (toScalarPdeVectorField :
      SmoothScalarPdeVectorField p → ScalarPdeVectorField p) :=
  fun _ _ h ↦ ext_toScalarPdeVectorField h

/-- Construct a `SmoothScalarPdeVectorField p` from a smooth `ScalarPdeVectorField p`. -/
@[expose] def ofSmooth (X : ScalarPdeVectorField p) (hX : X.IsSmooth) :
    SmoothScalarPdeVectorField p :=
  ⟨X, hX⟩

instance instZero : Zero (SmoothScalarPdeVectorField p) :=
  ⟨⟨0, ScalarPdeVectorField.isSmooth_zero⟩⟩

instance instAdd : Add (SmoothScalarPdeVectorField p) :=
  ⟨fun X Y ↦ ⟨X.toScalarPdeVectorField + Y.toScalarPdeVectorField, X.isSmooth.add Y.isSmooth⟩⟩

instance instNeg : Neg (SmoothScalarPdeVectorField p) :=
  ⟨fun X ↦ ⟨-X.toScalarPdeVectorField, X.isSmooth.neg⟩⟩

instance instSub : Sub (SmoothScalarPdeVectorField p) :=
  ⟨fun X Y ↦ ⟨X.toScalarPdeVectorField - Y.toScalarPdeVectorField, X.isSmooth.sub Y.isSmooth⟩⟩

instance instSMul : SMul ℝ (SmoothScalarPdeVectorField p) :=
  ⟨fun c X ↦ ⟨c • X.toScalarPdeVectorField, X.isSmooth.smul c⟩⟩

section AlgebraicSimp
variable (c : ℝ) (X Y : SmoothScalarPdeVectorField p) (z : Fin p → ℝ) (u : ℝ)

/-- Underlying field of `ofSmooth`. -/
@[simp] lemma toScalarPdeVectorField_ofSmooth (W : ScalarPdeVectorField p) (hW : W.IsSmooth) :
    (ofSmooth W hW).toScalarPdeVectorField = W := rfl

/-- Underlying field of `0`. -/
@[simp] lemma toScalarPdeVectorField_zero :
    (0 : SmoothScalarPdeVectorField p).toScalarPdeVectorField = 0 := rfl

/-- Underlying field of `X + Y`. -/
@[simp] lemma toScalarPdeVectorField_add :
    (X + Y).toScalarPdeVectorField = X.toScalarPdeVectorField + Y.toScalarPdeVectorField := rfl

/-- Underlying field of `-X`. -/
@[simp] lemma toScalarPdeVectorField_neg :
    (-X).toScalarPdeVectorField = -X.toScalarPdeVectorField := rfl

/-- Underlying field of `X - Y`. -/
@[simp] lemma toScalarPdeVectorField_sub :
    (X - Y).toScalarPdeVectorField = X.toScalarPdeVectorField - Y.toScalarPdeVectorField := rfl

/-- Underlying field of `c • X`. -/
@[simp] lemma toScalarPdeVectorField_smul :
    (c • X).toScalarPdeVectorField = c • X.toScalarPdeVectorField := rfl

/-- Independent-coordinate component of the zero smooth vector field. -/
lemma zero_xi : (0 : SmoothScalarPdeVectorField p).xi z u = 0 := rfl

/-- Dependent-coordinate component of the zero smooth vector field. -/
lemma zero_eta : (0 : SmoothScalarPdeVectorField p).eta z u = 0 := rfl

/-- Independent-coordinate component of a sum of smooth vector fields. -/
lemma add_xi : (X + Y).xi z u = X.xi z u + Y.xi z u := rfl

/-- Dependent-coordinate component of a sum of smooth vector fields. -/
lemma add_eta : (X + Y).eta z u = X.eta z u + Y.eta z u := rfl

/-- Independent-coordinate component of the negation of a smooth vector field. -/
lemma neg_xi : (-X).xi z u = -X.xi z u := rfl

/-- Dependent-coordinate component of the negation of a smooth vector field. -/
lemma neg_eta : (-X).eta z u = -X.eta z u := rfl

/-- Independent-coordinate component of a difference of smooth vector fields. -/
lemma sub_xi : (X - Y).xi z u = X.xi z u - Y.xi z u := rfl

/-- Dependent-coordinate component of a difference of smooth vector fields. -/
lemma sub_eta : (X - Y).eta z u = X.eta z u - Y.eta z u := rfl

/-- Independent-coordinate component of a scalar multiple of a smooth vector field. -/
lemma smul_xi : (c • X).xi z u = c • X.xi z u := rfl

/-- Dependent-coordinate component of a scalar multiple of a smooth vector field. -/
lemma smul_eta : (c • X).eta z u = c * X.eta z u := rfl

end AlgebraicSimp

/-- Pointwise abelian group structure on `SmoothScalarPdeVectorField p`. -/
instance instAddCommGroup : AddCommGroup (SmoothScalarPdeVectorField p) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Pointwise `ℝ`-vector space structure on `SmoothScalarPdeVectorField p`. -/
instance instModule : Module ℝ (SmoothScalarPdeVectorField p) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Lie bracket `[X, Y]` on `SmoothScalarPdeVectorField p`. -/
noncomputable instance instBracket :
    Bracket (SmoothScalarPdeVectorField p) (SmoothScalarPdeVectorField p) :=
  ⟨fun X Y ↦ ⟨X.toScalarPdeVectorField.lieBracket Y.toScalarPdeVectorField,
    X.isSmooth.lieBracket Y.isSmooth⟩⟩

/-- Underlying scalar PDE vector field of the Lie bracket `⁅X, Y⁆`. -/
@[simp] lemma toScalarPdeVectorField_bracket (X Y : SmoothScalarPdeVectorField p) :
    ⁅X, Y⁆.toScalarPdeVectorField =
      X.toScalarPdeVectorField.lieBracket Y.toScalarPdeVectorField := rfl

/-- Independent-coordinate component of `⁅X, Y⁆`. -/
lemma bracket_xi (X Y : SmoothScalarPdeVectorField p) (z : Fin p → ℝ) (u : ℝ) (i : Fin p) :
    ⁅X, Y⁆.xi z u i =
      X.toScalarPdeVectorField.actionBase (fun q ↦ Y.xi q.1 q.2 i) z u -
        Y.toScalarPdeVectorField.actionBase (fun q ↦ X.xi q.1 q.2 i) z u :=
  ScalarPdeVectorField.lieBracket_xi X.toScalarPdeVectorField Y.toScalarPdeVectorField z u i

/-- Dependent-coordinate component of `⁅X, Y⁆`. -/
lemma bracket_eta (X Y : SmoothScalarPdeVectorField p) (z : Fin p → ℝ) (u : ℝ) :
    ⁅X, Y⁆.eta z u =
      X.toScalarPdeVectorField.actionBase (fun q ↦ Y.eta q.1 q.2) z u -
        Y.toScalarPdeVectorField.actionBase (fun q ↦ X.eta q.1 q.2) z u :=
  ScalarPdeVectorField.lieBracket_eta X.toScalarPdeVectorField Y.toScalarPdeVectorField z u

/-- Left scalar linearity of the Lie bracket on `SmoothScalarPdeVectorField p`. -/
lemma smul_bracket (c : ℝ) (X Y : SmoothScalarPdeVectorField p) :
    ⁅c • X, Y⁆ = c • ⁅X, Y⁆ :=
  ext_toScalarPdeVectorField <|
    ScalarPdeVectorField.lieBracket_smul_left c
      X.toScalarPdeVectorField Y.toScalarPdeVectorField

private lemma differentiable_xi_coord (X : SmoothScalarPdeVectorField p) (i : Fin p) :
    Differentiable ℝ (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 i) :=
  (X.isSmooth.contDiff_xi_coord i).differentiable (by simp)

private lemma differentiable_eta (X : SmoothScalarPdeVectorField p) :
    Differentiable ℝ (fun q : (Fin p → ℝ) × ℝ ↦ X.eta q.1 q.2) :=
  X.isSmooth.contDiff_eta.differentiable (by simp)

/-- Lie ring structure on `SmoothScalarPdeVectorField p`. -/
noncomputable instance instLieRing : LieRing (SmoothScalarPdeVectorField p) where
  add_lie X Y _ := by
    exact ext_toScalarPdeVectorField <|
      ScalarPdeVectorField.lieBracket_add_left
        (differentiable_xi_coord X) (differentiable_xi_coord Y)
        (differentiable_eta X) (differentiable_eta Y)
  lie_add _ Y Z := by
    exact ext_toScalarPdeVectorField <|
      ScalarPdeVectorField.lieBracket_add_right
        (differentiable_xi_coord Y) (differentiable_xi_coord Z)
        (differentiable_eta Y) (differentiable_eta Z)
  lie_self X := ext_toScalarPdeVectorField <|
    ScalarPdeVectorField.lieBracket_self X.toScalarPdeVectorField
  leibniz_lie X Y Z := by
    apply ext_toScalarPdeVectorField
    simp only [toScalarPdeVectorField_bracket, toScalarPdeVectorField_add]
    have hjac := ScalarPdeVectorField.lieBracket_jacobi X.isSmooth Y.isSmooth Z.isSmooth
    have h1 : Z.toScalarPdeVectorField.lieBracket
        (X.toScalarPdeVectorField.lieBracket Y.toScalarPdeVectorField) =
        -((X.toScalarPdeVectorField.lieBracket Y.toScalarPdeVectorField).lieBracket
          Z.toScalarPdeVectorField) :=
      ScalarPdeVectorField.lieBracket_skew _ _
    have h2 : Y.toScalarPdeVectorField.lieBracket
        (Z.toScalarPdeVectorField.lieBracket X.toScalarPdeVectorField) =
        -(Y.toScalarPdeVectorField.lieBracket
          (X.toScalarPdeVectorField.lieBracket Z.toScalarPdeVectorField)) := by
      rw [ScalarPdeVectorField.lieBracket_skew Z.toScalarPdeVectorField X.toScalarPdeVectorField,
        ← neg_one_smul ℝ (X.toScalarPdeVectorField.lieBracket Z.toScalarPdeVectorField),
        ScalarPdeVectorField.lieBracket_smul_right, neg_one_smul]
    rw [h1, h2] at hjac
    exact eq_of_sub_eq_zero (by rw [← hjac]; abel)

/-- Real Lie algebra structure on `SmoothScalarPdeVectorField p`. -/
noncomputable instance instLieAlgebra : LieAlgebra ℝ (SmoothScalarPdeVectorField p) where
  lie_smul c X Y := ext_toScalarPdeVectorField <|
    ScalarPdeVectorField.lieBracket_smul_right c
      X.toScalarPdeVectorField Y.toScalarPdeVectorField

/-- Canonical `ℝ`-linear embedding `SmoothScalarPdeVectorField p →ₗ[ℝ] ScalarPdeVectorField p`. -/
@[expose] def coeLinearMap (p : ℕ) : SmoothScalarPdeVectorField p →ₗ[ℝ] ScalarPdeVectorField p where
  toFun := toScalarPdeVectorField
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of the canonical linear embedding `coeLinearMap p`. -/
@[simp] lemma coeLinearMap_apply (X : SmoothScalarPdeVectorField p) :
    coeLinearMap p X = X.toScalarPdeVectorField := rfl

/-- The linear embedding `coeLinearMap p` is injective. -/
theorem coeLinearMap_injective (p : ℕ) : Function.Injective (coeLinearMap p) :=
  toScalarPdeVectorField_injective

/-! ### 2. Canonical smooth generators and commutation relations -/

/-- Smooth independent-coordinate translation generator `∂_{z^i}`. -/
@[expose] def coordTrans (i : Fin p) : SmoothScalarPdeVectorField p :=
  ⟨ScalarPdeVectorField.coordTrans i, ScalarPdeVectorField.isSmooth_coordTrans i⟩

/-- Smooth dependent-field translation generator `∂_u`. -/
@[expose] def fieldTrans (p : ℕ) : SmoothScalarPdeVectorField p :=
  ⟨ScalarPdeVectorField.fieldTrans p, ScalarPdeVectorField.isSmooth_fieldTrans⟩

/-- Smooth dependent-field scaling generator `u ∂_u`. -/
@[expose] def fieldScale (p : ℕ) : SmoothScalarPdeVectorField p :=
  ⟨ScalarPdeVectorField.fieldScale p, ScalarPdeVectorField.isSmooth_fieldScale⟩

section GeneratorSimp
variable (i : Fin p) (z : Fin p → ℝ) (u : ℝ)

/-- Underlying field of `coordTrans i`. -/
@[simp] lemma toScalarPdeVectorField_coordTrans :
    (coordTrans i).toScalarPdeVectorField = ScalarPdeVectorField.coordTrans i := rfl

/-- Underlying field of `fieldTrans p`. -/
@[simp] lemma toScalarPdeVectorField_fieldTrans :
    (fieldTrans p).toScalarPdeVectorField = ScalarPdeVectorField.fieldTrans p := rfl

/-- Underlying field of `fieldScale p`. -/
@[simp] lemma toScalarPdeVectorField_fieldScale :
    (fieldScale p).toScalarPdeVectorField = ScalarPdeVectorField.fieldScale p := rfl

/-- Independent-coordinate component of `coordTrans i`. -/
lemma coordTrans_xi : (coordTrans i).xi z u = Pi.single i 1 := rfl

/-- Dependent-coordinate component of `coordTrans i`. -/
lemma coordTrans_eta : (coordTrans i).eta z u = 0 := rfl

/-- Independent-coordinate component of `fieldTrans p`. -/
lemma fieldTrans_xi : (fieldTrans p).xi z u = 0 := rfl

/-- Dependent-coordinate component of `fieldTrans p`. -/
lemma fieldTrans_eta : (fieldTrans p).eta z u = 1 := rfl

/-- Independent-coordinate component of `fieldScale p`. -/
lemma fieldScale_xi : (fieldScale p).xi z u = 0 := rfl

/-- Dependent-coordinate component of `fieldScale p`. -/
lemma fieldScale_eta : (fieldScale p).eta z u = u := rfl

end GeneratorSimp

/-- Coordinate translations pairwise commute: `[∂_{z^i}, ∂_{z^j}] = 0`. -/
@[simp] theorem bracket_coordTrans_coordTrans (i j : Fin p) :
    ⁅coordTrans i, coordTrans j⁆ = 0 := by
  ext z u k <;> simp

/-- Coordinate translations commute with dependent-field translation: `[∂_{z^i}, ∂_u] = 0`. -/
@[simp] theorem bracket_coordTrans_fieldTrans (i : Fin p) :
    ⁅coordTrans i, fieldTrans p⁆ = 0 := by
  ext z u k <;> simp

/-- Coordinate translations commute with dependent-field scaling: `[∂_{z^i}, u ∂_u] = 0`. -/
@[simp] theorem bracket_coordTrans_fieldScale (i : Fin p) :
    ⁅coordTrans i, fieldScale p⁆ = 0 := by
  ext z u k
  · simp
  · simp [ScalarPdeVectorField.actionBase_eq_coord_sum (ScalarPdeVectorField.coordTrans i)
      ((contDiff_snd (n := ∞) (E := Fin p → ℝ) (F := ℝ)).differentiable (by simp) (z, u))]

/-- Commutator of dependent-field translation and scaling: `[∂_u, u ∂_u] = ∂_u`. -/
@[simp] theorem bracket_fieldTrans_fieldScale (p : ℕ) :
    ⁅fieldTrans p, fieldScale p⁆ = fieldTrans p := by
  ext z u k
  · simp
  · simp [ScalarPdeVectorField.actionBase_eq_coord_sum (ScalarPdeVectorField.fieldTrans p)
      ((contDiff_snd (n := ∞) (E := Fin p → ℝ) (F := ℝ)).differentiable (by simp) (z, u))]

end SmoothScalarPdeVectorField

/-! ### 3. Global `C^2` Clairaut symmetry and iterated total-derivative coordinate lemmas -/

section SmoothCalculus
variable {p : ℕ}

/-- **Clairaut's symmetry theorem** for two independent-coordinate partials of a globally `C^2`
base function `F : (Fin p → ℝ) × ℝ → ℝ`. -/
theorem indepPartial_comm_of_contDiff (i j : Fin p) {F : (Fin p → ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (z : Fin p → ℝ) (u : ℝ) :
    indepPartial i (fun q ↦ indepPartial j F q.1 q.2) z u =
      indepPartial j (fun q ↦ indepPartial i F q.1 q.2) z u :=
  indepPartial_comm i j (hF.contDiffAt (x := (z, u)))

/-- **Clairaut's symmetry theorem** commuting `indepPartial` and `depPartial` for a globally `C^2`
base function `F : (Fin p → ℝ) × ℝ → ℝ`. -/
theorem indepPartial_depPartial_comm_of_contDiff (i : Fin p) {F : (Fin p → ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (z : Fin p → ℝ) (u : ℝ) :
    indepPartial i (fun q ↦ depPartial F q.1 q.2) z u =
      depPartial (fun q ↦ indepPartial i F q.1 q.2) z u :=
  indepPartial_depPartial_comm i (hF.contDiffAt (x := (z, u)))

/-- Smooth (`C^∞`) specialization of `indepPartial_comm_of_contDiff`. -/
theorem indepPartial_comm_of_smooth (i j : Fin p) {F : (Fin p → ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (z : Fin p → ℝ) (u : ℝ) :
    indepPartial i (fun q ↦ indepPartial j F q.1 q.2) z u =
      indepPartial j (fun q ↦ indepPartial i F q.1 q.2) z u :=
  indepPartial_comm_of_contDiff i j (hF.of_le (by simp)) z u

/-- Smooth (`C^∞`) specialization of `indepPartial_depPartial_comm_of_contDiff`. -/
theorem indepPartial_depPartial_comm_of_smooth (i : Fin p) {F : (Fin p → ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (z : Fin p → ℝ) (u : ℝ) :
    indepPartial i (fun q ↦ depPartial F q.1 q.2) z u =
      depPartial (fun q ↦ indepPartial i F q.1 q.2) z u :=
  indepPartial_depPartial_comm_of_contDiff i (hF.of_le (by simp)) z u

private abbrev j1ProjBase (p : ℕ) : ScalarJet1 p →L[ℝ] ((Fin p → ℝ) × ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin p → ℝ) _).prod
    ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin p → ℝ) _))

private abbrev j1ProjU1 {p : ℕ} (i : Fin p) : ScalarJet1 p →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin p → ℝ) _))

/-- Second-order total derivative of a base function `A(z, u)` equals `D_i^{(1)} A`. -/
theorem pdeTotalDeriv2_base_only (i : Fin p) {A : (Fin p → ℝ) × ℝ → ℝ}
    {z : Fin p → ℝ} {u : ℝ} (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ)
    (hA : DifferentiableAt ℝ A (z, u)) :
    pdeTotalDeriv2 i (fun q : ScalarJet1 p ↦ A (q.1, q.2.1)) z u u₁ u₂ =
      indepPartial i A z u + u₁ i * depPartial A z u := by
  have hc : HasFDerivAt (fun q : ScalarJet1 p ↦ A (q.1, q.2.1))
      ((fderiv ℝ A (z, u)).comp (j1ProjBase p)) (z, u, u₁) :=
    hA.hasFDerivAt.comp (z, u, u₁) (j1ProjBase p).hasFDerivAt
  rw [pdeTotalDeriv2_def, hc.fderiv, comp_apply]
  have harg : j1ProjBase p (Pi.single i 1, u₁ i, u₂ i) = (Pi.single i 1, u₁ i) := by
    ext <;> simp
  rw [harg, ← pdeTotalDeriv1_def, pdeTotalDeriv1_eq_coord i hA]

private lemma differentiableAt_liftBase (A : (Fin p → ℝ) × ℝ → ℝ)
    {z : Fin p → ℝ} {u : ℝ} {u₁ : Fin p → ℝ} (hA : DifferentiableAt ℝ A (z, u)) :
    DifferentiableAt ℝ (fun q : ScalarJet1 p ↦ A (q.1, q.2.1)) (z, u, u₁) :=
  DifferentiableAt.comp (z, u, u₁) (g := A) (f := j1ProjBase p)
    hA (j1ProjBase p).differentiableAt

/-- Explicit coordinate expansion of the iterated total derivative `D_i^{(2)}(D_j^{(1)} F)` for
a smooth base function `F : (Fin p → ℝ) × ℝ → ℝ`. -/
theorem pdeTotalDeriv2_pdeTotalDeriv1_eq_coord (i j : Fin p)
    {F : (Fin p → ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ) :
    pdeTotalDeriv2 i (fun q : ScalarJet1 p ↦
        pdeTotalDeriv1 j F q.1 q.2.1 q.2.2) z u u₁ u₂ =
      indepPartial i (fun q : (Fin p → ℝ) × ℝ ↦ indepPartial j F q.1 q.2) z u +
        u₁ i * depPartial (fun q : (Fin p → ℝ) × ℝ ↦ indepPartial j F q.1 q.2) z u +
        u₁ j * indepPartial i (fun q : (Fin p → ℝ) × ℝ ↦ depPartial F q.1 q.2) z u +
        u₁ i * u₁ j * depPartial (fun q : (Fin p → ℝ) × ℝ ↦ depPartial F q.1 q.2) z u +
        u₂ i j * depPartial F z u := by
  -- Step 1: Smoothness of the coordinate partials and expansion of `D_j^{(1)} F` on `J^1`.
  have hFi : ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ indepPartial j F q.1 q.2) :=
    contDiff_indepPartial j hF
  have hFd : ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ depPartial F q.1 q.2) :=
    contDiff_depPartial hF
  have heq : (fun q : ScalarJet1 p ↦ pdeTotalDeriv1 j F q.1 q.2.1 q.2.2) =
      fun q ↦ indepPartial j F q.1 q.2.1 + q.2.2 j * depPartial F q.1 q.2.1 :=
    funext fun q ↦ pdeTotalDeriv1_eq_coord j (hF.differentiable (by simp) (q.1, q.2.1))
  -- Step 2: Differentiability and linearity of `D_i^{(2)}` over the two summands.
  have hd1 := differentiableAt_liftBase (fun r : (Fin p → ℝ) × ℝ ↦ indepPartial j F r.1 r.2)
    (u₁ := u₁) (hFi.differentiable (by simp) (z, u))
  have hd2Base := differentiableAt_liftBase (fun r : (Fin p → ℝ) × ℝ ↦ depPartial F r.1 r.2)
    (u₁ := u₁) (hFd.differentiable (by simp) (z, u))
  have hd2 : DifferentiableAt ℝ
      (fun q : ScalarJet1 p ↦ q.2.2 j * depPartial F q.1 q.2.1) (z, u, u₁) :=
    (j1ProjU1 j).differentiableAt.mul hd2Base
  rw [heq, pdeTotalDeriv2_add i hd1 hd2,
    pdeTotalDeriv2_base_only i u₁ u₂ (hFi.differentiable (by simp) (z, u))]
  -- Step 3: Leibniz rule on `u₁(j) * ∂_u F(z, u)` and collect terms.
  have hprod := (j1ProjU1 j).hasFDerivAt (x := (z, u, u₁)).fun_mul hd2Base.hasFDerivAt
  have hterm : pdeTotalDeriv2 i (fun q : ScalarJet1 p ↦ q.2.2 j * depPartial F q.1 q.2.1)
      z u u₁ u₂ =
      u₂ i j * depPartial F z u +
        u₁ j * (indepPartial i (fun q : (Fin p → ℝ) × ℝ ↦ depPartial F q.1 q.2) z u +
          u₁ i * depPartial (fun q : (Fin p → ℝ) × ℝ ↦ depPartial F q.1 q.2) z u) := by
    rw [pdeTotalDeriv2_def]
    change (fderiv ℝ (fun q : ScalarJet1 p ↦ (j1ProjU1 j) q * depPartial F q.1 q.2.1)
      (z, u, u₁)) (Pi.single i 1, u₁ i, u₂ i) = _
    rw [hprod.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, proj_apply, coe_snd',
      ← pdeTotalDeriv2_def]
    rw [pdeTotalDeriv2_base_only i u₁ u₂ (hFd.differentiable (by simp) (z, u))]
    ring
  rw [hterm]
  ring

end SmoothCalculus

/-! ### 4. Coordinate prolongation expansions for smooth scalar PDE vector fields -/

namespace SmoothScalarPdeVectorField
variable {p : ℕ}

private lemma pdeTotalDeriv1_xi_eq_coord (X : SmoothScalarPdeVectorField p) (i : Fin p)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (m : Fin p) :
    pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁ =
      indepPartial i (fun q ↦ X.xi q.1 q.2 m) z u +
        u₁ i * depPartial (fun q ↦ X.xi q.1 q.2 m) z u :=
  pdeTotalDeriv1_eq_coord i (differentiable_xi_coord X m (z, u))

private lemma pdeTotalDeriv2_pdeTotalDeriv1_xi_eq_coord (X : SmoothScalarPdeVectorField p)
    (i j : Fin p) (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ) (m : Fin p) :
    pdeTotalDeriv2 i (fun q : ScalarJet1 p ↦
        pdeTotalDeriv1 j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂ =
      indepPartial i (fun q ↦ indepPartial j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2) z u +
        u₁ i * depPartial (fun q ↦ indepPartial j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2) z u +
        u₁ j * indepPartial i (fun q ↦ depPartial (fun r ↦ X.xi r.1 r.2 m) q.1 q.2) z u +
        u₁ i * u₁ j *
          depPartial (fun q ↦ depPartial (fun r ↦ X.xi r.1 r.2 m) q.1 q.2) z u +
        u₂ i j * depPartial (fun r ↦ X.xi r.1 r.2 m) z u :=
  pdeTotalDeriv2_pdeTotalDeriv1_eq_coord i j (X.isSmooth.contDiff_xi_coord m) z u u₁ u₂

/-- Explicit coordinate formula for the first-order prolongation coefficient `X.prolong1` of a
smooth scalar PDE point vector field `X`. -/
theorem prolong1_eq_coord (X : SmoothScalarPdeVectorField p)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (i : Fin p) :
    X.prolong1 z u u₁ i =
      indepPartial i (fun q ↦ X.eta q.1 q.2) z u +
        u₁ i * depPartial (fun q ↦ X.eta q.1 q.2) z u -
        ∑ m : Fin p, u₁ m * (indepPartial i (fun q ↦ X.xi q.1 q.2 m) z u +
          u₁ i * depPartial (fun q ↦ X.xi q.1 q.2 m) z u) :=
  ScalarPdeVectorField.prolong1_eq_coord X.toScalarPdeVectorField i u₁
    (differentiable_eta X (z, u)) (fun m ↦ differentiable_xi_coord X m (z, u))

/-- Explicit coordinate expansion of the second-order prolongation coefficient `X.prolong2` of a
smooth scalar PDE point vector field `X` in terms of `indepPartial` and `depPartial` of `X.eta`
and `X.xi`. -/
theorem prolong2_eq_coord (X : SmoothScalarPdeVectorField p)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ) (i j : Fin p) :
    X.prolong2 z u u₁ u₂ i j =
      (indepPartial i (fun q ↦ indepPartial j (fun r ↦ X.eta r.1 r.2) q.1 q.2) z u +
        u₁ i * depPartial (fun q ↦ indepPartial j (fun r ↦ X.eta r.1 r.2) q.1 q.2) z u +
        u₁ j * indepPartial i (fun q ↦ depPartial (fun r ↦ X.eta r.1 r.2) q.1 q.2) z u +
        u₁ i * u₁ j * depPartial (fun q ↦ depPartial (fun r ↦ X.eta r.1 r.2) q.1 q.2) z u +
        u₂ i j * depPartial (fun r ↦ X.eta r.1 r.2) z u) -
      (∑ m : Fin p, u₂ i m * (indepPartial j (fun q ↦ X.xi q.1 q.2 m) z u +
        u₁ j * depPartial (fun q ↦ X.xi q.1 q.2 m) z u)) -
      (∑ m : Fin p, u₁ m *
        (indepPartial i (fun q ↦ indepPartial j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2) z u +
          u₁ i * depPartial (fun q ↦ indepPartial j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2) z u +
          u₁ j * indepPartial i (fun q ↦ depPartial (fun r ↦ X.xi r.1 r.2 m) q.1 q.2) z u +
          u₁ i * u₁ j *
            depPartial (fun q ↦ depPartial (fun r ↦ X.xi r.1 r.2 m) q.1 q.2) z u +
          u₂ i j * depPartial (fun r ↦ X.xi r.1 r.2 m) z u)) -
      ∑ m : Fin p, u₂ m j * (indepPartial i (fun q ↦ X.xi q.1 q.2 m) z u +
        u₁ i * depPartial (fun q ↦ X.xi q.1 q.2 m) z u) := by
  rw [X.isSmooth.prolong2_eq_totalDeriv z u u₁ u₂ i j,
    pdeTotalDeriv2_pdeTotalDeriv1_eq_coord i j X.isSmooth.contDiff_eta z u u₁ u₂]
  simp only [pdeTotalDeriv1_xi_eq_coord X j z u u₁, pdeTotalDeriv1_xi_eq_coord X i z u u₁,
    pdeTotalDeriv2_pdeTotalDeriv1_xi_eq_coord X i j z u u₁ u₂]

/-- Evaluation of `X.prolong1` at zero first-order jet coordinates `u₁ = 0`. -/
theorem prolong1_of_u1_eq_zero (X : SmoothScalarPdeVectorField p)
    (z : Fin p → ℝ) (u : ℝ) (i : Fin p) :
    X.prolong1 z u 0 i = indepPartial i (fun q ↦ X.eta q.1 q.2) z u := by
  rw [X.prolong1_eq_coord]; simp

/-- Evaluation of `X.prolong2` at zero first- and second-order jet coordinates `u₁ = 0, u₂ = 0`. -/
theorem prolong2_of_u1_u2_eq_zero (X : SmoothScalarPdeVectorField p)
    (z : Fin p → ℝ) (u : ℝ) (i j : Fin p) :
    X.prolong2 z u 0 0 i j =
      indepPartial i (fun q ↦ indepPartial j (fun r ↦ X.eta r.1 r.2) q.1 q.2) z u := by
  rw [X.prolong2_eq_coord]; simp

/-- Vanishing of `X.prolong1` at `u₁ = 0` when `∂_{z^i} η(z, u) = 0`. -/
theorem prolong1_eq_zero_of_zero (X : SmoothScalarPdeVectorField p)
    {z : Fin p → ℝ} {u : ℝ} {u₁ : Fin p → ℝ} {i : Fin p}
    (hu₁ : u₁ = 0) (hη : indepPartial i (fun q ↦ X.eta q.1 q.2) z u = 0) :
    X.prolong1 z u u₁ i = 0 := by
  subst hu₁; rw [X.prolong1_of_u1_eq_zero, hη]

/-- Vanishing of `X.prolong2` at `u₁ = 0, u₂ = 0` when `∂_{z^i} ∂_{z^j} η(z, u) = 0`. -/
theorem prolong2_eq_zero_of_zero (X : SmoothScalarPdeVectorField p)
    {z : Fin p → ℝ} {u : ℝ} {u₁ : Fin p → ℝ} {u₂ : Fin p → Fin p → ℝ} {i j : Fin p}
    (hu₁ : u₁ = 0) (hu₂ : u₂ = 0)
    (hη : indepPartial i (fun q ↦ indepPartial j (fun r ↦ X.eta r.1 r.2) q.1 q.2) z u = 0) :
    X.prolong2 z u u₁ u₂ i j = 0 := by
  subst hu₁ hu₂; rw [X.prolong2_of_u1_u2_eq_zero, hη]

end SmoothScalarPdeVectorField

end Manifold
