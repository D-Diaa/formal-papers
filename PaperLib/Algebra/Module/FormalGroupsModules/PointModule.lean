module

public import PaperLib.Algebra.Module.FormalGroupsModules.FormalModule

/-!
# Point Modules and $\mathfrak{a}$-Torsion Submodules of Formal $A$-Modules

This module equips the power-series, topologically nilpotent, and adic-ideal point groups of a
one-dimensional formal $A$-module `M : PaperLib.FormalGroup.FormalModule A F` with canonical global
`Module A` structures, proves $A$-linear functoriality of `PaperLib.FormalGroup.FormalModuleHom`
and `PaperLib.FormalGroup.FormalModuleIso`, identifies adic points of the additive formal
$R$-module with the ideal $I$ as an $R$-module, and develops $\mathfrak{a}$-torsion and $a$-torsion
$A$-submodules:

1. **Action ring homomorphisms and point $A$-module carriers**: `pointActionRingHom`,
   `topNilpotentPointActionRingHom`, and `idealPointActionRingHom` compose `M.action` with the
   evaluation ring homomorphisms from `PaperLib.Algebra.Module.FormalGroupsModules.Endomorphism`;
   the wrapper types `M.Point σ`, `M.TopNilpotentPoint B`, and `M.IdealPoint I` carry clash-free
   global `AddCommGroup` and `Module A` instances together with additive equivalences
   `toPointAddEquiv` to `F.Point σ`, `F.TopNilpotentPoint B`, and `F.idealPointSubgroup I`.
2. **Additive adic-ideal isomorphism**:
   `PaperLib.FormalGroup.FormalModule.additiveIdealPointLinearEquiv` refines
   `Ideal.additiveFormalGroupPointEquiv I` to an $R$-linear equivalence
   `(PaperLib.FormalGroup.FormalModule.additive R R).IdealPoint I ≃ₗ[R] I` for any adic ideal
   `I : Ideal B` of a complete Hausdorff linearly topologized `R`-algebra `B`.
3. **$A$-linear functoriality**: `PaperLib.FormalGroup.FormalModuleHom` induces $A$-linear maps
   `toPointLinearMap`, `toTopNilpotentPointLinearMap`, and `toIdealPointLinearMap`, and
   `PaperLib.FormalGroup.FormalModuleIso` induces $A$-linear equivalences `toPointLinearEquiv`,
   `toTopNilpotentPointLinearEquiv`, and `toIdealPointLinearEquiv`.
4. **$\mathfrak{a}$-torsion and $a$-torsion $A$-submodules**: `M.idealTorsion B 𝔞`,
   `M.elemTorsion B a` (with `M.elemTorsion B a = M.idealTorsion B (Ideal.span {a})`), and
   `M.idealPointTorsion I 𝔞`, together with $A$-linear functoriality under homomorphisms and
   isomorphisms (an internal nontrivial torsion witness over `ℤ` is verified privately).

## Main definitions

- `PaperLib.FormalGroup.FormalModule.pointActionRingHom`,
  `PaperLib.FormalGroup.FormalModule.topNilpotentPointActionRingHom`,
  `PaperLib.FormalGroup.FormalModule.idealPointActionRingHom`
- `PaperLib.FormalGroup.FormalModule.Point`,
  `PaperLib.FormalGroup.FormalModule.Point.toPointAddEquiv`,
  `PaperLib.FormalGroup.FormalModule.TopNilpotentPoint`,
  `PaperLib.FormalGroup.FormalModule.TopNilpotentPoint.toPointAddEquiv`,
  `PaperLib.FormalGroup.FormalModule.IdealPoint`,
  `PaperLib.FormalGroup.FormalModule.IdealPoint.toPointAddEquiv`,
  `PaperLib.FormalGroup.FormalModule.IdealPoint.subtypeLinearMap`,
  `PaperLib.FormalGroup.FormalModule.additiveIdealPointLinearEquiv`
- `PaperLib.FormalGroup.FormalModuleHom.toPointLinearMap`,
  `PaperLib.FormalGroup.FormalModuleIso.toPointLinearEquiv`,
  `PaperLib.FormalGroup.FormalModuleHom.toTopNilpotentPointLinearMap`,
  `PaperLib.FormalGroup.FormalModuleIso.toTopNilpotentPointLinearEquiv`,
  `PaperLib.FormalGroup.FormalModuleHom.toIdealPointLinearMap`,
  `PaperLib.FormalGroup.FormalModuleIso.toIdealPointLinearEquiv`
- `PaperLib.FormalGroup.FormalModule.idealTorsion`,
  `PaperLib.FormalGroup.FormalModule.elemTorsion`,
  `PaperLib.FormalGroup.FormalModule.idealPointTorsion`,
  `PaperLib.FormalGroup.FormalModule.idealPointElemTorsion`,
  `PaperLib.FormalGroup.FormalModuleHom.idealTorsionLinearMap`,
  `PaperLib.FormalGroup.FormalModuleHom.elemTorsionLinearMap`,
  `PaperLib.FormalGroup.FormalModuleHom.idealPointTorsionLinearMap`,
  `PaperLib.FormalGroup.FormalModuleHom.idealPointElemTorsionLinearMap`,
  `PaperLib.FormalGroup.FormalModuleIso.idealTorsionLinearEquiv`,
  `PaperLib.FormalGroup.FormalModuleIso.elemTorsionLinearEquiv`,
  `PaperLib.FormalGroup.FormalModuleIso.idealPointTorsionLinearEquiv`,
  `PaperLib.FormalGroup.FormalModuleIso.idealPointElemTorsionLinearEquiv`

## Main results

- `PaperLib.FormalGroup.FormalModule.Point.instAddCommGroup`,
  `PaperLib.FormalGroup.FormalModule.Point.instModule`,
  `PaperLib.FormalGroup.FormalModule.TopNilpotentPoint.instAddCommGroup`,
  `PaperLib.FormalGroup.FormalModule.TopNilpotentPoint.instModule`,
  `PaperLib.FormalGroup.FormalModule.IdealPoint.instAddCommGroup`,
  `PaperLib.FormalGroup.FormalModule.IdealPoint.instModule`
- `PaperLib.FormalGroup.FormalModule.coe_additiveIdealPointLinearEquiv`,
  `PaperLib.FormalGroup.FormalModule.val_additiveIdealPointLinearEquiv_symm`
- `PaperLib.FormalGroup.FormalModuleHom.toPointLinearMap_id`,
  `PaperLib.FormalGroup.FormalModuleHom.toPointLinearMap_comp`,
  `PaperLib.FormalGroup.FormalModuleHom.toTopNilpotentPointLinearMap_id`,
  `PaperLib.FormalGroup.FormalModuleHom.toTopNilpotentPointLinearMap_comp`,
  `PaperLib.FormalGroup.FormalModuleHom.toIdealPointLinearMap_id`,
  `PaperLib.FormalGroup.FormalModuleHom.toIdealPointLinearMap_comp`
- `PaperLib.FormalGroup.FormalModule.elemTorsion_eq_idealTorsion_span`,
  `PaperLib.FormalGroup.FormalModule.idealTorsion_bot`,
  `PaperLib.FormalGroup.FormalModule.idealTorsion_top`,
  `PaperLib.FormalGroup.FormalModule.idealTorsion_anti`,
  `PaperLib.FormalGroup.FormalModule.idealPointElemTorsion_eq_idealPointTorsion_span`
- `PaperLib.FormalGroup.FormalModuleHom.map_idealTorsion_le`,
  `PaperLib.FormalGroup.FormalModuleHom.map_elemTorsion_le`,
  `PaperLib.FormalGroup.FormalModuleHom.map_idealPointTorsion_le`,
  `PaperLib.FormalGroup.FormalModuleHom.map_idealPointElemTorsion_le`

## References

- J. Lubin and J. Tate, *Formal Complex Multiplication in Local Fields*, Annals of Mathematics
  81 (1965), no. 2, 380–387, DOI 10.2307/1970622.
- V. G. Drinfeld, *Elliptic modules*, Mathematics of the USSR-Sbornik 23 (1974), no. 4, 561–592,
  DOI 10.1070/sm1974v023n04abeh001731.
- M. Hazewinkel, *Formal Groups and Applications*, 2nd ed., AMS Chelsea Publishing, 2012,
  ISBN 978-0-8218-5349-8, DOI 10.1090/chel/375.
- A. Fröhlich, *Formal Groups*, Lecture Notes in Mathematics 74, Springer, 1968,
  ISBN 3-540-04244-X, DOI 10.1007/bfb0074373.
- M. Strauch, *Deformation spaces of one-dimensional formal modules and their cohomology*,
  Advances in Mathematics 217 (2008), no. 3, 889–951, DOI 10.1016/j.aim.2007.07.005.
-/

public section

namespace PaperLib.FormalGroup

open _root_.FormalGroup (𝔾ₘ 𝔾ₘ_toPowerSeries)
open scoped PaperLib.FormalGroupHom

/-! ### 1. Induced $A$-module structures on formal-group point groups -/

namespace FormalModule

section NativePoints

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {F : FormalGroup R} [F.IsComm]

/-- Bundled ring homomorphism `A →+* Module.End ℤ (F.Point σ)` induced by `M : FormalModule A F`. -/
@[expose] noncomputable def pointActionRingHom (M : FormalModule A F) (σ : Type*) :
    A →+* Module.End ℤ (F.Point σ) := (PaperLib.FormalGroupHom.endPointRingHom σ).comp M.action

/-- Evaluating `M.pointActionRingHom σ a` on `x` applies `M.action a`. -/
@[simp, grind =] theorem pointActionRingHom_apply (M : FormalModule A F) (σ : Type*) (a : A)
    (x : F.Point σ) : M.pointActionRingHom σ a x = (M.action a).applyPoint x := by
  simp [pointActionRingHom]

/-- Wrapper around `F.Point σ` carrying the global `Module A` structure induced by `M`. -/
@[ext]
structure Point (M : FormalModule A F) (σ : Type*) where
  /-- Wrap a power-series point in `M.Point σ`. -/
  ofPoint ::
  /-- Underlying formal-group point in `F.Point σ`. -/
  toPoint : F.Point σ

namespace Point

variable {M : FormalModule A F} {σ : Type*}

/-- Wrapping the underlying point of `x : M.Point σ` recovers `x`. -/
@[simp, grind =] theorem ofPoint_toPoint (x : M.Point σ) : ofPoint x.toPoint = x := rfl

/-- The underlying point of `ofPoint x` is `x`. -/
@[simp] theorem toPoint_ofPoint (x : F.Point σ) : (ofPoint x : M.Point σ).toPoint = x := rfl

/-- Unwrapping `toPoint : M.Point σ → F.Point σ` is injective. -/
theorem toPoint_injective : Function.Injective (toPoint : M.Point σ → F.Point σ) :=
  fun _ _ h ↦ Point.ext h

/-- The zero power-series point in `M.Point σ`. -/
instance instZero : Zero (M.Point σ) := ⟨⟨0⟩⟩

/-- Formal-group addition of power-series points in `M.Point σ`. -/
noncomputable instance instAdd : Add (M.Point σ) := ⟨fun x y ↦ ⟨x.toPoint + y.toPoint⟩⟩

/-- Formal-group negation of power-series points in `M.Point σ`. -/
noncomputable instance instNeg : Neg (M.Point σ) := ⟨fun x ↦ ⟨-x.toPoint⟩⟩

/-- Formal-group subtraction of power-series points in `M.Point σ`. -/
noncomputable instance instSub : Sub (M.Point σ) := ⟨fun x y ↦ ⟨x.toPoint - y.toPoint⟩⟩

/-- The underlying point of `0 : M.Point σ` is `0`. -/
@[simp, grind =] theorem toPoint_zero : (0 : M.Point σ).toPoint = 0 := rfl

/-- Addition in `M.Point σ` agrees with formal-group addition on underlying points. -/
@[simp, grind =] theorem toPoint_add (x y : M.Point σ) :
    (x + y).toPoint = x.toPoint + y.toPoint := rfl

/-- Negation in `M.Point σ` agrees with formal-group negation on underlying points. -/
@[simp, grind =] theorem toPoint_neg (x : M.Point σ) : (-x).toPoint = -x.toPoint := rfl

/-- Subtraction in `M.Point σ` agrees with formal-group subtraction on underlying points. -/
@[simp, grind =] theorem toPoint_sub (x y : M.Point σ) :
    (x - y).toPoint = x.toPoint - y.toPoint := rfl

/-- Abelian group structure on `M.Point σ` transported from `F.Point σ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (M.Point σ) where
  add_assoc _ _ _ := Point.ext (_root_.add_assoc _ _ _)
  zero_add _ := Point.ext (_root_.zero_add _)
  add_zero _ := Point.ext (_root_.add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := Point.ext (_root_.sub_eq_add_neg _ _)
  neg_add_cancel _ := Point.ext (_root_.neg_add_cancel _)
  add_comm _ _ := Point.ext (_root_.add_comm _ _)

/-- Canonical additive equivalence `M.Point σ ≃+ F.Point σ`. -/
@[expose] noncomputable def toPointAddEquiv (M : FormalModule A F) (σ : Type*) :
    M.Point σ ≃+ F.Point σ :=
  ⟨⟨toPoint, ofPoint, ofPoint_toPoint, toPoint_ofPoint⟩, toPoint_add⟩

/-- Applying `toPointAddEquiv M σ` unwraps a point to `F.Point σ`. -/
@[simp] theorem toPointAddEquiv_apply (x : M.Point σ) : toPointAddEquiv M σ x = x.toPoint := rfl

/-- Applying `(toPointAddEquiv M σ).symm` wraps a point via `ofPoint`. -/
@[simp] theorem toPointAddEquiv_symm_apply (x : F.Point σ) :
    (toPointAddEquiv M σ).symm x = ofPoint x := rfl

/-- Scalar multiplication `a • x = [a]_M(x)` on `M.Point σ`. -/
noncomputable instance instSMul : SMul A (M.Point σ) :=
  ⟨fun a x ↦ ⟨(M.action a).applyPoint x.toPoint⟩⟩

/-- Scalar multiplication on `M.Point σ` acts by `(M.action a).applyPoint`. -/
@[simp, grind =] theorem toPoint_smul (a : A) (x : M.Point σ) :
    (a • x).toPoint = (M.action a).applyPoint x.toPoint := rfl

/-- Global `A`-module structure on `M.Point σ` induced by `M : FormalModule A F`. -/
noncomputable instance instModule : Module A (M.Point σ) where
  one_smul _ := Point.ext (by simp [PaperLib.FormalGroupHom.one_def])
  mul_smul _ _ _ := Point.ext (by simp [PaperLib.FormalGroupHom.mul_def])
  smul_zero _ := Point.ext (by simp)
  smul_add _ _ _ := Point.ext (by simp)
  add_smul _ _ _ := Point.ext (by simp)
  zero_smul _ := Point.ext (by simp)

end Point

/-- Non-vacuity witness over `ℤ`: on the multiplicative formal group law `𝔾ₘ` over `ℤ`, the
tautological univariate point `X ∈ (FormalModule.int 𝔾ₘ).Point Unit` satisfies `(2 : ℤ) • x = x + x`
with underlying power series `2 X + X ^ 2 ≠ X`. -/
private theorem point_module_int_witness :
    ∃ x : (int (𝔾ₘ (R := ℤ))).Point Unit,
      x ≠ 0 ∧ (2 : ℤ) • x ≠ x ∧
        ((2 : ℤ) • x).toPoint.val = 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
  let x : (int (𝔾ₘ (R := ℤ))).Point Unit := ⟨(𝔾ₘ (R := ℤ)).tautologicalPoint⟩
  have hx_val : ((2 : ℤ) • x).toPoint.val = 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
    have h2 : ((2 : ℤ) • x) = x + x := two_smul ℤ x
    rw [h2, Point.toPoint_add, _root_.FormalGroup.add_apply, 𝔾ₘ_toPowerSeries]
    rw [_root_.FormalGroup.val_tautologicalPoint]
    have hp : MvPowerSeries.HasSubst ![(PowerSeries.X : PowerSeries ℤ), PowerSeries.X] :=
      PowerSeries.hasSubst_pair PowerSeries.constantCoeff_X PowerSeries.constantCoeff_X
    rw [MvPowerSeries.subst_add hp, MvPowerSeries.subst_add hp, MvPowerSeries.subst_mul hp,
      MvPowerSeries.subst_X hp, MvPowerSeries.subst_X hp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  refine ⟨x, ?_, ?_, hx_val⟩
  · intro h0
    have hc := congrArg
      (fun p : (int (𝔾ₘ (R := ℤ))).Point Unit ↦ PowerSeries.coeff 1 p.toPoint.val) h0
    simp [x] at hc
  · intro heq
    have hc := congrArg
      (fun p : (int (𝔾ₘ (R := ℤ))).Point Unit ↦ PowerSeries.coeff 1 p.toPoint.val) heq
    simp [hx_val, x, PowerSeries.coeff_X_pow] at hc

end NativePoints

section TopNilpotentCarrier

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {F : FormalGroup R} [F.IsComm]

/-- Wrapper around `F.TopNilpotentPoint B` carrying the global `Module A` structure induced by
`M : FormalModule A F`. -/
@[ext]
structure TopNilpotentPoint (M : FormalModule A F) (B : Type*) [CommRing B]
    [TopologicalSpace B] where
  /-- Wrap a topologically nilpotent point in `M.TopNilpotentPoint B`. -/
  ofPoint ::
  /-- Underlying point in `F.TopNilpotentPoint B`. -/
  toPoint : F.TopNilpotentPoint B

namespace TopNilpotentPoint

section Basic

variable {M : FormalModule A F} {B : Type*} [CommRing B] [TopologicalSpace B]

/-- Wrapping the underlying point of `x : M.TopNilpotentPoint B` recovers `x`. -/
@[simp, grind =] theorem ofPoint_toPoint (x : M.TopNilpotentPoint B) : ofPoint x.toPoint = x := rfl

/-- The underlying point of `ofPoint x` is `x`. -/
@[simp] theorem toPoint_ofPoint (x : F.TopNilpotentPoint B) :
    (ofPoint x : M.TopNilpotentPoint B).toPoint = x := rfl

/-- Unwrapping `toPoint : M.TopNilpotentPoint B → F.TopNilpotentPoint B` is injective. -/
theorem toPoint_injective :
    Function.Injective (toPoint : M.TopNilpotentPoint B → F.TopNilpotentPoint B) :=
  fun _ _ h ↦ TopNilpotentPoint.ext h

/-- The zero topologically nilpotent point in `M.TopNilpotentPoint B`. -/
instance instZero : Zero (M.TopNilpotentPoint B) := ⟨⟨0⟩⟩

/-- The underlying point of `0 : M.TopNilpotentPoint B` is `0`. -/
@[simp, grind =] theorem toPoint_zero : (0 : M.TopNilpotentPoint B).toPoint = 0 := rfl

end Basic

section Module

variable {M : FormalModule A F} (B : Type*) [CommRing B] [Algebra R B]
  [UniformSpace B] [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
  [IsTopologicalRing B] [IsLinearTopology B B]

/-- Formal-group addition in `M.TopNilpotentPoint B`. -/
noncomputable instance instAdd : Add (M.TopNilpotentPoint B) := ⟨fun x y ↦ ⟨x.toPoint + y.toPoint⟩⟩

/-- Formal-group negation in `M.TopNilpotentPoint B`. -/
noncomputable instance instNeg : Neg (M.TopNilpotentPoint B) := ⟨fun x ↦ ⟨-x.toPoint⟩⟩

/-- Formal-group subtraction in `M.TopNilpotentPoint B`. -/
noncomputable instance instSub : Sub (M.TopNilpotentPoint B) := ⟨fun x y ↦ ⟨x.toPoint - y.toPoint⟩⟩

variable {B} in
/-- Addition in `M.TopNilpotentPoint B` agrees with addition on underlying points. -/
@[simp, grind =] theorem toPoint_add (x y : M.TopNilpotentPoint B) :
    (x + y).toPoint = x.toPoint + y.toPoint := rfl

variable {B} in
/-- Negation in `M.TopNilpotentPoint B` agrees with negation on underlying points. -/
@[simp, grind =] theorem toPoint_neg (x : M.TopNilpotentPoint B) :
    (-x).toPoint = -x.toPoint := rfl

variable {B} in
/-- Subtraction in `M.TopNilpotentPoint B` agrees with subtraction on underlying points. -/
@[simp, grind =] theorem toPoint_sub (x y : M.TopNilpotentPoint B) :
    (x - y).toPoint = x.toPoint - y.toPoint := rfl

/-- Abelian group structure on `M.TopNilpotentPoint B` transported from `F.TopNilpotentPoint B`. -/
noncomputable instance instAddCommGroup : AddCommGroup (M.TopNilpotentPoint B) where
  add_assoc _ _ _ := TopNilpotentPoint.ext (_root_.add_assoc _ _ _)
  zero_add _ := TopNilpotentPoint.ext (_root_.zero_add _)
  add_zero _ := TopNilpotentPoint.ext (_root_.add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := TopNilpotentPoint.ext (_root_.sub_eq_add_neg _ _)
  neg_add_cancel _ := TopNilpotentPoint.ext (_root_.neg_add_cancel _)
  add_comm _ _ := TopNilpotentPoint.ext (_root_.add_comm _ _)

/-- Canonical additive equivalence `M.TopNilpotentPoint B ≃+ F.TopNilpotentPoint B`. -/
@[expose] noncomputable def toPointAddEquiv (M : FormalModule A F) :
    M.TopNilpotentPoint B ≃+ F.TopNilpotentPoint B :=
  ⟨⟨toPoint, ofPoint, ofPoint_toPoint, toPoint_ofPoint⟩, toPoint_add⟩

variable {B} in
/-- Applying `toPointAddEquiv B M` unwraps a point to `F.TopNilpotentPoint B`. -/
@[simp] theorem toPointAddEquiv_apply (x : M.TopNilpotentPoint B) :
    toPointAddEquiv B M x = x.toPoint := rfl

variable {B} in
/-- Applying `(toPointAddEquiv B M).symm` wraps a point via `ofPoint`. -/
@[simp] theorem toPointAddEquiv_symm_apply (x : F.TopNilpotentPoint B) :
    (toPointAddEquiv B M).symm x = ofPoint x := rfl

/-- Scalar multiplication `a • x = [a]_M(x)` on `M.TopNilpotentPoint B`. -/
noncomputable instance instSMul : SMul A (M.TopNilpotentPoint B) :=
  ⟨fun a x ↦ ⟨(M.action a).toTopNilpotentPointHom B x.toPoint⟩⟩

variable {B} in
/-- Scalar multiplication on `M.TopNilpotentPoint B` acts via
`(M.action a).toTopNilpotentPointHom B`. -/
@[simp, grind =] theorem toPoint_smul (a : A) (x : M.TopNilpotentPoint B) :
    (a • x).toPoint = (M.action a).toTopNilpotentPointHom B x.toPoint := rfl

/-- Global `A`-module structure on `M.TopNilpotentPoint B` induced by `M : FormalModule A F`. -/
noncomputable instance instModule : Module A (M.TopNilpotentPoint B) where
  one_smul _ := TopNilpotentPoint.ext (by simp)
  mul_smul _ _ _ := TopNilpotentPoint.ext (by simp)
  smul_zero _ := TopNilpotentPoint.ext (by simp)
  smul_add _ _ _ := TopNilpotentPoint.ext (by simp)
  add_smul _ _ _ := TopNilpotentPoint.ext (by simp)
  zero_smul _ := TopNilpotentPoint.ext (by simp)

end Module

end TopNilpotentPoint

end TopNilpotentCarrier

section IdealPoints

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {F : FormalGroup R} [F.IsComm]
  (B : Type*) [CommRing B] [Algebra R B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]

/-- Bundled ring homomorphism `A →+* Module.End ℤ (F.TopNilpotentPoint B)` induced by `M`. -/
@[expose] noncomputable def topNilpotentPointActionRingHom (M : FormalModule A F) :
    A →+* Module.End ℤ (F.TopNilpotentPoint B) :=
  (PaperLib.FormalGroupHom.endTopNilpotentPointRingHom B).comp M.action

/-- Evaluating `M.topNilpotentPointActionRingHom B a` on `x` applies
`(M.action a).toTopNilpotentPointHom B`. -/
@[simp, grind =] theorem topNilpotentPointActionRingHom_apply (M : FormalModule A F) (a : A)
    (x : F.TopNilpotentPoint B) :
    M.topNilpotentPointActionRingHom B a x = (M.action a).toTopNilpotentPointHom B x := by
  simp [topNilpotentPointActionRingHom]

variable {B}

/-- Bundled ring homomorphism `A →+* Module.End ℤ (F.idealPointSubgroup I)` on an adic ideal `I`. -/
@[expose] noncomputable def idealPointActionRingHom (M : FormalModule A F) (I : Ideal B)
    [Fact (IsAdic I)] : A →+* Module.End ℤ (F.idealPointSubgroup I) :=
  (PaperLib.FormalGroupHom.endIdealPointRingHom I).comp M.action

/-- Evaluating `M.idealPointActionRingHom I a` on `x` applies `(M.action a).toIdealPointHom I`. -/
@[simp, grind =] theorem idealPointActionRingHom_apply (M : FormalModule A F) (I : Ideal B)
    [Fact (IsAdic I)] (a : A) (x : F.idealPointSubgroup I) :
    M.idealPointActionRingHom I a x = (M.action a).toIdealPointHom I x := by
  simp [idealPointActionRingHom]

/-- Wrapper around `F.idealPointSubgroup I` carrying the global `Module A` structure induced by
`M : FormalModule A F`. -/
@[ext]
structure IdealPoint (M : FormalModule A F) (I : Ideal B) [Fact (IsAdic I)] where
  /-- Wrap an adic ideal point in `M.IdealPoint I`. -/
  ofPoint ::
  /-- Underlying point in `F.idealPointSubgroup I`. -/
  toPoint : F.idealPointSubgroup I

namespace IdealPoint

variable {M : FormalModule A F} {I : Ideal B} [Fact (IsAdic I)]

/-- Wrapping the underlying point of `x : M.IdealPoint I` recovers `x`. -/
@[simp, grind =] theorem ofPoint_toPoint (x : M.IdealPoint I) : ofPoint x.toPoint = x := rfl

/-- The underlying point of `ofPoint x` is `x`. -/
@[simp] theorem toPoint_ofPoint (x : F.idealPointSubgroup I) :
    (ofPoint x : M.IdealPoint I).toPoint = x := rfl

/-- Unwrapping `toPoint : M.IdealPoint I → F.idealPointSubgroup I` is injective. -/
theorem toPoint_injective :
    Function.Injective (toPoint : M.IdealPoint I → F.idealPointSubgroup I) :=
  fun _ _ h ↦ IdealPoint.ext h

/-- The zero adic-ideal point in `M.IdealPoint I`. -/
noncomputable instance instZero : Zero (M.IdealPoint I) := ⟨⟨0⟩⟩

/-- Formal-group addition in `M.IdealPoint I`. -/
noncomputable instance instAdd : Add (M.IdealPoint I) := ⟨fun x y ↦ ⟨x.toPoint + y.toPoint⟩⟩

/-- Formal-group negation in `M.IdealPoint I`. -/
noncomputable instance instNeg : Neg (M.IdealPoint I) := ⟨fun x ↦ ⟨-x.toPoint⟩⟩

/-- Formal-group subtraction in `M.IdealPoint I`. -/
noncomputable instance instSub : Sub (M.IdealPoint I) := ⟨fun x y ↦ ⟨x.toPoint - y.toPoint⟩⟩

/-- The underlying point of `0 : M.IdealPoint I` is `0`. -/
@[simp, grind =] theorem toPoint_zero : (0 : M.IdealPoint I).toPoint = 0 := rfl

/-- Addition in `M.IdealPoint I` agrees with addition on underlying points. -/
@[simp, grind =] theorem toPoint_add (x y : M.IdealPoint I) :
    (x + y).toPoint = x.toPoint + y.toPoint := rfl

/-- Negation in `M.IdealPoint I` agrees with negation on underlying points. -/
@[simp, grind =] theorem toPoint_neg (x : M.IdealPoint I) : (-x).toPoint = -x.toPoint := rfl

/-- Subtraction in `M.IdealPoint I` agrees with subtraction on underlying points. -/
@[simp, grind =] theorem toPoint_sub (x y : M.IdealPoint I) :
    (x - y).toPoint = x.toPoint - y.toPoint := rfl

/-- Abelian group structure on `M.IdealPoint I` transported from `F.idealPointSubgroup I`. -/
noncomputable instance instAddCommGroup : AddCommGroup (M.IdealPoint I) where
  add_assoc _ _ _ := IdealPoint.ext (_root_.add_assoc _ _ _)
  zero_add _ := IdealPoint.ext (_root_.zero_add _)
  add_zero _ := IdealPoint.ext (_root_.add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := IdealPoint.ext (_root_.sub_eq_add_neg _ _)
  neg_add_cancel _ := IdealPoint.ext (_root_.neg_add_cancel _)
  add_comm _ _ := IdealPoint.ext (_root_.add_comm _ _)

/-- Canonical additive equivalence `M.IdealPoint I ≃+ F.idealPointSubgroup I`. -/
@[expose] noncomputable def toPointAddEquiv (M : FormalModule A F) :
    M.IdealPoint I ≃+ F.idealPointSubgroup I :=
  ⟨⟨toPoint, ofPoint, ofPoint_toPoint, toPoint_ofPoint⟩, toPoint_add⟩

/-- Applying `toPointAddEquiv M` unwraps an ideal point to `F.idealPointSubgroup I`. -/
@[simp] theorem toPointAddEquiv_apply (x : M.IdealPoint I) :
    toPointAddEquiv M x = x.toPoint := rfl

/-- Applying `(toPointAddEquiv M).symm` wraps a point via `ofPoint`. -/
@[simp] theorem toPointAddEquiv_symm_apply (x : F.idealPointSubgroup I) :
    (toPointAddEquiv M (I := I)).symm x = ofPoint x := rfl

/-- Scalar multiplication `a • x = [a]_M(x)` on `M.IdealPoint I`. -/
noncomputable instance instSMul : SMul A (M.IdealPoint I) :=
  ⟨fun a x ↦ ⟨(M.action a).toIdealPointHom I x.toPoint⟩⟩

/-- Scalar multiplication on `M.IdealPoint I` acts via `(M.action a).toIdealPointHom I`. -/
@[simp, grind =] theorem toPoint_smul (a : A) (x : M.IdealPoint I) :
    (a • x).toPoint = (M.action a).toIdealPointHom I x.toPoint := rfl

/-- Global `A`-module structure on `M.IdealPoint I` induced by `M : FormalModule A F`. -/
noncomputable instance instModule : Module A (M.IdealPoint I) where
  one_smul _ := IdealPoint.ext (by simp)
  mul_smul _ _ _ := IdealPoint.ext (by simp)
  smul_zero _ := IdealPoint.ext (by simp)
  smul_add _ _ _ := IdealPoint.ext (by simp)
  add_smul _ _ _ := IdealPoint.ext (by simp)
  zero_smul _ := IdealPoint.ext (by simp)

/-- Canonical injective `A`-linear inclusion `M.IdealPoint I →ₗ[A] M.TopNilpotentPoint B`. -/
@[expose] noncomputable def subtypeLinearMap (M : FormalModule A F) :
    M.IdealPoint I →ₗ[A] M.TopNilpotentPoint B :=
  ⟨⟨fun x ↦ ⟨x.toPoint.val⟩, fun _ _ ↦ TopNilpotentPoint.ext (AddSubgroup.coe_add _ _ _)⟩,
    fun _ _ ↦ TopNilpotentPoint.ext (by simp [toPoint_smul])⟩

/-- The underlying topologically nilpotent point of `subtypeLinearMap M x` is `x.toPoint.val`. -/
@[simp, grind =] theorem subtypeLinearMap_apply_toPoint (x : M.IdealPoint I) :
    (subtypeLinearMap M x).toPoint = x.toPoint.val := rfl

end IdealPoint

end IdealPoints

section AdditiveIdealLinearEquiv

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [UniformSpace B] [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
  [IsTopologicalRing B] [IsLinearTopology B B]

/-- For `FormalModule.additive R R`, taking coordinates refines
`Ideal.additiveFormalGroupPointEquiv I` to `(FormalModule.additive R R).IdealPoint I ≃ₗ[R] I` for
every adic ideal `I : Ideal B` of a complete Hausdorff linearly topologized `R`-algebra `B`. -/
noncomputable def additiveIdealPointLinearEquiv (I : Ideal B) [Fact (IsAdic I)] :
    (additive R R).IdealPoint I ≃ₗ[R] I where
  toFun x := Ideal.additiveFormalGroupPointEquiv (R := R) I x.toPoint
  invFun y := ⟨(Ideal.additiveFormalGroupPointEquiv (R := R) I).symm y⟩
  left_inv _ := IdealPoint.ext ((Ideal.additiveFormalGroupPointEquiv (R := R) I).symm_apply_apply _)
  right_inv y := (Ideal.additiveFormalGroupPointEquiv (R := R) I).apply_symm_apply y
  map_add' x y := map_add (Ideal.additiveFormalGroupPointEquiv (R := R) I) x.toPoint y.toPoint
  map_smul' r x := by
    apply Subtype.ext
    rw [Ideal.coe_additiveFormalGroupPointEquiv, RingHom.id_apply, Submodule.coe_smul_of_tower,
      Ideal.coe_additiveFormalGroupPointEquiv, IdealPoint.toPoint_smul,
      TauCeti.FormalGroupHom.coe_toIdealPointHom, additive_action, Algebra.algebraMap_self,
      RingHom.id_apply]
    have hsum := (additiveSMulHom r).hasSum_val_toTopNilpotentPointHom x.toPoint.val
    refine hsum.unique ?_
    rw [show r • x.toPoint.val.val =
        PowerSeries.coeff 1 (additiveSMulHom r).toPowerSeries • x.toPoint.val.val ^ 1 by
      simp [additiveSMulHom_toPowerSeries]]
    refine hasSum_single 1 fun n hn ↦ ?_
    rcases n with _ | _ | n
    · simp
    · exact absurd rfl hn
    · simp [additiveSMulHom_toPowerSeries, PowerSeries.coeff_X]

/-- Coercion to `B` of `additiveIdealPointLinearEquiv I x` is the underlying coordinate. -/
@[simp] theorem coe_additiveIdealPointLinearEquiv (I : Ideal B) [Fact (IsAdic I)]
    (x : (additive R R).IdealPoint I) :
    (additiveIdealPointLinearEquiv (R := R) I x : B) = x.toPoint.val.val :=
  Ideal.coe_additiveFormalGroupPointEquiv (R := R) I x.toPoint

/-- The underlying coordinate of `(additiveIdealPointLinearEquiv I).symm x` is `x`. -/
@[simp] theorem val_additiveIdealPointLinearEquiv_symm (I : Ideal B) [Fact (IsAdic I)] (x : I) :
    ((additiveIdealPointLinearEquiv (R := R) I).symm x).toPoint.val.val = x :=
  Ideal.val_additiveFormalGroupPointEquiv_symm (R := R) I x

end AdditiveIdealLinearEquiv

end FormalModule

/-! ### 2. $A$-linear functoriality on points and $\mathfrak{a}$-torsion submodules -/

namespace FormalModuleHom

section PointFunctoriality

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  {F G H : FormalGroup R} [F.IsComm] [G.IsComm] [H.IsComm]
  {M : FormalModule A F} {N : FormalModule A G} {P : FormalModule A H}

/-- `A`-linear map `M.Point σ →ₗ[A] N.Point σ` induced by `f : FormalModuleHom M N`. -/
@[expose] noncomputable def toPointLinearMap (f : FormalModuleHom M N) (σ : Type*) :
    M.Point σ →ₗ[A] N.Point σ where
  toFun x := ⟨f.toFormalGroupHom.applyPoint x.toPoint⟩
  map_add' x y := FormalModule.Point.ext (f.toFormalGroupHom.applyPoint_add x.toPoint y.toPoint)
  map_smul' a x := FormalModule.Point.ext <| by
    simpa only [FormalModule.Point.toPoint_smul, RingHom.id_apply,
      TauCeti.FormalGroupHom.comp_applyPoint] using
      congrArg (fun k ↦ k.applyPoint x.toPoint) (f.map_action a)

/-- Underlying formal-group point of `f.toPointLinearMap σ x`. -/
@[simp, grind =] theorem toPointLinearMap_apply_toPoint (f : FormalModuleHom M N) (σ : Type*)
    (x : M.Point σ) : (f.toPointLinearMap σ x).toPoint = f.toFormalGroupHom.applyPoint x.toPoint :=
  rfl

/-- The identity formal-module homomorphism induces `LinearMap.id` on power-series points. -/
@[simp] theorem toPointLinearMap_id (M : FormalModule A F) (σ : Type*) :
    (id M).toPointLinearMap σ = LinearMap.id :=
  LinearMap.ext fun _ ↦ FormalModule.Point.ext (by simp)

/-- `toPointLinearMap` respects composition of formal-module homomorphisms. -/
@[simp] theorem toPointLinearMap_comp (g : FormalModuleHom N P) (f : FormalModuleHom M N)
    (σ : Type*) : (g.comp f).toPointLinearMap σ = (g.toPointLinearMap σ).comp
      (f.toPointLinearMap σ) := LinearMap.ext fun _ ↦ FormalModule.Point.ext (by simp)

section TopNilpotent

variable (B : Type*) [CommRing B] [Algebra R B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]

/-- `A`-linear map `M.TopNilpotentPoint B →ₗ[A] N.TopNilpotentPoint B` induced by `f`. -/
@[expose] noncomputable def toTopNilpotentPointLinearMap (f : FormalModuleHom M N) :
    M.TopNilpotentPoint B →ₗ[A] N.TopNilpotentPoint B where
  toFun x := ⟨f.toFormalGroupHom.toTopNilpotentPointHom B x.toPoint⟩
  map_add' x y := FormalModule.TopNilpotentPoint.ext (map_add _ x.toPoint y.toPoint)
  map_smul' a x := FormalModule.TopNilpotentPoint.ext <| by
    have h := congrArg (fun k : TauCeti.FormalGroupHom F G ↦ k.toTopNilpotentPointHom B)
      (f.map_action a)
    simpa only [FormalModule.TopNilpotentPoint.toPoint_smul, RingHom.id_apply,
      TauCeti.FormalGroupHom.toTopNilpotentPointHom_comp, AddMonoidHom.comp_apply] using
      DFunLike.congr_fun h x.toPoint

/-- Underlying point of `f.toTopNilpotentPointLinearMap B x`. -/
@[simp, grind =] theorem toTopNilpotentPointLinearMap_apply_toPoint (f : FormalModuleHom M N)
    (x : M.TopNilpotentPoint B) :
    (f.toTopNilpotentPointLinearMap B x).toPoint =
      f.toFormalGroupHom.toTopNilpotentPointHom B x.toPoint := rfl

/-- The identity formal-module homomorphism induces `LinearMap.id` on `TopNilpotentPoint B`. -/
@[simp] theorem toTopNilpotentPointLinearMap_id (M : FormalModule A F) :
    (id M).toTopNilpotentPointLinearMap B = LinearMap.id :=
  LinearMap.ext fun _ ↦ FormalModule.TopNilpotentPoint.ext (by simp)

/-- `toTopNilpotentPointLinearMap` respects composition of formal-module homomorphisms. -/
@[simp] theorem toTopNilpotentPointLinearMap_comp (g : FormalModuleHom N P)
    (f : FormalModuleHom M N) : (g.comp f).toTopNilpotentPointLinearMap B =
      (g.toTopNilpotentPointLinearMap B).comp (f.toTopNilpotentPointLinearMap B) :=
  LinearMap.ext fun _ ↦ FormalModule.TopNilpotentPoint.ext (by simp)

variable {B}

/-- `A`-linear map `M.IdealPoint I →ₗ[A] N.IdealPoint I` induced by `f` on an adic ideal `I`. -/
@[expose] noncomputable def toIdealPointLinearMap (f : FormalModuleHom M N) (I : Ideal B)
    [Fact (IsAdic I)] : M.IdealPoint I →ₗ[A] N.IdealPoint I where
  toFun x := ⟨f.toFormalGroupHom.toIdealPointHom I x.toPoint⟩
  map_add' x y := FormalModule.IdealPoint.ext (map_add _ x.toPoint y.toPoint)
  map_smul' a x := FormalModule.IdealPoint.ext <| by
    have h := congrArg (fun k : TauCeti.FormalGroupHom F G ↦ k.toIdealPointHom I) (f.map_action a)
    simpa only [FormalModule.IdealPoint.toPoint_smul, RingHom.id_apply,
      PaperLib.FormalGroupHom.toIdealPointHom_comp, AddMonoidHom.comp_apply] using
      DFunLike.congr_fun h x.toPoint

/-- Underlying point of `f.toIdealPointLinearMap I x`. -/
@[simp, grind =] theorem toIdealPointLinearMap_apply_toPoint (f : FormalModuleHom M N)
    (I : Ideal B) [Fact (IsAdic I)] (x : M.IdealPoint I) :
    (f.toIdealPointLinearMap I x).toPoint = f.toFormalGroupHom.toIdealPointHom I x.toPoint := rfl

/-- The identity formal-module homomorphism induces `LinearMap.id` on `IdealPoint I`. -/
@[simp] theorem toIdealPointLinearMap_id (M : FormalModule A F) (I : Ideal B) [Fact (IsAdic I)] :
    (id M).toIdealPointLinearMap I = LinearMap.id :=
  LinearMap.ext fun _ ↦ FormalModule.IdealPoint.ext (by simp)

/-- `toIdealPointLinearMap` respects composition of formal-module homomorphisms. -/
@[simp] theorem toIdealPointLinearMap_comp (g : FormalModuleHom N P) (f : FormalModuleHom M N)
    (I : Ideal B) [Fact (IsAdic I)] : (g.comp f).toIdealPointLinearMap I =
      (g.toIdealPointLinearMap I).comp (f.toIdealPointLinearMap I) :=
  LinearMap.ext fun _ ↦ FormalModule.IdealPoint.ext (by simp)

end TopNilpotent

end PointFunctoriality

end FormalModuleHom

namespace FormalModuleIso

section PointFunctoriality

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  {F G : FormalGroup R} [F.IsComm] [G.IsComm] {M : FormalModule A F} {N : FormalModule A G}

/-- `A`-linear equivalence `M.Point σ ≃ₗ[A] N.Point σ` induced by `e : FormalModuleIso M N`. -/
@[expose] noncomputable def toPointLinearEquiv (e : FormalModuleIso M N) (σ : Type*) :
    M.Point σ ≃ₗ[A] N.Point σ :=
  LinearEquiv.ofLinearMap (e.toHom.toPointLinearMap σ) (e.invHom.toPointLinearMap σ)
    (by rw [← FormalModuleHom.toPointLinearMap_comp, toHom_comp_invHom,
      FormalModuleHom.toPointLinearMap_id])
    (by rw [← FormalModuleHom.toPointLinearMap_comp, invHom_comp_toHom,
      FormalModuleHom.toPointLinearMap_id])

/-- Forward evaluation of `e.toPointLinearEquiv σ` applies `e.toHom.toPointLinearMap σ`. -/
@[simp] theorem toPointLinearEquiv_apply (e : FormalModuleIso M N) (σ : Type*) (x : M.Point σ) :
    e.toPointLinearEquiv σ x = e.toHom.toPointLinearMap σ x := rfl

/-- Inverse evaluation of `e.toPointLinearEquiv σ` applies `e.invHom.toPointLinearMap σ`. -/
@[simp] theorem toPointLinearEquiv_symm_apply (e : FormalModuleIso M N) (σ : Type*)
    (y : N.Point σ) : (e.toPointLinearEquiv σ).symm y = e.invHom.toPointLinearMap σ y := rfl

section TopNilpotent

variable (B : Type*) [CommRing B] [Algebra R B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]

/-- `A`-linear equivalence `M.TopNilpotentPoint B ≃ₗ[A] N.TopNilpotentPoint B` induced by `e`. -/
@[expose] noncomputable def toTopNilpotentPointLinearEquiv (e : FormalModuleIso M N) :
    M.TopNilpotentPoint B ≃ₗ[A] N.TopNilpotentPoint B :=
  LinearEquiv.ofLinearMap (e.toHom.toTopNilpotentPointLinearMap B)
    (e.invHom.toTopNilpotentPointLinearMap B)
    (by rw [← FormalModuleHom.toTopNilpotentPointLinearMap_comp, toHom_comp_invHom,
      FormalModuleHom.toTopNilpotentPointLinearMap_id])
    (by rw [← FormalModuleHom.toTopNilpotentPointLinearMap_comp, invHom_comp_toHom,
      FormalModuleHom.toTopNilpotentPointLinearMap_id])

/-- Forward evaluation of `e.toTopNilpotentPointLinearEquiv B` applies `e.toHom`. -/
@[simp] theorem toTopNilpotentPointLinearEquiv_apply (e : FormalModuleIso M N)
    (x : M.TopNilpotentPoint B) :
    e.toTopNilpotentPointLinearEquiv B x = e.toHom.toTopNilpotentPointLinearMap B x := rfl

/-- Inverse evaluation of `e.toTopNilpotentPointLinearEquiv B` applies `e.invHom`. -/
@[simp] theorem toTopNilpotentPointLinearEquiv_symm_apply (e : FormalModuleIso M N)
    (y : N.TopNilpotentPoint B) :
    (e.toTopNilpotentPointLinearEquiv B).symm y = e.invHom.toTopNilpotentPointLinearMap B y := rfl

variable {B}

/-- `A`-linear equivalence `M.IdealPoint I ≃ₗ[A] N.IdealPoint I` induced by `e`. -/
@[expose] noncomputable def toIdealPointLinearEquiv (e : FormalModuleIso M N) (I : Ideal B)
    [Fact (IsAdic I)] : M.IdealPoint I ≃ₗ[A] N.IdealPoint I :=
  LinearEquiv.ofLinearMap (e.toHom.toIdealPointLinearMap I) (e.invHom.toIdealPointLinearMap I)
    (by rw [← FormalModuleHom.toIdealPointLinearMap_comp, toHom_comp_invHom,
      FormalModuleHom.toIdealPointLinearMap_id])
    (by rw [← FormalModuleHom.toIdealPointLinearMap_comp, invHom_comp_toHom,
      FormalModuleHom.toIdealPointLinearMap_id])

/-- Forward evaluation of `e.toIdealPointLinearEquiv I` applies `e.toHom`. -/
@[simp] theorem toIdealPointLinearEquiv_apply (e : FormalModuleIso M N) (I : Ideal B)
    [Fact (IsAdic I)] (x : M.IdealPoint I) :
    e.toIdealPointLinearEquiv I x = e.toHom.toIdealPointLinearMap I x := rfl

/-- Inverse evaluation of `e.toIdealPointLinearEquiv I` applies `e.invHom`. -/
@[simp] theorem toIdealPointLinearEquiv_symm_apply (e : FormalModuleIso M N) (I : Ideal B)
    [Fact (IsAdic I)] (y : N.IdealPoint I) :
    (e.toIdealPointLinearEquiv I).symm y = e.invHom.toIdealPointLinearMap I y := rfl

end TopNilpotent

end PointFunctoriality

end FormalModuleIso

namespace FormalModule

section Torsion

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {F : FormalGroup R} [F.IsComm]
  (M : FormalModule A F)
  (B : Type*) [CommRing B] [Algebra R B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]

/-- The **$\mathfrak{a}$-torsion $A$-submodule** `M[𝔞](B)` of `M.TopNilpotentPoint B`. -/
@[expose] noncomputable def idealTorsion (𝔞 : Ideal A) : Submodule A (M.TopNilpotentPoint B) :=
  Submodule.torsionBySet A (M.TopNilpotentPoint B) 𝔞

/-- Unfold `M.idealTorsion B 𝔞` as `Submodule.torsionBySet`. -/
theorem idealTorsion_def (𝔞 : Ideal A) :
    M.idealTorsion B 𝔞 = Submodule.torsionBySet A (M.TopNilpotentPoint B) 𝔞 := rfl

/-- A point lies in `M.idealTorsion B 𝔞` iff every scalar in `𝔞` annihilates it. -/
@[grind =] theorem mem_idealTorsion_iff (𝔞 : Ideal A) (x : M.TopNilpotentPoint B) :
    x ∈ M.idealTorsion B 𝔞 ↔ ∀ a ∈ 𝔞, a • x = 0 := by simp [idealTorsion_def]

/-- The **$a$-torsion $A$-submodule** `M[a](B)` of `M.TopNilpotentPoint B` for `a : A`. -/
@[expose] noncomputable def elemTorsion (a : A) : Submodule A (M.TopNilpotentPoint B) :=
  Submodule.torsionBy A (M.TopNilpotentPoint B) a

/-- Unfold `M.elemTorsion B a` as `Submodule.torsionBy`. -/
theorem elemTorsion_def (a : A) :
    M.elemTorsion B a = Submodule.torsionBy A (M.TopNilpotentPoint B) a := rfl

/-- A point lies in `M.elemTorsion B a` iff `a • x = 0`. -/
@[simp, grind =] theorem mem_elemTorsion_iff (a : A) (x : M.TopNilpotentPoint B) :
    x ∈ M.elemTorsion B a ↔ a • x = 0 := Iff.rfl

/-- The $a$-torsion submodule coincides with `M.idealTorsion B (Ideal.span {a})`. -/
theorem elemTorsion_eq_idealTorsion_span (a : A) :
    M.elemTorsion B a = M.idealTorsion B (Ideal.span {a}) :=
  (Submodule.torsionBySet_span_singleton_eq a).symm

/-- The zero-ideal torsion submodule `M.idealTorsion B ⊥` is the whole point module. -/
@[simp] theorem idealTorsion_bot : M.idealTorsion B ⊥ = ⊤ := by
  ext x; simp [mem_idealTorsion_iff]

/-- The unit-ideal torsion submodule `M.idealTorsion B ⊤` is trivial. -/
@[simp] theorem idealTorsion_top : M.idealTorsion B ⊤ = ⊥ := by
  ext x
  simp only [mem_idealTorsion_iff, Submodule.mem_top, forall_const, Submodule.mem_bot]
  exact ⟨fun h ↦ by simpa using h 1, fun hx a ↦ by simp [hx]⟩

/-- Inclusion of ideals reverses inclusion of $\mathfrak{a}$-torsion submodules. -/
theorem idealTorsion_anti {𝔞 𝔟 : Ideal A} (h : 𝔞 ≤ 𝔟) :
    M.idealTorsion B 𝔟 ≤ M.idealTorsion B 𝔞 := Submodule.torsionBySet_le_torsionBySet_of_subset h

variable {B}

/-- The **$\mathfrak{a}$-torsion $A$-submodule** `M[𝔞](I)` inside `M.IdealPoint I`. -/
@[expose] noncomputable def idealPointTorsion (I : Ideal B) [Fact (IsAdic I)] (𝔞 : Ideal A) :
    Submodule A (M.IdealPoint I) := Submodule.torsionBySet A (M.IdealPoint I) 𝔞

/-- Unfold `M.idealPointTorsion I 𝔞` as `Submodule.torsionBySet`. -/
theorem idealPointTorsion_def (I : Ideal B) [Fact (IsAdic I)] (𝔞 : Ideal A) :
    M.idealPointTorsion I 𝔞 = Submodule.torsionBySet A (M.IdealPoint I) 𝔞 := rfl

/-- An ideal point lies in `M.idealPointTorsion I 𝔞` iff every scalar in `𝔞` annihilates it. -/
@[grind =] theorem mem_idealPointTorsion_iff (I : Ideal B) [Fact (IsAdic I)] (𝔞 : Ideal A)
    (x : M.IdealPoint I) : x ∈ M.idealPointTorsion I 𝔞 ↔ ∀ a ∈ 𝔞, a • x = 0 := by
  simp [idealPointTorsion_def]

/-- The **$a$-torsion $A$-submodule** `M[a](I)` inside `M.IdealPoint I`. -/
@[expose] noncomputable def idealPointElemTorsion (I : Ideal B) [Fact (IsAdic I)] (a : A) :
    Submodule A (M.IdealPoint I) := Submodule.torsionBy A (M.IdealPoint I) a

/-- Unfold `M.idealPointElemTorsion I a` as `Submodule.torsionBy`. -/
theorem idealPointElemTorsion_def (I : Ideal B) [Fact (IsAdic I)] (a : A) :
    M.idealPointElemTorsion I a = Submodule.torsionBy A (M.IdealPoint I) a := rfl

/-- An ideal point lies in `M.idealPointElemTorsion I a` iff `a • x = 0`. -/
@[simp, grind =] theorem mem_idealPointElemTorsion_iff (I : Ideal B) [Fact (IsAdic I)] (a : A)
    (x : M.IdealPoint I) : x ∈ M.idealPointElemTorsion I a ↔ a • x = 0 := Iff.rfl

/-- Inside `M.IdealPoint I`, $a$-torsion agrees with `(Ideal.span {a})`-torsion. -/
theorem idealPointElemTorsion_eq_idealPointTorsion_span (I : Ideal B) [Fact (IsAdic I)] (a : A) :
    M.idealPointElemTorsion I a = M.idealPointTorsion I (Ideal.span {a}) :=
  (Submodule.torsionBySet_span_singleton_eq a).symm

end Torsion

end FormalModule

namespace FormalModuleHom

section TorsionFunctoriality

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  {F G : FormalGroup R} [F.IsComm] [G.IsComm] {M : FormalModule A F} {N : FormalModule A G}
  (B : Type*) [CommRing B] [Algebra R B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]

/-- Every formal `A`-module homomorphism maps `M.idealTorsion B 𝔞` into `N.idealTorsion B 𝔞`. -/
theorem map_idealTorsion_le (f : FormalModuleHom M N) (𝔞 : Ideal A) :
    (M.idealTorsion B 𝔞).map (f.toTopNilpotentPointLinearMap B) ≤ N.idealTorsion B 𝔞 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, FormalModule.mem_idealTorsion_iff] at hx
  rw [FormalModule.mem_idealTorsion_iff]
  intro a ha
  rw [← LinearMap.map_smul, hx a ha, map_zero]

/-- Induced `A`-linear map `M.idealTorsion B 𝔞 →ₗ[A] N.idealTorsion B 𝔞`. -/
@[expose] noncomputable def idealTorsionLinearMap (f : FormalModuleHom M N) (𝔞 : Ideal A) :
    M.idealTorsion B 𝔞 →ₗ[A] N.idealTorsion B 𝔞 :=
  (f.toTopNilpotentPointLinearMap B).restrict fun _ hx ↦
    f.map_idealTorsion_le B 𝔞 (Submodule.mem_map_of_mem hx)

/-- Underlying point of `f.idealTorsionLinearMap B 𝔞 x`. -/
@[simp] theorem coe_idealTorsionLinearMap (f : FormalModuleHom M N) (𝔞 : Ideal A)
    (x : M.idealTorsion B 𝔞) :
    (f.idealTorsionLinearMap B 𝔞 x : N.TopNilpotentPoint B) =
      f.toTopNilpotentPointLinearMap B x := rfl

/-- Every formal `A`-module homomorphism maps `M.elemTorsion B a` into `N.elemTorsion B a`. -/
theorem map_elemTorsion_le (f : FormalModuleHom M N) (a : A) :
    (M.elemTorsion B a).map (f.toTopNilpotentPointLinearMap B) ≤ N.elemTorsion B a := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, FormalModule.mem_elemTorsion_iff] at hx
  rw [FormalModule.mem_elemTorsion_iff, ← LinearMap.map_smul, hx, map_zero]

/-- Induced `A`-linear map `M.elemTorsion B a →ₗ[A] N.elemTorsion B a` on `a`-torsion. -/
@[expose] noncomputable def elemTorsionLinearMap (f : FormalModuleHom M N) (a : A) :
    M.elemTorsion B a →ₗ[A] N.elemTorsion B a :=
  (f.toTopNilpotentPointLinearMap B).restrict fun _ hx ↦
    f.map_elemTorsion_le B a (Submodule.mem_map_of_mem hx)

/-- Underlying point of `f.elemTorsionLinearMap B a x`. -/
@[simp] theorem coe_elemTorsionLinearMap (f : FormalModuleHom M N) (a : A)
    (x : M.elemTorsion B a) :
    (f.elemTorsionLinearMap B a x : N.TopNilpotentPoint B) =
      f.toTopNilpotentPointLinearMap B x := rfl

variable {B}

/-- Every formal `A`-module homomorphism maps `M.idealPointTorsion I 𝔞` into
`N.idealPointTorsion I 𝔞`. -/
theorem map_idealPointTorsion_le (f : FormalModuleHom M N) (I : Ideal B) [Fact (IsAdic I)]
    (𝔞 : Ideal A) :
    (M.idealPointTorsion I 𝔞).map (f.toIdealPointLinearMap I) ≤ N.idealPointTorsion I 𝔞 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, FormalModule.mem_idealPointTorsion_iff] at hx
  rw [FormalModule.mem_idealPointTorsion_iff]
  intro a ha
  rw [← LinearMap.map_smul, hx a ha, map_zero]

/-- Induced `A`-linear map `M.idealPointTorsion I 𝔞 →ₗ[A] N.idealPointTorsion I 𝔞`. -/
@[expose] noncomputable def idealPointTorsionLinearMap (f : FormalModuleHom M N) (I : Ideal B)
    [Fact (IsAdic I)] (𝔞 : Ideal A) :
    M.idealPointTorsion I 𝔞 →ₗ[A] N.idealPointTorsion I 𝔞 :=
  (f.toIdealPointLinearMap I).restrict fun _ hx ↦
    f.map_idealPointTorsion_le I 𝔞 (Submodule.mem_map_of_mem hx)

/-- Underlying ideal point of `f.idealPointTorsionLinearMap I 𝔞 x`. -/
@[simp] theorem coe_idealPointTorsionLinearMap (f : FormalModuleHom M N) (I : Ideal B)
    [Fact (IsAdic I)] (𝔞 : Ideal A) (x : M.idealPointTorsion I 𝔞) :
    (f.idealPointTorsionLinearMap I 𝔞 x : N.IdealPoint I) = f.toIdealPointLinearMap I x := rfl

/-- Every formal `A`-module homomorphism maps `M.idealPointElemTorsion I a` into
`N.idealPointElemTorsion I a`. -/
theorem map_idealPointElemTorsion_le (f : FormalModuleHom M N) (I : Ideal B) [Fact (IsAdic I)]
    (a : A) :
    (M.idealPointElemTorsion I a).map (f.toIdealPointLinearMap I) ≤
      N.idealPointElemTorsion I a := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, FormalModule.mem_idealPointElemTorsion_iff] at hx
  rw [FormalModule.mem_idealPointElemTorsion_iff, ← LinearMap.map_smul, hx, map_zero]

/-- Induced `A`-linear map `M.idealPointElemTorsion I a →ₗ[A] N.idealPointElemTorsion I a`. -/
@[expose] noncomputable def idealPointElemTorsionLinearMap (f : FormalModuleHom M N) (I : Ideal B)
    [Fact (IsAdic I)] (a : A) :
    M.idealPointElemTorsion I a →ₗ[A] N.idealPointElemTorsion I a :=
  (f.toIdealPointLinearMap I).restrict fun _ hx ↦
    f.map_idealPointElemTorsion_le I a (Submodule.mem_map_of_mem hx)

/-- Underlying ideal point of `f.idealPointElemTorsionLinearMap I a x`. -/
@[simp] theorem coe_idealPointElemTorsionLinearMap (f : FormalModuleHom M N) (I : Ideal B)
    [Fact (IsAdic I)] (a : A) (x : M.idealPointElemTorsion I a) :
    (f.idealPointElemTorsionLinearMap I a x : N.IdealPoint I) = f.toIdealPointLinearMap I x := rfl

end TorsionFunctoriality

end FormalModuleHom

namespace FormalModuleIso

section TorsionFunctoriality

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  {F G : FormalGroup R} [F.IsComm] [G.IsComm] {M : FormalModule A F} {N : FormalModule A G}
  (B : Type*) [CommRing B] [Algebra R B] [UniformSpace B] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] [IsTopologicalRing B] [IsLinearTopology B B]

/-- A formal `A`-module isomorphism `e` induces `M.idealTorsion B 𝔞 ≃ₗ[A] N.idealTorsion B 𝔞`. -/
@[expose] noncomputable def idealTorsionLinearEquiv (e : FormalModuleIso M N) (𝔞 : Ideal A) :
    M.idealTorsion B 𝔞 ≃ₗ[A] N.idealTorsion B 𝔞 :=
  LinearEquiv.ofLinearMap (e.toHom.idealTorsionLinearMap B 𝔞) (e.invHom.idealTorsionLinearMap B 𝔞)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa using (e.toTopNilpotentPointLinearEquiv B).apply_symm_apply x.val)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa using (e.toTopNilpotentPointLinearEquiv B).symm_apply_apply x.val)

/-- Underlying point of `e.idealTorsionLinearEquiv B 𝔞 x`. -/
@[simp] theorem coe_idealTorsionLinearEquiv (e : FormalModuleIso M N) (𝔞 : Ideal A)
    (x : M.idealTorsion B 𝔞) :
    (e.idealTorsionLinearEquiv B 𝔞 x : N.TopNilpotentPoint B) =
      e.toTopNilpotentPointLinearEquiv B x := rfl

/-- Underlying point of `(e.idealTorsionLinearEquiv B 𝔞).symm y`. -/
@[simp] theorem coe_idealTorsionLinearEquiv_symm (e : FormalModuleIso M N) (𝔞 : Ideal A)
    (y : N.idealTorsion B 𝔞) :
    ((e.idealTorsionLinearEquiv B 𝔞).symm y : M.TopNilpotentPoint B) =
      (e.toTopNilpotentPointLinearEquiv B).symm y := rfl

/-- A formal `A`-module isomorphism `e` induces `M.elemTorsion B a ≃ₗ[A] N.elemTorsion B a`. -/
@[expose] noncomputable def elemTorsionLinearEquiv (e : FormalModuleIso M N) (a : A) :
    M.elemTorsion B a ≃ₗ[A] N.elemTorsion B a :=
  LinearEquiv.ofLinearMap (e.toHom.elemTorsionLinearMap B a) (e.invHom.elemTorsionLinearMap B a)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa using (e.toTopNilpotentPointLinearEquiv B).apply_symm_apply x.val)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa using (e.toTopNilpotentPointLinearEquiv B).symm_apply_apply x.val)

/-- Underlying point of `e.elemTorsionLinearEquiv B a x`. -/
@[simp] theorem coe_elemTorsionLinearEquiv (e : FormalModuleIso M N) (a : A)
    (x : M.elemTorsion B a) :
    (e.elemTorsionLinearEquiv B a x : N.TopNilpotentPoint B) =
      e.toTopNilpotentPointLinearEquiv B x := rfl

/-- Underlying point of `(e.elemTorsionLinearEquiv B a).symm y`. -/
@[simp] theorem coe_elemTorsionLinearEquiv_symm (e : FormalModuleIso M N) (a : A)
    (y : N.elemTorsion B a) :
    ((e.elemTorsionLinearEquiv B a).symm y : M.TopNilpotentPoint B) =
      (e.toTopNilpotentPointLinearEquiv B).symm y := rfl

variable {B}

/-- A formal `A`-module isomorphism `e` induces
`M.idealPointTorsion I 𝔞 ≃ₗ[A] N.idealPointTorsion I 𝔞`. -/
@[expose] noncomputable def idealPointTorsionLinearEquiv (e : FormalModuleIso M N) (I : Ideal B)
    [Fact (IsAdic I)] (𝔞 : Ideal A) :
    M.idealPointTorsion I 𝔞 ≃ₗ[A] N.idealPointTorsion I 𝔞 :=
  LinearEquiv.ofLinearMap (e.toHom.idealPointTorsionLinearMap I 𝔞)
    (e.invHom.idealPointTorsionLinearMap I 𝔞)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa using (e.toIdealPointLinearEquiv I).apply_symm_apply x.val)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa using (e.toIdealPointLinearEquiv I).symm_apply_apply x.val)

/-- Underlying ideal point of `e.idealPointTorsionLinearEquiv I 𝔞 x`. -/
@[simp] theorem coe_idealPointTorsionLinearEquiv (e : FormalModuleIso M N) (I : Ideal B)
    [Fact (IsAdic I)] (𝔞 : Ideal A) (x : M.idealPointTorsion I 𝔞) :
    (e.idealPointTorsionLinearEquiv I 𝔞 x : N.IdealPoint I) =
      e.toIdealPointLinearEquiv I x := rfl

/-- Underlying ideal point of `(e.idealPointTorsionLinearEquiv I 𝔞).symm y`. -/
@[simp] theorem coe_idealPointTorsionLinearEquiv_symm (e : FormalModuleIso M N) (I : Ideal B)
    [Fact (IsAdic I)] (𝔞 : Ideal A) (y : N.idealPointTorsion I 𝔞) :
    ((e.idealPointTorsionLinearEquiv I 𝔞).symm y : M.IdealPoint I) =
      (e.toIdealPointLinearEquiv I).symm y := rfl

/-- A formal `A`-module isomorphism `e` induces
`M.idealPointElemTorsion I a ≃ₗ[A] N.idealPointElemTorsion I a`. -/
@[expose] noncomputable def idealPointElemTorsionLinearEquiv (e : FormalModuleIso M N)
    (I : Ideal B) [Fact (IsAdic I)] (a : A) :
    M.idealPointElemTorsion I a ≃ₗ[A] N.idealPointElemTorsion I a :=
  LinearEquiv.ofLinearMap (e.toHom.idealPointElemTorsionLinearMap I a)
    (e.invHom.idealPointElemTorsionLinearMap I a)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa using (e.toIdealPointLinearEquiv I).apply_symm_apply x.val)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa using (e.toIdealPointLinearEquiv I).symm_apply_apply x.val)

/-- Underlying ideal point of `e.idealPointElemTorsionLinearEquiv I a x`. -/
@[simp] theorem coe_idealPointElemTorsionLinearEquiv (e : FormalModuleIso M N) (I : Ideal B)
    [Fact (IsAdic I)] (a : A) (x : M.idealPointElemTorsion I a) :
    (e.idealPointElemTorsionLinearEquiv I a x : N.IdealPoint I) =
      e.toIdealPointLinearEquiv I x := rfl

/-- Underlying ideal point of `(e.idealPointElemTorsionLinearEquiv I a).symm y`. -/
@[simp] theorem coe_idealPointElemTorsionLinearEquiv_symm (e : FormalModuleIso M N) (I : Ideal B)
    [Fact (IsAdic I)] (a : A) (y : N.idealPointElemTorsion I a) :
    ((e.idealPointElemTorsionLinearEquiv I a).symm y : M.IdealPoint I) =
      (e.toIdealPointLinearEquiv I).symm y := rfl

end TorsionFunctoriality

end FormalModuleIso

end PaperLib.FormalGroup
