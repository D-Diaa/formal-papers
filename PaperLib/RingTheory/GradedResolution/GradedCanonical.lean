module

public import PaperLib.RingTheory.CohenMacaulay.PerfectModule
public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.Comparison

import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.BettiSplitting
import PaperLib.RingTheory.GradedResolution.MinimalResolution
import PaperLib.RingTheory.GradedResolution.RegularSequencePowers
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.DirectSum.Internal

/-!
# Graded `Ext`, Graded Canonical Modules, and Canonical Betti Duality

Over a field `k` and finite variable type `V`, this module equips the polynomial ring
`R = MvPolynomial V k` with its standard `ℤ`-grading `TauCeti.mvPolynomialGrade V k` and canonical
graded ring object `ω_R = R(-|V|)` (`TauCeti.polyCanonicalRingObj`), constructs the internal
`ℤ`-graded `Ext` module `TauCeti.gradedExtObj` and graded canonical module
`TauCeti.gradedCanonicalObj`, and proves canonical Betti duality and perfection of the graded
canonical module for perfect / Cohen–Macaulay graded modules of codimension `c`.

## Main declarations

* `TauCeti.polyCanonicalRingObj`, `TauCeti.gradedExtObj`, `TauCeti.toModuleCat_gradedExtObj`,
  `TauCeti.pieceGradedExtObjEquiv`, `TauCeti.gradedExtPrecomp`, `TauCeti.gradedExtPostcomp`,
  `TauCeti.gradedCanonicalObj`: graded `Ext` module, functorial pre/post-composition maps,
  graded canonical ring object `R(-|V|)`, and graded canonical module `Ext_R^c(M, R(-|V|))`.
* `TauCeti.subsingleton_ext_of_isPerfect_polyPd`, `TauCeti.polyBetti_gradedCanonicalObj`,
  `TauCeti.polyBetti_gradedCanonicalObj_shiftObj`,
  `TauCeti.polyBetti_gradedCanonicalObj_of_isPerfect`,
  `TauCeti.polyBetti_gradedCanonicalObj_shiftObj_of_isPerfect`,
  `TauCeti.polyPd_gradedCanonicalObj`, `TauCeti.isPerfect_gradedCanonicalObj`:
  dual minimal graded free resolution, canonical Betti duality, and perfection of the graded
  canonical module for perfect / Cohen–Macaulay graded modules.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits RingTheory.Sequence

/-! ### 1. Graded `Ext` module and graded canonical module -/

section GradedExtAndCanonical

universe u

/-- The graded canonical module `ω_R = R(-|V|)` of `MvPolynomial V k`, realized as the regular
graded module shifted by `Fintype.card V`. -/
noncomputable def polyCanonicalRingObj (V k : Type u) [CommRing k] [Fintype V] :
    GradedModuleCat.{u} (mvPolynomialGrade V k) :=
  let _ := mvPolynomialGradedAlgebra V k
  (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).shiftObj (Fintype.card V : ℤ)

/-- Definitional formula for `TauCeti.polyCanonicalRingObj`. -/
theorem polyCanonicalRingObj_def (V k : Type u) [CommRing k] [Fintype V] :
    let _ := mvPolynomialGradedAlgebra V k
    polyCanonicalRingObj V k =
      (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).shiftObj (Fintype.card V : ℤ) :=
  rfl

/-- The graded canonical ring object `polyCanonicalRingObj V k` is finitely generated over
`MvPolynomial V k`. -/
instance instModuleFinitePolyCanonicalRingObj (V k : Type u) [CommRing k] [Fintype V] :
    Module.Finite (MvPolynomial V k) (polyCanonicalRingObj V k) :=
  inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k))

section GradedExtConstruction

variable {V k : Type u} [Field k]

attribute [local instance] mvPolynomialGradedAlgebra

/-- Scalar tower `k → MvPolynomial V k → Ext X Y c` on `ModuleCat` `Ext` groups. -/
instance instIsScalarTowerExtModuleCat
    (X Y : ModuleCat.{u} (MvPolynomial V k)) (c : ℕ) :
    IsScalarTower k (MvPolynomial V k) (Ext.{u} X Y c) where
  smul_assoc a r x := by
    have hsmul : (a • r) • (𝟙 Y : Y ⟶ Y) = a • (r • (𝟙 Y : Y ⟶ Y)) := by
      rw [Algebra.smul_def, mul_smul]
      rfl
    rw [Ext.smul_eq_comp_mk₀ x (a • r), hsmul, Ext.mk₀_smul, Ext.comp_smul,
      ← Ext.smul_eq_comp_mk₀]

private noncomputable def gradedSmulShiftHom (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    {q : ℤ} (a : MvPolynomial V k) (ha : a ∈ mvPolynomialGrade V k q) (j : ℤ) :
    ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ j).functor.obj N ⟶
      ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ (j - q)).functor.obj N :=
  let f : N.shiftObj j ⟶ N.shiftObj (j - q) :=
    GradedModuleCat.ofHom (M := N.shiftObj j) (N := N.shiftObj (j - q))
      (LinearMap.lsmul (MvPolynomial V k) N a)
      (LinearMap.isHomogeneous_def.mpr fun r z hz ↦ by
        rw [add_zero]
        rw [GradedModuleCat.mem_shiftObj_piece_iff] at hz ⊢
        have hmem := SetLike.GradedSMul.smul_mem ha hz
        have heq : q + (r - j) = r - (j - q) := by omega
        rwa [vadd_eq_add, heq] at hmem)
  (GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) j).hom.app N ≫ f ≫
    (GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) (j - q)).inv.app N

private theorem toModuleCat_gradedSmulShiftHom_comp
    (N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    {q : ℤ} (a : MvPolynomial V k) (ha : a ∈ mvPolynomialGrade V k q) (j : ℤ) :
    GradedModuleCat.toModuleCat.map (gradedSmulShiftHom N a ha j) ≫
        (GradedModuleCat.shiftPowCompToModuleCatIso (mvPolynomialGrade V k) (j - q)).hom.app N =
      (GradedModuleCat.shiftPowCompToModuleCatIso (mvPolynomialGrade V k) j).hom.app N ≫
        (a • 𝟙 (GradedModuleCat.toModuleCat.obj N)) := by
  apply ModuleCat.hom_ext
  ext z
  have hcancel :
      ((GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) (j - q)).hom.app N).hom
        (((GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) (j - q)).inv.app N).hom
          (a • ((GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) j).hom.app N).hom z)) =
      a • ((GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) j).hom.app N).hom z :=
    LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom
      ((GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) (j - q)).inv_hom_id_app N)) _
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    GradedModuleCat.shiftPowCompToModuleCatIso_hom_app_hom,
    GradedModuleCat.shiftPowCompToModuleCatIso_hom_app_hom, ModuleCat.hom_smul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply]
  exact hcancel

private theorem gradedExtForgetComponent_smul (M N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    {c : ℕ} {p q : ℤ} {a : MvPolynomial V k} (ha : a ∈ mvPolynomialGrade V k q)
    (x : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M N c (-p)) :
    a • GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-p) x =
      GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-p - q)
        (x.comp (Ext.mk₀ (gradedSmulShiftHom N a ha (-p))) (add_zero c)) := by
  rw [Ext.smul_eq_comp_mk₀, GradedModuleCat.gradedExtForgetComponent_apply,
    GradedModuleCat.gradedExtForgetComponent_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, toModuleCat_gradedSmulShiftHom_comp]

section FiniteVars

variable [Finite V]

private theorem gradedExtForgetComponent_eq_comp_lof
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (c : ℕ) (j : ℤ) :
    GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c j =
      (GradedModuleCat.gradedExtForgetEquiv M N c).toLinearMap.comp
        (DirectSum.lof k ℤ
          (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M N c) j) := by
  ext x
  simp [DirectSum.lof_eq_of, ← GradedModuleCat.gradedExtForgetComponent_apply]

/-- Each degree component `gradedExtForgetComponent` is injective when `M` is finitely generated. -/
theorem gradedExtForgetComponent_injective
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (c : ℕ) (j : ℤ) :
    Function.Injective
      (GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c j) := by
  rw [gradedExtForgetComponent_eq_comp_lof]
  exact (GradedModuleCat.gradedExtForgetEquiv M N c).injective.comp (DirectSum.of_injective j)

/-- Internal `ℤ`-grading on `Ext.{u} (toModuleCat.obj M) (toModuleCat.obj N) c` with degree-`p`
piece equal to the range of `gradedExtForgetComponent` at `-p`. -/
noncomputable def gradedExtInternalGrading
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (c : ℕ) :
    InternalGrading k
      (Ext.{u} (GradedModuleCat.toModuleCat.obj M) (GradedModuleCat.toModuleCat.obj N) c) ℤ where
  piece p :=
    LinearMap.range (GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-p))
  isInternal := by
    have hInt := ((DirectSum.isInternal_summand (R := k)
      (M := GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M N c)).comp_equiv
        (Equiv.neg ℤ)).map_linearEquiv (GradedModuleCat.gradedExtForgetEquiv M N c)
    convert hInt using 1
    funext p
    simp only [Function.comp_apply, DirectSum.summand_def, Equiv.neg_apply,
      ← LinearMap.range_comp, ← gradedExtForgetComponent_eq_comp_lof]

/-- Compatibility of `MvPolynomial V k`-scalar multiplication with `gradedExtInternalGrading`. -/
instance instGradedSMulGradedExtInternalGrading
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (c : ℕ) :
    SetLike.GradedSMul (mvPolynomialGrade V k) (gradedExtInternalGrading M N c).piece where
  smul_mem {q p} a y ha hy := by
    change y ∈ LinearMap.range
      (GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-p)) at hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    have heq : -p - q = -(q + p) := by omega
    rw [gradedExtForgetComponent_smul M N ha x]
    change GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-p - q) _ ∈
      LinearMap.range
        (GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-(q + p)))
    rw [← heq]
    exact LinearMap.mem_range_self _ _

end FiniteVars

end GradedExtConstruction

/-- The internal `ℤ`-graded `Ext` module `Ext_R^c(M, N)` over `R = MvPolynomial V k`, equipping
`Ext.{u} (toModuleCat.obj M) (toModuleCat.obj N) c` with degree-`p` piece equal to the image of
`GradedExt (shift 𝒜) M N c (-p)` under `gradedExtForgetComponent`. -/
noncomputable def gradedExtObj (V k : Type u) [Field k] [Finite V]
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (c : ℕ) : GradedModuleCat.{u} (mvPolynomialGrade V k) :=
  let _ := mvPolynomialGradedAlgebra V k
  { carrier := Ext.{u} (GradedModuleCat.toModuleCat.obj M) (GradedModuleCat.toModuleCat.obj N) c
    grading := gradedExtInternalGrading M N c }

section GradedExtAPI

variable {V k : Type u} [Field k] [Finite V]

attribute [local instance] mvPolynomialGradedAlgebra

/-- Definitional formula for `TauCeti.gradedExtObj` in terms of its underlying `Ext` module and
internal grading. -/
theorem gradedExtObj_def (M N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (c : ℕ) :
    (gradedExtObj V k M N c).carrier =
        Ext.{u} (GradedModuleCat.toModuleCat.obj M) (GradedModuleCat.toModuleCat.obj N) c ∧
      ∀ p : ℤ, (gradedExtObj V k M N c).grading.piece p =
        LinearMap.range
          (GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-p)) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Membership in the degree-`p` piece of `gradedExtObj V k M N c`. -/
theorem mem_gradedExtObj_piece_iff
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (c : ℕ) (p : ℤ) (y : gradedExtObj V k M N c) :
    y ∈ (gradedExtObj V k M N c).grading.piece p ↔
      ∃ x : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M N c (-p),
        GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-p) x = y :=
  Iff.rfl

/-- The underlying `MvPolynomial V k`-module of `gradedExtObj V k M N c` is
`ModuleCat.of (MvPolynomial V k) (Ext.{u} (toModuleCat.obj M) (toModuleCat.obj N) c)`. -/
@[simp, grind =]
theorem toModuleCat_gradedExtObj (M N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (c : ℕ) :
    GradedModuleCat.toModuleCat.obj (gradedExtObj V k M N c) =
      ModuleCat.of (MvPolynomial V k)
        (Ext.{u} (GradedModuleCat.toModuleCat.obj M) (GradedModuleCat.toModuleCat.obj N) c) :=
  rfl

/-- Canonical `k`-linear equivalence between the degree-`p` piece of `gradedExtObj V k M N c` and
`GradedExt (shift 𝒜) M N c (-p)`. -/
noncomputable def pieceGradedExtObjEquiv
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (c : ℕ) (p : ℤ) :
    (gradedExtObj V k M N c).grading.piece p ≃ₗ[k]
      GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M N c (-p) :=
  (LinearEquiv.ofInjective
    (GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-p))
    (gradedExtForgetComponent_injective M N c (-p))).symm

/-- Coercing `(pieceGradedExtObjEquiv M N c p).symm` applies `gradedExtForgetComponent`. -/
@[simp, grind =]
theorem coe_pieceGradedExtObjEquiv_symm_apply
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (c : ℕ) (p : ℤ)
    (x : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M N c (-p)) :
    (((pieceGradedExtObjEquiv M N c p).symm x :
      (gradedExtObj V k M N c).grading.piece p) : gradedExtObj V k M N c) =
      GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-p) x :=
  rfl

/-- Applying `gradedExtForgetComponent` to `pieceGradedExtObjEquiv M N c p y` recovers `y`. -/
@[simp, grind =]
theorem gradedExtForgetComponent_pieceGradedExtObjEquiv
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (c : ℕ) (p : ℤ) (y : (gradedExtObj V k M N c).grading.piece p) :
    GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-p)
        (pieceGradedExtObjEquiv M N c p y) =
      (y : gradedExtObj V k M N c) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective
    (GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N c (-p))
    (gradedExtForgetComponent_injective M N c (-p))).apply_symm_apply y)

/-- A degree-zero `Ext` class `Ext.mk₀ u` lies in the degree-`p` piece of `gradedExtObj V k M N 0`
if and only if `u.hom` is homogeneous of internal degree `p`. -/
theorem mk₀_mem_gradedExtObj_zero_piece_iff
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (p : ℤ)
    (u : GradedModuleCat.toModuleCat.obj M ⟶ GradedModuleCat.toModuleCat.obj N) :
    (Ext.mk₀ u : gradedExtObj V k M N 0) ∈ (gradedExtObj V k M N 0).grading.piece p ↔
      LinearMap.IsHomogeneous u.hom M.grading.piece N.grading.piece p := by
  change (∃ x : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M N 0 (-p),
    GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N 0 (-p) x = Ext.mk₀ u) ↔
    LinearMap.IsHomogeneous u.hom M.grading.piece N.grading.piece p
  constructor
  · rintro ⟨x, hx⟩
    have hx' : GradedModuleCat.gradedExtForget (mvPolynomialGrade V k) M N 0
        (DirectSum.of _ (-p) x) = Ext.mk₀ u := by
      rwa [GradedModuleCat.gradedExtForget_of, ← GradedModuleCat.gradedExtForgetComponent_apply]
    rw [GradedModuleCat.gradedExtForget_zero, LinearEquiv.coe_coe,
      GradedModuleCat.gradedExtZeroForgetEquiv_of] at hx'
    let g : M ⟶ N.shiftObj (-p) :=
      GradedModuleCat.homShiftPowEquiv (mvPolynomialGrade V k) M N (-p)
        (Ext.linearEquiv₀ (R := k) x)
    have hmk : (Ext.linearEquiv₀ (R := k) (X := GradedModuleCat.toModuleCat.obj M)
        (Y := GradedModuleCat.toModuleCat.obj N)).symm (ModuleCat.ofHom g.hom) =
        Ext.mk₀ (ModuleCat.ofHom g.hom) := rfl
    rw [hmk] at hx'
    have hgu : ModuleCat.ofHom (X := GradedModuleCat.toModuleCat.obj M)
        (Y := GradedModuleCat.toModuleCat.obj N) g.hom = u :=
      (Ext.mk₀_bijective (GradedModuleCat.toModuleCat.obj M)
        (GradedModuleCat.toModuleCat.obj N)).1 hx'
    have hfg : (g.hom : M → N) = u.hom := congrArg (fun h ↦ (h.hom : M → N)) hgu
    refine LinearMap.isHomogeneous_def.mpr fun q z hz ↦ ?_
    have hg_hom : LinearMap.IsHomogeneous g.hom M.grading.piece N.grading.piece p := by
      simpa only [zero_sub, neg_neg] using
        (_root_.LinearMap.isHomogeneous_shiftObj_iff (M := M) (N := N) g.hom (-p) 0).1
          g.isHomogeneous
    have hz' := LinearMap.isHomogeneous_def.mp hg_hom q z hz
    rwa [← congrFun hfg z]
  · intro hu
    let fLin : M →ₗ[MvPolynomial V k] N :=
      { toFun := u.hom, map_add' := u.hom.map_add, map_smul' := u.hom.map_smul }
    have hf : LinearMap.IsHomogeneous fLin M.grading.piece N.grading.piece p :=
      LinearMap.isHomogeneous_def.mpr fun q z hz ↦ LinearMap.isHomogeneous_def.mp hu q z hz
    let g : M ⟶ N.shiftObj (-p) :=
      GradedModuleCat.ofHom fLin
        ((_root_.LinearMap.isHomogeneous_shiftObj_iff (M := M) (N := N) fLin (-p) 0).2
          (by simpa only [zero_sub, neg_neg] using hf))
    let x : GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M N 0 (-p) :=
      (Ext.linearEquiv₀ (R := k)).symm
        ((GradedModuleCat.homShiftPowEquiv (mvPolynomialGrade V k) M N (-p)).symm g)
    refine ⟨x, ?_⟩
    have hx' : GradedModuleCat.gradedExtForgetComponent (mvPolynomialGrade V k) M N 0 (-p) x =
        GradedModuleCat.gradedExtForget (mvPolynomialGrade V k) M N 0 (DirectSum.of _ (-p) x) := by
      rw [GradedModuleCat.gradedExtForget_of, ← GradedModuleCat.gradedExtForgetComponent_apply]
    rw [hx', GradedModuleCat.gradedExtForget_zero, LinearEquiv.coe_coe,
      GradedModuleCat.gradedExtZeroForgetEquiv_of]
    simp only [x, LinearEquiv.apply_symm_apply]
    exact congrArg Ext.mk₀ (ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl)

private theorem module_finite_ext_of_finite {R : Type u} [CommRing R] [IsNoetherianRing R]
    (X Y : ModuleCat.{u} R) [Module.Finite R X] [Module.Finite R Y] (c : ℕ) :
    Module.Finite R (Ext.{u} X Y c) := by
  induction c generalizing X with
  | zero =>
    obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' R X
    let e0 : Ext.{u} X Y 0 ≃ₗ[R] (X →ₗ[R] Y) :=
      (Ext.linearEquiv₀ (R := R)).trans (ModuleCat.homLinearEquiv (S := R))
    let emb : (X →ₗ[R] Y) →ₗ[R] (Fin n → Y) :=
      { toFun f i := f (φ (Pi.single i 1)), map_add' _ _ := rfl, map_smul' _ _ := rfl }
    have hemb : Function.Injective emb := fun f₁ f₂ h ↦ LinearMap.ext fun x ↦ by
      obtain ⟨v, rfl⟩ := hφ x
      have hv : v = ∑ i : Fin n, v i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
      rw [hv, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [map_smul]; exact congrArg (v i • ·) (congrFun h i)
    have : IsNoetherian R (Fin n → Y) := isNoetherian_of_isNoetherianRing_of_finite R _
    have : Module.Finite R (LinearMap.range emb) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    exact Module.Finite.equiv ((e0.trans (LinearEquiv.ofInjective emb hemb)).symm)
  | succ m ih =>
    obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' R X
    let F : ModuleCat.{u} R := ModuleCat.of R (Fin n → R)
    let K : ModuleCat.{u} R := ModuleCat.of R (LinearMap.ker φ)
    have : IsNoetherian R F := isNoetherian_of_isNoetherianRing_of_finite R _
    have : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have : Module.Finite R (Ext.{u} K Y m) := ih K
    have : Projective F := ModuleCat.projective_of_categoryTheory_projective F
    let S : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker φ).subtype) (ModuleCat.ofHom φ)
        (ModuleCat.hom_ext <| LinearMap.ext fun z ↦ z.2)
    have hS : S.ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr
          (LinearMap.exact_subtype_ker_map φ)
        mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective _).mpr hφ }
    exact Module.Finite.of_surjective (Ext.precompOfLinear hS.extClass R Y (Nat.one_add m)) fun z ↦
      Ext.contravariant_sequence_exact₃ hS Y z
        ((Ext.subsingleton_of_projective F Y m).elim _ _) (Nat.one_add m)

/-- Whenever `M` and `N` are finitely generated over `MvPolynomial V k`, so is
`gradedExtObj V k M N c`. -/
instance instModuleFiniteGradedExtObj (M N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] [Module.Finite (MvPolynomial V k) N] (c : ℕ) :
    Module.Finite (MvPolynomial V k) (gradedExtObj V k M N c) :=
  have : Module.Finite (MvPolynomial V k) (GradedModuleCat.toModuleCat.obj M) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) M)
  have : Module.Finite (MvPolynomial V k) (GradedModuleCat.toModuleCat.obj N) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) N)
  module_finite_ext_of_finite
    (GradedModuleCat.toModuleCat.obj M) (GradedModuleCat.toModuleCat.obj N) c

/-- Contravariant functoriality of `gradedExtObj` in the first variable. -/
noncomputable def gradedExtPrecomp {M' M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) M'] [Module.Finite (MvPolynomial V k) M]
    (f : M' ⟶ M) (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) (c : ℕ) :
    gradedExtObj V k M N c ⟶ gradedExtObj V k M' N c :=
  GradedModuleCat.ofHom
    ((Ext.mk₀ (GradedModuleCat.toModuleCat.map f)).precompOfLinear (MvPolynomial V k)
      (GradedModuleCat.toModuleCat.obj N) (zero_add c))
    (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
      rw [add_zero]; rw [mem_gradedExtObj_piece_iff] at hy ⊢; obtain ⟨x, rfl⟩ := hy
      exact ⟨(Ext.mk₀ f).comp x (zero_add c),
        GradedModuleCat.gradedExtForgetComponent_mk₀_comp f x⟩)

/-- Contravariant isomorphism of `gradedExtObj` induced by an isomorphism in the first variable. -/
noncomputable def gradedExtIsoOfIsoLeft {M' M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) M'] [Module.Finite (MvPolynomial V k) M]
    (e : M' ≅ M) (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) (c : ℕ) :
    gradedExtObj V k M N c ≅ gradedExtObj V k M' N c where
  hom := gradedExtPrecomp e.hom N c
  inv := gradedExtPrecomp e.inv N c
  hom_inv_id := GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    let x' : Ext.{u} (GradedModuleCat.toModuleCat.obj M)
      (GradedModuleCat.toModuleCat.obj N) c := x
    change (Ext.mk₀ (GradedModuleCat.toModuleCat.map e.inv)).comp
      ((Ext.mk₀ (GradedModuleCat.toModuleCat.map e.hom)).comp x' (zero_add c)) (zero_add c) = x'
    rw [Ext.mk₀_comp_mk₀_assoc, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]
  inv_hom_id := GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    let x' : Ext.{u} (GradedModuleCat.toModuleCat.obj M')
      (GradedModuleCat.toModuleCat.obj N) c := x
    change (Ext.mk₀ (GradedModuleCat.toModuleCat.map e.hom)).comp
      ((Ext.mk₀ (GradedModuleCat.toModuleCat.map e.inv)).comp x' (zero_add c)) (zero_add c) = x'
    rw [Ext.mk₀_comp_mk₀_assoc, ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]

/-- Covariant functoriality of `gradedExtObj` in the second variable. -/
noncomputable def gradedExtPostcomp (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M]
    {N N' : GradedModuleCat.{u} (mvPolynomialGrade V k)} (g : N ⟶ N') (c : ℕ) :
    gradedExtObj V k M N c ⟶ gradedExtObj V k M N' c :=
  GradedModuleCat.ofHom
    ((Ext.mk₀ (GradedModuleCat.toModuleCat.map g)).postcompOfLinear (MvPolynomial V k)
      (GradedModuleCat.toModuleCat.obj M) (add_zero c))
    (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
      rw [add_zero]; rw [mem_gradedExtObj_piece_iff] at hy ⊢; obtain ⟨x, rfl⟩ := hy
      exact ⟨x.comp
        (Ext.mk₀ (((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ (-p)).functor.map g))
        (add_zero c), GradedModuleCat.gradedExtForgetComponent_comp_mk₀ g x⟩)

/-- Covariant isomorphism of `gradedExtObj` induced by an isomorphism in the second variable. -/
noncomputable def gradedExtIsoOfIsoRight (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M]
    {N N' : GradedModuleCat.{u} (mvPolynomialGrade V k)} (e : N ≅ N') (c : ℕ) :
    gradedExtObj V k M N c ≅ gradedExtObj V k M N' c where
  hom := gradedExtPostcomp M e.hom c
  inv := gradedExtPostcomp M e.inv c
  hom_inv_id := GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    let x' : Ext.{u} (GradedModuleCat.toModuleCat.obj M)
      (GradedModuleCat.toModuleCat.obj N) c := x
    change (x'.comp (Ext.mk₀ (GradedModuleCat.toModuleCat.map e.hom)) (add_zero c)).comp
      (Ext.mk₀ (GradedModuleCat.toModuleCat.map e.inv)) (add_zero c) = x'
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← CategoryTheory.Functor.map_comp,
      e.hom_inv_id, CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]
  inv_hom_id := GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    let x' : Ext.{u} (GradedModuleCat.toModuleCat.obj M)
      (GradedModuleCat.toModuleCat.obj N') c := x
    change (x'.comp (Ext.mk₀ (GradedModuleCat.toModuleCat.map e.inv)) (add_zero c)).comp
      (Ext.mk₀ (GradedModuleCat.toModuleCat.map e.hom)) (add_zero c) = x'
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← CategoryTheory.Functor.map_comp,
      e.inv_hom_id, CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]

/-- Contravariant connecting morphism on `gradedExtObj` attached to a short exact sequence in the
first variable. -/
noncomputable def gradedExtPrecompExtClass
    {S : ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k))}
    [Module.Finite (MvPolynomial V k) S.X₁] [Module.Finite (MvPolynomial V k) S.X₃]
    (hS : S.ShortExact) (N : GradedModuleCat.{u} (mvPolynomialGrade V k)) (c : ℕ) :
    gradedExtObj V k S.X₁ N c ⟶ gradedExtObj V k S.X₃ N (c + 1) :=
  GradedModuleCat.ofHom
    ((hS.map_of_exact GradedModuleCat.toModuleCat).extClass.precompOfLinear (MvPolynomial V k)
      (GradedModuleCat.toModuleCat.obj N) (Nat.one_add c))
    (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
      rw [add_zero]; rw [mem_gradedExtObj_piece_iff] at hy ⊢; obtain ⟨x, rfl⟩ := hy
      exact ⟨hS.extClass.comp x (Nat.one_add c),
        GradedModuleCat.gradedExtForgetComponent_extClass_comp hS N (Nat.one_add c) x⟩)

/-- Covariant connecting morphism on `gradedExtObj` attached to a short exact sequence in the
second variable. -/
noncomputable def gradedExtPostcompExtClass (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M]
    {S : ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k))}
    (hS : S.ShortExact) (c : ℕ) :
    gradedExtObj V k M S.X₃ c ⟶ gradedExtObj V k M S.X₁ (c + 1) :=
  GradedModuleCat.ofHom
    ((hS.map_of_exact GradedModuleCat.toModuleCat).extClass.postcompOfLinear (MvPolynomial V k)
      (GradedModuleCat.toModuleCat.obj M) rfl)
    (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
      rw [add_zero]; rw [mem_gradedExtObj_piece_iff] at hy ⊢; obtain ⟨x, rfl⟩ := hy
      exact ⟨x.comp
        (hS.map_of_exact ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ (-p)).functor).extClass
        rfl, GradedModuleCat.gradedExtForgetComponent_comp_extClass hS M rfl x⟩)
end GradedExtAPI

/-- The **graded canonical module** `ω_M = Ext_R^c(M, R(-|V|))` of a finitely generated graded
`MvPolynomial V k`-module `M` at codimension `c`. -/
noncomputable def gradedCanonicalObj (V k : Type u) [Field k] [Fintype V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (c : ℕ) : GradedModuleCat.{u} (mvPolynomialGrade V k) :=
  gradedExtObj V k M (polyCanonicalRingObj V k) c

/-- Definitional formula for `TauCeti.gradedCanonicalObj`. -/
theorem gradedCanonicalObj_def (V k : Type u) [Field k] [Fintype V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M] (c : ℕ) :
    gradedCanonicalObj V k M c = gradedExtObj V k M (polyCanonicalRingObj V k) c := rfl

/-- The graded canonical module `gradedCanonicalObj V k M c` is finitely generated over
`MvPolynomial V k`. -/
instance instModuleFiniteGradedCanonicalObj (V k : Type u) [Field k] [Fintype V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M] (c : ℕ) :
    Module.Finite (MvPolynomial V k) (gradedCanonicalObj V k M c) :=
  inferInstanceAs
    (Module.Finite (MvPolynomial V k) (gradedExtObj V k M (polyCanonicalRingObj V k) c))
end GradedExtAndCanonical

/-! ### 2. Dual minimal free resolution and canonical Betti duality -/

section CanonicalBettiDuality

universe u

variable {V k : Type u} [Field k]

attribute [local instance] mvPolynomialGradedAlgebra

/-- **Perfection-to-`Ext`-vanishing bridge**: if a finitely generated graded `MvPolynomial V k`
module `M` is perfect over `MvPolynomial V k` with `polyPd M = c`, then `Ext_R^i(M, R) = 0` for all
`i < c`. -/
theorem subsingleton_ext_of_isPerfect_polyPd [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    {c : ℕ} (hperf : Module.IsPerfect (MvPolynomial V k) M) (hpd : polyPd M = (c : WithBot ℕ)) :
    ∀ i < c, Subsingleton (Ext.{u} (GradedModuleCat.toModuleCat.obj M)
      (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k)) i) := by
  let R := MvPolynomial V k
  have : Nontrivial (ModuleCat.of R M) := hperf.nontrivial
  have hgrade : ((Module.annihilator R M).depth (ModuleCat.of R R) : WithBot ℕ∞) =
      (c : WithBot ℕ∞) := by
    have h1 := (Module.isPerfect_iff_same_univ.mp hperf).2.2.2
    have h2 := polyPd_eq_projectiveDimension M
    rw [hpd] at h2
    change (c : WithBot ℕ∞) = projectiveDimension (ModuleCat.of R M) at h2
    exact h1.trans h2.symm
  have hdepth_ann : (Module.annihilator R M).depth (ModuleCat.of R R) = (c : ℕ∞) :=
    WithBot.coe_inj.mp hgrade
  have hsmul_lt : (Module.annihilator R M) • (⊤ : Submodule R (ModuleCat.of R R)) < ⊤ := by
    rw [lt_top_iff_ne_top, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hperf.annihilator_ne_top
  have hdepth_mod : (GradedModuleCat.toModuleCat.obj M).depth (ModuleCat.of R R) = (c : ℕ∞) := by
    change (ModuleCat.of R M).depth (ModuleCat.of R R) = (c : ℕ∞)
    rw [ModuleCat.depth_eq_depth_of_support_eq (Module.annihilator R M) (ModuleCat.of R M)
      (ModuleCat.of R R) hsmul_lt Module.support_eq_zeroLocus, hdepth_ann]
  intro i hi
  exact ModuleCat.subsingleton_ext_of_lt_depth (by rw [hdepth_mod]; exact Nat.cast_lt.mpr hi)

private theorem mem_idealOfVars_iff_constantCoeff {f : MvPolynomial V k} :
    f ∈ idealOfVars V k ↔ MvPolynomial.constantCoeff f = 0 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,
    ← map_eq_zero_iff (mvPolynomialResidueAlgEquiv V k) (mvPolynomialResidueAlgEquiv V k).injective,
    mvPolynomialResidueAlgEquiv_mk]

private theorem free_sum_freeGenerator {J : Type u} [Fintype J] (d : J → ℤ)
    (y : GradedModuleCat.free (mvPolynomialGrade V k) d) :
    y = ∑ j : J, y j • GradedModuleCat.freeGenerator j := by
  classical
  induction y using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv =>
      simp only [DirectSum.add_apply, add_smul, Finset.sum_add_distrib, ← hu, ← hv]
  | of i a =>
      symm; rw [Finset.sum_eq_single i]
      · rw [DirectSum.of_eq_same, GradedModuleCat.freeGenerator_eq_lof, ← map_smul]
        simp [DirectSum.lof_eq_of]
      · intro j _ hne
        rw [DirectSum.of_eq_of_ne (β := fun _ : J ↦ MvPolynomial V k) i j a hne, zero_smul]
      · intro h; exact absurd (Finset.mem_univ i) h

private theorem free_mem_pos_smul_top_iff {J : Type u} [Finite J] {d : J → ℤ}
    (z : GradedModuleCat.free (mvPolynomialGrade V k) d) :
    z ∈ (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V k i) •
        (⊤ : Submodule k (GradedModuleCat.free (mvPolynomialGrade V k) d)) ↔
      ∀ j : J, z j ∈ idealOfVars V k := by
  cases nonempty_fintype J
  let Apos : Submodule k (MvPolynomial V k) := ⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V k i
  have hApos_le : ∀ a ∈ Apos, a ∈ idealOfVars V k := fun a ha ↦ by
    refine Submodule.iSup_induction (fun i ↦ ⨆ (_ : 0 < i), mvPolynomialGrade V k i)
      (motive := fun x ↦ x ∈ idealOfVars V k) ha (fun i x hx ↦ ?_) (zero_mem _)
      (fun _ _ hx hy ↦ add_mem hx hy)
    refine Submodule.iSup_induction (fun (_ : 0 < i) ↦ mvPolynomialGrade V k i)
      (motive := fun y ↦ y ∈ idealOfVars V k) hx (fun hi y hy ↦ ?_) (zero_mem _)
      (fun _ _ hy₁ hy₂ ↦ add_mem hy₁ hy₂)
    lift i to ℕ using hi.le
    rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hy
    rw [mem_idealOfVars_iff_constantCoeff, MvPolynomial.constantCoeff_eq]
    exact hy.coeff_eq_zero (by simpa using (by omega : i ≠ 0).symm)
  constructor
  · intro hz j
    let proj : GradedModuleCat.free (mvPolynomialGrade V k) d →ₗ[k] MvPolynomial V k :=
      { toFun w := w j, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    change proj z ∈ (idealOfVars V k).restrictScalars k
    refine Submodule.smul_induction_on hz (fun a ha w _ ↦ ?_) (fun _ _ hu hv ↦ ?_)
    · change a * w j ∈ idealOfVars V k
      exact Ideal.mul_mem_right (w j) (idealOfVars V k) (hApos_le a ha)
    · rw [map_add]; exact add_mem hu hv
  · intro hz
    have hmem_pos : ∀ f : MvPolynomial V k, f ∈ idealOfVars V k → f ∈ Apos := fun f hf ↦ by
      have hcc : MvPolynomial.constantCoeff f = 0 := mem_idealOfVars_iff_constantCoeff.mp hf
      rw [MvPolynomial.as_sum f]
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      have hs0 : s ≠ 0 := fun h0 ↦ by
        subst h0
        exact MvPolynomial.mem_support_iff.mp hs (MvPolynomial.constantCoeff_eq f ▸ hcc)
      have hpos : (0 : ℤ) < (s.degree : ℤ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hd0 ↦ hs0 <| by
          ext v; simp only [Finsupp.degree] at hd0
          by_cases hv : v ∈ s.support
          · exact Finset.sum_eq_zero_iff.mp hd0 v hv
          · exact Finsupp.notMem_support_iff.mp hv)
      exact Submodule.mem_iSup_of_mem (s.degree : ℤ)
        (Submodule.mem_iSup_of_mem hpos (monomial_mem_mvPolynomialGrade V k s (f.coeff s)))
    rw [free_sum_freeGenerator d z]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem_smul (hmem_pos (z j) (hz j)) Submodule.mem_top

private theorem isEmpty_minimal_index_of_polyPd_le [Finite V]
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)} [Module.Finite (MvPolynomial V k) M]
    {r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading}
    (hr : r.IsMinimal) {c n : ℕ} (hpd : polyPd M ≤ (c : WithBot ℕ)) (hn : c < n)
    {J : Type u} [Finite J] {d : J → ℤ}
    (e : r.termObj n ≅ GradedModuleCat.free (mvPolynomialGrade V k) d) :
    IsEmpty J := by
  classical
  cases nonempty_fintype J
  refine ⟨fun j₀ ↦ ?_⟩
  have h0 : polyBetti M n (d j₀) = 0 := (polyPd_le_iff M c).mp hpd n hn (d j₀)
  rw [polyBetti_eq_card_of_minimal_free hr e (d j₀)] at h0
  exact (Finset.card_ne_zero (s := Finset.univ.filter fun idx : J ↦ d idx = d j₀)).mpr
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩⟩ h0

private theorem subsingleton_termObj_of_polyPd_le [Finite V]
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)} [Module.Finite (MvPolynomial V k) M]
    {r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading}
    (hr : r.IsMinimal) {c n : ℕ} (hpd : polyPd M ≤ (c : WithBot ℕ)) (hn : c < n)
    {J : Type u} [Finite J] {d : J → ℤ}
    (e : r.termObj n ≅ GradedModuleCat.free (mvPolynomialGrade V k) d) :
    Subsingleton (r.termObj n) := by
  have : IsEmpty J := isEmpty_minimal_index_of_polyPd_le hr hpd hn e
  have : Subsingleton (GradedModuleCat.free (mvPolynomialGrade V k) d) :=
    subsingleton_of_forall_eq 0 fun x ↦ by ext j; exact isEmptyElim j
  exact ((GradedModuleCat.isIso_iff_bijective e.hom).mp inferInstance).1.subsingleton

private theorem polyBetti_free_eq_card {J : Type u} [Fintype J]
    (d : J → ℤ) (i : ℕ) (j : ℤ) :
    polyBetti (GradedModuleCat.free (mvPolynomialGrade V k) d) i j =
      if i = 0 then (Finset.univ.filter fun idx : J ↦ d idx = j).card else 0 := by
  classical
  let 𝒜 := mvPolynomialGrade V k
  let F := GradedModuleCat.free 𝒜 d
  let F0 := GradedModuleCat.free 𝒜 (PEmpty.elim : PEmpty.{u + 1} → ℤ)
  have : Subsingleton F0 := subsingleton_of_forall_eq 0 fun x ↦ by ext idx; exact isEmptyElim idx
  let termF : ℕ → GradedModuleCat.{u} 𝒜
    | 0 => F
    | _ + 1 => F0
  have : ∀ m : ℕ, Subsingleton (termF (m + 1)) := fun _ ↦ inferInstanceAs (Subsingleton F0)
  let res : GradedProjectiveResolution.{u, u, u, u} 𝒜 F.grading :=
    { X := fun n ↦ termF n
      grading := fun n ↦ (termF n).grading
      projective := fun n ↦ by
        cases n <;> exact Module.Projective.directSum_iff.mpr fun _ ↦ inferInstance
      d := fun _ ↦ 0
      π := LinearMap.id
      isHomogeneous_d := fun _ ↦ LinearMap.isHomogeneous_zero _ _ _
      isHomogeneous_π := LinearMap.isHomogeneous_id _
      surjective_π := Function.surjective_id
      exact_d_π := fun x ↦ ⟨fun hx ↦ ⟨0, hx.symm⟩, fun ⟨_, hy⟩ ↦ hy.symm⟩
      exact_d_d := fun n x ↦
        ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩,
         fun _ ↦ by rw [Subsingleton.elim x (0 : termF (n + 1))]; rfl⟩ }
  let iso0 : res.termObj 0 ≅ F := Iso.refl F
  let isoSucc : ∀ m : ℕ, res.termObj (m + 1) ≅ F0 := fun _ ↦ Iso.refl F0
  have hmin : res.IsMinimal := GradedProjectiveResolution.isMinimal_iff.mpr fun n _ ↦ zero_mem _
  cases i with
  | zero =>
      simp only [↓reduceIte]
      exact polyBetti_eq_card_of_minimal_free hmin iso0 j
  | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [polyBetti_eq_card_of_minimal_free hmin (isoSucc m) j]
      simp

private theorem exists_polyBetti_zero_ne_zero_of_nontrivial [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    [Nontrivial M] : ∃ j : ℤ, polyBetti M 0 j ≠ 0 := by
  classical
  by_contra! h0
  obtain ⟨I, hI, deg, r, hr, hiso⟩ := exists_minimal_free_resolution M
  let _ : ∀ n, Fintype (I n) := hI
  let e0 := (hiso 0).some
  have hEmpty : IsEmpty (I 0) := ⟨fun idx ↦ by
    have hcard := h0 (deg 0 idx)
    rw [polyBetti_eq_card_of_minimal_free hr e0 (deg 0 idx)] at hcard
    exact (Finset.card_ne_zero (s := Finset.univ.filter fun i : I 0 ↦ deg 0 i = deg 0 idx)).mpr
      ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, rfl⟩⟩ hcard⟩
  have : Subsingleton (GradedModuleCat.free (mvPolynomialGrade V k) (deg 0)) :=
    subsingleton_of_forall_eq 0 fun x ↦ by ext idx; exact isEmptyElim idx
  have : Subsingleton (r.termObj 0) :=
    ((GradedModuleCat.isIso_iff_bijective e0.hom).mp inferInstance).1.subsingleton
  exact not_subsingleton M r.surjective_π.subsingleton

private theorem exact_conj_iso {𝒜 : ℤ → Submodule k (MvPolynomial V k)}
    {A A' B B' C C' : GradedModuleCat.{u} 𝒜}
    (eA : A' ≅ A) (eB : B' ≅ B) (eC : C' ≅ C) (f : A ⟶ B) (g : B ⟶ C)
    (hfg : Function.Exact f.hom g.hom) :
    Function.Exact (eA.hom ≫ f ≫ eB.inv).hom (eB.hom ≫ g ≫ eC.inv).hom := fun y ↦ by
  have hker : (eB.hom ≫ g ≫ eC.inv).hom y = 0 ↔ g.hom (eB.hom.hom y) = 0 := by
    have hinj := ((GradedModuleCat.isIso_iff_bijective eC.inv).mp inferInstance).1
    exact ⟨fun h0 ↦ hinj (h0.trans (map_zero _).symm),
      fun h0 ↦ by change eC.inv.hom (g.hom (eB.hom.hom y)) = 0; rw [h0, map_zero]⟩
  rw [hker, (hfg (eB.hom.hom y))]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨eA.inv.hom x, ?_⟩
    have hAx : eA.hom.hom (eA.inv.hom x) = x :=
      LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom eA.inv_hom_id) x
    change eB.inv.hom (f.hom (eA.hom.hom (eA.inv.hom x))) = y
    rw [hAx, hx]
    exact LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom eB.hom_inv_id) y
  · rintro ⟨x, rfl⟩
    refine ⟨eA.hom.hom x, ?_⟩
    change _ = eB.hom.hom (eB.inv.hom (f.hom (eA.hom.hom x)))
    exact (LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom eB.inv_hom_id) _).symm

private theorem map_mem_pos_smul_top {A B : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (g : A ⟶ B) {x : A}
    (hx : x ∈ (⨆ (q : ℤ) (_ : 0 < q), mvPolynomialGrade V k q) • (⊤ : Submodule k A)) :
    g.hom x ∈ (⨆ (q : ℤ) (_ : 0 < q), mvPolynomialGrade V k q) • (⊤ : Submodule k B) :=
  Submodule.smul_induction_on hx
    (fun a ha _ _ ↦ by rw [g.hom.map_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top)
    (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)

private theorem build_dual_minimal_resolution
    {Target : GradedModuleCat.{u} (mvPolynomialGrade V k)} {m : ℕ}
    {I : ℕ → Type u} (b : ∀ n, I n → ℤ)
    (transposeDiff : ∀ t : ℕ,
      GradedModuleCat.free (mvPolynomialGrade V k) (b t) ⟶
        GradedModuleCat.free (mvPolynomialGrade V k) (b (t + 1)))
    (πTop : GradedModuleCat.free (mvPolynomialGrade V k) (b (m + 1)) ⟶ Target)
    (hSurj_πTop : Function.Surjective πTop.hom)
    (hExact_top : Function.Exact (transposeDiff m).hom πTop.hom)
    (hExact_transpose : ∀ s : ℕ, s + 1 ≤ m →
      Function.Exact (transposeDiff s).hom (transposeDiff (s + 1)).hom)
    (hInj_zero : Function.Injective (transposeDiff 0).hom)
    (hMin : ∀ (t : ℕ) (x : GradedModuleCat.free (mvPolynomialGrade V k) (b t)),
      (transposeDiff t).hom x ∈ (⨆ (q : ℤ) (_ : 0 < q), mvPolynomialGrade V k q) •
        (⊤ : Submodule k (GradedModuleCat.free (mvPolynomialGrade V k) (b (t + 1))))) :
    ∃ dualRes : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) Target.grading,
      dualRes.IsMinimal ∧
        (∀ n, n ≤ m + 1 → Nonempty (dualRes.termObj n ≅
          GradedModuleCat.free (mvPolynomialGrade V k) (b (m + 1 - n)))) ∧
        (∀ n, ¬ n ≤ m + 1 → Nonempty (dualRes.termObj n ≅
          GradedModuleCat.free (mvPolynomialGrade V k) (PEmpty.elim : PEmpty.{u + 1} → ℤ))) := by
  classical
  let 𝒜 := mvPolynomialGrade V k
  let PDual : ℕ → GradedModuleCat.{u} 𝒜 := fun t ↦ GradedModuleCat.free 𝒜 (b t)
  let FEmpty : GradedModuleCat.{u} 𝒜 := GradedModuleCat.free 𝒜 (PEmpty.elim : PEmpty.{u + 1} → ℤ)
  have : Subsingleton FEmpty :=
    subsingleton_of_forall_eq 0 fun x ↦ by ext idx; exact isEmptyElim idx
  let termDual : ℕ → GradedModuleCat.{u} 𝒜 := fun n ↦
    if n ≤ m + 1 then PDual (m + 1 - n) else FEmpty
  let isoAt : ∀ (n : ℕ) (hn : n ≤ m + 1) (t : ℕ) (ht : t = m + 1 - n),
      termDual n ≅ PDual t := fun n hn t ht ↦ eqToIso (by simp [termDual, hn, ht])
  let isoOff : ∀ (n : ℕ) (hn : ¬ n ≤ m + 1), termDual n ≅ FEmpty :=
    fun n hn ↦ eqToIso (by simp [termDual, hn])
  let augDual : termDual 0 ⟶ Target :=
    (isoAt 0 (Nat.zero_le _) (m + 1) (Nat.sub_zero _).symm).hom ≫ πTop ≫ (Iso.refl Target).inv
  let stepDual : ∀ (n t : ℕ) (hn1 : n + 1 ≤ m + 1) (hn0 : n ≤ m + 1)
      (ht1 : t = m + 1 - (n + 1)) (ht0 : t + 1 = m + 1 - n),
      termDual (n + 1) ⟶ termDual n := fun n t hn1 hn0 ht1 ht0 ↦
    (isoAt (n + 1) hn1 t ht1).hom ≫ transposeDiff t ≫ (isoAt n hn0 (t + 1) ht0).inv
  let diffDual : ∀ n : ℕ, termDual (n + 1) ⟶ termDual n := fun n ↦
    if hn : n ≤ m then stepDual n (m - n) (by omega) (by omega) (by omega) (by omega) else 0
  have hdiffDual : ∀ (n t : ℕ) (hn : n ≤ m) (ht : m - n = t)
      (hn1 : n + 1 ≤ m + 1) (hn0 : n ≤ m + 1)
      (ht1 : t = m + 1 - (n + 1)) (ht0 : t + 1 = m + 1 - n),
      diffDual n = stepDual n t hn1 hn0 ht1 ht0 := by
    intro n t hn ht hn1 hn0 ht1 ht0; subst ht; simp only [diffDual, hn, ↓reduceDIte]
  have hProjOfIso : ∀ {A : GradedModuleCat.{u} 𝒜} {J : Type u} {c : J → ℤ}
      (eA : A ≅ GradedModuleCat.free 𝒜 c), Module.Projective (MvPolynomial V k) A :=
    fun {A J c} eA ↦
      have : Module.Projective (MvPolynomial V k) (GradedModuleCat.free 𝒜 c) :=
        Module.Projective.directSum_iff.mpr fun _ ↦ inferInstance
    Module.Projective.of_equiv
      { eA.inv.hom with
        invFun := eA.hom.hom
        left_inv := fun x ↦ LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom eA.inv_hom_id) x
        right_inv := fun x ↦
          LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom eA.hom_inv_id) x }
  let dualRes : GradedProjectiveResolution.{u, u, u, u} 𝒜 Target.grading :=
    { X := fun n ↦ termDual n
      grading := fun n ↦ (termDual n).grading
      projective := fun n ↦
        if hn : n ≤ m + 1 then hProjOfIso (isoAt n hn (m + 1 - n) rfl)
        else hProjOfIso (isoOff n hn)
      d := fun n ↦ (diffDual n).hom
      π := augDual.hom
      isHomogeneous_d := fun n ↦ (diffDual n).isHomogeneous
      isHomogeneous_π := augDual.isHomogeneous
      surjective_π := hSurj_πTop.comp
        ((GradedModuleCat.isIso_iff_bijective
          (isoAt 0 (Nat.zero_le _) (m + 1) (Nat.sub_zero _).symm).hom).mp inferInstance).2
      exact_d_π := by
        rw [hdiffDual 0 m (Nat.zero_le m) (Nat.sub_zero m) (by omega) (Nat.zero_le _)
          (by omega) (Nat.sub_zero _).symm]
        exact exact_conj_iso (isoAt 1 (by omega) m (by omega))
          (isoAt 0 (Nat.zero_le _) (m + 1) (Nat.sub_zero _).symm) (Iso.refl _)
          (transposeDiff m) πTop hExact_top
      exact_d_d := fun n ↦ by
        by_cases hn1 : n + 1 ≤ m
        · let s := m - 1 - n
          rw [hdiffDual (n + 1) s hn1 (by omega) (by omega) (by omega) (by omega) (by omega),
            hdiffDual n (s + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact exact_conj_iso (isoAt (n + 2) (by omega) s (by omega))
            (isoAt (n + 1) (by omega) (s + 1) (by omega)) (isoAt n (by omega) (s + 2) (by omega))
            (transposeDiff s) (transposeDiff (s + 1)) (hExact_transpose s (by omega))
        · by_cases hn : n = m
          · subst n; intro y
            have hdm := hdiffDual m 0 le_rfl (Nat.sub_self m) le_rfl (by omega)
              (Nat.sub_self _).symm (by omega)
            have hdm1 : diffDual (m + 1) = 0 := by
              have hnot : ¬ m + 1 ≤ m := by omega
              simp only [diffDual, hnot, ↓reduceDIte]
            let eB := isoAt (m + 1) le_rfl 0 (Nat.sub_self _).symm
            let eC := isoAt m (by omega) 1 (by omega)
            have hinj : Function.Injective (diffDual m).hom := by
              rw [hdm]
              exact (((GradedModuleCat.isIso_iff_bijective eC.inv).mp inferInstance).1.comp
                hInj_zero).comp ((GradedModuleCat.isIso_iff_bijective eB.hom).mp inferInstance).1
            exact ⟨fun h0 ↦ ⟨0, by
              rw [hdm1]; simpa using (hinj (h0.trans (map_zero _).symm)).symm⟩,
              fun ⟨x, hx⟩ ↦ by rw [← hx, hdm1]; simp⟩
          · intro y
            have hgt : ¬ n + 1 ≤ m + 1 := by omega
            have : Subsingleton (termDual (n + 1)) :=
              ((GradedModuleCat.isIso_iff_bijective (isoOff (n + 1) hgt).hom).mp
                inferInstance).1.subsingleton
            exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩,
              fun _ ↦ by rw [Subsingleton.elim y (0 : termDual (n + 1)), map_zero]⟩ }
  have hDualMin : dualRes.IsMinimal :=
    GradedProjectiveResolution.isMinimal_iff.mpr fun n x ↦ by
      change (diffDual n).hom x ∈ _
      by_cases hn : n ≤ m
      · simp only [diffDual, hn, ↓reduceDIte]
        exact map_mem_pos_smul_top (isoAt n (by omega) (m - n + 1) (by omega)).inv
          (hMin (m - n) _)
      · simp only [diffDual, hn, ↓reduceDIte]; exact zero_mem _
  exact ⟨dualRes, hDualMin, fun n hn ↦ ⟨isoAt n hn (m + 1 - n) rfl⟩, fun n hn ↦ ⟨isoOff n hn⟩⟩

section FintypeVars

variable [Fintype V]

private noncomputable def freeDotLinearMap {J : Type u} [Fintype J] (d : J → ℤ)
    (x : GradedModuleCat.free (mvPolynomialGrade V k) (fun j : J ↦ (Fintype.card V : ℤ) - d j)) :
    GradedModuleCat.free (mvPolynomialGrade V k) d →ₗ[MvPolynomial V k] MvPolynomial V k where
  toFun y := ∑ j : J, x j * y j
  map_add' y₁ y₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [RingHom.id_apply, DirectSum.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def freeDotLinearEquiv {J : Type u} [Fintype J] (d : J → ℤ) :
    GradedModuleCat.free (mvPolynomialGrade V k) (fun j : J ↦ (Fintype.card V : ℤ) - d j) ≃ₗ[
      MvPolynomial V k]
      (GradedModuleCat.free (mvPolynomialGrade V k) d →ₗ[MvPolynomial V k] MvPolynomial V k) where
  toFun := freeDotLinearMap d
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp [freeDotLinearMap, add_mul, Finset.sum_add_distrib]
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp only [freeDotLinearMap, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      LinearMap.smul_apply, DirectSum.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  invFun f := ∑ j : J,
    f (GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade V k) (d := d) j) •
      GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade V k)
        (d := fun idx : J ↦ (Fintype.card V : ℤ) - d idx) j
  left_inv x := by
    classical
    ext j₀
    simp [freeDotLinearMap, DirectSum.sum_apply, DirectSum.smul_apply,
      GradedModuleCat.freeGenerator_apply]
  right_inv f := LinearMap.ext fun y ↦ by
    classical
    have hy := free_sum_freeGenerator (V := V) (k := k) d y
    have hfy : f y = ∑ j : J, y j *
        f (GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade V k) (d := d) j) := by
      conv_lhs => rw [hy]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ f.map_smul _ _
    rw [hfy]
    change ∑ j : J, _ * y j = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [DirectSum.sum_apply, DirectSum.smul_apply, GradedModuleCat.freeGenerator_apply, mul_comm]

private noncomputable def freeCanonicalDualLinearEquiv {J : Type u} [Fintype J] (d : J → ℤ) :
    GradedModuleCat.free (mvPolynomialGrade V k) (fun j : J ↦ (Fintype.card V : ℤ) - d j) ≃ₗ[
      MvPolynomial V k]
      gradedCanonicalObj V k (GradedModuleCat.free (mvPolynomialGrade V k) d) 0 :=
  have : Module.Finite (MvPolynomial V k) (GradedModuleCat.free (mvPolynomialGrade V k) d) :=
    Module.Finite.instDirectSum _
  (freeDotLinearEquiv (V := V) (k := k) d).trans
    (((ModuleCat.homLinearEquiv (S := MvPolynomial V k) :
      (GradedModuleCat.toModuleCat.obj (GradedModuleCat.free (mvPolynomialGrade V k) d) ⟶
        GradedModuleCat.toModuleCat.obj (polyCanonicalRingObj V k)) ≃ₗ[MvPolynomial V k]
        (GradedModuleCat.free (mvPolynomialGrade V k) d →ₗ[MvPolynomial V k]
          MvPolynomial V k)).symm).trans (Ext.linearEquiv₀ (R := MvPolynomial V k)).symm)

private noncomputable def freeCanonicalDualIso {J : Type u} [Fintype J] (d : J → ℤ) :
    GradedModuleCat.free (mvPolynomialGrade V k) (fun j : J ↦ (Fintype.card V : ℤ) - d j) ≅
      gradedCanonicalObj V k (GradedModuleCat.free (mvPolynomialGrade V k) d) 0 :=
  let 𝒜 := mvPolynomialGrade V k
  let F := GradedModuleCat.free 𝒜 d
  let F' := GradedModuleCat.free 𝒜 (fun j : J ↦ (Fintype.card V : ℤ) - d j)
  let W := polyCanonicalRingObj V k
  have : Module.Finite (MvPolynomial V k) F := Module.Finite.instDirectSum _
  GradedModuleCat.isoMk (M := F') (N := gradedCanonicalObj V k F 0)
    (freeCanonicalDualLinearEquiv d) fun p x ↦ by
    let homEquiv : (GradedModuleCat.toModuleCat.obj F ⟶ GradedModuleCat.toModuleCat.obj W) ≃ₗ[
        MvPolynomial V k] (F →ₗ[MvPolynomial V k] MvPolynomial V k) :=
      ModuleCat.homLinearEquiv (S := MvPolynomial V k)
    let mkHom := homEquiv.symm (freeDotLinearMap d x)
    have heExt : @Eq (Ext.{u} _ _ 0) (freeCanonicalDualLinearEquiv d x) (Ext.mk₀ mkHom) :=
      Ext.linearEquiv₀_symm_apply (R := MvPolynomial V k) mkHom
    have hmem : (freeCanonicalDualLinearEquiv d x : Ext.{u} _ _ 0) ∈ LinearMap.range
        (GradedModuleCat.gradedExtForgetComponent 𝒜 F W 0 (-p)) ↔
        LinearMap.IsHomogeneous mkHom.hom F.grading.piece W.grading.piece p :=
      (Iff.of_eq (congrArg
        (· ∈ LinearMap.range (GradedModuleCat.gradedExtForgetComponent 𝒜 F W 0 (-p)))
        heExt)).trans (mk₀_mem_gradedExtObj_zero_piece_iff F W p mkHom)
    refine (GradedModuleCat.mem_free_piece_iff 𝒜 _ p x).trans
      (Iff.trans ⟨?_, ?_⟩ (hmem.trans LinearMap.isHomogeneous_def).symm)
    · intro hx q y hy
      let yF : F := y
      have hy' := (GradedModuleCat.mem_free_piece_iff 𝒜 d q yF).mp hy
      refine (GradedModuleCat.mem_shiftObj_piece_iff (GradedModuleCat.regular (𝒜 := 𝒜))
        (Fintype.card V : ℤ) (q + p) (mkHom.hom y)).mpr ?_
      change ∑ j : J, x j * yF j ∈ (InternalGrading.ofDecomposition 𝒜).piece
        ((q + p) - (Fintype.card V : ℤ))
      rw [InternalGrading.ofDecomposition_piece]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hmul := SetLike.mul_mem_graded (hx j) (hy' j)
      have hdeg : (p - ((Fintype.card V : ℤ) - d j)) + (q - d j) =
          (q + p) - (Fintype.card V : ℤ) := by omega
      rwa [hdeg] at hmul
    · intro hhom j₀
      have hval0 : mkHom.hom (GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) j₀) ∈
          (InternalGrading.ofDecomposition 𝒜).piece ((d j₀ + p) - (Fintype.card V : ℤ)) :=
        (GradedModuleCat.mem_shiftObj_piece_iff (GradedModuleCat.regular (𝒜 := 𝒜))
          (Fintype.card V : ℤ) (d j₀ + p) _).mp
          (hhom (d j₀) (GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) j₀)
            (GradedModuleCat.freeGenerator_mem_free_piece (𝒜 := 𝒜) (d := d) j₀))
      rw [InternalGrading.ofDecomposition_piece] at hval0
      have heval : mkHom.hom (GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) j₀) = x j₀ := by
        classical
        change freeDotLinearMap d x (GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) j₀) = x j₀
        simp [freeDotLinearMap, GradedModuleCat.freeGenerator_apply]
      have hdeg : (d j₀ + p) - (Fintype.card V : ℤ) = p - ((Fintype.card V : ℤ) - d j₀) := by
        omega
      change x j₀ ∈ 𝒜 (p - ((Fintype.card V : ℤ) - d j₀))
      rwa [heval, hdeg] at hval0

private theorem freeCanonicalDualIso_hom_apply {J : Type u} [Fintype J] (d : J → ℤ)
    (x : GradedModuleCat.free (mvPolynomialGrade V k) (fun j : J ↦ (Fintype.card V : ℤ) - d j)) :
    @Eq (Ext.{u} (GradedModuleCat.toModuleCat.obj (GradedModuleCat.free (mvPolynomialGrade V k) d))
        (GradedModuleCat.toModuleCat.obj (polyCanonicalRingObj V k)) 0)
      ((freeCanonicalDualIso d).hom.hom x)
      (Ext.mk₀ ((ModuleCat.homLinearEquiv (S := MvPolynomial V k) :
        (GradedModuleCat.toModuleCat.obj (GradedModuleCat.free (mvPolynomialGrade V k) d) ⟶
          GradedModuleCat.toModuleCat.obj (polyCanonicalRingObj V k)) ≃ₗ[MvPolynomial V k]
          (GradedModuleCat.free (mvPolynomialGrade V k) d →ₗ[MvPolynomial V k]
            MvPolynomial V k)).symm (freeDotLinearMap d x))) :=
  (rfl : ((freeCanonicalDualIso d).hom.hom x : Ext.{u} _ _ 0) =
      freeCanonicalDualLinearEquiv d x).trans
    (Ext.linearEquiv₀_symm_apply (R := MvPolynomial V k) _)

private theorem dual_free_hom_mem_pos_smul_top
    {J₁ J₂ : Type u} [Fintype J₁] [Fintype J₂] {d₁ : J₁ → ℤ} {d₂ : J₂ → ℤ}
    (u : GradedModuleCat.free (mvPolynomialGrade V k) d₁ ⟶
      GradedModuleCat.free (mvPolynomialGrade V k) d₂)
    (hmin : ∀ z, u.hom z ∈ (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V k i) •
      (⊤ : Submodule k (GradedModuleCat.free (mvPolynomialGrade V k) d₂)))
    (x : GradedModuleCat.free (mvPolynomialGrade V k) (fun j : J₂ ↦ (Fintype.card V : ℤ) - d₂ j)) :
    ((freeCanonicalDualIso d₂).hom ≫ gradedExtPrecomp u (polyCanonicalRingObj V k) 0 ≫
      (freeCanonicalDualIso d₁).inv).hom x ∈
      (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V k i) •
        (⊤ : Submodule k (GradedModuleCat.free (mvPolynomialGrade V k)
          (fun j : J₁ ↦ (Fintype.card V : ℤ) - d₁ j))) := by
  classical
  have : Module.Finite (MvPolynomial V k) (GradedModuleCat.free (mvPolynomialGrade V k) d₁) :=
    Module.Finite.instDirectSum _
  have : Module.Finite (MvPolynomial V k) (GradedModuleCat.free (mvPolynomialGrade V k) d₂) :=
    Module.Finite.instDirectSum _
  rw [free_mem_pos_smul_top_iff]; intro j₁
  let homEquiv₁ :
      (GradedModuleCat.toModuleCat.obj (GradedModuleCat.free (mvPolynomialGrade V k) d₁) ⟶
        GradedModuleCat.toModuleCat.obj (polyCanonicalRingObj V k)) ≃ₗ[MvPolynomial V k]
        (GradedModuleCat.free (mvPolynomialGrade V k) d₁ →ₗ[MvPolynomial V k] MvPolynomial V k) :=
    ModuleCat.homLinearEquiv (S := MvPolynomial V k)
  let g₂ := (ModuleCat.homLinearEquiv (S := MvPolynomial V k) :
    (GradedModuleCat.toModuleCat.obj (GradedModuleCat.free (mvPolynomialGrade V k) d₂) ⟶
      GradedModuleCat.toModuleCat.obj (polyCanonicalRingObj V k)) ≃ₗ[MvPolynomial V k]
      (GradedModuleCat.free (mvPolynomialGrade V k) d₂ →ₗ[MvPolynomial V k] MvPolynomial V k)).symm
    (freeDotLinearMap d₂ x)
  have hcomp : GradedModuleCat.toModuleCat.map u ≫ g₂ =
      homEquiv₁.symm ((freeDotLinearMap d₂ x).comp u.hom) :=
    ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  let w := (freeDotLinearEquiv (V := V) (k := k) d₁).symm ((freeDotLinearMap d₂ x).comp u.hom)
  have hA : @Eq (Ext.{u} _ _ 0) ((gradedExtPrecomp u (polyCanonicalRingObj V k) 0).hom
      ((freeCanonicalDualIso d₂).hom.hom x))
      ((Ext.mk₀ (GradedModuleCat.toModuleCat.map u)).comp (Ext.mk₀ g₂) (zero_add 0)) :=
    congrArg (fun z : Ext.{u} _ _ 0 ↦
      (Ext.mk₀ (GradedModuleCat.toModuleCat.map u)).comp z (zero_add 0))
      (freeCanonicalDualIso_hom_apply d₂ x)
  have hB : @Eq (Ext.{u} _ _ 0)
      ((Ext.mk₀ (GradedModuleCat.toModuleCat.map u)).comp (Ext.mk₀ g₂) (zero_add 0))
      (Ext.mk₀ (homEquiv₁.symm ((freeDotLinearMap d₂ x).comp u.hom))) :=
    (Ext.mk₀_comp_mk₀ _ _).trans (congrArg Ext.mk₀ hcomp)
  have hC : @Eq (Ext.{u} _ _ 0) (Ext.mk₀ (homEquiv₁.symm ((freeDotLinearMap d₂ x).comp u.hom)))
      ((freeCanonicalDualIso d₁).hom.hom w) :=
    (congrArg (fun φ ↦ Ext.mk₀ (homEquiv₁.symm φ))
      ((freeDotLinearEquiv (V := V) (k := k) d₁).apply_symm_apply
        ((freeDotLinearMap d₂ x).comp u.hom)).symm).trans
      (freeCanonicalDualIso_hom_apply d₁ w).symm
  have hinv : (freeCanonicalDualIso d₁).inv.hom
      ((gradedExtPrecomp u (polyCanonicalRingObj V k) 0).hom
        ((freeCanonicalDualIso d₂).hom.hom x)) = w :=
    (congrArg (freeCanonicalDualIso d₁).inv.hom (hA.trans (hB.trans hC))).trans
      (LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom (freeCanonicalDualIso d₁).hom_inv_id)
        w)
  change ((freeCanonicalDualIso d₁).inv.hom
    ((gradedExtPrecomp u (polyCanonicalRingObj V k) 0).hom
      ((freeCanonicalDualIso d₂).hom.hom x))) j₁ ∈ idealOfVars V k
  rw [hinv]
  change (∑ j : J₁, ((freeDotLinearMap d₂ x).comp u.hom) (GradedModuleCat.freeGenerator j) •
      GradedModuleCat.freeGenerator
        (d := fun idx : J₁ ↦ (Fintype.card V : ℤ) - d₁ idx) j) j₁ ∈ idealOfVars V k
  simp only [DirectSum.sum_apply, DirectSum.smul_apply, GradedModuleCat.freeGenerator_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change ∑ j₂ : J₂, x j₂ * (u.hom (GradedModuleCat.freeGenerator j₁)) j₂ ∈ idealOfVars V k
  refine Submodule.sum_mem _ fun j₂ _ ↦ Ideal.mul_mem_left _ (x j₂) ?_
  exact (free_mem_pos_smul_top_iff _).mp (hmin (GradedModuleCat.freeGenerator j₁)) j₂

private theorem exists_dual_minimal_resolution
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    {m : ℕ} {I : ℕ → Type u} [∀ n, Finite (I n)] {deg : ∀ n, I n → ℤ}
    {r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading}
    (hr : r.IsMinimal)
    (e : ∀ n, r.termObj n ≅ GradedModuleCat.free (mvPolynomialGrade V k) (deg n))
    (hpd : polyPd M ≤ ((m + 1 : ℕ) : WithBot ℕ))
    (hvan : ∀ i < m + 1, Subsingleton (Ext.{u} (GradedModuleCat.toModuleCat.obj M)
      (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k)) i)) :
    ∃ dualRes : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k)
        (gradedCanonicalObj V k M (m + 1)).grading,
      dualRes.IsMinimal ∧
        (∀ n, n ≤ m + 1 → Nonempty (dualRes.termObj n ≅
          GradedModuleCat.free (mvPolynomialGrade V k)
            (fun idx : I (m + 1 - n) ↦ (Fintype.card V : ℤ) - deg (m + 1 - n) idx))) ∧
        (∀ n, ¬ n ≤ m + 1 → Nonempty (dualRes.termObj n ≅
          GradedModuleCat.free (mvPolynomialGrade V k) (PEmpty.elim : PEmpty.{u + 1} → ℤ))) := by
  let _ : ∀ n, Fintype (I n) := fun n ↦ Fintype.ofFinite (I n)
  let 𝒜 := mvPolynomialGrade V k
  let W := polyCanonicalRingObj V k
  let Z : ℕ → GradedModuleCat.{u} 𝒜
    | 0 => M
    | t + 1 => r.termObj t
  let fZ : ∀ n : ℕ, r.termObj n ⟶ Z n
    | 0 => r.augmentation
    | t + 1 => r.differential t
  let K : ℕ → GradedModuleCat.{u} 𝒜
    | 0 => M
    | t + 1 => GradedModuleCat.kernelObj (fZ t)
  have hfZ_comp : ∀ n : ℕ, fZ (n + 1) ≫ fZ n = 0
    | 0 => r.differential_zero_comp_augmentation
    | t + 1 => r.differential_comp_differential t
  have hfZ_exact : ∀ n : ℕ, Function.Exact (fZ (n + 1)).hom (fZ n).hom
    | 0 => r.exact_d_π
    | t + 1 => r.exact_d_d t
  let ιK : ∀ n : ℕ, K (n + 1) ⟶ r.termObj n := fun n ↦ GradedModuleCat.kernelι (fZ n)
  let πK : ∀ n : ℕ, r.termObj n ⟶ K n
    | 0 => r.augmentation
    | t + 1 =>
        GradedModuleCat.ofHom (M := r.termObj (t + 1)) (N := GradedModuleCat.kernelObj (fZ t))
          ((fZ (t + 1)).hom.codRestrict (LinearMap.ker (fZ t).hom) fun x ↦ by
            rw [LinearMap.mem_ker]
            change (fZ (t + 1) ≫ fZ t).hom x = (0 : r.termObj (t + 1) ⟶ Z t).hom x
            exact LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom (hfZ_comp t)) x)
          (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
            rw [add_zero]
            simpa [GradedModuleCat.kernelObj] using GradedModuleCat.map_mem (fZ (t + 1)) hx)
  have hπ_comp_ι : ∀ n : ℕ, πK (n + 1) ≫ ιK n = r.differential n := fun _ ↦
    GradedModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  have hπ_surj : ∀ n : ℕ, Function.Surjective (πK n).hom
    | 0 => r.surjective_π
    | t + 1 => fun y ↦ ((hfZ_exact t y.1).mp y.2).elim fun x hx ↦ ⟨x, Subtype.ext hx⟩
  let S : ∀ n : ℕ, ShortComplex (GradedModuleCat.{u} 𝒜) := fun n ↦
    ShortComplex.mk (ιK n) (πK n) <| GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      cases n with
      | zero => exact x.2
      | succ _ => exact Subtype.ext x.2
  have hS : ∀ n : ℕ, (S n).ShortExact
    | 0 =>
      { exact := GradedModuleCat.exact_iff.mpr (LinearMap.exact_subtype_ker_map r.π)
        mono_f := (GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (GradedModuleCat.epi_iff_surjective _).mpr (hπ_surj 0) }
    | t + 1 =>
      { exact := GradedModuleCat.exact_iff.mpr fun y ↦
          ⟨fun hy ↦ ⟨⟨y, congrArg Subtype.val hy⟩, rfl⟩,
           fun h ↦ h.elim fun x hx ↦ Subtype.ext
             ((congrArg (fZ (t + 1)).hom (show y = x.1 from hx.symm)).trans x.2)⟩
        mono_f := (GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (GradedModuleCat.epi_iff_surjective _).mpr (hπ_surj (t + 1)) }
  have hTermFin : ∀ n : ℕ, Module.Finite (MvPolynomial V k) (r.termObj n) := fun n ↦
    have : Module.Finite (MvPolynomial V k) (GradedModuleCat.free 𝒜 (deg n)) :=
      Module.Finite.instDirectSum _
    Module.Finite.of_surjective (e n).inv.hom
      ((GradedModuleCat.isIso_iff_bijective (e n).inv).mp inferInstance).2
  have hKFin : ∀ n : ℕ, Module.Finite (MvPolynomial V k) (K n) := fun n ↦ by
    cases n with
    | zero => exact inferInstance
    | succ t =>
        have : IsNoetherian (MvPolynomial V k) (r.termObj t) :=
          isNoetherian_of_isNoetherianRing_of_finite (MvPolynomial V k) _
        exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker (fZ t).hom))
  have hTermProj : ∀ n : ℕ, Projective (GradedModuleCat.toModuleCat.obj (r.termObj n)) := fun n ↦
    let _ := r.projective n
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of (MvPolynomial V k) (r.X n))
  have hShiftIso : ∀ (n q : ℕ), 1 ≤ q → IsIso (gradedExtPrecompExtClass (hS n) W q) :=
    fun n q hq ↦ by
      obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
      let SU := (hS n).map_of_exact GradedModuleCat.toModuleCat
      have : Projective ((S n).map GradedModuleCat.toModuleCat).X₂ := hTermProj n
      refine (GradedModuleCat.isIso_iff_bijective _).mpr ⟨?_, fun z ↦
        Ext.contravariant_sequence_exact₃ SU (GradedModuleCat.toModuleCat.obj W) z
          ((Ext.subsingleton_of_projective _ _ (q' + 1)).elim _ _) (Nat.one_add (q' + 1))⟩
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ SU
        (GradedModuleCat.toModuleCat.obj W) x (Nat.one_add (q' + 1)) hx
      rw [(Ext.subsingleton_of_projective _ _ q').elim y 0, Ext.comp_zero]; rfl
  have hSubK1 : ∀ n q : ℕ, 1 ≤ q → n + q < m + 1 → Subsingleton (gradedExtObj V k (K n) W q) := by
    intro n; induction n with
    | zero => intro q _ hnq; rw [zero_add] at hnq; exact hvan q hnq
    | succ n' ih =>
        intro q hq hnq
        have := hShiftIso n' q hq; have := ih (q + 1) (by omega) (by omega)
        exact ((GradedModuleCat.isIso_iff_bijective
          (gradedExtPrecompExtClass (hS n') W q)).mp inferInstance).1.subsingleton
  have hIterIso : ∀ (t q : ℕ), 1 ≤ q →
      Nonempty (gradedExtObj V k (K t) W q ≅ gradedExtObj V k M W (q + t)) := by
    intro t; induction t with
    | zero => intro q _; exact ⟨eqToIso (by simp [K])⟩
    | succ t' ih =>
        intro q hq; have := hShiftIso t' q hq
        exact ⟨asIso (gradedExtPrecompExtClass (hS t') W q) ≪≫
          (ih (q + 1) (by omega)).some ≪≫ eqToIso (by congr 1; omega)⟩
  have : Subsingleton (r.termObj (m + 2)) :=
    subsingleton_termObj_of_polyPd_le hr hpd (by omega) (e (m + 2))
  have : Subsingleton (K (m + 2)) := (hπ_surj (m + 2)).subsingleton
  have : IsIso (πK (m + 1)) := (GradedModuleCat.isIso_iff_bijective _).mpr
    ⟨fun x₁ x₂ h ↦ sub_eq_zero.mp <| by
      have h0 : (πK (m + 1)).hom (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨z, hz⟩ := (GradedModuleCat.exact_iff.mp (hS (m + 1)).exact (x₁ - x₂)).mp h0
      rw [← hz, Subsingleton.elim z (0 : K (m + 2)), map_zero], hπ_surj (m + 1)⟩
  let bDual : ∀ t : ℕ, I t → ℤ := fun t idx ↦ (Fintype.card V : ℤ) - deg t idx
  let isoDual : ∀ t : ℕ, GradedModuleCat.free 𝒜 (bDual t) ≅ gradedExtObj V k (r.termObj t) W 0 :=
    fun t ↦
      have : Module.Finite (MvPolynomial V k) (GradedModuleCat.free 𝒜 (deg t)) :=
        Module.Finite.instDirectSum _
      freeCanonicalDualIso (deg t) ≪≫ gradedExtIsoOfIsoLeft (e t) W 0
  let transposeDiff : ∀ t : ℕ,
      GradedModuleCat.free 𝒜 (bDual t) ⟶ GradedModuleCat.free 𝒜 (bDual (t + 1)) := fun t ↦
    (isoDual t).hom ≫ gradedExtPrecomp (r.differential t) W 0 ≫ (isoDual (t + 1)).inv
  have hPrecompComp : ∀ {A B C : GradedModuleCat.{u} 𝒜} [Module.Finite (MvPolynomial V k) A]
      [Module.Finite (MvPolynomial V k) B] [Module.Finite (MvPolynomial V k) C]
      (f : A ⟶ B) (g : B ⟶ C),
      gradedExtPrecomp (f ≫ g) W 0 = gradedExtPrecomp g W 0 ≫ gradedExtPrecomp f W 0 :=
    fun f g ↦ GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      let x' : Ext.{u} (GradedModuleCat.toModuleCat.obj _)
        (GradedModuleCat.toModuleCat.obj W) 0 := x
      change (Ext.mk₀ (GradedModuleCat.toModuleCat.map (f ≫ g))).comp x' (zero_add 0) =
        (Ext.mk₀ (GradedModuleCat.toModuleCat.map f)).comp
          ((Ext.mk₀ (GradedModuleCat.toModuleCat.map g)).comp x' (zero_add 0)) (zero_add 0)
      rw [Ext.mk₀_comp_mk₀_assoc, CategoryTheory.Functor.map_comp]
  have hInj_πK : ∀ n : ℕ, Function.Injective (gradedExtPrecomp (πK n) W 0).hom := fun n ↦ by
    let SU := (hS n).map_of_exact GradedModuleCat.toModuleCat
    let gU := ((S n).map GradedModuleCat.toModuleCat).g
    have : Epi gU := SU.epi_g
    intro x₁ x₂ h; refine sub_eq_zero.mp ?_
    have h0 : ((Ext.mk₀ gU).precomp (GradedModuleCat.toModuleCat.obj W) (zero_add 0))
        (x₁ - x₂) = 0 := by
      change (gradedExtPrecomp (πK n) W 0).hom (x₁ - x₂) = 0; rw [map_sub, h, sub_self]
    exact Ext.precomp_mk₀_injective_of_epi (GradedModuleCat.toModuleCat.obj W) gU
      (h0.trans (map_zero _).symm)
  have hExact_π_ι : ∀ n : ℕ,
      Function.Exact (gradedExtPrecomp (πK n) W 0).hom (gradedExtPrecomp (ιK n) W 0).hom :=
    fun n ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.contravariant_sequence_exact₂' ((hS n).map_of_exact GradedModuleCat.toModuleCat)
        (GradedModuleCat.toModuleCat.obj W) 0)
  have hExact_ι_δ : ∀ n : ℕ,
      Function.Exact (gradedExtPrecomp (ιK n) W 0).hom
        (gradedExtPrecompExtClass (hS n) W 0).hom :=
    fun n ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.contravariant_sequence_exact₁' ((hS n).map_of_exact GradedModuleCat.toModuleCat)
        (GradedModuleCat.toModuleCat.obj W) 0 1 (Nat.one_add 0))
  have hSurj_δ : ∀ n : ℕ, Function.Surjective (gradedExtPrecompExtClass (hS n) W 0).hom :=
    fun n z ↦ by
      have : Projective ((S n).map GradedModuleCat.toModuleCat).X₂ := hTermProj n
      exact Ext.contravariant_sequence_exact₃ ((hS n).map_of_exact GradedModuleCat.toModuleCat)
        (GradedModuleCat.toModuleCat.obj W) z
        ((Ext.subsingleton_of_projective _ _ 0).elim _ _) (Nat.one_add 0)
  let isoKTop : gradedExtObj V k (r.termObj (m + 1)) W 0 ≅ gradedExtObj V k (K (m + 1)) W 0 :=
    (gradedExtIsoOfIsoLeft (asIso (πK (m + 1))) W 0).symm
  let isoTarget : gradedExtObj V k (K m) W 1 ≅ gradedCanonicalObj V k M (m + 1) :=
    (hIterIso m 1 le_rfl).some ≪≫ eqToIso (by rw [gradedCanonicalObj_def]; congr 1; omega)
  let πTop : GradedModuleCat.free 𝒜 (bDual (m + 1)) ⟶ gradedCanonicalObj V k M (m + 1) :=
    (isoDual (m + 1)).hom ≫ isoKTop.hom ≫ gradedExtPrecompExtClass (hS m) W 0 ≫ isoTarget.hom
  refine build_dual_minimal_resolution bDual transposeDiff πTop ?_ ?_ ?_ ?_ ?_
  · exact ((GradedModuleCat.isIso_iff_bijective isoTarget.hom).mp inferInstance).2.comp
      ((hSurj_δ m).comp
        (((GradedModuleCat.isIso_iff_bijective isoKTop.hom).mp inferInstance).2.comp
          ((GradedModuleCat.isIso_iff_bijective (isoDual (m + 1)).hom).mp inferInstance).2))
  · have h1 : transposeDiff m = (isoDual m).hom ≫ gradedExtPrecomp (ιK m) W 0 ≫
        (isoDual (m + 1) ≪≫ isoKTop).inv := by
      apply GradedModuleCat.hom_ext; apply LinearMap.ext; intro x
      change (isoDual (m + 1)).inv.hom ((gradedExtPrecomp (r.differential m) W 0).hom
        ((isoDual m).hom.hom x)) = (isoDual (m + 1)).inv.hom
          ((gradedExtPrecomp (πK (m + 1)) W 0).hom
            ((gradedExtPrecomp (ιK m) W 0).hom ((isoDual m).hom.hom x)))
      rw [← hπ_comp_ι m, hPrecompComp]; rfl
    have h2 : πTop = (isoDual (m + 1) ≪≫ isoKTop).hom ≫
        gradedExtPrecompExtClass (hS m) W 0 ≫ isoTarget.symm.inv := rfl
    rw [h1, h2]
    exact exact_conj_iso (isoDual m) (isoDual (m + 1) ≪≫ isoKTop) isoTarget.symm
      (gradedExtPrecomp (ιK m) W 0) (gradedExtPrecompExtClass (hS m) W 0) (hExact_ι_δ m)
  · intro s hs y
    let y' := (isoDual (s + 1)).hom.hom y
    have hker : (transposeDiff (s + 1)).hom y = 0 ↔
        (gradedExtPrecomp (ιK (s + 1)) W 0).hom y' = 0 := by
      have h1 : (transposeDiff (s + 1)).hom y =
          (isoDual (s + 2)).inv.hom ((gradedExtPrecomp (πK (s + 2)) W 0).hom
            ((gradedExtPrecomp (ιK (s + 1)) W 0).hom y')) := by
        change (isoDual (s + 2)).inv.hom
          ((gradedExtPrecomp (r.differential (s + 1)) W 0).hom y') = _
        rw [← hπ_comp_ι (s + 1), hPrecompComp]; rfl
      rw [h1]
      have hinj2 := ((GradedModuleCat.isIso_iff_bijective (isoDual (s + 2)).inv).mp
        inferInstance).1.comp (hInj_πK (s + 2))
      exact ⟨fun h0 ↦ hinj2 (h0.trans (by simp)), fun h0 ↦ by simp [h0]⟩
    rw [hker, (hExact_π_ι (s + 1) y')]
    constructor
    · rintro ⟨z, hz⟩
      have : Subsingleton (gradedExtObj V k (K s) W 1) := hSubK1 s 1 le_rfl (by omega)
      obtain ⟨w, rfl⟩ := (hExact_ι_δ s z).mp (Subsingleton.elim _ 0)
      refine ⟨(isoDual s).inv.hom w, ?_⟩
      have hw : (isoDual s).hom.hom ((isoDual s).inv.hom w) = w :=
        LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom (isoDual s).inv_hom_id) w
      have h2 : (transposeDiff s).hom ((isoDual s).inv.hom w) =
          (isoDual (s + 1)).inv.hom ((gradedExtPrecomp (πK (s + 1)) W 0).hom
            ((gradedExtPrecomp (ιK s) W 0).hom w)) := by
        change (isoDual (s + 1)).inv.hom ((gradedExtPrecomp (r.differential s) W 0).hom
          ((isoDual s).hom.hom ((isoDual s).inv.hom w))) = _
        rw [hw, ← hπ_comp_ι s, hPrecompComp]; rfl
      rw [h2, hz]
      exact LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom (isoDual (s + 1)).hom_inv_id) y
    · rintro ⟨x, rfl⟩
      have hy' : y' = (gradedExtPrecomp (πK (s + 1)) W 0).hom
          ((gradedExtPrecomp (ιK s) W 0).hom ((isoDual s).hom.hom x)) := by
        have h3 : y' = (gradedExtPrecomp (r.differential s) W 0).hom ((isoDual s).hom.hom x) :=
          LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom (isoDual (s + 1)).inv_hom_id) _
        rw [h3, ← hπ_comp_ι s, hPrecompComp]; rfl
      exact ⟨(gradedExtPrecomp (ιK s) W 0).hom ((isoDual s).hom.hom x), hy'.symm⟩
  · have hSub0 : Subsingleton (gradedExtObj V k (K 0) W 0) := hvan 0 (Nat.succ_pos m)
    have hInj_ι0 : Function.Injective (gradedExtPrecomp (ιK 0) W 0).hom := fun x₁ x₂ h ↦
      sub_eq_zero.mp <| by
        obtain ⟨z, hz⟩ := (hExact_π_ι 0 (x₁ - x₂)).mp (by rw [map_sub, h, sub_self])
        rw [← hz, hSub0.elim z 0, map_zero]
    have hInj_d0 : Function.Injective (gradedExtPrecomp (r.differential 0) W 0).hom := by
      rw [← hπ_comp_ι 0, hPrecompComp]; exact (hInj_πK 1).comp hInj_ι0
    exact (((GradedModuleCat.isIso_iff_bijective (isoDual 1).inv).mp inferInstance).1.comp
      hInj_d0).comp ((GradedModuleCat.isIso_iff_bijective (isoDual 0).hom).mp inferInstance).1
  · intro t x
    let uFree : GradedModuleCat.free 𝒜 (deg (t + 1)) ⟶ GradedModuleCat.free 𝒜 (deg t) :=
      (e (t + 1)).inv ≫ r.differential t ≫ (e t).hom
    have huMin : ∀ z, uFree.hom z ∈
        (⨆ (q : ℤ) (_ : 0 < q), 𝒜 q) • (⊤ : Submodule k (GradedModuleCat.free 𝒜 (deg t))) :=
      fun z ↦ map_mem_pos_smul_top (e t).hom
        (GradedProjectiveResolution.isMinimal_iff.mp hr t ((e (t + 1)).inv.hom z))
    have hEq : transposeDiff t =
        (freeCanonicalDualIso (deg t)).hom ≫ gradedExtPrecomp uFree W 0 ≫
          (freeCanonicalDualIso (deg (t + 1))).inv := by
      have : Module.Finite (MvPolynomial V k) (GradedModuleCat.free 𝒜 (deg t)) :=
        Module.Finite.instDirectSum _
      have : Module.Finite (MvPolynomial V k) (GradedModuleCat.free 𝒜 (deg (t + 1))) :=
        Module.Finite.instDirectSum _
      apply GradedModuleCat.hom_ext; apply LinearMap.ext; intro w
      change (freeCanonicalDualIso (deg (t + 1))).inv.hom _ =
        (freeCanonicalDualIso (deg (t + 1))).inv.hom _
      congr 1
      let w' : Ext.{u} (GradedModuleCat.toModuleCat.obj (GradedModuleCat.free 𝒜 (deg t)))
        (GradedModuleCat.toModuleCat.obj W) 0 := (freeCanonicalDualIso (deg t)).hom.hom w
      change (Ext.mk₀ (GradedModuleCat.toModuleCat.map (e (t + 1)).inv)).comp
        ((Ext.mk₀ (GradedModuleCat.toModuleCat.map (r.differential t))).comp
          ((Ext.mk₀ (GradedModuleCat.toModuleCat.map (e t).hom)).comp w' (zero_add 0))
          (zero_add 0)) (zero_add 0) =
        (Ext.mk₀ (GradedModuleCat.toModuleCat.map uFree)).comp w' (zero_add 0)
      rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp]; rfl
    rw [hEq]; exact dual_free_hom_mem_pos_smul_top uFree huMin x

/-- **Canonical Betti duality (`\label{thm:graded-res-canonical-betti-duality}`)**:
if a finitely generated graded `MvPolynomial V k`-module `M` satisfies `polyPd M ≤ c` and
`Ext_R^i(M, R) = 0` for all `i < c`, then for every `i : ℕ` and `j : ℤ`,
`polyBetti (gradedCanonicalObj V k M c) i j =
  if i ≤ c then polyBetti M (c - i) (|V| - j) else 0`. -/
theorem polyBetti_gradedCanonicalObj
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    {c : ℕ} (hpd : polyPd M ≤ (c : WithBot ℕ))
    (hvan : ∀ i < c, Subsingleton (Ext.{u} (GradedModuleCat.toModuleCat.obj M)
      (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k)) i))
    (i : ℕ) (j : ℤ) :
    polyBetti (gradedCanonicalObj V k M c) i j =
      if i ≤ c then polyBetti M (c - i) ((Fintype.card V : ℤ) - j) else 0 := by
  classical
  let 𝒜 := mvPolynomialGrade V k
  obtain ⟨I, hI, deg, r, hr, hiso⟩ := exists_minimal_free_resolution M
  let _ : ∀ n, Fintype (I n) := hI
  let e : ∀ n, r.termObj n ≅ GradedModuleCat.free 𝒜 (deg n) := fun n ↦ (hiso n).some
  cases c with
  | zero =>
      have : Subsingleton (r.termObj 1) :=
        subsingleton_termObj_of_polyPd_le hr hpd Nat.zero_lt_one (e 1)
      have : IsIso r.augmentation := (GradedModuleCat.isIso_iff_bijective _).mpr
        ⟨fun x₁ x₂ h ↦ sub_eq_zero.mp <| by
          obtain ⟨y, hy⟩ := (r.exact_d_π (x₁ - x₂)).mp (by rw [map_sub, h, sub_self])
          rw [← hy, Subsingleton.elim y (0 : r.termObj 1), map_zero], r.surjective_π⟩
      let isoM : M ≅ GradedModuleCat.free 𝒜 (deg 0) := (asIso r.augmentation).symm ≪≫ e 0
      have : Module.Finite (MvPolynomial V k) (GradedModuleCat.free 𝒜 (deg 0)) :=
        Module.Finite.instDirectSum _
      let isoCan : GradedModuleCat.free 𝒜 (fun idx : I 0 ↦ (Fintype.card V : ℤ) - deg 0 idx) ≅
          gradedCanonicalObj V k M 0 :=
        freeCanonicalDualIso (deg 0) ≪≫ gradedExtIsoOfIsoLeft isoM (polyCanonicalRingObj V k) 0
      rw [← polyBetti_of_iso isoCan i j, polyBetti_free_eq_card]
      by_cases hi : i = 0
      · subst hi; simp only [le_refl, ↓reduceIte, Nat.sub_zero]
        rw [polyBetti_eq_card_of_minimal_free hr (e 0) ((Fintype.card V : ℤ) - j)]
        congr 1; ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · have hnle : ¬ i ≤ 0 := by omega
        simp [hi, hnle]
  | succ m =>
      refine (exists_dual_minimal_resolution M hr e hpd hvan).elim fun dualRes hDual ↦ ?_
      by_cases hi : i ≤ m + 1
      · simp only [hi, ↓reduceIte]
        rw [polyBetti_eq_card_of_minimal_free hDual.1 (hDual.2.1 i hi).some j,
          polyBetti_eq_card_of_minimal_free hr (e (m + 1 - i)) ((Fintype.card V : ℤ) - j)]
        congr 1; ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · simp only [hi, ↓reduceIte]
        rw [polyBetti_eq_card_of_minimal_free hDual.1 (hDual.2.2 i hi).some j]; simp

/-- Shifted canonical Betti duality: shifting `gradedCanonicalObj V k M c` by `d : ℤ` replaces
`|V| - j` with `|V| + d - j`. -/
theorem polyBetti_gradedCanonicalObj_shiftObj
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    {c : ℕ} (hpd : polyPd M ≤ (c : WithBot ℕ))
    (hvan : ∀ i < c, Subsingleton (Ext.{u} (GradedModuleCat.toModuleCat.obj M)
      (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k)) i))
    (d : ℤ) (i : ℕ) (j : ℤ) :
    polyBetti ((gradedCanonicalObj V k M c).shiftObj d) i j =
      if i ≤ c then polyBetti M (c - i) ((Fintype.card V : ℤ) + d - j) else 0 := by
  rw [polyBetti_shiftObj, polyBetti_gradedCanonicalObj M hpd hvan]
  split_ifs with hi
  · congr 1; omega
  · rfl

/-- **Canonical Betti duality for perfect graded modules**: if `M` is a perfect `MvPolynomial V k`
module with `polyPd M = c`, then
`polyBetti (gradedCanonicalObj V k M c) i j =
  if i ≤ c then polyBetti M (c - i) (|V| - j) else 0`. -/
theorem polyBetti_gradedCanonicalObj_of_isPerfect
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    {c : ℕ} (hperf : Module.IsPerfect (MvPolynomial V k) M) (hpd : polyPd M = (c : WithBot ℕ))
    (i : ℕ) (j : ℤ) :
    polyBetti (gradedCanonicalObj V k M c) i j =
      if i ≤ c then polyBetti M (c - i) ((Fintype.card V : ℤ) - j) else 0 :=
  polyBetti_gradedCanonicalObj M hpd.le (subsingleton_ext_of_isPerfect_polyPd M hperf hpd) i j

/-- Shifted canonical Betti duality for perfect graded modules of codimension `c`. -/
theorem polyBetti_gradedCanonicalObj_shiftObj_of_isPerfect
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    {c : ℕ} (hperf : Module.IsPerfect (MvPolynomial V k) M) (hpd : polyPd M = (c : WithBot ℕ))
    (d : ℤ) (i : ℕ) (j : ℤ) :
    polyBetti ((gradedCanonicalObj V k M c).shiftObj d) i j =
      if i ≤ c then polyBetti M (c - i) ((Fintype.card V : ℤ) + d - j) else 0 :=
  polyBetti_gradedCanonicalObj_shiftObj M hpd.le
    (subsingleton_ext_of_isPerfect_polyPd M hperf hpd) d i j

/-- For a nontrivial finitely generated graded `MvPolynomial V k`-module `M` with `polyPd M ≤ c`
and `Ext_R^i(M, R) = 0` for `i < c`, the graded canonical module `gradedCanonicalObj V k M c` is
nontrivial and has `polyPd (gradedCanonicalObj V k M c) = c`. -/
theorem polyPd_gradedCanonicalObj
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    [Nontrivial M] {c : ℕ} (hpd : polyPd M ≤ (c : WithBot ℕ))
    (hvan : ∀ i < c, Subsingleton (Ext.{u} (GradedModuleCat.toModuleCat.obj M)
      (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k)) i)) :
    polyPd (gradedCanonicalObj V k M c) = (c : WithBot ℕ) := by
  refine le_antisymm ((polyPd_le_iff _ c).mpr fun n hn j ↦ ?_) ?_
  · have hnle : ¬ n ≤ c := by omega
    rw [polyBetti_gradedCanonicalObj M hpd hvan n j]
    simp only [hnle, ↓reduceIte]
  · obtain ⟨j₀, hj₀⟩ := exists_polyBetti_zero_ne_zero_of_nontrivial M
    refine le_polyPd_of_polyBetti_ne_zero (j := (Fintype.card V : ℤ) - j₀) ?_
    rw [polyBetti_gradedCanonicalObj M hpd hvan c ((Fintype.card V : ℤ) - j₀)]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, sub_sub_cancel]
    exact hj₀

/-- **Perfection of the graded canonical module**
(`\label{thm:graded-res-canonical-betti-duality}`): if `M` is a perfect graded `MvPolynomial V k`
module of codimension `c` (`polyPd M = c`), then `gradedCanonicalObj V k M c` is also perfect over
`MvPolynomial V k` with `polyPd (gradedCanonicalObj V k M c) = c`. -/
theorem isPerfect_gradedCanonicalObj
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    {c : ℕ} (hperf : Module.IsPerfect (MvPolynomial V k) M) (hpd : polyPd M = (c : WithBot ℕ)) :
    Module.IsPerfect (MvPolynomial V k) (gradedCanonicalObj V k M c) ∧
      polyPd (gradedCanonicalObj V k M c) = (c : WithBot ℕ) := by
  let R := MvPolynomial V k
  let ωM := gradedCanonicalObj V k M c
  have : Nontrivial M := hperf.nontrivial
  have hvan := subsingleton_ext_of_isPerfect_polyPd M hperf hpd
  have hpd_ω : polyPd ωM = (c : WithBot ℕ) := polyPd_gradedCanonicalObj M hpd.le hvan
  refine ⟨?_, hpd_ω⟩
  have hnt_ω : Nontrivial ωM := not_subsingleton_iff_nontrivial.mp fun hsub ↦
    WithBot.coe_ne_bot (hpd_ω.symm.trans ((polyPd_eq_bot_iff ωM).mpr hsub))
  have hpd_mod : projectiveDimension (ModuleCat.of R ωM) = (c : WithBot ℕ∞) := by
    have h := polyPd_eq_projectiveDimension ωM
    rw [hpd_ω] at h
    exact h.symm
  have hpd_ne_top : projectiveDimension (ModuleCat.of R ωM) ≠ ⊤ := fun h ↦
    ENat.natCast_ne_top c (WithBot.coe_inj.mp (hpd_mod.symm.trans h))
  have hann_le : Module.annihilator R M ≤ Module.annihilator R ωM := fun r hr ↦
    Module.mem_annihilator.mpr fun x ↦ Ext.smul_eq_zero_of_mem_annihilator_left hr x
  have hgrade_M : ((Module.annihilator R M).depth (ModuleCat.of R R) : WithBot ℕ∞) =
      (c : WithBot ℕ∞) := by
    have h1 := (Module.isPerfect_iff_same_univ.mp hperf).2.2.2
    have h2 := polyPd_eq_projectiveDimension M
    rw [hpd] at h2
    exact h1.trans h2.symm
  have hgrade_le : (c : WithBot ℕ∞) ≤
      ((Module.annihilator R ωM).depth (ModuleCat.of R R) : WithBot ℕ∞) := by
    rw [← hgrade_M]
    exact WithBot.coe_le_coe.mpr (Ideal.depth_mono hann_le (ModuleCat.of R R))
  have hgrade_ge : ((Module.annihilator R ωM).depth (ModuleCat.of R R) : WithBot ℕ∞) ≤
      (c : WithBot ℕ∞) := by
    rw [← Ideal.depth_shrink_self, ← hpd_mod]
    exact Module.grade_annihilator_le_projectiveDimension hpd_ne_top
  exact Module.isPerfect_iff_same_univ.mpr
    ⟨inferInstance, hnt_ω, hpd_ne_top, (le_antisymm hgrade_ge hgrade_le).trans hpd_mod.symm⟩

end FintypeVars

end CanonicalBettiDuality

end TauCeti
