/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic

/-!
# Brown–Spencer Strict Monoidal Groupoids of Crossed Modules

Building directly on the foundational theory of Whitehead precrossed and crossed modules in
`PaperLib.GroupTheory.GroupAction.CrossedModule.Basic` (`IsPrecrossedModule`, `IsCrossedModule`,
`IsPrecrossedModule.PiOne`) and `PaperLib.GroupTheory.Automorphism.Outer`
(`MulAut.ker_conj_eq_center`, `MulAut.OutAut`), this module supplies:

- `ConjAct` crossed-module instances for `ConjAct.toConjAct.toMonoidHom` and its restriction to any
  normal subgroup (`PaperLib.ConjAct.instIsCrossedModuleToConjAct`,
  `PaperLib.ConjAct.instIsCrossedModuleToConjActCompSubtype`);
- explicit homotopy-group isomorphisms `PaperLib.MulAut.conjKerMulEquivCenter` and
  `PaperLib.MulAut.conjPiOneMulEquivOutAut` identifying $\pi_2(\mathrm{inn}_G) \simeq Z(G)$ and
  $\pi_1(\mathrm{inn}_G) \simeq \mathrm{Out}(G)$;
- the **Brown–Spencer strict monoidal groupoid** `PaperLib.MonoidHom.CrossedModuleGroupoid d`
  associated to any crossed module `d : M →* G`, with strict monoidal laws, strict object
  inverses, explicit decategorification isomorphisms `piZeroMulEquivPiOne` onto
  `IsPrecrossedModule.PiOne d` and `autUnitMulEquivPiTwo` onto `d.ker`, and `[Nontrivial]`
  witnesses on `Multiplicative ℤ`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ConjAct.instIsCrossedModuleToConjAct`,
  `PaperLib.ConjAct.instIsCrossedModuleToConjActCompSubtype`: `IsCrossedModule` instances for
  `ConjAct.toConjAct` and its normal-subgroup restrictions.
- `PaperLib.MulAut.conjKerMulEquivCenter`, `PaperLib.MulAut.conjPiOneMulEquivOutAut`: explicit
  group isomorphisms `(MulAut.conj : G →* MulAut G).ker ≃* Subgroup.center G` and
  `IsPrecrossedModule.PiOne (MulAut.conj (G := G)) ≃* MulAut.OutAut G`.
- `PaperLib.MonoidHom.CrossedModuleGroupoid`, `PaperLib.MonoidHom.CrossedModuleGroupoid.Hom`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.instGroupoid`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.instMonoidalCategoryStruct`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.instMonoidalCategory`: the Brown–Spencer strict
  monoidal groupoid of a crossed module.
- `PaperLib.MonoidHom.CrossedModuleGroupoid.instGroupQuotientIsIsomorphic`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.piZeroMulEquivPiOne`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.autUnitMulEquivPiTwo`: group structure on
  isomorphism classes and explicit decategorification isomorphisms onto `IsPrecrossedModule.PiOne d`
  and `d.ker`.

## Main results

- `PaperLib.MulAut.coe_conjKerMulEquivCenter_apply`,
  `PaperLib.MulAut.coe_conjKerMulEquivCenter_symm_apply`,
  `PaperLib.MulAut.conjPiOneMulEquivOutAut_mkPiOne`,
  `PaperLib.MulAut.conjPiOneMulEquivOutAut_symm_mk`: evaluation formulas for inner-automorphism
  homotopy-group isomorphisms.
- `PaperLib.MonoidHom.CrossedModuleGroupoid.hom_ext`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.nonempty_iso_iff_mul_inv_mem_range`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.nonempty_iso_iff_inv_mul_mem_range`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.nonempty_iso_iff_quotient_mk_eq`: morphism
  extensionality and isomorphism criteria in `CrossedModuleGroupoid d`.
- `PaperLib.MonoidHom.CrossedModuleGroupoid.tensorHom_id`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.id_tensorHom`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.tensorHom_assoc_hom`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.comp_tensorHom_comp`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.tensorObj_inv`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.inv_tensorObj`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.tensorUnit_tensorObj`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.tensorObj_tensorUnit`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.tensorObj_assoc`: strict monoidal laws and strict
  object inverses.
- `PaperLib.MonoidHom.CrossedModuleGroupoid.piZeroMulEquivPiOne_apply`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.piZeroMulEquivPiOne_symm_apply`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.coe_autUnitMulEquivPiTwo_apply`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.autUnitMulEquivPiTwo_symm_asIso_hom_hom`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.autUnitMulEquivPiTwo_symm_asIso_inv_hom`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.nontrivial_piZero_one_multiplicative_int`,
  `PaperLib.MonoidHom.CrossedModuleGroupoid.nontrivial_autUnit_one_multiplicative_int`:
  decategorification evaluation lemmas and nontriviality witnesses on `Multiplicative ℤ`.

## References

* R. Brown and C. B. Spencer, *G-groupoids, crossed modules and the fundamental groupoid of a
  topological group* (1976), Indagationes Mathematicae (Proceedings) 79, 296--302.
* J. H. C. Whitehead, *Combinatorial homotopy. II* (1949), Bulletin of the American Mathematical
  Society 55, 453--496.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 3--5,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  3, ISBN 1-85233-587-4, Zbl 1003.00001.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 1, Section
  1.1, ISBN 048680903X.
-/

public section

namespace PaperLib

open scoped IsPrecrossedModule IsCrossedModule

/-! ### `ConjAct` Crossed Modules and Inner-Automorphism Invariants -/

namespace ConjAct

variable {G : Type*} [Group G]

/-- Under Mathlib's conjugation action of `ConjAct G` on `G`, `ConjAct.toConjAct.toMonoidHom`
is a crossed module. -/
instance instIsCrossedModuleToConjAct :
    IsCrossedModule (_root_.ConjAct.toConjAct.toMonoidHom : G →* _root_.ConjAct G) where
  bdy_smul _ _ := rfl
  peiffer _ _ := rfl

/-- Under the conjugation action of `ConjAct G` on a normal subgroup `N` of `G`, the composite
inclusion `N →* ConjAct G` is a crossed module. -/
instance instIsCrossedModuleToConjActCompSubtype (N : Subgroup G) [N.Normal] :
    IsCrossedModule
      (_root_.ConjAct.toConjAct.toMonoidHom.comp N.subtype : N →* _root_.ConjAct G) where
  bdy_smul _ _ := rfl
  peiffer _ _ := Subtype.ext rfl

end ConjAct

namespace MulAut

variable {G : Type*} [Group G]

/-- Canonical multiplicative equivalence `(MulAut.conj : G →* MulAut G).ker ≃* Subgroup.center G`
identifying the second homotopy group $\pi_2(\mathrm{inn}_G)$ with the center of `G`. -/
@[expose] def conjKerMulEquivCenter :
    (_root_.MulAut.conj : G →* _root_.MulAut G).ker ≃* Subgroup.center G :=
  MulEquiv.subgroupCongr (_root_.MulAut.ker_conj_eq_center G)

/-- Applying `conjKerMulEquivCenter` preserves the underlying element of `G`. -/
@[simp, grind =] theorem coe_conjKerMulEquivCenter_apply
    (x : (_root_.MulAut.conj : G →* _root_.MulAut G).ker) :
    ((conjKerMulEquivCenter x : Subgroup.center G) : G) = x.1 := rfl

/-- Applying `conjKerMulEquivCenter.symm` preserves the underlying element of `G`. -/
@[simp, grind =] theorem coe_conjKerMulEquivCenter_symm_apply (x : Subgroup.center G) :
    ((conjKerMulEquivCenter.symm x :
      (_root_.MulAut.conj : G →* _root_.MulAut G).ker) : G) = x.1 := rfl

/-- Canonical multiplicative equivalence `π₁(MulAut.conj) ≃* MulAut.OutAut G` identifying the
fundamental group of the inner-automorphism crossed module with the outer automorphism group. -/
@[expose] def conjPiOneMulEquivOutAut :
    IsPrecrossedModule.PiOne (_root_.MulAut.conj (G := G)) ≃* _root_.MulAut.OutAut G :=
  QuotientGroup.quotientMulEquivOfEq (_root_.MulAut.innerAut_def G).symm

/-- `conjPiOneMulEquivOutAut` sends the class of `φ : MulAut G` in `π₁(MulAut.conj)` to its class
in `MulAut.OutAut G`. -/
@[simp, grind =] theorem conjPiOneMulEquivOutAut_mkPiOne (φ : _root_.MulAut G) :
    conjPiOneMulEquivOutAut
      (IsPrecrossedModule.mkPiOne (_root_.MulAut.conj (G := G)) φ) =
        (QuotientGroup.mk φ : _root_.MulAut.OutAut G) := rfl

/-- `conjPiOneMulEquivOutAut.symm` sends the class of `φ : MulAut G` in `MulAut.OutAut G` to its
class in `π₁(MulAut.conj)`. -/
@[simp, grind =] theorem conjPiOneMulEquivOutAut_symm_mk (φ : _root_.MulAut G) :
    conjPiOneMulEquivOutAut.symm (QuotientGroup.mk φ : _root_.MulAut.OutAut G) =
      IsPrecrossedModule.mkPiOne (_root_.MulAut.conj (G := G)) φ := rfl

end MulAut

/-! ### Brown–Spencer Strict Monoidal Groupoid -/

namespace MonoidHom

/-- Object carrier of the Brown–Spencer strict monoidal groupoid `𝒢(d)` associated to a boundary
homomorphism `d : M →* G`, wrapping elements of `G`. -/
@[ext]
structure CrossedModuleGroupoid {M G : Type*} [Group M] [Group G] (d : M →* G) where
  /-- The underlying group element in `G`. -/
  val : G

namespace CrossedModuleGroupoid

open CategoryTheory MonoidalCategory

section GroupoidStructure

variable {M G : Type*} [Group M] [Group G] {d : M →* G}

/-- The identity element `1 : G` inhabits `CrossedModuleGroupoid d`. -/
instance instInhabited : Inhabited (CrossedModuleGroupoid d) := ⟨⟨1⟩⟩

/-- Morphism in `CrossedModuleGroupoid d` from `X` to `Y`: an element `hom : M` satisfying
`d hom * X.val = Y.val`. -/
@[ext]
structure Hom (X Y : CrossedModuleGroupoid d) where
  /-- The arrow label in `M`. -/
  hom : M
  /-- Target compatibility `d hom * X.val = Y.val`. -/
  target_eq : d hom * X.val = Y.val

/-- Action-groupoid structure on `CrossedModuleGroupoid d` with identity `1`, diagrammatic
composition `(f₁ ≫ f₂).hom = f₂.hom * f₁.hom`, and inverse `(inv f).hom = f.hom⁻¹`. -/
instance instGroupoid : Groupoid (CrossedModuleGroupoid d) where
  Hom := Hom
  id X := ⟨1, by rw [map_one, one_mul]⟩
  comp f₁ f₂ := ⟨f₂.hom * f₁.hom, by rw [map_mul, mul_assoc, f₁.target_eq, f₂.target_eq]⟩
  id_comp f := Hom.ext (mul_one f.hom)
  comp_id f := Hom.ext (one_mul f.hom)
  assoc f₁ f₂ f₃ := Hom.ext (mul_assoc f₃.hom f₂.hom f₁.hom).symm
  inv f := ⟨f.hom⁻¹, by rw [← f.target_eq, map_inv, inv_mul_cancel_left]⟩
  inv_comp f := Hom.ext (mul_inv_cancel f.hom)
  comp_inv f := Hom.ext (inv_mul_cancel f.hom)

/-- Two morphisms in `CrossedModuleGroupoid d` with the same source and target are equal if their
underlying elements in `M` are equal. -/
@[ext] theorem hom_ext {X Y : CrossedModuleGroupoid d} {f₁ f₂ : X ⟶ Y} (h : f₁.hom = f₂.hom) :
    f₁ = f₂ := Hom.ext h

/-- Two morphisms in `CrossedModuleGroupoid d` with the same source and target are equal if and
only if their underlying elements in `M` are equal. -/
add_decl_doc PaperLib.MonoidHom.CrossedModuleGroupoid.hom_ext_iff

/-- The underlying element in `M` of the identity morphism `𝟙 X` is `1`. -/
@[simp, grind =] theorem id_hom (X : CrossedModuleGroupoid d) : (𝟙 X : X ⟶ X).hom = 1 := rfl

/-- The underlying element in `M` of a composite `f₁ ≫ f₂` is `f₂.hom * f₁.hom`. -/
@[simp, grind =] theorem comp_hom {X Y Z : CrossedModuleGroupoid d} (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z) :
    (f₁ ≫ f₂).hom = f₂.hom * f₁.hom := rfl

/-- The underlying element in `M` of the groupoid inverse `Groupoid.inv f` is `f.hom⁻¹`. -/
theorem groupoid_inv_hom {X Y : CrossedModuleGroupoid d} (f : X ⟶ Y) :
    (Groupoid.inv f).hom = f.hom⁻¹ := rfl

/-- The underlying element in `M` of the categorical inverse `CategoryTheory.inv f` is
`f.hom⁻¹`. -/
@[simp, grind =] theorem inv_hom {X Y : CrossedModuleGroupoid d} (f : X ⟶ Y) :
    (CategoryTheory.inv f).hom = f.hom⁻¹ := by rw [← Groupoid.inv_eq_inv]; rfl

/-- The underlying element in `M` of `eqToHom h` is `1`. -/
@[simp, grind =] theorem eqToHom_hom {X Y : CrossedModuleGroupoid d} (h : X = Y) :
    (eqToHom h).hom = 1 := by cases h; rfl

/-- Two objects `X, Y` in `CrossedModuleGroupoid d` are isomorphic if and only if
`Y.val * X.val⁻¹ ∈ d.range`. -/
theorem nonempty_iso_iff_mul_inv_mem_range {X Y : CrossedModuleGroupoid d} :
    Nonempty (X ≅ Y) ↔ Y.val * X.val⁻¹ ∈ d.range := by
  rw [(Groupoid.isoEquivHom X Y).nonempty_congr]
  exact ⟨fun ⟨f⟩ ↦ ⟨f.hom, eq_mul_inv_of_mul_eq f.target_eq⟩,
    fun ⟨m, hm⟩ ↦ ⟨⟨m, mul_eq_of_eq_mul_inv hm⟩⟩⟩

end GroupoidStructure

section MonoidalStructure

variable {M G : Type*} [Group M] [Group G] [MulDistribMulAction G M]
  {d : M →* G} [IsCrossedModule d]

/-- Monoidal data on `CrossedModuleGroupoid d`: multiplication on objects, `⟨1⟩` as unit,
semidirect product `f₁.hom * (X₁.val • f₂.hom)` on morphisms, and `eqToIso` coherence
isomorphisms. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (CrossedModuleGroupoid d) where
  tensorObj X Y := ⟨X.val * Y.val⟩
  whiskerLeft X {Y₁ Y₂} f := ⟨X.val • f.hom, by
    calc d (X.val • f.hom) * (X.val * Y₁.val)
        = (X.val * d f.hom * X.val⁻¹) * (X.val * Y₁.val) := by rw [IsPrecrossedModule.bdy_smul]
      _ = X.val * (d f.hom * Y₁.val) := by group
      _ = X.val * Y₂.val := by rw [f.target_eq]⟩
  whiskerRight {X₁ X₂} f Y := ⟨f.hom, by rw [← mul_assoc, f.target_eq]⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f₁ f₂ := ⟨f₁.hom * (X₁.val • f₂.hom), by
    calc d (f₁.hom * (X₁.val • f₂.hom)) * (X₁.val * X₂.val)
        = d f₁.hom * (X₁.val * d f₂.hom * X₁.val⁻¹) * (X₁.val * X₂.val) := by
          rw [map_mul, IsPrecrossedModule.bdy_smul]
      _ = (d f₁.hom * X₁.val) * (d f₂.hom * X₂.val) := by group
      _ = Y₁.val * Y₂.val := by rw [f₁.target_eq, f₂.target_eq]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := eqToIso (CrossedModuleGroupoid.ext (mul_assoc X.val Y.val Z.val))
  leftUnitor X := eqToIso (CrossedModuleGroupoid.ext (one_mul X.val))
  rightUnitor X := eqToIso (CrossedModuleGroupoid.ext (mul_one X.val))

/-- The underlying group element of the tensor product `X ⊗ Y` is `X.val * Y.val`. -/
@[simp, grind =] theorem tensorObj_val (X Y : CrossedModuleGroupoid d) :
    (X ⊗ Y).val = X.val * Y.val := rfl

/-- The underlying group element of the monoidal unit `𝟙_ (CrossedModuleGroupoid d)` is `1`. -/
@[simp, grind =] theorem tensorUnit_val : (𝟙_ (CrossedModuleGroupoid d)).val = 1 := rfl

/-- Left whiskering `X ◁ f` acts on the arrow label in `M` by `X.val • f.hom`. -/
@[simp, grind =] theorem whiskerLeft_hom (X : CrossedModuleGroupoid d)
    {Y₁ Y₂ : CrossedModuleGroupoid d} (f : Y₁ ⟶ Y₂) : (X ◁ f).hom = X.val • f.hom := rfl

/-- Right whiskering `f ▷ Y` preserves the arrow label `f.hom` in `M`. -/
@[simp, grind =] theorem whiskerRight_hom {X₁ X₂ : CrossedModuleGroupoid d} (f : X₁ ⟶ X₂)
    (Y : CrossedModuleGroupoid d) : (f ▷ Y).hom = f.hom := rfl

/-- The tensor product of morphisms `f₁ ⊗ₘ f₂` has arrow label `f₁.hom * (X₁.val • f₂.hom)`. -/
@[simp, grind =] theorem tensorHom_hom {X₁ Y₁ X₂ Y₂ : CrossedModuleGroupoid d}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) : (f₁ ⊗ₘ f₂).hom = f₁.hom * (X₁.val • f₂.hom) := rfl

/-- The forward associator morphism `(α_ X Y Z).hom` has trivial arrow label `1`. -/
@[simp, grind =] theorem associator_hom_hom (X Y Z : CrossedModuleGroupoid d) :
    (α_ X Y Z).hom.hom = 1 := by
  simp only [MonoidalCategoryStruct.associator, eqToIso.hom, eqToHom_hom]

/-- The inverse associator morphism `(α_ X Y Z).inv` has trivial arrow label `1`. -/
@[simp, grind =] theorem associator_inv_hom (X Y Z : CrossedModuleGroupoid d) :
    (α_ X Y Z).inv.hom = 1 := by
  simp only [MonoidalCategoryStruct.associator, eqToIso.inv, eqToHom_hom]

/-- The forward left unitor morphism `(λ_ X).hom` has trivial arrow label `1`. -/
@[simp, grind =] theorem leftUnitor_hom_hom (X : CrossedModuleGroupoid d) :
    (λ_ X).hom.hom = 1 := by
  simp only [MonoidalCategoryStruct.leftUnitor, eqToIso.hom, eqToHom_hom]

/-- The inverse left unitor morphism `(λ_ X).inv` has trivial arrow label `1`. -/
@[simp, grind =] theorem leftUnitor_inv_hom (X : CrossedModuleGroupoid d) :
    (λ_ X).inv.hom = 1 := by
  simp only [MonoidalCategoryStruct.leftUnitor, eqToIso.inv, eqToHom_hom]

/-- The forward right unitor morphism `(ρ_ X).hom` has trivial arrow label `1`. -/
@[simp, grind =] theorem rightUnitor_hom_hom (X : CrossedModuleGroupoid d) :
    (ρ_ X).hom.hom = 1 := by
  simp only [MonoidalCategoryStruct.rightUnitor, eqToIso.hom, eqToHom_hom]

/-- The inverse right unitor morphism `(ρ_ X).inv` has trivial arrow label `1`. -/
@[simp, grind =] theorem rightUnitor_inv_hom (X : CrossedModuleGroupoid d) :
    (ρ_ X).inv.hom = 1 := by
  simp only [MonoidalCategoryStruct.rightUnitor, eqToIso.inv, eqToHom_hom]

/-- Brown–Spencer monoidal groupoid structure on `CrossedModuleGroupoid d`. -/
instance instMonoidalCategory : MonoidalCategory (CrossedModuleGroupoid d) where
  tensorHom_def f g := by
    ext
    simp only [tensorHom_hom, comp_hom, whiskerLeft_hom, whiskerRight_hom, ← f.target_eq,
      mul_smul, IsCrossedModule.peiffer]
    group
  id_tensorHom_id _ _ := by
    ext
    simp only [tensorHom_hom, id_hom, smul_one, mul_one]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext
    simp only [comp_hom, tensorHom_hom, ← f₁.target_eq, mul_smul, IsCrossedModule.peiffer,
      smul_mul']
    group
  whiskerLeft_id X Y := by
    ext
    simp only [whiskerLeft_hom, id_hom, smul_one]
  id_whiskerRight X Y := by
    ext
    simp only [whiskerRight_hom, id_hom]
  associator_naturality f₁ f₂ f₃ := by
    ext
    simp only [comp_hom, associator_hom_hom, tensorHom_hom, tensorObj_val, one_mul, mul_one,
      mul_smul, smul_mul', mul_assoc]
  leftUnitor_naturality f := by
    ext
    simp only [comp_hom, leftUnitor_hom_hom, whiskerLeft_hom, tensorUnit_val, one_smul, one_mul,
      mul_one]
  rightUnitor_naturality f := by
    ext
    simp only [comp_hom, rightUnitor_hom_hom, whiskerRight_hom, one_mul, mul_one]
  pentagon W X Y Z := by
    ext
    simp only [comp_hom, whiskerRight_hom, associator_hom_hom, whiskerLeft_hom, smul_one, mul_one]
  triangle X Y := by
    ext
    simp only [comp_hom, associator_hom_hom, whiskerLeft_hom, leftUnitor_hom_hom, smul_one, mul_one,
      whiskerRight_hom, rightUnitor_hom_hom]

/-- Strict right-identity law on morphisms: tensoring with `𝟙 X₂` equals right whiskering. -/
theorem tensorHom_id {X₁ Y₁ : CrossedModuleGroupoid d} (f : X₁ ⟶ Y₁)
    (X₂ : CrossedModuleGroupoid d) : f ⊗ₘ 𝟙 X₂ = f ▷ X₂ := by
  ext
  simp only [tensorHom_hom, id_hom, smul_one, mul_one, whiskerRight_hom]

/-- Strict left-identity law on morphisms: tensoring with `𝟙 X₁` equals left whiskering. -/
theorem id_tensorHom (X₁ : CrossedModuleGroupoid d) {X₂ Y₂ : CrossedModuleGroupoid d}
    (f : X₂ ⟶ Y₂) : 𝟙 X₁ ⊗ₘ f = X₁ ◁ f := by
  ext
  simp only [tensorHom_hom, id_hom, one_mul, whiskerLeft_hom]

/-- Strict associativity of morphism labels in `CrossedModuleGroupoid d`. -/
theorem tensorHom_assoc_hom {X₁ Y₁ X₂ Y₂ X₃ Y₃ : CrossedModuleGroupoid d}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃).hom = (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)).hom := by
  simp only [tensorHom_hom, tensorObj_val, mul_smul, smul_mul', mul_assoc]

/-- Middle-four interchange law in `CrossedModuleGroupoid d`. -/
theorem comp_tensorHom_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : CrossedModuleGroupoid d}
    (f₁ : X₁ ⟶ Y₁) (f₁' : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (f₂' : Y₂ ⟶ Z₂) :
    (f₁ ≫ f₁') ⊗ₘ (f₂ ≫ f₂') = (f₁ ⊗ₘ f₂) ≫ (f₁' ⊗ₘ f₂') :=
  (MonoidalCategory.tensorHom_comp_tensorHom f₁ f₂ f₁' f₂').symm

/-- Strict right tensor inverse for objects: `g ⊗ ⟨g.val⁻¹⟩ = 𝟙_ _`. -/
@[simp, grind =] theorem tensorObj_inv (g : CrossedModuleGroupoid d) :
    g ⊗ ⟨g.val⁻¹⟩ = 𝟙_ (CrossedModuleGroupoid d) := by
  ext
  simp only [tensorObj_val, mul_inv_cancel, tensorUnit_val]

/-- Strict left tensor inverse for objects: `⟨g.val⁻¹⟩ ⊗ g = 𝟙_ _`. -/
@[simp, grind =] theorem inv_tensorObj (g : CrossedModuleGroupoid d) :
    (⟨g.val⁻¹⟩ : CrossedModuleGroupoid d) ⊗ g = 𝟙_ (CrossedModuleGroupoid d) := by
  ext
  simp only [tensorObj_val, inv_mul_cancel, tensorUnit_val]

/-- Strict left unit law for objects: `𝟙_ (CrossedModuleGroupoid d) ⊗ g = g`. -/
@[simp, grind =] theorem tensorUnit_tensorObj (g : CrossedModuleGroupoid d) :
    𝟙_ (CrossedModuleGroupoid d) ⊗ g = g := by
  ext
  simp only [tensorObj_val, tensorUnit_val, one_mul]

/-- Strict right unit law for objects: `g ⊗ 𝟙_ (CrossedModuleGroupoid d) = g`. -/
@[simp, grind =] theorem tensorObj_tensorUnit (g : CrossedModuleGroupoid d) :
    g ⊗ 𝟙_ (CrossedModuleGroupoid d) = g := by
  ext
  simp only [tensorObj_val, tensorUnit_val, mul_one]

/-- Strict associativity for objects: `(g₁ ⊗ g₂) ⊗ g₃ = g₁ ⊗ (g₂ ⊗ g₃)`. -/
theorem tensorObj_assoc (g₁ g₂ g₃ : CrossedModuleGroupoid d) :
    (g₁ ⊗ g₂) ⊗ g₃ = g₁ ⊗ (g₂ ⊗ g₃) := by
  ext
  simp only [tensorObj_val, mul_assoc]

/-- By normality of `d.range`, `X` and `Y` are isomorphic in `CrossedModuleGroupoid d` if and only
if `X.val⁻¹ * Y.val ∈ d.range`. -/
theorem nonempty_iso_iff_inv_mul_mem_range {X Y : CrossedModuleGroupoid d} :
    Nonempty (X ≅ Y) ↔ X.val⁻¹ * Y.val ∈ d.range := by
  rw [nonempty_iso_iff_mul_inv_mem_range]
  have hn : d.range.Normal := IsPrecrossedModule.rangeNormal (bdy := d)
  exact ⟨fun h ↦ by simpa [mul_assoc] using hn.conj_mem _ h X.val⁻¹,
    fun h ↦ by simpa [mul_assoc] using hn.conj_mem _ h X.val⟩

/-- Two objects `X, Y` in `CrossedModuleGroupoid d` are isomorphic if and only if they represent
the same element of `IsPrecrossedModule.PiOne d`. -/
theorem nonempty_iso_iff_quotient_mk_eq {X Y : CrossedModuleGroupoid d} :
    Nonempty (X ≅ Y) ↔
      IsPrecrossedModule.mkPiOne d X.val = IsPrecrossedModule.mkPiOne d Y.val := by
  rw [nonempty_iso_iff_inv_mul_mem_range, ← IsPrecrossedModule.mkPiOne_eq_one_iff,
    map_mul, map_inv, inv_mul_eq_one]

/-- Group structure on `π₀(𝒢(d)) = Quotient (isIsomorphicSetoid (CrossedModuleGroupoid d))`
induced by `⊗` and `g ↦ ⟨g.val⁻¹⟩`. -/
instance instGroupQuotientIsIsomorphic :
    Group (Quotient (isIsomorphicSetoid (CrossedModuleGroupoid d))) where
  one := Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d)) (𝟙_ (CrossedModuleGroupoid d))
  mul := Quotient.map₂ (· ⊗ ·) fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨tensorIso e₁ e₂⟩
  inv := Quotient.map (fun g ↦ ⟨g.val⁻¹⟩) fun _ _ h ↦
    nonempty_iso_iff_quotient_mk_eq.mpr <| by
      simpa only [map_inv, inv_inj] using nonempty_iso_iff_quotient_mk_eq.mp h
  mul_assoc := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦
    congrArg (Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d))) (tensorObj_assoc a b c)
  one_mul := Quotient.ind fun a ↦
    congrArg (Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d))) (tensorUnit_tensorObj a)
  mul_one := Quotient.ind fun a ↦
    congrArg (Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d))) (tensorObj_tensorUnit a)
  inv_mul_cancel := Quotient.ind fun a ↦
    congrArg (Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d))) (inv_tensorObj a)

/-- The isomorphism class of the monoidal unit is the identity element `1` in `π₀(𝒢(d))`. -/
@[simp, grind =] theorem quotient_mk_tensorUnit :
    Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d)) (𝟙_ (CrossedModuleGroupoid d)) =
      1 := rfl

/-- Multiplication of isomorphism classes in `π₀(𝒢(d))` is induced by tensor product `X ⊗ Y`. -/
@[simp, grind =] theorem quotient_mk_mul_quotient_mk (X Y : CrossedModuleGroupoid d) :
    Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d)) X *
        Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d)) Y =
      Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d)) (X ⊗ Y) := rfl

/-- Inversion of an isomorphism class in `π₀(𝒢(d))` is given by inverting its underlying element
in `G`. -/
@[simp, grind =] theorem quotient_mk_inv (X : CrossedModuleGroupoid d) :
    (Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d)) X)⁻¹ =
      Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d)) ⟨X.val⁻¹⟩ := rfl

variable (d) in
/-- Canonical decategorification isomorphism `π₀(𝒢(d)) ≃* IsPrecrossedModule.PiOne d` identifying
isomorphism classes of objects in `CrossedModuleGroupoid d` with `π₁(d) = G ⧸ d.range`. -/
@[expose] def piZeroMulEquivPiOne :
    Quotient (isIsomorphicSetoid (CrossedModuleGroupoid d)) ≃* IsPrecrossedModule.PiOne d where
  toFun := Quotient.lift (fun X ↦ IsPrecrossedModule.mkPiOne d X.val)
    fun _ _ h ↦ nonempty_iso_iff_quotient_mk_eq.mp h
  invFun := IsPrecrossedModule.liftPiOne
    (_root_.MonoidHom.mk'
      (fun g ↦ Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d)) ⟨g⟩)
      fun _ _ ↦ rfl)
    fun g hg ↦ by
      rw [_root_.MonoidHom.mem_ker]
      exact Quotient.sound <| nonempty_iso_iff_quotient_mk_eq.mpr <| by
        rw [tensorUnit_val, map_one]
        exact IsPrecrossedModule.mkPiOne_eq_one_iff.mpr hg
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv q := IsPrecrossedModule.piOne_induction_on q fun _ ↦ rfl
  map_mul' := Quotient.ind₂ fun _ _ ↦ rfl

/-- `piZeroMulEquivPiOne d` maps the isomorphism class of `X` to `mkPiOne d X.val`. -/
@[simp, grind =] theorem piZeroMulEquivPiOne_apply (X : CrossedModuleGroupoid d) :
    piZeroMulEquivPiOne d (Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d)) X) =
      IsPrecrossedModule.mkPiOne d X.val := rfl

/-- `(piZeroMulEquivPiOne d).symm` maps `mkPiOne d g` to the isomorphism class of `⟨g⟩`. -/
@[simp, grind =] theorem piZeroMulEquivPiOne_symm_apply (g : G) :
    (piZeroMulEquivPiOne d).symm (IsPrecrossedModule.mkPiOne d g) =
      Quotient.mk (isIsomorphicSetoid (CrossedModuleGroupoid d)) ⟨g⟩ := rfl

variable (d) in
/-- Canonical decategorification isomorphism `Aut(𝟙_ 𝒢(d)) ≃* π₂(d) = d.ker` identifying the
automorphism group of the monoidal unit object in `CrossedModuleGroupoid d` with `d.ker`. -/
@[expose] def autUnitMulEquivPiTwo : Aut (𝟙_ (CrossedModuleGroupoid d)) ≃* d.ker where
  toFun e := ⟨e.asIso.hom.hom, (mul_one (d e.asIso.hom.hom)).symm.trans e.asIso.hom.target_eq⟩
  invFun k := Aut.of
    ⟨Hom.mk k.1 (by rw [tensorUnit_val, mul_one, _root_.MonoidHom.mem_ker.mp k.2]),
      Hom.mk (k.1)⁻¹
        (by rw [tensorUnit_val, mul_one, map_inv, _root_.MonoidHom.mem_ker.mp k.2, inv_one]),
      Hom.ext (inv_mul_cancel k.1), Hom.ext (mul_inv_cancel k.1)⟩
  left_inv e := by ext; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- `autUnitMulEquivPiTwo d` extracts the kernel element `e.asIso.hom.hom : d.ker`. -/
theorem autUnitMulEquivPiTwo_apply (e : Aut (𝟙_ (CrossedModuleGroupoid d))) :
    autUnitMulEquivPiTwo d e =
      ⟨e.asIso.hom.hom, (mul_one (d e.asIso.hom.hom)).symm.trans e.asIso.hom.target_eq⟩ := rfl

/-- `(autUnitMulEquivPiTwo d).symm` constructs the unit automorphism with label `k.1` and inverse
label `k.1⁻¹`. -/
theorem autUnitMulEquivPiTwo_symm_apply (k : d.ker) :
    (autUnitMulEquivPiTwo d).symm k = Aut.of
      ⟨Hom.mk k.1 (by rw [tensorUnit_val, mul_one, _root_.MonoidHom.mem_ker.mp k.2]),
        Hom.mk (k.1)⁻¹
          (by rw [tensorUnit_val, mul_one, map_inv, _root_.MonoidHom.mem_ker.mp k.2, inv_one]),
        Hom.ext (inv_mul_cancel k.1), Hom.ext (mul_inv_cancel k.1)⟩ := rfl

/-- The underlying element in `M` of `autUnitMulEquivPiTwo d e` is `e.asIso.hom.hom`. -/
@[simp, grind =] theorem coe_autUnitMulEquivPiTwo_apply
    (e : Aut (𝟙_ (CrossedModuleGroupoid d))) :
    ((autUnitMulEquivPiTwo d e : d.ker) : M) = e.asIso.hom.hom := rfl

/-- The underlying arrow label in `M` of `(autUnitMulEquivPiTwo d).symm k` is `k.1`. -/
@[simp, grind =] theorem autUnitMulEquivPiTwo_symm_asIso_hom_hom (k : d.ker) :
    ((autUnitMulEquivPiTwo d).symm k).asIso.hom.hom = k.1 := rfl

/-- The inverse arrow label in `M` of `(autUnitMulEquivPiTwo d).symm k` is `k.1⁻¹`. -/
@[simp, grind =] theorem autUnitMulEquivPiTwo_symm_asIso_inv_hom (k : d.ker) :
    ((autUnitMulEquivPiTwo d).symm k).asIso.inv.hom = k.1⁻¹ := rfl

end MonoidalStructure

section NontrivialWitness

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- Non-vacuity witness: the Brown–Spencer groupoid of `1 : Multiplicative ℤ →* Multiplicative ℤ`
has a nontrivial group of isomorphism classes `π₀(𝒢(1))`. -/
theorem nontrivial_piZero_one_multiplicative_int :
    Nontrivial (Quotient (isIsomorphicSetoid
      (CrossedModuleGroupoid (1 : Multiplicative ℤ →* Multiplicative ℤ)))) :=
  @Function.Injective.nontrivial _ _ nontrivial_piOne_one_trivial_multiplicative_int _
    (piZeroMulEquivPiOne (1 : Multiplicative ℤ →* Multiplicative ℤ)).symm.injective

/-- Non-vacuity witness: the Brown–Spencer groupoid of `1 : Multiplicative ℤ →* Multiplicative ℤ`
has a nontrivial unit automorphism group `Aut(𝟙_ 𝒢(1))`. -/
theorem nontrivial_autUnit_one_multiplicative_int :
    Nontrivial (Aut (𝟙_
      (CrossedModuleGroupoid (1 : Multiplicative ℤ →* Multiplicative ℤ)))) :=
  @Function.Injective.nontrivial _ _ nontrivial_ker_one_multiplicative_int _
    (autUnitMulEquivPiTwo (1 : Multiplicative ℤ →* Multiplicative ℤ)).symm.injective

end NontrivialWitness

end CrossedModuleGroupoid

end MonoidHom

end PaperLib
