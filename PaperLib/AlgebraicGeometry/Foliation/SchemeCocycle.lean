module

public import PaperLib.Algebra.CharP.Derivation
public import PaperLib.AlgebraicGeometry.Differential.Basic
public import PaperLib.AlgebraicGeometry.Picard.Cocycle
public import TauCeti.AlgebraicGeometry.LineBundle.Class

/-!
# Rank-One Scheme Foliations, Canonical Cocycle Line Bundles, and the Euler Foliation

For an arbitrary morphism of schemes `f : X ⟶ S`, this module equips the relative tangent
derivations `f.Derivation (SheafOfModules.unit X.ringCatSheaf)` (`Scheme.Hom.TangentDerivation f`)
with their sectionwise commutator Lie bracket and `LieRing` structure, develops rank-one scheme
foliations relative to indexed open families `U : ι → X.Opens` glued by inverse multiplicative Čech
`1`-cocycles of `𝒪_X^×`, defines their canonical invertible sheaf `K_ℱ`, canonical Picard class
`[K_ℱ] ∈ LineBundleClass X`, and residue-field singular locus `Sing(ℱ) ⊆ X`, and establishes chart
independence and the affine-chart criterion for `Sing(ℱ)`.

Finally, we associate to every global relative tangent derivation `ν` a globally generated rank-one
scheme foliation on the single-open cover `(⊤)` with trivial canonical Picard class `1`, lift
algebra derivations `_root_.Derivation R A A` canonically to relative tangent derivations on
`Spec (.of A) ⟶ Spec (.of R)`, and construct the Euler foliation `eulerFoliation K` (`T ∂_T`) on
`𝔸¹_K = Spec (.of (Polynomial K))` over any field `K`, proving that the origin prime `(T)` belongs
to `(eulerFoliation K).singularLocus` whereas the unit prime `(T - 1)` does not.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.TangentDerivation`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.unitD`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.instAddCommGroupUnit`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.instBracketUnit`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.lie_d`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.lie_unitD`, and
  `AlgebraicGeometry.Scheme.Hom.Derivation.instLieRingUnit`: commutator bracket and Lie ring
  structure on `f.Derivation (SheafOfModules.unit X.ringCatSheaf)`.
* `AlgebraicGeometry.Scheme.Opens.sectionIso`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.evalOpen`, and
  `AlgebraicGeometry.Scheme.Hom.Derivation.restrictOpen`: canonical open-immersion section
  identification `Γ(X, W) ≅ Γ(V, V.ι ⁻¹ᵁ W)` for `W ≤ V`, local section evaluation of open-chart
  tangent derivations, and restriction of global tangent derivations to open subschemes.
* `AlgebraicGeometry.RankOneSchemeFoliation`,
  `AlgebraicGeometry.RankOneSchemeFoliation.canonicalSheaf`,
  `AlgebraicGeometry.RankOneSchemeFoliation.canonicalClass`, and
  `AlgebraicGeometry.RankOneSchemeFoliation.singularLocus`: rank-one scheme foliations, glued
  canonical line bundle, canonical Picard class, and singular locus.
* `AlgebraicGeometry.RankOneSchemeFoliation.map_evalOpen_global_eq`,
  `AlgebraicGeometry.RankOneSchemeFoliation.mem_singularLocus_iff_of_mem`, and
  `AlgebraicGeometry.RankOneSchemeFoliation.mem_singularLocus_iff_of_isAffineOpen`: global-section
  overlap identity, chart independence, and affine-chart criterion for `Sing(ℱ)`.
* `AlgebraicGeometry.RankOneSchemeFoliation.ofGlobalDerivation`,
  `AlgebraicGeometry.RankOneSchemeFoliation.canonicalClass_ofGlobalDerivation`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.ofSpecDerivation`,
  `AlgebraicGeometry.eulerGlobalDerivation`, `AlgebraicGeometry.eulerFoliation`,
  `AlgebraicGeometry.affineLineOrigin`, `AlgebraicGeometry.affineLineUnit`,
  `AlgebraicGeometry.affineLineOrigin_mem_singularLocus_eulerFoliation`, and
  `AlgebraicGeometry.affineLineUnit_notMem_singularLocus_eulerFoliation`: global-derivation
  foliations, triviality of their canonical Picard class, affine derivation lifts, and
  singular-locus classification for the Euler foliation on `𝔸¹_K`.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u v

namespace AlgebraicGeometry

/-! ### Part 1: Commutator Lie ring structure on relative tangent derivations -/

namespace Scheme.Hom

/-- Relative tangent derivations of `𝒪_X` over `S` along a morphism of schemes `f : X ⟶ S`,
realized as `f.Derivation (SheafOfModules.unit X.ringCatSheaf)`. -/
abbrev TangentDerivation {X S : Scheme.{u}} (f : X ⟶ S) : Type u :=
  f.Derivation (SheafOfModules.unit X.ringCatSheaf)

namespace Derivation

section LieRing

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- Evaluate a relative tangent derivation `D : f.Derivation (SheafOfModules.unit X.ringCatSheaf)`
as an additive endomorphism `Γ(X, W) →+ Γ(X, W)` of structure-sheaf sections. -/
@[expose] noncomputable def unitD (D : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    {W : X.Opens} : Γ(X, W) →+ Γ(X, W) :=
  D.d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) (U := W)

/-- Definitional identity relating `unitD` to `Derivation.d` on `SheafOfModules.unit`. -/
theorem unitD_def (D : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    {W : X.Opens} (a : Γ(X, W)) :
    D.unitD a = D.d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) a := by
  rfl

/-- A relative tangent derivation vanishes on the multiplicative identity `1 : Γ(X, W)`. -/
@[simp, grind =]
theorem unitD_one (D : f.Derivation (SheafOfModules.unit X.ringCatSheaf)) (W : X.Opens) :
    D.unitD (W := W) 1 = 0 :=
  D.d_one (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) W

/-- Leibniz rule for `unitD` on products of structure-sheaf sections. -/
@[simp, grind =]
theorem unitD_mul (D : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    {W : X.Opens} (a b : Γ(X, W)) :
    D.unitD (a * b) = a * D.unitD b + b * D.unitD a :=
  D.d_mul (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) a b

/-- Restriction compatibility of `unitD` along an inclusion of opens `i : U ⟶ V`. -/
theorem unitD_map (D : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    {U V : X.Opens} (i : U ⟶ V) (a : Γ(X, V)) :
    D.unitD (X.presheaf.map i.op a) = X.presheaf.map i.op (D.unitD a) :=
  D.d_map (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) i a

/-- A relative tangent derivation along `f : X ⟶ S` annihilates base sections `f.app V s`. -/
@[simp, grind =]
theorem unitD_app (D : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    {V : S.Opens} (s : Γ(S, V)) :
    D.unitD (f.app V s) = 0 :=
  D.d_app (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) s

/-- Additive commutative group structure on `f.Derivation (SheafOfModules.unit X.ringCatSheaf)`. -/
noncomputable instance instAddCommGroupUnit :
    AddCommGroup (f.Derivation (SheafOfModules.unit X.ringCatSheaf)) :=
  instAddCommGroup (f := f) (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules))

/-- The zero relative tangent derivation evaluates to `0` on every section. -/
@[simp, grind =]
theorem zero_unitD {W : X.Opens} (a : Γ(X, W)) :
    (0 : f.Derivation (SheafOfModules.unit X.ringCatSheaf)).unitD a = 0 :=
  zero_d (f := f) (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) a

/-- Evaluation `unitD` is additive in the derivation. -/
@[simp, grind =]
theorem add_unitD (D₁ D₂ : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    {W : X.Opens} (a : Γ(X, W)) :
    (D₁ + D₂).unitD a = D₁.unitD a + D₂.unitD a :=
  add_d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) D₁ D₂ a

/-- Evaluation `unitD` commutes with negation of derivations. -/
@[simp, grind =]
theorem neg_unitD (D : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    {W : X.Opens} (a : Γ(X, W)) :
    (-D).unitD a = -D.unitD a :=
  neg_d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) D a

/-- Evaluation `unitD` commutes with subtraction of derivations. -/
@[simp, grind =]
theorem sub_unitD (D₁ D₂ : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    {W : X.Opens} (a : Γ(X, W)) :
    (D₁ - D₂).unitD a = D₁.unitD a - D₂.unitD a :=
  sub_d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) D₁ D₂ a

/-- Commutator bracket `⁅D₁, D₂⁆` on relative tangent derivations
`f.Derivation (SheafOfModules.unit X.ringCatSheaf)`, acting sectionwise by
`a ↦ D₁.d (D₂.d a) - D₂.d (D₁.d a)`. -/
noncomputable instance instBracketUnit :
    Bracket (f.Derivation (SheafOfModules.unit X.ringCatSheaf))
      (f.Derivation (SheafOfModules.unit X.ringCatSheaf)) where
  bracket D₁ D₂ :=
    { d := fun {U} ↦
        (D₁.unitD (W := U.unop)).comp (D₂.unitD (W := U.unop)) -
          (D₂.unitD (W := U.unop)).comp (D₁.unitD (W := U.unop))
      d_mul := fun {U} a b ↦ by
        let W : X.Opens := U.unop
        change D₁.unitD (W := W) (D₂.unitD (W := W) (a * b)) -
            D₂.unitD (W := W) (D₁.unitD (W := W) (a * b)) =
          a * (D₁.unitD (W := W) (D₂.unitD (W := W) b) - D₂.unitD (W := W) (D₁.unitD (W := W) b)) +
            b * (D₁.unitD (W := W) (D₂.unitD (W := W) a) - D₂.unitD (W := W) (D₁.unitD (W := W) a))
        rw [D₂.unitD_mul a b, map_add, D₁.unitD_mul a (D₂.unitD b), D₁.unitD_mul b (D₂.unitD a),
          D₁.unitD_mul a b, map_add, D₂.unitD_mul a (D₁.unitD b), D₂.unitD_mul b (D₁.unitD a)]
        ring
      d_map := fun {U V} i a ↦ by
        change D₁.unitD (D₂.unitD (X.presheaf.map i.unop.op a)) -
            D₂.unitD (D₁.unitD (X.presheaf.map i.unop.op a)) =
          X.presheaf.map i.unop.op (D₁.unitD (D₂.unitD a) - D₂.unitD (D₁.unitD a))
        rw [D₂.unitD_map i.unop a, D₁.unitD_map i.unop (D₂.unitD a),
          D₁.unitD_map i.unop a, D₂.unitD_map i.unop (D₁.unitD a), map_sub]
      d_app := fun {V} s ↦ by
        change D₁.unitD (D₂.unitD (f.app V.unop s)) - D₂.unitD (D₁.unitD (f.app V.unop s)) = 0
        rw [D₂.unitD_app s, D₁.unitD_app s, map_zero, map_zero, sub_self] }

/-- Sectionwise commutator formula for `⁅D₁, D₂⁆.unitD`. -/
@[simp, grind =]
theorem lie_unitD (D₁ D₂ : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    {W : X.Opens} (a : Γ(X, W)) :
    ⁅D₁, D₂⁆.unitD a = D₁.unitD (D₂.unitD a) - D₂.unitD (D₁.unitD a) := by
  rfl

/-- Sectionwise commutator formula for `⁅D₁, D₂⁆.d` on `SheafOfModules.unit X.ringCatSheaf`. -/
@[simp, grind =]
theorem lie_d (D₁ D₂ : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    {W : X.Opens} (a : Γ(X, W)) :
    (⁅D₁, D₂⁆.d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) a : Γ(X, W)) =
      (D₁.d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules))
        (D₂.d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) a) : Γ(X, W)) -
      (D₂.d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules))
        (D₁.d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) a) : Γ(X, W)) :=
  lie_unitD D₁ D₂ a

/-- Relative tangent derivations `f.Derivation (SheafOfModules.unit X.ringCatSheaf)` form a Lie ring
under the sectionwise commutator bracket. -/
noncomputable instance instLieRingUnit :
    LieRing (f.Derivation (SheafOfModules.unit X.ringCatSheaf)) where
  add_lie D₁ D₂ D₃ := by
    refine ext (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) fun {W} a ↦ ?_
    refine (lie_unitD (D₁ + D₂) D₃ a).trans ?_
    refine Eq.trans ?_ (add_unitD ⁅D₁, D₃⁆ ⁅D₂, D₃⁆ a).symm
    rw [add_unitD, add_unitD, map_add, lie_unitD, lie_unitD]
    abel
  lie_add D₁ D₂ D₃ := by
    refine ext (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) fun {W} a ↦ ?_
    refine (lie_unitD D₁ (D₂ + D₃) a).trans ?_
    refine Eq.trans ?_ (add_unitD ⁅D₁, D₂⁆ ⁅D₁, D₃⁆ a).symm
    rw [add_unitD, add_unitD, map_add, lie_unitD, lie_unitD]
    abel
  lie_self D := by
    refine ext (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) fun {W} a ↦ ?_
    exact (lie_unitD D D a).trans ((sub_self _).trans (zero_unitD a).symm)
  leibniz_lie D₁ D₂ D₃ := by
    refine ext (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) fun {W} a ↦ ?_
    have hlhs : ⁅D₁, ⁅D₂, D₃⁆⁆.unitD a =
        D₁.unitD (D₂.unitD (D₃.unitD a)) - D₁.unitD (D₃.unitD (D₂.unitD a)) -
          (D₂.unitD (D₃.unitD (D₁.unitD a)) - D₃.unitD (D₂.unitD (D₁.unitD a))) := by
      rw [lie_unitD, lie_unitD, lie_unitD, map_sub]
    have hrhs1 : ⁅⁅D₁, D₂⁆, D₃⁆.unitD a =
        D₁.unitD (D₂.unitD (D₃.unitD a)) - D₂.unitD (D₁.unitD (D₃.unitD a)) -
          (D₃.unitD (D₁.unitD (D₂.unitD a)) - D₃.unitD (D₂.unitD (D₁.unitD a))) := by
      rw [lie_unitD, lie_unitD, lie_unitD, map_sub]
    have hrhs2 : ⁅D₂, ⁅D₁, D₃⁆⁆.unitD a =
        D₂.unitD (D₁.unitD (D₃.unitD a)) - D₂.unitD (D₃.unitD (D₁.unitD a)) -
          (D₁.unitD (D₃.unitD (D₂.unitD a)) - D₃.unitD (D₁.unitD (D₂.unitD a))) := by
      rw [lie_unitD, lie_unitD, lie_unitD, map_sub]
    have hsum : D₁.unitD (D₂.unitD (D₃.unitD a)) - D₁.unitD (D₃.unitD (D₂.unitD a)) -
        (D₂.unitD (D₃.unitD (D₁.unitD a)) - D₃.unitD (D₂.unitD (D₁.unitD a))) =
      (D₁.unitD (D₂.unitD (D₃.unitD a)) - D₂.unitD (D₁.unitD (D₃.unitD a)) -
          (D₃.unitD (D₁.unitD (D₂.unitD a)) - D₃.unitD (D₂.unitD (D₁.unitD a)))) +
        (D₂.unitD (D₁.unitD (D₃.unitD a)) - D₂.unitD (D₃.unitD (D₁.unitD a)) -
          (D₁.unitD (D₃.unitD (D₂.unitD a)) - D₃.unitD (D₁.unitD (D₂.unitD a)))) := by
      abel
    exact hlhs.trans (hsum.trans
      ((congrArg₂ (· + ·) hrhs1.symm hrhs2.symm).trans
        (add_unitD ⁅⁅D₁, D₂⁆, D₃⁆ ⁅D₂, ⁅D₁, D₃⁆⁆ a).symm))

end LieRing

end Derivation

end Scheme.Hom

/-! ### Part 2: Open-immersion section identifications and local chart evaluation -/

namespace Scheme.Opens

variable {X : Scheme.{u}}

/-- For any open `W ≤ V` of `X`, the image under `V.ι` of the preimage `V.ι ⁻¹ᵁ W` is `W`. -/
theorem ι_image_preimage_eq {V W : X.Opens} (hW : W ≤ V) :
    V.ι ''ᵁ (V.ι ⁻¹ᵁ W) = W := by
  rw [V.ι.image_preimage_eq_opensRange_inf, V.opensRange_ι, inf_eq_right.mpr hW]

/-- Canonical ring isomorphism `Γ(X, W) ≅ Γ(V, V.ι ⁻¹ᵁ W)` for an open `W ≤ V` of `X`. -/
noncomputable def sectionIso (V : X.Opens) {W : X.Opens} (hW : W ≤ V) :
    Γ(X, W) ≅ Γ(V, V.ι ⁻¹ᵁ W) :=
  X.presheaf.mapIso (eqToIso (V.ι_image_preimage_eq hW)).op ≪≫ V.ι.appIso (V.ι ⁻¹ᵁ W)

/-- Definitional unfolding of `Scheme.Opens.sectionIso`. -/
theorem sectionIso_def (V : X.Opens) {W : X.Opens} (hW : W ≤ V) :
    V.sectionIso hW =
      X.presheaf.mapIso (eqToIso (V.ι_image_preimage_eq hW)).op ≪≫
        V.ι.appIso (V.ι ⁻¹ᵁ W) := by
  rfl

/-- The forward morphism of `V.sectionIso hW` is the open-immersion map `V.ι.app W`. -/
@[simp, grind =]
theorem sectionIso_hom (V : X.Opens) {W : X.Opens} (hW : W ≤ V) :
    (V.sectionIso hW).hom = V.ι.app W := by
  rw [sectionIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    ← cancel_mono (V.ι.appIso (V.ι ⁻¹ᵁ W)).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    V.ι.app_invApp' W (by rwa [V.opensRange_ι])]

/-- Restriction compatibility of `(V.sectionIso hW).inv` along `W' ≤ W ≤ V`. -/
theorem map_sectionIso_inv (V : X.Opens) {W' W : X.Opens} (hWW' : W' ≤ W) (hW : W ≤ V)
    (b : Γ(V, V.ι ⁻¹ᵁ W)) :
    X.presheaf.map (homOfLE hWW').op ((V.sectionIso hW).inv b) =
      (V.sectionIso (hWW'.trans hW)).inv
        (V.toScheme.presheaf.map (homOfLE (V.ι.preimage_mono hWW')).op b) := by
  apply (ConcreteCategory.bijective_of_isIso (V.sectionIso (hWW'.trans hW)).hom).1
  have hnat := ConcreteCategory.congr_hom (V.ι.naturality (homOfLE hWW').op)
    ((V.sectionIso hW).inv b)
  simp only [CommRingCat.comp_apply] at hnat
  have hlhs : (V.sectionIso (hWW'.trans hW)).hom
      (X.presheaf.map (homOfLE hWW').op ((V.sectionIso hW).inv b)) =
      V.toScheme.presheaf.map (homOfLE (V.ι.preimage_mono hWW')).op b := by
    rw [sectionIso_hom, hnat]
    have hinv : V.ι.app W ((V.sectionIso hW).inv b) = b := by
      rw [← sectionIso_hom V hW, Iso.inv_hom_id_apply]
    exact congrArg (V.toScheme.presheaf.map (homOfLE (V.ι.preimage_mono hWW')).op) hinv
  exact hlhs.trans (Iso.inv_hom_id_apply (V.sectionIso (hWW'.trans hW)) _).symm

end Scheme.Opens

namespace Scheme.Hom.Derivation

section LocalChart

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- Evaluate a local relative tangent derivation `ν` on an open subscheme `V` at sections over any
open `W ≤ V`, transported to `Γ(X, W)` via `V.sectionIso hW : Γ(X, W) ≅ Γ(V, V.ι ⁻¹ᵁ W)`. -/
noncomputable def evalOpen {V : X.Opens}
    (ν : (V.ι ≫ f).Derivation (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf))
    {W : X.Opens} (hW : W ≤ V) : Γ(X, W) →+ Γ(X, W) where
  toFun a := (V.sectionIso hW).inv (ν.unitD ((V.sectionIso hW).hom a))
  map_zero' := by simp
  map_add' a b := by simp

/-- Definitional formula for `evalOpen` via `V.sectionIso hW`. -/
theorem evalOpen_def {V : X.Opens}
    (ν : (V.ι ≫ f).Derivation (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf))
    {W : X.Opens} (hW : W ≤ V) (a : Γ(X, W)) :
    ν.evalOpen hW a = (V.sectionIso hW).inv (ν.unitD ((V.sectionIso hW).hom a)) := by
  rfl

/-- Local chart evaluation `evalOpen` annihilates `1 : Γ(X, W)`. -/
@[simp, grind =]
theorem evalOpen_one {V : X.Opens}
    (ν : (V.ι ≫ f).Derivation (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf))
    {W : X.Opens} (hW : W ≤ V) :
    ν.evalOpen hW 1 = 0 := by
  rw [evalOpen_def, map_one, ν.unitD_one, map_zero]

/-- Leibniz rule for local chart evaluation `evalOpen`. -/
@[simp, grind =]
theorem evalOpen_mul {V : X.Opens}
    (ν : (V.ι ≫ f).Derivation (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf))
    {W : X.Opens} (hW : W ≤ V) (a b : Γ(X, W)) :
    ν.evalOpen hW (a * b) = a * ν.evalOpen hW b + b * ν.evalOpen hW a := by
  rw [evalOpen_def, map_mul, ν.unitD_mul, map_add, map_mul, map_mul, Iso.hom_inv_id_apply,
    Iso.hom_inv_id_apply, evalOpen_def, evalOpen_def]

/-- Restriction naturality of `evalOpen` along `W' ≤ W ≤ V`. -/
theorem evalOpen_map {V : X.Opens}
    (ν : (V.ι ≫ f).Derivation (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf))
    {W' W : X.Opens} (hWW' : W' ≤ W) (hW : W ≤ V) (a : Γ(X, W)) :
    X.presheaf.map (homOfLE hWW').op (ν.evalOpen hW a) =
      ν.evalOpen (hWW'.trans hW) (X.presheaf.map (homOfLE hWW').op a) := by
  rw [evalOpen_def, V.map_sectionIso_inv hWW' hW, evalOpen_def]
  congr 1
  have hnat := ConcreteCategory.congr_hom (V.ι.naturality (homOfLE hWW').op) a
  simp only [CommRingCat.comp_apply] at hnat
  have hhom₁ : (V.sectionIso (hWW'.trans hW)).hom (X.presheaf.map (homOfLE hWW').op a) =
      V.toScheme.presheaf.map (homOfLE (V.ι.preimage_mono hWW')).op ((V.sectionIso hW).hom a) := by
    rw [Scheme.Opens.sectionIso_hom, Scheme.Opens.sectionIso_hom]
    exact hnat
  rw [hhom₁, ν.unitD_map]

/-- Local chart evaluation `evalOpen` of the zero derivation is `0`. -/
@[simp, grind =]
theorem zero_evalOpen {V : X.Opens} {W : X.Opens} (hW : W ≤ V) (a : Γ(X, W)) :
    (0 : (V.ι ≫ f).Derivation (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf)).evalOpen
      hW a = 0 := by
  rw [evalOpen_def, zero_unitD, map_zero]

/-- Local chart evaluation `evalOpen` is additive in the derivation. -/
@[simp, grind =]
theorem add_evalOpen {V : X.Opens}
    (ν₁ ν₂ : (V.ι ≫ f).Derivation (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf))
    {W : X.Opens} (hW : W ≤ V) (a : Γ(X, W)) :
    (ν₁ + ν₂).evalOpen hW a = ν₁.evalOpen hW a + ν₂.evalOpen hW a := by
  rw [evalOpen_def, add_unitD, map_add, evalOpen_def, evalOpen_def]

/-- Local chart evaluation `evalOpen` commutes with negation of derivations. -/
@[simp, grind =]
theorem neg_evalOpen {V : X.Opens}
    (ν : (V.ι ≫ f).Derivation (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf))
    {W : X.Opens} (hW : W ≤ V) (a : Γ(X, W)) :
    (-ν).evalOpen hW a = -ν.evalOpen hW a := by
  rw [evalOpen_def, neg_unitD, map_neg, evalOpen_def]

/-- Local chart evaluation `evalOpen` commutes with subtraction of derivations. -/
@[simp, grind =]
theorem sub_evalOpen {V : X.Opens}
    (ν₁ ν₂ : (V.ι ≫ f).Derivation (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf))
    {W : X.Opens} (hW : W ≤ V) (a : Γ(X, W)) :
    (ν₁ - ν₂).evalOpen hW a = ν₁.evalOpen hW a - ν₂.evalOpen hW a := by
  rw [evalOpen_def, sub_unitD, map_sub, evalOpen_def, evalOpen_def]

/-- Local chart evaluation `evalOpen` turns the Lie bracket into the sectionwise commutator. -/
@[simp, grind =]
theorem lie_evalOpen {V : X.Opens}
    (ν₁ ν₂ : (V.ι ≫ f).Derivation (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf))
    {W : X.Opens} (hW : W ≤ V) (a : Γ(X, W)) :
    ⁅ν₁, ν₂⁆.evalOpen hW a = ν₁.evalOpen hW (ν₂.evalOpen hW a) -
      ν₂.evalOpen hW (ν₁.evalOpen hW a) := by
  rw [evalOpen_def, lie_unitD, map_sub, evalOpen_def, evalOpen_def, Iso.inv_hom_id_apply,
    evalOpen_def, evalOpen_def, Iso.inv_hom_id_apply]

/-- Restrict a global relative tangent derivation `ν` along an open subscheme `V.ι : V ⟶ X`. -/
@[expose] noncomputable def restrictOpen
    (ν : f.Derivation (SheafOfModules.unit X.ringCatSheaf)) (V : X.Opens) :
    (V.ι ≫ f).Derivation (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf) where
  d {W'} :=
    ((V.ι.appIso W'.unop).hom.hom.toAddMonoidHom.comp ν.unitD).comp
      (V.ι.appIso W'.unop).inv.hom.toAddMonoidHom
  d_mul {W'} a b := by
    let U' : V.toScheme.Opens := W'.unop
    change (V.ι.appIso U').hom (ν.unitD ((V.ι.appIso U').inv (a * b))) =
      a * (V.ι.appIso U').hom (ν.unitD ((V.ι.appIso U').inv b)) +
        b * (V.ι.appIso U').hom (ν.unitD ((V.ι.appIso U').inv a))
    rw [map_mul, ν.unitD_mul, map_add, map_mul, map_mul, Iso.inv_hom_id_apply,
      Iso.inv_hom_id_apply]
  d_map {W₁ W₂} i a := by
    let U₁ : V.toScheme.Opens := W₂.unop
    let U₂ : V.toScheme.Opens := W₁.unop
    have hinv := ConcreteCategory.congr_hom (V.ι.appIso_inv_naturality i.unop.op) a
    have hhom := ConcreteCategory.congr_hom (V.ι.appIso_hom_naturality i.unop.op)
      (ν.unitD ((V.ι.appIso U₂).inv a))
    simp only [CommRingCat.comp_apply] at hinv hhom
    change (V.ι.appIso U₁).hom (ν.unitD ((V.ι.appIso U₁).inv (V.toScheme.presheaf.map i a))) =
      V.toScheme.presheaf.map i ((V.ι.appIso U₂).hom (ν.unitD ((V.ι.appIso U₂).inv a)))
    exact (congrArg (V.ι.appIso U₁).hom
      ((congrArg ν.unitD hinv).trans
        (ν.unitD_map (V.ι.opensFunctor.map i.unop) ((V.ι.appIso U₂).inv a)))).trans hhom
  d_app {U₀} s := by
    let V₀ : S.Opens := U₀.unop
    have hcomp : (V.ι ≫ f).app V₀ s = V.ι.app (f ⁻¹ᵁ V₀) (f.app V₀ s) := rfl
    have hinv := ConcreteCategory.congr_hom (V.ι.app_appIso_inv (f ⁻¹ᵁ V₀)) (f.app V₀ s)
    simp only [CommRingCat.comp_apply] at hinv
    have hle : V.ι ''ᵁ (V.ι ⁻¹ᵁ (f ⁻¹ᵁ V₀)) ≤ f ⁻¹ᵁ V₀ :=
      Set.image_preimage_subset V.ι (f ⁻¹ᵁ V₀).1
    have hd := ν.unitD_map (homOfLE (x := V.ι ''ᵁ (V.ι ⁻¹ᵁ (f ⁻¹ᵁ V₀)))
      (y := f ⁻¹ᵁ V₀) hle) (f.app V₀ s)
    rw [ν.unitD_app s, map_zero] at hd
    change (V.ι.appIso (V.ι ⁻¹ᵁ (f ⁻¹ᵁ V₀))).hom
      (ν.unitD ((V.ι.appIso (V.ι ⁻¹ᵁ (f ⁻¹ᵁ V₀))).inv ((V.ι ≫ f).app V₀ s))) = 0
    rw [hcomp]
    exact (congrArg (V.ι.appIso (V.ι ⁻¹ᵁ (f ⁻¹ᵁ V₀))).hom
      ((congrArg ν.unitD hinv).trans hd)).trans (map_zero _)

/-- Sectionwise evaluation of `ν.restrictOpen V` via `unitD` and `V.ι.appIso`. -/
@[simp, grind =]
theorem restrictOpen_unitD (ν : f.Derivation (SheafOfModules.unit X.ringCatSheaf)) (V : X.Opens)
    {W' : V.toScheme.Opens} (b : Γ(V, W')) :
    (ν.restrictOpen V).unitD b = (V.ι.appIso W').hom (ν.unitD ((V.ι.appIso W').inv b)) := by
  rfl

/-- Sectionwise evaluation of `(ν.restrictOpen V).d` via `V.ι.appIso`. -/
@[simp, grind =]
theorem restrictOpen_d (ν : f.Derivation (SheafOfModules.unit X.ringCatSheaf)) (V : X.Opens)
    {W' : V.toScheme.Opens} (b : Γ(V, W')) :
    ((ν.restrictOpen V).d
      (M := (SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf : (V : Scheme.{u}).Modules))
      b : Γ(V, W')) =
      (V.ι.appIso W').hom
        (ν.d (M := (SheafOfModules.unit X.ringCatSheaf : X.Modules))
          ((V.ι.appIso W').inv b) : Γ(X, V.ι ''ᵁ W')) :=
  restrictOpen_unitD ν V b

/-- Evaluating a restricted global derivation `ν.restrictOpen V` on `W ≤ V` recovers `ν.unitD`. -/
@[simp, grind =]
theorem evalOpen_restrictOpen (ν : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    {V W : X.Opens} (hW : W ≤ V) (a : Γ(X, W)) :
    (ν.restrictOpen V).evalOpen hW a = ν.unitD a := by
  rw [evalOpen_def, restrictOpen_unitD, Scheme.Opens.sectionIso_def, Iso.trans_hom, Iso.trans_inv,
    CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.hom_inv_id_apply, Iso.hom_inv_id_apply,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.op_hom, Iso.op_inv, eqToIso.hom, eqToIso.inv,
    ν.unitD_map (eqToHom (V.ι_image_preimage_eq hW)) a,
    ← CommRingCat.comp_apply, ← X.presheaf.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
    op_id, X.presheaf.map_id, CommRingCat.id_apply]

end LocalChart

end Scheme.Hom.Derivation

/-! ### Part 3: Rank-one scheme foliations, canonical bundle, and singular locus -/

/-- A rank-one scheme foliation on `f : X ⟶ S` relative to an indexed family of open subsets
`U : ι → X.Opens`, consisting of a multiplicative Čech `1`-cocycle `g ∈ Z¹(U, 𝒪_X^×)` and local
generating relative tangent derivations `ν_i ∈ Der_S(𝒪_{U_i}, 𝒪_{U_i})` satisfying
`ν_{i, W}(a) = g_{ij}⁻¹|_W * ν_{j, W}(a)` on every open `W ≤ U i ⊓ U j`. -/
@[ext]
structure RankOneSchemeFoliation {X S : Scheme.{u}} (f : X ⟶ S) {ι : Type v}
    (U : ι → X.Opens) where
  /-- Transition `1`-cocycle `g = (g_{ij}) ∈ Z¹(U, 𝒪_X^×)` of the canonical bundle. -/
  cocycle : UnitOneCocycle U
  /-- Local generating relative tangent derivations `ν_i` on each open subscheme `U i`. -/
  gen : ∀ i : ι,
    ((U i).ι ≫ f).Derivation (SheafOfModules.unit (U i : Scheme.{u}).ringCatSheaf)
  /-- Overlap compatibility `ν_{i, W}(a) = g_{ij}⁻¹|_W * ν_{j, W}(a)` on every open
  `W ≤ U i ⊓ U j`. -/
  overlap_eq : ∀ (i j : ι) (W : X.Opens) (hW : W ≤ U i ⊓ U j) (a : Γ(X, W)),
    (gen i).evalOpen (hW.trans inf_le_left) a =
      (Scheme.resUnits hW (cocycle.1 i j)⁻¹ : Γ(X, W)) *
        (gen j).evalOpen (hW.trans inf_le_right) a

namespace RankOneSchemeFoliation

section CanonicalBundle

variable {X S : Scheme.{u}} {f : X ⟶ S} {ι : Type u} {U : ι → X.Opens}

/-- The canonical invertible sheaf `K_ℱ = 𝓛_g` of a rank-one scheme foliation `F` on an open cover
`U : ι → X.Opens`, glued from `F.cocycle`. -/
noncomputable def canonicalSheaf (F : RankOneSchemeFoliation f U) (hU : IsOpenCover U) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
  gluedInvertibleSheaf U hU F.cocycle

/-- Definitional unfolding of `RankOneSchemeFoliation.canonicalSheaf`. -/
theorem canonicalSheaf_def (F : RankOneSchemeFoliation f U) (hU : IsOpenCover U) :
    F.canonicalSheaf hU = gluedInvertibleSheaf U hU F.cocycle := by
  rfl

/-- The canonical Picard class `[K_ℱ] ∈ LineBundleClass X` of a rank-one scheme foliation `F` on an
open cover `U : ι → X.Opens`. -/
noncomputable def canonicalClass (F : RankOneSchemeFoliation f U) (hU : IsOpenCover U) :
    TauCeti.AlgebraicGeometry.LineBundleClass X :=
  TauCeti.AlgebraicGeometry.LineBundleClass.mk (F.canonicalSheaf hU)

/-- Definitional unfolding of `RankOneSchemeFoliation.canonicalClass`. -/
theorem canonicalClass_def (F : RankOneSchemeFoliation f U) (hU : IsOpenCover U) :
    F.canonicalClass hU = TauCeti.AlgebraicGeometry.LineBundleClass.mk (F.canonicalSheaf hU) := by
  rfl

end CanonicalBundle

section SingularLocus

variable {X S : Scheme.{u}} {f : X ⟶ S} {ι : Type v} {U : ι → X.Opens}
  (F : RankOneSchemeFoliation f U)

/-- The singular locus `Sing(ℱ) ⊆ X` of a rank-one scheme foliation `F`, consisting of all points
`z : X` at which `(ν_{i, W}(a))_z` lies in the maximal ideal `𝔪_{X, z}` of `𝒪_{X, z}` for every
`i : ι`, every open `W ≤ U i` containing `z`, and every `a : Γ(X, W)`. -/
def singularLocus : Set X :=
  {z : X | ∀ (i : ι) (W : X.Opens) (hW : W ≤ U i) (hz : z ∈ W) (a : Γ(X, W)),
    X.presheaf.germ W z hz ((F.gen i).evalOpen hW a) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk z)}

/-- Definitional set description of `RankOneSchemeFoliation.singularLocus`. -/
theorem singularLocus_def :
    F.singularLocus =
      {z : X | ∀ (i : ι) (W : X.Opens) (hW : W ≤ U i) (hz : z ∈ W) (a : Γ(X, W)),
        X.presheaf.germ W z hz ((F.gen i).evalOpen hW a) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk z)} := by
  rfl

/-- Pointwise membership characterization of `RankOneSchemeFoliation.singularLocus`. -/
@[grind =]
theorem mem_singularLocus_iff {z : X} :
    z ∈ F.singularLocus ↔
      ∀ (i : ι) (W : X.Opens) (hW : W ≤ U i) (hz : z ∈ W) (a : Γ(X, W)),
        X.presheaf.germ W z hz ((F.gen i).evalOpen hW a) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  rfl

/-- Global-section overlap relation on `U i ⊓ U j`: for any global section `a : Γ(X, ⊤)` and all
`i, j : ι`, `ν_{i, U_i}(a|_{U_i})|_{U_i ⊓ U_j} = g_{ij}⁻¹ * ν_{j, U_j}(a|_{U_j})|_{U_i ⊓ U_j}`. -/
theorem map_evalOpen_global_eq (a : Γ(X, ⊤)) (i j : ι) :
    X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op
        ((F.gen i).evalOpen le_rfl (X.presheaf.map (U i).leTop.op a)) =
      (((F.cocycle.1 i j)⁻¹ : Γ(X, U i ⊓ U j)ˣ) : Γ(X, U i ⊓ U j)) *
        X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op
          ((F.gen j).evalOpen le_rfl (X.presheaf.map (U j).leTop.op a)) := by
  have hi := (F.gen i).evalOpen_map (inf_le_left : U i ⊓ U j ≤ U i) le_rfl
    (X.presheaf.map (U i).leTop.op a)
  have hj := (F.gen j).evalOpen_map (inf_le_right : U i ⊓ U j ≤ U j) le_rfl
    (X.presheaf.map (U j).leTop.op a)
  have hresi : X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op
      (X.presheaf.map (U i).leTop.op a) = X.presheaf.map (U i ⊓ U j).leTop.op a := by
    rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
    rfl
  have hresj : X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op
      (X.presheaf.map (U j).leTop.op a) = X.presheaf.map (U i ⊓ U j).leTop.op a := by
    rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
    rfl
  rw [hi, hj, hresi, hresj, F.overlap_eq i j (U i ⊓ U j) le_rfl, Scheme.resUnits_id,
    MonoidHom.id_apply]

/-- Chart independence of `singularLocus`: for any chart index `i : ι` and point `z ∈ U i`,
membership `z ∈ F.singularLocus` depends only on open neighborhoods `W ≤ U i` inside `U i`. -/
theorem mem_singularLocus_iff_of_mem {i : ι} {z : X} (hzi : z ∈ U i) :
    z ∈ F.singularLocus ↔
      ∀ (W : X.Opens) (hW : W ≤ U i) (hz : z ∈ W) (a : Γ(X, W)),
        X.presheaf.germ W z hz ((F.gen i).evalOpen hW a) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  refine ⟨fun hz W hW hzW a ↦ hz i W hW hzW a, fun hi j W hWj hzW a ↦ ?_⟩
  let W₀ : X.Opens := W ⊓ U i
  have hW₀j : W₀ ≤ W := inf_le_left
  have hW₀i : W₀ ≤ U i := inf_le_right
  have hW₀ji : W₀ ≤ U j ⊓ U i := inf_le_inf_right (U i) hWj
  have hzW₀ : z ∈ W₀ := ⟨hzW, hzi⟩
  have hres := (F.gen j).evalOpen_map hW₀j hWj a
  have hov := F.overlap_eq j i W₀ hW₀ji (X.presheaf.map (homOfLE hW₀j).op a)
  have hgerm : X.presheaf.germ W z hzW ((F.gen j).evalOpen hWj a) =
      X.presheaf.germ W₀ z hzW₀ ((Scheme.resUnits hW₀ji (F.cocycle.1 j i)⁻¹ : Γ(X, W₀)) *
        (F.gen i).evalOpen hW₀i (X.presheaf.map (homOfLE hW₀j).op a)) := by
    rw [← X.presheaf.germ_res_apply (homOfLE hW₀j) z hzW₀ ((F.gen j).evalOpen hWj a), hres]
    exact congrArg (X.presheaf.germ W₀ z hzW₀) hov
  rw [hgerm, map_mul]
  exact Ideal.mul_mem_left _ _ (hi W₀ hW₀i hzW₀ _)

/-- Affine chart criterion for `singularLocus`: if `U i` is an affine open subset of `X` and
`z ∈ U i`, then `z ∈ F.singularLocus` if and only if `(ν_{i, U_i}(a))_z ∈ 𝔪_{X, z}` for every chart
section `a : Γ(X, U i)`. -/
theorem mem_singularLocus_iff_of_isAffineOpen {i : ι} (hUi : IsAffineOpen (U i))
    {z : X} (hzi : z ∈ U i) :
    z ∈ F.singularLocus ↔
      ∀ a : Γ(X, U i),
        X.presheaf.germ (U i) z hzi ((F.gen i).evalOpen le_rfl a) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  rw [F.mem_singularLocus_iff_of_mem hzi]
  refine ⟨fun h a ↦ h (U i) le_rfl hzi a, fun hc W hW hzW a ↦ ?_⟩
  obtain ⟨r, hrW, hzr⟩ := hUi.exists_basicOpen_le ⟨z, hzW⟩ hzi
  have hrU : X.basicOpen r ≤ U i := X.basicOpen_le r
  have : IsLocalization.Away r Γ(X, X.basicOpen r) := hUi.isLocalization_basicOpen r
  let a' : Γ(X, X.basicOpen r) := X.presheaf.map (homOfLE hrW).op a
  obtain ⟨n, b, hsurj⟩ := IsLocalization.Away.surj r a'
  have hrel : a' * X.presheaf.map (homOfLE hrU).op (r ^ n) =
      X.presheaf.map (homOfLE hrU).op b := by
    rw [map_pow]
    exact hsurj
  have hder := congrArg ((F.gen i).evalOpen hrU) hrel
  rw [Scheme.Hom.Derivation.evalOpen_mul,
    ← (F.gen i).evalOpen_map hrW hW a,
    ← (F.gen i).evalOpen_map hrU le_rfl (r ^ n),
    ← (F.gen i).evalOpen_map hrU le_rfl b] at hder
  have hgerm := congrArg (X.presheaf.germ (X.basicOpen r) z hzr) hder
  simp only [map_add, map_mul, X.presheaf.germ_res_apply] at hgerm
  have hmem_b : X.presheaf.germ (U i) z hzi ((F.gen i).evalOpen le_rfl b) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk z) := hc b
  have hmem_rn : X.presheaf.germ (X.basicOpen r) z hzr a' *
      X.presheaf.germ (U i) z hzi ((F.gen i).evalOpen le_rfl (r ^ n)) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk z) :=
    Ideal.mul_mem_left _ _ (hc (r ^ n))
  rw [← hgerm] at hmem_b
  have hprod : X.presheaf.germ (U i) z hzi (r ^ n) *
      X.presheaf.germ W z hzW ((F.gen i).evalOpen hW a) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
    have hadd := Ideal.sub_mem _ hmem_b hmem_rn
    simpa only [add_sub_cancel_left] using hadd
  have hunit_r : IsUnit (X.presheaf.germ (U i) z hzi r) :=
    (X.mem_basicOpen r z hzi).mp hzr
  have hunit_rn : IsUnit (X.presheaf.germ (U i) z hzi (r ^ n)) := by
    rw [map_pow]
    exact hunit_r.pow n
  obtain ⟨u, hu⟩ := hunit_rn
  rw [← hu] at hprod
  have hmul_inv := Ideal.mul_mem_left _ (↑u⁻¹ : X.presheaf.stalk z) hprod
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using hmul_inv

end SingularLocus

/-! ### Part 4: Global derivations and the Euler foliation on `𝔸¹_K` -/

section GlobalDerivation

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- The single-member family `fun _ : PUnit.{u + 1} ↦ (⊤ : X.Opens)` covers `X`. -/
theorem isOpenCover_punit_top (X : Scheme.{u}) :
    IsOpenCover (fun _ : PUnit.{u + 1} ↦ (⊤ : X.Opens)) :=
  TopologicalSpace.IsOpenCover.mk (ciSup_const (a := (⊤ : X.Opens)))

/-- Every global relative tangent derivation `ν : f.Derivation (SheafOfModules.unit X.ringCatSheaf)`
defines a rank-one scheme foliation on the single-open cover `fun _ : PUnit.{u + 1} ↦ ⊤` with
trivial cocycle `1`. -/
noncomputable def ofGlobalDerivation
    (ν : f.Derivation (SheafOfModules.unit X.ringCatSheaf)) :
    RankOneSchemeFoliation f (fun _ : PUnit.{u + 1} ↦ (⊤ : X.Opens)) where
  cocycle := 1
  gen _ := ν.restrictOpen ⊤
  overlap_eq _ _ _ _ a := by
    simp

/-- Definitional structure fields of `RankOneSchemeFoliation.ofGlobalDerivation`. -/
theorem ofGlobalDerivation_def
    (ν : f.Derivation (SheafOfModules.unit X.ringCatSheaf)) :
    ofGlobalDerivation ν =
      { cocycle := 1
        gen := fun _ ↦ ν.restrictOpen ⊤
        overlap_eq := fun _ _ _ _ a ↦ by simp } := by
  rfl

/-- The transition cocycle of `ofGlobalDerivation ν` is the trivial cocycle `1`. -/
@[simp, grind =]
theorem ofGlobalDerivation_cocycle
    (ν : f.Derivation (SheafOfModules.unit X.ringCatSheaf)) :
    (ofGlobalDerivation ν).cocycle = 1 := by
  rfl

/-- Each chart generator of `ofGlobalDerivation ν` is the restriction `ν.restrictOpen ⊤`. -/
@[simp, grind =]
theorem ofGlobalDerivation_gen
    (ν : f.Derivation (SheafOfModules.unit X.ringCatSheaf)) (i : PUnit.{u + 1}) :
    (ofGlobalDerivation ν).gen i = ν.restrictOpen ⊤ := by
  rfl

/-- The canonical Picard class of `ofGlobalDerivation ν` is `1 ∈ LineBundleClass X`. -/
@[simp, grind =]
theorem canonicalClass_ofGlobalDerivation
    (ν : f.Derivation (SheafOfModules.unit X.ringCatSheaf))
    (hU : IsOpenCover (fun _ : PUnit.{u + 1} ↦ (⊤ : X.Opens))) :
    (ofGlobalDerivation ν).canonicalClass hU = 1 := by
  rw [canonicalClass_def, canonicalSheaf_def, ofGlobalDerivation_cocycle,
    TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff]
  exact ⟨gluedInvertibleSheafOneIso (fun _ : PUnit.{u + 1} ↦ (⊤ : X.Opens)) hU⟩

/-- A point `z : X` belongs to `(ofGlobalDerivation ν).singularLocus` if and only if
`(ν.unitD a)_z` lies in `𝔪_{X, z}` for every open neighborhood `W` of `z` and `a : Γ(X, W)`. -/
theorem mem_singularLocus_ofGlobalDerivation_iff
    (ν : f.Derivation (SheafOfModules.unit X.ringCatSheaf)) {z : X} :
    z ∈ (ofGlobalDerivation ν).singularLocus ↔
      ∀ (W : X.Opens) (hz : z ∈ W) (a : Γ(X, W)),
        X.presheaf.germ W z hz (ν.unitD a) ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  rw [(ofGlobalDerivation ν).mem_singularLocus_iff_of_mem (i := PUnit.unit) (Opens.mem_top z)]
  refine ⟨fun h W hz a ↦ ?_, fun h W _ hz a ↦ ?_⟩
  · simpa only [ofGlobalDerivation_gen, Scheme.Hom.Derivation.evalOpen_restrictOpen] using
      h W le_top hz a
  · simpa only [ofGlobalDerivation_gen, Scheme.Hom.Derivation.evalOpen_restrictOpen] using
      h W hz a

end GlobalDerivation

end RankOneSchemeFoliation

namespace Scheme.Hom.Derivation

section SpecLift

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- Canonical extension of an algebra derivation `D : _root_.Derivation R A A` to a global relative
tangent derivation on
`Spec.map (CommRingCat.ofHom (algebraMap R A)) : Spec (.of A) ⟶ Spec (.of R)`. -/
noncomputable def ofSpecDerivation (D : _root_.Derivation R A A) :
    (Spec.map (CommRingCat.ofHom (algebraMap R A))).Derivation
      (SheafOfModules.unit (Spec (.of A)).ringCatSheaf) :=
  ((Spec.algebraMap R A).differentialsHomEquiv
    (SheafOfModules.unit (Spec (.of A)).ringCatSheaf : (Spec (.of A)).Modules))
      ((Scheme.Hom.differentialsSpecAlgebraMapIso R A).hom ≫
        tilde.map (R := .of A) (ModuleCat.ofHom D.liftKaehlerDifferential) ≫
        (tildeSelf (R := .of A)).hom)

/-- Definitional unfolding of `Scheme.Hom.Derivation.ofSpecDerivation`. -/
theorem ofSpecDerivation_def (D : _root_.Derivation R A A) :
    ofSpecDerivation D =
      ((Spec.algebraMap R A).differentialsHomEquiv
        (SheafOfModules.unit (Spec (.of A)).ringCatSheaf : (Spec (.of A)).Modules))
          ((Scheme.Hom.differentialsSpecAlgebraMapIso R A).hom ≫
            tilde.map (R := .of A) (ModuleCat.ofHom D.liftKaehlerDifferential) ≫
            (tildeSelf (R := .of A)).hom) := by
  rfl

/-- On global sections of `Spec (.of A)`, `ofSpecDerivation D` acts via `D` under `ΓSpecIso`. -/
@[simp, grind =]
theorem ofSpecDerivation_unitD_top_inv (D : _root_.Derivation R A A) (a : A) :
    (ofSpecDerivation D).unitD (W := (⊤ : (Spec (.of A)).Opens))
      ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Scheme.ΓSpecIso (.of A)).inv (D a) := by
  have htop : (((Spec (.of A)).presheaf.map (⊤ : (Spec (.of A)).Opens).leTop.op).hom
      ((Scheme.ΓSpecIso (.of A)).inv.hom a)) = (Scheme.ΓSpecIso (.of A)).inv a := by
    have hid : (⊤ : (Spec (.of A)).Opens).leTop = 𝟙 _ := Subsingleton.elim _ _
    rw [hid, op_id, (Spec (.of A)).presheaf.map_id]
    rfl
  let A' : CommRingCat.{u} := .of A
  let MΩ : ModuleCat.{u} A' := ModuleCat.of A' Ω[A⁄R]
  let UMod : (Spec A').Modules := SheafOfModules.unit (Spec A').ringCatSheaf
  let φ : tilde MΩ ⟶ UMod :=
    tilde.map (R := A') (ModuleCat.ofHom D.liftKaehlerDifferential) ≫
      (tildeSelf (R := A')).hom
  have hev : (ofSpecDerivation D).unitD (W := (⊤ : (Spec A').Opens))
      ((Scheme.ΓSpecIso A').inv a) =
      ((Scheme.Hom.differentialsSpecAlgebraMapIso R A).hom ≫ φ).app ⊤
        ((Spec.algebraMap R A).universalDerivation.d ((Scheme.ΓSpecIso A').inv a)) := by
    refine (congrArg
      (fun δ : (Spec.algebraMap R A).Derivation UMod ↦ δ.d (M := UMod) (U := ⊤)
        ((Scheme.ΓSpecIso A').inv a))
      ((Spec.algebraMap R A).differentialsHomEquiv_apply (M := UMod)
        ((Scheme.Hom.differentialsSpecAlgebraMapIso R A).hom ≫ φ))).trans ?_
    exact postcomp_d (M := (Spec.algebraMap R A).differentials) (N := UMod)
      (Spec.algebraMap R A).universalDerivation
      ((Scheme.Hom.differentialsSpecAlgebraMapIso R A).hom ≫ φ)
      ((Scheme.ΓSpecIso A').inv a)
  have hcomp : ((Scheme.Hom.differentialsSpecAlgebraMapIso R A).hom ≫ φ).app ⊤
      ((Spec.algebraMap R A).universalDerivation.d ((Scheme.ΓSpecIso A').inv a)) =
      φ.val.app (op ⊤) (tilde.toOpen MΩ ⊤ (KaehlerDifferential.D R A a)) := by
    have h1 := ConcreteCategory.congr_hom
      (Scheme.Modules.Hom.comp_app (N := tilde MΩ) (K := UMod)
        (Scheme.Hom.differentialsSpecAlgebraMapIso R A).hom φ (U := ⊤))
      ((Spec.algebraMap R A).universalDerivation.d ((Scheme.ΓSpecIso A').inv a))
    rw [AddCommGrpCat.comp_apply] at h1
    refine h1.trans ?_
    rw [← htop]
    exact congrArg (φ.val.app (op ⊤))
      (Scheme.Hom.differentialsSpecAlgebraMapIso_hom_app_d R A ⊤ a)
  refine hev.trans (hcomp.trans ?_)
  have hmap := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
    (R := A') (ModuleCat.ofHom D.liftKaehlerDifferential) ⊤ (KaehlerDifferential.D R A a)
  exact hmap.trans (by
    change tilde.toOpen (ModuleCat.of A' A') ⊤
      (D.liftKaehlerDifferential (KaehlerDifferential.D R A a)) = _
    rw [_root_.Derivation.liftKaehlerDifferential_comp_D]
    rfl)

end SpecLift

end Scheme.Hom.Derivation

section EulerFoliation

/-- Prime-ideal criterion for the singular locus of a global affine foliation: for any
`D : _root_.Derivation R A A` and prime `z : Spec (.of A)`, `z` lies in the singular locus of
`ofGlobalDerivation (ofSpecDerivation D)` if and only if `D a ∈ z.asIdeal` for every `a : A`. -/
theorem mem_singularLocus_ofGlobalDerivation_ofSpecDerivation_iff
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (D : _root_.Derivation R A A) (z : Spec (.of A)) :
    z ∈ (RankOneSchemeFoliation.ofGlobalDerivation
        (Scheme.Hom.Derivation.ofSpecDerivation D)).singularLocus ↔
      ∀ a : A, D a ∈ z.asIdeal := by
  let F := RankOneSchemeFoliation.ofGlobalDerivation (Scheme.Hom.Derivation.ofSpecDerivation D)
  rw [F.mem_singularLocus_iff_of_isAffineOpen (i := PUnit.unit)
    (isAffineOpen_top (Spec (.of A))) (Opens.mem_top z)]
  have hbij : Function.Bijective (Scheme.ΓSpecIso (.of A)).inv :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv
  have hmem (x : A) :
      z ∈ (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv x) ↔ x ∉ z.asIdeal := by
    have hb := congrArg (fun U : (Spec (.of A)).Opens ↦ z ∈ U)
      (basicOpen_eq_of_affine (R := .of A) x)
    exact hb.to_iff.trans (PrimeSpectrum.mem_basicOpen x z)
  refine ⟨fun h a ↦ ?_, fun h s ↦ ?_⟩
  · have ha := h ((Scheme.ΓSpecIso (.of A)).inv a)
    rw [RankOneSchemeFoliation.ofGlobalDerivation_gen,
      Scheme.Hom.Derivation.evalOpen_restrictOpen,
      Scheme.Hom.Derivation.ofSpecDerivation_unitD_top_inv,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← (Spec (.of A)).mem_basicOpen_top _ z, hmem (D a), not_not] at ha
    exact ha
  · obtain ⟨a, rfl⟩ := hbij.2 s
    rw [RankOneSchemeFoliation.ofGlobalDerivation_gen,
      Scheme.Hom.Derivation.evalOpen_restrictOpen,
      Scheme.Hom.Derivation.ofSpecDerivation_unitD_top_inv,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← (Spec (.of A)).mem_basicOpen_top _ z, hmem (D a), not_not]
    exact h a

section Field

variable (K : Type u) [Field K]

/-- Global relative tangent derivation on `𝔸¹_K = Spec (.of (Polynomial K))` over `Spec (.of K)`
induced by the Euler derivation `T ∂_T` (`Polynomial.eulerDerivation K`). -/
noncomputable def eulerGlobalDerivation :
    (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))).Derivation
      (SheafOfModules.unit (Spec (.of (Polynomial K))).ringCatSheaf) :=
  Scheme.Hom.Derivation.ofSpecDerivation (Polynomial.eulerDerivation K)

/-- Definitional unfolding of `eulerGlobalDerivation K`. -/
theorem eulerGlobalDerivation_def :
    eulerGlobalDerivation K =
      Scheme.Hom.Derivation.ofSpecDerivation (Polynomial.eulerDerivation K) := by
  rfl

/-- The Euler rank-one scheme foliation `ℱ_Euler` generated globally by `T ∂_T` on
`𝔸¹_K = Spec (.of (Polynomial K)) ⟶ Spec (.of K)`. -/
noncomputable def eulerFoliation :
    RankOneSchemeFoliation
      (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
      (fun _ : PUnit.{u + 1} ↦ (⊤ : (Spec (.of (Polynomial K))).Opens)) :=
  RankOneSchemeFoliation.ofGlobalDerivation (eulerGlobalDerivation K)

/-- Definitional unfolding of `eulerFoliation K`. -/
theorem eulerFoliation_def :
    eulerFoliation K = RankOneSchemeFoliation.ofGlobalDerivation (eulerGlobalDerivation K) := by
  rfl

/-- The canonical Picard class of `eulerFoliation K` is `1`. -/
@[simp, grind =]
theorem canonicalClass_eulerFoliation
    (hU : IsOpenCover (fun _ : PUnit.{u + 1} ↦ (⊤ : (Spec (.of (Polynomial K))).Opens))) :
    (eulerFoliation K).canonicalClass hU = 1 :=
  RankOneSchemeFoliation.canonicalClass_ofGlobalDerivation (eulerGlobalDerivation K) hU

/-- The origin point `(Polynomial.X) ∈ Spec (.of (Polynomial K))` of `𝔸¹_K`. -/
noncomputable def affineLineOrigin : Spec (.of (Polynomial K)) :=
  ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩

/-- Definitional prime-spectrum presentation of `affineLineOrigin K`. -/
theorem affineLineOrigin_def :
    affineLineOrigin K =
      ⟨Ideal.span {Polynomial.X},
        (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩ := by
  rfl

/-- The underlying prime ideal of `affineLineOrigin K` is `Ideal.span {Polynomial.X}`. -/
@[simp, grind =]
theorem affineLineOrigin_asIdeal :
    (affineLineOrigin K).asIdeal = Ideal.span {Polynomial.X} := by
  rfl

/-- The unit point `(Polynomial.X - 1) ∈ Spec (.of (Polynomial K))` of `𝔸¹_K`. -/
noncomputable def affineLineUnit : Spec (.of (Polynomial K)) :=
  ⟨Ideal.span {Polynomial.X - 1}, by
    have hp : Prime (Polynomial.X - 1 : Polynomial K) := by
      simpa only [map_one] using Polynomial.prime_X_sub_C (1 : K)
    exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩

/-- Definitional prime-spectrum presentation of `affineLineUnit K`. -/
theorem affineLineUnit_def :
    affineLineUnit K =
      ⟨Ideal.span {Polynomial.X - 1}, by
        have hp : Prime (Polynomial.X - 1 : Polynomial K) := by
          simpa only [map_one] using Polynomial.prime_X_sub_C (1 : K)
        exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩ := by
  rfl

/-- The underlying prime ideal of `affineLineUnit K` is `Ideal.span {Polynomial.X - 1}`. -/
@[simp, grind =]
theorem affineLineUnit_asIdeal :
    (affineLineUnit K).asIdeal = Ideal.span {Polynomial.X - 1} := by
  rfl

/-- Over any field `K`, the origin prime `(Polynomial.X)` belongs to the singular locus of
`eulerFoliation K`. -/
theorem affineLineOrigin_mem_singularLocus_eulerFoliation :
    affineLineOrigin K ∈ (eulerFoliation K).singularLocus := by
  rw [eulerFoliation_def, eulerGlobalDerivation_def,
    mem_singularLocus_ofGlobalDerivation_ofSpecDerivation_iff, affineLineOrigin_asIdeal]
  intro P
  rw [Polynomial.eulerDerivation_apply]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- Over any field `K`, the unit point prime `(Polynomial.X - 1)` does not belong to the singular
locus of `eulerFoliation K`. -/
theorem affineLineUnit_notMem_singularLocus_eulerFoliation :
    affineLineUnit K ∉ (eulerFoliation K).singularLocus := by
  rw [eulerFoliation_def, eulerGlobalDerivation_def,
    mem_singularLocus_ofGlobalDerivation_ofSpecDerivation_iff, affineLineUnit_asIdeal]
  intro h
  have hX := h Polynomial.X
  rw [Polynomial.eulerDerivation_X, Ideal.mem_span_singleton] at hX
  obtain ⟨Q, hQ⟩ := hX
  have heval := congrArg (Polynomial.eval (1 : K)) hQ
  simp only [Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    sub_self, zero_mul] at heval
  exact one_ne_zero heval

end Field

/-- Non-abelian `[Nontrivial]` witness for the Lie bracket on relative tangent derivations over
`𝔸¹_ℚ`: `[∂_T, T ∂_T] ≠ 0`. -/
theorem lie_ofSpecDerivation_derivative_eulerDerivation_ne_zero :
    ⁅Scheme.Hom.Derivation.ofSpecDerivation
      (Polynomial.derivative' : _root_.Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)),
      eulerGlobalDerivation ℚ⁆ ≠ 0 := by
  intro h
  let X₀ : Scheme.{0} := Spec (.of (Polynomial ℚ))
  let f₀ := Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))
  let e := Scheme.ΓSpecIso (.of (Polynomial ℚ))
  have hT := congrArg
    (fun D : f₀.Derivation (SheafOfModules.unit X₀.ringCatSheaf) ↦
      e.hom (D.unitD (W := (⊤ : X₀.Opens)) (e.inv Polynomial.X)))
    h
  dsimp only at hT
  rw [Scheme.Hom.Derivation.lie_unitD, Scheme.Hom.Derivation.zero_unitD, eulerGlobalDerivation_def,
    Scheme.Hom.Derivation.ofSpecDerivation_unitD_top_inv (Polynomial.eulerDerivation ℚ),
    Polynomial.eulerDerivation_X,
    Scheme.Hom.Derivation.ofSpecDerivation_unitD_top_inv
      (Polynomial.derivative' : _root_.Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)),
    Polynomial.derivative'_apply, Polynomial.derivative_X,
    Scheme.Hom.Derivation.ofSpecDerivation_unitD_top_inv (Polynomial.eulerDerivation ℚ),
    Polynomial.eulerDerivation_apply, Polynomial.derivative_one, mul_zero,
    map_zero, sub_zero, map_zero, Iso.inv_hom_id_apply] at hT
  exact one_ne_zero hT

end EulerFoliation

end AlgebraicGeometry
