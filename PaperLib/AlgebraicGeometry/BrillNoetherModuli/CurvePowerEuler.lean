/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
public import TauCeti.AlgebraicGeometry.Cohomology.Spec
public import TauCeti.AlgebraicGeometry.Curves.Cohomology
public import TauCeti.AlgebraicGeometry.Curves.HighDegree
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.TensorProduct
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurveConormal
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurvePowerScheme
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurvePowerSpec
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FlagBundleTower
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FlagPushDet
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ProjBundlePush

/-!
# Euler Characteristics and Top-Degree Intersection Pairing on `C^n`

For a regular proper curve `C` over an algebraically closed field `k` of genus `g`, this module
establishes:

1. **Effective Cartier divisor cohomology transfer**: for a closed immersion `i : Z ⟶ X` with
   effective Cartier ideal `I = i.ker`, finite cohomology transfers across `I` and
   `χ(X, B) - χ(X, B ⊗ I) = χ(Z, i^* B)`.
2. **Flat base change pushforward on `X ×_k C`**: for a `k`-scheme `X`, proper separated curve `C`,
   and quasi-coherent sheaf `M` on `C` with finite-dimensional `H⁰(C, M)`, `π_* (q^* M)` is
   globally free of rank `h⁰(C, M)`, and `H^{j+1}(π⁻¹ W, q^* M) = 0` on affine `W ⊆ X` whenever
   `H^{j+1}(C, M) = 0`.
3. **Line-bundle specifications `CurveLineBundleSpec k C n` (imported from `CurvePowerSpec`)**:
   formal products of `p_i^* L_i` and `(p_i, p_j)^* 𝒪(Δ_C)^{d_{ij}}`, whose `insertPoint` and
   `diagEmbed` pullback formulas matching `resPoint` and `resDiag` are proved in `CurvePowerSpec`.
4. **Euler differences and `MvPolynomial` bridge**: by simultaneous induction on `n`, every
   `CurveLineBundleSpec` has finite cohomology on `C^n`, Euler differences of order `m > n` vanish,
   and order-`n` differences equal `topCoeff g n` of the product of `-c₁` classes; hence for `Q`
   with `HasMinDegree n Q`, `evalPolyEuler k (curvePower k C n) (toLineBundleClass ∘ specVal)
   (deltaInv Q)` equals `topCoeff g n (aeval (-toCohom ∘ specVal) (homogeneousComponent n Q))`.

## Main declarations

- `closedImmersionIsoKerSubscheme`, `tensorPushforwardKerSubschemeIso`,
  `cartierQuotCohomologyEquiv`, `hasFiniteCohomClass_cartier_iff`, `eulerCharClass_sub_mul_cartier`:
  effective Cartier cohomology transfer and Euler difference formula.
- `subsingleton_cohomologyOn_product_pullback`, `pushforwardProductPullbackIsoFree`,
  `hasFiniteCohom_product_pullback`: base-change pushforward and finite cohomology on `X ×_k C`.
- `eulerDiff`, `curvePower_euler_master`, `hasFiniteCohomClass_monomialClass_curvePower`,
  `evalPolyEuler_deltaInv_eq_topCoeff`: iterated Euler differences, simultaneous induction on `C^n`,
  monomial finite cohomology, and the `MvPolynomial` Euler-to-top-degree bridge.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerCohom
open AlgebraicGeometry.BrillNoetherModuli.KoszulComplex
open AlgebraicGeometry.BrillNoetherModuli.FlagPushPoly
open AlgebraicGeometry.BrillNoetherModuli.ProjBundlePush
open AlgebraicGeometry.BrillNoetherModuli.FlagBundleTower
open scoped TensorProduct PaperLib.AlgebraicGeometry.Curves

namespace AlgebraicGeometry.BrillNoetherModuli.CurvePowerEuler

universe u

noncomputable section

/-! ### Section 1: Effective Cartier Divisor Cohomology Transfer -/

section CartierCohomology

/-- Canonical isomorphism between a closed subscheme `Z` (embedded by `i : Z ⟶ X`) and the
scheme-theoretic subscheme `i.ker.subscheme` defined by its kernel ideal sheaf. -/
def closedImmersionIsoKerSubscheme {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    Z ≅ i.ker.subscheme :=
  have : IsIso (IsClosedImmersion.lift i.ker.subschemeι i
      (by rw [Scheme.IdealSheafData.ker_subschemeι])) :=
    IsClosedImmersion.isIso_lift i.ker.subschemeι i (Scheme.IdealSheafData.ker_subschemeι i.ker)
  asIso (IsClosedImmersion.lift i.ker.subschemeι i (by rw [Scheme.IdealSheafData.ker_subschemeι]))

/-- The forward isomorphism `closedImmersionIsoKerSubscheme i` followed by `i.ker.subschemeι`
equals `i`. -/
@[simp]
lemma closedImmersionIsoKerSubscheme_hom_comp {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] :
    (closedImmersionIsoKerSubscheme i).hom ≫ i.ker.subschemeι = i :=
  IsClosedImmersion.lift_fac i.ker.subschemeι i (by rw [Scheme.IdealSheafData.ker_subschemeι])

/-- The inverse isomorphism `(closedImmersionIsoKerSubscheme i).inv` followed by `i` equals
`i.ker.subschemeι`. -/
@[simp]
lemma closedImmersionIsoKerSubscheme_inv_comp {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] :
    (closedImmersionIsoKerSubscheme i).inv ≫ i = i.ker.subschemeι :=
  calc (closedImmersionIsoKerSubscheme i).inv ≫ i
      = (closedImmersionIsoKerSubscheme i).inv ≫
          (closedImmersionIsoKerSubscheme i).hom ≫ i.ker.subschemeι := by
        rw [closedImmersionIsoKerSubscheme_hom_comp]
    _ = i.ker.subschemeι := Iso.inv_hom_id_assoc _ _

/-- Pushforward along `f ≫ g` is naturally isomorphic to iterated pushforward along `f` then `g`.
-/
def pushforwardCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g ≅
      Scheme.Modules.pushforward (f ≫ g) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)).rightAdjointUniq
    ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).ofNatIsoLeft
      (Scheme.Modules.pullbackComp f g).symm)

/-- Pushforward along the identity morphism is naturally isomorphic to the identity functor. -/
def pushforwardIdIso (X : Scheme.{u}) :
    Scheme.Modules.pushforward (𝟙 X) ≅ 𝟭 X.Modules :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).ofNatIsoLeft
    (Scheme.Modules.pullbackId X)).rightAdjointUniq Adjunction.id

/-- Pushforward along equal scheme morphisms gives naturally isomorphic functors. -/
def pushforwardCongrIso {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    Scheme.Modules.pushforward f ≅ Scheme.Modules.pushforward g :=
  eqToIso (by subst h; rfl)

/-- For a closed immersion `i : Z ⟶ X` and a finite locally free sheaf `B` on `X`, the tensor
product `B ⊗ (i.ker.subschemeι)_* 𝒪` is canonically isomorphic to `i_* (i^* B)`. -/
def tensorPushforwardKerSubschemeIso {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (B : FiniteLocallyFreeSheaf X) :
    B.obj ⊗ (Scheme.Modules.pushforward i.ker.subschemeι).obj (𝟙_ i.ker.subscheme.Modules) ≅
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj B.obj) :=
  let eZ : Z ≅ i.ker.subscheme := closedImmersionIsoKerSubscheme i
  let e1 : B.obj ⊗ (Scheme.Modules.pushforward i.ker.subschemeι).obj
        (𝟙_ i.ker.subscheme.Modules) ≅
      (Scheme.Modules.pushforward i.ker.subschemeι).obj
        ((Scheme.Modules.pullback i.ker.subschemeι).obj B.obj) :=
    FiniteLocallyFreeSheaf.tensorPushforwardUnitIso i.ker.subschemeι B ≪≫
      (Scheme.Modules.pushforward i.ker.subschemeι).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i.ker.subschemeι B))
  let e2 : (Scheme.Modules.pullback i.ker.subschemeι).obj B.obj ≅
      (Scheme.Modules.pushforward eZ.hom).obj ((Scheme.Modules.pullback i).obj B.obj) :=
    ((Scheme.Modules.pullbackCongr
        (closedImmersionIsoKerSubscheme_inv_comp i)).app B.obj).symm ≪≫
      ((Scheme.Modules.pullbackComp eZ.inv i).app B.obj).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback eZ.inv).app
        ((Scheme.Modules.pullback i).obj B.obj)).symm ≪≫
      ((pushforwardIsoRestrictFunctor eZ).app
        ((Scheme.Modules.pullback i).obj B.obj)).symm
  e1 ≪≫ (Scheme.Modules.pushforward i.ker.subschemeι).mapIso e2 ≪≫
    (pushforwardCompIso eZ.hom i.ker.subschemeι).app ((Scheme.Modules.pullback i).obj B.obj) ≪≫
    (pushforwardCongrIso (closedImmersionIsoKerSubscheme_hom_comp i)).app
      ((Scheme.Modules.pullback i).obj B.obj)

/-- For a closed immersion `i : Z ⟶ X` over `k` and a finite locally free sheaf `B` on `X`, the
cohomology of `B ⊗ (i.ker.subschemeι)_* 𝒪` is `k`-linearly equivalent to `Hᵐ(Z, i^* B)`. -/
def cartierQuotCohomologyEquiv (k : Type u) [Field k] {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    (i : Z ⟶ X) [IsClosedImmersion i]
    [i.IsOver (Spec (.of k))] (B : FiniteLocallyFreeSheaf X) (m : ℕ) :
    Cohomology (B.obj ⊗ (Scheme.Modules.pushforward i.ker.subschemeι).obj
        (𝟙_ i.ker.subscheme.Modules)) m ≃ₗ[k]
      Cohomology ((Scheme.Modules.pullback i).obj B.obj) m :=
  (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (tensorPushforwardKerSubschemeIso i B) m).trans
    (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i k ((Scheme.Modules.pullback i).obj B.obj) m)

/-- Transfer of `HasFiniteCohomClass` across multiplying by an effective Cartier ideal sheaf. -/
theorem hasFiniteCohomClass_cartier_iff (k : Type u) [Field k] {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    (i : Z ⟶ X) [IsClosedImmersion i]
    [i.IsOver (Spec (.of k))] (hI : i.ker.IsEffectiveCartier) (b : LineBundleClass X)
    (hZ : HasFiniteCohomClass k Z (LineBundleClass.pullback i b)) :
    HasFiniteCohomClass k X b ↔
      HasFiniteCohomClass k X (b * LineBundleClass.mk hI.toInvertibleSheaf) := by
  obtain ⟨B, rfl⟩ := LineBundleClass.mk_surjective b
  let Bflf := (InvertibleSheaf.toFiniteLocallyFree X).obj B
  have _ : B.obj.IsLocallyFree := Bflf.property.1
  have _ : B.obj.IsFiniteType := inferInstanceAs Bflf.obj.IsFiniteType
  let S := (ShortComplex.mk _ _ i.ker.sheafι_toPushforwardSubscheme).map (tensorLeft B.obj)
  have hS : S.ShortExact := i.ker.shortExact_tensor_toPushforwardSubscheme B.obj
  have hX1 : HasFiniteCohom k X S.X₁ ↔
      HasFiniteCohomClass k X (LineBundleClass.mk B * LineBundleClass.mk hI.toInvertibleSheaf) := by
    rw [← LineBundleClass.mk_tensorProduct, hasFiniteCohomClass_mk]
    exact hasFiniteCohom_congr k
      ((Iso.refl B.obj ⊗ᵢ eqToIso hI.toInvertibleSheaf_obj.symm) ≪≫
        (InvertibleSheaf.tensorProductObjIso B hI.toInvertibleSheaf).symm)
  have hX2 : HasFiniteCohom k X S.X₂ ↔ HasFiniteCohomClass k X (LineBundleClass.mk B) := by
    rw [hasFiniteCohomClass_mk]
    exact hasFiniteCohom_congr k (ρ_ B.obj)
  have hX3eq : S.X₃ =
      Bflf.obj ⊗ (Scheme.Modules.pushforward i.ker.subschemeι).obj
        (𝟙_ i.ker.subscheme.Modules) := rfl
  have hX3 : HasFiniteCohom k X S.X₃ := by
    rw [hX3eq, hasFiniteCohom_iff_of_linearEquiv k (cartierQuotCohomologyEquiv k i Bflf)]
    rw [LineBundleClass.pullback_mk, hasFiniteCohomClass_mk] at hZ
    exact (hasFiniteCohom_congr k (eqToIso (InvertibleSheaf.pullback_obj_obj i B))).mpr hZ
  rw [← hX2, ← hX1]
  exact ⟨fun h ↦ hasFiniteCohom_of_shortExact_left k hS h hX3,
    fun h ↦ hasFiniteCohom_of_shortExact_mid k hS h hX3⟩

/-- Euler characteristic difference formula for an effective Cartier divisor `i : Z ⟶ X`:
`χ(X, b) - χ(X, b · [I_Z]) = χ(Z, i^* b)`. -/
theorem eulerCharClass_sub_mul_cartier (k : Type u) [Field k] {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    (i : Z ⟶ X) [IsClosedImmersion i]
    [i.IsOver (Spec (.of k))] (hI : i.ker.IsEffectiveCartier) (b : LineBundleClass X)
    (hX : HasFiniteCohomClass k X b)
    (hZ : HasFiniteCohomClass k Z (LineBundleClass.pullback i b)) :
    eulerCharClass k X b - eulerCharClass k X (b * LineBundleClass.mk hI.toInvertibleSheaf) =
      eulerCharClass k Z (LineBundleClass.pullback i b) := by
  obtain ⟨B, rfl⟩ := LineBundleClass.mk_surjective b
  let Bflf := (InvertibleSheaf.toFiniteLocallyFree X).obj B
  have _ : B.obj.IsLocallyFree := Bflf.property.1
  have _ : B.obj.IsFiniteType := inferInstanceAs Bflf.obj.IsFiniteType
  let S := (ShortComplex.mk _ _ i.ker.sheafι_toPushforwardSubscheme).map (tensorLeft B.obj)
  have hS : S.ShortExact := i.ker.shortExact_tensor_toPushforwardSubscheme B.obj
  have hX2 : HasFiniteCohom k X S.X₂ :=
    (hasFiniteCohom_congr k (ρ_ B.obj)).mpr ((hasFiniteCohomClass_mk k B).mp hX)
  have hX3eq : S.X₃ =
      Bflf.obj ⊗ (Scheme.Modules.pushforward i.ker.subschemeι).obj
        (𝟙_ i.ker.subscheme.Modules) := rfl
  have hX3 : HasFiniteCohom k X S.X₃ := by
    rw [hX3eq, hasFiniteCohom_iff_of_linearEquiv k (cartierQuotCohomologyEquiv k i Bflf)]
    rw [LineBundleClass.pullback_mk, hasFiniteCohomClass_mk] at hZ
    exact (hasFiniteCohom_congr k (eqToIso (InvertibleSheaf.pullback_obj_obj i B))).mpr hZ
  have hX1 : HasFiniteCohom k X S.X₁ := hasFiniteCohom_of_shortExact_left k hS hX2 hX3
  have hadd := eulerChar_eq_add k hS hX1 hX2 hX3
  have he1 : eulerChar k X S.X₁ =
      eulerCharClass k X (LineBundleClass.mk B * LineBundleClass.mk hI.toInvertibleSheaf) := by
    rw [← LineBundleClass.mk_tensorProduct, eulerCharClass_mk]
    exact eulerChar_congr k
      ((Iso.refl B.obj ⊗ᵢ eqToIso hI.toInvertibleSheaf_obj.symm) ≪≫
        (InvertibleSheaf.tensorProductObjIso B hI.toInvertibleSheaf).symm)
  have he2 : eulerChar k X S.X₂ = eulerCharClass k X (LineBundleClass.mk B) := by
    rw [eulerCharClass_mk]
    exact eulerChar_congr k (ρ_ B.obj)
  have he3 : eulerChar k X S.X₃ =
      eulerCharClass k Z (LineBundleClass.pullback i (LineBundleClass.mk B)) := by
    rw [hX3eq, eulerChar_eq_of_linearEquiv k (cartierQuotCohomologyEquiv k i Bflf),
      LineBundleClass.pullback_mk, eulerCharClass_mk]
    exact eulerChar_congr k (eqToIso (InvertibleSheaf.pullback_obj_obj i B))
  rw [he1, he2, he3] at hadd
  omega

end CartierCohomology

/-! ### Section 2: Flat Base Change Pushforward on `X ×_k C` -/

section ProductBaseChange

variable {k : Type u} [Field k] {X C : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over C (Spec (.of k))]

private lemma isPullback_product_preimage_affine (W : X.Opens) (hW : IsAffineOpen W) :
    let π := pullback.fst (X ↘ Spec (.of k)) (C ↘ Spec (.of k))
    let q := pullback.snd (X ↘ Spec (.of k)) (C ↘ Spec (.of k))
    let V := π ⁻¹ᵁ W
    let φ : CommRingCat.of k ⟶ CommRingCat.of Γ(X, W) :=
      Spec.preimage (hW.fromSpec ≫ (X ↘ Spec (.of k)))
    let _ : Algebra k Γ(X, W) := φ.hom.toAlgebra
    IsPullback (V.ι ≫ q) (π ∣_ W ≫ hW.isoSpec.hom) (C ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, W)))) := by
  intro π q V φ _
  have h1 : IsPullback (π ∣_ W) (V.ι ≫ q) (W.ι ≫ (X ↘ Spec (.of k)))
      (C ↘ Spec (.of k)) :=
    (isPullback_morphismRestrict π W).paste_vert
      (IsPullback.of_hasPullback (X ↘ Spec (.of k)) (C ↘ Spec (.of k)))
  have hSpec : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, W))) =
      hW.isoSpec.inv ≫ (W.ι ≫ (X ↘ Spec (.of k))) := by
    change Spec.map φ = _
    rw [Spec.map_preimage, ← Category.assoc, hW.isoSpec_inv_ι]
  refine h1.flip.of_iso (Iso.refl _) (Iso.refl _) hW.isoSpec (Iso.refl _)
    (by simp) (by simp) (by simp) ?_
  simp only [Iso.refl_hom, Category.comp_id, hSpec, Iso.hom_inv_id_assoc]

/-- On `Y = X ×_k C`, if `H^j(C, M) = 0` for a quasi-coherent sheaf `M` on a compact separated
`k`-scheme `C`, then `H^j(π⁻¹ W, q^* M) = 0` for every affine open `W ⊆ X`. -/
theorem subsingleton_cohomologyOn_product_pullback
    [CompactSpace C] [IsAffineHom (pullback.diagonal (terminal.from C))]
    (M : C.Modules) [M.IsQuasicoherent] (j : ℕ) [Subsingleton (Cohomology M j)]
    (W : X.Opens) (hW : IsAffineOpen W) :
    let π := pullback.fst (X ↘ Spec (.of k)) (C ↘ Spec (.of k))
    let q := pullback.snd (X ↘ Spec (.of k)) (C ↘ Spec (.of k))
    Subsingleton (cohomologyOn ((Scheme.Modules.pullback q).obj M) j (π ⁻¹ᵁ W)) := by
  intro π q
  let V := π ⁻¹ᵁ W
  let φ : CommRingCat.of k ⟶ CommRingCat.of Γ(X, W) :=
    Spec.preimage (hW.fromSpec ≫ (X ↘ Spec (.of k)))
  let _ : Algebra k Γ(X, W) := φ.hom.toAlgebra
  let _ : V.toScheme.Over (Spec (.of Γ(X, W))) := ⟨π ∣_ W ≫ hW.isoSpec.hom⟩
  have hpb : IsPullback (V.ι ≫ q) (V.toScheme ↘ Spec (.of Γ(X, W))) (C ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, W)))) :=
    isPullback_product_preimage_affine W hW
  have _ : Module.Flat k Γ(X, W) := Module.Flat.of_free
  have _ : QuasiSeparatedSpace C := by
    rw [quasiSeparatedSpace_iff_quasiSeparated, quasiSeparated_iff]; infer_instance
  let eBC := cohomologyBaseChangeLinearEquiv hpb M j
  have hsub1 : Subsingleton (Cohomology ((Scheme.Modules.pullback (V.ι ≫ q)).obj M) j) :=
    eBC.toEquiv.subsingleton_congr.mp inferInstance
  let eMod : ((Scheme.Modules.pullback q).obj M).restrict V.ι ≅
      (Scheme.Modules.pullback (V.ι ≫ q)).obj M :=
    (Scheme.Modules.restrictFunctorIsoPullback V.ι).app ((Scheme.Modules.pullback q).obj M) ≪≫
      (Scheme.Modules.pullbackComp V.ι q).app M
  have hsub2 : Subsingleton (Cohomology (((Scheme.Modules.pullback q).obj M).restrict V.ι) j) :=
    ((cohomologyFunctor V.toScheme j).mapIso eMod).addCommGroupIsoToAddEquiv.toEquiv
      |>.subsingleton_congr.mpr hsub1
  have hV : V.ι.opensRange = V := Scheme.Opens.opensRange_ι V
  have hsub3 :=
    (Scheme.Modules.cohomologyOnOpensRangeIso V.ι
      ((Scheme.Modules.pullback q).obj M) j).addCommGroupIsoToAddEquiv.toEquiv
      |>.subsingleton_congr.mpr hsub2
  change Subsingleton (cohomologyOn ((Scheme.Modules.pullback q).obj M) j V)
  rw [← hV]
  exact hsub3

/-- For a quasi-coherent sheaf `M` on a compact quasi-separated `k`-scheme `C` with a finite
`k`-basis `b` of `H⁰(C, M)` and any affine open `W ⊆ X`, forming `Γ(X, W)`-linear combinations
of the pulled-back basis sections is bijective onto `Γ(q^* M, π⁻¹ W)`. -/
lemma sections_product_pullback_bijective_of_basis
    [CompactSpace C] [QuasiSeparatedSpace C] (M : C.Modules) [M.IsQuasicoherent]
    {I : Type*} [Fintype I] (b : Module.Basis I k (Cohomology M 0))
    (W : X.Opens) (hW : IsAffineOpen W) :
    let π := pullback.fst (X ↘ Spec (.of k)) (C ↘ Spec (.of k))
    let q := pullback.snd (X ↘ Spec (.of k)) (C ↘ Spec (.of k))
    let N := (Scheme.Modules.pullback q).obj M
    let t : I → Γ(N, ⊤) := fun i ↦ q.pullbackSections M ⊤ (cohomologyZeroEquiv M (b i))
    Function.Bijective (fun f : I → Γ(X, W) ↦
      ∑ i : I,
        π.app W (f i) • N.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ W ≤ ⊤)).op (t i)) := by
  intro π q N t
  let V := π ⁻¹ᵁ W
  let φ : CommRingCat.of k ⟶ CommRingCat.of Γ(X, W) :=
    Spec.preimage (hW.fromSpec ≫ (X ↘ Spec (.of k)))
  let _ : Algebra k Γ(X, W) := φ.hom.toAlgebra
  let _ : V.toScheme.Over (Spec (.of Γ(X, W))) := ⟨π ∣_ W ≫ hW.isoSpec.hom⟩
  have hpb : IsPullback (V.ι ≫ q) (V.toScheme ↘ Spec (.of Γ(X, W))) (C ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, W)))) :=
    isPullback_product_preimage_affine W hW
  have _ : Module.Flat k Γ(X, W) := Module.Flat.of_free
  have hbijBC : Function.Bijective (cohomologyBaseChange hpb M 0) :=
    bijective_cohomologyBaseChange_zero hpb M
  -- Identify `I → Γ(X, W)` with `Γ(X, W) ⊗[k] H⁰(C, M)` via `b`.
  let e1 : (I → Γ(X, W)) ≃ₗ[Γ(X, W)] Γ(X, W) ⊗[k] Cohomology M 0 :=
    (Finsupp.linearEquivFunOnFinite Γ(X, W) Γ(X, W) I).symm.trans
      (b.baseChange Γ(X, W)).repr.symm
  have he1 : ∀ f : I → Γ(X, W), e1 f = ∑ i : I, f i ⊗ₜ[k] b i := fun f ↦ by
    simp only [e1, LinearEquiv.trans_apply]
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    have hsum : Finsupp.sum ((Finsupp.linearEquivFunOnFinite Γ(X, W) Γ(X, W) I).symm f)
        (fun i r ↦ r • (b.baseChange Γ(X, W)) i) =
        ∑ i : I, f i • (b.baseChange Γ(X, W)) i := by
      rw [Finsupp.sum_fintype _ (fun i r ↦ r • (b.baseChange Γ(X, W)) i) (fun _ ↦ zero_smul _ _)]
      rfl
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  -- Compare `V.ι.pullbackSectionsLE N V ⊤` composed with our map against `cohomologyBaseChange`.
  have hbijRes : Function.Bijective (V.ι.pullbackSectionsLE N V ⊤ (by simp)) :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι N V ⊤ rfl
  let eComp := ((Scheme.Modules.pullbackComp V.ι q).inv.app M).app ⊤
  have hbijComp : Function.Bijective eComp := ConcreteCategory.bijective_of_isIso eComp
  have hbijZero : Function.Bijective
      (cohomologyZeroEquiv ((Scheme.Modules.pullback (V.ι ≫ q)).obj M)) :=
    (cohomologyZeroEquiv _).bijective
  -- Compute how `baseRingToGlobalSections Γ(X, W) V.toScheme r` acts on `Γ(V.toScheme, ⊤)`.
  have hbase : ∀ r : Γ(X, W),
      Scheme.Modules.baseRingToGlobalSections Γ(X, W) V.toScheme r =
        V.ι.appLE V ⊤ (by simp) (π.app W r) := fun r ↦ by
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    change ((π ∣_ W ≫ hW.isoSpec.hom).appTop) ((Scheme.ΓSpecIso Γ(X, W)).inv r) = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hW.isoSpec_hom_appTop,
      CommRingCat.comp_apply, Iso.inv_hom_id_apply, ← CommRingCat.comp_apply,
      ← CommRingCat.comp_apply]
    refine ConcreteCategory.congr_hom ?_ r
    rw [W.topIso_inv, _root_.AlgebraicGeometry.morphismRestrict_appTop, V.ι_appLE]
    have hnat : X.presheaf.map (eqToHom W.ι_image_top).op ≫ π.app (W.ι ''ᵁ ⊤) =
        π.app W ≫ (pullback (X ↘ Spec (.of k)) (C ↘ Spec (.of k))).presheaf.map
          ((Opens.map π.base).map (eqToHom W.ι_image_top)).op :=
      π.naturality (eqToHom W.ι_image_top).op
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) hnat).trans <|
      (Category.assoc _ _ _).trans <|
      congrArg (π.app W ≫ ·) ((Functor.map_comp _ _ _).symm.trans (by congr 1))
  have hEq : (V.ι.pullbackSectionsLE N V ⊤ (by simp)) ∘
      (fun f : I → Γ(X, W) ↦
        ∑ i : I,
          π.app W (f i) • N.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ W ≤ ⊤)).op (t i)) =
      (eComp ∘ cohomologyZeroEquiv ((Scheme.Modules.pullback (V.ι ≫ q)).obj M) ∘
        cohomologyBaseChange hpb M 0 ∘ e1) := by
    funext f
    simp only [Function.comp_apply, he1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsm := (Scheme.Modules.cohomologyZeroLinearEquiv
        ((Scheme.Modules.pullback (V.ι ≫ q)).obj M)).map_smul
      (Scheme.Modules.baseRingToGlobalSections Γ(X, W) V.toScheme (f i))
      ((V.ι ≫ q).cohomologyPullback M 0 (b i))
    simp only [Scheme.Modules.cohomologyZeroLinearEquiv_apply] at hsm
    have hpb0 := (V.ι ≫ q).cohomologyZeroEquiv_cohomologyPullback M (b i)
    have hRHS : eComp (cohomologyZeroEquiv ((Scheme.Modules.pullback (V.ι ≫ q)).obj M)
          (cohomologyBaseChange hpb M 0 (f i ⊗ₜ[k] b i))) =
        V.ι.appLE V ⊤ (by simp) (π.app W (f i)) •
          eComp ((V.ι ≫ q).pullbackSections M ⊤ (cohomologyZeroEquiv M (b i))) := by
      rw [cohomologyBaseChange_tmul, Scheme.Modules.base_smul_cohomology, hsm, hpb0, hbase (f i)]
      exact ((Scheme.Modules.pullbackComp V.ι q).inv.app M).app_smul
        (V.ι.appLE V ⊤ (by simp) (π.app W (f i))) _
    have hLHS : V.ι.pullbackSectionsLE N V ⊤ (by simp)
          (π.app W (f i) • N.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ W ≤ ⊤)).op (t i)) =
        V.ι.appLE V ⊤ (by simp) (π.app W (f i)) •
          V.ι.pullbackSectionsLE N V ⊤ (by simp)
            (N.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ W ≤ ⊤)).op (t i)) :=
      map_smulₛₗ (V.ι.pullbackSectionsLE N V ⊤ (by simp)) (π.app W (f i)) _
    refine hLHS.trans (Eq.trans (congrArg (V.ι.appLE V ⊤ (by simp) (π.app W (f i)) • ·) ?_)
      hRHS.symm)
    have h1 := Scheme.Hom.pullbackSectionsLE_comp q M ⊤ V.ι (q ⁻¹ᵁ ⊤) le_rfl (W := ⊤)
      (by simp) (cohomologyZeroEquiv M (b i))
    rw [Scheme.Hom.pullbackSectionsLE_self] at h1
    have h2 : ((V.ι ≫ q).pullbackSectionsLE M ⊤ ⊤ (by simp) (cohomologyZeroEquiv M (b i))) =
        (V.ι ≫ q).pullbackSections M ⊤ (cohomologyZeroEquiv M (b i)) :=
      Scheme.Hom.pullbackSectionsLE_self (V.ι ≫ q) M ⊤ (cohomologyZeroEquiv M (b i))
    rw [← h2, h1]
    exact Scheme.Hom.pullbackSectionsLE_map V.ι N ⊤ ⊤ (by simp)
      (homOfLE (le_top : π ⁻¹ᵁ W ≤ ⊤)) (by simp [V]) (t i)
  have hCompBij : Function.Bijective ((V.ι.pullbackSectionsLE N V ⊤ (by simp)) ∘
      (fun f : I → Γ(X, W) ↦
        ∑ i : I,
          π.app W (f i) • N.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ W ≤ ⊤)).op (t i))) := by
    rw [hEq]
    exact hbijComp.comp (hbijZero.comp (hbijBC.comp e1.bijective))
  exact (Function.Bijective.of_comp_iff' hbijRes _).mp hCompBij

/-- Splitting isomorphism `𝒪^{m + 1} ≅ 𝒪^m ⊕ 𝒪`. -/
def biproductUnitSplit [HasFiniteBiproducts X.Modules] (m : ℕ) :
    (⨁ fun _ : Fin (m + 1) ↦ 𝟙_ X.Modules) ≅
      (⨁ fun _ : Fin m ↦ 𝟙_ X.Modules) ⊞ 𝟙_ X.Modules where
  hom := Limits.biprod.lift
    (Limits.biproduct.lift fun i : Fin m ↦
      Limits.biproduct.π (fun _ : Fin (m + 1) ↦ 𝟙_ X.Modules) i.castSucc)
    (Limits.biproduct.π (fun _ : Fin (m + 1) ↦ 𝟙_ X.Modules) (Fin.last m))
  inv := Limits.biprod.desc
    (Limits.biproduct.desc fun i : Fin m ↦
      Limits.biproduct.ι (fun _ : Fin (m + 1) ↦ 𝟙_ X.Modules) i.castSucc)
    (Limits.biproduct.ι (fun _ : Fin (m + 1) ↦ 𝟙_ X.Modules) (Fin.last m))
  hom_inv_id := by
    rw [Limits.biprod.lift_desc]
    apply Limits.biproduct.hom_ext'
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Preadditive.comp_add, Category.comp_id]
      have h0 : Limits.biproduct.ι (fun _ : Fin (m + 1) ↦ 𝟙_ X.Modules) (Fin.last m) ≫
          Limits.biproduct.lift (fun i : Fin m ↦
            Limits.biproduct.π (fun _ : Fin (m + 1) ↦ 𝟙_ X.Modules) i.castSucc) = 0 := by
        apply Limits.biproduct.hom_ext
        intro i
        simp [Limits.biproduct.ι_π_ne _ (Fin.castSucc_ne_last i).symm]
      rw [← Category.assoc, h0, zero_comp, zero_add, ← Category.assoc,
        Limits.biproduct.ι_π_self, Category.id_comp]
    · rw [Preadditive.comp_add, Category.comp_id]
      have h1 : Limits.biproduct.ι (fun _ : Fin (m + 1) ↦ 𝟙_ X.Modules) i.castSucc ≫
          Limits.biproduct.lift (fun l : Fin m ↦
            Limits.biproduct.π (fun _ : Fin (m + 1) ↦ 𝟙_ X.Modules) l.castSucc) =
          Limits.biproduct.ι (fun _ : Fin m ↦ 𝟙_ X.Modules) i := by
        apply Limits.biproduct.hom_ext
        intro l
        simp only [Category.assoc, Limits.biproduct.lift_π, Limits.biproduct.ι_π]
        by_cases h : i = l
        · subst h; simp
        · have h' : i.castSucc ≠ l.castSucc := fun hc ↦ h (Fin.castSucc_injective m hc)
          simp [h, h']
      rw [← Category.assoc, h1, Limits.biproduct.ι_desc, ← Category.assoc,
        Limits.biproduct.ι_π_ne _ (Fin.castSucc_ne_last i), zero_comp, add_zero]
  inv_hom_id := by
    apply Limits.biprod.hom_ext' <;> apply Limits.biprod.hom_ext
    · apply Limits.biproduct.hom_ext'; intro i
      apply Limits.biproduct.hom_ext; intro l
      simp only [Category.assoc, Limits.biprod.inl_desc_assoc, Limits.biprod.lift_fst,
        Limits.biproduct.ι_desc_assoc, Limits.biproduct.lift_π, Limits.biprod.inl_fst,
        Category.comp_id, Limits.biproduct.ι_π]
      by_cases h : i = l
      · subst h; simp
      · have h' : i.castSucc ≠ l.castSucc := fun hc ↦ h (Fin.castSucc_injective m hc)
        simp [h, h']
    · apply Limits.biproduct.hom_ext'; intro i
      simp [Limits.biproduct.ι_π_ne _ (Fin.castSucc_ne_last i)]
    · apply Limits.biproduct.hom_ext; intro l
      simp [Limits.biproduct.ι_π_ne _ (Fin.castSucc_ne_last l).symm]
    · simp

/-- Finite biproducts of the structure sheaf are quasi-coherent. -/
lemma isQuasicoherent_biproduct_unit [HasFiniteBiproducts X.Modules] :
    ∀ m : ℕ, (⨁ fun _ : Fin m ↦ 𝟙_ X.Modules).IsQuasicoherent
  | 0 => by
    let Z0 : X.Modules := _root_.SheafOfModules.free (R := X.ringCatSheaf) PEmpty
    have hZ0 : IsZero Z0 := (IsZero.iff_id_eq_zero _).mpr <|
      Cofan.IsColimit.hom_ext (_root_.SheafOfModules.isColimitFreeCofan PEmpty) _ _ fun e ↦
        PEmpty.elim e
    have hM0 : IsZero (⨁ fun _ : Fin 0 ↦ 𝟙_ X.Modules) :=
      (IsZero.iff_id_eq_zero _).mpr (Limits.biproduct.hom_ext _ _ fun i ↦ Fin.elim0 i)
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (hZ0.iso hM0) inferInstance
  | m + 1 => by
    have _ : (⨁ fun _ : Fin m ↦ 𝟙_ X.Modules).IsQuasicoherent :=
      isQuasicoherent_biproduct_unit m
    have hQC : ((⨁ fun _ : Fin m ↦ 𝟙_ X.Modules) ⊞ 𝟙_ X.Modules).IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_biprod _ _
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (biproductUnitSplit (X := X) m).symm hQC

/-- For a quasi-coherent sheaf `M` on a proper `k`-scheme `C` with finite-dimensional `H⁰(C, M)`,
the pushforward `π_* (q^* M)` on `X ×_k C ⟶ X` is globally free of rank `h⁰(C, M)`. -/
def pushforwardProductPullbackIsoFree [HasFiniteBiproducts X.Modules]
    [IsProper (C ↘ Spec (.of k))] (M : C.Modules) [M.IsQuasicoherent]
    [Module.Finite k (Cohomology M 0)] :
    let π := pullback.fst (X ↘ Spec (.of k)) (C ↘ Spec (.of k))
    let q := pullback.snd (X ↘ Spec (.of k)) (C ↘ Spec (.of k))
    (⨁ fun _ : Fin (Module.finrank k (Cohomology M 0)) ↦ 𝟙_ X.Modules) ≅
      (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback q).obj M) := by
  intro π q
  let r := Module.finrank k (Cohomology M 0)
  let N := (Scheme.Modules.pullback q).obj M
  let P := (Scheme.Modules.pushforward π).obj N
  let b : Module.Basis (Fin r) k (Cohomology M 0) :=
    (Module.finBasis k (Cohomology M 0)).reindex (Fintype.equivFinOfCardEq (by simp [r]))
  let t : Fin r → Γ(N, ⊤) := fun i ↦ q.pullbackSections M ⊤ (cohomologyZeroEquiv M (b i))
  let tTop : Fin r → Γ(P, ⊤) := fun i ↦
    N.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ ⊤ ≤ ⊤)).op (t i)
  let φComp : Fin r → (𝟙_ X.Modules ⟶ P) := fun i ↦ P.unitHomEquivTop.symm (tTop i)
  let Φ : (⨁ fun _ : Fin r ↦ 𝟙_ X.Modules) ⟶ P := biproduct.desc φComp
  have hProperπ : IsProper π :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  have hQC_N : N.IsQuasicoherent := inferInstance
  have hQC_P : P.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward N π
  have _ : (⨁ fun _ : Fin r ↦ 𝟙_ X.Modules).IsQuasicoherent :=
    isQuasicoherent_biproduct_unit (X := X) r
  have hC : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of k))
  have hQS : QuasiSeparatedSpace C := by
    have : IsSeparated (C ↘ Spec (.of k)) := inferInstance
    have : QuasiSeparated (C ↘ Spec (.of k)) := inferInstance
    exact quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  have hIsoΦ : IsIso Φ := by
    refine Scheme.Modules.Hom.isIso_of_bijective_app Φ
      (U := fun i : X.affineCover.I₀ ↦ (X.affineCover.f i).opensRange)
      (fun i ↦ isAffineOpen_opensRange (X.affineCover.f i))
      X.affineCover.iSup_opensRange fun idx ↦ ?_
    let W := (X.affineCover.f idx).opensRange
    have hW : IsAffineOpen W := isAffineOpen_opensRange (X.affineCover.f idx)
    let eFree : (Fin r → Γ(X, W)) ≃ Γ((⨁ fun _ : Fin r ↦ 𝟙_ X.Modules), W) :=
      { toFun := fun f ↦
          ∑ i : Fin r, f i • ((biproduct.ι (fun _ : Fin r ↦ 𝟙_ X.Modules) i).app W (1 : Γ(X, W)))
        invFun := fun s i ↦ ((biproduct.π (fun _ : Fin r ↦ 𝟙_ X.Modules) i).app W s)
        left_inv := fun f ↦ by
          funext j
          change ((biproduct.π (fun _ : Fin r ↦ 𝟙_ X.Modules) j).app W)
              (∑ i : Fin r, f i •
                ((biproduct.ι (fun _ : Fin r ↦ 𝟙_ X.Modules) i).app W (1 : Γ(X, W)))) = f j
          rw [map_sum]
          rw [Finset.sum_eq_single j]
          · rw [Scheme.Modules.Hom.app_smul]
            have h := congrArg
              (fun α : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules ↦ α.app W (1 : Γ(X, W)))
              (biproduct.ι_π (fun _ : Fin r ↦ 𝟙_ X.Modules) j j)
            simp only [dite_true, eqToHom_refl] at h
            change f j • ((biproduct.ι (fun _ : Fin r ↦ 𝟙_ X.Modules) j ≫
              biproduct.π (fun _ : Fin r ↦ 𝟙_ X.Modules) j).app W (1 : Γ(X, W))) = f j
            rw [h]
            exact mul_one (f j)
          · intro i _ hij
            rw [Scheme.Modules.Hom.app_smul]
            have h := congrArg
              (fun α : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules ↦ α.app W (1 : Γ(X, W)))
              (biproduct.ι_π (fun _ : Fin r ↦ 𝟙_ X.Modules) i j)
            simp only [hij, dite_false] at h
            change f i • ((biproduct.ι (fun _ : Fin r ↦ 𝟙_ X.Modules) i ≫
              biproduct.π (fun _ : Fin r ↦ 𝟙_ X.Modules) j).app W (1 : Γ(X, W))) = 0
            rw [h]
            change f i • (0 : Γ(X, W)) = 0
            exact smul_zero (f i)
          · intro hj; exact absurd (Finset.mem_univ j) hj
        right_inv := fun s ↦ by
          have hid : ∑ i : Fin r,
              (biproduct.π (fun _ : Fin r ↦ 𝟙_ X.Modules) i ≫
                biproduct.ι (fun _ : Fin r ↦ 𝟙_ X.Modules) i) = 𝟙 _ :=
            biproduct.total (f := fun _ : Fin r ↦ 𝟙_ X.Modules)
          have hs := congrArg
            (fun α : (⨁ fun _ : Fin r ↦ 𝟙_ X.Modules) ⟶ (⨁ fun _ : Fin r ↦ 𝟙_ X.Modules) ↦
              α.app W s) hid
          have happSum : ∀ (S : Finset (Fin r))
              (g : Fin r →
                ((⨁ fun _ : Fin r ↦ 𝟙_ X.Modules) ⟶ (⨁ fun _ : Fin r ↦ 𝟙_ X.Modules))),
              (∑ i ∈ S, g i).app W s = ∑ i ∈ S, (g i).app W s := by
            intro S g
            classical
            induction S using Finset.induction_on with
            | empty => simp
            | insert i S' hi ih =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi]
              exact (show (g i + ∑ j ∈ S', g j).app W s =
                  (g i).app W s + (∑ j ∈ S', g j).app W s from rfl).trans
                (congrArg ((g i).app W s + ·) ih)
          rw [happSum] at hs
          refine Eq.trans ?_ hs
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          let c : Γ(X, W) := (biproduct.π (fun _ : Fin r ↦ 𝟙_ X.Modules) i).app W s
          change c • ((biproduct.ι (fun _ : Fin r ↦ 𝟙_ X.Modules) i).app W (1 : Γ(X, W))) =
            (biproduct.ι (fun _ : Fin r ↦ 𝟙_ X.Modules) i).app W c
          exact ((biproduct.ι (fun _ : Fin r ↦ 𝟙_ X.Modules) i).app_smul c
            (1 : Γ(X, W))).symm.trans (congrArg _ (mul_one c)) }
    have hcomp : Φ.app W ∘ eFree = fun f : Fin r → Γ(X, W) ↦
        ∑ i : Fin r,
          π.app W (f i) • N.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ W ≤ ⊤)).op (t i) := by
      funext f
      change (Φ.app W) (∑ i : Fin r, f i •
          ((biproduct.ι (fun _ : Fin r ↦ 𝟙_ X.Modules) i).app W (1 : Γ(X, W)))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Scheme.Modules.Hom.app_smul]
      change f i • ((biproduct.ι (fun _ : Fin r ↦ 𝟙_ X.Modules) i ≫ Φ).app W (1 : Γ(X, W))) = _
      rw [biproduct.ι_desc]
      have hφ : (φComp i).app W (1 : Γ(X, W)) =
          N.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ W ≤ ⊤)).op (t i) := by
        change (P.unitHomEquivTop.symm (tTop i)).val.app (op W) (1 : Γ(X, W)) = _
        rw [Scheme.Modules.unitHomEquivTop_symm_val_app, one_smul]
        change (N.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ ⊤ ≤ ⊤)).op ≫
          N.presheaf.map ((Opens.map π.base).map W.leTop).op) (t i) = _
        rw [← Functor.map_comp]
        rfl
      rw [hφ]
      exact pushforward_obj_smul π N (f i) _
    have hbij := sections_product_pullback_bijective_of_basis M b W hW
    dsimp only at hbij
    rw [← hcomp] at hbij
    exact (Function.Bijective.of_comp_iff (Φ.app W) eFree.bijective).mp hbij
  exact asIso Φ

/-- If `X` is compact and separated over `k`, `C` is proper over `k`, `M` is a quasi-coherent sheaf
on `C` with finite-dimensional `H⁰(C, M)` and vanishing `H^{j+1}(C, M)` for all `j`, and `𝒪_X`
has finite cohomology on `X`, then `q^* M` has finite cohomology on `X ×_k C`. -/
theorem hasFiniteCohom_product_pullback [CompactSpace X] [X.IsSeparated]
    [IsProper (C ↘ Spec (.of k))] (M : C.Modules) [M.IsQuasicoherent]
    [Module.Finite k (Cohomology M 0)] (hvan : ∀ j : ℕ, Subsingleton (Cohomology M (j + 1)))
    (hX : HasFiniteCohom k X (𝟙_ X.Modules)) :
    let q := pullback.snd (X ↘ Spec (.of k)) (C ↘ Spec (.of k))
    let _ : (pullback (X ↘ Spec (.of k)) (C ↘ Spec (.of k))).Over (Spec (.of k)) :=
      ⟨pullback.fst (X ↘ Spec (.of k)) (C ↘ Spec (.of k)) ≫ (X ↘ Spec (.of k))⟩
    HasFiniteCohom k (pullback (X ↘ Spec (.of k)) (C ↘ Spec (.of k)))
      ((Scheme.Modules.pullback q).obj M) := by
  intro q _
  have _ : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  let Y := pullback (X ↘ Spec (.of k)) (C ↘ Spec (.of k))
  let π : Y ⟶ X := pullback.fst (X ↘ Spec (.of k)) (C ↘ Spec (.of k))
  have _ : π.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hProperπ : IsProper π :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  have hC : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of k))
  have hCSep : C.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (C ↘ Spec (.of k)), IsSeparated.comp_iff]
    infer_instance
  have hDiagC : IsAffineHom (pullback.diagonal (terminal.from C)) := inferInstance
  have hDiagX : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.Opens := fun i ↦ (𝒰.f i).opensRange
  have hU : ∀ i, IsAffineOpen (U i) := fun i ↦ isAffineOpen_opensRange (𝒰.f i)
  have hcover : ⨆ i, U i = ⊤ := 𝒰.iSup_opensRange
  have hacyc : ∀ s : Finset 𝒰.I₀, s.Nonempty → ∀ j : ℕ,
      Subsingleton (cohomologyOn ((Scheme.Modules.pullback q).obj M) (j + 1)
        (s.inf fun i ↦ π ⁻¹ᵁ U i)) := by
    intro s hs j
    have hW : IsAffineOpen (s.inf U) := IsAffineOpen.finset_inf s hs fun i _ ↦ hU i
    have hinf : (s.inf fun i ↦ π ⁻¹ᵁ U i) = π ⁻¹ᵁ (s.inf U) := by
      refine Finset.Nonempty.cons_induction (fun a ↦ rfl) (fun a t ha ht ih ↦ ?_) hs
      rw [Finset.inf_cons, Finset.inf_cons, ih]
      rfl
    rw [hinf]
    have := hvan j
    exact subsingleton_cohomologyOn_product_pullback M (j + 1) (s.inf U) hW
  have _ :
      ((Scheme.Modules.pushforward π).obj
        ((Scheme.Modules.pullback q).obj M)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward ((Scheme.Modules.pullback q).obj M) π
  have hLeray := cohomologyPushforwardBaseLinearEquivOfAcyclic π U k hU hcover
    ((Scheme.Modules.pullback q).obj M) hacyc
  rw [← hasFiniteCohom_iff_of_linearEquiv k hLeray]
  rw [← hasFiniteCohom_congr k (pushforwardProductPullbackIsoFree (X := X) M)]
  refine Nat.recOn (motive := fun m ↦ HasFiniteCohom k X (⨁ fun _ : Fin m ↦ 𝟙_ X.Modules))
      (Module.finrank k (Cohomology M 0))
      (hasFiniteCohom_of_isZero k <| (Limits.IsZero.iff_id_eq_zero _).mpr <|
        Limits.biproduct.hom_ext _ _ fun i ↦ Fin.elim0 i)
      fun m ih ↦ (hasFiniteCohom_congr k (biproductUnitSplit (X := X) m)).mpr
        (hasFiniteCohom_biprod k ih hX)

end ProductBaseChange

/-! ### Section 4: Iterated Euler Characteristic Differences and Induction on `n` -/

section EulerDiff

private lemma pullback_prod {X Y : Scheme.{u}} (f : Y ⟶ X) {ι : Type*}
    (s : Finset ι) (a : ι → LineBundleClass X) :
    LineBundleClass.pullback f (∏ i ∈ s, a i) =
      ∏ i ∈ s, LineBundleClass.pullback f (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LineBundleClass.pullback_one]
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, LineBundleClass.pullback_mul, ih]

/-- Iterated Euler characteristic difference
`Δ(b; a₀, ..., a_{m-1}) = ∑_{S ⊆ Fin m} (-1)^|S| χ(X, b · ∏_{r ∈ S} a_r)`. -/
def eulerDiff (k : Type u) [Field k] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] :
    ∀ (m : ℕ), LineBundleClass X → (Fin m → LineBundleClass X) → ℤ
  | 0, b, _ => eulerCharClass k X b
  | m + 1, b, a =>
      eulerDiff k X m b (fun r ↦ a r.succ) -
        eulerDiff k X m (b * a 0) (fun r ↦ a r.succ)

/-- The zero-step iterated Euler difference `eulerDiff k X 0 b a` equals
`eulerCharClass k X b`. -/
@[simp]
lemma eulerDiff_zero (k : Type u) [Field k] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))]
    (b : LineBundleClass X) (a : Fin 0 → LineBundleClass X) :
    eulerDiff k X 0 b a = eulerCharClass k X b := rfl

/-- Unfolding recurrence for `eulerDiff k X (m + 1) b a` as the difference of two `m`-step Euler
differences twisted by `1` and `a 0`. -/
lemma eulerDiff_succ (k : Type u) [Field k] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))]
    (m : ℕ) (b : LineBundleClass X) (a : Fin (m + 1) → LineBundleClass X) :
    eulerDiff k X (m + 1) b a =
      eulerDiff k X m b (fun r ↦ a r.succ) - eulerDiff k X m (b * a 0) (fun r ↦ a r.succ) := rfl

/-- An iterated Euler difference with leading step `1` vanishes. -/
lemma eulerDiff_cons_one (k : Type u) [Field k] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))]
    (m : ℕ) (b : LineBundleClass X) (a' : Fin m → LineBundleClass X) :
    eulerDiff k X (m + 1) b (Fin.cons 1 a') = 0 := by
  simp [eulerDiff]

/-- Cocycle additivity of `eulerDiff` in its leading argument: the step `u * v` splits as the step
`u` at base `b` plus the step `v` at base `b * u`. -/
lemma eulerDiff_cons_mul (k : Type u) [Field k] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))]
    (m : ℕ) (b u v : LineBundleClass X) (a' : Fin m → LineBundleClass X) :
    eulerDiff k X (m + 1) b (Fin.cons (u * v) a') =
      eulerDiff k X (m + 1) b (Fin.cons u a') +
        eulerDiff k X (m + 1) (b * u) (Fin.cons v a') := by
  simp only [eulerDiff, Fin.cons_zero, Fin.cons_succ, mul_assoc]
  ring

/-- Inversion formula for `eulerDiff` in its leading argument: stepping by `u⁻¹` at base `b` equals
minus stepping by `u` at base `b * u⁻¹`. -/
lemma eulerDiff_cons_inv (k : Type u) [Field k] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))]
    (m : ℕ) (b u : LineBundleClass X) (a' : Fin m → LineBundleClass X) :
    eulerDiff k X (m + 1) b (Fin.cons u⁻¹ a') =
      -(eulerDiff k X (m + 1) (b * u⁻¹) (Fin.cons u a')) := by
  simp only [eulerDiff, Fin.cons_zero, Fin.cons_succ, mul_assoc, inv_mul_cancel, mul_one]
  ring

/-- For an effective Cartier divisor `i : Z ⟶ X` over `k`, an `(m + 1)`-step Euler difference on
`X` whose leading step is the ideal sheaf `[I_Z]` equals the `m`-step Euler difference of the
pulled-back line bundle classes on `Z`, assuming finite cohomology for all subset products on `X`
and `Z`. -/
lemma eulerDiff_cons_cartier (k : Type u) [Field k] {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    (i : Z ⟶ X) [IsClosedImmersion i]
    [i.IsOver (Spec (.of k))] (hI : i.ker.IsEffectiveCartier) :
    ∀ (m : ℕ) (b : LineBundleClass X) (a' : Fin m → LineBundleClass X),
      (∀ S : Finset (Fin m), HasFiniteCohomClass k X (b * ∏ r ∈ S, a' r)) →
      (∀ S : Finset (Fin m),
        HasFiniteCohomClass k Z (LineBundleClass.pullback i (b * ∏ r ∈ S, a' r))) →
      eulerDiff k X (m + 1) b (Fin.cons (LineBundleClass.mk hI.toInvertibleSheaf) a') =
        eulerDiff k Z m (LineBundleClass.pullback i b) (fun r ↦ LineBundleClass.pullback i (a' r))
  | 0, b, a', hX, hZ => by
    simp only [eulerDiff, Fin.cons_zero]
    have hX0 := hX ∅
    have hZ0 := hZ ∅
    simp only [Finset.prod_empty, mul_one] at hX0 hZ0
    exact eulerCharClass_sub_mul_cartier k i hI b hX0 hZ0
  | m + 1, b, a', hX, hZ => by
    have h1 := eulerDiff_cons_cartier k i hI m b (fun r ↦ a' r.succ)
      (fun S ↦ by
        have := hX (S.map ⟨Fin.succ, Fin.succ_injective m⟩)
        simpa [Finset.prod_map] using this)
      (fun S ↦ by
        have := hZ (S.map ⟨Fin.succ, Fin.succ_injective m⟩)
        simpa [Finset.prod_map] using this)
    have h2 := eulerDiff_cons_cartier k i hI m (b * a' 0) (fun r ↦ a' r.succ)
      (fun S ↦ by
        have h0 : (0 : Fin (m + 1)) ∉ S.map ⟨Fin.succ, Fin.succ_injective m⟩ := by simp
        have := hX (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective m⟩))
        rw [Finset.prod_insert h0, Finset.prod_map, ← mul_assoc] at this
        exact this)
      (fun S ↦ by
        have h0 : (0 : Fin (m + 1)) ∉ S.map ⟨Fin.succ, Fin.succ_injective m⟩ := by simp
        have := hZ (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective m⟩))
        rw [Finset.prod_insert h0, Finset.prod_map, ← mul_assoc] at this
        exact this)
    simp only [eulerDiff, Fin.cons_zero, Fin.cons_succ] at h1 h2 ⊢
    rw [LineBundleClass.pullback_mul] at h2
    rw [← h1, ← h2]
    have hcomm : b * a' 0 * LineBundleClass.mk hI.toInvertibleSheaf =
        b * LineBundleClass.mk hI.toInvertibleSheaf * a' 0 := by ac_rfl
    rw [hcomm]
    ring

private lemma hasFiniteCohom_and_eulerChar_specField (k : Type u) [Field k]
    (b : LineBundleClass (Spec (.of k))) :
    HasFiniteCohomClass k (Spec (.of k)) b ∧ eulerCharClass k (Spec (.of k)) b = 1 := by
  have hb : b = 1 := Subsingleton.elim b 1
  subst hb
  have h1 : (1 : LineBundleClass (Spec (.of k))) =
      LineBundleClass.mk (InvertibleSheaf.trivial (Spec (.of k))) := rfl
  rw [h1, hasFiniteCohomClass_mk, eulerCharClass_mk]
  let e0 := cohomologyZeroTrivialSpecLinearEquiv k (CommRingCat.of k)
  have hbelow :
      HasFiniteCohomBelow k (Spec (.of k)) 1 (InvertibleSheaf.trivial (Spec (.of k))).obj := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      exact Module.Finite.equiv e0.symm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (X := Spec (.of k))
        (InvertibleSheaf.trivial (Spec (.of k))).obj j
  refine ⟨⟨1, hbelow⟩, ?_⟩
  rw [eulerChar_eq_eulerCharBelow k hbelow, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_zero, e0.finrank_eq, Module.finrank_self]
  norm_num

private lemma subsingleton_cohomology_one_of_high_degree {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) (L : InvertibleSheaf C.toScheme)
    (h : 2 * (C.toScheme.genus k : ℤ) - 2 < L.eulerDegree k) :
    Subsingleton (Cohomology L.obj 1) := by
  have _ := smoothOfRelativeDimension_regularProperCurve C
  have _ := geometricallyConnected_regularProperCurve C
  exact
    InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
      L (by simpa only [Scheme.genus_def] using h)

/-- **Master theorem on `C^n`**: for every `n : ℕ` and every regular proper curve `C` over an
algebraically closed field `k` of genus `g`:
1. Every `CurveLineBundleSpec` has finite cohomology on `C^n`.
2. Every iterated Euler difference of length `m > n` vanishes.
3. Every iterated Euler difference of length `n` equals `topCoeff g n (∏ r, -(a r).toCohom)`. -/
theorem curvePower_euler_master {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) :
    ∀ n : ℕ,
      have := smoothOfRelativeDimension_regularProperCurve C
      (∀ s : CurveLineBundleSpec k C.toScheme n,
        HasFiniteCohomClass k (curvePower k C.toScheme n) s.toLineBundleClass) ∧
      (∀ (m : ℕ), n < m →
        ∀ (b : CurveLineBundleSpec k C.toScheme n)
          (a : Fin m → CurveLineBundleSpec k C.toScheme n),
          eulerDiff k (curvePower k C.toScheme n) m b.toLineBundleClass
            (fun r ↦ (a r).toLineBundleClass) = 0) ∧
      (∀ (b : CurveLineBundleSpec k C.toScheme n)
        (a : Fin n → CurveLineBundleSpec k C.toScheme n),
        (eulerDiff k (curvePower k C.toScheme n) n b.toLineBundleClass
          (fun r ↦ (a r).toLineBundleClass) : ℚ) =
          topCoeff (C.toScheme.genus k) n (∏ r : Fin n, -(a r).toCohom (C.toScheme.genus k)))
  | 0 => by
    have hSmooth := smoothOfRelativeDimension_regularProperCurve C
    have hOverEq : (curvePowerOver k C.toScheme 0 : (Spec (.of k)).Over (Spec (.of k))) =
        specOverSpec := by
      have hf1 : (curvePowerOver k C.toScheme 0).hom = 𝟙 (Spec (.of k)) :=
        curvePower_zero_hom k C.toScheme
      have hf2 : (specOverSpec (R := CommRingCat.of k)).hom = 𝟙 (Spec (.of k)) := by
        change Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 (Spec (.of k))
        exact Spec.map_id (CommRingCat.of k)
      cases h1 : (curvePowerOver k C.toScheme 0 : (Spec (.of k)).Over (Spec (.of k)))
      cases h2 : (specOverSpec (R := CommRingCat.of k) : (Spec (.of k)).Over (Spec (.of k)))
      rw [h1] at hf1; rw [h2] at hf2
      dsimp at hf1 hf2
      congr
      exact hf1.trans hf2.symm
    refine ⟨fun s ↦ ?_, fun m hm b a ↦ ?_, fun b a ↦ ?_⟩
    · change @HasFiniteCohomClass k _ (Spec (.of k)) (curvePowerOver k C.toScheme 0)
        s.toLineBundleClass
      rw [hOverEq]
      exact (hasFiniteCohom_and_eulerChar_specField k s.toLineBundleClass).1
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have ha0 : (a 0).toLineBundleClass = 1 :=
        @Subsingleton.elim (LineBundleClass (Spec (.of k))) inferInstance _ _
      rw [eulerDiff_succ, ha0, mul_one, sub_self]
    · rw [eulerDiff_zero]
      change ((@eulerCharClass k _ (Spec (.of k)) (curvePowerOver k C.toScheme 0)
          b.toLineBundleClass) : ℚ) = _
      rw [hOverEq, (hasFiniteCohom_and_eulerChar_specField k b.toLineBundleClass).2,
        Finset.univ_eq_empty, Finset.prod_empty, topCoeff_one_zero]
      norm_num
  | n + 1 => by
    have hSmooth := smoothOfRelativeDimension_regularProperCurve C
    have _ : Smooth (C.toScheme ↘ Spec (.of k)) :=
      SmoothOfRelativeDimension.smooth 1 (C.toScheme ↘ Spec (.of k))
    obtain ⟨ihFin, ihZero, ihTop⟩ := curvePower_euler_master C n
    let g := C.toScheme.genus k
    -- Step 1: Finite cohomology for all `CurveLineBundleSpec` on `C^{n+1}`.
    have hFinNext : ∀ s : CurveLineBundleSpec k C.toScheme (n + 1),
        HasFiniteCohomClass k (curvePower k C.toScheme (n + 1)) s.toLineBundleClass := by
      -- First produce one base bundle `q^* 𝒪_C((2g) P₀)` with finite cohomology on `C^{n+1}`.
      obtain ⟨P₀, hP₀⟩ := exists_kPoint (k := k) C.toScheme
      let L₀Class : LineBundleClass C.toScheme :=
        (pointLineBundleClass k C.toScheme P₀ hP₀) ^ (2 * g)
      obtain ⟨L₀, hL₀⟩ := LineBundleClass.mk_surjective L₀Class
      have hdegL₀ : L₀.eulerDegree k = 2 * (g : ℤ) := by
        rw [← LineBundleClass.eulerDegree_mk, hL₀]
        change LineBundleClass.eulerDegree k
            ((pointLineBundleClass k C.toScheme P₀ hP₀) ^ (2 * g)) = _
        rw [← zpow_natCast, CurveLineBundleSpec.eulerDegree_zpow_of_smooth,
          CurveLineBundleSpec.eulerDegree_pointLineBundleClass_of_smooth, mul_one,
          Nat.cast_mul, Nat.cast_ofNat]
      have hH1 : Subsingleton (Cohomology L₀.obj 1) :=
        subsingleton_cohomology_one_of_high_degree C L₀ (by rw [hdegL₀]; omega)
      have hvan : ∀ j : ℕ, Subsingleton (Cohomology L₀.obj (j + 1)) := fun j ↦ by
        cases j with
        | zero => exact hH1
        | succ j =>
          exact Scheme.Modules.subsingleton_cohomology_of_two_le_of_smooth k L₀.obj (j + 2)
            (by omega)
      have _ : L₀.obj.IsFiniteType :=
        inferInstanceAs ((InvertibleSheaf.toFiniteLocallyFree C.toScheme).obj L₀).obj.IsFiniteType
      have _ : Module.Finite k (Cohomology L₀.obj 0) :=
        Scheme.Modules.finiteDimensional_cohomology_of_smooth k L₀.obj 0
      have hFinOneN :
          HasFiniteCohom k (curvePower k C.toScheme n)
            (𝟙_ (curvePower k C.toScheme n).Modules) := by
        have h1 := ihFin (CurveLineBundleSpec.one n)
        rw [CurveLineBundleSpec.toLineBundleClass_one] at h1
        have htriv : (1 : LineBundleClass (curvePower k C.toScheme n)) =
            LineBundleClass.mk (InvertibleSheaf.trivial (curvePower k C.toScheme n)) := rfl
        rw [htriv, hasFiniteCohomClass_mk] at h1
        exact (hasFiniteCohom_congr k
          (InvertibleSheaf.trivialObjIsoUnit (curvePower k C.toScheme n))).mp h1
      let sBase : CurveLineBundleSpec k C.toScheme (n + 1) :=
        CurveLineBundleSpec.ofProj (Fin.last n) L₀Class
      have hFinBase :
          HasFiniteCohomClass k (curvePower k C.toScheme (n + 1)) sBase.toLineBundleClass := by
        rw [CurveLineBundleSpec.toLineBundleClass_ofProj, curvePowerProj_last, ← hL₀,
          LineBundleClass.pullback_mk, hasFiniteCohomClass_mk]
        exact (hasFiniteCohom_congr k
          (eqToIso (InvertibleSheaf.pullback_obj_obj (curvePowerSnd k C.toScheme n) L₀))).mpr
          (hasFiniteCohom_product_pullback L₀.obj hvan hFinOneN)
      -- Show `HasFiniteCohomClass b ↔ HasFiniteCohomClass (b * u)` by word induction on `u`.
      have hShift : ∀ u : CurveLineBundleSpec k C.toScheme (n + 1),
          ∀ b : CurveLineBundleSpec k C.toScheme (n + 1),
            HasFiniteCohomClass k (curvePower k C.toScheme (n + 1)) b.toLineBundleClass ↔
              HasFiniteCohomClass k (curvePower k C.toScheme (n + 1))
                (b.mul u).toLineBundleClass := by
        refine CurveLineBundleSpec.curveLineBundleSpec_induction C
          (fun u ↦ ∀ b : CurveLineBundleSpec k C.toScheme (n + 1),
            HasFiniteCohomClass k (curvePower k C.toScheme (n + 1)) b.toLineBundleClass ↔
              HasFiniteCohomClass k (curvePower k C.toScheme (n + 1)) (b.mul u).toLineBundleClass)
          (fun u₁ u₂ hL _ h1 b ↦ by
            rw [CurveLineBundleSpec.toLineBundleClass_mul, ← hL,
              ← CurveLineBundleSpec.toLineBundleClass_mul]
            exact h1 b)
          (fun b ↦ by simp)
          (fun u₁ u₂ h1 h2 b ↦ by
            have hassoc : (b.mul (u₁.mul u₂)).toLineBundleClass =
                ((b.mul u₁).mul u₂).toLineBundleClass := by
              simp [mul_assoc]
            rw [hassoc]
            exact (h1 b).trans (h2 (b.mul u₁)))
          (fun u hu b ↦ by
            have hinv : ((b.mul u.inv).mul u).toLineBundleClass = b.toLineBundleClass := by
              simp
            have h := hu (b.mul u.inv)
            rw [hinv] at h
            exact h.symm)
          (fun i Q hQ b ↦ by
            let ι := insertPoint k C.toScheme i Q hQ
            have _ : IsClosedImmersion ι :=
              Scheme.Hom.isClosedImmersion_of_comp_eq_id ι
                (insertPoint_comp_forgetCoord k C.toScheme i Q hQ)
            have _ : ι.IsOver (Spec (.of k)) := ⟨insertPoint_over k C.toScheme i Q hQ⟩
            have hI :=
              (isRelativeEffectiveCartier_ker_insertPoint k C.toScheme i Q hQ).isEffectiveCartier
            have hclass : (CurveLineBundleSpec.ofProj i
                (pointLineBundleClass k C.toScheme Q hQ)⁻¹).toLineBundleClass =
                LineBundleClass.mk hI.toInvertibleSheaf := by
              rw [CurveLineBundleSpec.toLineBundleClass_ofProj, LineBundleClass.pullback_inv,
                ← class_ker_insertPoint]
            rw [CurveLineBundleSpec.toLineBundleClass_mul, hclass]
            refine hasFiniteCohomClass_cartier_iff k ι hI b.toLineBundleClass ?_
            rw [CurveLineBundleSpec.pullback_insertPoint_toLineBundleClass]
            exact ihFin (b.resPointSpec i Q hQ))
          (fun {i j} hij b ↦ by
            let δ := diagEmbed k C.toScheme hij
            have _ : IsClosedImmersion δ :=
              Scheme.Hom.isClosedImmersion_of_comp_eq_id δ
                (diagEmbed_comp_forgetCoord k C.toScheme hij)
            have _ : δ.IsOver (Spec (.of k)) := ⟨diagEmbed_over k C.toScheme hij⟩
            have hI :=
              (isRelativeEffectiveCartier_ker_diagEmbed k C.toScheme hij).isEffectiveCartier
            have hclass :
                (CurveLineBundleSpec.ofDiag (C := C.toScheme) hij (-1)).toLineBundleClass =
                LineBundleClass.mk hI.toInvertibleSheaf := by
              rw [CurveLineBundleSpec.toLineBundleClass_ofDiag, zpow_neg_one,
                ← class_ker_diagEmbed]
            rw [CurveLineBundleSpec.toLineBundleClass_mul, hclass]
            refine hasFiniteCohomClass_cartier_iff k δ hI b.toLineBundleClass ?_
            rw [CurveLineBundleSpec.pullback_diagEmbed_toLineBundleClass]
            exact ihFin (b.resDiagSpec hij))
      intro s
      have heq : (sBase.mul (sBase.inv.mul s)).toLineBundleClass = s.toLineBundleClass := by
        simp
      rw [← heq]
      exact (hShift (sBase.inv.mul s) sBase).mp hFinBase
    -- Helper: finite cohomology for any subset product of specs on `C^{n+1}` and `C^n`.
    have hFinProdNext : ∀ {m : ℕ} (b : CurveLineBundleSpec k C.toScheme (n + 1))
        (a' : Fin m → CurveLineBundleSpec k C.toScheme (n + 1)) (S : Finset (Fin m)),
        HasFiniteCohomClass k (curvePower k C.toScheme (n + 1))
          (b.toLineBundleClass * ∏ r ∈ S, (a' r).toLineBundleClass) := by
      intro m b a' S
      classical
      induction S using Finset.induction_on generalizing b with
      | empty => simpa using hFinNext b
      | insert r S' hr ih =>
        rw [Finset.prod_insert hr, ← mul_assoc, ← CurveLineBundleSpec.toLineBundleClass_mul]
        exact ih (b.mul (a' r))
    -- Step 2: Vanishing for `m > n + 1`.
    have hZeroNext : ∀ (m : ℕ), n + 1 < m →
        ∀ (b : CurveLineBundleSpec k C.toScheme (n + 1))
          (a : Fin m → CurveLineBundleSpec k C.toScheme (n + 1)),
          eulerDiff k (curvePower k C.toScheme (n + 1)) m b.toLineBundleClass
            (fun r ↦ (a r).toLineBundleClass) = 0 := by
      intro m hm b a
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hm' : n < m' := by omega
      let a' : Fin m' → CurveLineBundleSpec k C.toScheme (n + 1) := fun r ↦ a r.succ
      have haEq : (fun r ↦ (a r).toLineBundleClass) =
          Fin.cons (a 0).toLineBundleClass (fun r ↦ (a' r).toLineBundleClass) := by
        funext r
        refine Fin.cases rfl (fun j ↦ rfl) r
      rw [haEq]
      revert b
      refine CurveLineBundleSpec.curveLineBundleSpec_induction C
        (fun u ↦ ∀ b : CurveLineBundleSpec k C.toScheme (n + 1),
          eulerDiff k (curvePower k C.toScheme (n + 1)) (m' + 1) b.toLineBundleClass
            (Fin.cons u.toLineBundleClass (fun r ↦ (a' r).toLineBundleClass)) = 0)
        (fun u₁ u₂ hL _ h1 b ↦ by rw [← hL]; exact h1 b)
        (fun b ↦ by rw [CurveLineBundleSpec.toLineBundleClass_one, eulerDiff_cons_one])
        (fun u₁ u₂ h1 h2 b ↦ by
          rw [CurveLineBundleSpec.toLineBundleClass_mul, eulerDiff_cons_mul, h1 b,
            ← CurveLineBundleSpec.toLineBundleClass_mul, h2 (b.mul u₁), add_zero])
        (fun u hu b ↦ by
          rw [CurveLineBundleSpec.toLineBundleClass_inv, eulerDiff_cons_inv,
            ← CurveLineBundleSpec.toLineBundleClass_inv,
            ← CurveLineBundleSpec.toLineBundleClass_mul, hu (b.mul u.inv), neg_zero])
        (fun i Q hQ b ↦ by
          let ι := insertPoint k C.toScheme i Q hQ
          have _ : IsClosedImmersion ι :=
            Scheme.Hom.isClosedImmersion_of_comp_eq_id ι
              (insertPoint_comp_forgetCoord k C.toScheme i Q hQ)
          have _ : ι.IsOver (Spec (.of k)) := ⟨insertPoint_over k C.toScheme i Q hQ⟩
          have hI :=
            (isRelativeEffectiveCartier_ker_insertPoint k C.toScheme i Q hQ).isEffectiveCartier
          have hclass : (CurveLineBundleSpec.ofProj i
              (pointLineBundleClass k C.toScheme Q hQ)⁻¹).toLineBundleClass =
              LineBundleClass.mk hI.toInvertibleSheaf := by
            rw [CurveLineBundleSpec.toLineBundleClass_ofProj, LineBundleClass.pullback_inv,
              ← class_ker_insertPoint]
          rw [hclass, eulerDiff_cons_cartier k ι hI m' b.toLineBundleClass _
            (hFinProdNext b a') (fun S ↦ by
              rw [LineBundleClass.pullback_mul, pullback_prod,
                CurveLineBundleSpec.pullback_insertPoint_toLineBundleClass]
              have hS : ∀ T : Finset (Fin m'),
                  ∀ c : CurveLineBundleSpec k C.toScheme n,
                    HasFiniteCohomClass k (curvePower k C.toScheme n)
                      (c.toLineBundleClass *
                        ∏ r ∈ T, LineBundleClass.pullback ι (a' r).toLineBundleClass) := by
                intro T
                classical
                induction T using Finset.induction_on with
                | empty => intro c; simpa using ihFin c
                | insert r T' hr ihT =>
                  intro c
                  rw [Finset.prod_insert hr, ← mul_assoc,
                    CurveLineBundleSpec.pullback_insertPoint_toLineBundleClass,
                    ← CurveLineBundleSpec.toLineBundleClass_mul]
                  exact ihT (c.mul ((a' r).resPointSpec i Q hQ))
              exact hS S (b.resPointSpec i Q hQ)),
            CurveLineBundleSpec.pullback_insertPoint_toLineBundleClass]
          have hfun : (fun r ↦ LineBundleClass.pullback ι (a' r).toLineBundleClass) =
              fun r ↦ ((a' r).resPointSpec i Q hQ).toLineBundleClass := by
            funext r; exact CurveLineBundleSpec.pullback_insertPoint_toLineBundleClass i Q hQ (a' r)
          rw [hfun]
          exact ihZero m' hm' (b.resPointSpec i Q hQ) (fun r ↦ (a' r).resPointSpec i Q hQ))
        (fun {i j} hij b ↦ by
          let δ := diagEmbed k C.toScheme hij
          have _ : IsClosedImmersion δ :=
            Scheme.Hom.isClosedImmersion_of_comp_eq_id δ
              (diagEmbed_comp_forgetCoord k C.toScheme hij)
          have _ : δ.IsOver (Spec (.of k)) := ⟨diagEmbed_over k C.toScheme hij⟩
          have hI :=
            (isRelativeEffectiveCartier_ker_diagEmbed k C.toScheme hij).isEffectiveCartier
          have hclass :
              (CurveLineBundleSpec.ofDiag (C := C.toScheme) hij (-1)).toLineBundleClass =
              LineBundleClass.mk hI.toInvertibleSheaf := by
            rw [CurveLineBundleSpec.toLineBundleClass_ofDiag, zpow_neg_one, ← class_ker_diagEmbed]
          rw [hclass, eulerDiff_cons_cartier k δ hI m' b.toLineBundleClass _
            (hFinProdNext b a') (fun S ↦ by
              rw [LineBundleClass.pullback_mul, pullback_prod,
                CurveLineBundleSpec.pullback_diagEmbed_toLineBundleClass]
              have hS : ∀ T : Finset (Fin m'),
                  ∀ c : CurveLineBundleSpec k C.toScheme n,
                    HasFiniteCohomClass k (curvePower k C.toScheme n)
                      (c.toLineBundleClass *
                        ∏ r ∈ T, LineBundleClass.pullback δ (a' r).toLineBundleClass) := by
                intro T
                classical
                induction T using Finset.induction_on with
                | empty => intro c; simpa using ihFin c
                | insert r T' hr ihT =>
                  intro c
                  rw [Finset.prod_insert hr, ← mul_assoc,
                    CurveLineBundleSpec.pullback_diagEmbed_toLineBundleClass,
                    ← CurveLineBundleSpec.toLineBundleClass_mul]
                  exact ihT (c.mul ((a' r).resDiagSpec hij))
              exact hS S (b.resDiagSpec hij)),
            CurveLineBundleSpec.pullback_diagEmbed_toLineBundleClass]
          have hfun : (fun r ↦ LineBundleClass.pullback δ (a' r).toLineBundleClass) =
              fun r ↦ ((a' r).resDiagSpec hij).toLineBundleClass := by
            funext r; exact CurveLineBundleSpec.pullback_diagEmbed_toLineBundleClass hij (a' r)
          rw [hfun]
          exact ihZero m' hm' (b.resDiagSpec hij) (fun r ↦ (a' r).resDiagSpec hij))
        (a 0)
    -- Step 3: Top-degree pairing for `m = n + 1`.
    have hTopNext : ∀ (b : CurveLineBundleSpec k C.toScheme (n + 1))
        (a : Fin (n + 1) → CurveLineBundleSpec k C.toScheme (n + 1)),
        (eulerDiff k (curvePower k C.toScheme (n + 1)) (n + 1) b.toLineBundleClass
          (fun r ↦ (a r).toLineBundleClass) : ℚ) =
          topCoeff g (n + 1) (∏ r : Fin (n + 1), -(a r).toCohom g) := by
      intro b a
      let a' : Fin n → CurveLineBundleSpec k C.toScheme (n + 1) := fun r ↦ a r.succ
      let tailProd : EvenCohom g (n + 1) := ∏ r : Fin n, -(a' r).toCohom g
      have haEq : (fun r ↦ (a r).toLineBundleClass) =
          Fin.cons (a 0).toLineBundleClass (fun r ↦ (a' r).toLineBundleClass) := by
        funext r
        refine Fin.cases rfl (fun j ↦ rfl) r
      rw [haEq, Fin.prod_univ_succ]
      change (eulerDiff k (curvePower k C.toScheme (n + 1)) (n + 1) b.toLineBundleClass
        (Fin.cons (a 0).toLineBundleClass (fun r ↦ (a' r).toLineBundleClass)) : ℚ) =
        topCoeff g (n + 1) (-(a 0).toCohom g * tailProd)
      revert b
      refine CurveLineBundleSpec.curveLineBundleSpec_induction C
        (fun u ↦ ∀ b : CurveLineBundleSpec k C.toScheme (n + 1),
          (eulerDiff k (curvePower k C.toScheme (n + 1)) (n + 1) b.toLineBundleClass
            (Fin.cons u.toLineBundleClass (fun r ↦ (a' r).toLineBundleClass)) : ℚ) =
            topCoeff g (n + 1) (-u.toCohom g * tailProd))
        (fun u₁ u₂ hL hC h1 b ↦ by rw [← hL, ← hC]; exact h1 b)
        (fun b ↦ by
          rw [CurveLineBundleSpec.toLineBundleClass_one, eulerDiff_cons_one,
            CurveLineBundleSpec.toCohom_one, neg_zero, zero_mul, map_zero, Int.cast_zero])
        (fun u₁ u₂ h1 h2 b ↦ by
          rw [CurveLineBundleSpec.toLineBundleClass_mul, eulerDiff_cons_mul, Int.cast_add,
            h1 b, ← CurveLineBundleSpec.toLineBundleClass_mul, h2 (b.mul u₁),
            CurveLineBundleSpec.toCohom_mul, neg_add, add_mul, map_add])
        (fun u hu b ↦ by
          rw [CurveLineBundleSpec.toLineBundleClass_inv, eulerDiff_cons_inv, Int.cast_neg,
            ← CurveLineBundleSpec.toLineBundleClass_inv,
            ← CurveLineBundleSpec.toLineBundleClass_mul, hu (b.mul u.inv),
            CurveLineBundleSpec.toCohom_inv, neg_neg, ← map_neg, neg_mul, neg_neg])
        (fun i Q hQ b ↦ by
          let ι := insertPoint k C.toScheme i Q hQ
          have _ : IsClosedImmersion ι :=
            Scheme.Hom.isClosedImmersion_of_comp_eq_id ι
              (insertPoint_comp_forgetCoord k C.toScheme i Q hQ)
          have _ : ι.IsOver (Spec (.of k)) := ⟨insertPoint_over k C.toScheme i Q hQ⟩
          have hI :=
            (isRelativeEffectiveCartier_ker_insertPoint k C.toScheme i Q hQ).isEffectiveCartier
          have hclass : (CurveLineBundleSpec.ofProj i
              (pointLineBundleClass k C.toScheme Q hQ)⁻¹).toLineBundleClass =
              LineBundleClass.mk hI.toInvertibleSheaf := by
            rw [CurveLineBundleSpec.toLineBundleClass_ofProj, LineBundleClass.pullback_inv,
              ← class_ker_insertPoint]
          rw [hclass, eulerDiff_cons_cartier k ι hI n b.toLineBundleClass _
            (hFinProdNext b a') (fun S ↦ by
              rw [LineBundleClass.pullback_mul, pullback_prod,
                CurveLineBundleSpec.pullback_insertPoint_toLineBundleClass]
              have hS : ∀ T : Finset (Fin n),
                  ∀ c : CurveLineBundleSpec k C.toScheme n,
                    HasFiniteCohomClass k (curvePower k C.toScheme n)
                      (c.toLineBundleClass *
                        ∏ r ∈ T, LineBundleClass.pullback ι (a' r).toLineBundleClass) := by
                intro T
                classical
                induction T using Finset.induction_on with
                | empty => intro c; simpa using ihFin c
                | insert r T' hr ihT =>
                  intro c
                  rw [Finset.prod_insert hr, ← mul_assoc,
                    CurveLineBundleSpec.pullback_insertPoint_toLineBundleClass,
                    ← CurveLineBundleSpec.toLineBundleClass_mul]
                  exact ihT (c.mul ((a' r).resPointSpec i Q hQ))
              exact hS S (b.resPointSpec i Q hQ)),
            CurveLineBundleSpec.pullback_insertPoint_toLineBundleClass]
          have hfun : (fun r ↦ LineBundleClass.pullback ι (a' r).toLineBundleClass) =
              fun r ↦ ((a' r).resPointSpec i Q hQ).toLineBundleClass := by
            funext r; exact CurveLineBundleSpec.pullback_insertPoint_toLineBundleClass i Q hQ (a' r)
          rw [hfun, ihTop (b.resPointSpec i Q hQ) (fun r ↦ (a' r).resPointSpec i Q hQ)]
          have hcohom : -(CurveLineBundleSpec.ofProj (k := k) i
              (pointLineBundleClass k C.toScheme Q hQ)⁻¹).toCohom g = xClass i := by
            rw [CurveLineBundleSpec.toCohom_ofProj, CurveLineBundleSpec.eulerDegree_inv_of_smooth,
              CurveLineBundleSpec.eulerDegree_pointLineBundleClass_of_smooth]
            simp
          rw [hcohom, topCoeff_mul_xClass]
          change topCoeff g n _ = topCoeff g n _
          refine congrArg (topCoeff g n) ?_
          dsimp only [tailProd]
          rw [map_prod]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [map_neg, CurveLineBundleSpec.toCohom_resPointSpec])
        (fun {i j} hij b ↦ by
          let δ := diagEmbed k C.toScheme hij
          have _ : IsClosedImmersion δ :=
            Scheme.Hom.isClosedImmersion_of_comp_eq_id δ
              (diagEmbed_comp_forgetCoord k C.toScheme hij)
          have _ : δ.IsOver (Spec (.of k)) := ⟨diagEmbed_over k C.toScheme hij⟩
          have hI :=
            (isRelativeEffectiveCartier_ker_diagEmbed k C.toScheme hij).isEffectiveCartier
          have hclass :
              (CurveLineBundleSpec.ofDiag (k := k) (C := C.toScheme) hij (-1)).toLineBundleClass =
              LineBundleClass.mk hI.toInvertibleSheaf := by
            rw [CurveLineBundleSpec.toLineBundleClass_ofDiag, zpow_neg_one, ← class_ker_diagEmbed]
          rw [hclass, eulerDiff_cons_cartier k δ hI n b.toLineBundleClass _
            (hFinProdNext b a') (fun S ↦ by
              rw [LineBundleClass.pullback_mul, pullback_prod,
                CurveLineBundleSpec.pullback_diagEmbed_toLineBundleClass]
              have hS : ∀ T : Finset (Fin n),
                  ∀ c : CurveLineBundleSpec k C.toScheme n,
                    HasFiniteCohomClass k (curvePower k C.toScheme n)
                      (c.toLineBundleClass *
                        ∏ r ∈ T, LineBundleClass.pullback δ (a' r).toLineBundleClass) := by
                intro T
                classical
                induction T using Finset.induction_on with
                | empty => intro c; simpa using ihFin c
                | insert r T' hr ihT =>
                  intro c
                  rw [Finset.prod_insert hr, ← mul_assoc,
                    CurveLineBundleSpec.pullback_diagEmbed_toLineBundleClass,
                    ← CurveLineBundleSpec.toLineBundleClass_mul]
                  exact ihT (c.mul ((a' r).resDiagSpec hij))
              exact hS S (b.resDiagSpec hij)),
            CurveLineBundleSpec.pullback_diagEmbed_toLineBundleClass]
          have hfun : (fun r ↦ LineBundleClass.pullback δ (a' r).toLineBundleClass) =
              fun r ↦ ((a' r).resDiagSpec hij).toLineBundleClass := by
            funext r; exact CurveLineBundleSpec.pullback_diagEmbed_toLineBundleClass hij (a' r)
          rw [hfun, ihTop (b.resDiagSpec hij) (fun r ↦ (a' r).resDiagSpec hij)]
          have hcohom :
              -(CurveLineBundleSpec.ofDiag (k := k) (C := C.toScheme) hij (-1)).toCohom g =
              diagClass i j := by
            rw [CurveLineBundleSpec.toCohom_ofDiag]
            simp
          rw [hcohom, topCoeff_mul_diagClass hij]
          change topCoeff g n _ = topCoeff g n _
          refine congrArg (topCoeff g n) ?_
          dsimp only [tailProd]
          rw [map_prod]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [map_neg, CurveLineBundleSpec.toCohom_resDiagSpec])
        (a 0)
    exact ⟨hFinNext, hZeroNext, hTopNext⟩

end EulerDiff

/-! ### Section 5: `MvPolynomial` Bridge -/

section MvPolynomialBridge

private lemma evalPolyEulerTwist_prod_one_sub {k : Type u} [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] {σ : Type*} (val : σ → LineBundleClass X) :
    ∀ (m : ℕ) (b : LineBundleClass X) (idx : Fin m → σ),
      evalPolyEulerTwist k X val b (∏ r : Fin m, (1 - MvPolynomial.X (idx r))) =
        eulerDiff k X m b (fun r ↦ val (idx r))
  | 0, b, _ => by
    simp [evalPolyEulerTwist_one, eulerDiff]
  | m + 1, b, idx => by
    rw [Fin.prod_univ_succ, sub_mul, one_mul, map_sub, ← evalPolyEulerTwist_mul_val,
      evalPolyEulerTwist_prod_one_sub val m b (fun r ↦ idx r.succ),
      evalPolyEulerTwist_prod_one_sub val m (b * val (idx 0)) (fun r ↦ idx r.succ),
      eulerDiff_succ]

private lemma exists_list_of_finsupp {σ : Type*} (d : σ →₀ ℕ) :
    ∃ idx : Fin (d.sum fun _ e ↦ e) → σ,
      (∏ r : Fin (d.sum fun _ e ↦ e), (1 - MvPolynomial.X (idx r) : MvPolynomial σ ℤ)) =
        deltaInv (MvPolynomial.monomial d (1 : ℤ)) ∧
      ∀ {R : Type*} [CommRing R] (f : σ → R),
        (∏ r : Fin (d.sum fun _ e ↦ e), f (idx r)) =
          MvPolynomial.aeval f (MvPolynomial.monomial d (1 : ℤ)) := by
  classical
  induction d using Finsupp.induction with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · change (∏ r : Fin 0, _) = _
      simp [MvPolynomial.monomial_zero']
    · intro R _ f
      change (∏ r : Fin 0, _) = _
      simp [MvPolynomial.monomial_zero']
  | single_add v e d' hv he ih =>
    obtain ⟨idx', hprod', haeval'⟩ := ih
    let m' := d'.sum fun _ c ↦ c
    have hsum : (Finsupp.single v e + d').sum (fun _ c ↦ c) = e + m' := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    let eCast : Fin ((Finsupp.single v e + d').sum fun _ c ↦ c) ≃ Fin e ⊕ Fin m' :=
      (finCongr hsum).trans finSumFinEquiv.symm
    let idx : Fin ((Finsupp.single v e + d').sum fun _ c ↦ c) → σ :=
      fun r ↦ Sum.elim (fun _ ↦ v) idx' (eCast r)
    have hmon : MvPolynomial.monomial (Finsupp.single v e + d') (1 : ℤ) =
        MvPolynomial.X v ^ e * MvPolynomial.monomial d' (1 : ℤ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨idx, ?_, ?_⟩
    · have h1 : (∏ r : Fin ((Finsupp.single v e + d').sum fun _ c ↦ c),
            (1 - MvPolynomial.X (idx r) : MvPolynomial σ ℤ)) =
          (1 - MvPolynomial.X v : MvPolynomial σ ℤ) ^ e *
            ∏ r : Fin m', (1 - MvPolynomial.X (idx' r) : MvPolynomial σ ℤ) := by
        rw [Fintype.prod_equiv eCast _
          (fun s ↦ (1 - MvPolynomial.X (Sum.elim (fun _ ↦ v) idx' s) : MvPolynomial σ ℤ))
          (fun _ ↦ rfl), Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [h1, hprod', hmon, map_mul, map_pow, deltaInv_X]
    · intro R _ f
      have h2 : (∏ r : Fin ((Finsupp.single v e + d').sum fun _ c ↦ c), f (idx r)) =
          f v ^ e * ∏ r : Fin m', f (idx' r) := by
        rw [Fintype.prod_equiv eCast _
          (fun s ↦ f (Sum.elim (fun _ ↦ v) idx' s)) (fun _ ↦ rfl), Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [h2, haeval', hmon, map_mul, map_pow, MvPolynomial.aeval_X]

private lemma exists_spec_eq_monomialClass {k : Type u} [Field k] {C : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [IsSeparated (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ} {σ : Type*}
    (specVal : σ → CurveLineBundleSpec k C n) (d : σ →₀ ℕ) :
    ∃ s : CurveLineBundleSpec k C n,
      s.toLineBundleClass = monomialClass (fun v ↦ (specVal v).toLineBundleClass) d := by
  have hpow : ∀ (a : CurveLineBundleSpec k C n) (m : ℕ),
      ∃ t : CurveLineBundleSpec k C n, t.toLineBundleClass = a.toLineBundleClass ^ m :=
    fun a m ↦ by
      induction m with
      | zero => exact ⟨CurveLineBundleSpec.one n, by simp⟩
      | succ m ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨t.mul a, by rw [CurveLineBundleSpec.toLineBundleClass_mul, ht, pow_succ]⟩
  classical
  induction d using Finsupp.induction with
  | zero =>
    exact ⟨CurveLineBundleSpec.one n,
      by rw [CurveLineBundleSpec.toLineBundleClass_one, monomialClass_zero]⟩
  | single_add v e d' _ _ ih =>
    obtain ⟨t, ht⟩ := hpow (specVal v) e
    obtain ⟨s', hs'⟩ := ih
    refine ⟨t.mul s', ?_⟩
    rw [CurveLineBundleSpec.toLineBundleClass_mul, ht, hs', monomialClass_add,
      monomialClass_single]

/-- Every monomial in `CurveLineBundleSpec` evaluations has finite cohomology on `C^n`. -/
theorem hasFiniteCohomClass_monomialClass_curvePower {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) {n : ℕ} {σ : Type*}
    (specVal : σ → CurveLineBundleSpec k C.toScheme n) (d : σ →₀ ℕ) :
    have := smoothOfRelativeDimension_regularProperCurve C
    HasFiniteCohomClass k (curvePower k C.toScheme n)
      (monomialClass (fun v ↦ (specVal v).toLineBundleClass) d) := by
  dsimp only
  have hSmooth := smoothOfRelativeDimension_regularProperCurve C
  obtain ⟨s, hs⟩ := exists_spec_eq_monomialClass specVal d
  rw [← hs]
  exact (curvePower_euler_master C n).1 s

/-- **Euler-to-top-degree bridge on `C^n`**: for any polynomial `Q` of minimum total degree at
least `n`, evaluating `deltaInv Q` via Euler characteristics on `C^n` equals `topCoeff g n` of
the `n`-th homogeneous component of `Q` evaluated at `-c₁(specVal v)`. -/
theorem evalPolyEuler_deltaInv_eq_topCoeff {k : Type u} [Field k] [IsAlgClosed k]
    (C : RegularProperCurveCat k) {n : ℕ} {σ : Type*}
    (specVal : σ → CurveLineBundleSpec k C.toScheme n)
    (Q : MvPolynomial σ ℤ) (hdeg : HasMinDegree n Q) :
    have := smoothOfRelativeDimension_regularProperCurve C
    (evalPolyEuler k (curvePower k C.toScheme n)
        (fun v ↦ (specVal v).toLineBundleClass) (deltaInv Q) : ℚ) =
      topCoeff (C.toScheme.genus k) n
        (MvPolynomial.aeval (fun v ↦ -(specVal v).toCohom (C.toScheme.genus k))
          (MvPolynomial.homogeneousComponent n Q)) := by
  classical
  dsimp only
  have hSmooth := smoothOfRelativeDimension_regularProperCurve C
  let val : σ → LineBundleClass (curvePower k C.toScheme n) :=
    fun v ↦ (specVal v).toLineBundleClass
  let g := C.toScheme.genus k
  let fCohom : σ → EvenCohom g n := fun v ↦ -(specVal v).toCohom g
  obtain ⟨_, hZero, hTop⟩ := curvePower_euler_master C n
  have hQ :
      Q = ∑ d ∈ Q.support, Q.coeff d • MvPolynomial.monomial d (1 : ℤ) := by
    conv_lhs => rw [MvPolynomial.as_sum Q]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hHom : MvPolynomial.homogeneousComponent n Q =
      ∑ d ∈ Q.support,
        if (d.sum fun _ e ↦ e) = n then
          Q.coeff d • MvPolynomial.monomial d (1 : ℤ)
        else 0 := by
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
    by_cases hmem : d ∈ Q.support
    · rw [Finset.sum_eq_single d]
      · have hdegEq : d.degree = d.sum fun _ e ↦ e := by
          simp [Finsupp.degree_apply, Finsupp.sum]
        rw [hdegEq]
        split_ifs
        · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul, mul_one]
        · simp
      · intro d' _ hd'
        split_ifs
        · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hd'), smul_zero]
        · simp
      · intro hnot
        exact absurd hmem hnot
    · have h0 : Q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [h0, ite_self]
      refine (Finset.sum_eq_zero fun d' hd' ↦ ?_).symm
      have hne : d' ≠ d := fun h ↦ hmem (h ▸ hd')
      split_ifs
      · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero]
      · simp
  conv_lhs => rw [hQ]
  rw [hHom, map_sum, map_sum, Int.cast_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hle : n ≤ d.sum fun _ e ↦ e := by
    have := hdeg d hd
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  obtain ⟨idx, hprod, haeval⟩ := exists_list_of_finsupp d
  let m := d.sum fun _ e ↦ e
  have hLHS : (evalPolyEuler k (curvePower k C.toScheme n) val
        (deltaInv (Q.coeff d • MvPolynomial.monomial d (1 : ℤ))) : ℚ) =
      (Q.coeff d : ℚ) *
        (eulerDiff k (curvePower k C.toScheme n) m
          (CurveLineBundleSpec.one n).toLineBundleClass
          (fun r ↦ (specVal (idx r)).toLineBundleClass) : ℚ) := by
    rw [map_zsmul, map_zsmul, smul_eq_mul, Int.cast_mul, ← evalPolyEulerTwist_one_eq, ← hprod,
      evalPolyEulerTwist_prod_one_sub val m 1 idx, CurveLineBundleSpec.toLineBundleClass_one]
  rw [hLHS]
  by_cases hm : m = n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    have hTop' : ∀ (m' : ℕ) (_ : n = m') (idx' : Fin m' → σ),
        (eulerDiff k (curvePower k C.toScheme n) m'
          (CurveLineBundleSpec.one n).toLineBundleClass
          (fun r ↦ (specVal (idx' r)).toLineBundleClass) : ℚ) =
          topCoeff g n (∏ r : Fin m', fCohom (idx' r)) := by
      rintro _ rfl idx'
      exact hTop (CurveLineBundleSpec.one n) (fun r ↦ specVal (idx' r))
    rw [hTop' m hm.symm idx, haeval fCohom, map_zsmul, map_zsmul, zsmul_eq_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), map_zero, map_zero]
    have hlt : n < m := lt_of_le_of_ne hle (Ne.symm hm)
    rw [hZero m hlt (CurveLineBundleSpec.one n) (fun r ↦ specVal (idx r)),
      Int.cast_zero, mul_zero]

end MvPolynomialBridge

end

end AlgebraicGeometry.BrillNoetherModuli.CurvePowerEuler
