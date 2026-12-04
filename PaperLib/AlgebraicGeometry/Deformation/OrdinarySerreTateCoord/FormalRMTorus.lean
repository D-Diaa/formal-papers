/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Deformation.OrdinarySerreTateCoord.SerreTateCoordinates
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Formal Real-Multiplication Torus, Endomorphism Lifting, and Canonical Lift Uniqueness

Develops polarization symmetry, real-multiplication balancing for bilinear Serre–Tate
`q`-parameters, the smooth formal RM torus subfunctor
`PaperLib.AlgebraicGeometry.Deformation.rmFormalTorusFunctor` with Schlessinger conditions
`H0`–`H4` and tangent space dimension `[F : ℚ]`, Frobenius action, endomorphism lifting criteria,
and uniqueness of the Serre–Tate canonical lift (`q = 1`), all proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.Deformation.rmBalancedBilinSubmodule`: `k`-submodule of
  `𝓞 F`-balanced `ℤ`-bilinear forms `Y →+ (X →+ k)`.
- `PaperLib.AlgebraicGeometry.Deformation.IsPolarizationSymmetric`,
  `PaperLib.AlgebraicGeometry.Deformation.BilinQParam.pullbackRight`: polarization symmetry
  `q(y₁, lam y₂) = q(y₂, lam y₁)` and the right pullback `(y₁, y₂) ↦ q y₁ (lam y₂)`.
- `PaperLib.AlgebraicGeometry.Deformation.IsRMBalanced`,
  `PaperLib.AlgebraicGeometry.Deformation.rmFormalTorusFunctor`: `𝓞 F`-balancing and the smooth
  formal RM torus subfunctor on `ArtinLocalAlg W k`.
- `PaperLib.AlgebraicGeometry.Deformation.frobAction`,
  `PaperLib.AlgebraicGeometry.Deformation.LiftsEndo`: Frobenius action `q ↦ q ^ p` and
  endomorphism lifting `q (fY y) x = q y (fX x)`.

## Main results

- `PaperLib.AlgebraicGeometry.Deformation.isPolarizationSymmetric_iff_transpose_pullbackRight`,
  `PaperLib.AlgebraicGeometry.Deformation.isPolarizationSymmetric_artinEquiv_iff`: symmetry
  characterization via transpose of right pullback and Kummer classes.
- `PaperLib.AlgebraicGeometry.Deformation.bijective_schlessingerPullbackMap_rmFormalTorus`,
  `PaperLib.AlgebraicGeometry.Deformation.surjective_rmFormalTorusFunctor_map_of_surjective`,
  `PaperLib.AlgebraicGeometry.Deformation.tangentSpaceRMFormalTorusLinearEquiv`,
  `PaperLib.AlgebraicGeometry.Deformation.finrank_tangentSpace_rmFormalTorusFunctor`:
  Schlessinger conditions `H0`–`H4`, formal smoothness for free `𝓞 F`-modules, tangent space
  identification, and dimension `[F : ℚ]` in rank `1`.
- `PaperLib.AlgebraicGeometry.Deformation.frobAction_eq_self_iff`,
  `PaperLib.AlgebraicGeometry.Deformation.canonicalLift_qEqOne_rmEndoLifting_iff`,
  `PaperLib.AlgebraicGeometry.Deformation.liftsEndo_rmBalanced_ringOfIntegers_iff`,
  `PaperLib.AlgebraicGeometry.Deformation.liftsEndo_artinEquiv_iff`: Frobenius fixed-point
  uniqueness, canonical lift characterization, and RM endomorphism lifting criteria.

## References

* N. M. Katz, *Serre–Tate local moduli*, Algebraic Surfaces (Orsay, 1976–78), Lecture Notes in
  Math. 868, Springer, Berlin–New York, 1981, pp. 138–202, Section 2.
* [N. M. Katz and B. Mazur, *Arithmetic moduli of elliptic curves*][katz_mazur] (1985), Annals of
  Mathematics Studies 108, Ch. 2, Ch. 5, Ch. 8, doi:10.1515/9781400881710, ISBN 0-691-08349-5,
  MR772569.
* W. Messing, *The Crystals Associated to Barsotti–Tate Groups*, Lecture Notes in Math. 264,
  Springer, 1972, Chapter V.
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Sections 22 and 28, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. I, Sections 2 and 8, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.

## Tags

Serre–Tate coordinates, formal torus, real multiplication, Barsotti–Tate group, canonical lift
-/

public section

open CategoryTheory NumberField TauCeti TauCeti.Deformation
open PaperLib.AlgebraicGeometry.RMRosatiSerreTate
open scoped DualNumber

namespace PaperLib.AlgebraicGeometry.Deformation

universe u v w w₁ w₂

private theorem addHom_ext_of_basis {J M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (b : Module.Basis J ℤ M) {f g : M →+ N} (h : ∀ i, f (b i) = g (b i)) : f = g :=
  AddMonoidHom.ext fun x ↦ congrArg (fun φ : M →ₗ[ℤ] N ↦ φ x)
    (b.ext (f₁ := f.toIntLinearMap) (f₂ := g.toIntLinearMap) h)

/-! ### 1. Polarization Symmetry, RM Balancing, and Smooth Formal RM Torus -/

/-- Submodule of `𝓞 F`-balanced `ℤ`-bilinear forms `Y →+ (X →+ k)`. -/
@[expose] def rmBalancedBilinSubmodule (k : Type v) [Field k] (F : Type w) [Field F]
    (Y : Type*) (X : Type*) [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y]
    [Module (𝓞 F) X] :
    Submodule k (Y →+ (X →+ k)) where
  carrier := { B | ∀ (a : 𝓞 F) y x, B (a • y) x = B y (a • x) }
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ a y x := by simp only [AddMonoidHom.add_apply, h₁ a y x, h₂ a y x]
  smul_mem' c B h a y x := by change c * B (a • y) x = c * B y (a • x); rw [h a y x]

/-- Membership characterization for `rmBalancedBilinSubmodule`. -/
theorem mem_rmBalancedBilinSubmodule_iff {k : Type v} [Field k] {F : Type w} [Field F]
    {Y : Type*} {X : Type*} [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y] [Module (𝓞 F) X]
    {B : Y →+ (X →+ k)} :
    B ∈ rmBalancedBilinSubmodule k F Y X ↔ ∀ (a : 𝓞 F) y x, B (a • y) x = B y (a • x) :=
  Iff.rfl

section PolarizationAndFormalRMTorusSection
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

section PolAndRMDefs
variable {A : ArtinLocalAlg W k} {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]

/-- Polarization symmetry `q(y₁, lam y₂) = q(y₂, lam y₁)` with respect to `lam : Y →+ X`. -/
def IsPolarizationSymmetric (lam : Y →+ X) (q : BilinQParam A Y X) : Prop :=
  ∀ y₁ y₂ : Y, q y₁ (lam y₂) = q y₂ (lam y₁)

/-- Unfolding characterization of `IsPolarizationSymmetric`. -/
theorem isPolarizationSymmetric_def (lam : Y →+ X) (q : BilinQParam A Y X) :
    IsPolarizationSymmetric lam q ↔ ∀ y₁ y₂ : Y, q y₁ (lam y₂) = q y₂ (lam y₁) := Iff.rfl

/-- Pullback `BilinQParam.pullbackRight lam q` given by `(y₁, y₂) ↦ q y₁ (lam y₂)`. -/
def BilinQParam.pullbackRight (lam : Y →+ X) (q : BilinQParam A Y X) : BilinQParam A Y Y where
  toFun y₁ y₂ := q y₁ (lam y₂)
  map_add_left' y₁ y₂ y₃ := q.map_add_left y₁ y₂ (lam y₃)
  map_add_right' y₁ y₂ y₃ := by rw [map_add, q.map_add_right]

/-- Pointwise evaluation of `BilinQParam.pullbackRight`. -/
@[simp, grind =]
theorem BilinQParam.pullbackRight_apply (lam : Y →+ X) (q : BilinQParam A Y X) (y₁ y₂ : Y) :
    BilinQParam.pullbackRight lam q y₁ y₂ = q y₁ (lam y₂) := by
  rw [BilinQParam.pullbackRight]

/-- `q` is `lam`-polarization symmetric iff `(BilinQParam.pullbackRight lam q).transpose` equals
`BilinQParam.pullbackRight lam q`. -/
theorem isPolarizationSymmetric_iff_transpose_pullbackRight (lam : Y →+ X)
    (q : BilinQParam A Y X) :
    IsPolarizationSymmetric lam q ↔
      (BilinQParam.pullbackRight lam q).transpose = BilinQParam.pullbackRight lam q :=
  ⟨fun h ↦ BilinQParam.ext fun y₁ y₂ ↦ by
    rw [BilinQParam.transpose_apply, BilinQParam.pullbackRight_apply,
      BilinQParam.pullbackRight_apply]
    exact h y₂ y₁,
   fun h y₁ y₂ ↦ by
    have h' := congrArg (fun r : BilinQParam A Y Y ↦ r y₂ y₁) h
    rwa [BilinQParam.transpose_apply, BilinQParam.pullbackRight_apply,
      BilinQParam.pullbackRight_apply] at h'⟩

/-- Base change preserves `IsPolarizationSymmetric`. -/
theorem IsPolarizationSymmetric.map {B : ArtinLocalAlg W k} {lam : Y →+ X} {q : BilinQParam A Y X}
    (hq : IsPolarizationSymmetric lam q) (f : A ⟶ B) :
    IsPolarizationSymmetric lam (q.map f) := fun y₁ y₂ ↦ by
  simp only [BilinQParam.map_apply, hq y₁ y₂]

/-- The trivial `q`-parameter `1` is polarization symmetric for every `lam : Y →+ X`. -/
theorem isPolarizationSymmetric_one (lam : Y →+ X) :
    IsPolarizationSymmetric lam (1 : BilinQParam A Y X) := fun _ _ ↦ rfl

/-- Real-multiplication balancing condition `q(a • y, x) = q(y, a • x)` for all `a ∈ 𝓞 F`. -/
def IsRMBalanced (F : Type w) [Field F] [Module (𝓞 F) Y] [Module (𝓞 F) X]
    (q : BilinQParam A Y X) : Prop :=
  ∀ (a : 𝓞 F) (y : Y) (x : X), q (a • y) x = q y (a • x)

/-- Unfolding characterization of `IsRMBalanced`. -/
theorem isRMBalanced_def (F : Type w) [Field F] [Module (𝓞 F) Y] [Module (𝓞 F) X]
    (q : BilinQParam A Y X) :
    IsRMBalanced F q ↔ ∀ (a : 𝓞 F) (y : Y) (x : X), q (a • y) x = q y (a • x) := Iff.rfl

/-- The trivial `q`-parameter `1` is `𝓞 F`-balanced. -/
theorem isRMBalanced_one (F : Type w) [Field F] [Module (𝓞 F) Y] [Module (𝓞 F) X] :
    IsRMBalanced F (1 : BilinQParam A Y X) := fun _ _ _ ↦ rfl

/-- Base change preserves `IsRMBalanced`. -/
theorem IsRMBalanced.map {F : Type w} [Field F] {B : ArtinLocalAlg W k}
    [Module (𝓞 F) Y] [Module (𝓞 F) X] {q : BilinQParam A Y X} (hq : IsRMBalanced F q)
    (f : A ⟶ B) : IsRMBalanced F (q.map f) := fun a y x ↦ by
  simp only [BilinQParam.map_apply, hq a y x]

/-- Pointwise multiplication preserves `IsRMBalanced`. -/
theorem IsRMBalanced.mul {F : Type w} [Field F] [Module (𝓞 F) Y]
    [Module (𝓞 F) X] {q₁ q₂ : BilinQParam A Y X} (h₁ : IsRMBalanced F q₁)
    (h₂ : IsRMBalanced F q₂) : IsRMBalanced F (q₁ * q₂) := fun a y x ↦ by
  simp only [BilinQParam.mul_apply, h₁ a y x, h₂ a y x]

end PolAndRMDefs

/-- Under `serreTateBilinearQParamArtinEquiv`, polarization symmetry of an ordinary extension
is equivalent to symmetry of all level-`n` Kummer classes along `lam`. -/
theorem isPolarizationSymmetric_artinEquiv_iff (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (A : ArtinLocalAlg W k) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    [Module.Free ℤ X] [Module.Finite ℤ X]
    (lam : Y →+ X) (ext : OrdinaryBarsottiTateExtension p A Y X) :
    IsPolarizationSymmetric lam (serreTateBilinearQParamArtinEquiv p A Y X ext) ↔
      ∀ n y₁ y₂,
        ext.kummerClass n (Submodule.Quotient.mk y₁) (Submodule.Quotient.mk (lam y₂)) =
          ext.kummerClass n (Submodule.Quotient.mk y₂) (Submodule.Quotient.mk (lam y₁)) :=
  ⟨fun h n y₁ y₂ ↦
    (serreTateBilinearQParamArtinEquiv_kummerClass_eq_iff p A ext y₁ y₂ (lam y₂) (lam y₁)).mp
      (h y₁ y₂) n,
   fun h y₁ y₂ ↦
    (serreTateBilinearQParamArtinEquiv_kummerClass_eq_iff p A ext y₁ y₂ (lam y₂) (lam y₁)).mpr
      fun n ↦ h n y₁ y₂⟩

variable (W k) in
/-- Subfunctor of `bilinQParamFunctor` cut out by `IsRMBalanced F`, representing the smooth formal
RM torus on `ArtinLocalAlg W k`. -/
@[expose] def rmFormalTorusFunctor (F : Type w) [Field F] (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y] [Module (𝓞 F) X] :
    ArtinLocalAlg W k ⥤ Type (max v w₁ w₂) where
  obj A := { q : BilinQParam A Y X // IsRMBalanced F q }
  map f := TypeCat.ofHom fun q ↦ ⟨q.1.map f, q.2.map f⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (BilinQParam.ext fun _ _ ↦ by simp)
  map_comp _ _ :=
    ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (BilinQParam.ext fun _ _ ↦ by simp)

/-- Evaluation of functorial action on `rmFormalTorusFunctor`. -/
@[simp, grind =]
theorem rmFormalTorusFunctor_map_apply {F : Type w} [Field F]
    {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y] [Module (𝓞 F) X]
    {A B : ArtinLocalAlg W k} (f : A ⟶ B) (q : (rmFormalTorusFunctor W k F Y X).obj A) :
    (rmFormalTorusFunctor W k F Y X).map f q = ⟨q.1.map f, q.2.map f⟩ := rfl

section RMFormalTorusSchlessinger

private theorem isRMBalanced_of_pullback_map (F : Type w) [Field F]
    {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y]
    [Module (𝓞 F) X] {A' A'' A : ArtinLocalAlg W k} {f : A' ⟶ A} {g : A'' ⟶ A}
    (hg : Function.Surjective g.hom.left.hom)
    {q : BilinQParam (ArtinLocalAlg.pullback f g hg) Y X}
    (h1 : IsRMBalanced F (q.map (ArtinLocalAlg.pullbackFst f g hg)))
    (h2 : IsRMBalanced F (q.map (ArtinLocalAlg.pullbackSnd f g hg))) :
    IsRMBalanced F q := fun a y x ↦
  (principalUnitsPullbackEquiv f g hg).injective (Subtype.ext (Prod.ext
    (by
      rw [principalUnitsPullbackEquiv_apply_fst, principalUnitsPullbackEquiv_apply_fst,
        ← BilinQParam.map_apply, ← BilinQParam.map_apply]
      exact h1 a y x)
    (by
      rw [principalUnitsPullbackEquiv_apply_snd, principalUnitsPullbackEquiv_apply_snd,
        ← BilinQParam.map_apply, ← BilinQParam.map_apply]
      exact h2 a y x)))

/-- Bijectivity of the Schlessinger pullback comparison map for `rmFormalTorusFunctor` when `g`
is surjective. -/
theorem bijective_schlessingerPullbackMap_rmFormalTorus (F : Type w) [Field F]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y] [Module (𝓞 F) X]
    {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (rmFormalTorusFunctor W k F Y X) f g hg) := by
  have hB := bijective_schlessingerPullbackMap_bilinQParam (W := W) (k := k) Y X f g hg
  refine ⟨fun q₁ q₂ hq ↦ Subtype.ext (hB.1 (Subtype.ext (Prod.ext
    (congrArg (fun z ↦ z.1.1.1) hq) (congrArg (fun z ↦ z.1.2.1) hq)))),
    fun ⟨⟨q', q''⟩, hq⟩ ↦ ?_⟩
  obtain ⟨(q : BilinQParam (ArtinLocalAlg.pullback f g hg) Y X), hq_eq⟩ :=
    hB.2 ⟨(q'.1, q''.1), congrArg Subtype.val hq⟩
  have h1' : q.map (ArtinLocalAlg.pullbackFst f g hg) = q'.1 :=
    (schlessingerPullbackMap_apply_fst (bilinQParamFunctor W k Y X) f g hg q).symm.trans
      (congrArg (·.1.1) hq_eq)
  have h2' : q.map (ArtinLocalAlg.pullbackSnd f g hg) = q''.1 :=
    (schlessingerPullbackMap_apply_snd (bilinQParamFunctor W k Y X) f g hg q).symm.trans
      (congrArg (·.1.2) hq_eq)
  have hq_bal : IsRMBalanced F q := isRMBalanced_of_pullback_map F hg (h1' ▸ q'.2) (h2' ▸ q''.2)
  exact ⟨⟨q, hq_bal⟩, Subtype.ext (Prod.ext
    (Subtype.ext (congrArg (fun z ↦ z.1.1) hq_eq))
    (Subtype.ext (congrArg (fun z ↦ z.1.2) hq_eq)))⟩

instance instHasSchlessingerH0RMFormalTorus (F : Type w) [Field F]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y]
    [Module (𝓞 F) X] : HasSchlessingerH0 (rmFormalTorusFunctor W k F Y X) :=
  ⟨⟨{ default := ⟨1, isRMBalanced_one F⟩, uniq := fun q ↦ Subtype.ext (Subsingleton.elim q.1 1) }⟩⟩

instance instHasSchlessingerH1RMFormalTorus (F : Type w) [Field F]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y]
    [Module (𝓞 F) X] : HasSchlessingerH1 (rmFormalTorusFunctor W k F Y X) :=
  ⟨fun f g hg ↦
    (bijective_schlessingerPullbackMap_rmFormalTorus F Y X f g hg.surjective).surjective⟩

instance instHasSchlessingerH2RMFormalTorus (F : Type w) [Field F]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y]
    [Module (𝓞 F) X] : HasSchlessingerH2 (rmFormalTorusFunctor W k F Y X) :=
  ⟨fun A' ↦ bijective_schlessingerPullbackMap_rmFormalTorus F Y X (ArtinLocalAlg.toResidue A')
    (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers W k))
    (ArtinLocalAlg.toResidue_surjective _)⟩

instance instHasSchlessingerH4RMFormalTorus (F : Type w) [Field F]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y]
    [Module (𝓞 F) X] : HasSchlessingerH4 (rmFormalTorusFunctor W k F Y X) :=
  ⟨fun f hf ↦ bijective_schlessingerPullbackMap_rmFormalTorus F Y X f f hf.surjective⟩

/-- Formal smoothness of `rmFormalTorusFunctor` when `Y` and `X` are free `𝓞 F`-modules. -/
theorem surjective_rmFormalTorusFunctor_map_of_surjective (F : Type w) [Field F] [NumberField F]
    {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y] [Module (𝓞 F) X]
    [Module.Free (𝓞 F) Y] [Module.Free (𝓞 F) X] {A B : ArtinLocalAlg W k} (f : A ⟶ B)
    (hf : Function.Surjective f.hom.left.hom) :
    Function.Surjective ((rmFormalTorusFunctor W k F Y X).map f) := by
  intro ⟨qB, hqB⟩
  -- Step 1: Choose `𝓞 F`-bases of `Y`, `X` and a `ℤ`-basis of `𝓞 F`, and lift basis values.
  let bY := Module.Free.chooseBasis (𝓞 F) Y
  let bX := Module.Free.chooseBasis (𝓞 F) X
  let bO := NumberField.RingOfIntegers.basis F
  choose u hu using fun i j m ↦
    surjective_principalUnitsMap_of_surjective f hf (qB (bO m • bY i) (bX j))
  let ψ (i) (j) : 𝓞 F →ₗ[ℤ] Additive (PrincipalUnits A) :=
    bO.constr ℤ fun m ↦ Additive.ofMul (u i j m)
  have hψ (i) (j) (a : 𝓞 F) :
      principalUnitsMap f (Additive.toMul (ψ i j a)) = qB (a • bY i) (bX j) := by
    let φ₁ : 𝓞 F →+ Additive (PrincipalUnits B) :=
      ⟨⟨fun c ↦ Additive.ofMul (principalUnitsMap f (Additive.toMul (ψ i j c))), by simp⟩,
       fun _ _ ↦ by dsimp only; rw [map_add, toMul_add, map_mul]; rfl⟩
    let φ₂ : 𝓞 F →+ Additive (PrincipalUnits B) :=
      ⟨⟨fun c ↦ Additive.ofMul (qB (c • bY i) (bX j)), by simp⟩,
       fun _ _ ↦ by dsimp only; rw [add_smul, qB.map_add_left]; rfl⟩
    have heq : φ₁ = φ₂ := addHom_ext_of_basis bO fun m ↦ Additive.toMul.injective <| by
      change principalUnitsMap f (Additive.toMul (ψ i j (bO m))) = qB (bO m • bY i) (bX j)
      rw [show ψ i j (bO m) = Additive.ofMul (u i j m) from bO.constr_basis ℤ _ m]
      exact hu i j m
    exact congrArg Additive.toMul (congrArg (fun g : 𝓞 F →+ _ ↦ g a) heq)
  -- Step 2: Assemble the lifted bilinear `q`-parameter `qA` and verify `𝓞 F`-balancing.
  let qFun (y : Y) (x : X) : Additive (PrincipalUnits A) :=
    (bY.repr y).sum fun i c ↦ (bX.repr x).sum fun j d ↦ ψ i j (c * d)
  have hadd_x (y : Y) (x₁ x₂ : X) : qFun y (x₁ + x₂) = qFun y x₁ + qFun y x₂ := by
    dsimp only [qFun]
    rw [map_add, Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      Finsupp.sum_add_index' (fun _ ↦ by simp) fun j d₁ d₂ ↦ by rw [mul_add, map_add]
  have hadd_y (y₁ y₂ : Y) (x : X) : qFun (y₁ + y₂) x = qFun y₁ x + qFun y₂ x := by
    dsimp only [qFun]
    rw [map_add]
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun i c₁ c₂ ↦ ?_
    rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_mul, map_add]
  let qA : BilinQParam A Y X := ⟨fun y x ↦ Additive.toMul (qFun y x),
    fun y₁ y₂ x ↦ Additive.ofMul.injective (hadd_y y₁ y₂ x),
    fun y x₁ x₂ ↦ Additive.ofMul.injective (hadd_x y x₁ x₂)⟩
  have hqA_bal : IsRMBalanced F qA := fun a y x ↦ Additive.ofMul.injective <| by
    change qFun (a • y) x = qFun y (a • x)
    dsimp only [qFun]
    rw [map_smul, Finsupp.sum_smul_index (fun _ ↦ by simp), map_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only
      rw [Finsupp.sum_smul_index (fun _ ↦ by simp)]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only; congr 1; ring
  -- Step 3: Verify `qA` pushes forward along `f` to `qB`.
  refine ⟨⟨qA, hqA_bal⟩, Subtype.ext (BilinQParam.ext fun y x ↦ Additive.ofMul.injective ?_)⟩
  have hmap : ((rmFormalTorusFunctor W k F Y X).map f ⟨qA, hqA_bal⟩).1 = qA.map f := rfl
  change Additive.ofMul (((rmFormalTorusFunctor W k F Y X).map f ⟨qA, hqA_bal⟩).1 y x) = _
  rw [hmap, BilinQParam.map_apply]
  have hL : Additive.ofMul (principalUnitsMap f (qA y x)) = (bY.repr y).sum fun i c ↦
      (bX.repr x).sum fun j d ↦ Additive.ofMul (qB (c • bY i) (d • bX j)) := by
    change (principalUnitsMap f).toAdditive ((bY.repr y).sum fun i c ↦ _) = _
    rw [map_finsuppSum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only
      rw [map_finsuppSum]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg Additive.ofMul
        (by rw [hψ i j _, mul_comm (bY.repr y i), mul_smul, hqB])
  rw [hL]
  conv_rhs => rw [← bY.linearCombination_repr y, ← bX.linearCombination_repr x]
  simp only [Finsupp.linearCombination_apply]
  let leftHom (x' : X) : Y →+ Additive (PrincipalUnits B) :=
    ⟨⟨fun y' ↦ Additive.ofMul (qB y' x'), by simp⟩, fun _ _ ↦ by simp⟩
  change _ = leftHom ((bX.repr x).sum fun i a ↦ a • bX i) ((bY.repr y).sum fun i a ↦ a • bY i)
  rw [map_finsuppSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = Additive.ofMul (qB (bY.repr y i • bY i) ((bX.repr x).sum fun j d ↦ d • bX j))
  rw [← BilinQParam.toAddHom_apply, map_finsuppSum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp only; rw [BilinQParam.toAddHom_apply]

/-- `k`-linear identification of `TangentSpace (rmFormalTorusFunctor W k F Y X)` with
`𝓞 F`-balanced `ℤ`-bilinear forms in `rmBalancedBilinSubmodule k F Y X`. -/
noncomputable def tangentSpaceRMFormalTorusLinearEquiv (F : Type w) [Field F]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y]
    [Module (𝓞 F) X] :
    TangentSpace (rmFormalTorusFunctor W k F Y X) ≃ₗ[k] rmBalancedBilinSubmodule k F Y X :=
  let toB (t : TangentSpace (rmFormalTorusFunctor W k F Y X)) : Y →+ (X →+ k) :=
    ⟨⟨fun y ↦ (principalUnitsDualNumbersAddEquiv (W := W) (k := k)).toAddMonoidHom.comp
        (t.val.1.toAddHom y), AddMonoidHom.ext fun _ ↦ by simp⟩,
      fun _ _ ↦ AddMonoidHom.ext fun x ↦ by
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddEquiv.coe_toAddMonoidHom]
        rw [map_add, AddMonoidHom.add_apply, map_add]⟩
  { toFun := fun t ↦ ⟨toB t, fun a y x ↦ by
      simp only [toB, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom, BilinQParam.toAddHom_apply, t.val.2 a y x]⟩
    map_add' := fun t₁ t₂ ↦ Subtype.ext <| AddMonoidHom.ext fun y ↦ AddMonoidHom.ext fun x ↦ by
      -- Step 1: Glue `t₁` and `t₂` into an `𝓞 F`-balanced pullback parameter `zQ`.
      let f := ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers W k)
      let hf := ArtinLocalAlg.toResidue_surjective (ArtinLocalAlg.dualNumbers W k)
      let hres : ∀ y x, principalUnitsMap f (t₁.val.1 y x) = principalUnitsMap f (t₂.val.1 y x) :=
        fun _ _ ↦ @Subsingleton.elim _ instSubsingletonPrincipalUnitsResidue _ _
      let zQ := bilinQParamPullbackPair f f hf t₁.val.1 t₂.val.1 hres
      have hzQ : IsRMBalanced F zQ := isRMBalanced_of_pullback_map F hf
        ((bilinQParamPullbackPair_map_fst f f hf t₁.val.1 t₂.val.1 hres).symm ▸ t₁.val.2)
        ((bilinQParamPullbackPair_map_snd f f hf t₁.val.1 t₂.val.1 hres).symm ▸ t₂.val.2)
      -- Step 2: Evaluate tangent-space addition via `ArtinLocalAlg.addDualNumbers`.
      have h1R : (rmFormalTorusFunctor W k F Y X).map (ArtinLocalAlg.pullbackFst f f hf)
          ⟨zQ, hzQ⟩ = t₁.val := Subtype.ext (bilinQParamPullbackPair_map_fst _ _ _ _ _ hres)
      have h2R : (rmFormalTorusFunctor W k F Y X).map (ArtinLocalAlg.pullbackSnd f f hf)
          ⟨zQ, hzQ⟩ = t₂.val := Subtype.ext (bilinQParamPullbackPair_map_snd _ _ _ _ _ hres)
      have hadd := congrArg (fun r : (rmFormalTorusFunctor W k F Y X).obj _ ↦
        ((r.1 y x).1 : (ArtinLocalAlg.dualNumbers W k).obj.left))
        (TangentSpace.add_val_of_map (rmFormalTorusFunctor W k F Y X) (z := ⟨zQ, hzQ⟩) h1R h2R)
      have hmapAdd : ((rmFormalTorusFunctor W k F Y X).map (ArtinLocalAlg.addDualNumbers W k)
          ⟨zQ, hzQ⟩).1 = zQ.map (ArtinLocalAlg.addDualNumbers W k) := rfl
      rw [hmapAdd, BilinQParam.map_apply, coe_principalUnitsMap_apply] at hadd
      have h1 : (((zQ y x).1 : (ArtinLocalAlg.dualNumbersPullback W k).obj.left).1 :
          k[ε] × k[ε]).1 = (t₁.val.1 y x).1.1 := by
        have hm := congrArg (fun r : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X ↦
          ((r y x).1 : (ArtinLocalAlg.dualNumbers W k).obj.left))
          (bilinQParamPullbackPair_map_fst f f hf t₁.val.1 t₂.val.1 hres)
        rwa [BilinQParam.map_apply, coe_principalUnitsMap_apply,
          ArtinLocalAlg.pullbackFst_hom_left_hom_apply] at hm
      have h2 : (((zQ y x).1 : (ArtinLocalAlg.dualNumbersPullback W k).obj.left).1 :
          k[ε] × k[ε]).2 = (t₂.val.1 y x).1.1 := by
        have hm := congrArg (fun r : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X ↦
          ((r y x).1 : (ArtinLocalAlg.dualNumbers W k).obj.left))
          (bilinQParamPullbackPair_map_snd f f hf t₁.val.1 t₂.val.1 hres)
        rwa [BilinQParam.map_apply, coe_principalUnitsMap_apply,
          ArtinLocalAlg.pullbackSnd_hom_left_hom_apply] at hm
      change principalUnitsDualNumbersAddEquiv ((t₁ + t₂).val.1.toAddHom y x) =
        principalUnitsDualNumbersAddEquiv (t₁.val.1.toAddHom y x) +
        principalUnitsDualNumbersAddEquiv (t₂.val.1.toAddHom y x)
      simp only [BilinQParam.toAddHom_apply, principalUnitsDualNumbersAddEquiv_apply, toMul_ofMul]
      change ((t₁ + t₂).val.1 y x).1.1 = _ at hadd
      rw [hadd, ArtinLocalAlg.addDualNumbers_hom_left_hom_apply, h1, h2]
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    map_smul' := fun c t ↦ Subtype.ext <| AddMonoidHom.ext fun y ↦ AddMonoidHom.ext fun x ↦ by
      have hsmul : (c • t).val = (rmFormalTorusFunctor W k F Y X).map
          (ArtinLocalAlg.scaleDualNumbers W c) t.val := TangentSpace.smul_val c t
      change principalUnitsDualNumbersAddEquiv ((c • t).val.1.toAddHom y x) =
        c * principalUnitsDualNumbersAddEquiv (t.val.1.toAddHom y x)
      rw [hsmul, rmFormalTorusFunctor_map_apply, BilinQParam.toAddHom_apply,
        BilinQParam.toAddHom_apply, BilinQParam.map_apply, principalUnitsDualNumbersAddEquiv_apply,
        principalUnitsDualNumbersAddEquiv_apply, toMul_ofMul, toMul_ofMul]
      let x₀ : (ArtinLocalAlg.dualNumbers W k).obj.left := ((t.val.1 y x).1 : _)
      rw [(coe_principalUnitsMap_apply _ _).trans
        (ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr c (x₀ : k[ε]))]
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      rfl
    invFun := fun B ↦ ⟨⟨⟨fun y x ↦ Additive.toMul
        ((principalUnitsDualNumbersAddEquiv (W := W) (k := k)).symm (B.1 y x)),
      fun _ _ _ ↦ by rw [map_add, AddMonoidHom.add_apply, map_add]; rfl,
      fun _ _ _ ↦ by rw [map_add, map_add]; rfl⟩,
      fun a y x ↦ congrArg (fun z ↦ Additive.toMul
        ((principalUnitsDualNumbersAddEquiv (W := W) (k := k)).symm z)) (B.2 a y x)⟩⟩
    left_inv := fun t ↦ TangentSpace.ext <| Subtype.ext <| BilinQParam.ext fun y x ↦
      Additive.ofMul.injective <| by
        change Additive.ofMul (Additive.toMul
          ((principalUnitsDualNumbersAddEquiv (W := W) (k := k)).symm (toB t y x))) =
          Additive.ofMul (t.val.1 y x)
        simp only [toB, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply,
          AddEquiv.coe_toAddMonoidHom, BilinQParam.toAddHom_apply, ofMul_toMul,
          AddEquiv.symm_apply_apply]
    right_inv := fun B ↦ Subtype.ext <| AddMonoidHom.ext fun y ↦ AddMonoidHom.ext fun x ↦ by
      simp [toB, BilinQParam.toAddHom_apply] }

instance instHasSchlessingerH3RMFormalTorus (F : Type w) [Field F]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y] [Module (𝓞 F) X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    HasSchlessingerH3 (rmFormalTorusFunctor W k F Y X) where
  finite_tangentSpace := by
    let bY := Module.Free.chooseBasis ℤ Y
    let bX := Module.Free.chooseBasis ℤ X
    let eProj : rmBalancedBilinSubmodule k F Y X →ₗ[k]
        (Module.Free.ChooseBasisIndex ℤ Y × Module.Free.ChooseBasisIndex ℤ X → k) :=
      { toFun := fun B p ↦ B.1 (bY p.1) (bX p.2), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    let e := eProj.comp (tangentSpaceRMFormalTorusLinearEquiv (W := W) (k := k) F Y X).toLinearMap
    exact Module.Finite.of_injective e fun t₁ t₂ h ↦
      (tangentSpaceRMFormalTorusLinearEquiv (W := W) (k := k) F Y X).injective (Subtype.ext
        (addHom_ext_of_basis bY fun j ↦ addHom_ext_of_basis bX fun i ↦ congrFun h (j, i)))

end RMFormalTorusSchlessinger
end PolarizationAndFormalRMTorusSection

private noncomputable def equivOfRankOne {F : Type w} [Field F] (M : Type*) [AddCommGroup M]
    [Module (𝓞 F) M] [Module.Free (𝓞 F) M] [Module.Finite (𝓞 F) M]
    (h : Module.finrank (𝓞 F) M = 1) : M ≃ₗ[𝓞 F] 𝓞 F := by
  let b := Module.Free.chooseBasis (𝓞 F) M
  have : Unique (Module.Free.ChooseBasisIndex (𝓞 F) M) := Classical.choice <|
    Fintype.card_eq_one_iff_nonempty_unique.mp (by rw [← Module.finrank_eq_card_basis b, h])
  exact b.equivFun.trans (LinearEquiv.funUnique _ (𝓞 F) (𝓞 F))

/-- For free rank-`1` `𝓞 F`-modules `Y` and `X`, the tangent space of `rmFormalTorusFunctor`
has `k`-dimension equal to `g = [F : ℚ]`. -/
theorem finrank_tangentSpace_rmFormalTorusFunctor_of_rank_one (W : Type u) [CommRing W]
    (k : Type v) [Field k] [Algebra W k] (F : Type w) [Field F] [NumberField F]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y] [Module (𝓞 F) X]
    [Module.Free (𝓞 F) Y] [Module.Finite (𝓞 F) Y] (hY : Module.finrank (𝓞 F) Y = 1)
    [Module.Free (𝓞 F) X] [Module.Finite (𝓞 F) X] (hX : Module.finrank (𝓞 F) X = 1) :
    Module.finrank k (TangentSpace (rmFormalTorusFunctor W k F Y X)) = Module.finrank ℚ F := by
  -- Step 1: Reduce `Y` and `X` to `𝓞 F` via rank-`1` `𝓞 F`-linear trivializations.
  let eY := equivOfRankOne Y hY
  let eX := equivOfRankOne X hX
  let eXY : rmBalancedBilinSubmodule k F Y X ≃ₗ[k] rmBalancedBilinSubmodule k F (𝓞 F) (𝓞 F) :=
    { toFun := fun B ↦ ⟨⟨⟨fun y ↦ (B.1 (eY.symm y)).comp eX.symm.toAddMonoidHom,
          AddMonoidHom.ext fun _ ↦ by simp⟩, fun _ _ ↦ AddMonoidHom.ext fun _ ↦ by simp⟩,
        fun a y x ↦ by
          change B.1 (eY.symm (a • y)) (eX.symm x) = B.1 (eY.symm y) (eX.symm (a • x))
          rw [eY.symm.map_smul, eX.symm.map_smul, B.2]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun B ↦ ⟨⟨⟨fun y ↦ (B.1 (eY y)).comp eX.toAddMonoidHom,
          AddMonoidHom.ext fun _ ↦ by simp⟩, fun _ _ ↦ AddMonoidHom.ext fun _ ↦ by simp⟩,
        fun a y x ↦ by
          change B.1 (eY (a • y)) (eX x) = B.1 (eY y) (eX (a • x))
          rw [eY.map_smul, eX.map_smul, B.2]⟩
      left_inv := fun _ ↦ Subtype.ext (AddMonoidHom.ext fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (AddMonoidHom.ext fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp) }
  -- Step 2: Identify balanced bilinear forms on `𝓞 F × 𝓞 F` with `(𝓞 F →+ k)` and `k^[F : ℚ]`.
  let eO : rmBalancedBilinSubmodule k F (𝓞 F) (𝓞 F) ≃ₗ[k] (𝓞 F →+ k) :=
    { toFun := fun B ↦ ⟨⟨fun a ↦ B.1 a 1, by simp⟩, fun _ _ ↦ by simp⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun φ ↦ ⟨⟨⟨fun y ↦ ⟨⟨fun x ↦ φ (y * x), by simp⟩,
          fun _ _ ↦ by dsimp only; rw [mul_add, map_add]⟩, AddMonoidHom.ext fun _ ↦ by simp⟩,
          fun y₁ y₂ ↦ AddMonoidHom.ext fun x ↦ by
            change φ ((y₁ + y₂) * x) = φ (y₁ * x) + φ (y₂ * x); rw [add_mul, map_add]⟩,
        fun a y x ↦ by change φ ((a * y) * x) = φ (y * (a * x)); congr 1; ring⟩
      left_inv := fun B ↦ Subtype.ext (AddMonoidHom.ext fun y ↦ AddMonoidHom.ext fun x ↦ by
        change B.1 (y * x) 1 = B.1 y x
        have h := B.2 x y 1
        simp only [smul_eq_mul, mul_one] at h
        rw [mul_comm] at h
        exact h)
      right_inv := fun φ ↦ AddMonoidHom.ext fun _ ↦ by simp }
  let b := NumberField.RingOfIntegers.basis F
  let ePi : (𝓞 F →+ k) ≃ₗ[k] (Module.Free.ChooseBasisIndex ℤ (𝓞 F) → k) :=
    { toFun := fun f i ↦ f (b i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun g ↦ (b.constr ℤ g).toAddMonoidHom,
      left_inv := fun f ↦ addHom_ext_of_basis b fun i ↦ by simp,
      right_inv := fun g ↦ by ext i; simp }
  let eTotal := ((tangentSpaceRMFormalTorusLinearEquiv (W := W) (k := k) F Y X).trans eXY).trans
    (eO.trans ePi)
  rw [eTotal.finrank_eq, Module.finrank_pi, ← Module.finrank_eq_card_basis b,
    NumberField.RingOfIntegers.rank]

/-- Dimension of the smooth `g`-dimensional formal RM torus `rmFormalTorusFunctor W k F (𝓞 F) (𝓞 F)`
equals `g = [F : ℚ]`. -/
theorem finrank_tangentSpace_rmFormalTorusFunctor (W : Type u) [CommRing W] (k : Type v) [Field k]
    [Algebra W k] (F : Type w) [Field F] [NumberField F] :
    Module.finrank k (TangentSpace (rmFormalTorusFunctor W k F (𝓞 F) (𝓞 F))) =
      Module.finrank ℚ F :=
  finrank_tangentSpace_rmFormalTorusFunctor_of_rank_one W k F (𝓞 F) (𝓞 F)
    (Module.finrank_self (𝓞 F)) (Module.finrank_self (𝓞 F))

/-! ### 2. Frobenius Action, Endomorphism Lifting, and Canonical Lift Uniqueness -/

section FrobeniusAndCanonicalLiftSection
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

section FrobAndLiftsAPI
variable {A : ArtinLocalAlg W k} {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]

/-- Frobenius action on bilinear `q`-parameters: `frobAction p q = q ^ p`. -/
def frobAction (p : ℕ) (q : BilinQParam A Y X) : BilinQParam A Y X := q ^ p

/-- Pointwise evaluation of `frobAction`. -/
@[simp, grind =]
theorem frobAction_apply (p : ℕ) (q : BilinQParam A Y X) (y : Y) (x : X) :
    frobAction p q y x = (q y x) ^ p := BilinQParam.pow_apply q p y x

/-- `frobAction` fixes the trivial `q`-parameter `1`. -/
@[simp]
theorem frobAction_one (p : ℕ) : frobAction p (1 : BilinQParam A Y X) = 1 := one_pow p

/-- `frobAction` distributes over multiplication of `q`-parameters. -/
theorem frobAction_mul (p : ℕ) (q₁ q₂ : BilinQParam A Y X) :
    frobAction p (q₁ * q₂) = frobAction p q₁ * frobAction p q₂ := mul_pow q₁ q₂ p

/-- `frobAction` commutes with base change along morphisms in `ArtinLocalAlg W k`. -/
theorem frobAction_map (p : ℕ) {B : ArtinLocalAlg W k} (f : A ⟶ B) (q : BilinQParam A Y X) :
    frobAction p (q.map f) = (frobAction p q).map f := by
  ext y x
  simp only [frobAction_apply, BilinQParam.map_apply, map_pow]

/-- Iterating `frobAction p` `n` times raises `q` to the `p ^ n`-th power. -/
theorem frobAction_iterate (p n : ℕ) (q : BilinQParam A Y X) :
    (frobAction p)^[n] q = q ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frobAction, ← pow_mul, ← pow_succ]

/-- When `char k = p`, `q = 1` is the unique fixed point of `frobAction p`. -/
theorem frobAction_eq_self_iff (p : ℕ) [Fact p.Prime] [CharP k p] (q : BilinQParam A Y X) :
    frobAction p q = q ↔ q = 1 := by
  refine ⟨fun h ↦ BilinQParam.ext fun y x ↦ ?_, by rintro rfl; exact frobAction_one p⟩
  have hiter : ∀ n : ℕ, q ^ (p ^ n) = q := fun n ↦ by
    rw [← frobAction_iterate]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, h]
  obtain ⟨N, hN⟩ := exists_pow_prime_pow_eq_one_principalUnits p A
  have h1 : (q y x) ^ (p ^ N) = 1 := Subtype.ext <| by
    rw [Subgroup.coe_pow]
    exact hN N le_rfl (q y x).1 (q y x).2
  have hqN := congrArg (fun r : BilinQParam A Y X ↦ r y x) (hiter N)
  rw [BilinQParam.pow_apply, h1] at hqN
  exact hqN.symm

/-- Endomorphism lifting predicate: `(fY, fX)` lifts iff `q (fY y) x = q y (fX x)`. -/
def LiftsEndo (q : BilinQParam A Y X) (fY : Y →+ Y) (fX : X →+ X) : Prop :=
  ∀ y : Y, ∀ x : X, q (fY y) x = q y (fX x)

/-- Unfolding characterization of `LiftsEndo`. -/
theorem liftsEndo_def (q : BilinQParam A Y X) (fY : Y →+ Y) (fX : X →+ X) :
    LiftsEndo q fY fX ↔ ∀ y : Y, ∀ x : X, q (fY y) x = q y (fX x) := Iff.rfl

/-- Every endomorphism pair lifts to the canonical `q`-parameter `1`. -/
theorem liftsEndo_one (fY : Y →+ Y) (fX : X →+ X) :
    LiftsEndo (1 : BilinQParam A Y X) fY fX := fun _ _ ↦ rfl

/-- Base change preserves `LiftsEndo`. -/
theorem LiftsEndo.map {B : ArtinLocalAlg W k} {q : BilinQParam A Y X} {fY : Y →+ Y}
    {fX : X →+ X} (hq : LiftsEndo q fY fX) (φ : A ⟶ B) : LiftsEndo (q.map φ) fY fX := fun y x ↦ by
  simp only [BilinQParam.map_apply, hq y x]

/-- Pointwise multiplication preserves `LiftsEndo`. -/
theorem LiftsEndo.mul {q₁ q₂ : BilinQParam A Y X} {fY : Y →+ Y} {fX : X →+ X}
    (h₁ : LiftsEndo q₁ fY fX) (h₂ : LiftsEndo q₂ fY fX) : LiftsEndo (q₁ * q₂) fY fX := fun y x ↦ by
  simp only [BilinQParam.mul_apply, h₁ y x, h₂ y x]

/-- Lifting `(fX, fY)` to `q.transpose` is equivalent to lifting `(fY, fX)` to `q`. -/
theorem liftsEndo_transpose_iff (q : BilinQParam A Y X) (fY : Y →+ Y) (fX : X →+ X) :
    LiftsEndo q.transpose fX fY ↔ LiftsEndo q fY fX :=
  ⟨fun h y x ↦ by
    have hxy := h x y
    simp only [BilinQParam.transpose_apply] at hxy
    exact hxy.symm,
   fun h x y ↦ by
    simp only [BilinQParam.transpose_apply]
    exact (h y x).symm⟩

/-- `IsRMBalanced F q` holds iff multiplication by every `a : 𝓞 F` lifts to `q`. -/
theorem isRMBalanced_iff_liftsEndo (F : Type w) [Field F] [Module (𝓞 F) Y]
    [Module (𝓞 F) X] (q : BilinQParam A Y X) : IsRMBalanced F q ↔
      ∀ a : 𝓞 F, LiftsEndo q (DistribSMul.toAddMonoidHom Y a) (DistribSMul.toAddMonoidHom X a) :=
  Iff.rfl

/-- Lifting `(p • id, id)` to `q` is equivalent to `frobAction p q = q`. -/
theorem liftsEndo_pMul_id_iff_frobAction (p : ℕ) (q : BilinQParam A Y X) :
    LiftsEndo q (p • AddMonoidHom.id Y) (AddMonoidHom.id X) ↔ frobAction p q = q :=
  ⟨fun h ↦ BilinQParam.ext fun y x ↦ by simpa using h y x,
   fun h y x ↦ by simpa using congrArg (fun r : BilinQParam A Y X ↦ r y x) h⟩

end FrobAndLiftsAPI

/-- **Uniqueness of the Serre--Tate canonical lift (`q = 1`)**: `q = 1` is uniquely characterized by
lifting all endomorphisms, lifting all `𝓞 F`-endomorphisms against `0`, being fixed by Frobenius
`q ↦ q^p`, and lifting relative Frobenius `(p • id, id)`. -/
theorem canonicalLift_qEqOne_rmEndoLifting_iff (p : ℕ) [Fact p.Prime] [CharP k p]
    (F : Type w) [Field F] {A : ArtinLocalAlg W k} {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] [Module (𝓞 F) Y]
    (q : BilinQParam A Y X) :
    (q = 1 ↔ ∀ (fY : Y →+ Y) (fX : X →+ X), LiftsEndo q fY fX) ∧
      (q = 1 ↔ ∀ f : Y →+ Y, LiftsEndo q f 0) ∧
      (q = 1 ↔ ∀ f : Y →ₗ[𝓞 F] Y, LiftsEndo q f.toAddMonoidHom 0) ∧
      (q = 1 ↔ frobAction p q = q) ∧
      (q = 1 ↔ LiftsEndo q (p • AddMonoidHom.id Y) (AddMonoidHom.id X)) := by
  refine ⟨⟨by rintro rfl; exact fun _ _ ↦ liftsEndo_one _ _,
      fun h ↦ BilinQParam.ext fun y x ↦ by simpa using h (AddMonoidHom.id Y) 0 y x⟩,
    ⟨by rintro rfl; exact fun _ ↦ liftsEndo_one _ 0,
      fun h ↦ BilinQParam.ext fun y x ↦ by simpa using h (AddMonoidHom.id Y) y x⟩,
    ⟨by rintro rfl; exact fun _ ↦ liftsEndo_one _ 0,
      fun h ↦ BilinQParam.ext fun y x ↦ by simpa using h LinearMap.id y x⟩,
    (frobAction_eq_self_iff p q).symm,
    by rw [liftsEndo_pMul_id_iff_frobAction, frobAction_eq_self_iff]⟩

/-- For an `𝓞 F`-balanced `q`-parameter on `𝓞 F × 𝓞 F`, a pair `(fY, fX)` of `𝓞 F`-linear
endomorphisms lifts iff `q ((fY 1 - fX 1) * y) x = 1` for all `y, x : 𝓞 F`. -/
theorem liftsEndo_rmBalanced_ringOfIntegers_iff (F : Type w) [Field F]
    {A : ArtinLocalAlg W k} {q : BilinQParam A (𝓞 F) (𝓞 F)} (hq : IsRMBalanced F q)
    (fY fX : 𝓞 F →ₗ[𝓞 F] 𝓞 F) :
    LiftsEndo q fY.toAddMonoidHom fX.toAddMonoidHom ↔
      ∀ y x : 𝓞 F, q ((fY 1 - fX 1) * y) x = 1 := by
  have hdiff (y x : 𝓞 F) : q (fY y) x * (q y (fX x))⁻¹ = q ((fY 1 - fX 1) * y) x := by
    have hy : fY y = (fY 1) * y := by simpa [smul_eq_mul, mul_comm] using fY.map_smul y 1
    have hx : fX x = (fX 1) * x := by simpa [smul_eq_mul, mul_comm] using fX.map_smul x 1
    rw [hy, hx, ← smul_eq_mul (fX 1) x, ← hq (fX 1) y x, smul_eq_mul, ← q.map_neg_left,
      ← q.map_add_left, ← sub_eq_add_neg, sub_mul]
  refine ⟨fun h y x ↦ ?_, fun h y x ↦ eq_of_mul_inv_eq_one ((hdiff y x).trans (h y x))⟩
  have hyx : q (fY y) x = q y (fX x) := h y x
  rw [← hdiff y x, hyx, mul_inv_cancel]

/-- Under `serreTateBilinearQParamArtinEquiv`, lifting `(fY, fX)` is equivalent to compatibility
of all level-`n` Kummer classes. -/
theorem liftsEndo_artinEquiv_iff (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (A : ArtinLocalAlg W k) {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (ext : OrdinaryBarsottiTateExtension p A Y X) (fY : Y →+ Y) (fX : X →+ X) :
    LiftsEndo (serreTateBilinearQParamArtinEquiv p A Y X ext) fY fX ↔
      ∀ n y x, ext.kummerClass n (Submodule.Quotient.mk (fY y)) (Submodule.Quotient.mk x) =
        ext.kummerClass n (Submodule.Quotient.mk y) (Submodule.Quotient.mk (fX x)) :=
  ⟨fun h n y x ↦
    (serreTateBilinearQParamArtinEquiv_kummerClass_eq_iff p A ext (fY y) y x (fX x)).mp (h y x) n,
   fun h y x ↦
    (serreTateBilinearQParamArtinEquiv_kummerClass_eq_iff p A ext (fY y) y x (fX x)).mpr
      fun n ↦ h n y x⟩

end FrobeniusAndCanonicalLiftSection

/-! ### 3. Concrete Positive and Negative Witnesses over `dualNumbers (ZMod 3) (ZMod 3)` -/

section ConcreteWitnesses

private noncomputable def dualNumbersZMod3Unit :
    PrincipalUnits (ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)) :=
  Additive.toMul (principalUnitsDualNumbersAddEquiv.symm (1 : ZMod 3))

private theorem dualNumbersZMod3Unit_ne_one : dualNumbersZMod3Unit ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun u ↦ principalUnitsDualNumbersAddEquiv (Additive.ofMul u)) h
  change principalUnitsDualNumbersAddEquiv (principalUnitsDualNumbersAddEquiv.symm (1 : ZMod 3)) =
    principalUnitsDualNumbersAddEquiv (Additive.ofMul 1) at h1
  rw [AddEquiv.apply_symm_apply, ofMul_one, map_zero] at h1
  exact one_ne_zero h1

private theorem dualNumbersZMod3Unit_pow_three : dualNumbersZMod3Unit ^ 3 = 1 :=
  Additive.ofMul.injective <| by
    change (3 : ℕ) • principalUnitsDualNumbersAddEquiv.symm (1 : ZMod 3) = 0
    rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]

private def zpowBilinQParam {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]
    {A : ArtinLocalAlg W k} {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
    (u : PrincipalUnits A) (B : Y →+ X →+ ℤ) : BilinQParam A Y X where
  toFun y x := u ^ (B y x)
  map_add_left' _ _ _ := by simp only [map_add, AddMonoidHom.add_apply, zpow_add]
  map_add_right' _ _ _ := by simp only [map_add, zpow_add]

private theorem zpowBilinQParam_ne_one {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
    (B : Y →+ X →+ ℤ) {y₀ : Y} {x₀ : X} (h : B y₀ x₀ = 1) :
    zpowBilinQParam dualNumbersZMod3Unit B ≠ 1 := fun hq ↦ by
  have hyx := congrArg (fun r ↦ r y₀ x₀) hq
  change dualNumbersZMod3Unit ^ (B y₀ x₀) = 1 at hyx
  rw [h, zpow_one] at hyx
  exact dualNumbersZMod3Unit_ne_one hyx

private theorem frobAction_three_zpowBilinQParam {Y : Type w₁} {X : Type w₂} [AddCommGroup Y]
    [AddCommGroup X] (B : Y →+ X →+ ℤ) :
    frobAction 3 (zpowBilinQParam dualNumbersZMod3Unit B) = 1 := by
  ext y x
  rw [frobAction_apply, BilinQParam.one_apply]
  dsimp only [zpowBilinQParam]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    dualNumbersZMod3Unit_pow_three, one_zpow]

private noncomputable def witnessQInt :
    BilinQParam (ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)) ℤ ℤ :=
  zpowBilinQParam dualNumbersZMod3Unit (AddMonoidHom.mul (R := ℤ))

-- Witness of a nontrivial `q`-parameter (`q ≠ 1`) and matching extension over
-- `dualNumbers (ZMod 3) (ZMod 3)` killed by Frobenius `frobAction 3 q = 1 ≠ q`.
example :
    let A := ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)
    ∃ (q : BilinQParam A ℤ ℤ) (ext : OrdinaryBarsottiTateExtension 3 A ℤ ℤ),
      q ≠ 1 ∧ frobAction 3 q = 1 ∧ frobAction 3 q ≠ q ∧
        serreTateBilinearQParamArtinEquiv 3 A ℤ ℤ ext = q := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let A := ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)
  refine ⟨witnessQInt, (serreTateBilinearQParamArtinEquiv 3 A ℤ ℤ).symm witnessQInt,
    zpowBilinQParam_ne_one _ (y₀ := 1) (x₀ := 1) (mul_one 1),
    frobAction_three_zpowBilinQParam _, fun h ↦ ?_,
    (serreTateBilinearQParamArtinEquiv 3 A ℤ ℤ).apply_symm_apply _⟩
  have h11 := congrArg (fun r : BilinQParam A ℤ ℤ ↦ r 1 1) h
  rw [frobAction_apply] at h11
  dsimp only [witnessQInt, zpowBilinQParam] at h11
  simp only [AddMonoidHom.mul_apply, mul_one, zpow_one] at h11
  rw [dualNumbersZMod3Unit_pow_three] at h11
  exact dualNumbersZMod3Unit_ne_one h11.symm

-- Witnesses distinguishing polarization-symmetric from non-symmetric `q`-parameters on `ℤ × ℤ`.
example :
    let A := ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)
    ∃ (qSym qAsym : BilinQParam A (ℤ × ℤ) (ℤ × ℤ)),
      qSym ≠ 1 ∧ IsPolarizationSymmetric (AddMonoidHom.id (ℤ × ℤ)) qSym ∧
        ¬ IsPolarizationSymmetric (AddMonoidHom.id (ℤ × ℤ)) qAsym := by
  let Bsym : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ :=
    ⟨⟨fun y ↦ ⟨⟨fun x ↦ y.1 * x.1 + y.2 * x.2, by simp⟩,
        fun _ _ ↦ by dsimp only; simp only [Prod.fst_add, Prod.snd_add]; ring⟩,
      AddMonoidHom.ext fun _ ↦ by simp⟩,
      fun y₁ y₂ ↦ AddMonoidHom.ext fun x ↦ by
        change (y₁ + y₂).1 * x.1 + (y₁ + y₂).2 * x.2 =
          (y₁.1 * x.1 + y₁.2 * x.2) + (y₂.1 * x.1 + y₂.2 * x.2)
        simp only [Prod.fst_add, Prod.snd_add]
        ring⟩
  let Basym : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ :=
    ⟨⟨fun y ↦ ⟨⟨fun x ↦ y.1 * x.2, by simp⟩,
        fun _ _ ↦ by dsimp only; simp only [Prod.snd_add]; ring⟩,
      AddMonoidHom.ext fun _ ↦ by simp⟩,
      fun y₁ y₂ ↦ AddMonoidHom.ext fun x ↦ by
        change (y₁ + y₂).1 * x.2 = y₁.1 * x.2 + y₂.1 * x.2
        simp only [Prod.fst_add]
        ring⟩
  refine ⟨zpowBilinQParam dualNumbersZMod3Unit Bsym, zpowBilinQParam dualNumbersZMod3Unit Basym,
    zpowBilinQParam_ne_one Bsym (y₀ := (1, 0)) (x₀ := (1, 0)) (by simp [Bsym]),
    fun y₁ y₂ ↦ by
      dsimp only [zpowBilinQParam, Bsym]
      simp only [AddMonoidHom.id_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1
      ring,
    fun h ↦ ?_⟩
  have h01 := h (1, 0) (0, 1)
  dsimp only [zpowBilinQParam, Basym] at h01
  simp only [AddMonoidHom.id_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_one, mul_zero,
    zpow_one, zpow_zero] at h01
  exact dualNumbersZMod3Unit_ne_one h01

-- Witnesses showing an endomorphism lifting vs failing to lift on a nontrivial `q`-parameter.
example :
    let A := ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)
    ∃ q : BilinQParam A ℤ ℤ, q ≠ 1 ∧
      LiftsEndo q ((2 : ℤ) • AddMonoidHom.id ℤ) ((2 : ℤ) • AddMonoidHom.id ℤ) ∧
      ¬ LiftsEndo q ((2 : ℤ) • AddMonoidHom.id ℤ) (AddMonoidHom.id ℤ) := by
  refine ⟨witnessQInt, zpowBilinQParam_ne_one _ (y₀ := 1) (x₀ := 1) (mul_one 1),
    fun y x ↦ by
      dsimp only [witnessQInt, zpowBilinQParam]
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, AddMonoidHom.mul_apply,
        smul_eq_mul]
      congr 1
      ring,
    fun h ↦ ?_⟩
  have h11 := h 1 1
  dsimp only [witnessQInt, zpowBilinQParam] at h11
  simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, AddMonoidHom.mul_apply, smul_eq_mul,
    mul_one] at h11
  have h2 := congrArg (fun u ↦ principalUnitsDualNumbersAddEquiv (Additive.ofMul u)) h11
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_one, ofMul_pow, map_nsmul] at h2
  dsimp only [dualNumbersZMod3Unit] at h2
  rw [ofMul_toMul, AddEquiv.apply_symm_apply] at h2
  have hsub : (2 : ℕ) • (1 : ZMod 3) - (1 : ZMod 3) = 0 := sub_eq_zero.mpr h2
  rw [nsmul_one] at hsub
  have h10 : (1 : ZMod 3) = 0 := (by ring : (1 : ZMod 3) = (2 : ZMod 3) - 1).trans hsub
  exact one_ne_zero h10

-- Witness of a nontrivial `ℚ`-balanced RM `q`-parameter killed by Frobenius (`q^3 = 1 ≠ q`).
example :
    let A := ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)
    ∃ q : BilinQParam A (𝓞 ℚ) (𝓞 ℚ), IsRMBalanced ℚ q ∧ q ≠ 1 ∧ frobAction 3 q = 1 := by
  let e := Rat.ringOfIntegersEquiv
  let B : 𝓞 ℚ →+ 𝓞 ℚ →+ ℤ :=
    ⟨⟨fun y ↦ ⟨⟨fun x ↦ e y * e x, by simp⟩, fun _ _ ↦ by simp only [map_add, mul_add]⟩,
      AddMonoidHom.ext fun _ ↦ by simp⟩,
      fun y₁ y₂ ↦ AddMonoidHom.ext fun x ↦ by
        change e (y₁ + y₂) * e x = e y₁ * e x + e y₂ * e x
        rw [map_add, add_mul]⟩
  refine ⟨zpowBilinQParam dualNumbersZMod3Unit B, fun a y x ↦ ?_,
    zpowBilinQParam_ne_one B (y₀ := 1) (x₀ := 1) (by change e 1 * e 1 = 1; simp),
    frobAction_three_zpowBilinQParam B⟩
  dsimp only [zpowBilinQParam, B]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul, map_mul]
  congr 1
  ring

end ConcreteWitnesses

end PaperLib.AlgebraicGeometry.Deformation
