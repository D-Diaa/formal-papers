/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
public import TauCeti.AlgebraicGeometry.Curves.AffineCover
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurveEvalKernel
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurvePowerBundle
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.DeterminantalLocus
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FlagBundleVanish
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ProjBundlePush
public import PaperLib.AlgebraicGeometry.Curves.BrillNoether

/-!
# Determinantal Nonvanishing Locus of the Brill–Noether Evaluation Map

Assuming that the Brill–Noether locus $W^r_d(C)$ is empty on a smooth proper curve $C$ over an
algebraically closed field $k$ of genus $g \ge 1$, where $d = (2g - 1) + n - f$, this module proves
that the Brill–Noether evaluation morphism `brillEvalHom : E₀ᵛ ⟶ F₀` on $C^n$ satisfies
`HasKerDimIdealTop (brillEvalHom ...) (r + 1)`.

## Structure of the proof

1. **Fiber base change on `C^n`**: over any affine open `W ⊆ C^n` and any `k`-point
   `yW : Spec k ⟶ W` with fiber `C ⟶ C^{n+1}`, the vanishing `H¹(π⁻¹ W, 𝒫_n) = 0` and flatness
   of `𝒫_n` over `W` let `bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one`
   identify the base change of `brillEvalRaw` at `yW` with multi-point evaluation on the fiber
   line bundle `𝒫_n|_{{y} × C}` of degree `(2g - 1) + n`.
2. **Nullstellensatz conclusion**: if the `(r + 1)`-kernel-dimension ideal of `brillEvalHom` on a
   trivializing affine open `W` were proper, it would lie in a maximal ideal `𝔪`, whose `k`-point
   fiber would produce an invertible sheaf `L = 𝒫_n|_{{y} × C}(-∑ R_i)` of degree `d` with
   `h⁰(C, L) ≥ r + 1`, contradicting `W^r_d(C) = ∅`.

## Main declarations

- `fiberSection`, `fiberSection_comp_fst`, `fiberSection_comp_snd`,
  `comp_insertPointLast_eq_comp_fiberSection`, `isPullback_fiberSection`: fiber inclusion
  `i_y : C ⟶ C^{n+1}` over a `k`-point `y : Spec k ⟶ C^n` and its Cartesian square.
- `eulerDegree_pullback_poincareStep`, `eulerDegree_pullback_poincareSheaf`: fiberwise Euler degree
  `(2g - 1) + m` and `(2g - 1) + n` of the Poincaré tower.
- `nonempty_linearEquiv_ker_brillEvalRaw_baseChange`: base-change identification of the kernel of
  `brillEvalRaw` at `yW` with the kernel of `multiPointEvalLinear` on `i_y^* 𝒫_n`.
- `hasKerDimIdealTop_brillEvalHom_of_not_exists_inBrillNoetherLocus`: main determinantal
  nonvanishing theorem for `brillEvalHom` when $W^r_d(C) = \emptyset$.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TensorProduct
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerEuler
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerEuler.CurveLineBundleSpec
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerBundle
open AlgebraicGeometry.BrillNoetherModuli.CurveEvalKernel
open AlgebraicGeometry.BrillNoetherModuli.FlagBundleVanish
open AlgebraicGeometry.BrillNoetherModuli.ProjBundlePush
open scoped PaperLib.AlgebraicGeometry.Curves

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

universe u

namespace AlgebraicGeometry.BrillNoetherModuli.CurvePowerLocus

/-- A commutative square of `K`-linear maps whose vertical arrows are linear equivalences
induces a linear equivalence between the kernels. -/
private def kerEquivOfSquare {K : Type u} [Field K]
    {A B C D : Type u} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    {f : A →ₗ[K] B} {g : C →ₗ[K] D} (eSrc : A ≃ₗ[K] C) (eTgt : B ≃ₗ[K] D)
    (hcomm : eTgt.toLinearMap.comp f = g.comp eSrc.toLinearMap) :
    LinearMap.ker f ≃ₗ[K] LinearMap.ker g :=
  { toFun := fun ⟨x, hx⟩ ↦ ⟨eSrc x, by
      rw [LinearMap.mem_ker] at hx ⊢
      have h := congrArg (fun u ↦ u x) hcomm
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
      rw [← h, hx, map_zero]⟩
    invFun := fun ⟨y, hy⟩ ↦ ⟨eSrc.symm y, by
      rw [LinearMap.mem_ker] at hy ⊢
      apply eTgt.injective
      have h := congrArg (fun u ↦ u (eSrc.symm y)) hcomm
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply] at h
      rw [h, hy, map_zero]⟩
    left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eSrc.symm_apply_apply x)
    right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (eSrc.apply_symm_apply y)
    map_add' := fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext (map_add eSrc a b)
    map_smul' := fun c ⟨a, _⟩ ↦ Subtype.ext (_root_.map_smul eSrc c a) }

/-- Base change preserves kernel equivalence under conjugation by `R`-linear equivalences. -/
private def kerEquivOfConjBaseChange {R : Type u} [CommRing R] {K : Type u} [Field K]
    [Algebra R K] {A B C D : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (φ : A →ₗ[R] B) (ψ : C →ₗ[R] D) (e1 : A ≃ₗ[R] C) (e2 : D ≃ₗ[R] B)
    (hconj : φ = e2.toLinearMap.comp (ψ.comp e1.toLinearMap)) :
    LinearMap.ker (φ.baseChange K) ≃ₗ[K] LinearMap.ker (ψ.baseChange K) :=
  kerEquivOfSquare (e1.baseChange R K A C) (e2.symm.baseChange R K B D) (by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c v
    simp [LinearMap.baseChange_tmul, hconj])

/-! ### Section 1: Fiber Base Change of `brillEvalRaw` at a `k`-Point of `C^n` -/

section FiberBaseChange

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The fiber inclusion `i_y : C ⟶ C^{n+1}` over a `k`-point `y : Spec k ⟶ C^n`. -/
def fiberSection (C : RegularProperCurveCat k) (n : ℕ)
    (y : Spec (.of k) ⟶ curvePower k C.toScheme n)
    (hy : y ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    C.toScheme ⟶ curvePower k C.toScheme (n + 1) :=
  pullback.lift ((C.toScheme ↘ Spec (.of k)) ≫ y) (𝟙 C.toScheme)
    (by
      change ((C.toScheme ↘ Spec (.of k)) ≫ y) ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) =
        𝟙 C.toScheme ≫ (C.toScheme ↘ Spec (.of k))
      rw [Category.assoc, hy, Category.comp_id, Category.id_comp])

omit [IsAlgClosed k] in
/-- Composing `fiberSection C n y hy` with the first projection `curvePowerFst` yields the constant
map to `y`. -/
@[simp]
lemma fiberSection_comp_fst (C : RegularProperCurveCat k) (n : ℕ)
    (y : Spec (.of k) ⟶ curvePower k C.toScheme n)
    (hy : y ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    fiberSection C n y hy ≫ curvePowerFst k C.toScheme n =
      (C.toScheme ↘ Spec (.of k)) ≫ y :=
  pullback.lift_fst _ _ _

omit [IsAlgClosed k] in
/-- Composing `fiberSection C n y hy` with the second projection `curvePowerSnd` is the identity
on `C`. -/
@[simp]
lemma fiberSection_comp_snd (C : RegularProperCurveCat k) (n : ℕ)
    (y : Spec (.of k) ⟶ curvePower k C.toScheme n)
    (hy : y ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    fiberSection C n y hy ≫ curvePowerSnd k C.toScheme n = 𝟙 C.toScheme :=
  pullback.lift_snd _ _ _

omit [IsAlgClosed k] in
/-- Composing `y` with `insertPointLast P` equals composing `P` with `fiberSection y`. -/
lemma comp_insertPointLast_eq_comp_fiberSection (C : RegularProperCurveCat k) (n : ℕ)
    (y : Spec (.of k) ⟶ curvePower k C.toScheme n)
    (hy : y ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (P : Spec (.of k) ⟶ C.toScheme)
    (hP : P ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    y ≫ insertPointLast C.toScheme n P hP = P ≫ fiberSection C n y hy := by
  apply pullback.hom_ext
  · change y ≫ insertPointLast C.toScheme n P hP ≫ curvePowerFst k C.toScheme n =
      P ≫ fiberSection C n y hy ≫ curvePowerFst k C.toScheme n
    rw [insertPointLast_comp_fst, fiberSection_comp_fst, Category.comp_id,
      ← Category.assoc, hP, Category.id_comp]
  · change y ≫ insertPointLast C.toScheme n P hP ≫ curvePowerSnd k C.toScheme n =
      P ≫ fiberSection C n y hy ≫ curvePowerSnd k C.toScheme n
    rw [fiberSection_comp_snd, Category.comp_id]
    have hproj : insertPointLast C.toScheme n P hP ≫ curvePowerSnd k C.toScheme n =
        (curvePower k C.toScheme n ↘ Spec (.of k)) ≫ P := by
      rw [insertPointLast_def, ← curvePowerProj_last]
      exact insertPoint_proj_self k C.toScheme (Fin.last n) P hP
    rw [hproj, ← Category.assoc, hy, Category.id_comp]

omit [IsAlgClosed k] in
/-- The fiber inclusion `i_y : C ⟶ C^{n+1}` fits into a Cartesian square over `y : Spec k ⟶ C^n`. -/
lemma isPullback_fiberSection (C : RegularProperCurveCat k) (n : ℕ)
    (y : Spec (.of k) ⟶ curvePower k C.toScheme n)
    (hy : y ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    IsPullback (fiberSection C n y hy) (C.toScheme ↘ Spec (.of k))
      (curvePowerFst k C.toScheme n) y := by
  have hcond : curvePowerSnd k C.toScheme n ≫ (C.toScheme ↘ Spec (.of k)) =
      curvePowerFst k C.toScheme n ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) :=
    (curvePowerSnd_over k C.toScheme n).trans (curvePowerFst_over k C.toScheme n).symm
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (fiberSection_comp_fst C n y hy)
    (fun s ↦ s.fst ≫ curvePowerSnd k C.toScheme n)
    (fun s ↦ by
      apply pullback.hom_ext
      · change (s.fst ≫ curvePowerSnd k C.toScheme n) ≫
            fiberSection C n y hy ≫ curvePowerFst k C.toScheme n =
            s.fst ≫ curvePowerFst k C.toScheme n
        rw [fiberSection_comp_fst, ← Category.assoc, Category.assoc s.fst,
          hcond, ← Category.assoc s.fst, s.condition, Category.assoc s.snd, hy, Category.comp_id]
      · change (s.fst ≫ curvePowerSnd k C.toScheme n) ≫
            fiberSection C n y hy ≫ curvePowerSnd k C.toScheme n =
            s.fst ≫ curvePowerSnd k C.toScheme n
        rw [fiberSection_comp_snd, Category.comp_id])
    (fun s ↦ by
      rw [Category.assoc, hcond, ← Category.assoc, s.condition, Category.assoc, hy,
        Category.comp_id])
    (fun s m hm1 _ ↦ by
      have hm1' : m ≫ fiberSection C n y hy = s.fst := hm1
      rw [← Category.comp_id m, ← fiberSection_comp_snd C n y hy, ← Category.assoc, hm1']))

/-- Euler degree of the restriction of `poincareStep m` to the fiber `C × {y}` is `(2g - 1) + m`. -/
lemma eulerDegree_pullback_poincareStep (C : RegularProperCurveCat k) (n : ℕ)
    (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (y : Spec (.of k) ⟶ curvePower k C.toScheme n)
    (hy : y ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    ∀ m : ℕ, (hm : m ≤ n) →
      ((InvertibleSheaf.pullback (fiberSection C n y hy)).obj
        (poincareStep C n P₀ hP₀ m hm)).eulerDegree k =
      (2 * (C.toScheme.genus k : ℤ) - 1) + (m : ℤ)
  | 0, _ => by
      have := smoothOfRelativeDimension_regularProperCurve C
      rw [← LineBundleClass.eulerDegree_mk, poincareStep_zero, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, fiberSection_comp_snd,
        LineBundleClass.pullback_id, LineBundleClass.eulerDegree_mk,
        eulerDegree_baseDegreeSheaf C hg P₀ hP₀, Nat.cast_zero, add_zero]
  | m + 1, hm => by
      have := smoothOfRelativeDimension_regularProperCurve C
      let idx : Fin n := ⟨m, hm⟩
      let ym : Spec (.of k) ⟶ C.toScheme := y ≫ curvePowerProj k C.toScheme idx
      have hym : ym ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
        dsimp only [ym]
        rw [Category.assoc, curvePowerProj_over, hy]
      have hpair : fiberSection C n y hy ≫
            curvePowerPair k C.toScheme idx.castSucc (Fin.last n) =
          constLeftSection k C.toScheme ym hym := by
        apply pullback.hom_ext
        · rw [Category.assoc, curvePowerPair_fst, curvePowerProj_castSucc,
            ← Category.assoc, fiberSection_comp_fst, Category.assoc]
          exact (pullback.lift_fst _ _ _).symm
        · rw [Category.assoc, curvePowerPair_snd, curvePowerProj_last, fiberSection_comp_snd]
          exact (pullback.lift_snd _ _ _).symm
      rw [← LineBundleClass.eulerDegree_mk, poincareStep_succ, ← LineBundleClass.pullback_mk,
        LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullbackHom_apply, map_mul,
        LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
        LineBundleClass.eulerDegree_mul_of_smooth,
        LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk,
        eulerDegree_pullback_poincareStep C n hg P₀ hP₀ y hy m (Nat.le_of_succ_le hm),
        mk_diagInvSheaf, LineBundleClass.pullback_comp, hpair,
        pullback_constLeftSection_diagCLineBundleClass,
        eulerDegree_pointLineBundleClass_of_smooth]
      omega

/-- Euler degree of the restriction of `poincareSheaf` to the fiber `C × {y}` is `(2g - 1) + n`. -/
lemma eulerDegree_pullback_poincareSheaf (C : RegularProperCurveCat k) (n : ℕ)
    (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (y : Spec (.of k) ⟶ curvePower k C.toScheme n)
    (hy : y ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    ((InvertibleSheaf.pullback (fiberSection C n y hy)).obj
      (poincareSheaf C n P₀ hP₀)).eulerDegree k =
    (2 * (C.toScheme.genus k : ℤ) - 1) + (n : ℤ) := by
  rw [poincareSheaf_def]
  exact eulerDegree_pullback_poincareStep C n hg P₀ hP₀ y hy n le_rfl

/-- For a flat scheme `Z` over `Spec R` and an invertible sheaf `M` on `Z`, every stalk of `M`
is a flat `R`-module. -/
private lemma flat_stalk_of_flat_over_spec {R : Type u} [CommRing R]
    {Z : Scheme.{u}} [Z.Over (Spec (.of R))] [Flat (Z ↘ Spec (.of R))]
    (M : InvertibleSheaf Z) (x : Z) :
    Module.Flat R (M.obj.presheaf.stalk x) := by
  let f : Z ⟶ Spec (.of R) := Z ↘ Spec (.of R)
  have h1 : ((f.stalkMap x).hom).Flat := Flat.stalkMap f x
  let z : Spec (.of R) := f x
  let zP : PrimeSpectrum R := z
  have hspec : (Spec (.of R) ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) := by
    rw [specOverSpec_over, Algebra.algebraMap_self]
    exact Spec.map_id _
  have h2 : ((Spec (.of R)).baseRingToStalk R z).Flat := by
    have hto : (Spec (.of R)).baseRingToStalk R z = (StructureSheaf.toStalk R zP).hom := by
      ext r
      rw [Scheme.baseRingToStalk_apply, baseRingToGlobalSections_apply, hspec,
        Scheme.Hom.id_appTop, ConcreteCategory.id_apply]
      rfl
    rw [hto]
    exact @IsLocalization.flat R ((Spec (.of R)).presheaf.stalk z) _ _
      (StructureSheaf.stalkAlgebra R zP) zP.asIdeal.primeCompl
      (StructureSheaf.IsLocalization.to_stalk R zP)
  have hcomp : Z.baseRingToStalk R x = (f.stalkMap x).hom.comp
      ((Spec (.of R)).baseRingToStalk R z) := by
    ext r
    rw [Scheme.baseRingToStalk_apply, RingHom.comp_apply, Scheme.baseRingToStalk_apply,
      baseRingToGlobalSections_apply, baseRingToGlobalSections_apply, hspec,
      Scheme.Hom.id_appTop, ConcreteCategory.id_apply]
    have hg := Scheme.Hom.germ_stalkMap f ⊤ x trivial
    have hga := congrArg
      (fun φ : Γ(Spec (.of R), ⊤) ⟶ Z.presheaf.stalk x ↦ φ ((Scheme.ΓSpecIso (.of R)).inv r)) hg
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hga
    exact hga.symm
  have hflatStalk : Module.Flat R (Z.presheaf.stalk x) := by
    have hcompFlat : (Z.baseRingToStalk R x).Flat := hcomp ▸ h2.comp h1
    exact hcompFlat
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z M.obj := M.property
  let e := (Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible M.obj x).some
  exact Module.Flat.of_linearEquiv (e.restrictScalars R).symm

/-- On an affine open `W ⊆ X` viewed as a scheme over `Spec Γ(X, W)`, the open immersion
`W.ι : W ⟶ X` agrees on `Γ(X, W)` with `baseRingToGlobalSections`. -/
private lemma appLE_ι_eq_baseRingToGlobalSections {X : Scheme.{u}} (W : X.Opens)
    (hW : IsAffineOpen W) (r : Γ(X, W)) :
    let _ : W.toScheme.Over (Spec (.of Γ(X, W))) := ⟨hW.isoSpec.hom⟩
    W.ι.appLE W ⊤ W.ι_preimage_self.ge r =
      baseRingToGlobalSections Γ(X, W) W.toScheme r := by
  intro _
  rw [baseRingToGlobalSections_apply]
  change W.ι.appLE W ⊤ W.ι_preimage_self.ge r =
    ((Scheme.ΓSpecIso Γ(X, W)).inv ≫ hW.isoSpec.hom.appTop) r
  rw [hW.isoSpec_hom_appTop, Iso.inv_hom_id_assoc, Scheme.Opens.ι_appLE,
    Scheme.Opens.topIso_inv]
  exact congrArg (fun f ↦ X.presheaf.map f r) (Subsingleton.elim _ _)

omit [IsAlgClosed k] in
/-- The fiber section `i_y : C ⟶ C^{n+1}` over a `k`-point `yW : Spec k ⟶ W` lands inside
`V = π⁻¹ W`. -/
private lemma fiberSection_le_preimage (C : RegularProperCurveCat k) (n : ℕ)
    (W : (curvePower k C.toScheme n).Opens) (yW : Spec (.of k) ⟶ W.toScheme)
    (hyW : yW ≫ W.ι ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    let y : Spec (.of k) ⟶ curvePower k C.toScheme n := yW ≫ W.ι
    let hy : y ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
      simpa [y] using hyW
    ⊤ ≤ (fiberSection C n y hy) ⁻¹ᵁ (curvePowerFst k C.toScheme n ⁻¹ᵁ W) := by
  intro y hy z _
  change (curvePowerFst k C.toScheme n) ((fiberSection C n y hy) z) ∈ W.carrier
  have hcomp : (curvePowerFst k C.toScheme n) ((fiberSection C n y hy) z) =
      (fiberSection C n y hy ≫ curvePowerFst k C.toScheme n) z := rfl
  rw [hcomp, fiberSection_comp_fst]
  have hr := Set.mem_range_self (f := W.ι.base) (yW ((C.toScheme ↘ Spec (.of k)) z))
  rwa [show Set.range W.ι.base = W.carrier from
    congrArg TopologicalSpace.Opens.carrier W.opensRange_ι] at hr

/-- Source base-change equivalence `k ⊗_{Γ(X,W)} Γ(π_* 𝒫_n, W) ≃ₗ[k] H⁰(C, i_y^* 𝒫_n)`
together with its explicit action on `1 ⊗ₜ s`. -/
private lemma exists_sourceBaseChangeEquiv
    (C : RegularProperCurveCat k) (n : ℕ) (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (W : (curvePower k C.toScheme n).Opens) (hW : IsAffineOpen W)
    (yW : Spec (.of k) ⟶ W.toScheme)
    (hyW : yW ≫ W.ι ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    [Algebra Γ(curvePower k C.toScheme n, W) k]
    (hρSpec : Spec.map (CommRingCat.ofHom (algebraMap Γ(curvePower k C.toScheme n, W) k)) =
      yW ≫ hW.isoSpec.hom) :
    let i_y := fiberSection C n (yW ≫ W.ι) (by simpa using hyW)
    let My := (InvertibleSheaf.pullback i_y).obj (poincareSheaf C n P₀ hP₀)
    ∃ eSrc : k ⊗[Γ(curvePower k C.toScheme n, W)]
        Γ((poincarePushforward C n hg P₀ hP₀).obj, W) ≃ₗ[k] Cohomology My.obj 0,
      ∀ s : Γ((poincarePushforward C n hg P₀ hP₀).obj, W),
        cohomologyZeroEquiv My.obj (eSrc ((1 : k) ⊗ₜ[Γ(curvePower k C.toScheme n, W)] s)) =
          (eqToIso (InvertibleSheaf.pullback_obj_obj i_y
              (poincareSheaf C n P₀ hP₀)).symm).hom.app ⊤
            (i_y.pullbackSectionsLE (poincareSheaf C n P₀ hP₀).obj
              (curvePowerFst k C.toScheme n ⁻¹ᵁ W) ⊤
              (fiberSection_le_preimage C n W yW hyW) s) := by
  have hSmooth := smoothOfRelativeDimension_regularProperCurve C
  have _ : Smooth (C.toScheme ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  intro i_y My
  let X := curvePower k C.toScheme n
  let y : Spec (.of k) ⟶ X := yW ≫ W.ι
  let hy : y ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by simpa [y] using hyW
  let M := poincareSheaf C n P₀ hP₀
  let Y := curvePower k C.toScheme (n + 1)
  let π : Y ⟶ X := curvePowerFst k C.toScheme n
  let q : Y ⟶ C.toScheme := curvePowerSnd k C.toScheme n
  let V : Y.Opens := π ⁻¹ᵁ W
  let πW : V.toScheme ⟶ W.toScheme := π ∣_ W
  let _ : V.toScheme.Over (Spec (.of Γ(X, W))) := ⟨πW ≫ hW.isoSpec.hom⟩
  let _ : W.toScheme.Over (Spec (.of Γ(X, W))) := ⟨hW.isoSpec.hom⟩
  have _ : IsIso (W.toScheme ↘ Spec (.of Γ(X, W))) :=
    show IsIso hW.isoSpec.hom from inferInstance
  -- Fiber morphism `g_y : C ⟶ V.toScheme`.
  have hi_ySub' : Set.range i_y.base ⊆ Set.range V.ι.base := by
    rw [show Set.range V.ι.base = V.carrier from
      congrArg TopologicalSpace.Opens.carrier V.opensRange_ι]
    rintro _ ⟨z, rfl⟩
    exact fiberSection_le_preimage C n W yW hyW (Set.mem_univ z)
  let g_y : C.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι i_y hi_ySub'
  have hg_yι : g_y ≫ V.ι = i_y := IsOpenImmersion.lift_fac V.ι i_y hi_ySub'
  have hg_yπW : g_y ≫ πW = (C.toScheme ↘ Spec (.of k)) ≫ yW := by
    rw [← cancel_mono W.ι, Category.assoc, Category.assoc]
    have hmr : πW ≫ W.ι = V.ι ≫ π := morphismRestrict_ι π W
    rw [hmr, ← Category.assoc, hg_yι, fiberSection_comp_fst]
  -- Cartesian square `H_y : C ⟶ V.toScheme` over `Spec k ⟶ Spec Γ(X, W)`.
  have hPbRes : IsPullback V.ι πW π W.ι := (isPullback_morphismRestrict π W).flip
  have hPbOuter : IsPullback (g_y ≫ V.ι) (C.toScheme ↘ Spec (.of k)) π (yW ≫ W.ι) := by
    rw [hg_yι]
    exact isPullback_fiberSection C n y hy
  have hPbMid : IsPullback g_y (C.toScheme ↘ Spec (.of k)) πW yW :=
    IsPullback.of_right hPbOuter (by simp [hg_yπW]) hPbRes
  have hHy : IsPullback g_y (C.toScheme ↘ Spec (.of k))
      (V.toScheme ↘ Spec (.of Γ(X, W)))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) k))) := by
    have hSq : IsPullback yW (𝟙 (Spec (.of k))) (W.toScheme ↘ Spec (.of Γ(X, W)))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) k))) :=
      IsPullback.of_vert_isIso ⟨by rw [Category.id_comp]; exact hρSpec.symm⟩
    have h1 := hPbMid.paste_vert hSq
    rw [Category.comp_id] at h1
    exact h1
  -- Set up `M_W = V.ι^* M` on `V.toScheme`.
  let M_W : InvertibleSheaf V.toScheme := (InvertibleSheaf.pullback V.ι).obj M
  have _ : Flat π :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  have _ : Flat πW := MorphismProperty.of_isPullback hPbRes inferInstance
  have _ : Flat (V.toScheme ↘ Spec (.of Γ(X, W))) := by
    change Flat (πW ≫ hW.isoSpec.hom)
    infer_instance
  obtain ⟨U₁, U₂, hU₁, hU₂, hU₁₂⟩ := C.toScheme.exists_two_affine_opens_of_smooth (k := k)
  have hUinter : IsAffineOpen (U₁ ⊓ U₂) :=
    isAffineHom_diagonal_iff.mp
      (inferInstance : IsAffineHom (pullback.diagonal (C.toScheme ↘ Spec (.of k))))
      ⊤ (isAffineOpen_top _) U₁ (by simp) U₂ (by simp) hU₁ hU₂
  let pC : V.toScheme ⟶ C.toScheme := V.ι ≫ q
  have hPbVC : IsPullback πW pC (W.ι ≫ (X ↘ Spec (.of k))) (C.toScheme ↘ Spec (.of k)) :=
    hPbRes.flip.paste_vert (IsPullback.of_hasPullback _ _)
  have hAffWSpec : IsAffineHom (W.ι ≫ (X ↘ Spec (.of k))) := by
    have _ : IsAffine W.toScheme := hW
    infer_instance
  have _ : IsAffineHom pC := MorphismProperty.of_isPullback hPbVC hAffWSpec
  let U₁' : V.toScheme.Opens := pC ⁻¹ᵁ U₁
  let U₂' : V.toScheme.Opens := pC ⁻¹ᵁ U₂
  have hU₁' : IsAffineOpen U₁' := hU₁.preimage pC
  have hU₂' : IsAffineOpen U₂' := hU₂.preimage pC
  have hInter' : IsAffineOpen (U₁' ⊓ U₂') := hUinter.preimage pC
  have hCov' : U₁' ⊔ U₂' = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hU₁₂, Scheme.Hom.preimage_top]
  have hFlatInter : Module.Flat Γ(X, W)
      (((Scheme.Modules.sectionsBasePresheafFunctor Γ(X, W)).obj M_W.obj).obj (op (U₁' ⊓ U₂'))) :=
    Scheme.Modules.flat_sections_of_flat_stalk Γ(X, W) M_W.obj hInter'
      fun z ↦ flat_stalk_of_flat_over_spec M_W z.1
  have hSubH1 : Subsingleton (Cohomology M_W.obj 1) := by
    have hV : V.ι.opensRange = V := Scheme.Opens.opensRange_ι V
    have hvan := (poincareStep_vanishing_and_filtration C n hg P₀ hP₀ n le_rfl).1 W hW 0
    rw [← poincareSheaf_def] at hvan
    have hres : Subsingleton (Cohomology (M.obj.restrict V.ι) 1) :=
      (Scheme.Modules.cohomologyOnOpensRangeIso V.ι M.obj 1).addCommGroupIsoToAddEquiv.toEquiv
        |>.subsingleton_congr.mp (hV.symm ▸ hvan)
    exact ((cohomologyFunctor V.toScheme 1).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app M.obj ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj V.ι M).symm)).addCommGroupIsoToAddEquiv.toEquiv
        |>.subsingleton_congr.mp hres
  have hBC :=
    TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one
      hHy M_W.obj hU₁' hU₂' hInter' hCov'
  let eBC : k ⊗[Γ(X, W)] Cohomology M_W.obj 0 ≃ₗ[k]
      Cohomology ((Scheme.Modules.pullback g_y).obj M_W.obj) 0 :=
    LinearEquiv.ofBijective (cohomologyBaseChange hHy M_W.obj 0) hBC
  have hactW : ∀ r : Γ(X, W), W.ι.appLE W ⊤ W.ι_preimage_self.ge r =
      baseRingToGlobalSections Γ(X, W) W.toScheme r :=
    appLE_ι_eq_baseRingToGlobalSections W hW
  have hbijV := Scheme.Modules.bijective_pullbackSectionsLE_ι M.obj V ⊤ rfl
  let ePull : (Scheme.Modules.pullback V.ι).obj M.obj ≅ M_W.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj V.ι M).symm
  let eΓV : Γ((poincarePushforward C n hg P₀ hP₀).obj, W) ≃ₗ[Γ(X, W)] Cohomology M_W.obj 0 := by
    let toF : Γ((poincarePushforward C n hg P₀ hP₀).obj, W) →ₗ[Γ(X, W)] Cohomology M_W.obj 0 :=
      { toFun := fun s ↦ (cohomologyZeroBaseLinearEquiv Γ(X, W) V.toScheme M_W.obj).symm
          (ePull.hom.app ⊤ (V.ι.pullbackSectionsLE M.obj V ⊤ V.ι_preimage_self.ge s))
        map_add' := fun a b ↦ by
          let aV : Γ(M.obj, V) := a
          let bV : Γ(M.obj, V) := b
          change (cohomologyZeroBaseLinearEquiv Γ(X, W) V.toScheme M_W.obj).symm
            (ePull.hom.app ⊤ (V.ι.pullbackSectionsLE M.obj V ⊤ V.ι_preimage_self.ge (aV + bV))) = _
          rw [map_add (V.ι.pullbackSectionsLE M.obj V ⊤ V.ι_preimage_self.ge),
            map_add (ePull.hom.app ⊤).hom, map_add]
        map_smul' := fun r s ↦ by
          simp only [RingHom.id_apply]
          apply (cohomologyZeroBaseLinearEquiv Γ(X, W) V.toScheme M_W.obj).injective
          rw [LinearEquiv.apply_symm_apply, _root_.map_smul, LinearEquiv.apply_symm_apply,
            base_smul_globalSections]
          have hact : V.ι.appLE V ⊤ V.ι_preimage_self.ge (π.app W r) =
              baseRingToGlobalSections Γ(X, W) V.toScheme r := by
            rw [baseRingToGlobalSections_apply]
            change V.ι.appLE V ⊤ V.ι_preimage_self.ge (π.app W r) =
              ((Scheme.ΓSpecIso Γ(X, W)).inv ≫ (πW ≫ hW.isoSpec.hom).appTop) r
            rw [Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.comp_apply]
            have hWtop : ((Scheme.ΓSpecIso Γ(X, W)).inv ≫ hW.isoSpec.hom.appTop) r =
                W.ι.appLE W ⊤ W.ι_preimage_self.ge r := by
              rw [hactW r, baseRingToGlobalSections_apply]
              rfl
            rw [hWtop]
            have hL : V.ι.appLE V ⊤ V.ι_preimage_self.ge (π.app W r) =
                (V.ι ≫ π).appLE W ⊤ (by
                  rw [Scheme.Hom.comp_preimage]
                  exact V.ι_preimage_self.ge) r := by
              rw [π.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
            have hR' : πW.appTop (W.ι.appLE W ⊤ W.ι_preimage_self.ge r) =
                (πW ≫ W.ι).appLE W ⊤ (by
                  rw [Scheme.Hom.comp_preimage]
                  exact (Scheme.Hom.preimage_top πW).ge.trans
                    (Scheme.Hom.preimage_mono πW W.ι_preimage_self.ge)) r := by
              change (W.ι.appLE W ⊤ W.ι_preimage_self.ge ≫ πW.app ⊤) r = _
              rw [πW.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
              rfl
            rw [hL, hR']
            have hcomp : ∀ (g : V.toScheme ⟶ X) (_ : g = V.ι ≫ π) (h1 : ⊤ ≤ g ⁻¹ᵁ W)
                (h2 : ⊤ ≤ (V.ι ≫ π) ⁻¹ᵁ W), g.appLE W ⊤ h1 = (V.ι ≫ π).appLE W ⊤ h2 := by
              rintro _ rfl _ _
              rfl
            rw [hcomp (πW ≫ W.ι) (morphismRestrict_ι π W)]
          let sV : Γ(M.obj, V) := s
          change ePull.hom.app ⊤
            (V.ι.pullbackSectionsLE M.obj V ⊤ V.ι_preimage_self.ge (π.app W r • sV)) = _
          rw [map_smulₛₗ, hact, Scheme.Modules.Hom.app_smul] }
    have hbijToF : Function.Bijective toF :=
      (cohomologyZeroBaseLinearEquiv Γ(X, W) V.toScheme M_W.obj).symm.bijective.comp
        ((ConcreteCategory.bijective_of_isIso (ePull.hom.app ⊤)).comp hbijV)
    exact LinearEquiv.ofBijective toF hbijToF
  let eFibIso : (Scheme.Modules.pullback g_y).obj M_W.obj ≅ My.obj :=
    (Scheme.Modules.pullback g_y).mapIso ePull.symm ≪≫
      ((Scheme.Modules.pullbackComp g_y V.ι).app M.obj) ≪≫
      ((Scheme.Modules.pullbackCongr hg_yι).app M.obj) ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj i_y M).symm
  let eFib : Cohomology ((Scheme.Modules.pullback g_y).obj M_W.obj) 0 ≃ₗ[k]
      Cohomology My.obj 0 :=
    Scheme.Modules.cohomologyBaseLinearEquivOfIso k eFibIso 0
  let eSrc : k ⊗[Γ(X, W)] Γ((poincarePushforward C n hg P₀ hP₀).obj, W) ≃ₗ[k]
      Cohomology My.obj 0 :=
    (eΓV.baseChange Γ(X, W) k _ _).trans (eBC.trans eFib)
  refine ⟨eSrc, fun s ↦ ?_⟩
  have h1 : eSrc ((1 : k) ⊗ₜ[Γ(X, W)] s) =
      cohomologyMap eFibIso.hom 0 (g_y.cohomologyPullback M_W.obj 0 (eΓV s)) := by
    simp only [eSrc, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, eBC,
      LinearEquiv.ofBijective_apply, cohomologyBaseChange_tmul, one_smul, eFib]
    rw [cohomologyBaseLinearEquivOfIso_apply, coe_cohomologyMapBaseLinear]
  rw [h1, cohomologyZeroEquiv_cohomologyMap, g_y.cohomologyZeroEquiv_cohomologyPullback]
  have hΓV : cohomologyZeroEquiv M_W.obj (eΓV s) =
      ePull.hom.app ⊤ (V.ι.pullbackSectionsLE M.obj V ⊤ V.ι_preimage_self.ge s) := by
    rw [← cohomologyZeroBaseLinearEquiv_apply Γ(X, W) V.toScheme M_W.obj]
    exact LinearEquiv.apply_symm_apply _ _
  rw [hΓV]
  have hpb : g_y.pullbackSections M_W.obj ⊤
        (ePull.hom.app ⊤ (V.ι.pullbackSectionsLE M.obj V ⊤ V.ι_preimage_self.ge s)) =
      g_y.pullbackSectionsLE M_W.obj ⊤ ⊤ (Scheme.Hom.preimage_top g_y).ge
        (ePull.hom.app ⊤ (V.ι.pullbackSectionsLE M.obj V ⊤ V.ι_preimage_self.ge s)) :=
    (g_y.pullbackSectionsLE_self M_W.obj ⊤ _).symm
  rw [hpb]
  dsimp only [eFibIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_naturality]
  have heCancel : ePull.symm.hom.app ⊤ (ePull.hom.app ⊤
      (V.ι.pullbackSectionsLE M.obj V ⊤ V.ι_preimage_self.ge s)) =
      V.ι.pullbackSectionsLE M.obj V ⊤ V.ι_preimage_self.ge s := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.symm_hom,
      Iso.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rw [heCancel]
  have hstepG : ((Scheme.Modules.pullbackComp g_y V.ι).hom.app M.obj).app ⊤
      (g_y.pullbackSectionsLE ((Scheme.Modules.pullback V.ι).obj M.obj) ⊤ ⊤
        (Scheme.Hom.preimage_top g_y).ge
        (V.ι.pullbackSectionsLE M.obj V ⊤ V.ι_preimage_self.ge s)) =
      (g_y ≫ V.ι).pullbackSectionsLE M.obj V ⊤
        ((Scheme.Hom.preimage_top g_y).ge.trans (Set.preimage_mono V.ι_preimage_self.ge)) s :=
    Scheme.Hom.pullbackSectionsLE_comp_hom V.ι M.obj V g_y ⊤
      V.ι_preimage_self.ge (Scheme.Hom.preimage_top g_y).ge s
  have hstepH : ((Scheme.Modules.pullbackCongr hg_yι).hom.app M.obj).app ⊤
      ((g_y ≫ V.ι).pullbackSectionsLE M.obj V ⊤
        ((Scheme.Hom.preimage_top g_y).ge.trans (Set.preimage_mono V.ι_preimage_self.ge)) s) =
      i_y.pullbackSectionsLE M.obj V ⊤ (fiberSection_le_preimage C n W yW hyW) s :=
    Scheme.Hom.pullbackSectionsLE_congr (g_y ≫ V.ι) M.obj V ⊤
      ((Scheme.Hom.preimage_top g_y).ge.trans (Set.preimage_mono V.ι_preimage_self.ge)) hg_yι s
  rw [hstepG, hstepH]

/-- Target base-change equivalence
`k ⊗_{Γ(X,W)} Γ(⨁_i c_i^* 𝒫_n, W) ≃ₗ[k] ∀ i, Γ(R_i^* (i_y^* 𝒫_n), ⊤)` together with its
explicit action on `1 ⊗ₜ brillEvalRaw.app W s`. -/
private lemma exists_targetBaseChangeEquiv
    (C : RegularProperCurveCat k) (n f : ℕ) (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (W : (curvePower k C.toScheme n).Opens) (hW : IsAffineOpen W)
    (yW : Spec (.of k) ⟶ W.toScheme)
    (hyW : yW ≫ W.ι ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    [Algebra Γ(curvePower k C.toScheme n, W) k]
    (hρSpec : Spec.map (CommRingCat.ofHom (algebraMap Γ(curvePower k C.toScheme n, W) k)) =
      yW ≫ hW.isoSpec.hom) :
    let i_y := fiberSection C n (yW ≫ W.ι) (by simpa using hyW)
    let My := (InvertibleSheaf.pullback i_y).obj (poincareSheaf C n P₀ hP₀)
    let N : Fin f → (curvePower k C.toScheme n).Modules := fun i ↦
      (Scheme.Modules.pullback (insertPointLast C.toScheme n (R i) (hR i))).obj
        (poincareSheaf C n P₀ hP₀).obj
    ∃ eTgt : k ⊗[Γ(curvePower k C.toScheme n, W)] Γ(⨁ N, W) ≃ₗ[k]
        (∀ i : Fin f, Γ((Scheme.Modules.pullback (R i)).obj My.obj, ⊤)),
      ∀ (i : Fin f) (s : Γ((poincarePushforward C n hg P₀ hP₀).obj, W)),
        eTgt ((1 : k) ⊗ₜ[Γ(curvePower k C.toScheme n, W)]
            ((brillEvalRaw C n f hg P₀ hP₀ R hR).app W s)) i =
          ((Scheme.Modules.pullback (R i)).map
              (eqToIso (InvertibleSheaf.pullback_obj_obj i_y
                (poincareSheaf C n P₀ hP₀)).symm).hom).app ⊤
            ((R i).pullbackSectionsLE
              ((Scheme.Modules.pullback i_y).obj (poincareSheaf C n P₀ hP₀).obj) ⊤ ⊤
              (Scheme.Hom.preimage_top (R i)).ge
              (i_y.pullbackSectionsLE (poincareSheaf C n P₀ hP₀).obj
                (curvePowerFst k C.toScheme n ⁻¹ᵁ W) ⊤
                (fiberSection_le_preimage C n W yW hyW) s)) := by
  intro i_y My N
  let X := curvePower k C.toScheme n
  let M := poincareSheaf C n P₀ hP₀
  let y : Spec (.of k) ⟶ X := yW ≫ W.ι
  let hy : y ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by simpa [y] using hyW
  let V : (curvePower k C.toScheme (n + 1)).Opens := curvePowerFst k C.toScheme n ⁻¹ᵁ W
  let _ : W.toScheme.Over (Spec (.of Γ(X, W))) := ⟨hW.isoSpec.hom⟩
  have _ : IsIso (W.toScheme ↘ Spec (.of Γ(X, W))) :=
    show IsIso hW.isoSpec.hom from inferInstance
  have hactW : ∀ r : Γ(X, W), W.ι.appLE W ⊤ W.ι_preimage_self.ge r =
      baseRingToGlobalSections Γ(X, W) W.toScheme r :=
    appLE_ι_eq_baseRingToGlobalSections W hW
  let eBipW : Γ(⨁ N, W) ≃ₗ[Γ(X, W)] (∀ i : Fin f, Γ(N i, W)) := by
    let toF : Γ(⨁ N, W) →ₗ[Γ(X, W)] (∀ i : Fin f, Γ(N i, W)) :=
      { toFun := fun v i ↦ (biproduct.π N i).app W v
        map_add' := fun a b ↦ by ext i; simp
        map_smul' := fun r a ↦ by ext i; simp }
    let invF : (∀ i : Fin f, Γ(N i, W)) →ₗ[Γ(X, W)] Γ(⨁ N, W) :=
      { toFun := fun v ↦ ∑ i : Fin f, (biproduct.ι N i).app W (v i)
        map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun r a ↦ by simp [Finset.smul_sum] }
    refine LinearEquiv.ofLinearMap toF invF ?_ ?_
    · refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk, map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, biproduct.ι_π_self,
          Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
      · intro j _ hji
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
          biproduct.ι_π_ne _ hji, Scheme.Modules.Hom.zero_app]
        rfl
      · intro h; exact absurd (Finset.mem_univ i) h
    · refine LinearMap.ext fun a ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk]
      have htot := congrArg (fun η : (⨁ N) ⟶ (⨁ N) ↦ η.app W a) (biproduct.total (f := N))
      rw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at htot
      have hsum : (∑ i : Fin f, biproduct.π N i ≫ biproduct.ι N i).app W a =
          ∑ i : Fin f, (biproduct.ι N i).app W ((biproduct.π N i).app W a) := by
        have hlin : ∀ T : Finset (Fin f),
            (∑ i ∈ T, biproduct.π N i ≫ biproduct.ι N i).app W a =
              ∑ i ∈ T, (biproduct.ι N i).app W ((biproduct.π N i).app W a) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | insert i T' hi ih =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi, Scheme.Modules.Hom.add_app,
                AddCommGrpCat.hom_add_apply, ih, Scheme.Modules.Hom.comp_app,
                ConcreteCategory.comp_apply]
        exact hlin Finset.univ
      exact hsum.symm.trans htot
  have heBipW : ∀ (v : Γ(⨁ N, W)) (i : Fin f), eBipW v i = (biproduct.π N i).app W v :=
    fun _ _ ↦ rfl
  have hHW : IsPullback yW (Spec (.of k) ↘ Spec (.of k)) (W.toScheme ↘ Spec (.of Γ(X, W)))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) k))) := by
    have hspec : (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
      rw [specOverSpec_over, Algebra.algebraMap_self]
      exact Spec.map_id _
    have _ : IsIso (Spec (.of k) ↘ Spec (.of k)) := hspec ▸ inferInstance
    exact IsPullback.of_vert_isIso ⟨by rw [hspec, Category.id_comp]; exact hρSpec.symm⟩
  let eSummand : ∀ i : Fin f,
      k ⊗[Γ(X, W)] Γ(N i, W) ≃ₗ[k] Γ((Scheme.Modules.pullback (R i)).obj My.obj, ⊤) := fun i ↦ by
    have _ : IsAffine W.toScheme := hW
    let NW := (Scheme.Modules.pullback W.ι).obj (N i)
    have hbijW := Scheme.Modules.bijective_pullbackSectionsLE_ι (N i) W ⊤ rfl
    let eNW : Γ(N i, W) ≃ₗ[Γ(X, W)] Γ(NW, ⊤) := by
      let toF : Γ(N i, W) →ₗ[Γ(X, W)] Γ(NW, ⊤) :=
        { toFun := fun s ↦ W.ι.pullbackSectionsLE (N i) W ⊤ W.ι_preimage_self.ge s
          map_add' := fun a b ↦ map_add _ a b
          map_smul' := fun r s ↦ by
            simp only [RingHom.id_apply, map_smulₛₗ, hactW r]
            exact (base_smul_globalSections Γ(X, W) W.toScheme NW r _).symm }
      exact LinearEquiv.ofBijective toF hbijW
    let _ : Algebra Γ(X, W) Γ(W.toScheme, ⊤) :=
      ((W.toScheme.baseRingToStructurePresheaf Γ(X, W)).app (op ⊤)).hom.toAlgebra
    let _ : Algebra k Γ(Spec (.of k), yW ⁻¹ᵁ ⊤) :=
      (((Spec (.of k)).baseRingToStructurePresheaf k).app (op (yW ⁻¹ᵁ ⊤))).hom.toAlgebra
    let _ : Module k Γ((Scheme.Modules.pullback yW).obj NW, yW ⁻¹ᵁ ⊤) :=
      Scheme.Modules.sectionsBaseModule k ((Scheme.Modules.pullback yW).obj NW) (yW ⁻¹ᵁ ⊤)
    let _ : Module Γ(X, W) Γ((Scheme.Modules.pullback yW).obj NW, yW ⁻¹ᵁ ⊤) :=
      Module.compHom _ (algebraMap Γ(X, W) k)
    have _ : IsScalarTower Γ(X, W) Γ(W.toScheme, ⊤) Γ(NW, ⊤) :=
      .of_algebraMap_smul fun r x ↦
        (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul
          Γ(X, W) W.toScheme NW r x).symm
    have _ : IsScalarTower k Γ(Spec (.of k), yW ⁻¹ᵁ ⊤)
        Γ((Scheme.Modules.pullback yW).obj NW, yW ⁻¹ᵁ ⊤) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    have _ : IsScalarTower Γ(X, W) k Γ((Scheme.Modules.pullback yW).obj NW, yW ⁻¹ᵁ ⊤) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    have hBCi : IsBaseChange k (yW.pullbackSectionsBaseLinear NW ⊤ hHW.toCommSq) :=
      yW.isBaseChange_pullbackSections NW ⊤ hHW (isAffineOpen_top W.toScheme)
    let eBCi : k ⊗[Γ(X, W)] Γ(NW, ⊤) ≃ₗ[k]
        Γ((Scheme.Modules.pullback yW).obj NW, yW ⁻¹ᵁ ⊤) := hBCi.equiv
    let eResTop : Γ((Scheme.Modules.pullback yW).obj NW, yW ⁻¹ᵁ ⊤) ≃ₗ[k]
        Γ((Scheme.Modules.pullback yW).obj NW, ⊤) :=
      { toFun := ((Scheme.Modules.pullback yW).obj NW).presheaf.map
          (homOfLE (Scheme.Hom.preimage_top yW).ge).op
        invFun := ((Scheme.Modules.pullback yW).obj NW).presheaf.map (homOfLE le_top).op
        left_inv := fun s ↦ by
          rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
          have hid : (homOfLE (Scheme.Hom.preimage_top yW).ge).op ≫ (homOfLE le_top).op = 𝟙 _ :=
            Subsingleton.elim _ _
          rw [hid, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
        right_inv := fun s ↦ by
          rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
          have hid : (homOfLE le_top).op ≫ (homOfLE (Scheme.Hom.preimage_top yW).ge).op = 𝟙 _ :=
            Subsingleton.elim _ _
          rw [hid, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
        map_add' := fun a b ↦ map_add _ a b
        map_smul' := fun c a ↦ by
          simp only [RingHom.id_apply]
          change ((Scheme.Modules.pullback yW).obj NW).presheaf.map
              (homOfLE (Scheme.Hom.preimage_top yW).ge).op
              (((Spec (.of k)).baseRingToStructurePresheaf k).app (op (yW ⁻¹ᵁ ⊤)) c • a) = _
          rw [Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul]
          exact (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul k (Spec (.of k))
            ((Scheme.Modules.pullback yW).obj NW) c _).symm }
    let c_i := insertPointLast C.toScheme n (R i) (hR i)
    have hci : y ≫ c_i = R i ≫ i_y :=
      comp_insertPointLast_eq_comp_fiberSection C n y hy (R i) (hR i)
    let isoChain : (Scheme.Modules.pullback yW).obj NW ≅
        (Scheme.Modules.pullback (R i)).obj My.obj :=
      ((Scheme.Modules.pullbackComp yW W.ι).app (N i)) ≪≫
        ((Scheme.Modules.pullbackComp y c_i).app M.obj) ≪≫
        ((Scheme.Modules.pullbackCongr hci).app M.obj) ≪≫
        ((Scheme.Modules.pullbackComp (R i) i_y).app M.obj).symm ≪≫
        (Scheme.Modules.pullback (R i)).mapIso
          (eqToIso (InvertibleSheaf.pullback_obj_obj i_y M).symm)
    let eChain : Γ((Scheme.Modules.pullback yW).obj NW, ⊤) ≃ₗ[k]
        Γ((Scheme.Modules.pullback (R i)).obj My.obj, ⊤) :=
      { toFun := fun s ↦ isoChain.hom.app ⊤ s
        invFun := fun s ↦ isoChain.inv.app ⊤ s
        left_inv := fun s ↦ ConcreteCategory.congr_hom
          (congrArg (fun η ↦ Scheme.Modules.Hom.app η ⊤) isoChain.hom_inv_id) s
        right_inv := fun s ↦ ConcreteCategory.congr_hom
          (congrArg (fun η ↦ Scheme.Modules.Hom.app η ⊤) isoChain.inv_hom_id) s
        map_add' := fun a b ↦ map_add _ a b
        map_smul' := fun c a ↦ by
          simp only [RingHom.id_apply]
          change isoChain.hom.app ⊤ (baseRingToGlobalSections k (Spec (.of k)) c • a) =
            baseRingToGlobalSections k (Spec (.of k)) c • isoChain.hom.app ⊤ a
          exact Scheme.Modules.Hom.app_smul isoChain.hom _ _ }
    exact (eNW.baseChange Γ(X, W) k _ _).trans (eBCi.trans (eResTop.trans eChain))
  let eTgt : k ⊗[Γ(X, W)] Γ(⨁ N, W) ≃ₗ[k]
      (∀ i : Fin f, Γ((Scheme.Modules.pullback (R i)).obj My.obj, ⊤)) :=
    (eBipW.baseChange Γ(X, W) k _ _).trans
      ((TensorProduct.piRight Γ(X, W) k k (fun i ↦ (Γ(N i, W) : Type u))).trans
        (LinearEquiv.piCongrRight eSummand))
  refine ⟨eTgt, fun i s ↦ ?_⟩
  let c_i := insertPointLast C.toScheme n (R i) (hR i)
  have hci : y ≫ c_i = R i ≫ i_y :=
    comp_insertPointLast_eq_comp_fiberSection C n y hy (R i) (hR i)
  have hc_i_le : W ≤ c_i ⁻¹ᵁ V := by
    change W ≤ (c_i ≫ curvePowerFst k C.toScheme n) ⁻¹ᵁ W
    rw [insertPointLast_comp_fst]
    exact le_rfl
  have hcompI : (biproduct.π N i).app W ((brillEvalRaw C n f hg P₀ hP₀ R hR).app W s) =
      c_i.pullbackSectionsLE M.obj V W hc_i_le s := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
    change (brillEvalRaw C n f hg P₀ hP₀ R hR ≫ biproduct.π N i).app W s = _
    rw [brillEvalRaw_comp_π]
    let sV : Γ(M.obj, V) := s
    exact pushforwardSectionEval_app (curvePowerFst k C.toScheme n) c_i
      (insertPointLast_comp_fst C.toScheme n (R i) (hR i)) M.obj W sV
  have hStep0 : eTgt ((1 : k) ⊗ₜ[Γ(X, W)]
        ((brillEvalRaw C n f hg P₀ hP₀ R hR).app W s)) i =
      eSummand i ((1 : k) ⊗ₜ[Γ(X, W)] (c_i.pullbackSectionsLE M.obj V W hc_i_le s)) := by
    simp only [eTgt, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.baseChange_tmul]
    rw [heBipW, hcompI]
  rw [hStep0]
  simp only [eSummand, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk,
    IsBaseChange.equiv_tmul]
  rw [Scheme.Hom.pullbackSectionsBaseLinear_apply, one_smul]
  change ((((Scheme.Modules.pullbackComp yW W.ι).app (N i) ≪≫
      (Scheme.Modules.pullbackComp y c_i).app M.obj ≪≫
      (Scheme.Modules.pullbackCongr hci).app M.obj ≪≫
      ((Scheme.Modules.pullbackComp (R i) i_y).app M.obj).symm ≪≫
      (Scheme.Modules.pullback (R i)).mapIso
        (eqToIso (InvertibleSheaf.pullback_obj_obj i_y M).symm)).hom.app ⊤)
    (((Scheme.Modules.pullback yW).obj ((Scheme.Modules.pullback W.ι).obj (N i))).presheaf.map
      (homOfLE (Scheme.Hom.preimage_top yW).ge).op
      (yW.pullbackSections ((Scheme.Modules.pullback W.ι).obj (N i)) ⊤
        (W.ι.pullbackSectionsLE (N i) W ⊤ W.ι_preimage_self.ge
          (c_i.pullbackSectionsLE M.obj V W hc_i_le s))))) = _
  have hy_le : ⊤ ≤ y ⁻¹ᵁ W := by
    intro z _
    have hr := Set.mem_range_self (f := W.ι.base) (yW z)
    rwa [show Set.range W.ι.base = W.carrier from
      congrArg TopologicalSpace.Opens.carrier W.opensRange_ι] at hr
  have hstepA : ((Scheme.Modules.pullbackComp yW W.ι).hom.app (N i)).app ⊤
      (((Scheme.Modules.pullback yW).obj
          ((Scheme.Modules.pullback W.ι).obj (N i))).presheaf.map
        (homOfLE (Scheme.Hom.preimage_top yW).ge).op
        (yW.pullbackSections ((Scheme.Modules.pullback W.ι).obj (N i)) ⊤
          (W.ι.pullbackSectionsLE (N i) W ⊤ W.ι_preimage_self.ge
            (c_i.pullbackSectionsLE M.obj V W hc_i_le s)))) =
      y.pullbackSectionsLE (N i) W ⊤ hy_le
        (c_i.pullbackSectionsLE M.obj V W hc_i_le s) := by
    rw [← Scheme.Hom.pullbackSectionsLE_apply]
    exact Scheme.Hom.pullbackSectionsLE_comp_hom W.ι (N i) W yW ⊤
      W.ι_preimage_self.ge (Scheme.Hom.preimage_top yW).ge
      (c_i.pullbackSectionsLE M.obj V W hc_i_le s)
  have hstepB : ((Scheme.Modules.pullbackComp y c_i).hom.app M.obj).app ⊤
      (y.pullbackSectionsLE (N i) W ⊤ hy_le
        (c_i.pullbackSectionsLE M.obj V W hc_i_le s)) =
      (y ≫ c_i).pullbackSectionsLE M.obj V ⊤ (hy_le.trans (Set.preimage_mono hc_i_le)) s :=
    Scheme.Hom.pullbackSectionsLE_comp_hom c_i M.obj V y W hc_i_le hy_le s
  have hstepC : ((Scheme.Modules.pullbackCongr hci).hom.app M.obj).app ⊤
      ((y ≫ c_i).pullbackSectionsLE M.obj V ⊤ (hy_le.trans (Set.preimage_mono hc_i_le)) s) =
      (R i ≫ i_y).pullbackSectionsLE M.obj V ⊤
        (by simpa [← hci] using hy_le.trans (Set.preimage_mono hc_i_le)) s :=
    Scheme.Hom.pullbackSectionsLE_congr (y ≫ c_i) M.obj V ⊤
      (hy_le.trans (Set.preimage_mono hc_i_le)) hci s
  have hstepD : ((Scheme.Modules.pullbackComp (R i) i_y).inv.app M.obj).app ⊤
      ((R i ≫ i_y).pullbackSectionsLE M.obj V ⊤
        (by simpa [← hci] using hy_le.trans (Set.preimage_mono hc_i_le)) s) =
      (R i).pullbackSectionsLE ((Scheme.Modules.pullback i_y).obj M.obj) ⊤ ⊤
        (Scheme.Hom.preimage_top (R i)).ge
        (i_y.pullbackSectionsLE M.obj V ⊤ (fiberSection_le_preimage C n W yW hyW) s) :=
    Scheme.Hom.pullbackSectionsLE_comp i_y M.obj V (R i) ⊤
      (fiberSection_le_preimage C n W yW hyW) (Scheme.Hom.preimage_top (R i)).ge s
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [hstepA, hstepB, hstepC, hstepD]

/-- Given an affine open `W ⊆ C^n` and a `k`-point `yW : Spec k ⟶ W` over `k`, the base change
of `brillEvalRaw` on `W` along `Γ(X, W) →+* k` has kernel `k`-linearly equivalent to the kernel
of `multiPointEvalLinear` on the fiber line bundle `i_y^* 𝒫_n`. -/
theorem nonempty_linearEquiv_ker_brillEvalRaw_baseChange
    (C : RegularProperCurveCat k) (n f : ℕ) (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (W : (curvePower k C.toScheme n).Opens) (hW : IsAffineOpen W)
    (yW : Spec (.of k) ⟶ W.toScheme)
    (hyW : yW ≫ W.ι ≫ (curvePower k C.toScheme n ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    let X := curvePower k C.toScheme n
    let ρ : Γ(X, W) →+* k := (Spec.preimage (yW ≫ hW.isoSpec.hom)).hom
    let _ : Algebra Γ(X, W) k := ρ.toAlgebra
    let y : Spec (.of k) ⟶ X := yW ≫ W.ι
    let hy : y ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by simpa [y] using hyW
    let My := (InvertibleSheaf.pullback (fiberSection C n y hy)).obj (poincareSheaf C n P₀ hP₀)
    Nonempty (LinearMap.ker (((Scheme.Modules.sectionsFunctor W).map
        (brillEvalRaw C n f hg P₀ hP₀ R hR)).hom.baseChange k) ≃ₗ[k]
      LinearMap.ker (multiPointEvalLinear C My R hR)) := by
  intro X ρ _ y hy My
  obtain ⟨eSrc, hSrc⟩ :=
    exists_sourceBaseChangeEquiv C n hg P₀ hP₀ W hW yW hyW (Spec.map_preimage _)
  obtain ⟨eTgt, hTgt⟩ :=
    exists_targetBaseChangeEquiv C n f hg P₀ hP₀ R hR W hW yW hyW (Spec.map_preimage _)
  let N : Fin f → X.Modules := fun i ↦
    (Scheme.Modules.pullback (insertPointLast C.toScheme n (R i) (hR i))).obj
      (poincareSheaf C n P₀ hP₀).obj
  let ψW : Γ((poincarePushforward C n hg P₀ hP₀).obj, W) →ₗ[Γ(X, W)] Γ(⨁ N, W) :=
    ((Scheme.Modules.sectionsFunctor W).map (brillEvalRaw C n f hg P₀ hP₀ R hR)).hom
  have hcomm : eTgt.toLinearMap.comp (ψW.baseChange k) =
      (multiPointEvalLinear C My R hR).comp eSrc.toLinearMap := by
    refine LinearMap.ext fun t ↦ ?_
    refine TensorProduct.inductionOn t ?_ (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy])
    intro c s
    ext i
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
    change eTgt (c ⊗ₜ[Γ(X, W)] ((brillEvalRaw C n f hg P₀ hP₀ R hR).app W s)) i =
      multiPointEvalLinear C My R hR (eSrc (c ⊗ₜ[Γ(X, W)] s)) i
    have hsmulL : eTgt (c ⊗ₜ[Γ(X, W)] ((brillEvalRaw C n f hg P₀ hP₀ R hR).app W s)) i =
        c • eTgt ((1 : k) ⊗ₜ[Γ(X, W)] ((brillEvalRaw C n f hg P₀ hP₀ R hR).app W s)) i := by
      rw [← Pi.smul_apply, ← _root_.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hsmulR : multiPointEvalLinear C My R hR (eSrc (c ⊗ₜ[Γ(X, W)] s)) i =
        c • multiPointEvalLinear C My R hR (eSrc ((1 : k) ⊗ₜ[Γ(X, W)] s)) i := by
      rw [← Pi.smul_apply, ← _root_.map_smul, ← _root_.map_smul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [hsmulL, hsmulR, hTgt i s]
    congr 1
    rw [multiPointEvalLinear_apply, cohomologyZeroBaseLinearEquiv_apply, hSrc s]
    exact Scheme.Hom.pullbackSectionsLE_naturality (R i) _ ⊤ ⊤
      (Scheme.Hom.preimage_top (R i)).ge
      (eqToIso (InvertibleSheaf.pullback_obj_obj (fiberSection C n y hy)
        (poincareSheaf C n P₀ hP₀)).symm).hom _
  exact ⟨kerEquivOfSquare eSrc eTgt hcomm⟩

end FiberBaseChange

/-! ### Section 2: Trivializing Affine Cover and `HasKerDimIdealTop` for `brillEvalHom` -/

section DeterminantalNonvanishing

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- On an affine open `W ⊆ C^n` trivializing `twistSheaf`, `brillEvalHom` is conjugate over
`Γ(X, W)` to `brillEvalRaw`. -/
private lemma brillEvalHom_conjugate_brillEvalRaw
    (C : RegularProperCurveCat k) (n f : ℕ) (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (W : (curvePower k C.toScheme n).Opens)
    (eS : (Scheme.Modules.pullback W.ι).obj (twistSheaf C n P₀ hP₀).obj ≅
      𝟙_ W.toScheme.Modules) :
    let X := curvePower k C.toScheme n
    let φW : Γ((brillSourceDual C n hg P₀ hP₀).dual.obj, W) →ₗ[Γ(X, W)]
        Γ((brillTargetBundle C n f P₀ hP₀ R hR).obj, W) :=
      ((Scheme.Modules.sectionsFunctor W).map (brillEvalHom C n f hg P₀ hP₀ R hR).hom).hom
    let ψW : Γ((poincarePushforward C n hg P₀ hP₀).obj, W) →ₗ[Γ(X, W)]
        Γ(⨁ fun i : Fin f ↦
          (Scheme.Modules.pullback (insertPointLast C.toScheme n (R i) (hR i))).obj
            (poincareSheaf C n P₀ hP₀).obj, W) :=
      ((Scheme.Modules.sectionsFunctor W).map (brillEvalRaw C n f hg P₀ hP₀ R hR)).hom
    ∃ (e1 : Γ((brillSourceDual C n hg P₀ hP₀).dual.obj, W) ≃ₗ[Γ(X, W)]
          Γ((poincarePushforward C n hg P₀ hP₀).obj, W))
      (e2 : Γ(⨁ fun i : Fin f ↦
          (Scheme.Modules.pullback (insertPointLast C.toScheme n (R i) (hR i))).obj
            (poincareSheaf C n P₀ hP₀).obj, W) ≃ₗ[Γ(X, W)]
          Γ((brillTargetBundle C n f P₀ hP₀ R hR).obj, W)),
      φW = e2.toLinearMap.comp (ψW.comp e1.toLinearMap) := by
  intro X φW ψW
  let S := twistSheaf C n P₀ hP₀
  let E := (poincarePushforward C n hg P₀ hP₀).obj
  let Fraw : X.Modules := ⨁ fun i : Fin f ↦
    (Scheme.Modules.pullback (insertPointLast C.toScheme n (R i) (hR i))).obj
      (poincareSheaf C n P₀ hP₀).obj
  -- Pull back the tensor product `S.obj ◁ brillEvalRaw` to `W.toScheme`, where `S` is trivial.
  let iso1W : (Scheme.Modules.pullback W.ι).obj (brillSourceDual C n hg P₀ hP₀).dual.obj ≅
      (Scheme.Modules.pullback W.ι).obj E :=
    (Scheme.Modules.pullback W.ι).mapIso (brillSourceDualDoubleDualIso C n hg P₀ hP₀) ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback W.ι) S.obj E) ≪≫
      (eS ⊗ᵢ Iso.refl _) ≪≫ λ_ _
  let iso2W : (Scheme.Modules.pullback W.ι).obj Fraw ≅
      (Scheme.Modules.pullback W.ι).obj (brillTargetBundle C n f P₀ hP₀ R hR).obj :=
    (λ_ _).symm ≪≫ (eS.symm ⊗ᵢ Iso.refl _) ≪≫
      (asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback W.ι) S.obj Fraw)).symm ≪≫
      (Scheme.Modules.pullback W.ι).mapIso (brillTargetTensorIso C n f P₀ hP₀ R hR)
  have hcommW : (Scheme.Modules.pullback W.ι).map (brillEvalHom C n f hg P₀ hP₀ R hR).hom =
      iso1W.hom ≫ (Scheme.Modules.pullback W.ι).map (brillEvalRaw C n f hg P₀ hP₀ R hR) ≫
        iso2W.hom := by
    rw [brillEvalHom_hom_eq]
    dsimp only [iso1W, iso2W]
    simp only [Functor.map_comp, Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, asIso_hom,
      asIso_inv, tensorIso_hom, Iso.refl_hom, tensorHom_id, Category.assoc]
    congr 1
    have hnatδ := Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback W.ι) (𝟙 S.obj)
      (brillEvalRaw C n f hg P₀ hP₀ R hR)
    simp only [id_tensorHom, CategoryTheory.Functor.map_id] at hnatδ
    rw [← cancel_mono ((Scheme.Modules.pullback W.ι).map
        (brillTargetTensorIso C n f P₀ hP₀ R hR).inv)]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rw [← cancel_mono (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback W.ι) S.obj Fraw)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← hnatδ]
    rw [← cancel_mono (eS.hom ▷ (Scheme.Modules.pullback W.ι).obj Fraw)]
    simp only [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.comp_id]
    rw [← cancel_mono (λ_ _).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← leftUnitor_naturality, ← Category.assoc (eS.hom ▷ _), ← whisker_exchange,
      Category.assoc]
  -- Transfer back to sections over `W` via `bijective_pullbackSectionsLE_ι`.
  let toEquivW : ∀ {A B : X.Modules}
      (e : (Scheme.Modules.pullback W.ι).obj A ≅ (Scheme.Modules.pullback W.ι).obj B),
      { f : Γ(A, W) ≃ₗ[Γ(X, W)] Γ(B, W) //
        ∀ s : Γ(A, W),
          W.ι.pullbackSectionsLE B W ⊤ W.ι_preimage_self.ge (f s) =
            e.hom.app ⊤ (W.ι.pullbackSectionsLE A W ⊤ W.ι_preimage_self.ge s) } := fun {A B} e ↦ by
    have hA := Scheme.Modules.bijective_pullbackSectionsLE_ι A W ⊤ rfl
    have hB := Scheme.Modules.bijective_pullbackSectionsLE_ι B W ⊤ rfl
    let _ : Module Γ(X, W) Γ((Scheme.Modules.pullback W.ι).obj A, ⊤) :=
      Module.compHom _ (W.ι.appLE W ⊤ W.ι_preimage_self.ge).hom
    let _ : Module Γ(X, W) Γ((Scheme.Modules.pullback W.ι).obj B, ⊤) :=
      Module.compHom _ (W.ι.appLE W ⊤ W.ι_preimage_self.ge).hom
    let eA : Γ(A, W) ≃ₗ[Γ(X, W)] Γ((Scheme.Modules.pullback W.ι).obj A, ⊤) :=
      LinearEquiv.ofBijective
        { toFun := W.ι.pullbackSectionsLE A W ⊤ W.ι_preimage_self.ge
          map_add' := map_add _
          map_smul' := fun r s ↦ by
            simp only [RingHom.id_apply, map_smulₛₗ]
            rfl } hA
    let eB : Γ(B, W) ≃ₗ[Γ(X, W)] Γ((Scheme.Modules.pullback W.ι).obj B, ⊤) :=
      LinearEquiv.ofBijective
        { toFun := W.ι.pullbackSectionsLE B W ⊤ W.ι_preimage_self.ge
          map_add' := map_add _
          map_smul' := fun r s ↦ by
            simp only [RingHom.id_apply, map_smulₛₗ]
            rfl } hB
    let eMid : Γ((Scheme.Modules.pullback W.ι).obj A, ⊤) ≃ₗ[Γ(X, W)]
        Γ((Scheme.Modules.pullback W.ι).obj B, ⊤) :=
      { toFun := e.hom.app ⊤
        invFun := e.inv.app ⊤
        left_inv := fun x ↦ ConcreteCategory.congr_hom
          (congrArg (fun η ↦ Scheme.Modules.Hom.app η ⊤) e.hom_inv_id) x
        right_inv := fun x ↦ ConcreteCategory.congr_hom
          (congrArg (fun η ↦ Scheme.Modules.Hom.app η ⊤) e.inv_hom_id) x
        map_add' := map_add _
        map_smul' := fun r x ↦ by
          simp only [RingHom.id_apply]
          exact Scheme.Modules.Hom.app_smul e.hom (W.ι.appLE W ⊤ W.ι_preimage_self.ge r) x }
    refine ⟨(eA.trans eMid).trans eB.symm, fun s ↦ ?_⟩
    change eB (eB.symm (eMid (eA s))) = eMid (eA s)
    exact eB.apply_symm_apply _
  let e1 := (toEquivW iso1W).1
  let e2 := (toEquivW iso2W).1
  refine ⟨e1, e2, ?_⟩
  ext x
  have hbijTgt := Scheme.Modules.bijective_pullbackSectionsLE_ι
    (brillTargetBundle C n f P₀ hP₀ R hR).obj W ⊤ rfl
  apply hbijTgt.1
  have hL : W.ι.pullbackSectionsLE _ W ⊤ W.ι_preimage_self.ge (φW x) =
      ((Scheme.Modules.pullback W.ι).map (brillEvalHom C n f hg P₀ hP₀ R hR).hom).app ⊤
        (W.ι.pullbackSectionsLE _ W ⊤ W.ι_preimage_self.ge x) :=
    (Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _).symm
  rw [hL, hcommW]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [(toEquivW iso2W).2]
  congr 1
  rw [← (toEquivW iso1W).2]
  exact Scheme.Hom.pullbackSectionsLE_naturality W.ι _ W ⊤ W.ι_preimage_self.ge
    (brillEvalRaw C n f hg P₀ hP₀ R hR) (e1 x)

/-- **Main Determinantal Nonvanishing Theorem**: if the Brill–Noether locus `W^r_d(C)` is empty
where `d = (2g - 1) + n - f`, then the Brill–Noether evaluation map `brillEvalHom` on `C^n` has
unit `(r + 1)`-kernel-dimension ideal everywhere (`HasKerDimIdealTop`). -/
theorem hasKerDimIdealTop_brillEvalHom_of_not_exists_inBrillNoetherLocus
    (C : RegularProperCurveCat k) (n f : ℕ) (hg : 1 ≤ C.toScheme.genus k)
    (P₀ : Spec (.of k) ⟶ C.toScheme)
    (hP₀ : P₀ ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (hInj : Function.Injective (fun i : Fin f ↦ R i (IsLocalRing.closedPoint k)))
    (r : ℕ) (d : ℤ)
    (hd : (2 * (C.toScheme.genus k : ℤ) - 1) + (n : ℤ) - (f : ℤ) = d)
    (hno : ¬ ∃ L : InvertibleSheaf C.toScheme, L.InBrillNoetherLocus k r d) :
    HasKerDimIdealTop (brillEvalHom C n f hg P₀ hP₀ R hR) (r + 1) := by
  have := smoothOfRelativeDimension_regularProperCurve C
  let X := curvePower k C.toScheme n
  let E₀d := (brillSourceDual C n hg P₀ hP₀).dual
  let F₀ := brillTargetBundle C n f P₀ hP₀ R hR
  let S := twistSheaf C n P₀ hP₀
  intro x
  -- Choose a common trivializing affine open `W ∋ x` for `E₀ᵈ`, `F₀`, and `S`.
  obtain ⟨U₁, hx₁, σ₁, hσ₁, hI₁⟩ := E₀d.exists_generatingSections x
  obtain ⟨U₂, hx₂, σ₂, hσ₂, hI₂⟩ := F₀.exists_generatingSections x
  obtain ⟨U₃, t₃, hx₃⟩ := Scheme.Modules.exists_mem_trivialization S.obj x
  let Uall : X.Opens := U₁ ⊓ U₂ ⊓ U₃
  have hxAll : x ∈ Uall := ⟨⟨hx₁, hx₂⟩, hx₃⟩
  obtain ⟨_, ⟨W : X.Opens, hW, rfl⟩, hxW, hWU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxAll Uall.isOpen
  have hWU₁ : W ≤ U₁ := fun z hz ↦ (hWU hz).1.1
  have hWU₂ : W ≤ U₂ := fun z hz ↦ (hWU hz).1.2
  have hWU₃ : W ≤ U₃ := fun z hz ↦ (hWU hz).2
  -- Free & finite instances for `E₀ᵈ` and `F₀` on `W`.
  have hfin₁ : σ₁.IsFiniteType := ⟨hI₁⟩
  let σ₁W := σ₁.restrict (homOfLE hWU₁)
  have _ : IsIso σ₁W.π := SheafOfModules.GeneratingSections.isIso_restrict_π σ₁ (homOfLE hWU₁)
  have _ : Finite σ₁W.I := (SheafOfModules.GeneratingSections.isFiniteType_restrict σ₁ _).finite
  let bE := sectionsBasisOfGeneratingSections σ₁W
  have hEfree : Module.Free Γ(X, W) Γ(E₀d.obj, W) := Module.Free.of_basis bE
  have hEfin : Module.Finite Γ(X, W) Γ(E₀d.obj, W) := Module.Finite.of_basis bE
  have hfin₂ : σ₂.IsFiniteType := ⟨hI₂⟩
  let σ₂W := σ₂.restrict (homOfLE hWU₂)
  have _ : IsIso σ₂W.π := SheafOfModules.GeneratingSections.isIso_restrict_π σ₂ (homOfLE hWU₂)
  have _ : Finite σ₂W.I := (SheafOfModules.GeneratingSections.isFiniteType_restrict σ₂ _).finite
  let bF := sectionsBasisOfGeneratingSections σ₂W
  have hFfree : Module.Free Γ(X, W) Γ(F₀.obj, W) := Module.Free.of_basis bF
  have hFfin : Module.Finite Γ(X, W) Γ(F₀.obj, W) := Module.Finite.of_basis bF
  -- Restrict trivialization `t₃` of `S` from `U₃` to `W`.
  let eSU₃ : (Scheme.Modules.pullback U₃.ι).obj S.obj ≅ 𝟙_ U₃.toScheme.Modules :=
    ((Scheme.Modules.restrictFunctorIsoPullback U₃.ι).app S.obj).symm ≪≫
      Scheme.Modules.restrictIsoFreeOfOverIsoFree S.obj U₃ t₃.symm ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit U₃.toScheme.ringCatSheaf
  let j₃ : W.toScheme ⟶ U₃.toScheme := X.homOfLE hWU₃
  have hj₃ : j₃ ≫ U₃.ι = W.ι := X.homOfLE_ι hWU₃
  let eSW : (Scheme.Modules.pullback W.ι).obj S.obj ≅ 𝟙_ W.toScheme.Modules :=
    ((Scheme.Modules.pullbackCongr hj₃).symm.app S.obj) ≪≫
      ((Scheme.Modules.pullbackComp j₃ U₃.ι).symm.app S.obj) ≪≫
      (Scheme.Modules.pullback j₃).mapIso eSU₃ ≪≫
      Scheme.Modules.pullbackObjUnitIso j₃
  refine ⟨W, hW, hxW, hEfree, hEfin, hFfree, hFfin, ?_⟩
  let φW : Γ(E₀d.obj, W) →ₗ[Γ(X, W)] Γ(F₀.obj, W) :=
    ((Scheme.Modules.sectionsFunctor W).map (brillEvalHom C n f hg P₀ hP₀ R hR).hom).hom
  -- Prove `φW.kerDimIdeal (r + 1) = ⊤` by contradiction via Nullstellensatz.
  by_contra hne
  obtain ⟨𝔪, h𝔪Max, hle⟩ := Ideal.exists_le_maximal (φW.kerDimIdeal (r + 1)) hne
  let z : W.toScheme := hW.isoSpec.inv ⟨𝔪, h𝔪Max.isPrime⟩
  have hzc : IsClosed ({z} : Set W.toScheme) := by
    have hclosedSpec : IsClosed ({(⟨𝔪, h𝔪Max.isPrime⟩ : PrimeSpectrum Γ(X, W))} :
        Set (PrimeSpectrum Γ(X, W))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr h𝔪Max
    have hpre : hW.isoSpec.hom.base ⁻¹' {(⟨𝔪, h𝔪Max.isPrime⟩ : PrimeSpectrum Γ(X, W))} = {z} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hw
        have h1 := congrArg hW.isoSpec.inv.base hw
        change (hW.isoSpec.hom ≫ hW.isoSpec.inv) w = z at h1
        rwa [Iso.hom_inv_id] at h1
      · rintro rfl
        change (hW.isoSpec.inv ≫ hW.isoSpec.hom) ⟨𝔪, h𝔪Max.isPrime⟩ = _
        rw [Iso.inv_hom_id]
        rfl
    rw [← hpre]
    exact hclosedSpec.preimage hW.isoSpec.hom.continuous
  have _ : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstance
  let yW : Spec (.of k) ⟶ W.toScheme :=
    pointOfClosedPoint (W.ι ≫ (X ↘ Spec (.of k))) z hzc
  have hyW : yW ≫ W.ι ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) :=
    pointOfClosedPoint_comp (W.ι ≫ (X ↘ Spec (.of k))) z hzc
  let ρ : Γ(X, W) →+* k := (Spec.preimage (yW ≫ hW.isoSpec.hom)).hom
  let _ : Algebra Γ(X, W) k := ρ.toAlgebra
  have hkerρ : RingHom.ker ρ = 𝔪 := by
    have hSpec : Spec.map (CommRingCat.ofHom ρ) = yW ≫ hW.isoSpec.hom := Spec.map_preimage _
    have hpt : (Spec.map (CommRingCat.ofHom ρ)) (IsLocalRing.closedPoint k) =
        ⟨𝔪, h𝔪Max.isPrime⟩ := by
      rw [hSpec]
      change hW.isoSpec.hom (yW (IsLocalRing.closedPoint k)) = _
      rw [pointOfClosedPoint_apply (W.ι ≫ (X ↘ Spec (.of k))) z hzc (IsLocalRing.closedPoint k)]
      change (hW.isoSpec.inv ≫ hW.isoSpec.hom) ⟨𝔪, h𝔪Max.isPrime⟩ = _
      rw [Iso.inv_hom_id]
      rfl
    have hval := congrArg PrimeSpectrum.asIdeal hpt
    have hlhs : ((Spec.map (CommRingCat.ofHom ρ)) (IsLocalRing.closedPoint k)).asIdeal =
        RingHom.ker ρ := by
      ext a
      change ρ a ∈ (IsLocalRing.closedPoint k).asIdeal ↔ ρ a = 0
      rw [show (IsLocalRing.closedPoint k).asIdeal = IsLocalRing.maximalIdeal k from rfl,
        IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    exact hlhs.symm.trans hval
  -- Base change `φW` to `k`: `kerDimIdeal (r + 1) = ⊥`, so `r + 1 ≤ finrank k (ker φW_k)`.
  have hbot : (φW.baseChange k).kerDimIdeal (r + 1) = ⊥ := by
    rw [φW.kerDimIdeal_baseChange (S := k), Ideal.map_eq_bot_iff_le_ker]
    exact hle.trans (le_of_eq hkerρ.symm)
  have hdimPhi : r + 1 ≤ Module.finrank k (LinearMap.ker (φW.baseChange k)) :=
    (LinearMap.kerDimIdeal_eq_bot_iff (φW.baseChange k)).mp hbot
  -- Conjugate `φW` to `ψW = brillEvalRaw` on `W`.
  obtain ⟨e1, e2, hconj⟩ := brillEvalHom_conjugate_brillEvalRaw C n f hg P₀ hP₀ R hR W eSW
  let ψW := ((Scheme.Modules.sectionsFunctor W).map (brillEvalRaw C n f hg P₀ hP₀ R hR)).hom
  let eKerConj : LinearMap.ker (φW.baseChange k) ≃ₗ[k] LinearMap.ker (ψW.baseChange k) :=
    kerEquivOfConjBaseChange φW ψW e1 e2 hconj
  -- Combine with fiber base change and multi-point evaluation kernel.
  let y : Spec (.of k) ⟶ X := yW ≫ W.ι
  have hy : y ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by simpa [y] using hyW
  let My := (InvertibleSheaf.pullback (fiberSection C n y hy)).obj (poincareSheaf C n P₀ hP₀)
  obtain ⟨eKerBC⟩ := nonempty_linearEquiv_ker_brillEvalRaw_baseChange C n f hg P₀ hP₀ R hR
    W hW yW hyW
  obtain ⟨eKerCurve⟩ := nonempty_linearEquiv_ker_multiPointEval C My R hR hInj
  let L : InvertibleSheaf C.toScheme := twistNegPoints C My R hR
  have hfinL : r + 1 ≤ Module.finrank k (Cohomology L.obj 0) := by
    rw [← (eKerConj.trans (eKerBC.trans eKerCurve)).finrank_eq]
    exact hdimPhi
  have hdegL : L.eulerDegree k = d := by
    rw [eulerDegree_twistNegPoints, eulerDegree_pullback_poincareSheaf C n hg P₀ hP₀ y hy, hd]
  exact hno ⟨L, (InvertibleSheaf.inBrillNoetherLocus_iff k).mpr ⟨hdegL, hfinL⟩⟩

end DeterminantalNonvanishing

end AlgebraicGeometry.BrillNoetherModuli.CurvePowerLocus
