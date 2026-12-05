/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Sheaves.MayerVietoris
public import PaperLib.AlgebraicGeometry.Picard.Basic
public import PaperLib.AlgebraicGeometry.Picard.Cech
public import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.Topology.Sheaves.Cech.Functoriality
public import TauCeti.Topology.Sheaves.Cohomology.Pullback

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import PaperLib.AlgebraicGeometry.Picard.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.LongExactSequence
import TauCeti.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import TauCeti.Topology.Sheaves.Cech.DegreeOne
import TauCeti.Topology.Sheaves.Cech.LocallyZero
import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.Topology.Sheaves.Cohomology.Restriction
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.InjectiveImage

/-!
# Picard Group and Degree-One Zariski Cohomology of the Projective Line Over Local Rings

Zariski-cohomological foundation for étale proper base change on `ℙ¹_A`:
1. Base change `ℙ¹_S ⟶ ℙ¹_R`, `R ≃+* Γ(ℙ¹_R, ⊤)`, `GL₂(R)`, and `Pic(ℙ¹_A) ≃+ Pic(ℙ¹_k) ≃+ ℤ`.
2. Degree-`1` Čech–sheaf comparison `ČH¹(X, F) ≃+ H¹(X, F)` and `Pic(X) ≃+ H¹_Zar(X, 𝒪_X^×)`.
3. Mayer–Vietoris twisting class `twistingZariskiClass R ∈ H¹_Zar(ℙ¹_R, 𝒪^×)`, base-change
   functoriality, diagonal `GL₂` invariance, and `H¹_Zar(ℙ¹_A, 𝒪^×) ≃+ ℤ ≃+ H¹_Zar(ℙ¹_k, 𝒪^×)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, LNM 269, 270, 305, Springer, 1972–1973.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open scoped TensorProduct Polynomial

universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle

/-! ### Part 1: Projective line base change, `GL₂`-action, and `Pic(ℙ¹_A) ≃+ ℤ` -/
section LocalPicard
attribute [local instance] Scheme.Modules.sectionsBaseModule

/-- The `i`-th standard affine chart `D₊(Xᵢ)` of `ℙ¹_R`. -/
abbrev projectiveLineChartOpen (R : Type u) [CommRing R] (i : Fin 2) : (projectiveLine R).Opens :=
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
    (projectiveLine.coord R i)

/-- The twisting invertible sheaf `𝒪(n)` on `ℙ¹_R` for any commutative ring `R` and integer `n`. -/
@[expose] def projectiveLineTwistingSheaf (R : Type u) [CommRing R] (n : ℤ) :
    InvertibleSheaf (projectiveLine R) :=
  ObjectProperty.FullSubcategory.mk
    (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n)
    inferInstance

/-- The Picard class `[𝒪(n)]` on `ℙ¹_R`. -/
@[expose] def projectiveLineTwistingClass (R : Type u) [CommRing R] (n : ℤ) :
    LineBundleClass (projectiveLine R) := LineBundleClass.mk (projectiveLineTwistingSheaf R n)

/-- Graded ring homomorphism `Sym_R(R²) →+*ᵍ Sym_S(S²)` induced by `φ : R →+* S`. -/
def projectiveLineGradedHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S) :=
  let : Algebra R (_root_.SymmetricAlgebra S (Fin 2 → S)) :=
    ((algebraMap S (_root_.SymmetricAlgebra S (Fin 2 → S))).comp φ).toAlgebra
  let h : (Fin 2 → R) →ₗ[R] _root_.SymmetricAlgebra S (Fin 2 → S) :=
    { toFun v := _root_.SymmetricAlgebra.ι S (Fin 2 → S) (fun i ↦ φ (v i))
      map_add' v w := by
        rw [show (fun i ↦ φ ((v + w) i)) = (fun i ↦ φ (v i)) + (fun i ↦ φ (w i)) from
          funext fun i ↦ map_add φ (v i) (w i), map_add]
      map_smul' r v := by
        rw [show (fun i ↦ φ ((r • v) i)) = φ r • (fun i ↦ φ (v i)) from
          funext fun i ↦ map_mul φ r (v i), map_smul, RingHom.id_apply, Algebra.smul_def,
          Algebra.smul_def]; rfl }
  let g := SymmetricAlgebra.lift h
  { toRingHom := g.toRingHom
    map_mem {n a} ha := by
      induction ha using Submodule.pow_induction_on_left' with
      | algebraMap r =>
        change g (algebraMap R _ r) ∈ _
        rw [AlgHom.commutes]; exact SetLike.algebraMap_mem_graded _ (φ r)
      | add x y _ _ _ hx hy => change g (x + y) ∈ _; rw [map_add]; exact add_mem hx hy
      | mem_mul m hm i x _ ih =>
        obtain ⟨v, rfl⟩ := hm; change g (_root_.SymmetricAlgebra.ι R (Fin 2 → R) v * x) ∈ _
        rw [map_mul, show g (_root_.SymmetricAlgebra.ι R (Fin 2 → R) v) = h v from
          SymmetricAlgebra.lift_ι_apply h v, Nat.succ_eq_add_one, add_comm i 1]
        exact SetLike.mul_mem_graded
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule S (Fin 2 → S) _) ih }

/-- Action of `projectiveLineGradedHom φ` on linear generators `ι v`. -/
@[simp] theorem projectiveLineGradedHom_ι {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin 2 → R) :
    projectiveLineGradedHom φ (_root_.SymmetricAlgebra.ι R (Fin 2 → R) v) =
      _root_.SymmetricAlgebra.ι S (Fin 2 → S) (fun i ↦ φ (v i)) :=
  let : Algebra R (_root_.SymmetricAlgebra S (Fin 2 → S)) :=
    ((algebraMap S (_root_.SymmetricAlgebra S (Fin 2 → S))).comp φ).toAlgebra
  SymmetricAlgebra.lift_ι_apply _ v

/-- Action of `projectiveLineGradedHom φ` on scalars `algebraMap R _ r`. -/
@[simp] theorem projectiveLineGradedHom_algebraMap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : R) :
    projectiveLineGradedHom φ (algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R)) r) =
      algebraMap S (_root_.SymmetricAlgebra S (Fin 2 → S)) (φ r) :=
  let : Algebra R (_root_.SymmetricAlgebra S (Fin 2 → S)) :=
    ((algebraMap S (_root_.SymmetricAlgebra S (Fin 2 → S))).comp φ).toAlgebra
  AlgHom.commutes (SymmetricAlgebra.lift _) r

/-- Action of `projectiveLineGradedHom φ` on homogeneous coordinates `Xᵢ`. -/
@[simp] theorem projectiveLineGradedHom_coord {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (i : Fin 2) :
    projectiveLineGradedHom φ (projectiveLine.coord R i) = projectiveLine.coord S i := by
  have hcoord (T : Type u) [CommRing T] (j : Fin 2) :
      projectiveLine.coord T j = _root_.SymmetricAlgebra.ι T (Fin 2 → T) (Pi.single j 1) := by
    have := projectiveLine.ι_eq_smul_coord_add_smul_coord T j (Pi.single j 1)
    fin_cases j <;> simp at this <;> exact this.symm
  rw [hcoord R i, hcoord S i, projectiveLineGradedHom_ι]; congr 1; ext j
  by_cases h : j = i <;> [subst h; skip] <;> simp [Pi.single_eq_of_ne, *]

/-- The irrelevant ideal of `Sym_S(S²)` lies in the image of that of `Sym_R(R²)`. -/
theorem irrelevant_le_map_projectiveLineGradedHom {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)) ≤
      (HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))).map
          (projectiveLineGradedHom φ) := by
  classical
  let 𝒜S := TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)
  intro x hx; rw [← DirectSum.sum_support_decompose 𝒜S x]; refine Ideal.sum_mem _ fun n _ ↦ ?_
  cases n with
  | zero =>
    rw [show (DirectSum.decompose 𝒜S x 0 : _root_.SymmetricAlgebra S (Fin 2 → S)) = 0 from
      (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hx]; exact Ideal.zero_mem _
  | succ k =>
    have h1 : (DirectSum.decompose 𝒜S x (k + 1) : _root_.SymmetricAlgebra S (Fin 2 → S)) ∈
        𝒜S 1 * 𝒜S k :=
      (show (LinearMap.range (_root_.SymmetricAlgebra.ι S (Fin 2 → S))) ^ (k + 1) =
        (LinearMap.range (_root_.SymmetricAlgebra.ι S (Fin 2 → S))) ^ 1 *
          (LinearMap.range (_root_.SymmetricAlgebra.ι S (Fin 2 → S))) ^ k by
        rw [pow_one, pow_succ']) ▸ (DirectSum.decompose 𝒜S x (k + 1)).2
    refine Submodule.mul_induction_on h1 (fun a ha b _ ↦ ?_) (fun _ _ hu hv ↦ Ideal.add_mem _ hu hv)
    obtain ⟨v, rfl⟩ : a ∈ LinearMap.range (_root_.SymmetricAlgebra.ι S (Fin 2 → S)) := by
      simpa only [𝒜S, TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_one] using ha
    rw [projectiveLine.ι_eq_smul_coord_add_smul_coord S 0 v, add_mul, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.smul_def, Algebra.smul_def]
    let I := (HomogeneousIdeal.map (projectiveLineGradedHom φ) (HomogeneousIdeal.irrelevant
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)))).toIdeal
    have hmem (i : Fin 2) : projectiveLine.coord S i ∈ I :=
      projectiveLineGradedHom_coord φ i ▸ Ideal.mem_map_of_mem _
        ((HomogeneousIdeal.mem_irrelevant_iff _ _).mpr
          (DirectSum.decompose_of_mem_ne _ (projectiveLine.coord_mem R i) one_ne_zero))
    exact I.add_mem (I.mul_mem_left _ (I.mul_mem_right _ (hmem 0)))
      (I.mul_mem_left _ (I.mul_mem_right _ (hmem (Fin.rev 0))))

/-- Functorial base-change morphism `ℙ¹_S ⟶ ℙ¹_R` induced by `φ : R →+* S`. -/
@[expose] def projectiveLineMap {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    projectiveLine S ⟶ projectiveLine R :=
  Proj.map (projectiveLineGradedHom φ) (irrelevant_le_map_projectiveLineGradedHom φ)

private lemma proj_map_congr {R S : Type u} [CommRing R] [CommRing S]
    {f g : TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)} (h : f = g) (hf) (hg) :
    Proj.map f hf = Proj.map g hg := by subst h; rfl

private lemma gradedRingHom_ext_sym {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {f₁ f₂ : TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)}
    (hc₁ : ∀ r, f₁ (algebraMap R _ r) = algebraMap S _ (φ r))
    (hc₂ : ∀ r, f₂ (algebraMap R _ r) = algebraMap S _ (φ r))
    (hι : ∀ v, f₁ (_root_.SymmetricAlgebra.ι R (Fin 2 → R) v) =
      f₂ (_root_.SymmetricAlgebra.ι R (Fin 2 → R) v)) : f₁ = f₂ := by
  let : Algebra R (_root_.SymmetricAlgebra S (Fin 2 → S)) :=
    ((algebraMap S (_root_.SymmetricAlgebra S (Fin 2 → S))).comp φ).toAlgebra
  let g₁ : _root_.SymmetricAlgebra R (Fin 2 → R) →ₐ[R] _root_.SymmetricAlgebra S (Fin 2 → S) :=
    { toRingHom := f₁.toRingHom, commutes' := hc₁ }
  let g₂ : _root_.SymmetricAlgebra R (Fin 2 → R) →ₐ[R] _root_.SymmetricAlgebra S (Fin 2 → S) :=
    { toRingHom := f₂.toRingHom, commutes' := hc₂ }
  exact GradedRingHom.ext fun x ↦
    AlgHom.congr_fun (SymmetricAlgebra.algHom_ext (LinearMap.ext hι) : g₁ = g₂) x

/-- Identity functoriality of `projectiveLineMap`. -/
@[simp] theorem projectiveLineMap_id (R : Type u) [CommRing R] :
    projectiveLineMap (RingHom.id R) = 𝟙 (projectiveLine R) := by
  rw [projectiveLineMap, ← Proj.map_id]; exact proj_map_congr (gradedRingHom_ext_sym (RingHom.id R)
    (projectiveLineGradedHom_algebraMap _) (fun _ ↦ rfl) fun v ↦ by simp) _ _

/-- Composition functoriality of `projectiveLineMap`. -/
@[simp] theorem projectiveLineMap_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) :
    projectiveLineMap (ψ.comp φ) = projectiveLineMap ψ ≫ projectiveLineMap φ := by
  rw [projectiveLineMap, projectiveLineMap, projectiveLineMap, ← Proj.map_comp]
  exact proj_map_congr (gradedRingHom_ext_sym (ψ.comp φ) (projectiveLineGradedHom_algebraMap _)
    (fun r ↦ by change projectiveLineGradedHom ψ (projectiveLineGradedHom φ _) = _; simp)
    fun v ↦ by change projectiveLineGradedHom (ψ.comp φ) _ =
      projectiveLineGradedHom ψ (projectiveLineGradedHom φ _); simp) _ _

/-- The pullback of `𝒪(n)` along `projectiveLineMap φ : ℙ¹_S ⟶ ℙ¹_R` is isomorphic to `𝒪(n)`. -/
def projectiveLineMapPullbackTwistingIso {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℤ) :
    (Scheme.Modules.pullback (projectiveLineMap φ)).obj (projectiveLineTwistingSheaf R n).obj ≅
      (projectiveLineTwistingSheaf S n).obj :=
  Proj.pullbackTwistingSheafIso (projectiveLineGradedHom φ)
    (irrelevant_le_map_projectiveLineGradedHom φ) (projectiveLine.coord R)
    (projectiveLine.coord_mem R) (projectiveLine.iSup_basicOpen_coord_eq_top R) n

/-- Base change along any ring homomorphism preserves the Picard class `[𝒪(n)]` on `ℙ¹`. -/
@[simp] theorem projectiveLineTwistingClass_pullback_map {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℤ) :
    LineBundleClass.pullback (projectiveLineMap φ) (projectiveLineTwistingClass R n) =
      projectiveLineTwistingClass S n :=
  (LineBundleClass.pullback_mk _ _).trans
    ((LineBundleClass.mk_eq_mk_iff).mpr ⟨projectiveLineMapPullbackTwistingIso φ n⟩)

/-- `projectiveLineMap (algebraMap R S)` agrees with `Proj.symmetricAlgebraBaseChangeIso`. -/
theorem projectiveLineMap_algebraMap_eq_comp (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] :
    projectiveLineMap (algebraMap R S) =
      (Proj.symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S (Fin 2))).hom ≫
        (Proj.symmetricAlgebraScalarTensorIso R S (Fin 2 → R)).hom ≫
          Proj.baseChangeProjection
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) S := by
  let eL := TensorProduct.piScalarRight R S S (Fin 2)
  rw [Proj.symmetricAlgebraMapIso_hom, Proj.symmetricAlgebraScalarTensorIso_hom,
    Proj.baseChangeProjection_def, ← Proj.map_comp, ← Proj.map_comp, projectiveLineMap]
  refine proj_map_congr (gradedRingHom_ext_sym (algebraMap R S)
    (projectiveLineGradedHom_algebraMap _) (fun r ↦ ?_) fun v ↦ ?_) _ _
  · change SymmetricAlgebra.gradedMap S eL.toLinearMap
      (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom (1 ⊗ₜ[R] algebraMap R _ r)) = _
    rw [TensorProduct.scalarTensorGradedAlgHom_apply, ← Algebra.TensorProduct.includeRight_apply,
      AlgHom.commutes (Algebra.TensorProduct.includeRight (R := R) (A := S)),
      IsScalarTower.algebraMap_apply R S (S ⊗[R] _root_.SymmetricAlgebra R (Fin 2 → R)) r,
      AlgHomClass.commutes (SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S))
        (algebraMap R S r), SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]
  · change projectiveLineGradedHom (algebraMap R S) (_root_.SymmetricAlgebra.ι R (Fin 2 → R) v) =
      SymmetricAlgebra.gradedMap S eL.toLinearMap
        (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom
          (1 ⊗ₜ[R] _root_.SymmetricAlgebra.ι R _ v))
    rw [projectiveLineGradedHom_ι, TensorProduct.scalarTensorGradedAlgHom_apply,
      SymmetricAlgebra.gradedMap_apply]; simp [eL, Algebra.smul_def]

/-- The base-change square for `projectiveLineMap (algebraMap R S)` is cartesian. -/
theorem isPullback_projectiveLineMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    IsPullback (projectiveLineMap (algebraMap R S)) (projectiveLine S ↘ Spec (.of S))
      (projectiveLine R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [projectiveLineMap_algebraMap_eq_comp, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
    TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  refine (Proj.isPullback_symmetricAlgebra_baseChange R S (Fin 2 → R)).of_iso
    (Proj.symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S (Fin 2))).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc])
    (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp,
      Proj.symmetricAlgebraMapIso_hom_projToSpec]) (by simp) (by simp)

/-- Commutativity of `projectiveLineMap φ` with the structure morphisms to `Spec`. -/
@[reassoc] theorem projectiveLineMap_comp_over {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    projectiveLineMap φ ≫ (projectiveLine R ↘ Spec (.of R)) =
      (projectiveLine S ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom φ) := by
  let : Algebra R S := φ.toAlgebra; exact (isPullback_projectiveLineMap R S).w

/-- The closed-fiber morphism `ℙ¹_k ⟶ ℙ¹_A` for a local ring `A` with residue field `k`. -/
@[expose] def projectiveLineClosedFiber (A : Type u) [CommRing A] [IsLocalRing A] :
    projectiveLine (IsLocalRing.ResidueField A) ⟶ projectiveLine A :=
  projectiveLineMap (IsLocalRing.residue A)

/-- The closed-fiber square for `ℙ¹_k ↪ ℙ¹_A` is cartesian. -/
theorem isPullback_projectiveLineClosedFiber (A : Type u) [CommRing A] [IsLocalRing A] :
    IsPullback (projectiveLineClosedFiber A)
      (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec (.of (IsLocalRing.ResidueField A)))
      (projectiveLine A ↘ Spec (.of A)) (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) :=
  isPullback_projectiveLineMap A (IsLocalRing.ResidueField A)

/-- Canonical ring isomorphism `R ≃+* Γ(ℙ¹_R, ⊤)` induced by `π : ℙ¹_R ⟶ Spec R`. -/
@[expose] def projectiveLineGlobalSectionsEquiv (R : Type u) [CommRing R] :
    R ≃+* Γ(projectiveLine R, ⊤) :=
  RingEquiv.ofBijective ((Scheme.ΓSpecIso (.of R)).inv ≫
    (projectiveLine R ↘ Spec (.of R)).appTop).hom (by
      rw [show (⇑(((Scheme.ΓSpecIso (.of R)).inv ≫
          (projectiveLine R ↘ Spec (.of R)).appTop).hom) : R → _) =
          Scheme.Modules.baseRingToGlobalSections R (projectiveLine R) from
        funext fun r ↦ (Scheme.Modules.baseRingToGlobalSections_apply R (projectiveLine R) r).symm]
      exact projectiveLine.bijective_baseRingToGlobalSections R)

/-- Invertibility of `n` in `R` implies invertibility of `n` in `Γ(ℙ¹_R, ⊤)`. -/
theorem isUnit_nat_projectiveLine {R : Type u} [CommRing R] {n : ℕ} (hn : IsUnit (n : R)) :
    IsUnit (n : Γ(projectiveLine R, ⊤)) := by
  simpa only [map_natCast] using hn.map ((Scheme.ΓSpecIso (.of R)).inv ≫
    (projectiveLine R ↘ Spec (.of R)).appTop).hom

/-- Linear equivalence on `R²` associated to an element of `GL₂(R)`. -/
@[expose] def gl2ToLinearEquiv (R : Type u) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R →* ((Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) where
  toFun g := LinearEquiv.ofLinearMap (Matrix.toLin' g.1) (Matrix.toLin' (↑g⁻¹ : Matrix _ _ R))
    (by rw [← Matrix.toLin'_mul, show g.1 * (↑g⁻¹ : Matrix _ _ R) = 1 from
          congrArg Units.val (mul_inv_cancel g), Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, show (↑g⁻¹ : Matrix _ _ R) * g.1 = 1 from
          congrArg Units.val (inv_mul_cancel g), Matrix.toLin'_one])
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp [Matrix.mulVec_mulVec]

/-- The `GL₂(R)` linear action on `ℙ¹_R` via `Proj.symmetricAlgebraAut`. -/
@[expose] def projectiveLineGL2Aut (R : Type u) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R →* Aut (projectiveLine R) :=
  (Proj.symmetricAlgebraAut R (M := Fin 2 → R)).comp (gl2ToLinearEquiv R)

/-- Every `g ∈ GL₂(R)` lies over `Spec R`. -/
theorem projectiveLineGL2Aut_comp_over (R : Type u) [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    (projectiveLineGL2Aut R g).asIso.hom ≫ (projectiveLine R ↘ Spec (.of R)) =
      (projectiveLine R ↘ Spec (.of R)) := by
  rw [projectiveLineGL2Aut, MonoidHom.comp_apply, Proj.symmetricAlgebraAut_apply,
    TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  exact Proj.symmetricAlgebraMapIso_hom_projToSpec R (gl2ToLinearEquiv R g).symm

private theorem flat_sections_invertibleSheaf_projectiveLine_overlap (R : Type u) [CommRing R]
    (L : InvertibleSheaf (projectiveLine R))
    (hInter : IsAffineOpen (projectiveLineChartOpen R 0 ⊓ projectiveLineChartOpen R 1)) :
    Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj L.obj).obj
      (op (projectiveLineChartOpen R 0 ⊓ projectiveLineChartOpen R 1))) := by
  let U' : (projectiveLine R).Opens := projectiveLine.awayι R 0 ''ᵁ ⊤
  have hU' : IsAffineOpen U' := projectiveLine.isAffineOpen_image_awayι_top R 0
  refine Scheme.Modules.flat_sections_of_flat_stalk R L.obj hInter fun x ↦ ?_
  let xU : U' := ⟨x.1, by
    change x.1 ∈ projectiveLine.awayι R 0 ''ᵁ ⊤
    rw [projectiveLine.image_awayι_top R 0]; exact x.2.1⟩
  let : Algebra R Γ(projectiveLine R, U') :=
    (((projectiveLine R).baseRingToStructurePresheaf R).app (op U')).hom.toAlgebra
  have : Module.Flat R Γ(projectiveLine R, U') := by
    let eU := projectiveLine.chartSectionsEquiv R 0
    have hcomm (r : R) : eU (algebraMap R Γ(projectiveLine R, U') r) = algebraMap R R[X] r := by
      rw [show algebraMap R Γ(projectiveLine R, U') r =
          ((projectiveLine R ↘ Spec (.of R)).appLE ⊤ U' le_top) ((Scheme.ΓSpecIso (.of R)).inv r)
        from congr($(Scheme.baseRingToStructurePresheaf_app_eq_appLE R (projectiveLine R) U') r),
        projectiveLine.chartSectionsEquiv_appLE]; simp [Polynomial.algebraMap_eq]
    exact Module.Flat.of_linearEquiv
      { toFun := eU, invFun := eU.symm, left_inv := eU.symm_apply_apply
        right_inv := eU.apply_symm_apply, map_add' := map_add eU
        map_smul' r a := by change eU (algebraMap R _ r * a) = r • eU a
                            rw [map_mul, hcomm, Algebra.smul_def] }
  let : Algebra Γ(projectiveLine R, U') ((projectiveLine R).presheaf.stalk x.1) :=
    ((projectiveLine R).presheaf.germ U' x.1 xU.2).hom.toAlgebra
  have := hU'.isLocalization_stalk xU
  have : Module.Flat Γ(projectiveLine R, U') ((projectiveLine R).presheaf.stalk x.1) :=
    IsLocalization.flat _ (hU'.primeIdealOf xU).asIdeal.primeCompl
  have := (projectiveLine R).isScalarTower_base_section_stalk R xU
  have : Module.Flat R ((projectiveLine R).presheaf.stalk x.1) :=
    Module.Flat.trans R Γ(projectiveLine R, U') _
  have := L.property; have := Scheme.Modules.free_stalk_of_isInvertible L.obj x.1
  exact Module.Flat.trans R ((projectiveLine R).presheaf.stalk x.1) (L.obj.presheaf.stalk x.1)

/-- For any local ring `A`, closed-fiber restriction `Pic(ℙ¹_A) →* Pic(ℙ¹_k)` is injective. -/
theorem projectiveLineClosedFiber_pullback_picard_injective (A : Type u) [CommRing A]
    [IsLocalRing A] :
    Function.Injective (LineBundleClass.pullbackHom (projectiveLineClosedFiber A)) := by
  let k := IsLocalRing.ResidueField A; let i₀ := projectiveLineClosedFiber A
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)
  let U : (projectiveLine A).Opens := Proj.basicOpen 𝒜 (projectiveLine.coord A 0)
  let V : (projectiveLine A).Opens := Proj.basicOpen 𝒜 (projectiveLine.coord A 1)
  have hU : IsAffineOpen U := projectiveLine.isAffineOpen_basicOpen_coord A 0
  have hV : IsAffineOpen V := projectiveLine.isAffineOpen_basicOpen_coord A 1
  have hInter : IsAffineOpen (U ⊓ V) := (Proj.basicOpen_mul 𝒜 _ _).symm ▸
    Proj.isAffineOpen_basicOpen 𝒜 _ (SetLike.mul_mem_graded (projectiveLine.coord_mem A 0)
      (projectiveLine.coord_mem A 1)) (by omega)
  have hUV : U ⊔ V = ⊤ := projectiveLine.basicOpen_coord_sup_eq_top A
  rw [injective_iff_map_eq_one]; intro a ha
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨eFib⟩ : Nonempty ((Scheme.Modules.pullback i₀).obj L.obj ≅
      (InvertibleSheaf.trivial (projectiveLine k)).obj) := by
    rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_one_iff] at ha
    obtain ⟨e⟩ := ha
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj i₀ L).symm ≪≫ e ≪≫
      (InvertibleSheaf.trivialObjIsoUnit (projectiveLine k)).symm⟩
  have hH1_fib : Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback i₀).obj L.obj)
      1) :=
    have := projectiveLine.subsingleton_cohomology_one_trivial k
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eFib 1).toEquiv.subsingleton
  have : L.obj.IsQuasicoherent := inferInstance
  have : TauCeti.SheafOfModules.IsInvertible (R := (projectiveLine A).ringCatSheaf) L.obj :=
    L.property
  let FL : _root_.SheafOfModules (projectiveLine A).ringCatSheaf := L.obj
  have : L.obj.IsLocallyFree := inferInstanceAs FL.IsLocallyFree
  have : L.obj.IsFiniteType := inferInstanceAs FL.IsFiniteType
  have : Module.Finite A (Scheme.Modules.Cohomology L.obj 1) :=
    projectiveLine.finite_cohomology_one A L.obj
  have hpb := isPullback_projectiveLineClosedFiber A
  have hH1_A : Subsingleton (Scheme.Modules.Cohomology L.obj 1) := by
    let p₀ : PrimeSpectrum A := IsLocalRing.closedPoint A
    let eLoc : A ≃ₐ[A] Localization.AtPrime p₀.asIdeal :=
      IsLocalization.atUnits A p₀.asIdeal.primeCompl (S := Localization.AtPrime p₀.asIdeal)
        fun _ hs ↦ IsLocalRing.notMem_maximalIdeal.mp hs
    let eRes : k ≃+* p₀.asIdeal.ResidueField := IsLocalRing.ResidueField.mapEquiv eLoc.toRingEquiv
    have hRes_comm : eRes.toRingHom.comp (IsLocalRing.residue A) =
        algebraMap A p₀.asIdeal.ResidueField := by
      ext r; have : IsLocalHom eLoc.toRingEquiv.toRingHom :=
        ⟨fun a ha ↦ (eLoc.toRingEquiv.symm_apply_apply a) ▸ ha.map eLoc.toRingEquiv.symm⟩
      change IsLocalRing.ResidueField.map eLoc.toRingEquiv.toRingHom (IsLocalRing.residue A r) = _
      rw [IsLocalRing.ResidueField.map_residue, show eLoc.toRingEquiv.toRingHom r =
          algebraMap A (Localization.AtPrime p₀.asIdeal) r from eLoc.commutes r,
        IsScalarTower.algebraMap_apply A (Localization.AtPrime p₀.asIdeal)]; rfl
    let isoSpec := (Scheme.Spec.mapIso eRes.toCommRingCatIso.op).symm
    let isoFib : projectiveLine k ≅ projectiveLine p₀.asIdeal.ResidueField :=
      { hom := projectiveLineMap eRes.symm.toRingHom, inv := projectiveLineMap eRes.toRingHom
        hom_inv_id := by rw [← projectiveLineMap_comp, show eRes.symm.toRingHom.comp eRes.toRingHom
          = RingHom.id k from RingHom.ext eRes.symm_apply_apply, projectiveLineMap_id]
        inv_hom_id := by rw [← projectiveLineMap_comp, show eRes.toRingHom.comp eRes.symm.toRingHom
          = RingHom.id _ from RingHom.ext eRes.apply_symm_apply, projectiveLineMap_id] }
    have hpb₀ : IsPullback (isoFib.inv ≫ i₀)
        (projectiveLine p₀.asIdeal.ResidueField ↘ Spec (.of p₀.asIdeal.ResidueField))
        (projectiveLine A ↘ Spec (.of A))
        (Spec.map (CommRingCat.ofHom (algebraMap A p₀.asIdeal.ResidueField))) := by
      refine hpb.of_iso isoFib (Iso.refl _) isoSpec (Iso.refl _) (by simp [i₀]) ?_ (by simp)
        (by rw [Iso.refl_hom, Category.comp_id, ← show isoSpec.inv ≫ Spec.map (CommRingCat.ofHom
          (IsLocalRing.residue A)) = Spec.map (CommRingCat.ofHom (algebraMap A
            p₀.asIdeal.ResidueField)) from by
            change Spec.map (CommRingCat.ofHom eRes.toRingHom) ≫ _ = _
            rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hRes_comm], Iso.hom_inv_id_assoc])
      rw [← Iso.inv_comp_eq, ← Category.assoc, projectiveLineMap_comp_over eRes.toRingHom,
        Category.assoc, show Spec.map (CommRingCat.ofHom eRes.toRingHom) = isoSpec.inv from rfl,
        Iso.inv_hom_id, Category.comp_id]
    have hnotmem : p₀ ∉ Module.support A (Scheme.Modules.Cohomology L.obj 1) := by
      rw [← subsingleton_cohomology_one_pullback_iff_notMem_support L.obj hU hV hInter hUV p₀ hpb₀]
      have eIso : (Scheme.Modules.pullback (isoFib.inv ≫ i₀)).obj L.obj ≅
          (Scheme.Modules.pullback isoFib.inv).obj ((Scheme.Modules.pullback i₀).obj L.obj) :=
        ((Scheme.Modules.pullbackComp isoFib.inv i₀).app L.obj).symm
      have : Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback isoFib.inv).obj ((Scheme.Modules.pullback i₀).obj L.obj))
          1) := by
        let : Algebra k p₀.asIdeal.ResidueField := eRes.toRingHom.toAlgebra
        obtain ⟨ef⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback
          (isPullback_projectiveLineMap k p₀.asIdeal.ResidueField)
          ((Scheme.Modules.pullback i₀).obj L.obj)
          (projectiveLine.isAffineOpen_basicOpen_coord k 0)
          (projectiveLine.isAffineOpen_basicOpen_coord k 1)
          (by rw [← Proj.basicOpen_mul]
              exact Proj.isAffineOpen_basicOpen _ _ (SetLike.mul_mem_graded
                (projectiveLine.coord_mem k 0) (projectiveLine.coord_mem k 1)) (by omega))
          (projectiveLine.basicOpen_coord_sup_eq_top k)
        have : Subsingleton (p₀.asIdeal.ResidueField ⊗[k]
            Scheme.Modules.Cohomology ((Scheme.Modules.pullback i₀).obj L.obj) 1) := inferInstance
        exact ef.symm.toEquiv.subsingleton
      exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso
        p₀.asIdeal.ResidueField eIso 1).toEquiv.subsingleton
    rw [← Module.support_eq_empty_iff (R := A), Set.eq_empty_iff_forall_notMem]
    exact fun p hp ↦ hnotmem
      (Module.mem_support_mono (IsLocalRing.le_maximalIdeal p.isPrime.ne_top) hp)
  have : Subsingleton (Scheme.Modules.Cohomology L.obj 1) := hH1_A
  have : Module.Flat A (((Scheme.Modules.sectionsBasePresheafFunctor A).obj L.obj).obj
      (op (U ⊓ V))) := flat_sections_invertibleSheaf_projectiveLine_overlap A L hInter
  have hbc := bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one
    hpb L.obj hU hV hInter hUV
  let eU := (InvertibleSheaf.trivialObjIsoUnit (projectiveLine k)).symm ≪≫ eFib.symm
  let t : Γ((Scheme.Modules.pullback i₀).obj L.obj, ⊤) := eU.hom.app ⊤ (1 : Γ(projectiveLine k, ⊤))
  obtain ⟨z, hz⟩ := hbc.2 ((Scheme.Modules.cohomologyZeroEquiv ((Scheme.Modules.pullback i₀).obj
    L.obj)).symm t)
  obtain ⟨x, rfl⟩ : ∃ x : Scheme.Modules.Cohomology L.obj 0, (1 : k) ⊗ₜ[A] x = z :=
    TensorProduct.inductionOn (motive := fun w ↦ ∃ x, (1 : k) ⊗ₜ[A] x = w) z
      (fun c x ↦ let ⟨r, hr⟩ := IsLocalRing.residue_surjective c; ⟨r • x, by
        rw [← hr, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl⟩)
      (fun _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ + x₂, by rw [TensorProduct.tmul_add, hx₁, hx₂]⟩)
  let s : Γ(L.obj, ⊤) := Scheme.Modules.cohomologyZeroEquiv L.obj x
  have hs : i₀.pullbackSections L.obj ⊤ s = t :=
    (i₀.cohomologyZeroEquiv_cohomologyPullback L.obj x).symm.trans (by
      rw [← show cohomologyBaseChange hpb L.obj 0 ((1 : k) ⊗ₜ[A] x) =
        i₀.cohomologyPullback L.obj 0 x from by
          simpa only [one_smul] using cohomologyBaseChange_tmul hpb L.obj 0 (1 : k) x, hz,
        (Scheme.Modules.cohomologyZeroEquiv _).apply_symm_apply])
  have hpre : i₀ ⁻¹ᵁ (L.obj.nonvanishingLocus s) = ⊤ :=
    (Scheme.Modules.nonvanishingLocus_pullbackSections_top i₀ L.obj s).symm.trans
      ((congrArg (fun u : Γ((Scheme.Modules.pullback i₀).obj L.obj, ⊤) ↦
        ((Scheme.Modules.pullback i₀).obj L.obj).nonvanishingLocus u) hs).trans
        ((Scheme.Modules.isNowhereVanishing_iff).mp <|
          (Scheme.Modules.isNowhereVanishing_hom_app eU).mpr
            (Scheme.Modules.isNowhereVanishing_unit_one ⊤)))
  refine (LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top (L := L)).mpr
    ⟨s, top_unique fun x _ ↦ by
      by_contra hx; let π := projectiveLine A ↘ Spec (.of A)
      let cpA : Spec (.of A) := IsLocalRing.closedPoint A
      obtain ⟨y, hyZ, hyπ⟩ := ((PrimeSpectrum.le_iff_specializes (π x) cpA).mp
        (IsLocalRing.le_maximalIdeal (π x).isPrime.ne_top)).mem_closed
        (π.isClosedMap _ (L.obj.nonvanishingLocus s).isOpen.isClosed_compl) ⟨x, hx, rfl⟩
      let cpK : Spec (.of k) := IsLocalRing.closedPoint k
      obtain ⟨w, hw1, _⟩ := Scheme.Pullback.exists_preimage_pullback y cpK (hyπ.trans
        (show cpA = Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) cpK from
          (IsLocalRing.comap_closedPoint (IsLocalRing.residue A)).symm))
      have hw : i₀ (hpb.isoPullback.inv w) = y := (congrArg (fun f ↦ f w) (by
        rw [Iso.inv_comp_eq]; exact hpb.isoPullback_hom_fst.symm :
          hpb.isoPullback.inv ≫ i₀ = pullback.fst π _)).trans hw1
      exact hyZ (hw ▸ (show hpb.isoPullback.inv w ∈ i₀ ⁻¹ᵁ (L.obj.nonvanishingLocus s) from
        hpre ▸ Opens.mem_top _))⟩

private lemma projectiveLine_degree_closedFiber_twisting (A : Type u) [CommRing A] [IsLocalRing A]
    (n : ℤ) :
    projectiveLine.picardDegreeEquiv (IsLocalRing.ResidueField A)
      (Additive.ofMul (LineBundleClass.pullbackHom (projectiveLineClosedFiber A)
        (projectiveLineTwistingClass A n))) = n := by
  rw [LineBundleClass.pullbackHom_apply, projectiveLineClosedFiber,
    projectiveLineTwistingClass_pullback_map, projectiveLine.picardDegreeEquiv_apply,
    toMul_ofMul, projectiveLineTwistingClass, LineBundleClass.eulerDegree_mk]
  exact projectiveLine.eulerDegree_twistingSheaf (IsLocalRing.ResidueField A) n

/-- Closed-fiber restriction induces `Pic(ℙ¹_A) ≃+ Pic(ℙ¹_k)` for any local ring `A`. -/
def projectiveLineClosedFiberPicardEquiv (A : Type u) [CommRing A] [IsLocalRing A] :
    Additive (LineBundleClass (projectiveLine A)) ≃+
      Additive (LineBundleClass (projectiveLine (IsLocalRing.ResidueField A))) :=
  AddEquiv.ofBijective (LineBundleClass.pullbackHom (projectiveLineClosedFiber A)).toAdditive
    ⟨fun _ _ h ↦ Additive.toMul.injective
      (projectiveLineClosedFiber_pullback_picard_injective A (Additive.ofMul.injective h)),
     fun b ↦ ⟨Additive.ofMul (projectiveLineTwistingClass A (projectiveLine.picardDegreeEquiv _ b)),
      (projectiveLine.picardDegreeEquiv _).injective
        (projectiveLine_degree_closedFiber_twisting A _)⟩⟩

/-- **`Pic(ℙ¹_A) ≃+ ℤ` over any local ring `A`**, sending `[𝒪(n)]` to `n`. -/
def projectiveLineLocalPicardEquiv (A : Type u) [CommRing A] [IsLocalRing A] :
    Additive (LineBundleClass (projectiveLine A)) ≃+ ℤ :=
  (projectiveLineClosedFiberPicardEquiv A).trans
    (projectiveLine.picardDegreeEquiv (IsLocalRing.ResidueField A))

/-- The inverse of `projectiveLineLocalPicardEquiv A` sends `n : ℤ` to `[𝒪(n)]`. -/
@[simp] theorem projectiveLineLocalPicardEquiv_symm_apply (A : Type u) [CommRing A] [IsLocalRing A]
    (n : ℤ) :
    (projectiveLineLocalPicardEquiv A).symm n = Additive.ofMul (projectiveLineTwistingClass A n) :=
  (projectiveLineLocalPicardEquiv A).injective
    ((AddEquiv.apply_symm_apply _ _).trans (projectiveLine_degree_closedFiber_twisting A n).symm)
end LocalPicard

/-! ### Part 2: Unconditional natural degree-one Čech–sheaf cohomology comparison -/
private local instance (priority := high) instHasSheafifyOpensAb (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  TopCat.hasSheafify_addCommGrpCat X

private local instance (priority := high) instHasExtOpensAb (X : TopCat.{u}) :
    @HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) _
      CategoryTheory.sheafIsAbelian :=
  TopCat.Sheaf.hasExt_addCommGrpCat X
section CechSheafH1

open TauCeti.CategoryTheory TauCeti.Topology
private abbrev injectiveImageCokernelSeq {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ShortComplex ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  ShortComplex.cokernelSequence (image.ι (cokernel.π (Injective.ι F)).hom)

private lemma injectiveImageCokernelSeq_locally_zero {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (W : Opens X)
    (s : (injectiveImageCokernelSeq F).X₃.obj (op W)) (x : X) (hx : x ∈ W) :
    ∃ (V : Opens X) (hVW : V ≤ W), x ∈ V ∧
      (injectiveImageCokernelSeq F).X₃.map (homOfLE hVW).op s = 0 := by
  obtain ⟨q, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).1
    (inferInstance : Epi ((injectiveImageCokernelSeq F).g.app (op W))) s
  obtain ⟨V, -, hxV, hVW, t, ht⟩ := TopCat.Sheaf.exists_mem_lift_of_epi (B := Set.univ)
    (fun _ _ V _ x hx ↦ ⟨V, trivial, hx, le_rfl⟩) (cokernel.π (Injective.ι F)) (Set.mem_univ W)
    q x hx
  refine ⟨V, hVW, hxV, (NatTrans.naturality_apply _ _ _).symm.trans <|
    (congrArg (fun y ↦ (injectiveImageCokernelSeq F).g.app (op V) y) ht).symm.trans ?_⟩
  rw [← ConcreteCategory.congr_hom (NatTrans.congr_app
    (image.fac (cokernel.π (Injective.ι F)).hom) (op V)) t]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (cokernel.condition (image.ι (cokernel.π (Injective.ι F)).hom)) (op V))
    ((factorThruImage (cokernel.π (Injective.ι F)).hom).app (op V) t)

private def cechZeroImageIsoCokernel {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).obj F.injectiveImageSequence.X₃ ≅
      (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).obj
        (cokernel (Injective.ι F)).obj := by
  let E := PointOpenCover.toFormalCoproduct (X := X)
  have hS₂ (U : PointOpenCover X) :
      ((injectiveImageCokernelSeq F).map (cechComplexFunctor U.opens)).ShortExact :=
    shortExact_map_cechComplexFunctor _ _ fun _ _ ↦
      (TauCeti.cokernelSequence_shortExact
        (image.ι (cokernel.π (Injective.ι F)).hom)).map_of_exact _
  have : Mono ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
      (image.ι (cokernel.π (Injective.ι F)).hom)) :=
    mono_cechCohomology_map_zero E (fun _ _ h ↦ h) hS₂
  have : Epi ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
      (image.ι (cokernel.π (Injective.ι F)).hom)) :=
    (ShortComplex.exact_iff_epi _ ((isZero_cechCohomology_zero_obj_of_locally_eq_zero _
      (injectiveImageCokernelSeq_locally_zero F)).eq_zero_of_tgt _)).1
      (cechCohomology_exact₂ E (fun _ _ h ↦ h) hS₂ 0)
  have : IsIso ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
      (image.ι (cokernel.π (Injective.ι F)).hom)) := isIso_of_mono_of_epi _
  exact asIso ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
    (image.ι (cokernel.π (Injective.ι F)).hom))

private lemma cechInjectiveImageShortExact {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U : PointOpenCover X) :
    (F.injectiveImageSequence.map (cechComplexFunctor U.opens)).ShortExact :=
  shortExact_map_cechComplexFunctor _ _ fun _ _ ↦ F.injectiveImageSequence_map_shortExact _

private def cechCokernelToH1 {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ((cokernel (Injective.ι F)).obj.obj (op ⊤) : Type u) →+
      ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 1).obj F.obj : Type u) :=
  ((cechCohomologyZeroIso (cokernel (Injective.ι F))).hom ≫ (cechZeroImageIsoCokernel F).inv ≫
    cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (cechInjectiveImageShortExact F) 0).hom

private lemma cechCokernelToH1_surjective {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    Function.Surjective (cechCokernelToH1 F) := by
  have hI0 : IsZero ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 1).obj
      (Injective.under F).obj) := by
    rw [IsZero.iff_id_eq_zero]; apply cechCohomology_obj_hom_ext; intro U
    exact (exactAt_cechComplexFunctor_obj_obj_of_injective U.opens
      (Injective.under F) 0).isZero_homology.eq_of_src _ _
  have hepi : Epi (cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (cechInjectiveImageShortExact F) 0) :=
    (ShortComplex.exact_iff_epi _ (hI0.eq_zero_of_tgt _)).1
      (cechCohomology_exact₁ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (cechInjectiveImageShortExact F) 0)
  dsimp only [cechCokernelToH1]; rw [← AddCommGrpCat.epi_iff_surjective]
  exact epi_comp' inferInstance (epi_comp' inferInstance hepi)

private lemma ker_cechCokernelToH1 {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (cechCokernelToH1 F).ker = ((cokernel.π (Injective.ι F)).hom.app (op ⊤)).hom.range := by
  let S := ShortComplex.mk
    ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map F.injectiveImageSequence.g)
    (cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (cechInjectiveImageShortExact F) 0)
    (cechCohomology_comp_δ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (cechInjectiveImageShortExact F) 0)
  have hex : S.Exact := cechCohomology_exact₃ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
    (cechInjectiveImageShortExact F) 0
  have hnat : ((cokernel.π (Injective.ι F)).hom.app (op ⊤)) ≫
      (cechCohomologyZeroIso (cokernel (Injective.ι F))).hom =
      (cechCohomologyZeroIso (Injective.under F)).hom ≫
        (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map
          F.injectiveImageSequence.g ≫ (cechZeroImageIsoCokernel F).hom := by
    rw [TauCeti.Topology.cechCohomologyZeroIso_hom_naturality]
    change _ ≫ (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map _ =
      _ ≫ (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map _ ≫
        (TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 0).map _
    rw [← Functor.map_comp]; congr 2; exact (image.fac (cokernel.π (Injective.ι F)).hom).symm
  ext q; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  change (cechCohomologyδ PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (cechInjectiveImageShortExact F) 0).hom ((cechZeroImageIsoCokernel F).inv.hom
      ((cechCohomologyZeroIso (cokernel (Injective.ι F))).hom.hom q)) = 0 ↔ _
  refine ⟨fun hq ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff S).mp hex _ hq
    refine ⟨(cechCohomologyZeroIso (Injective.under F)).inv.hom a,
      (AddCommGrpCat.mono_iff_injective (cechCohomologyZeroIso (cokernel (Injective.ι F))).hom).mp
        inferInstance ?_⟩
    have h1 := ConcreteCategory.congr_hom hnat
      ((cechCohomologyZeroIso (Injective.under F)).inv.hom a)
    simp only [ConcreteCategory.comp_apply] at h1; rw [h1,
      show (cechCohomologyZeroIso (Injective.under F)).hom.hom
        ((cechCohomologyZeroIso (Injective.under F)).inv.hom a) = a from
        ConcreteCategory.congr_hom (cechCohomologyZeroIso (Injective.under F)).inv_hom_id a, ha]
    exact ConcreteCategory.congr_hom (cechZeroImageIsoCokernel F).inv_hom_id _
  · subst hs; have h1 := ConcreteCategory.congr_hom hnat s
    simp only [ConcreteCategory.comp_apply] at h1
    rw [h1, show (cechZeroImageIsoCokernel F).inv.hom ((cechZeroImageIsoCokernel F).hom.hom _) = _
      from ConcreteCategory.congr_hom (cechZeroImageIsoCokernel F).hom_inv_id _]
    exact ConcreteCategory.congr_hom S.zero ((cechCohomologyZeroIso (Injective.under F)).hom.hom s)

private def sheafCokernelToH1 {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ((cokernel (Injective.ι F)).obj.obj (op ⊤) : Type u) →+ F.H 1 :=
  (Sheaf.H.δ (TauCeti.injectiveCokernelSequence_shortExact F) 0 1 rfl).comp
    (Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).symm.toAddMonoidHom

private lemma sheafCokernelToH1_surjective {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    Function.Surjective (sheafCokernelToH1 F) := fun c ↦ by
  have : Subsingleton ((Injective.under F).H 1) := Subsingleton.intro fun x y ↦
    (Abelian.Ext.eq_zero_of_injective x).trans (Abelian.Ext.eq_zero_of_injective y).symm
  obtain ⟨q, hq⟩ := Sheaf.H.longSequence_exact₁ (TauCeti.injectiveCokernelSequence_shortExact F)
    c (Subsingleton.elim _ _) rfl
  exact ⟨Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop q, by
    simpa only [sheafCokernelToH1, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply] using hq⟩

private lemma ker_sheafCokernelToH1 {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (sheafCokernelToH1 F).ker = ((cokernel.π (Injective.ι F)).hom.app (op ⊤)).hom.range := by
  ext q; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  change Sheaf.H.δ (TauCeti.injectiveCokernelSequence_shortExact F) 0 1 rfl
      ((Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).symm q) = 0 ↔ _
  refine ⟨fun hq ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Sheaf.H.longSequence_exact₃ (TauCeti.injectiveCokernelSequence_shortExact F)
      ((Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).symm q) rfl hq
    exact ⟨Sheaf.H.equiv₀ (Injective.under F) isTerminalTop a, by
      rw [Sheaf.H.equiv₀_naturality isTerminalTop (cokernel.π (Injective.ι F)) a, ha,
        AddEquiv.apply_symm_apply]⟩
  · subst hs; let a := (Sheaf.H.equiv₀ (Injective.under F) isTerminalTop).symm s
    have ha : (Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).symm
        ((cokernel.π (Injective.ι F)).hom.app (op ⊤) s) =
        Sheaf.H.map (cokernel.π (Injective.ι F)) 0 a :=
      (Sheaf.H.equiv₀ (cokernel (Injective.ι F)) isTerminalTop).injective <| by
        rw [AddEquiv.apply_symm_apply, ← Sheaf.H.equiv₀_naturality isTerminalTop]
        exact congrArg ((cokernel.π (Injective.ι F)).hom.app (op ⊤))
          ((Sheaf.H.equiv₀ (Injective.under F) isTerminalTop).apply_symm_apply s).symm
    rw [ha]; exact congr($((Sheaf.H.longSequence_exact
      (TauCeti.injectiveCokernelSequence_shortExact F) 0 1 rfl).zero 1) a)

/-- **Unconditional degree-`1` Čech–sheaf cohomology isomorphism**: `ČH¹(X, F) ≃+ H¹(X, F)` for any
topological space `X` and sheaf of abelian groups `F` on `X`. -/
def cechOneIsoSheafH1 (X : TopCat.{u})
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 1).obj F.obj : Type u) ≃+ F.H 1 :=
  ((QuotientAddGroup.quotientKerEquivOfSurjective (cechCokernelToH1 F)
      (cechCokernelToH1_surjective F)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq
      ((ker_cechCokernelToH1 F).trans (ker_sheafCokernelToH1 F).symm))).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (sheafCokernelToH1 F)
      (sheafCokernelToH1_surjective F))
end CechSheafH1

/-! ### Part 3: Mayer–Vietoris twisting class on `ℙ¹_R` and base-change functoriality -/
section ProjectiveLineMayerVietoris

/-- Canonical morphism `𝒪_Y^× ⟶ f_* 𝒪_X^×` of Zariski sheaves of units induced by `f : X ⟶ Y`. -/
@[expose] def additiveUnitPushHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Y.additiveUnitSheaf ⟶
      ((Opens.map f.base).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj X.additiveUnitSheaf where
  hom :=
    { app U := AddCommGrpCat.ofHom (Units.map (f.app U.unop).hom.toMonoidHom).toAdditive
      naturality {_ _} φ := by
        ext a; apply Additive.toMul.injective; apply Units.ext
        exact congr($(f.c.naturality φ) a.toMul.val) }

/-- Contravariant pullback `f^* : H^q_Zar(Y, 𝒪_Y^×) →+ H^q_Zar(X, 𝒪_X^×)`. -/
@[expose] def zariskiUnitCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ) :
    Y.additiveUnitSheaf.H q →+ X.additiveUnitSheaf.H q :=
  (Sheaf.H.map
    ((((Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).homEquiv _ _).symm
      (additiveUnitPushHom f)) q).comp
    (f.base.cohomologyPullback Y.additiveUnitSheaf q)

/-- Canonical isomorphism `Pic(X) ≃+ H¹_Zar(X, 𝒪_X^×)` via degree-`1` Čech cohomology. -/
@[expose] def picAddEquivZariskiH1 (X : Scheme.{u}) :
    Additive (LineBundleClass X) ≃+ X.additiveUnitSheaf.H 1 :=
  (cechCohomologyOneUnitsAddEquivPic X).symm.trans
    (cechOneIsoSheafH1 X.toTopCat X.additiveUnitSheaf)

/-- The overlap coordinate unit `T = X₁ / X₀ ∈ Γ(ℙ¹_R, D₊(X₀) ∩ D₊(X₁))ˣ`. -/
@[expose] def projectiveLineOverlapUnit (R : Type u) [CommRing R] :
    Γ(projectiveLine R, projectiveLineChartOpen R 0 ⊓ projectiveLineChartOpen R 1)ˣ :=
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
  have h01 : projectiveLine.coord R 0 * projectiveLine.coord R 1 ∈ 𝒜 2 :=
    SetLike.mul_mem_graded (projectiveLine.coord_mem R 0) (projectiveLine.coord_mem R 1)
  have hsq (i : Fin 2) : projectiveLine.coord R i ^ 2 ∈ 𝒜 2 := by
    rw [pow_two]; exact SetLike.mul_mem_graded (projectiveLine.coord_mem R i)
      (projectiveLine.coord_mem R i)
  Units.map (((projectiveLine R).presheaf.map (eqToHom (Proj.basicOpen_mul 𝒜 _ _).symm).op).hom.comp
    (Proj.awayToSection 𝒜 (projectiveLine.coord R 0 * projectiveLine.coord R 1)).hom).toMonoidHom
    (Units.mkOfMulEqOne (HomogeneousLocalization.Away.mk 𝒜 h01 1 (projectiveLine.coord R 1 ^ 2)
        (hsq 1)) (HomogeneousLocalization.Away.mk 𝒜 h01 1 (projectiveLine.coord R 0 ^ 2) (hsq 0)) <|
      by apply HomogeneousLocalization.val_injective
         simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
           HomogeneousLocalization.val_one, Localization.mk_mul]
         rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
         exact ⟨1, by simp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, pow_one]; ring⟩)

/-- Mayer–Vietoris connecting map `𝒪_X^×(U ⊓ V) →+ H¹_Zar(X, 𝒪_X^×)` for `U ⊔ V = ⊤`. -/
@[expose] def mayerVietorisUnitConnect {X : Scheme.{u}} (U V : X.Opens) (hUV : U ⊔ V = ⊤) :
    X.additiveUnitSheaf.obj.obj (op (U ⊓ V)) →+ X.additiveUnitSheaf.H 1 :=
  let S := Opens.mayerVietorisSquare U V; let htop : (⊤ : Opens X) = S.X₄ := hUV.symm
  let e0 : X.additiveUnitSheaf.obj.obj (op (U ⊓ V)) ≃+ X.additiveUnitSheaf.H' 0 S.X₁ :=
    (cohomologyZeroSectionsEquiv X.additiveUnitSheaf S.X₁).symm
  AddMonoidHom.mk' (fun s ↦ (X.additiveUnitSheaf.cohomologyPresheafObjIsoH 1 isTerminalTop).hom.hom
    (((X.additiveUnitSheaf.cohomologyPresheaf 1).map (eqToHom htop).op).hom
      ((S.δ X.additiveUnitSheaf 0 1 rfl).hom (e0 s))))
    fun _ _ ↦ by rw [map_add, map_add, map_add, map_add]

private lemma mayerVietorisUnitConnect_apply {X : Scheme.{u}} (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (s : X.additiveUnitSheaf.obj.obj (op (U ⊓ V))) :
    mayerVietorisUnitConnect U V hUV s =
      (X.additiveUnitSheaf.cohomologyPresheafObjIsoH 1 isTerminalTop).hom.hom
        (((X.additiveUnitSheaf.cohomologyPresheaf 1).map
          (eqToHom (hUV.symm : (⊤ : Opens X) = (Opens.mayerVietorisSquare U V).X₄)).op).hom
          (((Opens.mayerVietorisSquare U V).δ X.additiveUnitSheaf 0 1 rfl).hom
            ((cohomologyZeroSectionsEquiv X.additiveUnitSheaf
              (Opens.mayerVietorisSquare U V).X₁).symm s))) := rfl

/-- Naturality of `mayerVietorisUnitConnect` under any cover-preserving scheme morphism `f`. -/
theorem mayerVietorisUnitConnect_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U V : Y.Opens} (hUV : U ⊔ V = ⊤) {U' V' : X.Opens} (hU'V' : U' ⊔ V' = ⊤)
    (hU : U' = f ⁻¹ᵁ U) (hV : V' = f ⁻¹ᵁ V) (s : Y.additiveUnitSheaf.obj.obj (op (U ⊓ V))) :
    zariskiUnitCohomologyPullback f 1 (mayerVietorisUnitConnect U V hUV s) =
      mayerVietorisUnitConnect U' V' hU'V'
        ((X.additiveUnitSheaf.obj.map (eqToHom (by rw [hU, hV]; rfl)).op).hom
          ((additiveUnitPushHom f).hom.app (op (U ⊓ V)) s)) := by
  let S := Opens.mayerVietorisSquare U V; let S' := Opens.mayerVietorisSquare U' V'
  let pb := (Opens.map f.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let adj := (Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let c := (Opens.map f.base).freeYonedaSheafToSheafPullback
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let α : pb.obj Y.additiveUnitSheaf ⟶ X.additiveUnitSheaf :=
    (adj.homEquiv _ _).symm (additiveUnitPushHom f)
  let ψ : S'.toSquare ⟶ S.toSquare.map (Opens.map f.base) :=
    { τ₁ := eqToHom (by change U' ⊓ V' = (Opens.map f.base).obj (U ⊓ V); rw [hU, hV]; rfl)
      τ₂ := eqToHom (by change U' = (Opens.map f.base).obj U; exact hU)
      τ₃ := eqToHom (by change V' = (Opens.map f.base).obj V; exact hV)
      τ₄ := eqToHom (by change U' ⊔ V' = (Opens.map f.base).obj (U ⊔ V); rw [hU, hV]; rfl)
      comm₁₂ := Subsingleton.elim _ _, comm₁₃ := Subsingleton.elim _ _
      comm₂₄ := Subsingleton.elim _ _, comm₃₄ := Subsingleton.elim _ _ }
  let htop : (⊤ : Opens Y) = S.X₄ := hUV.symm; let htop' : (⊤ : Opens X) = S'.X₄ := hU'V'.symm
  let idTop : (⊤ : Opens X) ⟶ (Opens.map f.base).obj ⊤ := eqToHom rfl
  let ψ₄ : S'.X₄ ⟶ (Opens.map f.base).obj S.X₄ := ψ.τ₄
  let x₁ := Sheaf.H'.pullback pb c Y.additiveUnitSheaf 0 ψ.τ₁
    ((cohomologyZeroSectionsEquiv Y.additiveUnitSheaf S.X₁).symm s)
  let y₁ := S'.δ (pb.obj Y.additiveUnitSheaf) 0 1 rfl x₁
  let z₁ := ((pb.obj Y.additiveUnitSheaf).cohomologyPresheaf 1).map (eqToHom htop').op y₁
  have h1 : f.base.cohomologyPullback Y.additiveUnitSheaf 1 (mayerVietorisUnitConnect U V hUV s) =
      ((pb.obj Y.additiveUnitSheaf).cohomologyPresheafObjIsoH 1 isTerminalTop).hom z₁ := by
    rw [mayerVietorisUnitConnect_apply]
    refine (TopCat.Hom.cohomologyPresheafObjIsoH_hom_pullback f.base Y.additiveUnitSheaf 1
      _).symm.trans (congrArg _ (ConcreteCategory.congr_hom (show S.δ Y.additiveUnitSheaf 0 1 rfl ≫
        (Y.additiveUnitSheaf.cohomologyPresheaf 1).map (eqToHom htop).op ≫
        Sheaf.H'.pullback pb c Y.additiveUnitSheaf 1 idTop =
        Sheaf.H'.pullback pb c Y.additiveUnitSheaf 0 ψ.τ₁ ≫
          S'.δ (pb.obj Y.additiveUnitSheaf) 0 1 rfl ≫
        ((pb.obj Y.additiveUnitSheaf).cohomologyPresheaf 1).map (eqToHom htop').op by
      rw [Sheaf.H'.map_comp_pullback, show idTop ≫ (Opens.map f.base).map (eqToHom htop) =
        eqToHom htop' ≫ ψ₄ from Subsingleton.elim _ _, ← Sheaf.H'.pullback_comp_map,
        Sheaf.H'.δ_comp_pullback_assoc])
      ((cohomologyZeroSectionsEquiv Y.additiveUnitSheaf S.X₁).symm s)))
  dsimp only [zariskiUnitCohomologyPullback, AddMonoidHom.comp_apply]; rw [h1]
  have hnatIso' : Sheaf.H.map α 1
      (((pb.obj Y.additiveUnitSheaf).cohomologyPresheafObjIsoH 1 isTerminalTop).hom z₁) =
      (X.additiveUnitSheaf.cohomologyPresheafObjIsoH 1 isTerminalTop).hom
        ((((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) 1).map α).app
          (op ⊤)) z₁) :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
      ((Sheaf.cohomologyPresheafEvaluationIsoFunctorH (Opens.grothendieckTopology X) 1
        isTerminalTop).hom.naturality α) z₁).symm
  rw [hnatIso', mayerVietorisUnitConnect_apply]
  refine congrArg (X.additiveUnitSheaf.cohomologyPresheafObjIsoH 1 isTerminalTop).hom ?_
  have hnatRes := ConcreteCategory.congr_hom
    (((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) 1).map α).naturality
      (eqToHom htop').op) y₁
  have hnatδ := ConcreteCategory.congr_hom
    (S'.δ_naturality_right (pb.obj Y.additiveUnitSheaf) α 0 1 rfl) x₁
  simp only [ConcreteCategory.comp_apply] at hnatRes hnatδ
  refine hnatRes.trans (congrArg ((X.additiveUnitSheaf.cohomologyPresheaf 1).map
    (eqToHom htop').op) (hnatδ.trans (congrArg (S'.δ X.additiveUnitSheaf 0 1 rfl) ?_)))
  apply (cohomologyZeroSectionsEquiv X.additiveUnitSheaf S'.X₁).injective
  have hpb0 := (Sheaf.H'.cohomologyZeroSectionsEquiv_pullback_sheafPullback (Opens.map f.base)
    Y.additiveUnitSheaf ψ.τ₁ _).trans (congrArg (fun a ↦ (pb.obj Y.additiveUnitSheaf).obj.map
      ψ.τ₁.op ((adj.unit.app Y.additiveUnitSheaf).hom.app (op S.X₁) a))
      ((cohomologyZeroSectionsEquiv Y.additiveUnitSheaf S.X₁).apply_symm_apply s))
  refine (cohomologyZeroSectionsEquiv_naturality_right α S'.X₁ x₁).trans
    ((congrArg (α.hom.app (op S'.X₁)) hpb0).trans ?_)
  have hnatα := (ConcreteCategory.comp_apply _ _ _).symm.trans ((ConcreteCategory.congr_hom
    (α.hom.naturality ψ.τ₁.op) ((adj.unit.app Y.additiveUnitSheaf).hom.app (op S.X₁) s)).trans
      (ConcreteCategory.comp_apply _ _ _))
  have happ := congrArg (fun η ↦ η.hom.app (op S.X₁) s) (Equiv.apply_symm_apply
    (adj.homEquiv Y.additiveUnitSheaf X.additiveUnitSheaf) (additiveUnitPushHom f))
  rw [Adjunction.homEquiv_unit] at happ
  exact (hnatα.trans (congrArg (X.additiveUnitSheaf.obj.map ψ.τ₁.op) happ)).trans
    ((cohomologyZeroSectionsEquiv X.additiveUnitSheaf S'.X₁).apply_symm_apply _).symm

/-- Any unit extending to the first open chart `U` lies in `ker (mayerVietorisUnitConnect U V)`. -/
theorem mayerVietorisUnitConnect_left_eq_zero {X : Scheme.{u}} {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (u : X.additiveUnitSheaf.obj.obj (op U)) :
    mayerVietorisUnitConnect U V hUV
      ((X.additiveUnitSheaf.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom u) = 0 := by
  let S := Opens.mayerVietorisSquare U V; let uS : X.additiveUnitSheaf.obj.obj (op S.X₂) := u
  let x₀ := (cohomologyZeroSectionsEquiv X.additiveUnitSheaf S.X₂).symm uS
  have h0 : (S.δ X.additiveUnitSheaf 0 1 rfl).hom
      ((X.additiveUnitSheaf.cohomologyPresheaf 0).map S.f₁₂.op x₀) = 0 := by
    have := ConcreteCategory.congr_hom (S.fromBiprod_δ X.additiveUnitSheaf 0 1 rfl)
      ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨x₀, 0⟩)
    change (S.δ X.additiveUnitSheaf 0 1 rfl).hom
      ((S.fromBiprod X.additiveUnitSheaf 0).hom ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨x₀, 0⟩)) = 0
      at this
    rwa [S.fromBiprod_biprodIsoProd_inv_apply, map_zero, sub_zero] at this
  have hres : (X.additiveUnitSheaf.cohomologyPresheaf 0).map S.f₁₂.op x₀ =
      (cohomologyZeroSectionsEquiv X.additiveUnitSheaf S.X₁).symm
        ((X.additiveUnitSheaf.obj.map S.f₁₂.op).hom uS) :=
    (cohomologyZeroSectionsEquiv X.additiveUnitSheaf S.X₁).injective (by
      rw [AddEquiv.apply_symm_apply, cohomologyZeroSectionsEquiv_naturality_left,
        AddEquiv.apply_symm_apply])
  rw [mayerVietorisUnitConnect_apply]
  let f1 : X.additiveUnitSheaf.H' 1 S.X₄ →+ X.additiveUnitSheaf.H' 1 ⊤ :=
    ((X.additiveUnitSheaf.cohomologyPresheaf 1).map
      (eqToHom (hUV.symm : (⊤ : Opens X) = S.X₄)).op).hom
  let f2 := (X.additiveUnitSheaf.cohomologyPresheafObjIsoH 1 isTerminalTop).hom.hom
  change f2 (f1 ((S.δ X.additiveUnitSheaf 0 1 rfl).hom
    ((cohomologyZeroSectionsEquiv X.additiveUnitSheaf S.X₁).symm
      ((X.additiveUnitSheaf.obj.map S.f₁₂.op).hom uS)))) = 0
  rw [← hres, h0, map_zero, map_zero]

/-- Canonical Mayer–Vietoris twisting class `δ_MV(X₁ / X₀) ∈ H¹_Zar(ℙ¹_R, 𝒪^×)` on `ℙ¹_R`. -/
@[expose] def twistingZariskiClass (R : Type u) [CommRing R] :
    (projectiveLine R).additiveUnitSheaf.H 1 :=
  let s : (projectiveLine R).additiveUnitSheaf.obj.obj
      (op (projectiveLineChartOpen R 0 ⊓ projectiveLineChartOpen R 1)) :=
    Additive.ofMul (projectiveLineOverlapUnit R)
  mayerVietorisUnitConnect (projectiveLineChartOpen R 0) (projectiveLineChartOpen R 1)
    (projectiveLine.basicOpen_coord_sup_eq_top R) s

private lemma projMap_overlapUnit {R S : Type u} [CommRing R] [CommRing S]
    (fgr : TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S))
    (hirr : HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)) ≤
      (HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))).map fgr)
    {U' V' : (projectiveLine S).Opens}
    (hU : U' = Proj.map fgr hirr ⁻¹ᵁ projectiveLineChartOpen R 0)
    (hV : V' = Proj.map fgr hirr ⁻¹ᵁ projectiveLineChartOpen R 1)
    (hbasic : U' ⊓ V' = Proj.basicOpen
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S))
      (fgr (projectiveLine.coord R 0 * projectiveLine.coord R 1))) :
    let 𝒜R := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
    let 𝒜S := TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)
    let h01R : projectiveLine.coord R 0 * projectiveLine.coord R 1 ∈ 𝒜R 2 :=
      SetLike.mul_mem_graded (projectiveLine.coord_mem R 0) (projectiveLine.coord_mem R 1)
    (((projectiveLine S).additiveUnitSheaf.obj.map (eqToHom (by rw [hU, hV]; rfl)).op).hom
        ((additiveUnitPushHom (Proj.map fgr hirr)).hom.app
          (op (projectiveLineChartOpen R 0 ⊓ projectiveLineChartOpen R 1))
          (Additive.ofMul (projectiveLineOverlapUnit R)))).toMul.val =
      (projectiveLine S).presheaf.map (eqToHom hbasic).op
        (Proj.awayToSection 𝒜S (fgr (projectiveLine.coord R 0 * projectiveLine.coord R 1))
          (HomogeneousLocalization.Away.map fgr
            (projectiveLine.coord R 0 * projectiveLine.coord R 1)
            (HomogeneousLocalization.Away.mk 𝒜R h01R 1 (projectiveLine.coord R 1 ^ 2)
              (by
                rw [pow_two]; exact SetLike.mul_mem_graded (projectiveLine.coord_mem R 1)
                  (projectiveLine.coord_mem R 1))))) := by
  intro 𝒜R 𝒜S h01R
  have hinfR : projectiveLineChartOpen R 0 ⊓ projectiveLineChartOpen R 1 =
      Proj.basicOpen 𝒜R (projectiveLine.coord R 0 * projectiveLine.coord R 1) :=
    (Proj.basicOpen_mul 𝒜R _ _).symm
  have hpre : Proj.basicOpen 𝒜S (fgr (projectiveLine.coord R 0 * projectiveLine.coord R 1)) ≤
      Proj.map fgr hirr ⁻¹ᵁ Proj.basicOpen 𝒜R
        (projectiveLine.coord R 0 * projectiveLine.coord R 1) :=
    (Proj.map_preimage_basicOpen fgr hirr _).ge
  have happ : (projectiveLine R).presheaf.map (eqToHom hinfR).op ≫
      (Proj.map fgr hirr).app (projectiveLineChartOpen R 0 ⊓ projectiveLineChartOpen R 1) ≫
      (projectiveLine S).presheaf.map (eqToHom (by rw [hU, hV]; rfl)).op =
      (Proj.map fgr hirr).appLE _ _ hpre ≫ (projectiveLine S).presheaf.map (eqToHom hbasic).op := by
    change _ = (Proj.map fgr hirr).appLE _ _ hpre ≫
      (projectiveLine S).presheaf.map (homOfLE hbasic.le).op
    rw [Scheme.Hom.app_eq_appLE, ← Category.assoc, Scheme.Hom.map_appLE,
      Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom (show Proj.awayToSection 𝒜R _ ≫
      ((projectiveLine R).presheaf.map (eqToHom hinfR).op ≫
        (Proj.map fgr hirr).app (projectiveLineChartOpen R 0 ⊓ projectiveLineChartOpen R 1) ≫
        (projectiveLine S).presheaf.map (eqToHom (by rw [hU, hV]; rfl)).op) =
      CommRingCat.ofHom (HomogeneousLocalization.Away.map fgr _) ≫ Proj.awayToSection 𝒜S _ ≫
        (projectiveLine S).presheaf.map (eqToHom hbasic).op by
    rw [happ, ← Category.assoc]
    exact (congrArg (· ≫ (projectiveLine S).presheaf.map (eqToHom hbasic).op)
      (Proj.awayToSection_comp_appLE fgr hirr h01R)).trans (Category.assoc _ _ _))
    (HomogeneousLocalization.Away.mk 𝒜R h01R 1 (projectiveLine.coord R 1 ^ 2)
      (by
        rw [pow_two]; exact SetLike.mul_mem_graded (projectiveLine.coord_mem R 1)
          (projectiveLine.coord_mem R 1)))

/-- Base-change functoriality of `twistingZariskiClass` along any `φ : R →+* S`. -/
theorem twistingZariskiClass_pullback {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    zariskiUnitCohomologyPullback (projectiveLineMap φ) 1 (twistingZariskiClass R) =
      twistingZariskiClass S := by
  have hU (i : Fin 2) :
      projectiveLineChartOpen S i = projectiveLineMap φ ⁻¹ᵁ projectiveLineChartOpen R i := by
    change Proj.basicOpen _ (projectiveLine.coord S i) = _
    rw [projectiveLineMap, Proj.map_preimage_basicOpen, projectiveLineGradedHom_coord]
  let sR : (projectiveLine R).additiveUnitSheaf.obj.obj
      (op (projectiveLineChartOpen R 0 ⊓ projectiveLineChartOpen R 1)) :=
    Additive.ofMul (projectiveLineOverlapUnit R)
  change zariskiUnitCohomologyPullback (projectiveLineMap φ) 1
      (mayerVietorisUnitConnect (projectiveLineChartOpen R 0) (projectiveLineChartOpen R 1)
        (projectiveLine.basicOpen_coord_sup_eq_top R) sR) = twistingZariskiClass S
  rw [mayerVietorisUnitConnect_pullback (projectiveLineMap φ)
    (projectiveLine.basicOpen_coord_sup_eq_top R) (projectiveLine.basicOpen_coord_sup_eq_top S)
    (hU 0) (hU 1)]
  congr 1; apply Additive.toMul.injective; apply Units.ext
  have hbasic : projectiveLineChartOpen S 0 ⊓ projectiveLineChartOpen S 1 =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S))
        (projectiveLineGradedHom φ (projectiveLine.coord R 0 * projectiveLine.coord R 1)) := by
    rw [hU 0, hU 1, ← Scheme.Hom.preimage_inf, ← Proj.basicOpen_mul]
    exact Proj.map_preimage_basicOpen (projectiveLineGradedHom φ)
      (irrelevant_le_map_projectiveLineGradedHom φ) _
  refine (projMap_overlapUnit (projectiveLineGradedHom φ)
    (irrelevant_le_map_projectiveLineGradedHom φ) (hU 0) (hU 1) hbasic).trans ?_
  let 𝒜S := TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)
  have h1sqS : projectiveLine.coord S 1 ^ 2 ∈ 𝒜S 2 := by
    rw [pow_two]; exact SetLike.mul_mem_graded (projectiveLine.coord_mem S 1)
      (projectiveLine.coord_mem S 1)
  have hmap : projectiveLineGradedHom φ (projectiveLine.coord R 0 * projectiveLine.coord R 1) =
      projectiveLine.coord S 0 * projectiveLine.coord S 1 := by
    rw [map_mul, projectiveLineGradedHom_coord, projectiveLineGradedHom_coord]
  have h01S : projectiveLineGradedHom φ (projectiveLine.coord R 0 * projectiveLine.coord R 1) ∈
      𝒜S 2 := hmap ▸ SetLike.mul_mem_graded (projectiveLine.coord_mem S 0)
        (projectiveLine.coord_mem S 1)
  rw [show HomogeneousLocalization.Away.map (projectiveLineGradedHom φ) _ _ =
      HomogeneousLocalization.Away.mk 𝒜S h01S 1 (projectiveLine.coord S 1 ^ 2) h1sqS from by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk, map_pow, projectiveLineGradedHom_coord]]
  exact (show ∀ (x y : _root_.SymmetricAlgebra S (Fin 2 → S)) (_ : x = y) (hx : x ∈ 𝒜S 2)
      (hy : y ∈ 𝒜S 2) (h1 : _ = Proj.basicOpen 𝒜S x) (h2 : _ = Proj.basicOpen 𝒜S y),
      (projectiveLine S).presheaf.map (eqToHom h1).op (Proj.awayToSection 𝒜S x
          (HomogeneousLocalization.Away.mk 𝒜S hx 1 (projectiveLine.coord S 1 ^ 2) h1sqS)) =
      (projectiveLine S).presheaf.map (eqToHom h2).op (Proj.awayToSection 𝒜S y
          (HomogeneousLocalization.Away.mk 𝒜S hy 1 (projectiveLine.coord S 1 ^ 2) h1sqS)) by
    rintro x _ rfl _ _ _ _; rfl) _ _ hmap h01S
      (SetLike.mul_mem_graded (projectiveLine.coord_mem S 0) (projectiveLine.coord_mem S 1))
      hbasic (Proj.basicOpen_mul 𝒜S _ _).symm

private lemma appIso_nat {X : Scheme.{u}} (U : X.Opens) {V W : U.toScheme.Opens} (hle : W ≤ V) :
    (U.ι.appIso V).hom ≫ U.toScheme.presheaf.map (homOfLE hle).op =
      X.presheaf.map (homOfLE (Set.image_mono hle : U.ι ''ᵁ W ≤ U.ι ''ᵁ V)).op ≫
        (U.ι.appIso W).hom := by
  have hle' : U.ι ''ᵁ W ≤ U.ι ''ᵁ V := Set.image_mono hle
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.appLE_map]
  exact (Scheme.Hom.map_appLE U.ι _ (homOfLE hle').op).symm

private lemma appIso_inv_nat {X : Scheme.{u}} (U : X.Opens) {V W : U.toScheme.Opens}
    (hle : W ≤ V) :
    U.toScheme.presheaf.map (homOfLE hle).op ≫ (U.ι.appIso W).inv =
      (U.ι.appIso V).inv ≫
        X.presheaf.map (homOfLE (Set.image_mono hle : U.ι ''ᵁ W ≤ U.ι ''ᵁ V)).op := by
  rw [← cancel_epi (U.ι.appIso V).hom, ← Category.assoc, appIso_nat U hle, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

private def sheafRestrictUnitIso {X : Scheme.{u}} (U : X.Opens) :
    U.sheafRestrict.obj X.additiveUnitSheaf ≅ U.toScheme.additiveUnitSheaf where
  hom := ⟨{ app V := AddCommGrpCat.ofHom (Units.map
              (U.ι.appIso (V.unop : U.toScheme.Opens)).hom.hom.toMonoidHom).toAdditive
            naturality {V W} i := by
              ext a; apply Additive.toMul.injective; apply Units.ext
              exact (congrArg (fun k ↦ k a.toMul.val)
                (appIso_nat U (i.unop.le : (W.unop : U.toScheme.Opens) ≤ V.unop))).symm }⟩
  inv := ⟨{ app V := AddCommGrpCat.ofHom (Units.map
              (U.ι.appIso (V.unop : U.toScheme.Opens)).inv.hom.toMonoidHom).toAdditive
            naturality {V W} i := by
              ext a; apply Additive.toMul.injective; apply Units.ext
              exact congrArg (fun k ↦ k a.toMul.val)
                (appIso_inv_nat U (i.unop.le : (W.unop : U.toScheme.Opens) ≤ V.unop)) }⟩
  hom_inv_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun V ↦ by
    ext a; apply Additive.toMul.injective
    exact Units.ext congr($((U.ι.appIso (V.unop : U.toScheme.Opens)).hom_inv_id) a.toMul.val)
  inv_hom_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun V ↦ by
    ext a; apply Additive.toMul.injective
    exact Units.ext congr($((U.ι.appIso (V.unop : U.toScheme.Opens)).inv_hom_id) a.toMul.val)

private lemma subsingleton_projLine_H1_chart (k : Type u) [Field k] (i : Fin 2) :
    Subsingleton ((projectiveLine k).additiveUnitSheaf.H' 1 (projectiveLineChartOpen k i)) := by
  let isoChart : Spec (.of k[X]) ≅ (projectiveLineChartOpen k i).toScheme :=
    (projectiveLine.polynomialChartι k i).isoOpensRange ≪≫
      eqToIso (congrArg Scheme.Opens.toScheme (projectiveLine.opensRange_polynomialChartι k i))
  have _ : Subsingleton (LineBundleClass (projectiveLineChartOpen k i).toScheme) :=
    (LineBundleClass.pullbackMulEquiv isoChart).toEquiv.subsingleton
  have _ : Subsingleton ((projectiveLineChartOpen k i).toScheme.additiveUnitSheaf.H 1) :=
    (picAddEquivZariskiH1 (projectiveLineChartOpen k i).toScheme).symm.toEquiv.subsingleton
  have e1 : (projectiveLine k).additiveUnitSheaf.H' 1 (projectiveLineChartOpen k i) ≅
      AddCommGrpCat.of (((projectiveLineChartOpen k i).toScheme.additiveUnitSheaf).H 1) :=
    (projectiveLineChartOpen k i).cohomologyPresheafObjIsoSheafRestrictH
      (projectiveLine k).additiveUnitSheaf 1 ≪≫
      (Sheaf.functorH (Opens.grothendieckTopology (projectiveLineChartOpen k i)) 1).mapIso
        (sheafRestrictUnitIso (projectiveLineChartOpen k i))
  exact e1.addCommGroupIsoToAddEquiv.toEquiv.subsingleton

private lemma exists_unit_mul_zpow_of_mul_eq_X_pow {k : Type u} [Field k] {p q : k[X]}
    {N : ℕ} (h : p * q = Polynomial.X ^ N) :
    ∃ (c : kˣ) (d : ℕ), p = Polynomial.C (c : k) * Polynomial.X ^ d := by
  have hne : Polynomial.X ^ N ≠ (0 : k[X]) := pow_ne_zero N Polynomial.X_ne_zero
  have hp0 : p ≠ 0 := fun h0 ↦ hne (by simpa [h0] using h.symm)
  have hq0 : q ≠ 0 := fun h0 ↦ hne (by simpa [h0] using h.symm)
  have hdeg : p.natDegree + q.natDegree = N := by
    rw [← Polynomial.natDegree_mul hp0 hq0, h, Polynomial.natDegree_X_pow]
  have htr : p.natTrailingDegree + q.natTrailingDegree = N := by
    rw [← Polynomial.natTrailingDegree_mul hp0 hq0, h, Polynomial.natTrailingDegree_X_pow]
  have heq_p : p.natTrailingDegree = p.natDegree := by
    have := Polynomial.natTrailingDegree_le_natDegree p
    have := Polynomial.natTrailingDegree_le_natDegree q; omega
  refine ⟨Units.mk0 _ (Polynomial.leadingCoeff_ne_zero.mpr hp0), p.natDegree,
    AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)⟩
  change p.coeff n = (Polynomial.C (Polynomial.leadingCoeff p) * Polynomial.X ^ p.natDegree).coeff n
  rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with hn
  · subst hn; rfl
  · exact (lt_or_gt_of_ne hn).elim
      (fun hlt ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (heq_p ▸ hlt))
      Polynomial.coeff_eq_zero_of_natDegree_lt

private lemma twistingZariskiClass_field_surjective (k : Type u) [Field k] :
    Function.Surjective (zmultiplesHom _ (twistingZariskiClass k)) := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
  let S := Opens.mayerVietorisSquare (projectiveLineChartOpen k 0) (projectiveLineChartOpen k 1)
  have hepi := S.epi_δ (projectiveLine k).additiveUnitSheaf 0 1 rfl
    (subsingleton_projLine_H1_chart k 0) (subsingleton_projLine_H1_chart k 1)
  have hsurjMV : Function.Surjective (mayerVietorisUnitConnect (projectiveLineChartOpen k 0)
      (projectiveLineChartOpen k 1) (projectiveLine.basicOpen_coord_sup_eq_top k)) :=
    (ConcreteCategory.bijective_of_isIso
      ((projectiveLine k).additiveUnitSheaf.cohomologyPresheafObjIsoH 1 isTerminalTop).hom).2.comp
      ((ConcreteCategory.bijective_of_isIso
        (((projectiveLine k).additiveUnitSheaf.cohomologyPresheaf 1).map
          (eqToHom (projectiveLine.basicOpen_coord_sup_eq_top k).symm).op)).2.comp
        (((AddCommGrpCat.epi_iff_surjective _).mp hepi).comp
          (cohomologyZeroSectionsEquiv _ _).symm.surjective))
  intro y; obtain ⟨u, rfl⟩ := hsurjMV y
  let ρ₀ : HomogeneousLocalization.Away 𝒜 (projectiveLine.coord k 0) →+*
      HomogeneousLocalization.Away 𝒜 (projectiveLine.coord k 0 * projectiveLine.coord k 1) :=
    HomogeneousLocalization.awayMap 𝒜 (projectiveLine.coord_mem k 1) rfl
  let : Algebra (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord k 0))
      (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord k 0 * projectiveLine.coord k 1)) :=
    ρ₀.toAlgebra
  have hloc : IsLocalization.Away ((projectiveLine.awayEquivPolynomial k 0).symm Polynomial.X)
      (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord k 0 * projectiveLine.coord k 1)) := by
    convert HomogeneousLocalization.Away.isLocalization_mul
      (projectiveLine.coord_mem k 0) (projectiveLine.coord_mem k 1) rfl one_ne_zero using 2
    rw [projectiveLine.awayEquivPolynomial_symm_X]; ext; simp [HomogeneousLocalization.Away.val_mk]
  have h01 : projectiveLine.coord k 0 * projectiveLine.coord k 1 ∈ 𝒜 2 :=
    SetLike.mul_mem_graded (projectiveLine.coord_mem k 0) (projectiveLine.coord_mem k 1)
  let e01 : HomogeneousLocalization.Away 𝒜 (projectiveLine.coord k 0 * projectiveLine.coord k 1)
      ≃+* Γ(projectiveLine k, projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1) :=
    (Proj.basicOpenIsoAway 𝒜 _ h01 two_pos ≪≫ (projectiveLine k).presheaf.mapIso
      (eqToIso (Proj.basicOpen_mul 𝒜 _ _).symm).op).commRingCatIsoToRingEquiv
  let v := Units.map e01.symm.toMonoidHom u.toMul
  let x₀ := (projectiveLine.awayEquivPolynomial k 0).symm Polynomial.X
  obtain ⟨⟨a, _, m, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers x₀) v.val
  obtain ⟨⟨b, _, l, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers x₀) v⁻¹.val
  have hab : a * b = x₀ ^ (m + l) := by
    apply IsLocalization.injective
      (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord k 0 * projectiveLine.coord k 1))
      (Submonoid.powers_le.mpr <| mem_nonZeroDivisors_of_injective
        (projectiveLine.awayEquivPolynomial k 0).injective
        (by rw [AlgEquiv.apply_symm_apply]; exact Polynomial.X_mem_nonZeroDivisors))
    change ρ₀ (a * b) = ρ₀ (x₀ ^ (m + l)); rw [map_mul, map_pow, pow_add]
    have ha' : v.val * ρ₀ (x₀ ^ m) = ρ₀ a := by simpa only [RingHom.algebraMap_toAlgebra] using ha
    have hb' : v⁻¹.val * ρ₀ (x₀ ^ l) = ρ₀ b := by simpa only [RingHom.algebraMap_toAlgebra] using hb
    rw [← ha', ← hb', map_pow, map_pow]
    calc (v.val * ρ₀ x₀ ^ m) * (v⁻¹.val * ρ₀ x₀ ^ l)
        = (v.val * v⁻¹.val) * (ρ₀ x₀ ^ m * ρ₀ x₀ ^ l) := by ring
      _ = ρ₀ x₀ ^ m * ρ₀ x₀ ^ l := by rw [Units.mul_inv, one_mul]
  obtain ⟨c, d, hcd⟩ := exists_unit_mul_zpow_of_mul_eq_X_pow (show
    projectiveLine.awayEquivPolynomial k 0 a * projectiveLine.awayEquivPolynomial k 0 b =
      Polynomial.X ^ (m + l) by rw [← map_mul, hab, map_pow, AlgEquiv.apply_symm_apply])
  have ha_eq : a = algebraMap k _ (c : k) * x₀ ^ d :=
    (projectiveLine.awayEquivPolynomial k 0).injective (by
      rw [map_mul, map_pow, AlgEquiv.commutes, Polynomial.algebraMap_eq,
        AlgEquiv.apply_symm_apply, hcd])
  let tVal := (projectiveLineOverlapUnit k).val
  have ht_eq : e01 (ρ₀ x₀) = tVal := by
    refine congrArg ((projectiveLine k).presheaf.map (eqToHom (Proj.basicOpen_mul 𝒜 _ _).symm).op)
      (congrArg (Proj.awayToSection 𝒜 _) (by
        apply HomogeneousLocalization.val_injective
        change (HomogeneousLocalization.awayMap 𝒜 (projectiveLine.coord_mem k 1) rfl x₀).val =
          (HomogeneousLocalization.Away.mk 𝒜 h01 1 (projectiveLine.coord k 1 ^ 2) _).val
        dsimp only [x₀]; rw [projectiveLine.awayEquivPolynomial_symm_X]
        change (HomogeneousLocalization.awayMap 𝒜 (projectiveLine.coord_mem k 1) rfl
            (HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem k 0) 1
              (projectiveLine.coord k 1) (projectiveLine.coord_mem k 1))).val = _
        rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk,
          HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, pow_one]; ring⟩))
  let cU : (projectiveLine k).additiveUnitSheaf.obj.obj (op (projectiveLineChartOpen k 0)) :=
    Additive.ofMul (Units.map (Proj.awayToSection 𝒜 (projectiveLine.coord k 0)).hom.toMonoidHom
      (Units.map (algebraMap k _).toMonoidHom c))
  let tOv : (projectiveLine k).additiveUnitSheaf.obj.obj
      (op (projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1)) :=
    Additive.ofMul (projectiveLineOverlapUnit k)
  have hv_eq : u = ((projectiveLine k).additiveUnitSheaf.obj.map (homOfLE (inf_le_left :
      projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1 ≤
        projectiveLineChartOpen k 0)).op).hom cU + ((d : ℤ) - m) • tOv := by
    let uM : Γ(projectiveLine k, projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1)ˣ :=
      u.toMul
    let cUM : Γ(projectiveLine k, projectiveLineChartOpen k 0)ˣ := cU.toMul
    apply Additive.toMul.injective; apply Units.ext
    have hmul : uM.val * tVal ^ m = ((projectiveLine k).presheaf.map (homOfLE (inf_le_left :
          projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1 ≤
            projectiveLineChartOpen k 0)).op
        (Proj.awayToSection 𝒜 (projectiveLine.coord k 0) (algebraMap k _ (c : k)))) * tVal ^ d := by
      have h1 : e01 (v.val * ρ₀ x₀ ^ m) = e01 (ρ₀ a) := congrArg e01 (by
        simpa only [RingHom.algebraMap_toAlgebra, map_pow] using ha)
      rw [map_mul, map_pow, ht_eq, show e01 v.val = uM.val from e01.apply_symm_apply _] at h1
      refine h1.trans ?_; rw [ha_eq, map_mul, map_pow, map_mul, map_pow, ht_eq]; congr 1
      have hρ := Proj.awayMap_awayToSection 𝒜 (projectiveLine.coord_mem k 1)
        (rfl : projectiveLine.coord k 0 * projectiveLine.coord k 1 = _)
      have hcomp : (projectiveLine k).presheaf.map (homOfLE (inf_le_left :
          projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1 ≤
            projectiveLineChartOpen k 0)).op =
          (projectiveLine k).presheaf.map (homOfLE
            ((Proj.basicOpen_mul 𝒜 _ _).symm.ge.trans inf_le_left)).op ≫
          (projectiveLine k).presheaf.map (eqToHom (Proj.basicOpen_mul 𝒜 _ _).symm).op := by
        rw [← Functor.map_comp, ← op_comp]; rfl
      rw [hcomp, CommRingCat.comp_apply]
      exact congrArg ((projectiveLine k).presheaf.map (eqToHom _).op)
        (ConcreteCategory.congr_hom hρ (algebraMap k _ (c : k)))
    have hu_eq : uM * (projectiveLineOverlapUnit k) ^ (m : ℤ) =
        Units.map ((projectiveLine k).presheaf.map (homOfLE inf_le_left).op).hom.toMonoidHom cUM *
          (projectiveLineOverlapUnit k) ^ (d : ℤ) := Units.ext <| by
      rw [Units.val_mul, Units.val_mul, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val]; exact hmul
    exact congrArg Units.val (show uM = Units.map ((projectiveLine k).presheaf.map
        (homOfLE inf_le_left).op).hom.toMonoidHom cUM *
        (projectiveLineOverlapUnit k) ^ ((d : ℤ) - m) by
      rw [← mul_inv_cancel_right uM ((projectiveLineOverlapUnit k) ^ (m : ℤ)), hu_eq,
        mul_assoc, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg])
  exact ⟨(d : ℤ) - m, by rw [zmultiplesHom_apply, hv_eq, map_add,
    mayerVietorisUnitConnect_left_eq_zero, zero_add, map_zsmul]; rfl⟩

private lemma int_hom_inj_of_surj (ψ : ℤ →+ ℤ) (h : Function.Surjective ψ) :
    Function.Injective ψ := by
  obtain ⟨m, hm⟩ := h 1
  have h1ne : ψ 1 ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have := map_zsmul ψ m 1; simp only [zsmul_eq_mul, Int.cast_id, mul_one, h0, mul_zero] at this
    exact this.symm.trans hm
  exact fun a b hab ↦ mul_right_cancel₀ h1ne (by
    have ha := map_zsmul ψ a 1; have hb := map_zsmul ψ b 1
    simp only [zsmul_eq_mul, Int.cast_id, mul_one] at ha hb; rw [← ha, ← hb, hab])

private lemma int_zmultiples_bijective_of_hom_eq_one (ψ : ℤ →+ ℤ) (a : ℤ) (h : ψ a = 1) :
    Function.Bijective (zmultiplesHom ℤ a) := by
  have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨ψ 1, by
    have := map_zsmul ψ a 1; simp only [zsmul_eq_mul, Int.cast_id, mul_one] at this
    exact this.symm.trans h⟩
  rcases Int.isUnit_iff.mp hu with rfl | rfl
  · exact ⟨fun _ _ h ↦ by simpa [zsmul_eq_mul] using h, fun y ↦ ⟨y, by simp⟩⟩
  · exact ⟨fun _ _ h ↦ neg_injective (by simpa [zsmul_eq_mul] using h), fun y ↦ ⟨-y, by simp⟩⟩

private lemma twistingZariskiClass_field_bijective (k : Type u) [Field k] :
    Function.Bijective (zmultiplesHom _ (twistingZariskiClass k)) :=
  let hsurjZ := twistingZariskiClass_field_surjective k
  let eZ := (picAddEquivZariskiH1 (projectiveLine k)).symm.trans
    (projectiveLine.picardDegreeEquiv k)
  ⟨fun _ _ hab ↦ int_hom_inj_of_surj (eZ.toAddMonoidHom.comp (zmultiplesHom _ _))
    (eZ.surjective.comp hsurjZ) (congrArg eZ hab), hsurjZ⟩

/-- Canonical isomorphism `ℤ ≃+ H¹_Zar(ℙ¹_A, 𝒪^×)` sending `1` to `twistingZariskiClass A`. -/
def projectiveLineZariskiH1Equiv (A : Type u) [CommRing A] [IsLocalRing A] :
    ℤ ≃+ (projectiveLine A).additiveUnitSheaf.H 1 :=
  AddEquiv.ofBijective (zmultiplesHom _ (twistingZariskiClass A)) (by
    let k := IsLocalRing.ResidueField A
    let ek := AddEquiv.ofBijective _ (twistingZariskiClass_field_bijective k)
    let eA := (picAddEquivZariskiH1 (projectiveLine A)).symm.trans
      (projectiveLineLocalPicardEquiv A)
    let ψ : ℤ →+ ℤ := ek.symm.toAddMonoidHom.comp
      ((zariskiUnitCohomologyPullback (projectiveLineClosedFiber A) 1).comp eA.symm.toAddMonoidHom)
    have hgen : ψ (eA (twistingZariskiClass A)) = 1 := by
      dsimp only [ψ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [AddEquiv.symm_apply_apply, projectiveLineClosedFiber, twistingZariskiClass_pullback]
      exact ek.symm_apply_eq.mpr (one_zsmul _).symm
    have hbijZ := int_zmultiples_bijective_of_hom_eq_one ψ _ hgen
    rw [← show eA.toAddMonoidHom.comp (zmultiplesHom _ (twistingZariskiClass A)) =
        zmultiplesHom ℤ (eA (twistingZariskiClass A)) from by
      ext; simp [zmultiplesHom_apply]] at hbijZ
    exact ⟨fun _ _ h ↦ hbijZ.1 (congrArg eA h),
      fun y ↦ let ⟨m, hm⟩ := hbijZ.2 (eA y); ⟨m, eA.injective hm⟩⟩)

/-- `projectiveLineZariskiH1Equiv A` sends `1` to `twistingZariskiClass A`. -/
@[simp] theorem projectiveLineZariskiH1Equiv_one (A : Type u) [CommRing A] [IsLocalRing A] :
    projectiveLineZariskiH1Equiv A 1 = twistingZariskiClass A := one_zsmul _

/-- Closed-fiber restriction `H¹_Zar(ℙ¹_A, 𝒪^×) →+ H¹_Zar(ℙ¹_k, 𝒪^×)` is bijective. -/
theorem projectiveLineClosedFiber_zariskiH1_bijective (A : Type u) [CommRing A] [IsLocalRing A] :
    Function.Bijective (zariskiUnitCohomologyPullback (projectiveLineClosedFiber A) 1) := by
  let k := IsLocalRing.ResidueField A
  have hbij : Function.Bijective ((zariskiUnitCohomologyPullback (projectiveLineClosedFiber A)
      1).comp (projectiveLineZariskiH1Equiv A).toAddMonoidHom) := by
    rw [show (zariskiUnitCohomologyPullback (projectiveLineClosedFiber A) 1).comp
        (projectiveLineZariskiH1Equiv A).toAddMonoidHom =
        (projectiveLineZariskiH1Equiv k).toAddMonoidHom from by
      ext; simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        projectiveLineZariskiH1Equiv_one, projectiveLineClosedFiber, twistingZariskiClass_pullback]
      rfl]
    exact (projectiveLineZariskiH1Equiv k).bijective
  exact ⟨fun _ _ h ↦ (projectiveLineZariskiH1Equiv A).symm.injective (hbij.1 (by
      simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply] using h)),
    fun y ↦ let ⟨m, hm⟩ := hbij.2 y; ⟨projectiveLineZariskiH1Equiv A m, hm⟩⟩

/-- The `GL₂`-action on `ℙ¹` commutes with base-change morphisms `projectiveLineMap φ`. -/
theorem projectiveLineGL2Aut_comm_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    (projectiveLineGL2Aut S (Matrix.GeneralLinearGroup.map φ g)).asIso.hom ≫ projectiveLineMap φ =
      projectiveLineMap φ ≫ (projectiveLineGL2Aut R g).asIso.hom := by
  let gS := Matrix.GeneralLinearGroup.map φ g
  let eR := (gl2ToLinearEquiv R g).symm; let eS := (gl2ToLinearEquiv S gS).symm
  have hgr : (SymmetricAlgebra.gradedMap S eS.toLinearMap).comp (projectiveLineGradedHom φ) =
      (projectiveLineGradedHom φ).comp (SymmetricAlgebra.gradedMap R eR.toLinearMap) := by
    refine gradedRingHom_ext_sym φ (fun r ↦ ?_) (fun r ↦ ?_) fun v ↦ ?_
    · change SymmetricAlgebra.gradedMap S eS.toLinearMap
        (projectiveLineGradedHom φ (algebraMap R _ r)) = _
      rw [projectiveLineGradedHom_algebraMap, SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]
    · change projectiveLineGradedHom φ
        (SymmetricAlgebra.gradedMap R eR.toLinearMap (algebraMap R _ r)) = _
      rw [SymmetricAlgebra.gradedMap_apply, AlgHom.commutes, projectiveLineGradedHom_algebraMap]
    · change SymmetricAlgebra.gradedMap S eS.toLinearMap
        (projectiveLineGradedHom φ (_root_.SymmetricAlgebra.ι R _ v)) =
        projectiveLineGradedHom φ
          (SymmetricAlgebra.gradedMap R eR.toLinearMap (_root_.SymmetricAlgebra.ι R _ v))
      rw [projectiveLineGradedHom_ι, SymmetricAlgebra.gradedMap_apply,
        SymmetricAlgebra.gradedMap_apply, SymmetricAlgebra.map_apply_ι,
        SymmetricAlgebra.map_apply_ι, projectiveLineGradedHom_ι]; congr 1; ext i
      change Matrix.mulVec gS.inv (fun j ↦ φ (v j)) i = φ (Matrix.mulVec g.inv v i)
      have hinv : gS.inv = g.inv.map φ := rfl
      rw [hinv, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_mul]
  simp only [projectiveLineGL2Aut, MonoidHom.comp_apply, projectiveLineMap,
    Proj.symmetricAlgebraAut_apply, Proj.symmetricAlgebraMapIso_hom, ← Proj.map_comp]
  exact proj_map_congr hgr _ _

/-- Diagonal matrix `diag(a, d) ∈ GL₂(k)` over any field `k`. -/
@[expose] def gl2Diag (k : Type u) [Field k] (a d : kˣ) : Matrix.GeneralLinearGroup (Fin 2) k where
  val := Matrix.of ![![(a : k), 0], ![0, (d : k)]]
  inv := Matrix.of ![![(↑a⁻¹ : k), 0], ![0, (↑d⁻¹ : k)]]
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

private lemma diag_overlapUnit_loc {k R : Type u} [Field k] [CommRing R] [Algebra k R] (a : kˣ)
    {𝒜 : ℕ → Submodule k R} [GradedAlgebra 𝒜] (fgr : 𝒜 →+*ᵍ 𝒜) {x₀ x₁ : R}
    (hfgr1 : fgr x₁ = x₁) (hmap01 : fgr (x₀ * x₁) = (↑a⁻¹ : k) • (x₀ * x₁))
    (p : ProjectiveSpectrum 𝒜) (hp0 : p ∈ Proj.basicOpen 𝒜 x₀) (hp1 : p ∈ Proj.basicOpen 𝒜 x₁)
    (hpb : p ∈ Proj.basicOpen 𝒜 (fgr (x₀ * x₁))) (h01 : x₀ * x₁ ∈ 𝒜 2) (h1sq : x₁ ^ 2 ∈ 𝒜 2) :
    let L := Localization p.asHomogeneousIdeal.toIdeal.primeCompl
    IsLocalization.map (M := Submonoid.powers (fgr (x₀ * x₁)))
        (T := p.asHomogeneousIdeal.toIdeal.primeCompl) L (RingHom.id _)
        (Submonoid.powers_le.mpr hpb)
        (HomogeneousLocalization.Away.map fgr _
          (HomogeneousLocalization.Away.mk 𝒜 h01 1 (x₁ ^ 2) h1sq)).val =
      IsLocalization.map (M := Submonoid.powers x₀) (T := p.asHomogeneousIdeal.toIdeal.primeCompl)
        L (RingHom.id _) (Submonoid.powers_le.mpr hp0)
        (algebraMap k (HomogeneousLocalization.Away 𝒜 x₀) (a : k)).val *
      IsLocalization.map (M := Submonoid.powers (x₀ * x₁))
        (T := p.asHomogeneousIdeal.toIdeal.primeCompl) L (RingHom.id _)
        (Submonoid.powers_le.mpr ((Proj.basicOpen_mul 𝒜 _ _).symm.le ⟨hp0, hp1⟩))
        (HomogeneousLocalization.Away.mk 𝒜 h01 1 (x₁ ^ 2) h1sq).val := by
  intro L
  rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_algebraMap,
    IsScalarTower.algebraMap_apply k R (Localization (Submonoid.powers x₀)), IsLocalization.map_eq,
    RingHom.id_apply, Localization.mk_eq_mk', Localization.mk_eq_mk', IsLocalization.map_mk',
    IsLocalization.map_mk', ← Localization.mk_eq_mk', ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [RingHom.id_apply, OneMemClass.coe_one, one_mul, pow_one, map_pow, hfgr1, hmap01,
    Algebra.smul_def]
  have ha' : algebraMap k R (↑a⁻¹ : k) * algebraMap k R (a : k) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  linear_combination (x₀ * x₁ * x₁ ^ 2) * ha'.symm

/-- Over any field `k`, `diag(a, 1) ∈ GL₂(k)` fixes `twistingZariskiClass k`. -/
theorem projectiveLineGL2Aut_diag_one_fixes (k : Type u) [Field k] (a : kˣ) :
    zariskiUnitCohomologyPullback (projectiveLineGL2Aut k (gl2Diag k a 1)).asIso.hom 1
        (twistingZariskiClass k) =
      twistingZariskiClass k := by
  let g := gl2Diag k a 1; let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
  let fgr := SymmetricAlgebra.gradedMap k (gl2ToLinearEquiv k g).symm.toLinearMap
  have hirr : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map fgr :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective _ fun b ↦
      let ⟨x, hx⟩ := SymmetricAlgebra.map_surjective k _ (gl2ToLinearEquiv k g).symm.surjective b
      ⟨x, (SymmetricAlgebra.gradedMap_apply k _ x).trans hx⟩
  have hhom : (projectiveLineGL2Aut k g).asIso.hom = Proj.map fgr hirr := by
    rw [projectiveLineGL2Aut, MonoidHom.comp_apply, Proj.symmetricAlgebraAut_apply,
      Proj.symmetricAlgebraMapIso_hom]
  have hfgr (i : Fin 2) : fgr (projectiveLine.coord k i) =
      (if i = 0 then (↑a⁻¹ : k) else 1) • projectiveLine.coord k i := by
    have hcoord : projectiveLine.coord k i =
        _root_.SymmetricAlgebra.ι k (Fin 2 → k) (Pi.single i 1) := by
      have := projectiveLine.ι_eq_smul_coord_add_smul_coord k i (Pi.single i 1)
      fin_cases i <;> simp at this <;> exact this.symm
    change SymmetricAlgebra.gradedMap k _ (projectiveLine.coord k i) = _
    conv_lhs => rw [hcoord]
    rw [SymmetricAlgebra.gradedMap_apply, SymmetricAlgebra.map_apply_ι,
      projectiveLine.ι_eq_smul_coord_add_smul_coord k i]
    change Matrix.mulVec g.inv (Pi.single i 1) i • projectiveLine.coord k i +
        Matrix.mulVec g.inv (Pi.single i 1) (Fin.rev i) • projectiveLine.coord k (Fin.rev i) = _
    fin_cases i <;> simp [g, gl2Diag, Matrix.mulVec, dotProduct]
  have hfgr0 : fgr (projectiveLine.coord k 0) = (↑a⁻¹ : k) • projectiveLine.coord k 0 := by
    simpa using hfgr 0
  have hfgr1 : fgr (projectiveLine.coord k 1) = projectiveLine.coord k 1 := by simpa using hfgr 1
  have hU0 : projectiveLineChartOpen k 0 = Proj.map fgr hirr ⁻¹ᵁ projectiveLineChartOpen k 0 := by
    change Proj.basicOpen 𝒜 _ = _; rw [Proj.map_preimage_basicOpen, hfgr0]; ext p
    let q : ProjectiveSpectrum 𝒜 := p
    change projectiveLine.coord k 0 ∉ q.asHomogeneousIdeal ↔
      (↑a⁻¹ : k) • projectiveLine.coord k 0 ∉ q.asHomogeneousIdeal
    rw [Algebra.smul_def, ← HomogeneousIdeal.mem_iff, ← HomogeneousIdeal.mem_iff,
      q.isPrime.mul_mem_iff_mem_or_mem, not_or]
    exact ⟨fun h ↦ ⟨fun hm ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by
      have := q.asHomogeneousIdeal.toIdeal.mul_mem_left (algebraMap k _ (a : k)) hm
      rwa [← map_mul, Units.mul_inv, map_one] at this) isUnit_one), h⟩, fun h ↦ h.2⟩
  have hU1 : projectiveLineChartOpen k 1 = Proj.map fgr hirr ⁻¹ᵁ projectiveLineChartOpen k 1 := by
    change Proj.basicOpen 𝒜 _ = _; rw [Proj.map_preimage_basicOpen, hfgr1]
  have hbasic : projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1 =
      Proj.basicOpen 𝒜 (fgr (projectiveLine.coord k 0 * projectiveLine.coord k 1)) := by
    rw [hU0, hU1, ← Scheme.Hom.preimage_inf, ← Proj.basicOpen_mul, Proj.map_preimage_basicOpen]
  let sK : (projectiveLine k).additiveUnitSheaf.obj.obj
      (op (projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1)) :=
    Additive.ofMul (projectiveLineOverlapUnit k)
  rw [hhom]
  change zariskiUnitCohomologyPullback (Proj.map fgr hirr) 1
      (mayerVietorisUnitConnect _ _ (projectiveLine.basicOpen_coord_sup_eq_top k) sK) = _
  rw [mayerVietorisUnitConnect_pullback (Proj.map fgr hirr)
    (projectiveLine.basicOpen_coord_sup_eq_top k) (projectiveLine.basicOpen_coord_sup_eq_top k)
    hU0 hU1]
  let cU : (projectiveLine k).additiveUnitSheaf.obj.obj (op (projectiveLineChartOpen k 0)) :=
    Additive.ofMul (Units.map (Proj.awayToSection 𝒜 (projectiveLine.coord k 0)).hom.toMonoidHom
      (Units.map (algebraMap k _).toMonoidHom a))
  have hinfEq : projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1 =
      (Opens.map (Proj.map fgr hirr).base).obj
        (projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1) := by
    conv_lhs => rw [hU0, hU1]
    exact (Scheme.Hom.preimage_inf (Proj.map fgr hirr)).symm
  rw [show ((projectiveLine k).additiveUnitSheaf.obj.map (eqToHom hinfEq).op).hom
        ((additiveUnitPushHom (Proj.map fgr hirr)).hom.app _ sK) =
      ((projectiveLine k).additiveUnitSheaf.obj.map (homOfLE (inf_le_left :
        projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1 ≤ _)).op).hom cU + sK from by
    apply Additive.toMul.injective; apply Units.ext
    refine (projMap_overlapUnit fgr hirr hU0 hU1 hbasic).trans ?_
    change _ = (Units.map ((projectiveLine k).presheaf.map (homOfLE (inf_le_left :
        projectiveLineChartOpen k 0 ⊓ projectiveLineChartOpen k 1 ≤ _)).op).hom.toMonoidHom
      cU.toMul * projectiveLineOverlapUnit k).val
    rw [Units.val_mul]; apply Subtype.ext; funext p; apply HomogeneousLocalization.val_injective
    have hmap01 : fgr (projectiveLine.coord k 0 * projectiveLine.coord k 1) =
        (↑a⁻¹ : k) • (projectiveLine.coord k 0 * projectiveLine.coord k 1) := by
      rw [map_mul, hfgr0, hfgr1, smul_mul_assoc]
    have h01 : projectiveLine.coord k 0 * projectiveLine.coord k 1 ∈ 𝒜 2 :=
      SetLike.mul_mem_graded (projectiveLine.coord_mem k 0) (projectiveLine.coord_mem k 1)
    have h1sq : projectiveLine.coord k 1 ^ 2 ∈ 𝒜 2 := by
      rw [pow_two]; exact SetLike.mul_mem_graded (projectiveLine.coord_mem k 1)
        (projectiveLine.coord_mem k 1)
    refine (ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 _ _ ⟨p.1, hbasic.le p.2⟩).trans
      ((diag_overlapUnit_loc a fgr hfgr1 hmap01 p.1 p.2.1 p.2.2 (hbasic.le p.2) h01 h1sq).trans
        ((congrArg₂ (· * ·)
          (ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 (projectiveLine.coord k 0)
            (algebraMap k (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord k 0)) (a : k))
            ⟨p.1, p.2.1⟩).symm
          (ProjectiveSpectrum.Proj.awayToSection_apply 𝒜
            (projectiveLine.coord k 0 * projectiveLine.coord k 1) _
            ⟨p.1, (Proj.basicOpen_mul 𝒜 _ _).symm.le p.2⟩).symm).trans
          (HomogeneousLocalization.val_mul _ _).symm)),
    map_add, mayerVietorisUnitConnect_left_eq_zero, zero_add]; rfl

end ProjectiveLineMayerVietoris

end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
