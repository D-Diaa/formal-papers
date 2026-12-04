module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Simplicial
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicTopology.DoldKan.ModuleCat
public import TauCeti.CategoryTheory.Monad.SimplicialResolution.Augmented

/-!
# Comonadic Simplicial Augmentations and Slice Kähler Differential Complexes

This module develops canonical augmentations of comonadic simplicial resolutions, covariant
base-changed Kähler differential functors on slice categories `Over B` of commutative `R`-algebras,
their scalar-extension transformations along `g : B ⟶ B'`, and the associated alternating face map
and normalized Moore chain complexes:

1. **Canonical augmentation of comonadic simplicial resolutions**
   (`CategoryTheory.Comonad.resolutionAugmentationNatTrans`,
   `CategoryTheory.Comonad.simplicialResolutionAugmentation`,
   `CategoryTheory.Comonad.simplicialResolutionAugmentationNatTrans`):
   for any category `C` and comonad `G : Comonad C`, the iterated counits
   `G.resolutionStage n ⟶ 𝟭 C` equalize every resolution face and degeneracy and assemble into a
   canonical augmentation `G.simplicialResolution.obj X ⟶ (SimplicialObject.const C).obj X`
   natural in `X : C`.
2. **Base-changed Kähler differentials on slice categories and simplicial modules**
   (`CommAlgCat.baseChangeKaehlerMap`, `CommAlgCat.overKaehlerFunctor`,
   `CommAlgCat.overKaehlerGen`, `CommAlgCat.simplicialToOver`,
   `CommAlgCat.augmentedSimplicialKaehler`, `CommAlgCat.augmentedKaehlerComplex`,
   `CommAlgCat.normalizedAugmentedKaehlerComplex`,
   `CommAlgCat.overKaehlerRestrictNatTrans`, `CommAlgCat.overKaehlerExtendScalarsNatTrans`):
   sending `(A, π : A ⟶ B)` in `Over B` to `B ⊗[A] Ω[A⁄R]` defines a covariant functor
   `Over B ⥤ ModuleCat B` compatible with scalar extension along `g : B ⟶ B'`, whose
   postcomposition yields `B ⊗_{A_•} Ω[A_•⁄R]` and its unnormalized and normalized chain complexes.

## Main declarations

* `CategoryTheory.Comonad.resolutionAugmentationNatTrans`
* `CategoryTheory.Comonad.resolutionFace_comp_resolutionAugmentationNatTrans`
* `CategoryTheory.Comonad.resolutionDegeneracy_comp_resolutionAugmentationNatTrans`
* `CategoryTheory.Comonad.simplicialResolutionAugmentation`
* `CategoryTheory.Comonad.simplicialResolutionAugmentationNatTrans`
* `CommAlgCat.baseChangeKaehlerMap`
* `CommAlgCat.overKaehlerFunctor`
* `CommAlgCat.overKaehlerGen`
* `CommAlgCat.overKaehlerObj_hom_ext`
* `CommAlgCat.simplicialToOver`
* `CommAlgCat.augmentedSimplicialKaehler`
* `CommAlgCat.augmentedKaehlerComplex`
* `CommAlgCat.normalizedAugmentedKaehlerComplex`
* `CommAlgCat.overKaehlerRestrictNatTrans`
* `CommAlgCat.overKaehlerExtendScalarsNatTrans`
-/

public section

open CategoryTheory Opposite Simplicial AlgebraicTopology TensorProduct KaehlerDifferential
open scoped ChangeOfRings

/-! ### 1. Canonical simplicial augmentation of a comonad resolution -/

namespace CategoryTheory.Comonad

universe v u
variable {C : Type u} [Category.{v} C] (G : Comonad C)

/-- Iterated counit natural transformations `α_n : G.resolutionStage n ⟶ 𝟭 C`, defined by
`α_0 = 𝟙 (𝟭 C)` and `α_{n+1} = d_0 ≫ α_n`. -/
@[expose] def resolutionAugmentationNatTrans : ∀ n : ℕ, G.resolutionStage n ⟶ 𝟭 C
  | 0 => 𝟙 (𝟭 C)
  | n + 1 => G.resolutionFace n 0 ≫ resolutionAugmentationNatTrans n

/-- Unfolding lemma for `CategoryTheory.Comonad.resolutionAugmentationNatTrans`. -/
theorem resolutionAugmentationNatTrans_def (n : ℕ) :
    G.resolutionAugmentationNatTrans n =
      match n with
      | 0 => 𝟙 (𝟭 C)
      | m + 1 => G.resolutionFace m 0 ≫ G.resolutionAugmentationNatTrans m := by
  cases n <;> rfl

/-- At stage `0`, `G.resolutionAugmentationNatTrans 0` is the identity natural transformation. -/
@[simp, grind =] lemma resolutionAugmentationNatTrans_zero :
    G.resolutionAugmentationNatTrans 0 = 𝟙 (𝟭 C) := rfl

/-- Recursive step for `G.resolutionAugmentationNatTrans (n + 1)` via the `0`-th resolution face. -/
@[simp, grind =] lemma resolutionAugmentationNatTrans_succ (n : ℕ) :
    G.resolutionAugmentationNatTrans (n + 1) =
      G.resolutionFace n 0 ≫ G.resolutionAugmentationNatTrans n := rfl

/-- At stage `1`, `G.resolutionAugmentationNatTrans 1` evaluates to the counit `G.ε`. -/
@[grind =] lemma resolutionAugmentationNatTrans_one_app (X : C) :
    (G.resolutionAugmentationNatTrans 1).app X = G.ε.app X :=
  (congr_app (Category.comp_id (G.resolutionFace 0 0)) X).trans (G.resolutionFace_zero_app 0 X)

/-- Every resolution face `d_i : G^{n+1} ⟶ G^n` commutes with the iterated counit augmentation. -/
@[reassoc] theorem resolutionFace_comp_resolutionAugmentationNatTrans
    (n : ℕ) (i : Fin (n + 1)) :
    G.resolutionFace n i ≫ G.resolutionAugmentationNatTrans n =
      G.resolutionAugmentationNatTrans (n + 1) := by
  induction n with
  | zero => fin_cases i; rfl
  | succ n ih =>
    refine Fin.cases rfl (fun j ↦ ?_) i
    rw [resolutionAugmentationNatTrans_succ (n := n),
      G.resolutionFace_comp_resolutionFace_assoc n 0 j (Fin.zero_le j), Fin.castSucc_zero,
      ih j]; rfl

/-- Every resolution degeneracy `s_j : G^{n+1} ⟶ G^{n+2}` commutes with the iterated counit. -/
@[reassoc] theorem resolutionDegeneracy_comp_resolutionAugmentationNatTrans
    (n : ℕ) (j : Fin (n + 1)) :
    G.resolutionDegeneracy n j ≫ G.resolutionAugmentationNatTrans (n + 2) =
      G.resolutionAugmentationNatTrans (n + 1) := by
  rw [← G.resolutionFace_comp_resolutionAugmentationNatTrans (n + 1) j.castSucc,
    G.resolutionDegeneracy_comp_resolutionFace_self_assoc]

private lemma map_const_comp_eq_of_le {C : Type u} [Category.{v} C] (X : SimplicialObject C)
    {B : C} (f : X _⦋0⦌ ⟶ B) (hf : X.δ 1 ≫ f = X.δ 0 ≫ f) {n : ℕ} {g₁ g₂ : ⦋0⦌ ⟶ ⦋n⦌}
    (hle : g₁.toOrderHom 0 ≤ g₂.toOrderHom 0) : X.map g₁.op ≫ f = X.map g₂.op ≫ f := by
  let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe (g₁.toOrderHom 0) (g₂.toOrderHom 0) hle
  have he₁ : SimplexCategory.δ 1 ≫ e = g₁ := SimplexCategory.Hom.ext_zero_left _ _ rfl
  have he₂ : SimplexCategory.δ 0 ≫ e = g₂ := SimplexCategory.Hom.ext_zero_left _ _ rfl
  calc X.map g₁.op ≫ f
    _ = X.map e.op ≫ X.δ 1 ≫ f := by
      rw [← he₁, op_comp, X.map_comp, Category.assoc, SimplicialObject.δ_def]
    _ = X.map e.op ≫ X.δ 0 ≫ f := by rw [hf]
    _ = X.map g₂.op ≫ f := by
      rw [← he₂, op_comp, X.map_comp, Category.assoc, SimplicialObject.δ_def]

private lemma map_const_comp_eq_of_δ_comp_eq {C : Type u} [Category.{v} C]
    (X : SimplicialObject C) {B : C} (f : X _⦋0⦌ ⟶ B) (hf : X.δ 1 ≫ f = X.δ 0 ≫ f)
    (m : SimplexCategory) (g₁ g₂ : ⦋0⦌ ⟶ m) : X.map g₁.op ≫ f = X.map g₂.op ≫ f := by
  rcases m with ⟨n⟩
  exact (le_total (g₁.toOrderHom 0) (g₂.toOrderHom 0)).elim
    (map_const_comp_eq_of_le X f hf) fun hge ↦ (map_const_comp_eq_of_le X f hf hge).symm

private lemma simplicialResolution_δ_one_comp_ε_aux (X : C) :
    (G.simplicialResolution.obj X).δ (1 : Fin 2) ≫ G.ε.app X =
      (G.simplicialResolution.obj X).δ (0 : Fin 2) ≫ G.ε.app X := by
  have h := G.resolutionFace_comp_resolutionFace_app 0 0 0 le_rfl X
  rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, ← G.simplicialResolution_δ X 1,
    ← G.simplicialResolution_δ X 0, G.resolutionFace_zero_app 0 X] at h
  exact h

/-- The canonical augmented simplicial object `Res_•(G)(X) ⟶ const(X)` attached to `G` and `X`. -/
noncomputable def simplicialResolutionAugmented (X : C) : SimplicialObject.Augmented C :=
  (G.simplicialResolution.obj X).augment X (G.ε.app X)
    (map_const_comp_eq_of_δ_comp_eq (G.simplicialResolution.obj X) (G.ε.app X)
      (G.simplicialResolution_δ_one_comp_ε_aux X))

private lemma resolutionCounit_app_eq_resolutionAugmentationNatTrans_app (n : ℕ) (X : C) :
    (G.resolutionCounit n).app X = (G.resolutionAugmentationNatTrans n).app X := by
  induction n with
  | zero => rw [resolutionCounit_zero_app]; rfl
  | succ n ih =>
    rw [resolutionCounit_succ_app, ih, resolutionAugmentationNatTrans_succ,
      NatTrans.comp_app, resolutionFace_zero_app]
    rfl

/-- At `[n]`, `G.simplicialResolutionAugmentation X` evaluates to the `(n + 1)`-fold counit. -/
theorem simplicialResolutionAugmentation_app_op_mk (X : C) (n : ℕ) :
    (G.simplicialResolutionAugmentation X).app (op ⦋n⦌) =
      (G.resolutionAugmentationNatTrans (n + 1)).app X :=
  (G.simplicialResolutionAugmentation_app X n).trans
    (G.resolutionCounit_app_eq_resolutionAugmentationNatTrans_app (n + 1) X)

/-- Naturality of the comonadic simplicial augmentation in `X : C`. -/
@[reassoc]
theorem simplicialResolution_map_comp_augmentation {X Y : C} (f : X ⟶ Y) :
    G.simplicialResolution.map f ≫ G.simplicialResolutionAugmentation Y =
      G.simplicialResolutionAugmentation X ≫ (SimplicialObject.const C).map f := by
  ext ⟨⟨k⟩⟩
  simp only [NatTrans.comp_app, simplicialResolution_map_app,
    SimplicialObject.const, Functor.const_map_app]
  change (G.resolutionStage (k + 1)).map f ≫
      (G.simplicialResolutionAugmentation Y).app (op ⦋k⦌) =
    (G.simplicialResolutionAugmentation X).app (op ⦋k⦌) ≫ f
  rw [G.simplicialResolutionAugmentation_app Y k, G.simplicialResolutionAugmentation_app X k]
  exact (G.resolutionCounit (k + 1)).naturality f

/-- The canonical natural transformation `Res_•(G) ⟶ const` assembling `ε^X` across all `X : C`. -/
@[expose] noncomputable def simplicialResolutionAugmentationNatTrans :
    G.simplicialResolution ⟶ SimplicialObject.const C where
  app X := G.simplicialResolutionAugmentation X
  naturality _ _ f := G.simplicialResolution_map_comp_augmentation f

/-- Component evaluation of `G.simplicialResolutionAugmentationNatTrans` at `X : C`. -/
@[simp, grind =] lemma simplicialResolutionAugmentationNatTrans_app (X : C) :
    G.simplicialResolutionAugmentationNatTrans.app X = G.simplicialResolutionAugmentation X := rfl

end CategoryTheory.Comonad

/-! ### 2. Slice Kähler differentials and augmented simplicial differential complexes -/

namespace CommAlgCat

universe u v

section BaseChangeKaehler

variable {R : Type u} [CommRing R] {A A' A'' B : Type (max u v)}
  [CommRing A] [CommRing A'] [CommRing A''] [CommRing B]
  [Algebra R A] [Algebra R A'] [Algebra R A'']

private theorem kaehlerBaseChange_hom_ext {B' M : Type (max u v)} [CommRing B'] [AddCommGroup M]
    [Module B' M] [Algebra A B] {φ : B →+* B'}
    {l₁ l₂ : (B ⊗[A] Ω[A⁄R]) →ₛₗ[φ] M}
    (h : ∀ (b : B) (a : A), l₁.toAddHom.toFun (b ⊗ₜ[A] D R A a) =
      l₂.toAddHom.toFun (b ⊗ₜ[A] D R A a)) : l₁ = l₂ := by
  apply LinearMap.ext; intro z
  induction z using TensorProduct.inductionOn with
  | tmul b ω =>
    obtain ⟨s, rfl⟩ := KaehlerDifferential.tensorProductTo_surjective R A ω
    induction s using TensorProduct.inductionOn with
    | tmul x y => rw [Derivation.tensorProductTo_tmul, tmul_smul, smul_tmul']; exact h (x • b) y
    | add s₁ s₂ ih₁ ih₂ => rw [map_add, tmul_add, map_add, map_add, ih₁, ih₂]
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

/-- Canonical `B`-linear map `B ⊗[A] Ω[A⁄R] →ₗ[B] B ⊗[A'] Ω[A'⁄R]` induced by `f : A →ₐ[R] A'`. -/
noncomputable def baseChangeKaehlerMap [Algebra A B] [Algebra A' B] (f : A →ₐ[R] A')
    (hcomp : (algebraMap A' B).comp f.toRingHom = algebraMap A B) :
    (B ⊗[A] Ω[A⁄R]) →ₗ[B] (B ⊗[A'] Ω[A'⁄R]) :=
  let _ : Algebra A A' := f.toRingHom.toAlgebra
  have : IsScalarTower R A A' := IsScalarTower.of_algHom f
  have : IsScalarTower A A' B := IsScalarTower.of_algebraMap_eq' hcomp.symm
  LinearMap.liftBaseChange B
    ((TensorProduct.mk A' B Ω[A'⁄R] 1).restrictScalars A ∘ₗ KaehlerDifferential.map R R A A')

/-- Unfolding lemma for `CommAlgCat.baseChangeKaehlerMap`. -/
theorem baseChangeKaehlerMap_def [Algebra A B] [Algebra A' B] (f : A →ₐ[R] A')
    (hcomp : (algebraMap A' B).comp f.toRingHom = algebraMap A B) :
    baseChangeKaehlerMap (R := R) f hcomp =
      let _ : Algebra A A' := f.toRingHom.toAlgebra
      have : IsScalarTower R A A' := IsScalarTower.of_algHom f
      have : IsScalarTower A A' B := IsScalarTower.of_algebraMap_eq' hcomp.symm
      LinearMap.liftBaseChange B
        ((TensorProduct.mk A' B Ω[A'⁄R] 1).restrictScalars A ∘ₗ
          KaehlerDifferential.map R R A A') := by unfold baseChangeKaehlerMap; rfl

private theorem baseChangeKaehlerMap_toFun_tmul_D [Algebra A B] [Algebra A' B] (f : A →ₐ[R] A')
    (hcomp : (algebraMap A' B).comp f.toRingHom = algebraMap A B) (b : B) (a : A) :
    (baseChangeKaehlerMap (R := R) f hcomp).toAddHom.toFun (b ⊗ₜ[A] D R A a) =
      b ⊗ₜ[A'] D R A' (f a) := by
  let _ : Algebra A A' := f.toRingHom.toAlgebra
  have : IsScalarTower R A A' := IsScalarTower.of_algHom f
  have : IsScalarTower A A' B := IsScalarTower.of_algebraMap_eq' hcomp.symm
  unfold baseChangeKaehlerMap
  change LinearMap.liftBaseChange B
    ((TensorProduct.mk A' B Ω[A'⁄R] 1).restrictScalars A ∘ₗ
      KaehlerDifferential.map R R A A') (b ⊗ₜ[A] D R A a) = _
  rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, KaehlerDifferential.map_D, TensorProduct.mk_apply,
    smul_tmul', smul_eq_mul, mul_one]; rfl

/-- Evaluation of `baseChangeKaehlerMap` on pure tensors `b ⊗ₜ D R A a`. -/
@[simp, grind =] theorem baseChangeKaehlerMap_tmul_D [Algebra A B] [Algebra A' B] (f : A →ₐ[R] A')
    (hcomp : (algebraMap A' B).comp f.toRingHom = algebraMap A B) (b : B) (a : A) :
    baseChangeKaehlerMap (R := R) f hcomp (b ⊗ₜ[A] D R A a) = b ⊗ₜ[A'] D R A' (f a) :=
  baseChangeKaehlerMap_toFun_tmul_D f hcomp b a

/-- Evaluation of `baseChangeKaehlerMap` on `1 ⊗ₜ D R A a`. -/
@[grind =] theorem baseChangeKaehlerMap_one_tmul_D [Algebra A B] [Algebra A' B]
    (f : A →ₐ[R] A') (hcomp : (algebraMap A' B).comp f.toRingHom = algebraMap A B) (a : A) :
    baseChangeKaehlerMap (R := R) f hcomp ((1 : B) ⊗ₜ[A] D R A a) =
      (1 : B) ⊗ₜ[A'] D R A' (f a) :=
  baseChangeKaehlerMap_toFun_tmul_D f hcomp 1 a

/-- Identity functoriality of `baseChangeKaehlerMap`. -/
theorem baseChangeKaehlerMap_id [Algebra A B]
    (hcomp : (algebraMap A B).comp (AlgHom.id R A).toRingHom = algebraMap A B) :
    baseChangeKaehlerMap (R := R) (AlgHom.id R A) hcomp = LinearMap.id := by
  refine kaehlerBaseChange_hom_ext fun b a ↦ ?_
  exact baseChangeKaehlerMap_toFun_tmul_D (AlgHom.id R A) hcomp b a

/-- Composition functoriality of `baseChangeKaehlerMap`. -/
theorem baseChangeKaehlerMap_comp [Algebra A B] [Algebra A' B] [Algebra A'' B]
    (f : A →ₐ[R] A') (g : A' →ₐ[R] A'')
    (hf : (algebraMap A' B).comp f.toRingHom = algebraMap A B)
    (hg : (algebraMap A'' B).comp g.toRingHom = algebraMap A' B)
    (hfg : (algebraMap A'' B).comp (g.comp f).toRingHom = algebraMap A B) :
    baseChangeKaehlerMap (R := R) (g.comp f) hfg =
      (baseChangeKaehlerMap (R := R) g hg).comp (baseChangeKaehlerMap (R := R) f hf) := by
  refine kaehlerBaseChange_hom_ext fun b a ↦ ?_
  have h1 := baseChangeKaehlerMap_toFun_tmul_D (g.comp f) hfg b a
  have h2 := congrArg ((baseChangeKaehlerMap (R := R) g hg).toAddHom.toFun)
    (baseChangeKaehlerMap_toFun_tmul_D f hf b a)
  have h3 := baseChangeKaehlerMap_toFun_tmul_D g hg b (f a)
  exact h1.trans (h2.trans h3).symm

/-- Semilinear base-change map `B ⊗[A] Ω[A⁄R] →ₛₗ[φ] B' ⊗[A] Ω[A⁄R]` sending `b ⊗ ω ↦ φ b ⊗ ω`. -/
noncomputable def semilinearCancelBaseChange {B' : Type (max u v)} [CommRing B']
    [Algebra A B] [Algebra A B'] (φ : B →+* B')
    (hcomp : φ.comp (algebraMap A B) = algebraMap A B') :
    (B ⊗[A] Ω[A⁄R]) →ₛₗ[φ] (B' ⊗[A] Ω[A⁄R]) :=
  let φA : B →ₐ[A] B' := { __ := φ, commutes' a := DFunLike.congr_fun hcomp a }
  let L := TensorProduct.map φA.toLinearMap (LinearMap.id : Ω[A⁄R] →ₗ[A] Ω[A⁄R])
  { toFun := L
    map_add' := L.map_add
    map_smul' b z := by
      induction z using TensorProduct.inductionOn with
      | tmul b₁ ω =>
        change L ((b * b₁) ⊗ₜ[A] ω) = φ b • L (b₁ ⊗ₜ[A] ω)
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          AlgHom.toLinearMap_apply, LinearMap.id_apply, smul_tmul', smul_eq_mul]
        exact congrArg (· ⊗ₜ[A] ω) (map_mul φ b b₁)
      | add x y ihx ihy => rw [smul_add, map_add, ihx, ihy, map_add, smul_add] }

private theorem semilinearCancelBaseChange_toFun_tmul {B' : Type (max u v)} [CommRing B']
    [Algebra A B] [Algebra A B'] (φ : B →+* B')
    (hcomp : φ.comp (algebraMap A B) = algebraMap A B') (b : B) (ω : Ω[A⁄R]) :
    (semilinearCancelBaseChange (R := R) φ hcomp).toAddHom.toFun (b ⊗ₜ[A] ω) = φ b ⊗ₜ[A] ω := by
  unfold semilinearCancelBaseChange; rfl

/-- Evaluation of `semilinearCancelBaseChange` on pure tensors `b ⊗ₜ ω`. -/
@[simp, grind =] theorem semilinearCancelBaseChange_tmul {B' : Type (max u v)} [CommRing B']
    [Algebra A B] [Algebra A B'] (φ : B →+* B')
    (hcomp : φ.comp (algebraMap A B) = algebraMap A B') (b : B) (ω : Ω[A⁄R]) :
    semilinearCancelBaseChange (R := R) φ hcomp (b ⊗ₜ[A] ω) = φ b ⊗ₜ[A] ω :=
  semilinearCancelBaseChange_toFun_tmul φ hcomp b ω

private theorem semilinearCancelBaseChange_naturality_apply {B' : Type (max u v)} [CommRing B']
    [Algebra A B] [Algebra A' B] [Algebra A B'] [Algebra A' B']
    (φ : B →+* B') (f : A →ₐ[R] A')
    (hB : (algebraMap A' B).comp f.toRingHom = algebraMap A B)
    (hB' : (algebraMap A' B').comp f.toRingHom = algebraMap A B')
    (hU : φ.comp (algebraMap A B) = algebraMap A B')
    (hV : φ.comp (algebraMap A' B) = algebraMap A' B') (z : B ⊗[A] Ω[A⁄R]) :
    semilinearCancelBaseChange (R := R) (A := A') (B := B) (B' := B') φ hV
      (baseChangeKaehlerMap (R := R) (B := B) f hB z) =
    baseChangeKaehlerMap (R := R) (B := B') f hB'
      (semilinearCancelBaseChange (R := R) (A := A) (B := B) (B' := B') φ hU z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b ω =>
    obtain ⟨s, rfl⟩ := KaehlerDifferential.tensorProductTo_surjective R A ω
    induction s using TensorProduct.inductionOn with
    | tmul x y =>
      rw [Derivation.tensorProductTo_tmul, tmul_smul, smul_tmul',
        baseChangeKaehlerMap_tmul_D, semilinearCancelBaseChange_tmul,
        semilinearCancelBaseChange_tmul, baseChangeKaehlerMap_tmul_D]
    | add s₁ s₂ ih₁ ih₂ =>
      rw [map_add, tmul_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]

end BaseChangeKaehler

/-- Canonical `U.left`-algebra structure on `B` attached to an object `U : Over B`. -/
@[expose, instance_reducible] noncomputable def overLeftAlgebra {R : Type u} [CommRing R]
    {B : CommAlgCat.{max u v} R} (U : Over B) : Algebra U.left B :=
  U.hom.hom.toRingHom.toAlgebra

section OverKaehlerFunctor

attribute [local instance] overLeftAlgebra

variable {R : Type u} [CommRing R]

/-- Structure-map compatibility `(algebraMap V.left B).comp f.left = algebraMap U.left B`. -/
theorem overLeftAlgebra_w {B : CommAlgCat.{max u v} R} {U V : Over B} (f : U ⟶ V) :
    (algebraMap V.left B).comp f.left.hom.toRingHom = algebraMap U.left B := by
  ext a; change V.hom (f.left a) = U.hom a; exact congr($(Over.w f).hom a)

/-- Object assignment `U ↦ ModuleCat.of B (B ⊗[U.left] Ω[U.left⁄R])` on `Over B`. -/
@[expose] noncomputable def overKaehlerObj {B : CommAlgCat.{max u v} R} (U : Over B) :
    ModuleCat.{max u v} B :=
  ModuleCat.of B (B ⊗[U.left] Ω[U.left⁄R])

/-- Morphism assignment `f ↦ ModuleCat.ofHom (baseChangeKaehlerMap f.left)` on `Over B`. -/
noncomputable def overKaehlerMap {B : CommAlgCat.{max u v} R} {U V : Over B}
    (f : U ⟶ V) : overKaehlerObj U ⟶ overKaehlerObj V :=
  ModuleCat.ofHom (baseChangeKaehlerMap (R := R) f.left.hom (overLeftAlgebra_w f))

/-- Identity law for `overKaehlerMap` on `Over B`. -/
theorem overKaehlerMap_id {B : CommAlgCat.{max u v} R} (U : Over B) :
    overKaehlerMap (𝟙 U) = 𝟙 (overKaehlerObj U) := by
  unfold overKaehlerMap; apply ModuleCat.hom_ext
  exact baseChangeKaehlerMap_id (overLeftAlgebra_w (𝟙 U))

/-- Composition law for `overKaehlerMap` on `Over B`. -/
theorem overKaehlerMap_comp {B : CommAlgCat.{max u v} R} {U V W : Over B}
    (f : U ⟶ V) (g : V ⟶ W) :
    overKaehlerMap (f ≫ g) = overKaehlerMap f ≫ overKaehlerMap g := by
  unfold overKaehlerMap; apply ModuleCat.hom_ext
  exact baseChangeKaehlerMap_comp f.left.hom g.left.hom
    (overLeftAlgebra_w f) (overLeftAlgebra_w g) (overLeftAlgebra_w (f ≫ g))

/-- Covariant functor `Ω^1_{(-)/R} : Over B ⥤ ModuleCat B` sending `(A, π : A ⟶ B)` to the
base-changed Kähler differential module `B ⊗[A] Ω[A⁄R]`. -/
@[expose] noncomputable def overKaehlerFunctor (B : CommAlgCat.{max u v} R) :
    Over B ⥤ ModuleCat.{max u v} B where
  obj := overKaehlerObj
  map := overKaehlerMap
  map_id := overKaehlerMap_id
  map_comp := overKaehlerMap_comp

/-- Unfolding lemma for `CommAlgCat.overKaehlerFunctor`. -/
theorem overKaehlerFunctor_def (B : CommAlgCat.{max u v} R) :
    overKaehlerFunctor B =
      { obj := overKaehlerObj, map := overKaehlerMap,
        map_id := overKaehlerMap_id, map_comp := overKaehlerMap_comp } := rfl

/-- Object evaluation of `overKaehlerFunctor B` at `U : Over B`. -/
@[simp, grind =] theorem overKaehlerFunctor_obj (B : CommAlgCat.{max u v} R) (U : Over B) :
    (overKaehlerFunctor B).obj U = overKaehlerObj U := rfl

/-- Morphism evaluation of `overKaehlerFunctor B` at `f : U ⟶ V`. -/
@[simp, grind =] theorem overKaehlerFunctor_map {B : CommAlgCat.{max u v} R}
    {U V : Over B} (f : U ⟶ V) :
    (overKaehlerFunctor B).map f = overKaehlerMap f := rfl

/-- Pure differential element `b ⊗ d_{U.left/R}(a)` in `overKaehlerObj U`. -/
@[expose] noncomputable def overKaehlerGen {B : CommAlgCat.{max u v} R}
    (U : Over B) (b : B) (a : U.left) : overKaehlerObj U :=
  (b ⊗ₜ[U.left] D R U.left a : B ⊗[U.left] Ω[U.left⁄R])

/-- Action of `overKaehlerMap f` on pure differential generators `overKaehlerGen U b a`. -/
@[simp, grind =] theorem overKaehlerMap_gen {B : CommAlgCat.{max u v} R}
    {U V : Over B} (f : U ⟶ V) (b : B) (a : U.left) :
    (overKaehlerMap f).hom (overKaehlerGen U b a) =
      overKaehlerGen V b (f.left a) := by
  unfold overKaehlerMap
  exact baseChangeKaehlerMap_toFun_tmul_D f.left.hom (overLeftAlgebra_w f) b a

/-- Action of `(overKaehlerFunctor B).map f` on `overKaehlerGen U b a`. -/
theorem overKaehlerFunctor_map_gen {B : CommAlgCat.{max u v} R}
    {U V : Over B} (f : U ⟶ V) (b : B) (a : U.left) :
    ((overKaehlerFunctor B).map f).hom (overKaehlerGen U b a) =
      overKaehlerGen V b (f.left a) :=
  overKaehlerMap_gen f b a

/-- Action of `(overKaehlerFunctor B).map f` on `overKaehlerGen U 1 a`. -/
theorem overKaehlerFunctor_map_one_gen {B : CommAlgCat.{max u v} R}
    {U V : Over B} (f : U ⟶ V) (a : U.left) :
    ((overKaehlerFunctor B).map f).hom (overKaehlerGen U 1 a) =
      overKaehlerGen V 1 (f.left a) :=
  overKaehlerMap_gen f 1 a

/-- Morphisms out of `overKaehlerObj U` are determined on pure differential generators. -/
theorem overKaehlerObj_hom_ext {B : CommAlgCat.{max u v} R} {U : Over B}
    {M : ModuleCat.{max u v} B} {f₁ f₂ : overKaehlerObj U ⟶ M}
    (h : ∀ (b : B) (a : U.left),
      f₁.hom.toAddHom.toFun (overKaehlerGen U b a) =
        f₂.hom.toAddHom.toFun (overKaehlerGen U b a)) :
    f₁ = f₂ := by
  apply ModuleCat.hom_ext
  exact kaehlerBaseChange_hom_ext (R := R) (A := U.left) (B := B) h

end OverKaehlerFunctor

/-- Convert a simplicial object `A` equipped with an augmentation `ε : A ⟶ const(B)` into a
simplicial object in the slice category `Over B`. -/
@[expose] noncomputable def simplicialToOver {C : Type*} [Category* C] {B : C}
    (A : SimplicialObject C) (ε : A ⟶ (SimplicialObject.const C).obj B) :
    SimplicialObject (Over B) where
  obj m := Over.mk (ε.app m)
  map φ := Over.homMk (A.map φ) (by
    have h := ε.naturality φ
    dsimp only [SimplicialObject.const, Functor.const_obj_obj, Functor.const_obj_map] at h
    rwa [Category.comp_id] at h)

/-- Underlying object in `C` of `(simplicialToOver A ε).obj m`. -/
@[simp, grind =] lemma simplicialToOver_obj_left {C : Type*} [Category* C] {B : C}
    (A : SimplicialObject C) (ε : A ⟶ (SimplicialObject.const C).obj B) (m : SimplexCategoryᵒᵖ) :
    ((simplicialToOver A ε).obj m).left = A.obj m := rfl

/-- Structure morphism into `B` of `(simplicialToOver A ε).obj m`. -/
@[simp, grind =] lemma simplicialToOver_obj_hom {C : Type*} [Category* C] {B : C}
    (A : SimplicialObject C) (ε : A ⟶ (SimplicialObject.const C).obj B) (m : SimplexCategoryᵒᵖ) :
    ((simplicialToOver A ε).obj m).hom = ε.app m := rfl

/-- Underlying morphism in `C` of `(simplicialToOver A ε).map φ`. -/
@[simp, grind =] lemma simplicialToOver_map_left {C : Type*} [Category* C] {B : C}
    (A : SimplicialObject C) (ε : A ⟶ (SimplicialObject.const C).obj B)
    {m₁ m₂ : SimplexCategoryᵒᵖ} (φ : m₁ ⟶ m₂) :
    ((simplicialToOver A ε).map φ).left = A.map φ := rfl

section AugmentedComplexes

variable {R : Type u} [CommRing R]

/-- The simplicial `B`-module `B ⊗_{A_•} Ω^1_{A_•/R}` of base-changed Kähler differentials. -/
@[expose] noncomputable def augmentedSimplicialKaehler (B : CommAlgCat.{max u v} R)
    (A : SimplicialObject (Over B)) : SimplicialObject (ModuleCat.{max u v} B) :=
  A ⋙ overKaehlerFunctor B

/-- Unfolding lemma for `CommAlgCat.augmentedSimplicialKaehler`. -/
theorem augmentedSimplicialKaehler_def (B : CommAlgCat.{max u v} R)
    (A : SimplicialObject (Over B)) :
    augmentedSimplicialKaehler B A = A ⋙ overKaehlerFunctor B := rfl

/-- The alternating face map chain complex `C_•(B ⊗_{A_•} Ω^1_{A_•/R})` of `A_•` in `Over B`. -/
@[expose] noncomputable def augmentedKaehlerComplex (B : CommAlgCat.{max u v} R)
    (A : SimplicialObject (Over B)) : ChainComplex (ModuleCat.{max u v} B) ℕ :=
  (alternatingFaceMapComplex (ModuleCat.{max u v} B)).obj (augmentedSimplicialKaehler B A)

/-- Unfolding lemma for `CommAlgCat.augmentedKaehlerComplex`. -/
theorem augmentedKaehlerComplex_def (B : CommAlgCat.{max u v} R) (A : SimplicialObject (Over B)) :
    augmentedKaehlerComplex B A =
      (alternatingFaceMapComplex (ModuleCat.{max u v} B)).obj
        (augmentedSimplicialKaehler B A) := rfl

/-- The normalized Moore chain complex `N_•(B ⊗_{A_•} Ω^1_{A_•/R})` of `A_•` in `Over B`. -/
@[expose] noncomputable def normalizedAugmentedKaehlerComplex (B : CommAlgCat.{max u v} R)
    (A : SimplicialObject (Over B)) : ChainComplex (ModuleCat.{max u v} B) ℕ :=
  (normalizedMooreComplex (ModuleCat.{max u v} B)).obj (augmentedSimplicialKaehler B A)

/-- Unfolding lemma for `CommAlgCat.normalizedAugmentedKaehlerComplex`. -/
theorem normalizedAugmentedKaehlerComplex_def (B : CommAlgCat.{max u v} R)
    (A : SimplicialObject (Over B)) :
    normalizedAugmentedKaehlerComplex B A =
      (normalizedMooreComplex (ModuleCat.{max u v} B)).obj
        (augmentedSimplicialKaehler B A) := rfl

end AugmentedComplexes

/-! ### 3. Base change of slice Kähler differentials along `g : B ⟶ B'` -/

section OverKaehlerBaseChange

attribute [local instance] overLeftAlgebra

variable {R : Type u} [CommRing R]

/-- Component of the semilinear base-change natural transformation on `Over B`. -/
noncomputable def overKaehlerRestrictApp {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') (U : Over B) :
    overKaehlerObj U ⟶
      (ModuleCat.restrictScalars g.hom.toRingHom).obj (overKaehlerObj ((Over.map g).obj U)) :=
  let _ : Algebra U.left B' := overLeftAlgebra ((Over.map g).obj U)
  ModuleCat.semilinearMapAddEquiv g.hom.toRingHom
    (overKaehlerObj U) (overKaehlerObj ((Over.map g).obj U))
    (semilinearCancelBaseChange (R := R) (A := U.left) g.hom.toRingHom rfl)

/-- Evaluation of `overKaehlerRestrictApp g U` on pure differential generators. -/
@[grind =] theorem overKaehlerRestrictApp_gen {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') (U : Over B) (b : B) (a : U.left) :
    ((overKaehlerRestrictApp g U).hom (overKaehlerGen U b a) :
      overKaehlerObj ((Over.map g).obj U)) =
      overKaehlerGen ((Over.map g).obj U) (g b) a := by
  unfold overKaehlerRestrictApp
  let _ : Algebra U.left B' := overLeftAlgebra ((Over.map g).obj U)
  exact semilinearCancelBaseChange_tmul g.hom.toRingHom rfl b (D R U.left a)

/-- Naturality of `overKaehlerRestrictApp` along morphisms in `Over B`. -/
theorem overKaehlerRestrictApp_naturality {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') {U V : Over B} (f : U ⟶ V) :
    overKaehlerMap f ≫ overKaehlerRestrictApp g V =
      overKaehlerRestrictApp g U ≫
        (ModuleCat.restrictScalars g.hom.toRingHom).map (overKaehlerMap ((Over.map g).map f)) := by
  let _ : Algebra U.left B' := overLeftAlgebra ((Over.map g).obj U)
  let _ : Algebra V.left B' := overLeftAlgebra ((Over.map g).obj V)
  unfold overKaehlerMap overKaehlerRestrictApp
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  exact semilinearCancelBaseChange_naturality_apply g.hom.toRingHom f.left.hom
    (overLeftAlgebra_w f) (overLeftAlgebra_w ((Over.map g).map f)) rfl rfl z

/-- Semilinear natural transformation `overKaehlerFunctor B ⟶ Over.map g ⋙ overKaehlerFunctor B'`
valued in `restrictScalars g` along `g : B ⟶ B'`. -/
@[expose] noncomputable def overKaehlerRestrictNatTrans {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') :
    overKaehlerFunctor B ⟶
      Over.map g ⋙ overKaehlerFunctor B' ⋙ ModuleCat.restrictScalars g.hom.toRingHom where
  app := overKaehlerRestrictApp g
  naturality _ _ f := overKaehlerRestrictApp_naturality g f

/-- Component evaluation of `overKaehlerRestrictNatTrans g` at `U : Over B`. -/
@[simp, grind =] lemma overKaehlerRestrictNatTrans_app {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') (U : Over B) :
    (overKaehlerRestrictNatTrans g).app U = overKaehlerRestrictApp g U := rfl

/-- Base-change morphism `(ModuleCat.extendScalars g).obj (B ⊗_A Ω[A⁄R]) ⟶ B' ⊗_A Ω[A⁄R]` for an
object `U = (A, π : A ⟶ B)` in `Over B` and `g : B ⟶ B'`. -/
noncomputable def overKaehlerExtendScalarsApp {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') (U : Over B) :
    (ModuleCat.extendScalars g.hom.toRingHom).obj (overKaehlerObj U) ⟶
      overKaehlerObj ((Over.map g).obj U) :=
  ((ModuleCat.extendRestrictScalarsAdj g.hom.toRingHom).homEquiv _ _).symm
    (overKaehlerRestrictApp g U)

/-- Adjunction mate identity for `overKaehlerExtendScalarsApp`. -/
theorem homEquiv_overKaehlerExtendScalarsApp {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') (U : Over B) :
    ((ModuleCat.extendRestrictScalarsAdj g.hom.toRingHom).homEquiv
      (overKaehlerObj U) (overKaehlerObj ((Over.map g).obj U)))
      (overKaehlerExtendScalarsApp g U) = overKaehlerRestrictApp g U := by
  unfold overKaehlerExtendScalarsApp
  exact Equiv.apply_symm_apply _ _

/-- Natural transformation between `overKaehlerFunctor B ⋙ extendScalars g` and
`Over.map g ⋙ overKaehlerFunctor B'` along `g : B ⟶ B'`. -/
@[expose] noncomputable def overKaehlerExtendScalarsNatTrans {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') :
    overKaehlerFunctor B ⋙ ModuleCat.extendScalars g.hom.toRingHom ⟶
      Over.map g ⋙ overKaehlerFunctor B' where
  app := overKaehlerExtendScalarsApp g
  naturality {U V} f := by
    let adj := ModuleCat.extendRestrictScalarsAdj g.hom.toRingHom
    let eUV := adj.homEquiv (overKaehlerObj U) (overKaehlerObj ((Over.map g).obj V))
    apply eUV.injective
    refine (Adjunction.homEquiv_naturality_left adj (overKaehlerMap f)
      (overKaehlerExtendScalarsApp g V)).trans <| Eq.trans ?_
      (Adjunction.homEquiv_naturality_right adj (overKaehlerExtendScalarsApp g U)
        (overKaehlerMap ((Over.map g).map f))).symm
    exact (congrArg (overKaehlerMap f ≫ ·) (homEquiv_overKaehlerExtendScalarsApp g V)).trans <|
      (overKaehlerRestrictApp_naturality g f).trans <|
      (congrArg (· ≫ (ModuleCat.restrictScalars g.hom.toRingHom).map
        (overKaehlerMap ((Over.map g).map f))) (homEquiv_overKaehlerExtendScalarsApp g U)).symm

/-- Component evaluation of `overKaehlerExtendScalarsNatTrans g` at `U : Over B`. -/
@[simp, grind =] lemma overKaehlerExtendScalarsNatTrans_app {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') (U : Over B) :
    (overKaehlerExtendScalarsNatTrans g).app U = overKaehlerExtendScalarsApp g U := rfl

end OverKaehlerBaseChange

end CommAlgCat
