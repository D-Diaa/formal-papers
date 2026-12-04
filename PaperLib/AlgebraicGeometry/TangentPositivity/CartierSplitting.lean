/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.DeligneIllusie
public import PaperLib.AlgebraicGeometry.TangentPositivity.FrobCoverLift
public import PaperLib.AlgebraicGeometry.TangentPositivity.OrderedCech
public import PaperLib.AlgebraicGeometry.TangentPositivity.SerreDuality
public import PaperLib.AlgebraicGeometry.TangentPositivity.SerreVanishing
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Pushforward
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic

/-!
# Deligne–Illusie Comparison and Kodaira Vanishing in Characteristic `p`

Using a liftable good affine cover `C : LiftedFrobCover p k W₂ Xtilde X g n L` (from
`FrobCoverLift`) and the Deligne–Illusie quasi-isomorphism (from `DeligneIllusie`), this module
identifies the row complexes of `D.zeroDiffComplex` and `D.deRhamComplex` with the ordered Čech
complexes of `L ⊗ ⋀^q Ω_{X/k}` and `L^{⊗ p} ⊗ ⋀^q Ω_{X/k}`, derives the iterated Frobenius
inequality for twisted Hodge numbers when `n < p`, and combines it with Serre duality
(`SerreDuality`) and Serre vanishing (`SerreVanishing`) to prove the Kodaira vanishing theorem in
characteristic `p` for smooth projective schemes admitting a smooth separated `W₂`-lift.

## Main definitions

- `AlgebraicGeometry.pureTmul`: pure tensor `a ⊗ₜ b` in `Γ(A ⊗ B, U)`.
- `AlgebraicGeometry.pureTensorPowSec`: iterated pure tensor `s^{⊗ r} ⊗ t` in
  `Γ(modTensorPow L M r, U)`.
- `AlgebraicGeometry.modTmulTrivEquiv`: over an open `W ≤ V` inside a trivializing chart of an
  invertible sheaf, pure tensoring with the restricted basis section is a `Γ(X, W)`-linear
  equivalence `Γ(N, W) ≃ₗ[Γ(X, W)] Γ(M ⊗ N, W)`.
- `AlgebraicGeometry.modTensorPowTrivEquiv`: iterated version for `modTensorPow L M r`.
- `AlgebraicGeometry.dualTensorIso`: canonical isomorphism `(E ⊗ M).dual ≅ E.dual ⊗ M.dual` when
  `M` is locally free of finite type.

## Main results

- `AlgebraicGeometry.sum_finrank_omega_tensor_le_zpow`: for `n < p`,
  `∑_{q ≤ m} h^{m - q}(X, ⋀^q Ω_{X/k} ⊗ L) ≤ ∑_{q ≤ m} h^{m - q}(X, ⋀^q Ω_{X/k} ⊗ L^{⊗ p})`.
- `AlgebraicGeometry.subsingleton_cohomology_dual_ample_char_p`: for an ample invertible sheaf `A`
  on a smooth projective `k`-scheme `X` of dimension `n < p` admitting a smooth separated
  `W₂`-lift, `H^m(X, A^∨) = 0` for all `m < n`.
- `AlgebraicGeometry.kodaira_vanishing_char_p`: under the same hypotheses,
  `H^q(X, ω_{X/k} ⊗ A) = 0` for all `q > 0`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped ExteriorAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Section 1: Local Trivialization Isomorphism for Tensor Powers -/

section LocalTensorTriv

variable {X : Scheme.{u}}

/-- Pure tensor of local sections `a ∈ Γ(A, U)` and `b ∈ Γ(B, U)` in `Γ(A ⊗ B, U)`. -/
@[expose]
def pureTmul (A B : X.Modules) (U : X.Opens) (a : Γ(A, U)) (b : Γ(B, U)) : Γ(A ⊗ B, U) :=
  Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) A B (a ⊗ₜ b)

/-- Iterated pure-tensor section `s^{⊗ r} ⊗ t ∈ Γ(modTensorPow L M r, U)`. -/
@[expose]
def pureTensorPowSec (L : InvertibleSheaf X) (M : X.Modules) :
    (r : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ(M, U) → Γ(modTensorPow L M r, U)
  | 0, _, _, t => t
  | r + 1, U, s, t => pureTmul L.obj (modTensorPow L M r) U s (pureTensorPowSec L M r U s t)

@[simp]
lemma pureTensorPowSec_zero (L : InvertibleSheaf X) (M : X.Modules)
    (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    pureTensorPowSec L M 0 U s t = t := rfl

@[simp]
lemma pureTensorPowSec_succ (L : InvertibleSheaf X) (M : X.Modules) (r : ℕ)
    (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    pureTensorPowSec L M (r + 1) U s t =
      pureTmul L.obj (modTensorPow L M r) U s (pureTensorPowSec L M r U s t) := rfl

private def pureTmulBilin (A B : X.Modules) (U : X.Opens) :
    ((Scheme.Modules.sectionsFunctor U).obj A) →ₗ[Γ(X, U)]
      ((Scheme.Modules.sectionsFunctor U).obj B) →ₗ[Γ(X, U)]
        ((Scheme.Modules.sectionsFunctor U).obj (A ⊗ B)) :=
  LinearMap.compr₂ (TensorProduct.mk Γ(X, U) _ _)
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) A B).hom

private lemma map_pureTmul (A B : X.Modules) {U V : X.Opens} (j : V ⟶ U)
    (a : Γ(A, U)) (b : Γ(B, U)) :
    (A ⊗ B).presheaf.map j.op (pureTmul A B U a b) =
      pureTmul A B V (A.presheaf.map j.op a) (B.presheaf.map j.op b) :=
  Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul A B j a b

private lemma pureTmul_smul_left (A B : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (a : Γ(A, U)) (b : Γ(B, U)) :
    pureTmul A B U (r • a) b = r • pureTmul A B U a b :=
  LinearMap.map_smul₂ (pureTmulBilin A B U) r a b

private lemma pureTmul_smul_right (A B : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (a : Γ(A, U)) (b : Γ(B, U)) :
    pureTmul A B U a (r • b) = r • pureTmul A B U a b :=
  LinearMap.map_smul (pureTmulBilin A B U a) r b

private lemma map_pureTensorPowSec (L : InvertibleSheaf X) (M : X.Modules) (r : ℕ)
    {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    (modTensorPow L M r).presheaf.map j.op (pureTensorPowSec L M r U s t) =
      pureTensorPowSec L M r V (L.obj.presheaf.map j.op s) (M.presheaf.map j.op t) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (L.obj ⊗ modTensorPow L M r).presheaf.map j.op
        (pureTmul L.obj (modTensorPow L M r) U s (pureTensorPowSec L M r U s t)) =
      pureTmul L.obj (modTensorPow L M r) V (L.obj.presheaf.map j.op s)
        (pureTensorPowSec L M r V (L.obj.presheaf.map j.op s) (M.presheaf.map j.op t))
    rw [map_pureTmul, ih]

private lemma pureTensorPowSec_smul_left (L : InvertibleSheaf X) (M : X.Modules)
    (r : ℕ) (U : X.Opens) (a : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    pureTensorPowSec L M r U (a • s) t = a ^ r • pureTensorPowSec L M r U s t := by
  induction r with
  | zero =>
    simp only [pureTensorPowSec_zero, pow_zero]
    exact (one_smul _ t).symm
  | succ r ih =>
    change pureTmul L.obj (modTensorPow L M r) U (a • s) (pureTensorPowSec L M r U (a • s) t) =
      a ^ (r + 1) • pureTmul L.obj (modTensorPow L M r) U s (pureTensorPowSec L M r U s t)
    rw [ih, pureTmul_smul_left, pureTmul_smul_right, smul_smul, pow_succ']

private lemma pureTensorPowSec_smul_right (L : InvertibleSheaf X) (M : X.Modules)
    (r : ℕ) (U : X.Opens) (a : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M, U)) :
    pureTensorPowSec L M r U s (a • t) = a • pureTensorPowSec L M r U s t := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change pureTmul L.obj (modTensorPow L M r) U s (pureTensorPowSec L M r U s (a • t)) =
      a • pureTmul L.obj (modTensorPow L M r) U s (pureTensorPowSec L M r U s t)
    rw [ih, pureTmul_smul_right]

private lemma forget_leftUnitor_hom_app_tmul {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (N : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : Cᵒᵖ) (n : N.val.obj U) :
    let _ : MonoidalCategory
      (_root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
      TauCeti.SheafOfModules.monoidalCategory R
    let fgt := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)
    let _ : fgt.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal R
    ((λ_ N).hom.val.app U).hom
        (((Functor.LaxMonoidal.μ fgt (𝟙_ _) N).app U).hom
          ((1 : R.obj.obj U) ⊗ₜ[R.obj.obj U] n)) = n := by
  let _ : MonoidalCategory
    (_root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
    TauCeti.SheafOfModules.monoidalCategory R
  let fgt := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)
  let _ : fgt.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal R
  have hlu := Functor.LaxMonoidal.left_unitality fgt N
  rw [TauCeti.SheafOfModules.forget_ε R] at hlu
  erw [id_whiskerRight, Category.id_comp] at hlu
  have happ := congrArg (fun φ ↦ (φ.app U).hom ((1 : R.obj.obj U) ⊗ₜ[R.obj.obj U] n)) hlu.symm
  refine happ.trans ?_
  let NU : ModuleCat (R.obj.obj U) := N.val.obj U
  change (λ_ NU).hom ((1 : R.obj.obj U) ⊗ₜ[R.obj.obj U] n) = n
  exact one_smul _ n

private lemma forget_whiskerRight_μ_tmul {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    {M₁ M₂ : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
    (f : M₁ ⟶ M₂)
    (N : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : Cᵒᵖ) (m : M₁.val.obj U) (n : N.val.obj U) :
    let _ : MonoidalCategory
      (_root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
      TauCeti.SheafOfModules.monoidalCategory R
    let fgt := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)
    let _ : fgt.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal R
    ((f ▷ N).val.app U).hom
        (((Functor.LaxMonoidal.μ fgt M₁ N).app U).hom (m ⊗ₜ[R.obj.obj U] n)) =
      ((Functor.LaxMonoidal.μ fgt M₂ N).app U).hom
        (((f.val.app U).hom m) ⊗ₜ[R.obj.obj U] n) := by
  let _ : MonoidalCategory
    (_root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
    TauCeti.SheafOfModules.monoidalCategory R
  let fgt := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)
  let _ : fgt.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal R
  have hnat := Functor.LaxMonoidal.μ_natural_left fgt f N
  exact congrArg (fun ψ ↦ (ψ.app U).hom (m ⊗ₜ[R.obj.obj U] n)) hnat.symm

private def overFunctorMuIso (M N : X.Modules) (V : X.Opens) :
    let R_V := X.sheaf.over V
    let _ : MonoidalCategory
      (_root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R_V)) :=
      TauCeti.SheafOfModules.monoidalCategory R_V
    let M' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := M
    let N' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := N
    let M_V : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R_V) := M'.over V
    let N_V : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R_V) := N'.over V
    let MN_V : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R_V) := (M' ⊗ N').over V
    M_V ⊗ N_V ≅ MN_V :=
  let _ : MonoidalCategory
    (_root_.SheafOfModules.{u} ((TauCeti.SheafOfModules.ringCatSheaf X.sheaf).over V)) :=
    TauCeti.SheafOfModules.monoidalCategory (X.sheaf.over V)
  let F := SheafOfModules.overFunctor (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) V
  let _ : F.Monoidal := SheafOfModules.overFunctorMonoidal (R := X.sheaf) (X := V)
  Functor.Monoidal.μIso F M N

private lemma overFunctorMuIso_hom_app_tmul (M N : X.Modules) {V W : X.Opens} (hWV : W ≤ V)
    (m : Γ(M, W)) (n : Γ(N, W)) :
    let R_V := X.sheaf.over V
    let _ : MonoidalCategory
      (_root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R_V)) :=
      TauCeti.SheafOfModules.monoidalCategory R_V
    let M' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := M
    let N' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := N
    let M_V : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R_V) := M'.over V
    let N_V : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R_V) := N'.over V
    let fgt := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R_V)
    let _ : fgt.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal R_V
    let U : (Over V)ᵒᵖ := op (Over.mk (homOfLE hWV))
    let mU : M_V.val.obj U := m
    let nU : N_V.val.obj U := n
    ((overFunctorMuIso M N V).hom.val.app U).hom
      (((Functor.LaxMonoidal.μ fgt M_V N_V).app U).hom (mU ⊗ₜ[R_V.obj.obj U] nU)) =
      pureTmul M N W m n := by
  let U : (Over V)ᵒᵖ := op (Over.mk (homOfLE hWV))
  let M' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := M
  let N' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := N
  let mW : M'.val.obj (op W) := m
  let nW : N'.val.obj (op W) := n
  have h3 := SheafOfModules.overFunctor_μ_app_tmul (R := X.sheaf) (X := V) M' N' U mW nW
  have h4 : ((Functor.LaxMonoidal.μ (SheafOfModules.forget
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) M' N').app (op W)).hom
        (mW ⊗ₜ[X.sheaf.obj.obj (op W)] nW) = pureTmul M N W m n := by
    let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf :=
      _root_.SheafOfModules.forget _
    let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
    have hcomp : Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) M N =
        (Functor.LaxMonoidal.μ F M N).app (op W) := by
      change Functor.LaxMonoidal.μ
        (F ⋙ TauCeti.PresheafOfModulesOfCommRing.evaluation (op W)) M N = _
      rw [Functor.LaxMonoidal.comp_μ]
      exact Category.id_comp _
    exact (congrArg (fun f ↦ f.hom (m ⊗ₜ[Γ(X, W)] n)) hcomp).symm
  exact h3.trans h4

/-- Over an open `W ≤ V` inside a rank-one trivializing open `V` of `M`, tensoring on the left
with the restricted basis section of `M` gives a `Γ(X, W)`-linear equivalence
`Γ(N, W) ≃ₗ[Γ(X, W)] Γ(M ⊗ N, W)`. -/
def modTmulTrivEquiv (M N : X.Modules) {V W : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) (hWV : W ≤ V) :
    Γ(N, W) ≃ₗ[Γ(X, W)] Γ(M ⊗ N, W) :=
  let R_V := X.sheaf.over V
  let _ : MonoidalCategory
    (_root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R_V)) :=
    TauCeti.SheafOfModules.monoidalCategory R_V
  let M' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := M
  let N' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := N
  let M_V : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R_V) := M'.over V
  let N_V : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R_V) := N'.over V
  let MN_V : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R_V) := (M' ⊗ N').over V
  let tIso : M_V ≅ 𝟙_ _ := trivializationCoordinateIso M t
  let φ : N_V ≅ MN_V := (λ_ N_V).symm ≪≫ whiskerRightIso tIso.symm N_V ≪≫ overFunctorMuIso M N V
  let U : (Over V)ᵒᵖ := op (Over.mk (homOfLE hWV))
  { toFun := fun n ↦ (φ.hom.val.app U).hom n
    invFun := fun y ↦ (φ.inv.val.app U).hom y
    map_add' := fun n₁ n₂ ↦ map_add (φ.hom.val.app U).hom n₁ n₂
    map_smul' := fun r n ↦ (φ.hom.val.app U).hom.map_smul r n
    left_inv := fun n ↦
      congrArg (fun f : N_V ⟶ N_V ↦ (f.val.app U).hom n) φ.hom_inv_id
    right_inv := fun y ↦
      congrArg (fun f : MN_V ⟶ MN_V ↦ (f.val.app U).hom y) φ.inv_hom_id }

@[simp]
lemma modTmulTrivEquiv_apply (M N : X.Modules) {V W : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) (hWV : W ≤ V)
    (n : Γ(N, W)) :
    modTmulTrivEquiv M N t hWV n =
      pureTmul M N W (M.presheaf.map (homOfLE hWV).op (trivializationGenerator M t)) n := by
  let R_V := X.sheaf.over V
  let _ : MonoidalCategory
    (_root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R_V)) :=
    TauCeti.SheafOfModules.monoidalCategory R_V
  let M' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := M
  let N' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := N
  let M_V : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R_V) := M'.over V
  let N_V : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R_V) := N'.over V
  let tIso : M_V ≅ 𝟙_ _ := trivializationCoordinateIso M t
  let fgt := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R_V)
  let _ : fgt.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal R_V
  let U : (Over V)ᵒᵖ := op (Over.mk (homOfLE hWV))
  let eW : Γ(M, W) := M.presheaf.map (homOfLE hWV).op (trivializationGenerator M t)
  let nU : N_V.val.obj U := n
  let eU : M_V.val.obj U := eW
  let oneU : (𝟙_ (_root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R_V))).val.obj U :=
    (1 : R_V.obj.obj U)
  let s0 : Γ(M, W) := (tIso.inv.val.app U).hom oneU
  have hgen : (tIso.inv.val.app U).hom oneU = eU := by
    apply (trivializationCoordinate M t (homOfLE hWV)).injective
    rw [trivializationCoordinate_map_trivializationGenerator]
    change trivializationCoordinate M t (homOfLE hWV) s0 = 1
    rw [trivializationCoordinate_apply M t (homOfLE hWV) s0]
    exact congrArg (fun f : SheafOfModules.unit (X.ringCatSheaf.over V) ⟶ _ ↦
      (f.val.app U).hom (1 : Γ(X, W))) (trivializationCoordinateIso M t).inv_hom_id
  have h1 : ((λ_ N_V).inv.val.app U).hom nU =
      ((Functor.LaxMonoidal.μ fgt (𝟙_ _) N_V).app U).hom
        ((1 : R_V.obj.obj U) ⊗ₜ[R_V.obj.obj U] nU) := by
    have hlu := forget_leftUnitor_hom_app_tmul R_V N_V U nU
    have hinj := congrArg ((λ_ N_V).inv.val.app U).hom hlu
    have hid : ((λ_ N_V).inv.val.app U).hom
        (((λ_ N_V).hom.val.app U).hom
          (((Functor.LaxMonoidal.μ fgt (𝟙_ _) N_V).app U).hom
            ((1 : R_V.obj.obj U) ⊗ₜ[R_V.obj.obj U] nU))) =
        ((Functor.LaxMonoidal.μ fgt (𝟙_ _) N_V).app U).hom
          ((1 : R_V.obj.obj U) ⊗ₜ[R_V.obj.obj U] nU) :=
      congrArg (fun f : (𝟙_ _ ⊗ N_V) ⟶ (𝟙_ _ ⊗ N_V) ↦ (f.val.app U).hom _)
        (λ_ N_V).hom_inv_id
    exact hinj.symm.trans hid
  have h2 : ((tIso.inv ▷ N_V).val.app U).hom
        (((Functor.LaxMonoidal.μ fgt (𝟙_ _) N_V).app U).hom
          ((1 : R_V.obj.obj U) ⊗ₜ[R_V.obj.obj U] nU)) =
      ((Functor.LaxMonoidal.μ fgt M_V N_V).app U).hom (eU ⊗ₜ[R_V.obj.obj U] nU) :=
    (forget_whiskerRight_μ_tmul R_V tIso.inv N_V U oneU nU).trans
      (congrArg (fun x ↦ ((Functor.LaxMonoidal.μ fgt M_V N_V).app U).hom
        (x ⊗ₜ[R_V.obj.obj U] nU)) hgen)
  have h3 := overFunctorMuIso_hom_app_tmul M N hWV eW n
  change ((overFunctorMuIso M N V).hom.val.app U).hom
      (((tIso.inv ▷ N_V).val.app U).hom (((λ_ N_V).inv.val.app U).hom nU)) =
    pureTmul M N W eW n
  exact (congrArg ((overFunctorMuIso M N V).hom.val.app U).hom
    ((congrArg ((tIso.inv ▷ N_V).val.app U).hom h1).trans h2)).trans h3

/-- Over an open `W ≤ V` inside a trivializing chart of `L`, iterated pure tensoring with the
restricted basis section gives a `Γ(X, W)`-linear equivalence
`Γ(M, W) ≃ₗ[Γ(X, W)] Γ(modTensorPow L M r, W)`. -/
def modTensorPowTrivEquiv (L : InvertibleSheaf X) (M : X.Modules) :
    (r : ℕ) → {V W : X.Opens} →
      (SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V) → W ≤ V →
      Γ(M, W) ≃ₗ[Γ(X, W)] Γ(modTensorPow L M r, W)
  | 0, _, _, _, _ => LinearEquiv.refl _ _
  | r + 1, _, _, t, hWV =>
    (modTensorPowTrivEquiv L M r t hWV).trans
      (modTmulTrivEquiv L.obj (modTensorPow L M r) t hWV)

@[simp]
lemma modTensorPowTrivEquiv_apply (L : InvertibleSheaf X) (M : X.Modules) (r : ℕ)
    {V W : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V) (hWV : W ≤ V)
    (m : Γ(M, W)) :
    modTensorPowTrivEquiv L M r t hWV m =
      pureTensorPowSec L M r W
        (L.obj.presheaf.map (homOfLE hWV).op (trivializationGenerator L.obj t)) m := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change modTmulTrivEquiv L.obj (modTensorPow L M r) t hWV
        (modTensorPowTrivEquiv L M r t hWV m) = _
    rw [modTmulTrivEquiv_apply, ih]
    rfl

end LocalTensorTriv

/-! ### Section 2: Row Complexes as Ordered Čech Complexes -/

section RowCechHelpers

private def boundedComplexCohomEquivOfIso {R : Type u} [CommRing R] {N₁ N₂ : ℕ}
    {C₁ : BoundedComplex R N₁} {C₂ : BoundedComplex R N₂}
    (f : BoundedComplex.Hom C₁ C₂) (g : BoundedComplex.Hom C₂ C₁)
    (hfg : ∀ q x, g.f q (f.f q x) = x) (hgf : ∀ q y, f.f q (g.f q y) = y) (r : ℕ) :
    C₁.cohom r ≃ₗ[R] C₂.cohom r where
  toLinearMap := BoundedComplex.cohomMap f r
  invFun := BoundedComplex.cohomMap g r
  left_inv z := by
    refine Submodule.Quotient.induction_on _ z fun ⟨x, hx⟩ ↦ ?_
    have hx' : C₁.d r x = 0 := LinearMap.mem_ker.mp hx
    change BoundedComplex.cohomMap g r (BoundedComplex.cohomMap f r (C₁.cohomMk r x hx')) =
      C₁.cohomMk r x hx'
    rw [BoundedComplex.cohomMap_mk, BoundedComplex.cohomMap_mk]
    simp only [hfg]
  right_inv z := by
    refine Submodule.Quotient.induction_on _ z fun ⟨y, hy⟩ ↦ ?_
    have hy' : C₂.d r y = 0 := LinearMap.mem_ker.mp hy
    change BoundedComplex.cohomMap f r (BoundedComplex.cohomMap g r (C₂.cohomMk r y hy')) =
      C₂.cohomMk r y hy'
    rw [BoundedComplex.cohomMap_mk, BoundedComplex.cohomMap_mk]
    simp only [hgf]

private def secModEqEquiv {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (M : X.Modules) {W₁ W₂ : X.Opens} (heq : W₁ = W₂) :
    secMod k M W₂ ≃ₗ[k] secMod k M W₁ where
  toLinearMap := (((sectionsBasePresheafFunctor k).obj M).map (homOfLE heq.le).op).hom
  invFun := (((sectionsBasePresheafFunctor k).obj M).map (homOfLE heq.ge).op).hom
  left_inv s := by
    change ((((sectionsBasePresheafFunctor k).obj M).map (homOfLE heq.le).op ≫
      ((sectionsBasePresheafFunctor k).obj M).map (homOfLE heq.ge).op).hom) s = s
    rw [← Functor.map_comp]
    have hid : (homOfLE heq.le).op ≫ (homOfLE heq.ge).op = 𝟙 (op W₂) := Subsingleton.elim _ _
    rw [hid, CategoryTheory.Functor.map_id]; rfl
  right_inv s := by
    change ((((sectionsBasePresheafFunctor k).obj M).map (homOfLE heq.ge).op ≫
      ((sectionsBasePresheafFunctor k).obj M).map (homOfLE heq.le).op).hom) s = s
    rw [← Functor.map_comp]
    have hid : (homOfLE heq.ge).op ≫ (homOfLE heq.le).op = 𝟙 (op W₁) := Subsingleton.elim _ _
    rw [hid, CategoryTheory.Functor.map_id]; rfl

private lemma openInter_cover_le_triv {p : ℕ} {k W₂ : Type u} [Field k] [CommRing W₂]
    {Xtilde X : Scheme.{u}} [Xtilde.Over (Spec (.of W₂))] [X.Over (Spec (.of k))]
    {g : X ⟶ Xtilde} {n : ℕ} {L : InvertibleSheaf X}
    (C : LiftedFrobCover p k W₂ Xtilde X g n L) {r : ℕ} (α : Simplex C.size r) :
    openInter C.openCover α ≤ C.trivOpen (α.1 0) :=
  (openInter_le_vertex C.openCover α 0).trans (C.openCover_le_trivOpen (α.1 0))

private def vertexGen {p : ℕ} {k W₂ : Type u} [Field k] [CommRing W₂]
    {Xtilde X : Scheme.{u}} [Xtilde.Over (Spec (.of W₂))] [X.Over (Spec (.of k))]
    {g : X ⟶ Xtilde} {n : ℕ} {L : InvertibleSheaf X}
    (C : LiftedFrobCover p k W₂ Xtilde X g n L) {r : ℕ} (α : Simplex C.size r) :
    Γ(L.obj, openInter C.openCover α) :=
  L.obj.presheaf.map (homOfLE (openInter_cover_le_triv C α)).op
    (trivializationGenerator L.obj (C.triv (α.1 0)))

private lemma map_vertexGen_face {p : ℕ} {k W₂ : Type u} [Field k] [CommRing W₂]
    {Xtilde X : Scheme.{u}} [Xtilde.Over (Spec (.of W₂))] [X.Over (Spec (.of k))]
    {g : X ⟶ Xtilde} {n : ℕ} {L : InvertibleSheaf X}
    (C : LiftedFrobCover p k W₂ Xtilde X g n L)
    {r : ℕ} (β : Simplex C.size (r + 1)) (j : Fin (r + 2)) :
    L.obj.presheaf.map (homOfLE (openInter_le_face C.openCover β j)).op
        (vertexGen C (β.face j)) =
      (if j = 0 then
        X.presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op (C.transFunc β)
       else 1) • vertexGen C β := by
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    have htrans := congrArg
      (L.obj.presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op)
      (C.transFunc_smul_gen β)
    rw [Scheme.Modules.map_smul] at htrans
    have hlhs : L.obj.presheaf.map (homOfLE (openInter_le_face C.openCover β 0)).op
        (vertexGen C (β.face 0)) =
        L.obj.presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op
          (L.obj.presheaf.map
            (homOfLE ((preimage_le_preimage g (openInter_le_vertex C.openLift β 1)).trans
              (C.openCover_le_trivOpen (β.1 1)))).op
            (trivializationGenerator L.obj (C.triv (β.1 1)))) := by
      dsimp only [vertexGen]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    have hrhs : vertexGen C β =
        L.obj.presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op
          (L.obj.presheaf.map
            (homOfLE ((preimage_le_preimage g (openInter_le_vertex C.openLift β 0)).trans
              (C.openCover_le_trivOpen (β.1 0)))).op
            (trivializationGenerator L.obj (C.triv (β.1 0)))) := by
      dsimp only [vertexGen]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [hlhs, hrhs]
    exact htrans
  · simp only [hj, ↓reduceIte, one_smul]
    have h0 : (β.face j).1 0 = β.1 0 := by
      have hlt : (0 : Fin (r + 1)).castSucc < j :=
        Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
      rw [Simplex.face_val, Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    have hgen : ∀ (v₁ v₂ : Fin C.size) (hv : v₁ = v₂)
        (h₁ : openInter C.openCover (β.face j) ≤ C.trivOpen v₁)
        (h₂ : openInter C.openCover β ≤ C.trivOpen v₂),
        L.obj.presheaf.map (homOfLE (openInter_le_face C.openCover β j)).op
          (L.obj.presheaf.map (homOfLE h₁).op (trivializationGenerator L.obj (C.triv v₁))) =
        L.obj.presheaf.map (homOfLE h₂).op (trivializationGenerator L.obj (C.triv v₂)) := by
      rintro v _ rfl h₁ h₂
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    exact hgen _ _ h0 _ _

end RowCechHelpers

section RowCechComparison

variable {p : ℕ} [hp : Fact p.Prime] {k W₂ : Type u}
  [Field k] [CharP k p] [CommRing W₂] [Algebra W₂ k]
  (hW : PrimeFieldModP2Lift p k W₂)
  {Xtilde X : Scheme.{u}} [Xtilde.Over (Spec (.of W₂))] [X.Over (Spec (.of k))]
  {g : X ⟶ Xtilde}
  (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
    (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
  [Smooth (Xtilde ↘ Spec (.of W₂))] [IsSeparated (Xtilde ↘ Spec (.of W₂))]
  {n : ℕ} {L : InvertibleSheaf X}

private def simplexZeroDiffEquiv (C : LiftedFrobCover p k W₂ Xtilde X g n L)
    (q r : ℕ) (α : Simplex C.size r) :
    let D := C.toSimplicialFrobCover hW H
    (⋀[D.ring α]^q Ω[D.ring α⁄k]) ≃ₗ[k]
      secMod k (modTensorPow L (omegaExtPower k X q) 1) (openInter C.openCover α) :=
  let D := C.toSimplicialFrobCover hW H
  let Uα : X.affineOpens := ⟨g ⁻¹ᵁ openInter C.openLift α,
    isAffineOpen_preimage_lift H (C.isAffineOpen_openInter_lift α)⟩
  let _ : Algebra k Γ(X, Uα.1) := openAlgebra k X Uα.1
  let e1raw := omegaExtPowerSectionsEquiv k X q Uα
  let e1 : (⋀[D.ring α]^q Ω[D.ring α⁄k]) ≃ₗ[k] secMod k (omegaExtPower k X q) Uα.1 :=
    { toFun := e1raw
      invFun := e1raw.symm
      map_add' := e1raw.map_add
      map_smul' := fun c ω ↦ by
        let ω' : ⋀[Γ(X, Uα.1)]^q Ω[Γ(X, Uα.1)⁄k] := ω
        exact e1raw.map_smul (algebraMap k Γ(X, Uα.1) c) ω'
      left_inv := e1raw.left_inv
      right_inv := e1raw.right_inv }
  let e2 : secMod k (omegaExtPower k X q) Uα.1 ≃ₗ[k]
      secMod k (omegaExtPower k X q) (openInter C.openCover α) :=
    secModEqEquiv (omegaExtPower k X q) (C.openInter_openCover_eq α)
  let e3raw : Γ(omegaExtPower k X q, openInter C.openCover α) ≃ₗ[Γ(X, openInter C.openCover α)]
      Γ(modTensorPow L (omegaExtPower k X q) 1, openInter C.openCover α) :=
    modTensorPowTrivEquiv L (omegaExtPower k X q) 1
      (C.triv (α.1 0)) (openInter_cover_le_triv C α)
  let e3 : secMod k (omegaExtPower k X q) (openInter C.openCover α) ≃ₗ[k]
      secMod k (modTensorPow L (omegaExtPower k X q) 1) (openInter C.openCover α) :=
    { toFun := e3raw
      invFun := e3raw.symm
      map_add' := e3raw.map_add
      map_smul' := fun c s ↦ by
        let s' : Γ(omegaExtPower k X q, openInter C.openCover α) := s
        exact e3raw.map_smul (((X.baseRingToStructurePresheaf k).app
          (op (openInter C.openCover α))).hom c) s'
      left_inv := e3raw.left_inv
      right_inv := e3raw.right_inv }
  (e1.trans e2).trans e3

private lemma simplexZeroDiffEquiv_apply (C : LiftedFrobCover p k W₂ Xtilde X g n L)
    (q r : ℕ) (α : Simplex C.size r)
    (ω : let D := C.toSimplicialFrobCover hW H; ⋀[D.ring α]^q Ω[D.ring α⁄k]) :
    simplexZeroDiffEquiv hW H C q r α ω =
      pureTensorPowSec L (omegaExtPower k X q) 1 (openInter C.openCover α) (vertexGen C α)
        ((omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq α).le).op
          (omegaExtPowerSectionsEquiv k X q
            ⟨g ⁻¹ᵁ openInter C.openLift α,
              isAffineOpen_preimage_lift H (C.isAffineOpen_openInter_lift α)⟩ ω)) := by
  dsimp only [simplexZeroDiffEquiv, LinearEquiv.trans_apply, secModEqEquiv]
  exact modTensorPowTrivEquiv_apply L (omegaExtPower k X q) 1 (C.triv (α.1 0))
    (openInter_cover_le_triv C α) _

private def simplexDeRhamEquiv (C : LiftedFrobCover p k W₂ Xtilde X g n L)
    (q r : ℕ) (α : Simplex C.size r) :
    let D := C.toSimplicialFrobCover hW H
    FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k]) ≃ₗ[k]
      secMod k (modTensorPow L (omegaExtPower k X q) p) (openInter C.openCover α) :=
  let D := C.toSimplicialFrobCover hW H
  let Uα : X.affineOpens := ⟨g ⁻¹ᵁ openInter C.openLift α,
    isAffineOpen_preimage_lift H (C.isAffineOpen_openInter_lift α)⟩
  let _ : Algebra k Γ(X, Uα.1) := openAlgebra k X Uα.1
  let e0 : FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k]) ≃ₗ[k]
      (⋀[D.ring α]^q Ω[D.ring α⁄k]) :=
    { toFun := FrobMod.val
      invFun := FrobMod.mk
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        change (algebraMap k (D.ring α) c • x).val = c • x.val
        rw [FrobMod.smul_val, ← map_pow, hW.frob_id c]
        exact (algebraMap_smul (D.ring α) c x.val).symm
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e1raw := omegaExtPowerSectionsEquiv k X q Uα
  let e1 : (⋀[D.ring α]^q Ω[D.ring α⁄k]) ≃ₗ[k] secMod k (omegaExtPower k X q) Uα.1 :=
    { toFun := e1raw
      invFun := e1raw.symm
      map_add' := e1raw.map_add
      map_smul' := fun c ω ↦ by
        let ω' : ⋀[Γ(X, Uα.1)]^q Ω[Γ(X, Uα.1)⁄k] := ω
        exact e1raw.map_smul (algebraMap k Γ(X, Uα.1) c) ω'
      left_inv := e1raw.left_inv
      right_inv := e1raw.right_inv }
  let e2 : secMod k (omegaExtPower k X q) Uα.1 ≃ₗ[k]
      secMod k (omegaExtPower k X q) (openInter C.openCover α) :=
    secModEqEquiv (omegaExtPower k X q) (C.openInter_openCover_eq α)
  let e3raw : Γ(omegaExtPower k X q, openInter C.openCover α) ≃ₗ[Γ(X, openInter C.openCover α)]
      Γ(modTensorPow L (omegaExtPower k X q) p, openInter C.openCover α) :=
    modTensorPowTrivEquiv L (omegaExtPower k X q) p
      (C.triv (α.1 0)) (openInter_cover_le_triv C α)
  let e3 : secMod k (omegaExtPower k X q) (openInter C.openCover α) ≃ₗ[k]
      secMod k (modTensorPow L (omegaExtPower k X q) p) (openInter C.openCover α) :=
    { toFun := e3raw
      invFun := e3raw.symm
      map_add' := e3raw.map_add
      map_smul' := fun c s ↦ by
        let s' : Γ(omegaExtPower k X q, openInter C.openCover α) := s
        exact e3raw.map_smul (((X.baseRingToStructurePresheaf k).app
          (op (openInter C.openCover α))).hom c) s'
      left_inv := e3raw.left_inv
      right_inv := e3raw.right_inv }
  ((e0.trans e1).trans e2).trans e3

private lemma simplexDeRhamEquiv_apply (C : LiftedFrobCover p k W₂ Xtilde X g n L)
    (q r : ℕ) (α : Simplex C.size r)
    (ω : let D := C.toSimplicialFrobCover hW H
      FrobMod p k (D.ring α) (⋀[D.ring α]^q Ω[D.ring α⁄k])) :
    simplexDeRhamEquiv hW H C q r α ω =
      pureTensorPowSec L (omegaExtPower k X q) p (openInter C.openCover α) (vertexGen C α)
        ((omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq α).le).op
          (omegaExtPowerSectionsEquiv k X q
            ⟨g ⁻¹ᵁ openInter C.openLift α,
              isAffineOpen_preimage_lift H (C.isAffineOpen_openInter_lift α)⟩ ω.val)) := by
  dsimp only [simplexDeRhamEquiv, LinearEquiv.trans_apply, secModEqEquiv]
  exact modTensorPowTrivEquiv_apply L (omegaExtPower k X q) p (C.triv (α.1 0))
    (openInter_cover_le_triv C α) _

private lemma zeroDiffRow_cohom_equiv (C : LiftedFrobCover p k W₂ Xtilde X g n L) (q r : ℕ) :
    Nonempty (((C.toSimplicialFrobCover hW H).zeroDiffComplex.rowComplex q).cohom r ≃ₗ[k]
      (orderedCech k C.openCover (modTensorPow L (omegaExtPower k X q) 1)).cohom r) := by
  let D := C.toSimplicialFrobCover hW H
  let eDeg : ∀ s, (D.zeroDiffComplex.rowComplex q).obj s ≃ₗ[k]
      (orderedCech k C.openCover (modTensorPow L (omegaExtPower k X q) 1)).obj s :=
    fun s ↦ LinearEquiv.piCongrRight (fun α ↦ simplexZeroDiffEquiv hW H C q s α)
  have hcomm : ∀ s (c : (D.zeroDiffComplex.rowComplex q).obj s),
      (orderedCech k C.openCover (modTensorPow L (omegaExtPower k X q) 1)).d s (eDeg s c) =
        eDeg (s + 1) ((D.zeroDiffComplex.rowComplex q).d s c) := by
    intro s c
    funext β
    rw [orderedCech_d_apply]
    change ∑ j : Fin (s + 2), (-1 : ℤ) ^ j.1 •
        (modTensorPow L (omegaExtPower k X q) 1).presheaf.map
          (homOfLE (openInter_le_face C.openCover β j)).op
          (simplexZeroDiffEquiv hW H C q s (β.face j) (c (β.face j))) =
      simplexZeroDiffEquiv hW H C q (s + 1) β
        (∑ j : Fin (s + 2), (-1 : ℤ) ^ j.1 •
          (if j = 0 then D.trans β else 1) •
          extPowerMap k (D.ring (β.face j)) (D.res (Simplex.Sub.face β j)) q (c (β.face j)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul]
    congr 1
    let Uβ : X.affineOpens := ⟨g ⁻¹ᵁ openInter C.openLift β,
      isAffineOpen_preimage_lift H (C.isAffineOpen_openInter_lift β)⟩
    let Uj : X.affineOpens := ⟨g ⁻¹ᵁ openInter C.openLift (β.face j),
      isAffineOpen_preimage_lift H (C.isAffineOpen_openInter_lift (β.face j))⟩
    have hVU : Uβ.1 ≤ Uj.1 :=
      preimage_le_preimage g (openInter_le_of_sub C.openLift (Simplex.Sub.face β j))
    let coeff : Γ(X, openInter C.openCover β) :=
      if j = 0 then X.presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op (C.transFunc β)
      else 1
    let ωβ := extPowerMap k (D.ring (β.face j)) (D.res (Simplex.Sub.face β j)) q (c (β.face j))
    let sβ : Γ(omegaExtPower k X q, openInter C.openCover β) :=
      (omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op
        (omegaExtPowerSectionsEquiv k X q Uβ ωβ)
    have hnat : (omegaExtPower k X q).presheaf.map
          (homOfLE (openInter_le_face C.openCover β j)).op
          ((omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq (β.face j)).le).op
            (omegaExtPowerSectionsEquiv k X q Uj (c (β.face j)))) = sβ := by
      have hres : (omegaExtPower k X q).presheaf.map
            (homOfLE (openInter_le_face C.openCover β j)).op
            ((omegaExtPower k X q).presheaf.map
              (homOfLE (C.openInter_openCover_eq (β.face j)).le).op
              (omegaExtPowerSectionsEquiv k X q Uj (c (β.face j)))) =
          (omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op
            ((omegaExtPower k X q).presheaf.map (homOfLE hVU).op
              (omegaExtPowerSectionsEquiv k X q Uj (c (β.face j)))) := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
      exact hres.trans (congrArg
        ((omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op)
        (omegaExtPowerSectionsEquiv_natural k X q (U := Uj) (V := Uβ) hVU (c (β.face j))))
    have hlhs : (modTensorPow L (omegaExtPower k X q) 1).presheaf.map
          (homOfLE (openInter_le_face C.openCover β j)).op
          (simplexZeroDiffEquiv hW H C q s (β.face j) (c (β.face j))) =
        coeff • pureTensorPowSec L (omegaExtPower k X q) 1
          (openInter C.openCover β) (vertexGen C β) sβ := by
      rw [simplexZeroDiffEquiv_apply, map_pureTensorPowSec, map_vertexGen_face, hnat,
        pureTensorPowSec_smul_left, pow_one]
    have hcoeff : X.presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op
        (if j = 0 then D.trans β else 1) = coeff := by
      by_cases hj : j = 0
      · subst hj; rfl
      · simp only [hj, ↓reduceIte, coeff, map_one]
    have hrhs : simplexZeroDiffEquiv hW H C q (s + 1) β
          ((if j = 0 then D.trans β else 1) • ωβ) =
        coeff • pureTensorPowSec L (omegaExtPower k X q) 1
          (openInter C.openCover β) (vertexGen C β) sβ := by
      rw [simplexZeroDiffEquiv_apply]
      have h1 := (omegaExtPowerSectionsEquiv k X q Uβ).map_smul
        (if j = 0 then D.trans β else 1) ωβ
      have h2 := Scheme.Modules.map_smul (omegaExtPower k X q)
        (homOfLE (C.openInter_openCover_eq β).le) (if j = 0 then D.trans β else 1)
        (omegaExtPowerSectionsEquiv k X q Uβ ωβ)
      have h3 : (omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op
          (omegaExtPowerSectionsEquiv k X q Uβ ((if j = 0 then D.trans β else 1) • ωβ)) =
          coeff • sβ := by
        refine (congrArg _ h1).trans (h2.trans ?_)
        exact congrArg (· • sβ) hcoeff
      exact (congrArg _ h3).trans (pureTensorPowSec_smul_right L (omegaExtPower k X q) 1 _ _ _ _)
    exact hlhs.trans hrhs.symm
  let fHom : BoundedComplex.Hom (D.zeroDiffComplex.rowComplex q)
      (orderedCech k C.openCover (modTensorPow L (omegaExtPower k X q) 1)) :=
    { f := fun s ↦ (eDeg s).toLinearMap
      comm := hcomm }
  let gHom : BoundedComplex.Hom
      (orderedCech k C.openCover (modTensorPow L (omegaExtPower k X q) 1))
      (D.zeroDiffComplex.rowComplex q) :=
    { f := fun s ↦ (eDeg s).symm.toLinearMap
      comm := fun s y ↦ by
        apply (eDeg (s + 1)).injective
        simp only [LinearEquiv.coe_toLinearMap]
        rw [LinearEquiv.apply_symm_apply, ← hcomm, LinearEquiv.apply_symm_apply] }
  exact ⟨boundedComplexCohomEquivOfIso fHom gHom
    (fun s x ↦ (eDeg s).left_inv x) (fun s y ↦ (eDeg s).right_inv y) r⟩

private lemma deRhamRow_face_comm (C : LiftedFrobCover p k W₂ Xtilde X g n L)
    (q s : ℕ) (β : Simplex C.size (s + 1)) (j : Fin (s + 2))
    (x : let D := C.toSimplicialFrobCover hW H
      FrobMod p k (D.ring (β.face j)) (⋀[D.ring (β.face j)]^q Ω[D.ring (β.face j)⁄k])) :
    let D := C.toSimplicialFrobCover hW H
    (modTensorPow L (omegaExtPower k X q) p).presheaf.map
        (homOfLE (openInter_le_face C.openCover β j)).op
        (simplexDeRhamEquiv hW H C q s (β.face j) x) =
      simplexDeRhamEquiv hW H C q (s + 1) β
        ((if j = 0 then D.trans β else 1) •
          D.frobExtPowerMap (Simplex.Sub.face β j) q x) := by
  let D := C.toSimplicialFrobCover hW H
  let Uβ : X.affineOpens := ⟨g ⁻¹ᵁ openInter C.openLift β,
    isAffineOpen_preimage_lift H (C.isAffineOpen_openInter_lift β)⟩
  let Uj : X.affineOpens := ⟨g ⁻¹ᵁ openInter C.openLift (β.face j),
    isAffineOpen_preimage_lift H (C.isAffineOpen_openInter_lift (β.face j))⟩
  have hVU : Uβ.1 ≤ Uj.1 :=
    preimage_le_preimage g (openInter_le_of_sub C.openLift (Simplex.Sub.face β j))
  let coeff : Γ(X, openInter C.openCover β) :=
    if j = 0 then X.presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op (C.transFunc β)
    else 1
  let ωβ := extPowerMap k (D.ring (β.face j)) (D.res (Simplex.Sub.face β j)) q x.val
  let sβ : Γ(omegaExtPower k X q, openInter C.openCover β) :=
    (omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op
      (omegaExtPowerSectionsEquiv k X q Uβ ωβ)
  have hnat : (omegaExtPower k X q).presheaf.map
        (homOfLE (openInter_le_face C.openCover β j)).op
        ((omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq (β.face j)).le).op
          (omegaExtPowerSectionsEquiv k X q Uj x.val)) = sβ := by
    have hres : (omegaExtPower k X q).presheaf.map
          (homOfLE (openInter_le_face C.openCover β j)).op
          ((omegaExtPower k X q).presheaf.map
            (homOfLE (C.openInter_openCover_eq (β.face j)).le).op
            (omegaExtPowerSectionsEquiv k X q Uj x.val)) =
        (omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op
          ((omegaExtPower k X q).presheaf.map (homOfLE hVU).op
            (omegaExtPowerSectionsEquiv k X q Uj x.val)) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    exact hres.trans (congrArg
      ((omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op)
      (omegaExtPowerSectionsEquiv_natural k X q (U := Uj) (V := Uβ) hVU x.val))
  have hlhs : (modTensorPow L (omegaExtPower k X q) p).presheaf.map
        (homOfLE (openInter_le_face C.openCover β j)).op
        (simplexDeRhamEquiv hW H C q s (β.face j) x) =
      coeff ^ p • pureTensorPowSec L (omegaExtPower k X q) p
        (openInter C.openCover β) (vertexGen C β) sβ := by
    rw [simplexDeRhamEquiv_apply, map_pureTensorPowSec, map_vertexGen_face, hnat,
      pureTensorPowSec_smul_left]
  have hcoeff : X.presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op
      ((if j = 0 then D.trans β else 1) ^ p) = coeff ^ p := by
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, coeff]
      exact map_pow (X.presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op).hom
        (C.transFunc β) p
    · simp only [hj, ↓reduceIte, coeff, one_pow]
      exact map_one (X.presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op).hom
  have hrhs : simplexDeRhamEquiv hW H C q (s + 1) β
        ((if j = 0 then D.trans β else 1) •
          D.frobExtPowerMap (Simplex.Sub.face β j) q x) =
      coeff ^ p • pureTensorPowSec L (omegaExtPower k X q) p
        (openInter C.openCover β) (vertexGen C β) sβ := by
    rw [simplexDeRhamEquiv_apply, FrobMod.smul_val, D.frobExtPowerMap_val]
    have h1 := (omegaExtPowerSectionsEquiv k X q Uβ).map_smul
      ((if j = 0 then D.trans β else 1) ^ p) ωβ
    have h2 := Scheme.Modules.map_smul (omegaExtPower k X q)
      (homOfLE (C.openInter_openCover_eq β).le) ((if j = 0 then D.trans β else 1) ^ p)
      (omegaExtPowerSectionsEquiv k X q Uβ ωβ)
    have h3 : (omegaExtPower k X q).presheaf.map (homOfLE (C.openInter_openCover_eq β).le).op
        (omegaExtPowerSectionsEquiv k X q Uβ (((if j = 0 then D.trans β else 1) ^ p) • ωβ)) =
        coeff ^ p • sβ := by
      refine (congrArg _ h1).trans (h2.trans ?_)
      exact congrArg (· • sβ) hcoeff
    exact (congrArg (pureTensorPowSec L (omegaExtPower k X q) p
        (openInter C.openCover β) (vertexGen C β)) h3).trans
      (pureTensorPowSec_smul_right L (omegaExtPower k X q) p _ _ _ _)
  exact hlhs.trans hrhs.symm

private lemma deRhamRow_cohom_equiv (C : LiftedFrobCover p k W₂ Xtilde X g n L) (q r : ℕ) :
    Nonempty (((C.toSimplicialFrobCover hW H).deRhamComplex.rowComplex q).cohom r ≃ₗ[k]
      (orderedCech k C.openCover (modTensorPow L (omegaExtPower k X q) p)).cohom r) := by
  let D := C.toSimplicialFrobCover hW H
  let eDeg : ∀ s, (D.deRhamComplex.rowComplex q).obj s ≃ₗ[k]
      (orderedCech k C.openCover (modTensorPow L (omegaExtPower k X q) p)).obj s :=
    fun s ↦ LinearEquiv.piCongrRight (fun α ↦ simplexDeRhamEquiv hW H C q s α)
  have hcomm : ∀ s (c : (D.deRhamComplex.rowComplex q).obj s),
      (orderedCech k C.openCover (modTensorPow L (omegaExtPower k X q) p)).d s (eDeg s c) =
        eDeg (s + 1) ((D.deRhamComplex.rowComplex q).d s c) := by
    intro s c
    funext β
    rw [orderedCech_d_apply]
    change ∑ j : Fin (s + 2), (-1 : ℤ) ^ j.1 •
        (modTensorPow L (omegaExtPower k X q) p).presheaf.map
          (homOfLE (openInter_le_face C.openCover β j)).op
          (simplexDeRhamEquiv hW H C q s (β.face j) (c (β.face j))) =
      simplexDeRhamEquiv hW H C q (s + 1) β
        (∑ j : Fin (s + 2), (-1 : ℤ) ^ j.1 •
          (if j = 0 then D.trans β else 1) •
          D.frobExtPowerMap (Simplex.Sub.face β j) q (c (β.face j)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul]
    exact congrArg (((-1 : ℤ) ^ j.1) • ·) (deRhamRow_face_comm hW H C q s β j (c (β.face j)))
  let fHom : BoundedComplex.Hom (D.deRhamComplex.rowComplex q)
      (orderedCech k C.openCover (modTensorPow L (omegaExtPower k X q) p)) :=
    { f := fun s ↦ (eDeg s).toLinearMap
      comm := hcomm }
  let gHom : BoundedComplex.Hom
      (orderedCech k C.openCover (modTensorPow L (omegaExtPower k X q) p))
      (D.deRhamComplex.rowComplex q) :=
    { f := fun s ↦ (eDeg s).symm.toLinearMap
      comm := fun s y ↦ by
        apply (eDeg (s + 1)).injective
        simp only [LinearEquiv.coe_toLinearMap]
        rw [LinearEquiv.apply_symm_apply, ← hcomm, LinearEquiv.apply_symm_apply] }
  exact ⟨boundedComplexCohomEquivOfIso fHom gHom
    (fun s x ↦ (eDeg s).left_inv x) (fun s y ↦ (eDeg s).right_inv y) r⟩

end RowCechComparison

/-! ### Section 3: Duals, Frobenius Inequality, and Kodaira Vanishing in Characteristic `p` -/

section KodairaCharP

private lemma isFiniteLocallyFree_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    Scheme.Modules.isFiniteLocallyFree X L.obj :=
  ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property

private lemma isLocallyFree_of_flf {X : Scheme.{u}} {M : X.Modules}
    (h : Scheme.Modules.isFiniteLocallyFree X M) : M.IsLocallyFree := h.1

private lemma isFinitePresentation_of_flf {X : Scheme.{u}} {M : X.Modules}
    (h : Scheme.Modules.isFiniteLocallyFree X M) : M.IsFinitePresentation := h.2

private lemma isFiniteType_of_flf {X : Scheme.{u}} {M : X.Modules}
    (h : Scheme.Modules.isFiniteLocallyFree X M) : M.IsFiniteType := by
  let M' : _root_.SheafOfModules X.ringCatSheaf := M
  have _ : M'.IsFinitePresentation := h.2
  exact inferInstanceAs M'.IsFiniteType

private lemma isQuasicoherent_of_flf {X : Scheme.{u}} {M : X.Modules}
    (h : Scheme.Modules.isFiniteLocallyFree X M) : M.IsQuasicoherent := by
  let M' : _root_.SheafOfModules X.ringCatSheaf := M
  have _ : M'.IsLocallyFree := h.1
  exact inferInstanceAs M'.IsQuasicoherent

private lemma isFiniteLocallyFree_omegaExtPower {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] (q : ℕ) :
    Scheme.Modules.isFiniteLocallyFree X (omegaExtPower R X q) := by
  have h := ((FiniteLocallyFreeSheaf.exteriorPower X q).obj
    (FiniteLocallyFreeSheaf.relativeDifferentials R X)).property
  rwa [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
    FiniteLocallyFreeSheaf.relativeDifferentials_obj] at h

/-- Canonical isomorphism `(E ⊗ M).dual ≅ E.dual ⊗ M.dual` for `𝒪_X`-modules when `M` is locally
free of finite type. -/
def dualTensorIso {X : Scheme.{u}} (E M : X.Modules) [M.IsLocallyFree] [M.IsFiniteType] :
    (E ⊗ M).dual ≅ E.dual ⊗ M.dual :=
  let natL : tensorLeft M ⋙ tensorLeft E ≅ tensorLeft (E ⊗ M) :=
    NatIso.ofComponents (fun A ↦ (α_ E M A).symm) fun f ↦ by
      dsimp only [Functor.comp_obj, Functor.comp_map, tensorLeft, Iso.symm_hom]
      exact associator_inv_naturality_right E M f
  let adjComp : tensorLeft (E ⊗ M) ⊣ ihom E ⋙ ihom M :=
    ((ihom.adjunction M).comp (ihom.adjunction E)).ofNatIsoLeft natL
  let iso1 : (ihom (E ⊗ M)).obj (𝟙_ X.Modules) ≅ (ihom M).obj ((ihom E).obj (𝟙_ X.Modules)) :=
    ((ihom.adjunction (E ⊗ M)).rightAdjointUniq adjComp).app (𝟙_ X.Modules)
  let _ : IsIso (TauCeti.dualTensorIhom (C := X.Modules) M) :=
    SheafOfModules.isIso_dualTensorIhom_of_isLocallyFree (R := X.sheaf) M
  let iso2 : M.dual ⊗ E.dual ≅ (ihom M).obj E.dual :=
    (asIso (TauCeti.dualTensorIhom (C := X.Modules) M)).app E.dual
  iso1 ≪≫ iso2.symm ≪≫ β_ M.dual E.dual

private def cohomologyLinearEquivOfIso {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {M N : X.Modules} (e : M ≅ N) (r : ℕ) :
    Cohomology M r ≃ₗ[k] Cohomology N r :=
  cohomologyBaseLinearEquivOfIso k e r

/-- **One-Step Frobenius Inequality for Twisted Hodge Numbers**: for a smooth projective `k`-scheme
`X` of relative dimension `n < p` admitting a smooth separated `W₂`-lift `Xtilde`, and any
invertible sheaf `L` on `X`,
`∑_{q ≤ m} h^{m - q}(X, ⋀^q Ω_{X/k} ⊗ L) ≤ ∑_{q ≤ m} h^{m - q}(X, ⋀^q Ω_{X/k} ⊗ L^{⊗ p})`. -/
theorem sum_finrank_omega_tensor_le_zpow
    (p : ℕ) [hp : Fact p.Prime] {k W₂ : Type u}
    [Field k] [CharP k p] [CommRing W₂] [Algebra W₂ k]
    (hW : PrimeFieldModP2Lift p k W₂)
    {Xtilde X : Scheme.{u}} [Xtilde.Over (Spec (.of W₂))] [X.Over (Spec (.of k))]
    {g : X ⟶ Xtilde}
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))] [IsSeparated (Xtilde ↘ Spec (.of W₂))]
    [X.IsProjectiveOver k] (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    (hn : n < p) (L : InvertibleSheaf X) (m : ℕ) :
    ∑ q ∈ Finset.range (m + 1),
        Module.finrank k (Cohomology (omegaExtPower k X q ⊗ L.obj) (m - q)) ≤
      ∑ q ∈ Finset.range (m + 1),
        Module.finrank k (Cohomology (omegaExtPower k X q ⊗ (L.zpow (p : ℤ)).obj) (m - q)) := by
  have _ : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  obtain ⟨C⟩ := exists_liftedFrobCover p k W₂ Xtilde X g n L hW H
  let D := C.toSimplicialFrobCover hW H
  have hLflf := isFiniteLocallyFree_invertibleObj L
  have hLqc : L.obj.IsQuasicoherent := isQuasicoherent_of_flf hLflf
  have hLfp : L.obj.IsFinitePresentation := isFinitePresentation_of_flf hLflf
  have hLpflf := isFiniteLocallyFree_invertibleObj (L.zpow (p : ℤ))
  have hLpfp : (L.zpow (p : ℤ)).obj.IsFinitePresentation := isFinitePresentation_of_flf hLpflf
  have hEq0 : ∀ q r, Nonempty ((D.zeroDiffComplex.rowComplex q).cohom r ≃ₗ[k]
      Cohomology (omegaExtPower k X q ⊗ L.obj) r) := fun q r ↦ by
    have _ : (omegaExtPower k X q).IsQuasicoherent :=
      isQuasicoherent_of_flf (isFiniteLocallyFree_omegaExtPower (R := k) q)
    have _ : (modTensorPow L (omegaExtPower k X q) 1).IsQuasicoherent := by
      change (L.obj ⊗ omegaExtPower k X q).IsQuasicoherent
      exact inferInstance
    obtain ⟨e1⟩ := zeroDiffRow_cohom_equiv hW H C q r
    obtain ⟨e2⟩ := orderedCech_cohom_equiv_cohomology k C.openCover
      (C.isAffineOpen_finsetInf_openCover H) C.iSup_openCover r
      (modTensorPow L (omegaExtPower k X q) 1)
    let iso1 : modTensorPow L (omegaExtPower k X q) 1 ≅ omegaExtPower k X q ⊗ L.obj :=
      β_ L.obj (omegaExtPower k X q)
    exact ⟨(e1.trans e2).trans (cohomologyLinearEquivOfIso iso1 r)⟩
  have hEq1 : ∀ q r, Nonempty ((D.deRhamComplex.rowComplex q).cohom r ≃ₗ[k]
      Cohomology (omegaExtPower k X q ⊗ (L.zpow (p : ℤ)).obj) r) := fun q r ↦ by
    have _ : (omegaExtPower k X q).IsQuasicoherent :=
      isQuasicoherent_of_flf (isFiniteLocallyFree_omegaExtPower (R := k) q)
    have hqc : ∀ t, (modTensorPow L (omegaExtPower k X q) t).IsQuasicoherent := fun t ↦ by
      induction t with
      | zero => change (omegaExtPower k X q).IsQuasicoherent; exact inferInstance
      | succ t ih => change (L.obj ⊗ modTensorPow L (omegaExtPower k X q) t).IsQuasicoherent
                     exact inferInstance
    have _ : (modTensorPow L (omegaExtPower k X q) p).IsQuasicoherent := hqc p
    obtain ⟨e1⟩ := deRhamRow_cohom_equiv hW H C q r
    obtain ⟨e2⟩ := orderedCech_cohom_equiv_cohomology k C.openCover
      (C.isAffineOpen_finsetInf_openCover H) C.iSup_openCover r
      (modTensorPow L (omegaExtPower k X q) p)
    exact ⟨(e1.trans e2).trans
      (cohomologyLinearEquivOfIso (modTensorPowIsoZpow L (omegaExtPower k X q) p) r)⟩
  have hfin0 : ∀ q r, FiniteDimensional k ((D.zeroDiffComplex.rowComplex q).cohom r) := by
    intro q r
    obtain ⟨e⟩ := hEq0 q r
    have hEflf := isFiniteLocallyFree_omegaExtPower (R := k) (X := X) q
    have _ : (omegaExtPower k X q).IsQuasicoherent := isQuasicoherent_of_flf hEflf
    have _ : (omegaExtPower k X q).IsFiniteType := isFiniteType_of_flf hEflf
    have _ : (omegaExtPower k X q).IsCoherent :=
      (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
        ⟨inferInstance, inferInstance⟩
    have _ : (omegaExtPower k X q ⊗ L.obj).IsCoherent :=
      Scheme.Modules.isCoherent_tensorObj_of_left (omegaExtPower k X q) L.obj
    have _ : FiniteDimensional k (Cohomology (omegaExtPower k X q ⊗ L.obj) r) :=
      serre_finiteness_of_isProjective k _ r
    exact e.symm.finiteDimensional
  have hfin1 : ∀ q r, FiniteDimensional k ((D.deRhamComplex.rowComplex q).cohom r) := by
    intro q r
    obtain ⟨e⟩ := hEq1 q r
    have hEflf := isFiniteLocallyFree_omegaExtPower (R := k) (X := X) q
    have _ : (omegaExtPower k X q).IsQuasicoherent := isQuasicoherent_of_flf hEflf
    have _ : (omegaExtPower k X q).IsFiniteType := isFiniteType_of_flf hEflf
    have _ : (omegaExtPower k X q).IsCoherent :=
      (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
        ⟨inferInstance, inferInstance⟩
    have _ : (omegaExtPower k X q ⊗ (L.zpow (p : ℤ)).obj).IsCoherent :=
      Scheme.Modules.isCoherent_tensorObj_of_left (omegaExtPower k X q) (L.zpow (p : ℤ)).obj
    have _ : FiniteDimensional k (Cohomology (omegaExtPower k X q ⊗ (L.zpow (p : ℤ)).obj) r) :=
      serre_finiteness_of_isProjective k _ r
    exact e.symm.finiteDimensional
  have hbound := D.sum_finrank_row_le hn hfin0 hfin1 m
  have hlhs : ∑ q ∈ Finset.range (m + 1),
        Module.finrank k ((D.zeroDiffComplex.rowComplex q).cohom (m - q)) =
      ∑ q ∈ Finset.range (m + 1),
        Module.finrank k (Cohomology (omegaExtPower k X q ⊗ L.obj) (m - q)) :=
    Finset.sum_congr rfl fun q _ ↦ (Classical.choice (hEq0 q (m - q))).finrank_eq
  have hrhs : ∑ q ∈ Finset.range (m + 1),
        Module.finrank k ((D.deRhamComplex.rowComplex q).cohom (m - q)) =
      ∑ q ∈ Finset.range (m + 1),
        Module.finrank k (Cohomology (omegaExtPower k X q ⊗ (L.zpow (p : ℤ)).obj) (m - q)) :=
    Finset.sum_congr rfl fun q _ ↦ (Classical.choice (hEq1 q (m - q))).finrank_eq
  rw [← hlhs, ← hrhs]
  exact hbound

private lemma sum_finrank_omega_tensor_le_pow
    (p : ℕ) [hp : Fact p.Prime] {k W₂ : Type u}
    [Field k] [CharP k p] [CommRing W₂] [Algebra W₂ k]
    (hW : PrimeFieldModP2Lift p k W₂)
    {Xtilde X : Scheme.{u}} [Xtilde.Over (Spec (.of W₂))] [X.Over (Spec (.of k))]
    {g : X ⟶ Xtilde}
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))] [IsSeparated (Xtilde ↘ Spec (.of W₂))]
    [X.IsProjectiveOver k] (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    (hn : n < p) (L : InvertibleSheaf X) (m : ℕ) :
    ∀ r : ℕ,
      ∑ q ∈ Finset.range (m + 1),
          Module.finrank k (Cohomology (omegaExtPower k X q ⊗ L.obj) (m - q)) ≤
        ∑ q ∈ Finset.range (m + 1),
          Module.finrank k
            (Cohomology (omegaExtPower k X q ⊗ (L.zpow ((p ^ r : ℕ) : ℤ)).obj) (m - q))
  | 0 => by
    have hmk : LineBundleClass.mk L = LineBundleClass.mk (L.zpow ((p ^ 0 : ℕ) : ℤ)) := by
      rw [InvertibleSheaf.mk_zpow, pow_zero, Nat.cast_one, zpow_one]
    obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    refine le_of_eq (Finset.sum_congr rfl fun q _ ↦ ?_)
    exact (cohomologyLinearEquivOfIso (whiskerLeftIso (omegaExtPower k X q) eL) (m - q)).finrank_eq
  | r + 1 => by
    have ih := sum_finrank_omega_tensor_le_pow p hW H n hn L m r
    have hstep := sum_finrank_omega_tensor_le_zpow p hW H n hn
      (L.zpow ((p ^ r : ℕ) : ℤ)) m
    have hmk : LineBundleClass.mk ((L.zpow ((p ^ r : ℕ) : ℤ)).zpow (p : ℤ)) =
        LineBundleClass.mk (L.zpow ((p ^ (r + 1) : ℕ) : ℤ)) := by
      rw [InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, ← zpow_mul]
      exact congrArg (LineBundleClass.mk L ^ ·) (by exact_mod_cast (pow_succ p r).symm)
    obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    have heq : ∑ q ∈ Finset.range (m + 1),
          Module.finrank k (Cohomology
            (omegaExtPower k X q ⊗ ((L.zpow ((p ^ r : ℕ) : ℤ)).zpow (p : ℤ)).obj) (m - q)) =
        ∑ q ∈ Finset.range (m + 1),
          Module.finrank k
            (Cohomology (omegaExtPower k X q ⊗ (L.zpow ((p ^ (r + 1) : ℕ) : ℤ)).obj) (m - q)) :=
      Finset.sum_congr rfl fun q _ ↦
        (cohomologyLinearEquivOfIso (whiskerLeftIso (omegaExtPower k X q) eL) (m - q)).finrank_eq
    exact ih.trans (hstep.trans (le_of_eq heq))

private lemma exists_vanish_omega_neg_zpow {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    (A : InvertibleSheaf X) (hA : A.IsAmple) (q : ℕ) :
    ∃ N₀ : ℤ, ∀ N : ℤ, N₀ ≤ N → ∀ s : ℕ, s < n →
      Module.finrank k (Cohomology (omegaExtPower k X q ⊗ (A.zpow (-N)).obj) s) = 0 := by
  have _ : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let E : X.Modules := omegaExtPower k X q
  have hEflf : Scheme.Modules.isFiniteLocallyFree X E :=
    isFiniteLocallyFree_omegaExtPower (R := k) (X := X) q
  have _ : E.IsLocallyFree := isLocallyFree_of_flf hEflf
  have _ : E.IsFiniteType := isFiniteType_of_flf hEflf
  have _ : E.IsQuasicoherent := isQuasicoherent_of_flf hEflf
  let Ed : X.Modules := E.dual
  have hEd_flf : Scheme.Modules.isFiniteLocallyFree X Ed :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit (R := X.sheaf) E
  have _ : Ed.IsQuasicoherent := isQuasicoherent_of_flf hEd_flf
  have _ : Ed.IsFiniteType := isFiniteType_of_flf hEd_flf
  have _ : Ed.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType Ed).mpr
      ⟨inferInstance, inferInstance⟩
  have _ : (canonicalSheaf k X).obj.IsFinitePresentation :=
    isFinitePresentation_of_flf (isFiniteLocallyFree_invertibleObj (canonicalSheaf k X))
  have _ : (Ed ⊗ (canonicalSheaf k X).obj).IsCoherent :=
    Scheme.Modules.isCoherent_tensorObj_of_left Ed (canonicalSheaf k X).obj
  obtain ⟨N₀, hN₀⟩ := serre_vanishing_of_isAmple (R := k) A hA (Ed ⊗ (canonicalSheaf k X).obj)
  refine ⟨N₀, fun N hN s hs ↦ ?_⟩
  let M : InvertibleSheaf X := A.zpow (-N)
  have hMflf := isFiniteLocallyFree_invertibleObj M
  have _ : M.obj.IsLocallyFree := isLocallyFree_of_flf hMflf
  have _ : M.obj.IsFiniteType := isFiniteType_of_flf hMflf
  have hEMflf : Scheme.Modules.isFiniteLocallyFree X (E ⊗ M.obj) :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_tensor hEflf hMflf
  have _ : (E ⊗ M.obj).IsLocallyFree := isLocallyFree_of_flf hEMflf
  have _ : (E ⊗ M.obj).IsFiniteType := isFiniteType_of_flf hEMflf
  have _ : (E ⊗ M.obj).IsQuasicoherent := isQuasicoherent_of_flf hEMflf
  obtain ⟨eSerre⟩ := nonempty_serre_duality_locallyFree k n (E ⊗ M.obj) s (le_of_lt hs)
  have hmk : LineBundleClass.mk M.dual = LineBundleClass.mk (A.zpow N) := by
    rw [← LineBundleClass.inv_mk, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow, ← zpow_neg,
      neg_neg]
  obtain ⟨eMdual⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let Ed' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := Ed
  let Md' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := M.obj.dual
  let K' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) :=
    (canonicalSheaf k X).obj
  have eMdualObj : Md' ≅ (A.zpow N).obj :=
    eqToIso (InvertibleSheaf.dual_obj M).symm ≪≫ eMdual
  let eDual : (E ⊗ M.obj).dual ⊗ (canonicalSheaf k X).obj ≅
      (Ed ⊗ (canonicalSheaf k X).obj) ⊗ (A.zpow N).obj :=
    whiskerRightIso (dualTensorIso E M.obj) K' ≪≫
      α_ Ed' Md' K' ≪≫
      whiskerLeftIso Ed' (β_ Md' K') ≪≫
      (α_ Ed' K' Md').symm ≪≫
      whiskerLeftIso (Ed' ⊗ K') eMdualObj
  have _ : Subsingleton (Cohomology ((Ed ⊗ (canonicalSheaf k X).obj) ⊗ (A.zpow N).obj) (n - s)) :=
    hN₀ N hN (n - s) (Nat.sub_pos_of_lt hs)
  have eCoh := cohomologyLinearEquivOfIso (k := k) eDual (n - s)
  have _ : Subsingleton (Cohomology ((E ⊗ M.obj).dual ⊗ (canonicalSheaf k X).obj) (n - s)) :=
    eCoh.toEquiv.subsingleton
  have _ : Subsingleton
      (Module.Dual k (Cohomology ((E ⊗ M.obj).dual ⊗ (canonicalSheaf k X).obj) (n - s))) :=
    inferInstance
  have _ : Subsingleton (Cohomology (E ⊗ M.obj) s) := eSerre.toEquiv.subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- **Akizuki–Nakano / Dual Ample Vanishing in Characteristic `p`**: for a smooth projective
`k`-scheme `X` of relative dimension `n < p` admitting a smooth separated `W₂`-lift `Xtilde`,
an ample invertible sheaf `A` on `X`, and `m < n`, `H^m(X, A^∨) = 0`. -/
theorem subsingleton_cohomology_dual_ample_char_p
    (p : ℕ) [hp : Fact p.Prime] {k W₂ : Type u}
    [Field k] [CharP k p] [CommRing W₂] [Algebra W₂ k]
    (hW : PrimeFieldModP2Lift p k W₂)
    {Xtilde X : Scheme.{u}} [Xtilde.Over (Spec (.of W₂))] [X.Over (Spec (.of k))]
    {g : X ⟶ Xtilde}
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))] [IsSeparated (Xtilde ↘ Spec (.of W₂))]
    [X.IsProjectiveOver k] (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    (hn : n < p) (A : InvertibleSheaf X) (hA : A.IsAmple) (m : ℕ) (hm : m < n) :
    Subsingleton (Cohomology A.dual.obj m) := by
  have _ : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  choose N₀ hN₀ using fun q ↦ exists_vanish_omega_neg_zpow (k := k) n A hA q
  let r : ℕ := (Finset.range (m + 1)).sup fun q ↦ (N₀ q).toNat
  have hpr : ∀ q ∈ Finset.range (m + 1), N₀ q ≤ ((p ^ r : ℕ) : ℤ) := by
    intro q hq
    have hle1 : (N₀ q).toNat ≤ r := Finset.le_sup (f := fun q ↦ (N₀ q).toNat) hq
    have hle2 : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
    have hle3 : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.out.two_le r
    have hnat : (N₀ q).toNat ≤ p ^ r := hle1.trans (hle2.trans hle3)
    omega
  have hsum := sum_finrank_omega_tensor_le_pow p hW H n hn A.dual m r
  have hrhs_zero : ∑ q ∈ Finset.range (m + 1),
        Module.finrank k (Cohomology
          (omegaExtPower k X q ⊗ (A.dual.zpow ((p ^ r : ℕ) : ℤ)).obj) (m - q)) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hmk : LineBundleClass.mk (A.dual.zpow ((p ^ r : ℕ) : ℤ)) =
        LineBundleClass.mk (A.zpow (-((p ^ r : ℕ) : ℤ))) := by
      rw [InvertibleSheaf.mk_zpow, ← LineBundleClass.inv_mk, InvertibleSheaf.mk_zpow,
        inv_zpow, zpow_neg]
    obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    rw [(cohomologyLinearEquivOfIso (k := k)
      (whiskerLeftIso (omegaExtPower k X q) eL) (m - q)).finrank_eq]
    exact hN₀ q ((p ^ r : ℕ) : ℤ) (hpr q hq) (m - q) (lt_of_le_of_lt (Nat.sub_le m q) hm)
  rw [hrhs_zero, Nat.le_zero] at hsum
  have h0fin : Module.finrank k (Cohomology (omegaExtPower k X 0 ⊗ A.dual.obj) m) = 0 := by
    have hmem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
    have h0 := (Finset.sum_eq_zero_iff.mp hsum) 0 hmem
    simpa only [Nat.sub_zero] using h0
  let eZero : omegaExtPower k X 0 ⊗ A.dual.obj ≅ A.dual.obj :=
    whiskerRightIso ((SheafOfModules.exteriorPowerZeroIso X.sheaf).app
      (X.relativeDifferentials k)) A.dual.obj ≪≫ λ_ A.dual.obj
  have hfin : Module.finrank k (Cohomology A.dual.obj m) = 0 := by
    rw [← (cohomologyLinearEquivOfIso (k := k) eZero m).finrank_eq]
    exact h0fin
  have hAdflf := isFiniteLocallyFree_invertibleObj A.dual
  have _ : A.dual.obj.IsQuasicoherent := isQuasicoherent_of_flf hAdflf
  have _ : A.dual.obj.IsFiniteType := isFiniteType_of_flf hAdflf
  have _ : A.dual.obj.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
      ⟨inferInstance, inferInstance⟩
  have _ : FiniteDimensional k (Cohomology A.dual.obj m) :=
    serre_finiteness_of_isProjective k A.dual.obj m
  exact Module.finrank_zero_iff.mp hfin

/-- **Kodaira Vanishing Theorem in Characteristic `p` (under standard Lean axioms)**: for a smooth
projective
`k`-scheme `X` of relative dimension `n < p` admitting a smooth separated `W₂`-lift `Xtilde`
(where `W₂ → k` is a `PrimeFieldModP2Lift`), an ample invertible sheaf `A` on `X`, and `q > 0`,
`H^q(X, ω_{X/k} ⊗ A) = 0`. -/
theorem kodaira_vanishing_char_p
    (p : ℕ) [hp : Fact p.Prime] {k W₂ : Type u}
    [Field k] [CharP k p] [CommRing W₂] [Algebra W₂ k]
    (hW : PrimeFieldModP2Lift p k W₂)
    {Xtilde X : Scheme.{u}} [Xtilde.Over (Spec (.of W₂))] [X.Over (Spec (.of k))]
    {g : X ⟶ Xtilde}
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))] [IsSeparated (Xtilde ↘ Spec (.of W₂))]
    [X.IsProjectiveOver k] (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    (hn : n < p) (A : InvertibleSheaf X) (hA : A.IsAmple) (q : ℕ) (hq : 0 < q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
    Subsingleton (Cohomology ((canonicalSheaf k X).obj ⊗ A.obj) q) := by
  let _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have hKflf := isFiniteLocallyFree_invertibleObj (canonicalSheaf k X)
  have hAflf := isFiniteLocallyFree_invertibleObj A
  have _ : (canonicalSheaf k X).obj.IsQuasicoherent := isQuasicoherent_of_flf hKflf
  have _ : A.obj.IsQuasicoherent := isQuasicoherent_of_flf hAflf
  have _ : ((canonicalSheaf k X).obj ⊗ A.obj).IsQuasicoherent := inferInstance
  have _ : (canonicalSheaf k X).obj.IsFiniteType := isFiniteType_of_flf hKflf
  have _ : (canonicalSheaf k X).obj.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
      ⟨inferInstance, inferInstance⟩
  have _ : A.obj.IsFinitePresentation := isFinitePresentation_of_flf hAflf
  have _ : ((canonicalSheaf k X).obj ⊗ A.obj).IsCoherent :=
    Scheme.Modules.isCoherent_tensorObj_of_left (canonicalSheaf k X).obj A.obj
  by_cases hqn : q ≤ n
  · have hsubDual : Subsingleton (Cohomology A.dual.obj (n - q)) :=
      subsingleton_cohomology_dual_ample_char_p p hW H n hn A hA (n - q)
        (Nat.sub_lt_self hq hqn)
    have hfinDual : Module.finrank k (Cohomology A.dual.obj (n - q)) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hserre := finrank_cohomology_serre_duality k n A.dual (n - q) (Nat.sub_le n q)
    rw [Nat.sub_sub_self hqn, hfinDual] at hserre
    have hmk : LineBundleClass.mk A.dual.dual = LineBundleClass.mk A := by
      rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv]
    obtain ⟨eDD⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    let eIso : A.dual.dual.obj ⊗ (canonicalSheaf k X).obj ≅
        (canonicalSheaf k X).obj ⊗ A.obj :=
      whiskerRightIso eDD (canonicalSheaf k X).obj ≪≫ β_ A.obj (canonicalSheaf k X).obj
    have hfin : Module.finrank k (Cohomology ((canonicalSheaf k X).obj ⊗ A.obj) q) = 0 := by
      rw [← (cohomologyLinearEquivOfIso (k := k) eIso q).finrank_eq]
      exact hserre.symm
    have _ : FiniteDimensional k (Cohomology ((canonicalSheaf k X).obj ⊗ A.obj) q) :=
      serre_finiteness_of_isProjective k _ q
    exact Module.finrank_zero_iff.mp hfin
  · exact subsingleton_cohomology_of_gt k n ((canonicalSheaf k X).obj ⊗ A.obj) q (not_le.mp hqn)

/-- **Kodaira Vanishing Theorem in Characteristic `p` (`InvertibleSheaf.tensorProduct` form)**. -/
theorem kodaira_vanishing_char_p_tensorProduct
    (p : ℕ) [hp : Fact p.Prime] {k W₂ : Type u}
    [Field k] [CharP k p] [CommRing W₂] [Algebra W₂ k]
    (hW : PrimeFieldModP2Lift p k W₂)
    {Xtilde X : Scheme.{u}} [Xtilde.Over (Spec (.of W₂))] [X.Over (Spec (.of k))]
    {g : X ⟶ Xtilde}
    (H : IsPullback g (X ↘ Spec (.of k)) (Xtilde ↘ Spec (.of W₂))
      (Spec.map (CommRingCat.ofHom (algebraMap W₂ k))))
    [Smooth (Xtilde ↘ Spec (.of W₂))] [IsSeparated (Xtilde ↘ Spec (.of W₂))]
    [X.IsProjectiveOver k] (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    (hn : n < p) (A : InvertibleSheaf X) (hA : A.IsAmple) (q : ℕ) (hq : 0 < q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
    Subsingleton (Cohomology ((canonicalSheaf k X).tensorProduct A).obj q) := by
  let _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
  have hsub := kodaira_vanishing_char_p p hW H n hn A hA q hq
  exact (cohomologyLinearEquivOfIso (k := k)
    (InvertibleSheaf.tensorProductObjIso (canonicalSheaf k X) A) q).toEquiv.subsingleton

end KodairaCharP

end

end AlgebraicGeometry
