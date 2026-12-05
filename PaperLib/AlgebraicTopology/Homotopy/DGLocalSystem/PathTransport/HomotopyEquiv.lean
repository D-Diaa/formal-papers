/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.DG.Bimodule.InternalHom.Functor
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Module
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso

/-!
# Right DG Module Homotopies and Homotopy Equivalences

Module-linear degree-`(-1)` homotopies and homotopy equivalences in `DGRightModuleCat hA`. Because
the homotopies are right `A`-linear, they survive balanced tensor products `(-) ⊗_A Q`, Hom
complexes `Hom_A(-, Q)` and `Hom_A(Q, -)`, and internal Homs `Q'.internalHomObj (-)` without any
flatness or projectivity assumptions.

## Main declarations

- `PaperLib.DGRightModule.Homotopy`, `PaperLib.DGRightModule.Homotopy.refl`,
  `PaperLib.DGRightModule.Homotopy.symm`, `PaperLib.DGRightModule.Homotopy.trans`,
  `PaperLib.DGRightModule.Homotopy.compLeft`, `PaperLib.DGRightModule.Homotopy.compRight`,
  `PaperLib.DGRightModule.Homotopy.cohomologyMap_eq`.
- `PaperLib.DGRightModule.HomotopyEquiv`, `PaperLib.DGRightModule.HomotopyEquiv.ofIso`,
  `PaperLib.DGRightModule.HomotopyEquiv.refl`, `PaperLib.DGRightModule.HomotopyEquiv.symm`,
  `PaperLib.DGRightModule.HomotopyEquiv.trans`, `PaperLib.DGRightModule.HomotopyEquiv.ofHomotopy`,
  `PaperLib.DGRightModule.HomotopyEquiv.isQuasiIso_hom`,
  `PaperLib.DGRightModule.HomotopyEquiv.isQuasiIso_inv`,
  `PaperLib.DGRightModule.HomotopyEquiv.cohomologyLinearEquiv`.
- `PaperLib.DGRightModule.HomotopyEquiv.tensorBimodule`,
  `PaperLib.DGRightModule.HomotopyEquiv.isQuasiIso_tensorBimoduleMap_hom`,
  `PaperLib.DGRightModule.HomotopyEquiv.isQuasiIso_tensorBimoduleMap_inv`.
- `PaperLib.DGRightModule.HomotopyEquiv.homComplexPrecompHomotopyEquiv`,
  `PaperLib.DGRightModule.HomotopyEquiv.homComplexPrecompHomologyIso`,
  `PaperLib.DGRightModule.HomotopyEquiv.homComplexPostcompHomotopyEquiv`,
  `PaperLib.DGRightModule.HomotopyEquiv.homComplexPostcompHomologyIso`.
- `PaperLib.DGRightModule.HomotopyEquiv.internalHom`,
  `PaperLib.DGRightModule.HomotopyEquiv.isQuasiIso_internalHom_map_hom`,
  `PaperLib.DGRightModule.HomotopyEquiv.isQuasiIso_internalHom_map_inv`.

## References

- Joseph Bernstein and Valery Lunts, *Equivariant Sheaves and Functors*, Springer, 1994,
  `doi:10.1007/bfb0073549`.
- Bernhard Keller, *Deriving DG categories*, Annales Scientifiques de l'École Normale Supérieure,
  1994, `doi:10.24033/asens.1689`.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  `doi:10.1017/cbo9781139644136`.
- Yves Félix, Stephen Halperin, and Jean-Claude Thomas, *Rational Homotopy Theory*, Springer, 2001,
  `doi:10.1007/978-1-4613-0105-9`.
-/

public noncomputable section

open CategoryTheory MulOpposite TauCeti

namespace PaperLib.DGRightModule
section HomotopyEquivSection
universe uR uA uC uM uN uK
variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
  {hA : IsDGAlgebra 𝒜 dA}

/-- Right `A`-linear degree-`(-1)` homotopy from `f` to `g` in `DGRightModuleCat hA`. -/
structure Homotopy {M N : DGRightModuleCat.{uR, uA, uM} hA} (f g : M ⟶ N) where
  /-- Underlying degree-`(-1)` right `A`-linear cochain. -/
  cochain : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := N.grading) (-1)
  /-- Graded commutator of `cochain` with the module differentials equals `f - g`. -/
  comm : ∀ x : M, N.differential (cochain.1 x) + cochain.1 (M.differential x) = f x - g x

namespace Homotopy
variable {M N P : DGRightModuleCat.{uR, uA, uM} hA}

/-- Two right `A`-linear homotopies between `f` and `g` are equal if their underlying
degree-`(-1)` cochains coincide. -/
@[ext (iff := false)]
theorem ext {f g : M ⟶ N} {x y : Homotopy f g} (h : x.cochain = y.cochain) :
    x = y := by
  cases x; cases y; congr

/-- Two right `A`-linear homotopies between `f` and `g` are equal if and only if their underlying
degree-`(-1)` cochains coincide. -/
theorem ext_iff {f g : M ⟶ N} {x y : Homotopy f g} :
    x = y ↔ x.cochain = y.cochain :=
  ⟨fun h ↦ h ▸ rfl, ext⟩

/-- Reflexive right `A`-linear homotopy from `f` to `f`. -/
def refl (f : M ⟶ N) : Homotopy f f := ⟨0, fun _ ↦ by simp⟩

/-- The underlying cochain of `refl f` is `0`. -/
@[simp, grind =] theorem refl_cochain (f : M ⟶ N) : (refl f).cochain = 0 := by rfl

/-- Symmetric right `A`-linear homotopy from `g` to `f`. -/
@[symm] def symm {f g : M ⟶ N} (H : Homotopy f g) : Homotopy g f :=
  ⟨-H.cochain, fun x ↦ by
    simp only [Submodule.coe_neg, LinearMap.neg_apply, map_neg]; rw [← neg_add, H.comm x, neg_sub]⟩

/-- The underlying cochain of `H.symm` is `-H.cochain`. -/
@[simp, grind =] theorem symm_cochain {f g : M ⟶ N} (H : Homotopy f g) :
    H.symm.cochain = -H.cochain := by rfl

/-- Transitive composition of right `A`-linear homotopies. -/
@[trans] def trans {f g k : M ⟶ N} (H₁ : Homotopy f g)
    (H₂ : Homotopy g k) : Homotopy f k :=
  ⟨H₁.cochain + H₂.cochain, fun x ↦ by
    simp only [Submodule.coe_add, LinearMap.add_apply, map_add]
    rw [add_add_add_comm, H₁.comm x, H₂.comm x]; abel⟩

/-- The underlying cochain of `H₁.trans H₂` is `H₁.cochain + H₂.cochain`. -/
@[simp, grind =] theorem trans_cochain {f g k : M ⟶ N} (H₁ : Homotopy f g)
    (H₂ : Homotopy g k) : (H₁.trans H₂).cochain = H₁.cochain + H₂.cochain := by rfl

/-- Precomposing `H` with `u : P ⟶ M` yields a homotopy from `u ≫ f` to `u ≫ g`. -/
def compLeft (u : P ⟶ M) {f g : M ⟶ N} (H : Homotopy f g) :
    Homotopy (u ≫ f) (u ≫ g) :=
  ⟨dgRightModuleCochains.comp H.cochain
      (dgRightModuleHomEquivZeroCocycles P.isDGRightModule M.isDGRightModule u).1 (add_zero (-1)),
    fun x ↦ by
      simp only [dgRightModuleCochains.comp_apply, dgRightModuleHomEquivZeroCocycles_apply,
        DGRightModuleCat.comp_apply, ← DGRightModuleCat.map_d u]; exact H.comm (u x)⟩

/-- Pointwise evaluation of the cochain of `H.compLeft u`. -/
@[simp, grind =] theorem compLeft_cochain_apply (u : P ⟶ M) {f g : M ⟶ N}
    (H : Homotopy f g) (x : P) :
    ((H.compLeft u).cochain.1 : P →ₗ[Aᵐᵒᵖ] N) x = H.cochain.1 (u x) := by
  change (dgRightModuleCochains.comp H.cochain _ _).1 x = _
  rw [dgRightModuleCochains.comp_apply, dgRightModuleHomEquivZeroCocycles_apply]

/-- Postcomposing `H` with `v : N ⟶ P` yields a homotopy from `f ≫ v` to `g ≫ v`. -/
def compRight {f g : M ⟶ N} (H : Homotopy f g) (v : N ⟶ P) :
    Homotopy (f ≫ v) (g ≫ v) :=
  ⟨dgRightModuleCochains.comp
      (dgRightModuleHomEquivZeroCocycles N.isDGRightModule P.isDGRightModule v).1
      H.cochain (zero_add (-1)),
    fun x ↦ by
      simp only [dgRightModuleCochains.comp_apply, dgRightModuleHomEquivZeroCocycles_apply,
        DGRightModuleCat.comp_apply, DGRightModuleCat.map_d v, ← map_add, H.comm x, map_sub]⟩

/-- Pointwise evaluation of the cochain of `H.compRight v`. -/
@[simp, grind =] theorem compRight_cochain_apply {f g : M ⟶ N} (H : Homotopy f g)
    (v : N ⟶ P) (x : M) :
    ((H.compRight v).cochain.1 : M →ₗ[Aᵐᵒᵖ] P) x = v (H.cochain.1 x) := by
  change (dgRightModuleCochains.comp _ H.cochain _).1 x = _
  rw [dgRightModuleCochains.comp_apply, dgRightModuleHomEquivZeroCocycles_apply]

/-- Right `A`-linearly homotopic morphisms induce equal maps on cohomology. -/
theorem cohomologyMap_eq {f g : M ⟶ N} (H : Homotopy f g) :
    f.cohomologyMap = g.cohomologyMap :=
  DGRightModuleHom.cohomologyMap_eq_of_homotopy f g H.cochain fun x ↦ (H.comm x).symm

end Homotopy

/-- Right DG module homotopy equivalence between `M` and `N` in `DGRightModuleCat hA`. -/
structure HomotopyEquiv (M N : DGRightModuleCat.{uR, uA, uM} hA) where
  /-- Forward morphism of right DG modules. -/
  hom : M ⟶ N
  /-- Homotopy-inverse morphism of right DG modules. -/
  inv : N ⟶ M
  /-- Degree-`(-1)` right `A`-linear cochain homotopy between `inv ∘ hom` and `id_M`. -/
  homotopyHomInv : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M.grading) (-1)
  /-- Degree-`(-1)` right `A`-linear cochain homotopy between `hom ∘ inv` and `id_N`. -/
  homotopyInvHom : dgRightModuleCochains (R := R) (A := A) (ℳ := N.grading) (ℳN := N.grading) (-1)
  /-- Graded commutator of `homotopyHomInv` with `M.differential` equals `inv ∘ hom - id_M`. -/
  comm_hom_inv : ∀ x : M,
    M.differential (homotopyHomInv.1 x) + homotopyHomInv.1 (M.differential x) = inv (hom x) - x
  /-- Graded commutator of `homotopyInvHom` with `N.differential` equals `hom ∘ inv - id_N`. -/
  comm_inv_hom : ∀ y : N,
    N.differential (homotopyInvHom.1 y) + homotopyInvHom.1 (N.differential y) = hom (inv y) - y

namespace HomotopyEquiv
variable {M N P : DGRightModuleCat.{uR, uA, uM} hA}

/-- An isomorphism in `DGRightModuleCat hA` induces a right DG module homotopy equivalence. -/
def ofIso (i : M ≅ N) : HomotopyEquiv M N :=
  ⟨i.hom, i.inv, 0, 0,
    fun x ↦ by rw [← DGRightModuleCat.comp_apply, i.hom_inv_id, DGRightModuleCat.id_apply]; simp,
    fun y ↦ by rw [← DGRightModuleCat.comp_apply, i.inv_hom_id, DGRightModuleCat.id_apply]; simp⟩

/-- The forward morphism of `ofIso i` is `i.hom`. -/
@[simp, grind =] theorem ofIso_hom (i : M ≅ N) : (ofIso i).hom = i.hom := by rfl

/-- The inverse morphism of `ofIso i` is `i.inv`. -/
@[simp, grind =] theorem ofIso_inv (i : M ≅ N) : (ofIso i).inv = i.inv := by rfl

/-- Identity right DG module homotopy equivalence on `M`. -/
def refl (M : DGRightModuleCat.{uR, uA, uM} hA) : HomotopyEquiv M M :=
  ofIso (Iso.refl M)

/-- The forward morphism of `refl M` is `𝟙 M`. -/
@[simp, grind =] theorem refl_hom (M : DGRightModuleCat.{uR, uA, uM} hA) :
    (refl M).hom = 𝟙 M := by rfl

/-- The inverse morphism of `refl M` is `𝟙 M`. -/
@[simp, grind =] theorem refl_inv (M : DGRightModuleCat.{uR, uA, uM} hA) :
    (refl M).inv = 𝟙 M := by rfl

/-- Symmetry of right DG module homotopy equivalences. -/
@[symm] def symm (e : HomotopyEquiv M N) : HomotopyEquiv N M :=
  ⟨e.inv, e.hom, e.homotopyInvHom, e.homotopyHomInv, e.comm_inv_hom, e.comm_hom_inv⟩

/-- The forward morphism of `e.symm` is `e.inv`. -/
@[simp, grind =] theorem symm_hom (e : HomotopyEquiv M N) :
    e.symm.hom = e.inv := by rfl

/-- The inverse morphism of `e.symm` is `e.hom`. -/
@[simp, grind =] theorem symm_inv (e : HomotopyEquiv M N) :
    e.symm.inv = e.hom := by rfl

/-- The `homotopyHomInv` cochain of `e.symm` is `e.homotopyInvHom`. -/
@[simp, grind =] theorem symm_homotopyHomInv (e : HomotopyEquiv M N) :
    e.symm.homotopyHomInv = e.homotopyInvHom := by rfl

/-- The `homotopyInvHom` cochain of `e.symm` is `e.homotopyHomInv`. -/
@[simp, grind =] theorem symm_homotopyInvHom (e : HomotopyEquiv M N) :
    e.symm.homotopyInvHom = e.homotopyHomInv := by rfl

/-- Taking `symm` twice recovers the original homotopy equivalence. -/
@[simp] theorem symm_symm (e : HomotopyEquiv M N) : e.symm.symm = e := by rfl

/-- Bundled right `A`-linear homotopy from `e.hom ≫ e.inv` to `𝟙 M`. -/
def toHomotopyHomInv (e : HomotopyEquiv M N) :
    Homotopy (e.hom ≫ e.inv) (𝟙 M) :=
  ⟨e.homotopyHomInv, fun x ↦ by
    rw [DGRightModuleCat.comp_apply, DGRightModuleCat.id_apply]; exact e.comm_hom_inv x⟩

/-- The underlying cochain of `e.toHomotopyHomInv` is `e.homotopyHomInv`. -/
@[simp, grind =] theorem toHomotopyHomInv_cochain (e : HomotopyEquiv M N) :
    e.toHomotopyHomInv.cochain = e.homotopyHomInv := by rfl

/-- Bundled right `A`-linear homotopy from `e.inv ≫ e.hom` to `𝟙 N`. -/
def toHomotopyInvHom (e : HomotopyEquiv M N) :
    Homotopy (e.inv ≫ e.hom) (𝟙 N) :=
  ⟨e.homotopyInvHom, fun y ↦ by
    rw [DGRightModuleCat.comp_apply, DGRightModuleCat.id_apply]; exact e.comm_inv_hom y⟩

/-- The underlying cochain of `e.toHomotopyInvHom` is `e.homotopyInvHom`. -/
@[simp, grind =] theorem toHomotopyInvHom_cochain (e : HomotopyEquiv M N) :
    e.toHomotopyInvHom.cochain = e.homotopyInvHom := by rfl

/-- Transitivity of right DG module homotopy equivalences. -/
@[trans] def trans (e₁ : HomotopyEquiv M N) (e₂ : HomotopyEquiv N P) :
    HomotopyEquiv M P :=
  ⟨e₁.hom ≫ e₂.hom, e₂.inv ≫ e₁.inv,
    ((e₂.toHomotopyHomInv.compLeft e₁.hom).compRight e₁.inv).cochain + e₁.homotopyHomInv,
    ((e₁.toHomotopyInvHom.compLeft e₂.inv).compRight e₂.hom).cochain + e₂.homotopyInvHom,
    fun x ↦ by
      have h := (((e₂.toHomotopyHomInv.compLeft e₁.hom).compRight e₁.inv).comm x)
      simp only [Submodule.coe_add, LinearMap.add_apply, map_add, DGRightModuleCat.comp_apply,
        DGRightModuleCat.id_apply] at h ⊢
      rw [add_add_add_comm, h, e₁.comm_hom_inv x]; abel,
    fun z ↦ by
      have h := (((e₁.toHomotopyInvHom.compLeft e₂.inv).compRight e₂.hom).comm z)
      simp only [Submodule.coe_add, LinearMap.add_apply, map_add, DGRightModuleCat.comp_apply,
        DGRightModuleCat.id_apply] at h ⊢
      rw [add_add_add_comm, h, e₂.comm_inv_hom z]; abel⟩

/-- The forward morphism of `e₁.trans e₂` is `e₁.hom ≫ e₂.hom`. -/
@[simp, grind =] theorem trans_hom (e₁ : HomotopyEquiv M N)
    (e₂ : HomotopyEquiv N P) : (e₁.trans e₂).hom = e₁.hom ≫ e₂.hom := by rfl

/-- The inverse morphism of `e₁.trans e₂` is `e₂.inv ≫ e₁.inv`. -/
@[simp, grind =] theorem trans_inv (e₁ : HomotopyEquiv M N)
    (e₂ : HomotopyEquiv N P) : (e₁.trans e₂).inv = e₂.inv ≫ e₁.inv := by rfl

/-- Replacing `e.hom` along `H : Homotopy e.hom f` yields a homotopy equivalence. -/
def ofHomotopy (e : HomotopyEquiv M N) {f : M ⟶ N}
    (H : Homotopy e.hom f) : HomotopyEquiv M N :=
  ⟨f, e.inv, ((H.symm.compRight e.inv).trans e.toHomotopyHomInv).cochain,
    ((H.symm.compLeft e.inv).trans e.toHomotopyInvHom).cochain,
    fun x ↦ by simpa only [DGRightModuleCat.comp_apply, DGRightModuleCat.id_apply] using
      ((H.symm.compRight e.inv).trans e.toHomotopyHomInv).comm x,
    fun y ↦ by simpa only [DGRightModuleCat.comp_apply, DGRightModuleCat.id_apply] using
      ((H.symm.compLeft e.inv).trans e.toHomotopyInvHom).comm y⟩

/-- The forward morphism of `e.ofHomotopy H` is `f`. -/
@[simp, grind =] theorem ofHomotopy_hom (e : HomotopyEquiv M N) {f : M ⟶ N}
    (H : Homotopy e.hom f) : (e.ofHomotopy H).hom = f := by rfl

/-- The inverse morphism of `e.ofHomotopy H` is `e.inv`. -/
@[simp, grind =] theorem ofHomotopy_inv (e : HomotopyEquiv M N) {f : M ⟶ N}
    (H : Homotopy e.hom f) : (e.ofHomotopy H).inv = e.inv := by rfl

/-- The forward morphism of a right DG module homotopy equivalence is a quasi-isomorphism. -/
theorem isQuasiIso_hom (e : HomotopyEquiv M N) : DGRightModuleCat.IsQuasiIso e.hom :=
  DGRightModuleHom.isQuasiIso_of_homotopyInverse e.hom (e.inv.toLinearMap.restrictScalars R)
    (e.homotopyHomInv.1.restrictScalars R) (e.homotopyInvHom.1.restrictScalars R)
    (fun y ↦ DGRightModuleCat.map_d e.inv y)
    (fun x ↦ by rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, DGRightModuleHom.coe_toLinearMap,
      eq_add_of_sub_eq (e.comm_hom_inv x).symm]; abel)
    (fun y ↦ by rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, DGRightModuleHom.coe_toLinearMap,
      eq_add_of_sub_eq (e.comm_inv_hom y).symm]; abel)

/-- The inverse morphism of a right DG module homotopy equivalence is a quasi-isomorphism. -/
theorem isQuasiIso_inv (e : HomotopyEquiv M N) : DGRightModuleCat.IsQuasiIso e.inv :=
  e.symm.isQuasiIso_hom

/-- Right `H(A)`-linear cohomology isomorphism induced by `e : HomotopyEquiv M N`. -/
def cohomologyLinearEquiv (e : HomotopyEquiv M N) :
    M.isDGRightModule.Cohomology ≃ₗ[(hA.Cohomology)ᵐᵒᵖ] N.isDGRightModule.Cohomology :=
  e.isQuasiIso_hom.cohomologyLinearEquiv

/-- Unfolding equation for `cohomologyLinearEquiv`. -/
theorem cohomologyLinearEquiv_def (e : HomotopyEquiv M N) :
    e.cohomologyLinearEquiv = e.isQuasiIso_hom.cohomologyLinearEquiv := by rfl

/-- Evaluating `e.cohomologyLinearEquiv` applies `e.hom.cohomologyMap`. -/
@[simp, grind =] theorem cohomologyLinearEquiv_apply (e : HomotopyEquiv M N)
    (x : M.isDGRightModule.Cohomology) : e.cohomologyLinearEquiv x = e.hom.cohomologyMap x := by
  rw [cohomologyLinearEquiv_def, DGRightModuleHom.IsQuasiIso.cohomologyLinearEquiv_apply]

/-- Evaluating `e.cohomologyLinearEquiv.symm` applies `e.inv.cohomologyMap`. -/
@[simp, grind =] theorem cohomologyLinearEquiv_symm_apply (e : HomotopyEquiv M N)
    (y : N.isDGRightModule.Cohomology) :
    e.cohomologyLinearEquiv.symm y = e.inv.cohomologyMap y := by
  apply e.cohomologyLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply, cohomologyLinearEquiv_apply, ← LinearMap.comp_apply,
    ← DGRightModuleHom.cohomologyMap_comp,
    DGRightModuleHom.cohomologyMap_eq_of_homotopy (e.hom.comp e.inv)
      (DGRightModuleHom.id N.isDGRightModule) e.homotopyInvHom (fun z ↦ by
        rw [DGRightModuleHom.comp_apply, DGRightModuleHom.id_apply]; exact (e.comm_inv_hom z).symm),
    DGRightModuleHom.cohomologyMap_id, LinearMap.id_apply]

section TensorBimodule
open BalancedTensorProduct
variable {C : Type uC} [Ring C] [Algebra R C] {𝒞 : ℤ → Submodule R C} [GradedAlgebra 𝒞]
  {dC : C →ₗ[R] C} {hC : IsDGAlgebra 𝒞 dC}

attribute [local instance 50] BalancedTensorProduct.rightModule
attribute [local instance] BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.tensorGradedOuterRight
/-- Local graded right-action instance on `InternalGrading.ofDecomposition X.grading`. -/
private local instance instGradedSMulRightModule (X : DGRightModuleCat.{uR, uA, uM} hA) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece
      (InternalGrading.ofDecomposition X.grading).piece := by
  rw [InternalGrading.ofDecomposition_piece]; infer_instance

/-- Local graded left-action instance on `InternalGrading.ofDecomposition Q.grading`. -/
private local instance instGradedSMulBimodule (Q : DGBimoduleCat.{uR, uA, uC, uN} hA hC) :
    SetLike.GradedSMul 𝒜 (InternalGrading.ofDecomposition Q.grading).piece := by
  rw [InternalGrading.ofDecomposition_piece]; infer_instance

private def tensorBimoduleCochain {M' : DGRightModuleCat.{uR, uA, uM} hA} {p : ℤ}
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M'.grading) p)
    (Q : DGBimoduleCat.{uR, uA, uC, uN} hA hC) :
    dgRightModuleCochains (R := R) (A := C) (ℳ := (DGRightModuleCat.tensorBimoduleObj M Q).grading)
      (ℳN := (DGRightModuleCat.tensorBimoduleObj M' Q).grading) p := by
  let S := s.1.restrictScalars R
  have hs : ∀ (a : A) m, S (op a • m) = op a • S m := fun a m ↦ s.1.map_smul (op a) m
  let T : DGRightModuleCat.tensorBimoduleObj M Q →ₗ[Cᵐᵒᵖ]
      DGRightModuleCat.tensorBimoduleObj M' Q :=
    { toFun := BalancedTensorProduct.map S LinearMap.id hs (fun _ _ ↦ rfl), map_add' := map_add _
      map_smul' c z := BalancedTensorProduct.map_smul_right Cᵐᵒᵖ S LinearMap.id hs
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) c z }
  refine ⟨T, ?_⟩
  rw [dgRightModuleCochains.mem_iff, show T.restrictScalars R =
    BalancedTensorProduct.map S LinearMap.id hs (fun _ _ ↦ rfl) from LinearMap.ext fun _ ↦ rfl]
  have hhom := BalancedTensorProduct.isHomogeneous_map (𝒜 := 𝒜)
    (InternalGrading.ofDecomposition M.grading) (InternalGrading.ofDecomposition Q.grading)
    (InternalGrading.ofDecomposition M'.grading) (InternalGrading.ofDecomposition Q.grading)
    S LinearMap.id hs (fun _ _ ↦ rfl)
    (by simpa only [InternalGrading.ofDecomposition_piece] using
      dgRightModuleCochains.mem_iff.mp s.2)
    (by simpa only [InternalGrading.ofDecomposition_piece] using
      LinearMap.isHomogeneous_id Q.grading)
  rwa [add_zero] at hhom

@[simp] private theorem tensorBimoduleCochain_tmul {M' : DGRightModuleCat.{uR, uA, uM} hA} {p : ℤ}
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M'.grading) p)
    (Q : DGBimoduleCat.{uR, uA, uC, uN} hA hC) (m : M) (q : Q) : ((tensorBimoduleCochain s Q).1 :
      DGRightModuleCat.tensorBimoduleObj M Q →ₗ[Cᵐᵒᵖ] DGRightModuleCat.tensorBimoduleObj M' Q)
        (tmul R A m q) = tmul R A (s.1 m) q := by
  let S := s.1.restrictScalars R
  have h : ∀ a (x : M), S (op a • x) = op a • S x := fun a x ↦ s.1.map_smul (op a) x
  change BalancedTensorProduct.map S LinearMap.id h (fun _ _ ↦ rfl) (tmul R A m q) = _
  rw [BalancedTensorProduct.map_tmul]; rfl

private theorem tensorBimoduleCochain_comm (f : M ⟶ N) (g : N ⟶ M)
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M.grading) (-1))
    (hs : ∀ x : M, M.differential (s.1 x) + s.1 (M.differential x) = g (f x) - x)
    (Q : DGBimoduleCat.{uR, uA, uC, uN} hA hC) (z : DGRightModuleCat.tensorBimoduleObj M Q) :
    (DGRightModuleCat.tensorBimoduleObj M Q).differential ((tensorBimoduleCochain s Q).1 z) +
        (tensorBimoduleCochain s Q).1 ((DGRightModuleCat.tensorBimoduleObj M Q).differential z) =
      DGRightModuleCat.tensorBimoduleMap g (𝟙 Q)
          (DGRightModuleCat.tensorBimoduleMap f (𝟙 Q) z) - z := by
  let D := (DGRightModuleCat.tensorBimoduleObj M Q).differential
  let S := (tensorBimoduleCochain s Q).1
  let FG := (DGRightModuleCat.tensorBimoduleMap (f ≫ g) (𝟙 Q)).toLinearMap
  have hFG : FG z = DGRightModuleCat.tensorBimoduleMap g (𝟙 Q)
      (DGRightModuleCat.tensorBimoduleMap f (𝟙 Q) z) := by
    have hz := congrArg (fun k : DGRightModuleCat.tensorBimoduleObj M Q ⟶ _ ↦ k z)
      (DGRightModuleCat.tensorBimoduleMap_comp f (𝟙 Q) g (𝟙 Q))
    rwa [Category.comp_id, DGRightModuleCat.comp_apply] at hz
  rw [← hFG]; clear hFG; change D (S z) + S (D z) = FG z - z
  induction z using BalancedTensorProduct.induction_on with
  | ha x y hx hy =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy, FG.map_add]; abel
  | ht m q =>
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => rw [zero_tmul, map_zero, map_zero, map_zero, map_zero, add_zero, sub_zero]
    | add x y hx hy =>
      rw [add_tmul, map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy, FG.map_add]; abel
    | @homogeneous p m =>
      have hsm : s.1 (m : M) ∈ M.grading (p - 1) := by
        simpa only [sub_eq_add_neg] using dgRightModuleCochains.map_mem s m.2
      dsimp only [D, S, FG]
      rw [tensorBimoduleCochain_tmul, DGRightModuleCat.tensorBimoduleObj_differential_tmul hsm q,
        DGRightModuleCat.tensorBimoduleObj_differential_tmul m.2 q, map_add,
        tensorBimoduleCochain_tmul, map_zsmul_unit (tensorBimoduleCochain s Q).1 p.negOnePow,
        tensorBimoduleCochain_tmul, DGRightModuleHom.coe_toLinearMap,
        DGRightModuleCat.tensorBimoduleMap_tmul, DGBimoduleCat.id_apply,
        DGRightModuleCat.comp_apply]
      have h1 := Int.negOnePow_succ (p - 1); rw [sub_add_cancel] at h1
      rw [neg_eq_iff_eq_neg.mp h1.symm, Units.neg_smul]
      have hsub : tmul R A (g (f m) - (m : M)) q = tmul R A (g (f m)) q - tmul R A (m : M) q := by
        rw [sub_eq_add_neg, add_tmul, ← neg_one_smul R (m : M), smul_tmul, neg_one_smul]; abel
      rw [← hsub, ← hs m, add_tmul]; abel

/-- Tensoring `e : HomotopyEquiv M N` with `Q : DGBimoduleCat hA hC` (without flatness
hypotheses) gives a right DG `C`-module homotopy equivalence `M ⊗_A Q ≃ N ⊗_A Q`. -/
def tensorBimodule (e : HomotopyEquiv M N) (Q : DGBimoduleCat.{uR, uA, uC, uN} hA hC) :
    HomotopyEquiv
      (DGRightModuleCat.tensorBimoduleObj M Q) (DGRightModuleCat.tensorBimoduleObj N Q) :=
  ⟨DGRightModuleCat.tensorBimoduleMap e.hom (𝟙 Q), DGRightModuleCat.tensorBimoduleMap e.inv (𝟙 Q),
    tensorBimoduleCochain e.homotopyHomInv Q, tensorBimoduleCochain e.homotopyInvHom Q,
    tensorBimoduleCochain_comm e.hom e.inv e.homotopyHomInv e.comm_hom_inv Q,
    tensorBimoduleCochain_comm e.inv e.hom e.homotopyInvHom e.comm_inv_hom Q⟩

/-- The forward morphism of `e.tensorBimodule Q` is `tensorBimoduleMap e.hom (𝟙 Q)`. -/
@[simp, grind =] theorem tensorBimodule_hom (e : HomotopyEquiv M N)
    (Q : DGBimoduleCat.{uR, uA, uC, uN} hA hC) : (e.tensorBimodule Q).hom =
      DGRightModuleCat.tensorBimoduleMap e.hom (𝟙 Q) := by rfl

/-- The inverse morphism of `e.tensorBimodule Q` is `tensorBimoduleMap e.inv (𝟙 Q)`. -/
@[simp, grind =] theorem tensorBimodule_inv (e : HomotopyEquiv M N)
    (Q : DGBimoduleCat.{uR, uA, uC, uN} hA hC) : (e.tensorBimodule Q).inv =
      DGRightModuleCat.tensorBimoduleMap e.inv (𝟙 Q) := by rfl

/-- Tensoring `e.hom` with `𝟙 Q` is a quasi-isomorphism of right DG modules. -/
theorem isQuasiIso_tensorBimoduleMap_hom (e : HomotopyEquiv M N)
    (Q : DGBimoduleCat.{uR, uA, uC, uN} hA hC) :
    DGRightModuleCat.IsQuasiIso (DGRightModuleCat.tensorBimoduleMap e.hom (𝟙 Q)) :=
  (e.tensorBimodule Q).isQuasiIso_hom

/-- Tensoring `e.inv` with `𝟙 Q` is a quasi-isomorphism of right DG modules. -/
theorem isQuasiIso_tensorBimoduleMap_inv (e : HomotopyEquiv M N)
    (Q : DGBimoduleCat.{uR, uA, uC, uN} hA hC) :
    DGRightModuleCat.IsQuasiIso (DGRightModuleCat.tensorBimoduleMap e.inv (𝟙 Q)) :=
  (e.tensorBimodule Q).isQuasiIso_inv

end TensorBimodule

section HomComplex

private def mkUpHomotopy {K L : CochainComplex (ModuleCat.{uK} R) ℤ} (u v : K ⟶ L)
    (step : ∀ i j : ℤ, j + 1 = i → (K.X i ⟶ L.X j))
    (hcomm : ∀ j : ℤ, u.f (j + 1) - v.f (j + 1) =
      K.d (j + 1) (j + 1 + 1) ≫ step (j + 1 + 1) (j + 1) rfl +
        step (j + 1) j rfl ≫ L.d j (j + 1)) : _root_.Homotopy u v :=
  _root_.Homotopy.equivSubZero.symm
    { hom i j := if hij : j + 1 = i then step i j hij else 0
      zero i j hij := dite_eq_right_iff.mpr fun h ↦ (hij h).elim
      comm i := by
        obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
        rw [dNext_eq _ (rfl : ComplexShape.Rel (ComplexShape.up ℤ) (j + 1) (j + 1 + 1)),
          prevD_eq _ (rfl : ComplexShape.Rel (ComplexShape.up ℤ) j (j + 1))]
        simpa only [↓reduceDIte, HomologicalComplex.zero_f_apply, add_zero,
          HomologicalComplex.sub_f_apply] using hcomm j }

private def cochainsPrecomp (f : M ⟶ N) (Q : DGRightModuleCat.{uR, uA, uN} hA) (p : ℤ) :
    dgRightModuleCochains (R := R) (A := A) (ℳ := N.grading) (ℳN := Q.grading) p →ₗ[R]
      dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := Q.grading) p where
  toFun g := dgRightModuleCochains.comp g
    (dgRightModuleHomEquivZeroCocycles M.isDGRightModule N.isDGRightModule f).1 (add_zero p)
  map_add' g₁ g₂ := dgRightModuleCochains.add_comp g₁ g₂ _ _
  map_smul' r g := dgRightModuleCochains.smul_comp r g _ _

@[simp] private theorem cochainsPrecomp_apply (f : M ⟶ N) (Q : DGRightModuleCat.{uR, uA, uN} hA)
    (p : ℤ) (g : dgRightModuleCochains (R := R) (A := A) (ℳ := N.grading) (ℳN := Q.grading) p)
    (x : M) : ((cochainsPrecomp f Q p g).1 : M →ₗ[Aᵐᵒᵖ] Q) x = g.1 (f x) := by
  change (dgRightModuleCochains.comp g
    (dgRightModuleHomEquivZeroCocycles M.isDGRightModule N.isDGRightModule f).1
    (add_zero p)).1 x = _
  rw [dgRightModuleCochains.comp_apply, dgRightModuleHomEquivZeroCocycles_apply]

private def homComplexPrecomp (f : M ⟶ N) (Q : DGRightModuleCat.{uR, uA, uN} hA) :
    dgRightModuleHomComplex N.isDGRightModule Q.isDGRightModule ⟶
      dgRightModuleHomComplex M.isDGRightModule Q.isDGRightModule where
  f p := (ModuleCat.ofHom (cochainsPrecomp f Q p) :
    (dgRightModuleHomComplex N.isDGRightModule Q.isDGRightModule).X p ⟶
      (dgRightModuleHomComplex M.isDGRightModule Q.isDGRightModule).X p)
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    rw [dgRightModuleHomComplex_d, dgRightModuleHomComplex_d]; apply ModuleCat.hom_ext
    refine LinearMap.ext fun (g : dgRightModuleCochains p) ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_)
    change ((dgRightModuleCochains.differential (hM := M.isDGRightModule) (hN := Q.isDGRightModule)
          p (cochainsPrecomp f Q p g)).1 : M →ₗ[Aᵐᵒᵖ] Q) x =
      ((cochainsPrecomp f Q (p + 1) (dgRightModuleCochains.differential (hM := N.isDGRightModule)
          (hN := Q.isDGRightModule) p g)).1 : M →ₗ[Aᵐᵒᵖ] Q) x
    simp only [dgRightModuleCochains.differential_apply, cochainsPrecomp_apply,
      DGRightModuleCat.map_d]

private def homComplexHomotopyLinearMap
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M.grading) (-1))
    (Q : DGRightModuleCat.{uR, uA, uN} hA) (i j : ℤ) (hij : j + 1 = i) :
    dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := Q.grading) i →ₗ[R]
      dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := Q.grading) j where
  toFun g := i.negOnePow • dgRightModuleCochains.comp g s (by omega)
  map_add' g₁ g₂ := by rw [dgRightModuleCochains.add_comp, smul_add]
  map_smul' r g := by rw [dgRightModuleCochains.smul_comp, RingHom.id_apply, smul_comm]

private def precompHomotopy (f : M ⟶ N) (k : N ⟶ M)
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M.grading) (-1))
    (hs : ∀ x : M, M.differential (s.1 x) + s.1 (M.differential x) = k (f x) - x)
    (Q : DGRightModuleCat.{uR, uA, uN} hA) :
    _root_.Homotopy (homComplexPrecomp k Q ≫ homComplexPrecomp f Q)
      (𝟙 (dgRightModuleHomComplex M.isDGRightModule Q.isDGRightModule)) :=
  mkUpHomotopy _ _ (fun i j hij ↦ ModuleCat.ofHom (homComplexHomotopyLinearMap s Q i j hij))
    fun j ↦ by
      rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, dgRightModuleHomComplex_d,
        dgRightModuleHomComplex_d]; apply ModuleCat.hom_ext
      refine LinearMap.ext fun (g : dgRightModuleCochains (j + 1)) ↦
        Subtype.ext (LinearMap.ext fun x ↦ ?_)
      change ((cochainsPrecomp f Q (j + 1) (cochainsPrecomp k Q (j + 1) g) - g).1 : M →ₗ[Aᵐᵒᵖ] Q)
          x = ((homComplexHomotopyLinearMap s Q (j + 1 + 1) (j + 1) rfl
              (dgRightModuleCochains.differential (hM := M.isDGRightModule)
                (hN := Q.isDGRightModule) (j + 1) g) +
            dgRightModuleCochains.differential (hM := M.isDGRightModule)
              (hN := Q.isDGRightModule) j (homComplexHomotopyLinearMap s Q (j + 1) j rfl g)).1 :
          M →ₗ[Aᵐᵒᵖ] Q) x
      simp only [Submodule.coe_sub, Submodule.coe_add, LinearMap.sub_apply, LinearMap.add_apply,
        cochainsPrecomp_apply, homComplexHomotopyLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.coe_smul_of_tower, LinearMap.smul_apply, dgRightModuleCochains.comp_apply,
        dgRightModuleCochains.differential_apply, Int.negOnePow_succ]
      have hcomm := congrArg g.1 (hs x); rw [map_add, map_sub] at hcomm
      rcases Int.units_eq_one_or j.negOnePow with hj | hj <;>
        · simp only [hj, Units.neg_smul, neg_neg, one_smul, map_neg, neg_sub]; rw [← hcomm]; abel

/-- `e : HomotopyEquiv M N` induces a chain homotopy equivalence of cochain complexes
`Hom_A(N, Q) ≃ Hom_A(M, Q)` for every `Q : DGRightModuleCat hA`. -/
def homComplexPrecompHomotopyEquiv (e : HomotopyEquiv M N)
    (Q : DGRightModuleCat.{uR, uA, uN} hA) :
    _root_.HomotopyEquiv (dgRightModuleHomComplex N.isDGRightModule Q.isDGRightModule)
      (dgRightModuleHomComplex M.isDGRightModule Q.isDGRightModule) :=
  ⟨homComplexPrecomp e.hom Q, homComplexPrecomp e.inv Q,
    precompHomotopy e.inv e.hom e.homotopyInvHom e.comm_inv_hom Q,
    precompHomotopy e.hom e.inv e.homotopyHomInv e.comm_hom_inv Q⟩

/-- Pointwise evaluation of the forward degree-`p` map of `e.homComplexPrecompHomotopyEquiv Q`. -/
@[simp↓, grind =] theorem homComplexPrecompHomotopyEquiv_hom_f_apply
    (e : HomotopyEquiv M N) (Q : DGRightModuleCat.{uR, uA, uN} hA) (p : ℤ)
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := N.grading) (ℳN := Q.grading) p) (x : M) :
    ((((e.homComplexPrecompHomotopyEquiv Q).hom.f p).hom g).1 : M →ₗ[Aᵐᵒᵖ] Q) x = g.1 (e.hom x) :=
  cochainsPrecomp_apply e.hom Q p g x

/-- Pointwise evaluation of the inverse degree-`p` map of `e.homComplexPrecompHomotopyEquiv Q`. -/
@[simp↓, grind =] theorem homComplexPrecompHomotopyEquiv_inv_f_apply
    (e : HomotopyEquiv M N) (Q : DGRightModuleCat.{uR, uA, uN} hA) (p : ℤ)
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := Q.grading) p) (y : N) :
    ((((e.homComplexPrecompHomotopyEquiv Q).inv.f p).hom g).1 : N →ₗ[Aᵐᵒᵖ] Q) y = g.1 (e.inv y) :=
  cochainsPrecomp_apply e.inv Q p g y

/-- Degree-`p` cohomology isomorphism of Hom complexes induced by `e`. -/
def homComplexPrecompHomologyIso (e : HomotopyEquiv M N)
    (Q : DGRightModuleCat.{uR, uA, uN} hA) (p : ℤ) :
    (dgRightModuleHomComplex N.isDGRightModule Q.isDGRightModule).homology p ≅
      (dgRightModuleHomComplex M.isDGRightModule Q.isDGRightModule).homology p :=
  (e.homComplexPrecompHomotopyEquiv Q).toHomologyIso p

/-- The forward morphism of `e.homComplexPrecompHomologyIso Q p` is induced by `.hom`. -/
@[simp] theorem homComplexPrecompHomologyIso_hom (e : HomotopyEquiv M N)
    (Q : DGRightModuleCat.{uR, uA, uN} hA) (p : ℤ) : (e.homComplexPrecompHomologyIso Q p).hom =
      HomologicalComplex.homologyMap (e.homComplexPrecompHomotopyEquiv Q).hom p := by rfl

/-- The inverse morphism of `e.homComplexPrecompHomologyIso Q p` is induced by `.inv`. -/
@[simp] theorem homComplexPrecompHomologyIso_inv (e : HomotopyEquiv M N)
    (Q : DGRightModuleCat.{uR, uA, uN} hA) (p : ℤ) : (e.homComplexPrecompHomologyIso Q p).inv =
      HomologicalComplex.homologyMap (e.homComplexPrecompHomotopyEquiv Q).inv p := by rfl

private def cochainsPostcomp (Q : DGRightModuleCat.{uR, uA, uN} hA) (f : M ⟶ N) (p : ℤ) :
    dgRightModuleCochains (R := R) (A := A) (ℳ := Q.grading) (ℳN := M.grading) p →ₗ[R]
      dgRightModuleCochains (R := R) (A := A) (ℳ := Q.grading) (ℳN := N.grading) p where
  toFun g := dgRightModuleCochains.comp
    (dgRightModuleHomEquivZeroCocycles M.isDGRightModule N.isDGRightModule f).1 g (zero_add p)
  map_add' g₁ g₂ := dgRightModuleCochains.comp_add _ g₁ g₂ _
  map_smul' r g := dgRightModuleCochains.comp_smul r _ g _

@[simp] private theorem cochainsPostcomp_apply (Q : DGRightModuleCat.{uR, uA, uN} hA) (f : M ⟶ N)
    (p : ℤ) (g : dgRightModuleCochains (R := R) (A := A) (ℳ := Q.grading) (ℳN := M.grading) p)
    (x : Q) : ((cochainsPostcomp Q f p g).1 : Q →ₗ[Aᵐᵒᵖ] N) x = f (g.1 x) := by
  change (dgRightModuleCochains.comp
    (dgRightModuleHomEquivZeroCocycles M.isDGRightModule N.isDGRightModule f).1 g
    (zero_add p)).1 x = _
  rw [dgRightModuleCochains.comp_apply, dgRightModuleHomEquivZeroCocycles_apply]

private def homComplexPostcomp (Q : DGRightModuleCat.{uR, uA, uN} hA) (f : M ⟶ N) :
    dgRightModuleHomComplex Q.isDGRightModule M.isDGRightModule ⟶
      dgRightModuleHomComplex Q.isDGRightModule N.isDGRightModule where
  f p := (ModuleCat.ofHom (cochainsPostcomp Q f p) :
    (dgRightModuleHomComplex Q.isDGRightModule M.isDGRightModule).X p ⟶
      (dgRightModuleHomComplex Q.isDGRightModule N.isDGRightModule).X p)
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    rw [dgRightModuleHomComplex_d, dgRightModuleHomComplex_d]; apply ModuleCat.hom_ext
    refine LinearMap.ext fun (g : dgRightModuleCochains p) ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_)
    change ((dgRightModuleCochains.differential (hM := Q.isDGRightModule) (hN := N.isDGRightModule)
          p (cochainsPostcomp Q f p g)).1 : Q →ₗ[Aᵐᵒᵖ] N) x =
      ((cochainsPostcomp Q f (p + 1) (dgRightModuleCochains.differential (hM := Q.isDGRightModule)
          (hN := M.isDGRightModule) p g)).1 : Q →ₗ[Aᵐᵒᵖ] N) x
    simp only [dgRightModuleCochains.differential_apply, cochainsPostcomp_apply,
      DGRightModuleCat.map_d, map_sub, map_zsmul_unit]

private def homComplexPostcompHomotopyLinearMap (Q : DGRightModuleCat.{uR, uA, uN} hA)
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M.grading) (-1))
    (i j : ℤ) (hij : j + 1 = i) :
    dgRightModuleCochains (R := R) (A := A) (ℳ := Q.grading) (ℳN := M.grading) i →ₗ[R]
      dgRightModuleCochains (R := R) (A := A) (ℳ := Q.grading) (ℳN := M.grading) j where
  toFun g := dgRightModuleCochains.comp s g (by omega)
  map_add' g₁ g₂ := dgRightModuleCochains.comp_add s g₁ g₂ _
  map_smul' r g := dgRightModuleCochains.comp_smul r s g _

private def postcompHomotopy (Q : DGRightModuleCat.{uR, uA, uN} hA) (f : M ⟶ N) (k : N ⟶ M)
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M.grading) (-1))
    (hs : ∀ x : M, M.differential (s.1 x) + s.1 (M.differential x) = k (f x) - x) :
    _root_.Homotopy (homComplexPostcomp Q f ≫ homComplexPostcomp Q k)
      (𝟙 (dgRightModuleHomComplex Q.isDGRightModule M.isDGRightModule)) :=
  mkUpHomotopy _ _
    (fun i j hij ↦ ModuleCat.ofHom (homComplexPostcompHomotopyLinearMap Q s i j hij)) fun j ↦ by
      rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, dgRightModuleHomComplex_d,
        dgRightModuleHomComplex_d]; apply ModuleCat.hom_ext
      refine LinearMap.ext fun (g : dgRightModuleCochains (j + 1)) ↦
        Subtype.ext (LinearMap.ext fun x ↦ ?_)
      change ((cochainsPostcomp Q k (j + 1) (cochainsPostcomp Q f (j + 1) g) - g).1 : Q →ₗ[Aᵐᵒᵖ] M)
          x = ((homComplexPostcompHomotopyLinearMap Q s (j + 1 + 1) (j + 1) rfl
              (dgRightModuleCochains.differential (hM := Q.isDGRightModule)
                (hN := M.isDGRightModule) (j + 1) g) +
            dgRightModuleCochains.differential (hM := Q.isDGRightModule)
              (hN := M.isDGRightModule) j
              (homComplexPostcompHomotopyLinearMap Q s (j + 1) j rfl g)).1 : Q →ₗ[Aᵐᵒᵖ] M) x
      simp only [Submodule.coe_sub, Submodule.coe_add, LinearMap.sub_apply, LinearMap.add_apply,
        cochainsPostcomp_apply, homComplexPostcompHomotopyLinearMap, LinearMap.coe_mk,
        AddHom.coe_mk, dgRightModuleCochains.comp_apply, dgRightModuleCochains.differential_apply,
        Int.negOnePow_succ, map_sub, map_zsmul_unit]
      have hcomm := hs (g.1 x)
      rcases Int.units_eq_one_or j.negOnePow with hj | hj <;>
        · simp only [hj, Units.neg_smul, neg_neg, one_smul]; rw [← hcomm]; abel

/-- `e : HomotopyEquiv M N` induces a covariant chain homotopy equivalence of cochain
complexes `Hom_A(Q, M) ≃ Hom_A(Q, N)` for every `Q : DGRightModuleCat hA`. -/
def homComplexPostcompHomotopyEquiv (e : HomotopyEquiv M N)
    (Q : DGRightModuleCat.{uR, uA, uN} hA) :
    _root_.HomotopyEquiv (dgRightModuleHomComplex Q.isDGRightModule M.isDGRightModule)
      (dgRightModuleHomComplex Q.isDGRightModule N.isDGRightModule) :=
  ⟨homComplexPostcomp Q e.hom, homComplexPostcomp Q e.inv,
    postcompHomotopy Q e.hom e.inv e.homotopyHomInv e.comm_hom_inv,
    postcompHomotopy Q e.inv e.hom e.homotopyInvHom e.comm_inv_hom⟩

/-- Pointwise evaluation of the forward degree-`p` map of `e.homComplexPostcompHomotopyEquiv Q`. -/
@[simp↓, grind =] theorem homComplexPostcompHomotopyEquiv_hom_f_apply
    (e : HomotopyEquiv M N) (Q : DGRightModuleCat.{uR, uA, uN} hA) (p : ℤ)
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := Q.grading) (ℳN := M.grading) p) (x : Q) :
    ((((e.homComplexPostcompHomotopyEquiv Q).hom.f p).hom g).1 : Q →ₗ[Aᵐᵒᵖ] N) x = e.hom (g.1 x) :=
  cochainsPostcomp_apply Q e.hom p g x

/-- Pointwise evaluation of the inverse degree-`p` map of `e.homComplexPostcompHomotopyEquiv Q`. -/
@[simp↓, grind =] theorem homComplexPostcompHomotopyEquiv_inv_f_apply
    (e : HomotopyEquiv M N) (Q : DGRightModuleCat.{uR, uA, uN} hA) (p : ℤ)
    (g : dgRightModuleCochains (R := R) (A := A) (ℳ := Q.grading) (ℳN := N.grading) p) (x : Q) :
    ((((e.homComplexPostcompHomotopyEquiv Q).inv.f p).hom g).1 : Q →ₗ[Aᵐᵒᵖ] M) x = e.inv (g.1 x) :=
  cochainsPostcomp_apply Q e.inv p g x

/-- Covariant degree-`p` cohomology isomorphism of Hom complexes induced by `e`. -/
def homComplexPostcompHomologyIso (e : HomotopyEquiv M N)
    (Q : DGRightModuleCat.{uR, uA, uN} hA) (p : ℤ) :
    (dgRightModuleHomComplex Q.isDGRightModule M.isDGRightModule).homology p ≅
      (dgRightModuleHomComplex Q.isDGRightModule N.isDGRightModule).homology p :=
  (e.homComplexPostcompHomotopyEquiv Q).toHomologyIso p

/-- The forward morphism of `e.homComplexPostcompHomologyIso Q p` is induced by `.hom`. -/
@[simp] theorem homComplexPostcompHomologyIso_hom (e : HomotopyEquiv M N)
    (Q : DGRightModuleCat.{uR, uA, uN} hA) (p : ℤ) : (e.homComplexPostcompHomologyIso Q p).hom =
      HomologicalComplex.homologyMap (e.homComplexPostcompHomotopyEquiv Q).hom p := by rfl

/-- The inverse morphism of `e.homComplexPostcompHomologyIso Q p` is induced by `.inv`. -/
@[simp] theorem homComplexPostcompHomologyIso_inv (e : HomotopyEquiv M N)
    (Q : DGRightModuleCat.{uR, uA, uN} hA) (p : ℤ) : (e.homComplexPostcompHomologyIso Q p).inv =
      HomologicalComplex.homologyMap (e.homComplexPostcompHomotopyEquiv Q).inv p := by rfl

end HomComplex

section InternalHom
open TauCeti.DGRightModule (InternalHom)
variable {C : Type uC} [Ring C] [Algebra R C] {𝒞 : ℤ → Submodule R C} [GradedAlgebra 𝒞]
  {dC : C →ₗ[R] C} {hC : IsDGAlgebra 𝒞 dC}

private def internalHomCochainFun {M' : DGRightModuleCat.{uR, uA, uM} hA} {p : ℤ}
    (Q' : DGBimoduleCat.{uR, uC, uA, uN} hC hA)
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M'.grading) p)
    (g : Q'.internalHomObj M) : Q'.internalHomObj M' :=
  InternalHom.mk ⟨s.1 ∘ₗ InternalHom.coeLM g, by
    induction g using DirectSum.Decomposition.inductionOn
      (InternalHom.grading 𝒞 A Q'.grading M.grading) with
    | zero => simp
    | @homogeneous q g =>
      let c := dgRightModuleCochains.comp s
        ⟨InternalHom.coeLM (g : Q'.internalHomObj M),
          InternalHom.mem_grading_iff.mp g.2⟩ (rfl : p + q = p + q)
      have hc : s.1 ∘ₗ InternalHom.coeLM (g : Q'.internalHomObj M) = c.1 := by
        ext q'; simp only [LinearMap.comp_apply, c, dgRightModuleCochains.comp_apply]
      rw [hc]; exact Submodule.mem_iSup_of_mem (p + q) c.2
    | add g₁ g₂ h₁ h₂ => simpa only [map_add, LinearMap.comp_add] using add_mem h₁ h₂⟩

private theorem internalHomCochainFun_apply {M' : DGRightModuleCat.{uR, uA, uM} hA} {p : ℤ}
    (Q' : DGBimoduleCat.{uR, uC, uA, uN} hC hA)
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M'.grading) p)
    (g : Q'.internalHomObj M) (q : Q') : internalHomCochainFun Q' s g q = s.1 (g q) := by
  rw [internalHomCochainFun, InternalHom.mk_apply]
  simp only [LinearMap.comp_apply, InternalHom.coeLM_apply]

private def internalHomCochain {M' : DGRightModuleCat.{uR, uA, uM} hA} {p : ℤ}
    (Q' : DGBimoduleCat.{uR, uC, uA, uN} hC hA)
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M'.grading) p) :
    dgRightModuleCochains (R := R) (A := C)
      (ℳ := (Q'.internalHomObj M).grading) (ℳN := (Q'.internalHomObj M').grading) p :=
  ⟨{ toFun := internalHomCochainFun Q' s
     map_add' g₁ g₂ := InternalHom.ext fun q ↦ by
       rw [InternalHom.add_apply, internalHomCochainFun_apply,
         internalHomCochainFun_apply, internalHomCochainFun_apply,
         InternalHom.add_apply, map_add]
     map_smul' c g := InternalHom.ext fun q ↦ by
       rw [RingHom.id_apply, InternalHom.op_smul_apply, internalHomCochainFun_apply,
         internalHomCochainFun_apply, InternalHom.op_smul_apply] },
    dgRightModuleCochains.mem_iff.mpr (LinearMap.isHomogeneous_def.mpr fun q g hg ↦ by
      change internalHomCochainFun Q' s g ∈
        InternalHom.grading 𝒞 A Q'.grading M'.grading (q + p)
      rw [InternalHom.mem_grading_iff]
      have hg' := InternalHom.mem_grading_iff.mp hg
      let c := dgRightModuleCochains.comp s ⟨InternalHom.coeLM g, hg'⟩ (add_comm p q)
      have hc : InternalHom.coeLM (internalHomCochainFun Q' s g) = c.1 :=
        LinearMap.ext fun q' ↦ by
          rw [InternalHom.coeLM_apply, internalHomCochainFun_apply]
          exact (dgRightModuleCochains.comp_apply s ⟨InternalHom.coeLM g, hg'⟩
            (add_comm p q) q').symm
      rw [hc]; exact c.2)⟩

private theorem internalHomCochain_apply {M' : DGRightModuleCat.{uR, uA, uM} hA} {p : ℤ}
    (Q' : DGBimoduleCat.{uR, uC, uA, uN} hC hA)
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M'.grading) p)
    (g : Q'.internalHomObj M) (q : Q') :
    (((internalHomCochain Q' s).1 : Q'.internalHomObj M →ₗ[Cᵐᵒᵖ] Q'.internalHomObj M') g) q =
      s.1 (g q) := internalHomCochainFun_apply Q' s g q

private theorem internalHomCochain_comm (Q' : DGBimoduleCat.{uR, uC, uA, uN} hC hA)
    (f : M ⟶ N) (k : N ⟶ M)
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := M.grading) (ℳN := M.grading) (-1))
    (hs : ∀ x : M, M.differential (s.1 x) + s.1 (M.differential x) = k (f x) - x)
    (g : Q'.internalHomObj M) :
    (Q'.internalHomObj M).differential ((internalHomCochain Q' s).1 g) +
        (internalHomCochain Q' s).1 ((Q'.internalHomObj M).differential g) =
      InternalHom.map (𝟙 Q') k (InternalHom.map (𝟙 Q') f g) - g := by
  let D := (Q'.internalHomObj M).differential
  let S := (internalHomCochain Q' s).1
  let FK := (InternalHom.map (𝟙 Q') (f ≫ k)).toLinearMap
  have hFK : FK g =
      InternalHom.map (𝟙 Q') k (InternalHom.map (𝟙 Q') f g) := by
    have hg := congrArg (fun u : Q'.internalHomObj M ⟶ Q'.internalHomObj M ↦ u g)
      (InternalHom.map_comp (𝟙 Q') (𝟙 Q') f k)
    rw [Category.id_comp, DGRightModuleCat.comp_apply] at hg; exact hg.symm
  rw [← hFK]; clear hFK; change D (S g) + S (D g) = FK g - g
  induction g using DirectSum.Decomposition.inductionOn (Q'.internalHomObj M).grading with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy, FK.map_add]; abel
  | @homogeneous p g =>
    apply InternalHom.ext; intro q
    have hsg : S (g : Q'.internalHomObj M) ∈ (Q'.internalHomObj M).grading (p + -1) :=
      dgRightModuleCochains.map_mem (internalHomCochain Q' s) g.2
    dsimp only [D, S, FK]
    rw [InternalHom.add_apply, InternalHom.sub_apply,
      DGRightModuleHom.coe_toLinearMap, InternalHom.map_apply,
      DGBimoduleCat.id_apply, DGRightModuleCat.comp_apply,
      InternalHom.differential_apply_of_mem _ _ hsg,
      internalHomCochain_apply, internalHomCochain_apply, internalHomCochain_apply,
      InternalHom.differential_apply_of_mem _ _ g.2, map_sub, map_zsmul_unit]
    have h1 : (p + -1).negOnePow = -p.negOnePow := by
      have hsucc := Int.negOnePow_succ (p + -1); rw [show p + -1 + 1 = p by omega] at hsucc
      exact neg_eq_iff_eq_neg.mp hsucc.symm
    rw [h1, Units.neg_smul, ← hs (g.1 q)]; abel

/-- Applying `Q'.internalHomObj` to `e : HomotopyEquiv M N` gives a right DG `C`-module
homotopy equivalence `Hom_A(Q', M) ≃ Hom_A(Q', N)`. -/
def internalHom (e : HomotopyEquiv M N)
    (Q' : DGBimoduleCat.{uR, uC, uA, uN} hC hA) :
    HomotopyEquiv (Q'.internalHomObj M) (Q'.internalHomObj N) :=
  ⟨InternalHom.map (𝟙 Q') e.hom, InternalHom.map (𝟙 Q') e.inv,
    internalHomCochain Q' e.homotopyHomInv, internalHomCochain Q' e.homotopyInvHom,
    internalHomCochain_comm Q' e.hom e.inv e.homotopyHomInv e.comm_hom_inv,
    internalHomCochain_comm Q' e.inv e.hom e.homotopyInvHom e.comm_inv_hom⟩

/-- The forward morphism of `e.internalHom Q'` is `InternalHom.map (𝟙 Q') e.hom`. -/
@[simp, grind =] theorem internalHom_hom (e : HomotopyEquiv M N)
    (Q' : DGBimoduleCat.{uR, uC, uA, uN} hC hA) : (e.internalHom Q').hom =
      InternalHom.map (𝟙 Q') e.hom := by rfl

/-- The inverse morphism of `e.internalHom Q'` is `InternalHom.map (𝟙 Q') e.inv`. -/
@[simp, grind =] theorem internalHom_inv (e : HomotopyEquiv M N)
    (Q' : DGBimoduleCat.{uR, uC, uA, uN} hC hA) : (e.internalHom Q').inv =
      InternalHom.map (𝟙 Q') e.inv := by rfl

/-- Postcomposing `Q'.internalHomObj` with `e.hom` is a quasi-isomorphism of right DG modules. -/
theorem isQuasiIso_internalHom_map_hom (e : HomotopyEquiv M N)
    (Q' : DGBimoduleCat.{uR, uC, uA, uN} hC hA) :
    DGRightModuleCat.IsQuasiIso (InternalHom.map (𝟙 Q') e.hom) :=
  (e.internalHom Q').isQuasiIso_hom

/-- Postcomposing `Q'.internalHomObj` with `e.inv` is a quasi-isomorphism of right DG modules. -/
theorem isQuasiIso_internalHom_map_inv (e : HomotopyEquiv M N)
    (Q' : DGBimoduleCat.{uR, uC, uA, uN} hC hA) :
    DGRightModuleCat.IsQuasiIso (InternalHom.map (𝟙 Q') e.inv) :=
  (e.internalHom Q').isQuasiIso_inv

end InternalHom
end HomotopyEquiv
end HomotopyEquivSection
end PaperLib.DGRightModule
end
