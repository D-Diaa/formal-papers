module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CoordinateAlgebra.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import TauCeti.Algebra.Module.GradedModule.DirectSum

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.Module.GradedModule.Shift

/-!
# Abelian Category of $\mathbb{L}(\mathbf{p})$-Graded Modules and Line Bundles

Given a Geigle–Lenzing homogeneous coordinate algebra `WeightedCoordAlg p lam`
($S(\mathbf{p}, \boldsymbol{\lambda})$) over a commutative ring `k`, this module constructs the
$k$-linear abelian category $\mathrm{Gr}_{\mathbb{L}(\mathbf{p})}(S(\mathbf{p},
\boldsymbol{\lambda}))$ and its shifted rank-one free line bundles:

1. **Graded module category `GradedMod p lam`**: internally `StringGroup p`-graded
   `WeightedCoordAlg p lam`-modules with degree-zero morphisms `GradedMod.Hom`, $k$-linear
   preadditive structure, forgetful functor `GradedMod.toModuleCat`, explicit kernels, cokernels,
   finite direct sums `GradedMod.directSumObj` with projections `GradedMod.directSumπ` and
   inclusions `GradedMod.directSumι`, and the `Abelian` instance `GradedMod.instAbelian`.
2. **Shifted line bundles and Hom isomorphism**: shifted homogeneous pieces `shiftedPiece`,
   internal grading `shiftedInternalGrading`, rank-one free line bundles `lineObj`
   ($S(\mathbf{p}, \boldsymbol{\lambda})(\vec{y})_{\vec{w}} =
   S(\mathbf{p}, \boldsymbol{\lambda})_{\vec{y} + \vec{w}}$), multiplication morphisms `mulLineHom`
   satisfying `mulLineHom x y s ≫ mulLineHom y z t = mulLineHom x z (t * s)`, and the evaluation
   $k$-linear isomorphism `lineHomLinearEquiv` ($f \mapsto f(1)$).

## Main declarations

* `AlgebraicGeometry.WeightedCoordAlg.GradedMod`,
  `AlgebraicGeometry.WeightedCoordAlg.GradedMod.Hom`,
  `AlgebraicGeometry.WeightedCoordAlg.GradedMod.toModuleCat`,
  `AlgebraicGeometry.WeightedCoordAlg.GradedMod.directSumObj`,
  `AlgebraicGeometry.WeightedCoordAlg.GradedMod.directSumπ`,
  `AlgebraicGeometry.WeightedCoordAlg.GradedMod.directSumι`,
  `AlgebraicGeometry.WeightedCoordAlg.GradedMod.instAbelian`
* `AlgebraicGeometry.WeightedCoordAlg.shiftedPiece`,
  `AlgebraicGeometry.WeightedCoordAlg.shiftedInternalGrading`,
  `AlgebraicGeometry.WeightedCoordAlg.lineObj`,
  `AlgebraicGeometry.WeightedCoordAlg.mulLineHom`,
  `AlgebraicGeometry.WeightedCoordAlg.mulLineHom_comp`,
  `AlgebraicGeometry.WeightedCoordAlg.lineHomLinearEquiv`,
  `AlgebraicGeometry.WeightedCoordAlg.nontrivial_lineHom_self`
-/

public section

open scoped DirectSum

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace WeightedCoordAlg

universe v u

noncomputable section GradedModAndLineBundles

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The $k$-linear abelian category $\mathrm{Gr}_{\mathbb{L}(\mathbf{p})}(S(\mathbf{p},
\boldsymbol{\lambda}))$ of internally `StringGroup p`-graded `WeightedCoordAlg p lam`-modules. -/
structure GradedMod (p : Fin (n + 2) → ℕ) (lam : Fin n → k) where
  /-- The underlying `WeightedCoordAlg p lam`-module carrier. -/
  carrier : Type v
  /-- The additive commutative group structure on `carrier`. -/
  [isAddCommGroup : AddCommGroup carrier]
  /-- The `WeightedCoordAlg p lam`-module structure on `carrier`. -/
  [isModule : Module (WeightedCoordAlg p lam) carrier]
  /-- The base $k$-module structure on `carrier`. -/
  [isModuleBase : Module k carrier]
  /-- Scalar compatibility between `k`, `WeightedCoordAlg p lam`, and `carrier`. -/
  [isScalarTower : IsScalarTower k (WeightedCoordAlg p lam) carrier]
  /-- The internal `StringGroup p`-grading on `carrier` by $k$-submodules. -/
  grading : TauCeti.InternalGrading k carrier (StringGroup p)
  /-- Compatibility of `WeightedCoordAlg p lam`-action with the gradings. -/
  [gradedSMul : SetLike.GradedSMul (piece p lam) grading.piece]

namespace GradedMod

attribute [instance] isAddCommGroup isModule isModuleBase isScalarTower gradedSMul

variable {p : Fin (n + 2) → ℕ} {lam : Fin n → k}

/-- Coercion of a `GradedMod p lam` object to its underlying carrier type. -/
instance instCoeSort : CoeSort (GradedMod.{v} p lam) (Type v) := ⟨GradedMod.carrier⟩

/-- Degree-zero `WeightedCoordAlg p lam`-linear morphisms in `GradedMod p lam`. -/
@[ext]
structure Hom (M N : GradedMod.{v} p lam) where
  /-- The underlying `WeightedCoordAlg p lam`-linear map. -/
  hom : M →ₗ[WeightedCoordAlg p lam] N
  /-- Degree preservation across every `StringGroup p` piece. -/
  isHomogeneous : TauCeti.LinearMap.IsHomogeneous hom M.grading.piece N.grading.piece 0

/-- Category structure on `GradedMod p lam` with degree-zero morphisms. -/
instance instCategory : Category (GradedMod.{v} p lam) where
  Hom := Hom
  id M := ⟨LinearMap.id, TauCeti.LinearMap.isHomogeneous_id _⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, by simpa using g.isHomogeneous.comp f.isHomogeneous⟩

/-- Bundles a degree-zero `WeightedCoordAlg p lam`-linear map as a morphism in `GradedMod p lam`. -/
abbrev ofHom {M N : GradedMod.{v} p lam} (f : M →ₗ[WeightedCoordAlg p lam] N)
    (hf : TauCeti.LinearMap.IsHomogeneous f M.grading.piece N.grading.piece 0) : M ⟶ N :=
  ⟨f, hf⟩

/-- Underlying linear map of `ofHom f hf`. -/
theorem hom_ofHom {M N : GradedMod.{v} p lam}
    (f : M →ₗ[WeightedCoordAlg p lam] N)
    (hf : TauCeti.LinearMap.IsHomogeneous f M.grading.piece N.grading.piece 0) :
    (ofHom f hf).hom = f := by rfl

/-- Underlying linear map of the identity morphism `𝟙 M`. -/
@[simp, grind =] theorem hom_id (M : GradedMod.{v} p lam) :
    (𝟙 M : M ⟶ M).hom = LinearMap.id := by rfl

/-- Underlying linear map of categorical composition `f ≫ g`. -/
@[simp, grind =] theorem hom_comp {M N P : GradedMod.{v} p lam} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = g.hom ∘ₗ f.hom := by rfl

/-- Morphisms in `GradedMod p lam` are uniquely determined by their underlying linear map. -/
theorem hom_injective {M N : GradedMod.{v} p lam} :
    Function.Injective (fun f : M ⟶ N ↦ f.hom) := fun _ _ ↦ Hom.ext

/-- Degree-zero morphisms preserve each `StringGroup p`-homogeneous piece. -/
theorem map_mem {M N : GradedMod.{v} p lam} (f : M ⟶ N) {w : StringGroup p} {x : M}
    (hx : x ∈ M.grading.piece w) : f.hom x ∈ N.grading.piece w := by
  simpa using f.isHomogeneous.map_mem hx

/-- Zero morphism in `GradedMod p lam`. -/
instance instZeroHom {M N : GradedMod.{v} p lam} : Zero (M ⟶ N) :=
  ⟨⟨0, TauCeti.LinearMap.isHomogeneous_zero _ _ _⟩⟩

/-- Pointwise addition of degree-zero morphisms in `GradedMod p lam`. -/
instance instAddHom {M N : GradedMod.{v} p lam} : Add (M ⟶ N) :=
  ⟨fun f g ↦ ⟨f.hom + g.hom, f.isHomogeneous.add g.isHomogeneous⟩⟩

/-- Pointwise negation of degree-zero morphisms in `GradedMod p lam`. -/
instance instNegHom {M N : GradedMod.{v} p lam} : Neg (M ⟶ N) :=
  ⟨fun f ↦ ⟨-f.hom, f.isHomogeneous.neg⟩⟩

/-- Pointwise subtraction of degree-zero morphisms in `GradedMod p lam`. -/
instance instSubHom {M N : GradedMod.{v} p lam} : Sub (M ⟶ N) :=
  ⟨fun f g ↦ ⟨f.hom - g.hom, f.isHomogeneous.sub g.isHomogeneous⟩⟩

/-- Natural-number scalar multiplication on `M ⟶ N`. -/
instance instSMulNatHom {M N : GradedMod.{v} p lam} : SMul ℕ (M ⟶ N) :=
  ⟨fun m f ↦ ⟨m • f.hom, TauCeti.LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
    simpa using nsmul_mem (f.isHomogeneous.map_mem hx) m⟩⟩

/-- Integer scalar multiplication on `M ⟶ N`. -/
instance instSMulIntHom {M N : GradedMod.{v} p lam} : SMul ℤ (M ⟶ N) :=
  ⟨fun m f ↦ ⟨m • f.hom, TauCeti.LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
    simpa using zsmul_mem (f.isHomogeneous.map_mem hx) m⟩⟩

/-- Base $k$-scalar multiplication on `M ⟶ N`. -/
instance instSMulBaseHom {M N : GradedMod.{v} p lam} : SMul k (M ⟶ N) :=
  ⟨fun c f ↦ ⟨c • f.hom, f.isHomogeneous.smul c⟩⟩

/-- Underlying linear map of the zero morphism. -/
@[simp, grind =] theorem hom_zero {M N : GradedMod.{v} p lam} : (0 : M ⟶ N).hom = 0 := by rfl

/-- Underlying linear map of `f + g`. -/
@[simp, grind =] theorem hom_add {M N : GradedMod.{v} p lam} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom := by rfl

/-- Underlying linear map of `-f`. -/
@[simp, grind =] theorem hom_neg {M N : GradedMod.{v} p lam} (f : M ⟶ N) :
    (-f).hom = -f.hom := by rfl

/-- Underlying linear map of `f - g`. -/
@[simp, grind =] theorem hom_sub {M N : GradedMod.{v} p lam} (f g : M ⟶ N) :
    (f - g).hom = f.hom - g.hom := by rfl

/-- Underlying linear map of `c • f`. -/
@[simp, grind =] theorem hom_smul {M N : GradedMod.{v} p lam} (c : k) (f : M ⟶ N) :
    (c • f).hom = c • f.hom := by rfl

/-- Additive commutative group structure on `M ⟶ N`. -/
instance instAddCommGroupHom {M N : GradedMod.{v} p lam} : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup _ hom_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Base $k$-module structure on `M ⟶ N`. -/
instance instModuleHom {M N : GradedMod.{v} p lam} : Module k (M ⟶ N) :=
  Function.Injective.module k ⟨⟨fun f : M ⟶ N ↦ f.hom, rfl⟩, fun _ _ ↦ rfl⟩ hom_injective
    (fun _ _ ↦ rfl)

/-- Preadditive category structure on `GradedMod p lam`. -/
instance instPreadditive : Preadditive (GradedMod.{v} p lam) where
  add_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.add_comp _ _ _)

/-- $k$-linear category structure on `GradedMod p lam`. -/
instance instLinear : Linear k (GradedMod.{v} p lam) where
  smul_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (LinearMap.smul_comp _ _ _)

/-- Forgetful functor from `GradedMod p lam` to `ModuleCat (WeightedCoordAlg p lam)`. -/
@[expose, simps]
def toModuleCat (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    GradedMod.{v} p lam ⥤ ModuleCat.{v} (WeightedCoordAlg p lam) where
  obj M := ModuleCat.of (WeightedCoordAlg p lam) M
  map f := ModuleCat.ofHom f.hom

/-- Additivity of the forgetful functor `toModuleCat p lam`. -/
instance instAdditiveToModuleCat : (toModuleCat.{v} p lam).Additive where

private abbrev kernelObj {M N : GradedMod.{v} p lam} (f : M ⟶ N) : GradedMod.{v} p lam where
  carrier := LinearMap.ker f.hom
  grading := M.grading.ker f.isHomogeneous
  gradedSMul := ⟨fun {_ _} _ _ ha hz ↦ by
    rw [TauCeti.InternalGrading.mem_ker_piece] at hz ⊢
    exact SetLike.GradedSMul.smul_mem (B := M.grading.piece) ha hz⟩

private def kernelι {M N : GradedMod.{v} p lam} (f : M ⟶ N) : kernelObj f ⟶ M :=
  ofHom (M := kernelObj f) (LinearMap.ker f.hom).subtype <|
    TauCeti.LinearMap.isHomogeneous_def.2 fun _ _ hz ↦ by simpa [kernelObj] using hz

private lemma kernelι_comp {M N : GradedMod.{v} p lam} (f : M ⟶ N) : kernelι f ≫ f = 0 :=
  Hom.ext <| LinearMap.ext fun z ↦ z.2

private def kernelIsLimit {M N : GradedMod.{v} p lam} (f : M ⟶ N) :
    IsLimit (KernelFork.ofι (kernelι f) (kernelι_comp f)) :=
  KernelFork.IsLimit.ofι (kernelι f) (kernelι_comp f)
    (fun g hg ↦ ofHom (N := kernelObj f)
      (LinearMap.codRestrict _ g.hom fun x ↦
        LinearMap.mem_ker.2 (by simpa using LinearMap.congr_fun (congrArg Hom.hom hg) x))
      (TauCeti.LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
        simpa [kernelObj] using map_mem g hx))
    (fun _ _ ↦ rfl) fun _ _ _ hm ↦ by subst hm; rfl

/-- Existence of kernels in `GradedMod p lam`. -/
instance instHasKernels : HasKernels (GradedMod.{v} p lam) :=
  ⟨fun f ↦ HasLimit.mk ⟨_, kernelIsLimit f⟩⟩

/-- Preservation of kernels by `toModuleCat p lam`. -/
instance instPreservesKernel {M N : GradedMod.{v} p lam} (f : M ⟶ N) :
    PreservesLimit (parallelPair f 0) (toModuleCat.{v} p lam) :=
  preservesLimit_of_preserves_limit_cone (kernelIsLimit f)
    ((KernelFork.isLimitMapConeEquiv _ _).symm
      (ModuleCat.kernelIsLimit ((toModuleCat p lam).map f)))

private def cokernelGrading {M N : GradedMod.{v} p lam} (f : M ⟶ N) :
    TauCeti.InternalGrading k (N ⧸ LinearMap.range f.hom) (StringGroup p) :=
  N.grading.quotient (LinearMap.range f.hom) f.isHomogeneous.isHomogeneous_range

private lemma mem_cokernelGrading_piece_iff {M N : GradedMod.{v} p lam} (f : M ⟶ N)
    {w : StringGroup p} {y : N ⧸ LinearMap.range f.hom} :
    y ∈ (cokernelGrading f).piece w ↔
      ∃ x ∈ N.grading.piece w, Submodule.Quotient.mk x = y :=
  TauCeti.InternalGrading.mem_quotient_piece_iff ..

private abbrev cokernelObj {M N : GradedMod.{v} p lam} (f : M ⟶ N) : GradedMod.{v} p lam where
  carrier := N ⧸ LinearMap.range f.hom
  grading := cokernelGrading f
  gradedSMul := ⟨fun {_ _} a _ ha hy ↦ by
    obtain ⟨x, hx, rfl⟩ := (mem_cokernelGrading_piece_iff f).1 hy
    exact (mem_cokernelGrading_piece_iff f).2
      ⟨a • x, SetLike.GradedSMul.smul_mem (B := N.grading.piece) ha hx, rfl⟩⟩

private def cokernelπ {M N : GradedMod.{v} p lam} (f : M ⟶ N) : N ⟶ cokernelObj f :=
  ofHom (N := cokernelObj f) (LinearMap.range f.hom).mkQ <|
    TauCeti.LinearMap.isHomogeneous_def.2 fun _ x hx ↦
      (mem_cokernelGrading_piece_iff f).2 ⟨x, by simpa using hx, rfl⟩

private lemma comp_cokernelπ {M N : GradedMod.{v} p lam} (f : M ⟶ N) : f ≫ cokernelπ f = 0 :=
  Hom.ext <| LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩

private def cokernelIsColimit {M N : GradedMod.{v} p lam} (f : M ⟶ N) :
    IsColimit (CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)) :=
  CokernelCofork.IsColimit.ofπ (cokernelπ f) (comp_cokernelπ f)
    (fun g hg ↦ ofHom (M := cokernelObj f)
      ((LinearMap.range f.hom).liftQ g.hom (LinearMap.range_le_ker_iff.2 (congrArg Hom.hom hg)))
      (TauCeti.LinearMap.isHomogeneous_def.2 fun _ _ hy ↦ by
        obtain ⟨x, hx, rfl⟩ := (mem_cokernelGrading_piece_iff f).1 hy
        simpa using map_mem g hx))
    (fun _ _ ↦ Hom.ext (Submodule.liftQ_mkQ _ _ _))
    fun _ _ _ hm ↦ Hom.ext <| Submodule.linearMap_qext _ <|
      (congrArg Hom.hom hm).trans (Submodule.liftQ_mkQ _ _ _).symm

/-- Existence of cokernels in `GradedMod p lam`. -/
instance instHasCokernels : HasCokernels (GradedMod.{v} p lam) :=
  ⟨fun f ↦ HasColimit.mk ⟨_, cokernelIsColimit f⟩⟩

/-- Preservation of cokernels by `toModuleCat p lam`. -/
instance instPreservesCokernel {M N : GradedMod.{v} p lam} (f : M ⟶ N) :
    PreservesColimit (parallelPair f 0) (toModuleCat.{v} p lam) :=
  preservesColimit_of_preserves_colimit_cocone (cokernelIsColimit f)
    ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm
      (ModuleCat.cokernelIsColimit ((toModuleCat p lam).map f)))

/-- Degreewise direct sum $\bigoplus_{j \in J} M_j$ in `GradedMod p lam`. -/
abbrev directSumObj {J : Type} (M : J → GradedMod.{v} p lam) : GradedMod p lam where
  carrier := ⨁ j, M j
  grading := TauCeti.InternalGrading.directSum fun j ↦ (M j).grading
  gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ by
    rw [TauCeti.InternalGrading.directSum_piece,
      TauCeti.InternalGrading.mem_directSumPiece_iff] at hx ⊢
    exact fun j ↦ SetLike.GradedSMul.smul_mem (B := (M j).grading.piece) ha (hx j)⟩

/-- Coordinate projection $\pi_j : \bigoplus_{i \in J} M_i \to M_j$ in `GradedMod p lam`. -/
def directSumπ {J : Type} (M : J → GradedMod.{v} p lam) (j : J) :
    directSumObj M ⟶ M j :=
  ofHom (M := directSumObj M)
    (DirectSum.component (WeightedCoordAlg p lam) J (fun i ↦ M i) j) <|
    TauCeti.LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
      simp only [directSumObj, TauCeti.InternalGrading.directSum_piece,
        TauCeti.InternalGrading.mem_directSumPiece_iff] at hx
      rw [add_zero]; exact hx j

/-- Coordinate inclusion $\iota_j : M_j \to \bigoplus_{i \in J} M_i$ in `GradedMod p lam`. -/
def directSumι {J : Type} [DecidableEq J] (M : J → GradedMod.{v} p lam) (j : J) :
    M j ⟶ directSumObj M :=
  ofHom (N := directSumObj M)
    (DirectSum.lof (WeightedCoordAlg p lam) J (fun i ↦ M i) j) <|
    TauCeti.LinearMap.isHomogeneous_def.2 fun _ x hx ↦ by
      rw [add_zero, TauCeti.InternalGrading.directSum_piece,
        TauCeti.InternalGrading.mem_directSumPiece_iff]
      intro i
      by_cases hij : i = j
      · subst hij; simpa using hx
      · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hij]; exact zero_mem _

/-- Underlying linear map of the `j`-th direct-sum projection `directSumπ M j`. -/
@[simp, grind =] theorem hom_directSumπ {J : Type} (M : J → GradedMod.{v} p lam) (j : J) :
    (directSumπ M j).hom = DirectSum.component (WeightedCoordAlg p lam) J (fun i ↦ M i) j := by
  rfl

/-- Underlying linear map of the `j`-th direct-sum inclusion `directSumι M j`. -/
@[simp, grind =] theorem hom_directSumι {J : Type} [DecidableEq J]
    (M : J → GradedMod.{v} p lam) (j : J) :
    (directSumι M j).hom = DirectSum.lof (WeightedCoordAlg p lam) J (fun i ↦ M i) j := by rfl

/-- Application of the `j`-th direct-sum projection `directSumπ M j`. -/
@[grind =] theorem hom_directSumπ_apply {J : Type} (M : J → GradedMod.{v} p lam) (j : J)
    (x : directSumObj M) : (directSumπ M j).hom x = x j := by rfl

/-- Application of the `j`-th direct-sum inclusion `directSumι M j`. -/
@[grind =] theorem hom_directSumι_apply {J : Type} [DecidableEq J]
    (M : J → GradedMod.{v} p lam) (j : J) (x : M j) :
    (directSumι M j).hom x = DirectSum.lof (WeightedCoordAlg p lam) J (fun i ↦ M i) j x := by rfl

/-- Projection after inclusion on the same summand index is the identity. -/
@[simp, grind =] theorem directSumι_comp_directSumπ_same {J : Type} [DecidableEq J]
    (M : J → GradedMod.{v} p lam) (j : J) :
    directSumι M j ≫ directSumπ M j = 𝟙 (M j) :=
  Hom.ext <| LinearMap.ext fun x ↦ by
    rw [hom_comp, LinearMap.comp_apply, hom_directSumπ_apply, hom_directSumι_apply, hom_id,
      LinearMap.id_apply]
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]

/-- Inclusion followed by projection on distinct summand indices is `0`. -/
theorem directSumι_comp_directSumπ_of_ne {J : Type} [DecidableEq J]
    (M : J → GradedMod.{v} p lam) {i j : J} (hij : i ≠ j) :
    directSumι M i ≫ directSumπ M j = 0 :=
  Hom.ext <| LinearMap.ext fun x ↦ by
    rw [hom_comp, LinearMap.comp_apply, hom_directSumπ_apply, hom_directSumι_apply, hom_zero,
      LinearMap.zero_apply, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hij.symm]

/-- Completeness identity `∑ j, directSumπ M j ≫ directSumι M j = 𝟙 (directSumObj M)` for finite
families. -/
theorem sum_directSumπ_comp_directSumι {J : Type} [Fintype J] [DecidableEq J]
    (M : J → GradedMod.{v} p lam) :
    (∑ j : J, directSumπ M j ≫ directSumι M j) = 𝟙 (directSumObj M) := by
  refine Hom.ext <| LinearMap.ext fun x ↦ DFinsupp.ext fun i ↦ ?_
  have hhom : (∑ j : J, directSumπ M j ≫ directSumι M j).hom =
      ∑ j : J, (directSumπ M j ≫ directSumι M j).hom := map_sum
    (⟨⟨Hom.hom, rfl⟩, fun _ _ ↦ rfl⟩ : (directSumObj M ⟶ directSumObj M) →+ _) _ _
  rw [hhom, LinearMap.sum_apply, DFinsupp.finsetSum_apply, hom_id, LinearMap.id_apply]
  rw [Finset.sum_eq_single i]
  · rw [hom_comp, LinearMap.comp_apply, hom_directSumι_apply, hom_directSumπ_apply]
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · intro j _ hji
    rw [hom_comp, LinearMap.comp_apply, hom_directSumι_apply, hom_directSumπ_apply,
      DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private def productFanIsLimit {J : Type} [Finite J] (M : J → GradedMod.{v} p lam) :
    IsLimit (Fan.mk (directSumObj M) (directSumπ M)) :=
  let _ := Fintype.ofFinite J
  Fan.IsLimit.mk (Fan.mk (directSumObj M) (directSumπ M))
    (fun s ↦ ofHom (N := directSumObj M)
      ((DirectSum.linearEquivFunOnFintype (WeightedCoordAlg p lam) J
          fun j ↦ M j).symm.toLinearMap ∘ₗ
        LinearMap.pi fun j ↦ Hom.hom (s.proj j))
      (TauCeti.LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
        rw [add_zero, TauCeti.InternalGrading.directSum_piece,
          TauCeti.InternalGrading.mem_directSumPiece_iff]
        exact fun j ↦ map_mem (s.proj j) hx))
    (fun _ _ ↦ rfl)
    fun _ _ hm ↦ Hom.ext <| LinearMap.ext fun x ↦ DFinsupp.ext fun j ↦
      LinearMap.congr_fun (congrArg Hom.hom (hm j)) x

/-- Existence of finite products in `GradedMod p lam`. -/
instance instHasProduct {J : Type} [Finite J] (M : J → GradedMod.{v} p lam) : HasProduct M :=
  HasLimit.mk ⟨_, productFanIsLimit M⟩

/-- Finite products exist in `GradedMod p lam`. -/
instance instHasFiniteProducts : HasFiniteProducts (GradedMod.{v} p lam) :=
  ⟨fun _ ↦ ⟨fun _ ↦ hasLimit_of_iso Discrete.natIsoFunctor.symm⟩⟩

/-- The forgetful functor `toModuleCat p lam` reflects isomorphisms. -/
instance instReflectsIsomorphismsToModuleCat : (toModuleCat.{v} p lam).ReflectsIsomorphisms where
  reflects {M N} f _ := by
    let e := (asIso ((toModuleCat.{v} p lam).map f)).toLinearEquiv
    have he : TauCeti.LinearMap.IsHomogeneous e.toLinearMap M.grading.piece N.grading.piece 0 :=
      f.isHomogeneous
    exact ⟨ofHom e.symm.toLinearMap (TauCeti.LinearMap.IsHomogeneous.linearEquiv_symm he),
      Hom.ext <| LinearMap.ext fun x ↦ e.symm_apply_apply x,
      Hom.ext <| LinearMap.ext fun x ↦ e.apply_symm_apply x⟩

/-- Every coimage-image comparison morphism in `GradedMod p lam` is an isomorphism. -/
instance instIsIsoCoimageImageComparison {M N : GradedMod.{v} p lam} (f : M ⟶ N) :
    IsIso (Abelian.coimageImageComparison f) := by
  have := IsIso.of_isIso_fac_right
    (Abelian.PreservesCoimage.hom_coimageImageComparison (toModuleCat.{v} p lam) f).symm
  exact isIso_of_reflects_iso _ (toModuleCat.{v} p lam)

/-- `GradedMod p lam` is an abelian category. -/
instance instAbelian : Abelian (GradedMod.{v} p lam) :=
  Abelian.ofCoimageImageComparisonIsIso

end GradedMod

/-- Shifted homogeneous piece family $S(\mathbf{p}, \boldsymbol{\lambda})(\vec{y})_{\vec{w}} =
S(\mathbf{p}, \boldsymbol{\lambda})_{\vec{y} + \vec{w}}$ of the rank-one free
$\mathbb{L}(\mathbf{p})$-graded module $S(\mathbf{p}, \boldsymbol{\lambda})(\vec{y})$. -/
@[expose]
def shiftedPiece (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (y w : StringGroup p) :
    Submodule k (WeightedCoordAlg p lam) :=
  piece p lam (y + w)

/-- Definitional unfolding of `shiftedPiece`. -/
theorem shiftedPiece_def (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (y w : StringGroup p) :
    shiftedPiece p lam y w = piece p lam (y + w) := by rfl

/-- Membership characterization for `shiftedPiece p lam y w`. -/
@[simp, grind =] theorem mem_shiftedPiece_iff (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (y w : StringGroup p) (m : WeightedCoordAlg p lam) :
    m ∈ shiftedPiece p lam y w ↔ m ∈ piece p lam (y + w) := by rfl

/-- `shiftedPiece p lam y` is an internal `StringGroup p`-grading on `WeightedCoordAlg p lam`. -/
theorem isInternal_shiftedPiece (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (y : StringGroup p) :
    DirectSum.IsInternal (shiftedPiece p lam y) := by
  have hfun : shiftedPiece p lam y =
      ((TauCeti.InternalGrading.ofDecomposition (piece p lam)).shift y).piece := by
    funext w
    rw [TauCeti.InternalGrading.shift_piece, TauCeti.InternalGrading.ofDecomposition_piece,
      shiftedPiece_def]
    exact congrArg (piece p lam) (add_comm y w)
  rw [hfun]
  exact ((TauCeti.InternalGrading.ofDecomposition (piece p lam)).shift y).isInternal

/-- Compatible graded `WeightedCoordAlg p lam`-action on `shiftedPiece p lam y`. -/
instance instGradedSMulShiftedPiece (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (y : StringGroup p) : SetLike.GradedSMul (piece p lam) (shiftedPiece p lam y) where
  smul_mem {u w} _ _ ha hm := by
    rw [mem_shiftedPiece_iff] at hm ⊢
    rw [vadd_eq_add, show y + (u + w) = u + (y + w) by abel]
    exact mul_mem_piece p lam ha hm

/-- Internal `StringGroup p`-grading on `WeightedCoordAlg p lam` given by `shiftedPiece p lam y`. -/
@[expose]
def shiftedInternalGrading (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (y : StringGroup p) :
    TauCeti.InternalGrading k (WeightedCoordAlg p lam) (StringGroup p) :=
  ⟨shiftedPiece p lam y, isInternal_shiftedPiece p lam y⟩

/-- Homogeneous piece of `shiftedInternalGrading p lam y` at degree `w`. -/
@[simp, grind =] theorem shiftedInternalGrading_piece (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (y w : StringGroup p) :
    (shiftedInternalGrading p lam y).piece w = piece p lam (y + w) := by rfl

/-- Shifted rank-one free $\mathbb{L}(\mathbf{p})$-graded module
$S(\mathbf{p}, \boldsymbol{\lambda})(\vec{y}) \in \mathrm{Gr}_{\mathbb{L}(\mathbf{p})}(S(\mathbf{p},
\boldsymbol{\lambda}))$ with homogeneous components
$S(\mathbf{p}, \boldsymbol{\lambda})(\vec{y})_{\vec{w}} =
S(\mathbf{p}, \boldsymbol{\lambda})_{\vec{y} + \vec{w}}$. -/
abbrev lineObj (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (y : StringGroup p) :
    GradedMod.{u} p lam where
  carrier := WeightedCoordAlg p lam
  grading := shiftedInternalGrading p lam y
  gradedSMul := instGradedSMulShiftedPiece p lam y

/-- Homogeneous piece of `lineObj p lam y` at degree `w`. -/
@[grind =] theorem lineObj_grading_piece (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (y w : StringGroup p) : (lineObj p lam y).grading.piece w = piece p lam (y + w) := by rfl

/-- Left multiplication $\mu_s(m) = s \cdot m$ by
$s \in S(\mathbf{p}, \boldsymbol{\lambda})_{\vec{z} - \vec{y}}$ as a morphism
`lineObj p lam y ⟶ lineObj p lam z` in `GradedMod p lam`. -/
def mulLineHom (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (y z : StringGroup p)
    (s : piece p lam (z - y)) : lineObj p lam y ⟶ lineObj p lam z :=
  GradedMod.ofHom
    { toFun := fun m ↦ (s : WeightedCoordAlg p lam) * m
      map_add' := mul_add (s : WeightedCoordAlg p lam)
      map_smul' := fun a m ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact mul_left_comm (s : WeightedCoordAlg p lam) a m }
    (TauCeti.LinearMap.isHomogeneous_def.2 fun w m hm ↦ by
      rw [add_zero, lineObj_grading_piece]
      rw [lineObj_grading_piece] at hm
      have hmul := mul_mem_piece p lam s.2 hm
      change (s : WeightedCoordAlg p lam) * m ∈ piece p lam (z + w)
      rwa [show (z - y) + (y + w) = z + w by abel] at hmul)

/-- Underlying linear map of `mulLineHom p lam y z s` is left multiplication by `s`. -/
@[simp, grind =] theorem hom_mulLineHom (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (y z : StringGroup p) (s : piece p lam (z - y)) :
    (mulLineHom p lam y z s).hom =
      LinearMap.mulLeft (WeightedCoordAlg p lam) (s : WeightedCoordAlg p lam) :=
  LinearMap.ext fun _ ↦ rfl

/-- Action of `mulLineHom p lam y z s` on `m : WeightedCoordAlg p lam`. -/
@[grind =] theorem hom_mulLineHom_apply (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (y z : StringGroup p) (s : piece p lam (z - y)) (m : WeightedCoordAlg p lam) :
    (mulLineHom p lam y z s).hom m = (s : WeightedCoordAlg p lam) * m := by rfl

/-- Left multiplication by `1` induces the identity morphism on `lineObj p lam y`. -/
@[simp, grind =] theorem mulLineHom_one (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (y : StringGroup p) :
    mulLineHom p lam y y ⟨1, by rw [sub_self]; exact one_mem_piece_zero p lam⟩ =
      𝟙 (lineObj p lam y) :=
  GradedMod.Hom.ext (LinearMap.ext fun m ↦ one_mul m)

/-- Categorical composition of multiplication morphisms satisfies
$\mu_s \gg \mu_t = \mu_{t s}$ (i.e. $\mu_t \circ \mu_s = \mu_{t s}$). -/
@[simp, grind =] theorem mulLineHom_comp (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    {x y z : StringGroup p} (s : piece p lam (y - x)) (t : piece p lam (z - y)) :
    mulLineHom p lam x y s ≫ mulLineHom p lam y z t =
      mulLineHom p lam x z ⟨(t : WeightedCoordAlg p lam) * (s : WeightedCoordAlg p lam), by
        have h := mul_mem_piece p lam t.2 s.2
        rwa [show (z - y) + (y - x) = z - x by abel] at h⟩ :=
  GradedMod.Hom.ext (LinearMap.ext fun m ↦
    (mul_assoc (t : WeightedCoordAlg p lam) (s : WeightedCoordAlg p lam) m).symm)

/-- **Proposition (Line bundle Hom isomorphism)**: evaluation at $1 \in S(\mathbf{p},
\boldsymbol{\lambda})_0 = S(\mathbf{p}, \boldsymbol{\lambda})(\vec{y})_{-\vec{y}}$ defines a
$k$-module isomorphism $\mathrm{ev}_{\vec{y}, \vec{z}} :
\mathrm{Hom}_{\mathrm{Gr}_{\mathbb{L}(\mathbf{p})}}(S(\vec{y}), S(\vec{z})) \xrightarrow{\sim}
S(\mathbf{p}, \boldsymbol{\lambda})_{\vec{z} - \vec{y}}$ with inverse `mulLineHom`. -/
def lineHomLinearEquiv (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (y z : StringGroup p) : (lineObj p lam y ⟶ lineObj p lam z) ≃ₗ[k] piece p lam (z - y) where
  toFun f :=
    ⟨f.hom 1, by
      have h1 : (1 : WeightedCoordAlg p lam) ∈ (lineObj p lam y).grading.piece (-y) := by
        rw [lineObj_grading_piece, add_neg_cancel]; exact one_mem_piece_zero p lam
      have hf := GradedMod.map_mem f h1
      rwa [lineObj_grading_piece, ← sub_eq_add_neg] at hf⟩
  invFun := mulLineHom p lam y z
  left_inv f := GradedMod.Hom.ext <| LinearMap.ext fun m ↦ by
    change f.hom 1 * m = f.hom m
    rw [mul_comm, ← smul_eq_mul, ← f.hom.map_smul, smul_eq_mul, mul_one]
  right_inv s := Subtype.ext (mul_one (s : WeightedCoordAlg p lam))
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Underlying value of `lineHomLinearEquiv p lam y z f` in `WeightedCoordAlg p lam`. -/
@[simp, grind =] theorem coe_lineHomLinearEquiv_apply (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) (y z : StringGroup p) (f : lineObj p lam y ⟶ lineObj p lam z) :
    (lineHomLinearEquiv p lam y z f : WeightedCoordAlg p lam) = f.hom 1 := by rfl

/-- Inverse evaluation of `lineHomLinearEquiv p lam y z` as `mulLineHom p lam y z`. -/
@[simp, grind =] theorem lineHomLinearEquiv_symm_apply (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) (y z : StringGroup p) (s : piece p lam (z - y)) :
    (lineHomLinearEquiv p lam y z).symm s = mulLineHom p lam y z s := by rfl

/-- `lineHomLinearEquiv` intertwines categorical composition with opposite multiplication. -/
@[grind =] theorem coe_lineHomLinearEquiv_comp (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) {x y z : StringGroup p} (f : lineObj p lam x ⟶ lineObj p lam y)
    (g : lineObj p lam y ⟶ lineObj p lam z) :
    (lineHomLinearEquiv p lam x z (f ≫ g) : WeightedCoordAlg p lam) =
      (lineHomLinearEquiv p lam y z g : WeightedCoordAlg p lam) *
        (lineHomLinearEquiv p lam x y f : WeightedCoordAlg p lam) := by
  change g.hom (f.hom 1) = g.hom 1 * f.hom 1
  rw [mul_comm, ← smul_eq_mul, ← g.hom.map_smul, smul_eq_mul, mul_one]

/-- Whenever `WeightedCoordAlg p lam` is nontrivial, the endomorphism module
`lineObj p lam y ⟶ lineObj p lam y` is nontrivial (`𝟙 (lineObj p lam y) ≠ 0`). -/
theorem nontrivial_lineHom_self (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    [Nontrivial (WeightedCoordAlg p lam)] (y : StringGroup p) :
    Nontrivial (lineObj p lam y ⟶ lineObj p lam y) :=
  ⟨⟨𝟙 (lineObj p lam y), 0, fun h ↦
    one_ne_zero (α := WeightedCoordAlg p lam) <| by
      simpa using LinearMap.congr_fun (congrArg GradedMod.Hom.hom h) (1 : WeightedCoordAlg p lam)⟩⟩

end GradedModAndLineBundles

end WeightedCoordAlg

end AlgebraicGeometry
