module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import PaperLib.NumberTheory.ModularForms.UnitaryGroup
public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.TwistedAutomorphicKernel
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Instances.Matrix

import Mathlib.RingTheory.Bialgebra.GroupLike
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Adelic Algebraic Twists, Galois Automorphisms, and Unitary Transpose-Inverse Involution

For a number field $F$, an affine algebraic $F$-group $G = \mathrm{Spec}(H)$, and a finite
extension $E/F$, this module constructs the continuous adelic and Galois automorphisms feeding
into the twisted trace formula under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Adelic and norm-one automorphisms**: an $F$-bialgebra automorphism $\sigma \in
   \mathrm{Aut}_{\mathrm{Bialg}}(H)$ induces `AutomorphicForm.rationalPointAut`,
   `AutomorphicForm.adelicPointAut`, `AutomorphicForm.archimedeanPointAut`,
   `AutomorphicForm.finiteAdelicPointAut`, `AutomorphicForm.adelicNormOneAut`, and the induced
   homeomorphism `AutomorphicForm.automorphicQuotientTwist` on $[G]$.
2. **Galois twists and Weil restriction**: for $\sigma \in \mathrm{Aut}_F(E)$, constructs
   `AutomorphicForm.galoisPointAut` (characterizing $G(F)$ as Galois fixed points for Galois $E/F$),
   `AutomorphicForm.adeleGaloisPointAut` on $G_E(\mathbb{A}_E)$, and
   `AutomorphicForm.baseChangeAdelicPoint`.
3. **$\mathrm{GL}_n$ Galois and conjugate-transpose-inverse involutions**: constructs
   `AutomorphicForm.glGaloisAut`, `AutomorphicForm.glAdelicGaloisAut`, and
   `AutomorphicForm.glStarTransposeInvAut` ($\theta(g) = (g^{-1})^{\mathrm{H}}$), proving that the
   $\theta$-twisted centralizer of $1$ equals `UnitarySimilitude.U 1`, plus a non-abelian
   $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ twisted-kernel separation witness.
-/

public section
noncomputable section

open IsDedekindDomain NumberField Topology WithConv
open scoped BigOperators NNReal Pointwise TensorProduct

namespace AutomorphicForm

universe u v w

/-! ### 1. Adelic Algebraic Group Automorphisms -/

section RationalPointAut
variable (F : Type u) [Field F] (H : Type v) [CommRing H] [HopfAlgebra F H]

/-- Group automorphism on rational points $G(F)$ induced by an $F$-bialgebra automorphism
$\sigma \in \mathrm{Aut}_{\mathrm{Bialg}}(H)$. -/
def rationalPointAut (σ : H ≃ₐc[F] H) :
    WithConv (H →ₐ[F] F) ≃* WithConv (H →ₐ[F] F) :=
  BialgEquiv.mapDomainMulEquiv σ

/-- Evaluation of `AutomorphicForm.rationalPointAut` on coordinate elements. -/
@[simp]
theorem rationalPointAut_ofConv_apply (σ : H ≃ₐc[F] H)
    (γ : WithConv (H →ₐ[F] F)) (h : H) :
    (rationalPointAut F H σ γ).ofConv h = γ.ofConv (σ h) := by
  rw [rationalPointAut, BialgEquiv.mapDomainMulEquiv_apply, BialgHom.mapDomain_apply]
  rfl

/-- Evaluation of the inverse of `AutomorphicForm.rationalPointAut`. -/
@[simp]
theorem symm_rationalPointAut_apply (σ : H ≃ₐc[F] H) (γ : WithConv (H →ₐ[F] F)) :
    (rationalPointAut F H σ).symm γ = rationalPointAut F H σ.symm γ := by
  apply WithConv.ext
  ext h
  rw [rationalPointAut, BialgEquiv.mapDomainMulEquiv_symm_apply, BialgHom.mapDomain_apply,
    rationalPointAut_ofConv_apply]
  rfl

end RationalPointAut

section AdelicAutomorphisms
variable (F : Type u) [Field F] [NumberField F] (H : Type v) [CommRing H] [HopfAlgebra F H]

omit [NumberField F] in
private def mapGroupLikeOfBialgEquiv (σ : H ≃ₐc[F] H) : GroupLike F H ≃* GroupLike F H where
  toFun χ := ⟨σ χ.1, by
    refine ⟨?_, ?_⟩
    · exact (CoalgHomClass.counit_comp_apply (σ : H →ₐc[F] H) χ.1).trans χ.2.1
    · exact (CoalgHomClass.map_comp_comul_apply (σ : H →ₐc[F] H) χ.1).symm.trans
        (by rw [χ.2.2]; simp)⟩
  invFun χ := ⟨σ.symm χ.1, by
    refine ⟨?_, ?_⟩
    · exact (CoalgHomClass.counit_comp_apply (σ.symm : H →ₐc[F] H) χ.1).trans χ.2.1
    · exact (CoalgHomClass.map_comp_comul_apply (σ.symm : H →ₐc[F] H) χ.1).symm.trans
        (by rw [χ.2.2]; simp)⟩
  left_inv χ := by ext; exact σ.symm_apply_apply χ.1
  right_inv χ := by ext; exact σ.apply_symm_apply χ.1
  map_mul' χ₁ χ₂ := by ext; exact map_mul σ χ₁.1 χ₂.1

private def characterIdeleHom (χ : GroupLike F H) :
    WithConv (H →ₐ[F] AdeleRing (𝓞 F) F) →* IdeleGroup (𝓞 F) F where
  toFun g := Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)
  map_one' := by
    apply Units.ext
    simp [GroupLike.toUnits]
  map_mul' g₁ g₂ := by
    apply Units.ext
    change (g₁ * g₂).ofConv χ.1 = g₁.ofConv χ.1 * g₂.ofConv χ.1
    rw [AlgHom.convMul_apply, χ.2.2]
    simp

private def characterNormHom (χ : GroupLike F H) :
    WithConv (H →ₐ[F] AdeleRing (𝓞 F) F) →* ℝ≥0ˣ :=
  TauCeti.GlobalNumberFields.ideleNorm.comp (characterIdeleHom F H χ)

/-- Continuous group automorphism on adelic points $G(\mathbb{A}_F)$ induced by $\sigma$. -/
def adelicPointAut (σ : H ≃ₐc[F] H) :
    TauCeti.ContinuousAut (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) where
  toMulEquiv := BialgEquiv.mapDomainMulEquiv σ
  continuous_toFun := by
    have heq : (BialgEquiv.mapDomainMulEquiv (A := AdeleRing (𝓞 F) F) σ :
        WithConv (H →ₐ[F] AdeleRing (𝓞 F) F) →
          WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) =
        BialgHom.mapDomain (σ : H →ₐc[F] H) :=
      funext fun g ↦ BialgEquiv.mapDomainMulEquiv_apply σ g
    change Continuous (BialgEquiv.mapDomainMulEquiv (A := AdeleRing (𝓞 F) F) σ)
    rw [heq]
    exact BialgHom.continuous_mapDomain (σ : H →ₐc[F] H)
  continuous_invFun := by
    have heq : ((BialgEquiv.mapDomainMulEquiv (A := AdeleRing (𝓞 F) F) σ).symm :
        WithConv (H →ₐ[F] AdeleRing (𝓞 F) F) →
          WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) =
        BialgHom.mapDomain (σ.symm : H →ₐc[F] H) :=
      funext fun g ↦ BialgEquiv.mapDomainMulEquiv_symm_apply σ g
    change Continuous (BialgEquiv.mapDomainMulEquiv (A := AdeleRing (𝓞 F) F) σ).symm
    rw [heq]
    exact BialgHom.continuous_mapDomain (σ.symm : H →ₐc[F] H)

/-- Evaluation of `AutomorphicForm.adelicPointAut` on coordinate elements. -/
@[simp]
theorem adelicPointAut_ofConv_apply (σ : H ≃ₐc[F] H)
    (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) (h : H) :
    (adelicPointAut F H σ g).ofConv h = g.ofConv (σ h) := by
  change (BialgEquiv.mapDomainMulEquiv σ g).ofConv h = _
  rw [BialgEquiv.mapDomainMulEquiv_apply, BialgHom.mapDomain_apply]
  rfl

/-- Evaluation of the inverse of `AutomorphicForm.adelicPointAut`. -/
@[simp]
theorem symm_adelicPointAut_apply (σ : H ≃ₐc[F] H)
    (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) :
    (adelicPointAut F H σ).symm g = adelicPointAut F H σ.symm g := by
  apply WithConv.ext
  ext h
  change (BialgEquiv.mapDomainMulEquiv σ |>.symm g).ofConv h = _
  rw [BialgEquiv.mapDomainMulEquiv_symm_apply, BialgHom.mapDomain_apply,
    adelicPointAut_ofConv_apply]
  rfl

/-- Continuous group automorphism on archimedean points $G(F_\infty)$ induced by $\sigma$. -/
def archimedeanPointAut (σ : H ≃ₐc[F] H) :
    TauCeti.ContinuousAut (WithConv (H →ₐ[F] InfiniteAdeleRing F)) where
  toMulEquiv := BialgEquiv.mapDomainMulEquiv σ
  continuous_toFun := by
    have heq : (BialgEquiv.mapDomainMulEquiv (A := InfiniteAdeleRing F) σ :
        WithConv (H →ₐ[F] InfiniteAdeleRing F) →
          WithConv (H →ₐ[F] InfiniteAdeleRing F)) =
        BialgHom.mapDomain (σ : H →ₐc[F] H) :=
      funext fun g ↦ BialgEquiv.mapDomainMulEquiv_apply σ g
    change Continuous (BialgEquiv.mapDomainMulEquiv (A := InfiniteAdeleRing F) σ)
    rw [heq]
    exact BialgHom.continuous_mapDomain (σ : H →ₐc[F] H)
  continuous_invFun := by
    have heq : ((BialgEquiv.mapDomainMulEquiv (A := InfiniteAdeleRing F) σ).symm :
        WithConv (H →ₐ[F] InfiniteAdeleRing F) →
          WithConv (H →ₐ[F] InfiniteAdeleRing F)) =
        BialgHom.mapDomain (σ.symm : H →ₐc[F] H) :=
      funext fun g ↦ BialgEquiv.mapDomainMulEquiv_symm_apply σ g
    change Continuous (BialgEquiv.mapDomainMulEquiv (A := InfiniteAdeleRing F) σ).symm
    rw [heq]
    exact BialgHom.continuous_mapDomain (σ.symm : H →ₐc[F] H)

omit [NumberField F] in
/-- Evaluation of `AutomorphicForm.archimedeanPointAut` on coordinate elements. -/
@[simp]
theorem archimedeanPointAut_ofConv_apply (σ : H ≃ₐc[F] H)
    (g : WithConv (H →ₐ[F] InfiniteAdeleRing F)) (h : H) :
    (archimedeanPointAut F H σ g).ofConv h = g.ofConv (σ h) := by
  change (BialgEquiv.mapDomainMulEquiv σ g).ofConv h = _
  rw [BialgEquiv.mapDomainMulEquiv_apply, BialgHom.mapDomain_apply]
  rfl

omit [NumberField F] in
/-- Evaluation of the inverse of `AutomorphicForm.archimedeanPointAut`. -/
@[simp]
theorem symm_archimedeanPointAut_apply (σ : H ≃ₐc[F] H)
    (g : WithConv (H →ₐ[F] InfiniteAdeleRing F)) :
    (archimedeanPointAut F H σ).symm g = archimedeanPointAut F H σ.symm g := by
  apply WithConv.ext
  apply AlgHom.ext
  intro h
  change (BialgEquiv.mapDomainMulEquiv σ |>.symm g).ofConv h = _
  rw [BialgEquiv.mapDomainMulEquiv_symm_apply, BialgHom.mapDomain_apply,
    archimedeanPointAut_ofConv_apply]
  rfl

/-- Continuous group automorphism on finite-adelic points $G(\mathbb{A}_{F,f})$ induced by
$\sigma$. -/
def finiteAdelicPointAut (σ : H ≃ₐc[F] H) :
    TauCeti.ContinuousAut (WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)) where
  toMulEquiv := BialgEquiv.mapDomainMulEquiv σ
  continuous_toFun := by
    have heq : (BialgEquiv.mapDomainMulEquiv σ :
        WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F) →
          WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)) =
        BialgHom.mapDomain (σ : H →ₐc[F] H) :=
      funext fun g ↦ BialgEquiv.mapDomainMulEquiv_apply σ g
    change Continuous (BialgEquiv.mapDomainMulEquiv σ :
      WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F) →
        WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))
    rw [heq]
    exact BialgHom.continuous_mapDomain (σ : H →ₐc[F] H)
  continuous_invFun := by
    have heq : ((BialgEquiv.mapDomainMulEquiv σ).symm :
        WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F) →
          WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)) =
        BialgHom.mapDomain (σ.symm : H →ₐc[F] H) :=
      funext fun g ↦ BialgEquiv.mapDomainMulEquiv_symm_apply σ g
    change Continuous ((BialgEquiv.mapDomainMulEquiv σ).symm :
      WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F) →
        WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F))
    rw [heq]
    exact BialgHom.continuous_mapDomain (σ.symm : H →ₐc[F] H)

/-- Evaluation of `AutomorphicForm.finiteAdelicPointAut` on coordinate elements. -/
@[simp]
theorem finiteAdelicPointAut_ofConv_apply (σ : H ≃ₐc[F] H)
    (g : WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)) (h : H) :
    (finiteAdelicPointAut F H σ g).ofConv h = g.ofConv (σ h) := by
  change (BialgEquiv.mapDomainMulEquiv σ g).ofConv h = _
  rw [BialgEquiv.mapDomainMulEquiv_apply, BialgHom.mapDomain_apply]
  rfl

/-- Evaluation of the inverse of `AutomorphicForm.finiteAdelicPointAut`. -/
@[simp]
theorem symm_finiteAdelicPointAut_apply (σ : H ≃ₐc[F] H)
    (g : WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 F) F)) :
    (finiteAdelicPointAut F H σ).symm g = finiteAdelicPointAut F H σ.symm g := by
  apply WithConv.ext
  apply AlgHom.ext
  intro h
  change (BialgEquiv.mapDomainMulEquiv σ |>.symm g).ofConv h = _
  rw [BialgEquiv.mapDomainMulEquiv_symm_apply, BialgHom.mapDomain_apply,
    finiteAdelicPointAut_ofConv_apply]
  rfl

/-- Compatibility of `adelicPointAut` with the diagonal embedding
$G(F) \to G(\mathbb{A}_F)$. -/
theorem adelicPointAut_adelicDiagHom (σ : H ≃ₐc[F] H) (γ : WithConv (H →ₐ[F] F)) :
    adelicPointAut F H σ
        (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F)) γ) =
      AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))
        (rationalPointAut F H σ γ) := by
  apply WithConv.ext
  ext h
  simp [adelicPointAut_ofConv_apply, AlgHom.mapValue_apply, rationalPointAut_ofConv_apply]

/-- The rational point subgroup $G(F) \le G(\mathbb{A}_F)$ is stabilized by `adelicPointAut`. -/
theorem map_principalAdelicSubgroup_adelicPointAut (σ : H ≃ₐc[F] H) :
    (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))).range.map
      ((adelicPointAut F H σ :
          WithConv (H →ₐ[F] AdeleRing (𝓞 F) F) ≃*
            WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) :
          WithConv (H →ₐ[F] AdeleRing (𝓞 F) F) →*
            WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) =
      (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))).range := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨x, ⟨γ, rfl⟩, rfl⟩
    exact ⟨rationalPointAut F H σ γ, (adelicPointAut_adelicDiagHom F H σ γ).symm⟩
  · rintro ⟨γ, rfl⟩
    refine ⟨AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))
      (rationalPointAut F H σ.symm γ), ⟨_, rfl⟩, ?_⟩
    change adelicPointAut F H σ
        (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))
          (rationalPointAut F H σ.symm γ)) =
      AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F)) γ
    rw [adelicPointAut_adelicDiagHom]
    congr 1
    apply WithConv.ext
    ext h
    simp [rationalPointAut_ofConv_apply]

/-- The character-norm-one condition on $G(\mathbb{A}_F)$ is invariant under
`adelicPointAut`. -/
theorem forall_ideleNorm_adelicPointAut_iff (σ : H ≃ₐc[F] H)
    (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) :
    (∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map (adelicPointAut F H σ g).ofConv.toMonoidHom
        (GroupLike.toUnits F χ)) = 1) ↔
    (∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1) := by
  have hcomp : ∀ (χ : GroupLike F H) (x : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)),
      characterNormHom F H χ (adelicPointAut F H σ x) =
        characterNormHom F H (mapGroupLikeOfBialgEquiv F H σ χ) x := by
    intro χ x
    refine congrArg (TauCeti.GlobalNumberFields.ideleNorm (K := F)) ?_
    apply Units.ext
    change (adelicPointAut F H σ x).ofConv χ.1 = x.ofConv (σ χ.1)
    exact adelicPointAut_ofConv_apply F H σ x χ.1
  change (∀ χ : GroupLike F H, characterNormHom F H χ (adelicPointAut F H σ g) = 1) ↔
    ∀ χ : GroupLike F H, characterNormHom F H χ g = 1
  constructor
  · intro hg χ
    have hinv := hg (mapGroupLikeOfBialgEquiv F H σ.symm χ)
    rw [hcomp] at hinv
    have heq : mapGroupLikeOfBialgEquiv F H σ
        (mapGroupLikeOfBialgEquiv F H σ.symm χ) = χ := by
      ext
      simp [mapGroupLikeOfBialgEquiv]
    rwa [heq] at hinv
  · intro hg χ
    rw [hcomp]
    exact hg _

/-- The character-norm-one condition cuts out a subgroup of $G(\mathbb{A}_F)$, establishing
joint satisfiability of the norm-one characterization. -/
theorem exists_subgroup_forall_ideleNorm_eq_one :
    ∃ G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)),
      ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
        (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1 :=
  ⟨⨅ χ : GroupLike F H, (characterNormHom F H χ).ker, fun g ↦ by
    simp [characterNormHom, characterIdeleHom]⟩

/-- `adelicPointAut` preserves any subgroup $G_1 \le G(\mathbb{A}_F)$ satisfying the
character-norm-one characterization. -/
theorem adelicPointAut_mem_normOneSubgroup_iff
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)))
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1)
    (σ : H ≃ₐc[F] H) (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) :
    adelicPointAut F H σ g ∈ G₁ ↔ g ∈ G₁ := by
  rw [hG₁, hG₁]
  exact forall_ideleNorm_adelicPointAut_iff F H σ g

/-- Any subgroup $G_1 \le G(\mathbb{A}_F)$ satisfying the character-norm-one characterization is
stabilized by `adelicPointAut`. -/
theorem map_normOneSubgroup_adelicPointAut
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)))
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1)
    (σ : H ≃ₐc[F] H) :
    G₁.map ((adelicPointAut F H σ :
        WithConv (H →ₐ[F] AdeleRing (𝓞 F) F) ≃*
          WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) :
        WithConv (H →ₐ[F] AdeleRing (𝓞 F) F) →*
          WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) = G₁ := by
  ext g
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (adelicPointAut_mem_normOneSubgroup_iff F H G₁ hG₁ σ x).mpr hx
  · intro hg
    refine ⟨(adelicPointAut F H σ).symm g, ?_, (adelicPointAut F H σ).apply_symm_apply g⟩
    rw [← adelicPointAut_mem_normOneSubgroup_iff F H G₁ hG₁ σ]
    rwa [(adelicPointAut F H σ).apply_symm_apply]

/-- Induced continuous automorphism of any norm-one subgroup $G_1 \le G(\mathbb{A}_F)$
satisfying the character-norm-one characterization. -/
def adelicNormOneAut
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)))
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1)
    (σ : H ≃ₐc[F] H) :
    TauCeti.ContinuousAut G₁ where
  toFun g := ⟨adelicPointAut F H σ g.1,
    (adelicPointAut_mem_normOneSubgroup_iff F H G₁ hG₁ σ g.1).mpr g.2⟩
  invFun g := ⟨(adelicPointAut F H σ).symm g.1,
    (adelicPointAut_mem_normOneSubgroup_iff F H G₁ hG₁ σ _).mp (by
      rw [(adelicPointAut F H σ).apply_symm_apply]
      exact g.2)⟩
  left_inv g := Subtype.ext ((adelicPointAut F H σ).symm_apply_apply g.1)
  right_inv g := Subtype.ext ((adelicPointAut F H σ).apply_symm_apply g.1)
  map_mul' g₁ g₂ := Subtype.ext (map_mul (adelicPointAut F H σ) g₁.1 g₂.1)
  continuous_toFun :=
    (adelicPointAut F H σ).continuous.comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun :=
    (adelicPointAut F H σ).symm.continuous.comp continuous_subtype_val |>.subtype_mk _

/-- Coercion formula for `AutomorphicForm.adelicNormOneAut`. -/
@[simp]
theorem coe_adelicNormOneAut_apply
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)))
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1)
    (σ : H ≃ₐc[F] H) (g : G₁) :
    (adelicNormOneAut F H G₁ hG₁ σ g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) =
      adelicPointAut F H σ g.1 := by rfl

/-- Inverse evaluation of `AutomorphicForm.adelicNormOneAut`. -/
@[simp]
theorem symm_adelicNormOneAut_apply
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)))
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1)
    (σ : H ≃ₐc[F] H) (g : G₁) :
    (adelicNormOneAut F H G₁ hG₁ σ).symm g = adelicNormOneAut F H G₁ hG₁ σ.symm g :=
  Subtype.ext (symm_adelicPointAut_apply F H σ g.1)

/-- Coercion formula for the inverse of `AutomorphicForm.adelicNormOneAut`. -/
theorem coe_adelicNormOneAut_symm_apply
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)))
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1)
    (σ : H ≃ₐc[F] H) (g : G₁) :
    ((adelicNormOneAut F H G₁ hG₁ σ).symm g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) =
      adelicPointAut F H σ.symm g.1 := by
  rw [symm_adelicNormOneAut_apply, coe_adelicNormOneAut_apply]

/-- Induced homeomorphism of the automorphic quotient $[G] = G(F) \backslash G(\mathbb{A}_F)$
attached to $\sigma$. -/
def automorphicQuotientTwist (σ : H ≃ₐc[F] H) :
    RightCosetQuotient (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))).range ≃ₜ
      RightCosetQuotient
        (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))).range where
  toFun := Quotient.map' (adelicPointAut F H σ) fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    have hmem : (adelicPointAut F H σ) (b * a⁻¹) ∈
        (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))).range := by
      rw [← map_principalAdelicSubgroup_adelicPointAut F H σ]
      exact ⟨b * a⁻¹, hab, rfl⟩
    simpa [map_mul, map_inv] using hmem
  invFun := Quotient.map' (adelicPointAut F H σ).symm fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    obtain ⟨γ, hγ⟩ := hab
    refine ⟨rationalPointAut F H σ.symm γ, ?_⟩
    rw [← map_inv, ← map_mul, ← hγ, symm_adelicPointAut_apply, adelicPointAut_adelicDiagHom]
  left_inv q := Quotient.inductionOn q fun g ↦ by
    apply Quotient.sound
    change (QuotientGroup.rightRel
      (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))).range).r _ g
    rw [QuotientGroup.rightRel_apply, (adelicPointAut F H σ).symm_apply_apply, mul_inv_cancel]
    exact one_mem _
  right_inv q := Quotient.inductionOn q fun g ↦ by
    apply Quotient.sound
    change (QuotientGroup.rightRel
      (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))).range).r _ g
    rw [QuotientGroup.rightRel_apply, (adelicPointAut F H σ).apply_symm_apply, mul_inv_cancel]
    exact one_mem _
  continuous_toFun :=
    (continuous_quotient_mk'.comp (adelicPointAut F H σ).continuous).quotient_lift _
  continuous_invFun :=
    (continuous_quotient_mk'.comp (adelicPointAut F H σ).symm.continuous).quotient_lift _

/-- Quotient coset evaluation of `AutomorphicForm.automorphicQuotientTwist`. -/
@[simp]
theorem automorphicQuotientTwist_mk (σ : H ≃ₐc[F] H)
    (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) :
    automorphicQuotientTwist F H σ (Quotient.mk _ g) =
      Quotient.mk _ (adelicPointAut F H σ g) := by rfl

/-- Inverse quotient coset evaluation of `AutomorphicForm.automorphicQuotientTwist`. -/
@[simp]
theorem automorphicQuotientTwist_symm_mk (σ : H ≃ₐc[F] H)
    (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) :
    (automorphicQuotientTwist F H σ).symm (Quotient.mk _ g) =
      Quotient.mk _ (adelicPointAut F H σ.symm g) := by
  change Quotient.mk _ ((adelicPointAut F H σ).symm g) = _
  rw [symm_adelicPointAut_apply]

/-- The rational point subgroup $G(F) \le G(\mathbb{A}_F)$ is contained in any norm-one subgroup
$G_1 \le G(\mathbb{A}_F)$ by Artin's product formula `ideleNorm_unitEmbedding`. -/
theorem principalAdelicSubgroup_le_of_forall_ideleNorm_eq_one
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)))
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1) :
    (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))).range ≤ G₁ := by
  rintro _ ⟨γ, rfl⟩
  rw [hG₁]
  intro χ
  let u : Fˣ := Units.map γ.ofConv.toMonoidHom (GroupLike.toUnits F χ)
  have heq : Units.map (AlgHom.mapValue (H := H)
      (Algebra.ofId F (AdeleRing (𝓞 F) F)) γ).ofConv.toMonoidHom (GroupLike.toUnits F χ) =
      IdeleGroup.unitEmbedding (𝓞 F) F u := by
    apply Units.ext
    change (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F)) γ).ofConv χ.1 =
      algebraMap F (AdeleRing (𝓞 F) F) (γ.ofConv χ.1)
    rw [AlgHom.mapValue_apply]
    rfl
  rw [heq]
  exact TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding u

/-- Rational point subgroup $G(F)$ viewed as a subgroup of a norm-one subgroup
$G_1 \le G(\mathbb{A}_F)^1$. -/
def principalAdelicNormOneSubgroup
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F))) : Subgroup G₁ :=
  (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))).range.subgroupOf G₁

/-- Definitional unfolding of `AutomorphicForm.principalAdelicNormOneSubgroup`. -/
theorem principalAdelicNormOneSubgroup_def
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F))) :
    principalAdelicNormOneSubgroup F H G₁ =
      (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))).range.subgroupOf G₁ := by
  rfl

/-- Membership characterization for `AutomorphicForm.principalAdelicNormOneSubgroup`. -/
@[simp, grind =]
theorem mem_principalAdelicNormOneSubgroup_iff
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F))) (g : G₁) :
    g ∈ principalAdelicNormOneSubgroup F H G₁ ↔
      (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) ∈
        (AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))).range := by
  rw [principalAdelicNormOneSubgroup_def]
  exact Iff.rfl

/-- `adelicNormOneAut` stabilizes `AutomorphicForm.principalAdelicNormOneSubgroup`. -/
theorem map_principalAdelicNormOneSubgroup_adelicNormOneAut
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)))
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1)
    (σ : H ≃ₐc[F] H) :
    (principalAdelicNormOneSubgroup F H G₁).map
        (adelicNormOneAut F H G₁ hG₁ σ : G₁ →* G₁) =
      principalAdelicNormOneSubgroup F H G₁ := by
  ext g
  simp only [Subgroup.mem_map, principalAdelicNormOneSubgroup, Subgroup.mem_subgroupOf,
    MonoidHom.mem_range]
  constructor
  · rintro ⟨x, ⟨γ, hγ⟩, rfl⟩
    refine ⟨rationalPointAut F H σ γ, ?_⟩
    change AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))
      (rationalPointAut F H σ γ) =
      ((adelicNormOneAut F H G₁ hG₁ σ x : G₁) : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F))
    rw [coe_adelicNormOneAut_apply, ← hγ, adelicPointAut_adelicDiagHom]
  · rintro ⟨γ, hγ⟩
    have hmem : AlgHom.mapValue (H := H) (Algebra.ofId F (AdeleRing (𝓞 F) F))
        (rationalPointAut F H σ.symm γ) ∈ G₁ :=
      principalAdelicSubgroup_le_of_forall_ideleNorm_eq_one F H G₁ hG₁ ⟨_, rfl⟩
    refine ⟨⟨_, hmem⟩, ⟨rationalPointAut F H σ.symm γ, rfl⟩, Subtype.ext ?_⟩
    change ((adelicNormOneAut F H G₁ hG₁ σ ⟨_, hmem⟩ : G₁) :
      WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) = (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F))
    rw [coe_adelicNormOneAut_apply, adelicPointAut_adelicDiagHom, ← hγ]
    congr 1
    apply WithConv.ext
    ext h
    simp [rationalPointAut_ofConv_apply]

/-- Induced homeomorphism of the norm-one automorphic quotient
$[G]^1 = G(F) \backslash G_1$ attached to $\sigma$. -/
def automorphicNormOneQuotientTwist
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)))
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1)
    (σ : H ≃ₐc[F] H) :
    RightCosetQuotient (principalAdelicNormOneSubgroup F H G₁) ≃ₜ
      RightCosetQuotient (principalAdelicNormOneSubgroup F H G₁) where
  toFun := Quotient.map' (adelicNormOneAut F H G₁ hG₁ σ) fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    have hmem : (adelicNormOneAut F H G₁ hG₁ σ) (b * a⁻¹) ∈
        principalAdelicNormOneSubgroup F H G₁ := by
      rw [← map_principalAdelicNormOneSubgroup_adelicNormOneAut F H G₁ hG₁ σ]
      exact ⟨b * a⁻¹, hab, rfl⟩
    simpa [map_mul, map_inv] using hmem
  invFun := Quotient.map' (adelicNormOneAut F H G₁ hG₁ σ).symm fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    obtain ⟨x, hx, hxb⟩ := Subgroup.mem_map.mp
      ((map_principalAdelicNormOneSubgroup_adelicNormOneAut F H G₁ hG₁ σ).symm ▸ hab)
    have hmem : (adelicNormOneAut F H G₁ hG₁ σ).symm (b * a⁻¹) ∈
        principalAdelicNormOneSubgroup F H G₁ := by
      have heq : (adelicNormOneAut F H G₁ hG₁ σ).symm (b * a⁻¹) = x :=
        (adelicNormOneAut F H G₁ hG₁ σ).symm_apply_eq.mpr hxb.symm
      rwa [heq]
    simpa [map_mul, map_inv] using hmem
  left_inv q := Quotient.inductionOn q fun g ↦ by
    apply Quotient.sound
    change (QuotientGroup.rightRel (principalAdelicNormOneSubgroup F H G₁)).r _ g
    rw [QuotientGroup.rightRel_apply, (adelicNormOneAut F H G₁ hG₁ σ).symm_apply_apply,
      mul_inv_cancel]
    exact one_mem _
  right_inv q := Quotient.inductionOn q fun g ↦ by
    apply Quotient.sound
    change (QuotientGroup.rightRel (principalAdelicNormOneSubgroup F H G₁)).r _ g
    rw [QuotientGroup.rightRel_apply, (adelicNormOneAut F H G₁ hG₁ σ).apply_symm_apply,
      mul_inv_cancel]
    exact one_mem _
  continuous_toFun :=
    (continuous_quotient_mk'.comp (adelicNormOneAut F H G₁ hG₁ σ).continuous).quotient_lift _
  continuous_invFun :=
    (continuous_quotient_mk'.comp (adelicNormOneAut F H G₁ hG₁ σ).symm.continuous).quotient_lift _

/-- Quotient coset evaluation of `AutomorphicForm.automorphicNormOneQuotientTwist`. -/
@[simp]
theorem automorphicNormOneQuotientTwist_mk
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)))
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1)
    (σ : H ≃ₐc[F] H) (g : G₁) :
    automorphicNormOneQuotientTwist F H G₁ hG₁ σ (Quotient.mk _ g) =
      Quotient.mk _ (adelicNormOneAut F H G₁ hG₁ σ g) := by rfl

/-- Inverse quotient coset evaluation of `AutomorphicForm.automorphicNormOneQuotientTwist`. -/
@[simp]
theorem automorphicNormOneQuotientTwist_symm_mk
    (G₁ : Subgroup (WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)))
    (hG₁ : ∀ g, g ∈ G₁ ↔ ∀ χ : GroupLike F H, TauCeti.GlobalNumberFields.ideleNorm
      (Units.map g.ofConv.toMonoidHom (GroupLike.toUnits F χ)) = 1)
    (σ : H ≃ₐc[F] H) (g : G₁) :
    (automorphicNormOneQuotientTwist F H G₁ hG₁ σ).symm (Quotient.mk _ g) =
      Quotient.mk _ (adelicNormOneAut F H G₁ hG₁ σ.symm g) := by
  apply Quotient.sound
  change (QuotientGroup.rightRel (principalAdelicNormOneSubgroup F H G₁)).r _ _
  rw [QuotientGroup.rightRel_apply]
  have heq : adelicNormOneAut F H G₁ hG₁ σ.symm g = (adelicNormOneAut F H G₁ hG₁ σ).symm g :=
    Subtype.ext (symm_adelicPointAut_apply F H σ g.1).symm
  rw [heq, mul_inv_cancel]
  exact one_mem _

end AdelicAutomorphisms

/-! ### 2. Galois Twists and Base-Change Points -/

section GaloisPoints
variable (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
variable (H : Type w) [CommRing H] [HopfAlgebra F H]

/-- Galois automorphism of $G(E) = \mathrm{Hom}_{F\text{-}\mathrm{Alg}}(H, E)$ induced by
$\sigma \in \mathrm{Aut}_F(E)$. -/
def galoisPointAut (σ : E ≃ₐ[F] E) : WithConv (H →ₐ[F] E) ≃* WithConv (H →ₐ[F] E) where
  toFun := AlgHom.mapValue (σ : E →ₐ[F] E)
  invFun := AlgHom.mapValue (σ.symm : E →ₐ[F] E)
  left_inv g := by
    apply WithConv.ext
    ext h
    simp [AlgHom.mapValue_apply]
  right_inv g := by
    apply WithConv.ext
    ext h
    simp [AlgHom.mapValue_apply]
  map_mul' g₁ g₂ := map_mul _ g₁ g₂

/-- Coordinate evaluation of `AutomorphicForm.galoisPointAut`. -/
@[simp]
theorem galoisPointAut_ofConv_apply (σ : E ≃ₐ[F] E) (g : WithConv (H →ₐ[F] E)) (h : H) :
    (galoisPointAut F E H σ g).ofConv h = σ (g.ofConv h) := by
  change (AlgHom.mapValue (σ : E →ₐ[F] E) g).ofConv h = _
  rw [AlgHom.mapValue_apply]
  rfl

/-- Inverse evaluation of `AutomorphicForm.galoisPointAut`. -/
@[simp]
theorem symm_galoisPointAut_apply (σ : E ≃ₐ[F] E) (g : WithConv (H →ₐ[F] E)) :
    (galoisPointAut F E H σ).symm g = galoisPointAut F E H σ.symm g := by rfl

/-- Fixed points of `galoisPointAut` under a Galois group equal the image of $G(F)$. -/
theorem galoisPointAut_eq_self_iff [FiniteDimensional F E] [IsGalois F E]
    (g : WithConv (H →ₐ[F] E)) :
    (∀ σ : E ≃ₐ[F] E, galoisPointAut F E H σ g = g) ↔
      ∃ g₀ : WithConv (H →ₐ[F] F), AlgHom.mapValue (Algebra.ofId F E) g₀ = g := by
  constructor
  · intro hg
    have hfix : ∀ h : H, g.ofConv h ∈
        (IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E))) :=
      fun h ⟨σ, _⟩ ↦ by
        have h1 := congrArg (fun x : WithConv (H →ₐ[F] E) ↦ x.ofConv h) (hg σ)
        simpa [galoisPointAut_ofConv_apply] using h1
    rw [IsGalois.fixedField_top] at hfix
    have hrange : ∀ h : H, ∃ r : F, algebraMap F E r = g.ofConv h := fun h ↦ by
      obtain ⟨r, hr⟩ := hfix h
      exact ⟨r, hr⟩
    choose r hr using hrange
    let g₀Fun : H →ₐ[F] F :=
      { toFun := r
        map_one' := (algebraMap F E).injective (by rw [hr 1, map_one, map_one])
        map_mul' := fun x y ↦ (algebraMap F E).injective (by
          rw [map_mul, hr (x * y), map_mul, hr x, hr y])
        map_zero' := (algebraMap F E).injective (by rw [hr 0, map_zero, map_zero])
        map_add' := fun x y ↦ (algebraMap F E).injective (by
          rw [map_add, hr (x + y), map_add, hr x, hr y])
        commutes' := fun c ↦ (algebraMap F E).injective (by
          rw [hr (algebraMap F H c), AlgHom.commutes]; rfl) }
    refine ⟨toConv g₀Fun, ?_⟩
    apply WithConv.ext
    ext h
    rw [AlgHom.mapValue_apply]
    exact hr h
  · rintro ⟨g₀, rfl⟩ σ
    apply WithConv.ext
    ext h
    rw [galoisPointAut_ofConv_apply, AlgHom.mapValue_apply]
    exact σ.commutes (g₀.ofConv h)

private lemma tensor_algHom_ext {A : Type*} [CommRing A] [Algebra E A]
    {f g : (E ⊗[F] H) →ₐ[E] A}
    (h : ∀ (e : E) (x : H), f (e ⊗ₜ[F] x) = g (e ⊗ₜ[F] x)) : f = g := by
  apply DFunLike.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul e x => exact h e x
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end GaloisPoints

section AdelicGaloisTwists
variable (F : Type u) (E : Type v) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E]
variable (H : Type w) [CommRing H] [HopfAlgebra F H]

private noncomputable def adeleGaloisPointAlgHom (σ : E ≃ₐ[F] E)
    (g : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E)) :
    (E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E where
  toRingHom := ((TauCeti.GlobalNumberFields.adeleGaloisAction F E σ).toRingHom.comp
    g.ofConv.toRingHom).comp
      (Algebra.TensorProduct.map (σ⁻¹ : E ≃ₐ[F] E).toAlgHom (AlgHom.id F H)).toRingHom
  commutes' e := by
    change TauCeti.GlobalNumberFields.adeleGaloisAction F E σ
        (g.ofConv (Algebra.TensorProduct.map (σ⁻¹ : E ≃ₐ[F] E).toAlgHom (AlgHom.id F H)
          (e ⊗ₜ[F] 1))) =
      algebraMap E (AdeleRing (𝓞 E) E) e
    rw [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
    change TauCeti.GlobalNumberFields.adeleGaloisAction F E σ
        (g.ofConv (algebraMap E (E ⊗[F] H) (σ⁻¹ e))) =
      algebraMap E (AdeleRing (𝓞 E) E) e
    rw [g.ofConv.commutes, TauCeti.GlobalNumberFields.adeleGaloisAction_algebraMap]
    simp

omit [NumberField F] in
private lemma adeleGaloisPointAlgHom_tmul (σ : E ≃ₐ[F] E)
    (g : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E)) (e : E) (h : H) :
    adeleGaloisPointAlgHom F E H σ g (e ⊗ₜ[F] h) =
      TauCeti.GlobalNumberFields.adeleGaloisAction F E σ (g.ofConv (σ⁻¹ e ⊗ₜ[F] h)) := by
  change TauCeti.GlobalNumberFields.adeleGaloisAction F E σ
      (g.ofConv (Algebra.TensorProduct.map (σ⁻¹ : E ≃ₐ[F] E).toAlgHom (AlgHom.id F H)
        (e ⊗ₜ[F] h))) = _
  rw [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgHom.id_apply]

omit [NumberField F] in
private lemma adeleGaloisPointAlgHom_apply (σ : E ≃ₐ[F] E)
    (g : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E)) (z : E ⊗[F] H) :
    adeleGaloisPointAlgHom F E H σ g z =
      TauCeti.GlobalNumberFields.adeleGaloisAction F E σ
        (g.ofConv (Algebra.TensorProduct.map (σ⁻¹ : E ≃ₐ[F] E).toAlgHom
          (AlgHom.id F H) z)) := rfl

/-- Continuous Galois automorphism of
$(\mathrm{Res}_{E/F} G_E)(\mathbb{A}_F) = G_E(\mathbb{A}_E)$ attached to
$\sigma \in \mathrm{Aut}_F(E)$. -/
def adeleGaloisPointAut (σ : E ≃ₐ[F] E) :
    TauCeti.ContinuousAut (WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E)) where
  toFun g := toConv (adeleGaloisPointAlgHom F E H σ g)
  invFun g := toConv (adeleGaloisPointAlgHom F E H σ.symm g)
  left_inv g := by
    apply WithConv.ext
    apply tensor_algHom_ext F E H
    intro e h
    change adeleGaloisPointAlgHom F E H σ.symm
        (toConv (adeleGaloisPointAlgHom F E H σ g)) (e ⊗ₜ[F] h) = g.ofConv (e ⊗ₜ[F] h)
    rw [adeleGaloisPointAlgHom_tmul, toConv_ofConv, adeleGaloisPointAlgHom_tmul]
    have hcomp : TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm *
        TauCeti.GlobalNumberFields.adeleGaloisAction F E σ = 1 := by
      rw [← map_mul, show σ.symm * σ = 1 from inv_mul_cancel σ, map_one]
    have hact : ∀ z, TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm
        (TauCeti.GlobalNumberFields.adeleGaloisAction F E σ z) = z := by
      intro z
      change (TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm *
        TauCeti.GlobalNumberFields.adeleGaloisAction F E σ) z = z
      rw [hcomp]; rfl
    rw [hact]
    simp
  right_inv g := by
    apply WithConv.ext
    apply tensor_algHom_ext F E H
    intro e h
    change adeleGaloisPointAlgHom F E H σ
        (toConv (adeleGaloisPointAlgHom F E H σ.symm g)) (e ⊗ₜ[F] h) = g.ofConv (e ⊗ₜ[F] h)
    rw [adeleGaloisPointAlgHom_tmul, toConv_ofConv, adeleGaloisPointAlgHom_tmul]
    have hcomp : TauCeti.GlobalNumberFields.adeleGaloisAction F E σ *
        TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm = 1 := by
      rw [← map_mul, show σ * σ.symm = 1 from mul_inv_cancel σ, map_one]
    have hact : ∀ z, TauCeti.GlobalNumberFields.adeleGaloisAction F E σ
        (TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm z) = z := by
      intro z
      change (TauCeti.GlobalNumberFields.adeleGaloisAction F E σ *
        TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm) z = z
      rw [hcomp]; rfl
    rw [hact]
    simp
  map_mul' g₁ g₂ := by
    apply WithConv.ext
    apply tensor_algHom_ext F E H
    intro e h
    have hLHS :
        (toConv (adeleGaloisPointAlgHom F E H σ (g₁ * g₂))).ofConv (e ⊗ₜ[F] h) =
          TauCeti.GlobalNumberFields.adeleGaloisAction F E σ
            (LinearMap.mul' E (AdeleRing (𝓞 E) E)
              (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap
                (Coalgebra.comul (R := E) (σ⁻¹ e ⊗ₜ[F] h)))) := by
      rw [toConv_ofConv, adeleGaloisPointAlgHom_tmul]
      rfl
    have hRHS :
        (toConv (adeleGaloisPointAlgHom F E H σ g₁) *
          toConv (adeleGaloisPointAlgHom F E H σ g₂)).ofConv (e ⊗ₜ[F] h) =
          LinearMap.mul' E (AdeleRing (𝓞 E) E)
            (TensorProduct.map
              (adeleGaloisPointAlgHom F E H σ g₁).toLinearMap
              (adeleGaloisPointAlgHom F E H σ g₂).toLinearMap
              (Coalgebra.comul (R := E) (e ⊗ₜ[F] h))) := rfl
    rw [hLHS, hRHS]
    have hcomul : ∀ a : E,
        Coalgebra.comul (R := E) (a ⊗ₜ[F] h) =
          TensorProduct.AlgebraTensorModule.distribBaseChange F E H H
            (a ⊗ₜ[F] Coalgebra.comul (R := F) h) := fun a ↦ by
      simpa [Bialgebra.comulAlgHom_apply] using
        TensorProduct.comulAlgHom_baseChange (R := F) (T := E) (G := H) (a ⊗ₜ[F] h)
    rw [hcomul (σ⁻¹ e), hcomul e]
    generalize Coalgebra.comul (R := F) h = Δh
    induction Δh using TensorProduct.inductionOn with
    | tmul h₁ h₂ =>
      simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
        adeleGaloisPointAlgHom_tmul, map_mul, map_one]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
  continuous_toFun := by
    rw [TauCeti.PointTopology.continuous_withConv_iff]
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul e h =>
      have heq : (fun y : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E) ↦
          adeleGaloisPointAlgHom F E H σ y (e ⊗ₜ[F] h)) =
          fun y ↦ TauCeti.GlobalNumberFields.adeleGaloisAction F E σ
            (y.ofConv (σ⁻¹ e ⊗ₜ[F] h)) := by
        funext y
        exact adeleGaloisPointAlgHom_tmul F E H σ y e h
      change Continuous (fun y : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E) ↦
        adeleGaloisPointAlgHom F E H σ y (e ⊗ₜ[F] h))
      rw [heq]
      exact (TauCeti.GlobalNumberFields.continuous_adeleGaloisAction F E σ).comp
        (TauCeti.PointTopology.continuous_eval_ofConv (σ⁻¹ e ⊗ₜ[F] h))
    | add x y hx hy =>
      change Continuous fun g : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E) ↦
        adeleGaloisPointAlgHom F E H σ g (x + y)
      have hadd : (fun g : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E) ↦
          adeleGaloisPointAlgHom F E H σ g (x + y)) =
          fun g ↦ adeleGaloisPointAlgHom F E H σ g x +
            adeleGaloisPointAlgHom F E H σ g y := by
        funext g; exact map_add _ x y
      rw [hadd]
      exact hx.add hy
  continuous_invFun := by
    rw [TauCeti.PointTopology.continuous_withConv_iff]
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul e h =>
      have heq : (fun y : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E) ↦
          adeleGaloisPointAlgHom F E H σ.symm y (e ⊗ₜ[F] h)) =
          fun y ↦ TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm
            (y.ofConv (σ.symm⁻¹ e ⊗ₜ[F] h)) := by
        funext y
        exact adeleGaloisPointAlgHom_tmul F E H σ.symm y e h
      change Continuous (fun y : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E) ↦
        adeleGaloisPointAlgHom F E H σ.symm y (e ⊗ₜ[F] h))
      rw [heq]
      exact (TauCeti.GlobalNumberFields.continuous_adeleGaloisAction F E σ.symm).comp
        (TauCeti.PointTopology.continuous_eval_ofConv (σ.symm⁻¹ e ⊗ₜ[F] h))
    | add x y hx hy =>
      change Continuous fun g : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E) ↦
        adeleGaloisPointAlgHom F E H σ.symm g (x + y)
      have hadd : (fun g : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E) ↦
          adeleGaloisPointAlgHom F E H σ.symm g (x + y)) =
          fun g ↦ adeleGaloisPointAlgHom F E H σ.symm g x +
            adeleGaloisPointAlgHom F E H σ.symm g y := by
        funext g; exact map_add _ x y
      rw [hadd]
      exact hx.add hy

omit [NumberField F] in
/-- Coordinate evaluation of `AutomorphicForm.adeleGaloisPointAut`. -/
theorem adeleGaloisPointAut_ofConv_apply (σ : E ≃ₐ[F] E)
    (g : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E)) (z : E ⊗[F] H) :
    (adeleGaloisPointAut F E H σ g).ofConv z =
      TauCeti.GlobalNumberFields.adeleGaloisAction F E σ
        (g.ofConv (Algebra.TensorProduct.map (σ⁻¹ : E ≃ₐ[F] E).toAlgHom
          (AlgHom.id F H) z)) := by rfl

omit [NumberField F] in
/-- Coordinate evaluation of `AutomorphicForm.adeleGaloisPointAut` on pure tensors. -/
@[simp]
theorem adeleGaloisPointAut_ofConv_tmul (σ : E ≃ₐ[F] E)
    (g : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E)) (e : E) (h : H) :
    (adeleGaloisPointAut F E H σ g).ofConv (e ⊗ₜ[F] h) =
      TauCeti.GlobalNumberFields.adeleGaloisAction F E σ (g.ofConv (σ⁻¹ e ⊗ₜ[F] h)) :=
  adeleGaloisPointAlgHom_tmul F E H σ g e h

omit [NumberField F] in
/-- Inverse evaluation of `AutomorphicForm.adeleGaloisPointAut`. -/
@[simp]
theorem symm_adeleGaloisPointAut_apply (σ : E ≃ₐ[F] E)
    (g : WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E)) :
    (adeleGaloisPointAut F E H σ).symm g = adeleGaloisPointAut F E H σ.symm g := by rfl

private noncomputable def baseChangeAdelicPointRingHom
    (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) :
    (E ⊗[F] H) →+* AdeleRing (𝓞 E) E :=
  Algebra.TensorProduct.liftRingHom
    (algebraMap E (AdeleRing (𝓞 E) E))
    ((NumberField.adeleExtension (𝓞 F) F (𝓞 E) E).comp
      (g.ofConv : H →+* AdeleRing (𝓞 F) F))
    (by
      ext c
      change algebraMap E (AdeleRing (𝓞 E) E) (algebraMap F E c) =
        NumberField.adeleExtension (𝓞 F) F (𝓞 E) E (g.ofConv (algebraMap F H c))
      rw [g.ofConv.commutes, NumberField.adeleExtension_algebraMap])

private lemma baseChangeAdelicPointRingHom_tmul
    (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) (e : E) (h : H) :
    baseChangeAdelicPointRingHom F E H g (e ⊗ₜ[F] h) =
      algebraMap E (AdeleRing (𝓞 E) E) e *
        NumberField.adeleExtension (𝓞 F) F (𝓞 E) E (g.ofConv h) :=
  Algebra.TensorProduct.liftRingHom_tmul _ _ _ e h

/-- Base-change lift of an adelic point $g \in G(\mathbb{A}_F)$ to $G_E(\mathbb{A}_E)$
via `NumberField.adeleExtension`. -/
def baseChangeAdelicPoint (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) :
    WithConv ((E ⊗[F] H) →ₐ[E] AdeleRing (𝓞 E) E) :=
  toConv
    { toRingHom := baseChangeAdelicPointRingHom F E H g
      commutes' := fun e ↦ by
        change baseChangeAdelicPointRingHom F E H g (e ⊗ₜ[F] 1) =
          algebraMap E (AdeleRing (𝓞 E) E) e
        rw [baseChangeAdelicPointRingHom_tmul, map_one, map_one, mul_one] }

/-- Evaluation of `AutomorphicForm.baseChangeAdelicPoint` on pure tensors $e \otimes h$. -/
@[simp]
theorem baseChangeAdelicPoint_tmul (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F))
    (e : E) (h : H) :
    (baseChangeAdelicPoint F E H g).ofConv (e ⊗ₜ[F] h) =
      algebraMap E (AdeleRing (𝓞 E) E) e *
        NumberField.adeleExtension (𝓞 F) F (𝓞 E) E (g.ofConv h) := by
  exact baseChangeAdelicPointRingHom_tmul F E H g e h

/-- Adelic points descending from $G(\mathbb{A}_F)$ via `baseChangeAdelicPoint` are fixed by
`adeleGaloisPointAut`. -/
theorem adeleGaloisPointAut_baseChangeAdelicPoint (σ : E ≃ₐ[F] E)
    (g : WithConv (H →ₐ[F] AdeleRing (𝓞 F) F)) :
    adeleGaloisPointAut F E H σ (baseChangeAdelicPoint F E H g) =
      baseChangeAdelicPoint F E H g := by
  apply WithConv.ext
  apply tensor_algHom_ext F E H
  intro e h
  change adeleGaloisPointAlgHom F E H σ (baseChangeAdelicPoint F E H g) (e ⊗ₜ[F] h) =
    (baseChangeAdelicPoint F E H g).ofConv (e ⊗ₜ[F] h)
  rw [adeleGaloisPointAlgHom_tmul, baseChangeAdelicPoint_tmul, baseChangeAdelicPoint_tmul,
    map_mul, TauCeti.GlobalNumberFields.adeleGaloisAction_algebraMap,
    TauCeti.GlobalNumberFields.adeleGaloisAction_adeleExtension]
  simp

end AdelicGaloisTwists

/-! ### 3. General Linear Galois and Conjugate-Transpose-Inverse Involutions -/

section GLTwistAndUnitary

/-- Galois automorphism on $\mathrm{GL}_n(E)$ induced by $\sigma \in \mathrm{Aut}_F(E)$. -/
def glGaloisAut {F E : Type*} [Field F] [Field E] [Algebra F E]
    (n : ℕ) (σ : E ≃ₐ[F] E) : GL (Fin n) E ≃* GL (Fin n) E where
  toFun := Matrix.GeneralLinearGroup.map σ.toRingHom
  invFun := Matrix.GeneralLinearGroup.map σ.symm.toRingHom
  left_inv g := by
    ext i j
    simp [Matrix.GeneralLinearGroup.map]
  right_inv g := by
    ext i j
    simp [Matrix.GeneralLinearGroup.map]
  map_mul' g₁ g₂ := map_mul _ g₁ g₂

/-- Entrywise evaluation of `AutomorphicForm.glGaloisAut`. -/
@[simp, grind =]
theorem glGaloisAut_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    (n : ℕ) (σ : E ≃ₐ[F] E) (g : GL (Fin n) E) (i j : Fin n) :
    ((glGaloisAut n σ g : Matrix (Fin n) (Fin n) E) i j) =
      σ ((g : Matrix (Fin n) (Fin n) E) i j) := by rfl

/-- Inverse evaluation of `AutomorphicForm.glGaloisAut`. -/
@[simp]
theorem symm_glGaloisAut_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    (n : ℕ) (σ : E ≃ₐ[F] E) (g : GL (Fin n) E) :
    (glGaloisAut n σ).symm g = glGaloisAut n σ.symm g := by rfl

/-- Continuous Galois automorphism on $\mathrm{GL}_n(\mathbb{A}_E)$ induced by $\sigma \in
\mathrm{Aut}_F(E)$. -/
def glAdelicGaloisAut {F E : Type*} [Field F] [Field E] [NumberField E]
    [Algebra F E] (n : ℕ) (σ : E ≃ₐ[F] E) :
    TauCeti.ContinuousAut (GL (Fin n) (AdeleRing (𝓞 E) E)) where
  toFun := Matrix.GeneralLinearGroup.map
    (TauCeti.GlobalNumberFields.adeleGaloisAction F E σ).toRingHom
  invFun := Matrix.GeneralLinearGroup.map
    (TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm).toRingHom
  left_inv g := by
    ext i j
    change (TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm *
      TauCeti.GlobalNumberFields.adeleGaloisAction F E σ) (g.val i j) = g.val i j
    rw [← map_mul, show σ.symm * σ = 1 from inv_mul_cancel σ, map_one]
    rfl
  right_inv g := by
    ext i j
    change (TauCeti.GlobalNumberFields.adeleGaloisAction F E σ *
      TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm) (g.val i j) = g.val i j
    rw [← map_mul, show σ * σ.symm = 1 from mul_inv_cancel σ, map_one]
    rfl
  map_mul' g₁ g₂ := map_mul _ g₁ g₂
  continuous_toFun := by
    let valCont : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 E) E) ↦
        (g : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 E) E))) := Units.continuous_val
    let invValCont : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 E) E) ↦
        ((g⁻¹ : GL (Fin n) (AdeleRing (𝓞 E) E)) :
          Matrix (Fin n) (Fin n) (AdeleRing (𝓞 E) E))) :=
      Units.continuous_val.comp continuous_inv
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun g : GL (Fin n) (AdeleRing (𝓞 E) E) ↦
        TauCeti.GlobalNumberFields.adeleGaloisAction F E σ ((g : Matrix _ _ _) i j)
      exact (TauCeti.GlobalNumberFields.continuous_adeleGaloisAction F E σ).comp
        ((continuous_apply j).comp ((continuous_apply i).comp valCont))
    · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun g : GL (Fin n) (AdeleRing (𝓞 E) E) ↦
        TauCeti.GlobalNumberFields.adeleGaloisAction F E σ (((g⁻¹ : GL _ _) : Matrix _ _ _) i j)
      exact (TauCeti.GlobalNumberFields.continuous_adeleGaloisAction F E σ).comp
        ((continuous_apply j).comp ((continuous_apply i).comp invValCont))
  continuous_invFun := by
    let valCont : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 E) E) ↦
        (g : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 E) E))) := Units.continuous_val
    let invValCont : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 E) E) ↦
        ((g⁻¹ : GL (Fin n) (AdeleRing (𝓞 E) E)) :
          Matrix (Fin n) (Fin n) (AdeleRing (𝓞 E) E))) :=
      Units.continuous_val.comp continuous_inv
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun g : GL (Fin n) (AdeleRing (𝓞 E) E) ↦
        TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm ((g : Matrix _ _ _) i j)
      exact (TauCeti.GlobalNumberFields.continuous_adeleGaloisAction F E σ.symm).comp
        ((continuous_apply j).comp ((continuous_apply i).comp valCont))
    · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun g : GL (Fin n) (AdeleRing (𝓞 E) E) ↦
        TauCeti.GlobalNumberFields.adeleGaloisAction F E σ.symm
          (((g⁻¹ : GL _ _) : Matrix _ _ _) i j)
      exact (TauCeti.GlobalNumberFields.continuous_adeleGaloisAction F E σ.symm).comp
        ((continuous_apply j).comp ((continuous_apply i).comp invValCont))

/-- Entrywise evaluation of `AutomorphicForm.glAdelicGaloisAut`. -/
@[simp, grind =]
theorem glAdelicGaloisAut_apply {F E : Type*} [Field F] [Field E] [NumberField E]
    [Algebra F E] (n : ℕ) (σ : E ≃ₐ[F] E)
    (g : GL (Fin n) (AdeleRing (𝓞 E) E)) (i j : Fin n) :
    ((glAdelicGaloisAut n σ g : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 E) E)) i j) =
      TauCeti.GlobalNumberFields.adeleGaloisAction F E σ
        ((g : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 E) E)) i j) := by rfl

/-- Inverse evaluation of `AutomorphicForm.glAdelicGaloisAut`. -/
@[simp]
theorem symm_glAdelicGaloisAut_apply {F E : Type*} [Field F] [Field E] [NumberField E]
    [Algebra F E] (n : ℕ) (σ : E ≃ₐ[F] E) (g : GL (Fin n) (AdeleRing (𝓞 E) E)) :
    (glAdelicGaloisAut n σ).symm g = glAdelicGaloisAut n σ.symm g := by rfl

/-- Conjugate-transpose-inverse involution $\theta(g) = (g^{-1})^{\mathrm{H}}$ on $\mathrm{GL}_n(R)$
for any commutative ring $R$ with involution `StarRing R`. -/
def glStarTransposeInvAut (n : Type*) [Fintype n] [DecidableEq n]
    (R : Type*) [CommRing R] [StarRing R] : GL n R ≃* GL n R where
  toFun g :=
    ⟨((g⁻¹ : GL n R) : Matrix n n R).conjTranspose, (g : Matrix n n R).conjTranspose,
      by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one],
      by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]⟩
  invFun g :=
    ⟨((g⁻¹ : GL n R) : Matrix n n R).conjTranspose, (g : Matrix n n R).conjTranspose,
      by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one],
      by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]⟩
  left_inv g := Units.ext (Matrix.conjTranspose_conjTranspose g.val)
  right_inv g := Units.ext (Matrix.conjTranspose_conjTranspose g.val)
  map_mul' g₁ g₂ := Units.ext <| by
    change (((g₁ * g₂)⁻¹ : GL n R) : Matrix n n R).conjTranspose = _
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.conjTranspose_mul]
    rfl

/-- Matrix evaluation of `AutomorphicForm.glStarTransposeInvAut`. -/
@[simp, grind =]
theorem glStarTransposeInvAut_val {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [StarRing R] (g : GL n R) :
    (glStarTransposeInvAut n R g : Matrix n n R) =
      ((g⁻¹ : GL n R) : Matrix n n R).conjTranspose := by rfl

/-- Involution property $\theta(\theta(g)) = g$ for `glStarTransposeInvAut`. -/
@[simp]
theorem glStarTransposeInvAut_involutive {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [StarRing R] (g : GL n R) :
    glStarTransposeInvAut n R (glStarTransposeInvAut n R g) = g :=
  Units.ext (Matrix.conjTranspose_conjTranspose g.val)

/-- **Unitary Fixed-Point Identification**: the $\theta$-twisted centralizer of $1$ under the
conjugate-transpose-inverse involution $\theta(g) = (g^{-1})^{\mathrm{H}}$ is canonically the
unitary subgroup $\mathrm{U}(1) \le \mathrm{GL}_n(R)$. -/
theorem twistedCentralizer_glStarTransposeInvAut_one_eq_unitary
    (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommRing R] [StarRing R] :
    twistedCentralizer (glStarTransposeInvAut n R) 1 = UnitarySimilitude.U (1 : Matrix n n R) := by
  ext g
  rw [mem_twistedCentralizer_one_iff, UnitarySimilitude.mem_U_iff, Matrix.mul_one]
  constructor
  · intro h
    have hinv : (g : Matrix n n R) * (g : Matrix n n R).conjTranspose =
        (glStarTransposeInvAut n R g : Matrix n n R) * (g : Matrix n n R).conjTranspose := by
      rw [h]
    rw [glStarTransposeInvAut_val, ← Matrix.conjTranspose_mul, Units.mul_inv,
      Matrix.conjTranspose_one] at hinv
    exact hinv
  · intro h
    apply Units.ext
    rw [glStarTransposeInvAut_val]
    have h1 : (g : Matrix n n R).conjTranspose = ((g⁻¹ : GL n R) : Matrix n n R) := by
      calc
        (g : Matrix n n R).conjTranspose =
            ((g⁻¹ : GL n R) : Matrix n n R) * ((g : Matrix n n R) *
              (g : Matrix n n R).conjTranspose) := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        _ = ((g⁻¹ : GL n R) : Matrix n n R) * 1 := by rw [h]
        _ = _ := Matrix.mul_one _
    calc
      ((g⁻¹ : GL n R) : Matrix n n R).conjTranspose =
          ((g : Matrix n n R).conjTranspose).conjTranspose := by rw [← h1]
      _ = (g : Matrix n n R) := Matrix.conjTranspose_conjTranspose _

end GLTwistAndUnitary

/-! ### 4. Concrete Non-Degenerate Witness -/

section Witnesses

/-- Non-abelian twisted conjugacy and twisted automorphic kernel witness on
$\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ with trivial star transpose-inverse twist
$\theta(g) = (g^{\mathrm{T}})^{-1}$, separating $K_f$ from $K_{f,\theta}$ and verifying
bijectivity of `twistedOrbitEquiv`. -/
theorem exists_twistedAutomorphicKernel_gl2_zmod3_witness :
    let _ : StarRing (ZMod 3) :=
      { star := id
        star_involutive := fun _ ↦ rfl
        star_mul := fun a b ↦ mul_comm a b
        star_add := fun _ _ ↦ rfl }
    let θ := glStarTransposeInvAut (Fin 2) (ZMod 3)
    let γ : GL (Fin 2) (ZMod 3) :=
      ⟨!![1, 1; 0, 1], !![1, 2; 0, 1], by decide, by decide⟩
    let δ : GL (Fin 2) (ZMod 3) :=
      ⟨!![1, 0; 2, 1], !![1, 0; 1, 1], by decide, by decide⟩
    let B := blockParabolicSubgroup borelBlockPartitionTwo (ZMod 3)
    θ γ ≠ γ ∧
      IsTwistedConjugate θ γ δ ∧
      Function.Bijective (twistedOrbitEquiv θ γ) ∧
      twistedAutomorphicKernel B θ
        (Set.indicator {1} (fun _ ↦ (1 : ℂ))) 1 1 ≠ 0 ∧
      automorphicKernel B (Set.indicator {1} (fun _ ↦ (1 : ℂ))) 1 γ ≠
        twistedAutomorphicKernel B θ
          (Set.indicator {1} (fun _ ↦ (1 : ℂ))) 1 γ := by
  let _ : StarRing (ZMod 3) :=
    { star := id
      star_involutive := fun _ ↦ rfl
      star_mul := fun a b ↦ mul_comm a b
      star_add := fun _ _ ↦ rfl }
  let θ := glStarTransposeInvAut (Fin 2) (ZMod 3)
  let γ : GL (Fin 2) (ZMod 3) := ⟨!![1, 1; 0, 1], !![1, 2; 0, 1], by decide, by decide⟩
  let δ : GL (Fin 2) (ZMod 3) := ⟨!![1, 0; 2, 1], !![1, 0; 1, 1], by decide, by decide⟩
  let B := blockParabolicSubgroup borelBlockPartitionTwo (ZMod 3)
  have hθγ_val : (θ γ : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, 0; 2, 1] := by
    rw [glStarTransposeInvAut_val]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hθγinv_val : (((θ γ)⁻¹ : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
      !![1, 0; 1, 1] := by
    let invCand : GL (Fin 2) (ZMod 3) := ⟨!![1, 0; 1, 1], !![1, 0; 2, 1], by decide, by decide⟩
    have hmul : invCand * θ γ = 1 := by
      apply Units.ext
      ext i j
      simp only [Units.val_mul, Units.val_one, hθγ_val]
      fin_cases i <;> fin_cases j <;> decide
    rw [← eq_inv_of_mul_eq_one_left hmul]
  have hγB : γ ∈ B := by
    rw [mem_blockParabolicSubgroup_iff]
    constructor <;> intro i j hij <;> rw [borelBlockPartitionTwo_blockOf] at hij
    · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by
        fin_cases i <;> fin_cases j <;> revert hij <;> decide
      decide
    · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by
        fin_cases i <;> fin_cases j <;> revert hij <;> decide
      decide
  have hθγinv_notMem : (θ γ)⁻¹ ∉ B := by
    intro hmem
    rw [mem_blockParabolicSubgroup_iff] at hmem
    have h10 := hmem.1 1 0 (by rw [borelBlockPartitionTwo_blockOf]; decide)
    rw [hθγinv_val] at h10
    simp at h10
  refine ⟨?_, ?_, (twistedOrbitEquiv θ γ).bijective, ?_, ?_⟩
  · intro h
    have h01 := congrArg (fun x : GL (Fin 2) (ZMod 3) ↦
      (x : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1) h
    rw [hθγ_val] at h01
    simp at h01
  · rw [isTwistedConjugate_iff]
    refine ⟨γ, ?_⟩
    rw [inv_mul_cancel, one_mul]
    apply Units.ext
    exact hθγ_val
  · rw [twistedAutomorphicKernel_def]
    have htsum : (∑' x : B,
        Set.indicator ({1} : Set (GL (Fin 2) (ZMod 3))) (fun _ ↦ (1 : ℂ))
          (1⁻¹ * (x : GL (Fin 2) (ZMod 3)) * θ 1)) = 1 := by
      have hsub : ∀ x : B, x ≠ 1 →
          Set.indicator ({1} : Set (GL (Fin 2) (ZMod 3))) (fun _ ↦ (1 : ℂ))
            (1⁻¹ * (x : GL (Fin 2) (ZMod 3)) * θ 1) = 0 := by
        intro x hx
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hx
        apply Subtype.ext
        simpa using hmem
      rw [tsum_eq_single (1 : B) hsub]
      simp
    rw [htsum]
    exact one_ne_zero
  · have h_untwisted : automorphicKernel B
        (Set.indicator {1} (fun _ ↦ (1 : ℂ))) 1 γ = 1 := by
      rw [automorphicKernel_def]
      have hsingle : (∑' x : B, Set.indicator ({1} : Set (GL (Fin 2) (ZMod 3)))
          (fun _ ↦ (1 : ℂ)) (1⁻¹ * (x : GL (Fin 2) (ZMod 3)) * γ)) =
          Set.indicator ({1} : Set (GL (Fin 2) (ZMod 3))) (fun _ ↦ (1 : ℂ))
            (1⁻¹ * ((⟨γ⁻¹, B.inv_mem hγB⟩ : B) : GL (Fin 2) (ZMod 3)) * γ) := by
        refine tsum_eq_single (⟨γ⁻¹, B.inv_mem hγB⟩ : B) fun x hx ↦ ?_
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hx
        apply Subtype.ext
        have h1 : (x : GL (Fin 2) (ZMod 3)) * γ = 1 := by simpa using hmem
        exact eq_inv_of_mul_eq_one_left h1
      simpa using hsingle
    have h_twisted : twistedAutomorphicKernel B θ
        (Set.indicator {1} (fun _ ↦ (1 : ℂ))) 1 γ = 0 := by
      rw [twistedAutomorphicKernel_def]
      have hzero : ∀ x : B,
          Set.indicator ({1} : Set (GL (Fin 2) (ZMod 3))) (fun _ ↦ (1 : ℂ))
            (1⁻¹ * (x : GL (Fin 2) (ZMod 3)) * θ γ) = 0 := by
        intro x
        rw [Set.indicator_of_notMem]
        intro hmem
        have h1 : (x : GL (Fin 2) (ZMod 3)) * θ γ = 1 := by simpa using hmem
        have h2 : (x : GL (Fin 2) (ZMod 3)) = (θ γ)⁻¹ := eq_inv_of_mul_eq_one_left h1
        exact hθγinv_notMem (h2 ▸ x.2)
      simp_rw [hzero]
      exact tsum_zero
    rw [h_untwisted, h_twisted]
    exact one_ne_zero

end Witnesses

end AutomorphicForm
