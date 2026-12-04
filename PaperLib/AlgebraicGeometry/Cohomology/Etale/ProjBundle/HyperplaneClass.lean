module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.FirstChernClass
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FamilyLinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-!
# Relative Projective Space and the Étale Hyperplane First Chern Class

This module establishes the universal pullback naturality $f^* c_1(L) = c_1(f^* L)$ of the small
étale first Chern class via the small étale $\mathbb{G}_m$-torsor of trivializations
$L \to u_* \mathcal{O}_U$, develops relative projective space $\mathbb{P}^{N-1}_S \to S$ over an
arbitrary base scheme $S$ via `AlgebraicGeometry.Proj` of the symmetric algebra (`IsProper`,
arbitrary base change, hyperplane closed immersion $\mathbb{P}^{N-1}_S \hookrightarrow
\mathbb{P}^N_S$, $\mathbb{P}^0_S \cong S$, and $\mathrm{GL}_N(R)$ / family actions), and constructs
the tautological hyperplane class $\xi = c_1(\mathcal{O}(1)) \in
H^2_{\mathrm{ét}}(\mathbb{P}^{N-1}_S, \mu_n)$ together with base-change compatibility, modulus
reduction ($m \mid m'$), hyperplane restriction $\iota^* \xi_{N+1} = \xi_N$,
$\mathrm{GL}_N(R)$-invariance $g^* \xi = \xi$, and vanishing on $\mathbb{P}^0_S$. All proofs use
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.projSpaceScheme`, `PaperLib.projSpaceOver`, `PaperLib.projSpaceProj`,
  `PaperLib.projSpaceBaseChangeIso`, `PaperLib.projSpaceHyperplaneIncl`,
  `PaperLib.projSpaceZeroIso`, `PaperLib.projSpaceGLAut`: relative projective space geometry.
* `PaperLib.lineBundleEtaleTorsor`, `PaperLib.zariskiToEtaleGmH1_lineBundleToZariskiGmH1`,
  `PaperLib.lineBundleToEtaleGmH1_pullback`, `PaperLib.etaleFirstChernClass_pullback`: small étale
  torsor of a line bundle and universal pullback naturality of $c_1$.
* `PaperLib.projSpaceHyperplaneClass`, `PaperLib.projSpaceHyperplaneClassScheme`,
  `PaperLib.projSpaceHyperplaneClass_baseChange`, `PaperLib.projSpaceHyperplaneClass_modReduction`,
  `PaperLib.projSpaceHyperplaneClass_hyperplane`,
  `PaperLib.projSpaceHyperplaneClassScheme_gl_invariant`,
  `PaperLib.projSpaceHyperplaneClass_zero_eq_zero`: $\xi = c_1(\mathcal{O}(1))$ and its
  compatibilities.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter III & Chapter VI.
-/

public noncomputable section

open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace PaperLib

/-! ### 1. Relative Projective Space, Hyperplanes, and `GL_N` Actions -/

section ProjectiveSpaceGeometry

/-- Canonical `ULift.{u} ℤ`-algebra structure on a commutative ring `R : Type u`. -/
@[expose, instance_reducible]
def uliftIntAlgebra (R : Type u) [CommRing R] : Algebra (ULift.{u} ℤ) R where
  algebraMap := (Int.castRingHom R).comp (ULift.ringEquiv (R := ℤ)).toRingHom
  commutes' _ _ := mul_comm _ _
  smul_def' z r := zsmul_eq_mul r z.down

/-- Homogeneous grading on $\mathrm{Sym}_R(R^N)$ defining $\mathbb{P}^{N-1}_R$. -/
abbrev projSpaceGrading (R : Type u) [CommRing R] (N : ℕ) :
    ℕ → Submodule R (SymmetricAlgebra R (Fin N → R)) :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)
/-- Projective $(N - 1)$-space $\mathbb{P}^{N-1}_R = \mathrm{Proj}(\mathrm{Sym}_R(R^N))$. -/
abbrev projSpaceScheme (R : Type u) [CommRing R] (N : ℕ) : Scheme.{u} := Proj (projSpaceGrading R N)
/-- Canonical proper structure morphism $\pi : \mathbb{P}^{N-1}_R \to \mathrm{Spec}(R)$. -/
abbrev projSpaceToSpec (R : Type u) [CommRing R] (N : ℕ) : projSpaceScheme R N ⟶ Spec (.of R) :=
  TauCeti.SymmetricAlgebra.projToSpec R (Fin N → R)
/-- Properness of $\mathbb{P}^{N-1}_R \to \mathrm{Spec}(R)$. -/
instance instIsProperProjSpaceToSpec (R : Type u) [CommRing R] (N : ℕ) :
    IsProper (projSpaceToSpec R N) := TauCeti.SymmetricAlgebra.instIsProperProjToSpec R (Fin N → R)
/-- Unique morphism from any scheme $S$ to $\mathrm{Spec}(\mathbb{Z})$. -/
@[expose] def schemeToSpecULiftZ (S : Scheme.{u}) : S ⟶ Spec (.of (ULift.{u} ℤ)) :=
  specULiftZIsTerminal.from S
/-- Any two morphisms into $\mathrm{Spec}(\mathbb{Z})$ coincide. -/
lemma comp_schemeToSpecULiftZ {T S : Scheme.{u}} (f : T ⟶ S) :
    f ≫ schemeToSpecULiftZ S = schemeToSpecULiftZ T := specULiftZIsTerminal.hom_ext _ _
/-- Relative projective $(N - 1)$-space $\mathbb{P}^{N-1}_S := \mathbb{P}^{N-1}_{\mathbb{Z}}
\times_{\mathrm{Spec}(\mathbb{Z})} S$ over an arbitrary scheme $S$. -/
abbrev projSpaceOver (S : Scheme.{u}) (N : ℕ) : Scheme.{u} :=
  pullback (projSpaceToSpec (ULift.{u} ℤ) N) (schemeToSpecULiftZ S)
/-- Canonical projection $\pi : \mathbb{P}^{N-1}_S \to S$. -/
abbrev projSpaceProj (S : Scheme.{u}) (N : ℕ) : projSpaceOver S N ⟶ S :=
  pullback.snd (projSpaceToSpec (ULift.{u} ℤ) N) (schemeToSpecULiftZ S)
/-- Projection $\mathbb{P}^{N-1}_S \to \mathbb{P}^{N-1}_{\mathbb{Z}}$. -/
abbrev projSpaceToZ (S : Scheme.{u}) (N : ℕ) :
    projSpaceOver S N ⟶ projSpaceScheme (ULift.{u} ℤ) N :=
  pullback.fst (projSpaceToSpec (ULift.{u} ℤ) N) (schemeToSpecULiftZ S)
/-- Properness of $\pi : \mathbb{P}^{N-1}_S \to S$ for every scheme $S$. -/
instance instIsProperProjSpaceProj (S : Scheme.{u}) (N : ℕ) : IsProper (projSpaceProj S N) :=
  inferInstanceAs (IsProper (pullback.snd (projSpaceToSpec (ULift.{u} ℤ) N) (schemeToSpecULiftZ S)))

/-- Base-change morphism $\mathbb{P}^{N-1}_T \to \mathbb{P}^{N-1}_S$ induced by $f : T \to S$. -/
@[expose] def projSpaceBaseChangeMap {T S : Scheme.{u}} (f : T ⟶ S) (N : ℕ) :
    projSpaceOver T N ⟶ projSpaceOver S N :=
  pullback.lift (projSpaceToZ T N) (projSpaceProj T N ≫ f)
    (by rw [Category.assoc, comp_schemeToSpecULiftZ]; exact pullback.condition)
@[reassoc (attr := simp)] lemma projSpaceBaseChangeMap_proj {T S : Scheme.{u}} (f : T ⟶ S) (N : ℕ) :
    projSpaceBaseChangeMap f N ≫ projSpaceProj S N = projSpaceProj T N ≫ f := pullback.lift_snd ..
@[reassoc (attr := simp)] lemma projSpaceBaseChangeMap_toZ {T S : Scheme.{u}} (f : T ⟶ S) (N : ℕ) :
    projSpaceBaseChangeMap f N ≫ projSpaceToZ S N = projSpaceToZ T N := pullback.lift_fst ..
@[simp] lemma projSpaceBaseChangeMap_id (S : Scheme.{u}) (N : ℕ) :
    projSpaceBaseChangeMap (𝟙 S) N = 𝟙 (projSpaceOver S N) :=
  pullback.hom_ext ((projSpaceBaseChangeMap_toZ (𝟙 S) N).trans (Category.id_comp _).symm)
    ((projSpaceBaseChangeMap_proj (𝟙 S) N).trans (by simp))
@[simp]
lemma projSpaceBaseChangeMap_comp {U T S : Scheme.{u}} (g : U ⟶ T) (f : T ⟶ S) (N : ℕ) :
    projSpaceBaseChangeMap (g ≫ f) N =
      projSpaceBaseChangeMap g N ≫ projSpaceBaseChangeMap f N :=
  pullback.hom_ext ((projSpaceBaseChangeMap_toZ _ N).trans (by simp [projSpaceBaseChangeMap_toZ]))
    ((projSpaceBaseChangeMap_proj _ N).trans
      (by rw [Category.assoc, projSpaceBaseChangeMap_proj, projSpaceBaseChangeMap_proj_assoc]))
/-- The base-change square for $\mathbb{P}^{N-1}_T \to \mathbb{P}^{N-1}_S$ is cartesian. -/
theorem isPullback_projSpaceBaseChange {T S : Scheme.{u}} (f : T ⟶ S) (N : ℕ) :
    IsPullback (projSpaceBaseChangeMap f N) (projSpaceProj T N) (projSpaceProj S N) f := by
  refine IsPullback.of_right ?_ (projSpaceBaseChangeMap_proj f N)
    (IsPullback.of_hasPullback (projSpaceToSpec (ULift.{u} ℤ) N) (schemeToSpecULiftZ S))
  simpa only [projSpaceBaseChangeMap_toZ, comp_schemeToSpecULiftZ] using
    IsPullback.of_hasPullback (projSpaceToSpec (ULift.{u} ℤ) N) (schemeToSpecULiftZ T)
/-- Canonical base-change isomorphism $\mathbb{P}^{N-1}_T \cong \mathbb{P}^{N-1}_S \times_S T$. -/
@[expose] def projSpaceBaseChangeIso {T S : Scheme.{u}} (f : T ⟶ S) (N : ℕ) :
    projSpaceOver T N ≅ pullback (projSpaceProj S N) f :=
  (isPullback_projSpaceBaseChange f N).isoPullback
/-- The tautological twisting sheaf $\mathcal{O}(1)$ on $\mathbb{P}^{N-1}_R$. -/
@[expose] def projSpaceO1Scheme (R : Type u) [CommRing R] (N : ℕ) :
    InvertibleSheaf (projSpaceScheme R N) :=
  ⟨Proj.twistingSheaf (projSpaceGrading R N) 1,
    TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (Fin N → R) 1⟩
/-- The tautological twisting sheaf $\mathcal{O}(1)$ on $\mathbb{P}^{N-1}_S$. -/
@[expose] def projSpaceO1 (S : Scheme.{u}) (N : ℕ) : InvertibleSheaf (projSpaceOver S N) :=
  (InvertibleSheaf.pullback (projSpaceToZ S N)).obj (projSpaceO1Scheme (ULift.{u} ℤ) N)
/-- Isomorphism of `InvertibleSheaf` pullbacks along equal morphisms. -/
def invertibleSheafPullbackCongr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (L : InvertibleSheaf Y) :
    (InvertibleSheaf.pullback f).obj L ≅ (InvertibleSheaf.pullback g).obj L :=
  ObjectProperty.isoMk (SheafOfModules.isInvertible X)
    (eqToIso (InvertibleSheaf.pullback_obj_obj f L) ≪≫ (Scheme.Modules.pullbackCongr h).app L.obj ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj g L)).symm)
/-- Base change of $\mathbb{P}^{N-1}_S$ pulls back $\mathcal{O}(1)$ to $\mathcal{O}(1)$. -/
def projSpaceBaseChangeO1Iso {T S : Scheme.{u}} (f : T ⟶ S) (N : ℕ) :
    (InvertibleSheaf.pullback (projSpaceBaseChangeMap f N)).obj (projSpaceO1 S N) ≅
      projSpaceO1 T N :=
  (InvertibleSheaf.pullbackComp (projSpaceBaseChangeMap f N) (projSpaceToZ S N)).app _ ≪≫
    invertibleSheafPullbackCongr (projSpaceBaseChangeMap_toZ f N) _

/-- Coordinate projection $R^{N+1} \to R^N$ dropping the last coordinate. -/
@[expose] def projSpaceHyperplaneLinearMap (R : Type u) [CommRing R] (N : ℕ) :
    (Fin (N + 1) → R) →ₗ[R] (Fin N → R) :=
  { toFun := fun v i ↦ v i.castSucc, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
lemma surjective_projSpaceHyperplaneLinearMap (R : Type u) [CommRing R] (N : ℕ) :
    Function.Surjective (projSpaceHyperplaneLinearMap R N) := fun w ↦
  ⟨Fin.snoc w 0, funext fun i ↦ by simp [projSpaceHyperplaneLinearMap]⟩
/-- Surjective graded homomorphism $\mathrm{Sym}_R(R^{N+1}) \twoheadrightarrow
\mathrm{Sym}_R(R^N)$ cutting out the hyperplane $X_N = 0$. -/
@[expose] def projSpaceHyperplaneGradedHom (R : Type u) [CommRing R] (N : ℕ) :
    GradedRingHom (projSpaceGrading R (N + 1)) (projSpaceGrading R N) :=
  SymmetricAlgebra.gradedMap R (projSpaceHyperplaneLinearMap R N)
lemma surjective_projSpaceHyperplaneGradedHom (R : Type u) [CommRing R] (N : ℕ) :
    Function.Surjective (projSpaceHyperplaneGradedHom R N) := by
  simpa only [Function.Surjective, projSpaceHyperplaneGradedHom, SymmetricAlgebra.gradedMap_apply]
    using SymmetricAlgebra.map_surjective R (projSpaceHyperplaneLinearMap R N)
      (surjective_projSpaceHyperplaneLinearMap R N)
/-- Closed hyperplane immersion $\mathbb{P}^{N-1}_R \hookrightarrow \mathbb{P}^N_R$. -/
@[expose] def projSpaceHyperplaneInclScheme (R : Type u) [CommRing R] (N : ℕ) :
    projSpaceScheme R N ⟶ projSpaceScheme R (N + 1) :=
  Proj.map (projSpaceHyperplaneGradedHom R N)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (surjective_projSpaceHyperplaneGradedHom R N))
instance instIsClosedImmersionProjSpaceHyperplaneInclScheme (R : Type u) [CommRing R] (N : ℕ) :
    IsClosedImmersion (projSpaceHyperplaneInclScheme R N) :=
  Proj.isClosedImmersion_map (projSpaceHyperplaneGradedHom R N) _
    (surjective_projSpaceHyperplaneGradedHom R N)
@[reassoc (attr := simp)] lemma projSpaceHyperplaneInclScheme_toSpec (R : Type u) [CommRing R]
    (N : ℕ) : projSpaceHyperplaneInclScheme R N ≫ projSpaceToSpec R (N + 1) =
      projSpaceToSpec R N := by
  dsimp only [projSpaceHyperplaneInclScheme, projSpaceToSpec]
  rw [← Proj.toSpecCoeff_homogeneousSubmodule, ← Proj.toSpecCoeff_homogeneousSubmodule]
  exact Proj.map_toSpecCoeff (projSpaceGrading R (N + 1)) (projSpaceHyperplaneGradedHom R N) _
    fun r ↦ Subtype.ext ((SymmetricAlgebra.gradedMap_apply R (projSpaceHyperplaneLinearMap R N)
      _).trans (AlgHom.commutes (SymmetricAlgebra.map R (projSpaceHyperplaneLinearMap R N)) r))
/-- Closed hyperplane immersion $\iota : \mathbb{P}^{N-1}_S \hookrightarrow \mathbb{P}^N_S$ over
an arbitrary base scheme $S$. -/
@[expose] def projSpaceHyperplaneIncl (S : Scheme.{u}) (N : ℕ) :
    projSpaceOver S N ⟶ projSpaceOver S (N + 1) :=
  pullback.lift (projSpaceToZ S N ≫ projSpaceHyperplaneInclScheme (ULift.{u} ℤ) N)
    (projSpaceProj S N)
    (by rw [Category.assoc, projSpaceHyperplaneInclScheme_toSpec]; exact pullback.condition)
@[reassoc (attr := simp)] lemma projSpaceHyperplaneIncl_proj (S : Scheme.{u}) (N : ℕ) :
    projSpaceHyperplaneIncl S N ≫ projSpaceProj S (N + 1) = projSpaceProj S N :=
  pullback.lift_snd ..
@[reassoc (attr := simp)] lemma projSpaceHyperplaneIncl_toZ (S : Scheme.{u}) (N : ℕ) :
    projSpaceHyperplaneIncl S N ≫ projSpaceToZ S (N + 1) =
      projSpaceToZ S N ≫ projSpaceHyperplaneInclScheme (ULift.{u} ℤ) N := pullback.lift_fst ..

/-- The hyperplane immersion over $S$ is the base change of the universal one over $\mathbb{Z}$. -/
theorem isPullback_projSpaceHyperplaneIncl (S : Scheme.{u}) (N : ℕ) :
    IsPullback (projSpaceHyperplaneIncl S N) (projSpaceToZ S N) (projSpaceToZ S (N + 1))
      (projSpaceHyperplaneInclScheme (ULift.{u} ℤ) N) := by
  refine IsPullback.of_right ?_ (projSpaceHyperplaneIncl_toZ S N)
    (IsPullback.of_hasPullback (projSpaceToSpec (ULift.{u} ℤ) (N + 1)) (schemeToSpecULiftZ S)).flip
  simpa only [projSpaceHyperplaneIncl_proj, projSpaceHyperplaneInclScheme_toSpec] using
    (IsPullback.of_hasPullback (projSpaceToSpec (ULift.{u} ℤ) N) (schemeToSpecULiftZ S)).flip
instance instIsClosedImmersionProjSpaceHyperplaneIncl (S : Scheme.{u}) (N : ℕ) :
    IsClosedImmersion (projSpaceHyperplaneIncl S N) :=
  MorphismProperty.of_isPullback (isPullback_projSpaceHyperplaneIncl S N).flip inferInstance
/-- Pullback of $\mathcal{O}(1)$ along $\mathbb{P}^{N-1}_R \hookrightarrow \mathbb{P}^N_R$. -/
def projSpaceHyperplaneInclSchemeO1Iso (R : Type u) [CommRing R] (N : ℕ) :
    (InvertibleSheaf.pullback (projSpaceHyperplaneInclScheme R N)).obj
        (projSpaceO1Scheme R (N + 1)) ≅ projSpaceO1Scheme R N :=
  ObjectProperty.isoMk (SheafOfModules.isInvertible _)
    (eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap (projSpaceHyperplaneGradedHom R N)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (surjective_projSpaceHyperplaneGradedHom R N)) 1)
        (TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap _ _ 1))
/-- Pullback of $\mathcal{O}(1)$ along $\iota : \mathbb{P}^{N-1}_S \hookrightarrow
\mathbb{P}^N_S$. -/
def projSpaceHyperplaneInclO1Iso (S : Scheme.{u}) (N : ℕ) :
    (InvertibleSheaf.pullback (projSpaceHyperplaneIncl S N)).obj (projSpaceO1 S (N + 1)) ≅
      projSpaceO1 S N :=
  (InvertibleSheaf.pullbackComp (projSpaceHyperplaneIncl S N) (projSpaceToZ S (N + 1))).app _ ≪≫
    invertibleSheafPullbackCongr (projSpaceHyperplaneIncl_toZ S N) _ ≪≫
    ((InvertibleSheaf.pullbackComp (projSpaceToZ S N)
      (projSpaceHyperplaneInclScheme (ULift.{u} ℤ) N)).app _).symm ≪≫
    (InvertibleSheaf.pullback (projSpaceToZ S N)).mapIso
      (projSpaceHyperplaneInclSchemeO1Iso (ULift.{u} ℤ) N)

/-- Last coordinate generator $X_d \in \mathrm{Sym}_R(R^{d+1})_1$. -/
@[expose] def projSpaceLastCoord (R : Type u) [CommRing R] (d : ℕ) :
    SymmetricAlgebra R (Fin (d + 1) → R) :=
  SymmetricAlgebra.ι R (Fin (d + 1) → R) (Pi.single (Fin.last d) (1 : R))
lemma projSpaceLastCoord_mem (R : Type u) [CommRing R] (d : ℕ) :
    projSpaceLastCoord R d ∈ projSpaceGrading R (d + 1) 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (d + 1) → R) _
/-- On $\mathbb{P}^0_R$, the single standard chart $D_+(X_0)$ covers the whole space. -/
lemma projSpaceZero_basicOpen_eq_top (R : Type u) [CommRing R] :
    Proj.basicOpen (projSpaceGrading R 1) (projSpaceLastCoord R 0) = ⊤ := by
  have hspan : Submodule.span R (Set.range (fun _ : Fin 1 ↦
      (Pi.single (Fin.last 0) (1 : R) : Fin 1 → R))) = ⊤ := by
    rw [eq_top_iff]; intro v _
    rw [show v = v 0 • (Pi.single (Fin.last 0) (1 : R) : Fin 1 → R) by ext i; fin_cases i; simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  simpa [iSup_unique, projSpaceLastCoord] using TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R
    (Fin 1 → R) (fun _ : Fin 1 ↦ (Pi.single (Fin.last 0) (1 : R) : Fin 1 → R)) hspan

/-- For $N = 1$, $\mathbb{P}^0_R \to \mathrm{Spec}(R)$ is an isomorphism. -/
instance instIsIsoProjSpaceToSpecOne (R : Type u) [CommRing R] : IsIso (projSpaceToSpec R 1) := by
  let f := projSpaceLastCoord R 0
  let ι₀ := Proj.awayι (projSpaceGrading R 1) f (projSpaceLastCoord_mem R 0) one_pos
  have hrange : Set.range ι₀ = Set.range (𝟙 (projSpaceScheme R 1)) := by
    simpa [Scheme.Hom.opensRange] using
      congrArg SetLike.coe ((Proj.opensRange_awayι ..).trans (projSpaceZero_basicOpen_eq_top R))
  have hchart_eq : ι₀ = (IsOpenImmersion.isoOfRangeEq ι₀ (𝟙 _) hrange).hom := by
    simpa using (IsOpenImmersion.isoOfRangeEq_hom_fac ι₀ (𝟙 _) hrange).symm
  have : IsIso ι₀ := hchart_eq ▸ inferInstance
  let ev : SymmetricAlgebra R (Fin 1 → R) →ₐ[R] R := SymmetricAlgebra.lift (R := R)
    { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hevf : ev f = 1 := by simp [ev, f, projSpaceLastCoord]
  let φ : HomogeneousLocalization.Away (projSpaceGrading R 1) f →+* R :=
    HomogeneousLocalization.Away.lift (projSpaceGrading R 1) ev.toRingHom
      (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hevf]; exact isUnit_one)
  have hbij : Function.Bijective (algebraMap R
      (HomogeneousLocalization.Away (projSpaceGrading R 1) f)) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨φ, fun r ↦ ?_, fun z ↦ ?_⟩
    · rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
      exact (HomogeneousLocalization.Away.lift_algebraMap ..).trans (ev.commutes r)
    · obtain ⟨m, num, hnum, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
        (projSpaceGrading R 1) (projSpaceLastCoord_mem R 0) z
      let b := Pi.basisFun R (Fin 1); let e := SymmetricAlgebra.equivMvPolynomial b
      have heX : e.symm (MvPolynomial.X 0) = f := e.injective <| by
        rw [AlgEquiv.apply_symm_apply]
        have hb0 : b 0 = Pi.single (Fin.last 0) (1 : R) := by
          ext j; fin_cases j; simp [b, Pi.basisFun_apply]
        dsimp only [f, projSpaceLastCoord]; rw [← hb0]
        exact (SymmetricAlgebra.equivMvPolynomial_ι_apply b 0).symm
      let c : R := (e num).coeff (Finsupp.single 0 m)
      have hq : e num = MvPolynomial.C c * MvPolynomial.X 0 ^ m := by
        have hhom := (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _ b m num).mpr
          (by simpa using hnum)
        conv_lhs => rw [(e num).as_sum]
        rw [Finset.sum_eq_single (Finsupp.single 0 m)]
        · rw [MvPolynomial.monomial_eq,
            Finsupp.prod_single_index (h := fun n e ↦ MvPolynomial.X n ^ e) (pow_zero _)]
        · intro s hs hne; exfalso; apply hne; apply Finsupp.ext; intro j; fin_cases j
          simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using
            hhom (MvPolynomial.mem_support_iff.mp hs)
        · intro hmem; simp [MvPolynomial.notMem_support_iff.mp hmem]
      have hnum_eq : num = algebraMap R _ c * f ^ m := by
        have := congrArg e.symm hq
        rw [e.symm_apply_apply, map_mul, map_pow, heX, ← MvPolynomial.algebraMap_eq,
          AlgEquiv.commutes] at this; exact this
      rw [show φ _ = c by rw [HomogeneousLocalization.Away.lift_mk]; simp [hnum_eq, hevf]]
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.algebraMap_eq_comp,
        RingHom.comp_apply, HomogeneousLocalization.val_fromZeroRingHom,
        SetLike.GradeZero.coe_algebraMap, hnum_eq, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [f, mul_comm]⟩
  have : IsIso (CommRingCat.ofHom (algebraMap R
      (HomogeneousLocalization.Away (projSpaceGrading R 1) f))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso (ι₀ ≫ projSpaceToSpec R 1) := by
    rw [show ι₀ ≫ projSpaceToSpec R 1 = Spec.map (CommRingCat.ofHom (algebraMap R
        (HomogeneousLocalization.Away (projSpaceGrading R 1) f))) by
      dsimp only [ι₀, projSpaceToSpec]
      rw [← Proj.toSpecCoeff_homogeneousSubmodule, Proj.awayι_toSpecCoeff]]; infer_instance
  exact IsIso.of_isIso_comp_left ι₀ (projSpaceToSpec R 1)

/-- For $N = 1$, $\pi : \mathbb{P}^0_S \to S$ is an isomorphism for every scheme $S$. -/
instance instIsIsoProjSpaceProjOne (S : Scheme.{u}) : IsIso (projSpaceProj S 1) :=
  MorphismProperty.pullback_snd (P := MorphismProperty.isomorphisms Scheme.{u})
    (projSpaceToSpec (ULift.{u} ℤ) 1) (schemeToSpecULiftZ S) inferInstance
/-- Canonical isomorphism $\mathbb{P}^0_S \cong S$. -/
@[expose] def projSpaceZeroIso (S : Scheme.{u}) : projSpaceOver S 1 ≅ S :=
  asIso (projSpaceProj S 1)
/-- On $\mathbb{P}^0_R$, $\mathcal{O}(1)$ is trivial. -/
def projSpaceO1ZeroSchemeTrivialIso (R : Type u) [CommRing R] :
    projSpaceO1Scheme R 1 ≅ InvertibleSheaf.trivial (projSpaceScheme R 1) :=
  let eUnit : SheafOfModules.unit (projSpaceScheme R 1).ringCatSheaf ≅
      (projSpaceO1Scheme R 1).obj :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk
      (fun U ↦ (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (projSpaceLastCoord R 0)
        (projSpaceLastCoord_mem R 0) U.unop
        (le_top.trans (projSpaceZero_basicOpen_eq_top R).symm.le)).toModuleIso)
      (fun _ _ f ↦ ModuleCat.hom_ext <| LinearMap.ext fun a ↦
        (Proj.twistingSheaf.res_chartSectionsLinearEquiv 1 (projSpaceLastCoord R 0)
          (projSpaceLastCoord_mem R 0) _ _ f.unop a).symm)
  ObjectProperty.isoMk (SheafOfModules.isInvertible _)
    (eUnit.symm ≪≫ (InvertibleSheaf.trivialObjIsoUnit (projSpaceScheme R 1)).symm)
/-- On $\mathbb{P}^0_S$, $\mathcal{O}(1)$ is trivial for every scheme $S$. -/
def projSpaceO1ZeroTrivialIso (S : Scheme.{u}) :
    projSpaceO1 S 1 ≅ InvertibleSheaf.trivial (projSpaceOver S 1) :=
  (InvertibleSheaf.pullback (projSpaceToZ S 1)).mapIso
      (projSpaceO1ZeroSchemeTrivialIso (ULift.{u} ℤ)) ≪≫
    ObjectProperty.isoMk (SheafOfModules.isInvertible _)
      (eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
        (Scheme.Modules.pullback (projSpaceToZ S 1)).mapIso (InvertibleSheaf.trivialObjIsoUnit _) ≪≫
        Scheme.Modules.pullbackObjUnitIso (projSpaceToZ S 1) ≪≫
        (InvertibleSheaf.trivialObjIsoUnit _).symm)
/-- Linear automorphism of $R^N$ attached to $g \in \mathrm{GL}_N(R)$. -/
@[expose] def matrixGLToLinearEquiv (R : Type u) [CommRing R] (N : ℕ) :
    Matrix.GeneralLinearGroup (Fin N) R →* ((Fin N → R) ≃ₗ[R] (Fin N → R)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin N → R)).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin (n := Fin N) (R := R)).toMonoidHom
/-- The $\mathrm{GL}_N(R)$-action on $\mathbb{P}^{N-1}_R$ over $\mathrm{Spec}(R)$. -/
@[expose] def projSpaceGLAut (R : Type u) [CommRing R] (N : ℕ) :
    Matrix.GeneralLinearGroup (Fin N) R →* Aut (projSpaceScheme R N) :=
  (Proj.symmetricAlgebraAut R).comp (matrixGLToLinearEquiv R N)
@[reassoc (attr := simp)] lemma projSpaceGLAut_hom_toSpec (R : Type u) [CommRing R] (N : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin N) R) :
    (projSpaceGLAut R N g).asIso.hom ≫ projSpaceToSpec R N = projSpaceToSpec R N := by
  change (Proj.symmetricAlgebraAut R (matrixGLToLinearEquiv R N g)).asIso.hom ≫ _ = _
  rw [Proj.symmetricAlgebraAut_apply, Proj.symmetricAlgebraMapIso_hom_projToSpec]

/-- Every $g \in \mathrm{GL}_N(R)$ preserves $\mathcal{O}(1)$ up to canonical isomorphism. -/
def projSpaceGLAutO1Iso (R : Type u) [CommRing R] (N : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin N) R) :
    (InvertibleSheaf.pullback (projSpaceGLAut R N g).asIso.hom).obj (projSpaceO1Scheme R N) ≅
      projSpaceO1Scheme R N :=
  let e := (matrixGLToLinearEquiv R N g).symm
  have hsurj : Function.Surjective (SymmetricAlgebra.gradedMap R e.toLinearMap) := by
    simpa only [Function.Surjective, SymmetricAlgebra.gradedMap_apply] using
      SymmetricAlgebra.map_surjective R e.toLinearMap e.surjective
  have hhom : (projSpaceGLAut R N g).asIso.hom =
      Proj.map (SymmetricAlgebra.gradedMap R e.toLinearMap)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj) := by
    change (Proj.symmetricAlgebraAut R (matrixGLToLinearEquiv R N g)).asIso.hom = _
    rw [Proj.symmetricAlgebraAut_apply, Proj.symmetricAlgebraMapIso_hom]
  ObjectProperty.isoMk (SheafOfModules.isInvertible _)
    (eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫ (Scheme.Modules.pullbackCongr hhom).app _ ≪≫
      @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap (SymmetricAlgebra.gradedMap R e.toLinearMap)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj) 1)
        (TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap _ _ 1))

end ProjectiveSpaceGeometry

/-! ### 2. Small Étale $\mathbb{G}_m$-Torsor of a Line Bundle and Pullback Naturality -/

section EtaleLineBundleTorsor

/-- Underlying unit of a section of `X.smallEtaleGm` viewed in `GrpCat`. -/
def etaleGmToUnit {X : Scheme.{u}} (U : X.Etale) :
    ((abelianSheafToGrpSheaf X.smallEtaleTopology).obj X.smallEtaleGm).obj.obj (op U) ≃*
      Γ(((Scheme.Etale.forget X).obj U).left, ⊤)ˣ :=
  (abelianSheafToGrpSheafObjEquiv X.smallEtaleGm (op U)).symm.trans
    (MulEquiv.mk (Multiplicative.toAdd.trans Additive.toMul :
      Multiplicative (Additive Γ(((Scheme.Etale.forget X).obj U).left, ⊤)ˣ) ≃
        Γ(((Scheme.Etale.forget X).obj U).left, ⊤)ˣ) (fun _ _ ↦ rfl))
private lemma etaleGmToUnit_ofAdd {X : Scheme.{u}} (U : X.Etale)
    (a : X.smallEtaleGm.obj.obj (op U)) :
    (etaleGmToUnit U (abelianSheafToGrpSheafObjEquiv X.smallEtaleGm (op U) (.ofAdd a))).val =
      a.toMul.val := by
  dsimp only [etaleGmToUnit]; rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]; rfl
private lemma etaleGmToUnit_map {X : Scheme.{u}} {U V : X.Etale} (h : V ⟶ U)
    (g : ((abelianSheafToGrpSheaf X.smallEtaleTopology).obj X.smallEtaleGm).obj.obj (op U)) :
    (etaleGmToUnit V (((abelianSheafToGrpSheaf _).obj X.smallEtaleGm).obj.map h.op g)).val =
      ((Scheme.Etale.forget X).map h).left.appTop (etaleGmToUnit U g).val := by
  have hmap := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv X.smallEtaleGm h.op
    ((abelianSheafToGrpSheafObjEquiv X.smallEtaleGm (op U)).symm g)
  rw [MulEquiv.apply_symm_apply] at hmap; rw [hmap]; dsimp only [etaleGmToUnit]
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]; rfl
private abbrev etaleObj {X : Scheme.{u}} (U : X.Etale) : Scheme.{u} :=
  ((Scheme.Etale.forget X).obj U).left
private abbrev etaleHom {X : Scheme.{u}} (U : X.Etale) : etaleObj U ⟶ X :=
  ((Scheme.Etale.forget X).obj U).hom
private abbrev etaleMap {X : Scheme.{u}} {U V : X.Etale} (h : V ⟶ U) : etaleObj V ⟶ etaleObj U :=
  ((Scheme.Etale.forget X).map h).left
private lemma etaleHom_comp {X : Scheme.{u}} {U V : X.Etale} (h : V ⟶ U) :
    etaleMap h ≫ etaleHom U = etaleHom V := Over.w ((Scheme.Etale.forget X).map h)
private lemma etaleHom_preimage {X : Scheme.{u}} {U V : X.Etale} (h : V ⟶ U) (W : X.Opens) :
    etaleHom V ⁻¹ᵁ W = etaleMap h ⁻¹ᵁ (etaleHom U ⁻¹ᵁ W) := by
  ext x; change (etaleHom V).base x ∈ W ↔ (etaleHom U).base ((etaleMap h).base x) ∈ W
  rw [← Scheme.Hom.comp_apply, etaleHom_comp h]
private lemma schemeHom_app_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (W : Y.Opens)
    (r : Γ(Y, W)) :
    X.presheaf.map (eqToHom (by rw [h] : g ⁻¹ᵁ W = f ⁻¹ᵁ W)).op (f.app W r) = g.app W r := by
  subst h; simp
private lemma schemeHom_comp_app_eq {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (heq : f ≫ g = h) (W : Z.Opens) (r : Γ(Z, W)) :
    X.presheaf.map (eqToHom (by rw [← heq]; rfl : h ⁻¹ᵁ W = f ⁻¹ᵁ (g ⁻¹ᵁ W))).op
      (f.app (g ⁻¹ᵁ W) (g.app W r)) = h.app W r := by
  subst heq
  change X.presheaf.map (eqToHom (rfl : f ⁻¹ᵁ (g ⁻¹ᵁ W) = f ⁻¹ᵁ (g ⁻¹ᵁ W))).op
      (f.app (g ⁻¹ᵁ W) (g.app W r)) = (f ≫ g).app W r
  rw [eqToHom_refl, op_id, X.presheaf.map_id, Scheme.Hom.comp_app]; rfl
private lemma schemeHom_naturality_apply {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens}
    (i : V ⟶ U) (r : Γ(Y, U)) :
    X.presheaf.map ((Opens.map f.base).map i).op (f.app U r) = f.app V (Y.presheaf.map i.op r) :=
  ConcreteCategory.congr_hom (f.naturality i.op).symm r
private lemma isUnit_of_locally_isUnit {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens)
    (V : X.Opens) (iUV : ∀ i, U i ⟶ V) (hcov : V ≤ ⨆ i, U i) (a : Γ(X, V))
    (h : ∀ i, IsUnit (X.presheaf.map (iUV i).op a)) : IsUnit a := by
  let invL (i : ι) : Γ(X, U i) := (h i).unit⁻¹.val
  obtain ⟨b, hb, -⟩ := X.sheaf.existsUnique_gluing' U V iUV hcov invL fun i j ↦ by
    let l : U i ⊓ U j ⟶ U i := homOfLE inf_le_left; let r : U i ⊓ U j ⟶ U j := homOfLE inf_le_right
    have hL : X.presheaf.map l.op (invL i) * X.presheaf.map (l ≫ iUV i).op a = 1 := by
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← map_mul]; simp [invL]
    have hR : X.presheaf.map r.op (invL j) * X.presheaf.map (r ≫ iUV j).op a = 1 := by
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← map_mul]; simp [invL]
    have heq : l ≫ iUV i = r ≫ iUV j := Subsingleton.elim _ _
    have hu : IsUnit (X.presheaf.map (r ≫ iUV j).op a) := by
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      exact (h j).map (X.presheaf.map r.op).hom
    exact hu.mul_right_cancel ((heq ▸ hL).trans hR.symm)
  exact (Units.mkOfMulEqOne a b (X.sheaf.eq_of_locally_eq' U V iUV hcov _ _ fun i ↦ by
    rw [map_mul, map_one, hb i]; exact (h i).unit.val_inv)).isUnit
private def schemeModulesHomMk {X : Scheme.{u}} {M N : X.Modules}
    (app : ∀ W : X.Opens, Γ(M, W) → Γ(N, W)) (map_add : ∀ W a b, app W (a + b) = app W a + app W b)
    (map_smul : ∀ W (r : Γ(X, W)) a, app W (r • a) = r • app W a)
    (naturality : ∀ {W₁ W₂ : X.Opens} (i : W₂ ⟶ W₁) (a : Γ(M, W₁)),
      app W₂ (M.presheaf.map i.op a) = N.presheaf.map i.op (app W₁ a)) : M ⟶ N :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimage
    { app W := ModuleCat.ofHom (X := M.val.obj W) (Y := N.val.obj W)
        { toFun := app W.unop, map_add' := map_add W.unop, map_smul' := map_smul W.unop }
      naturality i := ModuleCat.hom_ext <| LinearMap.ext fun a ↦ naturality i.unop a }
private lemma schemeModules_ext {X : Scheme.{u}} {M N : X.Modules} {φ ψ : M ⟶ N}
    (h : ∀ (W : X.Opens) (s : Γ(M, W)), φ.app W s = ψ.app W s) : φ = ψ :=
  Scheme.Modules.hom_ext _ _ fun W ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext (h W)
private abbrev pushforwardUnitApp {X U : Scheme.{u}} {u : U ⟶ X} {M : X.Modules}
    (α : M ⟶ (Scheme.Modules.pushforward u).obj (𝟙_ U.Modules)) (W : X.Opens) (s : Γ(M, W)) :
    Γ(U, u ⁻¹ᵁ W) := α.app W s
private lemma pushforwardUnitApp_add {X U : Scheme.{u}} {u : U ⟶ X} {M : X.Modules}
    (α : M ⟶ (Scheme.Modules.pushforward u).obj (𝟙_ U.Modules)) (W : X.Opens) (s₁ s₂ : Γ(M, W)) :
    pushforwardUnitApp α W (s₁ + s₂) = pushforwardUnitApp α W s₁ + pushforwardUnitApp α W s₂ :=
  map_add (α.app W).hom s₁ s₂
private lemma pushforwardUnitApp_smul {X U : Scheme.{u}} {u : U ⟶ X} {M : X.Modules}
    (α : M ⟶ (Scheme.Modules.pushforward u).obj (𝟙_ U.Modules)) (W : X.Opens) (r : Γ(X, W))
    (s : Γ(M, W)) : pushforwardUnitApp α W (r • s) = u.app W r * pushforwardUnitApp α W s :=
  Scheme.Modules.Hom.app_smul α r s
private lemma pushforwardUnitApp_map {X U : Scheme.{u}} {u : U ⟶ X} {M : X.Modules}
    (α : M ⟶ (Scheme.Modules.pushforward u).obj (𝟙_ U.Modules)) {W₁ W₂ : X.Opens} (i : W₂ ⟶ W₁)
    (s : Γ(M, W₁)) : pushforwardUnitApp α W₂ (M.presheaf.map i.op s) =
      U.presheaf.map ((Opens.map u.base).map i).op (pushforwardUnitApp α W₁ s) :=
  α.mapPresheaf.naturality_apply i.op s
private abbrev EtaleLineBundleTriv {X : Scheme.{u}} (L : InvertibleSheaf X) (U : X.Etale) :
    Type u :=
  { α : L.obj ⟶ (Scheme.Modules.pushforward (etaleHom U)).obj (𝟙_ (etaleObj U).Modules) //
    ∀ (W : X.Opens) (s : Γ(L.obj, W)), L.obj.nonvanishingLocus s = W →
      IsUnit (pushforwardUnitApp α W s) }

/-- Canonical restriction morphism `u_* 𝒪_U ⟶ v_* 𝒪_V` in `X.Modules` for `h : V ⟶ U`. -/
private def etalePushforwardUnitMap {X : Scheme.{u}} {U V : X.Etale} (h : V ⟶ U) :
    (Scheme.Modules.pushforward (etaleHom U)).obj (𝟙_ (etaleObj U).Modules) ⟶
      (Scheme.Modules.pushforward (etaleHom V)).obj (𝟙_ (etaleObj V).Modules) :=
  schemeModulesHomMk
    (fun W r ↦ (etaleObj V).presheaf.map (eqToHom (etaleHom_preimage h W)).op
      ((etaleMap h).app (etaleHom U ⁻¹ᵁ W) (show Γ(etaleObj U, etaleHom U ⁻¹ᵁ W) from r)))
    (fun W a b ↦ by
      let a' : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W) := a; let b' : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W) := b
      change (etaleObj V).presheaf.map _ ((etaleMap h).app _ (a' + b')) = _ + _
      rw [map_add, map_add])
    (fun W r a ↦ by
      let a' : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W) := a
      change (etaleObj V).presheaf.map (eqToHom _).op
          ((etaleMap h).app _ ((etaleHom U).app W r * a')) =
        (etaleHom V).app W r * (etaleObj V).presheaf.map (eqToHom _).op ((etaleMap h).app _ a')
      rw [map_mul, map_mul]; congr 1
      exact schemeHom_comp_app_eq (etaleHom_comp h) W r)
    (fun {W₁ W₂} i r ↦ by
      let r' : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W₁) := r
      change (etaleObj V).presheaf.map (eqToHom _).op
          ((etaleMap h).app _
            ((etaleObj U).presheaf.map ((Opens.map (etaleHom U).base).map i).op r')) =
        (etaleObj V).presheaf.map ((Opens.map (etaleHom V).base).map i).op
          ((etaleObj V).presheaf.map (eqToHom _).op ((etaleMap h).app _ r'))
      rw [← schemeHom_naturality_apply (etaleMap h), ← (etaleObj V).presheaf.map_comp_apply,
        ← (etaleObj V).presheaf.map_comp_apply]; rfl)
private lemma etalePushforwardUnitMap_id {X : Scheme.{u}} (U : X.Etale) :
    etalePushforwardUnitMap (𝟙 U) = 𝟙 _ := schemeModules_ext fun W r ↦ by
  let r' : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W) := r
  change (etaleObj U).presheaf.map (eqToHom _).op ((etaleMap (𝟙 U)).app _ r') = r'
  have h1 := schemeHom_app_eq_of_eq (show etaleMap (𝟙 U) = 𝟙 (etaleObj U) by simp [etaleMap])
    (etaleHom U ⁻¹ᵁ W) r'
  rw [Scheme.Hom.id_app] at h1; exact h1
private lemma etalePushforwardUnitMap_comp {X : Scheme.{u}} {U V Z : X.Etale}
    (h₁ : Z ⟶ V) (h₂ : V ⟶ U) :
    etalePushforwardUnitMap (h₁ ≫ h₂) =
      etalePushforwardUnitMap h₂ ≫ etalePushforwardUnitMap h₁ := schemeModules_ext fun W r ↦ by
  let r' : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W) := r
  change (etaleObj Z).presheaf.map (eqToHom (etaleHom_preimage (h₁ ≫ h₂) W)).op
      ((etaleMap (h₁ ≫ h₂)).app _ r') =
    (etaleObj Z).presheaf.map (eqToHom (etaleHom_preimage h₁ W)).op ((etaleMap h₁).app _
      ((etaleObj V).presheaf.map (eqToHom (etaleHom_preimage h₂ W)).op ((etaleMap h₂).app _ r')))
  rw [← schemeHom_comp_app_eq (show etaleMap h₁ ≫ etaleMap h₂ = etaleMap (h₁ ≫ h₂) from rfl),
    ← schemeHom_naturality_apply (etaleMap h₁), ← (etaleObj Z).presheaf.map_comp_apply,
    ← (etaleObj Z).presheaf.map_comp_apply]; rfl
private def openPreimageBaseChangeMap {X : Scheme.{u}} (W : X.Opens) (U : X.Etale) :
    etaleObj ((W.ι).smallEtaleBaseChange.obj U) ⟶ etaleObj U :=
  (Comma.leftIso ((W.ι).smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
    pullback.fst (etaleHom U) W.ι
private lemma isOpenImmersion_openPreimageBaseChangeMap {X : Scheme.{u}} (W : X.Opens)
    (U : X.Etale) : IsOpenImmersion (openPreimageBaseChangeMap W U) := by
  have : IsOpenImmersion (pullback.fst (etaleHom U) W.ι) :=
    MorphismProperty.pullback_fst (P := @IsOpenImmersion) (etaleHom U) W.ι inferInstance
  dsimp only [openPreimageBaseChangeMap]; infer_instance
private lemma range_openPreimageBaseChangeMap {X : Scheme.{u}} (W : X.Opens) (U : X.Etale) :
    Set.range (openPreimageBaseChangeMap W U) = Set.range (etaleHom U ⁻¹ᵁ W).ι := by
  let e := Comma.leftIso ((W.ι).smallEtaleBaseChangeCompForgetIso.app U)
  have he_surj : Function.Surjective e.hom.base :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).surjective
  rw [show openPreimageBaseChangeMap W U = e.hom ≫ pullback.fst (etaleHom U) W.ι from rfl,
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, he_surj.range_eq, Set.image_univ]
  ext x; simp only [Scheme.Opens.range_ι, Set.mem_range]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hc : W.ι.base (pullback.snd (etaleHom U) W.ι z) = (etaleHom U).base x := by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hz]
    change (etaleHom U).base x ∈ (W : Set X)
    rw [← Scheme.Opens.range_ι, ← hc]; exact ⟨_, rfl⟩
  · obtain ⟨y, hy⟩ : (etaleHom U).base x ∈ Set.range W.ι := (Scheme.Opens.range_ι W).symm ▸ hx
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    exact ⟨z, hz1⟩
private def openPreimageBaseChangeIso {X : Scheme.{u}} (W : X.Opens) (U : X.Etale) :
    etaleObj ((W.ι).smallEtaleBaseChange.obj U) ≅ (etaleHom U ⁻¹ᵁ W).toScheme :=
  @IsOpenImmersion.isoOfRangeEq _ _ _ _ _ (isOpenImmersion_openPreimageBaseChangeMap W U)
    inferInstance (range_openPreimageBaseChangeMap W U)
private lemma openPreimageBaseChangeIso_hom_ι {X : Scheme.{u}} (W : X.Opens) (U : X.Etale) :
    (openPreimageBaseChangeIso W U).hom ≫ (etaleHom U ⁻¹ᵁ W).ι = openPreimageBaseChangeMap W U :=
  @IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _ _ _
    (isOpenImmersion_openPreimageBaseChangeMap W U) inferInstance
    (range_openPreimageBaseChangeMap W U)
private def preimageSectionsPresheaf {X : Scheme.{u}} (W : X.Opens) :
    X.Etaleᵒᵖ ⥤ CommRingCat.{u} where
  obj U := Γ(etaleObj U.unop, etaleHom U.unop ⁻¹ᵁ W)
  map {U V} h := (etaleMap h.unop).app (etaleHom U.unop ⁻¹ᵁ W) ≫
    (etaleObj V.unop).presheaf.map (eqToHom (etaleHom_preimage h.unop W)).op
  map_id U := CommRingCat.hom_ext <| RingHom.ext fun r ↦ by
    change (etaleObj U.unop).presheaf.map (eqToHom _).op ((etaleMap (𝟙 U.unop)).app _ r) = r
    have h1 := schemeHom_app_eq_of_eq
      (show etaleMap (𝟙 U.unop) = 𝟙 (etaleObj U.unop) by simp [etaleMap])
      (etaleHom U.unop ⁻¹ᵁ W) r
    rw [Scheme.Hom.id_app] at h1; exact h1
  map_comp {U V Z} h₁ h₂ := CommRingCat.hom_ext <| RingHom.ext fun r ↦ by
    change (etaleObj Z.unop).presheaf.map (eqToHom (etaleHom_preimage (h₁ ≫ h₂).unop W)).op
        ((etaleMap (h₁ ≫ h₂).unop).app _ r) =
      (etaleObj Z.unop).presheaf.map (eqToHom (etaleHom_preimage h₂.unop W)).op
        ((etaleMap h₂.unop).app _ ((etaleObj V.unop).presheaf.map
          (eqToHom (etaleHom_preimage h₁.unop W)).op ((etaleMap h₁.unop).app _ r)))
    rw [← schemeHom_comp_app_eq
        (show etaleMap h₂.unop ≫ etaleMap h₁.unop = etaleMap (h₁ ≫ h₂).unop from rfl),
      ← schemeHom_naturality_apply (etaleMap h₂.unop),
      ← (etaleObj Z.unop).presheaf.map_comp_apply,
      ← (etaleObj Z.unop).presheaf.map_comp_apply]; rfl
private lemma isSheaf_preimageSections {X : Scheme.{u}} (W : X.Opens) :
    Presieve.IsSheaf X.smallEtaleTopology
      (preimageSectionsPresheaf W ⋙ CategoryTheory.forget CommRingCat.{u}) := by
  let F := ((W.ι).smallEtalePushforward CommRingCat.{u}).obj W.toScheme.smallEtaleStructureSheaf
  have hF : Presieve.IsSheaf X.smallEtaleTopology
      (F.obj ⋙ CategoryTheory.forget CommRingCat.{u}) :=
    have := Scheme.hasSheafCompose_smallEtaleTopology X (CategoryTheory.forget CommRingCat.{u})
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose _ (CategoryTheory.forget CommRingCat.{u})).obj F).property
  let e : preimageSectionsPresheaf W ≅ F.obj := NatIso.ofComponents
    (fun U ↦ (etaleHom U.unop ⁻¹ᵁ W).topIso.symm ≪≫
      Scheme.Γ.mapIso (openPreimageBaseChangeIso W U.unop).op)
    (fun {U V} h ↦ by
      let h' := h.unop; let g := etaleMap ((W.ι).smallEtaleBaseChange.map h')
      have hnat : g ≫ (Comma.leftIso ((W.ι).smallEtaleBaseChangeCompForgetIso.app U.unop)).hom =
          (Comma.leftIso ((W.ι).smallEtaleBaseChangeCompForgetIso.app V.unop)).hom ≫
            ((Over.pullback W.ι).map ((Scheme.Etale.forget X).map h')).left :=
        congrArg CommaMorphism.left ((W.ι).smallEtaleBaseChangeCompForgetIso.hom.naturality h')
      have hfst : g ≫ openPreimageBaseChangeMap W U.unop =
          openPreimageBaseChangeMap W V.unop ≫ etaleMap h' := by
        dsimp only [openPreimageBaseChangeMap]; rw [← Category.assoc, hnat, Category.assoc]
        change _ ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
        rw [pullback.lift_fst, Category.assoc]
      have hmap : g ≫ (openPreimageBaseChangeIso W U.unop).hom =
          (openPreimageBaseChangeIso W V.unop).hom ≫
            ((etaleObj V.unop).isoOfEq (etaleHom_preimage h' W)).hom ≫
            (etaleMap h' ∣_ (etaleHom U.unop ⁻¹ᵁ W)) := by
        rw [← cancel_mono (etaleHom U.unop ⁻¹ᵁ W).ι, Category.assoc,
          openPreimageBaseChangeIso_hom_ι, hfst, Category.assoc, Category.assoc,
          morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc, ← openPreimageBaseChangeIso_hom_ι,
          Category.assoc]
      have happ : (etaleMap h' ∣_ (etaleHom U.unop ⁻¹ᵁ W)).appTop ≫
            (etaleMap h' ⁻¹ᵁ (etaleHom U.unop ⁻¹ᵁ W)).topIso.hom =
          (etaleHom U.unop ⁻¹ᵁ W).topIso.hom ≫ (etaleMap h').app (etaleHom U.unop ⁻¹ᵁ W) := by
        rw [morphismRestrict_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
        exact (Category.assoc ((etaleMap h').app _) _ _).trans <|
          (congrArg ((etaleMap h').app _ ≫ ·)
            (((etaleObj V.unop).presheaf.map_comp _ _).symm.trans
              (congrArg (etaleObj V.unop).presheaf.map (Subsingleton.elim _ _)))).trans
            ((etaleMap h').naturality (eqToHom (Scheme.Opens.ι_image_top _).symm).op).symm
      have heq_app : ((etaleObj V.unop).isoOfEq (etaleHom_preimage h' W)).hom.appTop ≫
            (etaleHom V.unop ⁻¹ᵁ W).topIso.hom =
          (etaleMap h' ⁻¹ᵁ (etaleHom U.unop ⁻¹ᵁ W)).topIso.hom ≫
            (etaleObj V.unop).presheaf.map (eqToHom (etaleHom_preimage h' W)).op := by
        rw [Scheme.isoOfEq_hom, Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom,
          Scheme.Opens.topIso_hom]
        exact (((etaleObj V.unop).presheaf.map_comp _ _).symm.trans
          (congrArg (etaleObj V.unop).presheaf.map (Subsingleton.elim _ _))).trans
          ((etaleObj V.unop).presheaf.map_comp _ _)
      change ((etaleMap h').app (etaleHom U.unop ⁻¹ᵁ W) ≫
            (etaleObj V.unop).presheaf.map (eqToHom (etaleHom_preimage h' W)).op) ≫
          (etaleHom V.unop ⁻¹ᵁ W).topIso.inv ≫ (openPreimageBaseChangeIso W V.unop).hom.appTop =
        (etaleHom U.unop ⁻¹ᵁ W).topIso.inv ≫ (openPreimageBaseChangeIso W U.unop).hom.appTop ≫
          g.appTop
      have happTop : (openPreimageBaseChangeIso W U.unop).hom.appTop ≫ g.appTop =
          (etaleMap h' ∣_ (etaleHom U.unop ⁻¹ᵁ W)).appTop ≫
            ((etaleObj V.unop).isoOfEq (etaleHom_preimage h' W)).hom.appTop ≫
            (openPreimageBaseChangeIso W V.unop).hom.appTop := by
        rw [← Scheme.Hom.comp_appTop, hmap, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
          Category.assoc]
      rw [happTop, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ (openPreimageBaseChangeIso W V.unop).hom.appTop) ?_
      rw [← cancel_epi (etaleHom U.unop ⁻¹ᵁ W).topIso.hom, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc, ← cancel_mono (etaleHom V.unop ⁻¹ᵁ W).topIso.hom, Category.assoc,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, heq_app,
        ← Category.assoc, ← Category.assoc, happ, Category.assoc])
  exact Presieve.isSheaf_iso X.smallEtaleTopology (Functor.isoWhiskerRight e.symm _) hF
private def nonvanishingSectionEquiv {X : Scheme.{u}} (L : InvertibleSheaf X) (W W' : X.Opens)
    (s₀ : Γ(L.obj, W)) (hs₀ : L.obj.nonvanishingLocus s₀ = W) :
    Γ(X, W ⊓ W') ≃ₗ[Γ(X, W ⊓ W')] Γ(L.obj, W ⊓ W') :=
  LinearEquiv.ofBijective
    { toFun := fun r ↦ r • L.obj.presheaf.map (homOfLE (inf_le_left : W ⊓ W' ≤ W)).op s₀
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun a b ↦ mul_smul a b _ }
    (by
      simpa [Category.comp_id] using
        (Scheme.Modules.le_nonvanishingLocus_iff s₀ (𝟙 W)).mp hs₀.symm.le (W ⊓ W')
          (homOfLE inf_le_left))
private def etaleTrivOfNonvanishingSection {X : Scheme.{u}} (L : InvertibleSheaf X)
    (W : X.Opens) (s₀ : Γ(L.obj, W)) (hs₀ : L.obj.nonvanishingLocus s₀ = W)
    (U : X.Etale) (hU : etaleHom U ⁻¹ᵁ W = ⊤) : EtaleLineBundleTriv L U := by
  let u := etaleHom U
  let eqv (W' : X.Opens) := nonvanishingSectionEquiv L W W' s₀ hs₀
  have hpre (W' : X.Opens) : u ⁻¹ᵁ W' = u ⁻¹ᵁ (W ⊓ W') := by
    rw [Scheme.Hom.preimage_inf, hU, top_inf_eq]
  let α : L.obj ⟶ (Scheme.Modules.pushforward u).obj (𝟙_ (etaleObj U).Modules) :=
    schemeModulesHomMk
      (fun W' s ↦ (etaleObj U).presheaf.map (eqToHom (hpre W')).op
        (u.app (W ⊓ W') ((eqv W').symm
          (L.obj.presheaf.map (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op s))))
      (fun _ _ _ ↦ by rw [map_add, map_add, map_add, map_add]; rfl)
      (fun W' r s ↦ by
        change (etaleObj U).presheaf.map (eqToHom _).op (u.app _ ((eqv W').symm
            (L.obj.presheaf.map (homOfLE inf_le_right).op (r • s)))) =
          u.app W' r * (etaleObj U).presheaf.map (eqToHom _).op (u.app _ _)
        rw [L.obj.map_smul, map_smul, smul_eq_mul, map_mul, map_mul]; congr 1
        rw [← schemeHom_naturality_apply u, ← (etaleObj U).presheaf.map_comp_apply,
          show ((Opens.map u.base).map (homOfLE (inf_le_right : W ⊓ W' ≤ W'))).op ≫
            (eqToHom (hpre W')).op = 𝟙 _ from Subsingleton.elim _ _,
          (etaleObj U).presheaf.map_id, ConcreteCategory.id_apply])
      (fun {W₁ W₂} i s ↦ by
        have hcoef : X.presheaf.map (homOfLE (inf_le_inf_left W i.le)).op
              ((eqv W₁).symm (L.obj.presheaf.map (homOfLE inf_le_right).op s)) =
            (eqv W₂).symm (L.obj.presheaf.map (homOfLE inf_le_right).op
              (L.obj.presheaf.map i.op s)) := by
          apply (eqv W₂).injective; rw [LinearEquiv.apply_symm_apply]
          have h0 := (eqv W₁).apply_symm_apply
            (L.obj.presheaf.map (homOfLE (inf_le_right : W ⊓ W₁ ≤ W₁)).op s)
          have h1 := congrArg (L.obj.presheaf.map (homOfLE (inf_le_inf_left W i.le)).op) h0
          dsimp only [eqv, nonvanishingSectionEquiv, LinearEquiv.ofBijective_apply,
            LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
          rw [L.obj.map_smul, ← L.obj.presheaf.map_comp_apply,
            ← L.obj.presheaf.map_comp_apply] at h1
          exact h1.trans (by rw [← L.obj.presheaf.map_comp_apply]; rfl)
        change (etaleObj U).presheaf.map (eqToHom _).op (u.app _ _) =
          (etaleObj U).presheaf.map ((Opens.map u.base).map i).op
            ((etaleObj U).presheaf.map (eqToHom _).op (u.app _ _))
        rw [← hcoef, ← schemeHom_naturality_apply u, ← (etaleObj U).presheaf.map_comp_apply,
          ← (etaleObj U).presheaf.map_comp_apply]; rfl)
  refine ⟨α, fun W' s hs ↦ ?_⟩
  let s' := L.obj.presheaf.map (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op s
  let r := (eqv W').symm s'
  have hr : r • L.obj.presheaf.map (homOfLE (inf_le_left : W ⊓ W' ≤ W)).op s₀ = s' :=
    (eqv W').apply_symm_apply _
  obtain ⟨r', hr'⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (s := s')
    (by rw [Scheme.Modules.nonvanishingLocus_map, hs, inf_eq_left.mpr inf_le_right])
    (L.obj.presheaf.map (homOfLE (inf_le_left : W ⊓ W' ≤ W)).op s₀)
  have hunit : IsUnit r := (Units.mkOfMulEqOne r r' <| (eqv W').injective <| by
    dsimp only [eqv, nonvanishingSectionEquiv, LinearEquiv.ofBijective_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [mul_comm, mul_smul, hr, one_smul]; exact hr').isUnit
  exact (hunit.map (u.app (W ⊓ W')).hom).map ((etaleObj U).presheaf.map (eqToHom (hpre W')).op).hom
private def etaleTrivSmul {X : Scheme.{u}} (L : InvertibleSheaf X) (U : X.Etale)
    (g : ((abelianSheafToGrpSheaf X.smallEtaleTopology).obj X.smallEtaleGm).obj.obj (op U))
    (α : EtaleLineBundleTriv L U) : EtaleLineBundleTriv L U :=
  let u := etaleHom U
  let r : Γ(etaleObj U, ⊤)ˣ := (etaleGmToUnit U g)⁻¹
  ⟨schemeModulesHomMk
    (fun W s ↦ (etaleObj U).presheaf.map (homOfLE le_top).op r.val * pushforwardUnitApp α.1 W s)
    (fun W s₁ s₂ ↦ by
      change _ * pushforwardUnitApp α.1 W (s₁ + s₂) = _ * _ + _ * _
      rw [pushforwardUnitApp_add, mul_add])
    (fun W c s ↦ by
      change _ * pushforwardUnitApp α.1 W (c • s) = u.app W c * (_ * pushforwardUnitApp α.1 W s)
      rw [pushforwardUnitApp_smul]; ring)
    (fun {W₁ W₂} i s ↦ by
      change _ * pushforwardUnitApp α.1 W₂ (L.obj.presheaf.map i.op s) =
        (etaleObj U).presheaf.map ((Opens.map u.base).map i).op (_ * pushforwardUnitApp α.1 W₁ s)
      rw [map_mul, ← (etaleObj U).presheaf.map_comp_apply, pushforwardUnitApp_map]; rfl),
    fun W s hs ↦ show IsUnit ((etaleObj U).presheaf.map (homOfLE le_top).op r.val *
      pushforwardUnitApp α.1 W s) from
      (r.isUnit.map ((etaleObj U).presheaf.map (homOfLE le_top).op).hom).mul (α.2 W s hs)⟩

@[instance_reducible]
private def etaleTrivMulAction {X : Scheme.{u}} (L : InvertibleSheaf X) (U : X.Etale) :
    MulAction (((abelianSheafToGrpSheaf X.smallEtaleTopology).obj X.smallEtaleGm).obj.obj (op U))
      (EtaleLineBundleTriv L U) where
  smul := etaleTrivSmul L U
  one_smul α := Subtype.ext (schemeModules_ext fun W s ↦ by
    change (etaleObj U).presheaf.map (homOfLE le_top).op (etaleGmToUnit U 1)⁻¹.val *
        pushforwardUnitApp α.1 W s = pushforwardUnitApp α.1 W s
    rw [map_one, inv_one, Units.val_one, map_one, one_mul])
  mul_smul g₁ g₂ α := Subtype.ext (schemeModules_ext fun W s ↦ by
    change (etaleObj U).presheaf.map (homOfLE le_top).op (etaleGmToUnit U (g₁ * g₂))⁻¹.val *
        pushforwardUnitApp α.1 W s = _ * (_ * pushforwardUnitApp α.1 W s)
    have hmul : (etaleGmToUnit U (g₁ * g₂))⁻¹.val =
        (etaleGmToUnit U g₁)⁻¹.val * (etaleGmToUnit U g₂)⁻¹.val := by
      rw [map_mul, mul_inv, Units.val_mul, mul_comm]
    rw [hmul, map_mul, mul_assoc])
private lemma etaleTrivSmul_map {X : Scheme.{u}} (L : InvertibleSheaf X) {U V : X.Etale}
    (h : V ⟶ U)
    (g : ((abelianSheafToGrpSheaf X.smallEtaleTopology).obj X.smallEtaleGm).obj.obj (op U))
    (α : EtaleLineBundleTriv L U) :
    (etaleTrivSmul L U g α).1 ≫ etalePushforwardUnitMap h =
      (etaleTrivSmul L V (((abelianSheafToGrpSheaf _).obj X.smallEtaleGm).obj.map h.op g)
        ⟨α.1 ≫ etalePushforwardUnitMap h, fun W s hs ↦
          ((α.2 W s hs).map ((etaleMap h).app _).hom).map
            ((etaleObj V).presheaf.map (eqToHom _).op).hom⟩).1 := schemeModules_ext fun W s ↦ by
  let g' := ((abelianSheafToGrpSheaf X.smallEtaleTopology).obj X.smallEtaleGm).obj.map h.op g
  change (etaleObj V).presheaf.map (eqToHom (etaleHom_preimage h W)).op
      ((etaleMap h).app (etaleHom U ⁻¹ᵁ W)
        ((etaleObj U).presheaf.map (homOfLE le_top).op (etaleGmToUnit U g)⁻¹.val *
          pushforwardUnitApp α.1 W s)) =
    (etaleObj V).presheaf.map (homOfLE le_top).op (etaleGmToUnit V g')⁻¹.val * _
  rw [map_mul, map_mul]; congr 1
  have hm : (etaleGmToUnit V g')⁻¹ =
      Units.map (etaleMap h).appTop.hom.toMonoidHom (etaleGmToUnit U g)⁻¹ :=
    Units.ext <| by
      have h1 : (etaleGmToUnit V g').val * (etaleMap h).appTop (etaleGmToUnit U g)⁻¹.val = 1 := by
        rw [etaleGmToUnit_map h g, ← map_mul, Units.mul_inv, map_one]
      exact (etaleGmToUnit V g').isUnit.mul_left_cancel
        ((Units.mul_inv (etaleGmToUnit V g')).trans h1.symm)
  rw [hm]
  change (etaleObj V).presheaf.map (eqToHom (etaleHom_preimage h W)).op
      ((etaleMap h).app (etaleHom U ⁻¹ᵁ W)
        ((etaleObj U).presheaf.map (homOfLE le_top).op (etaleGmToUnit U g)⁻¹.val)) =
    (etaleObj V).presheaf.map (homOfLE le_top).op ((etaleMap h).appTop (etaleGmToUnit U g)⁻¹.val)
  rw [← schemeHom_naturality_apply (etaleMap h), ← (etaleObj V).presheaf.map_comp_apply]; rfl
private lemma etaleTrivSmul_bijective {X : Scheme.{u}} (L : InvertibleSheaf X) (U : X.Etale) :
    Function.Bijective (fun p :
        (((abelianSheafToGrpSheaf X.smallEtaleTopology).obj X.smallEtaleGm).obj.obj (op U)) ×
          EtaleLineBundleTriv L U ↦ (etaleTrivSmul L U p.1 p.2, p.2)) := by
  let u := etaleHom U
  have htriv (x : etaleObj U) := Scheme.Modules.exists_mem_trivialization L.obj (u x)
  let W (x : etaleObj U) := (htriv x).choose; let t (x : etaleObj U) := (htriv x).choose_spec.choose
  let s (x : etaleObj U) := Scheme.Modules.trivializationGenerator L.obj (t x)
  have hs (x : etaleObj U) := Scheme.Modules.nonvanishingLocus_trivializationGenerator (t x)
  have hcov : ⊤ ≤ ⨆ x : etaleObj U, u ⁻¹ᵁ W x :=
    fun x _ ↦ Opens.mem_iSup.mpr ⟨x, (htriv x).choose_spec.choose_spec⟩
  refine ⟨fun ⟨g₁, α₁⟩ ⟨g₂, α₂⟩ h ↦ ?_, fun ⟨β, α⟩ ↦ ?_⟩
  · dsimp only at h; obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h
    refine Prod.ext ((etaleGmToUnit U).injective <| inv_injective <| Units.ext ?_) rfl
    refine (etaleObj U).sheaf.eq_of_locally_eq' (fun x ↦ u ⁻¹ᵁ W x) ⊤
      (fun _ ↦ homOfLE le_top) hcov _ _ fun x ↦ (α₁.2 (W x) (s x) (hs x)).mul_right_cancel ?_
    exact congrArg (fun p : EtaleLineBundleTriv L U ↦ pushforwardUnitApp p.1 (W x) (s x)) h1
  · let aU (x : etaleObj U) := (α.2 (W x) (s x) (hs x)).unit
    let bU (x : etaleObj U) := (β.2 (W x) (s x) (hs x)).unit
    let gLoc (x : etaleObj U) : Γ(etaleObj U, u ⁻¹ᵁ W x)ˣ := aU x * (bU x)⁻¹
    have hga (x : etaleObj U) : (gLoc x)⁻¹.val * (aU x).val = (bU x).val := by
      dsimp only [gLoc]
      rw [mul_inv, inv_inv, Units.val_mul, mul_right_comm, Units.inv_mul, one_mul]
    have hres_mul (x : etaleObj U) (W' : X.Opens) (s' : Γ(L.obj, W')) :
        ∃ r : Γ(X, W x ⊓ W'), ∀ p : EtaleLineBundleTriv L U,
          (etaleObj U).presheaf.map (homOfLE (Scheme.Hom.preimage_mono u inf_le_right)).op
            (pushforwardUnitApp p.1 W' s') = u.app (W x ⊓ W') r * (etaleObj U).presheaf.map
              (homOfLE (Scheme.Hom.preimage_mono u inf_le_left)).op
              (pushforwardUnitApp p.1 (W x) (s x)) := by
      let sx' := L.obj.presheaf.map (homOfLE (inf_le_left : W x ⊓ W' ≤ W x)).op (s x)
      obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (s := sx')
        (by rw [Scheme.Modules.nonvanishingLocus_map, hs x, inf_eq_left.mpr inf_le_left])
        (L.obj.presheaf.map (homOfLE inf_le_right).op s')
      dsimp only at hr; refine ⟨r, fun p ↦ ?_⟩
      change (etaleObj U).presheaf.map
          ((Opens.map u.base).map (homOfLE (inf_le_right : W x ⊓ W' ≤ W'))).op
          (pushforwardUnitApp p.1 W' s') = _
      rw [← pushforwardUnitApp_map, ← hr, pushforwardUnitApp_smul, pushforwardUnitApp_map]; rfl
    have hcompat (x y : etaleObj U) :
        (etaleObj U).presheaf.map (homOfLE (inf_le_left : u ⁻¹ᵁ W x ⊓ u ⁻¹ᵁ W y ≤ _)).op
            (gLoc x)⁻¹.val =
          (etaleObj U).presheaf.map (homOfLE (inf_le_right : u ⁻¹ᵁ W x ⊓ u ⁻¹ᵁ W y ≤ _)).op
            (gLoc y)⁻¹.val := by
      obtain ⟨r, hsy⟩ := hres_mul x (W y) (s y)
      have huA := (aU y).isUnit.map
        ((etaleObj U).presheaf.map (homOfLE (inf_le_right : u ⁻¹ᵁ W x ⊓ u ⁻¹ᵁ W y ≤ _)).op).hom
      apply huA.mul_right_cancel
      have hL : (etaleObj U).presheaf.map (homOfLE (Scheme.Hom.preimage_mono u inf_le_left)).op
            (gLoc x)⁻¹.val *
          (etaleObj U).presheaf.map (homOfLE (Scheme.Hom.preimage_mono u inf_le_right)).op
            (aU y).val =
          (etaleObj U).presheaf.map (homOfLE (Scheme.Hom.preimage_mono u inf_le_right)).op
            (bU y).val := by
        change _ * (etaleObj U).presheaf.map (homOfLE (Scheme.Hom.preimage_mono u inf_le_right)).op
            (pushforwardUnitApp α.1 (W y) (s y)) =
          (etaleObj U).presheaf.map (homOfLE (Scheme.Hom.preimage_mono u inf_le_right)).op
            (pushforwardUnitApp β.1 (W y) (s y))
        rw [hsy α, hsy β, mul_left_comm, ← map_mul]
        exact congrArg (u.app _ r * ·) (congrArg ((etaleObj U).presheaf.map _) (hga x))
      have hR : (etaleObj U).presheaf.map
            (homOfLE (Scheme.Hom.preimage_mono u (inf_le_right : W x ⊓ W y ≤ W y))).op
            (gLoc y)⁻¹.val *
          (etaleObj U).presheaf.map
            (homOfLE (Scheme.Hom.preimage_mono u (inf_le_right : W x ⊓ W y ≤ W y))).op
            (aU y).val =
          (etaleObj U).presheaf.map
            (homOfLE (Scheme.Hom.preimage_mono u (inf_le_right : W x ⊓ W y ≤ W y))).op
            (bU y).val := by rw [← map_mul, hga y]
      exact hL.trans hR.symm
    obtain ⟨ginv, hginv, -⟩ := (etaleObj U).sheaf.existsUnique_gluing' (fun x ↦ u ⁻¹ᵁ W x) ⊤
      (fun _ ↦ homOfLE le_top) hcov (fun x ↦ (gLoc x)⁻¹.val) hcompat
    have hginv_unit : IsUnit ginv := isUnit_of_locally_isUnit (fun x ↦ u ⁻¹ᵁ W x) ⊤
      (fun _ ↦ homOfLE le_top) hcov ginv fun x ↦ by
        change IsUnit ((etaleObj U).sheaf.obj.map (homOfLE le_top).op ginv)
        rw [hginv x]; exact (gLoc x)⁻¹.isUnit
    let gu : Γ(etaleObj U, ⊤)ˣ := hginv_unit.unit⁻¹
    refine ⟨((etaleGmToUnit U).symm gu, α),
      Prod.ext (Subtype.ext (schemeModules_ext fun W' s' ↦ ?_)) rfl⟩
    have hcov' : u ⁻¹ᵁ W' ≤ ⨆ x : etaleObj U, u ⁻¹ᵁ (W x ⊓ W') :=
      fun z hz ↦ Opens.mem_iSup.mpr ⟨z, (htriv z).choose_spec.choose_spec, hz⟩
    refine (etaleObj U).sheaf.eq_of_locally_eq' (fun x ↦ u ⁻¹ᵁ (W x ⊓ W')) (u ⁻¹ᵁ W')
      (fun x ↦ homOfLE (Scheme.Hom.preimage_mono u inf_le_right)) hcov' _ _ fun x ↦ ?_
    obtain ⟨r, hres⟩ := hres_mul x W' s'
    change (etaleObj U).presheaf.map (homOfLE (Scheme.Hom.preimage_mono u inf_le_right)).op
        ((etaleObj U).presheaf.map (homOfLE le_top).op
          (etaleGmToUnit U ((etaleGmToUnit U).symm gu))⁻¹.val * pushforwardUnitApp α.1 W' s') =
      (etaleObj U).presheaf.map (homOfLE (Scheme.Hom.preimage_mono u inf_le_right)).op
        (pushforwardUnitApp β.1 W' s')
    rw [MulEquiv.apply_symm_apply (etaleGmToUnit U) gu, map_mul,
      ← (etaleObj U).presheaf.map_comp_apply]
    have hginv' : (etaleObj U).presheaf.map
          ((homOfLE (le_top : u ⁻¹ᵁ W' ≤ ⊤)).op ≫
            (homOfLE (Scheme.Hom.preimage_mono u (inf_le_right : W x ⊓ W' ≤ W'))).op) gu⁻¹.val =
        (etaleObj U).presheaf.map
          (homOfLE (Scheme.Hom.preimage_mono u (inf_le_left : W x ⊓ W' ≤ W x))).op
          (gLoc x)⁻¹.val := by
      have hx : (etaleObj U).presheaf.map (homOfLE (le_top : u ⁻¹ᵁ W x ≤ ⊤)).op ginv =
          (gLoc x)⁻¹.val := hginv x
      rw [show gu⁻¹.val = ginv from by dsimp only [gu]; rw [inv_inv]; exact hginv_unit.unit_spec,
        ← hx, ← (etaleObj U).presheaf.map_comp_apply]; rfl
    rw [hginv', hres α, hres β, mul_left_comm, ← map_mul]
    exact congrArg (u.app _ r * ·) (congrArg ((etaleObj U).presheaf.map _) (hga x))
private def lineBundleEtaleTorsorSheaf {X : Scheme.{u}} (L : InvertibleSheaf X) :
    Sheaf X.smallEtaleTopology (Type u) where
  obj :=
    { obj U := EtaleLineBundleTriv L U.unop
      map {U V} h := ↾fun α ↦ ⟨α.1 ≫ etalePushforwardUnitMap h.unop, fun W s hs ↦
        ((α.2 W s hs).map ((etaleMap h.unop).app (etaleHom U.unop ⁻¹ᵁ W)).hom).map
          ((etaleObj V.unop).presheaf.map (eqToHom (etaleHom_preimage h.unop W)).op).hom⟩
      map_id U := ConcreteCategory.hom_ext _ _ fun α ↦ Subtype.ext <| by
        change α.1 ≫ etalePushforwardUnitMap (𝟙 U.unop) = α.1
        rw [etalePushforwardUnitMap_id, Category.comp_id]
      map_comp h₁ h₂ := ConcreteCategory.hom_ext _ _ fun α ↦ Subtype.ext <| by
        change α.1 ≫ etalePushforwardUnitMap (h₂.unop ≫ h₁.unop) =
          (α.1 ≫ etalePushforwardUnitMap h₁.unop) ≫ etalePushforwardUnitMap h₂.unop
        rw [etalePushforwardUnitMap_comp, Category.assoc] }
  property := by
    rw [isSheaf_iff_isSheaf_of_type]; intro U R hR x hx
    have hgl (W : X.Opens) (s : Γ(L.obj, W)) :
        ∃! t : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W), ∀ {V : X.Etale} (f : V ⟶ U) (hf : R f),
          (etaleObj V).presheaf.map (eqToHom (etaleHom_preimage f W)).op
            ((etaleMap f).app (etaleHom U ⁻¹ᵁ W) t) = pushforwardUnitApp (x f hf).1 W s :=
      (isSheaf_preimageSections W) R hR (fun V f hf ↦ pushforwardUnitApp (x f hf).1 W s)
        (fun V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ w ↦
          congrArg (fun p : EtaleLineBundleTriv L Z ↦ pushforwardUnitApp p.1 W s)
            (hx g₁ g₂ hf₁ hf₂ w))
    choose val hval huniq using hgl
    let α : L.obj ⟶ (Scheme.Modules.pushforward (etaleHom U)).obj (𝟙_ (etaleObj U).Modules) :=
      schemeModulesHomMk (fun W s ↦ val W s)
        (fun W s₁ s₂ ↦ (huniq W (s₁ + s₂) (val W s₁ + val W s₂) fun f hf ↦ by
          rw [map_add, map_add, hval W s₁ f hf, hval W s₂ f hf, pushforwardUnitApp_add]).symm)
        (fun W r s ↦ (huniq W (r • s) ((etaleHom U).app W r * val W s) fun f hf ↦ by
          rw [pushforwardUnitApp_smul, map_mul, map_mul, hval W s f hf]; congr 1
          exact schemeHom_comp_app_eq (etaleHom_comp f) W r).symm)
        (fun {W₁ W₂} i s ↦ (huniq W₂ (L.obj.presheaf.map i.op s)
            ((etaleObj U).presheaf.map ((Opens.map (etaleHom U).base).map i).op (val W₁ s))
            fun f hf ↦ by
              rw [pushforwardUnitApp_map, ← schemeHom_naturality_apply (etaleMap f),
                ← (etaleObj _).presheaf.map_comp_apply]
              have hv := congrArg
                ((etaleObj _).presheaf.map ((Opens.map (etaleHom _).base).map i).op)
                (hval W₁ s f hf)
              rw [← (etaleObj _).presheaf.map_comp_apply] at hv; exact hv).symm)
    have hunit (W : X.Opens) (s : Γ(L.obj, W)) (hs : L.obj.nonvanishingLocus s = W) :
        IsUnit (pushforwardUnitApp α W s) := by
      let invf {V : X.Etale} (f : V ⟶ U) (hf : R f) : Γ(etaleObj V, etaleHom V ⁻¹ᵁ W) :=
        ((x f hf).2 W s hs).unit⁻¹.val
      obtain ⟨inv, hinv, -⟩ := (isSheaf_preimageSections W) R hR (fun V f hf ↦ invf f hf)
        (fun V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ w ↦ by
          have h1 : (etaleObj Z).presheaf.map (eqToHom (etaleHom_preimage g₁ W)).op
                ((etaleMap g₁).app _ (pushforwardUnitApp (x f₁ hf₁).1 W s)) =
              (etaleObj Z).presheaf.map (eqToHom (etaleHom_preimage g₂ W)).op
                ((etaleMap g₂).app _ (pushforwardUnitApp (x f₂ hf₂).1 W s)) :=
            congrArg (fun p : EtaleLineBundleTriv L Z ↦ pushforwardUnitApp p.1 W s)
              (hx g₁ g₂ hf₁ hf₂ w)
          let r₂ := (etaleObj Z).presheaf.map (eqToHom (etaleHom_preimage g₂ W)).op
            ((etaleMap g₂).app _ (pushforwardUnitApp (x f₂ hf₂).1 W s))
          have hu₂ : IsUnit r₂ := (((x f₂ hf₂).2 W s hs).map ((etaleMap g₂).app _).hom).map
            ((etaleObj Z).presheaf.map (eqToHom _).op).hom
          change (etaleObj Z).presheaf.map (eqToHom (etaleHom_preimage g₁ W)).op
              ((etaleMap g₁).app _ (invf f₁ hf₁)) =
            (etaleObj Z).presheaf.map (eqToHom (etaleHom_preimage g₂ W)).op
              ((etaleMap g₂).app _ (invf f₂ hf₂))
          apply hu₂.mul_right_cancel
          have hl : (etaleObj Z).presheaf.map (eqToHom (etaleHom_preimage g₁ W)).op
                ((etaleMap g₁).app _ (invf f₁ hf₁)) * r₂ = 1 := by
            dsimp only [r₂]; rw [← h1, ← map_mul, ← map_mul,
              show invf f₁ hf₁ * pushforwardUnitApp (x f₁ hf₁).1 W s = 1 from
                ((x f₁ hf₁).2 W s hs).unit.inv_val, map_one, map_one]
          have hr : (etaleObj Z).presheaf.map (eqToHom (etaleHom_preimage g₂ W)).op
                ((etaleMap g₂).app _ (invf f₂ hf₂)) * r₂ = 1 := by
            dsimp only [r₂]; rw [← map_mul, ← map_mul,
              show invf f₂ hf₂ * pushforwardUnitApp (x f₂ hf₂).1 W s = 1 from
                ((x f₂ hf₂).2 W s hs).unit.inv_val, map_one, map_one]
          exact hl.trans hr.symm)
      let inv' : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W) := inv
      refine (Units.mkOfMulEqOne (pushforwardUnitApp α W s) inv' ?_).isUnit
      refine ((isSheaf_preimageSections W).isSeparated R hR).ext fun V f hf ↦ ?_
      change (etaleObj V).presheaf.map (eqToHom _).op ((etaleMap f).app _ (val W s * inv')) =
        (etaleObj V).presheaf.map (eqToHom _).op ((etaleMap f).app _ 1)
      have hinv' : (etaleObj V).presheaf.map (eqToHom (etaleHom_preimage f W)).op
            ((etaleMap f).app (etaleHom U ⁻¹ᵁ W) inv') = invf f hf := hinv f hf
      rw [map_mul, map_mul, map_one, map_one, hval W s f hf, hinv']
      exact ((x f hf).2 W s hs).unit.val_inv
    refine ⟨⟨α, hunit⟩, fun V f hf ↦ Subtype.ext (schemeModules_ext fun W s ↦ hval W s f hf),
      fun ⟨β, _⟩ hβ ↦ Subtype.ext (schemeModules_ext fun W s ↦
        huniq W s (pushforwardUnitApp β W s) fun {V} f hf ↦
          congrArg (fun p : EtaleLineBundleTriv L V ↦ pushforwardUnitApp p.1 W s) (hβ f hf))⟩

/-- The small étale $\mathbb{G}_m$-torsor of nowhere-vanishing trivializations
$L \to u_* \mathcal{O}_U$ of a line bundle $L$ on $X$. -/
def lineBundleEtaleTorsor {X : Scheme.{u}} (L : InvertibleSheaf X) :
    Sheaf.Torsor ((abelianSheafToGrpSheaf X.smallEtaleTopology).obj X.smallEtaleGm) where
  sheaf := lineBundleEtaleTorsorSheaf L
  mulAction U := etaleTrivMulAction L U.unop
  map_smul U V h g α := Subtype.ext (etaleTrivSmul_map L h.unop g α)
  coversTop U := by
    let u := etaleHom U; rw [Scheme.mem_smallEtaleTopology_iff]; intro x
    obtain ⟨W, t, hxW⟩ := Scheme.Modules.exists_mem_trivialization L.obj (u x)
    have : Etale ((u ⁻¹ᵁ W).ι ≫ u) := MorphismProperty.comp_mem _ _ _ inferInstance U.prop
    let V : X.Etale := Scheme.Etale.mk ((u ⁻¹ᵁ W).ι ≫ u)
    let f : V ⟶ U := (Scheme.Etale.forgetFullyFaithful X).preimage (Over.homMk (u ⁻¹ᵁ W).ι rfl)
    have hpre : etaleHom V ⁻¹ᵁ W = ⊤ := by
      ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ z.2⟩
    refine ⟨V, f, ⟨x, hxW⟩, ⟨⟨V, ⟨etaleTrivOfNonvanishingSection L W
      (Scheme.Modules.trivializationGenerator L.obj t)
      (Scheme.Modules.nonvanishingLocus_trivializationGenerator t) V hpre⟩⟩, ⟨𝟙 _⟩⟩, rfl⟩
  bijective U := etaleTrivSmul_bijective L U.unop
private def opensToEtaleTopIsTerminal (X : Scheme.{u}) : IsTerminal (X.opensToEtale.obj ⊤) :=
  let T₀ := X.opensToEtale.obj ⊤
  IsTerminal.ofUniqueHom
    (fun U ↦ (Scheme.Etale.forgetFullyFaithful X).preimage <|
      Over.homMk (etaleHom U ≫ X.topIso.inv) (by
        change etaleHom U ≫ X.topIso.inv ≫ (⊤ : X.Opens).ι = etaleHom U
        rw [← X.topIso_hom, Iso.inv_hom_id, Category.comp_id]))
    (fun U m ↦ (Scheme.Etale.forget X).map_injective <| Over.OverMorphism.ext <| by
      simp only [Functor.FullyFaithful.map_preimage]
      have : IsIso (etaleHom T₀) := by
        change IsIso (⊤ : X.Opens).ι; rw [← X.topIso_hom]; infer_instance
      rw [← cancel_mono (etaleHom T₀)]
      exact (Over.w ((Scheme.Etale.forget X).map m)).trans (by
        change _ = (etaleHom U ≫ X.topIso.inv) ≫ (⊤ : X.Opens).ι
        rw [← X.topIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]))

/-- Zariski-to-étale comparison identifies the Zariski and étale $\mathbb{G}_m$-torsors of $L$. -/
theorem zariskiToEtaleGmH1_lineBundleToZariskiGmH1 (X : Scheme.{u}) (L : InvertibleSheaf X) :
    zariskiToEtaleGmH1 X (lineBundleToZariskiGmH1 X (Additive.ofMul (LineBundleClass.mk L))) =
      Sheaf.NonabelianH1.equivSheafH X.smallEtaleGm
        (Sheaf.NonabelianH1.mk (lineBundleEtaleTorsor L)) := by
  have := Scheme.hasSheafCompose_smallEtaleTopology X (CategoryTheory.forget GrpCat.{u})
  rw [lineBundleToZariskiGmH1_mk]
  let τ : (lineBundleZariskiTorsor L).sheaf ⟶
      (X.opensToEtale.sheafPushforwardContinuous (Type u)
        (Opens.grothendieckTopology X) X.smallEtaleTopology).obj
        (lineBundleEtaleTorsor L).sheaf := ObjectProperty.homMk
    { app U := ↾fun p ↦ etaleTrivOfNonvanishingSection L U.unop p.1 p.2
        (X.opensToEtale.obj U.unop) (Scheme.Opens.ι_preimage_self U.unop)
      naturality {U V} i := by
        ext p; apply Subtype.ext; refine schemeModules_ext fun W s ↦ ?_
        let U' : X.Opens := U.unop; let V' : X.Opens := V.unop; let p1 : Γ(L.obj, U') := p.1
        have hle : V' ⊓ W ≤ U' ⊓ W := inf_le_inf_right W i.unop.le
        have hpV : L.obj.nonvanishingLocus (L.obj.presheaf.map i.unop.op p1) = V' := by
          rw [Scheme.Modules.nonvanishingLocus_map, p.2, inf_eq_left.mpr i.unop.le]
        let eU := nonvanishingSectionEquiv L U' W p1 p.2
        let eV := nonvanishingSectionEquiv L V' W (L.obj.presheaf.map i.unop.op p1) hpV
        let r₁ := eU.symm (L.obj.presheaf.map (homOfLE (inf_le_right : U' ⊓ W ≤ W)).op s)
        let r₂ := eV.symm (L.obj.presheaf.map (homOfLE (inf_le_right : V' ⊓ W ≤ W)).op s)
        have hr : X.presheaf.map (homOfLE hle).op r₁ = r₂ := eV.injective <| by
          have h1 := congrArg (L.obj.presheaf.map (homOfLE hle).op)
            (eU.apply_symm_apply (L.obj.presheaf.map (homOfLE inf_le_right).op s))
          dsimp only [eU, eV, nonvanishingSectionEquiv, LinearEquiv.ofBijective_apply,
            LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
          rw [L.obj.map_smul, ← L.obj.presheaf.map_comp_apply,
            ← L.obj.presheaf.map_comp_apply] at h1
          have h1' : X.presheaf.map (homOfLE hle).op r₁ •
              L.obj.presheaf.map (homOfLE (inf_le_left : V' ⊓ W ≤ V')).op
                (L.obj.presheaf.map i.unop.op p1) =
              L.obj.presheaf.map (homOfLE (inf_le_right : V' ⊓ W ≤ W)).op s := by
            rw [← L.obj.presheaf.map_comp_apply]; exact h1.trans (by rfl)
          exact h1'.trans (eV.apply_symm_apply _).symm
        have hV : V'.ι ⁻¹ᵁ W = V'.ι ⁻¹ᵁ (V' ⊓ W) := by
          rw [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]
        have hU : U'.ι ⁻¹ᵁ W = U'.ι ⁻¹ᵁ (U' ⊓ W) := by
          rw [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]
        have hVU : V'.ι ⁻¹ᵁ W = (X.homOfLE i.unop.le) ⁻¹ᵁ (U'.ι ⁻¹ᵁ W) := by
          rw [← Scheme.Hom.comp_preimage, X.homOfLE_ι]
        change V'.toScheme.presheaf.map (eqToHom hV).op (V'.ι.app (V' ⊓ W) r₂) =
          V'.toScheme.presheaf.map (eqToHom hVU).op ((X.homOfLE i.unop.le).app (U'.ι ⁻¹ᵁ W)
            (U'.toScheme.presheaf.map (eqToHom hU).op (U'.ι.app (U' ⊓ W) r₁)))
        have hcomp := schemeHom_comp_app_eq (X.homOfLE_ι i.unop.le) (U' ⊓ W) r₁
        rw [← hr, ← schemeHom_naturality_apply (X.homOfLE i.unop.le),
          ← V'.toScheme.presheaf.map_comp_apply, ← schemeHom_naturality_apply V'.ι,
          ← V'.toScheme.presheaf.map_comp_apply, ← hcomp,
          ← V'.toScheme.presheaf.map_comp_apply]; rfl }
  have heZ : X.opensToEtale.sheafPullbackConstantSheafHom AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift ℤ)) ≫
      (opensToSmallEtaleConstantSheafIso X).inv = 𝟙 _ := by
    rw [← Functor.sheafPullbackConstantSheafIso_hom]; exact Iso.hom_inv_id _
  have h := equivSheafH_lerayEdge_of_equivariant X.opensToEtale
    (opensToSmallEtaleConstantSheafIso X).inv heZ (opensToEtaleTopIsTerminal X)
    (𝟙 (zariskiGm X)) (lineBundleZariskiTorsor L) (lineBundleEtaleTorsor L) τ fun U a p ↦ by
    dsimp only; apply Subtype.ext; refine schemeModules_ext fun W s ↦ ?_
    let U' : X.Opens := U.unop; let p1 : Γ(L.obj, U') := p.1
    let u₀ := zariskiGmToUnit U' (abelianSheafToGrpSheafObjEquiv (zariskiGm X) U (.ofAdd a))
    have hp2 : L.obj.nonvanishingLocus (u₀.val • p1) = U' := by
      rw [Scheme.Modules.nonvanishingLocus_smul, p.2, X.basicOpen_of_isUnit u₀.isUnit, inf_idem]
    let e1 := nonvanishingSectionEquiv L U' W p1 p.2
    let e2 := nonvanishingSectionEquiv L U' W (u₀.val • p1) hp2
    let r₁ := e1.symm (L.obj.presheaf.map (homOfLE (inf_le_right : U' ⊓ W ≤ W)).op s)
    let r₂ := e2.symm (L.obj.presheaf.map (homOfLE (inf_le_right : U' ⊓ W ≤ W)).op s)
    have hr : r₂ = X.presheaf.map (homOfLE (inf_le_left : U' ⊓ W ≤ U')).op u₀⁻¹.val * r₁ :=
      e2.injective <| by
        have h0 : r₂ • L.obj.presheaf.map (homOfLE (inf_le_left : U' ⊓ W ≤ U')).op (u₀.val • p1) =
            L.obj.presheaf.map (homOfLE inf_le_right).op s := e2.apply_symm_apply _
        have h0' : r₁ • L.obj.presheaf.map (homOfLE (inf_le_left : U' ⊓ W ≤ U')).op p1 =
            L.obj.presheaf.map (homOfLE inf_le_right).op s := e1.apply_symm_apply _
        dsimp only [e2, nonvanishingSectionEquiv, LinearEquiv.ofBijective_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [h0, ← h0', L.obj.map_smul, smul_smul, mul_assoc, mul_comm r₁, ← mul_assoc,
          ← map_mul, Units.inv_mul, map_one, one_mul]
    have hU : U'.ι ⁻¹ᵁ W = U'.ι ⁻¹ᵁ (U' ⊓ W) := by
      rw [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]
    let a' : X.smallEtaleGm.obj.obj (op (X.opensToEtale.obj U')) := a
    let g₀ : Γ(U'.toScheme, ⊤) := (etaleGmToUnit (X.opensToEtale.obj U')
      (abelianSheafToGrpSheafObjEquiv X.smallEtaleGm _ (.ofAdd a')))⁻¹.val
    change U'.toScheme.presheaf.map (eqToHom hU).op (U'.ι.app (U' ⊓ W) r₂) =
      U'.toScheme.presheaf.map (homOfLE le_top).op g₀ *
      U'.toScheme.presheaf.map (eqToHom hU).op (U'.ι.app (U' ⊓ W) r₁)
    rw [hr, map_mul, map_mul]; congr 1
    have hu : (U'.ι.app U') u₀⁻¹.val =
        (U'.toScheme.presheaf.map (eqToHom U'.ι_preimage_self).op) g₀ := by
      let am : Γ(U'.toScheme, ⊤)ˣ := Additive.toMul a'
      have htu : Units.map U'.topIso.hom.hom.toMonoidHom am = u₀ :=
        Units.ext (zariskiGmToUnit_ofAdd U' a).symm
      have hinv : U'.topIso.hom am⁻¹.val = u₀⁻¹.val :=
        congrArg Units.val (show Units.map U'.topIso.hom.hom.toMonoidHom am⁻¹ = u₀⁻¹ by
          rw [← htu, map_inv])
      have hg₀ : g₀ = am⁻¹.val :=
        congrArg (fun x : Γ(U'.toScheme, ⊤)ˣ ↦ x⁻¹.val)
          (show etaleGmToUnit (X.opensToEtale.obj U')
              (abelianSheafToGrpSheafObjEquiv X.smallEtaleGm _ (.ofAdd a')) = am from
            Units.ext (etaleGmToUnit_ofAdd _ a'))
      rw [hg₀, ← hinv, Scheme.Opens.topIso_hom, Scheme.Opens.ι_app,
        Scheme.Opens.toScheme_presheaf_map]
      exact ConcreteCategory.congr_hom ((X.presheaf.map_comp _ _).symm.trans
        (congrArg X.presheaf.map (Subsingleton.elim _ _))) am⁻¹.val
    rw [← schemeHom_naturality_apply U'.ι, ← U'.toScheme.presheaf.map_comp_apply, hu,
      ← U'.toScheme.presheaf.map_comp_apply]; rfl
  exact (congrArg (Sheaf.H.lerayEdge _ _ _ 1) (Sheaf.H.map_id_apply _)).symm.trans h

/-- Universal pullback naturality of `lineBundleEtaleTorsor` along any morphism $f : X \to Y$. -/
theorem smallEtaleGmCohomologyPullback_lineBundleEtaleTorsor {X Y : Scheme.{u}} (f : X ⟶ Y)
    (L : InvertibleSheaf Y) :
    smallEtaleGmCohomologyPullback f 1
        (Sheaf.NonabelianH1.equivSheafH Y.smallEtaleGm
          (Sheaf.NonabelianH1.mk (lineBundleEtaleTorsor L))) =
      Sheaf.NonabelianH1.equivSheafH X.smallEtaleGm
        (Sheaf.NonabelianH1.mk (lineBundleEtaleTorsor ((InvertibleSheaf.pullback f).obj L))) := by
  have := Scheme.hasSheafCompose_smallEtaleTopology Y (CategoryTheory.forget AddCommGrpCat.{u})
  have := Scheme.hasSheafCompose_smallEtaleTopology Y (CategoryTheory.forget GrpCat.{u})
  have := Scheme.hasSheafCompose_smallEtaleTopology X (CategoryTheory.forget GrpCat.{u})
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  let pbL := (InvertibleSheaf.pullback f).obj L
  let pMap (U : Y.Etale) : etaleObj (f.smallEtaleBaseChange.obj U) ⟶ etaleObj U :=
    (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫ pullback.fst (etaleHom U) f
  have hpMap_comm (U : Y.Etale) :
      etaleHom (f.smallEtaleBaseChange.obj U) ≫ f = pMap U ≫ etaleHom U := by
    have hw : (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.snd (etaleHom U) f = etaleHom (f.smallEtaleBaseChange.obj U) :=
      Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app U)
    dsimp only [pMap]; rw [← hw, Category.assoc, Category.assoc, pullback.condition]
  have hpMap_pre (U : Y.Etale) (W : Y.Opens) :
      etaleHom (f.smallEtaleBaseChange.obj U) ⁻¹ᵁ (f ⁻¹ᵁ W) = pMap U ⁻¹ᵁ (etaleHom U ⁻¹ᵁ W) := by
    ext x; change f.base ((etaleHom (f.smallEtaleBaseChange.obj U)).base x) ∈ W ↔
      (etaleHom U).base ((pMap U).base x) ∈ W
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpMap_comm U]
  let uPush (U : Y.Etale) :
      (Scheme.Modules.pushforward (etaleHom U)).obj (𝟙_ (etaleObj U).Modules) ⟶
        (Scheme.Modules.pushforward f).obj
          ((Scheme.Modules.pushforward (etaleHom (f.smallEtaleBaseChange.obj U))).obj
            (𝟙_ (etaleObj (f.smallEtaleBaseChange.obj U)).Modules)) :=
    schemeModulesHomMk
      (fun W r ↦ (etaleObj (f.smallEtaleBaseChange.obj U)).presheaf.map
        (eqToHom (hpMap_pre U W)).op
        ((pMap U).app (etaleHom U ⁻¹ᵁ W) (show Γ(etaleObj U, etaleHom U ⁻¹ᵁ W) from r)))
      (fun W a b ↦ by
        let a' : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W) := a; let b' : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W) := b
        change (etaleObj (f.smallEtaleBaseChange.obj U)).presheaf.map _ ((pMap U).app _ (a' + b')) =
          _ + _; rw [map_add, map_add])
      (fun W r a ↦ by
        let a' : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W) := a
        let V := etaleObj (f.smallEtaleBaseChange.obj U)
        change V.presheaf.map (eqToHom (hpMap_pre U W)).op
            ((pMap U).app _ ((etaleHom U).app W r * a')) =
          (etaleHom (f.smallEtaleBaseChange.obj U)).app (f ⁻¹ᵁ W) (f.app W r) *
            V.presheaf.map (eqToHom (hpMap_pre U W)).op ((pMap U).app _ a')
        rw [map_mul, map_mul]; congr 1
        exact (schemeHom_comp_app_eq (hpMap_comm U).symm W r).trans
          (by rw [Scheme.Hom.comp_app]; rfl))
      (fun {W₁ W₂} i r ↦ by
        let r' : Γ(etaleObj U, etaleHom U ⁻¹ᵁ W₁) := r
        let V := etaleObj (f.smallEtaleBaseChange.obj U)
        change V.presheaf.map (eqToHom _).op
            ((pMap U).app _
              ((etaleObj U).presheaf.map ((Opens.map (etaleHom U).base).map i).op r')) =
          V.presheaf.map ((Opens.map (etaleHom (f.smallEtaleBaseChange.obj U)).base).map
              ((Opens.map f.base).map i)).op
            (V.presheaf.map (eqToHom _).op ((pMap U).app _ r'))
        rw [← schemeHom_naturality_apply (pMap U), ← V.presheaf.map_comp_apply,
          ← V.presheaf.map_comp_apply]; rfl)
  let τHom (U : Y.Etale) (α : EtaleLineBundleTriv L U) :
      pbL.obj ⟶ (Scheme.Modules.pushforward (etaleHom (f.smallEtaleBaseChange.obj U))).obj
        (𝟙_ (etaleObj (f.smallEtaleBaseChange.obj U)).Modules) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L.obj _).symm (α.1 ≫ uPush U)
  have hτHom_unit (U : Y.Etale) (α : EtaleLineBundleTriv L U)
      (W' : X.Opens) (s' : Γ(pbL.obj, W')) (hs' : pbL.obj.nonvanishingLocus s' = W') :
      IsUnit (pushforwardUnitApp (τHom U α) W' s') := by
    let V := f.smallEtaleBaseChange.obj U; let v := etaleHom V
    have htriv (x : etaleObj V) := Scheme.Modules.exists_mem_trivialization L.obj (f (v x))
    choose W t hxW using htriv
    let s₀ (x : etaleObj V) := Scheme.Modules.trivializationGenerator L.obj (t x)
    have hs₀ (x : etaleObj V) := Scheme.Modules.nonvanishingLocus_trivializationGenerator (t x)
    have hcov : v ⁻¹ᵁ W' ≤ ⨆ x : etaleObj V, v ⁻¹ᵁ (W' ⊓ f ⁻¹ᵁ W x) :=
      fun z hz ↦ Opens.mem_iSup.mpr ⟨z, hz, hxW z⟩
    refine isUnit_of_locally_isUnit (fun x ↦ v ⁻¹ᵁ (W' ⊓ f ⁻¹ᵁ W x)) (v ⁻¹ᵁ W')
      (fun x ↦ homOfLE (Scheme.Hom.preimage_mono v inf_le_left)) hcov _ fun x ↦ ?_
    let W'' := W' ⊓ f ⁻¹ᵁ W x
    let pb_s₀ : Γ(pbL.obj, f ⁻¹ᵁ W x) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.obj).app (W x) (s₀ x)
    let s₁ : Γ(pbL.obj, W'') := pbL.obj.presheaf.map (homOfLE inf_le_right).op pb_s₀
    let s'' : Γ(pbL.obj, W'') := pbL.obj.presheaf.map (homOfLE inf_le_left).op s'
    obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (s := s'')
      (by rw [Scheme.Modules.nonvanishingLocus_map, hs', inf_eq_left.mpr inf_le_left]) s₁
    dsimp only at hr
    have hadj : pushforwardUnitApp (τHom U α) (f ⁻¹ᵁ W x) pb_s₀ =
        (α.1 ≫ uPush U).app (W x) (s₀ x) := by
      have h := congrArg (fun φ : L.obj ⟶ (Scheme.Modules.pushforward f).obj _ ↦
          φ.app (W x) (s₀ x))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L.obj _).apply_symm_apply
          (α.1 ≫ uPush U))
      rw [Adjunction.homEquiv_unit] at h; exact h
    have hu1 : IsUnit (pushforwardUnitApp (τHom U α) W'' s₁) := by
      change IsUnit (pushforwardUnitApp (τHom U α) W''
        (pbL.obj.presheaf.map (homOfLE inf_le_right).op pb_s₀))
      rw [pushforwardUnitApp_map, hadj]
      exact (((α.2 (W x) (s₀ x) (hs₀ x)).map ((pMap U).app _).hom).map
        ((etaleObj V).presheaf.map (eqToHom _).op).hom).map ((etaleObj V).presheaf.map _).hom
    have hmul : v.app W'' r * (etaleObj V).presheaf.map
          ((Opens.map v.base).map (homOfLE inf_le_left : W'' ⟶ W')).op
          (pushforwardUnitApp (τHom U α) W' s') = pushforwardUnitApp (τHom U α) W'' s₁ := by
      rw [← pushforwardUnitApp_map, ← pushforwardUnitApp_smul, hr]
    exact isUnit_of_mul_isUnit_right (hmul.symm ▸ hu1)
  let τ : (lineBundleEtaleTorsor L).sheaf ⟶
      (f.smallEtaleBaseChange.sheafPushforwardContinuous (Type u)
        Y.smallEtaleTopology X.smallEtaleTopology).obj (lineBundleEtaleTorsor pbL).sheaf :=
    ObjectProperty.homMk
    { app U := ↾fun α ↦ ⟨τHom U.unop α, hτHom_unit U.unop α⟩
      naturality {U V} h := by
        ext α; apply Subtype.ext
        apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L.obj _).injective
        change ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L.obj _)
            (τHom V.unop ⟨α.1 ≫ etalePushforwardUnitMap h.unop, _⟩) =
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L.obj _)
            (τHom U.unop α ≫ etalePushforwardUnitMap (f.smallEtaleBaseChange.map h.unop))
        dsimp only [τHom]
        rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Category.assoc, Category.assoc]; congr 1
        refine schemeModules_ext fun W r ↦ ?_
        let r' : Γ(etaleObj U.unop, etaleHom U.unop ⁻¹ᵁ W) := r
        let bcU := etaleObj (f.smallEtaleBaseChange.obj U.unop)
        let bcV := etaleObj (f.smallEtaleBaseChange.obj V.unop)
        have hnat : etaleMap (f.smallEtaleBaseChange.map h.unop) ≫
              (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom =
            (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V.unop)).hom ≫
              ((Over.pullback f).map ((Scheme.Etale.forget Y).map h.unop)).left :=
          congrArg CommaMorphism.left (f.smallEtaleBaseChangeCompForgetIso.hom.naturality h.unop)
        have hsq : etaleMap (f.smallEtaleBaseChange.map h.unop) ≫ pMap U.unop =
            pMap V.unop ≫ etaleMap h.unop := by
          dsimp only [pMap]; rw [← Category.assoc, hnat, Category.assoc]
          change _ ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
          rw [pullback.lift_fst, Category.assoc]
        have hsq_app : bcV.presheaf.map (eqToHom
              (by rw [← Scheme.Hom.comp_preimage (pMap V.unop),
                ← Scheme.Hom.comp_preimage (etaleMap _), hsq])).op
              ((etaleMap (f.smallEtaleBaseChange.map h.unop)).app
                (pMap U.unop ⁻¹ᵁ (etaleHom U.unop ⁻¹ᵁ W)) ((pMap U.unop).app _ r')) =
            (pMap V.unop).app (etaleMap h.unop ⁻¹ᵁ (etaleHom U.unop ⁻¹ᵁ W))
              ((etaleMap h.unop).app _ r') := by
          have h1 := schemeHom_app_eq_of_eq hsq (etaleHom U.unop ⁻¹ᵁ W) r'
          rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app] at h1; exact h1
        change bcV.presheaf.map (eqToHom _).op ((pMap V.unop).app _ ((etaleObj V.unop).presheaf.map
            (eqToHom _).op ((etaleMap h.unop).app _ r'))) =
          bcV.presheaf.map (eqToHom _).op ((etaleMap (f.smallEtaleBaseChange.map h.unop)).app _
            (bcU.presheaf.map (eqToHom _).op ((pMap U.unop).app _ r')))
        rw [← schemeHom_naturality_apply (pMap V.unop),
          ← schemeHom_naturality_apply (etaleMap (f.smallEtaleBaseChange.map h.unop)),
          ← bcV.presheaf.map_comp_apply, ← bcV.presheaf.map_comp_apply, ← hsq_app,
          ← bcV.presheaf.map_comp_apply]; rfl }
  have heZ : f.smallEtaleBaseChange.sheafPullbackConstantSheafHom AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology (.of (ULift ℤ)) ≫
      f.smallEtaleConstantSheafComparison = 𝟙 _ := by
    rw [Scheme.Hom.smallEtaleConstantSheafComparison_def,
      ← Functor.sheafPullbackConstantSheafIso_hom]; exact Iso.hom_inv_id _
  let T₀ : X.Etale := f.smallEtaleBaseChange.obj (Scheme.Etale.mk (𝟙 Y))
  have hT₀_iso : IsIso (etaleHom T₀) := by
    have h1 : IsIso (pullback.snd (𝟙 Y) f) :=
      MorphismProperty.pullback_snd (P := MorphismProperty.isomorphisms Scheme.{u}) (𝟙 Y) f
        inferInstance
    have hw : (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk (𝟙 Y)))).hom
        ≫ pullback.snd (𝟙 Y) f = etaleHom T₀ :=
      Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app (Scheme.Etale.mk (𝟙 Y)))
    rw [← hw]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance h1
  have huT : IsTerminal T₀ := IsTerminal.ofUniqueHom
    (fun U ↦ (Scheme.Etale.forgetFullyFaithful X).preimage <|
      Over.homMk (etaleHom U ≫ inv (etaleHom T₀)) (by simp))
    (fun U m ↦ (Scheme.Etale.forget X).map_injective <| Over.OverMorphism.ext <| by
      simp only [Functor.FullyFaithful.map_preimage]; rw [← cancel_mono (etaleHom T₀)]
      exact (Over.w ((Scheme.Etale.forget X).map m)).trans
        (by change _ = (etaleHom U ≫ inv (etaleHom T₀)) ≫ _; simp))
  have : PreservesFiniteLimits (f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology) :=
    inferInstanceAs (PreservesFiniteLimits (f.smallEtalePullback AddCommGrpCat.{u}))
  have h := equivSheafH_lerayEdge_of_equivariant f.smallEtaleBaseChange
    f.smallEtaleConstantSheafComparison heZ huT (smallEtaleGmPushforwardHom f)
    (lineBundleEtaleTorsor L) (lineBundleEtaleTorsor pbL) τ fun U a α ↦ by
      dsimp only; apply Subtype.ext
      apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L.obj _).injective
      change ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L.obj _)
          (τHom U.unop (etaleTrivSmul L U.unop _ α)) =
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L.obj _)
          (etaleTrivSmul pbL _ _ ⟨τHom U.unop α, _⟩).1
      rw [Equiv.apply_symm_apply]; refine schemeModules_ext fun W s ↦ ?_
      let α' : EtaleLineBundleTriv L U.unop := α
      let bcU := etaleObj (f.smallEtaleBaseChange.obj U.unop)
      have hR := congrArg (fun φ : L.obj ⟶ (Scheme.Modules.pushforward f).obj _ ↦ φ.app W s)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L.obj _).apply_symm_apply
          (α'.1 ≫ uPush U.unop))
      rw [Adjunction.homEquiv_unit] at hR
      let am : Γ(etaleObj U.unop, ⊤)ˣ := Additive.toMul a
      let a' : X.smallEtaleGm.obj.obj (op (f.smallEtaleBaseChange.obj U.unop)) :=
        (smallEtaleGmPushforwardHom f).hom.app U a
      let g₁ : Γ(etaleObj U.unop, ⊤) := (etaleGmToUnit U.unop
        (abelianSheafToGrpSheafObjEquiv Y.smallEtaleGm U (.ofAdd a)))⁻¹.val
      let g₂ : Γ(bcU, ⊤) := (etaleGmToUnit (f.smallEtaleBaseChange.obj U.unop)
        (abelianSheafToGrpSheafObjEquiv X.smallEtaleGm _ (.ofAdd a')))⁻¹.val
      have he1 : g₁ = am⁻¹.val :=
        congrArg Units.val (congrArg (·⁻¹) (Units.ext (etaleGmToUnit_ofAdd U.unop a)))
      have he2 : g₂ = (pMap U.unop).appTop am⁻¹.val := by
        have h0 : etaleGmToUnit (f.smallEtaleBaseChange.obj U.unop)
            (abelianSheafToGrpSheafObjEquiv X.smallEtaleGm _ (.ofAdd a')) = Additive.toMul a' :=
          Units.ext (etaleGmToUnit_ofAdd _ _)
        have h1 : Additive.toMul a' = Units.map (pMap U.unop).appTop.hom.toMonoidHom am :=
          Units.ext <| by
            change (f.smallEtaleStructureSheafPushforwardHom.hom.app U).hom am.val = _
            rw [Scheme.Hom.smallEtaleStructureSheafPushforwardHom_app]; rfl
        exact congrArg Units.val (show (etaleGmToUnit (f.smallEtaleBaseChange.obj U.unop)
            (abelianSheafToGrpSheafObjEquiv X.smallEtaleGm _ (.ofAdd a')))⁻¹ =
            Units.map (pMap U.unop).appTop.hom.toMonoidHom am⁻¹ by rw [h0, h1, map_inv])
      change bcU.presheaf.map (eqToHom _).op
          ((pMap U.unop).app _ ((etaleObj U.unop).presheaf.map (homOfLE le_top).op g₁ *
            pushforwardUnitApp α'.1 W s)) =
        bcU.presheaf.map (homOfLE le_top).op g₂ *
          pushforwardUnitApp (τHom U.unop α') (f ⁻¹ᵁ W)
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.obj).app W s)
      rw [show pushforwardUnitApp (τHom U.unop α') (f ⁻¹ᵁ W)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L.obj).app W s) =
          (α'.1 ≫ uPush U.unop).app W s from hR, he1, he2, map_mul, map_mul]; congr 1
      change bcU.presheaf.map (eqToHom _).op ((pMap U.unop).app _
          ((etaleObj U.unop).presheaf.map (homOfLE le_top).op am⁻¹.val)) =
        bcU.presheaf.map (homOfLE le_top).op ((pMap U.unop).appTop am⁻¹.val)
      rw [← schemeHom_naturality_apply (pMap U.unop), ← bcU.presheaf.map_comp_apply]; rfl
  rw [smallEtaleGmCohomologyPullback_apply, Scheme.Hom.smallEtaleLerayEdge_def,
    Scheme.Hom.smallEtaleAdjunction_def]; exact h

end EtaleLineBundleTorsor

/-! ### 3. Pullback Naturality of $c_1$ and Hyperplane Class $\xi = c_1(\mathcal{O}(1))$ -/

section HyperplaneFirstChernClass

/-- Universal pullback naturality of $\mathrm{Pic}(Y) \to H^1_{\mathrm{ét}}(Y, \mathbb{G}_m)$
along any morphism $f : X \to Y$. -/
theorem lineBundleToEtaleGmH1_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (a : Additive (LineBundleClass Y)) :
    smallEtaleGmCohomologyPullback f 1 (lineBundleToEtaleGmH1 Y a) =
      lineBundleToEtaleGmH1 X (Additive.ofMul (LineBundleClass.pullback f a.toMul)) := by
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective a.toMul
  have ha : a = Additive.ofMul (LineBundleClass.mk L) :=
    Additive.toMul.injective (by simpa using hL.symm)
  subst ha; rw [toMul_ofMul, LineBundleClass.pullback_mk]
  change smallEtaleGmCohomologyPullback f 1 (zariskiToEtaleGmH1 Y (lineBundleToZariskiGmH1 Y _)) =
    zariskiToEtaleGmH1 X (lineBundleToZariskiGmH1 X _)
  rw [zariskiToEtaleGmH1_lineBundleToZariskiGmH1, zariskiToEtaleGmH1_lineBundleToZariskiGmH1]
  exact smallEtaleGmCohomologyPullback_lineBundleEtaleTorsor f L
/-- Universal pullback naturality $f^* c_1(L) = c_1(f^* L)$ for any scheme morphism $f$. -/
theorem etaleFirstChernClass_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    (hnY : IsUnit (n : Γ(Y, ⊤))) (a : Additive (LineBundleClass Y)) :
    smallEtaleMuCohomologyPullback f n 2 (etaleFirstChernClass Y n hnY a) =
      etaleFirstChernClass X n (isUnit_natCast_of_hom f hnY)
        (Additive.ofMul (LineBundleClass.pullback f a.toMul)) :=
  (smallEtaleKummerDeltaOne_naturality f n hnY _).trans
    (congrArg _ (lineBundleToEtaleGmH1_pullback f a))

/-- Hyperplane first Chern class $\xi = c_1(\mathcal{O}(1)) \in
H^2_{\mathrm{ét}}(\mathbb{P}^{N-1}_S, \mu_n)$ for any base scheme $S$ with $n$ invertible. -/
@[expose] def projSpaceHyperplaneClass (S : Scheme.{u}) (N n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    ((projSpaceOver S N).smallEtaleMu n).H 2 :=
  etaleFirstChernClass (projSpaceOver S N) n (isUnit_natCast_of_hom (projSpaceProj S N) hn)
    (Additive.ofMul (LineBundleClass.mk (projSpaceO1 S N)))
/-- Hyperplane first Chern class $\xi = c_1(\mathcal{O}(1))$ on the affine-base model
$\mathbb{P}^{N-1}_R$. -/
@[expose] def projSpaceHyperplaneClassScheme (R : Type u) [CommRing R] (N n : ℕ)
    (hn : IsUnit (n : R)) : ((projSpaceScheme R N).smallEtaleMu n).H 2 :=
  etaleFirstChernClass (projSpaceScheme R N) n
    (isUnit_natCast_of_hom (projSpaceToSpec R N)
      (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom))
    (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme R N)))
/-- Base-change compatibility $f^* \xi_S = \xi_T$ for every morphism $f : T \to S$. -/
theorem projSpaceHyperplaneClass_baseChange {T S : Scheme.{u}} (f : T ⟶ S) (N n : ℕ)
    (hnS : IsUnit (n : Γ(S, ⊤))) :
    smallEtaleMuCohomologyPullback (projSpaceBaseChangeMap f N) n 2
        (projSpaceHyperplaneClass S N n hnS) =
      projSpaceHyperplaneClass T N n (isUnit_natCast_of_hom f hnS) := by
  dsimp only [projSpaceHyperplaneClass]
  rw [etaleFirstChernClass_pullback, toMul_ofMul, LineBundleClass.pullback_mk]; congr 1
  exact congrArg Additive.ofMul (LineBundleClass.mk_eq_mk_iff.mpr
    ⟨((SheafOfModules.isInvertible _).ι).mapIso (projSpaceBaseChangeO1Iso f N)⟩)
/-- Modulus reduction compatibility for $\xi = c_1(\mathcal{O}(1))$. -/
theorem projSpaceHyperplaneClass_modReduction (S : Scheme.{u}) (N : ℕ) {m m' : ℕ} (h : m ∣ m')
    (hm : IsUnit (m : Γ(S, ⊤))) (hm' : IsUnit (m' : Γ(S, ⊤))) :
    Sheaf.H.map (smallEtaleMuModReduction (projSpaceOver S N) h) 2
        (projSpaceHyperplaneClass S N m' hm') =
      projSpaceHyperplaneClass S N m hm :=
  etaleFirstChernClass_modReduction (projSpaceOver S N) h _ _ _
/-- Hyperplane restriction compatibility $\iota^* \xi_{N+1} = \xi_N$. -/
theorem projSpaceHyperplaneClass_hyperplane (S : Scheme.{u}) (N n : ℕ)
    (hn : IsUnit (n : Γ(S, ⊤))) :
    smallEtaleMuCohomologyPullback (projSpaceHyperplaneIncl S N) n 2
        (projSpaceHyperplaneClass S (N + 1) n hn) =
      projSpaceHyperplaneClass S N n hn := by
  dsimp only [projSpaceHyperplaneClass]
  rw [etaleFirstChernClass_pullback, toMul_ofMul, LineBundleClass.pullback_mk]; congr 1
  exact congrArg Additive.ofMul (LineBundleClass.mk_eq_mk_iff.mpr
    ⟨((SheafOfModules.isInvertible _).ι).mapIso (projSpaceHyperplaneInclO1Iso S N)⟩)
/-- $\mathrm{GL}_N(R)$-invariance $g^* \xi = \xi$ of the hyperplane class on
$\mathbb{P}^{N-1}_R$. -/
theorem projSpaceHyperplaneClassScheme_gl_invariant (R : Type u) [CommRing R] (N n : ℕ)
    (hn : IsUnit (n : R)) (g : Matrix.GeneralLinearGroup (Fin N) R) :
    smallEtaleMuCohomologyPullback (projSpaceGLAut R N g).asIso.hom n 2
        (projSpaceHyperplaneClassScheme R N n hn) =
      projSpaceHyperplaneClassScheme R N n hn := by
  dsimp only [projSpaceHyperplaneClassScheme]
  rw [etaleFirstChernClass_pullback, toMul_ofMul, LineBundleClass.pullback_mk]; congr 1
  exact congrArg Additive.ofMul (LineBundleClass.mk_eq_mk_iff.mpr
    ⟨((SheafOfModules.isInvertible _).ι).mapIso (projSpaceGLAutO1Iso R N g)⟩)
/-- On $\mathbb{P}^0_S$, $\mathcal{O}(1)$ is trivial, so $\xi = c_1(\mathcal{O}(1)) = 0$. -/
theorem projSpaceHyperplaneClass_zero_eq_zero (S : Scheme.{u}) (n : ℕ)
    (hn : IsUnit (n : Γ(S, ⊤))) :
    projSpaceHyperplaneClass S 1 n hn = 0 := by
  dsimp only [projSpaceHyperplaneClass]
  have h1 : LineBundleClass.mk (projSpaceO1 S 1) = 1 :=
    (LineBundleClass.mk_eq_mk_iff.mpr
      ⟨((SheafOfModules.isInvertible _).ι).mapIso (projSpaceO1ZeroTrivialIso S)⟩).trans
      LineBundleClass.mk_trivial
  rw [h1]; exact map_zero _

end HyperplaneFirstChernClass

end PaperLib
