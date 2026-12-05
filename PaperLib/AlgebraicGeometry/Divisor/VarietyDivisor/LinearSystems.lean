module

public import PaperLib.AlgebraicGeometry.CartierDivisor.LinearSystem
public import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.RankOne
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjSym
public import PaperLib.AlgebraicGeometry.Modules.TwistedSection
public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
public import PaperLib.AlgebraicGeometry.Positivity.BaseLocus
public import PaperLib.AlgebraicGeometry.ProjectiveBundle.Basic
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import TauCeti.AlgebraicGeometry.Grassmannian.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import PaperLib.AlgebraicGeometry.Grassmannian.AffineChart
import PaperLib.AlgebraicGeometry.Grassmannian.Functoriality
import PaperLib.AlgebraicGeometry.Positivity.Cones
import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Basic
import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Positivity
import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous

-- Proof-only: unfold projectiveBundleMapOfEpi (non-@[expose], no _def in
-- Morphisms/ProjectiveBundle).
import all PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle

/-!
# Linear Systems, Projective Bundles, and the Scheme-Theoretic Plücker Embedding

Unconditional projective algebraic geometry under standard Lean axioms:
1. Sub-linear systems $V \subseteq \Gamma(X, \mathcal{L})$, base loci, projective dimension, and
   Cartier divisor sub-linear systems (`PaperLib.AlgebraicGeometry.LinearSystem`).
2. Base-point-free morphisms `toProj` / `toProjectiveSpace` and rational maps on integral schemes.
3. Projective bundle tautological surjection $\pi^*\mathcal{E} \twoheadrightarrow \mathcal{O}(1)$,
   twisting pullback under `projectiveBundleMapOfEpi`, and $\mathbb{P}_R(M) \cong \mathrm{Gr}(1, M)$
   (`PaperLib.AlgebraicGeometry.Scheme`).
4. Scheme-theoretic Plücker closed immersion `pluckerMorphism R n k`
   (`PaperLib.Module.Grassmannian`) and computations on $\mathbb{P}^1_{\mathbb{Q}}$ and
   $\mathrm{Gr}(2, \mathbb{Q}^4)$.

## Main definitions

* `PaperLib.AlgebraicGeometry.LinearSystem.nonBaseOpen`, `baseLocus`, `IsBasePointFree`,
  `projectiveDim`, `divisorsOfSubspace`, and `projectivizationEquivDivisorsOfSubspace`.
* `PaperLib.AlgebraicGeometry.LinearSystem.toProj`, `toProjectiveSpace`, `toProjRationalMap`, and
  `toProjectiveSpaceRationalMap`.
* `PaperLib.AlgebraicGeometry.Scheme.projectiveBundleTautologicalHom` and
  `PaperLib.AlgebraicGeometry.Scheme.projectiveBundleSpecIsoGrassmannianOne`.
* `PaperLib.Module.Grassmannian.pluckerMorphism` and `plucker_quadric_two_four`.

## Main results

* `PaperLib.AlgebraicGeometry.LinearSystem.isClosed_baseLocus` and
  `isBasePointFree_iff_nonBaseOpen_eq_top`.
* `PaperLib.AlgebraicGeometry.LinearSystem.pullbackTwistingIsoOfToProj` and
  `pullbackTwistingIsoOfToProjectiveSpace`.
* `PaperLib.AlgebraicGeometry.Scheme.projectiveBundleMapOfEpiTwistingSheafIso`.
* `PaperLib.Module.Grassmannian.isClosedImmersion_pluckerMorphism` and
  `plucker_quadric_two_four`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  doi:10.1007/978-1-4757-3849-0.
* W. Fulton, *Intersection Theory*, Springer, 1998, doi:10.1007/978-1-4612-1700-8.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1994,
  doi:10.1002/9781118032527.
* J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics 133, Springer,
  1992, doi:10.1007/978-1-4757-2189-8.
* D. O. Orlov, *Projective bundles, monoidal transformations, and derived categories of coherent
  sheaves*, Russian Acad. Sci. Izv. Math. **41** (1993), 133–141,
  doi:10.1070/im1993v041n01abeh002182.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry TauCeti.AlgebraicGeometry
universe u

/-! ### Part 1: Sub-Linear Systems and Base Loci -/

namespace PaperLib.AlgebraicGeometry.LinearSystem

section SubLinearSystems
variable {R : Type*} [Semiring R] {X : Scheme.{u}}
variable (L : InvertibleSheaf X) [Module R Γ(L.obj, ⊤)] (V : Submodule R Γ(L.obj, ⊤))

/-- The non-base open $X \setminus \mathrm{Bs}(V) = \bigcup_{s \in V} X_s$. -/
def nonBaseOpen : X.Opens := ⨆ s : V, L.obj.nonvanishingLocus s.1

/-- Definitional unfolding of `nonBaseOpen`. -/
theorem nonBaseOpen_def : nonBaseOpen L V = ⨆ s : V, L.obj.nonvanishingLocus s.1 := by rfl

/-- The base locus $\mathrm{Bs}(V) = \left(\bigcup_{s \in V} X_s\right)^c \subseteq X$. -/
def baseLocus : Set X := ((nonBaseOpen L V : X.Opens) : Set X)ᶜ

/-- Definitional unfolding of `baseLocus`. -/
theorem baseLocus_def : baseLocus L V = ((nonBaseOpen L V : X.Opens) : Set X)ᶜ := by rfl

/-- The base locus $\mathrm{Bs}(V)$ is Zariski closed in $X$. -/
theorem isClosed_baseLocus : IsClosed (baseLocus L V) := (nonBaseOpen L V).isOpen.isClosed_compl

/-- A sub-linear system $V$ is base-point-free iff $\mathrm{Bs}(V) = \emptyset$. -/
def IsBasePointFree : Prop := baseLocus L V = ∅

/-- Definitional unfolding of `IsBasePointFree`. -/
theorem isBasePointFree_def : IsBasePointFree L V = (baseLocus L V = ∅) := by rfl

section ImplicitMem
variable {L} {V}

/-- A point lies in `nonBaseOpen L V` iff some section in $V$ does not vanish at it. -/
@[grind =] theorem mem_nonBaseOpen_iff {x : X} :
    x ∈ nonBaseOpen L V ↔ ∃ s ∈ V, x ∈ L.obj.nonvanishingLocus s := by
  rw [nonBaseOpen_def, Opens.mem_iSup]
  exact ⟨fun ⟨⟨s, hs⟩, h⟩ ↦ ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ ↦ ⟨⟨s, hs⟩, h⟩⟩

/-- A point lies in $\mathrm{Bs}(V)$ iff every section in $V$ vanishes at it. -/
@[grind =] theorem mem_baseLocus_iff {x : X} :
    x ∈ baseLocus L V ↔ ∀ s ∈ V, x ∉ L.obj.nonvanishingLocus s := by
  rw [baseLocus_def, Set.mem_compl_iff, SetLike.mem_coe, mem_nonBaseOpen_iff]; push Not; rfl

/-- $V$ is base-point-free iff its non-base open equals $\top$. -/
@[simp, grind =] theorem isBasePointFree_iff_nonBaseOpen_eq_top :
    IsBasePointFree L V ↔ nonBaseOpen L V = ⊤ := by
  rw [isBasePointFree_def, baseLocus_def, Set.compl_empty_iff, ← Opens.coe_top]
  exact SetLike.coe_set_eq
end ImplicitMem

/-- Larger sub-linear systems have smaller base loci. -/
theorem baseLocus_antitone {V₁ V₂ : Submodule R Γ(L.obj, ⊤)} (h : V₁ ≤ V₂) :
    baseLocus L V₂ ⊆ baseLocus L V₁ :=
  fun _ hx ↦ mem_baseLocus_iff.mpr fun s hs ↦ mem_baseLocus_iff.mp hx s (h hs)

/-- The base locus of $\top = \Gamma(X, \mathcal{L})$ equals `L.baseLocus`. -/
@[simp] theorem baseLocus_top_eq : baseLocus L (⊤ : Submodule R Γ(L.obj, ⊤)) = L.baseLocus := by
  ext x; simp [mem_baseLocus_iff, InvertibleSheaf.mem_baseLocus_iff]

/-- The base locus of $\bot$ is all of $X$. -/
@[simp] theorem baseLocus_bot_eq_univ : baseLocus L (⊥ : Submodule R Γ(L.obj, ⊤)) = Set.univ := by
  ext x; simp [mem_baseLocus_iff, Scheme.Modules.nonvanishingLocus_zero]
end SubLinearSystems

section GeneratingCharacterization
private theorem isGeneratingLinearMap_comp_equiv {R M N : Type u} [CommRing R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (e : N ≃ₗ[R] M) :
    L.IsGeneratingLinearMap R (v.comp e.toLinearMap) ↔ L.IsGeneratingLinearMap R v := by
  simp only [InvertibleSheaf.isGeneratingLinearMap_iff, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  have h : (⨆ n, L.obj.nonvanishingLocus (v (e n))) = ⨆ m, L.obj.nonvanishingLocus (v m) :=
    le_antisymm (iSup_le fun n ↦ le_iSup_of_le (e n) le_rfl)
      (iSup_le fun m ↦ le_iSup_of_le (e.symm m) (by simp))
  rw [h]

/-- $V$ is base-point-free iff $V \hookrightarrow \Gamma(X, \mathcal{L})$ is a generating map. -/
theorem isBasePointFree_iff_isGeneratingLinearMap {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (L : InvertibleSheaf X) (V : Submodule R Γ(L.obj, ⊤)) :
    IsBasePointFree L V ↔ L.IsGeneratingLinearMap R V.subtype := by
  rw [isBasePointFree_iff_nonBaseOpen_eq_top, nonBaseOpen_def,
    InvertibleSheaf.isGeneratingLinearMap_iff]; rfl

/-- Given a basis $(b_i)$ of $V$, $V$ is base-point-free iff $(b_i)$ is a generating family. -/
theorem isBasePointFree_iff_isGeneratingSectionFamily_basis {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {n : ℕ} (L : InvertibleSheaf X)
    (V : Submodule R Γ(L.obj, ⊤)) (b : Module.Basis (Fin (n + 1)) R V) :
    IsBasePointFree L V ↔ L.IsGeneratingSectionFamily (fun i ↦ (b i).1) := by
  rw [isBasePointFree_iff_isGeneratingLinearMap, ← L.isGeneratingLinearMap_constr_iff R,
    ← isGeneratingLinearMap_comp_equiv L V.subtype b.equivFun.symm]
  have hcomp : V.subtype.comp b.equivFun.symm.toLinearMap =
      (Pi.basisFun R (Fin (n + 1))).constr R (fun i ↦ (b i).1) :=
    (Pi.basisFun R (Fin (n + 1))).ext fun i ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.constr_basis,
        Pi.basisFun_apply, b.equivFun.injective (by simp : b.equivFun (b.equivFun.symm _) =
          b.equivFun (b i))]; rfl
  rw [hcomp]

variable (k : Type*) [DivisionRing k] {X : Scheme.{u}} {L : InvertibleSheaf X}
variable [Module k Γ(L.obj, ⊤)]
/-- The projective dimension $\dim |V| = \dim_k V - 1$. -/
def projectiveDim (V : Submodule k Γ(L.obj, ⊤)) : ℕ := Module.finrank k V - 1

/-- Definitional unfolding of `projectiveDim`. -/
theorem projectiveDim_def (V : Submodule k Γ(L.obj, ⊤)) :
    projectiveDim k V = Module.finrank k V - 1 := by rfl

/-- If $V$ admits a basis indexed by `Fin (n + 1)`, its projective dimension is `n`. -/
theorem projectiveDim_eq_of_basis {n : ℕ} (V : Submodule k Γ(L.obj, ⊤))
    (b : Module.Basis (Fin (n + 1)) k V) : projectiveDim k V = n := by
  rw [projectiveDim_def, Module.finrank_eq_card_basis b, Fintype.card_fin, Nat.add_sub_cancel]
end GeneratingCharacterization

section CartierSubLinearSystems
variable {X : Scheme.{u}} [IsIntegral X]

section BasicDivisors
variable {R : Type*} [Semiring R] (D : Scheme.CartierDivisor X) [Module R Γ(D.sheaf, ⊤)]
/-- The sub-linear system $|V| = \{\mathrm{div}_D(s) \mid s \in V \setminus \{0\}\}$. -/
def divisorsOfSubspace (V : Submodule R Γ(D.sheaf, ⊤)) : Set (Scheme.CartierDivisor X) :=
  {E | ∃ (s : V) (hs : s.1 ≠ 0), D.divOfSection hs = E}

/-- Definitional unfolding of `divisorsOfSubspace`. -/
theorem divisorsOfSubspace_def (V : Submodule R Γ(D.sheaf, ⊤)) :
    divisorsOfSubspace D V = {E | ∃ (s : V) (hs : s.1 ≠ 0), D.divOfSection hs = E} := by rfl

section ImplicitDivMem
variable {D}
/-- Membership characterization for `divisorsOfSubspace`. -/
@[grind =] theorem mem_divisorsOfSubspace_iff {E : Scheme.CartierDivisor X}
    {V : Submodule R Γ(D.sheaf, ⊤)} :
    E ∈ divisorsOfSubspace D V ↔ ∃ (s : V) (hs : s.1 ≠ 0), D.divOfSection hs = E := Iff.rfl
end ImplicitDivMem

/-- Every sub-linear system $|V|$ is contained in the complete linear system $|D|$. -/
theorem divisorsOfSubspace_subset_completeLinearSystem (V : Submodule R Γ(D.sheaf, ⊤)) :
    divisorsOfSubspace D V ⊆ D.completeLinearSystem := by
  rintro E ⟨_, hs0, rfl⟩; exact D.divOfSection_mem_completeLinearSystem hs0

/-- The sub-linear system attached to $\top = \Gamma(X, \mathcal{O}_X(D))$ is $|D|$. -/
@[simp] theorem divisorsOfSubspace_top_eq_completeLinearSystem :
    divisorsOfSubspace D (⊤ : Submodule R Γ(D.sheaf, ⊤)) = D.completeLinearSystem := by
  refine Set.Subset.antisymm (divisorsOfSubspace_subset_completeLinearSystem D ⊤) fun E hE ↦ ?_
  obtain ⟨s, hs, rfl⟩ := D.exists_divOfSection_eq_of_mem_completeLinearSystem hE
  exact ⟨⟨s, Submodule.mem_top⟩, hs, rfl⟩

/-- Intersection characterization: $\mathrm{Bs}(V) = \bigcap_{E \in |V|} \mathrm{Supp}(E)$. -/
theorem baseLocus_cartierDivisor_eq_iInter_support (V : Submodule R Γ(D.sheaf, ⊤)) :
    baseLocus (⟨D.sheaf, D.isInvertible_sheaf⟩ : InvertibleSheaf X) V =
      ⋂ E ∈ divisorsOfSubspace D V, E.support := by
  ext x; simp only [mem_baseLocus_iff, Set.mem_iInter, mem_divisorsOfSubspace_iff]
  refine ⟨fun hx E ⟨s, hs, hE⟩ ↦ by rw [← hE, D.support_divOfSection hs]; exact hx s.1 s.2,
    fun hx s hsV hxs ↦ ?_⟩
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hxs; exact hxs
  exact (D.support_divOfSection hs0 ▸ hx (D.divOfSection hs0) ⟨⟨s, hsV⟩, hs0, rfl⟩) hxs
end BasicDivisors

section ProjectivizationEquiv
variable {k : Type u} [Field k] [X.Over (Spec (.of k))] (D : Scheme.CartierDivisor X)
variable (hk : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X))
variable (V : Submodule k Γ(D.sheaf, ⊤))

/-- Projective-space parameterization $\mathbb{P}_k(V) \simeq |V|$ when $k \simeq \Gamma(X)$. -/
def projectivizationEquivDivisorsOfSubspace : Projectivization k V ≃ divisorsOfSubspace D V := by
  refine Equiv.ofBijective (Projectivization.lift (fun s : {v : V // v ≠ 0} ↦
      ⟨D.divOfSection (Submodule.coe_eq_zero.not.mpr s.2),
        ⟨s.1, Submodule.coe_eq_zero.not.mpr s.2, rfl⟩⟩) fun a b t h ↦ Subtype.ext ?_) ⟨?_, ?_⟩
  · have ht : t ≠ 0 := fun h0 ↦ a.2 (by rw [h, h0, zero_smul])
    refine (D.divOfSection_eq_iff (Submodule.coe_eq_zero.not.mpr a.2)
      (Submodule.coe_eq_zero.not.mpr b.2)).mpr
      ⟨Units.map (Scheme.Modules.baseRingToGlobalSections k X).toMonoidHom (Units.mk0 t ht), ?_⟩
    simpa [Scheme.Modules.base_smul_globalSections] using congrArg Subtype.val h
  · intro p₁ p₂ h
    induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
    induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
    obtain ⟨u, hu⟩ := (D.divOfSection_eq_iff (Submodule.coe_eq_zero.not.mpr hv₁)
      (Submodule.coe_eq_zero.not.mpr hv₂)).mp (congrArg Subtype.val h)
    let e : k ≃+* Γ(X, ⊤) := RingEquiv.ofBijective _ hk
    refine (Projectivization.mk_eq_mk_iff k v₁ v₂ hv₁ hv₂).mpr
      ⟨Units.map e.symm.toRingHom.toMonoidHom u, Subtype.ext ?_⟩
    change (e.symm u : k) • v₂.1 = v₁.1
    rw [Scheme.Modules.base_smul_globalSections, show Scheme.Modules.baseRingToGlobalSections k X
      (e.symm u) = u from e.apply_symm_apply u, ← hu]
  · rintro ⟨E, ⟨s, hs, rfl⟩⟩
    exact ⟨Projectivization.mk k s (Submodule.coe_eq_zero.not.mp hs), rfl⟩

/-- `projectivizationEquivDivisorsOfSubspace` sends $[s]$ to $\mathrm{div}_D(s)$. -/
@[simp, grind =] theorem projectivizationEquivDivisorsOfSubspace_mk {s : V} (hs : s ≠ 0) :
    (projectivizationEquivDivisorsOfSubspace D hk V (Projectivization.mk k s hs) :
      Scheme.CartierDivisor X) = D.divOfSection (Submodule.coe_eq_zero.not.mpr hs) := by rfl

/-- The inverse sends $\mathrm{div}_D(s)$ back to $[s]$. -/
@[simp, grind =]
theorem projectivizationEquivDivisorsOfSubspace_symm_divOfSection {s : V} (hs : s ≠ 0) :
    (projectivizationEquivDivisorsOfSubspace D hk V).symm
        ⟨D.divOfSection (Submodule.coe_eq_zero.not.mpr hs),
          mem_divisorsOfSubspace_iff.mpr ⟨s, Submodule.coe_eq_zero.not.mpr hs, rfl⟩⟩ =
      Projectivization.mk k s hs := by
  apply (projectivizationEquivDivisorsOfSubspace D hk V).injective; ext; simp
end ProjectivizationEquiv
end CartierSubLinearSystems

/-! ### Part 2: Induced Projective Morphisms and Rational Maps -/

section ProjectiveMorphisms
variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
variable (L : InvertibleSheaf X) (V : Submodule R Γ(L.obj, ⊤))

/-- Coordinate-free morphism $\Phi_V : X \to \mathrm{Proj}(\mathrm{Sym}_R V)$. -/
def toProj (hV : IsBasePointFree L V) :
    X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) :=
  L.toProjSym R V.subtype ((isBasePointFree_iff_isGeneratingLinearMap L V).mp hV)

/-- Definitional unfolding of `LinearSystem.toProj`. -/
theorem toProj_def (hV : IsBasePointFree L V) : toProj R L V hV =
    L.toProjSym R V.subtype ((isBasePointFree_iff_isGeneratingLinearMap L V).mp hV) := by rfl

/-- `toProj` commutes with projections to `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem toProj_projToSpec (hV : IsBasePointFree L V) :
    toProj R L V hV ≫ TauCeti.SymmetricAlgebra.projToSpec R V = X ↘ Spec (.of R) :=
  L.toProjSym_projToSpec V.subtype ((isBasePointFree_iff_isGeneratingLinearMap L V).mp hV)

/-- `toProj R L V hV` is a `Spec (.of R)`-morphism. -/
instance instIsOverToProj (hV : IsBasePointFree L V) : (toProj R L V hV).IsOver (Spec (.of R)) where
  comp_over := by rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, toProj_projToSpec]

/-- Preimage of $D_+(\iota(s))$ under `toProj` is $X_s$. -/
@[simp, grind =] theorem toProj_preimage_basicOpen (hV : IsBasePointFree L V) (s : V) :
    toProj R L V hV ⁻¹ᵁ Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V)
        (SymmetricAlgebra.ι R V s) = L.obj.nonvanishingLocus s.1 :=
  L.toProjSym_preimage_basicOpen_ι V.subtype
    ((isBasePointFree_iff_isGeneratingLinearMap L V).mp hV) s

/-- The twisting sheaf $\mathcal{O}(1)$ pulls back along `toProj R L V hV` to $\mathcal{L}$. -/
def pullbackTwistingIsoOfToProj (hV : IsBasePointFree L V) :
    (InvertibleSheaf.pullback (toProj R L V hV)).obj (symTwistingOne R V) ≅ L :=
  L.pullbackTwistingIsoOfToProjSym R V.subtype
    ((isBasePointFree_iff_isGeneratingLinearMap L V).mp hV)

variable {n : ℕ} (b : Module.Basis (Fin (n + 1)) R V)
/-- Projective morphism $\Phi_{V, b} : X \to \mathbb{P}^n_R$ for a basis $b$ of $V$. -/
def toProjectiveSpace (hV : IsBasePointFree L V) : X ⟶ projectiveSpace R n :=
  L.toProjectiveSpace R (fun i ↦ (b i).1)
    ((isBasePointFree_iff_isGeneratingSectionFamily_basis L V b).mp hV)

/-- Definitional unfolding of `LinearSystem.toProjectiveSpace`. -/
theorem toProjectiveSpace_def (hV : IsBasePointFree L V) : toProjectiveSpace R L V b hV =
    L.toProjectiveSpace R (fun i ↦ (b i).1)
      ((isBasePointFree_iff_isGeneratingSectionFamily_basis L V b).mp hV) := by rfl

/-- `toProjectiveSpace` commutes with structure morphisms to `Spec (.of R)`. -/
@[reassoc] theorem toProjectiveSpace_over (hV : IsBasePointFree L V) :
    toProjectiveSpace R L V b hV ≫ (projectiveSpace R n ↘ Spec (.of R)) = X ↘ Spec (.of R) :=
  L.toProjectiveSpace_over (fun i ↦ (b i).1)
    ((isBasePointFree_iff_isGeneratingSectionFamily_basis L V b).mp hV)

/-- `toProjectiveSpace R L V b hV` is a `Spec (.of R)`-morphism. -/
instance instIsOverToProjectiveSpace (hV : IsBasePointFree L V) :
    (toProjectiveSpace R L V b hV).IsOver (Spec (.of R)) where
  comp_over := toProjectiveSpace_over R L V b hV

/-- Preimage of the $i$-th standard chart of $\mathbb{P}^n_R$ under `toProjectiveSpace`. -/
@[simp, grind =] theorem toProjectiveSpace_preimage_basicOpen (hV : IsBasePointFree L V)
    (i : Fin (n + 1)) : toProjectiveSpace R L V b hV ⁻¹ᵁ projectiveSpaceBasicOpen R n i =
      L.obj.nonvanishingLocus (b i).1 :=
  L.toProjectiveSpace_preimage_basicOpen (fun j ↦ (b j).1)
    ((isBasePointFree_iff_isGeneratingSectionFamily_basis L V b).mp hV) i

/-- The twisting sheaf $\mathcal{O}_{\mathbb{P}^n_R}(1)$ pulls back to $\mathcal{L}$. -/
def pullbackTwistingIsoOfToProjectiveSpace (hV : IsBasePointFree L V) :
    (InvertibleSheaf.pullback (toProjectiveSpace R L V b hV)).obj
      (projectiveSpaceTwistingOne R n) ≅ L :=
  L.pullbackTwistingIsoOfToProjectiveSpace R (fun i ↦ (b i).1)
    ((isBasePointFree_iff_isGeneratingSectionFamily_basis L V b).mp hV)
end ProjectiveMorphisms

section RationalMaps
/-- On an integral scheme $X$, the non-base open of any nontrivial sub-linear system is dense. -/
theorem dense_nonBaseOpen_of_nontrivial {R : Type*} [Semiring R] {X : Scheme.{u}} [IsIntegral X]
    (L : InvertibleSheaf X) [Module R Γ(L.obj, ⊤)] (V : Submodule R Γ(L.obj, ⊤)) [Nontrivial V] :
    Dense (nonBaseOpen L V : Set X) := by
  obtain ⟨s, hs⟩ := exists_ne (0 : V)
  exact (nonBaseOpen L V).isOpen.dense ⟨genericPoint X, mem_nonBaseOpen_iff.mpr ⟨s.1, s.2,
    Scheme.Modules.genericPoint_mem_nonvanishingLocus_of_ne_zero L
      (Submodule.coe_eq_zero.not.mpr hs)⟩⟩

private theorem isGeneratingLinearMap_restrict_nonBaseOpen {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (L : InvertibleSheaf X)
    (V : Submodule R Γ(L.obj, ⊤)) :
    let U := nonBaseOpen L V
    let _ : U.toScheme.Over (Spec (.of R)) := ⟨U.ι ≫ (X ↘ Spec (.of R))⟩
    let _ : U.ι.IsOver (Spec (.of R)) := ⟨rfl⟩
    ((InvertibleSheaf.pullback U.ι).obj L).IsGeneratingLinearMap R
      ((InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := R) U.ι L).comp V.subtype) := by
  intro U _ _; rw [InvertibleSheaf.isGeneratingLinearMap_iff]
  have hloc (s : V) : ((InvertibleSheaf.pullback U.ι).obj L).obj.nonvanishingLocus
      (U.ι.pullbackSectionsLE L.obj ⊤ ⊤ U.ι.preimage_top.ge s.1) =
      U.ι ⁻¹ᵁ L.obj.nonvanishingLocus s.1 :=
    (Scheme.Modules.nonvanishingLocus_pullbackSectionsLE U.ι L.obj ⊤ ⊤ U.ι.preimage_top.ge
      s.1).trans (top_inf_eq _)
  simp only [LinearMap.comp_apply, InvertibleSheaf.pullbackGlobalSectionsLinearMap_apply,
    Submodule.coe_subtype, hloc, ← Scheme.Hom.preimage_iSup, ← nonBaseOpen_def]
  exact U.ι_preimage_self

private theorem isGeneratingSectionFamily_restrict_nonBaseOpen {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {n : ℕ} (L : InvertibleSheaf X)
    (V : Submodule R Γ(L.obj, ⊤)) (b : Module.Basis (Fin (n + 1)) R V) :
    let U := nonBaseOpen L V
    ((InvertibleSheaf.pullback U.ι).obj L).IsGeneratingSectionFamily
      (fun i ↦ L.pullbackGlobalSection U.ι (b i).1) := by
  intro U
  let _ : U.toScheme.Over (Spec (.of R)) := ⟨U.ι ≫ (X ↘ Spec (.of R))⟩
  let _ : U.ι.IsOver (Spec (.of R)) := ⟨rfl⟩
  rw [← InvertibleSheaf.isGeneratingLinearMap_constr_iff R]
  convert (isGeneratingLinearMap_comp_equiv ((InvertibleSheaf.pullback U.ι).obj L)
    ((InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := R) U.ι L).comp V.subtype)
    b.equivFun.symm).mpr (isGeneratingLinearMap_restrict_nonBaseOpen (R := R) L V) using 1
  exact (Pi.basisFun R (Fin (n + 1))).ext fun i ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.constr_basis,
      Pi.basisFun_apply, b.equivFun.injective (by simp : b.equivFun (b.equivFun.symm _) =
        b.equivFun (b i))]; rfl

private theorem open_ι_comp_toProjSym {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (U : X.Opens) (L : InvertibleSheaf X)
    (v : M →ₗ[R] Γ(L.obj, ⊤)) (hv : L.IsGeneratingLinearMap R v) :
    let _ : U.toScheme.Over (Spec (.of R)) := ⟨U.ι ≫ (X ↘ Spec (.of R))⟩
    let _ : U.ι.IsOver (Spec (.of R)) := ⟨rfl⟩
    U.ι ≫ L.toProjSym R v hv = ((InvertibleSheaf.pullback U.ι).obj L).toProjSym R
      ((InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := R) U.ι L).comp v)
      (hv.pullback U.ι) := by
  intro _ _; let f := L.toProjSym R v hv; let e := L.pullbackTwistingIsoOfToProjSym R v hv
  let O1 := symTwistingOne R M; let e1 := (InvertibleSheaf.pullbackComp U.ι f).app O1
  let _ : (U.ι ≫ f).IsOver (Spec (.of R)) :=
    ⟨by rw [Category.assoc, comp_over f (Spec (.of R))]; rfl⟩
  refine (InvertibleSheaf.toProjSym_pullback_symUniversalPair (R := R) (M := M)
    (U.ι ≫ f)).symm.trans (InvertibleSheaf.toProjSym_eq_of_iso (hv.pullback U.ι) _
      ((InvertibleSheaf.pullback U.ι).mapIso e.symm ≪≫ e1) fun m ↦ ?_).symm
  have hinv : e.inv.hom.app ⊤ (v m) =
      f.pullbackSectionsLE O1.obj ⊤ ⊤ f.preimage_top.ge (symUniversalLinearMap R M m) := by
    rw [← L.pullbackTwistingIsoOfToProjSym_hom_app_top v hv m]
    have h := congrArg (fun φ : (InvertibleSheaf.pullback f).obj O1 ⟶ _ ↦
      φ.hom.app ⊤ (f.pullbackSectionsLE O1.obj ⊤ ⊤ f.preimage_top.ge
        (symUniversalLinearMap R M m))) e.hom_inv_id
    change e.inv.hom.app ⊤ (e.hom.hom.app ⊤ _) = Scheme.Modules.Hom.app (𝟙 _) ⊤ _ at h
    rw [Scheme.Modules.Hom.id_app] at h; exact h
  have he1 : e1.hom.hom = (Scheme.Modules.pullbackComp U.ι f).hom.app O1.obj := by
    rw [show e1.hom.hom = _ from InvertibleSheaf.pullbackComp_hom_app_hom U.ι f O1]
    change eqToHom rfl ≫ _ ≫ eqToHom rfl = _
    simp only [eqToHom_refl, Category.id_comp]; exact Category.comp_id _
  change (e1.hom.hom.app ⊤) (((InvertibleSheaf.pullback U.ι).mapIso e.symm).hom.hom.app ⊤
    (U.ι.pullbackSectionsLE L.obj ⊤ ⊤ U.ι.preimage_top.ge (v m))) =
    (U.ι ≫ f).pullbackSectionsLE O1.obj ⊤ ⊤ (U.ι ≫ f).preimage_top.ge (symUniversalLinearMap R M m)
  rw [show (((InvertibleSheaf.pullback U.ι).mapIso e.symm).hom.hom.app ⊤) _ = _ from
    Scheme.Hom.pullbackSectionsLE_naturality U.ι L.obj ⊤ ⊤ U.ι.preimage_top.ge e.inv.hom (v m),
    hinv, he1]
  exact Scheme.Hom.pullbackSectionsLE_comp_hom f O1.obj ⊤ U.ι ⊤ f.preimage_top.ge
    U.ι.preimage_top.ge (symUniversalLinearMap R M m)

private theorem toRationalMap_eq_of_hom_eq {X Y : Scheme.{u}}
    (p : X.PartialMap Y) (f : X ⟶ Y) (hhom : p.hom = p.domain.ι ≫ f) :
    p.toRationalMap = f.toRationalMap := by
  have hres : p = f.toPartialMap.restrict p.domain p.dense_domain le_top :=
    Scheme.PartialMap.ext _ _ rfl (by
      simp [hhom, Scheme.Hom.toPartialMap, Scheme.PartialMap.restrict])
  rw [hres]; exact Scheme.PartialMap.restrict_toRationalMap f.toPartialMap p.domain p.dense_domain _

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of R))]
variable (L : InvertibleSheaf X) (V : Submodule R Γ(L.obj, ⊤))

private def toProjPartialMap [Nontrivial V] :
    X.PartialMap (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V)) where
  domain := nonBaseOpen L V; dense_domain := dense_nonBaseOpen_of_nontrivial L V
  hom := let U := nonBaseOpen L V
    let _ : U.toScheme.Over (Spec (.of R)) := ⟨U.ι ≫ (X ↘ Spec (.of R))⟩
    let _ : U.ι.IsOver (Spec (.of R)) := ⟨rfl⟩
    ((InvertibleSheaf.pullback U.ι).obj L).toProjSym R
      ((InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := R) U.ι L).comp V.subtype)
      (isGeneratingLinearMap_restrict_nonBaseOpen (R := R) L V)

/-- Coordinate-free rational map $X \dashrightarrow \mathrm{Proj}(\mathrm{Sym}_R V)$. -/
def toProjRationalMap [Nontrivial V] :
    X ⤏ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) :=
  (toProjPartialMap R L V).toRationalMap

/-- `nonBaseOpen L V` is contained in the domain of `toProjRationalMap R L V`. -/
theorem nonBaseOpen_le_domain_toProjRationalMap [Nontrivial V] :
    nonBaseOpen L V ≤ (toProjRationalMap R L V).domain :=
  (toProjPartialMap R L V).le_domain_toRationalMap

/-- When $V$ is base-point-free, `toProjRationalMap R L V = (toProj R L V hV).toRationalMap`. -/
theorem toProjRationalMap_eq_toRationalMap [Nontrivial V] (hV : IsBasePointFree L V) :
    toProjRationalMap R L V = (toProj R L V hV).toRationalMap :=
  toRationalMap_eq_of_hom_eq (toProjPartialMap R L V) (toProj R L V hV)
    (open_ι_comp_toProjSym (nonBaseOpen L V) L V.subtype
      ((isBasePointFree_iff_isGeneratingLinearMap L V).mp hV)).symm

private def toProjectiveSpacePartialMap {n : ℕ} (b : Module.Basis (Fin (n + 1)) R V) :
    X.PartialMap (projectiveSpace R n) where
  domain := nonBaseOpen L V
  dense_domain := by
    have _ : Nontrivial R := RingHom.domain_nontrivial (Scheme.Modules.baseRingToGlobalSections R X)
    have _ : Nontrivial V := b.equivFun.symm.injective.nontrivial
    exact dense_nonBaseOpen_of_nontrivial L V
  hom := let U := nonBaseOpen L V
    let _ : U.toScheme.Over (Spec (.of R)) := ⟨U.ι ≫ (X ↘ Spec (.of R))⟩
    ((InvertibleSheaf.pullback U.ι).obj L).toProjectiveSpace R
      (fun i ↦ L.pullbackGlobalSection U.ι (b i).1)
      (isGeneratingSectionFamily_restrict_nonBaseOpen (R := R) L V b)

/-- Rational map $X \dashrightarrow \mathbb{P}^n_R$ induced by a basis $b$ of $V$. -/
def toProjectiveSpaceRationalMap {n : ℕ} (b : Module.Basis (Fin (n + 1)) R V) :
    X ⤏ projectiveSpace R n := (toProjectiveSpacePartialMap R L V b).toRationalMap

/-- `nonBaseOpen L V` is contained in the domain of `toProjectiveSpaceRationalMap`. -/
theorem nonBaseOpen_le_domain_toProjectiveSpaceRationalMap {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) R V) :
    nonBaseOpen L V ≤ (toProjectiveSpaceRationalMap R L V b).domain :=
  (toProjectiveSpacePartialMap R L V b).le_domain_toRationalMap

/-- When $V$ is base-point-free, `toProjectiveSpaceRationalMap` agrees with `toProjectiveSpace`. -/
theorem toProjectiveSpaceRationalMap_eq_toRationalMap {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) R V) (hV : IsBasePointFree L V) :
    toProjectiveSpaceRationalMap R L V b = (toProjectiveSpace R L V b hV).toRationalMap := by
  let U := nonBaseOpen L V
  let _ : U.toScheme.Over (Spec (.of R)) := ⟨U.ι ≫ (X ↘ Spec (.of R))⟩
  let _ : U.ι.IsOver (Spec (.of R)) := ⟨rfl⟩
  have hlin : (InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := R) U.ι L).comp
      ((Pi.basisFun R (Fin (n + 1))).constr R (fun i ↦ (b i).1)) =
      (Pi.basisFun R (Fin (n + 1))).constr R (fun i ↦ L.pullbackGlobalSection U.ι (b i).1) :=
    (Pi.basisFun R (Fin (n + 1))).ext fun i ↦ by simp; rfl
  refine toRationalMap_eq_of_hom_eq (toProjectiveSpacePartialMap R L V b)
    (toProjectiveSpace R L V b hV) ?_
  rw [toProjectiveSpace_def, InvertibleSheaf.toProjectiveSpace_def, ← Category.assoc,
    open_ι_comp_toProjSym]
  change ((InvertibleSheaf.pullback U.ι).obj L).toProjectiveSpace R _
    (isGeneratingSectionFamily_restrict_nonBaseOpen (R := R) L V b) = _
  rw [InvertibleSheaf.toProjectiveSpace_def]; congr 1
  exact (InvertibleSheaf.toProjSym_eq_of_iso _ _ (Iso.refl _) fun c ↦ by
    change Scheme.Modules.Hom.app (𝟙 _) ⊤ _ = _
    rw [Scheme.Modules.Hom.id_app]; exact LinearMap.congr_fun hlin c).symm
end RationalMaps
end PaperLib.AlgebraicGeometry.LinearSystem

/-! ### Part 3: Projective Bundle Tautological Surjection and Rank-One Grassmannian Bridge -/

namespace PaperLib.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry.Scheme

section ProjectiveBundleTautological
variable (X : Scheme.{u}) (E : QuasicoherentSheaf X)

/-- Tautological morphism $\pi_{\mathcal{E}}^* \mathcal{E} \to \mathcal{O}(1)$. -/
def projectiveBundleTautologicalHom :
    (Scheme.Modules.pullback (X.projectiveBundleToBase E)).obj E.obj ⟶
      X.projectiveBundleTwistingSheaf E 1 :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (X.projectiveBundleToBase E)).homEquiv
      E.obj (X.projectiveBundleTwistingSheaf E 1)).symm
    ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E.obj ≫
      X.projectiveBundleSymToTwistingSheaf E 1)

/-- Definitional unfolding of `projectiveBundleTautologicalHom`. -/
theorem projectiveBundleTautologicalHom_def : projectiveBundleTautologicalHom X E =
    ((Scheme.Modules.pullbackPushforwardAdjunction (X.projectiveBundleToBase E)).homEquiv
        E.obj (X.projectiveBundleTwistingSheaf E 1)).symm
      ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E.obj ≫
        X.projectiveBundleSymToTwistingSheaf E 1) := by rfl

/-- Adjunction characterization of `projectiveBundleTautologicalHom`. -/
@[simp] theorem homEquiv_projectiveBundleTautologicalHom :
    (Scheme.Modules.pullbackPushforwardAdjunction (X.projectiveBundleToBase E)).homEquiv
        E.obj (X.projectiveBundleTwistingSheaf E 1) (projectiveBundleTautologicalHom X E) =
      (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E.obj ≫
        X.projectiveBundleSymToTwistingSheaf E 1 := Equiv.apply_symm_apply _ _

/-- On pulled-back sections, `projectiveBundleTautologicalHom` recovers the degree-one map. -/
theorem projectiveBundleTautologicalHom_app_pullbackSections (V : X.Opens) (s : Γ(E.obj, V)) :
    (projectiveBundleTautologicalHom X E).app (X.projectiveBundleToBase E ⁻¹ᵁ V)
        ((X.projectiveBundleToBase E).pullbackSections E.obj V s) =
      Scheme.Modules.Hom.app (X.projectiveBundleSymToTwistingSheaf E 1) V
        (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E.obj)
          V s) := by
  let π := X.projectiveBundleToBase E; let adj := Scheme.Modules.pullbackPushforwardAdjunction π
  have h := congrArg (fun φ : (E.obj : X.Modules) ⟶ _ ↦ Scheme.Modules.Hom.app φ V s) <|
    (adj.homEquiv_unit E.obj (X.projectiveBundleTwistingSheaf E 1)
      (projectiveBundleTautologicalHom X E)).symm.trans
      (homEquiv_projectiveBundleTautologicalHom X E)
  change ((Scheme.Modules.pushforward π).map (projectiveBundleTautologicalHom X E)).app V
    ((adj.unit.app E.obj).app V s) = _ at h
  rw [Scheme.Modules.pushforward_map_app] at h
  exact (congrArg ((projectiveBundleTautologicalHom X E).app (π ⁻¹ᵁ V))
    (Scheme.Hom.pullbackSections_apply π (E.obj : X.Modules) V s)).trans h

/-- Tautological surjection $\pi_{\mathcal{E}}^* \mathcal{E} \twoheadrightarrow \mathcal{O}(1)$. -/
instance epi_projectiveBundleTautologicalHom : Epi (projectiveBundleTautologicalHom X E) := by
  let A := ((gradedSymmetricAlgebra X).obj E).obj; let h1 : ((1 : ℕ) : ℤ) = 1 := rfl
  let iso1 : (E.obj : X.Modules) ≅ A.X 1 :=
    ((SheafOfModules.symmetricPowerOneIso X.sheaf).app E.obj).symm ≪≫
      eqToIso (gradedSymmetricAlgebra_obj_obj_X E 1).symm
  let p := ((Scheme.Modules.pullback A.relativeProjToBase).mapIso iso1).hom
  have hfac : projectiveBundleTautologicalHom X E =
      p ≫ A.pullbackToRelativeProjTwistingSheaf h1 := by
    rw [projectiveBundleTautologicalHom_def, projectiveBundleSymToTwistingSheaf_def,
      CommMon.pullbackToRelativeProjTwistingSheaf_def]
    let adj := Scheme.Modules.pullbackPushforwardAdjunction A.relativeProjToBase
    exact (congrArg ((adj.homEquiv (E.obj : X.Modules) (A.relativeProjTwistingSheaf 1)).symm)
        (Category.assoc _ _ _).symm).trans <|
      adj.homEquiv_naturality_left_symm iso1.hom (A.relativeProjToTwistingSheaf h1)
  refine ⟨fun g₁ g₂ h ↦ ?_⟩
  let g₁' : A.relativeProjTwistingSheaf 1 ⟶ _ := g₁
  let g₂' : A.relativeProjTwistingSheaf 1 ⟶ _ := g₂
  have h' : p ≫ (A.pullbackToRelativeProjTwistingSheaf h1 ≫ g₁') =
      p ≫ (A.pullbackToRelativeProjTwistingSheaf h1 ≫ g₂') :=
    (Category.assoc _ _ g₁').symm.trans <| (congrArg (· ≫ g₁') hfac).symm.trans <|
      h.trans <| (congrArg (· ≫ g₂') hfac).trans (Category.assoc _ _ g₂')
  exact (CommMon.epi_pullbackToRelativeProjTwistingSheaf_of_pos A
    (X.isGeneratedInDegreeOne_gradedSymmetricAlgebra E) one_pos h1).left_cancellation g₁' g₂'
    ((epi_of_epi_fac ((Scheme.Modules.pullback A.relativeProjToBase).mapIso
      iso1).inv_hom_id).left_cancellation _ _ h')
end ProjectiveBundleTautological

section ProjectiveBundlePullback
variable {S : Scheme.{u}} {E' E : QuasicoherentSheaf S}
/-- For $\varphi : \mathcal{E}' \twoheadrightarrow \mathcal{E}$, `projectiveBundleMapOfEpi φ`
pulls back $\mathcal{O}(n)$ to $\mathcal{O}(n)$. -/
def projectiveBundleMapOfEpiTwistingSheafIso (φ : E' ⟶ E) [Epi φ.hom] (n : ℤ) :
    (Scheme.Modules.pullback (projectiveBundleMapOfEpi φ)).obj
      (S.projectiveBundleTwistingSheaf E' n) ≅ S.projectiveBundleTwistingSheaf E n :=
  CommMon.relativeProjTwistingSheafIso (((gradedSymmetricAlgebra S).map φ).hom)
    (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
      (CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi_one _ U hU
        (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp
          (S.isGeneratedInDegreeOne_gradedSymmetricAlgebra E) U hU)))
    (S.isGeneratedInDegreeOne_gradedSymmetricAlgebra E') n

/-- On Picard classes, `projectiveBundleMapOfEpi φ` preserves $[\mathcal{O}(n)]$. -/
@[simp] theorem pullback_projectiveBundleMapOfEpi_twistingClass (φ : E' ⟶ E) [Epi φ.hom] (n : ℤ) :
    LineBundleClass.pullback (projectiveBundleMapOfEpi φ) (S.projectiveBundleTwistingClass E' n) =
      S.projectiveBundleTwistingClass E n := by
  rw [projectiveBundleTwistingClass_def, projectiveBundleTwistingClass_def,
    LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨projectiveBundleMapOfEpiTwistingSheafIso φ n⟩
end ProjectiveBundlePullback

section RankOneBridge
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
/-- Canonical $\mathrm{Spec}\,R$-isomorphism $\mathbb{P}_R(M) \cong \mathrm{Gr}(1, M)$. -/
def projectiveBundleSpecIsoGrassmannianOne :
    (Spec (.of R)).projectiveBundle ⟨tilde (R := .of R) (ModuleCat.of R M), inferInstance⟩ ≅
      Module.Grassmannian.scheme R M 1 :=
  projectiveBundleSpecModuleIso R M ≪≫ (Module.Grassmannian.rankOneIsoProj R M).symm

/-- Definitional unfolding of `projectiveBundleSpecIsoGrassmannianOne`. -/
theorem projectiveBundleSpecIsoGrassmannianOne_def : projectiveBundleSpecIsoGrassmannianOne R M =
    projectiveBundleSpecModuleIso R M ≪≫ (Module.Grassmannian.rankOneIsoProj R M).symm := by rfl

/-- Forward bridge commutes with projections to $\mathrm{Spec}\,R$. -/
@[reassoc (attr := simp)] theorem projectiveBundleSpecIsoGrassmannianOne_hom_toSpec :
    (projectiveBundleSpecIsoGrassmannianOne R M).hom ≫ Module.Grassmannian.toSpec R M 1 =
      (Spec (.of R)).projectiveBundleToBase
        ⟨tilde (R := .of R) (ModuleCat.of R M), inferInstance⟩ := by
  rw [projectiveBundleSpecIsoGrassmannianOne_def, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    Module.Grassmannian.rankOneIsoProj_inv_toSpec, projectiveBundleSpecModuleIso_hom_projToSpec]

/-- Inverse bridge commutes with projections to $\mathrm{Spec}\,R$. -/
@[reassoc (attr := simp)] theorem projectiveBundleSpecIsoGrassmannianOne_inv_toBase :
    (projectiveBundleSpecIsoGrassmannianOne R M).inv ≫
        (Spec (.of R)).projectiveBundleToBase
          ⟨tilde (R := .of R) (ModuleCat.of R M), inferInstance⟩ =
      Module.Grassmannian.toSpec R M 1 := by
  rw [projectiveBundleSpecIsoGrassmannianOne_def, Iso.trans_inv, Category.assoc, Iso.symm_inv,
    projectiveBundleSpecModuleIso_inv_toBase, Module.Grassmannian.rankOneIsoProj_hom_projToSpec]
end RankOneBridge
end PaperLib.AlgebraicGeometry.Scheme

/-! ### Part 4: Scheme-Theoretic Grassmannian–Plücker Closed Immersion -/

namespace PaperLib.Module.Grassmannian

open _root_.Module.Grassmannian

open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec
  awayι_projToSpec)
open SymmetricAlgebra (ι)
open HomogeneousLocalization (Away)
open Set.powersetCard (ofFinEmbEquiv mem_range_ofFinEmbEquiv_symm_iff_mem)

section PluckerAlgebra
variable (R : Type u) [CommRing R] {n k : ℕ}

/-- Standard basis $k$-tuple in $R^n$ indexed by $S \in \binom{\mathrm{Fin}\,n}{k}$. -/
def pluckerBasisTuple (S : Set.powersetCard (Fin n) k) : Fin k → Fin n → R :=
  fun i ↦ Pi.single (ofFinEmbEquiv.symm S i) 1

/-- Definitional evaluation of `pluckerBasisTuple`. -/
theorem pluckerBasisTuple_apply (S : Set.powersetCard (Fin n) k) (i : Fin k) :
    pluckerBasisTuple R S i = Pi.single (ofFinEmbEquiv.symm S i) 1 := by rfl

/-- The Plücker vector of `pluckerBasisTuple R S` is `Pi.single S 1`. -/
@[simp] theorem plucker_pluckerBasisTuple (S : Set.powersetCard (Fin n) k) :
    TauCeti.plucker (pluckerBasisTuple R S) = Pi.single S 1 := by
  funext T; rw [TauCeti.plucker_apply]
  by_cases hTS : T = S
  · subst hTS; rw [Pi.single_eq_same]; convert Matrix.det_one (n := Fin k) (R := R)
    ext i j; simp only [Matrix.of_apply, pluckerBasisTuple_apply, Pi.single_apply, Matrix.one_apply]
    exact if_congr ((ofFinEmbEquiv.symm T).injective.eq_iff.trans eq_comm) rfl rfl
  · rw [Pi.single_eq_of_ne hTS]
    obtain ⟨a, haT, haS⟩ := Set.not_subset.mp fun hsub : (T : Set (Fin n)) ⊆ S ↦ hTS <|
      Subtype.ext <| Finset.eq_of_subset_of_card_le (by exact_mod_cast hsub) (by rw [T.2, S.2])
    obtain ⟨j, hj⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem T a).mpr haT
    refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
    simp only [Matrix.of_apply, pluckerBasisTuple_apply, hj, Pi.single_apply]
    exact ite_eq_right_iff.mpr fun h ↦
      (haS (h ▸ (mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨i, rfl⟩)).elim

/-- Universal $k \times n$ matrix over `ChartAlgebra R x`. -/
def universalChartMatrix (x : Fin k → Fin n → R) : Fin k → Fin n → ChartAlgebra R x :=
  fun i j ↦ ChartAlgebra.universalLinearMap R x (Pi.single j 1) i

/-- Evaluation of `universalChartMatrix`. -/
@[grind =] theorem universalChartMatrix_apply (x : Fin k → Fin n → R) (i : Fin k)
    (j : Fin n) : universalChartMatrix R x i j =
      ChartAlgebra.universalLinearMap R x (Pi.single j 1) i := by rfl

/-- The $S$-th Plücker minor of `universalChartMatrix R x` equals `transitionDet`. -/
theorem plucker_universalChartMatrix_eq_transitionDet (x : Fin k → Fin n → R)
    (S : Set.powersetCard (Fin n) k) :
    TauCeti.plucker (universalChartMatrix R x) S =
      ChartAlgebra.transitionDet R x (pluckerBasisTuple R S) := by
  rw [TauCeti.plucker_apply, ChartAlgebra.transitionDet_def]; congr 1; ext i j
  simp [universalChartMatrix_apply, ChartAlgebra.transitionMatrix_apply, pluckerBasisTuple_apply]

/-- On the standard chart at `pluckerBasisTuple R S`, the $S$-th Plücker minor is `1`. -/
@[simp] theorem plucker_universalChartMatrix_self (S : Set.powersetCard (Fin n) k) :
    TauCeti.plucker (universalChartMatrix R (pluckerBasisTuple R S)) S = 1 := by
  rw [plucker_universalChartMatrix_eq_transitionDet, ChartAlgebra.transitionDet_self]

/-- Dehomogenization $\mathrm{Sym}_R(R^I) \to \mathrm{ChartAlgebra}\,R\,x$, $e_T \mapsto p_T$. -/
def pluckerDehom (x : Fin k → Fin n → R) :
    SymmetricAlgebra R (Set.powersetCard (Fin n) k → R) →ₐ[R] ChartAlgebra R x :=
  SymmetricAlgebra.lift ((Pi.basisFun R (Set.powersetCard (Fin n) k)).constr R
    (TauCeti.plucker (universalChartMatrix R x)))

/-- Definitional unfolding of `pluckerDehom`. -/
theorem pluckerDehom_def (x : Fin k → Fin n → R) : pluckerDehom R x =
    SymmetricAlgebra.lift ((Pi.basisFun R (Set.powersetCard (Fin n) k)).constr R
      (TauCeti.plucker (universalChartMatrix R x))) := by rfl

/-- `pluckerDehom R x` maps $\iota(c)$ to $\sum_S c_S p_S(M_x)$. -/
@[simp] theorem pluckerDehom_ι (x : Fin k → Fin n → R) (c : Set.powersetCard (Fin n) k → R) :
    pluckerDehom R x (ι R _ c) =
      ∑ S : Set.powersetCard (Fin n) k, c S • TauCeti.plucker (universalChartMatrix R x) S := by
  simp [pluckerDehom_def, Module.Basis.constr_apply_fintype]

/-- `pluckerDehom R x` maps $\iota(e_T)$ to $p_T(M_x)$. -/
theorem pluckerDehom_ι_single (x : Fin k → Fin n → R) (T : Set.powersetCard (Fin n) k) :
    pluckerDehom R x (ι R _ (Pi.single T 1)) = TauCeti.plucker (universalChartMatrix R x) T := by
  rw [pluckerDehom_ι, Finset.sum_eq_single T] <;> simp +contextual [Pi.single_eq_of_ne]

/-- By Cauchy–Binet, `pluckerDehom R x` sends $\iota(\mathrm{plucker}(x))$ to `1`. -/
theorem pluckerDehom_ι_plucker (x : Fin k → Fin n → R) :
    pluckerDehom R x (ι R _ (TauCeti.plucker x)) = 1 := by
  let f := algebraMap R (ChartAlgebra R x)
  rw [pluckerDehom_ι, Finset.sum_congr rfl fun S _ ↦ by
      rw [Algebra.smul_def (R := R) (A := ChartAlgebra R x), mul_comm, ← TauCeti.plucker_map f],
    ← TauCeti.det_mul_transpose_eq_sum_plucker_mul (universalChartMatrix R x) (fun l j ↦ f (x l j))]
  suffices h : Matrix.of (universalChartMatrix R x) *
      (Matrix.of fun l j ↦ f (x l j)).transpose = 1 by rw [h, Matrix.det_one]
  ext i l; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    universalChartMatrix_apply, Matrix.one_apply]
  have hlin := congrFun (ChartAlgebra.universalLinearMap_apply_self R x l) i
  rw [show x l = ∑ j, x l j • Pi.single j (1 : R) by ext j; simp [Pi.single_apply],
    map_sum, Finset.sum_apply] at hlin
  have hterm : ∑ j, ChartAlgebra.universalLinearMap R x (x l j • Pi.single j (1 : R)) i =
      ∑ j, ChartAlgebra.universalLinearMap R x (Pi.single j 1) i * f (x l j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [LinearMap.map_smul, Pi.smul_apply, Algebra.smul_def (R := R) (A := ChartAlgebra R x),
        mul_comm]
  rw [← hterm, hlin, Pi.single_apply, eq_comm]

/-- The image of $\iota(\mathrm{plucker}(x))$ under `pluckerDehom R x` is a unit. -/
theorem isUnit_pluckerDehom_ι_plucker (x : Fin k → Fin n → R) :
    IsUnit ((pluckerDehom R x).toRingHom (ι R _ (TauCeti.plucker x))) := by
  change IsUnit (pluckerDehom R x _); rw [pluckerDehom_ι_plucker]; exact isUnit_one

private theorem isUnit_pluckerDehom_ι_single (S : Set.powersetCard (Fin n) k) :
    IsUnit ((pluckerDehom R (pluckerBasisTuple R S)).toRingHom (ι R _ (Pi.single S 1))) := by
  change IsUnit (pluckerDehom R _ _); rw [pluckerDehom_ι_single, plucker_universalChartMatrix_self]
  exact isUnit_one

/-- Standard Plücker chart algebra homomorphism $\iota(e_T) / \iota(e_S) \mapsto p_T(M_S)$. -/
def pluckerChartAlgHom (S : Set.powersetCard (Fin n) k) :
    Away (homogeneousSubmodule R (Set.powersetCard (Fin n) k → R)) (ι R _ (Pi.single S 1)) →ₐ[R]
      ChartAlgebra R (pluckerBasisTuple R S) where
  toRingHom := Away.lift (homogeneousSubmodule R _)
    (pluckerDehom R (pluckerBasisTuple R S)).toRingHom (isUnit_pluckerDehom_ι_single R S)
  commutes' r := by
    rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
    change Away.lift _ _ _ (algebraMap _ _ (algebraMap R _ r)) = _
    rw [Away.lift_algebraMap]; exact (pluckerDehom R (pluckerBasisTuple R S)).commutes r

/-- `pluckerChartAlgHom R S` maps $\iota(e_T) / \iota(e_S)$ to $p_T(M_S)$. -/
@[simp] theorem pluckerChartAlgHom_ι_over_self (S T : Set.powersetCard (Fin n) k) :
    pluckerChartAlgHom R S (Away.mk (homogeneousSubmodule R _)
      (ι_mem_homogeneousSubmodule R _ (Pi.single S 1)) 1 (ι R _ (Pi.single T 1))
      (by rw [one_smul]; exact ι_mem_homogeneousSubmodule R _ _)) =
      TauCeti.plucker (universalChartMatrix R (pluckerBasisTuple R S)) T := by
  change Away.lift _ _ _ _ = _; rw [Away.lift_mk]
  have hu : (isUnit_pluckerDehom_ι_single R S).unit = 1 := Units.ext <| by
    change pluckerDehom R _ _ = 1; rw [pluckerDehom_ι_single, plucker_universalChartMatrix_self]
  rw [hu, one_pow, inv_one, Units.val_one, mul_one]; exact pluckerDehom_ι_single R _ T

private theorem det_one_updateCol {A : Type*} [CommRing A] {k : ℕ} (i : Fin k) (v : Fin k → A) :
    ((1 : Matrix (Fin k) (Fin k) A).updateCol i v).det = v i := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp [Matrix.updateCol_apply]
  · intro σ _ hσ
    obtain ⟨r, hri, hσr⟩ : ∃ r : Fin k, r ≠ i ∧ σ r ≠ r := by
      by_contra hall; push Not at hall; apply hσ; refine Equiv.ext fun r ↦ ?_
      by_cases hr : r = i
      · subst hr; by_contra h; exact h (σ.injective (hall (σ r) h))
      · exact hall r hr
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by
      rw [Matrix.updateCol_ne hri, Matrix.one_apply_ne hσr]), smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ 1) h

/-- Chart surjectivity: every Plücker chart algebra homomorphism is surjective. -/
theorem surjective_pluckerChartAlgHom (S : Set.powersetCard (Fin n) k) :
    Function.Surjective (pluckerChartAlgHom R S) := by
  let x := pluckerBasisTuple R S; let A := (pluckerChartAlgHom R S).range
  have hgen (i : Fin k) (j : Fin n) :
      ChartAlgebra.universalLinearMap R x (Pi.single j 1) i ∈ A := by
    by_cases hj : j ∈ S
    · obtain ⟨l, hl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem S j).mpr hj
      rw [show Pi.single j (1 : R) = x l by simp [x, pluckerBasisTuple_apply, hl],
        ChartAlgebra.universalLinearMap_apply_self, Pi.single_apply]
      split_ifs; exacts [A.one_mem, A.zero_mem]
    · let f : Fin k → Fin n := Function.update (ofFinEmbEquiv.symm S) i j
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        dsimp only [f] at hab; by_cases ha : a = i <;> by_cases hb : b = i
        · exact ha.trans hb.symm
        · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
          exact (hj ((mem_range_ofFinEmbEquiv_symm_iff_mem S j).mp ⟨b, hab.symm⟩)).elim
        · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
          exact (hj ((mem_range_ofFinEmbEquiv_symm_iff_mem S j).mp ⟨a, hab⟩)).elim
        · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
          exact (ofFinEmbEquiv.symm S).injective hab
      let e : Fin k ↪ Fin n := ⟨f, hf_inj⟩
      obtain ⟨σ, hσ⟩ := Matrix.exists_det_submatrix_eq_sign_mul_plucker
        (Matrix.of (universalChartMatrix R x)) e
      have hsub : (Matrix.of (universalChartMatrix R x)).submatrix id e =
          (1 : Matrix (Fin k) (Fin k) (ChartAlgebra R x)).updateCol i
            (fun r ↦ universalChartMatrix R x r j) := by
        ext r c; by_cases hci : c = i
        · subst hci; simp [e, f, Matrix.updateCol_self]
        · rw [Matrix.updateCol_ne hci]
          simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, e, Function.Embedding.coeFn_mk,
            f, Function.update_of_ne hci, universalChartMatrix_apply]
          rw [show Pi.single (ofFinEmbEquiv.symm S c) (1 : R) = x c from rfl,
            ChartAlgebra.universalLinearMap_apply_self, Pi.single_apply, Matrix.one_apply]
      rw [hsub, det_one_updateCol] at hσ
      refine ⟨((σ.sign : ℤ) : R) • Away.mk (homogeneousSubmodule R _)
        (ι_mem_homogeneousSubmodule R _ (Pi.single S 1)) 1
        (ι R _ (Pi.single (Set.powersetCard.ofFinEmb k (Fin n) e) 1))
        (by rw [one_smul]; exact ι_mem_homogeneousSubmodule R _ _), ?_⟩
      change pluckerChartAlgHom R S _ = _
      rw [map_smul, pluckerChartAlgHom_ι_over_self, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      exact hσ.symm
  have hmem (m : Fin n → R) (i : Fin k) : ChartAlgebra.universalLinearMap R x m i ∈ A := by
    rw [show m = ∑ j, m j • Pi.single j (1 : R) by ext j; simp [Pi.single_apply],
      map_sum, Finset.sum_apply]
    exact sum_mem fun j _ ↦ by rw [map_smul, Pi.smul_apply]; exact A.smul_mem (hgen i j) _
  let ψ : (Fin n → R) →ₗ[R] Fin k → A :=
    { toFun := fun m i ↦ ⟨ChartAlgebra.universalLinearMap R x m i, hmem m i⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp) }
  let g : ChartAlgebra R x →ₐ[R] A := (ChartAlgebra.homEquiv R x).symm ⟨ψ, fun i ↦ funext fun j ↦
    Subtype.ext <| by simp [ψ, Pi.single_apply, apply_ite Subtype.val,
      congrFun (ChartAlgebra.universalLinearMap_apply_self R x i) j]⟩
  have hid : A.val.comp g = AlgHom.id R (ChartAlgebra R x) := ChartAlgebra.hom_ext R x fun m j ↦ by
    simp [g, ChartAlgebra.homEquiv_symm_apply_universalLinearMap, ψ]
  intro z; obtain ⟨u, hu⟩ := (g z).2; exact ⟨u, hu.trans (AlgHom.congr_fun hid z)⟩
end PluckerAlgebra

section PluckerScheme
variable (R : Type u) [CommRing R]

private def pluckerChartToProj {n k : ℕ} (x : Fin k → Fin n → R) :
    Spec (.of (ChartAlgebra R x)) ⟶
      Proj (homogeneousSubmodule R (Set.powersetCard (Fin n) k → R)) :=
  Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule R _)
    (pluckerDehom R x).toRingHom (isUnit_pluckerDehom_ι_plucker R x))) ≫
    Proj.awayι (homogeneousSubmodule R _) (ι R _ (TauCeti.plucker x))
      (ι_mem_homogeneousSubmodule R _ _) one_pos

private theorem overlap_pluckerToProj_eq {n k : ℕ} (x y : Fin k → Fin n → R) :
    Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))) ≫
        pluckerChartToProj R x =
      (Spec.map (CommRingCat.ofHom (transitionAlgEquiv R x y : _ →+* OverlapAlgebra R x y)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x)))) ≫
        pluckerChartToProj R y := by
  let 𝒜 := homogeneousSubmodule R (Set.powersetCard (Fin n) k → R)
  let f₁ : ChartAlgebra R x →ₐ[R] OverlapAlgebra R x y := IsScalarTower.toAlgHom R _ _
  let f₂ : ChartAlgebra R y →ₐ[R] OverlapAlgebra R x y :=
    (transitionAlgEquiv R x y : OverlapAlgebra R y x →ₐ[R] _).comp (IsScalarTower.toAlgHom R _ _)
  let φₐ := f₁.comp (pluckerDehom R x); let ψₐ := f₂.comp (pluckerDehom R y)
  let d := f₁ (ChartAlgebra.transitionDet R x y)
  have hdet (S : Set.powersetCard (Fin n) k) :
      f₁ (TauCeti.plucker (universalChartMatrix R x) S) =
        d * f₂ (TauCeti.plucker (universalChartMatrix R y) S) := by
    let A := (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y)).mapMatrix
      (ChartAlgebra.transitionMatrix R x y)
    have hrow : (fun i j ↦ f₁.toRingHom (universalChartMatrix R x i j)) =
        (fun i ↦ ∑ l : Fin k, A i l • fun j ↦ f₂.toRingHom (universalChartMatrix R y l j)) := by
      ext i j
      simpa only [A, f₁, f₂, Matrix.mulVec, dotProduct, universalChartMatrix_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
        ChartAlgebra.transitionMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom'] using
        (congrFun (transitionMatrix_mulVec_transitionAlgEquiv (R := R) x y (Pi.single j 1)) i).symm
    have hp := TauCeti.plucker_sum_smul A (fun l j ↦ f₂.toRingHom (universalChartMatrix R y l j)) S
    rw [← hrow, TauCeti.plucker_map f₁.toRingHom, TauCeti.plucker_map f₂.toRingHom] at hp
    have hAdet : A.det = d := (RingHom.map_det _ _).symm.trans
      (congrArg f₁ (ChartAlgebra.transitionDet_def R x y).symm)
    rw [hAdet] at hp; exact hp
  have hι (c : Set.powersetCard (Fin n) k → R) : φₐ (ι R _ c) = d * ψₐ (ι R _ c) := by
    simp only [φₐ, ψₐ, AlgHom.comp_apply, pluckerDehom_ι, map_sum, map_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [hdet S, mul_smul_comm]
  have hu_det : IsUnit d := IsLocalization.Away.algebraMap_isUnit _
  have hxU : IsUnit (φₐ.toRingHom (ι R _ (TauCeti.plucker x))) := by
    change IsUnit (f₁ (pluckerDehom R x _)); rw [pluckerDehom_ι_plucker, map_one]; exact isUnit_one
  have hψU : IsUnit (ψₐ.toRingHom (ι R _ (TauCeti.plucker y))) := by
    change IsUnit (f₂ (pluckerDehom R y _)); rw [pluckerDehom_ι_plucker, map_one]; exact isUnit_one
  have hyU : IsUnit (φₐ.toRingHom (ι R _ (TauCeti.plucker y))) := by
    change IsUnit (φₐ _); rw [hι, show ψₐ (ι R _ (TauCeti.plucker y)) = 1 by
      rw [AlgHom.comp_apply, pluckerDehom_ι_plucker, map_one], mul_one]; exact hu_det
  have hlc (z : Fin k → Fin n → R) (g : ChartAlgebra R z →ₐ[R] OverlapAlgebra R x y)
      (hg : IsUnit ((g.comp (pluckerDehom R z)).toRingHom (ι R _ (TauCeti.plucker z)))) :
      g.toRingHom.comp (Away.lift 𝒜 (pluckerDehom R z).toRingHom
        (isUnit_pluckerDehom_ι_plucker R z)) =
        Away.lift 𝒜 (g.comp (pluckerDehom R z)).toRingHom hg := by
    refine RingHom.ext fun q ↦ ?_
    obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (ι_mem_homogeneousSubmodule R _ _) q
    have hu1 : (isUnit_pluckerDehom_ι_plucker R z).unit = 1 :=
      Units.ext (pluckerDehom_ι_plucker R z)
    have hu2 : hg.unit = 1 := Units.ext <| by
      change g (pluckerDehom R z _) = 1; rw [pluckerDehom_ι_plucker, map_one]
    simp only [RingHom.comp_apply, Away.lift_mk, hu1, hu2, one_pow, inv_one, Units.val_one,
      mul_one]; rfl
  have hlhs : Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))) ≫
      pluckerChartToProj R x = Spec.map (CommRingCat.ofHom (Away.lift 𝒜 φₐ.toRingHom hxU)) ≫
        Proj.awayι 𝒜 (ι R _ (TauCeti.plucker x)) (ι_mem_homogeneousSubmodule R _ _) one_pos := by
    rw [pluckerChartToProj, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom h) ≫ _) (hlc x f₁ hxU)
  have hrhs : (Spec.map (CommRingCat.ofHom (transitionAlgEquiv R x y : _ →+* _)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x)))) ≫
        pluckerChartToProj R y = Spec.map (CommRingCat.ofHom (Away.lift 𝒜 φₐ.toRingHom hyU)) ≫
        Proj.awayι 𝒜 (ι R _ (TauCeti.plucker y)) (ι_mem_homogeneousSubmodule R _ _) one_pos := by
    rw [pluckerChartToProj, Category.assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; congr 3
    exact (hlc y f₂ hψU).trans (Away.lift_eq_of_forall_mem ψₐ.toRingHom φₐ.toRingHom hu_det.unit
      (fun m a ha ↦ AlgHom.apply_eq_pow_mul_of_forall_ι_eq ψₐ φₐ
        (hu_det.unit : OverlapAlgebra R x y) (fun c ↦ by rw [hι c, hu_det.unit_spec]) ha)
      (ι_mem_homogeneousSubmodule R _ _) hyU hψU).symm
  rw [hlhs, hrhs]
  exact Proj.SpecMap_awayLift_awayι_eq φₐ.toRingHom (ι_mem_homogeneousSubmodule R _ _) one_pos
    (ι_mem_homogeneousSubmodule R _ _) one_pos hxU hyU

private def pluckerCover (n k : ℕ) : (scheme R (Fin n → R) k).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin k → Fin n → R) _ (chartι R) chartι_jointly_surjective

/-- Scheme-theoretic Plücker morphism $\mathrm{pl} : \mathrm{Gr}(k, R^n) \to
\mathrm{Proj}(\mathrm{Sym}_R(R^{\binom{\mathrm{Fin}\,n}{k}}))$. -/
def pluckerMorphism (n k : ℕ) :
    scheme R (Fin n → R) k ⟶ Proj (homogeneousSubmodule R (Set.powersetCard (Fin n) k → R)) :=
  (pluckerCover R n k).glueMorphisms (pluckerChartToProj R) fun (x y : Fin k → Fin n → R) ↦ by
    change pullback.fst (chartι R x) (chartι R y) ≫ pluckerChartToProj R x =
      pullback.snd (chartι R x) (chartι R y) ≫ pluckerChartToProj R y
    rw [← cancel_epi (isPullback_chartι (R := R) x y).isoPullback.hom,
      (isPullback_chartι (R := R) x y).isoPullback_hom_fst_assoc,
      (isPullback_chartι (R := R) x y).isoPullback_hom_snd_assoc]
    exact overlap_pluckerToProj_eq R x y

/-- On any chart `chartι R x`, `pluckerMorphism R n k` restricts to `pluckerDehom R x`. -/
@[reassoc] theorem chartι_pluckerMorphism {n k : ℕ} (x : Fin k → Fin n → R) :
    chartι R x ≫ pluckerMorphism R n k =
      Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule R _)
        (pluckerDehom R x).toRingHom (isUnit_pluckerDehom_ι_plucker R x))) ≫
        Proj.awayι (homogeneousSubmodule R _) (ι R _ (TauCeti.plucker x))
          (ι_mem_homogeneousSubmodule R _ _) one_pos :=
  (pluckerCover R n k).ι_glueMorphisms _ _ x

/-- On each standard chart, `pluckerMorphism R n k` factors through `pluckerChartAlgHom R S`. -/
@[reassoc (attr := simp)]
theorem chartι_pluckerBasisTuple_pluckerMorphism {n k : ℕ} (S : Set.powersetCard (Fin n) k) :
    chartι R (pluckerBasisTuple R S) ≫ pluckerMorphism R n k =
      Spec.map (CommRingCat.ofHom (pluckerChartAlgHom R S).toRingHom) ≫
        Proj.awayι (homogeneousSubmodule R _) (ι R _ (Pi.single S 1))
          (ι_mem_homogeneousSubmodule R _ _) one_pos := by
  have haux : ∀ (v : Set.powersetCard (Fin n) k → R)
      (_ : v = TauCeti.plucker (pluckerBasisTuple R S))
      (hu : IsUnit ((pluckerDehom R (pluckerBasisTuple R S)).toRingHom (ι R _ v))),
      chartι R (pluckerBasisTuple R S) ≫ pluckerMorphism R n k =
        Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule R _)
          (pluckerDehom R (pluckerBasisTuple R S)).toRingHom hu)) ≫
          Proj.awayι (homogeneousSubmodule R _) (ι R _ v)
            (ι_mem_homogeneousSubmodule R _ _) one_pos := by
    rintro _ rfl _; exact chartι_pluckerMorphism R (pluckerBasisTuple R S)
  exact haux (Pi.single S 1) (plucker_pluckerBasisTuple R S).symm _

/-- `pluckerMorphism R n k` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)] theorem pluckerMorphism_projToSpec (n k : ℕ) :
    pluckerMorphism R n k ≫ projToSpec R (Set.powersetCard (Fin n) k → R) =
      toSpec R (Fin n → R) k := by
  refine scheme_hom_ext fun x ↦ ?_
  rw [chartι_pluckerMorphism_assoc, awayι_projToSpec, ← Spec.map_comp, chartι_toSpec,
    ← CommRingCat.ofHom_comp]
  congr 1; ext r; dsimp only [CommRingCat.hom_ofHom, RingHom.comp_apply]
  change Away.lift _ _ _ (algebraMap _ _ (algebraMap R _ r)) = _
  rw [Away.lift_algebraMap]; exact (pluckerDehom R x).commutes r

/-- The preimage of $D_+(\iota(e_S))$ under `pluckerMorphism R n k` is the standard chart. -/
@[simp] theorem pluckerMorphism_preimage_basicOpen {n k : ℕ} (S : Set.powersetCard (Fin n) k) :
    pluckerMorphism R n k ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R _) (ι R _ (Pi.single S 1)) =
      (chartι R (pluckerBasisTuple R S)).opensRange := by
  let 𝒜 := homogeneousSubmodule R (Set.powersetCard (Fin n) k → R)
  let Sx := pluckerBasisTuple R S
  ext z; constructor
  · intro hz; obtain ⟨y, q, rfl⟩ := chartι_jointly_surjective z
    have hq : q ∈ (chartι R y ≫ pluckerMorphism R n k) ⁻¹ᵁ
        Proj.basicOpen 𝒜 (ι R _ (Pi.single S 1)) := hz
    rw [chartι_pluckerMorphism, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen 𝒜 (ι_mem_homogeneousSubmodule R _ _) one_pos
        (ι_mem_homogeneousSubmodule R _ _) one_pos, SpecMap_preimage_basicOpen] at hq
    have hval : Away.lift 𝒜 (pluckerDehom R y).toRingHom (isUnit_pluckerDehom_ι_plucker R y)
        (Away.isLocalizationElem (ι_mem_homogeneousSubmodule R _ (TauCeti.plucker y))
          (ι_mem_homogeneousSubmodule R _ (Pi.single S 1))) =
        ChartAlgebra.transitionDet R y Sx := by
      have hu : (isUnit_pluckerDehom_ι_plucker R y).unit = 1 :=
        Units.ext (pluckerDehom_ι_plucker R y)
      change Away.lift _ _ _ (Away.mk 𝒜 _ 1 _ _) = _
      rw [Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one, pow_one]
      change pluckerDehom R y (ι R _ (Pi.single S 1)) = _
      rw [pluckerDehom_ι_single, plucker_universalChartMatrix_eq_transitionDet]
    have hq' : (q : PrimeSpectrum (ChartAlgebra R y)) ∈
        (PrimeSpectrum.basicOpen (ChartAlgebra.transitionDet R y Sx) :
          Set (PrimeSpectrum (ChartAlgebra R y))) := by rw [← hval]; exact hq
    rw [← PrimeSpectrum.localization_away_comap_range (OverlapAlgebra R y Sx)] at hq'
    obtain ⟨p, hp⟩ := hq'
    let p' : Spec (.of (OverlapAlgebra R y Sx)) := p
    have htr := congrFun (congrArg (fun f : Spec (.of (OverlapAlgebra R y Sx)) ⟶
        scheme R (Fin n → R) k ↦ (f : _ → _)) (transition_chartι y Sx)) p'
    dsimp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] at htr
    rw [show Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y Sx)))
      p' = q from hp] at htr
    exact ⟨_, htr⟩
  · rintro ⟨q, rfl⟩
    change (chartι R Sx ≫ pluckerMorphism R n k) q ∈ Proj.basicOpen 𝒜 (ι R _ (Pi.single S 1))
    rw [chartι_pluckerBasisTuple_pluckerMorphism]
    exact (Proj.opensRange_awayι 𝒜 (ι R _ (Pi.single S 1))
      (ι_mem_homogeneousSubmodule R _ _) one_pos) ▸ ⟨_, rfl⟩

private theorem iSup_basicOpen_plucker_eq_top (n k : ℕ) :
    ⨆ S : Set.powersetCard (Fin n) k,
      Proj.basicOpen (homogeneousSubmodule R (Set.powersetCard (Fin n) k → R))
        (ι R _ (Pi.single S 1)) = ⊤ := by
  classical
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hgen := isGeneratingLinearMap_symUniversalLinearMap R (Set.powersetCard (Fin n) k → R)
  rw [InvertibleSheaf.isGeneratingLinearMap_iff] at hgen
  simp_rw [nonvanishingLocus_symUniversalLinearMap] at hgen
  obtain ⟨c, hc⟩ := Opens.mem_iSup.mp (hgen.symm ▸ Opens.mem_top x)
  change ι R _ c ∉ x.asHomogeneousIdeal at hc; rw [← Finset.univ_sum_single c, map_sum] at hc
  obtain ⟨S, _, hS⟩ : ∃ S ∈ Finset.univ, ι R _ (Pi.single S (c S)) ∉ x.asHomogeneousIdeal := by
    by_contra h; push Not at h; exact hc (Ideal.sum_mem _ h)
  refine Opens.mem_iSup.mpr ⟨S, fun hmem ↦ hS ?_⟩
  rw [show Pi.single S (c S) = c S • Pi.single S (1 : R) by
    ext T; by_cases hTS : T = S <;> simp [hTS], map_smul, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ hmem

/-- Scheme-theoretic Plücker Closed Immersion Theorem: `pluckerMorphism R n k` is a closed
immersion for every commutative ring $R$ and all $n, k \in \mathbb{N}$. -/
instance isClosedImmersion_pluckerMorphism (n k : ℕ) :
    IsClosedImmersion (pluckerMorphism R n k) := by
  let 𝒜 := homogeneousSubmodule R (Set.powersetCard (Fin n) k → R)
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion)
    (fun S : Set.powersetCard (Fin n) k ↦ Proj.basicOpen 𝒜 (ι R _ (Pi.single S 1)))
    (iSup_basicOpen_plucker_eq_top R n k)]
  intro S
  let V := Proj.basicOpen 𝒜 (ι R _ (Pi.single S 1))
  let eV := IsOpenImmersion.isoOfRangeEq (Proj.awayι 𝒜 (ι R _ (Pi.single S 1))
    (ι_mem_homogeneousSubmodule R _ _) one_pos) V.ι (by
      rw [Scheme.Opens.range_ι]; exact congrArg SetLike.coe (Proj.opensRange_awayι 𝒜 _ _ one_pos))
  let eU := IsOpenImmersion.isoOfRangeEq (chartι R (pluckerBasisTuple R S))
    (pluckerMorphism R n k ⁻¹ᵁ V).ι (by
      rw [Scheme.Opens.range_ι, pluckerMorphism_preimage_basicOpen R S]; rfl)
  let φ := CommRingCat.ofHom (pluckerChartAlgHom R S).toRingHom
  have hcomm : pluckerMorphism R n k ∣_ V = eU.inv ≫ Spec.map φ ≫ eV.hom := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc,
      IsOpenImmersion.isoOfRangeEq_hom_fac, morphismRestrict_ι, ← cancel_epi eU.hom,
      ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, eU.hom_inv_id_assoc]
    exact chartι_pluckerBasisTuple_pluckerMorphism R S
  have : IsClosedImmersion (Spec.map φ) :=
    IsClosedImmersion.spec_of_surjective φ (surjective_pluckerChartAlgHom R S)
  rw [hcomm]; infer_instance
end PluckerScheme
end PaperLib.Module.Grassmannian

/-! ### Part 5: Concrete Non-Degenerate Intended-Domain Witnesses -/

namespace PaperLib.AlgebraicGeometry.LinearSystem
section ProjectiveLineWitnesses

private abbrev p1Sym : ℕ → Submodule ℚ (SymmetricAlgebra ℚ (Fin 2 → ℚ)) :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)

private def p1DegTwoEquiv : p1Sym 2 ≃ₗ[ℚ] Γ((projectiveLine.twistingSheaf ℚ 2).obj, ⊤) :=
  (TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop 2
    (Pi.basisFun ℚ (Fin 2))).trans
    { toFun := (eqToIso (projectiveLine.twistingSheaf_obj ℚ 2).symm).hom.app ⊤
      invFun := (eqToIso (projectiveLine.twistingSheaf_obj ℚ 2).symm).inv.app ⊤
      map_add' := map_add _
      map_smul' := fun r s ↦ by
        rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections,
          Scheme.Modules.Hom.app_smul]; rfl
      left_inv := fun s ↦ by
        have h := congrArg (fun φ : Proj.twistingSheaf p1Sym 2 ⟶ _ ↦ φ.app ⊤ s)
          (eqToIso (projectiveLine.twistingSheaf_obj ℚ 2).symm).hom_inv_id
        rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h; exact h
      right_inv := fun s ↦ by
        have h := congrArg (fun φ : (projectiveLine.twistingSheaf ℚ 2).obj ⟶ _ ↦ φ.app ⊤ s)
          (eqToIso (projectiveLine.twistingSheaf_obj ℚ 2).symm).inv_hom_id
        rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h; exact h }

private def p1QuadMonomial (i : Fin 3) : p1Sym 2 :=
  ⟨projectiveLine.coord ℚ 0 ^ (2 - i.1) * projectiveLine.coord ℚ 1 ^ i.1,
    projectiveLine.coord_pow_mul_coord_pow_mem ℚ (by omega)⟩

private def p1QuadEquiv : (Fin 3 → ℚ) ≃ₗ[ℚ] p1Sym 2 := by
  have h1 : projectiveLine.dehomogenize ℚ 0 (projectiveLine.coord ℚ 1) = Polynomial.X :=
    projectiveLine.dehomogenize_coord_rev ℚ 0
  have hdm (i : Fin 3) : projectiveLine.dehomogenize ℚ 0 (p1QuadMonomial i).1 =
      Polynomial.X ^ (i : ℕ) := by
    simp [p1QuadMonomial, projectiveLine.dehomogenize_coord_self, h1]
  exact
    { toFun := fun c ↦ ∑ i : Fin 3, c i • p1QuadMonomial i
      invFun := fun p i ↦ (projectiveLine.dehomogenize ℚ 0 p.1).coeff (i : ℕ)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul]
      left_inv := fun c ↦ funext fun i ↦ by
        simp only [Fin.sum_univ_three, Submodule.coe_add, SetLike.val_smul, map_add, map_smul, hdm]
        fin_cases i <;> simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      right_inv := fun p ↦ Subtype.ext <| by
        dsimp only; rw [Submodule.coe_sum, ← sub_eq_zero]
        refine (projectiveLine.dehomogenize_eq_zero_iff ℚ 0 (j := 2) (Submodule.sub_mem _
          (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (p1QuadMonomial i).2) p.2)).mp ?_
        have hdeg := projectiveLine.natDegree_dehomogenize_le ℚ 0 p.2
        simp only [Fin.sum_univ_three, map_sub, map_add, map_smul, hdm, sub_eq_zero]; ext d
        by_cases hd : d ≤ 2
        · interval_cases d <;>
            simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega : 2 < d))]
          simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
            Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Polynomial.coeff_one,
            Polynomial.coeff_X, Polynomial.coeff_X_pow]
          have h0 : d ≠ 0 := by omega
          have h1' : 1 ≠ d := by omega
          have h2 : d ≠ 2 := by omega
          simp [h0, h1', h2] }

/-- Canonical $\mathbb{Q}$-linear isomorphism $\mathbb{Q}^3 \xrightarrow{\sim}
\Gamma(\mathbb{P}^1_{\mathbb{Q}}, \mathcal{O}(2))$ sending $e_k$ to $X_0^{2-k} X_1^k$. -/
def projectiveLineTwistingTwoEquiv :
    (Fin 3 → ℚ) ≃ₗ[ℚ] Γ((projectiveLine.twistingSheaf ℚ 2).obj, ⊤) :=
  p1QuadEquiv.trans p1DegTwoEquiv

/-- The $k$-th monomial global section $X_0^{2-k} X_1^k \in
\Gamma(\mathbb{P}^1_{\mathbb{Q}}, \mathcal{O}(2))$. -/
def projectiveLineTwistingTwoMonomial (k : Fin 3) :
    Γ((projectiveLine.twistingSheaf ℚ 2).obj, ⊤) :=
  projectiveLineTwistingTwoEquiv (Pi.single k 1)

/-- Definitional unfolding of `projectiveLineTwistingTwoMonomial`. -/
theorem projectiveLineTwistingTwoMonomial_def (k : Fin 3) :
    projectiveLineTwistingTwoMonomial k = projectiveLineTwistingTwoEquiv (Pi.single k 1) := by rfl

/-- Expansion of `projectiveLineTwistingTwoEquiv` in the monomial basis. -/
theorem projectiveLineTwistingTwoEquiv_apply (c : Fin 3 → ℚ) :
    projectiveLineTwistingTwoEquiv c =
      ∑ k : Fin 3, c k • projectiveLineTwistingTwoMonomial k := by
  calc projectiveLineTwistingTwoEquiv c
    _ = projectiveLineTwistingTwoEquiv (∑ k : Fin 3, c k • Pi.single k 1) := by
          congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
    _ = ∑ k : Fin 3, c k • projectiveLineTwistingTwoMonomial k := by
          simp only [map_sum, map_smul, projectiveLineTwistingTwoMonomial_def]

/-- `projectiveLineTwistingTwoEquiv.symm` sends `projectiveLineTwistingTwoMonomial k` to
`Pi.single k 1`. -/
@[simp] theorem projectiveLineTwistingTwoEquiv_symm_apply (k : Fin 3) :
    projectiveLineTwistingTwoEquiv.symm (projectiveLineTwistingTwoMonomial k) =
      Pi.single k 1 := by
  rw [projectiveLineTwistingTwoMonomial_def, LinearEquiv.symm_apply_apply]

/-- The canonical monomial basis $(X_0^2, X_0 X_1, X_1^2)$ of
$\Gamma(\mathbb{P}^1_{\mathbb{Q}}, \mathcal{O}(2))$. -/
def projectiveLineTwistingTwoBasis :
    Module.Basis (Fin 3) ℚ Γ((projectiveLine.twistingSheaf ℚ 2).obj, ⊤) :=
  (Pi.basisFun ℚ (Fin 3)).map projectiveLineTwistingTwoEquiv

/-- Evaluation of `projectiveLineTwistingTwoBasis` at index $k \in \mathrm{Fin}\,3$. -/
@[simp] theorem projectiveLineTwistingTwoBasis_apply (k : Fin 3) :
    projectiveLineTwistingTwoBasis k = projectiveLineTwistingTwoMonomial k := by
  rw [projectiveLineTwistingTwoBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    projectiveLineTwistingTwoMonomial_def]

/-- The base-point-free pencil $\mathrm{span}_{\mathbb{Q}}\{X_0^2, X_1^2\} \subseteq
\Gamma(\mathbb{P}^1_{\mathbb{Q}}, \mathcal{O}(2))$. -/
def projectiveLineTwistingTwoPencil :
    Submodule ℚ Γ((projectiveLine.twistingSheaf ℚ 2).obj, ⊤) :=
  Submodule.span ℚ (Set.range (projectiveLineTwistingTwoMonomial ∘ ![0, 2]))

/-- Definitional unfolding of `projectiveLineTwistingTwoPencil`. -/
theorem projectiveLineTwistingTwoPencil_def : projectiveLineTwistingTwoPencil =
    Submodule.span ℚ (Set.range (projectiveLineTwistingTwoMonomial ∘ ![0, 2])) := by rfl

/-- The base-point subsystem $\mathrm{span}_{\mathbb{Q}}\{X_0^2, X_0 X_1\} \subseteq
\Gamma(\mathbb{P}^1_{\mathbb{Q}}, \mathcal{O}(2))$. -/
def projectiveLineTwistingTwoBasepointSubspace :
    Submodule ℚ Γ((projectiveLine.twistingSheaf ℚ 2).obj, ⊤) :=
  Submodule.span ℚ (Set.range (projectiveLineTwistingTwoMonomial ∘ ![0, 1]))

/-- Definitional unfolding of `projectiveLineTwistingTwoBasepointSubspace`. -/
theorem projectiveLineTwistingTwoBasepointSubspace_def :
    projectiveLineTwistingTwoBasepointSubspace =
      Submodule.span ℚ (Set.range (projectiveLineTwistingTwoMonomial ∘ ![0, 1])) := by rfl

private theorem p1Pair_linearIndependent {i j : Fin 3} (h : i ≠ j) :
    LinearIndependent ℚ (projectiveLineTwistingTwoMonomial ∘ ![i, j]) := by
  simpa only [Function.comp_def, projectiveLineTwistingTwoBasis_apply] using
    projectiveLineTwistingTwoBasis.linearIndependent.comp (![i, j] : Fin 2 → Fin 3)
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all

/-- The monomial basis $(X_0^2, X_0 X_1)$ of `projectiveLineTwistingTwoBasepointSubspace`. -/
def projectiveLineTwistingTwoBasepointBasis :
    Module.Basis (Fin 2) ℚ projectiveLineTwistingTwoBasepointSubspace :=
  Module.Basis.span (p1Pair_linearIndependent (by decide : (0 : Fin 3) ≠ 1))

/-- Evaluation of `projectiveLineTwistingTwoBasepointBasis` in
$\Gamma(\mathbb{P}^1_{\mathbb{Q}}, \mathcal{O}(2))$. -/
@[simp] theorem projectiveLineTwistingTwoBasepointBasis_apply (i : Fin 2) :
    (projectiveLineTwistingTwoBasepointBasis i :
        Γ((projectiveLine.twistingSheaf ℚ 2).obj, ⊤)) =
      projectiveLineTwistingTwoMonomial (![0, 1] i) := by
  exact congrArg Subtype.val
    (Module.Basis.span_apply (p1Pair_linearIndependent (by decide : (0 : Fin 3) ≠ 1)) i)

private theorem projectiveLineTwistingTwoMonomial_eq (k : Fin 3) :
    projectiveLineTwistingTwoMonomial k = p1DegTwoEquiv (p1QuadMonomial k) := by
  rw [projectiveLineTwistingTwoMonomial_def, projectiveLineTwistingTwoEquiv,
    LinearEquiv.trans_apply]
  congr 1; fin_cases k <;> simp [p1QuadEquiv, Fin.sum_univ_three]

private theorem nonvanishingLocus_p1QuadSection (r : p1Sym 2) :
    (projectiveLine.twistingSheaf ℚ 2).obj.nonvanishingLocus (p1DegTwoEquiv r) =
      Proj.basicOpen p1Sym (r : SymmetricAlgebra ℚ (Fin 2 → ℚ)) := by
  have hiso := Scheme.Modules.nonvanishingLocus_hom_app
    (eqToIso (projectiveLine.twistingSheaf_obj ℚ 2).symm)
    (TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop 2
      (Pi.basisFun ℚ (Fin 2)) r)
  change (projectiveLine.twistingSheaf ℚ 2).obj.nonvanishingLocus _ = _ at hiso
  refine hiso.trans ?_
  rw [TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop_apply]
  exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (projectiveLine.coord ℚ)
    (projectiveLine.coord_mem ℚ) (projectiveLine.iSup_basicOpen_coord_eq_top ℚ) 2 r

private theorem isBasePointFree_of_mem_p1Quad {V : Submodule ℚ
    Γ((projectiveLine.twistingSheaf ℚ 2).obj, ⊤)}
    (h0 : projectiveLineTwistingTwoMonomial 0 ∈ V)
    (h2 : projectiveLineTwistingTwoMonomial 2 ∈ V) :
    IsBasePointFree (projectiveLine.twistingSheaf ℚ 2) V := by
  have hle (i : Fin 2) (k : Fin 3) (hk : (p1QuadMonomial k).1 = projectiveLine.coord ℚ i ^ 2)
      (hm : projectiveLineTwistingTwoMonomial k ∈ V) :
      Proj.basicOpen p1Sym (projectiveLine.coord ℚ i) ≤
        nonBaseOpen (projectiveLine.twistingSheaf ℚ 2) V := by
    refine le_trans ?_ (le_iSup (fun s : V ↦
      (projectiveLine.twistingSheaf ℚ 2).obj.nonvanishingLocus s.1) ⟨_, hm⟩)
    dsimp only; rw [projectiveLineTwistingTwoMonomial_eq, nonvanishingLocus_p1QuadSection, hk]
    exact (Proj.basicOpen_pow (𝒜 := p1Sym) (f := projectiveLine.coord ℚ i) 2 two_pos).ge
  rw [isBasePointFree_iff_nonBaseOpen_eq_top, eq_top_iff]
  exact (projectiveLine.basicOpen_coord_sup_eq_top ℚ).symm.le.trans
    (sup_le (hle 0 0 (by simp [p1QuadMonomial]) h0) (hle 1 2 (by simp [p1QuadMonomial]) h2))

/-- Complete linear system witness on $\mathbb{P}^1_{\mathbb{Q}}$: $\Gamma(\mathbb{P}^1,
\mathcal{O}(2))$ is base-point-free of projective dimension $2$. -/
private theorem projectiveLine_twistingTwo_top_witness :
    IsBasePointFree (projectiveLine.twistingSheaf ℚ 2)
        (⊤ : Submodule ℚ Γ((projectiveLine.twistingSheaf ℚ 2).obj, ⊤)) ∧
      projectiveDim ℚ (⊤ : Submodule ℚ Γ((projectiveLine.twistingSheaf ℚ 2).obj, ⊤)) = 2 :=
  ⟨isBasePointFree_of_mem_p1Quad Submodule.mem_top Submodule.mem_top, by
    rw [projectiveDim_def, finrank_top,
      Module.finrank_eq_card_basis projectiveLineTwistingTwoBasis, Fintype.card_fin]⟩

/-- Proper base-point-free pencil witness on $\mathbb{P}^1_{\mathbb{Q}}$:
$V = \mathrm{span}\{X_0^2, X_1^2\} \subsetneq H^0(\mathbb{P}^1_{\mathbb{Q}}, \mathcal{O}(2))$. -/
private theorem projectiveLine_twistingTwo_pencil_witness :
    projectiveLineTwistingTwoPencil ≠ ⊤ ∧
      IsBasePointFree (projectiveLine.twistingSheaf ℚ 2) projectiveLineTwistingTwoPencil ∧
      projectiveDim ℚ projectiveLineTwistingTwoPencil = 1 := by
  refine ⟨fun htop ↦ ?_,
    isBasePointFree_of_mem_p1Quad
      (projectiveLineTwistingTwoPencil_def ▸ Submodule.subset_span ⟨0, rfl⟩)
      (projectiveLineTwistingTwoPencil_def ▸ Submodule.subset_span ⟨1, rfl⟩),
    projectiveDim_eq_of_basis ℚ projectiveLineTwistingTwoPencil
      (Module.Basis.span (p1Pair_linearIndependent (by decide)))⟩
  have hrep (x : _) (hx : x ∈ projectiveLineTwistingTwoPencil) :
      projectiveLineTwistingTwoBasis.repr x 1 = 0 := by
    rw [projectiveLineTwistingTwoPencil_def] at hx
    refine Submodule.span_induction
      (fun _ ⟨k, hk⟩ ↦ by
        subst hk; fin_cases k <;> simp [← projectiveLineTwistingTwoBasis_apply])
      (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, Finsupp.add_apply, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [map_smul, Finsupp.smul_apply, hx, smul_zero]) hx
  have h0 := hrep (projectiveLineTwistingTwoBasis 1) (htop.symm ▸ Submodule.mem_top)
  rw [Module.Basis.repr_self, Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

/-- Non-base-point-free subsystem witness on $\mathbb{P}^1_{\mathbb{Q}}$:
$W = \mathrm{span}\{X_0^2, X_0 X_1\}$ has base point $\infty$ yet induces a rational map. -/
private theorem projectiveLine_twistingTwo_basepoint_witness :
    projectiveLine.infinity ℚ ∈ baseLocus (projectiveLine.twistingSheaf ℚ 2)
        projectiveLineTwistingTwoBasepointSubspace ∧
      (baseLocus (projectiveLine.twistingSheaf ℚ 2)
        projectiveLineTwistingTwoBasepointSubspace).Nonempty ∧
      ¬ IsBasePointFree (projectiveLine.twistingSheaf ℚ 2)
        projectiveLineTwistingTwoBasepointSubspace ∧
      nonBaseOpen (projectiveLine.twistingSheaf ℚ 2)
          projectiveLineTwistingTwoBasepointSubspace ≤
        (toProjectiveSpaceRationalMap ℚ (projectiveLine.twistingSheaf ℚ 2)
          projectiveLineTwistingTwoBasepointSubspace
          projectiveLineTwistingTwoBasepointBasis).domain := by
  have hdiv (s : _) (hs : s ∈ projectiveLineTwistingTwoBasepointSubspace) :
      ∃ q, (p1DegTwoEquiv.symm s : SymmetricAlgebra ℚ (Fin 2 → ℚ)) =
        projectiveLine.coord ℚ 0 * q := by
    rw [projectiveLineTwistingTwoBasepointSubspace_def] at hs
    exact Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ by
        subst hk; fin_cases k
        · exact ⟨projectiveLine.coord ℚ 0,
            by simp [projectiveLineTwistingTwoMonomial_eq, p1QuadMonomial, sq]⟩
        · exact ⟨projectiveLine.coord ℚ 1,
            by simp [projectiveLineTwistingTwoMonomial_eq, p1QuadMonomial]⟩)
      ⟨0, by simp⟩
      (fun _ _ _ _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, by simp [h₁, h₂, mul_add]⟩)
      (fun a _ _ ⟨q, hq⟩ ↦ ⟨a • q, by
        rw [map_smul, SetLike.val_smul, hq, Algebra.smul_def, Algebra.smul_def, mul_left_comm]⟩) hs
  have hinf : projectiveLine.infinity ℚ ∈ baseLocus (projectiveLine.twistingSheaf ℚ 2)
      projectiveLineTwistingTwoBasepointSubspace := by
    rw [mem_baseLocus_iff]; intro s hs hmem; obtain ⟨q, hq⟩ := hdiv s hs
    rw [← p1DegTwoEquiv.apply_symm_apply s, nonvanishingLocus_p1QuadSection, hq,
      Proj.basicOpen_mul, ← projectiveLine.opensRange_polynomialChartι ℚ 0] at hmem
    exact projectiveLine.infinity_notMem_range_polynomialChartι ℚ hmem.1
  refine ⟨hinf, ⟨projectiveLine.infinity ℚ, hinf⟩, fun hbpf ↦ ?_,
    nonBaseOpen_le_domain_toProjectiveSpaceRationalMap ℚ _
      projectiveLineTwistingTwoBasepointSubspace projectiveLineTwistingTwoBasepointBasis⟩
  rw [isBasePointFree_def] at hbpf; rw [hbpf] at hinf; exact hinf
end ProjectiveLineWitnesses
end PaperLib.AlgebraicGeometry.LinearSystem

namespace PaperLib.Module.Grassmannian

open _root_.Module.Grassmannian
section GrassmannianTwoFourWitness
/-- The $2$-element subset $\{a, b\} \in \binom{\mathrm{Fin}\,4}{2}$ for $a < b$. -/
def pluckerPairIdx (a b : Fin 4) (h : a < b) : Set.powersetCard (Fin 4) 2 :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono ![a, b] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all)

/-- Evaluation of a $2 \times 4$ Plücker minor at `pluckerPairIdx a b h`. -/
@[simp] theorem plucker_pluckerPairIdx {R : Type*} [CommRing R] (x : Fin 2 → Fin 4 → R)
    (a b : Fin 4) (h : a < b) :
    TauCeti.plucker x (pluckerPairIdx a b h) = x 0 a * x 1 b - x 0 b * x 1 a := by
  rw [TauCeti.plucker_apply, pluckerPairIdx, Equiv.symm_apply_apply, Matrix.det_fin_two]; rfl

/-- Plücker quadric identity for $\mathrm{Gr}(2, R^4)$:
$p_{01} p_{23} - p_{02} p_{13} + p_{03} p_{12} = 0$. -/
theorem plucker_quadric_two_four {R : Type*} [CommRing R] (x : Fin 2 → Fin 4 → R) :
    TauCeti.plucker x (pluckerPairIdx 0 1 (by decide)) *
        TauCeti.plucker x (pluckerPairIdx 2 3 (by decide)) -
      TauCeti.plucker x (pluckerPairIdx 0 2 (by decide)) *
        TauCeti.plucker x (pluckerPairIdx 1 3 (by decide)) +
      TauCeti.plucker x (pluckerPairIdx 0 3 (by decide)) *
        TauCeti.plucker x (pluckerPairIdx 1 2 (by decide)) = 0 := by
  simp only [plucker_pluckerPairIdx]; ring

/-- Non-degenerate $\mathrm{Gr}(2, \mathbb{Q}^4)$ witness: nonempty, Plücker closed immersion,
and the explicit $2$-plane satisfying $p_{01} = 1$, $p_{23} = -1$, and the Plücker quadric. -/
private theorem grassmannian_two_four_plucker_witness :
    Nonempty (scheme ℚ (Fin 4 → ℚ) 2) ∧ IsClosedImmersion (pluckerMorphism ℚ 4 2) ∧
      let x : Fin 2 → Fin 4 → ℚ := ![![1, 0, 1, 2], ![0, 1, 3, 5]]
      TauCeti.plucker x (pluckerPairIdx 0 1 (by decide)) = 1 ∧
      TauCeti.plucker x (pluckerPairIdx 2 3 (by decide)) = -1 ∧
      TauCeti.plucker x (pluckerPairIdx 0 1 (by decide)) *
          TauCeti.plucker x (pluckerPairIdx 2 3 (by decide)) -
        TauCeti.plucker x (pluckerPairIdx 0 2 (by decide)) *
          TauCeti.plucker x (pluckerPairIdx 1 3 (by decide)) +
        TauCeti.plucker x (pluckerPairIdx 0 3 (by decide)) *
          TauCeti.plucker x (pluckerPairIdx 1 2 (by decide)) = 0 := by
  have _ : IsIntegral (scheme ℚ (Fin 4 → ℚ) 2) :=
    isIntegral_scheme_of_basis (Pi.basisFun ℚ (Fin 4)) (by decide : 2 ≤ 4)
  refine ⟨inferInstance, inferInstance, ?_, ?_, plucker_quadric_two_four _⟩ <;>
    (rw [plucker_pluckerPairIdx]; norm_num)
end GrassmannianTwoFourWitness
end PaperLib.Module.Grassmannian

end
