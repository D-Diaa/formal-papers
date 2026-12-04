module

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Saturation
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic

import TauCeti.AlgebraicGeometry.Modules.AffineRestriction

/-!
# Symmetric Powers of Invertible Sheaves and Graded Section Rings

Let $X$ be a scheme and let $\mathcal{L}$ be an invertible $\mathcal{O}_X$-module. Because
$\mathcal{L}$ has constant rank one at every point of $X$, every symmetric power
$\mathrm{Sym}^n_{\mathcal{O}_X}(\mathcal{L})$ is again an invertible $\mathcal{O}_X$-module, and
the symmetric powers assemble into the nonnegatively graded quasi-coherent symmetric algebra
$\mathcal{R}(\mathcal{L}) = \bigoplus_{n \ge 0} \mathrm{Sym}^n_{\mathcal{O}_X}(\mathcal{L})$
together with its graded section rings
$R(U, \mathcal{L}) = \bigoplus_{n \ge 0} \Gamma(U, \mathrm{Sym}^n_{\mathcal{O}_X}(\mathcal{L}))$.

This module establishes:

* the monomial-degree grading lemmas and canonical decomposition algebra homomorphism
  `Polynomial.homogeneousDecomposeAlgHom` on univariate polynomial rings $R[X]$;
* the local-epimorphism criterion `AlgebraicGeometry.Scheme.Modules.isIso_of_epi_of_isInvertible`:
  every epimorphism between invertible $\mathcal{O}_X$-modules is an isomorphism;
* invertibility of every symmetric power (`SheafOfModules.isInvertible_symmetricPower_obj`), the
  core invertible-sheaf constructions `InvertibleSheaf.toQuasicoherent`,
  `InvertibleSheaf.symmetricPower`, `InvertibleSheaf.gradedSymmetricAlgebra`,
  `InvertibleSheaf.gradedSectionRing`, `InvertibleSheaf.gradedSectionRingGrading`,
  `InvertibleSheaf.gradedSectionRingComponentEquiv`, `InvertibleSheaf.globalSectionRing`,
  `InvertibleSheaf.globalSectionRingGrading`, `InvertibleSheaf.degreeOneComponentIso`,
  `InvertibleSheaf.toDegreeOneSection`, and `InvertibleSheaf.toGlobalDegreeOneSection`, together
  with their `_def`/`_apply` and restriction APIs.

## Main declarations

* `Polynomial.monomial_mem_homogeneousSubmodule`, `Polynomial.C_mem_homogeneousSubmodule`,
  `Polynomial.mem_homogeneousSubmodule_iff_eq_monomial`, `Polynomial.homogeneousDecomposeAlgHom`:
  standard monomial grading on univariate polynomial rings `R[X]`.
* `AlgebraicGeometry.Scheme.Modules.isIso_of_epi_of_isInvertible`: every epimorphism between
  invertible `𝒪_X`-modules is an isomorphism.
* `TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_symmetricPower_obj`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.toQuasicoherent`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.symmetricPower`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.gradedSymmetricAlgebra`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.gradedSectionRing`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.gradedSectionRingGrading`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.gradedSectionRingComponentEquiv`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.gradedSectionRingComponentEquiv_apply`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.globalSectionRing`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.globalSectionRingGrading`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.degreeOneComponentIso`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.toDegreeOneSection`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.toGlobalDegreeOneSection`: symmetric-power invertible
  sheaves, graded section rings, and degree-one embeddings.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory TopologicalSpace DirectSum
open scoped TensorProduct

universe u

/-! ### Homogeneous monomial grading on univariate polynomial rings -/

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- Every monomial `monomial n r` is homogeneous of degree `n` in `R[X]`. -/
theorem monomial_mem_homogeneousSubmodule (n : ℕ) (r : R) :
    monomial n r ∈ homogeneousSubmodule R n :=
  mem_homogeneousSubmodule_iff.mpr ⟨r, rfl⟩

/-- Every constant polynomial `C r` is homogeneous of degree `0` in `R[X]`. -/
theorem C_mem_homogeneousSubmodule (r : R) :
    C r ∈ homogeneousSubmodule R 0 :=
  mem_homogeneousSubmodule_iff.mpr ⟨r, monomial_zero_left (a := r)⟩

/-- A polynomial `p ∈ R[X]` lies in `homogeneousSubmodule R n` if and only if `p = monomial n
(p.coeff n)`. -/
theorem mem_homogeneousSubmodule_iff_eq_monomial {n : ℕ} {p : R[X]} :
    p ∈ homogeneousSubmodule R n ↔ monomial n (p.coeff n) = p := by
  rw [mem_homogeneousSubmodule_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hp ↦ ⟨p.coeff n, hp⟩⟩
  rw [← hr, coeff_monomial_same]

end Semiring

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- Canonical `R`-algebra decomposition homomorphism
`R[X] →ₐ[R] ⨁ n : ℕ, homogeneousSubmodule R n` sending `X` to its degree-`1` generator. -/
@[expose]
noncomputable def homogeneousDecomposeAlgHom :
    R[X] →ₐ[R] ⨁ n : ℕ, homogeneousSubmodule R n :=
  aeval (DirectSum.of (fun n ↦ homogeneousSubmodule R n) 1 ⟨X, X_mem_homogeneousSubmodule R⟩)

/-- Definitional expansion of `Polynomial.homogeneousDecomposeAlgHom`. -/
theorem homogeneousDecomposeAlgHom_def :
    homogeneousDecomposeAlgHom R =
      aeval (DirectSum.of (fun n ↦ homogeneousSubmodule R n) 1
        ⟨X, X_mem_homogeneousSubmodule R⟩) := rfl

/-- `Polynomial.homogeneousDecomposeAlgHom R` sends the indeterminate `X` to its degree-`1`
summand in `⨁ n : ℕ, homogeneousSubmodule R n`. -/
@[simp, grind =]
theorem homogeneousDecomposeAlgHom_X :
    homogeneousDecomposeAlgHom R X =
      DirectSum.of (fun n ↦ homogeneousSubmodule R n) 1 ⟨X, X_mem_homogeneousSubmodule R⟩ :=
  aeval_X _

end CommSemiring

end Polynomial

/-! ### Epimorphisms between invertible sheaves are isomorphisms -/

namespace AlgebraicGeometry.Scheme.Modules

section EpiInvertible

variable {X : Scheme.{u}}

private lemma bijective_of_surjective_linearMap_self {R : Type u} [CommRing R]
    (f : R →ₗ[R] R) (hf : Function.Surjective f) : Function.Bijective f := by
  refine ⟨fun a b hab ↦ ?_, hf⟩
  obtain ⟨u, hu⟩ := hf 1
  have hmul (x : R) : f x = x * f 1 := by
    conv_lhs => rw [← mul_one x, ← smul_eq_mul]
    rw [f.map_smul, smul_eq_mul]
  have hu' : u * f 1 = 1 := (hmul u).symm.trans hu
  calc a = a * (u * f 1) := by rw [hu', mul_one]
    _ = u * (a * f 1) := by ring
    _ = u * (b * f 1) := by rw [← hmul a, hab, hmul b]
    _ = b * (u * f 1) := by ring
    _ = b := by rw [hu', mul_one]

/-- Every epimorphism `φ : M ⟶ N` between invertible `𝒪_X`-modules on a scheme `X` is an
isomorphism: locally on affine trivializing opens it is a surjective module endomorphism of a
commutative ring, hence bijective. -/
theorem isIso_of_epi_of_isInvertible {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    (φ : M ⟶ N) [Epi φ] : IsIso φ := by
  let L₁ : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨M, inferInstance⟩
  let L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨N, inferInstance⟩
  have hcov (x : X) : ∃ U : X.affineOpens, x ∈ U.1 ∧ Function.Bijective (φ.app U.1) := by
    obtain ⟨V₁, t₁, hx₁⟩ := exists_mem_trivialization L₁.obj x
    obtain ⟨V₂, t₂, hx₂⟩ := exists_mem_trivialization L₂.obj x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (⟨hx₁, hx₂⟩ : x ∈ V₁ ⊓ V₂) (V₁ ⊓ V₂).isOpen
    have hUV' : U ≤ V₁ ⊓ V₂ := hUV
    let i₁ : U ⟶ V₁ := homOfLE (hUV'.trans inf_le_left)
    let i₂ : U ⟶ V₂ := homOfLE (hUV'.trans inf_le_right)
    let e₁ := trivializationCoordinate L₁.obj t₁ i₁
    let e₂ := trivializationCoordinate L₂.obj t₂ i₂
    have hsurj : Function.Surjective (φ.app U) :=
      @Hom.app_surjective_of_epi_of_isAffineOpen X L₁.obj L₂.obj φ ‹_›
        L₁.isQuasicoherent_obj L₂.isQuasicoherent_obj U hU
    let ψ : Γ(X, U) →ₗ[Γ(X, U)] Γ(X, U) :=
      e₂.toLinearMap ∘ₗ { toFun := φ.app U, map_add' := map_add _, map_smul' := φ.app_smul } ∘ₗ
        e₁.symm.toLinearMap
    have hψ := bijective_of_surjective_linearMap_self ψ
      (e₂.surjective.comp (hsurj.comp e₁.symm.surjective))
    refine ⟨⟨U, hU⟩, hxU, fun s₁ s₂ hs ↦ e₁.injective (hψ.1 ?_), hsurj⟩
    change e₂ (φ.app U (e₁.symm (e₁ s₁))) = e₂ (φ.app U (e₁.symm (e₁ s₂)))
    rw [e₁.symm_apply_apply, e₁.symm_apply_apply, hs]
  choose U hxU hbij using hcov
  have : L₁.obj.IsQuasicoherent := L₁.isQuasicoherent_obj
  have : L₂.obj.IsQuasicoherent := L₂.isQuasicoherent_obj
  exact Hom.isIso_of_bijective_app (M := L₁.obj) (N := L₂.obj) φ
    (fun x ↦ (U x).2) (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩) hbij

end EpiInvertible

end AlgebraicGeometry.Scheme.Modules

/-! ### Symmetric-power invertible sheaves and graded section rings -/

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace SheafOfModules

/-- For every `n : ℕ`, the `n`-th symmetric power `Sym^n M` of an invertible `𝒪_X`-module `M` is
again invertible, since it is finite locally free of rank `1.multichoose n = 1` at every point. -/
instance isInvertible_symmetricPower_obj {X : Scheme.{u}} (M : X.Modules) [hM : isInvertible X M]
    (n : ℕ) : isInvertible X ((_root_.SheafOfModules.symmetricPower X.sheaf n).obj M) := by
  let L : InvertibleSheaf X := ⟨M, hM⟩
  let E : FiniteLocallyFreeSheaf X :=
    (FiniteLocallyFreeSheaf.symmetricPower X n).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
  have hobj : E.obj = (_root_.SheafOfModules.symmetricPower X.sheaf n).obj M :=
    FiniteLocallyFreeSheaf.symmetricPower_obj_obj n _
  have hrank : ∀ x, E.rank x = 1 := fun x ↦ by simp [E]
  exact hobj ▸ (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one E).mpr hrank

end SheafOfModules

namespace InvertibleSheaf

section Defs

variable {X : Scheme.{u}}

/-- View an invertible sheaf `L : InvertibleSheaf X` as a bundled quasi-coherent sheaf on `X`. -/
@[expose]
noncomputable def toQuasicoherent (L : InvertibleSheaf X) : QuasicoherentSheaf X :=
  ⟨L.obj, L.isQuasicoherent_obj⟩

/-- Definitional expansion of `InvertibleSheaf.toQuasicoherent`. -/
theorem toQuasicoherent_def (L : InvertibleSheaf X) :
    L.toQuasicoherent = ⟨L.obj, L.isQuasicoherent_obj⟩ := rfl

/-- The underlying `𝒪_X`-module of `L.toQuasicoherent` is `L.obj`. -/
@[simp, grind =]
theorem toQuasicoherent_obj (L : InvertibleSheaf X) :
    L.toQuasicoherent.obj = L.obj := rfl

/-- The `n`-th symmetric-power invertible sheaf $\mathrm{Sym}^n_{\mathcal{O}_X}(\mathcal{L})$ of
an invertible sheaf `L` (`n : ℕ`). -/
@[expose]
noncomputable def symmetricPower (L : InvertibleSheaf X) (n : ℕ) : InvertibleSheaf X :=
  ⟨(_root_.SheafOfModules.symmetricPower X.sheaf n).obj L.obj, inferInstance⟩

/-- Definitional expansion of `InvertibleSheaf.symmetricPower`. -/
theorem symmetricPower_def (L : InvertibleSheaf X) (n : ℕ) :
    L.symmetricPower n =
      ⟨(_root_.SheafOfModules.symmetricPower X.sheaf n).obj L.obj, inferInstance⟩ := rfl

/-- The underlying `𝒪_X`-module of `L.symmetricPower n` is the `n`-th symmetric power of
`L.obj`. -/
@[simp, grind =]
theorem symmetricPower_obj (L : InvertibleSheaf X) (n : ℕ) :
    (L.symmetricPower n).obj = (_root_.SheafOfModules.symmetricPower X.sheaf n).obj L.obj := rfl

/-- The nonnegatively graded quasi-coherent symmetric algebra
$\mathcal{R}(\mathcal{L}) = \bigoplus_{n \ge 0} \mathrm{Sym}^n_{\mathcal{O}_X}(\mathcal{L})$ of an
invertible sheaf `L`. -/
@[expose]
noncomputable def gradedSymmetricAlgebra (L : InvertibleSheaf X) :
    GradedQuasicoherentAlgebra X :=
  (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj L.toQuasicoherent

/-- Definitional expansion of `InvertibleSheaf.gradedSymmetricAlgebra`. -/
theorem gradedSymmetricAlgebra_def (L : InvertibleSheaf X) :
    L.gradedSymmetricAlgebra =
      (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj L.toQuasicoherent := rfl

/-- The degree-`n` component of `L.gradedSymmetricAlgebra` is the `n`-th symmetric power of
`L.obj`. -/
@[simp, grind =]
theorem gradedSymmetricAlgebra_obj_X (L : InvertibleSheaf X) (n : ℕ) :
    L.gradedSymmetricAlgebra.obj.X n =
      (_root_.SheafOfModules.symmetricPower X.sheaf n).obj L.obj :=
  gradedSymmetricAlgebra_obj_obj_X L.toQuasicoherent n

/-- Every graded piece `L.gradedSymmetricAlgebra.obj.X n` of the graded symmetric algebra of an
invertible sheaf `L` is an invertible `𝒪_X`-module. -/
instance isInvertible_gradedSymmetricAlgebra_X (L : InvertibleSheaf X) (n : ℕ) :
    SheafOfModules.isInvertible X (L.gradedSymmetricAlgebra.obj.X n) :=
  (L.gradedSymmetricAlgebra_obj_X n).symm ▸ inferInstance

/-- The `ℕ`-graded commutative `Γ(X, U)`-algebra of symmetric-power sections
$R(U, \mathcal{L}) = \bigoplus_{n \ge 0} \Gamma(U, \mathrm{Sym}^n_{\mathcal{O}_X}(\mathcal{L}))$
over an open subset `U ⊆ X`. -/
noncomputable abbrev gradedSectionRing (L : InvertibleSheaf X) (U : X.Opens) : Type u :=
  ⨁ n : ℕ, Γ(L.gradedSymmetricAlgebra.obj.X n, U)

/-- Definitional expansion of `InvertibleSheaf.gradedSectionRing`. -/
theorem gradedSectionRing_def (L : InvertibleSheaf X) (U : X.Opens) :
    L.gradedSectionRing U = ⨁ n : ℕ, Γ(L.gradedSymmetricAlgebra.obj.X n, U) := rfl

/-- The internal summand grading on `L.gradedSectionRing U` as a `GradedAlgebra` over `Γ(X, U)`. -/
noncomputable abbrev gradedSectionRingGrading (L : InvertibleSheaf X) (U : X.Opens) :
    ℕ → Submodule Γ(X, U) (L.gradedSectionRing U) :=
  L.gradedSymmetricAlgebra.obj.gradedSectionsGrading U

/-- Definitional expansion of `InvertibleSheaf.gradedSectionRingGrading`. -/
theorem gradedSectionRingGrading_def (L : InvertibleSheaf X) (U : X.Opens) :
    L.gradedSectionRingGrading U = L.gradedSymmetricAlgebra.obj.gradedSectionsGrading U := rfl

/-- Degreewise `Γ(X, U)`-linear equivalence `Γ(L.gradedSymmetricAlgebra.obj.X n, U) ≃ₗ[Γ(X, U)]
Γ((L.symmetricPower n).obj, U)` identifying the `n`-th summand of `L.gradedSectionRing U` with
sections of `L.symmetricPower n`. -/
@[expose]
noncomputable def gradedSectionRingComponentEquiv (L : InvertibleSheaf X) (U : X.Opens) (n : ℕ) :
    Γ(L.gradedSymmetricAlgebra.obj.X n, U) ≃ₗ[Γ(X, U)] Γ((L.symmetricPower n).obj, U) :=
  Scheme.Modules.sectionsLinearEquiv (eqToIso (L.gradedSymmetricAlgebra_obj_X n)) U

/-- Definitional expansion of `InvertibleSheaf.gradedSectionRingComponentEquiv`. -/
theorem gradedSectionRingComponentEquiv_def (L : InvertibleSheaf X) (U : X.Opens) (n : ℕ) :
    L.gradedSectionRingComponentEquiv U n =
      Scheme.Modules.sectionsLinearEquiv (eqToIso (L.gradedSymmetricAlgebra_obj_X n)) U := rfl

/-- Evaluation formula for `L.gradedSectionRingComponentEquiv U n` on a section
`s : Γ(L.gradedSymmetricAlgebra.obj.X n, U)`. -/
@[grind =]
theorem gradedSectionRingComponentEquiv_apply (L : InvertibleSheaf X) (U : X.Opens) (n : ℕ)
    (s : Γ(L.gradedSymmetricAlgebra.obj.X n, U)) :
    L.gradedSectionRingComponentEquiv U n s =
      Scheme.Modules.Hom.app (eqToIso (L.gradedSymmetricAlgebra_obj_X n)).hom U s :=
  Scheme.Modules.sectionsLinearEquiv_apply _ U s

/-- The global `ℕ`-graded section ring $R(X, \mathcal{L}) = R(\top, \mathcal{L})$ of an invertible
sheaf `L`. -/
noncomputable abbrev globalSectionRing (L : InvertibleSheaf X) : Type u :=
  L.gradedSectionRing ⊤

/-- Definitional expansion of `InvertibleSheaf.globalSectionRing`. -/
theorem globalSectionRing_def (L : InvertibleSheaf X) :
    L.globalSectionRing = L.gradedSectionRing ⊤ := rfl

/-- The internal summand grading on the global section ring `L.globalSectionRing`. -/
noncomputable abbrev globalSectionRingGrading (L : InvertibleSheaf X) :
    ℕ → Submodule Γ(X, ⊤) L.globalSectionRing :=
  L.gradedSectionRingGrading ⊤

/-- Definitional expansion of `InvertibleSheaf.globalSectionRingGrading`. -/
theorem globalSectionRingGrading_def (L : InvertibleSheaf X) :
    L.globalSectionRingGrading = L.gradedSectionRingGrading ⊤ := rfl

/-- Canonical isomorphism `L.obj ≅ L.gradedSymmetricAlgebra.obj.X 1` identifying `L` with the
degree-one sheaf of its graded symmetric algebra. -/
@[expose]
noncomputable def degreeOneComponentIso (L : InvertibleSheaf X) :
    (L.obj : X.Modules) ≅ L.gradedSymmetricAlgebra.obj.X 1 :=
  ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).app L.obj).symm ≪≫
    eqToIso (L.gradedSymmetricAlgebra_obj_X 1).symm

/-- Definitional expansion of `InvertibleSheaf.degreeOneComponentIso`. -/
theorem degreeOneComponentIso_def (L : InvertibleSheaf X) :
    L.degreeOneComponentIso =
      ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).app L.obj).symm ≪≫
        eqToIso (L.gradedSymmetricAlgebra_obj_X 1).symm := rfl

/-- The `Γ(X, U)`-linear embedding `s ↦ s̃` of a section `s ∈ Γ(L.obj, U)` as a homogeneous element
of degree `1` in `L.gradedSectionRing U`. -/
@[expose]
noncomputable def toDegreeOneSection (L : InvertibleSheaf X) (U : X.Opens) :
    Γ(L.obj, U) →ₗ[Γ(X, U)] L.gradedSectionRing U :=
  (DirectSum.lof Γ(X, U) ℕ (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) 1).comp
    (Scheme.Modules.sectionsLinearEquiv L.degreeOneComponentIso U).toLinearMap

/-- Definitional expansion of `InvertibleSheaf.toDegreeOneSection`. -/
theorem toDegreeOneSection_def (L : InvertibleSheaf X) (U : X.Opens) :
    L.toDegreeOneSection U =
      (DirectSum.lof Γ(X, U) ℕ (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) 1).comp
        (Scheme.Modules.sectionsLinearEquiv L.degreeOneComponentIso U).toLinearMap := rfl

/-- Evaluation formula for `L.toDegreeOneSection U` on a section `s : Γ(L.obj, U)`. -/
@[simp, grind =]
theorem toDegreeOneSection_apply (L : InvertibleSheaf X) (U : X.Opens) (s : Γ(L.obj, U)) :
    L.toDegreeOneSection U s =
      DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) 1
        (Scheme.Modules.Hom.app L.degreeOneComponentIso.hom U s) := by
  rw [toDegreeOneSection_def, LinearMap.comp_apply, DirectSum.lof_eq_of]
  exact congrArg (DirectSum.of _ 1) (Scheme.Modules.sectionsLinearEquiv_apply _ U s)

/-- Every embedded section `L.toDegreeOneSection U s` lies in degree `1` of
`L.gradedSectionRingGrading U`. -/
theorem toDegreeOneSection_mem_grade_one (L : InvertibleSheaf X) (U : X.Opens) (s : Γ(L.obj, U)) :
    L.toDegreeOneSection U s ∈ L.gradedSectionRingGrading U 1 := by
  rw [toDegreeOneSection_apply]
  exact L.gradedSymmetricAlgebra.obj.of_mem_gradedSectionsGrading 1 _

/-- Restricting `L.toDegreeOneSection U s` along an open inclusion `i : V ⟶ U` yields the degree-one
image of the restricted section `s|_V`. -/
theorem restrictGradedSections_toDegreeOneSection (L : InvertibleSheaf X) {U V : X.Opens}
    (i : V ⟶ U) (s : Γ(L.obj, U)) :
    L.gradedSymmetricAlgebra.obj.restrictGradedSections i (L.toDegreeOneSection U s) =
      L.toDegreeOneSection V (L.obj.presheaf.map i.op s) := by
  rw [toDegreeOneSection_apply, CommMon.restrictGradedSections_of, toDegreeOneSection_apply]
  exact congrArg (DirectSum.of _ 1)
    (NatTrans.naturality_apply L.degreeOneComponentIso.hom.mapPresheaf i.op s).symm

/-- Global specialization `s ↦ s̃ ∈ R(X, L)_1` of `InvertibleSheaf.toDegreeOneSection`. -/
@[expose]
noncomputable def toGlobalDegreeOneSection (L : InvertibleSheaf X) :
    Γ(L.obj, ⊤) →ₗ[Γ(X, ⊤)] L.globalSectionRing :=
  L.toDegreeOneSection ⊤

/-- Definitional expansion of `InvertibleSheaf.toGlobalDegreeOneSection`. -/
theorem toGlobalDegreeOneSection_def (L : InvertibleSheaf X) :
    L.toGlobalDegreeOneSection = L.toDegreeOneSection ⊤ := rfl

/-- Evaluation of `L.toGlobalDegreeOneSection` reduces to `L.toDegreeOneSection ⊤`. -/
@[simp, grind =]
theorem toGlobalDegreeOneSection_apply (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    L.toGlobalDegreeOneSection s = L.toDegreeOneSection ⊤ s := rfl

/-- Every embedded global section `L.toGlobalDegreeOneSection s` lies in degree `1` of
`L.globalSectionRingGrading`. -/
theorem toGlobalDegreeOneSection_mem_grade_one (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    L.toGlobalDegreeOneSection s ∈ L.globalSectionRingGrading 1 :=
  L.toDegreeOneSection_mem_grade_one ⊤ s

end Defs

end InvertibleSheaf

end TauCeti.AlgebraicGeometry

end
