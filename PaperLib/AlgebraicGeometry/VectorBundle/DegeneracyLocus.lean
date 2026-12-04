module

public import PaperLib.AlgebraicGeometry.VectorBundle.DegeneracyDuality
public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

import PaperLib.AlgebraicGeometry.Modules.Nakayama.Fiber
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Degeneracy Loci of Vector-Bundle Morphisms

Given a morphism `σ : V.obj ⟶ W.obj` between finite locally free sheaves on a scheme `X`, this
module constructs the scheme-theoretic `l`-th degeneracy ideal sheaf `degeneracyIdealSheaf σ l`
(for `l : ℤ`) as the `(l.toNat - 1)`-th Fitting ideal sheaf of `cokernel σ` when `l > 0` and
`⊥` when `l ≤ 0`, together with the closed subscheme `degeneracySubscheme σ l`, closed
degeneracy locus `degeneracyLocus σ l`, and locally closed stratum `degeneracyStratum σ l`,
building on the fiber duality infrastructure in
`PaperLib.AlgebraicGeometry.VectorBundle.DegeneracyDuality`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isFiniteType_cokernel`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_sections_cokernel`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.degeneracyIdealSheaf`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.degeneracySubscheme`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.degeneracySubschemeι`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.degeneracyLocus`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.degeneracySubschemeHomeomorphLocus`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.degeneracyStratum`: scheme-theoretic
  degeneracy ideal sheaves, closed subschemes, closed loci, and locally closed strata.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finrank_residueFieldPullbackSections_cokernel`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.mem_degeneracyLocus_iff`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.mem_degeneracyLocus_dualHom_iff`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.degeneracyLocus_dualHom_eq`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.mem_degeneracyLocus_of_le_max_zero`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.not_mem_degeneracyStratum_of_lt_max_zero`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.degeneracyIdealSheaf_pullback`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.degeneracySubschemePullbackIso`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_degeneracyLocus_witness_ratPoly`:
  fiberwise cokernel characterization, duality shift, lower rank bounds, base change, and
  nontrivial witnesses on `Spec (.of ℚ[X])`.
-/

@[expose] public section

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open CategoryTheory Limits _root_.AlgebraicGeometry
open scoped Polynomial TensorProduct

universe u

noncomputable section

section DegeneracyLocusDefs

variable {X : Scheme.{u}}

/-- The cokernel of a morphism between finite locally free sheaves is of finite type. -/
instance isFiniteType_cokernel {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) :
    (cokernel σ).IsFiniteType :=
  Scheme.Modules.isFiniteType_of_epi (cokernel.π σ)

/-- Over every affine open `U` of `X`, the sections of `cokernel σ` form a finite
`Γ(X, U)`-module. -/
theorem finite_sections_cokernel {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    (U : X.affineOpens) :
    Module.Finite Γ(X, U) Γ(cokernel σ, U) :=
  (cokernel σ).finite_sections_of_isAffineOpen U.1 U.2

/-- The `l`-th **degeneracy ideal sheaf** of `σ : V.obj ⟶ W.obj` (for `l : ℤ`): `⊥` when
`l ≤ 0`, and the `(l.toNat - 1)`-th Fitting ideal sheaf of `cokernel σ` when `l > 0`. Its support
is the locus where `coker(σ(x))` has dimension at least `l`. -/
def degeneracyIdealSheaf {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) (l : ℤ) :
    X.IdealSheafData :=
  if l ≤ 0 then ⊥
  else (cokernel σ).fittingIdeal (finite_sections_cokernel σ) (l.toNat - 1)

/-- Unfolded definition of `degeneracyIdealSheaf`. -/
theorem degeneracyIdealSheaf_def {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) (l : ℤ) :
    degeneracyIdealSheaf σ l =
      if l ≤ 0 then ⊥
      else (cokernel σ).fittingIdeal (finite_sections_cokernel σ) (l.toNat - 1) :=
  rfl

/-- For `l ≤ 0`, `degeneracyIdealSheaf σ l = ⊥`. -/
@[simp]
theorem degeneracyIdealSheaf_of_nonpos {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    {l : ℤ} (hl : l ≤ 0) :
    degeneracyIdealSheaf σ l = ⊥ := by
  simp [degeneracyIdealSheaf_def, hl]

/-- For `0 < l`, `degeneracyIdealSheaf σ l` is the `(l.toNat - 1)`-th Fitting ideal sheaf of
`cokernel σ`. -/
theorem degeneracyIdealSheaf_of_pos {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    {l : ℤ} (hl : 0 < l) :
    degeneracyIdealSheaf σ l =
      (cokernel σ).fittingIdeal (finite_sections_cokernel σ) (l.toNat - 1) := by
  simp [degeneracyIdealSheaf_def, not_le.mpr hl]

/-- The degeneracy ideal sheaves are monotone in `l : ℤ`. -/
theorem degeneracyIdealSheaf_monotone {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) :
    Monotone (degeneracyIdealSheaf σ) := by
  intro l₁ l₂ hle
  by_cases h1 : l₁ ≤ 0
  · rw [degeneracyIdealSheaf_of_nonpos σ h1]
    exact bot_le
  · have h1' : 0 < l₁ := lt_of_not_ge h1
    have h2 : 0 < l₂ := lt_of_lt_of_le h1' hle
    rw [degeneracyIdealSheaf_of_pos σ h1', degeneracyIdealSheaf_of_pos σ h2]
    exact (cokernel σ).fittingIdeal_monotone (finite_sections_cokernel σ) (by omega)

/-- The `l`-th **degeneracy subscheme** of `σ : V.obj ⟶ W.obj`, cut out by
`degeneracyIdealSheaf σ l`. -/
def degeneracySubscheme {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) (l : ℤ) :
    Scheme.{u} :=
  (degeneracyIdealSheaf σ l).subscheme

/-- Unfolded definition of `degeneracySubscheme`. -/
theorem degeneracySubscheme_def {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) (l : ℤ) :
    degeneracySubscheme σ l = (degeneracyIdealSheaf σ l).subscheme :=
  rfl

/-- The canonical closed immersion `degeneracySubscheme σ l ⟶ X`. -/
def degeneracySubschemeι {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) (l : ℤ) :
    degeneracySubscheme σ l ⟶ X :=
  (degeneracyIdealSheaf σ l).subschemeι

/-- Unfolded definition of `degeneracySubschemeι`. -/
theorem degeneracySubschemeι_def {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    (l : ℤ) :
    degeneracySubschemeι σ l = (degeneracyIdealSheaf σ l).subschemeι :=
  rfl

instance isClosedImmersion_degeneracySubschemeι {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) (l : ℤ) :
    IsClosedImmersion (degeneracySubschemeι σ l) :=
  inferInstanceAs (IsClosedImmersion (degeneracyIdealSheaf σ l).subschemeι)

/-- The `l`-th **degeneracy locus** of `σ : V.obj ⟶ W.obj` as a subset of `X`. -/
def degeneracyLocus {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) (l : ℤ) : Set X :=
  (degeneracyIdealSheaf σ l).support

/-- Unfolded definition of `degeneracyLocus`. -/
theorem degeneracyLocus_def {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) (l : ℤ) :
    degeneracyLocus σ l = (degeneracyIdealSheaf σ l).support :=
  rfl

/-- Canonical homeomorphism between `degeneracySubscheme σ l` and the closed subset
`degeneracyLocus σ l ⊆ X`. -/
def degeneracySubschemeHomeomorphLocus {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    (l : ℤ) :
    degeneracySubscheme σ l ≃ₜ degeneracyLocus σ l :=
  (degeneracySubschemeι σ l).isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (Scheme.IdealSheafData.range_subschemeι (degeneracyIdealSheaf σ l)))

/-- Applying `degeneracySubschemeHomeomorphLocus` yields the image under `degeneracySubschemeι`. -/
@[simp]
theorem degeneracySubschemeHomeomorphLocus_apply {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) (l : ℤ) (z : degeneracySubscheme σ l) :
    (degeneracySubschemeHomeomorphLocus σ l z : X) = degeneracySubschemeι σ l z :=
  rfl

/-- The `l`-th **degeneracy stratum**
`degeneracyLocus σ l \ degeneracyLocus σ (l + 1)` of `σ`. -/
def degeneracyStratum {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) (l : ℤ) : Set X :=
  degeneracyLocus σ l \ degeneracyLocus σ (l + 1)

/-- Unfolded definition of `degeneracyStratum`. -/
theorem degeneracyStratum_def {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) (l : ℤ) :
    degeneracyStratum σ l = degeneracyLocus σ l \ degeneracyLocus σ (l + 1) :=
  rfl

/-- Every degeneracy locus `degeneracyLocus σ l` is closed in `X`. -/
theorem isClosed_degeneracyLocus {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) (l : ℤ) :
    IsClosed (degeneracyLocus σ l) :=
  (degeneracyIdealSheaf σ l).support.isClosed

/-- Every degeneracy stratum `degeneracyStratum σ l` is locally closed in `X`. -/
theorem isLocallyClosed_degeneracyStratum {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    (l : ℤ) :
    IsLocallyClosed (degeneracyStratum σ l) := by
  refine ⟨(degeneracyLocus σ (l + 1))ᶜ, degeneracyLocus σ l,
    (isClosed_degeneracyLocus σ (l + 1)).isOpen_compl, isClosed_degeneracyLocus σ l, ?_⟩
  rw [degeneracyStratum_def, Set.sdiff_eq, Set.inter_comm]

end DegeneracyLocusDefs

section FiberCharacterization

variable {X : Scheme.{u}}

private def tensorResidueFieldEquivFiber (M : X.Modules) [M.IsQuasicoherent] {x : X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    let _ := (X.evaluation U x hx).hom.toAlgebra
    (X.residueField x ⊗[Γ(X, U)] Γ(M, U)) ≃ₗ[X.residueField x] M.fiber x := by
  let _ := (X.evaluation U x hx).hom.toAlgebra
  let ux : U := ⟨x, hx⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ux
  let _ := M.moduleSectionStalk ux
  have := M.isScalarTower_sectionStalk ux
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk ↑ux) (X.residueField x) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (X.germ_residue (U := U) ux hx)).symm
  let hbc := M.isBaseChange_germₗ ux hU
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(X, U) (X.presheaf.stalk ↑ux)
      (X.residueField x) (X.residueField x) Γ(M, U)).symm.trans
    (TensorProduct.AlgebraTensorModule.congr
      (LinearEquiv.refl (X.residueField x) (X.residueField x)) hbc.equiv)

private abbrev stalkAddFunctor (X : Scheme.{u}) (x : X) : X.Modules ⥤ AddCommGrpCat.{u} :=
  _root_.TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X ⋙
    TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

private lemma stalkMap_eq_stalkAddFunctor_map (x : X) {M N : X.Modules} (φ : M ⟶ N)
    (m : M.presheaf.stalk x) :
    Scheme.Modules.stalkMap φ x m = ((stalkAddFunctor X x).map φ).hom m := by
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  exact (Scheme.Modules.stalkMap_germ φ U x hxU s).trans
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
      (Scheme.Modules.toPresheaf X |>.map φ) s).symm

private lemma exact_fiberMap_cokernel (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) :
    Function.Exact (Scheme.Modules.fiberMap σ x)
        (Scheme.Modules.fiberMap (cokernel.π σ) x) ∧
      Function.Surjective (Scheme.Modules.fiberMap (cokernel.π σ) x) := by
  let π : W.obj ⟶ cokernel σ := cokernel.π σ
  let G := stalkAddFunctor X x
  have hex_ab : Function.Exact (G.map σ).hom (G.map π).hom :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      ((ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk σ π (cokernel.condition σ))
        (cokernelIsCokernel σ)).map G)
  have hex_lin : Function.Exact (Scheme.Modules.stalkMap σ x) (Scheme.Modules.stalkMap π x) :=
    fun n ↦ by
      rw [stalkMap_eq_stalkAddFunctor_map x π n]
      exact (hex_ab n).trans
        ⟨fun ⟨m, hm⟩ ↦ ⟨m, (stalkMap_eq_stalkAddFunctor_map x σ m).trans hm⟩,
         fun ⟨m, hm⟩ ↦ ⟨m, (stalkMap_eq_stalkAddFunctor_map x σ m).symm.trans hm⟩⟩
  have hsurj_stalk : Function.Surjective (Scheme.Modules.stalkMap π x) := by
    rw [Scheme.Modules.surjective_stalkMap_iff_subsingleton_cokernel_stalk]
    exact Scheme.Modules.subsingleton_stalk_of_isZero (Limits.isZero_cokernel_of_epi π) x
  exact ⟨_root_.lTensor_exact (X.residueField x) hex_lin hsurj_stalk,
    LinearMap.lTensor_surjective (X.residueField x) hsurj_stalk⟩

private def cokerFiberEquivQuotFiberMap (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) :
    (cokernel σ).fiber x ≃ₗ[X.residueField x]
      (W.obj.fiber x ⧸ LinearMap.range (Scheme.Modules.fiberMap σ x)) :=
  ((Submodule.quotEquivOfEq (LinearMap.range (Scheme.Modules.fiberMap σ x))
      (LinearMap.ker (Scheme.Modules.fiberMap (cokernel.π σ) x))
      (LinearMap.exact_iff.mp (exact_fiberMap_cokernel x σ).1).symm).trans
    (LinearMap.quotKerEquivOfSurjective (Scheme.Modules.fiberMap (cokernel.π σ) x)
      (exact_fiberMap_cokernel x σ).2)).symm

private def quotFiberMapEquivCokerFiberHom (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) :
    (W.obj.fiber x ⧸ LinearMap.range (Scheme.Modules.fiberMap σ x)) ≃ₗ[X.residueField x]
      (fiberSpace x W ⧸ LinearMap.range (fiberHom x σ)) := by
  refine Submodule.Quotient.equiv (LinearMap.range (Scheme.Modules.fiberMap σ x))
    (LinearMap.range (fiberHom x σ)) (W.obj.residueFieldPullbackSectionsEquiv x) ?_
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨V.obj.residueFieldPullbackSectionsEquiv x v, ?_⟩
    exact (Scheme.Modules.residueFieldPullbackSectionsEquiv_fiberMap σ x v).symm
  · rintro ⟨v', rfl⟩
    let v := (V.obj.residueFieldPullbackSectionsEquiv x).symm v'
    refine ⟨Scheme.Modules.fiberMap σ x v, ⟨v, rfl⟩, ?_⟩
    have hfib : W.obj.residueFieldPullbackSectionsEquiv x (Scheme.Modules.fiberMap σ x v) =
        fiberHom x σ (V.obj.residueFieldPullbackSectionsEquiv x v) :=
      Scheme.Modules.residueFieldPullbackSectionsEquiv_fiberMap σ x v
    exact hfib.trans (congrArg (fiberHom x σ)
      ((V.obj.residueFieldPullbackSectionsEquiv x).apply_symm_apply v'))

private def cokerFiberEquivCokerFiberHom (x : X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) :
    (cokernel σ).fiber x ≃ₗ[X.residueField x]
      (fiberSpace x W ⧸ LinearMap.range (fiberHom x σ)) :=
  (cokerFiberEquivQuotFiberMap x σ).trans (quotFiberMapEquivCokerFiberHom x σ)

/-- Over any point `x : X`, the global sections of the pullback of `cokernel σ` along
`X.fromSpecResidueField x` have the same dimension over `κ(x)` as `coker(fiberHom x σ)`. -/
theorem finrank_residueFieldPullbackSections_cokernel {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) (x : X) :
    Module.finrank (X.residueField x)
        Γ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj (cokernel σ), ⊤) =
      Module.finrank (X.residueField x)
        (fiberSpace x W ⧸ LinearMap.range (fiberHom x σ)) :=
  (((cokernel σ).residueFieldPullbackSectionsEquiv x).symm.trans
    (cokerFiberEquivCokerFiberHom x σ)).finrank_eq

/-- **Fiberwise characterization of degeneracy loci.** A point `x : X` belongs to
`degeneracyLocus σ l` if and only if `l ≤ dim_{κ(x)} coker(σ(x))`. -/
theorem mem_degeneracyLocus_iff {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    (l : ℤ) (x : X) :
    x ∈ degeneracyLocus σ l ↔
      l ≤ (Module.finrank (X.residueField x)
        (fiberSpace x W ⧸ LinearMap.range (fiberHom x σ)) : ℤ) := by
  by_cases hl : l ≤ 0
  · rw [degeneracyLocus_def, degeneracyIdealSheaf_of_nonpos σ hl,
      Scheme.IdealSheafData.support_bot]
    simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, true_iff]
    omega
  · have hl' : 0 < l := lt_of_not_ge hl
    rw [degeneracyLocus_def, degeneracyIdealSheaf_of_pos σ hl', SetLike.mem_coe]
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    let Ua : X.affineOpens := ⟨U, hU⟩
    rw [Scheme.Modules.mem_support_fittingIdeal_iff (cokernel σ) (finite_sections_cokernel σ)
      (U := Ua) hxU]
    have hdim : Module.finrank (X.residueField x)
        (let _ := (X.evaluation U x hxU).hom.toAlgebra
        X.residueField x ⊗[Γ(X, U)] Γ(cokernel σ, U)) =
        Module.finrank (X.residueField x) (fiberSpace x W ⧸ LinearMap.range (fiberHom x σ)) :=
      ((tensorResidueFieldEquivFiber (cokernel σ) hU hxU).trans
        (cokerFiberEquivCokerFiberHom x σ)).finrank_eq
    rw [hdim]
    omega

/-- Degeneracy loci are antitone in `l : ℤ`:
`l₁ ≤ l₂ → degeneracyLocus σ l₂ ⊆ degeneracyLocus σ l₁`. -/
theorem degeneracyLocus_antitone {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) :
    Antitone (degeneracyLocus σ) := fun _ _ h x hx ↦ by
  rw [mem_degeneracyLocus_iff] at hx ⊢
  omega

/-- For `l ≤ 0`, `degeneracyLocus σ l = Set.univ`. -/
@[simp]
theorem degeneracyLocus_of_nonpos {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    {l : ℤ} (hl : l ≤ 0) :
    degeneracyLocus σ l = Set.univ := by
  ext x
  rw [mem_degeneracyLocus_iff]
  simp only [Set.mem_univ, iff_true]
  omega

/-- **Duality of degeneracy loci.** Pointwise, `x ∈ degeneracyLocus σ k` if and only if
`x ∈ degeneracyLocus (dualHom σ) (k - virtualRankDiff V W x)`. -/
theorem mem_degeneracyLocus_dualHom_iff {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    (k : ℤ) (x : X) :
    x ∈ degeneracyLocus σ k ↔
      x ∈ degeneracyLocus (dualHom σ) (k - virtualRankDiff V W x) := by
  rw [mem_degeneracyLocus_iff, mem_degeneracyLocus_iff,
    ← finrank_coker_fiberHom_sub_dualHom x σ]
  omega

/-- Global duality of degeneracy loci when `virtualRankDiff V W` is constant with value `e : ℤ`:
`degeneracyLocus σ k = degeneracyLocus (dualHom σ) (k - e)`. -/
theorem degeneracyLocus_dualHom_eq {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    {e : ℤ} (he : ∀ x : X, virtualRankDiff V W x = e) (k : ℤ) :
    degeneracyLocus σ k = degeneracyLocus (dualHom σ) (k - e) := by
  ext x
  rw [mem_degeneracyLocus_dualHom_iff, he x]

/-- Global duality of degeneracy strata when `virtualRankDiff V W` is constant with value `e : ℤ`:
`degeneracyStratum σ k = degeneracyStratum (dualHom σ) (k - e)`. -/
theorem degeneracyStratum_dualHom_eq {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj)
    {e : ℤ} (he : ∀ x : X, virtualRankDiff V W x = e) (k : ℤ) :
    degeneracyStratum σ k = degeneracyStratum (dualHom σ) (k - e) := by
  rw [degeneracyStratum_def, degeneracyStratum_def, degeneracyLocus_dualHom_eq σ he k,
    degeneracyLocus_dualHom_eq σ he (k + 1), show k + 1 - e = k - e + 1 by ring]

/-- Any point `x : X` with `k ≤ max 0 (virtualRankDiff V W x)` belongs to
`degeneracyLocus σ k`. -/
theorem mem_degeneracyLocus_of_le_max_zero {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) {k : ℤ} {x : X} (hk : k ≤ max 0 (virtualRankDiff V W x)) :
    x ∈ degeneracyLocus σ k := by
  rw [mem_degeneracyLocus_iff]
  have hsub := finrank_coker_fiberHom_sub_dualHom x σ
  omega

/-- If `k ≤ max 0 (virtualRankDiff V W x)` at every point `x : X`, then
`degeneracyLocus σ k = Set.univ`. -/
theorem degeneracyLocus_eq_univ_of_le_max_zero {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) {k : ℤ} (hk : ∀ x : X, k ≤ max 0 (virtualRankDiff V W x)) :
    degeneracyLocus σ k = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ mem_degeneracyLocus_of_le_max_zero σ (hk x)

/-- If `k < max 0 (virtualRankDiff V W x)` at a point `x : X`, then
`x ∉ degeneracyStratum σ k`. -/
theorem not_mem_degeneracyStratum_of_lt_max_zero {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) {k : ℤ} {x : X} (hk : k < max 0 (virtualRankDiff V W x)) :
    x ∉ degeneracyStratum σ k := by
  intro hmem
  exact hmem.2 (mem_degeneracyLocus_of_le_max_zero σ (by omega))

/-- If `k < max 0 (virtualRankDiff V W x)` at every point `x : X`, then
`degeneracyStratum σ k = ∅`. -/
theorem degeneracyStratum_eq_empty_of_lt_max_zero {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) {k : ℤ} (hk : ∀ x : X, k < max 0 (virtualRankDiff V W x)) :
    degeneracyStratum σ k = ∅ :=
  Set.eq_empty_of_forall_notMem fun x ↦ not_mem_degeneracyStratum_of_lt_max_zero σ (hk x)

end FiberCharacterization

section BaseChange

variable {X Y : Scheme.{u}}

/-- Pullback of a morphism `σ : V.obj ⟶ W.obj` along `f : Y ⟶ X` as a morphism between the
pulled-back finite locally free sheaves `(pullback f).obj V` and `(pullback f).obj W`. -/
def pullbackHom (f : Y ⟶ X) {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) :
    ((pullback f).obj V).obj ⟶ ((pullback f).obj W).obj :=
  ((pullback f).map (ObjectProperty.homMk σ)).hom

/-- Unfolded definition of `pullbackHom`. -/
theorem pullbackHom_def (f : Y ⟶ X) {V W : FiniteLocallyFreeSheaf X} (σ : V.obj ⟶ W.obj) :
    pullbackHom f σ = ((pullback f).map (ObjectProperty.homMk σ)).hom :=
  rfl

/-- Degeneracy ideal sheaves commute with arbitrary pullback along `f : Y ⟶ X`. -/
@[simp]
theorem degeneracyIdealSheaf_pullback (f : Y ⟶ X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) (l : ℤ) :
    degeneracyIdealSheaf (pullbackHom f σ) l = (degeneracyIdealSheaf σ l).comap f := by
  by_cases hl : l ≤ 0
  · rw [degeneracyIdealSheaf_of_nonpos _ hl, degeneracyIdealSheaf_of_nonpos _ hl,
      Scheme.IdealSheafData.comap_bot]
  · have hl' : 0 < l := lt_of_not_ge hl
    rw [degeneracyIdealSheaf_of_pos _ hl', degeneracyIdealSheaf_of_pos _ hl']
    have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.pullback f) :=
      (Scheme.Modules.pullbackPushforwardAdjunction f).leftAdjoint_preservesColimits
    let e0 : (Scheme.Modules.pullback f).obj (cokernel σ) ≅
        cokernel ((Scheme.Modules.pullback f).map σ) :=
      PreservesCokernel.iso (Scheme.Modules.pullback f) σ
    let e1 : cokernel ((Scheme.Modules.pullback f).map σ) ≅ cokernel (pullbackHom f σ) :=
      cokernel.mapIso _ _ (eqToIso (pullback_obj_obj f V)).symm
        (eqToIso (pullback_obj_obj f W)).symm (by rw [pullbackHom_def, pullback_map_hom]; simp)
    have he := Scheme.Modules.fittingIdeal_congr
      (fun U ↦ (Scheme.Modules.pullback f).obj (cokernel σ) |>.finite_sections_of_isAffineOpen
        U.1 U.2)
      (e0 ≪≫ e1) (l.toNat - 1)
    rw [← he, Scheme.Modules.fittingIdeal_pullback]

/-- Degeneracy loci commute with preimage under arbitrary scheme morphisms `f : Y ⟶ X`. -/
@[simp]
theorem degeneracyLocus_pullback (f : Y ⟶ X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) (l : ℤ) :
    degeneracyLocus (pullbackHom f σ) l = f ⁻¹' degeneracyLocus σ l := by
  rw [degeneracyLocus_def, degeneracyIdealSheaf_pullback, Scheme.IdealSheafData.support_comap]
  rfl

/-- Degeneracy strata commute with preimage under arbitrary scheme morphisms `f : Y ⟶ X`. -/
@[simp]
theorem degeneracyStratum_pullback (f : Y ⟶ X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) (l : ℤ) :
    degeneracyStratum (pullbackHom f σ) l = f ⁻¹' degeneracyStratum σ l := by
  simp [degeneracyStratum_def]

/-- Degeneracy subschemes commute with base change along arbitrary scheme morphisms
`f : Y ⟶ X`. -/
def degeneracySubschemePullbackIso (f : Y ⟶ X) {V W : FiniteLocallyFreeSheaf X}
    (σ : V.obj ⟶ W.obj) (l : ℤ) :
    degeneracySubscheme (pullbackHom f σ) l ≅ Limits.pullback f (degeneracySubschemeι σ l) :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme (degeneracyIdealSheaf_pullback f σ l)) ≪≫
    (degeneracyIdealSheaf σ l).comapIso f

end BaseChange

section Witness

/-- Witness morphism `𝒪_{Spec ℚ[X]} ⟶ 𝒪_{Spec ℚ[X]}` given by multiplication by `X`. -/
def ratPolyMulXHom :
    (free (Spec (.of ℚ[X])) (Fin 1)).obj ⟶ (free (Spec (.of ℚ[X])) (Fin 1)).obj :=
  Scheme.Modules.globalSectionsSmul (free (Spec (.of ℚ[X])) (Fin 1)).obj
    ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X)

/-- Unfolded definition of `ratPolyMulXHom`. -/
theorem ratPolyMulXHom_def :
    ratPolyMulXHom = Scheme.Modules.globalSectionsSmul (free (Spec (.of ℚ[X])) (Fin 1)).obj
      ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X) :=
  rfl

private lemma fiberHom_ratPolyMulXHom (x : Spec (.of ℚ[X])) (v : fiberSpace x (free _ (Fin 1))) :
    fiberHom x ratPolyMulXHom v =
      (Spec (.of ℚ[X])).Γevaluation x
        ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X) • v := by
  let S := Spec (.of ℚ[X])
  let E := free S (Fin 1)
  have hpb : (Scheme.Modules.pullback (S.fromSpecResidueField x)).map ratPolyMulXHom =
      Scheme.Modules.globalSectionsSmul
        ((Scheme.Modules.pullback (S.fromSpecResidueField x)).obj E.obj)
        ((S.fromSpecResidueField x).appTop ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X)) :=
    Scheme.Modules.pullback_map_globalSectionsSmul (S.fromSpecResidueField x) E.obj _
  have happ : (S.fromSpecResidueField x).appTop ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X) =
      (Scheme.ΓSpecIso (S.residueField x)).inv
        (S.Γevaluation x ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X)) := by
    rw [Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app (S.fromSpecResidueField x)]
    exact ConcreteCategory.congr_hom (Scheme.fromSpecResidueField_appLE x trivial _) _
  rw [fiberHom_apply, hpb, happ]
  change ((Scheme.Modules.globalSectionsSmul _ _).app ⊤) v = _
  rw [Scheme.Modules.globalSectionsSmul_app]
  change ((Spec (S.residueField x)).presheaf.map (⊤ : (Spec (S.residueField x)).Opens).leTop.op)
      ((Scheme.ΓSpecIso (S.residueField x)).inv
        (S.Γevaluation x ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X))) • v = _
  rfl

/-- **Nontrivial witness on `Spec (.of ℚ[X])`**: for multiplication by `X` on the rank-`1` free
bundle `𝒪_{Spec ℚ[X]}`, `degeneracyLocus σ 0 = Set.univ`, `degeneracyLocus σ 1` lies strictly
between `∅` and `Set.univ`, `degeneracyLocus σ 2 = ∅`, and both `degeneracyStratum σ 0` and
`degeneracyStratum σ 1` are nonempty. -/
theorem exists_degeneracyLocus_witness_ratPoly :
    degeneracyLocus ratPolyMulXHom 0 = Set.univ ∧
      degeneracyLocus ratPolyMulXHom 1 ≠ ∅ ∧
      degeneracyLocus ratPolyMulXHom 1 ≠ Set.univ ∧
      degeneracyLocus ratPolyMulXHom 2 = ∅ ∧
      (degeneracyStratum ratPolyMulXHom 0).Nonempty ∧
      (degeneracyStratum ratPolyMulXHom 1).Nonempty := by
  let S := Spec (.of ℚ[X])
  let E := free S (Fin 1)
  have hp₀ : (Ideal.span {(Polynomial.X : ℚ[X])}).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  let x₀ : S := ⟨Ideal.span {(Polynomial.X : ℚ[X])}, hp₀⟩
  let x₁ : S := ⟨(⊥ : Ideal ℚ[X]), Ideal.isPrime_bot⟩
  have hX_eval (x : S) :
      S.Γevaluation x ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X) = 0 ↔
        (Polynomial.X : ℚ[X]) ∈ x.asIdeal := by
    have := x.isPrime
    have e : (Scheme.Spec.residueFieldIso (.of ℚ[X]) x).inv
        (algebraMap ℚ[X] x.asIdeal.ResidueField Polynomial.X) =
        S.Γevaluation x ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X) :=
      congr($(Scheme.Spec.algebraMap_residueFieldIso_inv (.of ℚ[X]) x).hom Polynomial.X)
    rw [← e, map_eq_zero_iff _ (RingHom.injective _), Ideal.algebraMap_residueField_eq_zero]
  have hx₀_zero : fiberHom x₀ ratPolyMulXHom = 0 := by
    ext v
    rw [fiberHom_ratPolyMulXHom, (hX_eval x₀).mpr (Ideal.subset_span rfl), zero_smul,
      LinearMap.zero_apply]
  have hx₀_mem : x₀ ∈ degeneracyLocus ratPolyMulXHom 1 := by
    rw [mem_degeneracyLocus_iff, hx₀_zero, LinearMap.range_zero]
    have hdim : Module.finrank (S.residueField x₀)
        (fiberSpace x₀ E ⧸
          (⊥ : Submodule (S.residueField x₀) (fiberSpace x₀ E))) = 1 := by
      rw [(Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq, finrank_fiberSpace, rank_free_apply,
        Nat.card_fin]
    rw [hdim]
    exact le_rfl
  have hx₁_ne : S.Γevaluation x₁ ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X) ≠ 0 := by
    rw [ne_eq, hX_eval x₁]
    exact Ideal.mem_bot.not.mpr Polynomial.X_ne_zero
  have hx₁_range : LinearMap.range (fiberHom x₁ ratPolyMulXHom) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    let c := S.Γevaluation x₁ ((Scheme.ΓSpecIso (.of ℚ[X])).inv Polynomial.X)
    refine ⟨c⁻¹ • w, ?_⟩
    rw [fiberHom_ratPolyMulXHom, smul_smul, mul_inv_cancel₀ hx₁_ne, one_smul]
  have hx₁_not_mem : x₁ ∉ degeneracyLocus ratPolyMulXHom 1 := by
    rw [mem_degeneracyLocus_iff, hx₁_range]
    have : Subsingleton
        (fiberSpace x₁ E ⧸ (⊤ : Submodule (S.residueField x₁) (fiberSpace x₁ E))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    rw [Module.finrank_zero_of_subsingleton]
    omega
  have h0 : degeneracyLocus ratPolyMulXHom 0 = Set.univ :=
    degeneracyLocus_of_nonpos ratPolyMulXHom le_rfl
  have h2 : degeneracyLocus ratPolyMulXHom 2 = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [mem_degeneracyLocus_iff] at hx
    have hadd :=
      Submodule.finrank_quotient_add_finrank (LinearMap.range (fiberHom x ratPolyMulXHom))
    change Module.finrank (S.residueField x)
        (fiberSpace x E ⧸ LinearMap.range (fiberHom x ratPolyMulXHom)) +
      Module.finrank (S.residueField x) (LinearMap.range (fiberHom x ratPolyMulXHom)) =
      Module.finrank (S.residueField x) (fiberSpace x E) at hadd
    rw [finrank_fiberSpace, rank_free_apply, Nat.card_fin] at hadd
    have hle : (Module.finrank (S.residueField x)
        (fiberSpace x E ⧸ LinearMap.range (fiberHom x ratPolyMulXHom)) : ℤ) ≤ 1 := by
      omega
    exact absurd (hx.trans hle) (by decide)
  refine ⟨h0, Set.Nonempty.ne_empty ⟨x₀, hx₀_mem⟩,
    fun h ↦ hx₁_not_mem (h ▸ Set.mem_univ x₁), h2, ⟨x₁, ?_⟩, ⟨x₀, ?_⟩⟩
  · rw [degeneracyStratum_def, h0]
    exact ⟨Set.mem_univ _, hx₁_not_mem⟩
  · rw [degeneracyStratum_def, show (1 : ℤ) + 1 = 2 by norm_num, h2]
    exact ⟨hx₀_mem, Set.notMem_empty _⟩

end Witness

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
