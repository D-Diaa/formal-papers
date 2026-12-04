module

public import PaperLib.AlgebraicGeometry.DerivedCategory.PerfectComplex
public import PaperLib.AlgebraicGeometry.DerivedCategory.RegularSingularity
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import PaperLib.RingTheory.DerivedMorita.Beilinson
public import PaperLib.RingTheory.MatrixFactorization.Singularity.Orlov
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import TauCeti.Algebra.Homology.DerivedCategory.Perfect
import TauCeti.Algebra.Homology.DerivedCategory.SingleTriangle
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Generation
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

/-!
# Bounded Coherent Derived Categories, Perfect Complexes, and Orlov Singularity Categories

Scheme-level bounded coherent derived categories `Dᵇ_coh(X)` (`Scheme.BoundedDerivedCoh`), locally
perfect derived categories `Perf(X)` (`Scheme.PerfComplexCat`), their triangulated subcategory and
heart structures, Oka-coherent and quasi-compact comparisons, and Orlov's triangulated category of
singularities `D_sg(X) = Dᵇ_coh(X) / Perf(X)` (`Scheme.OrlovSingularityCategory`), together with
regular vanishing, the affine and Landau–Ginzburg matrix-factorization bridges, and non-degenerate
dual-number singularity witnesses under standard Lean axioms.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.extUnitCohomologyAddEquiv`,
  `AlgebraicGeometry.Scheme.Modules.exists_hom_Q_map_eq_of_isStrictlyPerfect_spec`,
  `AlgebraicGeometry.Scheme.Modules.instIsTriangulatedDerivedPerfect`.
* `AlgebraicGeometry.Scheme.BoundedDerivedCoh`, `AlgebraicGeometry.Scheme.PerfComplexCat`,
  `AlgebraicGeometry.Scheme.Modules.derivedCoherentBoundedHeartEquiv`,
  `AlgebraicGeometry.Scheme.Modules.derivedCoherentBounded_eq_derivedFinitePresentationBounded`,
  `AlgebraicGeometry.Scheme.Modules.derivedPerfectBounded`,
  `AlgebraicGeometry.Scheme.Modules.derivedPerfect_le_derivedCoherentBounded`.
* `AlgebraicGeometry.Scheme.cohPerfect`, `AlgebraicGeometry.Scheme.OrlovSingularityCategory`,
  `AlgebraicGeometry.Scheme.orlovSingularityQuotient`.
* `AlgebraicGeometry.Scheme.cohPerfect_eq_top_of_forall_coherent_single`,
  `AlgebraicGeometry.Scheme.cohPerfect_spec_eq_top_of_globalDimension_lt_top`,
  `AlgebraicGeometry.Scheme.isZero_orlovSingularityCategory_spec_of_isRegularLocalRing`.
* `AlgebraicGeometry.Scheme.affineBoundedCohFunctor`,
  `AlgebraicGeometry.Scheme.affineOrlovSingularityFunctor`,
  `AlgebraicGeometry.Scheme.landauGinzburgToOrlovSingularity`,
  `AlgebraicGeometry.Scheme.not_derivedPerfect_specDualNumber_residue`,
  `AlgebraicGeometry.Scheme.cohPerfect_specDualNumber_ne_top`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated CategoryTheory.Abelian Opposite TopologicalSpace ZeroObject
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

/-! ### 1. Unit `Ext`–cohomology isomorphism and triangulatedness of `Perf(X)` -/

section UnitExtAndPerfTriangulated

private noncomputable def injPresShortComplex (X : Scheme.{u}) (F : X.Modules) :
    ShortComplex X.Modules :=
  let IP : InjectivePresentation F := Classical.arbitrary _
  ShortComplex.mk IP.f (cokernel.π IP.f) (cokernel.condition IP.f)

private instance instMonoInjPresF (X : Scheme.{u}) (F : X.Modules) :
    Mono (injPresShortComplex X F).f :=
  (Classical.arbitrary (InjectivePresentation F)).mono

private instance instEpiInjPresG (X : Scheme.{u}) (F : X.Modules) :
    Epi (injPresShortComplex X F).g :=
  inferInstanceAs (Epi (cokernel.π (Classical.arbitrary (InjectivePresentation F)).f))

private lemma injPresShortComplex_shortExact (X : Scheme.{u}) (F : X.Modules) :
    (injPresShortComplex X F).ShortExact :=
  ⟨ShortComplex.exact_cokernel (Classical.arbitrary (InjectivePresentation F)).f⟩

private instance instInjectiveInjPresX₂ (X : Scheme.{u}) (F : X.Modules) :
    Injective (injPresShortComplex X F).X₂ :=
  (Classical.arbitrary (InjectivePresentation F)).injective

private instance instAdditiveTildeFunctor (R : CommRingCat.{u}) :
    (tilde.functor R).Additive :=
  (tilde.functor R).additive_of_preserves_binary_products

private noncomputable def unitHomTopAddEquiv {X : Scheme.{u}} (F : X.Modules) :
    (𝟙_ X.Modules ⟶ F) ≃+ Γ(F, ⊤) where
  toFun := F.unitHomEquivTop
  invFun := F.unitHomEquivTop.symm
  left_inv := F.unitHomEquivTop.left_inv
  right_inv := F.unitHomEquivTop.right_inv
  map_add' φ ψ := (unitHomEquivTop_apply F (φ + ψ)).trans
    ((unitHomEquivTop_apply F φ) ▸ (unitHomEquivTop_apply F ψ) ▸ rfl)

private noncomputable def extUnitZeroAddEquiv (X : Scheme.{u}) [HasExt.{u} X.Modules]
    (F : X.Modules) : Ext.{u} (𝟙_ X.Modules) F 0 ≃+ Cohomology F 0 :=
  (Ext.addEquiv₀ (X := 𝟙_ X.Modules) (Y := F)).trans
    ((unitHomTopAddEquiv F).trans (cohomologyZeroEquiv F).symm)

private lemma extUnitZeroAddEquiv_postcomp {X : Scheme.{u}} [HasExt.{u} X.Modules]
    {F G : X.Modules} (g : F ⟶ G) (e : Ext.{u} (𝟙_ X.Modules) F 0) :
    extUnitZeroAddEquiv X G (Abelian.Ext.comp e (Ext.mk₀ g) (add_zero 0)) =
      cohomologyMap g 0 (extUnitZeroAddEquiv X F e) := by
  obtain ⟨φ, rfl⟩ := (Ext.addEquiv₀ (X := 𝟙_ X.Modules) (Y := F)).symm.surjective e
  apply (cohomologyZeroEquiv G).injective
  have hmk : Abelian.Ext.comp ((Ext.addEquiv₀ (X := 𝟙_ X.Modules) (Y := F)).symm φ) (Ext.mk₀ g)
      (add_zero 0) = (Ext.addEquiv₀ (X := 𝟙_ X.Modules) (Y := G)).symm (φ ≫ g) :=
    Ext.mk₀_comp_mk₀ φ g
  rw [hmk, cohomologyZeroEquiv_cohomologyMap]
  simp only [extUnitZeroAddEquiv, unitHomTopAddEquiv, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply, AddEquiv.coe_mk]
  exact unitHomEquivTop_comp (M := F) (N := G) φ g

private noncomputable def extPostcompAddHom {X : Scheme.{u}} [HasExt.{u} X.Modules]
    {A B : X.Modules} {d n m : ℕ} (α : Ext.{u} A B d) (h : n + d = m) :
    Ext.{u} (𝟙_ X.Modules) A n →+ Ext.{u} (𝟙_ X.Modules) B m where
  toFun x := Abelian.Ext.comp x α h
  map_zero' := by simp
  map_add' x y := by simp

private noncomputable def extUnitOneAddEquiv (X : Scheme.{u}) [HasExt.{u} X.Modules]
    (F : X.Modules) : Ext.{u} (𝟙_ X.Modules) F 1 ≃+ Cohomology F 1 := by
  let S := injPresShortComplex X F
  have hS : S.ShortExact := injPresShortComplex_shortExact X F
  let postG := extPostcompAddHom (Ext.mk₀ S.g) (add_zero 0)
  let conn1 := extPostcompAddHom hS.extClass (zero_add 1)
  have hsurj₁ : Function.Surjective conn1 := fun y ↦
    Ext.covariant_sequence_exact₁ (𝟙_ X.Modules) hS y (Ext.eq_zero_of_injective _) (zero_add 1)
  have hker₁ : ∀ x, conn1 x = 0 ↔ x ∈ postG.range := fun x ↦
    ⟨fun hx ↦ Ext.covariant_sequence_exact₃ (𝟙_ X.Modules) hS x (zero_add 1) hx, fun ⟨y, hy⟩ ↦ by
      subst hy
      change Abelian.Ext.comp (Abelian.Ext.comp y (Ext.mk₀ S.g) (add_zero 0)) hS.extClass
        (zero_add 1) = 0
      rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]; simp⟩
  let δ₀ := cohomologyδ hS 0 1 rfl
  have hsurj₂ : Function.Surjective δ₀ :=
    cohomologyδ_surjective hS 0 1 rfl (subsingleton_cohomology_succ_of_isFlasque S.X₂ 0)
  let e₀ := extUnitZeroAddEquiv X S.X₃
  have hker_iff : ∀ x, conn1 x = 0 ↔ δ₀ (e₀ x) = 0 := fun x ↦ by
    rw [hker₁ x, exact_cohomologyMap_cohomologyδ hS 0 1 rfl (e₀ x)]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨extUnitZeroAddEquiv X S.X₂ y, by
      rw [← hy]; exact (extUnitZeroAddEquiv_postcomp S.g y).symm⟩, fun ⟨w, hw⟩ ↦
      ⟨(extUnitZeroAddEquiv X S.X₂).symm w, e₀.injective <|
        (extUnitZeroAddEquiv_postcomp S.g _).trans (by rw [AddEquiv.apply_symm_apply, hw])⟩⟩
  let q₁ := QuotientAddGroup.quotientKerEquivOfSurjective conn1 hsurj₁
  let q₂ := QuotientAddGroup.quotientKerEquivOfSurjective δ₀ hsurj₂
  refine q₁.symm.trans ((QuotientAddGroup.congr conn1.ker δ₀.ker e₀ ?_).trans q₂)
  ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker]
  exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ (hker_iff x).mp hx,
    fun hz ↦ ⟨e₀.symm z, (hker_iff (e₀.symm z)).mpr (by simpa using hz), e₀.apply_symm_apply z⟩⟩

private noncomputable def extUnitSuccAddEquiv {X : Scheme.{u}} [HasExt.{u} X.Modules]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [Injective S.X₂] (n : ℕ) :
    Ext.{u} (𝟙_ X.Modules) S.X₁ (n + 2) ≃+ Ext.{u} (𝟙_ X.Modules) S.X₃ (n + 1) := by
  let conn := extPostcompAddHom hS.extClass (rfl : (n + 1) + 1 = n + 2)
  have hsurj : Function.Surjective conn := fun y ↦
    Ext.covariant_sequence_exact₁ (𝟙_ X.Modules) hS y (Ext.eq_zero_of_injective _) rfl
  have hinj : Function.Injective conn := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨z, rfl⟩ :=
      Ext.covariant_sequence_exact₃ (𝟙_ X.Modules) hS x (rfl : (n + 1) + 1 = n + 2) hx
    rw [Ext.eq_zero_of_injective z]; simp
  exact (AddEquiv.ofBijective conn ⟨hinj, hsurj⟩).symm

/-- Canonical additive equivalence `Ext^n_{𝒪_X}(𝒪_X, F) ≃+ H^n(X, F)` in every degree `n : ℕ` on an
arbitrary scheme `X`, obtained by dimension shifting along injective presentations. -/
noncomputable def extUnitCohomologyAddEquiv (X : Scheme.{u}) [HasExt.{u} X.Modules] :
    (n : ℕ) → (F : X.Modules) → Ext.{u} (𝟙_ X.Modules) F n ≃+ Cohomology F n
  | 0, F => extUnitZeroAddEquiv X F
  | 1, F => extUnitOneAddEquiv X F
  | n + 2, F =>
      let S := injPresShortComplex X F
      have hS : S.ShortExact := injPresShortComplex_shortExact X F
      (extUnitSuccAddEquiv hS n).trans ((extUnitCohomologyAddEquiv X (n + 1) S.X₃).trans
        (AddEquiv.ofBijective (cohomologyδ hS (n + 1) (n + 2) rfl)
          (cohomologyδ_bijective hS (n + 1) (n + 2) rfl
            (subsingleton_cohomology_succ_of_isFlasque S.X₂ n)
            (subsingleton_cohomology_succ_of_isFlasque S.X₂ (n + 1)))))

/-- In degree `0`, `extUnitCohomologyAddEquiv` identifies `Ext^0_{𝒪_X}(𝒪_X, F)` with `H^0(X, F)`. -/
@[simp, grind =]
theorem extUnitCohomologyAddEquiv_zero_apply (X : Scheme.{u}) [HasExt.{u} X.Modules]
    (F : X.Modules) (e : Ext.{u} (𝟙_ X.Modules) F 0) :
    extUnitCohomologyAddEquiv X 0 F e =
      (cohomologyZeroEquiv F).symm
        (F.unitHomEquivTop ((Ext.homEquiv₀ : Ext.{u} (𝟙_ X.Modules) F 0 ≃ _) e)) := by
  rfl

private lemma subsingleton_ext_tilde_unit_succ (R : CommRingCat.{u}) [HasExt.{u} (Spec R).Modules]
    (N : (Spec R).Modules) [N.IsQuasicoherent] (r : ℕ) :
    Subsingleton (Ext.{u} ((tilde.functor R).obj (ModuleCat.of R R)) N (r + 1)) := by
  have _ : Subsingleton (Cohomology N (r + 1)) := subsingleton_cohomology_succ_of_isAffine N r
  have hSubUnit : Subsingleton (Ext.{u} (𝟙_ (Spec R).Modules) N (r + 1)) :=
    (extUnitCohomologyAddEquiv (Spec R) (r + 1) N).toEquiv.subsingleton
  let iso : (tilde.functor R).obj (ModuleCat.of R R) ≅ 𝟙_ (Spec R).Modules := tildeSelf (R := R)
  refine ⟨fun x y ↦ ?_⟩
  have hinj : Function.Injective
      (fun z : Ext.{u} ((tilde.functor R).obj (ModuleCat.of R R)) N (r + 1) ↦
        Abelian.Ext.comp (Ext.mk₀ iso.inv) z (zero_add (r + 1))) := fun z₁ z₂ h ↦ by
    have h' := congrArg (fun w ↦ Abelian.Ext.comp (Ext.mk₀ iso.hom) w (zero_add (r + 1))) h
    dsimp only at h'
    rw [← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add _) (zero_add _),
      ← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add _) (zero_add _),
      Ext.mk₀_comp_mk₀, iso.hom_inv_id, Ext.mk₀_id_comp, Ext.mk₀_id_comp] at h'
    exact h'
  exact hinj (hSubUnit.elim _ _)

private lemma subsingleton_ext_tilde_fin_succ (R : CommRingCat.{u}) [HasExt.{u} (Spec R).Modules]
    (N : (Spec R).Modules) [N.IsQuasicoherent] (m r : ℕ) :
    Subsingleton (Ext.{u} ((tilde.functor R).obj (ModuleCat.of R (Fin m → R))) N (r + 1)) := by
  induction m with
  | zero =>
    have hzero : IsZero ((tilde.functor R).obj (ModuleCat.of R (Fin 0 → R))) :=
      (tilde.functor R).map_isZero (ModuleCat.isZero_of_subsingleton _)
    refine ⟨fun x y ↦ ?_⟩
    have h0 : ∀ z : Ext.{u} ((tilde.functor R).obj (ModuleCat.of R (Fin 0 → R))) N (r + 1),
        z = 0 := fun z ↦ by
      rw [← Ext.mk₀_id_comp z, hzero.eq_of_src (𝟙 _) 0, Ext.mk₀_zero]; simp
    rw [h0 x, h0 y]
  | succ m ih =>
    let f : ModuleCat.of R R ⟶ ModuleCat.of R (Fin (m + 1) → R) :=
      ModuleCat.ofHom
        { toFun := fun a ↦ Fin.cons a 0
          map_add' := fun a b ↦ by funext i; refine Fin.cases ?_ ?_ i <;> simp
          map_smul' := fun c a ↦ by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    let g : ModuleCat.of R (Fin (m + 1) → R) ⟶ ModuleCat.of R (Fin m → R) :=
      ModuleCat.ofHom
        { toFun := fun v i ↦ v i.succ
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let S : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk f g (by ext i; simp [f, g]; rfl)
    have hmono : Mono f := (ModuleCat.mono_iff_injective f).mpr fun a b h ↦ by
      simpa [f] using congrFun h 0
    have hepi : Epi g := (ModuleCat.epi_iff_surjective g).mpr fun v ↦
      ⟨Fin.cons 0 v, by funext i; simp [g]⟩
    have hex : S.Exact := (ShortComplex.moduleCat_exact_iff S).mpr fun v hv ↦
      ⟨v 0, funext fun i ↦ Fin.cases (by simp [S, f])
        (fun j ↦ by have hj : v j.succ = 0 := congrFun hv j; simp [S, f, hj]) i⟩
    have hST : (S.map (tilde.functor R)).ShortExact :=
      (ShortComplex.ShortExact.mk' hex hmono hepi).map_of_exact (tilde.functor R)
    have hSub₁ : Subsingleton (Ext.{u} (S.map (tilde.functor R)).X₁ N (r + 1)) :=
      subsingleton_ext_tilde_unit_succ R N r
    refine ⟨fun x y ↦ ?_⟩
    suffices h0 : ∀ z : Ext.{u} ((tilde.functor R).obj (ModuleCat.of R (Fin (m + 1) → R))) N
        (r + 1), z = 0 by rw [h0 x, h0 y]
    intro z
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₂ hST N z (hSub₁.elim _ _)
    have hw0 : w = 0 := ih.elim w 0
    rw [← hw, hw0]; simp

/-- On an affine scheme `Spec R`, higher ambient `𝒪_{Spec R}`-module `Ext` from
`(tilde.functor R).obj P` to any quasi-coherent sheaf `N` vanishes in all positive degrees `r + 1`
whenever `P` is a finitely generated projective `R`-module. -/
theorem subsingleton_ext_tilde_projective_succ (R : CommRingCat.{u}) [HasExt.{u} (Spec R).Modules]
    (P : ModuleCat.{u} R) [Module.Finite R P] [Module.Projective R P]
    (N : (Spec R).Modules) [N.IsQuasicoherent] (r : ℕ) :
    Subsingleton (Ext.{u} ((tilde.functor R).obj P) N (r + 1)) := by
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R P
  let π : ModuleCat.of R (Fin m → R) ⟶ P := ModuleCat.ofHom f
  have _ : Epi π := (ModuleCat.epi_iff_surjective π).mpr hf
  let ι : P ⟶ ModuleCat.of R (Fin m → R) := Projective.factorThru (𝟙 P) π
  have hret : ι ≫ π = 𝟙 P := Projective.factorThru_comp (𝟙 P) π
  have hSubF := subsingleton_ext_tilde_fin_succ R N m r
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ z : Ext.{u} ((tilde.functor R).obj P) N (r + 1), z = 0 by rw [h0 x, h0 y]
  intro z
  have hid : (tilde.functor R).map ι ≫ (tilde.functor R).map π = 𝟙 ((tilde.functor R).obj P) := by
    rw [← (tilde.functor R).map_comp, hret, (tilde.functor R).map_id]
  have hmid : Abelian.Ext.comp (Ext.mk₀ ((tilde.functor R).map π)) z (zero_add (r + 1)) = 0 :=
    hSubF.elim _ 0
  calc
    z = Abelian.Ext.comp (Ext.mk₀ ((tilde.functor R).map ι))
        (Abelian.Ext.comp (Ext.mk₀ ((tilde.functor R).map π)) z (zero_add (r + 1)))
        (zero_add (r + 1)) := by
      rw [← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add _) (zero_add _), Ext.mk₀_comp_mk₀, hid,
        Ext.mk₀_id_comp]
    _ = 0 := by rw [hmid]; simp

private lemma subsingleton_hom_single_shift_of_neg {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (X Y : C) {n : ℤ} (hn : n < 0) :
    Subsingleton ((DerivedCategory.singleFunctor C 0).obj X ⟶
      ((DerivedCategory.singleFunctor C 0).obj Y)⟦n⟧) := by
  constructor; intro x y
  let eX := (DerivedCategory.singleFunctorIsoCompQ C 0).app X
  let eY := (shiftFunctor _ n).mapIso ((DerivedCategory.singleFunctorIsoCompQ C 0).app Y) ≪≫
    (DerivedCategory.Q.commShiftIso n).symm.app ((CochainComplex.singleFunctor C 0).obj Y)
  rw [← cancel_epi eX.inv, ← cancel_mono eY.hom]
  have _ : (((CochainComplex.singleFunctor C 0).obj Y)⟦n⟧).IsStrictlyGE (-n) :=
    CochainComplex.isStrictlyGE_shift _ 0 _ _ (by lia)
  exact (DerivedCategory.subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE _ _ 0 (-n) (by lia)).elim
    _ _

private lemma subsingleton_hom_single_shift_of_projective {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (P Y : C) [Projective P] {n : ℤ} (hn : 0 < n) :
    Subsingleton ((DerivedCategory.singleFunctor C 0).obj P ⟶
      ((DerivedCategory.singleFunctor C 0).obj Y)⟦n⟧) := by
  let e := ((DerivedCategory.singleFunctors C).shiftIso n (-n) 0 (add_neg_cancel n)).app Y
  refine ⟨fun f g ↦ ?_⟩
  have hf : f ≫ e.hom = 0 := DerivedCategory.singleFunctor_hom_eq_zero_of_projective (by lia) _
  have hg : g ≫ e.hom = 0 := DerivedCategory.singleFunctor_hom_eq_zero_of_projective (by lia) _
  exact (cancel_mono e.hom).mp (hf.trans hg.symm)

/-- Exact derived `tilde` from `DerivedCategory (ModuleCat R)` to `DerivedCategory (Spec R).Modules`
induces bijections on all shifted `Hom` groups out of a finitely generated projective `R`-module `P`
into an arbitrary `R`-module `M`. -/
theorem tildeDerived_isShiftedHomBijective_of_finiteProjective (R : CommRingCat.{u})
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (Spec R).Modules]
    (P M : ModuleCat.{u} R) [Module.Finite R P] [Module.Projective R P] :
    (tilde.functor R).mapDerivedCategory.IsShiftedHomBijective
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj P)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) := by
  rw [Functor.isShiftedHomBijective_iff]
  intro n
  let F := tilde.functor R
  let S₁ := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0
  let S₂ := DerivedCategory.singleFunctor (Spec R).Modules 0
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have _ : Subsingleton (S₁.obj P ⟶ (S₁.obj M)⟦n⟧) := subsingleton_hom_single_shift_of_neg P M hn
    have _ : Subsingleton (S₂.obj (F.obj P) ⟶ (S₂.obj (F.obj M))⟦n⟧) :=
      subsingleton_hom_single_shift_of_neg (F.obj P) (F.obj M) hn
    let eP : F.mapDerivedCategory.obj (S₁.obj P) ≅ S₂.obj (F.obj P) :=
      (F.mapDerivedCategorySingleFunctor 0).app P
    let eM : (F.mapDerivedCategory.obj (S₁.obj M))⟦n⟧ ≅ (S₂.obj (F.obj M))⟦n⟧ :=
      (shiftFunctor _ n).mapIso ((F.mapDerivedCategorySingleFunctor 0).app M)
    have _ : Subsingleton (F.mapDerivedCategory.obj (S₁.obj P) ⟶
        (F.mapDerivedCategory.obj (S₁.obj M))⟦n⟧) :=
      (Iso.homCongr eP eM).subsingleton
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  · have hffF : F.FullyFaithful := (tilde.adjunction (R := R)).fullyFaithfulLOfIsIsoUnit
    let eP : F.mapDerivedCategory.obj (S₁.obj P) ≅ S₂.obj (F.obj P) :=
      (F.mapDerivedCategorySingleFunctor 0).app P
    let eM : (F.mapDerivedCategory.obj (S₁.obj M))⟦(0 : ℤ)⟧ ≅ S₂.obj (F.obj M) :=
      (shiftFunctorZero (DerivedCategory (Spec R).Modules) ℤ).app _ ≪≫
        (F.mapDerivedCategorySingleFunctor 0).app M
    have hcomp : ∀ g : P ⟶ M,
        F.mapDerivedCategory.shiftedHomMap (S₁.obj P) (S₁.obj M) 0
          (S₁.map g ≫ (shiftFunctorZero _ ℤ).inv.app (S₁.obj M)) =
          eP.hom ≫ S₂.map (F.map g) ≫ eM.inv := fun g ↦ by
      simp only [Functor.shiftedHomMap_apply, Functor.map_comp, Category.assoc]
      have hcomm0 : F.mapDerivedCategory.map ((shiftFunctorZero _ ℤ).inv.app (S₁.obj M)) ≫
          (F.mapDerivedCategory.commShiftIso (0 : ℤ)).hom.app (S₁.obj M) =
          (shiftFunctorZero _ ℤ).inv.app (F.mapDerivedCategory.obj (S₁.obj M)) := by
        rw [F.mapDerivedCategory.commShiftIso_zero ℤ]
        dsimp [Functor.CommShift.isoZero]
        have hid : ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} R)) ℤ).inv.app (S₁.obj M)) ≫
            ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} R)) ℤ).hom.app (S₁.obj M)) =
            𝟙 (S₁.obj M) := Iso.inv_hom_id_app _ _
        rw [← Functor.map_comp_assoc, hid, F.mapDerivedCategory.map_id]
        simp only [Category.id_comp]
      have hnat : F.mapDerivedCategory.map (S₁.map g) =
          eP.hom ≫ S₂.map (F.map g) ≫ ((F.mapDerivedCategorySingleFunctor 0).app M).inv :=
        (NatIso.naturality_2 (F.mapDerivedCategorySingleFunctor 0) g).symm
      rw [hcomm0, hnat]
      simp [eM, Category.assoc]
    have hS₁ : Function.Bijective (fun g : P ⟶ M ↦
        S₁.map g ≫ (shiftFunctorZero _ ℤ).inv.app (S₁.obj M)) := by
      convert ((Iso.homCongr (Iso.refl (S₁.obj P))
          ((shiftFunctorZero _ ℤ).symm.app (S₁.obj M))).bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful S₁).map_bijective (X := P) (Y := M))) using 1
      ext g; simp
    have hS₂ : Function.Bijective (fun g : P ⟶ M ↦ eP.hom ≫ S₂.map (F.map g) ≫ eM.inv) :=
      ((Iso.homCongr eP.symm eM.symm).bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful S₂).map_bijective
          (X := F.obj P) (Y := F.obj M))).comp
        (hffF.map_bijective (X := P) (Y := M))
    exact (Function.Bijective.of_comp_iff _ hS₁).mp (by convert hS₂ using 1; ext g; exact hcomp g)
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, n = (r + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
    subst hr
    have _ : Projective P := ModuleCat.projective_of_categoryTheory_projective P
    have _ : Subsingleton (S₁.obj P ⟶ (S₁.obj M)⟦((r + 1 : ℕ) : ℤ)⟧) :=
      subsingleton_hom_single_shift_of_projective P M (by positivity)
    have _ : Subsingleton (Ext.{u} (F.obj P) (F.obj M) (r + 1)) :=
      subsingleton_ext_tilde_projective_succ R P (F.obj M) r
    have _ : Subsingleton (S₂.obj (F.obj P) ⟶ (S₂.obj (F.obj M))⟦((r + 1 : ℕ) : ℤ)⟧) :=
      (Ext.homEquiv (X := F.obj P) (Y := F.obj M) (n := r + 1)).symm.subsingleton
    let eP : F.mapDerivedCategory.obj (S₁.obj P) ≅ S₂.obj (F.obj P) :=
      (F.mapDerivedCategorySingleFunctor 0).app P
    let eM : (F.mapDerivedCategory.obj (S₁.obj M))⟦((r + 1 : ℕ) : ℤ)⟧ ≅
        (S₂.obj (F.obj M))⟦((r + 1 : ℕ) : ℤ)⟧ :=
      (shiftFunctor _ ((r + 1 : ℕ) : ℤ)).mapIso ((F.mapDerivedCategorySingleFunctor 0).app M)
    have _ : Subsingleton (F.mapDerivedCategory.obj (S₁.obj P) ⟶
        (F.mapDerivedCategory.obj (S₁.obj M))⟦((r + 1 : ℕ) : ℤ)⟧) :=
      (Iso.homCongr eP eM).subsingleton
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

private lemma prop_Q_obj_of_bounded {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (W : ObjectProperty (DerivedCategory C)) [W.IsTriangulated] [W.IsClosedUnderIsomorphisms]
    (K : CochainComplex C ℤ) (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hK : ∀ n : ℤ, W ((DerivedCategory.singleFunctor C 0).obj (K.X n))) :
    W (DerivedCategory.Q.obj K) := by
  have hBdd : _root_.CochainComplex.bounded C K :=
    (_root_.CochainComplex.bounded_iff C K).2 ⟨a, b, inferInstance, inferInstance⟩
  let Φ : TauCeti.HomotopyCategory.Bounded C ⥤ DerivedCategory C :=
    TauCeti.HomotopyCategory.Bounded.ι C ⋙ DerivedCategory.Qh
  have hQuot : W (Φ.obj ((TauCeti.HomotopyCategory.Bounded.quotient C).obj ⟨K, hBdd⟩)) :=
    TauCeti.HomotopyCategory.Bounded.prop_quotient_obj (W.inverseImage Φ) ⟨K, hBdd⟩ fun n ↦
      W.prop_of_iso (DerivedCategory.Qh.mapIso
          ((TauCeti.HomotopyCategory.Bounded.singleFunctorCompιIso C 0).app (K.X n)) ≪≫
        (DerivedCategory.singleFunctorIsoCompQh C 0).symm.app (K.X n)).symm (hK n)
  let eIso : Φ.obj ((TauCeti.HomotopyCategory.Bounded.quotient C).obj ⟨K, hBdd⟩) ≅
      DerivedCategory.Q.obj K :=
    DerivedCategory.Qh.mapIso
        ((TauCeti.HomotopyCategory.Bounded.quotientCompιIso C).app ⟨K, hBdd⟩) ≪≫
      (DerivedCategory.quotientCompQhIso C).app K
  exact W.prop_of_iso eIso hQuot

private noncomputable def tildeComplexIsoOfQuasicoherent {R : CommRingCat.{u}}
    (P : CochainComplex (Spec R).Modules ℤ) (hqc : ∀ n : ℤ, (P.X n).IsQuasicoherent) :
    ((tilde.functor R).mapHomologicalComplex (.up ℤ)).obj
        ((moduleSpecΓFunctor.mapHomologicalComplex (.up ℤ)).obj P) ≅ P :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ @asIso _ _ _ _ (P.X i).fromTildeΓ
      (by have := hqc i; exact isIso_fromTildeΓ_of_isQuasicoherent (P.X i)))
    (fun i j _ ↦ ((tilde.adjunction (R := R)).counit.naturality (P.d i j)).symm)

/-- **Affine chain-level lifting between strictly perfect complexes**: on `Spec R`, every morphism
`α : Q.obj P ⟶ Q.obj Q` in `DerivedCategory (Spec R).Modules` between strictly perfect cochain
complexes lifts to an actual cochain map `φ : P ⟶ Q` with `DerivedCategory.Q.map φ = α`. -/
theorem exists_hom_Q_map_eq_of_isStrictlyPerfect_spec (R : CommRingCat.{u})
    [HasDerivedCategory.{w} (Spec R).Modules]
    {P Q : CochainComplex (Spec R).Modules ℤ}
    (hP : IsStrictlyPerfect (Spec R) P) (hQ : IsStrictlyPerfect (Spec R) Q)
    (α : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj Q) :
    ∃ φ : P ⟶ Q, DerivedCategory.Q.map φ = α := by
  let _ : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  let F := tilde.functor R
  let ΓF := moduleSpecΓFunctor (R := R)
  have _ : ΓF.IsRightAdjoint := (tilde.adjunction (R := R)).isRightAdjoint
  have _ : ΓF.Additive := ΓF.additive_of_preserves_binary_products
  let P₀ : CochainComplex (ModuleCat.{u} R) ℤ := (ΓF.mapHomologicalComplex (.up ℤ)).obj P
  let Q₀ : CochainComplex (ModuleCat.{u} R) ℤ := (ΓF.mapHomologicalComplex (.up ℤ)).obj Q
  let eP : (F.mapHomologicalComplex (.up ℤ)).obj P₀ ≅ P :=
    tildeComplexIsoOfQuasicoherent P hP.isQuasicoherent_X
  let eQ : (F.mapHomologicalComplex (.up ℤ)).obj Q₀ ≅ Q :=
    tildeComplexIsoOfQuasicoherent Q hQ.isQuasicoherent_X
  obtain ⟨a₁, b₁, _, _, hPfree⟩ := hP
  obtain ⟨a₂, b₂, _, _, _⟩ := hQ
  have _ : P₀.IsStrictlyGE a₁ := (CochainComplex.isStrictlyGE_iff _ a₁).2 fun i hi ↦
    ΓF.map_isZero (P.isZero_of_isStrictlyGE a₁ i hi)
  have _ : P₀.IsStrictlyLE b₁ := (CochainComplex.isStrictlyLE_iff _ b₁).2 fun i hi ↦
    ΓF.map_isZero (P.isZero_of_isStrictlyLE b₁ i hi)
  have _ : Q₀.IsStrictlyGE a₂ := (CochainComplex.isStrictlyGE_iff _ a₂).2 fun i hi ↦
    ΓF.map_isZero (Q.isZero_of_isStrictlyGE a₂ i hi)
  have _ : Q₀.IsStrictlyLE b₂ := (CochainComplex.isStrictlyLE_iff _ b₂).2 fun i hi ↦
    ΓF.map_isZero (Q.isZero_of_isStrictlyLE b₂ i hi)
  have hPfin : ∀ n : ℤ, Module.Finite R (P₀.X n) ∧ Module.Projective R (P₀.X n) := fun n ↦ by
    have := (hPfree n).1; have := (hPfree n).2
    exact FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨P.X n, hPfree n⟩
  have _ : ∀ n : ℤ, Projective (P₀.X n) := fun n ↦
    @ModuleCat.projective_of_categoryTheory_projective R _ (P₀.X n) (hPfin n).2
  have _ : P₀.IsKProjective := CochainComplex.isKProjective_of_projective P₀ b₁
  let GenP : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
    fun X ↦ ∃ N : ModuleCat.{u} R, Module.Finite R N ∧ Module.Projective R N ∧
      Nonempty (X ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)
  let GenM : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
    fun X ↦ ∃ N : ModuleCat.{u} R,
      Nonempty (X ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)
  have _ : GenP.Nonempty := ⟨⟨(DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R PUnit),
    ModuleCat.of R PUnit, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩⟩
  have _ : GenM.Nonempty := ⟨⟨(DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R PUnit),
    ModuleCat.of R PUnit, ⟨Iso.refl _⟩⟩⟩
  have hGenBij : ∀ X Y, GenP X → GenM Y → F.mapDerivedCategory.IsShiftedHomBijective X Y := by
    rintro X Y ⟨N₁, hF₁, hPr₁, ⟨e₁⟩⟩ ⟨N₂, ⟨e₂⟩⟩
    have hL : F.mapDerivedCategory.IsShiftedHomBijective X
        ((DerivedCategory.singleFunctor _ 0).obj N₂) :=
      (F.mapDerivedCategory.prop_leftShiftedHomBijectiveLocus_iff _ _).mp <|
        (F.mapDerivedCategory.leftShiftedHomBijectiveLocus _).prop_of_iso e₁.symm <|
          (F.mapDerivedCategory.prop_leftShiftedHomBijectiveLocus_iff _ _).mpr
            (tildeDerived_isShiftedHomBijective_of_finiteProjective R N₁ N₂)
    exact (F.mapDerivedCategory.prop_rightShiftedHomBijectiveLocus_iff _ _).mp <|
      (F.mapDerivedCategory.rightShiftedHomBijectiveLocus X).prop_of_iso e₂.symm <|
        (F.mapDerivedCategory.prop_rightShiftedHomBijectiveLocus_iff _ _).mpr hL
  have hP₀_mem : GenP.triangEnvelope (DerivedCategory.Q.obj P₀) :=
    prop_Q_obj_of_bounded GenP.triangEnvelope P₀ a₁ b₁ fun n ↦
      GenP.le_triangEnvelope _ ⟨P₀.X n, (hPfin n).1, (hPfin n).2, ⟨Iso.refl _⟩⟩
  have hQ₀_mem : GenM.triangEnvelope (DerivedCategory.Q.obj Q₀) :=
    prop_Q_obj_of_bounded GenM.triangEnvelope Q₀ a₂ b₂ fun n ↦
      GenM.le_triangEnvelope _ ⟨Q₀.X n, ⟨Iso.refl _⟩⟩
  have hBij : Function.Bijective
      (F.mapDerivedCategory.map : (DerivedCategory.Q.obj P₀ ⟶ DerivedCategory.Q.obj Q₀) → _) :=
    (Functor.isShiftedHomBijective_of_triangEnvelope F.mapDerivedCategory hGenBij hP₀_mem
      hQ₀_mem).map_bijective
  let iP : F.mapDerivedCategory.obj (DerivedCategory.Q.obj P₀) ≅ DerivedCategory.Q.obj P :=
    F.mapDerivedCategoryFactors.app P₀ ≪≫ DerivedCategory.Q.mapIso eP
  let iQ : F.mapDerivedCategory.obj (DerivedCategory.Q.obj Q₀) ≅ DerivedCategory.Q.obj Q :=
    F.mapDerivedCategoryFactors.app Q₀ ≪≫ DerivedCategory.Q.mapIso eQ
  obtain ⟨α₀, hα₀⟩ := hBij.surjective (iP.hom ≫ α ≫ iQ.inv)
  let cIso := DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)
  obtain ⟨φ_h, hφ_h⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective P₀
      ((HomotopyCategory.quotient _ _).obj Q₀)).surjective
      (cIso.hom.app P₀ ≫ α₀ ≫ cIso.inv.app Q₀)
  obtain ⟨φ₀, rfl⟩ := (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).map_surjective φ_h
  have hQφ₀ : DerivedCategory.Q.map φ₀ = α₀ := by
    apply (cancel_epi (cIso.hom.app P₀)).mp
    have hnat := (cIso.hom.naturality φ₀).symm
    dsimp [Functor.comp_map] at hnat
    rw [hnat, hφ_h]
    simp only [Category.assoc, cIso.inv_hom_id_app Q₀, Category.comp_id]
  refine ⟨eP.inv ≫ (F.mapHomologicalComplex (.up ℤ)).map φ₀ ≫ eQ.hom, ?_⟩
  have hfac := F.mapDerivedCategoryFactors.hom.naturality φ₀
  dsimp [Functor.comp_map] at hfac
  rw [hQφ₀, hα₀] at hfac
  simp only [Functor.map_comp, iP, iQ, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Category.assoc] at hfac ⊢
  simpa [Category.assoc] using congrArg (fun k ↦ DerivedCategory.Q.map eP.inv ≫
    (F.mapDerivedCategoryFactors.inv.app P₀ ≫ k) ≫ DerivedCategory.Q.map eQ.hom) hfac.symm

private lemma restrict_strictlyPerfect_of_le {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {E : DerivedCategory X.Modules} {U V : X.Opens} (hVU : V ≤ U)
    [HasDerivedCategory U.toScheme.Modules] [HasDerivedCategory V.toScheme.Modules]
    {P : CochainComplex U.toScheme.Modules ℤ} (hP : IsStrictlyPerfect U.toScheme P)
    (e : ((restrictFunctor U.ι).mapDerivedCategory.obj E) ≅ DerivedCategory.Q.obj P) :
    ∃ Q : CochainComplex V.toScheme.Modules ℤ, IsStrictlyPerfect V.toScheme Q ∧
      Nonempty (((restrictFunctor V.ι).mapDerivedCategory.obj E) ≅ DerivedCategory.Q.obj Q) := by
  let inc : V.toScheme ⟶ U.toScheme := X.homOfLE hVU
  have ecomp := NatIso.mapDerivedCategory
      ((restrictFunctorCongr (X.homOfLE_ι hVU).symm) ≪≫ (restrictFunctorComp inc U.ι)) ≪≫
    (Functor.mapDerivedCategoryCompIso (restrictFunctor U.ι) (restrictFunctor inc)).symm
  exact ⟨((restrictFunctor inc).mapHomologicalComplex (.up ℤ)).obj P, hP.restrictFunctor inc,
    ⟨ecomp.app E ≪≫ (restrictFunctor inc).mapDerivedCategory.mapIso e ≪≫
      (restrictFunctor inc).mapDerivedCategoryFactors.app P⟩⟩

private theorem derivedPerfect_obj₃_of_distTriang {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang (DerivedCategory X.Modules))
    (h₁ : derivedPerfect X T.obj₁) (h₂ : derivedPerfect X T.obj₂) :
    derivedPerfect X T.obj₃ := by
  choose U₁ hx₁ P₁ hP₁ he₁ using h₁
  choose U₂ hx₂ P₂ hP₂ he₂ using h₂
  choose V hVaff hxV hVle using fun x ↦
    exists_isAffineOpen_mem_and_subset (show x ∈ U₁ x ⊓ U₂ x from ⟨hx₁ x, hx₂ x⟩)
  have hcov : ⨆ x : X, V x = ⊤ := eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxV x⟩
  refine derivedPerfect_of_distTriang_of_iSup_eq_top V hcov hT fun x ↦ ?_
  let _ : HasDerivedCategory (U₁ x).toScheme.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory (U₂ x).toScheme.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory (V x).toScheme.Modules := HasDerivedCategory.standard _
  obtain ⟨eU₁⟩ := he₁ x; obtain ⟨eU₂⟩ := he₂ x
  obtain ⟨Q₁, hQ₁, ⟨eV₁⟩⟩ :=
    restrict_strictlyPerfect_of_le ((hVle x).trans inf_le_left) (hP₁ x) eU₁
  obtain ⟨Q₂, hQ₂, ⟨eV₂⟩⟩ :=
    restrict_strictlyPerfect_of_le ((hVle x).trans inf_le_right) (hP₂ x) eU₂
  have _ : IsAffine (V x).toScheme := hVaff x
  let R := Γ((V x).toScheme, ⊤)
  let _ : HasDerivedCategory (Spec R).Modules := HasDerivedCategory.standard _
  let eSpec : (V x).toScheme ≅ Spec R := (V x).toScheme.isoSpec
  let Q₁' := ((restrictFunctor eSpec.inv).mapHomologicalComplex (.up ℤ)).obj Q₁
  let Q₂' := ((restrictFunctor eSpec.inv).mapHomologicalComplex (.up ℤ)).obj Q₂
  let β : DerivedCategory.Q.obj Q₁ ⟶ DerivedCategory.Q.obj Q₂ :=
    eV₁.inv ≫ (restrictFunctor (V x).ι).mapDerivedCategory.map T.mor₁ ≫ eV₂.hom
  let β' : DerivedCategory.Q.obj Q₁' ⟶ DerivedCategory.Q.obj Q₂' :=
    ((restrictFunctor eSpec.inv).mapDerivedCategoryFactors.inv.app Q₁) ≫
      (restrictFunctor eSpec.inv).mapDerivedCategory.map β ≫
      ((restrictFunctor eSpec.inv).mapDerivedCategoryFactors.hom.app Q₂)
  obtain ⟨φ', hφ'⟩ := exists_hom_Q_map_eq_of_isStrictlyPerfect_spec R
    (hQ₁.restrictFunctor eSpec.inv) (hQ₂.restrictFunctor eSpec.inv) β'
  let dIso : (restrictFunctor eSpec.inv).mapDerivedCategory ⋙
      (restrictFunctor eSpec.hom).mapDerivedCategory ≅ 𝟭 _ :=
    Functor.mapDerivedCategoryCompIso (restrictFunctor eSpec.inv) (restrictFunctor eSpec.hom) ≪≫
      NatIso.mapDerivedCategory (restrictFunctorInvCompHomIso eSpec) ≪≫
      Functor.mapDerivedCategoryIdIso _
  let P_V := ((restrictFunctor eSpec.hom).mapHomologicalComplex (.up ℤ)).obj Q₁'
  let Q_V := ((restrictFunctor eSpec.hom).mapHomologicalComplex (.up ℤ)).obj Q₂'
  let e₁' := eV₁ ≪≫ dIso.symm.app (DerivedCategory.Q.obj Q₁) ≪≫
    (restrictFunctor eSpec.hom).mapDerivedCategory.mapIso
      ((restrictFunctor eSpec.inv).mapDerivedCategoryFactors.app Q₁) ≪≫
    (restrictFunctor eSpec.hom).mapDerivedCategoryFactors.app Q₁'
  let e₂' := eV₂ ≪≫ dIso.symm.app (DerivedCategory.Q.obj Q₂) ≪≫
    (restrictFunctor eSpec.hom).mapDerivedCategory.mapIso
      ((restrictFunctor eSpec.inv).mapDerivedCategoryFactors.app Q₂) ≪≫
    (restrictFunctor eSpec.hom).mapDerivedCategoryFactors.app Q₂'
  refine ⟨P_V, Q_V, ((restrictFunctor eSpec.hom).mapHomologicalComplex (.up ℤ)).map φ',
    (hQ₁.restrictFunctor eSpec.inv).restrictFunctor eSpec.hom,
    (hQ₂.restrictFunctor eSpec.inv).restrictFunctor eSpec.hom, e₁', e₂', ?_⟩
  let fac_hom := (restrictFunctor eSpec.hom).mapDerivedCategoryFactors
  let fac_inv := (restrictFunctor eSpec.inv).mapDerivedCategoryFactors
  let G_hom := (restrictFunctor eSpec.hom).mapDerivedCategory
  have hnat_φ' := fac_hom.hom.naturality φ'
  dsimp [Functor.comp_map] at hnat_φ'
  rw [hφ'] at hnat_φ'
  have hnat_d := dIso.inv.naturality β
  dsimp [Functor.comp_map] at hnat_d
  have hβ'_simp : fac_inv.hom.app Q₁ ≫ β' =
      (restrictFunctor eSpec.inv).mapDerivedCategory.map β ≫ fac_inv.hom.app Q₂ := by
    dsimp only [β', fac_inv]
    rw [Iso.hom_inv_id_app_assoc]
  calc (restrictFunctor (V x).ι).mapDerivedCategory.map T.mor₁ ≫ e₂'.hom
      = eV₁.hom ≫ (β ≫ dIso.inv.app (DerivedCategory.Q.obj Q₂)) ≫
          G_hom.map (fac_inv.hom.app Q₂) ≫ fac_hom.hom.app Q₂' := by
        simp only [e₂', β, fac_hom, fac_inv, G_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
          Functor.mapIso_hom, Category.assoc, eV₁.hom_inv_id_assoc]
    _ = eV₁.hom ≫ dIso.inv.app (DerivedCategory.Q.obj Q₁) ≫
          (G_hom.map ((restrictFunctor eSpec.inv).mapDerivedCategory.map β) ≫
            G_hom.map (fac_inv.hom.app Q₂)) ≫ fac_hom.hom.app Q₂' := by
        rw [hnat_d]; simp only [G_hom, Category.assoc]
    _ = eV₁.hom ≫ dIso.inv.app (DerivedCategory.Q.obj Q₁) ≫
          G_hom.map (fac_inv.hom.app Q₁) ≫ (G_hom.map β' ≫ fac_hom.hom.app Q₂') := by
        rw [← G_hom.map_comp, ← hβ'_simp, G_hom.map_comp]; simp only [Category.assoc]
    _ = e₁'.hom ≫ DerivedCategory.Q.map
          (((restrictFunctor eSpec.hom).mapHomologicalComplex (.up ℤ)).map φ') := by
        dsimp only [G_hom, Q₁', Q₂'] at hnat_φ' ⊢
        rw [hnat_φ']
        simp only [e₁', fac_hom, fac_inv, Q₁', Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
          Functor.mapIso_hom, Category.assoc]

/-- `derivedPerfect X` (`Perf(X)`) is closed under extensions (`IsTriangulatedClosed₂`) in
`DerivedCategory X.Modules` on every scheme `X`. -/
instance instIsTriangulatedClosed₂DerivedPerfect (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] : (derivedPerfect X).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦
    derivedPerfect_obj₃_of_distTriang (inv_rot_of_distTriang T hT)
      ((derivedPerfect_shift_iff T.obj₃ (-1 : ℤ)).mpr h₃) h₁

/-- **Unconditional triangulatedness of `Perf(X)`**: for any scheme `X : Scheme.{u}` (with no
Noetherian, quasi-compactness, or separatedness hypotheses), `derivedPerfect X` is a triangulated
subcategory of `DerivedCategory X.Modules`. -/
instance instIsTriangulatedDerivedPerfect (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] :
    (derivedPerfect X).IsTriangulated where

end UnitExtAndPerfTriangulated

end AlgebraicGeometry.Scheme.Modules

/-! ### 2. `Dᵇ_coh(X)`, `Perf(X)`, heart equivalence, and Oka / quasi-compact comparisons -/

namespace AlgebraicGeometry.Scheme

/-- The scheme-level bounded coherent derived category `Dᵇ_coh(X)`, realized as the strictly full
triangulated subcategory `(Modules.derivedCoherentBounded X).FullSubcategory` of
`DerivedCategory X.Modules`. -/
abbrev BoundedDerivedCoh (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] : Type _ :=
  (Modules.derivedCoherentBounded X).FullSubcategory

/-- The scheme-level category of perfect complexes `Perf(X)`, realized as the strictly full
triangulated subcategory `(Modules.derivedPerfect X).FullSubcategory` of
`DerivedCategory X.Modules`. -/
abbrev PerfComplexCat (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] : Type _ :=
  (Modules.derivedPerfect X).FullSubcategory

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Modules

section BoundedCohAndPerfComparison

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- `derivedCoherent X` (`D_coh(X)`) is thick (`IsStableUnderRetracts`) on every scheme `X`. -/
instance instIsStableUnderRetractsDerivedCoherent :
    (derivedCoherent X).IsStableUnderRetracts :=
  DerivedCategory.instIsStableUnderRetractsCohomological (isCoherent X)

/-- `derivedCoherentBounded X` (`Dᵇ_coh(X)`) is thick (`IsStableUnderRetracts`) on every scheme
`X`. -/
instance instIsStableUnderRetractsDerivedCoherentBounded :
    (derivedCoherentBounded X).IsStableUnderRetracts :=
  DerivedCategory.instIsStableUnderRetractsCohomologicalBounded (isCoherent X)

private lemma single_mem_derivedCoherentBounded_heart (F : CoherentSheaf X) :
    ((derivedCoherentBounded X).tStructure DerivedCategory.TStructure.t).heart
      (((derivedCoherentBounded X).lift
        ((isCoherent X).ι ⋙ DerivedCategory.singleFunctor X.Modules 0)
        (fun E ↦ DerivedCategory.cohomologicalBounded_singleFunctor_obj (isCoherent X) 0
          E.property)).obj F) := by
  rw [CategoryTheory.Triangulated.TStructure.mem_heart_iff,
    (derivedCoherentBounded X).tStructure_isLE_iff DerivedCategory.TStructure.t,
    (derivedCoherentBounded X).tStructure_isGE_iff DerivedCategory.TStructure.t]
  exact ⟨inferInstanceAs (DerivedCategory.IsLE ((DerivedCategory.singleFunctor _ 0).obj F.obj) 0),
    inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ 0).obj F.obj) 0)⟩

/-- Canonical functor embedding `CoherentSheaf X` (`Coh(X)`) into the heart of the induced
`t`-structure on `X.BoundedDerivedCoh` (`Dᵇ_coh(X)`). -/
noncomputable def toDerivedCoherentBoundedHeart :
    CoherentSheaf X ⥤
      ((derivedCoherentBounded X).tStructure DerivedCategory.TStructure.t).heart.FullSubcategory :=
  (((derivedCoherentBounded X).tStructure DerivedCategory.TStructure.t).heart).lift
    ((derivedCoherentBounded X).lift
      ((isCoherent X).ι ⋙ DerivedCategory.singleFunctor X.Modules 0)
      (fun F ↦ DerivedCategory.cohomologicalBounded_singleFunctor_obj (isCoherent X) 0 F.property))
    (single_mem_derivedCoherentBounded_heart X)

private noncomputable instance instIsEquivalenceToDerivedCoherentBoundedHeart :
    (toDerivedCoherentBoundedHeart X).IsEquivalence := by
  let tB := (derivedCoherentBounded X).tStructure DerivedCategory.TStructure.t
  let F := toDerivedCoherentBoundedHeart X
  have hF : F ⋙ (tB.heart.ι ⋙ (derivedCoherentBounded X).ι) =
      (isCoherent X).ι ⋙ DerivedCategory.singleFunctor X.Modules 0 := rfl
  have _ : (F ⋙ (tB.heart.ι ⋙ (derivedCoherentBounded X).ι)).Faithful := by
    rw [hF]; infer_instance
  have _ : (F ⋙ (tB.heart.ι ⋙ (derivedCoherentBounded X).ι)).Full := by
    rw [hF]; infer_instance
  have _ : F.Faithful := Functor.Faithful.of_comp F (tB.heart.ι ⋙ (derivedCoherentBounded X).ι)
  have _ : F.Full := Functor.Full.of_comp_faithful F (tB.heart.ι ⋙ (derivedCoherentBounded X).ι)
  have _ : F.EssSurj := ⟨fun K ↦ by
    have _ : DerivedCategory.IsLE K.obj.obj 0 :=
      ((derivedCoherentBounded X).tStructure_isLE_iff DerivedCategory.TStructure.t K.obj 0).1
        ⟨K.property.1⟩
    have _ : DerivedCategory.IsGE K.obj.obj 0 :=
      ((derivedCoherentBounded X).tStructure_isGE_iff DerivedCategory.TStructure.t K.obj 0).1
        ⟨K.property.2⟩
    obtain ⟨Y, ⟨eY⟩⟩ :=
      DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K.obj.obj 0
    have hCohY : isCoherent X Y := (isCoherent X).prop_of_iso
      ((DerivedCategory.homologyFunctor X.Modules 0).mapIso eY ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app Y)
      (K.obj.property.1 0)
    exact ⟨⟨Y, hCohY⟩, ⟨tB.heart.isoMk ((derivedCoherentBounded X).isoMk eY.symm)⟩⟩⟩
  exact {}

/-- **Heart of `Dᵇ_coh(X)`**: the heart of the canonical `t`-structure on `X.BoundedDerivedCoh` is
canonically equivalent to the abelian category `CoherentSheaf X` (`Coh(X)`). -/
noncomputable def derivedCoherentBoundedHeartEquiv :
    CoherentSheaf X ≌
      ((derivedCoherentBounded X).tStructure DerivedCategory.TStructure.t).heart.FullSubcategory :=
  (toDerivedCoherentBoundedHeart X).asEquivalence

/-- On an Oka-coherent scheme `X` (in particular any locally Noetherian scheme),
`derivedCoherentBounded X` coincides with `derivedFinitePresentationBounded X`. -/
theorem derivedCoherentBounded_eq_derivedFinitePresentationBounded [X.IsOkaCoherent] :
    derivedCoherentBounded X = derivedFinitePresentationBounded X := by
  have hEq : isCoherent X = SheafOfModules.isFinitePresentation X.ringCatSheaf := by
    ext M; exact (isCoherent_apply M).trans (isCoherent_iff_isFinitePresentation M)
  rw [derivedCoherentBounded_def, derivedFinitePresentationBounded_def, hEq]

/-- On an Oka-coherent scheme `X`, `X.BoundedDerivedCoh` is canonically equivalent to
`(derivedFinitePresentationBounded X).FullSubcategory`. -/
@[expose] noncomputable def boundedDerivedCohEquivFinitePresentation [X.IsOkaCoherent] :
    X.BoundedDerivedCoh ≌ (derivedFinitePresentationBounded X).FullSubcategory where
  functor := (derivedFinitePresentationBounded X).lift (derivedCoherentBounded X).ι
    (fun E ↦ derivedCoherentBounded_eq_derivedFinitePresentationBounded X ▸ E.property)
  inverse := (derivedCoherentBounded X).lift (derivedFinitePresentationBounded X).ι
    (fun E ↦ (derivedCoherentBounded_eq_derivedFinitePresentationBounded X).symm ▸ E.property)
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Cohomologically bounded locally perfect complexes `Perf(X) ⊓ Dᵇ(X)` on an arbitrary scheme `X`
(agreeing unconditionally with `derivedPerfect X` when `X` is quasi-compact). -/
@[expose] def derivedPerfectBounded : ObjectProperty (DerivedCategory X.Modules) :=
  derivedPerfect X ⊓ DerivedCategory.TStructure.t.bounded

/-- Definitional unfolding of `derivedPerfectBounded`. -/
theorem derivedPerfectBounded_def :
    derivedPerfectBounded X = derivedPerfect X ⊓ DerivedCategory.TStructure.t.bounded :=
  rfl

/-- Characterization of `derivedPerfectBounded X`. -/
@[simp, grind =]
theorem derivedPerfectBounded_iff (E : DerivedCategory X.Modules) :
    derivedPerfectBounded X E ↔ derivedPerfect X E ∧ DerivedCategory.TStructure.t.bounded E :=
  Iff.rfl

/-- `derivedPerfectBounded X` is closed under isomorphisms in `DerivedCategory X.Modules`. -/
instance instIsClosedUnderIsomorphismsDerivedPerfectBounded :
    (derivedPerfectBounded X).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨h₁, h₂⟩ ↦ ⟨(derivedPerfect X).prop_of_iso e h₁,
    DerivedCategory.TStructure.t.bounded.prop_of_iso e h₂⟩⟩

/-- `derivedPerfectBounded X` is a triangulated subcategory of `DerivedCategory X.Modules`. -/
instance instIsTriangulatedDerivedPerfectBounded : (derivedPerfectBounded X).IsTriangulated where
  toContainsZero := ⟨⟨0, isZero_zero _, (derivedPerfect X).prop_zero,
    DerivedCategory.TStructure.t.bounded.prop_zero⟩⟩
  isStableUnderShiftBy n :=
    ⟨fun E ⟨h₁, h₂⟩ ↦ ⟨(derivedPerfect X).le_shift n E h₁,
      DerivedCategory.TStructure.t.bounded.le_shift n E h₂⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT ⟨h₁p, h₁b⟩ ⟨h₃p, h₃b⟩ ↦
    ⟨(derivedPerfect X).ext_of_isTriangulatedClosed₂ T hT h₁p h₃p,
      DerivedCategory.TStructure.t.bounded.ext_of_isTriangulatedClosed₂ T hT h₁b h₃b⟩

omit [HasDerivedCategory X.Modules] in
private lemma isZero_sheaf_of_iSup_eq_top {ι : Sort*} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤)
    (M : X.Modules) (h : ∀ i, IsZero ((restrictFunctor (U i).ι).obj M)) : IsZero M := by
  have hmono : Mono (0 : M ⟶ 0) := by
    refine (toSheaf X).mono_of_mono_map ?_
    rw [TopCat.Presheaf.mono_iff_stalk_mono]
    intro x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.1 (hU.symm ▸ trivial : x ∈ ⨆ i, U i)
    let xU : (U i).toScheme := ⟨x, hxi⟩
    let M_U : (U i).toScheme.Modules := M.restrict (U i).ι
    have hId0 : 𝟙 M_U = 0 := (IsZero.iff_id_eq_zero M_U).1 (h i)
    have hStalkU0 : ∀ t : M_U.presheaf.stalk xU, t = 0 := fun t ↦ by
      obtain ⟨W, _, m, rfl⟩ := M_U.presheaf.exists_germ_eq t
      have hm : m = 0 := congrArg (fun f : M_U ⟶ M_U ↦ f.val.app (.op W) m) hId0
      rw [hm, map_zero]
    let eStalk := (restrictStalkNatIso (U i).ι xU).app M
    have hStalk0 : ∀ s : M.presheaf.stalk x, s = 0 := fun s ↦ by
      have hs : eStalk.hom (eStalk.inv s) = s := ConcreteCategory.congr_hom eStalk.inv_hom_id s
      have h0 : eStalk.inv s = 0 := hStalkU0 (eStalk.inv s)
      exact hs.symm.trans ((congrArg eStalk.hom h0).trans eStalk.hom.hom.map_zero)
    exact (AddCommGrpCat.mono_iff_injective _).2 fun s₁ s₂ _ ↦ (hStalk0 s₁).trans (hStalk0 s₂).symm
  exact (IsZero.iff_id_eq_zero M).2 ((cancel_mono (0 : M ⟶ 0)).1 (comp_zero.trans zero_comp.symm))

/-- On a quasi-compact scheme `X` (`[CompactSpace X]`), every locally perfect object `E ∈ Perf(X)`
is cohomologically bounded (`derivedPerfect X ≤ DerivedCategory.TStructure.t.bounded`). -/
theorem derivedPerfect_le_bounded_of_compactSpace [CompactSpace X] :
    derivedPerfect X ≤ DerivedCategory.TStructure.t.bounded := by
  intro E hE
  choose U hxU P hP he using hE
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ (U x).1)
    (fun x ↦ (U x).2) (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxU x⟩)
  have hcov : (⨆ i : s, U i.1) = ⊤ := eq_top_iff.2 fun x _ ↦ by
    obtain ⟨y, ⟨hy, hxy⟩⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxy⟩
  choose a b hGE hLE _ using fun i : s ↦ hP i.1
  let A_bound : ℤ := s.attach.fold min 0 a
  let B_bound : ℤ := s.attach.fold max 0 b
  have hA_le : ∀ i : s, A_bound ≤ a i := fun i ↦
    ((Finset.le_fold_min A_bound).mp le_rfl).2 i (Finset.mem_attach s i)
  have hB_ge : ∀ i : s, b i ≤ B_bound := fun i ↦
    ((Finset.fold_max_le B_bound).mp le_rfl).2 i (Finset.mem_attach s i)
  have hZeroH : ∀ (n : ℤ), (∀ i : s, IsZero ((P i.1).homology n)) →
      IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj E) := fun n hn ↦ by
    refine isZero_sheaf_of_iSup_eq_top X hcov _ fun i ↦ ?_
    let _ : HasDerivedCategory (U i.1).toScheme.Modules := HasDerivedCategory.standard _
    obtain ⟨eP⟩ := he i.1
    let K := DerivedCategory.Q.objPreimage E
    let eK := DerivedCategory.Q.objObjPreimageIso E
    let F := restrictFunctor (U i.1).ι
    have eH : F.obj ((DerivedCategory.homologyFunctor X.Modules n).obj E) ≅ (P i.1).homology n :=
      F.mapIso ((DerivedCategory.homologyFunctor X.Modules n).mapIso eK.symm ≪≫
          (DerivedCategory.homologyFunctorFactors X.Modules n).app K) ≪≫
        ((K.sc n).mapHomologyIso F).symm ≪≫
        ((DerivedCategory.homologyFunctorFactors (U i.1).toScheme.Modules n).app
          ((F.mapHomologicalComplex (.up ℤ)).obj K)).symm ≪≫
        (DerivedCategory.homologyFunctor _ n).mapIso
          ((F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso eK ≪≫ eP) ≪≫
        (DerivedCategory.homologyFunctorFactors _ n).app (P i.1)
    exact (hn i).of_iso eH
  refine ⟨⟨A_bound, (DerivedCategory.isGE_iff E A_bound).2 fun n hn ↦ hZeroH n fun i ↦ ?_⟩,
    ⟨B_bound, (DerivedCategory.isLE_iff E B_bound).2 fun n hn ↦ hZeroH n fun i ↦ ?_⟩⟩
  · have := hGE i
    let _ : HasDerivedCategory (U i.1).toScheme.Modules := HasDerivedCategory.standard _
    exact (DerivedCategory.isZero_of_isGE (DerivedCategory.Q.obj (P i.1)) (a i) n
      (lt_of_lt_of_le hn (hA_le i))).of_iso
      ((DerivedCategory.homologyFunctorFactors _ n).symm.app (P i.1))
  · have := hLE i
    let _ : HasDerivedCategory (U i.1).toScheme.Modules := HasDerivedCategory.standard _
    exact (DerivedCategory.isZero_of_isLE (DerivedCategory.Q.obj (P i.1)) (b i) n
      (lt_of_le_of_lt (hB_ge i) hn)).of_iso
      ((DerivedCategory.homologyFunctorFactors _ n).symm.app (P i.1))

/-- On a quasi-compact scheme `X`, `derivedPerfectBounded X = derivedPerfect X`. -/
@[simp]
theorem derivedPerfectBounded_eq_derivedPerfect [CompactSpace X] :
    derivedPerfectBounded X = derivedPerfect X :=
  inf_eq_left.mpr (derivedPerfect_le_bounded_of_compactSpace X)

omit [HasDerivedCategory X.Modules] in
private lemma isOkaCoherent_openSubscheme [X.IsOkaCoherent] (U : X.Opens) :
    U.toScheme.IsOkaCoherent :=
  (Scheme.isOkaCoherent_iff U.toScheme).2 <|
    IsCoherent.of_iso (((restrictFunctorIsoPullback U.ι).app (𝟙_ X.Modules)) ≪≫
      pullbackObjUnitIso U.ι)

/-- On an Oka-coherent scheme `X`, every locally perfect object `E ∈ Perf(X)` has coherent
cohomology sheaves in all degrees (`derivedPerfect X ≤ derivedCoherent X`). -/
theorem derivedPerfect_le_derivedCoherent [X.IsOkaCoherent] :
    derivedPerfect X ≤ derivedCoherent X := by
  intro E hE n
  rw [isCoherent_apply]
  choose U hxU P hP he using hE
  have hcov : ⨆ x : X, U x = ⊤ := eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxU x⟩
  refine isCoherent_of_iSup_eq_top _ U hcov fun x ↦ ?_
  have _ : (U x).toScheme.IsOkaCoherent := isOkaCoherent_openSubscheme X (U x)
  let _ : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
  obtain ⟨eP⟩ := he x
  let K := DerivedCategory.Q.objPreimage E
  let eK := DerivedCategory.Q.objObjPreimageIso E
  let F := restrictFunctor (U x).ι
  have eH : F.obj ((DerivedCategory.homologyFunctor X.Modules n).obj E) ≅
      (DerivedCategory.homologyFunctor (U x).toScheme.Modules n).obj
        (DerivedCategory.Q.obj (P x)) :=
    F.mapIso ((DerivedCategory.homologyFunctor X.Modules n).mapIso eK.symm ≪≫
        (DerivedCategory.homologyFunctorFactors X.Modules n).app K) ≪≫
      ((K.sc n).mapHomologyIso F).symm ≪≫
      ((DerivedCategory.homologyFunctorFactors (U x).toScheme.Modules n).app
        ((F.mapHomologicalComplex (.up ℤ)).obj K)).symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso
        ((F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso eK ≪≫ eP)
  have hCohP : DerivedCategory.cohomologicalBounded (isCoherent (U x).toScheme)
      (DerivedCategory.Q.obj (P x)) :=
    cohomologicalBounded_Q_obj_of_isStrictlyPerfect (isCoherent (U x).toScheme) (hP x) fun m ↦ by
      have _ : ((P x).X m).IsFinitePresentation := (hP x).isFinitePresentation_X m
      exact (isCoherent_apply _).2 inferInstance
  exact (isCoherent_apply _).1 ((isCoherent (U x).toScheme).prop_of_iso eH.symm (hCohP.1 n))

/-- On an Oka-coherent scheme `X`, `derivedPerfectBounded X ≤ derivedCoherentBounded X`. -/
theorem derivedPerfectBounded_le_derivedCoherentBounded [X.IsOkaCoherent] :
    derivedPerfectBounded X ≤ derivedCoherentBounded X :=
  fun _ ⟨hp, hb⟩ ↦ ⟨derivedPerfect_le_derivedCoherent X _ hp, hb⟩

/-- On a quasi-compact Oka-coherent scheme `X` (in particular any Noetherian scheme), every locally
perfect complex lies in `Dᵇ_coh(X)` (`derivedPerfect X ≤ derivedCoherentBounded X`). -/
theorem derivedPerfect_le_derivedCoherentBounded [X.IsOkaCoherent] [CompactSpace X] :
    derivedPerfect X ≤ derivedCoherentBounded X := by
  rw [← derivedPerfectBounded_eq_derivedPerfect X]
  exact derivedPerfectBounded_le_derivedCoherentBounded X

end BoundedCohAndPerfComparison

end AlgebraicGeometry.Scheme.Modules

/-! ### 3. Orlov's singularity category `D_sg(X) = Dᵇ_coh(X) / Perf(X)` -/

namespace AlgebraicGeometry.Scheme

section OrlovSingularityCategory

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- The triangulated subcategory `Perf(X) ∩ Dᵇ_coh(X)` of locally perfect objects inside
`X.BoundedDerivedCoh` (`Dᵇ_coh(X)`). -/
@[expose] def cohPerfect : ObjectProperty X.BoundedDerivedCoh :=
  (Modules.derivedPerfect X).inverseImage (Modules.derivedCoherentBounded X).ι

/-- Definitional unfolding of `Scheme.cohPerfect`. -/
theorem cohPerfect_def :
    X.cohPerfect = (Modules.derivedPerfect X).inverseImage (Modules.derivedCoherentBounded X).ι :=
  rfl

/-- Membership characterization of `Scheme.cohPerfect`: `E ∈ X.cohPerfect` iff `E.obj` is locally
perfect on `X`. -/
@[simp, grind =]
theorem cohPerfect_iff (E : X.BoundedDerivedCoh) :
    X.cohPerfect E ↔ Modules.derivedPerfect X E.obj :=
  Iff.rfl

/-- `X.cohPerfect` is a triangulated subcategory of `X.BoundedDerivedCoh`. -/
instance instIsTriangulatedCohPerfect : X.cohPerfect.IsTriangulated := by
  rw [cohPerfect_def]; infer_instance

/-- `X.cohPerfect` is closed under isomorphisms in `X.BoundedDerivedCoh`. -/
instance instIsClosedUnderIsomorphismsCohPerfect : X.cohPerfect.IsClosedUnderIsomorphisms := by
  rw [cohPerfect_def]; infer_instance

/-- Canonical fully faithful triangulated embedding `Perf(X) ⥤ Dᵇ_coh(X)` on a quasi-compact
Oka-coherent scheme `X`. -/
@[expose] noncomputable def perfToBoundedDerivedCoh [X.IsOkaCoherent] [CompactSpace X] :
    X.PerfComplexCat ⥤ X.BoundedDerivedCoh :=
  (Modules.derivedCoherentBounded X).lift (Modules.derivedPerfect X).ι
    (fun E ↦ Modules.derivedPerfect_le_derivedCoherentBounded X E.obj E.property)

/-- **Orlov's triangulated category of singularities** `D_sg(X) = Dᵇ_coh(X) / Perf(X)` of a scheme
`X`, constructed as the Verdier localization `(X.cohPerfect).trW.Localization`. -/
abbrev OrlovSingularityCategory : Type _ :=
  X.cohPerfect.trW.Localization

/-- Canonical Verdier quotient functor `Dᵇ_coh(X) ⥤ D_sg(X)`. -/
@[expose] noncomputable def orlovSingularityQuotient :
    X.BoundedDerivedCoh ⥤ X.OrlovSingularityCategory :=
  X.cohPerfect.trW.Q

/-- Definitional unfolding of `Scheme.orlovSingularityQuotient`. -/
theorem orlovSingularityQuotient_def :
    X.orlovSingularityQuotient = X.cohPerfect.trW.Q :=
  rfl

instance instIsLocalizationOrlovSingularityQuotient :
    X.orlovSingularityQuotient.IsLocalization X.cohPerfect.trW := by
  rw [orlovSingularityQuotient_def]; infer_instance

noncomputable instance instPreadditiveOrlovSingularityCategory :
    Preadditive X.OrlovSingularityCategory :=
  Localization.preadditive X.orlovSingularityQuotient X.cohPerfect.trW

instance instAdditiveOrlovSingularityQuotient : X.orlovSingularityQuotient.Additive :=
  Localization.functor_additive X.orlovSingularityQuotient X.cohPerfect.trW

noncomputable instance instHasZeroObjectOrlovSingularityCategory :
    HasZeroObject X.OrlovSingularityCategory :=
  X.orlovSingularityQuotient.hasZeroObject_of_additive

noncomputable instance instHasShiftOrlovSingularityCategory :
    HasShift X.OrlovSingularityCategory ℤ :=
  HasShift.localized X.orlovSingularityQuotient X.cohPerfect.trW ℤ

noncomputable instance instCommShiftOrlovSingularityQuotient :
    X.orlovSingularityQuotient.CommShift ℤ :=
  Functor.CommShift.localized X.orlovSingularityQuotient X.cohPerfect.trW ℤ

instance instAdditiveShiftOrlovSingularityCategory (n : ℤ) :
    (shiftFunctor X.OrlovSingularityCategory n).Additive := by
  rw [Localization.functor_additive_iff X.orlovSingularityQuotient X.cohPerfect.trW]
  exact Functor.additive_of_iso (X.orlovSingularityQuotient.commShiftIso n)

noncomputable instance instPretriangulatedOrlovSingularityCategory :
    Pretriangulated X.OrlovSingularityCategory :=
  Triangulated.Localization.pretriangulated X.orlovSingularityQuotient X.cohPerfect.trW

instance instIsTriangulatedOrlovSingularityQuotient :
    X.orlovSingularityQuotient.IsTriangulated :=
  Triangulated.Localization.isTriangulated_functor X.orlovSingularityQuotient X.cohPerfect.trW

instance instIsTriangulatedOrlovSingularityCategory :
    IsTriangulated X.OrlovSingularityCategory :=
  Triangulated.Localization.isTriangulated X.orlovSingularityQuotient X.cohPerfect.trW

/-- Every locally perfect bounded coherent object vanishes in `X.OrlovSingularityCategory`. -/
theorem isZero_orlovSingularityQuotient_of_cohPerfect {E : X.BoundedDerivedCoh}
    (hE : X.cohPerfect E) : IsZero (X.orlovSingularityQuotient.obj E) :=
  ObjectProperty.TrWLocalization.isZero_obj X.cohPerfect X.orlovSingularityQuotient hE

end OrlovSingularityCategory

/-! ### 4. Regular vanishing of `D_sg(X)` -/

section OrlovRegularVanishing

/-- **Amplitude generation of `Dᵇ_coh(X)`**: if every coherent sheaf `F` on `X` placed in degree `0`
is locally perfect (`derivedPerfect X`), then `X.cohPerfect = ⊤`. -/
theorem cohPerfect_eq_top_of_forall_coherent_single (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules]
    (hSingle : ∀ F : X.Modules, F.IsCoherent →
      Modules.derivedPerfect X ((DerivedCategory.singleFunctor X.Modules 0).obj F)) :
    X.cohPerfect = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨K, hCoh, ⟨a, ha⟩, ⟨b, hb⟩⟩ _
  change Modules.derivedPerfect X K
  suffices h : ∀ m : ℤ, a - 1 ≤ m → ∀ (E : DerivedCategory X.Modules),
      Modules.derivedCoherent X E → E.IsGE a → E.IsLE m → Modules.derivedPerfect X E from
    h (max b (a - 1)) (le_max_right b (a - 1)) K hCoh ha
      (DerivedCategory.TStructure.t.isLE_of_le K b _ (le_max_left b (a - 1)))
  intro m hm
  induction m, hm using Int.leInduction with
  | base =>
    intro E _ _ _
    exact (Modules.derivedPerfect X).prop_of_isZero
      (DerivedCategory.TStructure.t.isZero E (a - 1) a (by lia))
  | succ m _ ih =>
    intro E hECoh hGE hLE
    have _ : E.IsGE a := hGE; have _ : E.IsLE (m + 1) := hLE
    let t := DerivedCategory.TStructure.t (C := X.Modules)
    have hT : (t.triangleLTGE (m + 1)).obj E ∈ distTriang (DerivedCategory X.Modules) :=
      t.triangleLTGE_distinguished (m + 1) E
    have h₁ : Modules.derivedPerfect X ((t.truncLT (m + 1)).obj E) :=
      ih ((t.truncLT (m + 1)).obj E)
        (DerivedCategory.cohomological_truncLE (Modules.isCoherent X) hECoh m)
        inferInstance inferInstance
    have h₃Coh : Modules.derivedCoherent X ((t.truncGE (m + 1)).obj E) :=
      DerivedCategory.cohomological_truncGE (Modules.isCoherent X) hECoh (m + 1)
    obtain ⟨F, ⟨eF⟩⟩ :=
      DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.truncGE (m + 1)).obj E)
        (m + 1)
    have hFCoh : F.IsCoherent := (Modules.isCoherent_apply F).1 <|
      (DerivedCategory.cohomological_singleFunctor_obj_iff (Modules.isCoherent X) (m + 1) F).1
        ((Modules.derivedCoherent X).prop_of_iso eF h₃Coh)
    have hFm : Modules.derivedPerfect X ((DerivedCategory.singleFunctor X.Modules (m + 1)).obj F) :=
      (Modules.derivedPerfect X).prop_of_iso
        (((DerivedCategory.singleFunctors X.Modules).shiftIso (-(m + 1)) (m + 1) 0
          (neg_add_cancel (m + 1))).app F)
        ((Modules.derivedPerfect X).le_shift (-(m + 1)) _ (hSingle F hFCoh))
    exact (Modules.derivedPerfect X).ext_of_isTriangulatedClosed₂ _ hT h₁
      ((Modules.derivedPerfect X).prop_of_iso eF.symm hFm)

/-- When every coherent sheaf on `X` placed in degree `0` is locally perfect, every object of
`X.OrlovSingularityCategory` is a zero object. -/
theorem isZero_orlovSingularityCategory_of_forall_coherent_single (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules]
    (hSingle : ∀ F : X.Modules, F.IsCoherent →
      Modules.derivedPerfect X ((DerivedCategory.singleFunctor X.Modules 0).obj F))
    (Y : X.OrlovSingularityCategory) : IsZero Y := by
  have _ := Localization.essSurj X.orlovSingularityQuotient X.cohPerfect.trW
  have hPre : X.cohPerfect (X.orlovSingularityQuotient.objPreimage Y) :=
    (eq_top_iff.mp (cohPerfect_eq_top_of_forall_coherent_single X hSingle)) _ trivial
  exact (isZero_orlovSingularityQuotient_of_cohPerfect X hPre).of_iso
    (X.orlovSingularityQuotient.objObjPreimageIso Y).symm

private lemma derivedPerfect_tilde_fg_of_hasProjectiveDimensionLT (R : CommRingCat.{u})
    [IsNoetherianRing R] [HasDerivedCategory.{w} (Spec R).Modules] :
    ∀ (n : ℕ) (M : FGModuleCat.{u} R) [HasProjectiveDimensionLT M (n + 1)],
      Modules.derivedPerfect (Spec R)
        ((DerivedCategory.singleFunctor (Spec R).Modules 0).obj
          ((tilde.functor R).obj M.obj))
  | 0, M, hM => by
    have _ : Projective M := projective_iff_hasProjectiveDimensionLT_one.2 hM
    exact Modules.derivedPerfect_singleFunctor_obj 0
      ((isFiniteLocallyFree_tilde_iff M.obj).2
        ⟨(ModuleCat.isFG_iff M.obj).mp M.property, FGModuleCat.moduleProjective_of_projective M⟩)
  | n + 1, M, _ => by
    let S := Projective.kernelShortComplex M
    have hS : S.ShortExact := Projective.kernelShortComplex_shortExact M
    have _ : HasProjectiveDimensionLT S.X₁ (n + 1) :=
      (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).1 inferInstance
    let Φ : FGModuleCat.{u} R ⥤ (Spec R).Modules :=
      forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R) ⋙ tilde.functor R
    have hSΦ : (S.map Φ).ShortExact := hS.map_of_exact Φ
    have hFLF₂ : Modules.isFiniteLocallyFree (Spec R) (Φ.obj S.X₂) :=
      (isFiniteLocallyFree_tilde_iff S.X₂.obj).2
        ⟨(ModuleCat.isFG_iff S.X₂.obj).mp S.X₂.property,
          FGModuleCat.moduleProjective_of_projective S.X₂⟩
    exact (Modules.derivedPerfect (Spec R)).ext_of_isTriangulatedClosed₃ _
      hSΦ.singleTriangle_distinguished
      (derivedPerfect_tilde_fg_of_hasProjectiveDimensionLT R n S.X₁)
      (Modules.derivedPerfect_singleFunctor_obj 0 hFLF₂)

/-- **Regular affine perfection**: for any commutative Noetherian ring `R` of finite global
homological dimension (`globalDimension R < ⊤`), `(Spec R).cohPerfect = ⊤`. -/
theorem cohPerfect_spec_eq_top_of_globalDimension_lt_top (R : CommRingCat.{u}) [IsNoetherianRing R]
    [HasDerivedCategory.{w} (Spec R).Modules] (hdim : globalDimension.{u} R < ⊤) :
    (Spec R).cohPerfect = ⊤ := by
  obtain ⟨n, hdn⟩ : ∃ n : ℕ, globalDimension.{u} R ≤ (n : WithBot ℕ∞) := by
    rcases hd : globalDimension.{u} R with _ | (_ | n)
    · exact ⟨0, bot_le⟩
    · rw [hd] at hdim; exact absurd hdim (lt_irrefl _)
    · exact ⟨n, le_rfl⟩
  refine cohPerfect_eq_top_of_forall_coherent_single (Spec R) fun F hF ↦ ?_
  have _ : F.IsCoherent := hF
  have _ : F.IsQuasicoherent := inferInstance
  have _ : F.IsFiniteType := inferInstance
  let M₀ : ModuleCat.{u} R := moduleSpecΓFunctor.obj F
  have _ : Module.Finite R M₀ := Modules.finite_moduleSpecΓ F
  let M : FGModuleCat.{u} R := ⟨M₀, (ModuleCat.isFG_iff M₀).mpr ‹_›⟩
  have _ : HasProjectiveDimensionLT M (n + 1) :=
    FGModuleCat.hasProjectiveDimensionLE_of_forget₂ n M
      ((globalDimension_le_iff_hasProjectiveDimensionLE R n).1 hdn _)
  have hiso : IsIso F.fromTildeΓ := Modules.isIso_fromTildeΓ_of_isQuasicoherent F
  exact (Modules.derivedPerfect (Spec R)).prop_of_iso
    ((DerivedCategory.singleFunctor _ 0).mapIso (@asIso _ _ _ _ F.fromTildeΓ hiso))
    (derivedPerfect_tilde_fg_of_hasProjectiveDimensionLT R n M)

/-- Over a commutative Noetherian ring `R` of finite global dimension, Orlov's singularity category
`(Spec R).OrlovSingularityCategory` vanishes identically. -/
theorem isZero_orlovSingularityCategory_spec_of_globalDimension_lt_top (R : CommRingCat.{u})
    [IsNoetherianRing R] [HasDerivedCategory.{w} (Spec R).Modules]
    (hdim : globalDimension.{u} R < ⊤) (Y : (Spec R).OrlovSingularityCategory) : IsZero Y := by
  have _ := Localization.essSurj (Spec R).orlovSingularityQuotient (Spec R).cohPerfect.trW
  have hPre : (Spec R).cohPerfect ((Spec R).orlovSingularityQuotient.objPreimage Y) :=
    (eq_top_iff.mp (cohPerfect_spec_eq_top_of_globalDimension_lt_top R hdim)) _ trivial
  exact (isZero_orlovSingularityQuotient_of_cohPerfect (Spec R) hPre).of_iso
    ((Spec R).orlovSingularityQuotient.objObjPreimageIso Y).symm

/-- **Regular local vanishing of `D_sg(Spec R)`** (Orlov / Auslander–Buchsbaum–Serre): for any
commutative regular local ring `R`, every object of `(Spec (.of R)).OrlovSingularityCategory` is
zero. -/
theorem isZero_orlovSingularityCategory_spec_of_isRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] [HasDerivedCategory.{w} (Spec (.of R)).Modules]
    (Y : (Spec (.of R)).OrlovSingularityCategory) : IsZero Y :=
  isZero_orlovSingularityCategory_spec_of_globalDimension_lt_top (.of R)
    IsRegularLocalRing.globalDimension_lt_top Y

end OrlovRegularVanishing

/-! ### 5. Affine / Landau–Ginzburg matrix-factorization bridge and dual-number witness -/

section LGBridgeAndDualNumberWitness

/-- Exact triangulated functor `Dᵇ(mod-R) ⥤ Dᵇ_coh(Spec R)` sending bounded complexes of finitely
generated `R`-modules over a commutative Noetherian ring `R` to bounded coherent complexes on
`Spec R`. -/
@[expose] noncomputable def affineBoundedCohFunctor (R : CommRingCat.{u}) [IsNoetherianRing R]
    [HasDerivedCategory.{w} (FGModuleCat.{u} R)] [HasDerivedCategory.{w'} (Spec R).Modules] :
    DerivedCategory.Bounded (FGModuleCat.{u} R) ⥤ (Spec R).BoundedDerivedCoh :=
  (Modules.derivedCoherentBounded (Spec R)).lift
    (DerivedCategory.Bounded.ι ⋙
      (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R) ⋙ tilde.functor R).mapDerivedCategory)
    (fun E ↦ DerivedCategory.cohomologicalBounded_mapDerivedCategory
      (P := (⊤ : ObjectProperty (FGModuleCat.{u} R))) (Q := Modules.isCoherent (Spec R))
      (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R) ⋙ tilde.functor R)
      (fun M _ ↦ by
        have hFin : Module.Finite R M.obj := (ModuleCat.isFG_iff M.obj).mp M.property
        exact (Modules.isCoherent_apply _).2
          ((Modules.tilde_isCoherent_iff M.obj).2 (Module.isCoherent_iff_finite.mpr hFin)))
      ⟨fun _ ↦ trivial, E.property⟩)

private noncomputable instance instCommShiftAffineBoundedCohFunctor (R : CommRingCat.{u})
    [IsNoetherianRing R] [HasDerivedCategory.{w} (FGModuleCat.{u} R)]
    [HasDerivedCategory.{w'} (Spec R).Modules] :
    (affineBoundedCohFunctor.{w, w'} R).CommShift ℤ :=
  ObjectProperty.commShiftLift ..

private instance instIsTriangulatedAffineBoundedCohFunctor (R : CommRingCat.{u})
    [IsNoetherianRing R] [HasDerivedCategory.{w} (FGModuleCat.{u} R)]
    [HasDerivedCategory.{w'} (Spec R).Modules] :
    (affineBoundedCohFunctor.{w, w'} R).IsTriangulated := by
  dsimp only [affineBoundedCohFunctor, instCommShiftAffineBoundedCohFunctor]
  exact (Modules.derivedCoherentBounded (Spec R)).isTriangulated_lift _ _

private lemma affineBoundedCoh_inverts_perfect (R : CommRingCat.{u}) [IsNoetherianRing R]
    [HasDerivedCategory.{w} (FGModuleCat.{u} R)] [HasDerivedCategory.{w'} (Spec R).Modules] :
    (TauCeti.DerivedCategory.Bounded.perfect (FGModuleCat.{u} R)).trW.IsInvertedBy
      (affineBoundedCohFunctor.{w, w'} R ⋙ (Spec R).orlovSingularityQuotient) := by
  let Ψ := affineBoundedCohFunctor.{w, w'} R ⋙ (Spec R).orlovSingularityQuotient
  rw [ObjectProperty.trW_isInvertedBy_iff]
  let Z : ObjectProperty (DerivedCategory.Bounded (FGModuleCat.{u} R)) := fun E ↦ IsZero (Ψ.obj E)
  have _ : Z.ContainsZero := ⟨⟨0, isZero_zero _, Ψ.map_isZero (isZero_zero _)⟩⟩
  have _ : Z.IsClosedUnderIsomorphisms := ⟨fun e hE ↦ hE.of_iso (Ψ.mapIso e.symm)⟩
  have _ : Z.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun n ↦ ⟨fun E hE ↦
        ((shiftFunctor _ n).map_isZero hE).of_iso ((Ψ.commShiftIso n).app E)⟩ }
  have _ : Z.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦
    Triangle.isZero₂_of_isZero₁₃ _ (Ψ.map_distinguished T hT) h₁ h₃
  have _ : Z.IsTriangulated := {}
  have _ : Z.IsStableUnderRetracts := ⟨fun r hY ↦ IsZero.of_mono ((r.map Ψ).i) hY⟩
  have hle : TauCeti.DerivedCategory.Bounded.perfect (FGModuleCat.{u} R) ≤ Z := by
    rw [TauCeti.DerivedCategory.Bounded.perfect_eq, ObjectProperty.triangEnvelope_le_iff]
    intro X hX
    obtain ⟨P, hP, ⟨e⟩⟩ := (TauCeti.DerivedCategory.Bounded.projectiveSingle_iff _ X).mp hX
    have _ : Projective P := hP
    have hFLF : Modules.isFiniteLocallyFree (Spec R) ((tilde.functor R).obj P.obj) :=
      (isFiniteLocallyFree_tilde_iff P.obj).2
        ⟨(ModuleCat.isFG_iff P.obj).mp P.property, FGModuleCat.moduleProjective_of_projective P⟩
    let Φ : FGModuleCat.{u} R ⥤ (Spec R).Modules :=
      forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R) ⋙ tilde.functor R
    let eIso : (DerivedCategory.singleFunctor (Spec R).Modules 0).obj
          ((tilde.functor R).obj P.obj) ≅
        ((affineBoundedCohFunctor.{w, w'} R).obj
          ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} R) 0).obj P)).obj :=
      ((Φ.mapDerivedCategorySingleFunctor 0).app P).symm
    have hPerfP : (Spec R).cohPerfect
        ((affineBoundedCohFunctor.{w, w'} R).obj
          ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} R) 0).obj P)) :=
      (Modules.derivedPerfect (Spec R)).prop_of_iso eIso
        (Modules.derivedPerfect_singleFunctor_obj 0 hFLF)
    exact Z.prop_of_iso e.symm (isZero_orlovSingularityQuotient_of_cohPerfect (Spec R) hPerfP)
  exact fun X hX ↦ hle X hX

/-- Canonical triangulated comparison functor `ModuleCat.SingularityCategory R ⥤ D_sg(Spec R)`
obtained by descending `affineBoundedCohFunctor R` along the Verdier quotient by `Perf(mod-R)`. -/
noncomputable def affineOrlovSingularityFunctor (R : CommRingCat.{u}) [IsNoetherianRing R]
    [HasDerivedCategory.{w} (FGModuleCat.{u} R)] [HasDerivedCategory.{w'} (Spec R).Modules] :
    TauCeti.ModuleCat.SingularityCategory R ⥤ (Spec R).OrlovSingularityCategory :=
  Localization.lift (affineBoundedCohFunctor.{w, w'} R ⋙ (Spec R).orlovSingularityQuotient)
    (affineBoundedCoh_inverts_perfect R) (TauCeti.SingularityCategory.Q (FGModuleCat.{u} R))

/-- Quotient commutation isomorphism for `affineOrlovSingularityFunctor R`. -/
noncomputable def affineOrlovSingularityFunctorCompIso (R : CommRingCat.{u}) [IsNoetherianRing R]
    [HasDerivedCategory.{w} (FGModuleCat.{u} R)] [HasDerivedCategory.{w'} (Spec R).Modules] :
    TauCeti.SingularityCategory.Q (FGModuleCat.{u} R) ⋙ affineOrlovSingularityFunctor.{w, w'} R ≅
      affineBoundedCohFunctor.{w, w'} R ⋙ (Spec R).orlovSingularityQuotient :=
  Localization.fac (affineBoundedCohFunctor.{w, w'} R ⋙ (Spec R).orlovSingularityQuotient)
    (affineBoundedCoh_inverts_perfect R) (TauCeti.SingularityCategory.Q (FGModuleCat.{u} R))

/-- **Landau–Ginzburg matrix-factorization to scheme singularity functor** (Orlov 2004): for a
regular element `w ∈ nonZeroDivisors S` with Noetherian hypersurface ring `S / (w)`, composes
Orlov's cokernel functor `HMF(S, w) ⥤ D_sg(S/(w))` with `affineOrlovSingularityFunctor` into
`(Spec (.of (S ⧸ Ideal.span {w}))).OrlovSingularityCategory`. -/
@[expose] noncomputable def landauGinzburgToOrlovSingularity {S : Type u} [CommRing S]
    {w_pot : S} [IsNoetherianRing (S ⧸ Ideal.span {w_pot})]
    [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {w_pot}))]
    [HasDerivedCategory.{w'} (Spec (.of (S ⧸ Ideal.span {w_pot}))).Modules]
    (hw : w_pot ∈ nonZeroDivisors S) :
    TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := w_pot) ⥤
      (Spec (.of (S ⧸ Ideal.span {w_pot}))).OrlovSingularityCategory :=
  TauCeti.MatrixFactorization.HomotopyCategory.toSingularityCategory.{w} hw ⋙
    affineOrlovSingularityFunctor.{w, w'} (.of (S ⧸ Ideal.span {w_pot}))

/-- Definitional unfolding of `landauGinzburgToOrlovSingularity`. -/
theorem landauGinzburgToOrlovSingularity_def {S : Type u} [CommRing S] {w_pot : S}
    [IsNoetherianRing (S ⧸ Ideal.span {w_pot})]
    [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {w_pot}))]
    [HasDerivedCategory.{w'} (Spec (.of (S ⧸ Ideal.span {w_pot}))).Modules]
    (hw : w_pot ∈ nonZeroDivisors S) :
    landauGinzburgToOrlovSingularity.{w, w'} hw =
      TauCeti.MatrixFactorization.HomotopyCategory.toSingularityCategory.{w} hw ⋙
        affineOrlovSingularityFunctor.{w, w'} (.of (S ⧸ Ideal.span {w_pot})) :=
  rfl

/-- **Singular dual-number non-perfection witness on `Spec (k[ε])`**: over any field `k`, the
skyscraper/residue sheaf `(dualNumberResidue k)~[0]` on `Spec (.of (DualNumber k))` is coherent and
bounded yet NOT locally perfect (`¬ derivedPerfect`). -/
theorem not_derivedPerfect_specDualNumber_residue (k : Type u) [Field k]
    [HasDerivedCategory.{w} (Spec (.of (DualNumber k))).Modules] :
    ¬ Modules.derivedPerfect (Spec (.of (DualNumber k)))
        ((DerivedCategory.singleFunctor (Spec (.of (DualNumber k))).Modules 0).obj
          ((tilde.functor (.of (DualNumber k))).obj (TauCeti.dualNumberResidue k))) := by
  intro hperf
  let R := CommRingCat.of (DualNumber k)
  let _ : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  let ΓF := moduleSpecΓFunctor (R := R)
  have _ : ΓF.IsRightAdjoint := (tilde.adjunction (R := R)).isRightAdjoint
  have _ : ΓF.Additive := ΓF.additive_of_preserves_binary_products
  have _ : IsIso (tilde.adjunction (R := R)).unit :=
    inferInstanceAs (IsIso (tilde.toTildeΓNatIso (R := R)).hom)
  have hffF : (tilde.functor R).FullyFaithful :=
    (tilde.adjunction (R := R)).fullyFaithfulLOfIsIsoUnit
  have _ : (tilde.functor R).Full := hffF.full
  have _ : (tilde.functor R).Faithful := hffF.faithful
  have _ : (tilde.functor R).IsLeftAdjoint := (tilde.adjunction (R := R)).isLeftAdjoint
  have _ : PreservesFiniteLimits (tilde.functor R) :=
    TauCeti.AlgebraicGeometry.preservesFiniteLimits_tildeFunctor (R := R)
  have _ : PreservesFiniteColimits (tilde.functor R) := inferInstance
  have _ : (tilde.functor R).Additive := (tilde.functor R).additive_of_preserves_binary_products
  let _ : (tilde.functor R).PreservesHomology := Functor.preservesHomologyOfExact (tilde.functor R)
  let kMod : ModuleCat.{u} R := TauCeti.dualNumberResidue k
  let x₀ : Spec R := IsLocalRing.closedPoint (DualNumber k)
  obtain ⟨U, hx₀, P_U, hP_U, ⟨e_U⟩⟩ := hperf x₀
  have hU_top : U = ⊤ := eq_top_iff.2 fun p _ ↦ by
    have hcl : x₀ ∈ closure ({p} : Set (Spec R)) := by
      rw [show closure ({p} : Set (Spec R)) =
          PrimeSpectrum.zeroLocus (p.asIdeal : Set (DualNumber k)) from
        PrimeSpectrum.closure_singleton p]
      exact IsLocalRing.le_maximalIdeal p.isPrime.ne_top
    obtain ⟨_, ⟨hyU, hpEq⟩⟩ := mem_closure_iff.mp hcl U.1 U.2 hx₀
    exact (Set.mem_singleton_iff.mp hpEq) ▸ hyU
  subst hU_top
  let _ : HasDerivedCategory (⊤ : (Spec R).Opens).toScheme.Modules := HasDerivedCategory.standard _
  let eTop : (⊤ : (Spec R).Opens).toScheme ≅ Spec R :=
    IsOpenImmersion.isoOfRangeEq (⊤ : (Spec R).Opens).ι (𝟙 (Spec R)) (by simp)
  have heTop_ι : eTop.hom = (⊤ : (Spec R).Opens).ι := by
    simpa [eTop] using
      IsOpenImmersion.isoOfRangeEq_hom_fac (⊤ : (Spec R).Opens).ι (𝟙 (Spec R)) (by simp)
  let P : CochainComplex (Spec R).Modules ℤ :=
    ((Modules.restrictFunctor eTop.inv).mapHomologicalComplex (.up ℤ)).obj P_U
  have hP : Modules.IsStrictlyPerfect (Spec R) P := hP_U.restrictFunctor eTop.inv
  let S₀ := (DerivedCategory.singleFunctor (Spec R).Modules 0).obj ((tilde.functor R).obj kMod)
  have eGlobal : S₀ ≅ DerivedCategory.Q.obj P :=
    (Functor.mapDerivedCategoryIdIso _).symm.app _ ≪≫
      (NatIso.mapDerivedCategory (Modules.restrictFunctorInvCompHomIso eTop.symm).symm).app _ ≪≫
      (Functor.mapDerivedCategoryCompIso (Modules.restrictFunctor eTop.hom)
        (Modules.restrictFunctor eTop.inv)).symm.app _ ≪≫
      (Modules.restrictFunctor eTop.inv).mapDerivedCategory.mapIso
        ((NatIso.mapDerivedCategory (Modules.restrictFunctorCongr heTop_ι)).app _ ≪≫ e_U) ≪≫
      (Modules.restrictFunctor eTop.inv).mapDerivedCategoryFactors.app P_U
  let P₀ : CochainComplex (ModuleCat.{u} R) ℤ := (ΓF.mapHomologicalComplex (.up ℤ)).obj P
  let eP : ((tilde.functor R).mapHomologicalComplex (.up ℤ)).obj P₀ ≅ P :=
    Modules.tildeComplexIsoOfQuasicoherent P hP.isQuasicoherent_X
  obtain ⟨a, b, _, _, hPfree⟩ := hP
  have _ : P₀.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ a).2 fun i hi ↦
    ΓF.map_isZero (P.isZero_of_isStrictlyGE a i hi)
  have _ : P₀.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ b).2 fun i hi ↦
    ΓF.map_isZero (P.isZero_of_isStrictlyLE b i hi)
  have _ : ∀ i : ℤ, Projective (P₀.X i) := fun i ↦ by
    have := (hPfree i).1; have := (hPfree i).2
    exact @ModuleCat.projective_of_categoryTheory_projective R _ (P₀.X i)
      (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨P.X i, hPfree i⟩).2
  have _ : P₀.IsKProjective := CochainComplex.isKProjective_of_projective P₀ b
  have eHom : ∀ m : ℤ, (tilde.functor R).obj (P₀.homology m) ≅
      (DerivedCategory.homologyFunctor (Spec R).Modules m).obj S₀ := fun m ↦
    (((tilde.functor R).mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) m).symm.app P₀) ≪≫
      (HomologicalComplex.homologyFunctor _ _ m).mapIso eP ≪≫
      ((DerivedCategory.homologyFunctorFactors (Spec R).Modules m).symm.app P) ≪≫
      (DerivedCategory.homologyFunctor _ m).mapIso eGlobal.symm
  have hZeroH : ∀ m : ℤ, m ≠ 0 → IsZero (P₀.homology m) := fun m hm ↦ by
    have hS₀ : IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules m).obj S₀) :=
      (lt_or_gt_of_ne hm).elim (fun hlt ↦ DerivedCategory.isZero_of_isGE S₀ 0 m hlt)
        (fun hgt ↦ DerivedCategory.isZero_of_isLE S₀ 0 m hgt)
    exact IsZero.of_full_of_faithful_of_isZero (tilde.functor R) (P₀.homology m)
      (hS₀.of_iso (eHom m))
  have _ : (DerivedCategory.Q.obj P₀).IsGE 0 := (DerivedCategory.isGE_iff _ 0).2 fun m hm ↦
    (hZeroH m (ne_of_lt hm)).of_iso ((DerivedCategory.homologyFunctorFactors _ m).app P₀)
  have _ : (DerivedCategory.Q.obj P₀).IsLE 0 := (DerivedCategory.isLE_iff _ 0).2 fun m hm ↦
    (hZeroH m (ne_of_gt hm)).of_iso ((DerivedCategory.homologyFunctorFactors _ m).app P₀)
  obtain ⟨Y, ⟨eY⟩⟩ :=
    DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Q.obj P₀) 0
  have eYk : Y ≅ kMod := hffF.preimageIso
    ((tilde.functor R).mapIso
        (((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).symm.app Y) ≪≫
          (DerivedCategory.homologyFunctor _ 0).mapIso eY.symm ≪≫
          (DerivedCategory.homologyFunctorFactors _ 0).app P₀) ≪≫
      eHom 0 ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app ((tilde.functor R).obj kMod))
  let eQ₀ : DerivedCategory.Q.obj P₀ ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj kMod :=
    eY ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso eYk
  let n : ℕ := (-a).toNat + 1
  have hna : -(n : ℤ) < a := by omega
  have _ : HasExt.{u} (ModuleCat.{u} R) := hasExt_of_enoughProjectives.{u} (ModuleCat.{u} R)
  have _ : Nontrivial
      (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj kMod) ⟶
        (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj kMod)⟦(n : ℤ)⟧)) :=
    ((Ext.homEquiv (X := kMod) (Y := kMod) (n := n)).symm.trans
      (TauCeti.extDualNumberResidueEquiv k n).toEquiv).symm.injective.nontrivial
  let K_neg := (CochainComplex.singleFunctor (ModuleCat.{u} R) (-(n : ℤ))).obj kMod
  have hSubK : Subsingleton (P₀ ⟶ K_neg) := ⟨fun f₁ f₂ ↦ HomologicalComplex.hom_ext f₁ f₂ fun i ↦ by
    by_cases hi : i = -(n : ℤ)
    · subst hi; exact (P₀.isZero_of_isStrictlyGE a _ hna).eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ)
        (-(n : ℤ)) kMod i hi).eq_of_tgt _ _⟩
  have _ : Subsingleton
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj P₀ ⟶
        (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj K_neg) := ⟨fun g₁ g₂ ↦ by
    obtain ⟨f₁, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g₁
    obtain ⟨f₂, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g₂
    rw [hSubK.elim f₁ f₂]⟩
  have _ : Subsingleton
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ) ⋙ DerivedCategory.Qh).obj P₀ ⟶
        (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ) ⋙ DerivedCategory.Qh).obj K_neg) :=
    (Equiv.ofBijective _ (CochainComplex.IsKProjective.Qh_map_bijective P₀ _)).symm.subsingleton
  have _ : Subsingleton (DerivedCategory.Q.obj P₀ ⟶ DerivedCategory.Q.obj K_neg) :=
    (Iso.homCongr ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).app P₀).symm
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).app K_neg).symm).subsingleton
  let eShiftK : (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj kMod)⟦(n : ℤ)⟧) ≅
      DerivedCategory.Q.obj K_neg :=
    ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (n : ℤ) (-(n : ℤ)) 0
      (add_neg_cancel (n : ℤ))).app kMod ≪≫
      (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) (-(n : ℤ))).app kMod
  have hSubHom : Subsingleton
      (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj kMod) ⟶
        (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj kMod)⟦(n : ℤ)⟧)) :=
    (Iso.homCongr eQ₀.symm eShiftK).subsingleton
  obtain ⟨f₁, f₂, hf⟩ := ‹Nontrivial
    (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj kMod) ⟶
      (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj kMod)⟦(n : ℤ)⟧))›
  exact hf (hSubHom.elim f₁ f₂)

/-- Over any field `k`, `Perf` is strictly smaller than `Dᵇ_coh` on the singular dual-number scheme
`Spec (.of (DualNumber k))`: `(Spec (.of (DualNumber k))).cohPerfect ≠ ⊤`. -/
theorem cohPerfect_specDualNumber_ne_top (k : Type u) [Field k]
    [HasDerivedCategory.{w} (Spec (.of (DualNumber k))).Modules] :
    (Spec (.of (DualNumber k))).cohPerfect ≠ ⊤ := by
  intro htop
  let R := CommRingCat.of (DualNumber k)
  let kMod : ModuleCat.{u} R := TauCeti.dualNumberResidue k
  have _ : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (DualNumber k))
  have hFin : Module.Finite R kMod :=
    (ModuleCat.isFG_iff kMod).mp (TauCeti.dualNumberResidueFG k).property
  have hCoh : (Modules.isCoherent (Spec R)) ((tilde.functor R).obj kMod) :=
    (Modules.isCoherent_apply _).2
      ((Modules.tilde_isCoherent_iff kMod).2 (Module.isCoherent_iff_finite.mpr hFin))
  let E : (Spec R).BoundedDerivedCoh :=
    ⟨(DerivedCategory.singleFunctor (Spec R).Modules 0).obj ((tilde.functor R).obj kMod),
      DerivedCategory.cohomologicalBounded_singleFunctor_obj (Modules.isCoherent (Spec R)) 0 hCoh⟩
  exact not_derivedPerfect_specDualNumber_residue k ((eq_top_iff.mp htop) E trivial)

end LGBridgeAndDualNumberWitness

end AlgebraicGeometry.Scheme
