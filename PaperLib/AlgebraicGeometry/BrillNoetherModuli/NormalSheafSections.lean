module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.TwoChartCurve
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FormalCurveLift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

/-!
# Normal Sheaf Sections on Affine Charts and Two-Chart Čech Comparison

Sheaf-theoretic foundation for Pillar 1 of the Hartshorne–Hirschowitz nodal smoothing proof:
1. Smoothness of `projectiveSpace R r` and quasicoherence of `i.normalSheaf`.
2. Naturality and bijectivity of internal-Hom evaluation `evalIhomApp` on affine opens.
3. Affine chart conormal/normal equivalences (`chartConormalEquiv`, `chartNormalEquiv`) and
   compatibility with localization (`locNormalSection`) and chart overlap (`equivNormalSection`).
4. Two-chart Čech surjectivity `TwoChartNormalCechSurj` and global normal gluing
   (`twoChartNormal_gluing_and_cech`) from `IsUnobstructedInProjectiveSpace`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open MonoidalCategory MonoidalClosed
open scoped _root_.AlgebraicGeometry TensorProduct ChangeOfRings

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open PaperLib.AlgebraicGeometry.BrillNoetherModuli
open PaperLib.AlgebraicGeometry.Moduli

universe u

/-! ### Section 1: Smoothness of Projective Space and Quasicoherence of Normal Sheaves -/

section SmoothAndQuasicoherent

/-- Over any commutative ring `R`, `projectiveSpace R n` is smooth of relative dimension `n` over
`Spec R`. -/
theorem smoothOfRelativeDimension_projectiveSpace (R : Type u) [CommRing R] (n : ℕ) :
    SmoothOfRelativeDimension n (projectiveSpace R n ↘ Spec (.of R)) := by
  let chartι (i : Fin (n + 1)) : Spec (.of (MvPolynomial (Fin n) R)) ⟶ projectiveSpace R n :=
    (projectiveSpaceChartIsoSpec R n i).inv ≫ projectiveSpaceChartι R n i
  have hcov (p : projectiveSpace R n) : ∃ i q, chartι i q = p := by
    have hp : p ∈ (⊤ : (projectiveSpace R n).Opens) := trivial
    rw [← iSup_projectiveSpaceBasicOpen R n, Opens.mem_iSup] at hp
    obtain ⟨i, hi⟩ := hp
    let x : (projectiveSpaceBasicOpen R n i).toScheme := ⟨p, hi⟩
    refine ⟨i, (projectiveSpaceChartIsoSpec R n i).hom x, ?_⟩
    have hx : (projectiveSpaceChartIsoSpec R n i).inv
        ((projectiveSpaceChartIsoSpec R n i).hom x) = x := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
    change projectiveSpaceChartι R n i
      ((projectiveSpaceChartIsoSpec R n i).inv ((projectiveSpaceChartIsoSpec R n i).hom x)) = p
    rw [hx, projectiveSpaceChartι_def, Scheme.Opens.ι_apply]
  let 𝒰 : (projectiveSpace R n).OpenCover := Scheme.Cover.mkOfCovers (Fin (n + 1)) _ chartι hcov
  have _ (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension n) 𝒰 fun i ↦ ?_
  refine (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)).mp ?_
  change SmoothOfRelativeDimension n (chartι i ≫ (projectiveSpace R n ↘ Spec (.of R)))
  have hover : chartι i ≫ (projectiveSpace R n ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))) := by
    have _ : Scheme.Hom.IsOver (projectiveSpaceChartι R n i) (Spec (.of R)) :=
      instIsOverProjectiveSpaceChartι R n i
    have _ : Scheme.Hom.IsOver (projectiveSpaceChartIsoSpec R n i).inv (Spec (.of R)) :=
      instIsOverProjectiveSpaceChartIsoSpecInv R n i
    dsimp only [chartι]
    rw [Category.assoc, comp_over (projectiveSpaceChartι R n i) (Spec (.of R)),
      comp_over (projectiveSpaceChartIsoSpec R n i).inv (Spec (.of R)), specOverSpec_over]
  rw [hover, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension n R (MvPolynomial (Fin n) R) := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (Fin n)
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr hstd)

/-- Over any commutative ring `R`, `projectiveSpace R n` is smooth over `Spec R`. -/
theorem smooth_projectiveSpace (R : Type u) [CommRing R] (n : ℕ) :
    Smooth (projectiveSpace R n ↘ Spec (.of R)) :=
  (smoothOfRelativeDimension_projectiveSpace R n).smooth

/-- Standard chart coordinate ring isomorphism
`MvPolynomial (Fin r) R ≃+* Γ(projectiveSpace R r, projectiveSpaceBasicOpen R r j)`. -/
def projSpaceChartRingIso (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1)) :
    CommRingCat.of (MvPolynomial (Fin r) R) ≅
      Γ(projectiveSpace R r, projectiveSpaceBasicOpen R r j) :=
  (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) R))).symm ≪≫
    Scheme.Γ.mapIso (projectiveSpaceChartIsoSpec R r j).op ≪≫
    (projectiveSpaceBasicOpen R r j).topIso

/-- Standard chart coordinate ring equivalence `MvPolynomial (Fin r) R ≃+* Γ(ℙʳ_R, D₊(Z_j))`. -/
def projSpaceChartRingEquiv (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1)) :
    MvPolynomial (Fin r) R ≃+* Γ(projectiveSpace R r, projectiveSpaceBasicOpen R r j) :=
  (projSpaceChartRingIso R r j).commRingCatIsoToRingEquiv

@[simp]
lemma projSpaceChartRingIso_hom_apply (R : Type u) [CommRing R] (r : ℕ) (j : Fin (r + 1))
    (p : MvPolynomial (Fin r) R) :
    (projSpaceChartRingIso R r j).hom p = projSpaceChartRingEquiv R r j p := rfl

/-- Over a Noetherian ring `R`, every ideal sheaf on `projectiveSpace R r` is finitely presented. -/
theorem isFinitePresentation_idealSheaf_projectiveSpace
    {R : Type u} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    (J : (projectiveSpace R r).IdealSheafData) :
    J.sheaf.IsFinitePresentation := by
  let Y := projectiveSpace R r
  refine Scheme.Modules.isFinitePresentation_of_isFinitePresentation_restrict J.sheaf
    (projectiveSpaceBasicOpen R r) (iSup_projectiveSpaceBasicOpen R r) fun j => ?_
  let V := projectiveSpaceBasicOpen R r j
  have hV : IsAffineOpen V := isAffineOpen_projectiveSpaceBasicOpen R r j
  have _ : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have _ : IsNoetherianRing Γ(Y, V) :=
    isNoetherianRing_of_ringEquiv (MvPolynomial (Fin r) R) (projSpaceChartRingEquiv R r j)
  let N : (Spec Γ(Y, V)).Modules := J.sheaf.restrict hV.fromSpec
  have _ : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor hV.fromSpec J.sheaf
  let eSec : Γ(J.sheaf, V) ≃ₗ[Γ(Y, V)] J.sections V :=
    { toFun := fun s => ⟨J.sheafι.app V s, J.sheafι_app_mem V s⟩
      invFun := fun x => J.sectionMk x.1 x.2
      left_inv := fun s => J.sheafι_app_injective V (J.sheafι_app_sectionMk _ _)
      right_inv := fun x => Subtype.ext (J.sheafι_app_sectionMk x.1 x.2)
      map_add' := fun s t => Subtype.ext ((J.sheafι.app V).hom.map_add s t)
      map_smul' := fun r s => Subtype.ext (Scheme.Modules.Hom.app_smul J.sheafι r s) }
  have _ : Module.Finite Γ(Y, V) (J.sections V) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (J.sections V))
  have _ : Module.Finite Γ(Y, V) Γ(J.sheaf, V) := Module.Finite.equiv eSec.symm
  have _ : Module.FinitePresentation Γ(Y, V) Γ(J.sheaf, V) :=
    Module.finitePresentation_of_finite Γ(Y, V) _
  have _ : Module.FinitePresentation Γ(Y, V) (moduleSpecΓFunctor.obj N) := by
    convert! Module.FinitePresentation.of_equiv (J.sheaf.fromSpecSectionsEquiv hV)
  have hN_fp : N.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation (Spec Γ(Y, V)).ringCatSheaf).prop_of_iso
      (@asIso _ _ _ _ N.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N))
      (TauCeti.AlgebraicGeometry.isFinitePresentation_tilde (moduleSpecΓFunctor.obj N))
  have hres_fp : (N.restrict hV.isoSpec.hom).IsFinitePresentation :=
    Scheme.Modules.isFinitePresentation_restrict hV.isoSpec.hom N
  exact (SheafOfModules.isFinitePresentation V.toScheme.ringCatSheaf).prop_of_iso
    (((Scheme.Modules.restrictFunctorComp hV.isoSpec.hom hV.fromSpec).app J.sheaf).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hV.isoSpec_hom_fromSpec).app J.sheaf) hres_fp

/-- For any morphism `i : X ⟶ projectiveSpace R r` over a Noetherian ring `R`, the conormal sheaf
`i^* (ker i)` is finitely presented. -/
theorem isFinitePresentation_pullback_ker_sheaf
    {R : Type u} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {X : Scheme.{u}} (i : X ⟶ projectiveSpace R r) :
    ((Scheme.Modules.pullback i).obj i.ker.sheaf).IsFinitePresentation := by
  have _ : i.ker.sheaf.IsFinitePresentation :=
    isFinitePresentation_idealSheaf_projectiveSpace i.ker
  exact Scheme.Modules.isFinitePresentation_pullback i i.ker.sheaf

/-- For any morphism `i : X ⟶ projectiveSpace R r` over a Noetherian ring `R`, the normal sheaf
`i.normalSheaf` is quasicoherent. -/
theorem isQuasicoherent_normalSheaf
    {R : Type u} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {X : Scheme.{u}} (i : X ⟶ projectiveSpace R r) :
    i.normalSheaf.IsQuasicoherent := by
  have _ : ((Scheme.Modules.pullback i).obj i.ker.sheaf).IsFinitePresentation :=
    isFinitePresentation_pullback_ker_sheaf i
  exact isQuasicoherent_ihom_of_isFinitePresentation
    ((Scheme.Modules.pullback i).obj i.ker.sheaf) (𝟙_ X.Modules)

end SmoothAndQuasicoherent

/-! ### Section 2: Evaluation of Sheaf Internal Hom on Affine Opens -/

section EvalIhom

variable {X : Scheme.{u}}

/-- Evaluate a section `s : Γ(𝓗om(M, N), U)` on `Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)` via
`SheafOfModules.ihomObjEquiv`. -/
def evalIhomApp (M N : X.Modules) (U : X.Opens) :
    Γ((ihom M).obj N, U) →ₗ[Γ(X, U)] (Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) where
  toFun s := ((M.ihomObjEquiv N U s).val.app (op (Over.mk (𝟙 U)))).hom
  map_add' s t := LinearMap.ext fun m =>
    SheafOfModules.ihomObjEquiv_add_app (R := X.sheaf) M N U s t (𝟙 U) m
  map_smul' r s := LinearMap.ext fun m => by
    have h := SheafOfModules.ihomObjEquiv_smul_app (R := X.sheaf) M N U r s (𝟙 U) m
    have hid : ∀ x : X.sheaf.obj.obj (op U), X.sheaf.obj.map (𝟙 U).op x = x := fun x => by
      rw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    rwa [hid r] at h

@[simp]
lemma evalIhomApp_apply (M N : X.Modules) (U : X.Opens)
    (s : Γ((ihom M).obj N, U)) (m : Γ(M, U)) :
    evalIhomApp M N U s m =
      (M.ihomObjEquiv N U s).val.app (op (Over.mk (𝟙 U))) m := rfl

/-- Evaluation of internal-Hom sections commutes with restriction to smaller opens. -/
lemma evalIhomApp_res (M N : X.Modules) {U V : X.Opens} (g : V ⟶ U)
    (s : Γ((ihom M).obj N, U)) (m : Γ(M, U)) :
    evalIhomApp M N V (((ihom M).obj N).presheaf.map g.op s) (M.presheaf.map g.op m) =
      N.presheaf.map g.op (evalIhomApp M N U s m) := by
  rw [evalIhomApp_apply, evalIhomApp_apply]
  have hmap := SheafOfModules.ihomObjEquiv_map_app (R := X.sheaf) M N s g (𝟙 V)
    (M.presheaf.map g.op m)
  rw [Category.id_comp] at hmap
  have hnat := PresheafOfModules.naturality_apply (M.ihomObjEquiv N U s).val
    (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 U)).op m
  exact hmap.trans hnat

/-- Evaluation of internal-Hom sections is natural in the target. -/
lemma evalIhomApp_ihom_map (M : X.Modules) {N N' : X.Modules} (α : N ⟶ N') (U : X.Opens)
    (s : Γ((ihom M).obj N, U)) (m : Γ(M, U)) :
    evalIhomApp M N' U (((ihom M).map α).app U s) m =
      α.app U (evalIhomApp M N U s m) := by
  rw [evalIhomApp_apply, evalIhomApp_apply]
  have h := SheafOfModules.ihomObjEquiv_ihom_map_app (R := X.sheaf) M N α U s
  exact congrArg (fun φ : M.over U ⟶ N'.over U => φ.val.app (op (Over.mk (𝟙 U))) m) h

/-- Evaluation of internal-Hom sections is natural in the source. -/
lemma evalIhomApp_pre {M' M : X.Modules} (N : X.Modules) (β : M' ⟶ M) (U : X.Opens)
    (s : Γ((ihom M).obj N, U)) (m' : Γ(M', U)) :
    evalIhomApp M' N U (((MonoidalClosed.pre β).app N).app U s) m' =
      evalIhomApp M N U s (β.app U m') := by
  rw [evalIhomApp_apply, evalIhomApp_apply]
  have h := SheafOfModules.ihomObjEquiv_pre_app_app (R := X.sheaf) M N β U s
  exact congrArg (fun φ : M'.over U ⟶ N.over U => φ.val.app (op (Over.mk (𝟙 U))) m') h

/-- Over an affine open `U`, `evalIhomApp M N U` is injective whenever `M` is quasicoherent. -/
theorem evalIhomApp_injective_of_isAffineOpen
    (M N : X.Modules) [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Injective (evalIhomApp M N U) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply (M.ihomObjEquiv N U).injective
  have hzero : M.ihomObjEquiv N U 0 = 0 := by
    ext ⟨⟨V, ⟨⟨⟩⟩, g⟩⟩ m
    have h0 := SheafOfModules.ihomObjEquiv_add_app (R := X.sheaf) M N U 0 0 g m
    rw [add_zero] at h0
    exact add_eq_left.mp h0.symm
  refine Eq.trans ?_ hzero.symm
  ext ⟨⟨V, ⟨⟨⟩⟩, g⟩⟩ m
  change (M.ihomObjEquiv N U s).val.app (op (Over.mk g)) m = 0
  refine TopCat.Presheaf.IsSheaf.section_ext N.isSheaf fun x hxV => ?_
  have hxU : x ∈ U := leOfHom g hxV
  obtain ⟨a, haV, hxa⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hxU
  let D : X.Opens := X.basicOpen a
  have hDU : D ≤ U := X.basicOpen_le a
  refine ⟨D, haV, hxa, ?_⟩
  refine Eq.trans ?_ (N.presheaf.map (homOfLE haV).op).hom.map_zero.symm
  have hloc : IsLocalizedModule.Away a (M.basicOpenRestrict a) :=
    M.isLocalizedModule_basicOpenRestrict hU a
  obtain ⟨⟨m₀, ⟨_, k, rfl⟩⟩, hm₀⟩ :=
    IsLocalizedModule.surj (Submonoid.powers a) (M.basicOpenRestrict a)
      (M.presheaf.map (homOfLE haV).op m)
  have hsmul : (X.presheaf.map (homOfLE hDU).op (a ^ k)) •
      M.presheaf.map (homOfLE haV).op m = M.presheaf.map (homOfLE hDU).op m₀ := by
    simpa only [Submonoid.smul_def, Scheme.Modules.basicOpen_smul_def,
      Scheme.Modules.basicOpenRestrict_apply] using hm₀
  let φ := M.ihomObjEquiv N U s
  have hφ_top : ∀ y : Γ(M, U), φ.val.app (op (Over.mk (𝟙 U))) y = 0 := fun y =>
    LinearMap.congr_fun hs y
  have hnatV : φ.val.app (op (Over.mk (homOfLE hDU))) (M.presheaf.map (homOfLE haV).op m) =
      N.presheaf.map (homOfLE haV).op (φ.val.app (op (Over.mk g)) m) :=
    PresheafOfModules.naturality_apply φ.val
      (Over.homMk (homOfLE haV) (Subsingleton.elim _ _) : Over.mk (homOfLE hDU) ⟶ Over.mk g).op m
  have hnatU : φ.val.app (op (Over.mk (homOfLE hDU))) (M.presheaf.map (homOfLE hDU).op m₀) =
      N.presheaf.map (homOfLE hDU).op (φ.val.app (op (Over.mk (𝟙 U))) m₀) :=
    PresheafOfModules.naturality_apply φ.val
      (Over.homMk (homOfLE hDU) (Subsingleton.elim _ _) :
        Over.mk (homOfLE hDU) ⟶ Over.mk (𝟙 U)).op m₀
  let φD : Γ(M, D) →ₗ[Γ(X, D)] Γ(N, D) := (φ.val.app (op (Over.mk (homOfLE hDU)))).hom
  have hφ_D : (X.presheaf.map (homOfLE hDU).op (a ^ k)) •
      N.presheaf.map (homOfLE haV).op (φ.val.app (op (Over.mk g)) m) = 0 := by
    have hφ_smul : φD ((X.presheaf.map (homOfLE hDU).op (a ^ k)) •
          M.presheaf.map (homOfLE haV).op m) =
        (X.presheaf.map (homOfLE hDU).op (a ^ k)) •
          φD (M.presheaf.map (homOfLE haV).op m) :=
      φD.map_smul _ _
    change (X.presheaf.map (homOfLE hDU).op (a ^ k)) •
      N.presheaf.map (homOfLE haV).op (φ.val.app (op (Over.mk g)) m) = 0
    rw [← hnatV]
    change (X.presheaf.map (homOfLE hDU).op (a ^ k)) •
      φD (M.presheaf.map (homOfLE haV).op m) = 0
    rw [← hφ_smul, hsmul]
    change φ.val.app (op (Over.mk (homOfLE hDU))) (M.presheaf.map (homOfLE hDU).op m₀) = 0
    rw [hnatU, hφ_top m₀]
    exact (N.presheaf.map (homOfLE hDU).op).hom.map_zero
  have hu_pow : IsUnit (X.presheaf.map (homOfLE hDU).op (a ^ k)) := by
    rw [map_pow]
    exact (X.toRingedSpace.isUnit_res_basicOpen a).pow k
  obtain ⟨u, hu_eq⟩ := hu_pow
  have hcancel := congrArg (fun z => ((u⁻¹ : (Γ(X, D))ˣ) : Γ(X, D)) • z) hφ_D
  rw [smul_zero, ← mul_smul, ← hu_eq, Units.inv_mul, one_smul] at hcancel
  exact hcancel

/-- Over an affine open `U`, `evalIhomApp M N U` is surjective whenever `M` and `N` are
quasicoherent. -/
theorem evalIhomApp_surjective_of_isAffineOpen
    (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (evalIhomApp M N U) := by
  intro f
  let j : Spec Γ(X, U) ⟶ X := hU.fromSpec
  have _ : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  let M' : (Spec Γ(X, U)).Modules := M.restrict j
  let N' : (Spec Γ(X, U)).Modules := N.restrict j
  have _ : M'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j M
  have _ : N'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j N
  let f' : (moduleSpecΓFunctor (R := Γ(X, U))).obj M' ⟶
      (moduleSpecΓFunctor (R := Γ(X, U))).obj N' :=
    (M.fromSpecSectionsEquiv hU).toModuleIso.inv ≫ ModuleCat.ofHom f ≫
      (N.fromSpecSectionsEquiv hU).toModuleIso.hom
  let eM' : tilde ((moduleSpecΓFunctor (R := Γ(X, U))).obj M') ≅ M' :=
    @asIso _ _ _ _ M'.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M')
  let eN' : tilde ((moduleSpecΓFunctor (R := Γ(X, U))).obj N') ≅ N' :=
    @asIso _ _ _ _ N'.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N')
  let g' : M' ⟶ N' := eM'.inv ≫ tilde.map f' ≫ eN'.hom
  have hg'_top : ∀ m : Γ(M, U),
      g'.app ⊤ (M.fromSpecSectionsEquiv hU m) = N.fromSpecSectionsEquiv hU (f m) := by
    intro m
    let y : (moduleSpecΓFunctor (R := Γ(X, U))).obj M' := M.fromSpecSectionsEquiv hU m
    have hinv : eM'.inv.val.app (.op ⊤) y =
        tilde.toOpen ((moduleSpecΓFunctor (R := Γ(X, U))).obj M') ⊤ y := by
      have h0 := Scheme.Modules.fromTildeΓ_val_app_toOpen_top (R := Γ(X, U)) M' y
      have h1 := congrArg (eM'.inv.val.app (.op ⊤)) h0
      have h2 := ConcreteCategory.congr_hom
        (congrArg (fun α : tilde ((moduleSpecΓFunctor (R := Γ(X, U))).obj M') ⟶
            tilde ((moduleSpecΓFunctor (R := Γ(X, U))).obj M') => α.val.app (.op ⊤))
          eM'.hom_inv_id)
        (tilde.toOpen ((moduleSpecΓFunctor (R := Γ(X, U))).obj M') ⊤ y)
      exact h1.symm.trans h2
    change eN'.hom.val.app (.op ⊤) ((tilde.map f').val.app (.op ⊤) (eM'.inv.val.app (.op ⊤) y)) = _
    rw [hinv, tilde_map_val_app_toOpen]
    refine (Scheme.Modules.fromTildeΓ_val_app_toOpen_top (R := Γ(X, U)) N' (f' y)).trans ?_
    change N.fromSpecSectionsEquiv hU (f ((M.fromSpecSectionsEquiv hU).symm
      (M.fromSpecSectionsEquiv hU m))) = _
    rw [(M.fromSpecSectionsEquiv hU).symm_apply_apply]
  -- Transport `g'` from `Spec Γ(X, U)` to `M.over U ⟶ N.over U` via `j ''ᵁ (j ⁻¹ᵁ W) = W`.
  have himg : ∀ (W : Over U), j ''ᵁ (j ⁻¹ᵁ W.left) = W.left := fun W => by
    apply Opens.ext
    change j.base '' (j.base ⁻¹' (W.left : Set X)) = (W.left : Set X)
    rw [Set.image_preimage_eq_inter_range]
    have hr : Set.range j.base = (U : Set X) :=
      congrArg (fun O : X.Opens => (O : Set X)) hU.opensRange_fromSpec
    rw [hr, Set.inter_eq_left]
    exact leOfHom W.hom
  let mkLin (W : Over U) : Γ(M, W.left) →ₗ[Γ(X, W.left)] Γ(N, W.left) :=
    let V := j ⁻¹ᵁ W.left
    let hW : j ''ᵁ V = W.left := himg W
    { toFun := fun m => N.presheaf.map (eqToHom hW.symm).op
        ((N.restrictAppIso j V).hom (g'.app V
          ((M.restrictAppIso j V).inv (M.presheaf.map (eqToHom hW).op m))))
      map_add' := fun m₁ m₂ => by simp
      map_smul' := fun r m => by
        dsimp only [RingHom.id_apply]
        have h1 : M.presheaf.map (eqToHom hW).op (r • m) =
            X.presheaf.map (eqToHom hW).op r • M.presheaf.map (eqToHom hW).op m :=
          M.map_smul (eqToHom hW) r m
        have hg_smul : ∀ (c : Γ(Spec Γ(X, U), V)) (x : Γ(M', V)),
            g'.app V (c • x) = c • g'.app V x :=
          fun c x => (g'.val.app (op V)).hom.map_smul c x
        rw [h1, Scheme.Modules.smul_restrictAppIso_inv_apply, hg_smul,
          Scheme.Modules.smul_restrictAppIso_hom_apply, ← ConcreteCategory.comp_apply,
          Iso.hom_inv_id, ConcreteCategory.id_apply, N.map_smul]
        congr 1
        rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans,
          eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] }
  let mkApp (W : Over U) : M.val.obj (op W.left) ⟶ N.val.obj (op W.left) :=
    ModuleCat.ofHom (mkLin W)
  let φ : M.over U ⟶ N.over U :=
    { val :=
        { app := fun W => mkApp W.unop
          naturality := fun {W₁ W₂} h => by
            ext m
            let m' : Γ(M, W₁.unop.left) := m
            let V₁ := j ⁻¹ᵁ W₁.unop.left
            let V₂ := j ⁻¹ᵁ W₂.unop.left
            have hle : V₂ ≤ V₁ := j.preimage_mono (leOfHom h.unop.left)
            change N.presheaf.map (eqToHom (himg W₂.unop).symm).op
                ((N.restrictAppIso j V₂).hom
                  (g'.app V₂ ((M.restrictAppIso j V₂).inv
                    (M.presheaf.map (eqToHom (himg W₂.unop)).op
                      (M.presheaf.map h.unop.left.op m'))))) =
              N.presheaf.map h.unop.left.op
                (N.presheaf.map (eqToHom (himg W₁.unop).symm).op
                  ((N.restrictAppIso j V₁).hom
                    (g'.app V₁ ((M.restrictAppIso j V₁).inv
                      (M.presheaf.map (eqToHom (himg W₁.unop)).op m')))))
            have hnat : g'.app V₂ (M'.presheaf.map (homOfLE hle).op
                  ((M.restrictAppIso j V₁).inv
                    (M.presheaf.map (eqToHom (himg W₁.unop)).op m'))) =
                N'.presheaf.map (homOfLE hle).op (g'.app V₁ ((M.restrictAppIso j V₁).inv
                  (M.presheaf.map (eqToHom (himg W₁.unop)).op m'))) :=
              PresheafOfModules.naturality_apply g'.val (homOfLE hle).op _
            have hM_comm : (M.restrictAppIso j V₂).inv
                (M.presheaf.map (eqToHom (himg W₂.unop)).op (M.presheaf.map h.unop.left.op m')) =
                M'.presheaf.map (homOfLE hle).op
                  ((M.restrictAppIso j V₁).inv
                    (M.presheaf.map (eqToHom (himg W₁.unop)).op m')) := by
              apply (ConcreteCategory.bijective_of_isIso (M.restrictAppIso j V₂).hom).1
              rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
              change (M.presheaf.map h.unop.left.op ≫
                  M.presheaf.map (eqToHom (himg W₂.unop)).op) m' =
                (M.presheaf.map (eqToHom (himg W₁.unop)).op ≫
                  M.presheaf.map (j.opensFunctor.op.map (homOfLE hle).op)) m'
              rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
              exact congrArg (fun α => M.presheaf.map α m') (Subsingleton.elim _ _)
            rw [hM_comm, hnat]
            let y : Γ(N, j ''ᵁ V₁) := (N.restrictAppIso j V₁).hom
              (g'.app V₁ ((M.restrictAppIso j V₁).inv
                (M.presheaf.map (eqToHom (himg W₁.unop)).op m')))
            change (N.presheaf.map (j.opensFunctor.op.map (homOfLE hle).op) ≫
                N.presheaf.map (eqToHom (himg W₂.unop).symm).op) y =
              (N.presheaf.map (eqToHom (himg W₁.unop).symm).op ≫
                N.presheaf.map h.unop.left.op) y
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
            exact congrArg (fun α => N.presheaf.map α y) (Subsingleton.elim _ _) } }
  refine ⟨(M.ihomObjEquiv N U).symm φ, ?_⟩
  ext m
  have hev : evalIhomApp M N U ((M.ihomObjEquiv N U).symm φ) m =
      (φ.val.app (op (Over.mk (𝟙 U)))) m := by
    change ((M.ihomObjEquiv N U ((M.ihomObjEquiv N U).symm φ)).val.app (op (Over.mk (𝟙 U)))) m = _
    rw [(M.ihomObjEquiv N U).apply_symm_apply]
  rw [hev]
  let W₀ : Over U := Over.mk (𝟙 U)
  let V₀ : (Spec Γ(X, U)).Opens := j ⁻¹ᵁ U
  have hV₀ : V₀ = ⊤ := hU.fromSpec_preimage_self
  change N.presheaf.map (eqToHom (himg W₀).symm).op
      ((N.restrictAppIso j V₀).hom
        (g'.app V₀ ((M.restrictAppIso j V₀).inv
          (M.presheaf.map (eqToHom (himg W₀)).op m)))) = f m
  have hnat0 : g'.app V₀ (M'.presheaf.map (eqToHom hV₀).op (M.fromSpecSectionsEquiv hU m)) =
      N'.presheaf.map (eqToHom hV₀).op (g'.app ⊤ (M.fromSpecSectionsEquiv hU m)) :=
    PresheafOfModules.naturality_apply g'.val (eqToHom hV₀).op _
  have hM0 : (M.restrictAppIso j V₀).inv (M.presheaf.map (eqToHom (himg W₀)).op m) =
      M'.presheaf.map (eqToHom hV₀).op (M.fromSpecSectionsEquiv hU m) := by
    apply (ConcreteCategory.bijective_of_isIso (M.restrictAppIso j V₀).hom).1
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
    rw [Scheme.Modules.fromSpecSectionsEquiv_apply]
    change M.presheaf.map (eqToHom (himg W₀)).op m =
      (M.presheaf.map _ ≫ M.presheaf.map _) m
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg (fun α => M.presheaf.map α m) (Subsingleton.elim _ _)
  rw [hM0, hnat0, hg'_top m, Scheme.Modules.fromSpecSectionsEquiv_apply]
  change (N.presheaf.map _ ≫ N.presheaf.map _ ≫ N.presheaf.map _) (f m) = f m
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact (congrArg (fun α => N.presheaf.map α (f m))
    (Subsingleton.elim _ (𝟙 (op U)))).trans (by rw [N.presheaf.map_id]; rfl)

/-- Over an affine open `U`, sections of `𝓗om(M, N)` are linearly equivalent to
`Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)` whenever `M` and `N` are quasicoherent. -/
def evalIhomEquivOfIsAffineOpen
    (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) :
    Γ((ihom M).obj N, U) ≃ₗ[Γ(X, U)] (Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) :=
  LinearEquiv.ofBijective (evalIhomApp M N U)
    ⟨evalIhomApp_injective_of_isAffineOpen M N hU,
     evalIhomApp_surjective_of_isAffineOpen M N hU⟩

@[simp]
lemma evalIhomEquivOfIsAffineOpen_apply
    (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (s : Γ((ihom M).obj N, U)) :
    evalIhomEquivOfIsAffineOpen M N hU s = evalIhomApp M N U s := rfl

end EvalIhom

/-! ### Section 3: Conormal and Normal Section Equivalences on Affine Charts -/

section ChartNormalEquiv

/-- For any ideal `I` of a commutative ring `P`, `(P ⧸ I) ⊗[P] I ≃ₗ[P ⧸ I] I.Cotangent`, sending
`b ⊗ₜ x ↦ b • I.toCotangent x`. -/
def quotientTensorIdealEquivCotangent {P : Type u} [CommRing P] (I : Ideal P) :
    ((P ⧸ I) ⊗[P] I) ≃ₗ[P ⧸ I] I.Cotangent := by
  let toBilin : (P ⧸ I) →ₗ[P] (I →ₗ[P] I.Cotangent) :=
    { toFun := fun b =>
        { toFun := fun x => b • I.toCotangent x
          map_add' := fun x y => by rw [map_add, smul_add]
          map_smul' := fun r x => by
            rw [RingHom.id_apply, map_smul, smul_comm] }
      map_add' := fun b₁ b₂ => LinearMap.ext fun x => add_smul b₁ b₂ _
      map_smul' := fun r b => LinearMap.ext fun x => by
        change (r • b) • I.toCotangent x = r • (b • I.toCotangent x)
        rw [smul_assoc] }
  let fwdP : ((P ⧸ I) ⊗[P] I) →ₗ[P] I.Cotangent := TensorProduct.lift toBilin
  let fwd : ((P ⧸ I) ⊗[P] I) →ₗ[P ⧸ I] I.Cotangent :=
    { toFun := fwdP
      map_add' := fwdP.map_add
      map_smul' := fun c z => by
        refine TensorProduct.inductionOn
          (motive := fun z => fwdP (c • z) = c • fwdP z) z ?_ ?_
        · intro b x
          change (c * b) • I.toCotangent x = c • (b • I.toCotangent x)
          rw [mul_smul]
        · intro z₁ z₂ h₁ h₂
          simp only [smul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] }
  let bwdP : I →ₗ[P] ((P ⧸ I) ⊗[P] I) :=
    { toFun := fun x => (1 : P ⧸ I) ⊗ₜ[P] x
      map_add' := fun x y => TensorProduct.tmul_add _ x y
      map_smul' := fun r x => by
        rw [RingHom.id_apply]; exact TensorProduct.tmul_smul r (1 : P ⧸ I) x }
  have hbwd_mul : ∀ x y : I, bwdP (x * y) = 0 := fun x y => by
    change (1 : P ⧸ I) ⊗ₜ[P] (x.1 • y) = 0
    rw [← TensorProduct.smul_tmul]
    have hx0 : x.1 • (1 : P ⧸ I) = 0 := by
      rw [Algebra.smul_def, mul_one]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr x.2
    rw [hx0, TensorProduct.zero_tmul]
  let bwdCot : I.Cotangent →ₗ[P] ((P ⧸ I) ⊗[P] I) := Ideal.Cotangent.lift bwdP hbwd_mul
  let bwd : I.Cotangent →ₗ[P ⧸ I] ((P ⧸ I) ⊗[P] I) :=
    { toFun := bwdCot
      map_add' := bwdCot.map_add
      map_smul' := fun b z => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact bwdCot.map_smul r z }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · ext z
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective z
    change (1 : P ⧸ I) • I.toCotangent x = I.toCotangent x; rw [one_smul]
  · apply LinearMap.ext; intro z
    refine TensorProduct.inductionOn (motive := fun z => (bwd ∘ₗ fwd) z = z) z ?_ ?_
    · intro b x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
      change bwd (Ideal.Quotient.mk I r • I.toCotangent x) = Ideal.Quotient.mk I r ⊗ₜ[P] x
      rw [bwd.map_smul]
      change Ideal.Quotient.mk I r • ((1 : P ⧸ I) ⊗ₜ[P] x) = Ideal.Quotient.mk I r ⊗ₜ[P] x
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    · intro z₁ z₂ h₁ h₂
      simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]

@[simp]
lemma quotientTensorIdealEquivCotangent_tmul {P : Type u} [CommRing P] (I : Ideal P)
    (b : P ⧸ I) (x : I) :
    quotientTensorIdealEquivCotangent I (b ⊗ₜ[P] x) = b • I.toCotangent x := rfl

@[simp]
lemma quotientTensorIdealEquivCotangent_symm_toCotangent {P : Type u} [CommRing P] (I : Ideal P)
    (x : I) :
    (quotientTensorIdealEquivCotangent I).symm (I.toCotangent x) = (1 : P ⧸ I) ⊗ₜ[P] x := rfl

section ChartConormal

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  {V : Y.Opens} (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U)
  (hpre : i ⁻¹ᵁ V = U) {P : Type u} [CommRing P] (eV : P ≃+* Γ(Y, V))
  (π : P →+* Γ(X, U))
  (hπ : ∀ p, π p = X.presheaf.map (eqToHom hpre.symm).op (i.app V (eV p)))
  (hπ_surj : Function.Surjective π)

/-- Auxiliary tensor equivalence `(P ⧸ ker π) ⊗[P] ker π ≃+ Γ(i^* ℐ, U)` used by
`chartConormalEquiv`. -/
def chartConormalEquivAux :
    (P ⧸ RingHom.ker π) ⊗[P] RingHom.ker π ≃+
      Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, U) := by
  let I := RingHom.ker π
  let eB : (P ⧸ I) ≃+* Γ(X, U) := RingHom.quotientKerEquivOfSurjective hπ_surj
  have hmem : ∀ p, p ∈ I ↔ eV p ∈ i.ker.sections V := fun p => by
    rw [RingHom.mem_ker, hπ p, Scheme.Hom.mem_ker_sections_iff i]
    have hinj := (ConcreteCategory.bijective_of_isIso
      (X.presheaf.map (eqToHom hpre.symm).op)).1
    exact map_eq_zero_iff _ hinj
  let eI : I ≃+ Γ(i.ker.sheaf, V) :=
    { toFun := fun x => i.ker.sectionMk (eV x.1) ((hmem x.1).mp x.2)
      invFun := fun s => ⟨eV.symm (i.ker.sheafι.app V s), (hmem _).mpr (by
        let t : Γ(Y, V) := i.ker.sheafι.app V s
        have ht : t ∈ i.ker.sections V := i.ker.sheafι_app_mem V s
        change eV (eV.symm t) ∈ i.ker.sections V
        rw [eV.apply_symm_apply t]
        exact ht)⟩
      left_inv := fun x => Subtype.ext (by
        change eV.symm (i.ker.sheafι.app V (i.ker.sectionMk (eV x.1) _)) = x.1
        rw [i.ker.sheafι_app_sectionMk, eV.symm_apply_apply])
      right_inv := fun s => i.ker.sheafι_app_injective V (by
        let t : Γ(Y, V) := i.ker.sheafι.app V s
        change i.ker.sheafι.app V (i.ker.sectionMk (eV (eV.symm t)) _) = t
        rw [i.ker.sheafι_app_sectionMk, eV.apply_symm_apply t])
      map_add' := fun x y => i.ker.sheafι_app_injective V (by
        change i.ker.sheafι.app V (i.ker.sectionMk (eV (x.1 + y.1)) _) =
          i.ker.sheafι.app V (i.ker.sectionMk (eV x.1) _ + i.ker.sectionMk (eV y.1) _)
        rw [(i.ker.sheafι.app V).hom.map_add, i.ker.sheafι_app_sectionMk,
          i.ker.sheafι_app_sectionMk, i.ker.sheafι_app_sectionMk]
        exact map_add eV x.1 y.1) }
  have heI_smul : ∀ (p : P) (x : I), eI (p • x) = eV p • eI x := fun p x =>
    i.ker.sheafι_app_injective V (by
      let t : Γ(Y, V) := i.ker.sheafι.app V (eI x)
      have hsmul : (i.ker.sheafι.app V (eV p • eI x) : Γ(Y, V)) = eV p * t :=
        (i.ker.sheafι.val.app (op V)).hom.map_smul (eV p) (eI x)
      refine Eq.trans ?_ hsmul.symm
      change (i.ker.sheafι.app V (i.ker.sectionMk (eV (p * x.1)) _) : Γ(Y, V)) = eV p * t
      have ht : t = eV x.1 := i.ker.sheafι_app_sectionMk (eV x.1) _
      rw [i.ker.sheafι_app_sectionMk, ht]
      exact map_mul eV p x.1)
  have heI_symm_smul : ∀ (r : Γ(Y, V)) (s : Γ(i.ker.sheaf, V)),
      eI.symm (r • s) = eV.symm r • eI.symm s := fun r s =>
    eI.injective (by rw [heI_smul, eV.apply_symm_apply, eI.apply_symm_apply, eI.apply_symm_apply])
  let eU_pre : Γ(X, i ⁻¹ᵁ V) ≃+* Γ(X, U) :=
    (X.presheaf.mapIso (eqToIso hpre.symm).op).commRingCatIsoToRingEquiv
  let eB_pre : (P ⧸ I) ≃+* Γ(X, i ⁻¹ᵁ V) := eB.trans eU_pre.symm
  have hcomm : ∀ p : P, eB_pre (Ideal.Quotient.mk I p) = i.app V (eV p) := fun p => by
    apply eU_pre.injective
    change eU_pre (eU_pre.symm (eB (Ideal.Quotient.mk I p))) = eU_pre (i.app V (eV p))
    rw [eU_pre.apply_symm_apply]
    exact hπ p
  let _ : Algebra Γ(Y, V) Γ(X, i ⁻¹ᵁ V) := (i.app V).hom.toAlgebra
  let M_ext := (ModuleCat.extendScalars (i.app V).hom).obj (.of Γ(Y, V) Γ(i.ker.sheaf, V))
  let _ : Module P M_ext := Module.compHom M_ext ((i.app V).hom.comp eV.toRingHom)
  let fwdMap : (P ⧸ I) →ₗ[P] (I →ₗ[P] M_ext) :=
    { toFun := fun b =>
        { toFun := fun x => eB_pre b ⊗ₜ[Γ(Y, V), (i.app V).hom] eI x
          map_add' := fun x y => by rw [map_add]; exact TensorProduct.tmul_add _ _ _
          map_smul' := fun p x => by
            rw [RingHom.id_apply, heI_smul]
            change eB_pre b ⊗ₜ[Γ(Y, V), (i.app V).hom] (eV p • eI x) =
              (i.app V (eV p)) • (eB_pre b ⊗ₜ[Γ(Y, V), (i.app V).hom] eI x)
            rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
              Algebra.smul_def]
            rfl }
      map_add' := fun b₁ b₂ => LinearMap.ext fun x => by
        change eB_pre (b₁ + b₂) ⊗ₜ[Γ(Y, V), (i.app V).hom] eI x = _
        rw [map_add]
        exact TensorProduct.add_tmul _ _ _
      map_smul' := fun p b => LinearMap.ext fun x => by
        change eB_pre (Ideal.Quotient.mk I p * b) ⊗ₜ[Γ(Y, V), (i.app V).hom] eI x =
          (i.app V (eV p)) • (eB_pre b ⊗ₜ[Γ(Y, V), (i.app V).hom] eI x)
        rw [map_mul, hcomm p]
        change ((i.app V (eV p)) • eB_pre b) ⊗ₜ[Γ(Y, V), (i.app V).hom] eI x = _
        exact (TensorProduct.smul_tmul' _ _ _).symm }
  let fwd := TensorProduct.lift fwdMap
  let _ : Module Γ(Y, V) ((P ⧸ I) ⊗[P] I) := Module.compHom _ eV.symm.toRingHom
  let bwdMap : Γ(X, i ⁻¹ᵁ V) →ₗ[Γ(Y, V)] (Γ(i.ker.sheaf, V) →ₗ[Γ(Y, V)] ((P ⧸ I) ⊗[P] I)) :=
    { toFun := fun c =>
        { toFun := fun s => eB_pre.symm c ⊗ₜ[P] eI.symm s
          map_add' := fun s₁ s₂ => by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun r s => by
            rw [RingHom.id_apply, heI_symm_smul]
            change eB_pre.symm c ⊗ₜ[P] (eV.symm r • eI.symm s) =
              eV.symm r • (eB_pre.symm c ⊗ₜ[P] eI.symm s)
            exact TensorProduct.tmul_smul (eV.symm r) (eB_pre.symm c) (eI.symm s) }
      map_add' := fun c₁ c₂ => LinearMap.ext fun s => by
        change eB_pre.symm (c₁ + c₂) ⊗ₜ[P] eI.symm s =
          eB_pre.symm c₁ ⊗ₜ[P] eI.symm s + eB_pre.symm c₂ ⊗ₜ[P] eI.symm s
        rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun r c => LinearMap.ext fun s => by
        change eB_pre.symm (i.app V r * c) ⊗ₜ[P] eI.symm s =
          eV.symm r • (eB_pre.symm c ⊗ₜ[P] eI.symm s)
        have h1 : eB_pre.symm (i.app V r) = Ideal.Quotient.mk I (eV.symm r) := by
          apply eB_pre.injective
          rw [eB_pre.apply_symm_apply, hcomm, eV.apply_symm_apply]
        rw [map_mul, h1, TensorProduct.smul_tmul']
        rfl }
  let bwd := TensorProduct.lift bwdMap
  let eTens : ((P ⧸ I) ⊗[P] I) ≃+ M_ext :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun z => by
        refine TensorProduct.inductionOn (motive := fun z => bwd (fwd z) = z) z ?_ ?_
        · intro b x
          change eB_pre.symm (eB_pre b) ⊗ₜ[P] eI.symm (eI x) = b ⊗ₜ[P] x
          rw [eB_pre.symm_apply_apply, eI.symm_apply_apply]
        · intro z₁ z₂ h₁ h₂
          exact (congrArg bwd (fwd.map_add z₁ z₂)).trans
            ((bwd.map_add (fwd z₁) (fwd z₂)).trans (congrArg₂ (· + ·) h₁ h₂))
      right_inv := fun w => by
        refine TensorProduct.inductionOn (motive := fun w => fwd (bwd w) = w) w ?_ ?_
        · intro c s
          change eB_pre (eB_pre.symm c) ⊗ₜ[Γ(Y, V), (i.app V).hom] eI (eI.symm s) =
            c ⊗ₜ[Γ(Y, V), (i.app V).hom] s
          rw [eB_pre.apply_symm_apply, eI.apply_symm_apply]
        · intro w₁ w₂ h₁ h₂
          exact (congrArg fwd (bwd.map_add w₁ w₂)).trans
            ((fwd.map_add (bwd w₁) (bwd w₂)).trans (congrArg₂ (· + ·) h₁ h₂))
      map_add' := fwd.map_add }
  let ePull := i.pullbackSectionsEquiv i.ker.sheaf hV (hpre.symm ▸ hU)
  let eRes : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, i ⁻¹ᵁ V) ≃+
      Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, U) :=
    { toFun := ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre.symm).op
      invFun := ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre).op
      left_inv := fun s => by
        change (((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre.symm).op ≫
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre).op) s = s
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
          CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      right_inv := fun s => by
        change (((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre).op ≫
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre.symm).op) s = s
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
          CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      map_add' := map_add _ }
  exact (eTens.trans ePull.toAddEquiv).trans eRes

/-- Chart conormal equivalence: identifies `I.Cotangent` with `Γ(i^* ℐ, U)` as an additive
equivalence, semilinearly over `eB : P ⧸ I ≃+* Γ(X, U)` (see `chartConormalEquiv_smul`). -/
def chartConormalEquiv :
    (RingHom.ker π).Cotangent ≃+ Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, U) :=
  (quotientTensorIdealEquivCotangent (RingHom.ker π)).symm.toAddEquiv.trans
    (chartConormalEquivAux i hV hU hpre eV π hπ hπ_surj)

lemma chartConormalEquivAux_tmul (b : P ⧸ RingHom.ker π) (x : RingHom.ker π)
    (hm : eV x.1 ∈ i.ker.sections V) :
    chartConormalEquivAux i hV hU hpre eV π hπ hπ_surj (b ⊗ₜ[P] x) =
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre.symm).op
        (i.pullbackSectionsEquiv i.ker.sheaf hV (hpre.symm ▸ hU)
          (((RingHom.quotientKerEquivOfSurjective hπ_surj).trans
              (X.presheaf.mapIso (eqToIso hpre.symm).op).commRingCatIsoToRingEquiv.symm) b ⊗ₜ[
              Γ(Y, V), (i.app V).hom] i.ker.sectionMk (eV x.1) hm)) :=
  rfl

lemma chartConormalEquiv_smul (b : P ⧸ RingHom.ker π) (z : (RingHom.ker π).Cotangent) :
    chartConormalEquiv i hV hU hpre eV π hπ hπ_surj (b • z) =
      RingHom.quotientKerEquivOfSurjective hπ_surj b •
        chartConormalEquiv i hV hU hpre eV π hπ hπ_surj z := by
  let I := RingHom.ker π
  let eB : (P ⧸ I) ≃+* Γ(X, U) := RingHom.quotientKerEquivOfSurjective hπ_surj
  let eU_pre := (X.presheaf.mapIso (eqToIso hpre.symm).op).commRingCatIsoToRingEquiv
  let eB_pre : (P ⧸ I) ≃+* Γ(X, i ⁻¹ᵁ V) := eB.trans eU_pre.symm
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective z
  have h1 : (quotientTensorIdealEquivCotangent I).symm (b • I.toCotangent x) = b ⊗ₜ[P] x := by
    rw [map_smul, quotientTensorIdealEquivCotangent_symm_toCotangent,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hm : eV x.1 ∈ i.ker.sections V := (Scheme.Hom.mem_ker_sections_iff i).mpr <|
    (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (X.presheaf.map (eqToHom hpre.symm).op)).1).mp (by rw [← hπ x.1]; exact x.2)
  change chartConormalEquivAux i hV hU hpre eV π hπ hπ_surj
      ((quotientTensorIdealEquivCotangent I).symm (b • I.toCotangent x)) =
    eB b • chartConormalEquivAux i hV hU hpre eV π hπ hπ_surj
      ((quotientTensorIdealEquivCotangent I).symm (I.toCotangent x))
  rw [h1, quotientTensorIdealEquivCotangent_symm_toCotangent,
    chartConormalEquivAux_tmul i hV hU hpre eV π hπ hπ_surj b x hm,
    chartConormalEquivAux_tmul i hV hU hpre eV π hπ hπ_surj 1 x hm]
  let _ : Algebra Γ(Y, V) Γ(X, i ⁻¹ᵁ V) := (i.app V).hom.toAlgebra
  let w : (ModuleCat.extendScalars (i.app V).hom).obj (.of Γ(Y, V) Γ(i.ker.sheaf, V)) :=
    eB_pre 1 ⊗ₜ[Γ(Y, V), (i.app V).hom] i.ker.sectionMk (eV x.1) hm
  have htmul : eB_pre b ⊗ₜ[Γ(Y, V), (i.app V).hom] i.ker.sectionMk (eV x.1) hm = eB_pre b • w := by
    change _ = eB_pre b • (eB_pre 1 ⊗ₜ[Γ(Y, V), (i.app V).hom] i.ker.sectionMk (eV x.1) hm)
    rw [map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine (congrArg (fun t => ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map
    (eqToHom hpre.symm).op (i.pullbackSectionsEquiv i.ker.sheaf hV (hpre.symm ▸ hU) t)) htmul).trans
    ?_
  rw [map_smul, ((Scheme.Modules.pullback i).obj i.ker.sheaf).map_smul (eqToHom hpre.symm)]
  exact congrArg (· • _) (eU_pre.apply_symm_apply (eB b))

lemma chartConormalEquiv_symm_smul
    (r : Γ(X, U)) (w : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, U)) :
    (chartConormalEquiv i hV hU hpre eV π hπ hπ_surj).symm (r • w) =
      (RingHom.quotientKerEquivOfSurjective hπ_surj).symm r •
        (chartConormalEquiv i hV hU hpre eV π hπ hπ_surj).symm w := by
  apply (chartConormalEquiv i hV hU hpre eV π hπ hπ_surj).injective
  rw [chartConormalEquiv_smul, (RingHom.quotientKerEquivOfSurjective hπ_surj).apply_symm_apply,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

lemma chartConormalEquiv_apply_toCotangent (p : P) (hp : p ∈ RingHom.ker π) :
    chartConormalEquiv i hV hU hpre eV π hπ hπ_surj ((RingHom.ker π).toCotangent ⟨p, hp⟩) =
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre.symm).op
        (i.pullbackSections i.ker.sheaf V (i.ker.sectionMk (eV p)
          ((Scheme.Hom.mem_ker_sections_iff i).mpr <|
            (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
              (X.presheaf.map (eqToHom hpre.symm).op)).1).mp (by rw [← hπ p]; exact hp)))) := by
  have hm : eV p ∈ i.ker.sections V := (Scheme.Hom.mem_ker_sections_iff i).mpr <|
    (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (X.presheaf.map (eqToHom hpre.symm).op)).1).mp (by rw [← hπ p]; exact hp)
  change chartConormalEquivAux i hV hU hpre eV π hπ hπ_surj
      ((quotientTensorIdealEquivCotangent (RingHom.ker π)).symm
        ((RingHom.ker π).toCotangent ⟨p, hp⟩)) = _
  rw [quotientTensorIdealEquivCotangent_symm_toCotangent,
    chartConormalEquivAux_tmul i hV hU hpre eV π hπ hπ_surj 1 ⟨p, hp⟩ hm]
  have h1' : (((RingHom.quotientKerEquivOfSurjective hπ_surj).trans
      (X.presheaf.mapIso (eqToIso hpre.symm).op).commRingCatIsoToRingEquiv.symm) 1) =
      (1 : Γ(X, i ⁻¹ᵁ V)) := map_one _
  exact (congrArg (fun c => ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map
    (eqToHom hpre.symm).op (i.pullbackSectionsEquiv i.ker.sheaf hV (hpre.symm ▸ hU)
      (c ⊗ₜ[Γ(Y, V), (i.app V).hom] i.ker.sectionMk (eV p) hm))) h1').trans
    (congrArg _ (i.pullbackSectionsEquiv_one_tmul i.ker.sheaf hV (hpre.symm ▸ hU) _))

/-- Chart normal-section equivalence: identifies `Γ(i.normalSheaf, U)` with
`I.Cotangent →ₗ[P ⧸ I] (P ⧸ I)`, semilinearly over `eB.symm : Γ(X, U) ≃+* P ⧸ I`
(see `chartNormalEquiv_smul`). -/
def chartNormalEquiv :
    Γ(i.normalSheaf, U) ≃+
      ((RingHom.ker π).Cotangent →ₗ[P ⧸ RingHom.ker π] (P ⧸ RingHom.ker π)) := by
  let I := RingHom.ker π
  let eB : (P ⧸ I) ≃+* Γ(X, U) := RingHom.quotientKerEquivOfSurjective hπ_surj
  let eCon := chartConormalEquiv i hV hU hpre eV π hπ hπ_surj
  let eEv := evalIhomEquivOfIsAffineOpen ((Scheme.Modules.pullback i).obj i.ker.sheaf)
    (𝟙_ X.Modules) hU
  let conj : (Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, U) →ₗ[Γ(X, U)] Γ(X, U)) ≃+
      (I.Cotangent →ₗ[P ⧸ I] (P ⧸ I)) :=
    { toFun := fun φ =>
        { toFun := fun z => eB.symm (φ (eCon z))
          map_add' := fun z₁ z₂ => by rw [map_add, map_add, map_add]
          map_smul' := fun b z => by
            rw [RingHom.id_apply, chartConormalEquiv_smul, φ.map_smul, smul_eq_mul, map_mul,
              eB.symm_apply_apply]
            rfl }
      invFun := fun ξ =>
        { toFun := fun w => eB (ξ (eCon.symm w))
          map_add' := fun w₁ w₂ => by rw [map_add, map_add, map_add]
          map_smul' := fun r w => by
            rw [RingHom.id_apply, chartConormalEquiv_symm_smul, ξ.map_smul, smul_eq_mul, map_mul,
              eB.apply_symm_apply]
            rfl }
      left_inv := fun φ => LinearMap.ext fun w => by
        change eB (eB.symm (φ (eCon (eCon.symm w)))) = φ w
        rw [eCon.apply_symm_apply, eB.apply_symm_apply]
      right_inv := fun ξ => LinearMap.ext fun z => by
        change eB.symm (eB (ξ (eCon.symm (eCon z)))) = ξ z
        rw [eCon.symm_apply_apply, eB.symm_apply_apply]
      map_add' := fun φ₁ φ₂ => LinearMap.ext fun z => by
        change eB.symm (φ₁ (eCon z) + φ₂ (eCon z)) = eB.symm (φ₁ (eCon z)) + eB.symm (φ₂ (eCon z))
        rw [map_add] }
  exact eEv.toAddEquiv.trans conj

lemma chartNormalEquiv_smul (r : Γ(X, U)) (s : Γ(i.normalSheaf, U)) :
    chartNormalEquiv i hV hU hpre eV π hπ hπ_surj (r • s) =
      (RingHom.quotientKerEquivOfSurjective hπ_surj).symm r •
        chartNormalEquiv i hV hU hpre eV π hπ hπ_surj s := by
  ext z
  let s' : Γ((ihom ((Scheme.Modules.pullback i).obj i.ker.sheaf)).obj (𝟙_ X.Modules), U) := s
  let w := chartConormalEquiv i hV hU hpre eV π hπ hπ_surj z
  let y : Γ(X, U) := evalIhomApp ((Scheme.Modules.pullback i).obj i.ker.sheaf) (𝟙_ X.Modules) U s' w
  have h1 := (evalIhomApp ((Scheme.Modules.pullback i).obj i.ker.sheaf) (𝟙_ X.Modules) U).map_smul
    r s'
  have h2 : evalIhomApp ((Scheme.Modules.pullback i).obj i.ker.sheaf) (𝟙_ X.Modules) U (r • s') w =
      r * y := by
    rw [h1]; rfl
  change (RingHom.quotientKerEquivOfSurjective hπ_surj).symm
      (evalIhomApp ((Scheme.Modules.pullback i).obj i.ker.sheaf) (𝟙_ X.Modules) U (r • s') w) = _
  rw [h2, map_mul]
  rfl

/-- Key evaluation formula for `chartNormalEquiv`: recovers `evalIhomApp` on pulled-back ideal
sections. -/
lemma chartNormalEquiv_apply_toCotangent
    (s : Γ(i.normalSheaf, U)) (p : P) (hp : p ∈ RingHom.ker π) :
    RingHom.quotientKerEquivOfSurjective hπ_surj
        (chartNormalEquiv i hV hU hpre eV π hπ hπ_surj s ((RingHom.ker π).toCotangent ⟨p, hp⟩)) =
      evalIhomApp ((Scheme.Modules.pullback i).obj i.ker.sheaf) (𝟙_ X.Modules) U s
        (((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre.symm).op
          (i.pullbackSections i.ker.sheaf V (i.ker.sectionMk (eV p)
            ((Scheme.Hom.mem_ker_sections_iff i).mpr <|
              (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
                (X.presheaf.map (eqToHom hpre.symm).op)).1).mp (by rw [← hπ p]; exact hp))))) := by
  let s' : Γ((ihom ((Scheme.Modules.pullback i).obj i.ker.sheaf)).obj (𝟙_ X.Modules), U) := s
  let w := chartConormalEquiv i hV hU hpre eV π hπ hπ_surj ((RingHom.ker π).toCotangent ⟨p, hp⟩)
  change (RingHom.quotientKerEquivOfSurjective hπ_surj)
      ((RingHom.quotientKerEquivOfSurjective hπ_surj).symm
        (evalIhomApp ((Scheme.Modules.pullback i).obj i.ker.sheaf) (𝟙_ X.Modules) U s' w)) = _
  refine ((RingHom.quotientKerEquivOfSurjective hπ_surj).apply_symm_apply _).trans ?_
  exact congrArg
    (evalIhomApp ((Scheme.Modules.pullback i).obj i.ker.sheaf) (𝟙_ X.Modules) U s')
    (chartConormalEquiv_apply_toCotangent i hV hU hpre eV π hπ hπ_surj p hp)

end ChartConormal

/-- Compatibility of `chartNormalEquiv` with restriction to a localized basic open `V' ≤ V`. -/
lemma chartNormalEquiv_res_away
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    {V V' : Y.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hVV' : V' ≤ V)
    {U U' : X.Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (hUU' : U' ≤ U)
    (hpre : i ⁻¹ᵁ V = U) (hpre' : i ⁻¹ᵁ V' = U')
    {P : Type u} [CommRing P] (a : P)
    (eV : P ≃+* Γ(Y, V)) (eV' : Localization.Away a ≃+* Γ(Y, V'))
    (heV : ∀ p : P, Y.presheaf.map (homOfLE hVV').op (eV p) = eV' (algebraMap P _ p))
    (π : P →+* Γ(X, U)) (π' : Localization.Away a →+* Γ(X, U'))
    (hπ : ∀ p, π p = X.presheaf.map (eqToHom hpre.symm).op (i.app V (eV p)))
    (hπ' : ∀ z, π' z = X.presheaf.map (eqToHom hpre'.symm).op (i.app V' (eV' z)))
    (hπ_surj : Function.Surjective π) (hπ'_surj : Function.Surjective π')
    (hker : RingHom.ker π' = (RingHom.ker π).map (algebraMap P (Localization.Away a)))
    (s : Γ(i.normalSheaf, U)) :
    equivNormalSection (I := RingHom.ker π')
        (J := (RingHom.ker π).map (algebraMap P (Localization.Away a)))
        (RingEquiv.refl (Localization.Away a)) ((Ideal.map_id _).trans hker)
        (chartNormalEquiv i hV' hU' hpre' eV' π' hπ' hπ'_surj
          (i.normalSheaf.presheaf.map (homOfLE hUU').op s)) =
      locNormalSection (chartNormalEquiv i hV hU hpre eV π hπ hπ_surj s) a := by
  let loc := algebraMap P (Localization.Away a)
  let I := RingHom.ker π
  let I_loc := I.map loc
  let I' := RingHom.ker π'
  have hker_id : I'.map (RingEquiv.refl (Localization.Away a)).toRingHom = I_loc :=
    (Ideal.map_id _).trans hker
  have hπ_comm : ∀ p : P, X.presheaf.map (homOfLE hUU').op (π p) = π' (loc p) := fun p => by
    rw [hπ p, hπ' (loc p), ← heV p]
    have hnat := ConcreteCategory.congr_hom (i.naturality (homOfLE hVV').op) (eV p)
    change X.presheaf.map _ (X.presheaf.map _ (i.app V (eV p))) =
      X.presheaf.map _ (i.app V' (Y.presheaf.map (homOfLE hVV').op (eV p)))
    rw [← X.presheaf.map_comp_apply]
    have hnat' : i.app V' (Y.presheaf.map (homOfLE hVV').op (eV p)) =
        X.presheaf.map (homOfLE (i.preimage_mono hVV')).op (i.app V (eV p)) := hnat
    rw [hnat', ← X.presheaf.map_comp_apply]
    congr 2
  ext z
  obtain ⟨⟨w, hw⟩, rfl⟩ := I_loc.toCotangent_surjective z
  refine Submodule.span_induction (p := fun w (hw : w ∈ I_loc) =>
      equivNormalSection (I := I') (J := I_loc)
          (RingEquiv.refl (Localization.Away a)) hker_id
          (chartNormalEquiv i hV' hU' hpre' eV' π' hπ' hπ'_surj
            (i.normalSheaf.presheaf.map (homOfLE hUU').op s))
          (I_loc.toCotangent ⟨w, hw⟩) =
        locNormalSection (chartNormalEquiv i hV hU hpre eV π hπ hπ_surj s) a
          (I_loc.toCotangent ⟨w, hw⟩))
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : loc p ∈ I' := by
      change loc p ∈ RingHom.ker π'
      rw [hker]
      exact Ideal.mem_map_of_mem loc hp
    have hL := equivNormalSection_apply_toCotangent (I := I') (J := I_loc)
      (RingEquiv.refl (Localization.Away a)) hker_id
      (chartNormalEquiv i hV' hU' hpre' eV' π' hπ' hπ'_surj
        (i.normalSheaf.presheaf.map (homOfLE hUU').op s)) ⟨loc p, hp'⟩
    have hR := locNormalSection_apply_toCotangent
      (chartNormalEquiv i hV hU hpre eV π hπ hπ_surj s) a ⟨p, hp⟩
    refine hL.trans (Eq.trans ?_ hR.symm)
    let eB := RingHom.quotientKerEquivOfSurjective hπ_surj
    let eB' := RingHom.quotientKerEquivOfSurjective hπ'_surj
    let eQ : (Localization.Away a ⧸ I') ≃+* (Localization.Away a ⧸ I_loc) :=
      Ideal.quotientEquiv I' I_loc (RingEquiv.refl _) hker_id.symm
    let φ : (Localization.Away a ⧸ I_loc) ≃+* Γ(X, U') := eQ.symm.trans eB'
    apply φ.injective
    have hcompL : φ (eQ (chartNormalEquiv i hV' hU' hpre' eV' π' hπ' hπ'_surj
          (i.normalSheaf.presheaf.map (homOfLE hUU').op s) (I'.toCotangent ⟨loc p, hp'⟩))) =
        eB' (chartNormalEquiv i hV' hU' hpre' eV' π' hπ' hπ'_surj
          (i.normalSheaf.presheaf.map (homOfLE hUU').op s) (I'.toCotangent ⟨loc p, hp'⟩)) := by
      rw [RingEquiv.trans_apply, eQ.symm_apply_apply]
    have hcompR : ∀ x : P ⧸ I,
        φ (Ideal.Quotient.lift I ((Ideal.Quotient.mk I_loc).comp loc) (fun y hy => by
            rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_map_of_mem loc hy) x) =
        X.presheaf.map (homOfLE hUU').op (eB x) := fun x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change eB' (Ideal.Quotient.mk I' (loc r)) = X.presheaf.map (homOfLE hUU').op (π r)
      exact (hπ_comm r).symm
    rw [hcompL, hcompR,
      chartNormalEquiv_apply_toCotangent i hV' hU' hpre' eV' π' hπ' hπ'_surj _ (loc p) hp',
      chartNormalEquiv_apply_toCotangent i hV hU hpre eV π hπ hπ_surj _ p hp]
    have hm_p : eV p ∈ i.ker.sections V := by
      rw [Scheme.Hom.mem_ker_sections_iff i]
      have hinj := (ConcreteCategory.bijective_of_isIso
        (X.presheaf.map (eqToHom hpre.symm).op)).1
      exact (map_eq_zero_iff _ hinj).mp (by rw [← hπ p]; exact hp)
    have hm_loc : eV' (loc p) ∈ i.ker.sections V' := by
      rw [Scheme.Hom.mem_ker_sections_iff i]
      have hinj := (ConcreteCategory.bijective_of_isIso
        (X.presheaf.map (eqToHom hpre'.symm).op)).1
      exact (map_eq_zero_iff _ hinj).mp (by rw [← hπ' (loc p)]; exact hp')
    have hsec : ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre'.symm).op
        (i.pullbackSections i.ker.sheaf V' (i.ker.sectionMk (eV' (loc p)) hm_loc)) =
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (homOfLE hUU').op
        (((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map (eqToHom hpre.symm).op
          (i.pullbackSections i.ker.sheaf V (i.ker.sectionMk (eV p) hm_p))) := by
      have hres_ker : i.ker.sectionMk (eV' (loc p)) hm_loc =
          i.ker.sheaf.presheaf.map (homOfLE hVV').op (i.ker.sectionMk (eV p) hm_p) := by
        apply i.ker.sheafι_app_injective V'
        have hnatι : i.ker.sheafι.app V'
              (i.ker.sheaf.presheaf.map (homOfLE hVV').op (i.ker.sectionMk (eV p) hm_p)) =
            Y.presheaf.map (homOfLE hVV').op (i.ker.sheafι.app V (i.ker.sectionMk (eV p) hm_p)) :=
          PresheafOfModules.naturality_apply i.ker.sheafι.val (homOfLE hVV').op
            (i.ker.sectionMk (eV p) hm_p)
        rw [i.ker.sheafι_app_sectionMk (eV p) hm_p] at hnatι
        rw [i.ker.sheafι_app_sectionMk]
        exact (heV p).symm.trans hnatι.symm
      rw [hres_ker, ← i.pullbackSections_restrict i.ker.sheaf V (homOfLE hVV')]
      rw [← ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map_comp_apply,
        ← ((Scheme.Modules.pullback i).obj i.ker.sheaf).presheaf.map_comp_apply]
      congr 2
    rw [hsec]
    exact evalIhomApp_res ((Scheme.Modules.pullback i).obj i.ker.sheaf) (𝟙_ X.Modules)
      (homOfLE hUU') s _
  · change equivNormalSection (I := I') (J := I_loc) _ _ _ (I_loc.toCotangent 0) =
      locNormalSection _ _ (I_loc.toCotangent 0)
    simp
  · intro w₁ w₂ hw₁ hw₂ h₁ h₂
    have hsub : (⟨w₁ + w₂, add_mem hw₁ hw₂⟩ : I_loc) = ⟨w₁, hw₁⟩ + ⟨w₂, hw₂⟩ := rfl
    rw [hsub, map_add, map_add, map_add, h₁, h₂]
  · intro c w hw h
    have hsub : (⟨c • w, Submodule.smul_mem I_loc c hw⟩ : I_loc) = c • ⟨w, hw⟩ := rfl
    rw [hsub, map_smul, ← algebraMap_smul (Localization.Away a ⧸ I_loc) c,
      LinearMap.map_smul, LinearMap.map_smul, h]

/-- Compatibility of `chartNormalEquiv` with a coordinate ring automorphism `e : P₀ ≃+* P₁` on the
same open `V`. -/
lemma chartNormalEquiv_comp_ringEquiv
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    {V : Y.Opens} (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U)
    (hpre : i ⁻¹ᵁ V = U) {P₀ P₁ : Type u} [CommRing P₀] [CommRing P₁]
    (e : P₀ ≃+* P₁) (eV₀ : P₀ ≃+* Γ(Y, V)) (eV₁ : P₁ ≃+* Γ(Y, V))
    (heV : ∀ x : P₀, eV₁ (e x) = eV₀ x)
    (π₀ : P₀ →+* Γ(X, U)) (π₁ : P₁ →+* Γ(X, U))
    (hπ₀ : ∀ p, π₀ p = X.presheaf.map (eqToHom hpre.symm).op (i.app V (eV₀ p)))
    (hπ₁ : ∀ p, π₁ p = X.presheaf.map (eqToHom hpre.symm).op (i.app V (eV₁ p)))
    (hπ₀_surj : Function.Surjective π₀) (hπ₁_surj : Function.Surjective π₁)
    (hker : (RingHom.ker π₀).map e.toRingHom = RingHom.ker π₁)
    (s : Γ(i.normalSheaf, U)) :
    equivNormalSection e hker (chartNormalEquiv i hV hU hpre eV₀ π₀ hπ₀ hπ₀_surj s) =
      chartNormalEquiv i hV hU hpre eV₁ π₁ hπ₁ hπ₁_surj s := by
  let I₀ := RingHom.ker π₀
  let I₁ := RingHom.ker π₁
  have hπ_eq : ∀ x : P₀, π₁ (e x) = π₀ x := fun x => by
    rw [hπ₁ (e x), hπ₀ x, heV x]
  ext z
  obtain ⟨⟨y, hy⟩, rfl⟩ := I₁.toCotangent_surjective z
  let x := e.symm y
  have hx : x ∈ I₀ := by
    rw [RingHom.mem_ker, ← hπ_eq x]
    change π₁ (e (e.symm y)) = 0
    rw [e.apply_symm_apply]
    exact hy
  have hex : e x ∈ I₁ := by
    change e x ∈ RingHom.ker π₁
    rw [← hker]
    exact Ideal.mem_map_of_mem e.toRingHom hx
  have hy_eq : (⟨y, hy⟩ : I₁) = ⟨e x, hex⟩ := Subtype.ext (e.apply_symm_apply y).symm
  rw [hy_eq, equivNormalSection_apply_toCotangent e hker _ ⟨x, hx⟩]
  let eB₀ := RingHom.quotientKerEquivOfSurjective hπ₀_surj
  let eB₁ := RingHom.quotientKerEquivOfSurjective hπ₁_surj
  apply eB₁.injective
  have hq : ∀ b : P₀ ⧸ I₀, eB₁ (Ideal.quotientEquiv I₀ I₁ e hker.symm b) = eB₀ b := fun b => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact hπ_eq p
  rw [hq, chartNormalEquiv_apply_toCotangent i hV hU hpre eV₀ π₀ hπ₀ hπ₀_surj s x hx,
    chartNormalEquiv_apply_toCotangent i hV hU hpre eV₁ π₁ hπ₁ hπ₁_surj s (e x) hex]
  congr 3
  apply i.ker.sheafι_app_injective V
  rw [i.ker.sheafι_app_sectionMk, i.ker.sheafι_app_sectionMk]
  exact (heV x).symm

end ChartNormalEquiv

/-! ### Section 4: Projective Charts, Overlap Transition, and Two-Chart Čech Surjectivity -/

section ProjectiveTwoChartNormal

/-- Pulling back `projSpaceChartRingEquiv k r j` along any morphism `i : X ⟶ projectiveSpace k r`
over `Spec k` recovers `InvertibleSheaf.projectiveSpaceChartHom`. -/
lemma projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv
    {k : Type u} [Field k] {r : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [i.IsOver (Spec (.of k))] (j : Fin (r + 1)) :
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    let V := projectiveSpaceBasicOpen k r j
    let U := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j)
    have hpre : i ⁻¹ᵁ V = U := by
      have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k)
        Sf.sections Sf.isGeneratingSectionFamily j
      rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i] at h
    ∀ p : MvPolynomial (Fin r) k,
      InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections j p =
        X.presheaf.map (eqToHom hpre.symm).op (i.app V (projSpaceChartRingEquiv k r j p)) := by
  intro Sf V U hpre p
  let L := Sf.lineBundle
  let s := Sf.sections
  let hs := Sf.isGeneratingSectionFamily
  have hrec := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i
  have hres := L.resLE_toProjectiveSpace_comp_chartIsoSpec (R := k) s hs j
  have hres_i : i.resLE V U hpre.ge ≫ (projectiveSpaceChartIsoSpec k r j).hom =
      U.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom k L s j)) := by
    have h1 : (L.toProjectiveSpace k s hs).resLE V U
        (L.toProjectiveSpace_preimage_basicOpen s hs j).ge = i.resLE V U hpre.ge := by
      rw [← cancel_mono V.ι, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, hrec]
    rwa [h1] at hres
  have happ := congrArg (fun f => (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) k))).inv ≫
      f.appTop ≫ U.topIso.hom) hres_i
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at happ
  have hresTop : (i.resLE V U hpre.ge).appTop =
      V.topIso.hom ≫ i.appLE V U hpre.ge ≫ U.topIso.inv :=
    Scheme.Hom.resLE_app_top i hpre.ge
  rw [hresTop] at happ
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at happ
  rw [U.toSpecΓ_appTop] at happ
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at happ
  have hrhs : (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) k))).inv ≫
      (Spec.map (CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom k L s j))).appTop ≫
      (Scheme.ΓSpecIso Γ(X, U)).hom =
      CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom k L s j) := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    change CommRingCat.ofHom _ ≫ (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Scheme.ΓSpecIso Γ(X, U)).hom = _
    rw [Iso.inv_hom_id, Category.comp_id]
  rw [hrhs] at happ
  refine (ConcreteCategory.congr_hom happ p).symm.trans ?_
  change X.presheaf.map (homOfLE hpre.ge).op (i.app V (projSpaceChartRingEquiv k r j p)) = _
  congr 2

/-- On `Y = projectiveSpace k r`, the standard chart coordinate ring equivalences on `V₀` and `V₁`
extend to `Localization.Away (X 0) ≃+* Γ(Y, V₀ ⊓ V₁)` intertwined by `projChartOverlapEquiv k r`. -/
theorem projectiveSpace_overlap_ringEquivs (k : Type u) [Field k] (r : ℕ) [NeZero r] :
    let Y := projectiveSpace k r
    let V₀ := projectiveSpaceBasicOpen k r 0
    let V₁ := projectiveSpaceBasicOpen k r 1
    let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
    IsAffineOpen (V₀ ⊓ V₁) ∧
    ∃ (eV₀_ov eV₁_ov : Localization.Away x₀ ≃+* Γ(Y, V₀ ⊓ V₁)),
      (∀ p, Y.presheaf.map (homOfLE inf_le_left).op (projSpaceChartRingEquiv k r 0 p) =
        eV₀_ov (algebraMap _ _ p)) ∧
      (∀ p, Y.presheaf.map (homOfLE inf_le_right).op (projSpaceChartRingEquiv k r 1 p) =
        eV₁_ov (algebraMap _ _ p)) ∧
      (∀ z, eV₁_ov (projChartOverlapEquiv k r z) = eV₀_ov z) := by
  intro Y V₀ V₁ x₀
  have h1val : (1 : Fin (r + 1)).val = 1 := by
    have hrpos : 1 < r + 1 := by have := NeZero.pos r; omega
    exact Nat.mod_eq_of_lt hrpos
  have h0_succ : (0 : Fin (r + 1)).succAbove (0 : Fin r) = 1 := by
    ext; simp [Fin.succAbove]
  have h1_succ : (1 : Fin (r + 1)).succAbove (0 : Fin r) = 0 := by
    ext
    have hlt : (0 : Fin r).castSucc < (1 : Fin (r + 1)) := by
      change 0 < (1 : Fin (r + 1)).val
      rw [h1val]; omega
    simp [Fin.succAbove_of_castSucc_lt _ _ hlt]
  have hsucc_eq : ∀ j : Fin r, j ≠ 0 →
      (1 : Fin (r + 1)).succAbove j = (0 : Fin (r + 1)).succAbove j := fun j hj => by
    have hle : (1 : Fin (r + 1)) ≤ j.castSucc := by
      change (1 : Fin (r + 1)).val ≤ j.val
      rw [h1val]
      have : j.val ≠ 0 := fun h => hj (Fin.ext h)
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_zero]
  let Sf := (projectiveSpaceUniversalFamily k r).pullback (𝟙 Y)
  let L := Sf.lineBundle
  let s := Sf.sections
  let hs := Sf.isGeneratingSectionFamily
  have hpre₀ : (𝟙 Y) ⁻¹ᵁ V₀ = L.obj.nonvanishingLocus (s 0) := by
    have h := L.toProjectiveSpace_preimage_basicOpen (R := k) s hs 0
    rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) (𝟙 Y)] at h
  have hpre₁ : (𝟙 Y) ⁻¹ᵁ V₁ = L.obj.nonvanishingLocus (s 1) := by
    have h := L.toProjectiveSpace_preimage_basicOpen (R := k) s hs 1
    rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) (𝟙 Y)] at h
  have hV₀_eq : V₀ = L.obj.nonvanishingLocus (s 0) := hpre₀
  have hV₁_eq : V₁ = L.obj.nonvanishingLocus (s 1) := hpre₁
  have hπ₀_eq : ∀ p, InvertibleSheaf.projectiveSpaceChartHom k L s 0 p =
      Y.presheaf.map (eqToHom hV₀_eq.symm).op (projSpaceChartRingEquiv k r 0 p) := fun p =>
    projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv (𝟙 Y) 0 p
  have hπ₁_eq : ∀ p, InvertibleSheaf.projectiveSpaceChartHom k L s 1 p =
      Y.presheaf.map (eqToHom hV₁_eq.symm).op (projSpaceChartRingEquiv k r 1 p) := fun p =>
    projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv (𝟙 Y) 1 p
  have hbo₀ : Y.basicOpen (projSpaceChartRingEquiv k r 0 x₀) = V₀ ⊓ V₁ := by
    have h1 := Y.basicOpen_res_eq (projSpaceChartRingEquiv k r 0 x₀) (eqToHom hV₀_eq.symm).op
    rw [← hπ₀_eq x₀, InvertibleSheaf.projectiveSpaceChartHom_X, h0_succ,
      InvertibleSheaf.basicOpen_sectionRatio, ← hV₀_eq, ← hV₁_eq] at h1
    exact h1.symm
  have hbo₁ : Y.basicOpen (projSpaceChartRingEquiv k r 1 x₀) = V₀ ⊓ V₁ := by
    have h1 := Y.basicOpen_res_eq (projSpaceChartRingEquiv k r 1 x₀) (eqToHom hV₁_eq.symm).op
    rw [← hπ₁_eq x₀, InvertibleSheaf.projectiveSpaceChartHom_X, h1_succ,
      InvertibleSheaf.basicOpen_sectionRatio, inf_comm, ← hV₀_eq, ← hV₁_eq] at h1
    exact h1.symm
  have haff₀ : IsAffineOpen V₀ := isAffineOpen_projectiveSpaceBasicOpen k r 0
  have haff₁ : IsAffineOpen V₁ := isAffineOpen_projectiveSpaceBasicOpen k r 1
  have haff_ov : IsAffineOpen (V₀ ⊓ V₁) := hbo₀ ▸ haff₀.basicOpen _
  refine ⟨haff_ov, ?_⟩
  let res₀ : Γ(Y, V₀) →+* Γ(Y, V₀ ⊓ V₁) := (Y.presheaf.map (homOfLE inf_le_left).op).hom
  let res₁ : Γ(Y, V₁) →+* Γ(Y, V₀ ⊓ V₁) := (Y.presheaf.map (homOfLE inf_le_right).op).hom
  have mkLoc : ∀ (V : Y.Opens) (hV : IsAffineOpen V) (eV : MvPolynomial (Fin r) k ≃+* Γ(Y, V))
      (hle : V₀ ⊓ V₁ ≤ V) (res : Γ(Y, V) →+* Γ(Y, V₀ ⊓ V₁))
      (hres : res = (Y.presheaf.map (homOfLE hle).op).hom)
      (hbo : Y.basicOpen (eV x₀) = V₀ ⊓ V₁),
      ∃ e_ov : Localization.Away x₀ ≃+* Γ(Y, V₀ ⊓ V₁),
        ∀ p, res (eV p) = e_ov (algebraMap _ _ p) := fun V hV eV hle res hres hbo => by
    let _ : Algebra Γ(Y, V) Γ(Y, Y.basicOpen (eV x₀)) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le _)).op).hom.toAlgebra
    let _ : Algebra Γ(Y, V) Γ(Y, V₀ ⊓ V₁) := res.toAlgebra
    have _ : IsLocalization.Away (eV x₀) Γ(Y, Y.basicOpen (eV x₀)) :=
      hV.isLocalization_basicOpen (eV x₀)
    let eIso := Y.presheaf.mapIso (eqToIso hbo.symm).op
    let eAlg : Γ(Y, Y.basicOpen (eV x₀)) ≃ₐ[Γ(Y, V)] Γ(Y, V₀ ⊓ V₁) :=
      { eIso.commRingCatIsoToRingEquiv with
        commutes' := fun a => by
          change (Y.presheaf.map (homOfLE (Y.basicOpen_le _)).op ≫
            Y.presheaf.map (eqToHom hbo.symm).op) a = res a
          rw [hres, ← Functor.map_comp]
          rfl }
    have _ : IsLocalization.Away (eV x₀) Γ(Y, V₀ ⊓ V₁) :=
      IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (eV x₀)) eAlg
    let _ : Algebra (MvPolynomial (Fin r) k) Γ(Y, V₀ ⊓ V₁) := (res.comp eV.toRingHom).toAlgebra
    have _ : IsLocalization.Away x₀ Γ(Y, V₀ ⊓ V₁) :=
      { map_units := fun ⟨_, m, hm⟩ => by
          subst hm
          change IsUnit (res (eV (x₀ ^ m)))
          rw [map_pow, map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, V₀ ⊓ V₁)) (eV x₀)).pow m
        surj := fun z => by
          obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hz⟩ :=
            IsLocalization.surj (Submonoid.powers (eV x₀)) z
          refine ⟨⟨eV.symm a, ⟨x₀ ^ m, m, rfl⟩⟩, ?_⟩
          dsimp only at hz ⊢
          change z * res (eV (x₀ ^ m)) = res (eV (eV.symm a))
          rw [eV.apply_symm_apply, map_pow]
          exact hz
        exists_of_eq := fun {p q} hpq => by
          have h1 : res (eV p) = res (eV q) := hpq
          obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
            (IsLocalization.eq_iff_exists (Submonoid.powers (eV x₀)) Γ(Y, V₀ ⊓ V₁)).mp h1
          dsimp only at hm
          refine ⟨⟨x₀ ^ m, m, rfl⟩, eV.injective ?_⟩
          rw [map_mul, map_mul, map_pow]
          exact hm }
    let e_ov : Localization.Away x₀ ≃+* Γ(Y, V₀ ⊓ V₁) :=
      (IsLocalization.algEquiv (Submonoid.powers x₀) (Localization.Away x₀)
        Γ(Y, V₀ ⊓ V₁)).toRingEquiv
    exact ⟨e_ov, fun p => ((IsLocalization.algEquiv (Submonoid.powers x₀)
      (Localization.Away x₀) Γ(Y, V₀ ⊓ V₁)).commutes p).symm⟩
  obtain ⟨eV₀_ov, he₀⟩ :=
    mkLoc V₀ haff₀ (projSpaceChartRingEquiv k r 0) inf_le_left res₀ rfl hbo₀
  obtain ⟨eV₁_ov, he₁⟩ :=
    mkLoc V₁ haff₁ (projSpaceChartRingEquiv k r 1) inf_le_right res₁ rfl hbo₁
  refine ⟨eV₀_ov, eV₁_ov, he₀, he₁, ?_⟩
  suffices hcomp : eV₀_ov.toRingHom.comp (projChartOverlapEquiv k r).toRingHom = eV₁_ov.toRingHom by
    intro z
    have hz := RingHom.congr_fun hcomp (projChartOverlapEquiv k r z)
    rw [RingHom.comp_apply] at hz
    change eV₀_ov (projChartOverlapEquiv k r (projChartOverlapEquiv k r z)) =
      eV₁_ov (projChartOverlapEquiv k r z) at hz
    rw [projChartOverlapEquiv_apply_apply k r z] at hz
    exact hz.symm
  have hle₀ : V₀ ⊓ V₁ ≤ L.obj.nonvanishingLocus (s 0) := inf_le_left.trans hV₀_eq.le
  have hle₁ : V₀ ⊓ V₁ ≤ L.obj.nonvanishingLocus (s 1) := inf_le_right.trans hV₁_eq.le
  have hres_eq₀ : ∀ p, eV₀_ov (algebraMap _ _ p) =
      Y.presheaf.map (homOfLE hle₀).op (InvertibleSheaf.projectiveSpaceChartHom k L s 0 p) := by
    intro p
    rw [← he₀ p, hπ₀_eq p]
    change Y.presheaf.map _ (projSpaceChartRingEquiv k r 0 p) =
      Y.presheaf.map _ (Y.presheaf.map _ (projSpaceChartRingEquiv k r 0 p))
    rw [← Y.presheaf.map_comp_apply]
    congr 2
  have hres_eq₁ : ∀ p, eV₁_ov (algebraMap _ _ p) =
      Y.presheaf.map (homOfLE hle₁).op (InvertibleSheaf.projectiveSpaceChartHom k L s 1 p) := by
    intro p
    rw [← he₁ p, hπ₁_eq p]
    change Y.presheaf.map _ (projSpaceChartRingEquiv k r 1 p) =
      Y.presheaf.map _ (Y.presheaf.map _ (projSpaceChartRingEquiv k r 1 p))
    rw [← Y.presheaf.map_comp_apply]
    congr 2
  have hres₀_X0 : eV₀_ov (algebraMap _ _ x₀) = L.sectionRatio (s 0) (s 1) hle₀ := by
    rw [hres_eq₀ x₀, InvertibleSheaf.projectiveSpaceChartHom_X, h0_succ]
    exact InvertibleSheaf.sectionRatio_res L (s 0) (s 1) le_rfl (homOfLE hle₀)
  have hres₁_X0 : eV₁_ov (algebraMap _ _ x₀) = L.sectionRatio (s 1) (s 0) hle₁ := by
    rw [hres_eq₁ x₀, InvertibleSheaf.projectiveSpaceChartHom_X, h1_succ]
    exact InvertibleSheaf.sectionRatio_res L (s 1) (s 0) le_rfl (homOfLE hle₁)
  have hprod : eV₀_ov (algebraMap _ _ x₀) * eV₁_ov (algebraMap _ _ x₀) = 1 := by
    rw [hres₀_X0, hres₁_X0]
    exact (InvertibleSheaf.overlapRatioUnit L (s 0) (s 1) hle₀ hle₁).inv_mul
  have hinv : eV₀_ov (IsLocalization.Away.invSelf x₀) = eV₁_ov (algebraMap _ _ x₀) := by
    have hm : eV₀_ov (algebraMap _ _ x₀) * eV₀_ov (IsLocalization.Away.invSelf x₀) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf x₀, map_one]
    have h1 := congrArg (eV₁_ov (algebraMap _ _ x₀) * ·) hm
    rw [← mul_assoc, mul_comm (eV₁_ov _), hprod, one_mul, mul_one] at h1
    exact h1
  apply IsLocalization.ringHom_ext (Submonoid.powers x₀)
  apply MvPolynomial.ringHom_ext
  · intro c
    change eV₀_ov (projChartOverlapEquiv k r (algebraMap _ _ (MvPolynomial.C c))) =
      eV₁_ov (algebraMap _ _ (MvPolynomial.C c))
    rw [projChartOverlapEquiv_algebraMap, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k), MvPolynomial.algebraMap_eq]
    rw [hres_eq₀, hres_eq₁, InvertibleSheaf.projectiveSpaceChartHom_C,
      InvertibleSheaf.projectiveSpaceChartHom_C]
    have hn₀ := ConcreteCategory.congr_hom
      ((Y.baseRingToStructurePresheaf k).naturality (homOfLE hle₀).op) c
    have hn₁ := ConcreteCategory.congr_hom
      ((Y.baseRingToStructurePresheaf k).naturality (homOfLE hle₁).op) c
    simp only [Functor.const_obj_map, CommRingCat.hom_comp, RingHom.comp_apply] at hn₀ hn₁
    exact hn₀.symm.trans hn₁
  · intro j
    change eV₀_ov (projChartOverlapEquiv k r (algebraMap _ _ (MvPolynomial.X j))) =
      eV₁_ov (algebraMap _ _ (MvPolynomial.X j))
    rw [projChartOverlapEquiv_algebraMap]
    by_cases hj : j = 0
    · subst hj
      rw [projChartOverlapBaseHom_X_zero, hinv]
    · rw [projChartOverlapBaseHom_X_ne_zero k r hj, map_mul, hinv, hres₁_X0,
        hres_eq₀, hres_eq₁, InvertibleSheaf.projectiveSpaceChartHom_X,
        InvertibleSheaf.projectiveSpaceChartHom_X, hsucc_eq j hj,
        InvertibleSheaf.sectionRatio_res L (s 0) _ le_rfl (homOfLE hle₀),
        InvertibleSheaf.sectionRatio_res L (s 1) _ le_rfl (homOfLE hle₁)]
      exact InvertibleSheaf.eq_sectionRatio_of_smul_eq L (s 1)
        (s ((0 : Fin (r + 1)).succAbove j)) hle₁ (by
          rw [mul_smul, InvertibleSheaf.sectionRatio_smul, InvertibleSheaf.sectionRatio_smul])

private lemma chart_overlap_surj_and_ker
    {X Y : Scheme.{u}} (i : X ⟶ Y) {V Vov : Y.Opens} {U Uov : X.Opens}
    (hU : IsAffineOpen U) (hVV : Vov ≤ V) (hUU : Uov ≤ U)
    (hpre : i ⁻¹ᵁ V = U) (hpre_ov : i ⁻¹ᵁ Vov = Uov)
    {P : Type u} [CommRing P] (a : P)
    (eV : P ≃+* Γ(Y, V)) (eV_ov : Localization.Away a ≃+* Γ(Y, Vov))
    (heV : ∀ p, Y.presheaf.map (homOfLE hVV).op (eV p) = eV_ov (algebraMap P _ p))
    (π : P →+* Γ(X, U))
    (hπ : ∀ p, π p = X.presheaf.map (eqToHom hpre.symm).op (i.app V (eV p)))
    (hπ_surj : Function.Surjective π) (hbo : X.basicOpen (π a) = Uov) :
    let π_ov : Localization.Away a →+* Γ(X, Uov) :=
      ((X.presheaf.map (eqToHom hpre_ov.symm).op).hom.comp (i.app Vov).hom).comp eV_ov.toRingHom
    Function.Surjective π_ov ∧
      RingHom.ker π_ov = (RingHom.ker π).map (algebraMap P (Localization.Away a)) := by
  intro π_ov
  let loc := algebraMap P (Localization.Away a)
  let res : Γ(X, U) →+* Γ(X, Uov) := (X.presheaf.map (homOfLE hUU).op).hom
  have hcomm : ∀ p, res (π p) = π_ov (loc p) := fun p => by
    change X.presheaf.map (homOfLE hUU).op (π p) =
      X.presheaf.map (eqToHom hpre_ov.symm).op (i.app Vov (eV_ov (loc p)))
    rw [hπ p, ← heV p]
    have hnat : i.app Vov (Y.presheaf.map (homOfLE hVV).op (eV p)) =
        X.presheaf.map (homOfLE (i.preimage_mono hVV)).op (i.app V (eV p)) :=
      ConcreteCategory.congr_hom (i.naturality (homOfLE hVV).op) (eV p)
    rw [hnat, ← X.presheaf.map_comp_apply, ← X.presheaf.map_comp_apply]
    congr 2
  let _ : Algebra Γ(X, U) Γ(X, X.basicOpen (π a)) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le _)).op).hom.toAlgebra
  let _ : Algebra Γ(X, U) Γ(X, Uov) := res.toAlgebra
  have _ : IsLocalization.Away (π a) Γ(X, X.basicOpen (π a)) := hU.isLocalization_basicOpen (π a)
  let eIso := X.presheaf.mapIso (eqToIso hbo.symm).op
  let eAlg : Γ(X, X.basicOpen (π a)) ≃ₐ[Γ(X, U)] Γ(X, Uov) :=
    { eIso.commRingCatIsoToRingEquiv with
      commutes' := fun x => by
        change (X.presheaf.map (homOfLE (X.basicOpen_le _)).op ≫
          X.presheaf.map (eqToHom hbo.symm).op) x = res x
        rw [← Functor.map_comp]; rfl }
  have _ : IsLocalization.Away (π a) Γ(X, Uov) :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (π a)) eAlg
  refine ⟨fun y => ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨⟨c, ⟨_, m, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (π a)) y
    dsimp only at hy
    obtain ⟨p, rfl⟩ := hπ_surj c
    refine ⟨loc p * IsLocalization.Away.invSelf a ^ m, ?_⟩
    have hmul : π_ov (loc a) * π_ov (IsLocalization.Away.invSelf a) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf a, map_one]
    have h1 : y * res (π a) ^ m = π_ov (loc p) := by
      rw [← hcomm p, ← map_pow res (π a) m]; exact hy
    have h2 := congrArg (· * π_ov (IsLocalization.Away.invSelf a) ^ m) h1
    rw [mul_assoc, hcomm a, ← mul_pow, hmul, one_pow, mul_one, ← map_pow, ← map_mul] at h2
    exact h2.symm
  · intro z hz
    rw [RingHom.mem_ker] at hz
    obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hz_eq⟩ := IsLocalization.surj (Submonoid.powers a) z
    dsimp only at hz_eq
    have hp0 : res (π p) = 0 := by
      have h1 := congrArg π_ov hz_eq
      rw [map_mul, hz, zero_mul, ← hcomm p] at h1
      exact h1.symm
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (π a)) Γ(X, Uov) (π p)).mp hp0
    have hker_p : a ^ n * p ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_mul, map_pow]; exact hn
    have hz_form : z = loc (a ^ n * p) * IsLocalization.Away.invSelf a ^ (n + m) := by
      have h1 := congrArg (· * IsLocalization.Away.invSelf a ^ m) hz_eq
      rw [mul_assoc, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf a,
        one_pow, mul_one] at h1
      rw [h1, map_mul, map_pow, pow_add, ← mul_assoc, mul_comm (loc _ ^ n), mul_assoc,
        mul_assoc, ← mul_assoc (loc _ ^ n), ← mul_pow, IsLocalization.Away.mul_invSelf a,
        one_pow, one_mul]
    rw [hz_form]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem loc hker_p)
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change π_ov (loc p) = 0
    rw [← hcomm p, RingHom.mem_ker.mp hp, map_zero]

/-- Bundled two-chart normal-section comparison for a closed immersion `i : X ⟶ projectiveSpace k r`
over `Spec k` whose charts `U₀, U₁` cover `X`. Provides:
- `NormalPairGlued` for the chart restrictions of any global section `ξ : Γ(i.normalSheaf, ⊤)`
- `TwoChartNormalCechSurj` whenever `Subsingleton (Scheme.Modules.Cohomology i.normalSheaf 1)`. -/
theorem twoChartNormal_gluing_and_cech
    {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤) :
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    let U₀ := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0)
    let U₁ := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1)
    let π₀ := InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections 0
    let π₁ := InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections 1
    let I₀ := RingHom.ker π₀
    let I₁ := RingHom.ker π₁
    let hglue := (twoChartOverlap_ker_eq i).2.2
    let haff₀ := (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 0).1
    let hsurj₀ := (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 0).2
    let haff₁ := (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 1).1
    let hsurj₁ := (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 1).2
    have hpre₀ : i ⁻¹ᵁ projectiveSpaceBasicOpen k r 0 = U₀ := by
      have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k)
        Sf.sections Sf.isGeneratingSectionFamily 0
      rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i] at h
    have hpre₁ : i ⁻¹ᵁ projectiveSpaceBasicOpen k r 1 = U₁ := by
      have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k)
        Sf.sections Sf.isGeneratingSectionFamily 1
      rwa [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i] at h
    let eN₀ := chartNormalEquiv i (isAffineOpen_projectiveSpaceBasicOpen k r 0) haff₀ hpre₀
      (projSpaceChartRingEquiv k r 0) π₀
      (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i 0) hsurj₀
    let eN₁ := chartNormalEquiv i (isAffineOpen_projectiveSpaceBasicOpen k r 1) haff₁ hpre₁
      (projSpaceChartRingEquiv k r 1) π₁
      (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i 1) hsurj₁
    (∀ s : Γ(i.normalSheaf, ⊤),
      NormalPairGlued I₀ I₁ hglue
        (eN₀ (i.normalSheaf.presheaf.map U₀.leTop.op s))
        (eN₁ (i.normalSheaf.presheaf.map U₁.leTop.op s))) ∧
    (Subsingleton (Scheme.Modules.Cohomology i.normalSheaf 1) →
      TwoChartNormalCechSurj I₀ I₁ hglue) := by
  intro Sf U₀ U₁ π₀ π₁ I₀ I₁ hglue haff₀ hsurj₀ haff₁ hsurj₁ hpre₀ hpre₁ eN₀ eN₁
  let V₀ := projectiveSpaceBasicOpen k r 0
  let V₁ := projectiveSpaceBasicOpen k r 1
  let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
  let loc := algebraMap (MvPolynomial (Fin r) k) (Localization.Away x₀)
  obtain ⟨hVov_aff, eV₀_ov, eV₁_ov, heV₀_ov, heV₁_ov, heV_glue⟩ :=
    projectiveSpace_overlap_ringEquivs k r
  have hpre_ov : i ⁻¹ᵁ (V₀ ⊓ V₁) = U₀ ⊓ U₁ := by rw [← hpre₀, ← hpre₁]; rfl
  have hUov_aff : IsAffineOpen (U₀ ⊓ U₁) := hpre_ov ▸ hVov_aff.preimage i
  let π₀_ov : Localization.Away x₀ →+* Γ(X, U₀ ⊓ U₁) :=
    ((X.presheaf.map (eqToHom hpre_ov.symm).op).hom.comp (i.app (V₀ ⊓ V₁)).hom).comp
      eV₀_ov.toRingHom
  let π₁_ov : Localization.Away x₀ →+* Γ(X, U₀ ⊓ U₁) :=
    ((X.presheaf.map (eqToHom hpre_ov.symm).op).hom.comp (i.app (V₀ ⊓ V₁)).hom).comp
      eV₁_ov.toRingHom
  obtain ⟨hsurj₀_ov, hker₀_ov⟩ := chart_overlap_surj_and_ker i haff₀ inf_le_left inf_le_left
    hpre₀ hpre_ov x₀ (projSpaceChartRingEquiv k r 0) eV₀_ov heV₀_ov π₀
    (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i 0) hsurj₀ (twoChartOverlap_ker_eq i).1
  obtain ⟨hsurj₁_ov, hker₁_ov⟩ := chart_overlap_surj_and_ker i haff₁ inf_le_right inf_le_right
    hpre₁ hpre_ov x₀ (projSpaceChartRingEquiv k r 1) eV₁_ov heV₁_ov π₁
    (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i 1) hsurj₁
    (twoChartOverlap_ker_eq i).2.1
  have hker₀_ov' : RingHom.ker π₀_ov = I₀.map loc := hker₀_ov
  have hker₁_ov' : RingHom.ker π₁_ov = I₁.map loc := hker₁_ov
  have hker₀_id : (RingHom.ker π₀_ov).map (RingEquiv.refl _).toRingHom = I₀.map loc :=
    (Ideal.map_id _).trans hker₀_ov'
  have hker₁_id : (RingHom.ker π₁_ov).map (RingEquiv.refl _).toRingHom = I₁.map loc :=
    (Ideal.map_id _).trans hker₁_ov'
  have hker₁_id_symm : (I₁.map loc).map (RingEquiv.refl _).toRingHom = RingHom.ker π₁_ov :=
    (Ideal.map_id _).trans hker₁_ov'.symm
  let eN₀_ov := chartNormalEquiv i hVov_aff hUov_aff hpre_ov eV₀_ov π₀_ov (fun _ => rfl) hsurj₀_ov
  let eN₁_ov := chartNormalEquiv i hVov_aff hUov_aff hpre_ov eV₁_ov π₁_ov (fun _ => rfl) hsurj₁_ov
  have hker_ov_glue : (RingHom.ker π₀_ov).map (projChartOverlapEquiv k r).toRingHom =
      RingHom.ker π₁_ov := by
    rw [hker₀_ov', hker₁_ov']; exact hglue
  have hres₀_eq : ∀ s₀ : Γ(i.normalSheaf, U₀),
      equivNormalSection (I := RingHom.ker π₀_ov) (J := I₀.map loc) (RingEquiv.refl _) hker₀_id
          (eN₀_ov (i.normalSheaf.presheaf.map (homOfLE inf_le_left).op s₀)) =
        locNormalSection (eN₀ s₀) x₀ := fun s₀ =>
    chartNormalEquiv_res_away i (isAffineOpen_projectiveSpaceBasicOpen k r 0) hVov_aff
      inf_le_left haff₀ hUov_aff inf_le_left hpre₀ hpre_ov x₀ (projSpaceChartRingEquiv k r 0)
      eV₀_ov heV₀_ov π₀ π₀_ov (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i 0)
      (fun _ => rfl) hsurj₀ hsurj₀_ov hker₀_ov' s₀
  have hres₁_eq : ∀ s₁ : Γ(i.normalSheaf, U₁),
      equivNormalSection (I := RingHom.ker π₁_ov) (J := I₁.map loc) (RingEquiv.refl _) hker₁_id
          (eN₁_ov (i.normalSheaf.presheaf.map (homOfLE inf_le_right).op s₁)) =
        locNormalSection (eN₁ s₁) x₀ := fun s₁ =>
    chartNormalEquiv_res_away i (isAffineOpen_projectiveSpaceBasicOpen k r 1) hVov_aff
      inf_le_right haff₁ hUov_aff inf_le_right hpre₁ hpre_ov x₀ (projSpaceChartRingEquiv k r 1)
      eV₁_ov heV₁_ov π₁ π₁_ov (projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv i 1)
      (fun _ => rfl) hsurj₁ hsurj₁_ov hker₁_ov' s₁
  have hcomp_ov : ∀ t : Γ(i.normalSheaf, U₀ ⊓ U₁),
      equivNormalSection (projChartOverlapEquiv k r).toRingEquiv hker_ov_glue (eN₀_ov t) =
        eN₁_ov t := fun t =>
    chartNormalEquiv_comp_ringEquiv i hVov_aff hUov_aff hpre_ov
      (projChartOverlapEquiv k r).toRingEquiv eV₀_ov eV₁_ov heV_glue
      π₀_ov π₁_ov (fun _ => rfl) (fun _ => rfl) hsurj₀_ov hsurj₁_ov hker_ov_glue t
  let E_ov : Γ(i.normalSheaf, U₀ ⊓ U₁) →
      ((I₁.map loc).Cotangent →ₗ[Localization.Away x₀ ⧸ I₁.map loc]
        (Localization.Away x₀ ⧸ I₁.map loc)) := fun t =>
    equivNormalSection (I := RingHom.ker π₁_ov) (J := I₁.map loc)
      (RingEquiv.refl _) hker₁_id (eN₁_ov t)
  have hE_ov_res₀ : ∀ s₀ : Γ(i.normalSheaf, U₀),
      E_ov (i.normalSheaf.presheaf.map (homOfLE inf_le_left).op s₀) =
        equivNormalSection (projChartOverlapEquiv k r).toRingEquiv hglue
          (locNormalSection (eN₀ s₀) x₀) := fun s₀ => by
    dsimp only [E_ov]
    rw [← hcomp_ov, ← hres₀_eq s₀, equivNormalSection_trans, equivNormalSection_trans]
    exact equivNormalSection_congr_equiv (fun _ => rfl) _ _ _
  have hE_ov_sub : ∀ t₁ t₂, E_ov (t₁ - t₂) = E_ov t₁ - E_ov t₂ := fun t₁ t₂ => by
    dsimp only [E_ov]; rw [map_sub, equivNormalSection_sub]
  have hE_ov_surj : Function.Surjective E_ov := fun δ => by
    obtain ⟨t, ht⟩ := eN₁_ov.surjective (equivNormalSection (I := I₁.map loc)
      (J := RingHom.ker π₁_ov) (RingEquiv.refl _) hker₁_id_symm δ)
    exact ⟨t, by
      dsimp only [E_ov]; rw [ht]
      exact equivNormalSection_symm_apply (RingEquiv.refl _) hker₁_id_symm hker₁_id δ⟩
  refine ⟨fun s => ?_, fun hsub δ => ?_⟩
  · have hEq : i.normalSheaf.presheaf.map (homOfLE inf_le_left).op
        (i.normalSheaf.presheaf.map U₀.leTop.op s) =
      i.normalSheaf.presheaf.map (homOfLE inf_le_right).op
        (i.normalSheaf.presheaf.map U₁.leTop.op s) := by
      rw [← i.normalSheaf.presheaf.map_comp_apply, ← i.normalSheaf.presheaf.map_comp_apply]; congr 2
    exact (hE_ov_res₀ _).symm.trans ((congrArg E_ov hEq).trans (hres₁_eq _))
  · have _ : Subsingleton (Scheme.Modules.Cohomology i.normalSheaf 1) := hsub
    obtain ⟨t, rfl⟩ := hE_ov_surj δ
    obtain ⟨⟨s₀, s₁⟩, hdiff⟩ :=
      mayerVietorisSectionsDifferenceLinear_surjective i.normalSheaf U₀ U₁ hcov t
    rw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifference_apply] at hdiff
    exact ⟨eN₀ s₀, eN₁ s₁,
      (congrArg₂ (· - ·) (hE_ov_res₀ s₀).symm (hres₁_eq s₁).symm).trans
        ((hE_ov_sub _ _).symm.trans (congrArg E_ov hdiff))⟩

end ProjectiveTwoChartNormal

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
