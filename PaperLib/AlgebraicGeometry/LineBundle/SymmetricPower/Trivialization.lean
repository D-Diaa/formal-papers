module

public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Basic
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange

import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Adjunction

/-!
# Symmetric-Power Class Identity, Functoriality, and Polynomial Trivialization

Let $X$ be a scheme and let $\mathcal{L}$ be an invertible $\mathcal{O}_X$-module. Building on
`PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Basic`, this module establishes the
Picard-class identification, functoriality, nonvanishing-locus formulas, and local polynomial
trivialization of the graded symmetric algebra and graded section rings of $\mathcal{L}$:

* the unit and homogeneous multiplication morphisms in $\mathcal{R}(\mathcal{L})$ and
  $\mathrm{Sym}^i(\mathcal{L}) \otimes \mathrm{Sym}^j(\mathcal{L}) \to
  \mathrm{Sym}^{i+j}(\mathcal{L})$ are isomorphisms (`isIso_one_gradedSymmetricAlgebra`,
  `isIso_mul_gradedSymmetricAlgebra`, `isIso_symmetricPowerMul`), giving an explicit isomorphism
  $\mathrm{Sym}^n(\mathcal{L}) \cong \mathcal{L}^{\otimes n}$ (`symmetricPowerIsoNpow`) and the
  Picard class identity $[\mathrm{Sym}^n(\mathcal{L})] = [\mathcal{L}]^n$ (`mk_symmetricPower`);
* base-change compatibility $f^*\mathcal{R}(\mathcal{L}) \cong \mathcal{R}(f^*\mathcal{L})$
  (`pullbackGradedSymmetricAlgebraIso`) inducing the functorial graded ring homomorphism
  $R(U, \mathcal{L}) \to+*ᵍ R(f^{-1}(U), f^*\mathcal{L})$ over $f^\sharp$
  (`pullbackGradedSectionRingGradedHom`), together with isomorphism invariance
  `gradedSectionRingAlgEquivOfIso`;
* nonvanishing-locus identities for graded units, products, and homogeneous powers
  (`nonvanishingLocus_gOne_gradedSectionRing`, `nonvanishingLocus_gMul_gradedSectionRing`,
  `nonvanishingLocus_pow_of_mem_gradedSectionRingGrading`, `exists_pow_toDegreeOneSection`);
* univariate polynomial trivialization $\Gamma(X, U)[X] \simeq_{\Gamma(X, U)} R(U, \mathcal{L})$
  over any open $U \subseteq X$ admitting a nowhere-vanishing section $e \in \Gamma(U, \mathcal{L})$
  (`polynomialGradedSectionRingAlgEquiv`), and a nontrivial witness on
  $\mathrm{Spec}\,\mathbb{Z}[X]$ (`instNontrivialGlobalSectionRingSpecIntPoly`).

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isIso_one_gradedSymmetricAlgebra`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.isIso_mul_gradedSymmetricAlgebra`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.isIso_symmetricPowerMul`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.symmetricPowerIsoNpow`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_symmetricPower`: symmetric-power multiplication
  isomorphisms and Picard class identity.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGradedSymmetricAlgebraIso`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGradedSectionRingGradedHom`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.gradedSectionRingAlgEquivOfIso`: pullback functoriality
  and isomorphism invariance of graded section rings.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.nonvanishingLocus_gOne_gradedSectionRing`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.nonvanishingLocus_gMul_gradedSectionRing`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.nonvanishingLocus_pow_of_mem_gradedSectionRingGrading`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_pow_toDegreeOneSection`: nonvanishing loci of
  graded units, products, and powers.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.polynomialGradedSectionRingAlgEquiv`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.instNontrivialGlobalSectionRingSpecIntPoly`:
  univariate polynomial trivialization and nontriviality witness.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory TopologicalSpace DirectSum
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace InvertibleSheaf

/-! ### Symmetric-power class identity, functoriality, and polynomial trivialization -/

section ClassAndPolynomial

variable {X Y : Scheme.{u}}

/-- The unit morphism `𝒪_X ⟶ Sym^0 L` of the graded symmetric algebra of any invertible sheaf `L`
is an isomorphism. -/
instance isIso_one_gradedSymmetricAlgebra (L : InvertibleSheaf X) :
    IsIso L.gradedSymmetricAlgebra.obj.toMon.one :=
  @Scheme.Modules.isIso_of_epi_of_isInvertible X (𝟙_ X.Modules)
    (L.gradedSymmetricAlgebra.obj.X 0) inferInstance
    (L.isInvertible_gradedSymmetricAlgebra_X 0) L.gradedSymmetricAlgebra.obj.toMon.one
    (epi_one_gradedSymmetricAlgebra L.toQuasicoherent)

/-- For an invertible sheaf `L`, every homogeneous multiplication morphism `Sym^i L ⊗ Sym^j L ⟶
Sym^{i + j} L` in `L.gradedSymmetricAlgebra` is an isomorphism of `𝒪_X`-modules. -/
instance isIso_mul_gradedSymmetricAlgebra (L : InvertibleSheaf X) (i j : ℕ) :
    IsIso (L.gradedSymmetricAlgebra.obj.toMon.mul i j) := by
  have hten : SheafOfModules.isInvertible X
      (L.gradedSymmetricAlgebra.obj.X i ⊗ L.gradedSymmetricAlgebra.obj.X j) :=
    @SheafOfModules.isInvertible_tensorObj X
      (L.gradedSymmetricAlgebra.obj.X i) (L.gradedSymmetricAlgebra.obj.X j)
      (L.isInvertible_gradedSymmetricAlgebra_X i) (L.isInvertible_gradedSymmetricAlgebra_X j)
  exact @Scheme.Modules.isIso_of_epi_of_isInvertible X
    (L.gradedSymmetricAlgebra.obj.X i ⊗ L.gradedSymmetricAlgebra.obj.X j)
    (L.gradedSymmetricAlgebra.obj.X (i + j)) hten
    (L.isInvertible_gradedSymmetricAlgebra_X (i + j))
    (L.gradedSymmetricAlgebra.obj.toMon.mul i j)
    (epi_mul_gradedSymmetricAlgebra L.toQuasicoherent i j)

/-- For an invertible sheaf `L`, every symmetric-power multiplication morphism
`SheafOfModules.symmetricPowerMul L.obj i j` is an isomorphism of `𝒪_X`-modules. -/
instance isIso_symmetricPowerMul (L : InvertibleSheaf X) (i j : ℕ) :
    IsIso (_root_.SheafOfModules.symmetricPowerMul L.obj i j) := by
  let Mi : X.Modules := (_root_.SheafOfModules.symmetricPower X.sheaf i).obj L.obj
  let Mj : X.Modules := (_root_.SheafOfModules.symmetricPower X.sheaf j).obj L.obj
  let Mij : X.Modules := (_root_.SheafOfModules.symmetricPower X.sheaf (i + j)).obj L.obj
  have hi : SheafOfModules.isInvertible X Mi :=
    SheafOfModules.isInvertible_symmetricPower_obj L.obj i
  have hj : SheafOfModules.isInvertible X Mj :=
    SheafOfModules.isInvertible_symmetricPower_obj L.obj j
  have hij : SheafOfModules.isInvertible X Mij :=
    SheafOfModules.isInvertible_symmetricPower_obj L.obj (i + j)
  have hten : SheafOfModules.isInvertible X (Mi ⊗ Mj) :=
    @SheafOfModules.isInvertible_tensorObj X Mi Mj hi hj
  have hepi : Epi (_root_.SheafOfModules.symmetricPowerMul L.obj i j) :=
    _root_.SheafOfModules.epi_symmetricPowerMul (R := X.sheaf) L.obj i j
  exact @Scheme.Modules.isIso_of_epi_of_isInvertible X (Mi ⊗ Mj) Mij hten hij
    (_root_.SheafOfModules.symmetricPowerMul L.obj i j) hepi

/-- Explicit isomorphism `L.symmetricPower n ≅ L.npow n` of invertible sheaves on `X`, built
inductively from `symmetricPowerZeroIso` (`n = 0`) and `symmetricPowerMul L.obj n 1` (`n + 1`). -/
noncomputable def symmetricPowerIsoNpow (L : InvertibleSheaf X) :
    (n : ℕ) → (L.symmetricPower n ≅ L.npow n)
  | 0 => ObjectProperty.isoMk _
      ((_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app L.obj ≪≫
        (InvertibleSheaf.trivialObjIsoUnit X).symm)
  | n + 1 => ObjectProperty.isoMk _
      ((asIso (_root_.SheafOfModules.symmetricPowerMul L.obj n 1)).symm ≪≫
        tensorIso ((SheafOfModules.isInvertible X).ι.mapIso (symmetricPowerIsoNpow L n))
          ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).app L.obj) ≪≫
        (InvertibleSheaf.tensorProductObjIso (L.npow n) L).symm)

/-- The Picard isomorphism class of `L.symmetricPower n` equals `(LineBundleClass.mk L) ^ n` for
every `n : ℕ`. -/
@[simp, grind =]
theorem mk_symmetricPower (L : InvertibleSheaf X) (n : ℕ) :
    LineBundleClass.mk (L.symmetricPower n) = LineBundleClass.mk L ^ n :=
  (LineBundleClass.mk_eq_mk_iff.mpr
    ⟨(SheafOfModules.isInvertible X).ι.mapIso (L.symmetricPowerIsoNpow n)⟩).trans (L.mk_npow n)

/-- Every homogeneous component `((GradedQuasicoherentAlgebra.pullback f).obj
L.gradedSymmetricAlgebra).obj.X n` of the pulled-back graded symmetric algebra is an invertible
`𝒪_Y`-module. -/
instance isInvertible_pullback_gradedSymmetricAlgebra_X (f : Y ⟶ X) (L : InvertibleSheaf X)
    (n : ℕ) :
    SheafOfModules.isInvertible Y
      (((GradedQuasicoherentAlgebra.pullback f).obj L.gradedSymmetricAlgebra).obj.X n) :=
  (GradedQuasicoherentAlgebra.pullback_obj_obj_X f L.gradedSymmetricAlgebra n).symm ▸
    SheafOfModules.isInvertible_pullback f _

private lemma epi_pullback_gradedSymmetricAlgebra_mul (f : Y ⟶ X) (E : QuasicoherentSheaf X)
    (i j : ℕ) :
    let B := (GradedQuasicoherentAlgebra.pullback f).obj
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E)
    Epi (B.obj.toMon.mul i j) := by
  intro B
  let A := (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E
  have : (Scheme.Modules.pullback f).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isLeftAdjoint
  have hepi_map : Epi ((Scheme.Modules.pullback f).map (A.obj.toMon.mul i j)) :=
    Functor.map_epi (Scheme.Modules.pullback f) (A.obj.toMon.mul i j)
  have hEq {M₁ M₂ : Y.Modules} (p : M₁ = M₂) : Epi (eqToHom p) := (eqToIso p).isIso_hom.epi_of_iso
  have hqc : (A.obj.X i).IsQuasicoherent :=
    (GradedQuasicoherentAlgebra.degree_obj_obj A i) ▸
      ((GradedQuasicoherentAlgebra.degree i).obj A).property
  have : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (A.obj.X i) (A.obj.X j)) :=
    @Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent _ _ f _ (A.obj.X j) hqc
  have hinv :
      Epi (inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (A.obj.X i) (A.obj.X j))) :=
    inferInstance
  have hten : Epi (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f A i) ⊗ₘ
      eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f A j)) :=
    (tensorIso (eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X f A i))
      (eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X f A j))).isIso_hom.epi_of_iso
  rw [GradedQuasicoherentAlgebra.pullback_obj_mul]
  exact epi_comp' hten (epi_comp' hinv (epi_comp' hepi_map (hEq _)))

private lemma epi_pullback_gradedSymmetricAlgebra_one (f : Y ⟶ X) (E : QuasicoherentSheaf X) :
    let B := (GradedQuasicoherentAlgebra.pullback f).obj
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E)
    Epi B.obj.toMon.one := by
  intro B
  let A := (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).obj E
  have : (Scheme.Modules.pullback f).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isLeftAdjoint
  have hepi_map : Epi ((Scheme.Modules.pullback f).map A.obj.toMon.one) :=
    Functor.map_epi (Scheme.Modules.pullback f) A.obj.toMon.one
  have hEq {M₁ M₂ : Y.Modules} (p : M₁ = M₂) : Epi (eqToHom p) := (eqToIso p).isIso_hom.epi_of_iso
  rw [GradedQuasicoherentAlgebra.pullback_obj_one]
  exact epi_comp' inferInstance (epi_comp' hepi_map (hEq _))

/-- Canonical isomorphism of graded quasi-coherent algebras on `Y` identifying the pullback of
`L.gradedSymmetricAlgebra` along `f : Y ⟶ X` with `((InvertibleSheaf.pullback f).obj
L).gradedSymmetricAlgebra`. -/
noncomputable def pullbackGradedSymmetricAlgebraIso (f : Y ⟶ X) (L : InvertibleSheaf X) :
    (GradedQuasicoherentAlgebra.pullback f).obj L.gradedSymmetricAlgebra ≅
      ((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra := by
  let B := (GradedQuasicoherentAlgebra.pullback f).obj L.gradedSymmetricAlgebra
  let M_qc := ((InvertibleSheaf.pullback f).obj L).toQuasicoherent
  let C := (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj M_qc
  let eqQC : M_qc ≅ (QuasicoherentSheaf.pullback f).obj L.toQuasicoherent :=
    ObjectProperty.isoMk _ (eqToIso ((InvertibleSheaf.pullback_obj_obj f L).trans
      (QuasicoherentSheaf.pullback_obj_obj f L.toQuasicoherent).symm))
  let φ₁ : M_qc ≅ GradedQuasicoherentAlgebra.degreeOne.obj B :=
    eqQC ≪≫ (QuasicoherentSheaf.pullback f).mapIso
      ((gradedSymmetricAlgebraDegreeOneIso X).app L.toQuasicoherent).symm ≪≫
      ((GradedQuasicoherentAlgebra.pullbackDegreeIso f 1).app L.gradedSymmetricAlgebra).symm
  let ψ : C ⟶ B := gradedSymmetricAlgebraLift φ₁.hom
  have hepi_ψ1 : Epi (ψ.hom.hom.hom 1) := by
    refine GradedQuasicoherentAlgebra.epi_hom_hom_of_epi_degree_map ψ 1 ?_
    let isoMap : GradedQuasicoherentAlgebra.degreeOne.obj C ≅
        GradedQuasicoherentAlgebra.degreeOne.obj B :=
      (gradedSymmetricAlgebraDegreeOneIso Y).app M_qc ≪≫ φ₁
    have hmap : GradedQuasicoherentAlgebra.degreeOne.map ψ = isoMap.hom := by
      have h1 := gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift φ₁.hom
      have h2 := congrArg ((gradedSymmetricAlgebraDegreeOneIso Y).hom.app M_qc ≫ ·) h1
      simpa only [isoMap, ψ, Iso.trans_hom, Iso.app_hom, Iso.hom_inv_id_app_assoc] using h2
    have hiso_hom :
        IsIso ((ObjectProperty.ι _).map (GradedQuasicoherentAlgebra.degreeOne.map ψ)) := by
      rw [hmap]
      exact ((ObjectProperty.ι _).mapIso isoMap).isIso_hom
    exact @IsIso.epi_of_iso _ _ _ _ _ hiso_hom
  have hψ1 : IsIso (ψ.hom.hom.hom 1) :=
    @Scheme.Modules.isIso_of_epi_of_isInvertible Y (C.obj.X 1) (B.obj.X 1)
      (((InvertibleSheaf.pullback f).obj L).isInvertible_gradedSymmetricAlgebra_X 1)
      (isInvertible_pullback_gradedSymmetricAlgebra_X f L 1) (ψ.hom.hom.hom 1) hepi_ψ1
  have hepiB0 : Epi B.obj.toMon.one := epi_pullback_gradedSymmetricAlgebra_one f L.toQuasicoherent
  have hepiBmul : ∀ i j, Epi (B.obj.toMon.mul i j) :=
    epi_pullback_gradedSymmetricAlgebra_mul f L.toQuasicoherent
  have hiso : ∀ n, IsIso (ψ.hom.hom.hom n) := by
    intro n
    induction n with
    | zero =>
      have h0 : C.obj.toMon.one ≫ ψ.hom.hom.hom 0 = B.obj.toMon.one := Mon.one_map ψ.hom.hom
      have hepi0 : Epi (ψ.hom.hom.hom 0) := by
        rw [← h0] at hepiB0
        exact epi_of_epi C.obj.toMon.one (ψ.hom.hom.hom 0)
      exact @Scheme.Modules.isIso_of_epi_of_isInvertible Y (C.obj.X 0) (B.obj.X 0)
        (((InvertibleSheaf.pullback f).obj L).isInvertible_gradedSymmetricAlgebra_X 0)
        (isInvertible_pullback_gradedSymmetricAlgebra_X f L 0) (ψ.hom.hom.hom 0) hepi0
    | succ n ih =>
      have hmul : (ψ.hom.hom.hom n ⊗ₘ ψ.hom.hom.hom 1) ≫ B.obj.toMon.mul n 1 =
          C.obj.toMon.mul n 1 ≫ ψ.hom.hom.hom (n + 1) := Mon.map_mul ψ.hom.hom n 1
      have hten : IsIso (ψ.hom.hom.hom n ⊗ₘ ψ.hom.hom.hom 1) :=
        (tensorIso (@asIso _ _ _ _ _ ih) (@asIso _ _ _ _ _ hψ1)).isIso_hom
      have : Epi ((ψ.hom.hom.hom n ⊗ₘ ψ.hom.hom.hom 1) ≫ B.obj.toMon.mul n 1) :=
        epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ hten) (hepiBmul n 1)
      rw [hmul] at this
      have hepi_succ : Epi (ψ.hom.hom.hom (n + 1)) :=
        epi_of_epi (C.obj.toMon.mul n 1) (ψ.hom.hom.hom (n + 1))
      exact @Scheme.Modules.isIso_of_epi_of_isInvertible Y (C.obj.X (n + 1)) (B.obj.X (n + 1))
        (((InvertibleSheaf.pullback f).obj L).isInvertible_gradedSymmetricAlgebra_X (n + 1))
        (isInvertible_pullback_gradedSymmetricAlgebra_X f L (n + 1))
        (ψ.hom.hom.hom (n + 1)) hepi_succ
  exact (GradedQuasicoherentAlgebra.isoMkOfEq (P := C) (Q := B) (M := C.obj.X) (N := B.obj.X)
    rfl rfl (Category.comp_id _).symm (Category.comp_id _).symm
    (fun i j ↦ ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (fun i j ↦ ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (fun n ↦ @asIso _ _ _ _ (ψ.hom.hom.hom n) (hiso n))
    (Mon.one_map ψ.hom.hom) (Mon.map_mul ψ.hom.hom)).symm

private lemma eqToHom_val_heq {Z : Scheme.{u}} {M₁ M₂ : SheafOfModules Z.ringCatSheaf}
    (p : M₁ = M₂) (W : Z.Opens) (z : M₁.val.obj (.op W)) :
    HEq ((eqToHom p).val.app (.op W) z) z := by
  cases p
  exact HEq.rfl

private lemma pullbackGradedSymmetricAlgebraIso_inv_one_app (f : Y ⟶ X) (L : InvertibleSheaf X)
    (U : X.Opens) (s : Γ(L.obj, U)) :
    Scheme.Modules.Hom.app ((pullbackGradedSymmetricAlgebraIso f L).inv.hom.hom.hom 1) (f ⁻¹ᵁ U)
        (Scheme.Modules.Hom.app ((InvertibleSheaf.pullback f).obj L).degreeOneComponentIso.hom
          (f ⁻¹ᵁ U) (f.pullbackSections L.obj U s)) =
      Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          L.gradedSymmetricAlgebra 1).symm) (f ⁻¹ᵁ U)
        (f.pullbackSections (L.gradedSymmetricAlgebra.obj.X 1) U
          (Scheme.Modules.Hom.app L.degreeOneComponentIso.hom U s)) := by
  let B := (GradedQuasicoherentAlgebra.pullback f).obj L.gradedSymmetricAlgebra
  let M_qc := ((InvertibleSheaf.pullback f).obj L).toQuasicoherent
  let eqQC : M_qc ≅ (QuasicoherentSheaf.pullback f).obj L.toQuasicoherent :=
    ObjectProperty.isoMk _ (eqToIso ((InvertibleSheaf.pullback_obj_obj f L).trans
      (QuasicoherentSheaf.pullback_obj_obj f L.toQuasicoherent).symm))
  let φ₁ : M_qc ≅ GradedQuasicoherentAlgebra.degreeOne.obj B :=
    eqQC ≪≫ (QuasicoherentSheaf.pullback f).mapIso
      ((gradedSymmetricAlgebraDegreeOneIso X).app L.toQuasicoherent).symm ≪≫
      ((GradedQuasicoherentAlgebra.pullbackDegreeIso f 1).app L.gradedSymmetricAlgebra).symm
  let ψ := gradedSymmetricAlgebraLift φ₁.hom
  have hinv_hom : (pullbackGradedSymmetricAlgebraIso f L).inv.hom.hom.hom 1 = ψ.hom.hom.hom 1 :=
    (GradedQuasicoherentAlgebra.isoMkOfEq_hom_hom_hom_hom _ _ _ _ _ _ _ _ _ 1).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  rw [hinv_hom]
  let sp : M_qc.obj.val.obj (.op (f ⁻¹ᵁ U)) := f.pullbackSections L.obj U s
  have happ := congrArg (fun g : M_qc ⟶ GradedQuasicoherentAlgebra.degreeOne.obj B ↦
    g.hom.val.app (.op (f ⁻¹ᵁ U)) sp)
    (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift φ₁.hom)
  have hL_heq : HEq
      ((((gradedSymmetricAlgebraDegreeOneIso Y).inv.app M_qc ≫
          GradedQuasicoherentAlgebra.degreeOne.map ψ).hom).val.app (.op (f ⁻¹ᵁ U)) sp)
      (Scheme.Modules.Hom.app (ψ.hom.hom.hom 1) (f ⁻¹ᵁ U)
        (Scheme.Modules.Hom.app ((InvertibleSheaf.pullback f).obj L).degreeOneComponentIso.hom
          (f ⁻¹ᵁ U) (f.pullbackSections L.obj U s))) := by
    change HEq
      ((GradedQuasicoherentAlgebra.degreeOne.map ψ).hom.val.app (.op (f ⁻¹ᵁ U))
        (((gradedSymmetricAlgebraDegreeOneIso Y).inv.app M_qc).hom.val.app (.op (f ⁻¹ᵁ U)) sp))
      ((ψ.hom.hom.hom 1).val.app (.op (f ⁻¹ᵁ U))
        (((InvertibleSheaf.pullback f).obj L).degreeOneComponentIso.hom.val.app
          (.op (f ⁻¹ᵁ U)) sp))
    rw [GradedQuasicoherentAlgebra.degree_map_hom ψ 1]
    refine (eqToHom_val_heq (GradedQuasicoherentAlgebra.degree_obj_obj B 1).symm
      (f ⁻¹ᵁ U) _).trans ?_
    have hinner : HEq
        ((eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj _ 1)).val.app (.op (f ⁻¹ᵁ U))
          (((gradedSymmetricAlgebraDegreeOneIso Y).inv.app M_qc).hom.val.app (.op (f ⁻¹ᵁ U)) sp))
        (((InvertibleSheaf.pullback f).obj L).degreeOneComponentIso.hom.val.app
          (.op (f ⁻¹ᵁ U)) sp) := by
      refine (eqToHom_val_heq (GradedQuasicoherentAlgebra.degree_obj_obj _ 1) (f ⁻¹ᵁ U) _).trans ?_
      rw [gradedSymmetricAlgebraDegreeOneIso_inv_app_hom]
      refine (eqToHom_val_heq (degree_obj_gradedSymmetricAlgebra_obj M_qc 1).symm
        (f ⁻¹ᵁ U) _).trans ?_
      exact (eqToHom_val_heq
        (((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra_obj_X 1).symm
        (f ⁻¹ᵁ U) _).symm
    exact heq_of_eq (congrArg ((ψ.hom.hom.hom 1).val.app (.op (f ⁻¹ᵁ U))) (eq_of_heq hinner))
  have hR_heq : HEq (φ₁.hom.hom.val.app (.op (f ⁻¹ᵁ U)) sp)
      (Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          L.gradedSymmetricAlgebra 1).symm) (f ⁻¹ᵁ U)
        (f.pullbackSections (L.gradedSymmetricAlgebra.obj.X 1) U
          (Scheme.Modules.Hom.app L.degreeOneComponentIso.hom U s))) := by
    let g₁ := eqQC.hom
    let g₂ := (QuasicoherentSheaf.pullback f).map
      ((gradedSymmetricAlgebraDegreeOneIso X).inv.app L.toQuasicoherent)
    let g₃ := (GradedQuasicoherentAlgebra.pullbackDegreeIso f 1).inv.app L.gradedSymmetricAlgebra
    change HEq (g₃.hom.val.app (.op (f ⁻¹ᵁ U))
      (g₂.hom.val.app (.op (f ⁻¹ᵁ U)) (g₁.hom.val.app (.op (f ⁻¹ᵁ U)) sp))) _
    have hg₁ : HEq (g₁.hom.val.app (.op (f ⁻¹ᵁ U)) sp) (f.pullbackSections L.obj U s) :=
      eqToHom_val_heq ((InvertibleSheaf.pullback_obj_obj f L).trans
        (QuasicoherentSheaf.pullback_obj_obj f L.toQuasicoherent).symm) (f ⁻¹ᵁ U) sp
    have step2 : HEq
        (g₂.hom.val.app (.op (f ⁻¹ᵁ U)) (g₁.hom.val.app (.op (f ⁻¹ᵁ U)) sp))
        (f.pullbackSections _ U
          (((gradedSymmetricAlgebraDegreeOneIso X).inv.app L.toQuasicoherent).hom.val.app
            (.op U) s)) := by
      dsimp only [g₂]
      rw [QuasicoherentSheaf.pullback_map_hom]
      refine (eqToHom_val_heq _ (f ⁻¹ᵁ U) _).trans ?_
      have harg : (eqToHom (QuasicoherentSheaf.pullback_obj_obj f L.toQuasicoherent)).val.app
          (.op (f ⁻¹ᵁ U)) (g₁.hom.val.app (.op (f ⁻¹ᵁ U)) sp) =
          f.pullbackSections L.obj U s :=
        eq_of_heq ((eqToHom_val_heq _ (f ⁻¹ᵁ U) _).trans hg₁)
      exact heq_of_eq ((congrArg (((Scheme.Modules.pullback f).map _).val.app (.op (f ⁻¹ᵁ U)))
        harg).trans (f.pullbackSections_naturality L.obj U _ s))
    dsimp only [g₃]
    rw [GradedQuasicoherentAlgebra.pullbackDegreeIso_inv_app_hom]
    refine (eqToHom_val_heq _ (f ⁻¹ᵁ U) _).trans (step2.trans ?_)
    have h_rhs := eqToHom_val_heq (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
      L.gradedSymmetricAlgebra 1).symm (f ⁻¹ᵁ U)
      (f.pullbackSections (L.gradedSymmetricAlgebra.obj.X 1) U
        (Scheme.Modules.Hom.app L.degreeOneComponentIso.hom U s))
    refine HEq.trans ?_ h_rhs.symm
    have heq_X : ∀ (N₁ N₂ : X.Modules) (p : N₁ = N₂) (x : Γ(N₁, U)) (y : Γ(N₂, U)),
        HEq x y → HEq (f.pullbackSections N₁ U x) (f.pullbackSections N₂ U y) := by
      rintro N₁ _ rfl x y hxy
      exact heq_of_eq (congrArg (f.pullbackSections N₁ U) (eq_of_heq hxy))
    refine heq_X _ _ (GradedQuasicoherentAlgebra.degree_obj_obj L.gradedSymmetricAlgebra 1) _ _ ?_
    rw [gradedSymmetricAlgebraDegreeOneIso_inv_app_hom]
    refine (eqToHom_val_heq _ U _).trans ?_
    exact (eqToHom_val_heq (L.gradedSymmetricAlgebra_obj_X 1).symm U _).symm
  exact eq_of_heq (hL_heq.symm.trans ((heq_of_eq happ).trans hR_heq))

/-- Functorial graded ring homomorphism $R(U, \mathcal{L}) \to+*ᵍ R(f^{-1}(U), f^*\mathcal{L})$
over $f^\sharp : \Gamma(U, \mathcal{O}_X) \to \Gamma(f^{-1}(U), \mathcal{O}_Y)$ attached to a
morphism of schemes `f : Y ⟶ X`. -/
@[expose]
noncomputable def pullbackGradedSectionRingGradedHom (f : Y ⟶ X) (L : InvertibleSheaf X)
    (U : X.Opens) :
    L.gradedSectionRingGrading U →+*ᵍ
      ((InvertibleSheaf.pullback f).obj L).gradedSectionRingGrading (f ⁻¹ᵁ U) :=
  (CommMon.gradedSectionsGradedHom (pullbackGradedSymmetricAlgebraIso f L).hom.hom (f ⁻¹ᵁ U)).comp
    (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f L.gradedSymmetricAlgebra le_rfl)

/-- Definitional expansion of `InvertibleSheaf.pullbackGradedSectionRingGradedHom`. -/
theorem pullbackGradedSectionRingGradedHom_def (f : Y ⟶ X) (L : InvertibleSheaf X) (U : X.Opens) :
    pullbackGradedSectionRingGradedHom f L U =
      (CommMon.gradedSectionsGradedHom
          (pullbackGradedSymmetricAlgebraIso f L).hom.hom (f ⁻¹ᵁ U)).comp
        (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom
          f L.gradedSymmetricAlgebra le_rfl) := rfl

/-- `pullbackGradedSectionRingGradedHom` lies over `f.app U : Γ(X, U) →+* Γ(Y, f ⁻¹ᵁ U)`. -/
@[simp, grind =]
theorem pullbackGradedSectionRingGradedHom_algebraMap (f : Y ⟶ X) (L : InvertibleSheaf X)
    (U : X.Opens) (r : Γ(X, U)) :
    pullbackGradedSectionRingGradedHom f L U (algebraMap Γ(X, U) (L.gradedSectionRing U) r) =
      algebraMap Γ(Y, f ⁻¹ᵁ U) (((InvertibleSheaf.pullback f).obj L).gradedSectionRing (f ⁻¹ᵁ U))
        (f.app U r) := by
  simp [pullbackGradedSectionRingGradedHom_def, Scheme.Hom.appLE]

/-- `pullbackGradedSectionRingGradedHom` sends a degree-one generator `s̃` to `(f^* s)~`. -/
theorem pullbackGradedSectionRingGradedHom_toDegreeOneSection (f : Y ⟶ X) (L : InvertibleSheaf X)
    (U : X.Opens) (s : Γ(L.obj, U)) :
    pullbackGradedSectionRingGradedHom f L U (L.toDegreeOneSection U s) =
      ((InvertibleSheaf.pullback f).obj L).toDegreeOneSection (f ⁻¹ᵁ U)
        (f.pullbackSections L.obj U s) := by
  rw [pullbackGradedSectionRingGradedHom_def, GradedRingHom.comp_apply, toDegreeOneSection_apply,
    GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
    GradedQuasicoherentAlgebra.pullbackGradedSections_of, CommMon.gradedSectionsGradedHom_apply,
    CommMon.gradedSectionsMap_of]
  refine Eq.trans ?_ (((InvertibleSheaf.pullback f).obj L).toDegreeOneSection_apply (f ⁻¹ᵁ U)
    (f.pullbackSections L.obj U s)).symm
  congr 1
  have hle : f.pullbackSectionsLE (L.gradedSymmetricAlgebra.obj.X 1) U (f ⁻¹ᵁ U) le_rfl
      (Scheme.Modules.Hom.app L.degreeOneComponentIso.hom U s) =
    f.pullbackSections (L.gradedSymmetricAlgebra.obj.X 1) U
      (Scheme.Modules.Hom.app L.degreeOneComponentIso.hom U s) := by
    simp [Scheme.Hom.pullbackSectionsLE_apply]
  rw [hle, ← pullbackGradedSymmetricAlgebraIso_inv_one_app f L U s]
  have h1 : (pullbackGradedSymmetricAlgebraIso f L).inv.hom.hom.hom 1 ≫
      (pullbackGradedSymmetricAlgebraIso f L).hom.hom.hom.hom 1 = 𝟙 _ :=
    congrArg (fun φ ↦ φ.hom.hom.hom 1) (pullbackGradedSymmetricAlgebraIso f L).inv_hom_id
  exact congrArg (fun m ↦ Scheme.Modules.Hom.app m (f ⁻¹ᵁ U)
      (Scheme.Modules.Hom.app ((InvertibleSheaf.pullback f).obj L).degreeOneComponentIso.hom
        (f ⁻¹ᵁ U) (f.pullbackSections L.obj U s))) h1

/-- Canonical `Γ(X, U)`-algebra isomorphism
`L.gradedSectionRing U ≃ₐ[Γ(X, U)] M.gradedSectionRing U` induced by an isomorphism `e : L ≅ M` of
invertible sheaves on `X`. -/
@[expose]
noncomputable def gradedSectionRingAlgEquivOfIso {L M : InvertibleSheaf X} (e : L ≅ M)
    (U : X.Opens) : L.gradedSectionRing U ≃ₐ[Γ(X, U)] M.gradedSectionRing U := by
  let eQC : L.toQuasicoherent ≅ M.toQuasicoherent :=
    ObjectProperty.isoMk _ ((SheafOfModules.isInvertible X).ι.mapIso e)
  let eAlg : L.gradedSymmetricAlgebra ≅ M.gradedSymmetricAlgebra :=
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).mapIso eQC
  exact AlgEquiv.ofAlgHom
    (CommMon.gradedSectionsMap eAlg.hom.hom U)
    (CommMon.gradedSectionsMap eAlg.inv.hom U)
    ((CommMon.gradedSectionsMap_comp eAlg.inv.hom eAlg.hom.hom U).symm.trans <|
      (congrArg (fun φ : M.gradedSymmetricAlgebra ⟶ M.gradedSymmetricAlgebra ↦
        CommMon.gradedSectionsMap φ.hom U) eAlg.inv_hom_id).trans (CommMon.gradedSectionsMap_id U))
    ((CommMon.gradedSectionsMap_comp eAlg.hom.hom eAlg.inv.hom U).symm.trans <|
      (congrArg (fun φ : L.gradedSymmetricAlgebra ⟶ L.gradedSymmetricAlgebra ↦
        CommMon.gradedSectionsMap φ.hom U) eAlg.hom_inv_id).trans (CommMon.gradedSectionsMap_id U))

/-- `gradedSectionRingAlgEquivOfIso` preserves homogeneous components in every degree `n : ℕ`. -/
@[simp, grind =]
theorem gradedSectionRingAlgEquivOfIso_mem_grade_iff {L M : InvertibleSheaf X} (e : L ≅ M)
    (U : X.Opens) (n : ℕ) (x : L.gradedSectionRing U) :
    gradedSectionRingAlgEquivOfIso e U x ∈ M.gradedSectionRingGrading U n ↔
      x ∈ L.gradedSectionRingGrading U n := by
  let eQC : L.toQuasicoherent ≅ M.toQuasicoherent :=
    ObjectProperty.isoMk _ ((SheafOfModules.isInvertible X).ι.mapIso e)
  let eAlg : L.gradedSymmetricAlgebra ≅ M.gradedSymmetricAlgebra :=
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).mapIso eQC
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := DirectSum.mem_summand.mp hx
    rw [← (gradedSectionRingAlgEquivOfIso e U).symm_apply_apply x, ← hy]
    change CommMon.gradedSectionsMap eAlg.inv.hom U (DirectSum.of _ n y) ∈
      L.gradedSectionRingGrading U n
    rw [CommMon.gradedSectionsMap_of]
    exact L.gradedSymmetricAlgebra.obj.of_mem_gradedSectionsGrading n _
  · obtain ⟨y, rfl⟩ := DirectSum.mem_summand.mp hx
    change CommMon.gradedSectionsMap eAlg.hom.hom U (DirectSum.of _ n y) ∈
      M.gradedSectionRingGrading U n
    rw [CommMon.gradedSectionsMap_of]
    exact M.gradedSymmetricAlgebra.obj.of_mem_gradedSectionsGrading n _

/-- The unit `1 ∈ Γ(Sym^0 L, U)` of `L.gradedSectionRing U` vanishes nowhere on `U`. -/
theorem nonvanishingLocus_gOne_gradedSectionRing (L : InvertibleSheaf X) (U : X.Opens) :
    (L.gradedSymmetricAlgebra.obj.X 0).nonvanishingLocus
      (GradedMonoid.GOne.one (A := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U))) = U := by
  let oneR : Γ(_root_.SheafOfModules.unit X.ringCatSheaf, U) := (1 : Γ(X, U))
  have h1 : Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) (1 : Γ(X, U)) = oneR := by
    rw [Scheme.Modules.sectionsFunctor_ε]
    rfl
  rw [CommMon.sections_gOne_def, h1]
  let φ : (_root_.SheafOfModules.unit X.ringCatSheaf : X.Modules) ≅
      L.gradedSymmetricAlgebra.obj.X 0 :=
    @asIso _ _ _ _ L.gradedSymmetricAlgebra.obj.toMon.one L.isIso_one_gradedSymmetricAlgebra
  exact (Scheme.Modules.nonvanishingLocus_hom_app φ oneR).trans
    ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(X, U))).trans X.basicOpen_one)

/-- For homogeneous sections `x ∈ Γ(Sym^i L, U)` and `y ∈ Γ(Sym^j L, U)`, the nonvanishing locus of
their graded product `GMul.mul x y ∈ Γ(Sym^{i + j} L, U)` is the intersection of their nonvanishing
loci. -/
theorem nonvanishingLocus_gMul_gradedSectionRing (L : InvertibleSheaf X) {i j : ℕ} (U : X.Opens)
    (x : Γ(L.gradedSymmetricAlgebra.obj.X i, U)) (y : Γ(L.gradedSymmetricAlgebra.obj.X j, U)) :
    (L.gradedSymmetricAlgebra.obj.X (i + j)).nonvanishingLocus
      (GradedMonoid.GMul.mul (A := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) x y) =
      (L.gradedSymmetricAlgebra.obj.X i).nonvanishingLocus x ⊓
        (L.gradedSymmetricAlgebra.obj.X j).nonvanishingLocus y := by
  have : SheafOfModules.isInvertible X
      (L.gradedSymmetricAlgebra.obj.X i ⊗ L.gradedSymmetricAlgebra.obj.X j) :=
    @SheafOfModules.isInvertible_tensorObj X _ _
      (L.isInvertible_gradedSymmetricAlgebra_X i) (L.isInvertible_gradedSymmetricAlgebra_X j)
  let φ : (L.gradedSymmetricAlgebra.obj.X i ⊗ L.gradedSymmetricAlgebra.obj.X j : X.Modules) ≅
      L.gradedSymmetricAlgebra.obj.X (i + j) :=
    @asIso _ _ _ _ (L.gradedSymmetricAlgebra.obj.toMon.mul i j)
      (L.isIso_mul_gradedSymmetricAlgebra i j)
  rw [CommMon.sections_gMul_def]
  exact (Scheme.Modules.nonvanishingLocus_hom_app φ
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
      (L.gradedSymmetricAlgebra.obj.X i) (L.gradedSymmetricAlgebra.obj.X j) (x ⊗ₜ y))).trans
    (Scheme.Modules.nonvanishingLocus_sectionsFunctor_μ_tmul
      (L.gradedSymmetricAlgebra.obj.X i) (L.gradedSymmetricAlgebra.obj.X j) U x y)

private lemma of_eqToIso_hom_app (L : InvertibleSheaf X) (U : X.Opens) {a b : ℕ} (hab : a = b)
    (x : Γ(L.gradedSymmetricAlgebra.obj.X a, U)) :
    DirectSum.of (fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) a x =
      DirectSum.of (fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) b
        ((eqToIso (congrArg L.gradedSymmetricAlgebra.obj.X hab)).hom.app U x) := by
  cases hab
  simp

/-- For any homogeneous section `t ∈ L.gradedSectionRingGrading U d` and exponent `k : ℕ`, `t ^ k`
lies in degree `k • d` and its component has nonvanishing locus `U` when `k = 0` and
`(L.gradedSymmetricAlgebra.obj.X d).nonvanishingLocus (t d)` when `k > 0`. -/
theorem nonvanishingLocus_pow_of_mem_gradedSectionRingGrading (L : InvertibleSheaf X)
    (U : X.Opens) {d : ℕ} {t : L.gradedSectionRing U} (ht : t ∈ L.gradedSectionRingGrading U d)
    (k : ℕ) :
    ∃ tk : Γ(L.gradedSymmetricAlgebra.obj.X (k • d), U),
      t ^ k = DirectSum.of (fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) (k • d) tk ∧
      (L.gradedSymmetricAlgebra.obj.X (k • d)).nonvanishingLocus tk =
        if k = 0 then U else (L.gradedSymmetricAlgebra.obj.X d).nonvanishingLocus (t d) := by
  obtain ⟨t₀, rfl⟩ := DirectSum.mem_summand.mp ht
  rw [DirectSum.of_eq_same (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) d t₀]
  induction k with
  | zero =>
    have h0 : 0 = 0 • d := (zero_nsmul d).symm
    let g1 := GradedMonoid.GOne.one (A := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U))
    refine ⟨(eqToIso (congrArg L.gradedSymmetricAlgebra.obj.X h0)).hom.app U g1,
      (pow_zero _).trans ((DirectSum.one_def _).symm.trans (L.of_eqToIso_hom_app U h0 g1)), ?_⟩
    simpa only [↓reduceIte] using (Scheme.Modules.nonvanishingLocus_hom_app _ g1).trans
      (L.nonvanishingLocus_gOne_gradedSectionRing U)
  | succ m ih =>
    obtain ⟨tm, htm, hnvm⟩ := ih
    have hdeg : m • d + d = (m + 1) • d := (succ_nsmul d m).symm
    let prod : Γ(L.gradedSymmetricAlgebra.obj.X (m • d + d), U) :=
      GradedMonoid.GMul.mul (A := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) tm t₀
    refine ⟨(eqToIso (congrArg L.gradedSymmetricAlgebra.obj.X hdeg)).hom.app U prod, ?_, ?_⟩
    · rw [pow_succ, htm, DirectSum.of_mul_of]
      exact L.of_eqToIso_hom_app U hdeg prod
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
        Scheme.Modules.nonvanishingLocus_hom_app, L.nonvanishingLocus_gMul_gradedSectionRing, hnvm]
      rcases m.eq_zero_or_pos with rfl | hm
      · simpa only [↓reduceIte] using inf_eq_right.mpr (Scheme.Modules.nonvanishingLocus_le t₀)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne', inf_idem]

/-- For any section `e ∈ Γ(L.obj, U)` and exponent `n : ℕ`, `(L.toDegreeOneSection U e) ^ n` lies
in degree `n` and its degree-`n` component has nonvanishing locus `U` when `n = 0` and
`L.obj.nonvanishingLocus e` when `n > 0`. -/
theorem exists_pow_toDegreeOneSection (L : InvertibleSheaf X) (U : X.Opens) (e : Γ(L.obj, U))
    (n : ℕ) :
    ∃ en : Γ(L.gradedSymmetricAlgebra.obj.X n, U),
      (L.toDegreeOneSection U e) ^ n =
        DirectSum.of (fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) n en ∧
      (L.gradedSymmetricAlgebra.obj.X n).nonvanishingLocus en =
        if n = 0 then U else L.obj.nonvanishingLocus e := by
  have h1 : n • (1 : ℕ) = n := nsmul_one n
  obtain ⟨en₀, hen₀, hnv₀⟩ := L.nonvanishingLocus_pow_of_mem_gradedSectionRingGrading U
    (L.toDegreeOneSection_mem_grade_one U e) n
  refine ⟨(eqToIso (congrArg L.gradedSymmetricAlgebra.obj.X h1)).hom.app U en₀,
    hen₀.trans (L.of_eqToIso_hom_app U h1 en₀), ?_⟩
  refine (Scheme.Modules.nonvanishingLocus_hom_app _ en₀).trans (hnv₀.trans ?_)
  split_ifs with hn
  · rfl
  · rw [toDegreeOneSection_apply,
      DirectSum.of_eq_same (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U))]
    exact Scheme.Modules.nonvanishingLocus_hom_app L.degreeOneComponentIso e

/-- When `e ∈ Γ(L.obj, U)` trivializes `L` over `U` (`L.obj.nonvanishingLocus e = U`), evaluation of
polynomials at `L.toDegreeOneSection U e` is a `Γ(X, U)`-algebra isomorphism
`Γ(X, U)[X] ≃ₐ[Γ(X, U)] L.gradedSectionRing U` sending `X ↦ ẽ` and preserving homogeneous
degrees. -/
@[expose]
noncomputable def polynomialGradedSectionRingAlgEquiv (L : InvertibleSheaf X) {U : X.Opens}
    (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) :
    Polynomial Γ(X, U) ≃ₐ[Γ(X, U)] L.gradedSectionRing U := by
  let φ : Polynomial Γ(X, U) →ₐ[Γ(X, U)] L.gradedSectionRing U :=
    Polynomial.aeval (L.toDegreeOneSection U e)
  have hpow (n : ℕ) : ∃ en : Γ(L.gradedSymmetricAlgebra.obj.X n, U),
      (L.toDegreeOneSection U e) ^ n =
        DirectSum.of (fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) n en ∧
      (L.gradedSymmetricAlgebra.obj.X n).nonvanishingLocus en = U := by
    obtain ⟨en, hen, hnv⟩ := L.exists_pow_toDegreeOneSection U e n
    refine ⟨en, hen, hnv.trans ?_⟩
    split_ifs <;> simp [he]
  choose en hen_pow hen_nv using hpow
  have hbij_smul (n : ℕ) : Function.Bijective fun r : Γ(X, U) ↦ r • en n := by
    have h := (Scheme.Modules.le_nonvanishingLocus_iff (en n) (𝟙 U)).mp (hen_nv n).symm.le U (𝟙 U)
    simpa only [Category.comp_id, op_id, CategoryTheory.Functor.map_id,
      ConcreteCategory.id_apply] using h
  have hφ_monomial (n : ℕ) (r : Γ(X, U)) :
      φ (Polynomial.monomial n r) =
        DirectSum.of (fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, U)) n (r • en n) := by
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      hen_pow n, ← DirectSum.of_smul]
  refine AlgEquiv.ofBijective φ ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
  · ext n
    have hcomp (f : Polynomial Γ(X, U)) : φ f n = f.coeff n • en n := by
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ ih₁ ih₂ =>
        rw [map_add, DirectSum.add_apply, ih₁, ih₂, Polynomial.coeff_add, add_smul]
      | monomial m r =>
        rw [hφ_monomial]
        by_cases hmn : m = n
        · subst hmn
          rw [DirectSum.of_eq_same (β := fun k ↦ Γ(L.gradedSymmetricAlgebra.obj.X k, U)),
            Polynomial.coeff_monomial_same]
        · rw [DirectSum.of_eq_of_ne (β := fun k ↦ Γ(L.gradedSymmetricAlgebra.obj.X k, U)) _ _ _
              (Ne.symm hmn),
            Polynomial.coeff_monomial]
          simp [hmn]
    exact (hbij_smul n).1 ((hcomp p).symm.trans ((congrArg (· n) hpq).trans (hcomp q)))
  · refine DirectSum.induction_on x ⟨0, map_zero φ⟩ (fun n s ↦ ?_) ?_
    · obtain ⟨r, hr⟩ := (hbij_smul n).2 s
      exact ⟨Polynomial.monomial n r, (hφ_monomial n r).trans (congrArg _ hr)⟩
    · rintro y₁ y₂ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
      exact ⟨p₁ + p₂, map_add φ p₁ p₂⟩

/-- Definitional characterization of `polynomialGradedSectionRingAlgEquiv` on polynomials via
`Polynomial.aeval`. -/
theorem polynomialGradedSectionRingAlgEquiv_apply (L : InvertibleSheaf X) {U : X.Opens}
    (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) (p : Polynomial Γ(X, U)) :
    L.polynomialGradedSectionRingAlgEquiv e he p =
      Polynomial.aeval (L.toDegreeOneSection U e) p := rfl

/-- `polynomialGradedSectionRingAlgEquiv` sends the indeterminate `X` to the degree-one generator
`L.toDegreeOneSection U e`. -/
@[simp, grind =]
theorem polynomialGradedSectionRingAlgEquiv_X (L : InvertibleSheaf X) {U : X.Opens}
    (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) :
    L.polynomialGradedSectionRingAlgEquiv e he Polynomial.X = L.toDegreeOneSection U e :=
  Polynomial.aeval_X _

/-- `polynomialGradedSectionRingAlgEquiv` identifies the `n`-th homogeneous monomial submodule of
`Γ(X, U)[X]` with the `n`-th homogeneous component `L.gradedSectionRingGrading U n`. -/
@[simp, grind =]
theorem polynomialGradedSectionRingAlgEquiv_mem_grade_iff (L : InvertibleSheaf X) {U : X.Opens}
    (e : Γ(L.obj, U)) (he : L.obj.nonvanishingLocus e = U) (n : ℕ) (p : Polynomial Γ(X, U)) :
    L.polynomialGradedSectionRingAlgEquiv e he p ∈ L.gradedSectionRingGrading U n ↔
      p ∈ Polynomial.homogeneousSubmodule Γ(X, U) n := by
  let Φ := L.polynomialGradedSectionRingAlgEquiv e he
  choose ek hek_pow _ using L.exists_pow_toDegreeOneSection U e
  have hmon_apply (k : ℕ) (r : Γ(X, U)) :
      Φ (Polynomial.monomial k r) =
        DirectSum.of (fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U)) k (r • ek k) := by
    change Polynomial.aeval (L.toDegreeOneSection U e) (Polynomial.monomial k r) = _
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      hek_pow k, ← DirectSum.of_smul]
  have hmon (k : ℕ) (r : Γ(X, U)) :
      Φ (Polynomial.monomial k r) ∈ L.gradedSectionRingGrading U k := by
    rw [hmon_apply]
    exact L.gradedSymmetricAlgebra.obj.of_mem_gradedSectionsGrading k _
  refine ⟨fun hp ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ hmon n r⟩
  rw [Polynomial.mem_homogeneousSubmodule_iff_eq_monomial]
  apply Φ.injective
  obtain ⟨x, hx⟩ := DirectSum.mem_summand.mp hp
  have hcomp_m (m : ℕ) : Φ p m =
      (∑ k ∈ p.support, Φ (Polynomial.monomial k (p.coeff k))) m := by
    congr 1
    conv_lhs => rw [Polynomial.as_sum_support p]
    exact map_sum Φ _ _
  refine DFinsupp.ext fun m ↦ ?_
  by_cases hmn : m = n
  · subst hmn
    have hx_Φ : DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, U)) m x = Φ p := hx
    rw [hmon_apply, DirectSum.of_eq_same (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U)),
      ← hx, hx_Φ, hcomp_m, DirectSum.sum_apply]
    by_cases hnsup : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · rw [hmon_apply, DirectSum.of_eq_same (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U))]
      · intro k _ hkm
        rw [hmon_apply]
        exact DirectSum.of_eq_of_ne (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U)) _ _ _
          (Ne.symm hkm)
      · intro h'
        exact absurd hnsup h'
    · rw [Polynomial.notMem_support_iff.mp hnsup, zero_smul, Finset.sum_eq_zero]
      intro k hk
      have hkm : k ≠ m := fun h ↦ hnsup (h ▸ hk)
      rw [hmon_apply]
      exact DirectSum.of_eq_of_ne (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U)) _ _ _
        (Ne.symm hkm)
  · have hx' : DirectSum.of (fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U)) n x = Φ p := hx
    rw [hmon_apply,
      DirectSum.of_eq_of_ne (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U)) _ _ _ hmn,
      ← hx',
      DirectSum.of_eq_of_ne (β := fun i ↦ Γ(L.gradedSymmetricAlgebra.obj.X i, U)) _ _ _ hmn]

end ClassAndPolynomial

/-- On the affine line `Spec ℤ[X]`, the global graded section ring of the trivial invertible sheaf
is nontrivial. -/
scoped instance instNontrivialGlobalSectionRingSpecIntPoly :
    Nontrivial ((InvertibleSheaf.trivial (Spec (.of (Polynomial ℤ)))).globalSectionRing) := by
  let X₀ := Spec (.of (Polynomial ℤ))
  let L₀ := InvertibleSheaf.trivial X₀
  let e₀ : Γ(L₀.obj, ⊤) := (InvertibleSheaf.trivialObjIsoUnit X₀).inv.app ⊤ (1 : Γ(X₀, ⊤))
  have he₀ : L₀.obj.nonvanishingLocus e₀ = ⊤ :=
    (Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit X₀).symm
      (1 : Γ(X₀, ⊤))).trans
        ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(X₀, ⊤))).trans X₀.basicOpen_one)
  have : Nontrivial (CommRingCat.of (Polynomial ℤ)) := inferInstanceAs (Nontrivial (Polynomial ℤ))
  have : Nontrivial Γ(X₀, ⊤) :=
    (Scheme.ΓSpecIso (.of (Polynomial ℤ))).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact (L₀.polynomialGradedSectionRingAlgEquiv e₀ he₀).symm.toEquiv.nontrivial

end InvertibleSheaf

end TauCeti.AlgebraicGeometry

end
