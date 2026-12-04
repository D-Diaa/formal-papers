module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.KNOS
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification

import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.AlcoveWeightModule
import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.RationalBaseChange
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# Rational-Model Transport for Semi-Infinite Flag Weight Modules

Transports the alcove-path `WeightGroupAlgebra`-module structure `orderedSimplyLacedWeightModule`
from the pinned rational root system `(t.rationalRootSystem ht, t.rationalBase ht)` over `ℚ` to
any finite irreducible reduced crystallographic simply-laced root system `(P, b)` over an
arbitrary characteristic-zero field `R`, using the base-change comparison in `RationalBaseChange`.

## Main declarations

* `RootPairing.SemiInfiniteFlag.simplyLacedWeightModule`,
  `simplyLacedWeightModule_isScalarTower`,
  `simplyLacedWeightModule_twistShift`,
  `simplyLacedWeightModule_knos`,
  `simplyLacedWeightModule_nontrivial_of_ne_zero`
* `RootPairing.SemiInfiniteFlag.exists_weightModule_of_isSimplyLaced`
-/

public section

namespace RootPairing.SemiInfiniteFlag

section RationalTransport

private lemma nonempty_index_of_isIrreducible {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsIrreducible] : Nonempty ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have htop : (⊤ : Submodule R M) = ⊥ := by
    rw [← RootPairing.IsRootSystem.span_root_eq_top (P := P), Set.range_eq_empty,
      Submodule.span_empty]
  have _ : Nontrivial M := RootPairing.IsIrreducible.nontrivial P
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hmem : x ∈ (⊥ : Submodule R M) := htop ▸ Submodule.mem_top
  exact hx (by simpa using hmem)

section TransportHelpers

private structure RationalComparison
    {ι R M N : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] where
  eι : Fin (TauCeti.classifiedDynkinType b).numRoots ≃ ι
  eW : ((TauCeti.classifiedDynkinType b).rationalRootSystem
    (TauCeti.valid_classifiedDynkinType b)).weylGroup ≃* P.weylGroup
  fM : (Fin (TauCeti.classifiedDynkinType b).rank → ℚ) →+ M
  fN : (Fin (TauCeti.classifiedDynkinType b).rank → ℚ) →+ N
  hfM_root : ∀ i,
    fM (((TauCeti.classifiedDynkinType b).rationalRootSystem
      (TauCeti.valid_classifiedDynkinType b)).root i) = P.root (eι i)
  hfN_coroot : ∀ i,
    fN (((TauCeti.classifiedDynkinType b).rationalRootSystem
      (TauCeti.valid_classifiedDynkinType b)).coroot i) = P.coroot (eι i)
  hpair : ∀ x y,
    P.toLinearMap (fM x) (fN y) =
      ((((TauCeti.classifiedDynkinType b).rationalRootSystem
        (TauCeti.valid_classifiedDynkinType b)).toLinearMap x y : ℚ) : R)
  hfM_smul : ∀ (q : ℚ) x, fM (q • x) = (q : R) • fM x
  hfN_smul : ∀ (q : ℚ) y, fN (q • y) = (q : R) • fN y
  hsupp : ∀ i,
    i ∈ ((TauCeti.classifiedDynkinType b).rationalBase
      (TauCeti.valid_classifiedDynkinType b)).support ↔ eι i ∈ b.support
  heW_ofIdx : ∀ i,
    eW (RootPairing.weylGroup.ofIdx
      ((TauCeti.classifiedDynkinType b).rationalRootSystem
        (TauCeti.valid_classifiedDynkinType b)) i) =
      RootPairing.weylGroup.ofIdx P (eι i)
  heW_perm : ∀ w i,
    P.weylGroupToPerm (eW w) (eι i) =
      eι (((TauCeti.classifiedDynkinType b).rationalRootSystem
        (TauCeti.valid_classifiedDynkinType b)).weylGroupToPerm w i)
  hfM_weyl : ∀ w x, fM (w • x) = eW w • fM x

private noncomputable def rationalComparison
    {ι R M N : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] :
    RationalComparison P b := by
  have h := exists_rationalBaseChange_comparison P b
  exact
    { eι := h.choose
      eW := h.choose_spec.choose
      fM := h.choose_spec.choose_spec.choose
      fN := h.choose_spec.choose_spec.choose_spec.choose
      hfM_root := h.choose_spec.choose_spec.choose_spec.choose_spec.1
      hfN_coroot := h.choose_spec.choose_spec.choose_spec.choose_spec.2.1
      hpair := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
      hfM_smul := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
      hfN_smul := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
      hsupp := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      heW_ofIdx := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
      heW_perm := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
      hfM_weyl := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2 }

private noncomputable def compWeightEquiv {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀) (b₀ : P₀.Base) [P₀.IsRootSystem]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [P.IsRootSystem]
    {eι : ι₀ ≃ ι} {fM : M₀ →+ M} {fN : N₀ →+ N}
    (hfM_root : ∀ i, fM (P₀.root i) = P.root (eι i))
    (hfN_coroot : ∀ i, fN (P₀.coroot i) = P.coroot (eι i))
    (hpair : ∀ x y, P.toLinearMap (fM x) (fN y) = ((P₀.toLinearMap x y : ℚ) : R))
    (hfM_smul : ∀ (q : ℚ) (x : M₀), fM (q • x) = (q : R) • fM x)
    (hfN_smul : ∀ (q : ℚ) (y : N₀), fN (q • y) = (q : R) • fN y)
    (hsupp : ∀ i, i ∈ b₀.support ↔ eι i ∈ b.support) :
    P₀.weightLattice ≃+ P.weightLattice :=
  let h := rationalBaseChange_weightLattice_and_corootSpan P₀ b₀ P b hfM_root hfN_coroot hpair
    hfM_smul hfN_smul hsupp
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨fM x.1, h.2.2.2.2.1 x.1 x.2⟩
       map_zero' := Subtype.ext (map_zero fM)
       map_add' := fun x y ↦ Subtype.ext (map_add fM x.1 y.1) } :
      P₀.weightLattice →+ P.weightLattice)
    ⟨fun _ _ heq ↦ Subtype.ext (h.1 (congrArg Subtype.val heq)),
     fun y ↦ let ⟨x, hx, hxy⟩ := h.2.2.2.2.2.1 y.1 y.2; ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

private noncomputable def compCorootEquiv {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀) (b₀ : P₀.Base) [P₀.IsRootSystem]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [P.IsRootSystem]
    {eι : ι₀ ≃ ι} {fM : M₀ →+ M} {fN : N₀ →+ N}
    (hfM_root : ∀ i, fM (P₀.root i) = P.root (eι i))
    (hfN_coroot : ∀ i, fN (P₀.coroot i) = P.coroot (eι i))
    (hpair : ∀ x y, P.toLinearMap (fM x) (fN y) = ((P₀.toLinearMap x y : ℚ) : R))
    (hfM_smul : ∀ (q : ℚ) (x : M₀), fM (q • x) = (q : R) • fM x)
    (hfN_smul : ∀ (q : ℚ) (y : N₀), fN (q • y) = (q : R) • fN y)
    (hsupp : ∀ i, i ∈ b₀.support ↔ eι i ∈ b.support) :
    P₀.corootSpan ℤ ≃+ P.corootSpan ℤ :=
  let h := rationalBaseChange_weightLattice_and_corootSpan P₀ b₀ P b hfM_root hfN_coroot hpair
    hfM_smul hfN_smul hsupp
  AddEquiv.ofBijective
    ({ toFun := fun y ↦ ⟨fN y.1, h.2.2.2.2.2.2.1 y.1 y.2⟩
       map_zero' := Subtype.ext (map_zero fN)
       map_add' := fun x y ↦ Subtype.ext (map_add fN x.1 y.1) } :
      P₀.corootSpan ℤ →+ P.corootSpan ℤ)
    ⟨fun _ _ heq ↦ Subtype.ext (h.2.1 (congrArg Subtype.val heq)),
     fun z ↦ let ⟨y, hy, hyz⟩ := h.2.2.2.2.2.2.2.1 z.1 z.2; ⟨⟨y, hy⟩, Subtype.ext hyz⟩⟩

private noncomputable def transportedAlg {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀)
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N)
    (eW : P₀.weylGroup ≃* P.weylGroup)
    (eP : P₀.weightLattice ≃+ P.weightLattice)
    (eQ : P₀.corootSpan ℤ ≃+ P.corootSpan ℤ)
    (m₀ : Module (WeightGroupAlgebra P₀) (SemiInfKGroup P₀))
    (hst₀ : let _ := m₀
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P₀) (SemiInfKGroup P₀)) :
    WeightGroupAlgebra P →ₐ[LaurentPolynomial ℤ]
      Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P) :=
  let eK : SemiInfKGroup P₀ ≃ₗ[LaurentPolynomial ℤ] SemiInfKGroup P :=
    Finsupp.domLCongr (eW.toEquiv.prodCongr (eQ.toEquiv.prodCongr eP.toEquiv))
  let eA : WeightGroupAlgebra P₀ ≃ₐ[LaurentPolynomial ℤ] WeightGroupAlgebra P :=
    AddMonoidAlgebra.domCongr (LaurentPolynomial ℤ) (LaurentPolynomial ℤ) eP
  let alg₀ : WeightGroupAlgebra P₀ →ₐ[LaurentPolynomial ℤ]
      Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P₀) :=
    { toFun := fun r ↦
        { toFun := fun x ↦ @HSMul.hSMul _ _ _ (@instHSMul _ _ m₀.toSMul) r x
          map_add' := fun x y ↦ m₀.smul_add r x y
          map_smul' := fun c x ↦ by
            let _ := m₀; have _ := hst₀
            rw [← algebraMap_smul (WeightGroupAlgebra P₀) c x, ← mul_smul, ← Algebra.commutes,
              mul_smul, algebraMap_smul]; rfl }
      map_one' := LinearMap.ext fun x ↦ m₀.one_smul x
      map_mul' := fun r₁ r₂ ↦ LinearMap.ext fun x ↦ m₀.mul_smul r₁ r₂ x
      map_zero' := LinearMap.ext fun x ↦ m₀.zero_smul x
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun x ↦ m₀.add_smul r₁ r₂ x
      commutes' := fun c ↦ LinearMap.ext fun x ↦ by
        let _ := m₀; have _ := hst₀
        exact algebraMap_smul (WeightGroupAlgebra P₀) c x }
  { toFun := fun r ↦ eK.toLinearMap.comp ((alg₀ (eA.symm r)).comp eK.symm.toLinearMap)
    map_one' := LinearMap.ext fun x ↦ by simp
    map_mul' := fun r₁ r₂ ↦ LinearMap.ext fun x ↦ by simp [LinearMap.comp_apply]
    map_zero' := LinearMap.ext fun x ↦ by simp
    map_add' := fun r₁ r₂ ↦ LinearMap.ext fun x ↦ by simp [LinearMap.comp_apply]
    commutes' := fun c ↦ LinearMap.ext fun x ↦ by
      change eK ((alg₀ (eA.symm (algebraMap _ _ c))) (eK.symm x)) = c • x
      rw [AlgEquiv.commutes, alg₀.commutes, Module.algebraMap_end_apply, map_smul,
        LinearEquiv.apply_symm_apply] }

@[instance_reducible]
private noncomputable def transportedWeightModule {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀)
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N)
    (eW : P₀.weylGroup ≃* P.weylGroup)
    (eP : P₀.weightLattice ≃+ P.weightLattice)
    (eQ : P₀.corootSpan ℤ ≃+ P.corootSpan ℤ)
    (m₀ : Module (WeightGroupAlgebra P₀) (SemiInfKGroup P₀))
    (hst₀ : let _ := m₀
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P₀) (SemiInfKGroup P₀)) :
    Module (WeightGroupAlgebra P) (SemiInfKGroup P) :=
  Module.compHom (SemiInfKGroup P) (transportedAlg P₀ P eW eP eQ m₀ hst₀).toRingHom

private lemma transportedWeightModule_weightChar_smul {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀)
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N)
    (eW : P₀.weylGroup ≃* P.weylGroup)
    (eP : P₀.weightLattice ≃+ P.weightLattice)
    (eQ : P₀.corootSpan ℤ ≃+ P.corootSpan ℤ)
    (m₀ : Module (WeightGroupAlgebra P₀) (SemiInfKGroup P₀))
    (hst₀ : let _ := m₀
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P₀) (SemiInfKGroup P₀))
    (lam : P.weightLattice) (x : SemiInfKGroup P) :
    let eK : SemiInfKGroup P₀ ≃ₗ[LaurentPolynomial ℤ] SemiInfKGroup P :=
      Finsupp.domLCongr (eW.toEquiv.prodCongr (eQ.toEquiv.prodCongr eP.toEquiv))
    let _ := transportedWeightModule P₀ P eW eP eQ m₀ hst₀
    weightChar P lam • x =
      eK (@HSMul.hSMul _ _ _ (@instHSMul _ _ m₀.toSMul)
        (weightChar P₀ (eP.symm lam)) (eK.symm x)) := by
  let eK : SemiInfKGroup P₀ ≃ₗ[LaurentPolynomial ℤ] SemiInfKGroup P :=
    Finsupp.domLCongr (eW.toEquiv.prodCongr (eQ.toEquiv.prodCongr eP.toEquiv))
  let eA : WeightGroupAlgebra P₀ ≃ₐ[LaurentPolynomial ℤ] WeightGroupAlgebra P :=
    AddMonoidAlgebra.domCongr (LaurentPolynomial ℤ) (LaurentPolynomial ℤ) eP
  have heA_wc : ∀ mu, eA (weightChar P₀ mu) = weightChar P (eP mu) := fun mu ↦ by
    rw [weightChar_def, weightChar_def]
    change AddMonoidAlgebra.mapDomainAlgHom (LaurentPolynomial ℤ) (LaurentPolynomial ℤ)
      eP.toAddMonoidHom (AddMonoidAlgebra.single mu 1) = AddMonoidAlgebra.single (eP mu) 1
    simp [AddMonoidAlgebra.mapDomainAlgHom_apply]
  have hsymm : eA.symm (weightChar P lam) = weightChar P₀ (eP.symm lam) := by
    apply eA.injective
    rw [AlgEquiv.apply_symm_apply, heA_wc, AddEquiv.apply_symm_apply]
  change eK (@HSMul.hSMul _ _ _ (@instHSMul _ _ m₀.toSMul)
      (eA.symm (weightChar P lam)) (eK.symm x)) = _
  rw [hsymm]

private lemma transportedWeightModule_isScalarTower {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀)
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N)
    (eW : P₀.weylGroup ≃* P.weylGroup)
    (eP : P₀.weightLattice ≃+ P.weightLattice)
    (eQ : P₀.corootSpan ℤ ≃+ P.corootSpan ℤ)
    (m₀ : Module (WeightGroupAlgebra P₀) (SemiInfKGroup P₀))
    (hst₀ : let _ := m₀
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P₀) (SemiInfKGroup P₀)) :
    let _ := transportedWeightModule P₀ P eW eP eQ m₀ hst₀
    IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) := by
  let _ := transportedWeightModule P₀ P eW eP eQ m₀ hst₀
  exact ⟨fun c r x ↦ by
    change (transportedAlg P₀ P eW eP eQ m₀ hst₀ (c • r)) x =
      c • (transportedAlg P₀ P eW eP eQ m₀ hst₀ r) x
    rw [map_smul]; rfl⟩

private lemma comp_longestElement {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀) (b₀ : P₀.Base) [Finite ι₀]
    [P₀.IsCrystallographic] [P₀.IsReduced]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
    [P.IsCrystallographic] [P.IsReduced]
    {eι : ι₀ ≃ ι} {eW : P₀.weylGroup ≃* P.weylGroup} {fM : M₀ →+ M}
    (hfM_root : ∀ i, fM (P₀.root i) = P.root (eι i))
    (hsupp : ∀ i, i ∈ b₀.support ↔ eι i ∈ b.support)
    (heW_perm : ∀ w i, P.weylGroupToPerm (eW w) (eι i) = eι (P₀.weylGroupToPerm w i)) :
    eW (TauCeti.longestElement P₀ b₀) = TauCeti.longestElement P b := by
  have hisPos : ∀ i, b.IsPos (eι i) ↔ b₀.IsPos i := fun i ↦ by
    rw [b.isPos_iff, b₀.isPos_iff, rationalBaseChange_height P₀ b₀ P b hfM_root hsupp]
  refine TauCeti.eq_longestElement_of_inversions_eq_posRoots (P := P) (b := b) ?_
  ext j; obtain ⟨i, rfl⟩ := eι.surjective j
  simp only [TauCeti.mem_inversions, hisPos, heW_perm, TauCeti.mem_posRoots]
  have h1 := (TauCeti.mem_inversions P₀ b₀ (TauCeti.longestElement P₀ b₀) i).mp
  rw [TauCeti.inversions_longestElement, TauCeti.mem_posRoots] at h1
  exact ⟨fun ⟨hp, _⟩ ↦ hp, fun hp ↦ h1 hp⟩

private lemma transportedWeightModule_twistShift {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀) (b₀ : P₀.Base) [Finite ι₀]
    [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (eι : ι₀ ≃ ι) (eW : P₀.weylGroup ≃* P.weylGroup)
    (fM : M₀ →+ M) (fN : N₀ →+ N)
    (hfM_root : ∀ i, fM (P₀.root i) = P.root (eι i))
    (hfN_coroot : ∀ i, fN (P₀.coroot i) = P.coroot (eι i))
    (hpair : ∀ x y, P.toLinearMap (fM x) (fN y) = ((P₀.toLinearMap x y : ℚ) : R))
    (hfM_smul : ∀ (q : ℚ) (x : M₀), fM (q • x) = (q : R) • fM x)
    (hfN_smul : ∀ (q : ℚ) (y : N₀), fN (q • y) = (q : R) • fN y)
    (hsupp : ∀ i, i ∈ b₀.support ↔ eι i ∈ b.support)
    (heW_perm : ∀ w i, P.weylGroupToPerm (eW w) (eι i) = eι (P₀.weylGroupToPerm w i))
    (hfM_weyl : ∀ w x, fM (w • x) = eW w • fM x)
    (m₀ : Module (WeightGroupAlgebra P₀) (SemiInfKGroup P₀))
    (hst₀ : let _ := m₀
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P₀) (SemiInfKGroup P₀))
    (htw₀ : let _ := m₀
      ∀ (lam ν : P₀.weightLattice) (ξ : P₀.corootSpan ℤ) (x : SemiInfKGroup P₀),
        weightChar P₀ lam • twistShift P₀ b₀ ξ ν x =
          twistShift P₀ b₀ ξ ν (weightChar P₀ lam • x))
    (lam ν : P.weightLattice) (ξ : P.corootSpan ℤ) (x : SemiInfKGroup P) :
    let eP := compWeightEquiv P₀ b₀ P b hfM_root hfN_coroot hpair hfM_smul hfN_smul hsupp
    let eQ := compCorootEquiv P₀ b₀ P b hfM_root hfN_coroot hpair hfM_smul hfN_smul hsupp
    let _ := transportedWeightModule P₀ P eW eP eQ m₀ hst₀
    weightChar P lam • twistShift P b ξ ν x =
      twistShift P b ξ ν (weightChar P lam • x) := by
  dsimp only
  have hw₀ := comp_longestElement P₀ b₀ P b hfM_root hsupp heW_perm
  have hint := (rationalBaseChange_weightLattice_and_corootSpan P₀ b₀ P b hfM_root hfN_coroot
    hpair hfM_smul hfN_smul hsupp).2.2.2.1
  let eP := compWeightEquiv P₀ b₀ P b hfM_root hfN_coroot hpair hfM_smul hfN_smul hsupp
  let eQ := compCorootEquiv P₀ b₀ P b hfM_root hfN_coroot hpair hfM_smul hfN_smul hsupp
  let eIdx := eW.toEquiv.prodCongr (eQ.toEquiv.prodCongr eP.toEquiv)
  let eK : SemiInfKGroup P₀ ≃ₗ[LaurentPolynomial ℤ] SemiInfKGroup P := Finsupp.domLCongr eIdx
  have heK_sb : ∀ u ξ' ν',
      eK (schubertLineBundle P₀ u ξ' ν') = schubertLineBundle P (eW u) (eQ ξ') (eP ν') :=
    fun u ξ' ν' ↦ by
      rw [schubertLineBundle_def, schubertLineBundle_def]
      exact Finsupp.equivMapDomain_single eIdx (u, ξ', ν') 1
  have heK_tw : ∀ ξ' ν' y,
      eK (twistShift P₀ b₀ ξ' ν' y) = twistShift P b (eQ ξ') (eP ν') (eK y) := fun ξ' ν' y ↦ by
    have hlm : eK.toLinearMap.comp (twistShift P₀ b₀ ξ' ν') =
        (twistShift P b (eQ ξ') (eP ν')).comp eK.toLinearMap := by
      refine Finsupp.lhom_ext fun p c ↦ ?_
      have hs : Finsupp.single p c = c • schubertLineBundle P₀ p.1 p.2.1 p.2.2 := by
        rw [schubertLineBundle_def, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, LinearMap.comp_apply, LinearMap.comp_apply, map_smul, map_smul, map_smul, map_smul]
      congr 1
      change eK (twistShift P₀ b₀ ξ' ν' (schubertLineBundle P₀ p.1 p.2.1 p.2.2)) =
        twistShift P b (eQ ξ') (eP ν') (eK (schubertLineBundle P₀ p.1 p.2.1 p.2.2))
      rw [twistShift_schubertLineBundle, map_smul, heK_sb, heK_sb, twistShift_schubertLineBundle,
        map_add, map_add]
      congr 2
      have harg : -(TauCeti.longestElement P b • ((eP p.2.2 : P.weightLattice) : M)) =
          fM (-(TauCeti.longestElement P₀ b₀ • (p.2.2 : M₀))) := by
        rw [map_neg, hfM_weyl, hw₀]; rfl
      rw [harg]
      exact (hint _ _).symm
    exact LinearMap.congr_fun hlm y
  have hact := transportedWeightModule_weightChar_smul P₀ P eW eP eQ m₀ hst₀
  rw [hact, hact]
  have htw_symm : eK.symm (twistShift P b ξ ν x) =
      twistShift P₀ b₀ (eQ.symm ξ) (eP.symm ν) (eK.symm x) := by
    apply eK.injective
    rw [LinearEquiv.apply_symm_apply, heK_tw, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [htw_symm, htw₀, heK_tw, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

private lemma transportedWeightModule_knos {ι₀ M₀ N₀ ι R M N : Type*}
    [AddCommGroup M₀] [Module ℚ M₀] [AddCommGroup N₀] [Module ℚ N₀]
    (P₀ : RootPairing ι₀ ℚ M₀ N₀) (b₀ : P₀.Base) [Finite ι₀]
    [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (hcomm₀ : ∀ i j, P₀.pairingIn ℤ i j = P₀.pairingIn ℤ j i)
    (eι : ι₀ ≃ ι) (eW : P₀.weylGroup ≃* P.weylGroup)
    (fM : M₀ →+ M) (fN : N₀ →+ N)
    (hfM_root : ∀ i, fM (P₀.root i) = P.root (eι i))
    (hfN_coroot : ∀ i, fN (P₀.coroot i) = P.coroot (eι i))
    (hpair : ∀ x y, P.toLinearMap (fM x) (fN y) = ((P₀.toLinearMap x y : ℚ) : R))
    (hfM_smul : ∀ (q : ℚ) (x : M₀), fM (q • x) = (q : R) • fM x)
    (hfN_smul : ∀ (q : ℚ) (y : N₀), fN (q • y) = (q : R) • fN y)
    (hsupp : ∀ i, i ∈ b₀.support ↔ eι i ∈ b.support)
    (heW_ofIdx : ∀ i,
      eW (RootPairing.weylGroup.ofIdx P₀ i) = RootPairing.weylGroup.ofIdx P (eι i))
    (heW_perm : ∀ w i, P.weylGroupToPerm (eW w) (eι i) = eι (P₀.weylGroupToPerm w i))
    (hfM_weyl : ∀ w x, fM (w • x) = eW w • fM x)
    (m₀ : Module (WeightGroupAlgebra P₀) (SemiInfKGroup P₀))
    (hst₀ : let _ := m₀
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P₀) (SemiInfKGroup P₀))
    (hknos₀ : let _ := m₀
      ∀ {lam : M₀} (hmin : P₀.IsMinusculeWeight lam) {k : b₀.support} {x y : P₀.weylGroup},
        x • b₀.fundamentalWeightBasis k = lam →
        b₀.IsMinimalRightCosetRep {i : b₀.support | i ≠ k} x⁻¹ →
        y * x = b₀.intertwiningWeyl {i : b₀.support | i ≠ k} →
        ∀ {ωx ωy : List b₀.support},
          (TauCeti.weylCoxeterSystem P₀ b₀).IsReduced ωx →
          (TauCeti.weylCoxeterSystem P₀ b₀).wordProd ωx = x →
          (TauCeti.weylCoxeterSystem P₀ b₀).IsReduced ωy →
          (TauCeti.weylCoxeterSystem P₀ b₀).wordProd ωy = y →
          ∀ w : P₀.weylGroup,
            weightChar P₀ ⟨lam, hmin.mem_weightLattice⟩ • schubertClass P₀ w =
              knosWalkSum P₀ b₀ lam hmin.mem_weightLattice ωx ωy w)
    {lam : M} (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup}
    (hx_smul : x • b.fundamentalWeightBasis k = lam)
    (hx_min : b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹)
    (hyx : y * x = b.intertwiningWeyl {i : b.support | i ≠ k})
    {ωx ωy : List b.support}
    (hωx_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
    (hωx_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωx = x)
    (hωy_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
    (hωy_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωy = y)
    (w : P.weylGroup) :
    let eP := compWeightEquiv P₀ b₀ P b hfM_root hfN_coroot hpair hfM_smul hfN_smul hsupp
    let eQ := compCorootEquiv P₀ b₀ P b hfM_root hfN_coroot hpair hfM_smul hfN_smul hsupp
    let _ := transportedWeightModule P₀ P eW eP eQ m₀ hst₀
    weightChar P ⟨lam, hmin.mem_weightLattice⟩ • schubertClass P w =
      knosWalkSum P b lam hmin.mem_weightLattice ωx ωy w := by
  classical
  dsimp only
  obtain ⟨hfM_inj, _, hfw, hint, hfw_mem, _, _, _, hrtc, hmin_iff⟩ :=
    rationalBaseChange_weightLattice_and_corootSpan P₀ b₀ P b hfM_root hfN_coroot hpair
      hfM_smul hfN_smul hsupp
  let esupp := baseSupportEquiv eι hsupp
  have hrefl_perm : ∀ i j, eι (P₀.reflectionPerm i j) = P.reflectionPerm (eι i) (eι j) := by
    intro i j
    have h1 := heW_perm (RootPairing.weylGroup.ofIdx P₀ i) j
    rw [heW_ofIdx, RootPairing.weylGroupToPerm_ofIdx_apply,
      RootPairing.weylGroupToPerm_ofIdx_apply] at h1
    exact h1.symm
  have hisPos : ∀ i, b.IsPos (eι i) ↔ b₀.IsPos i := fun i ↦ by
    rw [b.isPos_iff, b₀.isPos_iff, rationalBaseChange_height P₀ b₀ P b hfM_root hsupp]
  have hposAbs : ∀ i, TauCeti.posRootAbs P b (eι i) = eι (TauCeti.posRootAbs P₀ b₀ i) := fun i ↦ by
    by_cases hi : b₀.IsPos i
    · rw [TauCeti.posRootAbs_of_isPos P₀ b₀ hi,
        TauCeti.posRootAbs_of_isPos P b ((hisPos i).mpr hi)]
    · rw [TauCeti.posRootAbs_of_isNeg P₀ b₀ hi,
        TauCeti.posRootAbs_of_isNeg P b (mt (hisPos i).mp hi), hrefl_perm]
  obtain ⟨hwordProd, hlength⟩ :=
    rationalBaseChange_wordProd_and_length P₀ b₀ P b hsupp heW_ofIdx
  have hisRed : ∀ ω : List b₀.support,
      (TauCeti.weylCoxeterSystem P b).IsReduced (ω.map esupp) ↔
        (TauCeti.weylCoxeterSystem P₀ b₀).IsReduced ω := fun ω ↦ by
    change (TauCeti.weylCoxeterSystem P b).length
        ((TauCeti.weylCoxeterSystem P b).wordProd (ω.map esupp)) = (ω.map esupp).length ↔ _
    rw [hwordProd, hlength, List.length_map]; rfl
  have hqbg : ∀ u α, TauCeti.QBGEdge P b (eW u) (eι α) ↔ TauCeti.QBGEdge P₀ b₀ u α := fun u α ↦ by
    simp only [TauCeti.qbgEdge_iff, TauCeti.isBruhatEdge_iff, TauCeti.isQuantumEdge_iff, hisPos,
      ← heW_ofIdx, ← map_mul, hlength, rationalBaseChange_flip_height P₀ b₀ P b hfN_coroot hsupp]
  have hw₀ := comp_longestElement P₀ b₀ P b hfM_root hsupp heW_perm
  have hmin_coset : ∀ (J : Set b₀.support) (u : P₀.weylGroup),
      b.IsMinimalRightCosetRep (esupp '' J) (eW u) ↔ b₀.IsMinimalRightCosetRep J u := by
    intro J u
    rw [b.isMinimalRightCosetRep_iff_pos, b₀.isMinimalRightCosetRep_iff_pos]
    constructor
    · intro h j hj
      have h' := (TauCeti.mem_posRoots P b _).mp (h (esupp j) ⟨j, hj, rfl⟩)
      rw [TauCeti.mem_posRoots]
      rw [baseSupportEquiv_coe_apply, ← map_inv, heW_perm, hisPos] at h'
      exact h'
    · rintro h _ ⟨j, hj, rfl⟩
      rw [TauCeti.mem_posRoots]
      rw [baseSupportEquiv_coe_apply, ← map_inv, heW_perm, hisPos]
      exact (TauCeti.mem_posRoots P₀ b₀ _).mp (h j hj)
  have hintertw :=
    rationalBaseChange_intertwiningWeyl P₀ b₀ P b hfM_inj hfM_root hsupp heW_perm hisPos
  have hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i := fun i j ↦ by
    obtain ⟨a, rfl⟩ := eι.surjective i; obtain ⟨c, rfl⟩ := eι.surjective j
    rw [← intPairing_root_coroot, ← intPairing_root_coroot, ← hfM_root, ← hfN_coroot,
      ← hfM_root, ← hfN_coroot, hint, hint, intPairing_root_coroot, intPairing_root_coroot, hcomm₀]
  have hintForm : ∀ u v : M₀, intForm P b (fM u) (fM v) = intForm P₀ b₀ u v := fun u v ↦ by
    rw [intForm_def, intForm_def, ← hrtc, hint]
  let eP := compWeightEquiv P₀ b₀ P b hfM_root hfN_coroot hpair hfM_smul hfN_smul hsupp
  let eQ := compCorootEquiv P₀ b₀ P b hfM_root hfN_coroot hpair hfM_smul hfN_smul hsupp
  let eIdx := eW.toEquiv.prodCongr (eQ.toEquiv.prodCongr eP.toEquiv)
  let eK : SemiInfKGroup P₀ ≃ₗ[LaurentPolynomial ℤ] SemiInfKGroup P := Finsupp.domLCongr eIdx
  have heK_sc : ∀ u, eK (schubertClass P₀ u) = schubertClass P (eW u) := fun u ↦ by
    rw [schubertClass_def, schubertClass_def, schubertLineBundle_def, schubertLineBundle_def]
    simp [eK, eIdx]
  have heK_knos := rationalBaseChange_knosWalkSum P₀ b₀ P b (eP := eP) (eQ := eQ)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hfM_root hsupp heW_ofIdx heW_perm hfM_weyl hrefl_perm hposAbs
    hqbg hw₀ hrtc hintForm hcomm₀ hcomm hfw_mem
  set lam₀ : P₀.weightLattice := eP.symm ⟨lam, hmin.mem_weightLattice⟩
  have hlam_eq : fM lam₀.1 = lam := congrArg Subtype.val (eP.apply_symm_apply ⟨lam, _⟩)
  have hmin₀ : P₀.IsMinusculeWeight lam₀.1 := (hmin_iff lam₀.1).mp (hlam_eq.symm ▸ hmin)
  set k₀ := esupp.symm k; set x₀ := eW.symm x; set y₀ := eW.symm y
  set ωx₀ := ωx.map esupp.symm; set ωy₀ := ωy.map esupp.symm; set w₀ := eW.symm w
  have hωx_back : ωx₀.map esupp = ωx := by simp [ωx₀]
  have hωy_back : ωy₀.map esupp = ωy := by simp [ωy₀]
  have hx₀_smul : x₀ • b₀.fundamentalWeightBasis k₀ = lam₀.1 := hfM_inj <| by
    rw [hfM_weyl, hfw, hlam_eq]
    simpa [x₀, k₀, esupp] using hx_smul
  have hset : esupp '' {i : b₀.support | i ≠ k₀} = {i : b.support | i ≠ k} := by
    ext j; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi, hij⟩ ↦ by subst hij; exact fun h ↦ hi (by simp [k₀, ← h]),
      fun hj ↦ ⟨esupp.symm j, fun h ↦ hj (by simpa [k₀] using congrArg esupp h), by simp⟩⟩
  have hx₀_min : b₀.IsMinimalRightCosetRep {i : b₀.support | i ≠ k₀} x₀⁻¹ := by
    refine (hmin_coset _ _).mp ?_; rw [hset, map_inv]; simpa [x₀] using hx_min
  have hyx₀ : y₀ * x₀ = b₀.intertwiningWeyl {i : b₀.support | i ≠ k₀} :=
    eW.injective (by rw [map_mul, hintertw, hset]; simpa [x₀, y₀] using hyx)
  have hωx₀_red : (TauCeti.weylCoxeterSystem P₀ b₀).IsReduced ωx₀ :=
    (hisRed ωx₀).mp (hωx_back.symm ▸ hωx_red)
  have hωx₀_prod : (TauCeti.weylCoxeterSystem P₀ b₀).wordProd ωx₀ = x₀ :=
    eW.injective (by rw [← hwordProd, hωx_back]; simpa [x₀] using hωx_prod)
  have hωy₀_red : (TauCeti.weylCoxeterSystem P₀ b₀).IsReduced ωy₀ :=
    (hisRed ωy₀).mp (hωy_back.symm ▸ hωy_red)
  have hωy₀_prod : (TauCeti.weylCoxeterSystem P₀ b₀).wordProd ωy₀ = y₀ :=
    eW.injective (by rw [← hwordProd, hωy_back]; simpa [y₀] using hωy_prod)
  have hsc_symm : eK.symm (schubertClass P w) = schubertClass P₀ w₀ := by
    apply eK.injective; rw [LinearEquiv.apply_symm_apply, heK_sc]; simp [w₀]
  rw [transportedWeightModule_weightChar_smul P₀ P eW eP eQ m₀ hst₀, hsc_symm]
  have hknos_inst := hknos₀ hmin₀ hx₀_smul hx₀_min hyx₀ hωx₀_red hωx₀_prod hωy₀_red hωy₀_prod w₀
  have hlam₀_sub : (⟨lam₀.1, hmin₀.mem_weightLattice⟩ : P₀.weightLattice) = lam₀ := rfl
  rw [hlam₀_sub] at hknos_inst
  rw [hknos_inst, heK_knos]
  have hw_eq : eW w₀ = w := by simp [w₀]
  have hωx_back' : ωx₀.map (baseSupportEquiv eι hsupp) = ωx := hωx_back
  have hωy_back' : ωy₀.map (baseSupportEquiv eι hsupp) = ωy := hωy_back
  rw [hωx_back', hωy_back', hw_eq]
  generalize hfw_mem lam₀.1 hmin₀.mem_weightLattice = h1
  revert h1
  rw [hlam_eq]
  intro h1
  rfl

end TransportHelpers

variable {ι R M N : Type*} [Field R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

private lemma isSimplyLaced_rationalBase
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced) :
    (TauCeti.classifiedDynkinType
      ((TauCeti.classifiedDynkinType b).rationalBase
        (TauCeti.valid_classifiedDynkinType b))).IsSimplyLaced := by
  have hcl₀ : TauCeti.classifiedDynkinType
      ((TauCeti.classifiedDynkinType b).rationalBase (TauCeti.valid_classifiedDynkinType b)) =
      TauCeti.classifiedDynkinType b :=
    (TauCeti.DynkinType.hasCartanType_rationalRootSystem _
      (TauCeti.valid_classifiedDynkinType b)).classifiedDynkinType_eq
      (TauCeti.valid_classifiedDynkinType b)
  exact hcl₀.symm ▸ hsl

/-- Canonical `WeightGroupAlgebra P`-module structure on `SemiInfKGroup P` for any simply-laced
finite irreducible reduced crystallographic root system over an arbitrary characteristic-zero field,
constructed directly by transporting `orderedSimplyLacedWeightModule` from the pinned rational model
(including on type `E₈`, without proof-irrelevance erasure). -/
@[instance_reducible]
noncomputable def simplyLacedWeightModule
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced) :
    Module (WeightGroupAlgebra P) (SemiInfKGroup P) :=
  let P₀ := (TauCeti.classifiedDynkinType b).rationalRootSystem
    (TauCeti.valid_classifiedDynkinType b)
  let b₀ := (TauCeti.classifiedDynkinType b).rationalBase (TauCeti.valid_classifiedDynkinType b)
  let _ := nonempty_index_of_isIrreducible P₀
  let c := rationalComparison P b
  transportedWeightModule P₀ P c.eW
    (compWeightEquiv P₀ b₀ P b c.hfM_root c.hfN_coroot c.hpair c.hfM_smul c.hfN_smul c.hsupp)
    (compCorootEquiv P₀ b₀ P b c.hfM_root c.hfN_coroot c.hpair c.hfM_smul c.hfN_smul c.hsupp)
    (orderedSimplyLacedWeightModule P₀ b₀ (isSimplyLaced_rationalBase P b hsl))
    (orderedSimplyLacedWeightModule_isScalarTower P₀ b₀ (isSimplyLaced_rationalBase P b hsl))

/-- `LaurentPolynomial ℤ`-scalar compatibility of `simplyLacedWeightModule`. -/
theorem simplyLacedWeightModule_isScalarTower
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced) :
    let _ := simplyLacedWeightModule P b hsl
    IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) :=
  let P₀ := (TauCeti.classifiedDynkinType b).rationalRootSystem
    (TauCeti.valid_classifiedDynkinType b)
  let b₀ := (TauCeti.classifiedDynkinType b).rationalBase (TauCeti.valid_classifiedDynkinType b)
  let _ := nonempty_index_of_isIrreducible P₀
  let c := rationalComparison P b
  transportedWeightModule_isScalarTower P₀ P c.eW
    (compWeightEquiv P₀ b₀ P b c.hfM_root c.hfN_coroot c.hpair c.hfM_smul c.hfN_smul c.hsupp)
    (compCorootEquiv P₀ b₀ P b c.hfM_root c.hfN_coroot c.hpair c.hfM_smul c.hfN_smul c.hsupp)
    (orderedSimplyLacedWeightModule P₀ b₀ (isSimplyLaced_rationalBase P b hsl))
    (orderedSimplyLacedWeightModule_isScalarTower P₀ b₀ (isSimplyLaced_rationalBase P b hsl))

/-- `twistShift`-equivariance of `simplyLacedWeightModule`. -/
theorem simplyLacedWeightModule_twistShift
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam ν : P.weightLattice) (ξ : P.corootSpan ℤ) (x : SemiInfKGroup P) :
    let _ := simplyLacedWeightModule P b hsl
    weightChar P lam • twistShift P b ξ ν x = twistShift P b ξ ν (weightChar P lam • x) :=
  let P₀ := (TauCeti.classifiedDynkinType b).rationalRootSystem
    (TauCeti.valid_classifiedDynkinType b)
  let b₀ := (TauCeti.classifiedDynkinType b).rationalBase (TauCeti.valid_classifiedDynkinType b)
  let _ := nonempty_index_of_isIrreducible P₀
  let c := rationalComparison P b
  transportedWeightModule_twistShift P₀ b₀ P b c.eι c.eW c.fM c.fN c.hfM_root c.hfN_coroot
    c.hpair c.hfM_smul c.hfN_smul c.hsupp c.heW_perm c.hfM_weyl
    (orderedSimplyLacedWeightModule P₀ b₀ (isSimplyLaced_rationalBase P b hsl))
    (orderedSimplyLacedWeightModule_isScalarTower P₀ b₀ (isSimplyLaced_rationalBase P b hsl))
    (orderedSimplyLacedWeightModule_twistShift P₀ b₀ (isSimplyLaced_rationalBase P b hsl))
    lam ν ξ x

/-- The KNOS minuscule inverse $K$-Chevalley formula holds for `simplyLacedWeightModule`. -/
theorem simplyLacedWeightModule_knos
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    {lam : M} (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup}
    (hx_smul : x • b.fundamentalWeightBasis k = lam)
    (hx_min : b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹)
    (hyx : y * x = b.intertwiningWeyl {i : b.support | i ≠ k})
    {ωx ωy : List b.support}
    (hωx_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
    (hωx_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωx = x)
    (hωy_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
    (hωy_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωy = y)
    (w : P.weylGroup) :
    let _ := simplyLacedWeightModule P b hsl
    weightChar P ⟨lam, hmin.mem_weightLattice⟩ • schubertClass P w =
      knosWalkSum P b lam hmin.mem_weightLattice ωx ωy w :=
  let P₀ := (TauCeti.classifiedDynkinType b).rationalRootSystem
    (TauCeti.valid_classifiedDynkinType b)
  let b₀ := (TauCeti.classifiedDynkinType b).rationalBase (TauCeti.valid_classifiedDynkinType b)
  let _ := nonempty_index_of_isIrreducible P₀
  let hsl₀ := isSimplyLaced_rationalBase P b hsl
  let c := rationalComparison P b
  transportedWeightModule_knos P₀ b₀ P b (TauCeti.pairingIn_comm_of_isSimplyLaced P₀ b₀ hsl₀)
    c.eι c.eW c.fM c.fN c.hfM_root c.hfN_coroot c.hpair c.hfM_smul c.hfN_smul c.hsupp
    c.heW_ofIdx c.heW_perm c.hfM_weyl
    (orderedSimplyLacedWeightModule P₀ b₀ hsl₀)
    (orderedSimplyLacedWeightModule_isScalarTower P₀ b₀ hsl₀)
    (fun {_} hmin' {_ _ _} hs hm hy {_ _} hxr hxp hyr hyp u ↦
      orderedSimplyLacedWeightModule_knos P₀ b₀ hsl₀ hmin' hs hm hy hxr hxp hyr hyp u)
    hmin hx_smul hx_min hyx hωx_red hωx_prod hωy_red hωy_prod w

/-- Existence of the alcove-path `WeightGroupAlgebra P`-module structure on `SemiInfKGroup P` for
any simply-laced finite irreducible reduced crystallographic root system `(P, b)` over an arbitrary
characteristic-zero field `R`, obtained by base-change transport from the rational model. -/
theorem exists_weightModule_of_isSimplyLaced
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced) :
    ∃ (m : Module (WeightGroupAlgebra P) (SemiInfKGroup P)),
      let _ := m
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) ∧
      (∀ (lam ν : P.weightLattice) (ξ : P.corootSpan ℤ) (x : SemiInfKGroup P),
        weightChar P lam • twistShift P b ξ ν x =
          twistShift P b ξ ν (weightChar P lam • x)) ∧
      (∀ {lam : M} (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup},
        x • b.fundamentalWeightBasis k = lam →
        b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹ →
        y * x = b.intertwiningWeyl {i : b.support | i ≠ k} →
        ∀ {ωx ωy : List b.support},
          (TauCeti.weylCoxeterSystem P b).IsReduced ωx →
          (TauCeti.weylCoxeterSystem P b).wordProd ωx = x →
          (TauCeti.weylCoxeterSystem P b).IsReduced ωy →
          (TauCeti.weylCoxeterSystem P b).wordProd ωy = y →
          ∀ w : P.weylGroup,
            weightChar P ⟨lam, hmin.mem_weightLattice⟩ • schubertClass P w =
              knosWalkSum P b lam hmin.mem_weightLattice ωx ωy w) :=
  ⟨simplyLacedWeightModule P b hsl, simplyLacedWeightModule_isScalarTower P b hsl,
    simplyLacedWeightModule_twistShift P b hsl,
    fun {_} hmin {_ _ _} hx_smul hx_min hyx {_ _} hωx_red hωx_prod hωy_red hωy_prod w ↦
      simplyLacedWeightModule_knos P b hsl hmin hx_smul hx_min hyx hωx_red hωx_prod
        hωy_red hωy_prod w⟩

/-- **Non-triviality of `simplyLacedWeightModule` on every simply-laced type (including `E₈`)**:
every nonzero weight `lam ∈ P.weightLattice` acts nontrivially on `schubertClass P 1` in the
transported alcove-path module. In particular, even on type `E₈` over any characteristic-zero
field, `simplyLacedWeightModule` is strictly nontrivial and never collapses to the augmentation
action. -/
theorem simplyLacedWeightModule_nontrivial_of_ne_zero
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam : P.weightLattice) (hlam : lam ≠ 0) :
    let _ := simplyLacedWeightModule P b hsl
    weightChar P lam • schubertClass P 1 ≠ schubertClass P 1 := by
  dsimp only
  intro heq
  let P₀ := (TauCeti.classifiedDynkinType b).rationalRootSystem
    (TauCeti.valid_classifiedDynkinType b)
  let b₀ := (TauCeti.classifiedDynkinType b).rationalBase (TauCeti.valid_classifiedDynkinType b)
  have _ := nonempty_index_of_isIrreducible P₀
  have hsl₀ := isSimplyLaced_rationalBase P b hsl
  let c := rationalComparison P b
  let eP := compWeightEquiv P₀ b₀ P b c.hfM_root c.hfN_coroot c.hpair c.hfM_smul c.hfN_smul c.hsupp
  let eQ := compCorootEquiv P₀ b₀ P b c.hfM_root c.hfN_coroot c.hpair c.hfM_smul c.hfN_smul c.hsupp
  let eIdx := c.eW.toEquiv.prodCongr (eQ.toEquiv.prodCongr eP.toEquiv)
  let eK : SemiInfKGroup P₀ ≃ₗ[LaurentPolynomial ℤ] SemiInfKGroup P := Finsupp.domLCongr eIdx
  set lam₀ : P₀.weightLattice := eP.symm lam
  have hlam₀_ne : lam₀ ≠ 0 := fun h0 ↦ hlam <| by simpa [lam₀] using congrArg eP h0
  have hsc : eK.symm (schubertClass P 1) = schubertClass P₀ 1 := by
    apply eK.injective
    rw [LinearEquiv.apply_symm_apply, schubertClass_def, schubertClass_def,
      schubertLineBundle_def, schubertLineBundle_def]
    simp [eK, eIdx]
  have hact := transportedWeightModule_weightChar_smul P₀ P c.eW eP eQ
    (orderedSimplyLacedWeightModule P₀ b₀ hsl₀)
    (orderedSimplyLacedWeightModule_isScalarTower P₀ b₀ hsl₀) lam (schubertClass P 1)
  change @HSMul.hSMul _ _ _ (@instHSMul _ _ (simplyLacedWeightModule P b hsl).toSMul)
      (weightChar P lam) (schubertClass P 1) = schubertClass P 1 at heq
  rw [simplyLacedWeightModule, hact, hsc] at heq
  have heq₀ : @HSMul.hSMul _ _ _
      (@instHSMul _ _ (orderedSimplyLacedWeightModule P₀ b₀ hsl₀).toSMul)
      (weightChar P₀ lam₀) (schubertClass P₀ 1) = schubertClass P₀ 1 := by
    apply eK.injective
    rw [heq, ← hsc, LinearEquiv.apply_symm_apply]
  exact orderedSimplyLacedWeightModule_nontrivial_of_ne_zero P₀ b₀ hsl₀ lam₀ hlam₀_ne heq₀

end RationalTransport

end RootPairing.SemiInfiniteFlag
