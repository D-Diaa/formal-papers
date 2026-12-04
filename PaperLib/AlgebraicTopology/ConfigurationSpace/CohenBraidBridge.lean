module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Cup

import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# Singular Cohomology Cup-Product, Point-Augmentation, and Square-Zero Wedge Lemmas

This module provides general cohomological and algebraic comparison lemmas for singular cohomology
rings and trivial square-zero extensions:

1. `PaperLib.AlgebraicTopology.singularCohomologyOne_eq_zeroOne`: unit identification between
   `TopCat.singularCohomologyOne` and `TopCat.singularCohomologyZeroOne`.
2. `PaperLib.AlgebraicTopology.twistedCup_constant_eq_singularCup`: compatibility of the twisted
   cup product for the constant local system with the untwisted singular cup product.
3. `PaperLib.AlgebraicTopology.singularCohomologyRing_pointAug_of_pos` and
   `PaperLib.AlgebraicTopology.singularCohomologyRing_of_zero_eq_pointAug`: positive-degree
   vanishing and degree-$0$ evaluation of point-induced augmentations on singular cohomology rings.
4. `PaperLib.AlgebraicTopology.trivSqZeroWedgeAlgEquiv` and
   `PaperLib.AlgebraicTopology.singularCohomologyRingTrivSqZeroWedge`: abstract $R$-algebra
   isomorphism from an augmented fiber product $E \sqcap S$ (with
   $E \simeq_{\mathrm{alg}} \mathrm{TrivSqZeroExt}\,R\,R$ compatibly with the augmentation) onto
   an ambient $R$-algebra $A$ split by an $R$-torsion-free square-zero element annihilating the
   augmentation ideal, together with its specialization to singular cohomology rings.

## Main declarations

- `PaperLib.AlgebraicTopology.singularCohomologyOne_eq_zeroOne`
- `PaperLib.AlgebraicTopology.twistedCup_constant_eq_singularCup`
- `PaperLib.AlgebraicTopology.singularCohomologyRing_pointAug_of_pos`
- `PaperLib.AlgebraicTopology.singularCohomologyRing_of_zero_eq_pointAug`
- `PaperLib.AlgebraicTopology.trivSqZeroWedgeAlgEquiv`
- `PaperLib.AlgebraicTopology.singularCohomologyRingTrivSqZeroWedge`
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti TauCeti.LocalCoefficientSystem

namespace PaperLib.AlgebraicTopology

/-- Unit compatibility between `TopCat.singularCohomologyOne` and
`TopCat.singularCohomologyZeroOne`. -/
theorem singularCohomologyOne_eq_zeroOne (X : TopCat.{0}) (R : Type) [CommRing R] :
    X.singularCohomologyOne R = X.singularCohomologyZeroOne := by
  have hL := X.singularCup_singularCohomologyZeroOne_left (k := R) (q := 0) rfl
    (X.singularCohomologyOne R)
  have hR := X.singularCup_singularCohomologyOne_right R (p := 0) rfl
    (X.singularCohomologyZeroOne (k := R))
  rw [eqToHom_refl, ModuleCat.id_apply] at hR
  exact hL.symm.trans hR

/-- The twisted cup product for the constant local system `(constantFunctor B).obj (𝟙_ _)`
corresponds under `twistedCohomologyConstantIso` to the untwisted singular cup product. -/
theorem twistedCup_constant_eq_singularCup (R : Type) [CommRing R] (B : TopCat.{0})
    (r s m : ℕ) (h : r + s = m)
    (α : B.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r)
    (β : B.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) s) :
    let U : ModuleCat.{0} R := 𝟙_ (ModuleCat.{0} R)
    let Lconst := (constantFunctor B).obj U
    let constTensorIso : Lconst ⊗ Lconst ≅ Lconst :=
      NatIso.ofComponents (fun _ ↦ λ_ U) (fun f ↦ leftUnitor_naturality (Lconst.map f))
    let cIso (k : ℕ) := twistedCohomologyConstantIso R U B U k
    (cIso m).hom (twistedCohomologyCoefficientMap R U constTensorIso.inv m
        (twistedCup Lconst Lconst (λ_ U).hom r s m h ((cIso r).inv α) ((cIso s).inv β))) =
      B.singularCup R (λ_ U).inv (λ_ U).hom r s m h α β := by
  intro U Lconst constTensorIso cIso
  let iC : Lconst.twistedChainComplex ≅ (TopCat.toSSet.obj B).chainComplex U :=
    twistedChainComplexConstantIso B U
  have hD : (iC.inv ≫ twistedChainComplexCoefficientMap constTensorIso.inv) ≫
      twistedAlexanderWhitneyDiagonal Lconst Lconst =
      B.alexanderWhitneyDiagonal (λ_ U).inv ≫ (iC.inv ⊗ₘ iC.inv) := by
    apply (cancel_mono (iC.hom ⊗ₘ iC.hom)).1
    have hinv : (iC.inv ⊗ₘ iC.inv) ≫ (iC.hom ⊗ₘ iC.hom) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, tensorHom_id, id_whiskerRight]
    rw [Category.assoc, Category.assoc, Category.assoc, hinv, Category.comp_id]
    refine HomologicalComplex.hom_ext _ _ fun n ↦ Limits.Sigma.hom_ext _ _ fun σ ↦ ?_
    simp only [HomologicalComplex.comp_f]
    have h1 : (TopCat.toSSet.obj B).ιChainComplex σ ≫ iC.inv.f n =
        Lconst.ιTwistedChainComplex n σ := ι_twistedChainComplexConstantIso_inv_f B U n σ
    have hstep1 : (TopCat.toSSet.obj B).ιChainComplex σ ≫ iC.inv.f n ≫
          (twistedChainComplexCoefficientMap constTensorIso.inv).f n ≫
            (Lconst.twistedAlexanderWhitneyDiagonal Lconst).f n ≫ (iC.hom ⊗ₘ iC.hom).f n =
        Lconst.ιTwistedChainComplex n σ ≫
          (twistedChainComplexCoefficientMap constTensorIso.inv).f n ≫
            (Lconst.twistedAlexanderWhitneyDiagonal Lconst).f n ≫ (iC.hom ⊗ₘ iC.hom).f n :=
      (reassoc_of% h1) _
    have hstep2 : Lconst.ιTwistedChainComplex n σ ≫
          (twistedChainComplexCoefficientMap constTensorIso.inv).f n ≫
            (Lconst.twistedAlexanderWhitneyDiagonal Lconst).f n ≫ (iC.hom ⊗ₘ iC.hom).f n =
        constTensorIso.inv.app (initialVertex σ) ≫
          ((Lconst ⊗ Lconst).ιTwistedChainComplex n σ ≫
            (Lconst.twistedAlexanderWhitneyDiagonal Lconst).f n ≫ (iC.hom ⊗ₘ iC.hom).f n) :=
      ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc constTensorIso.inv n σ _
    have hstep3 : (Lconst ⊗ Lconst).ιTwistedChainComplex n σ ≫
          (Lconst.twistedAlexanderWhitneyDiagonal Lconst).f n ≫ (iC.hom ⊗ₘ iC.hom).f n =
        (∑ p : Fin (n + 1),
          (Lconst.map (vertexTransport (SimplexCategory.subinterval 0 p.1 (by omega)).op σ) ≫
              Lconst.ιTwistedChainComplex p.1 ((TopCat.toSSet.obj B).map
                (SimplexCategory.subinterval 0 p.1 (by omega)).op σ) ⊗ₘ
            Lconst.map (vertexTransport (SimplexCategory.subinterval p.1 (n - p.1)
                (by omega)).op σ) ≫
              Lconst.ιTwistedChainComplex (n - p.1) ((TopCat.toSSet.obj B).map
                (SimplexCategory.subinterval p.1 (n - p.1) (by omega)).op σ)) ≫
            HomologicalComplex.ιTensorObj Lconst.twistedChainComplex Lconst.twistedChainComplex
              p.1 (n - p.1) n (by omega)) ≫ (iC.hom ⊗ₘ iC.hom).f n :=
      ιTwistedChainComplex_twistedAlexanderWhitneyDiagonal_f_assoc Lconst Lconst n σ _
    refine (hstep1.trans (hstep2.trans (congrArg (constTensorIso.inv.app _ ≫ ·) hstep3))).trans ?_
    refine Eq.trans ?_ (TopCat.ιChainComplex_alexanderWhitneyDiagonal_f B (λ_ U).inv σ).symm
    change (λ_ U).inv ≫ _ = (λ_ U).inv ≫ _
    refine congrArg ((λ_ U).inv ≫ ·) ?_
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have ht : HomologicalComplex.ιTensorObj Lconst.twistedChainComplex Lconst.twistedChainComplex
          p.1 (n - p.1) n (by omega) ≫ (iC.hom ⊗ₘ iC.hom).f n =
        (iC.hom.f p.1 ⊗ₘ iC.hom.f (n - p.1)) ≫
          HomologicalComplex.ιTensorObj ((TopCat.toSSet.obj B).chainComplex U)
            ((TopCat.toSSet.obj B).chainComplex U) p.1 (n - p.1) n (by omega) := by
      rw [HomologicalComplex.tensorHom_eq_mapBifunctorMap, HomologicalComplex.ι_tensorHom]
    have hL : (Lconst.map (vertexTransport (SimplexCategory.subinterval 0 p.1 (by omega)).op σ) ≫
            Lconst.ιTwistedChainComplex p.1 ((TopCat.toSSet.obj B).map
              (SimplexCategory.subinterval 0 p.1 (by omega)).op σ)) ≫ iC.hom.f p.1 =
        (TopCat.toSSet.obj B).ιChainComplex ((TopCat.toSSet.obj B).map
          (SimplexCategory.subinterval 0 p.1 (by omega)).op σ) := by
      exact (congrArg (· ≫ iC.hom.f p.1) (Category.id_comp _)).trans
        (ιTwistedChainComplex_twistedChainComplexConstantIso_hom_f B U p.1 _)
    have hR : (Lconst.map (vertexTransport (SimplexCategory.subinterval p.1 (n - p.1)
            (by omega)).op σ) ≫
            Lconst.ιTwistedChainComplex (n - p.1) ((TopCat.toSSet.obj B).map
              (SimplexCategory.subinterval p.1 (n - p.1) (by omega)).op σ)) ≫ iC.hom.f (n - p.1) =
        (TopCat.toSSet.obj B).ιChainComplex ((TopCat.toSSet.obj B).map
          (SimplexCategory.subinterval p.1 (n - p.1) (by omega)).op σ) := by
      exact (congrArg (· ≫ iC.hom.f (n - p.1)) (Category.id_comp _)).trans
        (ιTwistedChainComplex_twistedChainComplexConstantIso_hom_f B U (n - p.1) _)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ht).trans
      ((tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans
        (congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) hL hR))))
  have hcup := TauCeti.ChainComplex.cup_naturality (twistedAlexanderWhitneyDiagonal Lconst Lconst)
    (λ_ U).hom (B.alexanderWhitneyDiagonal (λ_ U).inv)
    (iC.inv ≫ twistedChainComplexCoefficientMap constTensorIso.inv)
    iC.inv iC.inv hD r s m h ((cIso r).inv α) ((cIso s).inv β)
  have htwEq : twistedCup Lconst Lconst (λ_ U).hom r s m h ((cIso r).inv α) ((cIso s).inv β) =
      TauCeti.ChainComplex.cup R (twistedAlexanderWhitneyDiagonal Lconst Lconst) (λ_ U).hom
        r s m h ((cIso r).inv α) ((cIso s).inv β) := by
    obtain ⟨z₁, hz₁⟩ := (ModuleCat.epi_iff_surjective
      ((Lconst.twistedCochainComplex R U).homologyπ r)).1 inferInstance ((cIso r).inv α)
    obtain ⟨z₂, hz₂⟩ := (ModuleCat.epi_iff_surjective
      ((Lconst.twistedCochainComplex R U).homologyπ s)).1 inferInstance ((cIso s).inv β)
    rw [← hz₁, ← hz₂, twistedCup_homologyπ, TauCeti.ChainComplex.cup_homologyπ]
  have hsingEq (x : B.singularCohomology U R U r) (y : B.singularCohomology U R U s) :
      TauCeti.ChainComplex.cup R (B.alexanderWhitneyDiagonal (λ_ U).inv) (λ_ U).hom r s m h x y =
        B.singularCup R (λ_ U).inv (λ_ U).hom r s m h x y := by
    obtain ⟨z₁, hz₁⟩ := (ModuleCat.epi_iff_surjective
      ((B.singularCochainComplex U R U).homologyπ r)).1 inferInstance x
    obtain ⟨z₂, hz₂⟩ := (ModuleCat.epi_iff_surjective
      ((B.singularCochainComplex U R U).homologyπ s)).1 inferInstance y
    rw [← hz₁, ← hz₂, TopCat.singularCup_homologyπ, TauCeti.ChainComplex.cup_homologyπ]
  have hc (k : ℕ) (x : B.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k) :
      HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor R U).map iC.inv.op) k ((cIso k).inv x) = x := by
    have hEq : HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor R U).map iC.inv.op) k = (cIso k).hom := by
      rw [twistedCohomologyConstantIso_hom, twistedCochainComplexConstantIso_hom]; rfl
    exact (congrArg (fun φ ↦ φ.hom ((cIso k).inv x)) hEq).trans (Iso.inv_hom_id_apply (cIso k) x)
  have hm (z : (Lconst ⊗ Lconst).twistedCohomology R U m) :
      HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor R U).map
        (iC.inv ≫ twistedChainComplexCoefficientMap constTensorIso.inv).op) m z =
      (cIso m).hom (twistedCohomologyCoefficientMap R U constTensorIso.inv m z) := by
    have hEq : HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor R U).map
          (iC.inv ≫ twistedChainComplexCoefficientMap constTensorIso.inv).op) m =
        twistedCohomologyCoefficientMap R U constTensorIso.inv m ≫ (cIso m).hom := by
      rw [op_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp,
        twistedCohomologyConstantIso_hom, twistedCochainComplexConstantIso_hom]; rfl
    exact congrArg (fun φ ↦ φ.hom z) hEq
  rw [htwEq]
  refine (hm _).symm.trans (hcup.symm.trans ((hsingEq _ _).trans ?_))
  have hr : HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor R (𝟙_ (ModuleCat R))).map iC.inv.op) r
        ((cIso r).inv α) = α := hc r α
  have hs : HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor R U).map iC.inv.op) s ((cIso s).inv β) = β :=
    hc s β
  exact congrArg₂ (fun x y ↦ B.singularCup R (λ_ U).inv (λ_ U).hom r s m h x y) hr hs

/-- Positive-degree homogeneous singular cohomology classes vanish under point augmentation. -/
theorem singularCohomologyRing_pointAug_of_pos (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] (x₀ : X) {r : ℕ} (hr : 1 ≤ r)
    (a : (TopCat.of X).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r) :
    ((TopCat.singularCohomologyRingPointAlgEquiv R (TopCat.of PUnit.{1})).toAlgHom.comp
        (TopCat.singularCohomologyRingMap R (TopCat.ofHom (ContinuousMap.const PUnit.{1} x₀))))
      (DirectSum.of _ r a) = 0 := by
  rw [AlgHom.comp_apply, TopCat.singularCohomologyRingMap_of]
  have hzero := isZero_singularCohomology_point (ModuleCat.of R R) R (ModuleCat.of R R)
    (TopCat.of PUnit.{1}) (by omega : r ≠ 0)
  rw [(ModuleCat.subsingleton_of_isZero hzero).elim
    (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.const PUnit.{1} x₀)) r a) 0,
    map_zero, map_zero]

/-- On a path-connected space, every degree-$0$ singular cohomology class equals the scalar image
of its point augmentation. -/
theorem singularCohomologyRing_of_zero_eq_pointAug (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X)
    (u : (TopCat.of X).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) 0) :
    DirectSum.of (fun n ↦
        ((TopCat.of X).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n : Type)) 0 u =
      algebraMap R _
        (((TopCat.singularCohomologyRingPointAlgEquiv R (TopCat.of PUnit.{1})).toAlgHom.comp
          (TopCat.singularCohomologyRingMap R (TopCat.ofHom (ContinuousMap.const PUnit.{1} x₀))))
          (DirectSum.of _ 0 u)) := by
  let Xtop := TopCat.of X
  have hu : u = singularCohomologyZeroEval (X := Xtop) x₀ u • Xtop.singularCohomologyOne R := by
    rw [singularCohomologyOne_eq_zeroOne]
    exact eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne (X := Xtop) x₀ u
  have hof : DirectSum.of (fun n ↦
      (Xtop.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n : Type)) 0 u =
      algebraMap R _ (singularCohomologyZeroEval (X := Xtop) x₀ u) := by
    conv_lhs => rw [hu]
    rw [DirectSum.of_smul, ← TopCat.singularCohomologyRing_one, Algebra.algebraMap_eq_smul_one]
  rw [hof, AlgHom.commutes]; rfl

/-- Abstract $R$-algebra isomorphism identifying the augmented fiber product
$E \sqcap S$ with an ambient $R$-algebra $A$, given an augmentation-compatible isomorphism
`e : E ≃ₐ[R] TrivSqZeroExt R R` (`∀ u, (e u).fst = εE u`) and a square-zero element `a ∈ A`
satisfying `y * a = a * y = εA y • a`, `∀ y ∈ S, ∀ c : R, y = c • a → c = 0` (equivalently
`S ∩ R • a = {0}` and `∀ c : R, c • a = 0 → c = 0`), and `A = S + R • a`. -/
def trivSqZeroWedgeAlgEquiv {R E A : Type*} [CommRing R] [Ring E] [Algebra R E] [Ring A]
    [Algebra R A] {εE : E →ₐ[R] R} {εA : A →ₐ[R] R} {S : Subalgebra R A}
    (e : E ≃ₐ[R] TrivSqZeroExt R R)
    (hfst : ∀ u : E, (e u).fst = εE u)
    (a : A) (haSq : a * a = 0)
    (hmul : ∀ y : A, y * a = εA y • a ∧ a * y = εA y • a)
    (hdisj : ∀ (y : A), y ∈ S → ∀ c : R, y = c • a → c = 0)
    (hspan : ∀ z : A, ∃ c : R, z - c • a ∈ S) :
    AlgHom.equalizer (εE.comp (AlgHom.fst R E S))
        ((εA.comp S.val).comp (AlgHom.snd R E S)) ≃ₐ[R] A := by
  let Φhom : AlgHom.equalizer (εE.comp (AlgHom.fst R E S))
      ((εA.comp S.val).comp (AlgHom.snd R E S)) →ₐ[R] A :=
    { toFun := fun x ↦ x.1.2.1 + (e x.1.1).snd • a
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hx : εE x.1.1 = εA x.1.2.1 := (AlgHom.mem_equalizer _ _ _).1 x.2
        have hy : εE y.1.1 = εA y.1.2.1 := (AlgHom.mem_equalizer _ _ _).1 y.2
        change x.1.2.1 * y.1.2.1 + (e (x.1.1 * y.1.1)).snd • a =
          (x.1.2.1 + (e x.1.1).snd • a) * (y.1.2.1 + (e y.1.1).snd • a)
        rw [map_mul, TrivSqZeroExt.snd_mul, mul_add, add_mul, add_mul, smul_mul_assoc,
          mul_smul_comm, smul_mul_smul_comm, haSq, smul_zero, add_zero, (hmul _).1, (hmul _).2,
          smul_smul, smul_smul, add_assoc, ← add_smul]
        congr 2
        simp only [op_smul_eq_smul, smul_eq_mul, hfst, hx, hy]
        ring
      map_zero' := by simp
      map_add' := fun x y ↦ by
        change x.1.2.1 + y.1.2.1 + (e (x.1.1 + y.1.1)).snd • a =
          (x.1.2.1 + (e x.1.1).snd • a) + (y.1.2.1 + (e y.1.1).snd • a)
        rw [map_add, TrivSqZeroExt.snd_add, add_smul]
        abel
      commutes' := fun r ↦ by
        change algebraMap R A r + (e (algebraMap R E r)).snd • a = algebraMap R A r
        rw [AlgEquiv.commutes]
        change algebraMap R A r + (0 : R) • a = algebraMap R A r
        simp }
  refine AlgEquiv.ofBijective Φhom ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have hsub : x.1.2.1 - y.1.2.1 = ((e y.1.1).snd - (e x.1.1).snd) • a := by
      have h1 : x.1.2.1 + (e x.1.1).snd • a = y.1.2.1 + (e y.1.1).snd • a := hxy
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, h1]
      abel
    have hdiff0 : (e y.1.1).snd - (e x.1.1).snd = 0 :=
      hdisj _ (S.sub_mem x.1.2.2 y.1.2.2) _ hsub
    have hxy2 : x.1.2.1 = y.1.2.1 := sub_eq_zero.1 (by rw [hdiff0, zero_smul] at hsub; exact hsub)
    have hfstEq : (e x.1.1).fst = (e y.1.1).fst := by
      have hx : εE x.1.1 = εA x.1.2.1 := (AlgHom.mem_equalizer _ _ _).1 x.2
      have hy : εE y.1.1 = εA y.1.2.1 := (AlgHom.mem_equalizer _ _ _).1 y.2
      rw [hfst, hfst, hx, hy, hxy2]
    have hu : x.1.1 = y.1.1 :=
      e.injective (TrivSqZeroExt.ext hfstEq (sub_eq_zero.1 hdiff0).symm)
    exact Subtype.ext (Prod.ext hu (Subtype.ext hxy2))
  · obtain ⟨c, hc⟩ := hspan z
    let y : S := ⟨z - c • a, hc⟩
    let u : E := e.symm (TrivSqZeroExt.inl (εA y.1) + TrivSqZeroExt.inr c)
    have hmem : (u, y) ∈ AlgHom.equalizer (εE.comp (AlgHom.fst R E S))
        ((εA.comp S.val).comp (AlgHom.snd R E S)) := by
      rw [AlgHom.mem_equalizer]
      change εE u = εA y.1
      rw [← hfst u, AlgEquiv.apply_symm_apply]
      simp
    refine ⟨⟨(u, y), hmem⟩, ?_⟩
    change (z - c • a) + (e u).snd • a = z
    rw [AlgEquiv.apply_symm_apply]
    simp

/-- Evaluation of `trivSqZeroWedgeAlgEquiv`. -/
@[simp]
theorem trivSqZeroWedgeAlgEquiv_apply {R E A : Type*} [CommRing R] [Ring E] [Algebra R E] [Ring A]
    [Algebra R A] {εE : E →ₐ[R] R} {εA : A →ₐ[R] R} {S : Subalgebra R A}
    (e : E ≃ₐ[R] TrivSqZeroExt R R)
    (hfst : ∀ u : E, (e u).fst = εE u)
    (a : A) (haSq : a * a = 0)
    (hmul : ∀ y : A, y * a = εA y • a ∧ a * y = εA y • a)
    (hdisj : ∀ (y : A), y ∈ S → ∀ c : R, y = c • a → c = 0)
    (hspan : ∀ z : A, ∃ c : R, z - c • a ∈ S)
    (x : AlgHom.equalizer (εE.comp (AlgHom.fst R E S))
        ((εA.comp S.val).comp (AlgHom.snd R E S))) :
    trivSqZeroWedgeAlgEquiv e hfst a haSq hmul hdisj hspan x = x.1.2.1 + (e x.1.1).snd • a :=
  (rfl)

/-- Graded-ring specialization of `trivSqZeroWedgeAlgEquiv`: for a path-connected space `X` with
basepoint `x₀`, an augmentation-compatible isomorphism `e : E ≃ₐ[R] TrivSqZeroExt R R`
(`∀ u, (e u).fst = εE u`), and a map `b : X ⟶ Y` whose induced cohomology map `b^*` is surjective
in all degrees `k ≠ m` (for `1 ≤ m`) and complementary to `span {a}` in degree `m`, where
`a ∈ H^m(X; R)` is $R$-torsion-free (`∀ c : R, c • a = 0 → c = 0`) and cup-annihilated on the left
by all positive-degree classes, the augmented fiber product `E ⊓ im(b^*)` is isomorphic to
`H^*(X; R)`. -/
def singularCohomologyRingTrivSqZeroWedge {R E : Type} [CommRing R] [Ring E]
    [Algebra R E] {X Y : TopCat.{0}} [PathConnectedSpace X] (b : X ⟶ Y) (x₀ : X)
    {εE : E →ₐ[R] R} (e : E ≃ₐ[R] TrivSqZeroExt R R)
    (hfst : ∀ u : E, (e u).fst = εE u)
    (εA : X.SingularCohomologyRing R →ₐ[R] R)
    (hεA : εA =
      (TopCat.singularCohomologyRingPointAlgEquiv R (TopCat.of PUnit.{1})).toAlgHom.comp
        (TopCat.singularCohomologyRingMap R
          (TopCat.ofHom (ContinuousMap.const PUnit.{1} x₀))))
    (m : ℕ) (hm : 1 ≤ m)
    (a : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m)
    (hsmul : ∀ c : R, c • a = 0 → c = 0)
    (hsurjNe : ∀ k : ℕ, k ≠ m →
      Function.Surjective
        (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
          (M := ModuleCat.of R R) b k).hom)
    (hcompl : IsCompl (Submodule.span R {a})
      (LinearMap.range
        (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
          (M := ModuleCat.of R R) b m).hom))
    (hcup : ∀ (r : ℕ), 1 ≤ r →
      ∀ α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r,
        X.singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv (λ_ (𝟙_ (ModuleCat.{0} R))).hom
          r m (r + m) rfl α a = 0) :
    let iotaRing := TopCat.singularCohomologyRingMap R b
    AlgHom.equalizer (εE.comp (AlgHom.fst R E iotaRing.range))
        ((εA.comp iotaRing.range.val).comp (AlgHom.snd R E iotaRing.range)) ≃ₐ[R]
      X.SingularCohomologyRing R := by
  intro iotaRing
  let fSing (k : ℕ) := TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
    (M := ModuleCat.of R R) b k
  let aRing : X.SingularCohomologyRing R := DirectSum.of _ m a
  have hiota_apply (w : Y.SingularCohomologyRing R) (k : ℕ) :
      (iotaRing w) k = (fSing k) (w k) := by
    induction w using DirectSum.induction_on with
    | zero => simp
    | of n c =>
      rw [TopCat.singularCohomologyRingMap_of]
      by_cases hn : n = k
      · subst hn; simp [fSing]
      · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn)]
    | add u v hu hv => simp [map_add, DirectSum.add_apply, hu, hv]
  have hcup_left (r : ℕ) (hr : 1 ≤ r) (α) : DirectSum.of _ r α * aRing = 0 := by
    rw [TopCat.singularCohomologyRing_of_mul_of, hcup r hr α, map_zero]
  have hmul_lr (y : X.SingularCohomologyRing R) :
      y * aRing = εA y • aRing ∧ aRing * y = εA y • aRing := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of r c =>
      cases r with
      | zero =>
        rw [hεA, singularCohomologyRing_of_zero_eq_pointAug R x₀ c, Algebra.algebraMap_eq_smul_one,
          map_smul, map_one, smul_eq_mul, mul_one, smul_mul_assoc, one_mul, mul_smul_comm,
          mul_one]
        exact ⟨rfl, rfl⟩
      | succ r =>
        have hl := hcup_left (r + 1) (Nat.succ_pos r) c
        rw [hεA, singularCohomologyRing_pointAug_of_pos R x₀ (Nat.succ_pos r) c, zero_smul]
        exact ⟨hl, by rw [TopCat.singularCohomologyRing_of_mul_of_gradedComm, hl, smul_zero]⟩
    | add u v hu hv =>
      rw [add_mul, mul_add, map_add, add_smul, hu.1, hv.1, hu.2, hv.2]; exact ⟨rfl, rfl⟩
  have haSq : aRing * aRing = 0 := hcup_left m hm a
  have hdisj (y : X.SingularCohomologyRing R) (hy : y ∈ iotaRing.range) (c : R)
      (hyc : y = c • aRing) : c = 0 := by
    obtain ⟨w, hw⟩ := hy
    have hw' : iotaRing w = y := hw
    have hmemR : y m ∈ LinearMap.range (fSing m).hom := ⟨w m, by rw [← hiota_apply, hw']⟩
    have hval : y m = c • a := by
      simpa [aRing, DirectSum.smul_apply, DirectSum.of_eq_same] using
        congrArg (fun f : X.SingularCohomologyRing R ↦ f m) hyc
    have hzero := Submodule.disjoint_def.1 hcompl.disjoint _
      (hval ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)) hmemR
    exact hsmul c (hval.symm.trans hzero)
  have hspan (z : X.SingularCohomologyRing R) : ∃ c : R, z - c • aRing ∈ iotaRing.range := by
    have hmemTop : z m ∈ Submodule.span R {a} ⊔ LinearMap.range (fSing m).hom := by
      rw [hcompl.sup_eq_top]; trivial
    obtain ⟨uS, huS, uR, huR, hsum_d⟩ := Submodule.mem_sup.1 hmemTop
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 huS
    refine ⟨c, ?_⟩
    have hkill (v : X.SingularCohomologyRing R) :
        v - DirectSum.of _ m (v m) ∈ iotaRing.range := by
      induction v using DirectSum.induction_on with
      | zero => simp
      | of k v =>
        by_cases hk : k = m
        · subst hk; simp
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk), map_zero, sub_zero]
          obtain ⟨t, ht⟩ := hsurjNe k hk v
          refine ⟨DirectSum.of _ k t, ?_⟩
          change iotaRing (DirectSum.of _ k t) = _
          rw [TopCat.singularCohomologyRingMap_of, ht]
      | add u₁ u₂ h₁ h₂ =>
        have heq : (u₁ + u₂) - DirectSum.of _ m ((u₁ + u₂) m) =
            (u₁ - DirectSum.of _ m (u₁ m)) + (u₂ - DirectSum.of _ m (u₂ m)) := by
          rw [DirectSum.add_apply, map_add]; abel
        rw [heq]; exact Subalgebra.add_mem _ h₁ h₂
    have hzd : (z - c • aRing) m = uR := by
      simp only [DirectSum.sub_apply, DirectSum.smul_apply, aRing, DirectSum.of_eq_same]
      rw [← hsum_d, add_sub_cancel_left]
    obtain ⟨t, ht⟩ := huR
    rw [← add_sub_cancel (DirectSum.of _ m ((z - c • aRing) m)) (z - c • aRing)]
    refine Subalgebra.add_mem _ ⟨DirectSum.of _ m t, ?_⟩ (hkill _)
    change iotaRing (DirectSum.of _ m t) = _
    rw [TopCat.singularCohomologyRingMap_of, hzd, ht]
  exact trivSqZeroWedgeAlgEquiv (εE := εE) (εA := εA) (S := iotaRing.range)
    e hfst aRing haSq hmul_lr hdisj hspan

/-- Evaluation of `singularCohomologyRingTrivSqZeroWedge`. -/
@[simp]
theorem singularCohomologyRingTrivSqZeroWedge_apply {R E : Type} [CommRing R]
    [Ring E] [Algebra R E] {X Y : TopCat.{0}} [PathConnectedSpace X] (b : X ⟶ Y) (x₀ : X)
    {εE : E →ₐ[R] R} (e : E ≃ₐ[R] TrivSqZeroExt R R)
    (hfst : ∀ u : E, (e u).fst = εE u)
    (εA : X.SingularCohomologyRing R →ₐ[R] R)
    (hεA : εA =
      (TopCat.singularCohomologyRingPointAlgEquiv R (TopCat.of PUnit.{1})).toAlgHom.comp
        (TopCat.singularCohomologyRingMap R
          (TopCat.ofHom (ContinuousMap.const PUnit.{1} x₀))))
    (m : ℕ) (hm : 1 ≤ m)
    (a : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m)
    (hsmul : ∀ c : R, c • a = 0 → c = 0)
    (hsurjNe : ∀ k : ℕ, k ≠ m →
      Function.Surjective
        (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
          (M := ModuleCat.of R R) b k).hom)
    (hcompl : IsCompl (Submodule.span R {a})
      (LinearMap.range
        (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
          (M := ModuleCat.of R R) b m).hom))
    (hcup : ∀ (r : ℕ), 1 ≤ r →
      ∀ α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r,
        X.singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv (λ_ (𝟙_ (ModuleCat.{0} R))).hom
          r m (r + m) rfl α a = 0)
    (x : AlgHom.equalizer (εE.comp (AlgHom.fst R E (TopCat.singularCohomologyRingMap R b).range))
      ((εA.comp (TopCat.singularCohomologyRingMap R b).range.val).comp
        (AlgHom.snd R E (TopCat.singularCohomologyRingMap R b).range))) :
    singularCohomologyRingTrivSqZeroWedge b x₀ e hfst εA hεA m hm a hsmul hsurjNe hcompl hcup x =
      x.1.2.1 + (e x.1.1).snd • DirectSum.of _ m a :=
  (rfl)

end PaperLib.AlgebraicTopology

end
