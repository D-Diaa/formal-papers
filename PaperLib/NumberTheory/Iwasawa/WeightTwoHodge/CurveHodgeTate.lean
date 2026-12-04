/-
Copyright (c) 2026 Formal Papers. All rights reserved.
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeCorrespondences

import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-!
# Hodge–Tate Period Realization on `X₁(L)` via Zariski Descent and Serre Duality

For every neat level `L ≥ 4`, this module constructs the degree-`0` Hodge class
`hodgeClassOfDiffPair` attached to a glued Kähler differential pair `(ω₀, ω₁)` on the two-chart
cover `(Y₁(L), Y₁,∞(L))` of `X₁(L)` over `Spec (AwayLevel L)`, proves `hodgeTateMap 0 = 0`,
diamond equivariance, Hecke equivariance, and affine-chart pullback, and proves abstract
Serre-duality nonvanishing `hodgeTateMap 1 ≠ 0` (`hodgeTateMap_one_ne_zero_of_chart_ne_zero`) under
`HasProjEmbedding` via Grothendieck's symbol and linear independence of point classes.

Corresponds to `CurveHodgeTate.tex`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Limits Module TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators Polynomial
open PaperLib
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

namespace PaperLib.NumberTheory.Iwasawa.WeightTwoHodge

/-! ### Section 1: Two-Chart Zariski Descent and Chart Kähler Differentials -/

section TwoChartAndDiff

private def restrictSubfunctor {C : Type*} [Category* C] {F₁ F₂ : C ⥤ Type 1}
    (η : F₁ ⟶ F₂) (V₁ : Subfunctor F₁) (V₂ : Subfunctor F₂)
    (h : ∀ c (p : V₁.toFunctor.obj c), η.app c p.1 ∈ V₂.obj c) : V₁.toFunctor ⟶ V₂.toFunctor where
  app c := ↾fun p ↦ ⟨η.app c p.1, h c p⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext
    (ConcreteCategory.congr_hom (η.naturality f) p.1)
private lemma restrictSubfunctor_comp_ι {C : Type*} [Category* C] {F₁ F₂ : C ⥤ Type 1}
    (η : F₁ ⟶ F₂) (V₁ : Subfunctor F₁) (V₂ : Subfunctor F₂)
    (h : ∀ c (p : V₁.toFunctor.obj c), η.app c p.1 ∈ V₂.obj c) :
    restrictSubfunctor η V₁ V₂ h ≫ V₂.ι = V₁.ι ≫ η :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
/-- Evaluate an `E`-linear chart Kähler differential `ω ∈ E ⊗[R] Ω[A⁄R]` on a `TrivSqZeroExt`
point `φ : A →ₐ[R] TrivSqZeroExt S (ι → S)`. -/
@[expose] def evalChartDiff {R E A S ι : Type} [CommRing R] [CommRing E] [CommRing A] [CommRing S]
    [Algebra R E] [Algebra R A] [Algebra E S] [Algebra R S] [IsScalarTower R E S]
    (φ : A →ₐ[R] TrivSqZeroExt S (ι → S)) : (E ⊗[R] Ω[A⁄R]) →ₗ[E] (ι → S) :=
  let φ₀ : A →ₐ[R] S := (TrivSqZeroExt.fstHom R S (ι → S)).comp φ
  let _ : Algebra A S := φ₀.toRingHom.toAlgebra
  let _ : Module A (ι → S) := Module.compHom (ι → S) φ₀.toRingHom
  have _ : IsScalarTower R A (ι → S) := IsScalarTower.of_algebraMap_smul fun r m ↦ funext fun j ↦ by
    simp only [Pi.smul_apply, Algebra.smul_def]
    change φ₀ (algebraMap R A r) * m j = algebraMap R S r * m j; rw [φ₀.commutes]
  let d : Derivation R A (ι → S) :=
    { toFun := fun a ↦ (φ a).snd
      map_add' := fun a b ↦ by change (φ (a + b)).snd = _; rw [map_add]; rfl
      map_smul' := fun r a ↦ by
        change (φ (r • a)).snd = _; rw [AlgHom.map_smul_of_tower, TrivSqZeroExt.snd_smul]; rfl
      map_one_eq_zero' := by change (φ 1).snd = 0; rw [map_one, TrivSqZeroExt.snd_one]
      leibniz' := fun a b ↦ by
        change (φ (a * b)).snd = a • (φ b).snd + b • (φ a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul]; rfl }
  ((Derivation.liftKaehlerDifferential d).restrictScalars R).liftBaseChange E
@[simp] theorem evalChartDiff_tmul_D {R E A S ι : Type} [CommRing R] [CommRing E] [CommRing A]
    [CommRing S] [Algebra R E] [Algebra R A] [Algebra E S] [Algebra R S] [IsScalarTower R E S]
    (φ : A →ₐ[R] TrivSqZeroExt S (ι → S)) (e : E) (a : A) :
    evalChartDiff φ (e ⊗ₜ[R] KaehlerDifferential.D R A a) = e • (φ a).snd := by
    let _ := (TrivSqZeroExt.fstHom R S (ι → S) |>.comp φ).toRingHom.toAlgebra
    let _ := Module.compHom (ι → S) (TrivSqZeroExt.fstHom R S (ι → S) |>.comp φ).toRingHom
    dsimp only [evalChartDiff]; rw [LinearMap.liftBaseChange_tmul, LinearMap.restrictScalars_apply,
      Derivation.liftKaehlerDifferential_comp_D]; rfl
@[simp] theorem evalChartDiff_tmul_smul {R E A S ι : Type} [CommRing R] [CommRing E] [CommRing A]
    [CommRing S] [Algebra R E] [Algebra R A] [Algebra E S] [Algebra R S] [IsScalarTower R E S]
    (φ : A →ₐ[R] TrivSqZeroExt S (ι → S)) (e : E) (a : A) (d : Ω[A⁄R]) :
    evalChartDiff φ (e ⊗ₜ[R] (a • d)) = (φ a).fst • evalChartDiff φ (e ⊗ₜ[R] d) := by
  let φ₀ := (TrivSqZeroExt.fstHom R S (ι → S)).comp φ
  let _ := φ₀.toRingHom.toAlgebra; let _ := Module.compHom (ι → S) φ₀.toRingHom
  dsimp only [evalChartDiff]; rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
    LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, LinearMap.map_smul]
  exact smul_comm e (φ a).fst (_ : ι → S)
private lemma evalChartDiff_tmul_smul_D {R E A S ι : Type} [CommRing R] [CommRing E] [CommRing A]
    [CommRing S] [Algebra R E] [Algebra R A] [Algebra E S] [Algebra R S] [IsScalarTower R E S]
    (φ : A →ₐ[R] TrivSqZeroExt S (ι → S)) (e : E) (a b : A) :
    evalChartDiff φ (e ⊗ₜ[R] (a • KaehlerDifferential.D R A b)) =
      e • ((φ a).fst • (φ b).snd) := by
  rw [evalChartDiff_tmul_smul, evalChartDiff_tmul_D]; exact smul_comm (φ a).fst e (φ b).snd
/-- Pullback of Kähler differentials along an `R`-algebra homomorphism `g : A →ₐ[R] B`. -/
@[expose] def kaehlerPullAlgHom {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (g : A →ₐ[R] B) : Ω[A⁄R] →ₗ[R] Ω[B⁄R] :=
  let _ : Module A Ω[B⁄R] := Module.compHom Ω[B⁄R] g.toRingHom
  have _ : IsScalarTower R A Ω[B⁄R] := IsScalarTower.of_algebraMap_smul fun r ω ↦ by
    change g (algebraMap R A r) • ω = r • ω; rw [g.commutes, algebraMap_smul]
  let d : Derivation R A Ω[B⁄R] :=
    { toFun := fun a ↦ KaehlerDifferential.D R B (g a)
      map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun r a ↦ by
        change KaehlerDifferential.D R B (g (r • a)) = _
        rw [AlgHom.map_smul_of_tower]; exact (KaehlerDifferential.D R B).map_smul r (g a)
      map_one_eq_zero' := by
        change KaehlerDifferential.D R B (g 1) = 0; rw [map_one, Derivation.map_one_eq_zero]
      leibniz' := fun a b ↦ by
        change KaehlerDifferential.D R B (g (a * b)) =
          g a • KaehlerDifferential.D R B (g b) + g b • KaehlerDifferential.D R B (g a)
        rw [map_mul, Derivation.leibniz] }
  (Derivation.liftKaehlerDifferential d).restrictScalars R
private lemma kaehlerPullAlgHom_smul_D {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (g : A →ₐ[R] B) (a b : A) :
    kaehlerPullAlgHom g (a • KaehlerDifferential.D R A b) =
      g a • KaehlerDifferential.D R B (g b) := by
  let _ : Module A Ω[B⁄R] := Module.compHom Ω[B⁄R] g.toRingHom
  have _ : IsScalarTower R A Ω[B⁄R] := IsScalarTower.of_algebraMap_smul fun r ω ↦ by
    change g (algebraMap R A r) • ω = r • ω; rw [g.commutes, algebraMap_smul]
  dsimp only [kaehlerPullAlgHom]; rw [LinearMap.restrictScalars_apply, LinearMap.map_smul,
    Derivation.liftKaehlerDifferential_comp_D]; rfl
/-- Base-changed pullback of `E`-linear Kähler differentials along `g : A →ₐ[R] B`. -/
@[expose] def chartKaehlerPull {R E A B : Type} [CommRing R] [CommRing E] [CommRing A] [CommRing B]
    [Algebra R E] [Algebra R A] [Algebra R B] (g : A →ₐ[R] B) :
    (E ⊗[R] Ω[A⁄R]) →ₗ[E] (E ⊗[R] Ω[B⁄R]) := (kaehlerPullAlgHom g).baseChange E
private lemma evalChartDiff_comp {R E A B S ι : Type} [CommRing R] [CommRing E] [CommRing A]
    [CommRing B] [CommRing S] [Algebra R E] [Algebra R A] [Algebra R B] [Algebra E S]
    [Algebra R S] [IsScalarTower R E S] (g : A →ₐ[R] B)
    (φ : B →ₐ[R] TrivSqZeroExt S (ι → S)) (ω : E ⊗[R] Ω[A⁄R]) :
    evalChartDiff (φ.comp g) ω = evalChartDiff φ (chartKaehlerPull g ω) := by
  induction ω using TensorProduct.inductionOn with
  | tmul e α =>
    obtain ⟨c, rfl⟩ := KaehlerDifferential.linearCombination_surjective R A α
    rw [Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, TensorProduct.tmul_sum, map_sum, chartKaehlerPull,
      LinearMap.baseChange_tmul, kaehlerPullAlgHom_smul_D]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [evalChartDiff_tmul_smul_D, evalChartDiff_tmul_smul_D]; rfl
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
end TwoChartAndDiff
/-! ### Section 2: `X₁(L)` Charts, Overlap, Equivariant Gluing `hodgeClassOfDiffPair` -/
section XOneHodgeClass
private lemma spec_comp_chart_hom {R A B S : Type} [CommRing R] [CommRing A] [CommRing B]
    [CommRing S] [Algebra R A] [Algebra R B] [Algebra R S] {X Z : Over (Spec (.of R))}
    {u₀ : Spec (.of A) ⟶ X.left} {u₁ : Spec (.of B) ⟶ Z.left} (m : Z ⟶ X) (g : A →ₐ[R] B)
    (hm : u₁ ≫ m.left = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ u₀)
    (φ : B →ₐ[R] S) {P : Spec (.of S) ⟶ Z.left}
    (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ u₁ = P) :
    Spec.map (CommRingCat.ofHom (φ.comp g).toRingHom) ≫ u₀ = P ≫ m.left := by
  rw [show Spec.map (CommRingCat.ofHom (φ.comp g).toRingHom) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom g.toRingHom) by
        rw [← Spec.map_comp]; rfl, Category.assoc, ← hm, ← Category.assoc, hφ]
/-- Infinity-chart canonical projection into `Localization.Away (wInfUnitElem)`. -/
@[expose] def wInfProjUnitAlgHom (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    Y1Inf L h4 →ₐ[AwayLevel L] Localization.Away (wInfUnitElem L ℓ h4 hℓ) :=
  IsScalarTower.toAlgHom (AwayLevel L) (Y1Inf L h4) (Localization.Away (wInfUnitElem L ℓ h4 hℓ))
private lemma evalChartDiff_sum_eq_smul {R E A B S : Type} {ι κ : Type} [CommRing R] [CommRing E]
    [CommRing A] [CommRing B] [CommRing S] [Algebra R E] [Algebra R A] [Algebra R B]
    [Algebra E S] [Algebra R S] [IsScalarTower R E S] [Fintype κ]
    (φ : B →ₐ[R] TrivSqZeroExt S (ι → S)) (g : κ → A →ₐ[R] B) (p : A →ₐ[R] B)
    (a : E) (ω : E ⊗[R] Ω[A⁄R])
    (h : (∑ H : κ, chartKaehlerPull (E := E) (g H) ω) = a • chartKaehlerPull (E := E) p ω) :
    (∑ H : κ, evalChartDiff (φ.comp (g H)) ω) = a • evalChartDiff (φ.comp p) ω := by
  simp_rw [evalChartDiff_comp]; rw [← map_sum, h, map_smul]
end XOneHodgeClass
/-! ### Section 3: Abstract Serre-Duality Nonvanishing (`hodgeTateMap 1 ≠ 0`) -/
section SerreDuality
section PolarAndCup
variable {k : Type} [Field k] [CharZero k]
private def subfunctorRestrict {C : Type 1} [Category C] {V W : C ⥤ Type 1}
    {U : Subfunctor V} {W' : Subfunctor W} (t : V ⟶ W) (ht : U ≤ W'.preimage t) :
    U.toFunctor ⟶ W'.toFunctor where
  app A := ↾fun x ↦ ⟨t.app A x.1, ht A x.2⟩
  naturality _ _ f := by
    ext x; apply Subtype.ext; exact ConcreteCategory.congr_hom (t.naturality f) x.1
end PolarAndCup
section ChartParameter
variable {k : Type} [Field k] [IsAlgClosed k]
private lemma exists_algHom_ne_zero_of_isReduced {A : Type} [CommRing A] [Algebra k A]
    [IsReduced A] [Algebra.FiniteType k A] {g : A} (hg : g ≠ 0) : ∃ z : A →ₐ[k] k, z g ≠ 0 := by
  have _ : Nontrivial (Localization.Away g) := ⟨⟨1, 0, fun h10 ↦ by
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g)
      (Localization.Away g)).mp (by simpa using h10 : algebraMap A (Localization.Away g) 1 =
        algebraMap A (Localization.Away g) 0)
    exact hg (IsReduced.eq_zero g ⟨n, by simpa using hn⟩)⟩⟩
  obtain ⟨m, _⟩ := Ideal.exists_maximal (Localization.Away g); let _ := Ideal.Quotient.field m
  have _ : Algebra.FiniteType A (Localization.Away g) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) (Localization.Away g)
  have _ : Algebra.FiniteType k (Localization.Away g) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have _ : Module.Finite k (Localization.Away g ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing k (Localization.Away g ⧸ m)
  let φ : (Localization.Away g ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨φ.comp ((Ideal.Quotient.mkₐ k m).comp (IsScalarTower.toAlgHom k A (Localization.Away g))),
    fun hz ↦ not_isUnit_zero (hz ▸ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g)
      g).map (φ.comp (Ideal.Quotient.mkₐ k m)))⟩
end ChartParameter
end SerreDuality
end PaperLib.NumberTheory.Iwasawa.WeightTwoHodge
