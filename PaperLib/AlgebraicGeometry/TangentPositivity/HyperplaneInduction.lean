module

public import PaperLib.AlgebraicGeometry.TangentPositivity.ProjectiveDuality
public import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective

import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
import PaperLib.AlgebraicGeometry.IntersectionNumber.Bezout.Hypersurface
import PaperLib.AlgebraicGeometry.IntersectionNumber.Bezout.PlaneCurve
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# Top-Cohomology Faithfulness via Coordinate Hyperplane Induction

This module proves that on projective space `ℙ^{n+1}_k` over an arbitrary field `k`, a morphism
`f : 𝒪(m) ⟶ 𝒪(-(n + 2))` inducing the zero map on top cohomology `H^{n+1}` must be zero
(`AlgebraicGeometry.eq_zero_of_cohomologyMap_top_eq_zero`).

The proof proceeds by induction on the projective dimension `d` on `Proj k[X₀, …, X_d]`:
* Base `d = 0`: `D₊(X₀) = ⊤` trivializes every twisting sheaf `𝒪(t) ≅ 𝒪`, reducing to global
  sections.
* Step `d → d + 1`: twist `f` by `+1` and compare with the coordinate hyperplane `H = V₊(X₀) ≅ ℙ^d`
  via the ideal-sheaf exact sequence `0 → I_H → 𝒪 → i_* 𝒪_H → 0`, the acyclic window at `-(d + 1)`,
  the natural projection formula `ProjectiveDuality.projUnitIso`, and an inner induction on the
  degree gap `r ≥ -(d + 1) - m`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry MvPolynomial
open TauCeti.AlgebraicGeometry.Scheme.Modules
  (Cohomology cohomologyFunctor cohomologyMap cohomologyδ)
open scoped SchemeModulesLinear

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

private abbrev 𝒜sym (R : Type u) [CommRing R] (d : ℕ) :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (d + 1) → R)

private abbrev 𝒜mv (R : Type u) [CommRing R] (d : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R

section CoordinateHyperplaneInduction

variable (k : Type u) [Field k]

private lemma X_mem_one_mv {d : ℕ} (i : Fin (d + 1)) :
    (X i : MvPolynomial (Fin (d + 1)) k) ∈ (𝒜mv k d) 1 :=
  (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X k i)

private lemma isLocallyFree_of_isInvertible {X : Scheme.{u}} (M : X.Modules)
    [TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M] : M.IsLocallyFree :=
  TauCeti.SheafOfModules.IsInvertible.isLocallyFree M

private lemma isFiniteType_of_isInvertible {X : Scheme.{u}} (M : X.Modules)
    [TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M] : M.IsFiniteType :=
  let F : _root_.SheafOfModules X.ringCatSheaf := M
  have _ : F.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M)
  inferInstanceAs F.IsFiniteType

@[instance_reducible]
private def exactPairing_of_isFiniteLocallyFree {X : Scheme.{u}} (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] :
    ExactPairing M ((ihom M).obj (𝟙_ X.Modules)) :=
  let _ : ExactPairing ((ihom M).obj (𝟙_ X.Modules)) M :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := M)
  BraidedCategory.exactPairing_swap _ _

private lemma isIso_unit_app_of_isIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (M : Y.Modules) [M.IsQuasicoherent] :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction e).unit.app M) :=
  Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator e M fun U ↦ by
    rw [e.ker_eq_bot_of_isIso]; exact bot_le

private lemma isQuasicoherent_dual_of_isFiniteLocallyFree {X : Scheme.{u}} (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] :
    ((ihom M).obj (𝟙_ X.Modules)).IsQuasicoherent :=
  let F : _root_.SheafOfModules X.ringCatSheaf := (ihom M).obj (𝟙_ X.Modules)
  have hflf : Scheme.Modules.isFiniteLocallyFree X ((ihom M).obj (𝟙_ X.Modules)) :=
    _root_.SheafOfModules.isFiniteLocallyFree_ihom_unit (R := X.sheaf) M
  have _ : F.IsLocallyFree := hflf.1
  inferInstanceAs F.IsQuasicoherent

private lemma cohomologyMap_comp_apply {X : Scheme.{u}} {A B C : X.Modules}
    (f : A ⟶ B) (g : B ⟶ C) (q : ℕ) (x : Cohomology A q) :
    cohomologyMap (f ≫ g) q x = cohomologyMap g q (cohomologyMap f q x) := by
  have h := (cohomologyFunctor X q).map_comp f g
  simp only [TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor_map] at h
  exact ConcreteCategory.congr_hom h x

private lemma cohomologyMap_eq_zero_of_conj {X : Scheme.{u}} {A₁ B₁ A₂ B₂ : X.Modules}
    (e₁ : A₁ ≅ A₂) (e₂ : B₁ ≅ B₂) {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    (hcomm : e₁.hom ≫ f₂ = f₁ ≫ e₂.hom) (q : ℕ)
    (hf₁ : ∀ x : Cohomology A₁ q, cohomologyMap f₁ q x = 0) :
    ∀ y : Cohomology A₂ q, cohomologyMap f₂ q y = 0 := by
  intro y
  have hinv : f₂ = e₁.inv ≫ f₁ ≫ e₂.hom := by
    rw [← hcomm, Iso.inv_hom_id_assoc]
  rw [hinv, cohomologyMap_comp_apply, cohomologyMap_comp_apply, hf₁, map_zero]

private lemma eq_zero_of_conj {X : Scheme.{u}} {A₁ B₁ A₂ B₂ : X.Modules}
    (e₁ : A₁ ≅ A₂) (e₂ : B₁ ≅ B₂) {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    (hcomm : e₁.hom ≫ f₂ = f₁ ≫ e₂.hom) (hf₂ : f₂ = 0) : f₁ = 0 := by
  rw [hf₂, Limits.comp_zero] at hcomm
  rw [← cancel_mono e₂.hom, Limits.zero_comp]
  exact hcomm.symm

/-- On `P₀ = Proj k[X₀]`, every twisting sheaf `𝒪(t)` is globally isomorphic to `𝒪`. -/
private def twistingIsoZeroBase (t : ℤ) :
    𝟙_ (Proj (𝒜mv k 0)).Modules ≅ Proj.twistingSheaf (𝒜mv k 0) t := by
  have htop : Proj.basicOpen (𝒜mv k 0) (X 0) = ⊤ :=
    le_antisymm le_top <| by
      rw [← iSup_basicOpen_X_eq_top k 0]
      exact iSup_le fun i ↦ by rw [Fin.eq_zero i]
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk
    (fun V ↦ (Proj.twistingSheaf.chartSectionsLinearEquiv t (X 0) (X_mem_one_mv k 0)
      V.unop (by rw [htop]; exact le_top)).toModuleIso)
    (fun U _ f ↦ ModuleCat.hom_ext <| LinearMap.ext fun a ↦
      (Proj.twistingSheaf.res_chartSectionsLinearEquiv t (X 0) (X_mem_one_mv k 0)
        U.unop (by rw [htop]; exact le_top) f.unop a).symm)

private lemma eq_zero_of_cohomologyMap_zero_base (m : ℤ)
    (f : Proj.twistingSheaf (𝒜mv k 0) m ⟶ Proj.twistingSheaf (𝒜mv k 0) (-1))
    (hf : ∀ x : Cohomology (Proj.twistingSheaf (𝒜mv k 0) m) 0, cohomologyMap f 0 x = 0) :
    f = 0 := by
  let P0 := Proj (𝒜mv k 0)
  let em := twistingIsoZeroBase k m
  let ec := twistingIsoZeroBase k (-1)
  let g : 𝟙_ P0.Modules ⟶ 𝟙_ P0.Modules := em.hom ≫ f ≫ ec.inv
  have hg0 : ∀ x : Cohomology (𝟙_ P0.Modules) 0, cohomologyMap g 0 x = 0 := by
    refine cohomologyMap_eq_zero_of_conj em.symm ec.symm ?_ 0 hf
    dsimp only [g]
    simp only [Iso.symm_hom, Iso.inv_hom_id_assoc]
  have hExt :
      (cohomologyIsoExt k P0 0 (𝟙_ P0.Modules)
        ((cohomologyIsoExt k P0 0 (𝟙_ P0.Modules)).symm
          (Abelian.Ext.mk₀ (𝟙 (𝟙_ P0.Modules))))).comp
        (Abelian.Ext.mk₀ g) (add_zero 0) = 0 := by
    rw [← cohomologyIsoExt_naturality, hg0, map_zero]
  rw [LinearEquiv.apply_symm_apply, Abelian.Ext.mk₀_id_comp] at hExt
  have hg : g = 0 := by
    apply (Abelian.Ext.linearEquiv₀ (R := k)
      (X := 𝟙_ P0.Modules) (Y := 𝟙_ P0.Modules)).symm.injective
    exact hExt.trans (map_zero _).symm
  have hf' : f = em.inv ≫ g ≫ ec.hom := by
    dsimp only [g]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [hf', hg, Limits.zero_comp, Limits.comp_zero]

private def mvTensorIso (d : ℕ) (a b : ℤ) :
    Proj.twistingSheaf (𝒜mv k d) a ⊗ Proj.twistingSheaf (𝒜mv k d) b ≅
      Proj.twistingSheaf (𝒜mv k d) (a + b) :=
  Proj.twistingSheafMonoidalIso (fun i : ULift.{u} (Fin (d + 1)) ↦ (X i.down : MvPolynomial _ k))
    (fun i ↦ X_mem_one_mv k i.down)
    ((Equiv.ulift.iSup_comp (g := fun j : Fin (d + 1) ↦
      Proj.basicOpen (𝒜mv k d) (X j))).trans (iSup_basicOpen_X_eq_top k d)) a b

private def mvUnitTensorIso (d : ℕ) (a : ℤ) :
    𝟙_ (Proj (𝒜mv k d)).Modules ≅
      Proj.twistingSheaf (𝒜mv k d) a ⊗ Proj.twistingSheaf (𝒜mv k d) (-a) :=
  (Proj.unitIsoTwistingSheafZero (𝒜mv k d) :
    𝟙_ (Proj (𝒜mv k d)).Modules ≅ Proj.twistingSheaf (𝒜mv k d) 0) ≪≫
    eqToIso (congrArg (Proj.twistingSheaf (𝒜mv k d)) (by ring : (0 : ℤ) = a + (-a))) ≪≫
    (mvTensorIso k d a (-a)).symm

private def monoidalCancelIso {C : Type*} [Category C] [MonoidalCategory C]
    {A P Q A' : C} (eU : 𝟙_ C ≅ P ⊗ Q) (eA : A ⊗ P ≅ A') : A ≅ A' ⊗ Q :=
  (ρ_ A).symm ≪≫ whiskerLeftIso A eU ≪≫ (α_ A P Q).symm ≪≫ whiskerRightIso eA Q

private lemma monoidalCancelIso_natural {C : Type*} [Category C] [MonoidalCategory C]
    {A B P Q A' B' : C} (eU : 𝟙_ C ≅ P ⊗ Q) (eA : A ⊗ P ≅ A') (eB : B ⊗ P ≅ B') (f : A ⟶ B) :
    (monoidalCancelIso eU eA).hom ≫ ((eA.inv ≫ (f ▷ P) ≫ eB.hom) ▷ Q) =
      f ≫ (monoidalCancelIso eU eB).hom := by
  dsimp only [monoidalCancelIso]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← comp_whiskerRight, Iso.hom_inv_id_assoc, comp_whiskerRight,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

private def evalZeroGraded (d : ℕ) : 𝒜mv k (d + 1) →+*ᵍ 𝒜mv k d where
  toRingHom := (MvPolynomial.aeval (Fin.cons (0 : MvPolynomial (Fin (d + 1)) k) X)).toRingHom
  map_mem {m p} hp := by
    rw [mem_homogeneousSubmodule] at hp ⊢
    let vals : Fin (d + 2) → MvPolynomial (Fin (d + 1)) k :=
      Fin.cons (0 : MvPolynomial (Fin (d + 1)) k) (X : Fin (d + 1) → MvPolynomial (Fin (d + 1)) k)
    have hcons : ∀ i : Fin (d + 2), (vals i).IsHomogeneous 1 := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [vals] using MvPolynomial.isHomogeneous_zero (Fin (d + 1)) k 1
      · intro j; simpa [vals] using MvPolynomial.isHomogeneous_X k j
    simpa [one_mul, vals] using hp.aeval vals hcons

private def incZeroGraded (d : ℕ) : 𝒜mv k d →+*ᵍ 𝒜mv k (d + 1) where
  toRingHom := (MvPolynomial.rename (R := k) (Fin.succ : Fin (d + 1) → Fin (d + 2))).toRingHom
  map_mem {m p} hp := by
    rw [mem_homogeneousSubmodule] at hp ⊢
    exact MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.succ) hp

private lemma evalZeroGraded_comp_incZeroGraded (d : ℕ) (q : MvPolynomial (Fin (d + 1)) k) :
    evalZeroGraded k d (incZeroGraded k d q) = q := by
  change (MvPolynomial.aeval (Fin.cons (0 : MvPolynomial (Fin (d + 1)) k) X))
    (MvPolynomial.rename Fin.succ q) = q
  have h : (MvPolynomial.aeval (Fin.cons (0 : MvPolynomial (Fin (d + 1)) k) X)).comp
      (MvPolynomial.rename Fin.succ) = AlgHom.id k (MvPolynomial (Fin (d + 1)) k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact AlgHom.congr_fun h q

private lemma evalZeroGraded_surjective (d : ℕ) : Function.Surjective (evalZeroGraded k d) :=
  fun q ↦ ⟨incZeroGraded k d q, evalZeroGraded_comp_incZeroGraded k d q⟩

private lemma mk_inc_evalZeroGraded (d : ℕ) (p : MvPolynomial (Fin (d + 2)) k) :
    let hX0 : (X 0 : MvPolynomial (Fin (d + 2)) k).IsHomogeneous 1 := isHomogeneous_X k 0
    Ideal.Quotient.mk (projectiveHypersurface.ideal hX0).toIdeal
        (incZeroGraded k d (evalZeroGraded k d p)) =
      Ideal.Quotient.mk (projectiveHypersurface.ideal hX0).toIdeal p := by
  intro hX0
  let I := (projectiveHypersurface.ideal hX0).toIdeal
  have halg : ((Ideal.Quotient.mkₐ k I).comp
      ((MvPolynomial.rename Fin.succ).comp
        (MvPolynomial.aeval (Fin.cons (0 : MvPolynomial (Fin (d + 1)) k) X)))) =
      Ideal.Quotient.mkₐ k I := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [AlgHom.comp_apply, aeval_X, Fin.cons_zero, map_zero, Ideal.Quotient.mkₐ_eq_mk]
      symm
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    · intro j
      simp
  exact AlgHom.congr_fun halg p

private def pushforward_unit_iso_of_iso {X Y Z : Scheme.{u}} (e : X ≅ Y) (f : Y ⟶ Z) :
    (Scheme.Modules.pushforward f).obj (𝟙_ Y.Modules) ≅
      (Scheme.Modules.pushforward (e.hom ≫ f)).obj (𝟙_ X.Modules) :=
  have hunit : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app
      (𝟙_ Y.Modules)) :=
    Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator e.hom (𝟙_ Y.Modules) fun U ↦ by
      rw [e.hom.ker_eq_bot_of_isIso]; exact bot_le
  let h1 : 𝟙_ Y.Modules ≅ (Scheme.Modules.pushforward e.hom).obj (𝟙_ X.Modules) :=
    (@asIso _ _ _ _ _ hunit) ≪≫
      (Scheme.Modules.pushforward e.hom).mapIso
        (asIso (Functor.OplaxMonoidal.η (Scheme.Modules.pullback e.hom)))
  let hcomp : (Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pushforward e.hom).obj (𝟙_ X.Modules)) ≅
      (Scheme.Modules.pushforward (e.hom ≫ f)).obj (𝟙_ X.Modules) :=
    (SheafOfModules.pushforwardComp f.toRingCatSheafHom e.hom.toRingCatSheafHom).app
      (𝟙_ X.Modules)
  (Scheme.Modules.pushforward f).mapIso h1 ≪≫ hcomp

/-- Base case of the inner gap induction: when `-(d + 2) < m`, `Hom(𝒪(m), 𝒪(-(d+2))) = 0`. -/
private lemma eq_zero_of_cohomologyMap_top_neg_le (d : ℕ) (m : ℤ) (hm : -(d + 1 : ℤ) ≤ m)
    (f : Proj.twistingSheaf (𝒜mv k (d + 1)) m ⟶
      Proj.twistingSheaf (𝒜mv k (d + 1)) (-(d + 2 : ℤ))) :
    f = 0 := by
  let P := Proj (𝒜mv k (d + 1))
  let tneg : ℤ := -(d + 2 : ℤ) + (-m)
  have htneg : tneg < 0 := by omega
  let eSrc : 𝟙_ P.Modules ≅
      Proj.twistingSheaf (𝒜mv k (d + 1)) m ⊗ Proj.twistingSheaf (𝒜mv k (d + 1)) (-m) :=
    mvUnitTensorIso k (d + 1) m
  let eTgt : Proj.twistingSheaf (𝒜mv k (d + 1)) (-(d + 2 : ℤ)) ⊗
        Proj.twistingSheaf (𝒜mv k (d + 1)) (-m) ≅
      Proj.twistingSheaf (𝒜mv k (d + 1)) tneg :=
    mvTensorIso k (d + 1) (-(d + 2 : ℤ)) (-m)
  let g : 𝟙_ P.Modules ⟶ Proj.twistingSheaf (𝒜mv k (d + 1)) tneg :=
    eSrc.hom ≫ (f ▷ Proj.twistingSheaf (𝒜mv k (d + 1)) (-m)) ≫ eTgt.hom
  have _ : Subsingleton (Cohomology (Proj.twistingSheaf (𝒜sym k (d + 1)) tneg) 0) :=
    TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg htneg
      (Pi.basisFun k (Fin (d + 2)))
  have _ : Subsingleton (Cohomology (Proj.twistingSheaf (𝒜mv k (d + 1)) tneg) 0) :=
    (cohomologyTwistingSheafEquivSym k (d + 1) tneg 0).toEquiv.subsingleton
  have hg : g = 0 := by
    have _ : Subsingleton Γ(Proj.twistingSheaf (𝒜mv k (d + 1)) tneg, ⊤) :=
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv k P _).symm.toEquiv.subsingleton
    apply (Proj.twistingSheaf (𝒜mv k (d + 1)) tneg).unitHomEquivTop.injective
    exact Subsingleton.elim _ _
  have hfw : f ▷ Proj.twistingSheaf (𝒜mv k (d + 1)) (-m) = 0 := by
    rw [← cancel_epi eSrc.hom, ← cancel_mono eTgt.hom, Limits.comp_zero, Limits.zero_comp]
    exact hg
  let eUnit : 𝟙_ P.Modules ≅
      Proj.twistingSheaf (𝒜mv k (d + 1)) (-m) ⊗ Proj.twistingSheaf (𝒜mv k (d + 1)) m :=
    mvUnitTensorIso k (d + 1) (-m) ≪≫
      whiskerLeftIso _ (eqToIso (congrArg (Proj.twistingSheaf (𝒜mv k (d + 1))) (neg_neg m)))
  let eCancel : ∀ s : ℤ, Proj.twistingSheaf (𝒜mv k (d + 1)) s ≅
      (Proj.twistingSheaf (𝒜mv k (d + 1)) s ⊗
        Proj.twistingSheaf (𝒜mv k (d + 1)) (-m)) ⊗
        Proj.twistingSheaf (𝒜mv k (d + 1)) m := fun s ↦
    (ρ_ _).symm ≪≫ whiskerLeftIso _ eUnit ≪≫ (α_ _ _ _).symm
  have hnat : (eCancel m).hom ≫
        ((f ▷ Proj.twistingSheaf (𝒜mv k (d + 1)) (-m)) ▷
          Proj.twistingSheaf (𝒜mv k (d + 1)) m) =
      f ≫ (eCancel (-(d + 2 : ℤ))).hom := by
    dsimp only [eCancel]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  let _ : MonoidalPreadditive P.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive P.sheaf
  exact eq_zero_of_conj (eCancel m) (eCancel (-(d + 2 : ℤ))) hnat
    (by rw [hfw, MonoidalPreadditive.zero_whiskerRight])

/-- Abstract diagram chase for the ideal-sheaf step over opaque schemes and modules. -/
private lemma eq_zero_of_ideal_step {P Pd : Scheme.{u}}
    [Scheme.Over P (Spec (.of k))] [Scheme.Over Pd (Spec (.of k))]
    (j : Pd ⟶ P) [IsClosedImmersion j] [j.IsOver (Spec (.of k))]
    (I : P.IdealSheafData)
    (isoO : (Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules) ≅
      (Scheme.Modules.pushforward j).obj (𝟙_ Pd.Modules))
    {Om Oc Om1 Oc1 : P.Modules}
    [Om1.IsLocallyFree] [Om1.IsFiniteType] [Oc1.IsLocallyFree] [Oc1.IsFiniteType]
    (f : Om ⟶ Oc) (f' : Om1 ⟶ Oc1)
    (eKerM : Om ≅ Om1 ⊗ I.sheaf) (eKerC : Oc ≅ Oc1 ⊗ I.sheaf)
    (hcommKer : eKerM.hom ≫ (f' ▷ I.sheaf) = f ≫ eKerC.hom)
    (d : ℕ)
    (hf : ∀ x : Cohomology Om (d + 1), cohomologyMap f (d + 1) x = 0)
    (hOc_sub : Subsingleton (Cohomology (Oc1 ⊗ 𝟙_ P.Modules) d))
    (hPull_sub : Subsingleton (Cohomology ((Scheme.Modules.pullback j).obj Om1) (d + 1)))
    (hPull_zero :
      (∀ z : Cohomology ((Scheme.Modules.pullback j).obj Om1) d,
        cohomologyMap ((Scheme.Modules.pullback j).map f') d z = 0) →
      (Scheme.Modules.pullback j).map f' = 0)
    (hLift_zero : ∀ g : Om1 ⟶ Oc,
      (∀ y : Cohomology Om1 (d + 1), cohomologyMap g (d + 1) y = 0) → g = 0) :
    f = 0 := by
  have hf'I : ∀ x : Cohomology (Om1 ⊗ I.sheaf) (d + 1),
      cohomologyMap (f' ▷ I.sheaf) (d + 1) x = 0 :=
    cohomologyMap_eq_zero_of_conj eKerM eKerC hcommKer (d + 1) hf
  let Sm := (ShortComplex.mk I.sheafι
    (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)
    I.sheafι_toPushforwardSubscheme).map (tensorLeft Om1)
  let Sc := (ShortComplex.mk I.sheafι
    (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)
    I.sheafι_toPushforwardSubscheme).map (tensorLeft Oc1)
  have hSm : Sm.ShortExact := I.shortExact_tensor_toPushforwardSubscheme Om1
  have hSc : Sc.ShortExact := I.shortExact_tensor_toPushforwardSubscheme Oc1
  let φ : Sm ⟶ Sc :=
    { τ₁ := f' ▷ I.sheaf
      τ₂ := f' ▷ 𝟙_ P.Modules
      τ₃ := f' ▷ (Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)
      comm₁₂ := (whisker_exchange f' I.sheafι).symm
      comm₂₃ := (whisker_exchange f'
        (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)).symm }
  have hδ_inj : Function.Injective (cohomologyδ hSc d (d + 1) rfl) := by
    have _ : Subsingleton (Cohomology Sc.X₂ d) := hOc_sub
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, hz⟩ :=
      (TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMap_cohomologyδ
        hSc d (d + 1) rfl y).mp hy
    rw [Subsingleton.elim z 0, map_zero] at hz
    exact hz.symm
  have hf'H_coh : ∀ y : Cohomology Sm.X₃ d, cohomologyMap φ.τ₃ d y = 0 := by
    intro y
    apply hδ_inj
    rw [map_zero,
      ← TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδ_naturality
        hSm hSc φ d (d + 1) rfl]
    exact hf'I _
  let _ : ExactPairing Om1 ((ihom Om1).obj (𝟙_ P.Modules)) :=
    exactPairing_of_isFiniteLocallyFree Om1
  let _ : ExactPairing Oc1 ((ihom Oc1).obj (𝟙_ P.Modules)) :=
    exactPairing_of_isFiniteLocallyFree Oc1
  have _ : ((ihom Om1).obj (𝟙_ P.Modules)).IsQuasicoherent :=
    isQuasicoherent_dual_of_isFiniteLocallyFree Om1
  have _ : ((ihom Oc1).obj (𝟙_ P.Modules)).IsQuasicoherent :=
    isQuasicoherent_dual_of_isFiniteLocallyFree Oc1
  let isoM : Sm.X₃ ≅ (Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.pullback j).obj Om1) :=
    (whiskerLeftIso Om1 isoO :
      Sm.X₃ ≅ Om1 ⊗ (Scheme.Modules.pushforward j).obj (𝟙_ Pd.Modules)) ≪≫
      projUnitIso j Om1 ((ihom Om1).obj (𝟙_ P.Modules))
  let isoC : Sc.X₃ ≅ (Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.pullback j).obj Oc1) :=
    (whiskerLeftIso Oc1 isoO :
      Sc.X₃ ≅ Oc1 ⊗ (Scheme.Modules.pushforward j).obj (𝟙_ Pd.Modules)) ≪≫
      projUnitIso j Oc1 ((ihom Oc1).obj (𝟙_ P.Modules))
  have hcommJ : isoM.hom ≫
        (Scheme.Modules.pushforward j).map ((Scheme.Modules.pullback j).map f') =
      φ.τ₃ ≫ isoC.hom := by
    change (Om1 ◁ isoO.hom ≫ (projUnitIso j Om1 ((ihom Om1).obj (𝟙_ P.Modules))).hom) ≫
        (Scheme.Modules.pushforward j).map ((Scheme.Modules.pullback j).map f') =
      (f' ▷ (Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) ≫
        (Oc1 ◁ isoO.hom ≫ (projUnitIso j Oc1 ((ihom Oc1).obj (𝟙_ P.Modules))).hom)
    rw [Category.assoc,
      ← projUnitIso_natural (M₁' := (ihom Om1).obj (𝟙_ P.Modules))
        (M₂' := (ihom Oc1).obj (𝟙_ P.Modules)) j f',
      ← Category.assoc, whisker_exchange, Category.assoc]
  have hpush_coh : ∀ z : Cohomology ((Scheme.Modules.pushforward j).obj
        ((Scheme.Modules.pullback j).obj Om1)) d,
      cohomologyMap ((Scheme.Modules.pushforward j).map ((Scheme.Modules.pullback j).map f'))
        d z = 0 :=
    cohomologyMap_eq_zero_of_conj isoM isoC hcommJ d hf'H_coh
  have hpull_coh : ∀ z : Cohomology ((Scheme.Modules.pullback j).obj Om1) d,
      cohomologyMap ((Scheme.Modules.pullback j).map f') d z = 0 := by
    intro z
    let e1 := j.cohomologyPushforwardBaseLinearEquiv k ((Scheme.Modules.pullback j).obj Om1) d
    have hnat := j.cohomologyPushforwardBaseLinearEquiv_naturality k
      ((Scheme.Modules.pullback j).map f') d (e1.symm z)
    rw [LinearEquiv.apply_symm_apply] at hnat
    have h0 : Scheme.Modules.cohomologyMapBaseLinear k P
        ((Scheme.Modules.pushforward j).map ((Scheme.Modules.pullback j).map f')) d
        (e1.symm z) = 0 := by
      rw [Scheme.Modules.cohomologyMapBaseLinear_apply,
        TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor_map]
      exact hpush_coh _
    rw [h0, map_zero] at hnat
    rw [← Scheme.Modules.coe_cohomologyMapBaseLinear k Pd]
    exact hnat.symm
  have hpull_zero' : (Scheme.Modules.pullback j).map f' = 0 := hPull_zero hpull_coh
  have hτ₃_zero : φ.τ₃ = 0 :=
    eq_zero_of_conj isoM isoC hcommJ (by rw [hpull_zero', Functor.map_zero])
  have hcomp_zero : φ.τ₂ ≫ Sc.g = 0 := by
    rw [φ.comm₂₃, hτ₃_zero, Limits.comp_zero]
  have _ : Mono Sc.f := hSc.mono_f
  let g : Sm.X₂ ⟶ Sc.X₁ := hSc.exact.lift φ.τ₂ hcomp_zero
  have hg_fac : g ≫ Sc.f = φ.τ₂ := hSc.exact.lift_f φ.τ₂ hcomp_zero
  have hSmf_g : Sm.f ≫ g = φ.τ₁ := by
    rw [← cancel_mono Sc.f, Category.assoc, hg_fac, ← φ.comm₁₂]
  have _ : Subsingleton (Cohomology Sm.X₃ (d + 1)) := by
    have _ : Subsingleton (Cohomology ((Scheme.Modules.pushforward j).obj
        ((Scheme.Modules.pullback j).obj Om1)) (d + 1)) :=
      (j.cohomologyPushforwardBaseLinearEquiv k _ (d + 1)).toEquiv.subsingleton
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k isoM (d + 1)).toEquiv.subsingleton
  have hSmf_surj : Function.Surjective (cohomologyMap Sm.f (d + 1)) := fun y ↦
    (TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMap_cohomologyMap
      hSm (d + 1) y).mp (Subsingleton.elim _ _)
  have hg_coh : ∀ y : Cohomology Sm.X₂ (d + 1), cohomologyMap g (d + 1) y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := hSmf_surj y
    rw [← cohomologyMap_comp_apply, hSmf_g]
    exact hf'I x
  let f₁ : Om1 ⟶ Oc := (ρ_ Om1).inv ≫ g ≫ eKerC.inv
  have hf₁_coh : ∀ y : Cohomology Om1 (d + 1), cohomologyMap f₁ (d + 1) y = 0 := by
    refine cohomologyMap_eq_zero_of_conj (ρ_ Om1) eKerC.symm ?_ (d + 1) hg_coh
    dsimp only [f₁]
    simp only [Iso.symm_hom, Iso.hom_inv_id_assoc]
  have hf₁_zero : f₁ = 0 := hLift_zero f₁ hf₁_coh
  have hg_zero : g = 0 := by
    have h := congrArg (fun u ↦ (ρ_ Om1).hom ≫ u ≫ eKerC.hom) hf₁_zero
    simpa [f₁] using h
  have hτ₁_zero : φ.τ₁ = 0 := by
    rw [← hSmf_g, hg_zero, Limits.comp_zero]
  exact eq_zero_of_conj eKerM eKerC hcommKer hτ₁_zero

private lemma hyperplane_irrelevant_le (d : ℕ) :
    HomogeneousIdeal.irrelevant (𝒜mv k d) ≤
      (HomogeneousIdeal.irrelevant (𝒜mv k (d + 1))).map (evalZeroGraded k d) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _ (evalZeroGraded_surjective k d)

private def hyperplaneMap (d : ℕ) : Proj (𝒜mv k d) ⟶ Proj (𝒜mv k (d + 1)) :=
  Proj.map (evalZeroGraded k d) (hyperplane_irrelevant_le k d)

private lemma hyperplaneMap_isClosedImmersion (d : ℕ) : IsClosedImmersion (hyperplaneMap k d) :=
  Proj.isClosedImmersion_map _ _ (evalZeroGraded_surjective k d)

private lemma hyperplaneMap_isOver (d : ℕ) : (hyperplaneMap k d).IsOver (Spec (.of k)) :=
  ⟨Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext <| by
    rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
      SetLike.GradeZero.coe_algebraMap]
    change MvPolynomial.aeval (Fin.cons 0 X) (C r) = C r
    simp⟩

private def hyperplanePushforwardUnitIso (d : ℕ) :
    let hX0 : (X 0 : MvPolynomial (Fin (d + 2)) k).IsHomogeneous 1 := isHomogeneous_X k 0
    (Scheme.Modules.pushforward (projectiveHypersurface.ι hX0).ker.subschemeι).obj
        (𝟙_ (projectiveHypersurface.ι hX0).ker.subscheme.Modules) ≅
      (Scheme.Modules.pushforward (hyperplaneMap k d)).obj (𝟙_ (Proj (𝒜mv k d)).Modules) := by
  let hX0 : (X 0 : MvPolynomial (Fin (d + 2)) k).IsHomogeneous 1 := isHomogeneous_X k 0
  let ιF := projectiveHypersurface.ι hX0
  let bwdGraded : (projectiveHypersurface.ideal hX0).quotientGrading →+*ᵍ 𝒜mv k d :=
    { toRingHom := Ideal.Quotient.lift (projectiveHypersurface.ideal hX0).toIdeal
        (evalZeroGraded k d).toRingHom fun p hp ↦ by
          have hmem : p ∈ Ideal.span {(X 0 : MvPolynomial (Fin (d + 2)) k)} := hp
          rw [Ideal.mem_span_singleton] at hmem
          obtain ⟨q, rfl⟩ := hmem
          change evalZeroGraded k d (X 0 * q) = 0
          rw [map_mul]
          have hz : evalZeroGraded k d (X 0) = 0 := by
            change MvPolynomial.aeval (Fin.cons 0 X) (X 0) = 0; simp
          rw [hz, zero_mul]
      map_mem := fun {r y} hy ↦ by
        obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
        exact (evalZeroGraded k d).map_mem hp }
  let fwdGraded : 𝒜mv k d →+*ᵍ (projectiveHypersurface.ideal hX0).quotientGrading :=
    (projectiveHypersurface.quotientGradedHom (projectiveHypersurface.ideal hX0)).comp
      (incZeroGraded k d)
  have hbf : Function.RightInverse fwdGraded bwdGraded :=
    fun q ↦ evalZeroGraded_comp_incZeroGraded k d q
  have hfb : Function.LeftInverse fwdGraded bwdGraded := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact mk_inc_evalZeroGraded k d p
  let eH : Proj (𝒜mv k d) ≅ projectiveHypersurface hX0 := Proj.mapIso bwdGraded fwdGraded hbf hfb
  let eSub : Proj (𝒜mv k d) ≅ ιF.ker.subscheme := eH ≪≫ asIso ιF.toImage
  have heSub_comp : eSub.hom ≫ ιF.ker.subschemeι = hyperplaneMap k d := by
    change eH.hom ≫ ιF.toImage ≫ ιF.ker.subschemeι = hyperplaneMap k d
    rw [Scheme.Hom.toImage_imageι]
    change eH.hom ≫ projectiveHypersurface.ι hX0 = hyperplaneMap k d
    rw [Proj.mapIso_hom, projectiveHypersurface.ι_def, ← Proj.map_comp]
    exact Proj.map_congr (GradedRingHom.ext fun _ ↦ rfl) _ _
  exact pushforward_unit_iso_of_iso eSub ιF.ker.subschemeι ≪≫
    eqToIso (congrArg (fun g : Proj (𝒜mv k d) ⟶ Proj (𝒜mv k (d + 1)) ↦
      (Scheme.Modules.pushforward g).obj (𝟙_ (Proj (𝒜mv k d)).Modules)) heSub_comp)

/-- Coordinate hyperplane induction step `m ↦ m + 1` on `P_{d+1} = Proj k[X₀, …, X_{d+1}]`. -/
private lemma eq_zero_of_cohomologyMap_top_step (d : ℕ)
    (ih_d : ∀ (m : ℤ)
      (f : Proj.twistingSheaf (𝒜mv k d) m ⟶ Proj.twistingSheaf (𝒜mv k d) (-(d + 1 : ℤ))),
      (∀ x : Cohomology (Proj.twistingSheaf (𝒜mv k d) m) d, cohomologyMap f d x = 0) → f = 0)
    (m : ℤ)
    (ih_m : ∀ (f₁ : Proj.twistingSheaf (𝒜mv k (d + 1)) (m + 1) ⟶
        Proj.twistingSheaf (𝒜mv k (d + 1)) (-(d + 2 : ℤ))),
      (∀ x : Cohomology (Proj.twistingSheaf (𝒜mv k (d + 1)) (m + 1)) (d + 1),
        cohomologyMap f₁ (d + 1) x = 0) → f₁ = 0)
    (f : Proj.twistingSheaf (𝒜mv k (d + 1)) m ⟶
      Proj.twistingSheaf (𝒜mv k (d + 1)) (-(d + 2 : ℤ)))
    (hf : ∀ x : Cohomology (Proj.twistingSheaf (𝒜mv k (d + 1)) m) (d + 1),
      cohomologyMap f (d + 1) x = 0) : f = 0 := by
  have hX0 : (X 0 : MvPolynomial (Fin (d + 2)) k).IsHomogeneous 1 := isHomogeneous_X k 0
  have hreg : ∀ i : Fin (d + 2),
      IsSMulRegular (MvPolynomial (Fin (d + 1)) k)
        (TauCeti.dehomogenize i (X 0 : MvPolynomial (Fin (d + 2)) k)) :=
    projectiveHypersurface.isSMulRegular_dehomogenize_of_ne_zero hX0 (MvPolynomial.X_ne_zero 0)
  let I := (projectiveHypersurface.ι hX0).ker
  let isoKer : Proj.twistingSheaf (𝒜mv k (d + 1)) (-1) ≅ I.sheaf :=
    projectiveHypersurface.twistingSheafNegIsoKer hX0 hreg
  have _ : IsClosedImmersion (hyperplaneMap k d) := hyperplaneMap_isClosedImmersion k d
  have _ : (hyperplaneMap k d).IsOver (Spec (.of k)) := hyperplaneMap_isOver k d
  let pullTwistIso : ∀ t : ℤ,
      (Scheme.Modules.pullback (hyperplaneMap k d)).obj (Proj.twistingSheaf (𝒜mv k (d + 1)) t) ≅
        Proj.twistingSheaf (𝒜mv k d) t :=
    fun t ↦ Proj.pullbackTwistingSheafIso (evalZeroGraded k d) (hyperplane_irrelevant_le k d)
      (fun i : Fin (d + 2) ↦ (X i : MvPolynomial (Fin (d + 2)) k))
      (fun i ↦ X_mem_one_mv k i) (iSup_basicOpen_X_eq_top k (d + 1)) t
  have hEqc : (-(d + 2 : ℤ)) + 1 = -(d + 1 : ℤ) := by ring
  let Om1 := Proj.twistingSheaf (𝒜mv k (d + 1)) (m + 1)
  let Oc1 := Proj.twistingSheaf (𝒜mv k (d + 1)) (-(d + 1 : ℤ))
  have _ : Om1.IsLocallyFree := isLocallyFree_of_isInvertible Om1
  have _ : Om1.IsFiniteType := isFiniteType_of_isInvertible Om1
  have _ : Oc1.IsLocallyFree := isLocallyFree_of_isInvertible Oc1
  have _ : Oc1.IsFiniteType := isFiniteType_of_isInvertible Oc1
  let eShift : Proj.twistingSheaf (𝒜mv k (d + 1)) (-(d + 2 : ℤ) + 1) ≅ Oc1 :=
    eqToIso (congrArg (Proj.twistingSheaf (𝒜mv k (d + 1))) hEqc)
  let f₀ : Om1 ⟶ Proj.twistingSheaf (𝒜mv k (d + 1)) (-(d + 2 : ℤ) + 1) :=
    (mvTensorIso k (d + 1) m 1).inv ≫
      (f ▷ Proj.twistingSheaf (𝒜mv k (d + 1)) 1) ≫
      (mvTensorIso k (d + 1) (-(d + 2 : ℤ)) 1).hom
  let f' : Om1 ⟶ Oc1 := f₀ ≫ eShift.hom
  let eKerM : Proj.twistingSheaf (𝒜mv k (d + 1)) m ≅ Om1 ⊗ I.sheaf :=
    monoidalCancelIso (mvUnitTensorIso k (d + 1) 1) (mvTensorIso k (d + 1) m 1) ≪≫
      whiskerLeftIso Om1 isoKer
  let eKerC : Proj.twistingSheaf (𝒜mv k (d + 1)) (-(d + 2 : ℤ)) ≅ Oc1 ⊗ I.sheaf :=
    monoidalCancelIso (mvUnitTensorIso k (d + 1) 1) (mvTensorIso k (d + 1) (-(d + 2 : ℤ)) 1) ≪≫
      whiskerRightIso eShift (Proj.twistingSheaf (𝒜mv k (d + 1)) (-1)) ≪≫
      whiskerLeftIso Oc1 isoKer
  have hcommKer : eKerM.hom ≫ (f' ▷ I.sheaf) = f ≫ eKerC.hom := by
    dsimp only [eKerM, eKerC, f']
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
    have hnat := monoidalCancelIso_natural (mvUnitTensorIso k (d + 1) 1)
      (mvTensorIso k (d + 1) m 1) (mvTensorIso k (d + 1) (-(d + 2 : ℤ)) 1) f
    rw [whisker_exchange, ← Category.assoc (monoidalCancelIso _ _).hom,
      comp_whiskerRight, ← Category.assoc (monoidalCancelIso _ _).hom, hnat,
      Category.assoc, Category.assoc]
  have hOc_sub : Subsingleton (Cohomology (Oc1 ⊗ 𝟙_ (Proj (𝒜mv k (d + 1))).Modules) d) := by
    have _ : Subsingleton
        (Cohomology (Proj.twistingSheaf (𝒜sym k (d + 1)) (-(d + 1 : ℤ))) d) :=
      (Pi.basisFun k (Fin (d + 2))).subsingleton_cohomology_twistingSheaf_of_mem_acyclicWindow
        (Fintype.card_fin (d + 2)) (by omega) (by omega) d
    have _ : Subsingleton (Cohomology Oc1 d) :=
      (cohomologyTwistingSheafEquivSym k (d + 1) (-(d + 1 : ℤ)) d).toEquiv.subsingleton
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (ρ_ Oc1) d).toEquiv.subsingleton
  have hPull_sub : Subsingleton
      (Cohomology ((Scheme.Modules.pullback (hyperplaneMap k d)).obj Om1) (d + 1)) := by
    have _ : Subsingleton (Cohomology (Proj.twistingSheaf (𝒜sym k d) (m + 1)) (d + 1)) :=
      (Pi.basisFun k (Fin (d + 1))).subsingleton_cohomology_proj_of_card_le _ (d + 1) (by simp)
    have _ : Subsingleton (Cohomology (Proj.twistingSheaf (𝒜mv k d) (m + 1)) (d + 1)) :=
      (cohomologyTwistingSheafEquivSym k d (m + 1) (d + 1)).toEquiv.subsingleton
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
      (pullTwistIso (m + 1)) (d + 1)).toEquiv.subsingleton
  have hPull_zero :
      (∀ z : Cohomology ((Scheme.Modules.pullback (hyperplaneMap k d)).obj Om1) d,
        cohomologyMap ((Scheme.Modules.pullback (hyperplaneMap k d)).map f') d z = 0) →
      (Scheme.Modules.pullback (hyperplaneMap k d)).map f' = 0 := by
    intro hpull_coh
    let fH : Proj.twistingSheaf (𝒜mv k d) (m + 1) ⟶
        Proj.twistingSheaf (𝒜mv k d) (-(d + 1 : ℤ)) :=
      (pullTwistIso (m + 1)).inv ≫ (Scheme.Modules.pullback (hyperplaneMap k d)).map f' ≫
        (pullTwistIso (-(d + 1 : ℤ))).hom
    have hfH_coh : ∀ z : Cohomology (Proj.twistingSheaf (𝒜mv k d) (m + 1)) d,
        cohomologyMap fH d z = 0 := by
      refine cohomologyMap_eq_zero_of_conj (pullTwistIso (m + 1))
        (pullTwistIso (-(d + 1 : ℤ))) ?_ d hpull_coh
      dsimp only [fH]
      simp only [Iso.hom_inv_id_assoc]
    have hfH_zero : fH = 0 := ih_d (m + 1) fH hfH_coh
    have h := congrArg (fun u ↦ (pullTwistIso (m + 1)).hom ≫ u ≫
      (pullTwistIso (-(d + 1 : ℤ))).inv) hfH_zero
    simpa [fH] using h
  exact eq_zero_of_ideal_step k (hyperplaneMap k d) I (hyperplanePushforwardUnitIso k d)
    f f' eKerM eKerC hcommKer d hf hOc_sub hPull_sub hPull_zero ih_m

/-- **Coordinate hyperplane induction on `P_d = Proj k[X₀, …, X_d]`**: if a morphism
`f : 𝒪(m) ⟶ 𝒪(-(d + 1))` induces the zero map on `H^d`, then `f = 0`. -/
private theorem eq_zero_of_cohomologyMap_top_eq_zero_mv :
    ∀ (d : ℕ) (m : ℤ)
      (f : Proj.twistingSheaf (𝒜mv k d) m ⟶ Proj.twistingSheaf (𝒜mv k d) (-(d + 1 : ℤ))),
      (∀ x : Cohomology (Proj.twistingSheaf (𝒜mv k d) m) d, cohomologyMap f d x = 0) →
      f = 0 := by
  intro d
  induction d with
  | zero =>
    intro m f hf
    exact eq_zero_of_cohomologyMap_zero_base k m f hf
  | succ d ih_d =>
    suffices hstep : ∀ (r : ℕ) (m : ℤ), (-(d + 1 : ℤ)) - m ≤ (r : ℤ) →
        ∀ (f : Proj.twistingSheaf (𝒜mv k (d + 1)) m ⟶
            Proj.twistingSheaf (𝒜mv k (d + 1)) (-(d + 2 : ℤ))),
          (∀ x : Cohomology (Proj.twistingSheaf (𝒜mv k (d + 1)) m) (d + 1),
            cohomologyMap f (d + 1) x = 0) →
          f = 0 by
      intro m f hf
      exact hstep ((-(d + 1 : ℤ)) - m).toNat m (by omega) f hf
    intro r
    induction r with
    | zero =>
      intro m hm f _
      exact eq_zero_of_cohomologyMap_top_neg_le k d m (by omega) f
    | succ r ih_r =>
      intro m hm f hf
      exact eq_zero_of_cohomologyMap_top_step k d ih_d m (ih_r (m + 1) (by omega)) f hf

private def symToMvGraded (n : ℕ) : 𝒜sym k n →+*ᵍ 𝒜mv k n :=
  ⟨(SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (n + 1)))).toRingHom,
    fun {d p} hp ↦ (mem_homogeneousSubmodule d _).mpr <|
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k _
        (Pi.basisFun k (Fin (n + 1))) d p).mpr hp⟩

private def mvToSymGraded (n : ℕ) : 𝒜mv k n →+*ᵍ 𝒜sym k n :=
  ⟨(SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (n + 1)))).symm.toRingHom,
    fun {d q} hq ↦ (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k _
      (Pi.basisFun k (Fin (n + 1))) d _).mp <| by
      change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (n + 1)))
        ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (n + 1)))).symm q)).IsHomogeneous d
      rw [AlgEquiv.apply_symm_apply]
      exact (mem_homogeneousSubmodule d q).mp hq⟩

/-- Opaque isomorphism transport for cohomology-faithfulness of module morphisms. -/
private lemma eq_zero_of_iso_cohomologyMap_eq_zero {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    (eHom : X ⟶ Y) [IsIso eHom] [eHom.IsOver (Spec (.of k))]
    {M N : Y.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    {M' N' : X.Modules}
    (pullM : (Scheme.Modules.pullback eHom).obj M ≅ M')
    (pullN : (Scheme.Modules.pullback eHom).obj N ≅ N')
    (q : ℕ) (f : M ⟶ N)
    (hf : ∀ x : Cohomology M q, cohomologyMap f q x = 0)
    (hX : ∀ g : M' ⟶ N', (∀ z : Cohomology M' q, cohomologyMap g q z = 0) → g = 0) :
    f = 0 := by
  have _ : IsClosedImmersion eHom := inferInstance
  let uIso (F : Y.Modules) [F.IsQuasicoherent] :
      F ≅ (Scheme.Modules.pushforward eHom).obj ((Scheme.Modules.pullback eHom).obj F) :=
    @asIso _ _ _ _ _ (isIso_unit_app_of_isIso eHom F)
  have hcommU : (uIso M).hom ≫
      (Scheme.Modules.pushforward eHom).map ((Scheme.Modules.pullback eHom).map f) =
      f ≫ (uIso N).hom :=
    ((Scheme.Modules.pullbackPushforwardAdjunction eHom).unit.naturality f).symm
  have hpush_coh := cohomologyMap_eq_zero_of_conj (uIso M) (uIso N) hcommU q hf
  have hpull_coh : ∀ z : Cohomology ((Scheme.Modules.pullback eHom).obj M) q,
      cohomologyMap ((Scheme.Modules.pullback eHom).map f) q z = 0 := by
    intro z
    let eq1 := eHom.cohomologyPushforwardBaseLinearEquiv k
      ((Scheme.Modules.pullback eHom).obj M) q
    have hnat := eHom.cohomologyPushforwardBaseLinearEquiv_naturality k
      ((Scheme.Modules.pullback eHom).map f) q (eq1.symm z)
    rw [LinearEquiv.apply_symm_apply] at hnat
    have h0 : Scheme.Modules.cohomologyMapBaseLinear k Y
        ((Scheme.Modules.pushforward eHom).map ((Scheme.Modules.pullback eHom).map f))
        q (eq1.symm z) = 0 := by
      rw [Scheme.Modules.cohomologyMapBaseLinear_apply,
        TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor_map]
      exact hpush_coh _
    rw [h0, map_zero] at hnat
    rw [← Scheme.Modules.coe_cohomologyMapBaseLinear k X]
    exact hnat.symm
  let fX : M' ⟶ N' := pullM.inv ≫ (Scheme.Modules.pullback eHom).map f ≫ pullN.hom
  have hfX_coh : ∀ z : Cohomology M' q, cohomologyMap fX q z = 0 := by
    refine cohomologyMap_eq_zero_of_conj pullM pullN ?_ q hpull_coh
    dsimp only [fX]; simp only [Iso.hom_inv_id_assoc]
  have hfX_zero : fX = 0 := hX fX hfX_coh
  have hpull_zero : (Scheme.Modules.pullback eHom).map f = 0 := by
    have h := congrArg (fun u ↦ pullM.hom ≫ u ≫ pullN.inv) hfX_zero
    simpa [fX] using h
  exact eq_zero_of_conj (uIso M) (uIso N) hcommU (by rw [hpull_zero, Functor.map_zero])

/-- **Top-cohomology faithfulness for twists on `ℙ^{n+1}_k`**: if a morphism
`f : 𝒪(m) ⟶ 𝒪(-(n + 2))` induces the zero map on `H^{n+1}`, then `f = 0`. -/
theorem eq_zero_of_cohomologyMap_top_eq_zero (n : ℕ) (m : ℤ)
    (f : Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)) m ⟶
      Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)) (-(n + 2 : ℤ)))
    (hf : ∀ x : Cohomology
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)) m) (n + 1),
      cohomologyMap f (n + 1) x = 0) : f = 0 := by
  let b := Pi.basisFun k (Fin (n + 2))
  have hfg : Function.RightInverse (mvToSymGraded k (n + 1)) (symToMvGraded k (n + 1)) :=
    (SymmetricAlgebra.equivMvPolynomial b).apply_symm_apply
  have hgf : Function.LeftInverse (mvToSymGraded k (n + 1)) (symToMvGraded k (n + 1)) :=
    (SymmetricAlgebra.equivMvPolynomial b).symm_apply_apply
  have hφ := HomogeneousIdeal.irrelevant_le_map_of_surjective (symToMvGraded k (n + 1))
    hfg.surjective
  let e : Proj (𝒜mv k (n + 1)) ≅ Proj (𝒜sym k (n + 1)) :=
    Proj.mapIso (symToMvGraded k (n + 1)) (mvToSymGraded k (n + 1)) hfg hgf
  let eHom : Proj (𝒜mv k (n + 1)) ⟶ Proj (𝒜sym k (n + 1)) :=
    Proj.map (symToMvGraded k (n + 1)) hφ
  have heHom : e.hom = eHom := Proj.mapIso_hom _ _ hfg hgf
  have _ : IsIso eHom := by rw [← heHom]; infer_instance
  have _ : eHom.IsOver (Spec (.of k)) :=
    ⟨by
      change Proj.map (symToMvGraded k (n + 1)) hφ ≫ TauCeti.SymmetricAlgebra.projToSpec k _ =
        Proj.toSpecCoeff _
      rw [← Proj.toSpecCoeff_homogeneousSubmodule]
      exact Proj.map_toSpecCoeff _ (symToMvGraded k (n + 1)) hφ fun r ↦ Subtype.ext <| by
        rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
          SetLike.GradeZero.coe_algebraMap]
        exact (SymmetricAlgebra.equivMvPolynomial b).commutes r⟩
  let pullIso (t : ℤ) : (Scheme.Modules.pullback eHom).obj
      (Proj.twistingSheaf (𝒜sym k (n + 1)) t) ≅ Proj.twistingSheaf (𝒜mv k (n + 1)) t :=
    asIso (Proj.pullbackTwistingSheafMap (symToMvGraded k (n + 1)) hφ t)
  exact @eq_zero_of_iso_cohomologyMap_eq_zero k _ _ _ _ _ eHom _ _
    (Proj.twistingSheaf (𝒜sym k (n + 1)) m)
    (Proj.twistingSheaf (𝒜sym k (n + 1)) (-(n + 2 : ℤ)))
    (Proj.isQuasicoherent_twistingSheaf (𝒜sym k (n + 1)) m)
    (Proj.isQuasicoherent_twistingSheaf (𝒜sym k (n + 1)) (-(n + 2 : ℤ)))
    (Proj.twistingSheaf (𝒜mv k (n + 1)) m)
    (Proj.twistingSheaf (𝒜mv k (n + 1)) (-(n + 2 : ℤ)))
    (pullIso m) (pullIso (-(n + 2 : ℤ))) (n + 1) f hf
    (eq_zero_of_cohomologyMap_top_eq_zero_mv k (n + 1) m)

end CoordinateHyperplaneInduction

end AlgebraicGeometry

end
