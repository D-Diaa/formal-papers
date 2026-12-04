/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import PaperLib.AlgebraicTopology.EilenbergMacLane.DoldKanModel
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BisimplicialEilenbergZilber
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreClassFG
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.AlgebraicTopology.Singular.Basic

import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import PaperLib.AlgebraicTopology.SimplicialSet.SingularHomologyBridge
import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationEquiv
import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex
import TauCeti.Algebra.Homology.SpectralSequence.SerreClass
import TauCeti.Algebra.Homology.TotalComplex.Homotopy
import TauCeti.AlgebraicTopology.DoldKan.HomotopyGroups
import TauCeti.AlgebraicTopology.Homotopy.SingularSet
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.MooreComplex
import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero

/-!
# Abelian Simplicial Bar Delooping and Inductive Homology Finiteness for `K(A, m)`

Applies the generalized Eilenberg--Zilber theorem (`BisimplicialEilenbergZilber`) to the abelian
simplicial bar construction `barBisimp` to propagate integral homology finite generation from
`K(A, m)` to `K(A, m + 1)`:

* `barBisimp`: for a simplicial `ℤ`-module `G`, defines the bisimplicial `ℤ`-module
  `barBisimp G := Γ(G[1])` via the abelian Dold--Kan functor in `SimplicialObject (ModuleCat ℤ)`.
* `isEilenbergMacLaneSpace_barBisimp_diag`: proves that when `G = Γ(A[m])` (`m ≥ 1`), the
  geometric realization `|diag (barBisimp G)|` is an Eilenberg--Mac Lane space of type
  `K(Multiplicative A, m + 1)`.
* `isFinitelyGeneratedMod_singularHomology_barBisimp_diag`: applies generalized Eilenberg--Zilber
  and the first-quadrant column-filtration spectral sequence to the free-chain bisimplicial
  `ℤ`-module of `barBisimp G` to prove that if every `K(B, m)` for finitely generated `B` has
  finitely generated integral singular homology in every degree, then so does
  `|diag (barBisimp G)|`.

## References

* A. Dold and D. Puppe, *Homologie nicht-additiver Funktoren. Anwendungen*, Ann. Inst. Fourier 11
  (1961), 201–312, Section 2.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294, Chapter II.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreClassFG
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BisimplicialEilenbergZilber
open scoped Simplicial Topology Topology.Homotopy

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarDeloopingHomology

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

private abbrev R₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-! ### 1. Abelian Simplicial Bar Construction `barBisimp` and `K(A, m + 1)` Delooping -/

/-- The abelian simplicial bar bisimplicial `ℤ`-module `Γ(G[1])` of a simplicial `ℤ`-module `G`,
constructed via the Dold--Kan functor inside the abelian category
`SimplicialObject (ModuleCat.{0} ℤ)` (`\label{def:ph-bar-bisimp}`). -/
def barBisimp (G : SimplicialObject (ModuleCat.{0} ℤ)) :
    SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)) :=
  Idempotents.DoldKan.Γ.obj
    ((HomologicalComplex.single (SimplicialObject (ModuleCat.{0} ℤ))
      (ComplexShape.down ℕ) 1).obj G)

/-- Push a chain homotopy equivalence of `ℕ`-indexed chain complexes forward along an additive
functor. -/
private def mapHomotopyEquiv {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {K L : ChainComplex C ℕ} (e : HomotopyEquiv K L) :
    HomotopyEquiv ((F.mapHomologicalComplex _).obj K) ((F.mapHomologicalComplex _).obj L) where
  hom := (F.mapHomologicalComplex _).map e.hom
  inv := (F.mapHomologicalComplex _).map e.inv
  homotopyHomInvId :=
    { hom := fun i j ↦ F.map (e.homotopyHomInvId.hom i j)
      zero := fun i j h ↦ by rw [e.homotopyHomInvId.zero i j h, F.map_zero]
      comm := fun i ↦ by
        have h := congrArg F.map (e.homotopyHomInvId.comm i)
        simp only [Functor.map_add, HomologicalComplex.comp_f, HomologicalComplex.id_f,
          Functor.mapHomologicalComplex_map_f] at h ⊢
        rw [← F.map_comp, h]
        cases i with
        | zero =>
          rw [_root_.dNext_eq_zero _ 0 (by simp), _root_.dNext_eq_zero _ 0 (by simp), F.map_zero,
            _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
            _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
            F.map_comp, Functor.mapHomologicalComplex_obj_d, F.map_id]
          rfl
        | succ m =>
          rw [_root_.dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
            _root_.dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
            _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl),
            _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl),
            F.map_comp, F.map_comp, Functor.mapHomologicalComplex_obj_d,
            Functor.mapHomologicalComplex_obj_d, F.map_id]
          rfl }
  homotopyInvHomId :=
    { hom := fun i j ↦ F.map (e.homotopyInvHomId.hom i j)
      zero := fun i j h ↦ by rw [e.homotopyInvHomId.zero i j h, F.map_zero]
      comm := fun i ↦ by
        have h := congrArg F.map (e.homotopyInvHomId.comm i)
        simp only [Functor.map_add, HomologicalComplex.comp_f, HomologicalComplex.id_f,
          Functor.mapHomologicalComplex_map_f] at h ⊢
        rw [← F.map_comp, h]
        cases i with
        | zero =>
          rw [_root_.dNext_eq_zero _ 0 (by simp), _root_.dNext_eq_zero _ 0 (by simp), F.map_zero,
            _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
            _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
            F.map_comp, Functor.mapHomologicalComplex_obj_d, F.map_id]
          rfl
        | succ m =>
          rw [_root_.dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
            _root_.dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
            _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl),
            _root_.prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl),
            F.map_comp, F.map_comp, Functor.mapHomologicalComplex_obj_d,
            Functor.mapHomologicalComplex_obj_d, F.map_id]
          rfl }

/-- The total complex of a first-quadrant bicomplex concentrated in column `1` with value `E` is
isomorphic to `E` shifted up by one degree (`E.extend (embeddingDownNatAdd 1)`). -/
private def totalSingleOneIsoExtend (E : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    (HomologicalComplex₂.total
      ((HomologicalComplex.single (ChainComplex (ModuleCat.{0} ℤ) ℕ)
        (ComplexShape.down ℕ) 1).obj E :
        HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
      (ComplexShape.down ℕ)) ≅
      E.extend (ComplexShape.embeddingDownNatAdd 1) := by
  let S : HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
    (HomologicalComplex.single (ChainComplex (ModuleCat.{0} ℤ) ℕ)
      (ComplexShape.down ℕ) 1).obj E
  let selfIso : S.X 1 ≅ E := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 E
  have hzero : ∀ p : ℕ, p ≠ 1 → ∀ q : ℕ, IsZero ((S.X p).X q) := fun p hp q ↦
    (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).map_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 1 E p hp)
  let fwd : HomologicalComplex₂.total S (ComplexShape.down ℕ) ⟶
      E.extend (ComplexShape.embeddingDownNatAdd 1) :=
    { f := fun n ↦ HomologicalComplex₂.totalDesc S fun p q h ↦
        if hp : p = 1 then
          (-1 : ℤ) ^ q •
            ((S.XIsoOfEq hp).hom.f q ≫ selfIso.hom.f q ≫
              (E.extendXIso (ComplexShape.embeddingDownNatAdd 1)
                (show (ComplexShape.embeddingDownNatAdd 1).f q = n by
                  simp at h ⊢
                  omega)).inv)
        else 0
      comm' := by
        rintro _ n rfl
        refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
        by_cases hp : p = 1
        · subst hp
          have hq : q = n := by
            simp at h
            omega
          subst hq
          rw [HomologicalComplex₂.ι_totalDesc_assoc, dite_eq_left rfl,
            HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
            HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc]
          have hd1 : HomologicalComplex₂.d₁ S (ComplexShape.down ℕ) 1 q q = 0 := by
            rw [HomologicalComplex₂.d₁_eq S _ (ComplexShape.down_mk 1 0 rfl) q q (by simp),
              (hzero 0 (by omega) q).eq_of_tgt ((S.d 1 0).f q) 0, zero_comp, smul_zero]
          rw [hd1, zero_comp, zero_add]
          rcases q with _ | m
          · rw [HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), zero_comp]
            have hz0 : IsZero ((E.extend (ComplexShape.embeddingDownNatAdd 1)).X 0) :=
              E.isZero_extend_X (ComplexShape.embeddingDownNatAdd 1) 0 (fun _ ↦ by simp)
            exact (hz0.eq_of_tgt _ _).symm
          · rw [HomologicalComplex₂.d₂_eq S _ 1 (ComplexShape.down_mk (m + 1) m rfl) (m + 1)
              (by
                simp
                omega)]
            simp only [ComplexShape.ε₂_def, ComplexShape.ε_down_ℕ, Units.smul_def,
              Units.val_neg, Units.val_one, pow_one, neg_one_zsmul, Preadditive.neg_comp,
              Category.assoc, HomologicalComplex₂.ι_totalDesc, ↓reduceDIte,
              HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, HomologicalComplex.id_f,
              Category.id_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
            rw [E.extend_d_eq (ComplexShape.embeddingDownNatAdd 1)
                (ComplexShape.embeddingDownNatAdd_f 1 (m + 1))
                (ComplexShape.embeddingDownNatAdd_f 1 m),
              Iso.inv_hom_id_assoc, ← selfIso.hom.comm_assoc (m + 1) m,
              pow_succ (-1 : ℤ) m, mul_neg_one, neg_smul]
        · exact (hzero p hp q).eq_of_src _ _ }
  have hiso : ∀ n : ℕ, IsIso (fwd.f n) := fun n ↦ by
    rcases n with _ | q
    · have hz1 : IsZero ((HomologicalComplex₂.total S (ComplexShape.down ℕ)).X 0) := by
        rw [IsZero.iff_id_eq_zero]
        refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
        have hp0 : p = 0 := by
          simp at h
          omega
        subst hp0
        exact (hzero 0 (by omega) q).eq_of_src _ _
      have hz2 : IsZero ((E.extend (ComplexShape.embeddingDownNatAdd 1)).X 0) :=
        E.isZero_extend_X (ComplexShape.embeddingDownNatAdd 1) 0 (fun _ ↦ by simp)
      exact ⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩
    · let inv_q : (E.extend (ComplexShape.embeddingDownNatAdd 1)).X (q + 1) ⟶
          (HomologicalComplex₂.total S (ComplexShape.down ℕ)).X (q + 1) :=
        (-1 : ℤ) ^ q • ((E.extendXIso (ComplexShape.embeddingDownNatAdd 1)
            (ComplexShape.embeddingDownNatAdd_f 1 q)).hom ≫
          selfIso.inv.f q ≫
            HomologicalComplex₂.ιTotal S (ComplexShape.down ℕ) 1 q (q + 1) (by
              simp
              omega))
      refine ⟨inv_q, ?_, ?_⟩
      · refine HomologicalComplex₂.total.hom_ext _ fun p r h ↦ ?_
        by_cases hp : p = 1
        · subst hp
          have hr : r = q := by
            simp at h
            omega
          subst hr
          dsimp only [fwd, inv_q]
          rw [HomologicalComplex₂.ι_totalDesc_assoc, dite_eq_left rfl,
            HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, HomologicalComplex.id_f,
            Category.id_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
            ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, Category.assoc,
            Iso.inv_hom_id_assoc, ← HomologicalComplex.comp_f_assoc, Iso.hom_inv_id,
            HomologicalComplex.id_f, Category.id_comp, Category.comp_id]
        · exact (hzero p hp r).eq_of_src _ _
      · dsimp only [fwd, inv_q]
        rw [Preadditive.zsmul_comp, Category.assoc, Category.assoc,
          HomologicalComplex₂.ι_totalDesc, dite_eq_left rfl, HomologicalComplex.XIsoOfEq_rfl,
          Iso.refl_hom, HomologicalComplex.id_f, Category.id_comp, Preadditive.comp_zsmul,
          Preadditive.comp_zsmul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          one_smul, ← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id, HomologicalComplex.id_f,
          Category.id_comp, Iso.hom_inv_id]
  have : IsIso fwd := HomologicalComplex.Hom.isIso_of_components fwd
  exact asIso fwd

/-- Chain homotopy equivalence between `C_alt(diag (barBisimp G))` and `C_alt(G)` shifted up by 1.
-/
private def barBisimpDiagHomotopyEquiv (G : SimplicialObject (ModuleCat.{0} ℤ)) :
    HomotopyEquiv
      ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
        ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj (barBisimp G)))
      (((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj G).extend
        (ComplexShape.embeddingDownNatAdd 1)) := by
  let 𝒜 := SimplicialObject (ModuleCat.{0} ℤ)
  let S₁ : ChainComplex 𝒜 ℕ := (HomologicalComplex.single 𝒜 (ComplexShape.down ℕ) 1).obj G
  let e₁ : HomotopyEquiv ((alternatingFaceMapComplex 𝒜).obj (barBisimp G)) S₁ :=
    (AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := barBisimp G)).symm.trans
      (HomotopyEquiv.ofIso (Abelian.DoldKan.equivalence.counitIso.app S₁))
  let F := alternatingFaceMapComplex (ModuleCat.{0} ℤ)
  let e₂ : HomotopyEquiv ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj (barBisimp G))
      ((HomologicalComplex.single (ChainComplex (ModuleCat.{0} ℤ) ℕ)
        (ComplexShape.down ℕ) 1).obj (F.obj G)) :=
    (mapHomotopyEquiv F e₁).trans
      (HomotopyEquiv.ofIso
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 1).app G))
  exact (diagEilenbergZilberHomotopyEquiv (barBisimp G)).trans
    ((e₂.totalMap (ComplexShape.down ℕ)).trans
      (HomotopyEquiv.ofIso (totalSingleOneIsoExtend (F.obj G))))

private theorem sSetTopAdj_unit_app_zero (X : SSet.{0}) (x : X _⦋0⦌) :
    (sSetTopAdj.unit.app X).app (op ⦋0⦌) x =
      TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x) := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  let v₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have h0 : TopCat.toSSetObj₀Equiv
      ((sSetTopAdj.unit.app (Δ[0] : SSet.{0})).app (op ⦋0⦌) v₀) =
      SSet.toTopPoint v₀ := Subsingleton.elim _ _
  let f : (Δ[0] : SSet.{0}) ⟶ X := SSet.yonedaEquiv.symm x
  have hfx : f.app (op ⦋0⦌) v₀ = x := by
    have : f.app (op ⦋0⦌) v₀ = SSet.yonedaEquiv f := rfl
    rw [this, Equiv.apply_symm_apply]
  have hnat : (sSetTopAdj.unit.app X).app (op ⦋0⦌) (f.app (op ⦋0⦌) v₀) =
      (TopCat.toSSet.map (SSet.toTop.map f)).app (op ⦋0⦌)
        ((sSetTopAdj.unit.app (Δ[0] : SSet.{0})).app (op ⦋0⦌) v₀) :=
    congrFun (congrArg (fun η ↦ η.app (op ⦋0⦌)) (sSetTopAdj.unit.naturality f)) v₀
  rw [← hfx, hnat, TauCeti.TopCat.toSSetObj₀Equiv_toSSet_map_app, h0,
    SSet.toTop_map_toTopPoint]

private def sSetTopAdjUnitPiMulEquiv (K : SSet.{0}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (n : ℕ) :
    SSet.KanComplex.π (n + 1) K x ≃*
      SSet.KanComplex.π (n + 1) (TopCat.toSSet.obj |K|)
        (TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x)) := by
  let ηK : K ⟶ TopCat.toSSet.obj |K| := sSetTopAdj.unit.app K
  have : SSet.IsWeakHomotopyEquivalence ηK := SSet.isWeakHomotopyEquivalence_sSetTopAdj_unit K
  have hbij := (SSet.bijective_π_of_isWeakHomotopyEquivalence ηK).2 n x
  have heq : ηK.app (op ⦋0⦌) x = TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x) :=
    sSetTopAdj_unit_app_zero K x
  refine MulEquiv.ofBijective (SSet.KanComplex.π.mapHom ηK heq) ?_
  have hbij' : Function.Bijective (SSet.KanComplex.π.map (n := n + 1) ηK heq) := by
    have : ∀ {y₁ y₂ : (TopCat.toSSet.obj |K|) _⦋0⦌} (h₁ : ηK.app (op ⦋0⦌) x = y₁)
        (hy : y₁ = y₂), Function.Bijective (SSet.KanComplex.π.map (n := n + 1) ηK h₁) →
        Function.Bijective (SSet.KanComplex.π.map (n := n + 1) ηK (h₁.trans hy)) := by
      intro y₁ y₂ h₁ hy hf
      subst hy
      exact hf
    exact this rfl heq hbij
  simpa only [show (⇑(SSet.KanComplex.π.mapHom ηK heq)) = SSet.KanComplex.π.map ηK heq from
    funext fun a ↦ SSet.KanComplex.π.mapHom_apply ηK heq a] using hbij'

/-- Abstract Kan-complex Eilenberg--Mac Lane criterion in degree `k + 2`, using
`TopCat.toSSetPiMulEquivHomotopyGroup`. -/
private theorem isEilenbergMacLaneSpace_of_kanComplex {A : Type} [AddCommGroup A] (k : ℕ)
    (DS : SSet.{0}) [SSet.KanComplex DS] (x₀ : DS _⦋0⦌) (h0 : Subsingleton (DS _⦋0⦌))
    (hvanK : ∀ r : ℕ, r ≠ k + 1 → Subsingleton (SSet.KanComplex.π (r + 1) DS x₀))
    (eSSet : SSet.KanComplex.π (k + 2) DS x₀ ≃* Multiplicative A) :
    TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (k + 2) |DS| (SSet.toTopPoint x₀) := by
  have hpc : PathConnectedSpace |DS| := by
    have hπ₀ : Subsingleton (SSet.π₀ DS) := ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
      rw [Subsingleton.elim x y]⟩
    have hZ : Subsingleton (ZerothHomotopy |DS|) :=
      (SSet.π₀EquivZerothHomotopy DS).symm.injective.subsingleton
    exact pathConnectedSpace_iff_zerothHomotopy.2 ⟨⟨ZerothHomotopy.mk (SSet.toTopPoint x₀)⟩, hZ⟩
  have hvan : ∀ n, n ≠ 0 → n ≠ k + 2 → Subsingleton (π_ n |DS| (SSet.toTopPoint x₀)) := by
    intro n hn0 hnk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hsub_kan : Subsingleton (SSet.KanComplex.π (r + 1) DS x₀) := hvanK r (by omega)
    have hsub_sing : Subsingleton (SSet.KanComplex.π (r + 1) (TopCat.toSSet.obj |DS|)
        (TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint x₀))) :=
      (sSetTopAdjUnitPiMulEquiv DS x₀ r).symm.toEquiv.subsingleton
    exact (TopCat.toSSetPiEquivHomotopyGroup (TopCat.of |DS|)
      (SSet.toTopPoint x₀) r).symm.subsingleton
  exact TauCeti.isEilenbergMacLaneSpace_iff.2
    ⟨hpc, hvan,
      ⟨(TopCat.toSSetPiMulEquivHomotopyGroup (TopCat.of |DS|) (SSet.toTopPoint x₀) k).symm.trans
        ((sSetTopAdjUnitPiMulEquiv DS x₀ (k + 1)).symm.trans eSSet)⟩⟩

/-- For any abelian group `A` and `m ≥ 1`, let `G := Γ(A[m])`. Then the geometric realization of
`diag (barBisimp G)` is an Eilenberg--Mac Lane space of type `K(Multiplicative A, m + 1)`
(`\label{thm:ph-bar-eml}`). -/
theorem isEilenbergMacLaneSpace_barBisimp_diag (A : Type) [AddCommGroup A] (m : ℕ) [NeZero m] :
    let G : SimplicialObject (ModuleCat.{0} ℤ) :=
      Idempotents.DoldKan.Γ.obj
        (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m)
    let D : SimplicialObject (ModuleCat.{0} ℤ) :=
      (SimplicialObject.diag (ModuleCat.{0} ℤ)).obj (barBisimp G)
    TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (m + 1)
      |(D ⋙ forget (ModuleCat.{0} ℤ))|
      (SSet.toTopPoint (0 : D _⦋0⦌)) := by
  intro G D
  let K : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
    AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m
  let eG : HomotopyEquiv ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj G) K :=
    (AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := G)).symm.trans (HomotopyEquiv.ofIso (Abelian.DoldKan.equivalence.counitIso.app K))
  have hHsucc : ∀ r : ℕ,
      ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj D).homology (r + 1) ≅ K.homology r :=
    fun r ↦
      ((barBisimpDiagHomotopyEquiv G).toHomologyIso (r + 1)) ≪≫
        (((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj G).extendHomologyIso
          (ComplexShape.embeddingDownNatAdd 1) (ComplexShape.embeddingDownNatAdd_f 1 r)) ≪≫
        (eG.toHomologyIso r)
  let DS : SSet.{0} := D ⋙ forget (ModuleCat.{0} ℤ)
  have : SSet.KanComplex DS := SimplicialObject.kanComplex_comp_forget_moduleCat D
  let x₀ : DS _⦋0⦌ := (0 : D _⦋0⦌)
  -- 1. `D _⦋0⦌` is trivial because `(barBisimp G) _⦋0⦌ = Γ(G[1])_0 = 0`.
  have h0 : Subsingleton (DS _⦋0⦌) := by
    let S₁ := (HomologicalComplex.single (SimplicialObject (ModuleCat.{0} ℤ))
      (ComplexShape.down ℕ) 1).obj G
    have hidB : 𝟙 ((barBisimp G).obj (op ⦋0⦌)) = 0 := by
      apply (AlgebraicTopology.DoldKan.Γ₀.splitting S₁).hom_ext'
      intro I
      have hlen : I.1.unop.len = 0 := Nat.eq_zero_of_le_zero (SimplexCategory.len_le_of_epi I.e)
      have hz : IsZero ((AlgebraicTopology.DoldKan.Γ₀.splitting S₁).N I.1.unop.len) := by
        change IsZero (S₁.X I.1.unop.len)
        rw [hlen]
        exact HomologicalComplex.isZero_single_obj_X _ 1 G 0 (by omega)
      exact hz.eq_of_src _ _
    have hidD : 𝟙 (D _⦋0⦌) = 0 := congrArg (fun η ↦ η.app (op ⦋0⦌)) hidB
    refine ⟨fun a b ↦ ?_⟩
    let a' : D _⦋0⦌ := a
    let b' : D _⦋0⦌ := b
    have ha : a' = 0 := (ModuleCat.id_apply _ a').symm.trans
      (congrArg (fun f : D _⦋0⦌ ⟶ D _⦋0⦌ ↦ f a') hidD)
    have hb : b' = 0 := (ModuleCat.id_apply _ b').symm.trans
      (congrArg (fun f : D _⦋0⦌ ⟶ D _⦋0⦌ ↦ f b') hidD)
    exact ha.trans hb.symm
  -- 2. Vanishing of `π_{r+1}(DS, x₀)` for `r ≠ m`.
  have hvanK : ∀ r : ℕ, r ≠ m → Subsingleton (SSet.KanComplex.π (r + 1) DS x₀) := by
    intro r hrm
    have hzK : IsZero (K.homology r) :=
      HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) m
        (ModuleCat.of ℤ (Additive (Multiplicative A))) r hrm
    have hzD : IsZero (((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj D).homology (r + 1)) :=
      hzK.of_iso (hHsucc r)
    have hsubH : Subsingleton
        (((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj D).homology (r + 1)) :=
      ⟨fun a b ↦ by
        let H := ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj D).homology (r + 1)
        have ha : a = 0 := (ModuleCat.id_apply _ a).symm.trans
          (congrArg (fun f : H ⟶ H ↦ f a) (hzD.eq_of_src (𝟙 H) 0))
        have hb : b = 0 := (ModuleCat.id_apply _ b).symm.trans
          (congrArg (fun f : H ⟶ H ↦ f b) (hzD.eq_of_src (𝟙 H) 0))
        exact ha.trans hb.symm⟩
    have hsub_add : Subsingleton (Additive (SSet.KanComplex.π (r + 1) DS x₀)) :=
      (SimplicialObject.piAddEquivAlternatingFaceMapComplexHomology D r).toEquiv.subsingleton
    exact Additive.ofMul.subsingleton_congr.1 hsub_add
  -- 3. `π_{m+1}(DS, x₀) ≃* Multiplicative A`.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  let e₁ := SimplicialObject.piAddEquivAlternatingFaceMapComplexHomology D (k + 1)
  let isoA : ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj D).homology (k + 2) ≅
      ModuleCat.of ℤ (Additive (Multiplicative A)) :=
    (hHsucc (k + 1)) ≪≫ HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) (k + 1)
      (ModuleCat.of ℤ (Additive (Multiplicative A)))
  exact isEilenbergMacLaneSpace_of_kanComplex k DS x₀ h0 hvanK
    (MulEquiv.toAdditive.symm (e₁.trans isoA.toLinearEquiv.toAddEquiv))

/-! ### 2. Inductive Homology Finite Generation via Column-Filtration Spectral Sequence -/

/-- The free-`ℤ`-module functor `ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ` sending `M` to `ℤ[M]`. -/
private def freeIntFunctor : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  forget (ModuleCat.{0} ℤ) ⋙ sigmaConst.obj R₀

/-- Applying `freeIntFunctor` levelwise to a bisimplicial `ℤ`-module `Y` produces a bisimplicial
`ℤ`-module whose diagonal alternating face map complex is `C(diag Y; ℤ)` and whose `p`-th column
is `C(Y_p; ℤ)`. -/
private def freeChainsBisimp (Y : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))) :
    SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)) :=
  ((SimplicialObject.whiskering _ _).obj
    ((SimplicialObject.whiskering _ _).obj freeIntFunctor)).obj Y

/-- The alternating face map complex of the diagonal of `freeChainsBisimp Y` is isomorphic to the
simplicial chain complex of `diag Y ⋙ forget`. -/
private def diagFreeChainsBisimpIso (Y : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ))) :
    (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
        ((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj (freeChainsBisimp Y)) ≅
      SSet.chainComplex
        (((SimplicialObject.diag (ModuleCat.{0} ℤ)).obj Y) ⋙ forget (ModuleCat.{0} ℤ)) R₀ :=
  (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).mapIso <|
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {i j} f ↦ by
      change (freeIntFunctor.map ((Y.map f).app i) ≫ freeIntFunctor.map ((Y.obj j).map f)) ≫
          𝟙 _ =
        𝟙 _ ≫ freeIntFunctor.map (((Y.map f).app i) ≫ ((Y.obj j).map f))
      rw [Category.comp_id, Category.id_comp, ← freeIntFunctor.map_comp]

/-- The `p`-th column of `doubleComplex (freeChainsBisimp Y)` is isomorphic to the simplicial
chain complex of `Y _⦋p⦌ ⋙ forget`. -/
private def colFreeChainsBisimpIso (Y : SimplicialObject (SimplicialObject (ModuleCat.{0} ℤ)))
    (p : ℕ) :
    ((SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj (freeChainsBisimp Y)).X p ≅
      SSet.chainComplex ((Y _⦋p⦌) ⋙ forget (ModuleCat.{0} ℤ)) R₀ :=
  Iso.refl _

/-- Each degree-`p` slice `(barBisimp (Γ(A[m]))) _⦋p⦌` is isomorphic to `Γ(B_p[m])` for a finitely
generated abelian group `B_p` (a finite coproduct of copies of `A`). -/
private theorem exists_fg_barBisimp_col_iso (A : Type) [AddCommGroup A] (hA : AddGroup.FG A)
    (m p : ℕ) :
    let G : SimplicialObject (ModuleCat.{0} ℤ) :=
      Idempotents.DoldKan.Γ.obj
        (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m)
    ∃ (B : Type) (_ : AddCommGroup B), AddGroup.FG B ∧
      Nonempty ((barBisimp G) _⦋p⦌ ≅
        Idempotents.DoldKan.Γ.obj
          (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative B) m)) := by
  intro G
  let ι := SimplicialObject.Splitting.IndexSet (op ⦋p⦌)
  let F : ι → ModuleCat.{0} ℤ := fun I ↦
    if I.1.unop.len = 1 then ModuleCat.of ℤ (Additive (Multiplicative A))
    else ModuleCat.of ℤ PUnit
  have hF_fg : ∀ I : ι, isFinitelyGeneratedMod (F I) := fun I ↦ by
    dsimp only [F]
    split_ifs
    · exact (prop_isFinitelyGeneratedMod_iff_addGroupFG _).2 hA
    · exact isFinitelyGeneratedMod.prop_of_isZero (ModuleCat.isZero_of_subsingleton _)
  let M : ModuleCat.{0} ℤ := ∐ F
  have hM_fg : AddGroup.FG M :=
    (prop_isFinitelyGeneratedMod_iff_addGroupFG M).1 (isFinitelyGeneratedMod_sigma F hF_fg)
  refine ⟨M, M.isAddCommGroup, hM_fg, ?_⟩
  let Φ : ModuleCat.{0} ℤ ⥤ SimplicialObject (ModuleCat.{0} ℤ) :=
    HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) m ⋙ Idempotents.DoldKan.Γ
  have : (Idempotents.DoldKan.Γ (C := ModuleCat.{0} ℤ)).IsEquivalence :=
    (Abelian.DoldKan.equivalence (A := ModuleCat.{0} ℤ)).isEquivalence_inverse
  have : (Idempotents.DoldKan.Γ (C := ModuleCat.{0} ℤ)).Additive :=
    Functor.additive_of_preserves_binary_products _
  have : Φ.Additive := inferInstance
  have : PreservesFiniteCoproducts Φ := Functor.preservesFiniteCoproductsOfAdditive Φ
  let _ : Fintype ι := Fintype.ofFinite ι
  have : PreservesColimitsOfShape (Discrete (Fin (Fintype.card ι))) Φ :=
    PreservesFiniteCoproducts.preserves (Fintype.card ι)
  have : PreservesColimitsOfShape (Discrete ι) Φ :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence (Fintype.equivFin ι).symm) Φ
  have hpres : PreservesColimit (Discrete.functor F) Φ := inferInstance
  let sumIso : ∀ I : ι,
      AlgebraicTopology.DoldKan.Γ₀.Obj.summand
        ((HomologicalComplex.single (SimplicialObject (ModuleCat.{0} ℤ))
          (ComplexShape.down ℕ) 1).obj G) (op ⦋p⦌) I ≅ Φ.obj (F I) := fun I ↦ by
    dsimp only [AlgebraicTopology.DoldKan.Γ₀.Obj.summand, F]
    split_ifs with hI
    · exact (HomologicalComplex.XIsoOfEq _ hI) ≪≫
        HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 G
    · exact IsZero.iso
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 1 G _ hI)
        (Φ.map_isZero (ModuleCat.isZero_of_subsingleton _))
  let natIso : Discrete.functor (fun I : ι ↦ AlgebraicTopology.DoldKan.Γ₀.Obj.summand
        ((HomologicalComplex.single (SimplicialObject (ModuleCat.{0} ℤ))
          (ComplexShape.down ℕ) 1).obj G) (op ⦋p⦌) I) ≅
      Discrete.functor F ⋙ Φ :=
    Discrete.natIso fun I ↦ sumIso I.as
  let eColim : (barBisimp G) _⦋p⦌ ≅ Φ.obj M :=
    (HasColimit.isoOfNatIso natIso) ≪≫ (preservesColimitIso Φ (Discrete.functor F)).symm
  let eMod : M ≅ ModuleCat.of ℤ (Additive (Multiplicative M)) :=
    { hom := ModuleCat.ofHom
        { toFun := fun x ↦ Additive.ofMul (Multiplicative.ofAdd x)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun k x ↦ by
            have hm : M.isModule = AddCommGroup.toIntModule M := Subsingleton.elim _ _
            change Additive.ofMul (Multiplicative.ofAdd (M.isModule.smul k x)) =
              k • Additive.ofMul (Multiplicative.ofAdd x)
            rw [hm]
            rfl }
      inv := ModuleCat.ofHom
        { toFun := fun x ↦ Multiplicative.toAdd (Additive.toMul x)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun k x ↦ by
            have hm : M.isModule = AddCommGroup.toIntModule M := Subsingleton.elim _ _
            change Multiplicative.toAdd (Additive.toMul (k • x)) =
              M.isModule.smul k (Multiplicative.toAdd (Additive.toMul x))
            rw [hm]
            rfl }
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
      inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
  exact ⟨eColim ≪≫ Φ.mapIso eMod⟩

/-- **Inductive Homology Finite Generation Step (`m → m + 1`)** (`\label{thm:ph-bar-fg-step}`):
assuming every Eilenberg--Mac Lane space `K(B, m)` for finitely generated `B` has finitely
generated integral singular homology in every degree, the realization `|diag (barBisimp (Γ(A[m])))|`
(a model of `K(A, m + 1)`) has finitely generated integral singular homology in every degree. -/
theorem isFinitelyGeneratedMod_singularHomology_barBisimp_diag
    (A : Type) [AddCommGroup A] (hA : AddGroup.FG A) (m : ℕ) [NeZero m]
    (hIH : ∀ (B : Type) [AddCommGroup B], AddGroup.FG B →
      ∀ (Y : TopCat.{0}) (y : Y),
        TauCeti.IsEilenbergMacLaneSpace (Multiplicative B) m Y y →
        ∀ q : ℕ, isFinitelyGeneratedMod
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj Y)) :
    let G : SimplicialObject (ModuleCat.{0} ℤ) :=
      Idempotents.DoldKan.Γ.obj
        (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) m)
    let D : SimplicialObject (ModuleCat.{0} ℤ) :=
      (SimplicialObject.diag (ModuleCat.{0} ℤ)).obj (barBisimp G)
    ∀ n : ℕ, isFinitelyGeneratedMod
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of |(D ⋙ forget (ModuleCat.{0} ℤ))|)) := by
  intro G D n
  let Y := freeChainsBisimp (barBisimp G)
  let K := (SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj Y
  -- Step 1: Every column `K.X p` has finitely generated homology in every degree `k`.
  have hcol : ∀ p k : ℕ, isFinitelyGeneratedMod ((K.X p).homology k) := by
    intro p k
    obtain ⟨B, _, hB, ⟨iso_p⟩⟩ := exists_fg_barBisimp_col_iso A hA m p
    let isoSSet : ((barBisimp G) _⦋p⦌ ⋙ forget (ModuleCat.{0} ℤ)) ≅
        AlgebraicTopology.EilenbergMacLane.doldKanSSet (Multiplicative B) m :=
      Functor.isoWhiskerRight iso_p (forget (ModuleCat.{0} ℤ))
    let isoTop : TopCat.of |((barBisimp G) _⦋p⦌ ⋙ forget (ModuleCat.{0} ℤ))| ≅
        TopCat.of (AlgebraicTopology.EilenbergMacLane.doldKanSpace (Multiplicative B) m) :=
      (SSet.toTop.mapIso isoSSet) ≪≫
        (TopCat.isoOfHomeo
          (AlgebraicTopology.EilenbergMacLane.doldKanSpaceHomeomorph (Multiplicative B) m)).symm
    have hB_hom : isFinitelyGeneratedMod
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj R₀).obj
          (TopCat.of (AlgebraicTopology.EilenbergMacLane.doldKanSpace (Multiplicative B) m))) :=
      hIH B hB (TopCat.of (AlgebraicTopology.EilenbergMacLane.doldKanSpace (Multiplicative B) m))
        (AlgebraicTopology.EilenbergMacLane.doldKanBasepoint (Multiplicative B) m)
        (AlgebraicTopology.EilenbergMacLane.isEilenbergMacLaneSpace_doldKanSpace
          (Multiplicative B) m) k
    have hColIso : (K.X p).homology k ≅
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj R₀).obj
          (TopCat.of (AlgebraicTopology.EilenbergMacLane.doldKanSpace (Multiplicative B) m)) :=
      HomologicalComplex.homologyMapIso (colFreeChainsBisimpIso (barBisimp G) p) k ≪≫
        SSet.homologyToTopSingularHomologyIso _ R₀ k ≪≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj R₀).mapIso isoTop
    exact isFinitelyGeneratedMod.prop_of_iso hColIso.symm hB_hom
  -- Step 2: Every entry on page `2` of the column-filtration spectral sequence is FG.
  have hpage2 : ∀ pq : ℤ × ℤ,
      isFinitelyGeneratedMod ((K.columnFiltrationSpectralSequence.page 2).X pq) := by
    rintro ⟨a, b⟩
    by_cases hb : b < 0
    · exact isFinitelyGeneratedMod.prop_of_isZero
        (K.flip.isZero_rowFiltrationSpectralSequence_page_two_X_of_neg a b hb)
    · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hb)
      by_cases ha : 0 < a + 2 * (p : ℤ)
      · exact isFinitelyGeneratedMod.prop_of_isZero
          (K.flip.isZero_rowFiltrationSpectralSequence_page_two_X_of_pos a p ha)
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(a + 2 * (p : ℤ)) by omega)
        have ha_eq : a = -(k : ℤ) - 2 * p := by omega
        subst ha_eq
        exact isFinitelyGeneratedMod.prop_of_iso
          (K.columnFiltrationSpectralSequenceFirstPageXIso p k).symm (hcol p k)
  -- Step 3: Every `EInfty` graded piece in total degree `-n` is FG, so `H_n(Tot K)` is FG.
  have hTotFG : isFinitelyGeneratedMod ((K.total (ComplexShape.down ℕ)).homology n) := by
    let Xobj := CochainComplex.spectralObject
      (CochainComplex.filtrationFunctor K.flip.rowFiltration K.flip.monotone_rowFiltration)
    have hAbut : isFinitelyGeneratedMod (Xobj.abutment (-(n : ℤ))) := by
      refine prop_abutment_of_forall_EInfty isFinitelyGeneratedMod Xobj
        (a := 0) (b := (n : ℤ) + 1) (by omega)
        (K.flip.isZero_rowFiltration_abutmentFiltration (-(n : ℤ)))
        (K.flip.isIso_rowFiltration_abutmentFiltrationι ((n : ℤ) + 1) (-(n : ℤ)) (by omega))
        fun q _ hqn ↦ ?_
      let r : ℤ := max 2 (max (q + 2) ((n : ℤ) - q + 3))
      have hr2 : 2 ≤ r := le_max_left _ _
      have hrq : q + 2 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
      have hr3 : 2 < (-(n : ℤ) - q) + 2 * q + r := by
        have : (n : ℤ) - q + 3 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
        omega
      have hpr : isFinitelyGeneratedMod ((K.columnFiltrationSpectralSequence.page r).X
          (-(n : ℤ) - q, q)) :=
        K.columnFiltrationSpectralSequence.prop_page_X_of_le isFinitelyGeneratedMod le_rfl
          (hpage2 (-(n : ℤ) - q, q)) r hr2
      have hiso := K.flip.rowFiltrationSpectralSequencePageXIsoEInfty r hr2 (-(n : ℤ) - q, q)
        hrq hr3
      have hsum : -(n : ℤ) - q + q = -(n : ℤ) := by omega
      rw [hsum] at hiso
      exact isFinitelyGeneratedMod.prop_of_iso hiso hpr
    exact isFinitelyGeneratedMod.prop_of_iso (K.columnFiltrationAbutmentIso n) hAbut
  -- Step 4: Transfer along generalized Eilenberg--Zilber and simplicial-to-singular comparison.
  have hFinalIso : (K.total (ComplexShape.down ℕ)).homology n ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj R₀).obj
        (TopCat.of |(D ⋙ forget (ModuleCat.{0} ℤ))|) :=
    ((diagEilenbergZilberHomotopyEquiv Y).toHomologyIso n).symm ≪≫
      HomologicalComplex.homologyMapIso (diagFreeChainsBisimpIso (barBisimp G)) n ≪≫
      SSet.homologyToTopSingularHomologyIso (D ⋙ forget (ModuleCat.{0} ℤ)) R₀ n
  exact isFinitelyGeneratedMod.prop_of_iso hFinalIso hTotFG

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarDeloopingHomology

end
