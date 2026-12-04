/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreClassFG
public import TauCeti.AlgebraicTopology.Singular.Basic
public import TauCeti.Topology.CWComplex.Abstract.Classical
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.Basic

import Mathlib.CategoryTheory.Functor.OfSequence
import PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead
import PaperLib.AlgebraicTopology.Homotopy.RelativeHurewicz.Theorem
import TauCeti.Algebra.Homology.SpectralSequence.SerreClass
import TauCeti.AlgebraicTopology.Cellular.CellAttachment
import TauCeti.AlgebraicTopology.Cellular.Coproduct
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
import TauCeti.AlgebraicTopology.Homotopy.CellAttachment
import TauCeti.AlgebraicTopology.Homotopy.Relative.Hurewicz
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Fibration.FirstPage
import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
import TauCeti.Topology.Homotopy.MappingCylinder
import TauCeti.Topology.Homotopy.SerreFibration.Exact
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Finite-Type Homological CW Approximation and Serre Fibration Homology Finiteness

Establishes the topological ingredients required to propagate finitely generated integral singular
homology through Serre fibrations with simply connected bases:

1. **Base Change of Serre Fibrations along `n`-Connected Maps (`isNConnected_pullbackSnd`)**:
   if `p : E ⟶ B` is a Serre fibration and `g : B' ⟶ B` is `n`-connected (`1 ≤ n`), then the
   pulled-back projection `B' ×_B E ⟶ E` is `n`-connected.
2. **Serre Spectral Sequence Finiteness over Finite-Type CW Bases
   (`isFinitelyGeneratedMod_singularHomology_of_serreFibration_cw`)**:
   if `p : E ⟶ B` is a Serre fibration over a Hausdorff CW complex `B` with finitely many cells
   in each dimension and every fibre has finitely generated integral homology up to degree `N`,
   then `H_n(E; ℤ)` is finitely generated for all `n ≤ N`.
3. **Finite-Type Homological CW Approximation (`exists_finiteType_cwApprox`)**:
   for every simply connected space `X : TopCat.{0}` whose integral singular homology `H_q(X; ℤ)`
   is finitely generated for all `q ≤ N`, there exists a Hausdorff CW complex `K` with finitely
   many cells in every dimension and an `N`-connected map `g : K ⟶ X` (Hatcher,
   Proposition 4C.1).
4. **Serre Fibration Homology Finiteness over Simply Connected Bases
   (`isFinitelyGeneratedMod_singularHomology_of_serreFibration`)**:
   for any Serre fibration `p : E ⟶ B` over a simply connected base `B : TopCat.{0}` whose base
   and fibres have finitely generated integral singular homology up to degree `N`, `H_n(E; ℤ)` is
   finitely generated for all `n ≤ N`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.C,
  Proposition 4C.1, and Section 5.1.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294, Chapter II.
-/

public noncomputable section

open CategoryTheory Limits Set Topology AlgebraicTopology TauCeti HomotopicalAlgebra
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreClassFG
open scoped Topology Topology.Homotopy unitInterval

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.FiniteTypeCW

private abbrev R₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

private abbrev Hℤ (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj R₀

/-! ### 1. Base Change of Serre Fibrations along `n`-Connected Maps -/

section PullbackNConnected

variable {E B E' B' : TopCat.{0}} {p : E ⟶ B} {p' : E' ⟶ B'} {f : E ⟶ E'} {g : B ⟶ B'}

private theorem map_map_fiberι (sq : CommSq f p p' g) {b : B} (e : p.fiber b)
    {N : Type*} {x' : E'} (hx : f e.1 = x') (w : HomotopyGroup N (p.fiber b) e) :
    HomotopyGroup.map f.hom hx
        (HomotopyGroup.map (p.fiberι b).hom (TopCat.Hom.fiberι_apply p b e) w) =
      HomotopyGroup.map (p'.fiberι (g b)).hom
        ((TopCat.Hom.fiberι_apply p' (g b) _).trans ((sq.fiberMap_apply_coe b e).trans hx))
        (HomotopyGroup.map (sq.fiberMap b).hom rfl w) := by
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom (sq.fiberMap_comp_fiberι b)).symm _ _ w

private theorem map_proj_map (sq : CommSq f p p' g) {b : B} (e : p.fiber b)
    {N : Type*} {x' : E'} (hx : f e.1 = x') (hx' : p' x' = g b) (x : HomotopyGroup N E e.1) :
    HomotopyGroup.map p'.hom hx' (HomotopyGroup.map f.hom hx x) =
      HomotopyGroup.map g.hom rfl (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.2) x) := by
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom sq.w) _ _ x

private theorem surjective_map_option_of_isNConnected {sq : CommSq f p p' g}
    (hp : TauCeti.TopCat.serreFibrations p) (hp' : TauCeti.TopCat.serreFibrations p')
    {b : B} (e : p.fiber b) {N : Type*} [Finite N] {n : ℕ}
    (hN : Nat.card (Option N) ≤ n) (hg : g.hom.IsNConnected n)
    (hfib : (sq.fiberMap b).hom.IsWeakHomotopyEquivalence) {x' : E'} (hx : f e.1 = x') :
    Function.Surjective (HomotopyGroup.map (N := Option N) f.hom hx) := by
  classical
  obtain rfl : (sq.fiberMap b e).1 = x' := (sq.fiberMap_apply_coe b e).trans hx
  have hx' := Set.mem_singleton_iff.1 (sq.fiberMap b e).2
  intro x
  obtain ⟨y, hy⟩ := hg.map_surjective (Option N) hN b (HomotopyGroup.map p'.hom hx' x)
  have hy0 : TauCeti.TopCat.fibrationBoundary hp e y = ⟦GenLoop.const⟧ := by
    apply (hfib.map_bijective N e).1
    rw [← TauCeti.TopCat.fibrationBoundary_map sq hp hp', hy, HomotopyGroup.map_mk,
      GenLoop.map_const]
    exact (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp').1 ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).2 hy0
  have hw : HomotopyGroup.map p'.hom hx' (x * (HomotopyGroup.map f.hom hx z)⁻¹) = 1 := by
    rw [HomotopyGroup.map_mul, HomotopyGroup.map_inv, map_proj_map sq e hx hx', hz, hy,
      mul_inv_cancel]
  obtain ⟨w, hw⟩ := (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp').2
    (hw.trans HomotopyGroup.mk_const_eq_one.symm)
  obtain ⟨v, rfl⟩ := (hfib.map_bijective (Option N) e).2 w
  refine ⟨HomotopyGroup.map (p.fiberι b).hom (TopCat.Hom.fiberι_apply p b e) v * z, ?_⟩
  rw [HomotopyGroup.map_mul, map_map_fiberι sq e hx, hw, inv_mul_cancel_right]

private theorem injective_map_option_of_isNConnected {sq : CommSq f p p' g}
    (hp : TauCeti.TopCat.serreFibrations p) (hp' : TauCeti.TopCat.serreFibrations p')
    {b : B} (e : p.fiber b) {N : Type*} [Finite N] {n : ℕ}
    (hN : Nat.card (Option N) < n) (hg : g.hom.IsNConnected n)
    (hfib : (sq.fiberMap b).hom.IsWeakHomotopyEquivalence) {x' : E'} (hx : f e.1 = x') :
    Function.Injective (HomotopyGroup.map (N := Option N) f.hom hx) := by
  classical
  obtain rfl : (sq.fiberMap b e).1 = x' := (sq.fiberMap_apply_coe b e).trans hx
  refine (injective_iff_map_eq_one (HomotopyGroup.mapHom (N := Option N) f.hom hx)).2
    fun x hx1 ↦ ?_
  rw [HomotopyGroup.mapHom_apply] at hx1
  have hpx : HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.2) x = 1 := by
    apply hg.map_injective (Option N) hN b
    rw [← map_proj_map sq e hx (Set.mem_singleton_iff.1 (sq.fiberMap b e).2), hx1,
      HomotopyGroup.map_one, HomotopyGroup.map_one]
  obtain ⟨w, rfl⟩ := (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp).2
    (hpx.trans HomotopyGroup.mk_const_eq_one.symm)
  obtain ⟨y', hy'⟩ : HomotopyGroup.map (sq.fiberMap b).hom rfl w ∈
      Set.range (TauCeti.TopCat.fibrationBoundary hp' (sq.fiberMap b e)) := by
    rw [TauCeti.TopCat.mem_range_fibrationBoundary_iff hp', HomotopyGroup.mk_const_eq_one, ← hx1,
      map_map_fiberι sq e hx]
  have hN2 : Nat.card (Option (Option N)) ≤ n := by
    let _ : Fintype N := Fintype.ofFinite N
    simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hN ⊢
    omega
  obtain ⟨y, rfl⟩ := hg.map_surjective (Option (Option N)) hN2 b y'
  rw [TauCeti.TopCat.fibrationBoundary_map sq hp hp'] at hy'
  rw [← (hfib.map_bijective (Option N) e).1 hy', ← HomotopyGroup.mk_const_eq_one]
  exact (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp).1 ⟨y, rfl⟩

private theorem joined_of_joined_map_of_isNConnected {sq : CommSq f p p' g}
    (hp : TauCeti.TopCat.serreFibrations p) (hp' : TauCeti.TopCat.serreFibrations p')
    {n : ℕ} (hn : 1 ≤ n) (hg : g.hom.IsNConnected n)
    (hfib : ∀ b, (sq.fiberMap b).hom.IsWeakHomotopyEquivalence)
    {a₁ a₂ : E} (h : Joined (f a₁) (f a₂)) : Joined a₁ a₂ := by
  have hpa : Joined (p a₂) (p a₁) := by
    have hgp : Joined (g (p a₂)) (g (p a₁)) := by
      have hw (a : E) : g (p a) = p' (f a) := (ConcreteCategory.congr_hom sq.w a).symm
      rw [hw, hw]
      exact h.symm.map p'.hom.continuous
    exact (ContinuousMap.joined_iff_of_injective_homotopyGroupMap (N := Fin 0) g.hom
      (hg.injective 0 (by omega) (p a₂))).1 hgp
  obtain ⟨Γ, hΓ0, hΓ⟩ := TauCeti.TopCat.exists_path_lift_of_mem_serreFibrations hp hpa.somePath
  have hΓ1 : p (Γ 1) = p a₁ := (congrFun hΓ 1).trans hpa.somePath.target
  have h₂ : Joined a₂ (Γ 1) := ⟨⟨Γ, hΓ0, rfl⟩⟩
  have hfib_joined : Joined a₁ (Γ 1) := by
    let e : p.fiber (p a₁) := ⟨a₁, rfl⟩
    let y : p.fiber (p a₁) := ⟨Γ 1, hΓ1⟩
    obtain ⟨y', hy'⟩ :=
      (TauCeti.TopCat.joined_iff_mem_range_fibrationBoundary hp' (e := sq.fiberMap (p a₁) e)
        (sq.fiberMap (p a₁) y)).1 <| by
          rw [sq.fiberMap_apply_coe, sq.fiberMap_apply_coe]
          exact h.trans (h₂.map f.hom.continuous)
    have h1n : Nat.card (Option (Fin 0)) ≤ n := by
      simp
      omega
    obtain ⟨γ, rfl⟩ := hg.map_surjective (Option (Fin 0)) h1n (p a₁) y'
    rw [TauCeti.TopCat.fibrationBoundary_map sq hp hp'] at hy'
    refine (TauCeti.TopCat.joined_iff_mem_range_fibrationBoundary hp (e := e) y).2
      ⟨γ, (hfib (p a₁)).map_bijective (Fin 0) e |>.1 (hy'.trans ?_)⟩
    rw [HomotopyGroup.map_mk]
    exact congrArg _ (GenLoop.ext _ _ fun t ↦ by
      rw [GenLoop.map_apply, genLoopHomeoOfIsEmpty_symm_apply, genLoopHomeoOfIsEmpty_symm_apply])
  exact hfib_joined.trans h₂.symm

/-- **A map of Serre fibrations that is `n`-connected on the base (`1 ≤ n`) and a weak homotopy
equivalence on every fibre is `n`-connected on the total space** (`\label{thm:ph-cw-pullback}`). -/
theorem isNConnected_of_commSq (hp : TauCeti.TopCat.serreFibrations p)
    (hp' : TauCeti.TopCat.serreFibrations p') (sq : CommSq f p p' g)
    {n : ℕ} (hn : 1 ≤ n) (hg : g.hom.IsNConnected n)
    (hfib : ∀ b, (sq.fiberMap b).hom.IsWeakHomotopyEquivalence) :
    f.hom.IsNConnected n := by
  have hex : ∀ x' : E', ∃ x : E, Joined (f x) x' := fun x' ↦ by
    obtain ⟨b, hb⟩ := hg.exists_joined (p' x')
    obtain ⟨Γ, hΓ0, hΓ⟩ :=
      TauCeti.TopCat.exists_path_lift_of_mem_serreFibrations hp' hb.somePath.symm
    have hΓ1 : p' (Γ 1) = g b := (congrFun hΓ 1).trans hb.somePath.symm.target
    obtain ⟨y, hy⟩ := (hfib b).exists_joined ⟨Γ 1, hΓ1⟩
    have hyE : Joined (f y.1) (Γ 1) := by
      simpa only [sq.fiberMap_apply_coe] using hy.map continuous_subtype_val
    exact ⟨y.1, hyE.trans (Joined.symm ⟨⟨Γ, hΓ0, rfl⟩⟩)⟩
  refine ⟨hex, fun k hk a ↦ ?_, fun k hk a ↦ ?_⟩
  · cases k with
    | zero =>
      exact HomotopyGroup.map_injective_of_isEmpty_of_joined f.hom rfl fun _ _ h ↦
        joined_of_joined_map_of_isNConnected hp hp' hn hg hfib h
    | succ m =>
      rw [HomotopyGroup.map_eq_congrEquiv_symm_comp f.hom rfl (finSuccEquiv m)]
      exact (Equiv.injective _).comp
        ((injective_map_option_of_isNConnected hp hp' ⟨a, rfl⟩ (by
            simp
            omega) hg
          (hfib (p a)) rfl).comp (Equiv.injective _))
  · cases k with
    | zero => exact HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined f.hom rfl hex
    | succ m =>
      rw [HomotopyGroup.map_eq_congrEquiv_symm_comp f.hom rfl (finSuccEquiv m)]
      exact (Equiv.surjective _).comp
        ((surjective_map_option_of_isNConnected hp hp' ⟨a, rfl⟩ (by
            simp
            omega) hg
          (hfib (p a)) rfl).comp (Equiv.surjective _))

/-- **Base change of a Serre fibration along an `n`-connected map (`1 ≤ n`) is `n`-connected**
(`\label{thm:ph-cw-pullback}`). -/
theorem isNConnected_pullbackSnd (hp : TauCeti.TopCat.serreFibrations p)
    {B' : TopCat.{0}} {g : B' ⟶ B} {n : ℕ} (hn : 1 ≤ n) (hg : g.hom.IsNConnected n) :
    (TopCat.pullbackSnd g p).hom.IsNConnected n := by
  let sq : CommSq (TopCat.pullbackSnd g p) (TopCat.pullbackFst g p) p g :=
    (IsPullback.of_isLimit (TopCat.pullbackConeIsLimit g p)).flip.toCommSq
  refine isNConnected_of_commSq (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp g) hp sq hn hg
    fun b' ↦ ?_
  have h₁ : sq.fiberMap b' = (p.fiberPullbackFstIso g b').hom := by
    ext x
    exact (sq.fiberMap_apply_coe b' x).trans
      ((TopCat.pullbackSnd_apply g p x.1).trans (p.fiberPullbackFstIso_hom_apply_coe g b' x).symm)
  rw [h₁]
  exact (TauCeti.TopCat.mem_weakEquivalences_iff _).1 (TauCeti.TopCat.weakEquivalences.of_isIso _)

end PullbackNConnected

/-! ### 2. Serre Spectral Sequence Finiteness over Finite-Type CW Bases -/

/-- **Serre Spectral Sequence Finite Generation over a Finite-Type CW Base**
(`\label{thm:ph-cw-serre-ss}`): if `p : E ⟶ B` is a Serre fibration over a Hausdorff CW complex
`B` having finitely many cells in every dimension, and every fibre `p⁻¹(b)` has finitely generated
integral singular homology in all degrees `q ≤ N`, then `H_n(E; ℤ)` is finitely generated for all
`n ≤ N`. -/
theorem isFinitelyGeneratedMod_singularHomology_of_serreFibration_cw
    {E B : TopCat.{0}} [T2Space B] [Topology.CWComplex (Set.univ : Set B)]
    (hfin : ∀ k : ℕ, Finite (Topology.RelCWComplex.cell (Set.univ : Set B) k))
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (N : ℕ)
    (hfib : ∀ (b : B) (q : ℕ), q ≤ N →
      isFinitelyGeneratedMod
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of (p ⁻¹' {b} : Set E)))) :
    ∀ n ≤ N, isFinitelyGeneratedMod
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj E) := by
  intro n hn
  let Xobj := TauCeti.TopCat.serreSpectralObject (Set.univ : Set B) p ℤ
  let S := TauCeti.TopCat.serreSpectralSequence (Set.univ : Set B) p ℤ
  have hAbut : isFinitelyGeneratedMod (Xobj.abutment (-(n : ℤ))) := by
    refine prop_abutment_of_forall_cokernel isFinitelyGeneratedMod Xobj
      (a := -1) (b := (n : ℤ)) (by omega)
      (TauCeti.TopCat.isZero_serreSpectralObject_abutmentFiltration (K := (Set.univ : Set B))
        (p := p) (R := ℤ) (b := -1) (by omega) (-(n : ℤ)))
      (TauCeti.TopCat.isIso_serreSpectralObject_abutmentFiltrationι hp ℤ (Set.univ : Set B)
        (Set.subset_univ _) n le_rfl)
      fun b hb_lo hb_hi ↦ ?_
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b + 1 by omega)
    have hb_eq : b = (k : ℤ) - 1 := by omega
    let t : ℕ := n - k
    have ht_le : t ≤ N := by omega
    let pq : ℤ × ℤ := (-(n : ℤ) - b, b)
    have ha : pq.1 + pq.2 = -((t + k : ℕ) : ℤ) := by
      dsimp only [pq, t]
      omega
    have hpage2 : isFinitelyGeneratedMod ((S.page 2).X pq) := by
      have hiso := TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigma (Set.univ : Set B)
        hp ℤ k t pq hb_eq ha
      have _ : Finite (Topology.RelCWComplex.cell (Set.univ : Set B) k) := hfin k
      have hsig : isFinitelyGeneratedMod
          (∐ fun j : Topology.RelCWComplex.cell (Set.univ : Set B) k ↦
            (Hℤ t).obj (TopCat.of (p ⁻¹' {Topology.RelCWComplex.map k j 0} : Set E))) :=
        isFinitelyGeneratedMod_sigma _ fun j ↦ hfib _ t ht_le
      exact isFinitelyGeneratedMod.prop_of_iso hiso.symm hsig
    let r : ℤ := max 2 (max (pq.2 + 3) (2 - pq.1 - 2 * pq.2))
    have hr2 : 2 ≤ r := le_max_left _ _
    have hra : pq.2 + 3 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have hrb : 2 - pq.1 - 2 * pq.2 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    have hpr : isFinitelyGeneratedMod ((S.page r).X pq) :=
      S.prop_page_X_of_le isFinitelyGeneratedMod le_rfl hpage2 r hr2
    have hgr := TauCeti.TopCat.serreSpectralSequencePageXIsoGraded hp ℤ
      (Set.subset_univ _) r hr2 pq hra hrb
    have hpq_sum : pq.1 + pq.2 = -(n : ℤ) := by
      dsimp only [pq]
      omega
    rw [hpq_sum] at hgr
    exact isFinitelyGeneratedMod.prop_of_iso hgr hpr
  exact isFinitelyGeneratedMod.prop_of_iso
    (TauCeti.chainFiltrationAbutmentIso
      ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj R₀)
      (TauCeti.monotone_preimageSkeleton (C := (Set.univ : Set B)) p) n)
    hAbut

/-! ### 3. Finite-Type Homological CW Approximation (Hatcher Prop. 4C.1) -/

/-- Attaching `PEmpty` cells yields a homeomorphic copy of `X` (`IsIso (cellAttachmentIncl _)`). -/
private def emptyAttachingMap (X : TopCat.{0}) (n : ℕ) :
    PEmpty.{1} → (TopCat.diskBoundary.{0} n ⟶ X) :=
  fun e ↦ e.elim

private theorem isIso_cellAttachmentIncl_empty (X : TopCat.{0}) (n : ℕ) :
    IsIso (cellAttachmentIncl (emptyAttachingMap X n)) := by
  let inv : cellAttachment (emptyAttachingMap X n) ⟶ X :=
    cellAttachmentLift (emptyAttachingMap X n) (𝟙 X) (fun e ↦ e.elim) (fun e ↦ e.elim)
  refine ⟨inv, cellAttachmentIncl_lift _ _ _ _, ?_⟩
  apply pushout.hom_ext
  · change cellAttachmentIncl (emptyAttachingMap X n) ≫
        inv ≫ cellAttachmentIncl (emptyAttachingMap X n) =
      cellAttachmentIncl (emptyAttachingMap X n) ≫ 𝟙 _
    rw [← Category.assoc, cellAttachmentIncl_lift, Category.id_comp, Category.comp_id]
  · apply Sigma.hom_ext
    intro e
    exact e.elim

/-- Relative singular homology of a single-dimension `(m + 1)`-cell attachment vanishes in degrees
`k ≠ m + 1` and is a coproduct of copies of `ℤ` in degree `m + 1`. -/
private theorem isZero_singularHomology_cellAttachment_of_ne {X : TopCat.{0}} [T2Space X]
    {ι : Type} {m : ℕ} (φ : ι → (TopCat.diskBoundary.{0} (m + 1) ⟶ X)) {k : ℕ}
    (hk : k ≠ m + 1) :
    IsZero ((TopPair.ofSubset (X := cellAttachment φ)
      (Set.range (cellAttachmentIncl φ))).singularHomology R₀ k) := by
  let _ : Topology.RelCWComplex (Set.univ : Set (cellAttachment φ))
      (Set.range (cellAttachmentIncl φ)) :=
    (cellAttachmentAttachCells φ).toRelativeCWComplex.toRelCWComplex
  have hsk1 : (Topology.RelCWComplex.skeletonLT (Set.univ : Set (cellAttachment φ))
      ((m + 1 : ℕ) : ℕ∞) : Set (cellAttachment φ)) = Set.range (cellAttachmentIncl φ) :=
    (cellAttachmentAttachCells φ).skeletonLT_toRelCWComplex le_rfl
  have hsk2 : (Topology.RelCWComplex.skeletonLT (Set.univ : Set (cellAttachment φ))
      ((m + 2 : ℕ) : ℕ∞) : Set (cellAttachment φ)) = Set.univ :=
    skeletonLT_eq_complex_of_isEmpty_cell _ (m + 2) fun _ hm ↦
      (cellAttachmentAttachCells φ).isEmpty_cell_toRelCWComplex (by omega)
  let eFst : (skeletonPair (Set.univ : Set (cellAttachment φ)) (m + 1)).fst ≅
      cellAttachment φ :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr hsk2).trans (Homeomorph.Set.univ _))
  let eSnd : (skeletonPair (Set.univ : Set (cellAttachment φ)) (m + 1)).snd ≅
      TopCat.of (Set.range (cellAttachmentIncl φ)) :=
    TopCat.isoOfHomeo (Homeomorph.setCongr hsk1)
  let ePair : skeletonPair (Set.univ : Set (cellAttachment φ)) (m + 1) ≅
      TopPair.ofSubset (X := cellAttachment φ) (Set.range (cellAttachmentIncl φ)) :=
    { hom := TopPair.ofHom eFst.hom eSnd.hom rfl
      inv := TopPair.ofHom eFst.inv eSnd.inv rfl
      hom_inv_id := TopPair.hom_ext_of_fst _ (by
        ext x
        rfl)
      inv_hom_id := TopPair.hom_ext_of_fst _ (by
        ext x
        rfl) }
  exact (isZero_singularHomology_skeletonPair_of_ne (Set.univ : Set (cellAttachment φ))
    R₀ hk).of_iso (TopPair.singularHomologyMapIso R₀ ePair k).symm

private theorem isFinitelyGeneratedMod_singularHomology_cellAttachment {X : TopCat.{0}} [T2Space X]
    {ι : Type} [Finite ι] {m : ℕ} (φ : ι → (TopCat.diskBoundary.{0} (m + 1) ⟶ X))
    (hX : ∀ q : ℕ, isFinitelyGeneratedMod ((Hℤ q).obj X)) (q : ℕ) :
    isFinitelyGeneratedMod ((Hℤ q).obj (cellAttachment φ)) := by
  let P : TopPair.{0} := TopPair.ofSubset (X := cellAttachment φ)
    (Set.range (cellAttachmentIncl φ))
  have hSnd : isFinitelyGeneratedMod ((Hℤ q).obj P.snd) := by
    let eSnd : X ≅ P.snd :=
      TopCat.isoOfHomeo (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding.toHomeomorph
    exact isFinitelyGeneratedMod.prop_of_iso ((Hℤ q).mapIso eSnd) (hX q)
  have hRel : isFinitelyGeneratedMod (P.singularHomology R₀ q) := by
    by_cases hq : q = m + 1
    · subst hq
      let _ : Topology.RelCWComplex (Set.univ : Set (cellAttachment φ))
          (Set.range (cellAttachmentIncl φ)) :=
        (cellAttachmentAttachCells φ).toRelativeCWComplex.toRelCWComplex
      have hsk1 : (Topology.RelCWComplex.skeletonLT (Set.univ : Set (cellAttachment φ))
          ((m + 1 : ℕ) : ℕ∞) : Set (cellAttachment φ)) = Set.range (cellAttachmentIncl φ) :=
        (cellAttachmentAttachCells φ).skeletonLT_toRelCWComplex le_rfl
      have hsk2 : (Topology.RelCWComplex.skeletonLT (Set.univ : Set (cellAttachment φ))
          ((m + 2 : ℕ) : ℕ∞) : Set (cellAttachment φ)) = Set.univ :=
        skeletonLT_eq_complex_of_isEmpty_cell _ (m + 2) fun _ hm ↦
          (cellAttachmentAttachCells φ).isEmpty_cell_toRelCWComplex (by omega)
      let eFst : (skeletonPair (Set.univ : Set (cellAttachment φ)) (m + 1)).fst ≅
          cellAttachment φ :=
        TopCat.isoOfHomeo ((Homeomorph.setCongr hsk2).trans (Homeomorph.Set.univ _))
      let eSnd : (skeletonPair (Set.univ : Set (cellAttachment φ)) (m + 1)).snd ≅ P.snd :=
        TopCat.isoOfHomeo (Homeomorph.setCongr hsk1)
      let ePair : skeletonPair (Set.univ : Set (cellAttachment φ)) (m + 1) ≅ P :=
        { hom := TopPair.ofHom eFst.hom eSnd.hom rfl
          inv := TopPair.ofHom eFst.inv eSnd.inv rfl
          hom_inv_id := TopPair.hom_ext_of_fst _ (by
            ext x
            rfl)
          inv_hom_id := TopPair.hom_ext_of_fst _ (by
            ext x
            rfl) }
      have hfinCell : Finite (Topology.RelCWComplex.cell (Set.univ : Set (cellAttachment φ))
          (m + 1)) :=
        Finite.of_equiv ι (cellAttachmentAttachCells φ).cellToRelCWComplexEquiv.symm
      have hCellIso :=
        cellularChainGroupIso (Set.univ : Set (cellAttachment φ)) R₀ (m + 1)
      have hSigmaFG : isFinitelyGeneratedMod
          (∐ fun _ : Topology.RelCWComplex.cell (Set.univ : Set (cellAttachment φ)) (m + 1) ↦ R₀) :=
        isFinitelyGeneratedMod_sigma _ fun _ ↦
          (prop_isFinitelyGeneratedMod_iff R₀).2 (inferInstanceAs (Module.Finite ℤ ℤ))
      exact isFinitelyGeneratedMod.prop_of_iso
        (hCellIso.symm ≪≫ TopPair.singularHomologyMapIso R₀ ePair (m + 1)) hSigmaFG
    · exact isFinitelyGeneratedMod.prop_of_isZero
        (isZero_singularHomology_cellAttachment_of_ne φ hq)
  exact isFinitelyGeneratedMod.prop_X₂_of_exact (P.singularHomology_exact_space R₀ q) hSnd hRel

/-- Attaching `(m + 1)`-cells (`m ≥ 1`) to a simply connected Hausdorff space yields a simply
connected Hausdorff space. -/
private theorem simplyConnectedSpace_cellAttachment {X : TopCat.{0}} [T2Space X]
    [SimplyConnectedSpace X] {ι : Type} {m : ℕ} (hm : 1 ≤ m)
    (φ : ι → (TopCat.diskBoundary.{0} (m + 1) ⟶ X)) :
    SimplyConnectedSpace (cellAttachment φ) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have h0_surj := surjective_homotopyGroupMap_cellAttachmentIncl φ (N := Fin 0) (by simp) x₀
  have h1_surj := surjective_homotopyGroupMap_cellAttachmentIncl φ (N := Fin 1)
    (by
      simp
      omega) x₀
  have hsub0X : Subsingleton (π_ 0 X x₀) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x₀).1 inferInstance
  have hsub1X : Subsingleton (π_ 1 X x₀) :=
    HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
  have : PathConnectedSpace (cellAttachment φ) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (cellAttachmentIncl φ x₀)).2
      h0_surj.subsingleton
  have : Subsingleton (FundamentalGroup (cellAttachment φ) (cellAttachmentIncl φ x₀)) :=
    HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1 h1_surj.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup (cellAttachmentIncl φ x₀)

/-- Core inductive step for Hatcher Proposition 4C.1: given a simply connected Hausdorff space `K`
with finitely generated homology in every degree and an `m`-connected map `g : K ⟶ X` (`1 ≤ m`)
to a simply connected space `X` with finitely generated `H_{m+1}(X; ℤ)`, attaches finitely many
`(m + 1)`-cells to `K` and extends `g` to an `(m + 1)`-connected map `K' ⟶ X`. -/
private theorem exists_finite_cell_step {X : TopCat.{0}} [SimplyConnectedSpace X] {x₀ : X}
    {m : ℕ} (hm : 1 ≤ m) (hX : isFinitelyGeneratedMod ((Hℤ (m + 1)).obj X))
    (K : TopCat.{0}) [T2Space K] [SimplyConnectedSpace K] (k₀ : K)
    (hK_fg : ∀ q : ℕ, isFinitelyGeneratedMod ((Hℤ q).obj K))
    (g : K ⟶ X) (_hg_pt : g k₀ = x₀) (hg_conn : g.hom.IsNConnected m) :
    ∃ (d : ℕ) (φ : Fin d → (TopCat.diskBoundary.{0} (m + 1) ⟶ K))
      (g' : cellAttachment φ ⟶ X),
      cellAttachmentIncl φ ≫ g' = g ∧ g'.hom.IsNConnected (m + 1) := by
  let M : TopCat.{0} := TopCat.of (MappingCylinder g.hom)
  let A : Set M := Set.range (MappingCylinder.incl g.hom)
  let P_M : TopPair.{0} := TopPair.ofSubset (X := M) A
  let ψ : K ≃ₜ A := MappingCylinder.inclHomeomorph g.hom
  let a₀ : A := ψ k₀
  let BP_M : BasedTopPair.{0} := ⟨P_M, a₀⟩
  have : SimplyConnectedSpace A :=
    ((ψ.toHomotopyEquiv.isWeakHomotopyEquivalence).isNConnected 2).simplyConnectedSpace_iff
      le_rfl |>.1 inferInstance
  have hM_joined : ∀ y : M, ∃ a ∈ A, Joined y a :=
    MappingCylinder.exists_mem_range_incl_joined hg_conn.exists_joined
  -- 1. `H_{m+1}(M, A; ℤ)` is finitely generated from the pair LES
  --    `H_{m+1}(M) → H_{m+1}(M, A) → H_m(A)`.
  have hM_fg : isFinitelyGeneratedMod ((Hℤ (m + 1)).obj M) := by
    have hproj : IsIso ((Hℤ (m + 1)).map (TopCat.ofHom (MappingCylinder.proj g.hom) : M ⟶ X)) :=
      (MappingCylinder.homotopyEquiv_toFun (f := g.hom) ▸
        (MappingCylinder.homotopyEquiv g.hom).isWeakHomotopyEquivalence).isIso_singularHomologyMap
          R₀ (m + 1)
    exact isFinitelyGeneratedMod.prop_of_iso
      (@asIso _ _ _ _ _ hproj).symm hX
  have hA_fg : isFinitelyGeneratedMod ((Hℤ m).obj P_M.snd) := by
    have hψ : IsIso ((Hℤ m).map (TopCat.ofHom (ψ : C(K, A)) : K ⟶ P_M.snd)) :=
      (ψ.toHomotopyEquiv.isWeakHomotopyEquivalence).isIso_singularHomologyMap R₀ m
    exact isFinitelyGeneratedMod.prop_of_iso (@asIso _ _ _ _ _ hψ) (hK_fg m)
  have hRel_fg : isFinitelyGeneratedMod (P_M.singularHomology R₀ (m + 1)) :=
    isFinitelyGeneratedMod.prop_X₂_of_exact (P_M.singularHomology_exact_relative R₀ (m + 1) m rfl)
      hM_fg hA_fg
  -- 2. Relative Hurewicz identifies `π_{m+1}(M, A, a₀) ≃+ H_{m+1}(M, A; ℤ)`.
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hRelVan : ∀ k : ℕ, k < r + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) BP_M) := fun k hk ↦
    hg_conn.subsingleton_relHomotopyGroup_mappingCylinder (Fin k) (by
      simp
      omega) a₀
  let eHur : Additive (RelHomotopyGroup (Fin (r + 1)) BP_M) ≃+
      ↑(P_M.singularHomology R₀ (r + 2) : ModuleCat.{0} ℤ) :=
    RelHomotopyGroup.hurewiczAddEquivOfSimplyConnected a₀ hM_joined hRelVan
  -- 3. Pick finitely many relative cubes `rcube : Fin d → RelGenLoop (Fin (r + 1)) BP_M` whose
  -- Hurewicz images generate `H_{r+2}(M, A; ℤ)`.
  have : Module.Finite ℤ (P_M.singularHomology R₀ (r + 2) : ModuleCat.{0} ℤ) :=
    (prop_isFinitelyGeneratedMod_iff _).1 hRel_fg
  obtain ⟨d, genMap, hgenSurj⟩ :=
    Module.Finite.exists_fin' ℤ (P_M.singularHomology R₀ (r + 2) : ModuleCat.{0} ℤ)
  let yGen : Fin d → ↑(P_M.singularHomology R₀ (r + 2) : ModuleCat.{0} ℤ) :=
    fun i ↦ genMap (Pi.single i 1)
  have hrel_rep : ∀ i : Fin d, ∃ rcube : RelGenLoop (Fin (r + 1)) BP_M,
      RelHomotopyGroup.hurewiczIntHom BP_M r (Additive.ofMul (RelHomotopyGroup.mk rcube)) =
        yGen i :=
    fun i ↦ by
      obtain ⟨rcube, hrcube⟩ := RelHomotopyGroup.mk_surjective (eHur.symm (yGen i)).toMul
      refine ⟨rcube, ?_⟩
      have h1 := eHur.apply_symm_apply (yGen i)
      dsimp only [eHur] at h1
      rw [RelHomotopyGroup.hurewiczAddEquivOfSimplyConnected_apply] at h1
      rw [RelHomotopyGroup.hurewiczIntHom_apply, toMul_ofMul, hrcube]
      exact h1
  choose rcube hrcube using hrel_rep
  -- 4. Build disk maps `F_M i : D^{r+2} ⟶ M` and attaching maps `φ i : ∂D^{r+2} ⟶ K`.
  let dToProd : TopCat.disk.{0} (r + 2) ≃ₜ I × (I^(Fin (r + 1))) :=
    (diskHomeomorphCube (r + 2)).trans (cubeSplitHomeomorph (r + 1))
  let F_M : Fin d → (TopCat.disk.{0} (r + 2) ⟶ M) := fun i ↦
    TopCat.ofHom ((rcube i).1.comp ⟨dToProd, dToProd.continuous⟩)
  have hFM_bdry : ∀ (i : Fin d) (s : TopCat.diskBoundary.{0} (r + 2)),
      F_M i (TopCat.diskBoundaryInclusion (r + 2) s) ∈ A := fun i s ↦ by
    have hmem : diskHomeomorphCube (r + 2) (TopCat.diskBoundaryInclusion (r + 2) s) ∈
        Cube.boundary (Fin (r + 2)) :=
      (diskHomeomorphCube_mem_boundary_iff _).2 ⟨s, rfl⟩
    have hrange := RelGenLoop.apply_mem_range_of_mem_boundary (rcube i) hmem
    rw [TopPair.range_ofSubset_map] at hrange
    change (rcube i).1 (cubeSplitHomeomorph (r + 1)
      (diskHomeomorphCube (r + 2) (TopCat.diskBoundaryInclusion (r + 2) s))) ∈ A
    rw [cubeSplitHomeomorph_apply]
    exact hrange
  let φ : Fin d → (TopCat.diskBoundary.{0} (r + 2) ⟶ K) := fun i ↦
    TopCat.ofHom
      { toFun := fun s ↦ ψ.symm ⟨F_M i (TopCat.diskBoundaryInclusion (r + 2) s), hFM_bdry i s⟩
        continuous_toFun := ψ.symm.continuous.comp
          (((F_M i).hom.continuous.comp
            (TopCat.diskBoundaryInclusion (r + 2)).hom.continuous).subtype_mk _) }
  have hφ_comp : ∀ i : Fin d,
      φ i ≫ (TopCat.ofHom (MappingCylinder.incl g.hom) : K ⟶ M) =
        TopCat.diskBoundaryInclusion (r + 2) ≫ F_M i := fun i ↦ by
    ext s
    exact (MappingCylinder.inclHomeomorph_apply_coe (f := g.hom) _).symm.trans
      (congrArg Subtype.val (ψ.apply_symm_apply
        ⟨F_M i (TopCat.diskBoundaryInclusion (r + 2) s), hFM_bdry i s⟩))
  let K' : TopCat.{0} := cellAttachment φ
  let Ψ_M : K' ⟶ M := cellAttachmentLift φ (TopCat.ofHom (MappingCylinder.incl g.hom)) F_M hφ_comp
  let g' : K' ⟶ X := Ψ_M ≫ TopCat.ofHom (MappingCylinder.proj g.hom)
  have hg'_incl : cellAttachmentIncl φ ≫ g' = g := by
    dsimp only [g', Ψ_M]
    rw [← Category.assoc, cellAttachmentIncl_lift]
    ext x
    exact DFunLike.congr_fun (MappingCylinder.proj_comp_incl (f := g.hom)) x
  refine ⟨d, φ, g', hg'_incl, ?_⟩
  -- 5. Check `K'` is simply connected and construct the based-pair map `Φ_pair : (K', K) ⟶ (M, A)`.
  have hK'_sc : SimplyConnectedSpace K' := simplyConnectedSpace_cellAttachment hm φ
  let P_K : TopPair.{0} := TopPair.ofSubset (X := K') (Set.range (cellAttachmentIncl φ))
  let k₀' : P_K.snd := ⟨cellAttachmentIncl φ k₀, k₀, rfl⟩
  let BP_K : BasedTopPair.{0} := ⟨P_K, k₀'⟩
  let eK : K ≃ₜ P_K.snd := (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding.toHomeomorph
  have hΨ_maps : Set.MapsTo Ψ_M (Set.range (cellAttachmentIncl φ)) A := by
    rintro _ ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    exact (ConcreteCategory.congr_hom (cellAttachmentIncl_lift φ _ F_M hφ_comp) x).symm
  let Φ_pair : BP_K ⟶ BP_M :=
    { toTopPairHom := TopPair.ofSubsetMap Ψ_M hΨ_maps
      map_basepoint := Subtype.ext <|
        (TopPair.ofSubsetMap_snd_apply Ψ_M hΨ_maps k₀').trans <|
          (ConcreteCategory.congr_hom (cellAttachmentIncl_lift φ _ F_M hφ_comp) k₀).trans
            (MappingCylinder.inclHomeomorph_apply_coe (f := g.hom) k₀).symm }
  -- 6. `Φ_pair` is a homeomorphism on subspaces and surjective on `H_{r+2}` of pairs!
  have hSnd_iso : ∀ k : ℕ, IsIso ((Hℤ k).map (TopPair.Hom.snd Φ_pair.toTopPairHom)) := by
    intro k
    have hcomp : TopCat.ofHom (eK : C(K, P_K.snd)) ≫ TopPair.Hom.snd Φ_pair.toTopPairHom =
        (TopCat.ofHom (ψ : C(K, A)) : K ⟶ P_M.snd) := by
      ext x
      apply Subtype.ext
      exact (TopPair.ofSubsetMap_snd_apply Ψ_M hΨ_maps (eK x)).trans <|
        (ConcreteCategory.congr_hom (cellAttachmentIncl_lift φ _ F_M hφ_comp) x).trans
          (MappingCylinder.inclHomeomorph_apply_coe (f := g.hom) x).symm
    have heK_iso : IsIso ((Hℤ k).map (TopCat.ofHom (eK : C(K, P_K.snd)))) :=
      (eK.toHomotopyEquiv.isWeakHomotopyEquivalence).isIso_singularHomologyMap R₀ k
    have hψ_iso : IsIso ((Hℤ k).map (TopCat.ofHom (ψ : C(K, A)) : K ⟶ P_M.snd)) :=
      (ψ.toHomotopyEquiv.isWeakHomotopyEquivalence).isIso_singularHomologyMap R₀ k
    have hmap := congrArg (Hℤ k).map hcomp
    rw [Functor.map_comp] at hmap
    have : IsIso ((Hℤ k).map (TopCat.ofHom (eK : C(K, P_K.snd))) ≫
        (Hℤ k).map (TopPair.Hom.snd Φ_pair.toTopPairHom)) := hmap.symm ▸ hψ_iso
    exact IsIso.of_isIso_comp_left ((Hℤ k).map (TopCat.ofHom (eK : C(K, P_K.snd))))
      ((Hℤ k).map (TopPair.Hom.snd Φ_pair.toTopPairHom))
  have hRel_epi : Epi (TopPair.singularHomologyMap Φ_pair.toTopPairHom R₀ (r + 2)) := by
    rw [ModuleCat.epi_iff_surjective]
    -- Show every generator `yGen i` lies in the range of `TopPair.singularHomologyMap Φ_pair`.
    have hgen_mem : ∀ i : Fin d, yGen i ∈
        LinearMap.range (TopPair.singularHomologyMap Φ_pair.toTopPairHom R₀ (r + 2)).hom := by
      intro i
      let c_i : RelGenLoop (Fin (r + 1)) BP_K :=
        RelGenLoop.mk
          ((cellAttachmentCell φ i).hom.comp (dToProd.symm : C(I × (I^(Fin (r + 1))), _)))
          (fun t ↦ by
            have hmem : dToProd.symm (0, t) ∈ Set.range (TopCat.diskBoundaryInclusion (r + 2)) := by
              rw [← diskHomeomorphCube_mem_boundary_iff]
              have hcb : (cubeSplitHomeomorph (r + 1)).symm (0, t) ∈
                  Cube.boundary (Fin (r + 2)) := by
                rw [← cubeSplitHomeomorph_mem_prodBoundary_iff, Homeomorph.apply_symm_apply]
                exact Cube.mk_zero_mem_prodBoundary t
              simpa [dToProd] using hcb
            obtain ⟨s, hs⟩ := hmem
            refine ⟨⟨cellAttachmentIncl φ (φ i s), φ i s, rfl⟩, ?_⟩
            change cellAttachmentIncl φ (φ i s) = cellAttachmentCell φ i (dToProd.symm (0, t))
            rw [← hs]
            exact ConcreteCategory.congr_hom (cellAttachment_boundary φ i) s)
          (fun s t hst ↦ by
            have hmem : dToProd.symm (s, t) ∈ Set.range (TopCat.diskBoundaryInclusion (r + 2)) := by
              rw [← diskHomeomorphCube_mem_boundary_iff]
              have hcb : (cubeSplitHomeomorph (r + 1)).symm (s, t) ∈
                  Cube.boundary (Fin (r + 2)) := by
                rw [← cubeSplitHomeomorph_mem_prodBoundary_iff, Homeomorph.apply_symm_apply]
                exact Cube.mk_mem_prodBoundary hst
              simpa [dToProd] using hcb
            obtain ⟨u, hu⟩ := hmem
            have hcell : cellAttachmentCell φ i (dToProd.symm (s, t)) =
                cellAttachmentIncl φ (φ i u) := by
              rw [← hu]
              exact (ConcreteCategory.congr_hom (cellAttachment_boundary φ i) u).symm
            have hφu : φ i u = k₀ := by
              apply ψ.injective
              have h1 : ψ (φ i u) =
                  ⟨F_M i (TopCat.diskBoundaryInclusion (r + 2) u), hFM_bdry i u⟩ :=
                ψ.apply_symm_apply _
              rw [h1]
              apply Subtype.ext
              change (rcube i).1 (dToProd (TopCat.diskBoundaryInclusion (r + 2) u)) = (ψ k₀).1
              rw [hu, dToProd.apply_symm_apply]
              exact (RelGenLoop.mem_iff.1 (rcube i).2).2 s t hst
            change cellAttachmentCell φ i (dToProd.symm (s, t)) = cellAttachmentIncl φ k₀
            rw [hcell, hφu])
      have hmap_c : RelGenLoop.map Φ_pair c_i = rcube i := by
        apply RelGenLoop.ext
        intro p
        refine (RelGenLoop.map_apply Φ_pair c_i p).trans <|
          (TopPair.ofSubsetMap_fst_apply Ψ_M hΨ_maps (c_i.1 p)).trans ?_
        have hcp : c_i.1 p = cellAttachmentCell φ i (dToProd.symm p) :=
          congrFun (congrArg DFunLike.coe (RelGenLoop.coe_mk _ _ _)) p
        exact (congrArg Ψ_M hcp).trans <| (ConcreteCategory.congr_hom
          (cellAttachmentCell_lift φ (TopCat.ofHom (MappingCylinder.incl g.hom)) F_M hφ_comp i)
          (dToProd.symm p)).trans (congrArg (rcube i).1 (dToProd.apply_symm_apply p))
      refine ⟨RelHomotopyGroup.hurewiczIntHom BP_K r (Additive.ofMul (RelHomotopyGroup.mk c_i)),
        ?_⟩
      have hnat := RelHomotopyGroup.hurewicz_map (R := R₀) (n := r + 1) Φ_pair
        (RelHomotopyGroup.mk c_i)
      have hnat1 := ConcreteCategory.congr_hom hnat (1 : ℤ)
      rw [RelHomotopyGroup.map_mk, hmap_c, ModuleCat.comp_apply] at hnat1
      rw [RelHomotopyGroup.hurewiczIntHom_apply, toMul_ofMul, ← hrcube i,
        RelHomotopyGroup.hurewiczIntHom_apply, toMul_ofMul]
      exact hnat1.symm
    intro z
    obtain ⟨v, rfl⟩ := hgenSurj z
    have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ℤ) := by
      ext j
      simp [Pi.single_apply]
    rw [hv, map_sum]
    have hmem_sum : (∑ i : Fin d, genMap (v i • Pi.single i (1 : ℤ))) ∈
        LinearMap.range (TopPair.singularHomologyMap Φ_pair.toTopPairHom R₀ (r + 2)).hom :=
      Submodule.sum_mem _ fun i _ ↦ by
        rw [LinearMap.map_smul]
        exact Submodule.smul_mem _ (v i) (hgen_mem i)
    exact hmem_sum
  -- 7. Diagram chase on the pair LES proves `H_k(Ψ_M)` is Iso for `k < r + 2` and Epi for `r + 2`.
  have hfst_eq : TopPair.Hom.fst Φ_pair.toTopPairHom = Ψ_M := TopPair.ofSubsetMap_fst _ _
  have hΨ_iso_lt : ∀ k < r + 2, IsIso ((Hℤ k).map Ψ_M) := by
    intro k hk
    rw [← hfst_eq]
    by_cases hkr : k < r + 1
    · have hPK0 : IsZero (P_K.singularHomology R₀ k) :=
        isZero_singularHomology_cellAttachment_of_ne φ (by omega)
      have hPK1 : IsZero (P_K.singularHomology R₀ (k + 1)) :=
        isZero_singularHomology_cellAttachment_of_ne φ (by omega)
      have hPM0 : IsZero (P_M.singularHomology R₀ k) :=
        hg_conn.isZero_singularHomology_mappingCylinder ℤ (by omega)
      have hPM1 : IsZero (P_M.singularHomology R₀ (k + 1)) :=
        hg_conn.isZero_singularHomology_mappingCylinder ℤ (by omega)
      have h1 : IsIso ((Hℤ k).map P_K.map) := P_K.isIso_homologyMap_map_of_isZero R₀ hPK1 hPK0
      have h2 : IsIso ((Hℤ k).map P_M.map) := P_M.isIso_homologyMap_map_of_isZero R₀ hPM1 hPM0
      have h3 : IsIso ((Hℤ k).map (TopPair.Hom.snd Φ_pair.toTopPairHom)) := hSnd_iso k
      have hw : (Hℤ k).map P_K.map ≫ (Hℤ k).map (TopPair.Hom.fst Φ_pair.toTopPairHom) =
          (Hℤ k).map (TopPair.Hom.snd Φ_pair.toTopPairHom) ≫ (Hℤ k).map P_M.map := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (Hℤ k).map (TopPair.Hom.w Φ_pair.toTopPairHom).symm
      have : IsIso ((Hℤ k).map P_K.map ≫ (Hℤ k).map (TopPair.Hom.fst Φ_pair.toTopPairHom)) :=
        hw.symm ▸ inferInstance
      exact IsIso.of_isIso_comp_left ((Hℤ k).map P_K.map)
        ((Hℤ k).map (TopPair.Hom.fst Φ_pair.toTopPairHom))
    · obtain rfl : k = r + 1 := by omega
      have hPK0 : IsZero (P_K.singularHomology R₀ (r + 1)) :=
        isZero_singularHomology_cellAttachment_of_ne φ (by omega)
      have hPM0 : IsZero (P_M.singularHomology R₀ (r + 1)) :=
        hg_conn.isZero_singularHomology_mappingCylinder ℤ le_rfl
      have hSnd_r : IsIso ((Hℤ (r + 1)).map (TopPair.Hom.snd Φ_pair.toTopPairHom)) :=
        hSnd_iso (r + 1)
      have hepi_K : Epi ((Hℤ (r + 1)).map P_K.map) := P_K.epi_homologyMap_map_of_isZero R₀ hPK0
      have hepi_M : Epi ((Hℤ (r + 1)).map P_M.map) := P_M.epi_homologyMap_map_of_isZero R₀ hPM0
      have hw : (Hℤ (r + 1)).map P_K.map ≫ (Hℤ (r + 1)).map (TopPair.Hom.fst Φ_pair.toTopPairHom) =
          (Hℤ (r + 1)).map (TopPair.Hom.snd Φ_pair.toTopPairHom) ≫ (Hℤ (r + 1)).map P_M.map := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (Hℤ (r + 1)).map (TopPair.Hom.w Φ_pair.toTopPairHom).symm
      have hepi_Ψ : Epi ((Hℤ (r + 1)).map (TopPair.Hom.fst Φ_pair.toTopPairHom)) :=
        epi_of_epi_fac hw
      have hmono_Ψ : Mono ((Hℤ (r + 1)).map (TopPair.Hom.fst Φ_pair.toTopPairHom)) := by
        rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨u, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hepi_K z
        have hi2u : ((Hℤ (r + 1)).map P_M.map)
            (((Hℤ (r + 1)).map (TopPair.Hom.snd Φ_pair.toTopPairHom)) u) = 0 := by
          have := ConcreteCategory.congr_hom hw u
          simp only [ModuleCat.comp_apply] at this
          rw [← this, hz]
        obtain ⟨w, hw_eq⟩ :=
          (ShortComplex.moduleCat_exact_iff _).1
            (P_M.singularHomology_exact_subspace R₀ (r + 2) (r + 1) rfl) _ hi2u
        obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hRel_epi w
        have hnat_δ := ConcreteCategory.congr_hom
          (TopPair.singularHomologyδ_naturality R₀ Φ_pair.toTopPairHom (r + 2) (r + 1) rfl) v
        have hδu : (P_K.singularHomologyδ R₀ (r + 2) (r + 1) rfl) v = u :=
          (ConcreteCategory.bijective_of_isIso
            ((Hℤ (r + 1)).map (TopPair.Hom.snd Φ_pair.toTopPairHom))).1 (hnat_δ.trans hw_eq)
        rw [← hδu]
        exact ConcreteCategory.congr_hom (P_K.singularHomologyδ_comp R₀ (r + 2) (r + 1) rfl) v
      exact isIso_of_mono_of_epi ((Hℤ (r + 1)).map (TopPair.Hom.fst Φ_pair.toTopPairHom))
  have hΨ_epi : Epi ((Hℤ (r + 2)).map Ψ_M) := by
    rw [← hfst_eq, ModuleCat.epi_iff_surjective]
    intro (x : ((Hℤ (r + 2)).obj P_M.fst : ModuleCat.{0} ℤ))
    obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective _).1 hRel_epi
      ((P_M.singularHomologyπ R₀ (r + 2)) x)
    have hδ1v : (P_K.singularHomologyδ R₀ (r + 2) (r + 1) rfl) v = 0 := by
      have hSnd_r : IsIso ((Hℤ (r + 1)).map (TopPair.Hom.snd Φ_pair.toTopPairHom)) :=
        hSnd_iso (r + 1)
      have hnat_δ := ConcreteCategory.congr_hom
        (TopPair.singularHomologyδ_naturality R₀ Φ_pair.toTopPairHom (r + 2) (r + 1) rfl) v
      have heq0 : ((Hℤ (r + 1)).map (TopPair.Hom.snd Φ_pair.toTopPairHom))
          ((P_K.singularHomologyδ R₀ (r + 2) (r + 1) rfl) v) =
          ((Hℤ (r + 1)).map (TopPair.Hom.snd Φ_pair.toTopPairHom)) 0 := by
        have h0 : ((Hℤ (r + 1)).map (TopPair.Hom.snd Φ_pair.toTopPairHom))
            ((P_K.singularHomologyδ R₀ (r + 2) (r + 1) rfl) v) = 0 :=
          hnat_δ.trans <| (congrArg (P_M.singularHomologyδ R₀ (r + 2) (r + 1) rfl) hv).trans
            (ConcreteCategory.congr_hom
              (P_M.singularHomologyπ_comp_singularHomologyδ R₀ (r + 2) (r + 1) rfl) x)
        exact h0.trans (map_zero ((Hℤ (r + 1)).map (TopPair.Hom.snd Φ_pair.toTopPairHom)).hom).symm
      exact (ConcreteCategory.bijective_of_isIso
        ((Hℤ (r + 1)).map (TopPair.Hom.snd Φ_pair.toTopPairHom))).1 heq0
    obtain ⟨z, hz⟩ :=
      (ShortComplex.moduleCat_exact_iff _).1
        (P_K.singularHomology_exact_relative R₀ (r + 2) (r + 1) rfl) v hδ1v
    let z' : ((Hℤ (r + 2)).obj P_K.fst : ModuleCat.{0} ℤ) := z
    have hdiff_ker : (P_M.singularHomologyπ R₀ (r + 2))
        (x - ((Hℤ (r + 2)).map (TopPair.Hom.fst Φ_pair.toTopPairHom)) z') = 0 := by
      have hsub : (P_M.singularHomologyπ R₀ (r + 2))
          (x - ((Hℤ (r + 2)).map (TopPair.Hom.fst Φ_pair.toTopPairHom)) z') =
          (P_M.singularHomologyπ R₀ (r + 2)) x -
            (P_M.singularHomologyπ R₀ (r + 2))
              (((Hℤ (r + 2)).map (TopPair.Hom.fst Φ_pair.toTopPairHom)) z') :=
        map_sub (P_M.singularHomologyπ R₀ (r + 2)).hom x _
      have hnat_π := ConcreteCategory.congr_hom
        (TopPair.singularHomologyπ_naturality Φ_pair.toTopPairHom R₀ (r + 2)) z'
      have hterm : (P_M.singularHomologyπ R₀ (r + 2))
          (((Hℤ (r + 2)).map (TopPair.Hom.fst Φ_pair.toTopPairHom)) z') =
          (P_M.singularHomologyπ R₀ (r + 2)) x :=
        hnat_π.trans <|
          (congrArg (TopPair.singularHomologyMap Φ_pair.toTopPairHom R₀ (r + 2)) hz).trans hv
      exact hsub.trans ((congrArg (_ - ·) hterm).trans (sub_self _))
    obtain ⟨a, ha⟩ :=
      (ShortComplex.moduleCat_exact_iff _).1
        (P_M.singularHomology_exact_space R₀ (r + 2)) _ hdiff_ker
    change ((Hℤ (r + 2)).map P_M.map) a =
      x - ((Hℤ (r + 2)).map (TopPair.Hom.fst Φ_pair.toTopPairHom)) z' at ha
    have hSnd_r2 : IsIso ((Hℤ (r + 2)).map (TopPair.Hom.snd Φ_pair.toTopPairHom)) :=
      hSnd_iso (r + 2)
    obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      ((Hℤ (r + 2)).map (TopPair.Hom.snd Φ_pair.toTopPairHom))).2 a
    refine ⟨z' + ((Hℤ (r + 2)).map P_K.map) b, ?_⟩
    have hadd := map_add ((Hℤ (r + 2)).map (TopPair.Hom.fst Φ_pair.toTopPairHom)).hom
      z' (((Hℤ (r + 2)).map P_K.map) b)
    change ((Hℤ (r + 2)).map (TopPair.Hom.fst Φ_pair.toTopPairHom)).hom
        (z' + ((Hℤ (r + 2)).map P_K.map) b) = x
    rw [hadd]
    have hw := ConcreteCategory.congr_hom (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (Hℤ (r + 2)).map (TopPair.Hom.w Φ_pair.toTopPairHom).symm :
        (Hℤ (r + 2)).map P_K.map ≫ (Hℤ (r + 2)).map (TopPair.Hom.fst Φ_pair.toTopPairHom) =
          (Hℤ (r + 2)).map (TopPair.Hom.snd Φ_pair.toTopPairHom) ≫ (Hℤ (r + 2)).map P_M.map) b
    simp only [ModuleCat.comp_apply] at hw
    rw [hw, ha, add_sub_cancel]
  -- 8. Transfer along the homotopy equivalence `MappingCylinder.proj g.hom` and apply Homological
  -- Whitehead (`ContinuousMap.isNConnected_iff_singularHomologyMap_int`).
  have hproj_iso : ∀ k : ℕ,
      IsIso ((Hℤ k).map (TopCat.ofHom (MappingCylinder.proj g.hom) : M ⟶ X)) := fun k ↦
    (MappingCylinder.homotopyEquiv_toFun (f := g.hom) ▸
      (MappingCylinder.homotopyEquiv g.hom).isWeakHomotopyEquivalence).isIso_singularHomologyMap
        R₀ k
  rw [ContinuousMap.isNConnected_iff_singularHomologyMap_int g'.hom (by omega)]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have : IsIso ((Hℤ k).map Ψ_M) := hΨ_iso_lt k hk
    have : IsIso ((Hℤ k).map (TopCat.ofHom (MappingCylinder.proj g.hom) : M ⟶ X)) := hproj_iso k
    have : IsIso ((Hℤ k).map g') := by
      dsimp only [g']
      rw [Functor.map_comp]
      infer_instance
    exact (ConcreteCategory.isIso_iff_bijective _).1 this
  · have : IsIso ((Hℤ (r + 2)).map (TopCat.ofHom (MappingCylinder.proj g.hom) : M ⟶ X)) :=
      hproj_iso (r + 2)
    have : Epi ((Hℤ (r + 2)).map g') := by
      dsimp only [g']
      rw [Functor.map_comp]
      infer_instance
    exact (ModuleCat.epi_iff_surjective _).1 this

/-- Bundled stage data for the finite-type CW approximation tower of `X`. -/
private structure FTStage (X : TopCat.{0}) (x₀ : X) (N m : ℕ) where
  space : TopCat.{0}
  t2 : T2Space space
  sc : SimplyConnectedSpace space
  base : space
  fg : ∀ q : ℕ, isFinitelyGeneratedMod ((Hℤ q).obj space)
  map : space ⟶ X
  map_base : map base = x₀
  conn : 1 ≤ m → m ≤ N → map.hom.IsNConnected m

/-- Base stage `0` (a single `0`-cell, i.e., a point). -/
private def ftStageZero (X : TopCat.{0}) (x₀ : X) (N : ℕ) :
    FTStage X x₀ N 0 := by
  let K₀ := (cwApproximationStage X x₀ 0).1
  let k₀ := (cwApproximationStage X x₀ 0).2.1
  let g₀ := (cwApproximationStage X x₀ 0).2.2
  have hsub : Subsingleton K₀ := by
    have h := (cellAttachmentAttachCells
      cwApproximationVertexAttachingMap).compl_range_eq_iUnion_image_cell
    rw [Set.range_eq_empty, Set.compl_empty] at h
    have hdisk : Subsingleton (TopCat.disk.{0} 0) :=
      (diskHomeomorphCube.{0} 0).injective.subsingleton
    have hsub_ι : Subsingleton (cellAttachmentAttachCells cwApproximationVertexAttachingMap).ι :=
      inferInstanceAs (Subsingleton PUnit.{1})
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨i₁, d₁, -, rfl⟩ := Set.mem_iUnion.1 (h.subset (Set.mem_univ a))
    obtain ⟨i₂, d₂, -, rfl⟩ := Set.mem_iUnion.1 (h.subset (Set.mem_univ b))
    rw [Subsingleton.elim i₁ i₂, Subsingleton.elim d₁ d₂]
  let _ : Unique K₀ := ⟨⟨k₀⟩, fun a ↦ hsub.elim a k₀⟩
  have : ContractibleSpace K₀ := inferInstance
  have : SimplyConnectedSpace K₀ := inferInstance
  have : T2Space K₀ := inferInstance
  refine ⟨K₀, inferInstance, inferInstance, k₀, fun q ↦ ?_, g₀,
    cwApproximationStage_map_basepoint X x₀ 0, fun hm _ ↦ absurd hm (by omega)⟩
  cases q with
  | zero =>
    have hiso : (Hℤ 0).obj K₀ ≅ R₀ :=
      { hom := K₀.singularHomology₀ε R₀
        inv := TauCeti.singularHomology₀Section R₀ k₀
        hom_inv_id := TauCeti.singularHomology₀ε_singularHomology₀Section R₀ k₀
        inv_hom_id := TauCeti.singularHomology₀Section_singularHomology₀ε R₀ k₀ }
    exact isFinitelyGeneratedMod.prop_of_iso hiso.symm
      ((prop_isFinitelyGeneratedMod_iff R₀).2 (inferInstanceAs (Module.Finite ℤ ℤ)))
  | succ q =>
    exact isFinitelyGeneratedMod.prop_of_isZero
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R₀ K₀ (Nat.succ_ne_zero q))

/-- Helper: any map from a simply connected space to a simply connected space is `1`-connected. -/
private theorem isNConnected_one_of_simplyConnected {K X : Type}
    [TopologicalSpace K] [TopologicalSpace X] [SimplyConnectedSpace K] [SimplyConnectedSpace X]
    (f : C(K, X)) : f.IsNConnected 1 where
  exists_joined y := by
    obtain ⟨k⟩ : Nonempty K := inferInstance
    exact ⟨k, PathConnectedSpace.joined (f k) y⟩
  injective k hk x := by
    obtain rfl : k = 0 := by omega
    have : Subsingleton (π_ 0 K x) :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
    exact Function.injective_of_subsingleton _
  surjective k hk x := by
    interval_cases k
    · have : Subsingleton (π_ 0 X (f x)) :=
        (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (f x)).1 inferInstance
      intro c
      exact ⟨HomotopyGroup.pi0EquivZerothHomotopy.symm ⟦x⟧, Subsingleton.elim _ _⟩
    · have : Subsingleton (π_ 1 X (f x)) :=
        HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
      intro c
      exact ⟨1, Subsingleton.elim _ _⟩

/-- One step of the finite-type CW approximation tower: attaches finitely many `(m + 1)`-cells
when `1 ≤ m < N`, and `PEmpty` cells when `m = 0` or `m ≥ N`. -/
private structure FTStep (X : TopCat.{0}) (x₀ : X) (N m : ℕ) (S : FTStage X x₀ N m) where
  ι : Type
  fin : Finite ι
  attach : ι → (TopCat.diskBoundary.{0} (m + 1) ⟶ S.space)
  next : FTStage X x₀ N (m + 1)
  space_eq : next.space = cellAttachment attach
  incl : S.space ⟶ next.space
  incl_eq : incl = cellAttachmentIncl attach ≫ eqToHom space_eq.symm
  incl_base : incl S.base = next.base
  incl_comp : incl ≫ next.map = S.map
  isIso_of_ge : N ≤ m → IsIso incl

private def buildFTStep {X : TopCat.{0}} [SimplyConnectedSpace X] {x₀ : X} {N : ℕ}
    (hX : ∀ q ≤ N, isFinitelyGeneratedMod ((Hℤ q).obj X))
    (m : ℕ) (S : FTStage X x₀ N m) : FTStep X x₀ N m S := by
  have : T2Space S.space := S.t2
  have : SimplyConnectedSpace S.space := S.sc
  by_cases hrange : 1 ≤ m ∧ m < N
  · have hstep := exists_finite_cell_step hrange.1 (hX (m + 1) (by omega))
      S.space S.base S.fg S.map S.map_base (S.conn hrange.1 (by omega))
    let d := hstep.choose
    let φ := hstep.choose_spec.choose
    let g' := hstep.choose_spec.choose_spec.choose
    have hg'_incl : cellAttachmentIncl φ ≫ g' = S.map :=
      hstep.choose_spec.choose_spec.choose_spec.1
    have hg'_conn : g'.hom.IsNConnected (m + 1) :=
      hstep.choose_spec.choose_spec.choose_spec.2
    refine
      { ι := Fin d
        fin := inferInstance
        attach := φ
        next :=
          { space := cellAttachment φ
            t2 := inferInstance
            sc := simplyConnectedSpace_cellAttachment hrange.1 φ
            base := cellAttachmentIncl φ S.base
            fg := isFinitelyGeneratedMod_singularHomology_cellAttachment φ S.fg
            map := g'
            map_base := (ConcreteCategory.congr_hom hg'_incl S.base).trans S.map_base
            conn := fun _ _ ↦ hg'_conn }
        space_eq := rfl
        incl := cellAttachmentIncl φ
        incl_eq := (Category.comp_id _).symm
        incl_base := rfl
        incl_comp := hg'_incl
        isIso_of_ge := fun hge ↦ absurd hge (by omega) }
  · let φ := emptyAttachingMap S.space (m + 1)
    have hiso : IsIso (cellAttachmentIncl φ) := isIso_cellAttachmentIncl_empty S.space (m + 1)
    let eHomeo : S.space ≃ₜ cellAttachment φ := TopCat.homeoOfIso (asIso (cellAttachmentIncl φ))
    let g' : cellAttachment φ ⟶ X := inv (cellAttachmentIncl φ) ≫ S.map
    have hg'_incl : cellAttachmentIncl φ ≫ g' = S.map := by
      simp [g']
    have : SimplyConnectedSpace (cellAttachment φ) :=
      ((eHomeo.toHomotopyEquiv.isWeakHomotopyEquivalence).isNConnected 2).simplyConnectedSpace_iff
        le_rfl |>.1 S.sc
    exact
      { ι := PEmpty.{1}, fin := inferInstance, attach := φ
        next :=
          { space := cellAttachment φ, t2 := inferInstance, sc := inferInstance
            base := cellAttachmentIncl φ S.base
            fg := isFinitelyGeneratedMod_singularHomology_cellAttachment φ S.fg
            map := g'
            map_base := (ConcreteCategory.congr_hom hg'_incl S.base).trans S.map_base
            conn := fun _ hle ↦ by
              obtain rfl : m = 0 := by omega
              exact isNConnected_one_of_simplyConnected g'.hom }
        space_eq := rfl, incl := cellAttachmentIncl φ, incl_eq := (Category.comp_id _).symm
        incl_base := rfl, incl_comp := hg'_incl, isIso_of_ge := fun _ ↦ hiso }

private def ftRec {X : TopCat.{0}} [SimplyConnectedSpace X] {x₀ : X} {N : ℕ}
    (hX : ∀ q ≤ N, isFinitelyGeneratedMod ((Hℤ q).obj X)) :
    (m : ℕ) → FTStage X x₀ N m
  | 0 => ftStageZero X x₀ N
  | m + 1 => (buildFTStep hX m (ftRec hX m)).next

private theorem exists_cwComplex_finite_of_rel {X : Type*} [TopologicalSpace X] [T2Space X]
    {D : Set X} (hD : D = ∅) (rcw : Topology.RelCWComplex (Set.univ : Set X) D)
    (hfin : ∀ k : ℕ, Finite (rcw.cell k)) :
    ∃ (instCW : Topology.CWComplex (Set.univ : Set X)),
      ∀ k : ℕ, Finite (@Topology.RelCWComplex.cell X _ (Set.univ : Set X) ∅
        (@Topology.CWComplex.instRelCWComplex X _ (Set.univ : Set X) instCW) k) := by
  subst hD
  refine ⟨{ cell := rcw.cell
            map := rcw.map
            source_eq := rcw.source_eq
            continuousOn := rcw.continuousOn
            continuousOn_symm := rcw.continuousOn_symm
            pairwiseDisjoint' := rcw.pairwiseDisjoint'
            mapsTo' := fun n i ↦ by simpa using rcw.mapsTo n i
            closed' := fun A hA h ↦ rcw.closed' A hA ⟨h, by simp⟩
            union' := by simpa using rcw.union' }, hfin⟩

/-- **Finite-Type Homological CW Approximation (Hatcher, Proposition 4C.1)**
(`\label{thm:ph-cw-approx}`): for every simply connected space `X : TopCat.{0}`, `x₀ : X`, and
`N : ℕ` such that `H_q(X; ℤ)` is finitely generated for all `q ≤ N`, there exists a Hausdorff
CW complex `K : TopCat.{0}` with finitely many cells in every dimension and an `N`-connected map
`g : K ⟶ X` sending a basepoint of `K` to `x₀`. -/
theorem exists_finiteType_cwApprox {X : TopCat.{0}} [SimplyConnectedSpace X] (x₀ : X) (N : ℕ)
    (hX : ∀ q ≤ N, isFinitelyGeneratedMod
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj X)) :
    ∃ (K : TopCat.{0}) (_ : T2Space K) (_ : Topology.CWComplex (Set.univ : Set K))
      (g : K ⟶ X),
      (∀ k : ℕ, Finite (Topology.RelCWComplex.cell (Set.univ : Set K) k)) ∧
      g.hom.IsNConnected N := by
  let st : (m : ℕ) → FTStage X x₀ N m := ftRec hX
  let step (m : ℕ) : FTStep X x₀ N m (st m) := buildFTStep hX m (st m)
  let towerObj : ℕ → TopCat.{0}
    | 0 => ⊥_ TopCat.{0}
    | m + 1 => (st m).space
  let towerStep : (m : ℕ) → (towerObj m ⟶ towerObj (m + 1))
    | 0 => initial.to _
    | m + 1 => (step m).incl
  let tower : ℕ ⥤ TopCat.{0} := Functor.ofSequence towerStep
  have htower_step : ∀ m : ℕ, tower.map (homOfLE (Order.le_succ (m + 1))) = (step m).incl :=
    fun m ↦ Functor.ofSequence_map_homOfLE_succ towerStep (m + 1)
  let K : TopCat.{0} := colimit tower
  let towerMap : (m : ℕ) → (tower.obj m ⟶ X)
    | 0 => initial.to X
    | m + 1 => (st m).map
  let coc : Cocone tower :=
    { pt := X
      ι := NatTrans.ofSequence towerMap fun m ↦ by
        cases m with
        | zero => exact initial.hom_ext _ _
        | succ m =>
          refine (congrArg (· ≫ towerMap (m + 2)) (htower_step m)).trans ?_
          exact (step m).incl_comp.trans (Category.comp_id _).symm }
  let g : K ⟶ X := colimit.desc tower coc
  have hcolim_g : ∀ m : ℕ, colimit.ι tower (m + 1) ≫ g = (st m).map :=
    fun m ↦ colimit.ι_desc coc (m + 1)
  -- Equip `K` with its categorical `TopCat.CWComplex` structure.
  let attachAt : (m : ℕ) →
      AttachCells.{0} (TopCat.RelativeCWComplex.basicCell m)
        (tower.map (homOfLE (Order.le_succ m)))
    | 0 => (cellAttachmentAttachCells cwApproximationVertexAttachingMap).ofArrowIso
        (Arrow.isoMk (Iso.refl _) (Iso.refl _) (initial.hom_ext _ _))
    | m + 1 => (cellAttachmentAttachCells (step m).attach).ofArrowIso
        (Arrow.isoMk (Iso.refl _) (eqToIso (step m).space_eq.symm) (by
          change 𝟙 _ ≫ tower.map (homOfLE (Order.le_succ (m + 1))) =
            cellAttachmentIncl (step m).attach ≫ (eqToIso (step m).space_eq.symm).hom
          rw [Category.id_comp, htower_step m, (step m).incl_eq]
          rfl))
  let cw : TopCat.CWComplex K :=
    { F := tower
      isoBot := Iso.refl _
      incl := (colimit.cocone tower).ι
      isColimit := colimit.isColimit tower
      fac := initial.hom_ext _ _
      attachCells := fun m _ ↦ attachAt m }
  have : T2Space K := cw.t2Space
  have hcw_fin : ∃ (_ : Topology.CWComplex (Set.univ : Set K)),
      ∀ k : ℕ, Finite (Topology.RelCWComplex.cell (Set.univ : Set K) k) :=
    exists_cwComplex_finite_of_rel (Set.range_eq_empty _) cw.toRelCWComplex fun k ↦ by
      cases k with
      | zero =>
        exact Finite.of_equiv PUnit.{1} (cw.toRelCWComplexCellEquiv 0).symm
      | succ m =>
        have : Finite (step m).ι := (step m).fin
        exact Finite.of_equiv (step m).ι (cw.toRelCWComplexCellEquiv (m + 1)).symm
  obtain ⟨instCW, hfin⟩ := hcw_fin
  -- Every map in `tower` from index `N + 1` onward is an isomorphism, so `colimit.ι tower (N + 1)`
  -- is an isomorphism!
  have hiso_step : ∀ m : ℕ, N ≤ m → IsIso (tower.map (homOfLE (Order.le_succ (m + 1)))) := by
    intro m hm
    rw [htower_step m]
    exact (step m).isIso_of_ge hm
  have hiso_le : ∀ {a b : ℕ}, N + 1 ≤ a → ∀ (hab : a ≤ b), IsIso (tower.map (homOfLE hab)) := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base =>
      rw [show homOfLE (le_refl a) = 𝟙 a from rfl, tower.map_id]
      infer_instance
    | succ b hab ih =>
      have hcomp : tower.map (homOfLE (hab.trans (Nat.le_succ b))) =
          tower.map (homOfLE hab) ≫ tower.map (homOfLE (Order.le_succ b)) := by
        rw [← tower.map_comp]
        rfl
      rw [hcomp]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ ih (hiso_step m (by omega))
  have hiso_ι : IsIso (colimit.ι tower (N + 1)) := by
    let backCoc : Cocone tower :=
      { pt := tower.obj (N + 1)
        ι :=
          { app := fun j ↦
              if h : j ≤ N + 1 then tower.map (homOfLE h)
              else @inv _ _ _ _ _ (hiso_le le_rfl (by omega : N + 1 ≤ j))
            naturality := fun i j hij ↦ by
              have hij' : i ≤ j := leOfHom hij
              by_cases hi : i ≤ N + 1
              · by_cases hj : j ≤ N + 1
                · simp only [hi, hj, ↓reduceDIte, Functor.const_obj_obj, Functor.const_obj_map]
                  rw [Category.comp_id, ← tower.map_comp]
                  rfl
                · simp only [hi, hj, ↓reduceDIte, Functor.const_obj_obj, Functor.const_obj_map]
                  have := hiso_le le_rfl (by omega : N + 1 ≤ j)
                  rw [Category.comp_id, IsIso.comp_inv_eq, ← tower.map_comp]
                  rfl
              · by_cases hj : j ≤ N + 1
                · omega
                · simp only [hi, hj, ↓reduceDIte, Functor.const_obj_obj, Functor.const_obj_map]
                  have := hiso_le le_rfl (by omega : N + 1 ≤ i)
                  have := hiso_le le_rfl (by omega : N + 1 ≤ j)
                  rw [Category.comp_id, IsIso.comp_inv_eq, IsIso.eq_inv_comp, ← tower.map_comp]
                  rfl } }
    refine ⟨colimit.desc tower backCoc, ?_, colimit.hom_ext fun j ↦ ?_⟩
    · rw [colimit.ι_desc]
      dsimp only [backCoc]
      rw [dite_eq_left le_rfl, show homOfLE (le_refl (N + 1)) = 𝟙 (N + 1) from rfl, tower.map_id]
    · rw [colimit.ι_desc_assoc, Category.comp_id]
      dsimp only [backCoc]
      split_ifs with hj
      · exact colimit.w tower (homOfLE hj)
      · have := hiso_le le_rfl (by omega : N + 1 ≤ j)
        rw [IsIso.inv_comp_eq]
        exact (colimit.w tower (homOfLE (by omega : N + 1 ≤ j))).symm
  have hconn_g : g.hom.IsNConnected N := by
    cases N with
    | zero =>
      refine ⟨fun y ↦ ⟨colimit.ι tower 1 (st 0).base, PathConnectedSpace.joined _ y⟩,
        fun _ hk ↦ absurd hk (by omega), fun k hk x ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      have : Subsingleton (π_ 0 X (g x)) :=
        (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (g x)).1 inferInstance
      exact fun _ ↦ ⟨HomotopyGroup.pi0EquivZerothHomotopy.symm ⟦x⟧, Subsingleton.elim _ _⟩
    | succ N' =>
      have hw : (colimit.ι tower (N' + 1 + 1)).hom.IsWeakHomotopyEquivalence :=
        (TauCeti.TopCat.mem_weakEquivalences_iff _).1 (TauCeti.TopCat.weakEquivalences.of_isIso _)
      have hcomp_eq : g.hom.comp (colimit.ι tower (N' + 1 + 1)).hom = (st (N' + 1)).map.hom := by
        ext x
        exact ConcreteCategory.congr_hom (hcolim_g (N' + 1)) x
      exact (hw.isNConnected_comp_iff' (g := g.hom)).1
        (hcomp_eq.symm ▸ (st (N' + 1)).conn (by omega) le_rfl)
  exact ⟨K, inferInstance, inferInstance, g, hfin, hconn_g⟩

/-! ### 4. Serre Fibration Homology Finiteness over Arbitrary Simply Connected Bases -/

/-- **Serre Fibration Homology Finite Generation over Simply Connected Bases**
(`\label{thm:ph-cw-serre-fib}`): if `p : E ⟶ B` is a Serre fibration over a simply connected
space `B : TopCat.{0}` such that `H_q(B; ℤ)` is finitely generated for all `q ≤ N` and every fibre
`p⁻¹(b)` has finitely generated `H_q(p⁻¹(b); ℤ)` for all `q ≤ N`, then `H_n(E; ℤ)` is finitely
generated for all `n ≤ N`. -/
theorem isFinitelyGeneratedMod_singularHomology_of_serreFibration
    {E B : TopCat.{0}} [SimplyConnectedSpace B]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (N : ℕ)
    (hB : ∀ q ≤ N, isFinitelyGeneratedMod
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj B))
    (hfib : ∀ (b : B) (q : ℕ), q ≤ N →
      isFinitelyGeneratedMod
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of (p ⁻¹' {b} : Set E)))) :
    ∀ n ≤ N, isFinitelyGeneratedMod
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj E) := by
  intro n hn
  obtain ⟨b₀⟩ : Nonempty B := inferInstance
  let M : ℕ := max N 1
  have hBM : ∀ q ≤ M, isFinitelyGeneratedMod ((Hℤ q).obj B) := fun q hq ↦ by
    by_cases hqN : q ≤ N
    · exact hB q hqN
    · obtain rfl : q = 1 := by omega
      have hsub : ∀ k < 2, Subsingleton (HomotopyGroup (Fin k) B b₀) := fun k hk ↦ by
        interval_cases k
        · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero b₀).1 inferInstance
        · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
      exact isFinitelyGeneratedMod.prop_of_isZero
        (TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
          (X := B) hsub ℤ (by omega) (by omega))
  obtain ⟨K, _, _, g, hfin, hg⟩ := exists_finiteType_cwApprox b₀ M hBM
  let E' : TopCat.{0} := TopCat.of { x : K × E // g x.1 = p x.2 }
  let p' : E' ⟶ K := TopCat.pullbackFst g p
  have hfib' : ∀ (k : K) (q : ℕ), q ≤ N →
      isFinitelyGeneratedMod ((Hℤ q).obj (TopCat.of (p' ⁻¹' {k} : Set E'))) := fun k q hq ↦
    isFinitelyGeneratedMod.prop_of_iso
      ((Hℤ q).mapIso (p.fiberPullbackFstIso g k)).symm (hfib (g k) q hq)
  have hE'_fg : isFinitelyGeneratedMod ((Hℤ n).obj E') :=
    isFinitelyGeneratedMod_singularHomology_of_serreFibration_cw hfin
      (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp g) N hfib' n hn
  have hepi : Epi ((Hℤ n).map (TopCat.pullbackSnd g p)) :=
    (isNConnected_pullbackSnd hp (le_max_right N 1) hg).epi_singularHomologyMap ℤ
      (hn.trans (le_max_left N 1))
  exact isFinitelyGeneratedMod.prop_of_epi ((Hℤ n).map (TopCat.pullbackSnd g p)) hE'_fg

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.FiniteTypeCW

end
