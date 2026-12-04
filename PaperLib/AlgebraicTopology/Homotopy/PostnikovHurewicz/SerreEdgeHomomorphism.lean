/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreSpectralEdge
public import TauCeti.Topology.CWComplex.Classical.Zero
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Naturality

/-!
# The Serre Edge Homomorphism and Serre-Class Edge Persistence

This module proves that for any Serre fibration `p : E ⟶ B` over a simply connected base `B`
(both CW and arbitrary via CW approximation) and any commutative ring `R`, the fibre inclusion
`H_n(p⁻¹(b₀); R) ⟶ H_n(E; R)` factors through an isomorphism `H_n(p⁻¹(b₀); R) ≅ E²_{0, n}`,
the iterated edge epimorphism `edgeToInfty : E²_{0, n} ↠ E^{2+n}_{0, n}`, the identification
`E^{2+n}_{0, n} ≅ F_0 H_n(E; R)`, and the abutment filtration inclusion
`F_0 H_n(E; R) ⟶ H_n(E; R)`.

Combining this factorization with the abstract Serre-class edge persistence theorem of
`SerreEdgePersistence` yields the topological Serre-class edge persistence theorem: whenever every
off-edge entry `E²_{p, q}` with `p + q ∈ {n, n + 1}` and `(p, q) ≠ (0, n)` belongs to a Serre
class `P`, the fibre inclusion `H_n(p⁻¹(b₀); R) ⟶ H_n(E; R)` is a `P`-isomorphism.

## Main results

* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.exists_fiberInclusion_eq_edgeComposite_cw`:
  factorization of `H_n(p.fiberι b₀)` through `edgeToInfty` over a simply connected CW complex.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.exists_fiberInclusion_eq_edgeComposite`:
  the same factorization over an arbitrary simply connected base space.
* `isoModSerre_singularHomologyMap_fiberIota_of_pageTwo`:
  Serre-class edge persistence for Serre fibrations over simply connected spaces.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294, Chapter I and Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex AlgebraicTopology ComposableArrows
  Metric Set Topology Topology.RelCWComplex unitInterval

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

section EdgeHomomorphism

variable {E B : TopCat.{u}} {p : E ⟶ B}

private theorem hBot_serre [T2Space B] [CWComplex (univ : Set B)] (p : E ⟶ B) (R : Type u)
    [Ring R] :
    ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero (((TauCeti.TopCat.serreSpectralObject (univ : Set B) p R).H m).obj
        (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))) := fun i hi m ↦
  CochainComplex.isZero_spectralObject_H_bot _ _ i m
    ((TauCeti.chainFiltration _ _ i).isZero_homology_of_eq_bot
      (TauCeti.singularChainFiltration_eq_bot (ModuleCat.of R R)
        (TauCeti.preimageSkeleton_eq_empty p (by omega))) m)

private theorem isIso_edgeStep_of_isZero {C : Type*} [Category* C] [Abelian C]
    (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E) (n : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hZero : IsZero ((E.page r hr).X (r, (n : ℤ) - r + 1))) :
    IsIso (edgeStep E hE n r hr) := by
  have hd : (E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)) = 0 := hZero.eq_of_src _ _
  have hcol := isColimitEdgeStep E hE n r hr
  let g : (E.page (r + 1) (by omega)).X (0, (n : ℤ)) ⟶ (E.page r hr).X (0, (n : ℤ)) :=
    hcol.desc (CokernelCofork.ofπ (𝟙 _) (by rw [hd, zero_comp]))
  have hfac : edgeStep E hE n r hr ≫ g = 𝟙 _ :=
    hcol.fac (CokernelCofork.ofπ (𝟙 _) (by rw [hd, zero_comp])) WalkingParallelPair.one
  refine ⟨⟨g, hfac, ?_⟩⟩
  refine (cancel_epi (edgeStep E hE n r hr)).1 ?_
  rw [← Category.assoc, hfac, Category.id_comp, Category.comp_id]

private theorem isIso_edgeToInfty_of_isZero {C : Type*} [Category* C] [Abelian C]
    (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E) (n : ℕ)
    (hZero : ∀ k q : ℤ, 0 < k → IsZero ((E.page 2 le_rfl).X (k, q))) :
    IsIso (edgeToInfty E hE n) := by
  suffices ∀ m : ℕ, IsIso (edgeIter E hE n m) from this n
  intro m
  induction m with
  | zero =>
    rw [edgeIter_zero]
    infer_instance
  | succ m ih =>
    rw [edgeIter_succ]
    have hpage : IsZero ((E.page (2 + (m : ℤ)) (by omega)).X
        (2 + (m : ℤ), (n : ℤ) - (2 + (m : ℤ)) + 1)) :=
      SpectralSequence.isZero_page_X_of_le E le_rfl
        (hZero (2 + (m : ℤ)) ((n : ℤ) - (2 + (m : ℤ)) + 1) (by omega))
        (2 + (m : ℤ)) (by omega)
    have : IsIso (edgeStep E hE n (2 + (m : ℤ)) (by omega)) :=
      isIso_edgeStep_of_isZero E hE n (2 + (m : ℤ)) (by omega) hpage
    infer_instance

private theorem filtrationAbutmentIso_naturality {Y₁ Y₂ : TopCat.{u}} {R : Type u} [Ring R]
    {X₁ : ℤ → Set Y₁} {X₂ : ℤ → Set Y₂} (hX₁ : Monotone X₁) (hX₂ : Monotone X₂)
    (g : Y₁ ⟶ Y₂) (hg : ∀ q, Set.MapsTo g (X₁ q) (X₂ q)) (n : ℕ) :
    let Cfun := (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)
    let F₁ := TauCeti.chainFiltration Cfun X₁
    let F₂ := TauCeti.chainFiltration Cfun X₂
    let hF₁ := TauCeti.monotone_chainFiltration Cfun hX₁
    let hF₂ := TauCeti.monotone_chainFiltration Cfun hX₂
    let α := TauCeti.chainFiltrationMap (𝟙 Cfun) hX₁ hX₂ g hg
    ((CochainComplex.spectralObjectMap α).hom (-(n : ℤ))).app
        (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (CochainComplex.filtrationAbutmentIso F₂ hF₂ (-(n : ℤ))).hom ≫
      (extendHomologyIso (Cfun.obj Y₂) ComplexShape.embeddingDownNat
        (j' := -(n : ℤ)) (by simp)).hom =
    (CochainComplex.filtrationAbutmentIso F₁ hF₁ (-(n : ℤ))).hom ≫
      (extendHomologyIso (Cfun.obj Y₁) ComplexShape.embeddingDownNat
        (j' := -(n : ℤ)) (by simp)).hom ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map g := by
  intro Cfun F₁ F₂ hF₁ hF₂ α
  rw [CochainComplex.filtrationAbutmentIso_hom, CochainComplex.filtrationAbutmentIso_hom]
  simp only [Category.assoc]
  rw [reassoc_of%
    CochainComplex.spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom α
      (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) (-(n : ℤ))]
  have hcok :
      cokernel.map ((CochainComplex.filtrationFunctor F₁ hF₁).map (homOfLE bot_le))
          ((CochainComplex.filtrationFunctor F₂ hF₂).map (homOfLE bot_le))
          (α.app ⊥) (α.app ⊤) (α.naturality (homOfLE bot_le)) ≫
        cokernel.desc ((CochainComplex.filtrationFunctor F₂ hF₂).map (homOfLE bot_le))
          (CochainComplex.filtrationFunctorArrow F₂ hF₂ ⊤)
          (by rw [CochainComplex.filtrationFunctor_map_bot, zero_comp]) =
      cokernel.desc ((CochainComplex.filtrationFunctor F₁ hF₁).map (homOfLE bot_le))
          (CochainComplex.filtrationFunctorArrow F₁ hF₁ ⊤)
          (by rw [CochainComplex.filtrationFunctor_map_bot, zero_comp]) ≫
        extendMap (Cfun.map g) ComplexShape.embeddingDownNat := by
    refine coequalizer.hom_ext ?_
    change cokernel.π _ ≫ cokernel.map _ _ _ _ _ ≫ cokernel.desc _ _ _ =
      cokernel.π _ ≫ cokernel.desc _ _ _ ≫ extendMap (Cfun.map g) ComplexShape.embeddingDownNat
    rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, cokernel.π_desc_assoc]
    have hcomp := TauCeti.chainFiltrationMap_app_comp (𝟙 Cfun) hX₁ hX₂ g hg ⊤
    simpa only [NatTrans.id_app, Category.comp_id] using hcomp
  rw [← HomologicalComplex.homologyMap_comp_assoc, hcok,
    HomologicalComplex.homologyMap_comp_assoc,
    extendHomologyIso_hom_naturality (Cfun.map g) ComplexShape.embeddingDownNat (j' := -(n : ℤ))
      (by simp)]
  rfl

private theorem map_zero_mem_skeletonLT_one [T2Space B] [CWComplex (univ : Set B)]
    (j₀ : cell (univ : Set B) 0) :
    map 0 j₀ 0 ∈ (skeletonLT (univ : Set B) (1 : ℕ∞) : Set B) :=
  CWComplex.mem_skeletonLT_iff.2 ⟨0, by norm_num, j₀, 0, by simp, rfl⟩

/-- The inclusion of a fibre over a `0`-cell centre `map 0 j₀ 0` into the `0`-skeleton preimage
`E_0 = p⁻¹(X^0)`. -/
private def fiberToZeroSkeleton [T2Space B] [CWComplex (univ : Set B)] (p : E ⟶ B)
    (j₀ : cell (univ : Set B) 0) :
    p.fiber (map 0 j₀ 0) ⟶
      (TopPair.ofSubset (TauCeti.preimageSkeleton (univ : Set B) p 0)).snd :=
  let hmem : ∀ e : p.fiber (map 0 j₀ 0), e.1 ∈ TauCeti.preimageSkeleton (univ : Set B) p 0 :=
    fun e ↦ by
      rw [TauCeti.preimageSkeleton_def, Set.mem_preimage]
      change p e.1 ∈ (skeletonLT (univ : Set B) (1 : ℕ∞) : Set B)
      rw [Set.mem_singleton_iff.1 e.2]
      exact map_zero_mem_skeletonLT_one j₀
  TopCat.ofHom ⟨fun e ↦ ⟨e.1, hmem e⟩, continuous_subtype_val.subtype_mk hmem⟩

private theorem isIso_singularHomologyπ_of_isEmpty (P : TopPair.{u}) [IsEmpty P.snd]
    (R : Type u) [Ring R] (n : ℕ) :
    IsIso (P.singularHomologyπ (ModuleCat.of R R) n) :=
  inferInstance

private theorem fiberToZeroSkeleton_comp_subsetMap [T2Space B] [CWComplex (univ : Set B)]
    (p : E ⟶ B) (j₀ : cell (univ : Set B) 0) :
    fiberToZeroSkeleton p j₀ ≫
      (TopPair.ofSubset (TauCeti.preimageSkeleton (univ : Set B) p 0)).map =
      p.fiberι (map 0 j₀ 0) :=
  TopCat.hom_ext <| ContinuousMap.ext fun e ↦ (TopCat.Hom.fiberι_apply p (map 0 j₀ 0) e).symm

/-- Over a `0`-cell `j₀`, the fibre inclusion `H_n(p⁻¹(χ_{j₀}(0))) ⟶ H_n(E_0) ⟶ H_n(E_0, E_{-1})`
equals `u ≫ cellSummand Λ R 0 n j₀` for an automorphism `u` of `H_n(p⁻¹(χ_{j₀}(0)))`. -/
private theorem exists_iso_comp_cellSummand_zero [T2Space B] [CWComplex (univ : Set B)]
    (Λ : TauCeti.LiftingFunction p.hom) (R : Type u) [CommRing R]
    (j₀ : cell (univ : Set B) 0) (n : ℕ) :
    ∃ u : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (p.fiber (map 0 j₀ 0)) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (p.fiber (map 0 j₀ 0)),
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (fiberToZeroSkeleton p j₀) ≫
        (TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
          (by omega : (-1 : ℤ) ≤ 0))).singularHomologyπ (ModuleCat.of R R) n ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) n)
          (TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := (univ : Set B))
            (p := p) 0 (-1) rfl)) ≫
        eqToHom (congrArg
          ((TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) 0).singularHomology
            (ModuleCat.of R R)) (zero_add n).symm) =
      u.hom ≫ cellSummand Λ R 0 n j₀ := by
  let F₀ := p.fiber (map 0 j₀ 0)
  let Hn := (singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)
  let PSk := TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) 0
  let hpairEq := TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair
    (C := (univ : Set B)) (p := p) 0 (-1) rfl
  let P0 := TopPair.ofSubset
    (CartesianMonoidalCategory.fst (diskTop.{u} 0) F₀ ⁻¹' sphereSub.{u} 0)
  have : IsEmpty P0.snd := by
    refine ⟨fun x ↦ ?_⟩
    have hx : (x.1.1 : ULiftRn.{u} 0) ∈ sphere (0 : ULiftRn.{u} 0) 1 := x.2
    rw [mem_sphere_zero_iff_norm] at hx
    have h0 : ‖(x.1.1 : ULiftRn.{u} 0)‖ = 0 := by
      rw [Subsingleton.elim (x.1.1 : ULiftRn.{u} 0) 0, norm_zero]
    linarith
  let h0 : F₀ ≅ P0.fst := TopCat.isoOfHomeo
    { toFun := fun e ↦ (⟨0, mem_closedBall_self zero_le_one⟩, e)
      invFun := fun z ↦ z.2, left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Prod.ext (Subtype.ext (Subsingleton.elim _ _)) rfl
      continuous_toFun := continuous_const.prodMk continuous_id
      continuous_invFun := continuous_snd }
  have hπ0 : IsIso (P0.singularHomologyπ (ModuleCat.of R R) n) :=
    isIso_singularHomologyπ_of_isEmpty P0 R n
  let u : Hn.obj F₀ ≅ Hn.obj F₀ :=
    Hn.mapIso h0 ≪≫ @asIso _ _ _ _ (P0.singularHomologyπ (ModuleCat.of R R) n) hπ0 ≪≫
      eqToIso (congrArg (P0.singularHomology (ModuleCat.of R R)) (zero_add n).symm) ≪≫
      (thetaDisk R 0 n F₀).symm
  refine ⟨u, ?_⟩
  let φ : P0 ⟶ PSk := cellTriv Λ 0 j₀ ≫ TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) 0 j₀
  have hπ_nat :
      Hn.map (h0.hom ≫ TopPair.Hom.fst φ) ≫ PSk.singularHomologyπ (ModuleCat.of R R) n ≫
        eqToHom (congrArg (PSk.singularHomology (ModuleCat.of R R)) (zero_add n).symm) =
      u.hom ≫ cellSummand Λ R 0 n j₀ := by
    rw [Functor.map_comp, Category.assoc]
    have hnat := TopPair.singularHomologyπ_naturality φ (R := ModuleCat.of R R) n
    dsimp only [u, Iso.trans_hom, Iso.symm_hom, asIso_hom, Functor.mapIso_hom, eqToIso.hom]
    rw [cellSummand_def, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    have hcomp_map : TopPair.singularHomologyMap φ (ModuleCat.of R R) (0 + n) =
        TopPair.singularHomologyMap (cellTriv Λ 0 j₀) (ModuleCat.of R R) (0 + n) ≫
        TopPair.singularHomologyMap
          (TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) 0 j₀)
          (ModuleCat.of R R) (0 + n) := TopPair.singularHomologyMap_comp ..
    rw [← hcomp_map]
    have hdeg : TopPair.singularHomologyMap φ (ModuleCat.of R R) n ≫
          eqToHom (congrArg (PSk.singularHomology (ModuleCat.of R R)) (zero_add n).symm) =
        eqToHom (congrArg (P0.singularHomology (ModuleCat.of R R)) (zero_add n).symm) ≫
          TopPair.singularHomologyMap φ (ModuleCat.of R R) (0 + n) :=
      (fun (a b : ℕ) (h : a = b) ↦ by
        subst h
        simp : ∀ (a b : ℕ) (h : a = b),
        TopPair.singularHomologyMap φ (ModuleCat.of R R) b ≫
          eqToHom (congrArg (PSk.singularHomology (ModuleCat.of R R)) h.symm) =
        eqToHom (congrArg (P0.singularHomology (ModuleCat.of R R)) h.symm) ≫
          TopPair.singularHomologyMap φ (ModuleCat.of R R) a) (0 + n) n (zero_add n)
    refine congrArg (Hn.map h0.hom ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hnat).trans <|
      (Category.assoc _ _ _).trans <|
      congrArg (P0.singularHomologyπ (ModuleCat.of R R) n ≫ ·) hdeg
  let hmem1 : ∀ e : F₀, e.1 ∈ p ⁻¹' (skeletonLT (univ : Set B) (1 : ℕ∞) : Set B) := fun e ↦ by
    change p e.1 ∈ (skeletonLT (univ : Set B) (1 : ℕ∞) : Set B)
    rw [Set.mem_singleton_iff.1 e.2]
    exact map_zero_mem_skeletonLT_one j₀
  let inclPSk : F₀ ⟶ PSk.fst := TopCat.ofHom ⟨fun e ↦ ⟨e.1, hmem1 e⟩,
    continuous_subtype_val.subtype_mk hmem1⟩
  have hhtpy : (h0.hom ≫ TopPair.Hom.fst φ).hom.Homotopic inclPSk.hom := by
    let γ₀ : C(I, B) := ContinuousMap.const I (map 0 j₀ 0)
    have hγ₀ : ∀ e : F₀, γ₀ 0 = p.hom e.1 := fun e ↦ (Set.mem_singleton_iff.1 e.2).symm
    have hmem2 : ∀ q : I × F₀,
        Λ.lift q.2.1 γ₀ (hγ₀ q.2) (σ q.1) ∈ p ⁻¹' (skeletonLT (univ : Set B) (1 : ℕ∞) : Set B) :=
      fun q ↦ by
        change p (Λ.lift q.2.1 γ₀ (hγ₀ q.2) (σ q.1)) ∈
          (skeletonLT (univ : Set B) (1 : ℕ∞) : Set B)
        rw [Λ.apply_lift q.2.1 γ₀ (hγ₀ q.2) (σ q.1)]
        exact map_zero_mem_skeletonLT_one j₀
    refine ⟨{
      toFun := fun q ↦ ⟨Λ.lift q.2.1 γ₀ (hγ₀ q.2) (σ q.1), hmem2 q⟩
      continuous_toFun :=
        (continuous_eval.comp
          ((Λ.continuous_lift (continuous_subtype_val.comp continuous_snd)
            continuous_const fun q ↦ hγ₀ q.2).prodMk
            (continuous_symm.comp continuous_fst))).subtype_mk hmem2
      map_zero_left := fun e ↦ Subtype.ext <| by
        dsimp only
        rw [unitInterval.symm_zero]
        have hpath : γ₀ =
            (cellRadialPath 0 j₀ ⟨0, mem_closedBall_self zero_le_one⟩).toContinuousMap := by
          rw [cellRadialPath_zero]
          rfl
        have h1 : Λ.lift e.1 γ₀ (hγ₀ e) 1 =
            (Λ.transport (cellRadialPath 0 j₀ ⟨0, mem_closedBall_self zero_le_one⟩) e).1 :=
          (congrFun (congrArg DFunLike.coe (Λ.lift_congr rfl hpath _ _)) 1).trans
            (Λ.transport_apply_coe (cellRadialPath 0 j₀ ⟨0, mem_closedBall_self zero_le_one⟩)
              e).symm
        have h2 : ((h0.hom ≫ TopPair.Hom.fst φ) e).1 =
            (TopPair.Hom.fst (cellTriv Λ 0 j₀) (⟨0, mem_closedBall_self zero_le_one⟩, e)).1.2 :=
          TauCeti.TopCat.coe_cellDiskPullbackPairMap_fst_apply 0 j₀
            (TopPair.Hom.fst (cellTriv Λ 0 j₀) (⟨0, mem_closedBall_self zero_le_one⟩, e))
        exact h1.trans
          ((cellTriv_fst_apply_snd Λ 0 j₀ ⟨0, mem_closedBall_self zero_le_one⟩ e).symm.trans
            h2.symm)
      map_one_left := fun e ↦ Subtype.ext <| by
        dsimp only
        rw [unitInterval.symm_one]
        exact Λ.lift_zero e.1 γ₀ (hγ₀ e) }⟩
  have hfstEq : (TopPair.ofSubset (TauCeti.preimageSkeleton (univ : Set B) p 0)).snd = PSk.fst :=
    congrArg (fun P : TopPair.{u} ↦ P.fst) hpairEq
  have hhom_eq :
      Hn.map (h0.hom ≫ TopPair.Hom.fst φ) =
      Hn.map (fiberToZeroSkeleton p j₀) ≫ eqToHom (congrArg Hn.obj hfstEq) := by
    refine (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := h0.hom ≫ TopPair.Hom.fst φ) (g := inclPSk) hhtpy.some (ModuleCat.of R R) n).trans ?_
    have hfEq : inclPSk = fiberToZeroSkeleton p j₀ ≫ eqToHom hfstEq := by
      have hS : TauCeti.preimageSkeleton (univ : Set B) p 0 =
          p ⁻¹' (skeletonLT (univ : Set B) (1 : ℕ∞) : Set B) :=
        TauCeti.preimageSkeleton_def (C := (univ : Set B)) p 0
      have hsub : ∀ {S T : Set E} (h : S = T) (f : F₀ ⟶ TopCat.of T) (g : F₀ ⟶ TopCat.of S),
          (∀ e, (f e).1 = (g e).1) →
          f = g ≫ eqToHom (congrArg (fun A : Set E ↦ TopCat.of A) h) := by
        rintro S _ rfl f g hfg
        exact TopCat.hom_ext <| ContinuousMap.ext fun e ↦ Subtype.ext (hfg e)
      exact hsub hS inclPSk (fiberToZeroSkeleton p j₀) fun _ ↦ rfl
    rw [hfEq, Functor.map_comp, eqToHom_map]
    change HomologicalComplex.homologyMap
        (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
          (fiberToZeroSkeleton p j₀) ≫ eqToHom _) n = _
    rw [HomologicalComplex.homologyMap_comp]
    exact congrArg (Hn.map (fiberToZeroSkeleton p j₀) ≫ ·)
      (eqToHom_map (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ n) _)
  rw [← hπ_nat, hhom_eq, Category.assoc]
  congr 1
  have hgen : ∀ (P : TopPair.{u})
      (hP : TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
        (by omega : (-1 : ℤ) ≤ 0)) = P),
      (TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
        (by omega : (-1 : ℤ) ≤ 0))).singularHomologyπ (ModuleCat.of R R) n ≫
        eqToHom (congrArg (fun Q : TopPair.{u} ↦ Q.singularHomology (ModuleCat.of R R) n) hP) =
      eqToHom (congrArg Hn.obj (congrArg (fun Q : TopPair.{u} ↦ Q.fst) hP)) ≫
        P.singularHomologyπ (ModuleCat.of R R) n := by
    rintro _ rfl
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (hgen PSk hpairEq)).trans (Category.assoc _ _ _)

/-- On the `0`-cell `j₀`, the edge map `H_n(p⁻¹(χ_{j₀}(0)); R) ⟶ E¹_{0, n} ↠ E²_{0, n}` is an
isomorphism for any Hurewicz fibration with lifting function `Λ` over a simply connected CW
complex. -/
private theorem isIso_fiberToSecondPage_of_liftingFunction [T2Space B] [CWComplex (univ : Set B)]
    [SimplyConnectedSpace B] (Λ : TauCeti.LiftingFunction p.hom) (R : Type u) [CommRing R]
    (j₀ : cell (univ : Set B) 0) (n : ℕ) :
    let X := TauCeti.TopCat.serreSpectralObject (univ : Set B) p R
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
        (fiberToZeroSkeleton p j₀) ≫
      (TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
        (by omega : (-1 : ℤ) ≤ 0))).singularHomologyπ (ModuleCat.of R R) n ≫
      (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
        (1 - (n : ℤ), -1) (-1) 0 rfl rfl (-(n : ℤ)) (by
          dsimp
          omega) n rfl).inv ≫
      cohomEdgeStep X (hBot_serre p R) n 2 le_rfl) := by
  intro X
  let hBot := hBot_serre p R
  let hX := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
  let Hn := (singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)
  let pi0 := (TopPair.ofInclusion (hX (by omega : (-1 : ℤ) ≤ 0))).singularHomologyπ
    (ModuleCat.of R R) n
  let eFP := TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R) hX
    (1 - (n : ℤ), -1) (-1) 0 rfl rfl (-(n : ℤ)) (by
      dsimp
      omega) n rfl
  let b₀ : B := map 0 j₀ 0
  let M := Hn.obj (p.fiber b₀)
  let K : ChainComplex (ModuleCat.{u} R) ℕ :=
    ((tensorRight M).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (TauCeti.cellularChainComplex (univ : Set B) (ModuleCat.of R R))
  let row : ChainComplex (ModuleCat.{u} R) ℕ := serreFirstPageRow p R n
  let eRow : row ≅ K :=
    serreFirstPageRowIsoCellularChainComplexOfLifting Λ R b₀ n ≪≫
      (cellularChainComplexTensorIso (univ : Set B) R M).symm
  obtain ⟨u, hu⟩ := exists_iso_comp_cellSummand_zero Λ R j₀ n
  have hsc_id : scFiberTransIso Λ R b₀ (map 0 j₀ 0) n = Iso.refl _ :=
    Iso.ext (scFiberTransIso_self Λ R b₀ n)
  have hcell_eq :
      Hn.map (fiberToZeroSkeleton p j₀) ≫ pi0 ≫ eFP.inv =
      u.hom ≫ Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ M) j₀ ≫
        (preimageSkeletonIsoCoprod Λ R b₀ 0 n).hom ≫
        (serreFirstPageXIsoPreimagePair p R 0 n).inv ≫
        eqToHom (serreFirstPageRow_X p R n 0) ≫
        eqToHom (congrArg
          (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2 le_rfl).X)
          (Prod.ext (by omega) (by omega))) := by
    have hι := iota_preimageSkeletonIsoCoprod_hom Λ R b₀ 0 n j₀
    rw [hsc_id, Iso.refl_hom, Category.id_comp] at hι
    let Rtail := (serreFirstPageXIsoPreimagePair p R 0 n).inv ≫
      eqToHom (serreFirstPageRow_X p R n 0) ≫
      eqToHom (congrArg
        (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2 le_rfl).X)
        (show (1 - (n : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ) - 1) = (1 - (n : ℤ), -1) from
          Prod.ext (by omega) (by omega)))
    have hpair := congrArg (· ≫ Rtail) hu
    have hRHS : (u.hom ≫ cellSummand Λ R 0 n j₀) ≫ Rtail =
        u.hom ≫ Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ M) j₀ ≫
          (preimageSkeletonIsoCoprod Λ R b₀ 0 n).hom ≫ Rtail := by
      rw [← hι]
      simp only [Category.assoc]
      rfl
    have hTailEq :
        (pi0 ≫ eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) n)
          (TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := (univ : Set B))
            (p := p) 0 (-1) rfl)) ≫
        eqToHom (congrArg
          ((TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) 0).singularHomology
            (ModuleCat.of R R)) (zero_add n).symm)) ≫ Rtail =
        pi0 ≫ eFP.inv := by
      dsimp only [pi0, eFP, Rtail]
      rw [serreFirstPageXIsoPreimagePair_inv]
      simp only [Category.assoc, eqToHom_trans_assoc]
      congr 1
      have hgen : ∀ (P₁ P₂ : ℤ × ℤ) (hP : P₁ = P₂) (m₁ m₂ : ℕ) (hm : m₁ = m₂)
          (a₁ a₂ : ℤ) (ha : a₁ = a₂) (b₁ b₂ : ℤ) (hb : b₁ = b₂)
          (h1a : a₁ = P₁.2) (h1b : b₁ = P₁.2 + 1) (h2a : a₂ = P₂.2) (h2b : b₂ = P₂.2 + 1)
          (h1 : (-(m₁ : ℤ)) = P₁.1 + P₁.2) (h2 : (-(m₂ : ℤ)) = P₂.1 + P₂.2),
          eqToHom (by
            subst hm ha hb
            rfl) ≫
          (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R) hX
            P₁ a₁ b₁ h1a h1b (-(m₁ : ℤ)) h1 m₁ rfl).inv ≫
            eqToHom (congrArg (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2
              le_rfl).X) hP) =
          (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R) hX
            P₂ a₂ b₂ h2a h2b (-(m₂ : ℤ)) h2 m₂ rfl).inv := by
        rintro P₁ _ rfl m₁ _ rfl a₁ _ rfl b₁ _ rfl _ _ _ _ _ _
        simp
      simpa only [eqToHom_trans, eqToHom_trans_assoc, Category.assoc] using
        hgen (1 - (n : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ) - 1) (1 - (n : ℤ), -1)
          (Prod.ext (by omega) (by omega)) (0 + n) n (zero_add n)
          (((0 : ℕ) : ℤ) - 1) (-1) (by omega) (((0 : ℕ) : ℤ) - 1 + 1) 0 (by omega)
          rfl rfl rfl rfl (by omega) (by
            dsimp
            omega)
    exact ((congrArg (_ ≫ ·) hTailEq.symm).trans (Category.assoc _ _ _).symm).trans
      (hpair.trans hRHS)
  have : IsIso (row.iCycles 0) :=
    (row.sc 0).isIso_iCycles (row.shape 0 _ fun h ↦ by
      change (ComplexShape.down ℕ).next 0 + 1 = 0 at h
      omega)
  have hstep_row : ∃ eH : row.homology 0 ≅
      ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 3 (by omega)).X
        (1 - (n : ℤ), -1),
      eqToHom (serreFirstPageRow_X p R n 0) ≫
        eqToHom (congrArg
          (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2 le_rfl).X)
          (Prod.ext (by omega) (by omega))) ≫
        cohomEdgeStep X hBot n 2 le_rfl =
      row.pOpcycles 0 ≫ row.isoHomologyι₀.inv ≫ eH.hom := by
    let E₂ := (TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2 le_rfl
    let pq : ℤ × ℤ := (1 - (n : ℤ), -1)
    let eX0 : row.X 0 ≅ E₂.X pq :=
      eqToIso ((serreFirstPageRow_X p R n 0).trans
        (congrArg E₂.X (Prod.ext (by
          dsimp only [pq]
          omega) (by
          dsimp only [pq]
          omega))))
    have hprevE : (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq = (1 - (n : ℤ) - 2, 0) :=
      (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev_eq' (by
        simp only [pq, ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]
        exact ⟨by omega, by omega⟩)
    let eX1 : row.X 1 ≅ E₂.X ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq) :=
      eqToIso ((serreFirstPageRow_X p R n 1).trans (by
        rw [hprevE]
        exact congrArg E₂.X (Prod.ext (by omega) (by omega))))
    have hd_eq : row.d 1 0 ≫ eX0.hom = eX1.hom ≫ (E₂.sc pq).f := by
      have h1 : (1 - (n : ℤ) - 2 * ((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ) - 1) =
          (ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq := by
        rw [hprevE]
        exact Prod.ext (by omega) (by omega)
      have h0 : (1 - (n : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ) - 1) = pq :=
        Prod.ext (by
          dsimp only [pq]
          omega) (by
          dsimp only [pq]
          omega)
      dsimp only [eX0, eX1, eqToIso.hom]
      change row.d 1 0 ≫ eqToHom ((serreFirstPageRow_X p R n 0).trans (congrArg E₂.X h0)) =
        eqToHom ((serreFirstPageRow_X p R n 1).trans (congrArg E₂.X h1)) ≫
          E₂.d ((ComplexShape.up' (⟨2, -1⟩ : ℤ × ℤ)).prev pq) pq
      rw [serreFirstPageRow_d]
      have hcongr : ∀ {i i' j j' : ℤ × ℤ} (hi : i = i') (hj : j = j'),
          E₂.d i j = eqToHom (congrArg E₂.X hi) ≫ E₂.d i' j' ≫ eqToHom (congrArg E₂.X hj.symm) := by
        rintro i _ j _ rfl rfl
        simp
      rw [hcongr h1 h0]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← Category.assoc, eqToHom_trans]
    have hiCyc : IsIso (E₂.iCycles pq) := isIso_iCycles_cohomEdge X hBot n 2 le_rfl
    have : IsIso ((E₂.sc pq).iCycles) := hiCyc
    have hcomp0 : row.d 1 0 ≫ eX0.hom ≫ cohomEdgeStep X hBot n 2 le_rfl = 0 := by
      rw [← Category.assoc, hd_eq, Category.assoc, cohomEdgeStep_eq]
      have hto : (E₂.sc pq).f ≫ inv (E₂.sc pq).iCycles = (E₂.sc pq).toCycles := by
        rw [IsIso.comp_inv_eq]
        exact (E₂.sc pq).toCycles_i.symm
      change eX1.hom ≫ (E₂.sc pq).f ≫ inv (E₂.sc pq).iCycles ≫ (E₂.sc pq).homologyπ ≫ _ = 0
      rw [← Category.assoc (E₂.sc pq).f, hto, ShortComplex.toCycles_comp_homologyπ_assoc, zero_comp,
        comp_zero]
    have hcolimE : IsColimit (CokernelCofork.ofπ (eX0.hom ≫ cohomEdgeStep X hBot n 2 le_rfl)
        hcomp0) := by
      let S := E₂.sc pq
      have hfacW : ∀ {W : ModuleCat.{u} R} (w : row.X 0 ⟶ W) (_ : row.d 1 0 ≫ w = 0),
          S.toCycles ≫ (S.iCycles ≫ eX0.inv ≫ w) = 0 := fun w hw ↦ by
        rw [← Category.assoc, S.toCycles_i, ← Category.assoc]
        have h1 : S.f ≫ eX0.inv = eX1.inv ≫ row.d 1 0 := by
          dsimp only [S]
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hd_eq]
        rw [h1, Category.assoc, hw, comp_zero]
      have hdesc : ∀ {W : ModuleCat.{u} R} (w : row.X 0 ⟶ W) (hw : row.d 1 0 ≫ w = 0),
          (eX0.hom ≫ cohomEdgeStep X hBot n 2 le_rfl) ≫
            ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).iso
              2 (2 + 1) pq rfl le_rfl).inv ≫
            S.homologyIsCokernel.desc (CokernelCofork.ofπ (S.iCycles ≫ eX0.inv ≫ w)
              (hfacW w hw)) = w := fun w hw ↦ by
        rw [cohomEdgeStep_eq]
        dsimp only [pq]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        have hfac : S.homologyπ ≫ S.homologyIsCokernel.desc
            (CokernelCofork.ofπ (S.iCycles ≫ eX0.inv ≫ w) (hfacW w hw)) =
            S.iCycles ≫ eX0.inv ≫ w := S.homologyIsCokernel.fac _ WalkingParallelPair.one
        change eX0.hom ≫ inv S.iCycles ≫ S.homologyπ ≫ _ = w
        rw [hfac, IsIso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      refine CokernelCofork.IsColimit.ofπ _ _
        (fun {W} w hw ↦ ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).iso
            2 (2 + 1) pq rfl le_rfl).inv ≫
          S.homologyIsCokernel.desc (CokernelCofork.ofπ (S.iCycles ≫ eX0.inv ≫ w) (hfacW w hw)))
        (fun w hw ↦ hdesc w hw) fun w hw m hm ↦ by
        exact (cancel_epi (eX0.hom ≫ cohomEdgeStep X hBot n 2 le_rfl)).1
          (hm.trans (hdesc w hw).symm)
    have hcolimR : IsColimit (CokernelCofork.ofπ (row.pOpcycles 0 ≫ row.isoHomologyι₀.inv)
        (by rw [← Category.assoc, row.d_pOpcycles 1 0, zero_comp])) :=
      (row.opcyclesIsCokernel 1 0 (by simp)).ofIsoColimit
        (Cofork.ext row.isoHomologyι₀.symm rfl)
    refine ⟨hcolimR.coconePointUniqueUpToIso hcolimE, ?_⟩
    have hfac := IsColimit.comp_coconePointUniqueUpToIso_hom hcolimR hcolimE WalkingParallelPair.one
    change (row.pOpcycles 0 ≫ row.isoHomologyι₀.inv) ≫ _ = eX0.hom ≫ cohomEdgeStep X hBot n 2 le_rfl
      at hfac
    simpa only [eX0, eqToIso.hom, eqToHom_trans_assoc, Category.assoc] using hfac.symm
  obtain ⟨eH, hstep_row⟩ := hstep_row
  have hcomp_eRow :
      Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ M) j₀ ≫
        (preimageSkeletonIsoCoprod Λ R b₀ 0 n).hom ≫
        (serreFirstPageXIsoPreimagePair p R 0 n).inv ≫
        row.pOpcycles 0 ≫ row.isoHomologyι₀.inv =
      ((λ_ M).inv ≫
        (Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ ModuleCat.of R R) j₀ ▷ M) ≫
        ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) 0).inv ▷ M) ≫
        eqToHom (congrArg (tensorRight M).obj
          (TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of R R) 0).symm) ≫
        K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫
      HomologicalComplex.homologyMap eRow.inv 0 := by
    have hnat : row.pOpcycles 0 ≫ row.isoHomologyι₀.inv ≫
        HomologicalComplex.homologyMap eRow.hom 0 =
        eRow.hom.f 0 ≫ K.pOpcycles 0 ≫ K.isoHomologyι₀.inv := by
      rw [← HomologicalComplex.p_opcyclesMap_assoc eRow.hom 0,
        ← ChainComplex.isoHomologyι₀_inv_naturality eRow.hom]
    have hf0 := serreFirstPageRowIsoCellularChainComplexOfLifting_hom_f_zero Λ R b₀ n j₀
    rw [← cancel_mono (HomologicalComplex.homologyMap eRow.hom 0)]
    simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
      HomologicalComplex.homologyMap_id, Category.comp_id]
    rw [hnat]
    have hL :
        Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ M) j₀ ≫
          (preimageSkeletonIsoCoprod Λ R b₀ 0 n).hom ≫
          (serreFirstPageXIsoPreimagePair p R 0 n).inv ≫
          eRow.hom.f 0 ≫ K.pOpcycles 0 ≫ K.isoHomologyι₀.inv =
        (Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ M) j₀ ≫
          (preimageSkeletonIsoCoprod Λ R b₀ 0 n).hom ≫
          (serreFirstPageXIsoPreimagePair p R 0 n).inv ≫ eRow.hom.f 0) ≫
          K.pOpcycles 0 ≫ K.isoHomologyι₀.inv := by simp only [Category.assoc]
    rw [hL]
    dsimp only [eRow]
    rw [hf0]
    simp only [Category.assoc]
    rfl
  have htot :
      Hn.map (fiberToZeroSkeleton p j₀) ≫ pi0 ≫ eFP.inv ≫ cohomEdgeStep X hBot n 2 le_rfl =
      u.hom ≫
        (((λ_ M).inv ≫
          (Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ ModuleCat.of R R) j₀ ▷ M) ≫
          ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) 0).inv ▷ M) ≫
          eqToHom (congrArg (tensorRight M).obj
            (TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of R R) 0).symm) ≫
          K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫
        HomologicalComplex.homologyMap eRow.inv 0) ≫ eH.hom := by
    have hL :
        Hn.map (fiberToZeroSkeleton p j₀) ≫ pi0 ≫ eFP.inv ≫ cohomEdgeStep X hBot n 2 le_rfl =
        (Hn.map (fiberToZeroSkeleton p j₀) ≫ pi0 ≫ eFP.inv) ≫
          cohomEdgeStep X hBot n 2 le_rfl :=
      (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
    refine hL.trans ((congrArg (· ≫ cohomEdgeStep X hBot n 2 le_rfl) hcell_eq).trans ?_)
    simp only [Category.assoc]
    rw [hstep_row]
    have hM :
        Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ M) j₀ ≫
          (preimageSkeletonIsoCoprod Λ R b₀ 0 n).hom ≫
          (serreFirstPageXIsoPreimagePair p R 0 n).inv ≫
          row.pOpcycles 0 ≫ row.isoHomologyι₀.inv ≫ eH.hom =
        (Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ M) j₀ ≫
          (preimageSkeletonIsoCoprod Λ R b₀ 0 n).hom ≫
          (serreFirstPageXIsoPreimagePair p R 0 n).inv ≫
          row.pOpcycles 0 ≫ row.isoHomologyι₀.inv) ≫ eH.hom := by simp only [Category.assoc]
    rw [hM, hcomp_eRow]
    simp only [Category.assoc]
  rw [htot]
  have := isIso_zeroCell_to_homologyZero R M j₀
  have : IsIso (HomologicalComplex.homologyMap eRow.inv 0) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ 0).map_isIso eRow.inv
  infer_instance

/-- **Factorization of the fibre inclusion through the Serre edge homomorphism (CW base).**
For any Serre fibration `p : E ⟶ B` over a simply connected CW complex `B`, basepoint `b₀ : B`,
commutative ring `R`, and `n : ℕ`, there exists an isomorphism
`eFib : H_n(p⁻¹(b₀); R) ≅ E²_{0, n}` such that `H_n(p.fiberι b₀)` equals
`eFib.hom ≫ edgeToInfty ≫ homologicalSerreEdgeInftyIso.hom ≫ abutmentFiltrationι 0 (-n) ≫
filtrationAbutmentIso.hom ≫ extendHomologyIso.hom`. -/
theorem exists_fiberInclusion_eq_edgeComposite_cw [T2Space B] [CWComplex (univ : Set B)]
    [SimplyConnectedSpace B] (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [CommRing R]
    (b₀ : B) (n : ℕ) :
    ∃ eFib : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (p.fiber b₀) ≅ ((homologicalSerreSS p R).page 2 le_rfl).X (0, (n : ℤ)),
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map (p.fiberι b₀) =
        eFib.hom ≫
        edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
        (homologicalSerreEdgeInftyIso hp R n).hom ≫
        (TauCeti.TopCat.serreSpectralObject (univ : Set B) p R).abutmentFiltrationι 0 (-(n : ℤ)) ≫
        (CochainComplex.filtrationAbutmentIso
          (TauCeti.chainFiltration
            ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R))
            (TauCeti.preimageSkeleton (univ : Set B) p))
          (TauCeti.monotone_chainFiltration
            ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R))
            (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p))
          (-(n : ℤ))).hom ≫
        (extendHomologyIso
          (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj E)
          ComplexShape.embeddingDownNat (j' := -(n : ℤ)) (by simp)).hom := by
  obtain ⟨j₀⟩ := nonempty_cell_zero b₀
  let Cfun := (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  let Hn := (singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)
  let X := TauCeti.TopCat.serreSpectralObject (univ : Set B) p R
  let hX := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
  let FE := TauCeti.chainFiltration Cfun (TauCeti.preimageSkeleton (univ : Set B) p)
  let hFE := TauCeti.monotone_chainFiltration Cfun hX
  let hBot := hBot_serre p R
  let p' := mappingPathProj p
  let X' := TauCeti.TopCat.serreSpectralObject (univ : Set B) p' R
  let hX' := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p'
  let hBot' := hBot_serre p' R
  let φSS := serreSpectralSequenceMappingPathMap (univ : Set B) p R
  let eFP := TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R) hX
    (1 - (n : ℤ), -1) (-1) 0 rfl rfl (-(n : ℤ)) (by
      dsimp
      omega) n rfl
  let eFP' := TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R) hX'
    (1 - (n : ℤ), -1) (-1) 0 rfl rfl (-(n : ℤ)) (by
      dsimp
      omega) n rfl
  let pi0 := (TopPair.ofInclusion (hX (by omega : (-1 : ℤ) ≤ 0))).singularHomologyπ
    (ModuleCat.of R R) n
  let pi0' := (TopPair.ofInclusion (hX' (by omega : (-1 : ℤ) ≤ 0))).singularHomologyπ
    (ModuleCat.of R R) n
  let ψ := Hn.map (fiberToZeroSkeleton p j₀) ≫ pi0 ≫ eFP.inv ≫ cohomEdgeStep X hBot n 2 le_rfl
  let ψ' := Hn.map (fiberToZeroSkeleton p' j₀) ≫ pi0' ≫ eFP'.inv ≫ cohomEdgeStep X' hBot' n 2 le_rfl
  have hψ' : IsIso ψ' :=
    isIso_fiberToSecondPage_of_liftingFunction (p := p')
      (TauCeti.MappingPathSpace.endpointLiftingFunction p.hom) R j₀ n
  have hmaps : ∀ q : ℤ, Set.MapsTo (mappingPathIncl p)
      (TauCeti.preimageSkeleton (univ : Set B) p q)
      (TauCeti.preimageSkeleton (univ : Set B) p' q) :=
    mapsTo_mappingPathIncl_preimageSkeleton (univ : Set B) p
  have hcomm : ψ ≫ ((φSS.hom 3 (by omega)).f (1 - (n : ℤ), -1)) =
      Hn.map ((mappingPathIncl_commSq p).fiberMap (map 0 j₀ 0)) ≫ ψ' := by
    let stepM := TauCeti.filteredSpaceStepMap hX hX' (mappingPathIncl p) hmaps
      (by omega : (-1 : ℤ) ≤ 0)
    have hfp_inv : eFP.inv ≫ ((φSS.hom 2 le_rfl).f (1 - (n : ℤ), -1)) =
        TopPair.singularHomologyMap stepM (ModuleCat.of R R) n ≫ eFP'.inv := by
      dsimp only [φSS, eFP, eFP']
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact serreSpectralSequenceMappingPathMap_firstPageXIso_hom (univ : Set B) p R
        (1 - (n : ℤ), -1) (-1) 0 rfl rfl (-(n : ℤ)) (by
          dsimp
          omega) n rfl
    have htail : (pi0 ≫ eFP.inv ≫ cohomEdgeStep X hBot n 2 le_rfl) ≫
          ((φSS.hom 3 (by omega)).f (1 - (n : ℤ), -1)) =
        Hn.map (TopPair.Hom.fst stepM) ≫ pi0' ≫ eFP'.inv ≫ cohomEdgeStep X' hBot' n 2 le_rfl := by
      have h1 : (eFP.inv ≫ cohomEdgeStep X hBot n 2 le_rfl) ≫
            ((φSS.hom (2 + 1) (by omega)).f (1 - (n : ℤ), -1)) =
          TopPair.singularHomologyMap stepM (ModuleCat.of R R) n ≫
            eFP'.inv ≫ cohomEdgeStep X' hBot' n 2 le_rfl := by
        rw [Category.assoc, ← cohomEdgeStep_naturality X hBot hBot' φSS n 2 le_rfl,
          ← Category.assoc, hfp_inv, Category.assoc]
      have hπ := TopPair.singularHomologyπ_naturality stepM (R := ModuleCat.of R R) n
      exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h1).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hπ.symm).trans (Category.assoc _ _ _)
    have hfib_sq :
        fiberToZeroSkeleton p j₀ ≫ TopPair.Hom.fst stepM =
        (mappingPathIncl_commSq p).fiberMap (map 0 j₀ 0) ≫ fiberToZeroSkeleton p' j₀ :=
      TopCat.hom_ext <| ContinuousMap.ext fun e ↦ Subtype.ext <|
        (TauCeti.filteredSpaceStepMap_fst_apply hX hX' (mappingPathIncl p) hmaps
          (by omega : (-1 : ℤ) ≤ 0) (fiberToZeroSkeleton p j₀ e)).trans
          (show (mappingPathIncl p) (fiberToZeroSkeleton p j₀ e).1 = _ from
            ((mappingPathIncl_commSq p).fiberMap_apply_coe (map 0 j₀ 0) e).symm)
    have hmap_sq : Hn.map (fiberToZeroSkeleton p j₀) ≫ Hn.map (TopPair.Hom.fst stepM) =
        Hn.map ((mappingPathIncl_commSq p).fiberMap (map 0 j₀ 0)) ≫
          Hn.map (fiberToZeroSkeleton p' j₀) :=
      (Hn.map_comp _ _).symm.trans ((congrArg Hn.map hfib_sq).trans (Hn.map_comp _ _))
    exact (Category.assoc _ _ _).trans <|
      (congrArg (Hn.map (fiberToZeroSkeleton p j₀) ≫ ·) htail).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hmap_sq).trans (Category.assoc _ _ _)
  have : IsIso (((φSS.hom 3 (by omega)).f (1 - (n : ℤ), -1))) :=
    isIso_serreSpectralSequenceMappingPathMap_hom_f (univ : Set B) hp R 3 (by omega) _
  have hfib_iso : IsIso (Hn.map ((mappingPathIncl_commSq p).fiberMap (map 0 j₀ 0))) :=
    (isWeakHomotopyEquivalence_mappingPathIncl_fiberMap hp (map 0 j₀ 0)).isIso_singularHomologyMap
      (ModuleCat.of R R) n
  have : IsIso (ψ ≫ ((φSS.hom 3 (by omega)).f (1 - (n : ℤ), -1))) := by
    rw [hcomm]
    exact IsIso.comp_isIso' hfib_iso hψ'
  have hψ : IsIso ψ := IsIso.of_isIso_comp_right ψ ((φSS.hom 3 _).f (1 - (n : ℤ), -1))
  -- Compare with the constant-from-0 filtration on the single fibre `F = p⁻¹(map 0 j₀ 0)`
  let Fib : TopCat.{u} := p.fiber (map 0 j₀ 0)
  let f : Fib ⟶ E := p.fiberι (map 0 j₀ 0)
  let XF : ℤ → Set Fib := fun q ↦ if q < 0 then ∅ else univ
  have hXF : Monotone XF := by
    intro a b hab
    dsimp only [XF]
    split_ifs with ha hb hb
    · exact Subset.rfl
    · exact empty_subset _
    · omega
    · exact Subset.rfl
  have hmapsF : ∀ q : ℤ, Set.MapsTo f (XF q) (TauCeti.preimageSkeleton (univ : Set B) p q) := by
    intro q e he
    dsimp only [XF] at he
    split_ifs at he with hq
    · exact False.elim he
    · refine hX (by omega : (0 : ℤ) ≤ q) ?_
      rw [TauCeti.preimageSkeleton_def, Set.mem_preimage]
      change p (f e) ∈ (skeletonLT (univ : Set B) (1 : ℕ∞) : Set B)
      rw [show f e = e.1 from TopCat.Hom.fiberι_apply p (map 0 j₀ 0) e,
        Set.mem_singleton_iff.1 e.2]
      exact map_zero_mem_skeletonLT_one j₀
  let FF := TauCeti.chainFiltration Cfun XF
  let hFF := TauCeti.monotone_chainFiltration Cfun hXF
  let XFObj := CochainComplex.spectralObject (CochainComplex.filtrationFunctor FF hFF)
  let αF := TauCeti.chainFiltrationMap (𝟙 Cfun) hXF hX f hmapsF
  let φObj : XFObj ⟶ X := CochainComplex.spectralObjectMap αF
  let SSF := TauCeti.filteredSpaceSpectralSequence (ModuleCat.of R R) hXF
  let φF : SSF ⟶ TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R :=
    TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of R R) hXF hX f hmapsF
  have hBotF : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((XFObj.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))) := fun i hi m ↦
    CochainComplex.isZero_spectralObject_H_bot FF hFF i m
      ((FF i).isZero_homology_of_eq_bot
        (TauCeti.singularChainFiltration_eq_bot (ModuleCat.of R R)
          (show XF i = ∅ by simp [XF, show i < 0 by omega])) m)
  have hPage2ZeroF : ∀ pq : ℤ × ℤ, pq.2 ≠ -1 → IsZero ((SSF.page 2 le_rfl).X pq) := by
    intro pq hpq
    by_cases hpos : 0 < pq.1 + pq.2
    · exact TauCeti.isZero_filteredSpaceSpectralSequence_page_two_X (ModuleCat.of R R) hXF pq hpos
    · have hle : 0 ≤ -(pq.1 + pq.2) := by omega
      lift -(pq.1 + pq.2) to ℕ using hle with m hm
      have e := TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R) hXF
        pq pq.2 (pq.2 + 1) rfl rfl (pq.1 + pq.2) rfl m (by omega)
      have hsame : XF pq.2 = XF (pq.2 + 1) := by
        dsimp only [XF]
        split_ifs
        · rfl
        · omega
        · omega
        · rfl
      have hzPair : IsZero ((TopPair.ofInclusion
          (hXF (by omega : pq.2 ≤ pq.2 + 1))).singularHomology (ModuleCat.of R R) m) := by
        have hgen : ∀ (S₁ S₂ : Set Fib) (h : S₁ ⊆ S₂), S₁ = S₂ →
            IsZero ((TopPair.ofInclusion h).singularHomology (ModuleCat.of R R) m) := by
          rintro S _ _ rfl
          exact TopPair.isZero_singularHomology_ofInclusion_self (ModuleCat.of R R) S m
        exact hgen (XF pq.2) (XF (pq.2 + 1)) (hXF (by omega : pq.2 ≤ pq.2 + 1)) hsame
      exact hzPair.of_iso e
  let SSFHom : HomologicalSpectralSequence (ModuleCat.{u} R) 2 :=
    homologicalReindex 2 (by omega) SSF
  have hFQF : IsFirstQuadrant SSFHom := by
    intro k q hk
    rw [homologicalReindex_page_X]
    rcases hk with hk | hq
    · exact SpectralSequence.isZero_page_X_of_le SSF le_rfl
        (hPage2ZeroF (1 - 2 * k - q, k - 1) (by omega)) 3 (by omega)
    · have hpos : 0 < (1 - 2 * k - q) + (k - 1) ∨ k ≠ 0 := by omega
      rcases hpos with hpos | hne
      · exact SpectralSequence.isZero_page_X_of_le SSF le_rfl
          (TauCeti.isZero_filteredSpaceSpectralSequence_page_two_X (ModuleCat.of R R) hXF _ hpos)
          3 (by omega)
      · exact SpectralSequence.isZero_page_X_of_le SSF le_rfl
          (hPage2ZeroF (1 - 2 * k - q, k - 1) (by omega)) 3 (by omega)
  have hZeroFHom : ∀ k q : ℤ, 0 < k → IsZero ((SSFHom.page 2 le_rfl).X (k, q)) := fun k q hk ↦ by
    rw [homologicalReindex_page_X]
    exact SpectralSequence.isZero_page_X_of_le SSF le_rfl
      (hPage2ZeroF (1 - 2 * k - q, k - 1) (by omega)) 3 (by omega)
  let eFPF := TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R) hXF
    (1 - (n : ℤ), -1) (-1) 0 rfl rfl (-(n : ℤ)) (by
      dsimp
      omega) n rfl
  let pi0F := (TopPair.ofInclusion (hXF (by omega : (-1 : ℤ) ≤ 0))).singularHomologyπ
    (ModuleCat.of R R) n
  have hEmptyF : IsEmpty (TopPair.ofInclusion (hXF (by omega : (-1 : ℤ) ≤ 0))).snd :=
    ⟨fun x ↦ by
      have hx := x.2
      simp [XF] at hx⟩
  have hpi0F : IsIso pi0F := isIso_singularHomologyπ_of_isEmpty _ R n
  let eFib0 : Fib ≅ (TopPair.ofInclusion (hXF (by omega : (-1 : ℤ) ≤ 0))).fst :=
    TopCat.isoOfHomeo
      { toFun := fun x ↦ ⟨x, by simp [XF]⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        continuous_toFun := continuous_id.subtype_mk (fun _ ↦ by simp [XF])
        continuous_invFun := continuous_subtype_val }
  let stepMF := TauCeti.filteredSpaceStepMap hXF hX f hmapsF (by omega : (-1 : ℤ) ≤ 0)
  have hSq1 : Hn.map eFib0.hom ≫ pi0F ≫ eFPF.inv ≫ ((φF.hom 2 le_rfl).f (1 - (n : ℤ), -1)) =
      Hn.map (fiberToZeroSkeleton p j₀) ≫ pi0 ≫ eFP.inv := by
    have hfp : eFPF.inv ≫ ((φF.hom 2 le_rfl).f (1 - (n : ℤ), -1)) =
        TopPair.singularHomologyMap stepMF (ModuleCat.of R R) n ≫ eFP.inv := by
      dsimp only [φF, eFPF, eFP]
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact TauCeti.filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality (ModuleCat.of R R)
        hXF hX f hmapsF (1 - (n : ℤ), -1) (-1) 0 rfl rfl (-(n : ℤ)) (by
          dsimp
          omega) n rfl
    have hπ := TopPair.singularHomologyπ_naturality stepMF (R := ModuleCat.of R R) n
    have htop : eFib0.hom ≫ TopPair.Hom.fst stepMF = fiberToZeroSkeleton p j₀ :=
      TopCat.hom_ext <| ContinuousMap.ext fun e ↦ Subtype.ext <|
        (TauCeti.filteredSpaceStepMap_fst_apply hXF hX f hmapsF (by omega : (-1 : ℤ) ≤ 0)
          (eFib0.hom e)).trans (TopCat.Hom.fiberι_apply p (map 0 j₀ 0) e)
    have hstep1 : pi0F ≫ TopPair.singularHomologyMap stepMF (ModuleCat.of R R) n ≫ eFP.inv =
        Hn.map (TopPair.Hom.fst stepMF) ≫ pi0 ≫ eFP.inv := by
      dsimp only [pi0F, pi0]
      rw [← Category.assoc, ← hπ]
      exact Category.assoc _ _ _
    exact (congrArg (Hn.map eFib0.hom ≫ ·)
      ((congrArg (pi0F ≫ ·) hfp).trans hstep1)).trans
      (by
        rw [← Category.assoc, ← Hn.map_comp, htop]
        rfl)
  have hPage3EqF :
      (SSF.page 3 (by omega)).X (1 - (n : ℤ), -1) = (SSFHom.page 2 le_rfl).X (0, (n : ℤ)) := by
    rw [homologicalReindex_page_X]
    exact congrArg ((SSF.page 3 (by omega)).X) (Prod.ext (by omega) rfl)
  have hPage3EqE :
      ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 3 (by omega)).X
        (1 - (n : ℤ), -1) = ((homologicalSerreSS p R).page 2 le_rfl).X (0, (n : ℤ)) := by
    rw [homologicalSerreSS_page_X]
    exact congrArg
      (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 3 (by omega)).X)
      (Prod.ext (by omega) rfl)
  have hPageInftyEqF :
      (SSFHom.page (2 + n) (by omega)).X (0, (n : ℤ)) =
      (SSF.page (3 + (n : ℤ)) (by omega)).X (1 - (n : ℤ), -1) := by
    rw [homologicalReindex_page_X]
    have hgen : ∀ (r₁ r₂ : ℤ) (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (_ : r₁ = r₂)
        (p₁ p₂ : ℤ × ℤ) (_ : p₁ = p₂),
        (SSF.page r₁ hr₁).X p₁ = (SSF.page r₂ hr₂).X p₂ := by
      rintro r₁ _ _ _ rfl p₁ _ rfl
      rfl
    exact hgen ((2 + (n : ℤ)) + 1) (3 + (n : ℤ)) (by omega) (by omega) (by omega)
      (1 - 2 * 0 - (n : ℤ), 0 - 1) (1 - (n : ℤ), -1) (Prod.ext (by omega) rfl)
  have hPageInftyEqE :
      ((homologicalSerreSS p R).page (2 + n) (by omega)).X (0, (n : ℤ)) =
      ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page
        (3 + (n : ℤ)) (by omega)).X (1 - (n : ℤ), -1) := by
    rw [homologicalSerreSS_page_X]
    have hgen : ∀ (r₁ r₂ : ℤ) (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (_ : r₁ = r₂)
        (p₁ p₂ : ℤ × ℤ) (_ : p₁ = p₂),
        ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page r₁ hr₁).X p₁ =
        ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r₂ hr₂).X p₂ := by
      rintro r₁ _ _ _ rfl p₁ _ rfl
      rfl
    exact hgen ((2 + (n : ℤ)) + 1) (3 + (n : ℤ)) (by omega) (by omega) (by omega)
      (1 - 2 * 0 - (n : ℤ), 0 - 1) (1 - (n : ℤ), -1) (Prod.ext (by omega) rfl)
  let φFHom : SSFHom ⟶ homologicalSerreSS p R := homologicalReindexMap 2 (by omega) φF
  have hSq23 :
      ((φF.hom 2 le_rfl).f (1 - (n : ℤ), -1)) ≫ cohomEdgeStep X hBot n 2 le_rfl ≫
        eqToHom hPage3EqE ≫
        edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
        eqToHom hPageInftyEqE =
      cohomEdgeStep XFObj hBotF n 2 le_rfl ≫ eqToHom hPage3EqF ≫
        edgeToInfty SSFHom hFQF n ≫ eqToHom hPageInftyEqF ≫
        ((φF.hom (3 + (n : ℤ)) (by omega)).f (1 - (n : ℤ), -1)) := by
    have hstep := cohomEdgeStep_naturality XFObj hBotF hBot φF n 2 le_rfl
    have hedge := edgeIter_naturality hFQF (isFirstQuadrant_homologicalSerreSS hp R) φFHom n n
    have h3 : ((φF.hom (2 + 1) (by omega)).f (1 - (n : ℤ), -1)) ≫ eqToHom hPage3EqE =
        eqToHom hPage3EqF ≫ ((φFHom.hom 2 le_rfl).f (0, (n : ℤ))) := by
      rw [homologicalReindexMap_hom_f]
      have hgen : ∀ (P₁ P₂ : ℤ × ℤ) (hP : P₁ = P₂),
          ((φF.hom (2 + 1) (by omega)).f P₁) ≫
            eqToHom (congrArg ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page
              (2 + 1) (by omega)).X hP) =
          eqToHom (congrArg (SSF.page (2 + 1) (by omega)).X hP) ≫
            ((φF.hom (2 + 1) (by omega)).f P₂) := by
        rintro P₁ _ rfl
        simp
      have hP : (1 - (n : ℤ), -1) =
          CochainComplex.homologicalFiltrationBidegreeEquiv (0, (n : ℤ)) := by
        rw [CochainComplex.homologicalFiltrationBidegreeEquiv_apply]
        exact Prod.ext (by omega) rfl
      exact hgen _ _ hP
    have hinf : ((φFHom.hom (2 + n) (by omega)).f (0, (n : ℤ))) ≫ eqToHom hPageInftyEqE =
        eqToHom hPageInftyEqF ≫ ((φF.hom (3 + (n : ℤ)) (by omega)).f (1 - (n : ℤ), -1)) := by
      rw [homologicalReindexMap_hom_f]
      have hgen : ∀ (r₁ r₂ : ℤ) (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (hr : r₁ = r₂)
          (P₁ P₂ : ℤ × ℤ) (hP : P₁ = P₂),
          ((φF.hom r₁ hr₁).f P₁) ≫ eqToHom (by
            subst hr hP
            rfl) =
          eqToHom (by
            subst hr hP
            rfl) ≫ ((φF.hom r₂ hr₂).f P₂) := by
        rintro r₁ _ _ _ rfl P₁ _ rfl
        simp
      have hP : CochainComplex.homologicalFiltrationBidegreeEquiv (0, (n : ℤ)) =
          (1 - (n : ℤ), -1) := by
        rw [CochainComplex.homologicalFiltrationBidegreeEquiv_apply]
        exact Prod.ext (by omega) rfl
      exact hgen ((2 + (n : ℤ)) + 1) (3 + (n : ℤ)) (by omega) (by omega) (by omega) _ _ hP
    rw [← Category.assoc ((φF.hom 2 le_rfl).f _), hstep, Category.assoc,
      ← Category.assoc ((φF.hom (2 + 1) _).f _), h3, Category.assoc,
      ← Category.assoc ((φFHom.hom 2 le_rfl).f _), hedge, Category.assoc, hinf]
  have hF0 : IsZero ((XFObj.H (-(n : ℤ) + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (((-1 : ℤ) - (3 + (n : ℤ)) + 2 : ℤ) : EInt))))) :=
    hBotF ((-1 : ℤ) - (3 + (n : ℤ)) + 2) (by omega) (-(n : ℤ) + 1)
  have hFtopEq : FF ((-1 : ℤ) + (3 + (n : ℤ)) - 1) = ⊤ :=
    TauCeti.chainFiltration_eq_top Cfun (show XF ((-1 : ℤ) + (3 + (n : ℤ)) - 1) = univ by
      simp [XF, show ¬ (-1 : ℤ) + (3 + (n : ℤ)) - 1 < 0 by omega])
  have hF3 : IsZero ((XFObj.H (-(n : ℤ) - 1)).obj
      (mk₁ (homOfLE (le_top : (((-1 : ℤ) + (3 + (n : ℤ)) - 1 : ℤ) : EInt) ≤ ⊤)))) := by
    refine CochainComplex.isZero_spectralObject_H_top FF hFF ((-1 : ℤ) + (3 + (n : ℤ)) - 1)
      (-(n : ℤ) - 1) ?_
    have : IsIso (FF ((-1 : ℤ) + (3 + (n : ℤ)) - 1)).arrow := by
      rw [hFtopEq]
      infer_instance
    have hcok0 : IsZero (cokernel (FF ((-1 : ℤ) + (3 + (n : ℤ)) - 1)).arrow) :=
      (IsZero.iff_id_eq_zero _).2 ((cancel_epi (cokernel.π _)).1 <| by
        rw [Category.comp_id, comp_zero]
        refine (cancel_epi (FF ((-1 : ℤ) + (3 + (n : ℤ)) - 1)).arrow).1 ?_
        rw [cokernel.condition, comp_zero])
    exact (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ (-(n : ℤ) - 1)).map_isZero hcok0
  have hFzM1 : IsZero (XFObj.abutmentFiltration (-1) (-(n : ℤ))) :=
    XFObj.isZero_abutmentFiltration (hBotF (-1) le_rfl (-(n : ℤ)))
  have hE0 : IsZero ((X.H (-(n : ℤ) + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (((-1 : ℤ) - (3 + (n : ℤ)) + 2 : ℤ) : EInt))))) :=
    hBot ((-1 : ℤ) - (3 + (n : ℤ)) + 2) (by omega) (-(n : ℤ) + 1)
  have hE3 : IsZero ((X.H (-(n : ℤ) - 1)).obj
      (mk₁ (homOfLE (le_top : (((-1 : ℤ) + (3 + (n : ℤ)) - 1 : ℤ) : EInt) ≤ ⊤)))) :=
    CochainComplex.isZero_spectralObject_H_top FE hFE ((-1 : ℤ) + (3 + (n : ℤ)) - 1) (-(n : ℤ) - 1)
      (CochainComplex.isZero_homology_cokernel_arrow_of_exhaustive FE hFE
        (TauCeti.exists_mem_range_singularChainFiltration_arrow (ModuleCat.of R R) hX
          (fun _ hS ↦ TauCeti.exists_subset_preimageSkeleton_of_isCompact p.hom.continuous
            (subset_univ _) hS) _)
        (fun i hi ↦ TauCeti.isZero_homology_cokernel_singularChainFiltration (ModuleCat.of R R)
          (hX (Int.le_add_one le_rfl)) _ fun m hm ↦
            TauCeti.TopCat.isZero_singularHomology_preimageSkeleton_succ hp R i m (by omega)))
  have hEzM1 : IsZero (X.abutmentFiltration (-1) (-(n : ℤ))) :=
    TauCeti.TopCat.isZero_serreSpectralObject_abutmentFiltration p R (univ : Set B)
      (by omega) (-(n : ℤ))
  have hSq4 :
      ((φF.hom (3 + (n : ℤ)) (by omega)).f (1 - (n : ℤ), -1)) ≫
        (spectralObjectEdgeInftyIso X n (3 + (n : ℤ)) (by omega) hE0 hE3 hEzM1).hom ≫
        X.abutmentFiltrationι 0 (-(n : ℤ)) =
      (spectralObjectEdgeInftyIso XFObj n (3 + (n : ℤ)) (by omega) hF0 hF3 hFzM1).hom ≫
        XFObj.abutmentFiltrationι 0 (-(n : ℤ)) ≫
        (φObj.hom (-(n : ℤ))).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) := by
    have hdef : ((φF.hom (3 + (n : ℤ)) (by omega)).f (1 - (n : ℤ), -1)) =
        Abelian.SpectralObject.spectralSequencePageXMap
          Abelian.SpectralObject.coreE₂Cohomological φObj (3 + (n : ℤ)) (by omega)
          (1 - (n : ℤ), -1) := by
      dsimp only [φF, φObj, αF]
      rw [TauCeti.filteredSpaceSpectralSequenceMap_def,
        Abelian.SpectralObject.spectralSequenceMap_hom,
        Abelian.SpectralObject.spectralSequencePageMap_f]
    rw [hdef]
    exact spectralObjectEdgeInftyIso_naturality φObj n (3 + (n : ℤ)) (by omega)
      hF0 hF3 hFzM1 hE0 hE3 hEzM1
  have hSq5 := filtrationAbutmentIso_naturality (R := R) hXF hX f hmapsF n
  let eInftyF := spectralObjectEdgeInftyIso XFObj n (3 + (n : ℤ)) (by omega) hF0 hF3 hFzM1
  let eInftyE := spectralObjectEdgeInftyIso X n (3 + (n : ℤ)) (by omega) hE0 hE3 hEzM1
  let T : Hn.obj Fib ⟶ Hn.obj Fib :=
    Hn.map eFib0.hom ≫ pi0F ≫ eFPF.inv ≫
      cohomEdgeStep XFObj hBotF n 2 le_rfl ≫ eqToHom hPage3EqF ≫
      edgeToInfty SSFHom hFQF n ≫ eqToHom hPageInftyEqF ≫
      eInftyF.hom ≫ XFObj.abutmentFiltrationι 0 (-(n : ℤ)) ≫
      (CochainComplex.filtrationAbutmentIso FF hFF (-(n : ℤ))).hom ≫
      (extendHomologyIso (Cfun.obj Fib) ComplexShape.embeddingDownNat
        (j' := -(n : ℤ)) (by simp)).hom
  have hIsoStepF : IsIso (cohomEdgeStep XFObj hBotF n 2 le_rfl) :=
    isIso_cohomEdgeStep_of_isZero XFObj hBotF n 2 le_rfl
      (hPage2ZeroF (1 - (n : ℤ) - 2, 2 - 2) (by omega))
  have hIsoEdgeF : IsIso (edgeToInfty SSFHom hFQF n) :=
    isIso_edgeToInfty_of_isZero SSFHom hFQF n hZeroFHom
  have hIsoιF : IsIso (XFObj.abutmentFiltrationι 0 (-(n : ℤ))) :=
    CochainComplex.isIso_filtrationAbutmentFiltrationι FF hFF
      (TauCeti.chainFiltration_eq_top Cfun (show XF 0 = univ by simp [XF])) (-(n : ℤ))
  have hIsoFib0 : IsIso (Hn.map eFib0.hom) := Hn.map_isIso eFib0.hom
  have hIsoExtF : IsIso
      ((extendHomologyIso (Cfun.obj Fib) ComplexShape.embeddingDownNat
        (j' := -(n : ℤ)) (by simp)).hom : _ ⟶ Hn.obj Fib) :=
    (extendHomologyIso (Cfun.obj Fib) ComplexShape.embeddingDownNat
      (j' := -(n : ℤ)) (by simp)).isIso_hom
  have hIsoT : IsIso T := by
    dsimp only [T]
    refine IsIso.comp_isIso' hIsoFib0 <| IsIso.comp_isIso' hpi0F <|
      IsIso.comp_isIso' inferInstance <| IsIso.comp_isIso' hIsoStepF <|
      IsIso.comp_isIso' inferInstance <| IsIso.comp_isIso' hIsoEdgeF <|
      IsIso.comp_isIso' inferInstance <| IsIso.comp_isIso' inferInstance <|
      IsIso.comp_isIso' hIsoιF <| IsIso.comp_isIso' inferInstance hIsoExtF
  have hRect : T ≫ Hn.map f =
      ψ ≫ eqToHom hPage3EqE ≫
        edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
        (homologicalSerreEdgeInftyIso hp R n).hom ≫
        X.abutmentFiltrationι 0 (-(n : ℤ)) ≫
        (CochainComplex.filtrationAbutmentIso FE hFE (-(n : ℤ))).hom ≫
        (extendHomologyIso (Cfun.obj E) ComplexShape.embeddingDownNat
          (j' := -(n : ℤ)) (by simp)).hom := by
    rw [homologicalSerreEdgeInftyIso_hom_eq hp R n hE0 hE3 hEzM1 hPageInftyEqE]
    have hSq5' :
        (CochainComplex.filtrationAbutmentIso FF hFF (-(n : ℤ))).hom ≫
          (extendHomologyIso (Cfun.obj Fib) ComplexShape.embeddingDownNat
            (j' := -(n : ℤ)) (by simp)).hom ≫
          Hn.map f =
        ((φObj.hom (-(n : ℤ))).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) ≫
          (CochainComplex.filtrationAbutmentIso FE hFE (-(n : ℤ))).hom ≫
          (extendHomologyIso (Cfun.obj E) ComplexShape.embeddingDownNat
            (j' := -(n : ℤ)) (by simp)).hom :=
      hSq5.symm
    let tailE : X.abutment (-(n : ℤ)) ⟶ Hn.obj E :=
      (CochainComplex.filtrationAbutmentIso FE hFE (-(n : ℤ))).hom ≫
      (extendHomologyIso (Cfun.obj E) ComplexShape.embeddingDownNat
        (j' := -(n : ℤ)) (by simp)).hom
    have h45 :
        eInftyF.hom ≫ XFObj.abutmentFiltrationι 0 (-(n : ℤ)) ≫
          (CochainComplex.filtrationAbutmentIso FF hFF (-(n : ℤ))).hom ≫
          (extendHomologyIso (Cfun.obj Fib) ComplexShape.embeddingDownNat
            (j' := -(n : ℤ)) (by simp)).hom ≫
          Hn.map f =
        ((φF.hom (3 + (n : ℤ)) (by omega)).f (1 - (n : ℤ), -1)) ≫
          eInftyE.hom ≫ X.abutmentFiltrationι 0 (-(n : ℤ)) ≫ tailE := by
      have h4' :
          ((φF.hom (3 + (n : ℤ)) (by omega)).f (1 - (n : ℤ), -1)) ≫
            eInftyE.hom ≫ X.abutmentFiltrationι 0 (-(n : ℤ)) ≫ tailE =
          eInftyF.hom ≫ XFObj.abutmentFiltrationι 0 (-(n : ℤ)) ≫
            ((φObj.hom (-(n : ℤ))).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) ≫ tailE := by
        simpa only [Category.assoc] using congrArg (· ≫ tailE) hSq4
      rw [hSq5']
      exact h4'.symm
    have h2345 :
        cohomEdgeStep XFObj hBotF n 2 le_rfl ≫ eqToHom hPage3EqF ≫
          edgeToInfty SSFHom hFQF n ≫ eqToHom hPageInftyEqF ≫
          eInftyF.hom ≫ XFObj.abutmentFiltrationι 0 (-(n : ℤ)) ≫
          (CochainComplex.filtrationAbutmentIso FF hFF (-(n : ℤ))).hom ≫
          (extendHomologyIso (Cfun.obj Fib) ComplexShape.embeddingDownNat
            (j' := -(n : ℤ)) (by simp)).hom ≫
          Hn.map f =
        ((φF.hom 2 le_rfl).f (1 - (n : ℤ), -1)) ≫ cohomEdgeStep X hBot n 2 le_rfl ≫
          eqToHom hPage3EqE ≫
          edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
          eqToHom hPageInftyEqE ≫ eInftyE.hom ≫ X.abutmentFiltrationι 0 (-(n : ℤ)) ≫ tailE := by
      have h23' :
          ((φF.hom 2 le_rfl).f (1 - (n : ℤ), -1)) ≫ cohomEdgeStep X hBot n 2 le_rfl ≫
            eqToHom hPage3EqE ≫
            edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
            eqToHom hPageInftyEqE ≫ eInftyE.hom ≫ X.abutmentFiltrationι 0 (-(n : ℤ)) ≫ tailE =
          cohomEdgeStep XFObj hBotF n 2 le_rfl ≫ eqToHom hPage3EqF ≫
            edgeToInfty SSFHom hFQF n ≫ eqToHom hPageInftyEqF ≫
            ((φF.hom (3 + (n : ℤ)) (by omega)).f (1 - (n : ℤ), -1)) ≫
            eInftyE.hom ≫ X.abutmentFiltrationι 0 (-(n : ℤ)) ≫ tailE := by
        simpa only [Category.assoc] using
          congrArg (· ≫ eInftyE.hom ≫ X.abutmentFiltrationι 0 (-(n : ℤ)) ≫ tailE) hSq23
      rw [h45]
      exact h23'.symm
    have h1_assoc := congrArg (· ≫ cohomEdgeStep X hBot n 2 le_rfl ≫ eqToHom hPage3EqE ≫
      edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
      eqToHom hPageInftyEqE ≫ eInftyE.hom ≫ X.abutmentFiltrationι 0 (-(n : ℤ)) ≫ tailE) hSq1
    have hstepA : T ≫ Hn.map f =
        (Hn.map eFib0.hom ≫ pi0F ≫ eFPF.inv ≫ ((φF.hom 2 le_rfl).f (1 - (n : ℤ), -1))) ≫
          cohomEdgeStep X hBot n 2 le_rfl ≫ eqToHom hPage3EqE ≫
          edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
          eqToHom hPageInftyEqE ≫ eInftyE.hom ≫ X.abutmentFiltrationι 0 (-(n : ℤ)) ≫ tailE := by
      have hT : T ≫ Hn.map f = Hn.map eFib0.hom ≫ pi0F ≫ eFPF.inv ≫
          (cohomEdgeStep XFObj hBotF n 2 le_rfl ≫ eqToHom hPage3EqF ≫
            edgeToInfty SSFHom hFQF n ≫ eqToHom hPageInftyEqF ≫
            eInftyF.hom ≫ XFObj.abutmentFiltrationι 0 (-(n : ℤ)) ≫
            (CochainComplex.filtrationAbutmentIso FF hFF (-(n : ℤ))).hom ≫
            (extendHomologyIso (Cfun.obj Fib) ComplexShape.embeddingDownNat
              (j' := -(n : ℤ)) (by simp)).hom ≫
            Hn.map f) := by
        dsimp only [T]
        exact (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          Category.assoc _ _ _
      rw [hT, h2345]
      exact (congrArg (Hn.map eFib0.hom ≫ ·) <|
        (congrArg (pi0F ≫ ·) (Category.assoc eFPF.inv _ _).symm).trans
          (Category.assoc pi0F _ _).symm).trans
        (Category.assoc (Hn.map eFib0.hom) _ _).symm
    refine hstepA.trans (h1_assoc.trans ?_)
    dsimp only [ψ, eInftyE, tailE]
    have hL :
        (Hn.map (fiberToZeroSkeleton p j₀) ≫ pi0 ≫ eFP.inv) ≫
          cohomEdgeStep X hBot n 2 le_rfl ≫ eqToHom hPage3EqE ≫
          edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
          eqToHom hPageInftyEqE ≫
          (spectralObjectEdgeInftyIso X n (3 + n) (by omega) hE0 hE3 hEzM1).hom ≫
          X.abutmentFiltrationι 0 (-(n : ℤ)) ≫
          (CochainComplex.filtrationAbutmentIso FE hFE (-(n : ℤ))).hom ≫
          (extendHomologyIso (Cfun.obj E) ComplexShape.embeddingDownNat
            (j := n) (j' := -(n : ℤ)) (by simp)).hom =
        Hn.map (fiberToZeroSkeleton p j₀) ≫ pi0 ≫ eFP.inv ≫
          cohomEdgeStep X hBot n 2 le_rfl ≫ eqToHom hPage3EqE ≫
          edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
          eqToHom hPageInftyEqE ≫
          (spectralObjectEdgeInftyIso X n (3 + n) (by omega) hE0 hE3 hEzM1).hom ≫
          X.abutmentFiltrationι 0 (-(n : ℤ)) ≫
          (CochainComplex.filtrationAbutmentIso FE hFE (-(n : ℤ))).hom ≫
          (extendHomologyIso (Cfun.obj E) ComplexShape.embeddingDownNat
            (j := n) (j' := -(n : ℤ)) (by simp)).hom :=
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) (Category.assoc _ _ _)
    have hR :
        (Hn.map (fiberToZeroSkeleton p j₀) ≫ pi0 ≫ eFP.inv ≫
            cohomEdgeStep X hBot n 2 le_rfl) ≫ eqToHom hPage3EqE ≫
          edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
          (eqToHom hPageInftyEqE ≫
            (spectralObjectEdgeInftyIso X n (3 + n) (by omega) hE0 hE3 hEzM1).hom) ≫
          X.abutmentFiltrationι 0 (-(n : ℤ)) ≫
          (CochainComplex.filtrationAbutmentIso FE hFE (-(n : ℤ))).hom ≫
          (extendHomologyIso (Cfun.obj E) ComplexShape.embeddingDownNat
            (j := n) (j' := -(n : ℤ)) (by simp)).hom =
        Hn.map (fiberToZeroSkeleton p j₀) ≫ pi0 ≫ eFP.inv ≫
          cohomEdgeStep X hBot n 2 le_rfl ≫ eqToHom hPage3EqE ≫
          edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
          eqToHom hPageInftyEqE ≫
          (spectralObjectEdgeInftyIso X n (3 + n) (by omega) hE0 hE3 hEzM1).hom ≫
          X.abutmentFiltrationι 0 (-(n : ℤ)) ≫
          (CochainComplex.filtrationAbutmentIso FE hFE (-(n : ℤ))).hom ≫
          (extendHomologyIso (Cfun.obj E) ComplexShape.embeddingDownNat
            (j := n) (j' := -(n : ℤ)) (by simp)).hom :=
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
        (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
        (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
        congrArg (_ ≫ ·) <| congrArg (_ ≫ ·) <| congrArg (_ ≫ ·) <|
        Category.assoc _ _ _
    exact hL.trans hR.symm
  have hFibEq : Hn.map f =
      (inv T ≫ ψ) ≫ eqToHom hPage3EqE ≫
        edgeToInfty (homologicalSerreSS p R) (isFirstQuadrant_homologicalSerreSS hp R) n ≫
        (homologicalSerreEdgeInftyIso hp R n).hom ≫
        X.abutmentFiltrationι 0 (-(n : ℤ)) ≫
        (CochainComplex.filtrationAbutmentIso FE hFE (-(n : ℤ))).hom ≫
        (extendHomologyIso (Cfun.obj E) ComplexShape.embeddingDownNat
          (j' := -(n : ℤ)) (by simp)).hom := by
    have hL := congrArg (inv T ≫ ·) hRect
    rw [IsIso.inv_hom_id_assoc] at hL
    exact hL.trans (Category.assoc (inv T) ψ _).symm
  have : IsIso (inv T ≫ ψ) := IsIso.comp_isIso' inferInstance hψ
  let eFib : Hn.obj (p.fiber b₀) ≅ ((homologicalSerreSS p R).page 2 le_rfl).X (0, (n : ℤ)) :=
    serreFiberTransportIso hp R b₀ (map 0 j₀ 0) n ≪≫ asIso (inv T ≫ ψ) ≪≫ eqToIso hPage3EqE
  refine ⟨eFib, ?_⟩
  rw [← serreFiberTransportIso_hom_comp_fiberIota hp R b₀ (map 0 j₀ 0) n]
  dsimp only [eFib, Iso.trans_hom, asIso_hom, eqToIso.hom]
  rw [Category.assoc, Category.assoc, hFibEq]
  rfl

/-- **Factorization of the fibre inclusion through the Serre edge homomorphism (arbitrary simply
connected base).** For any Serre fibration `p : E ⟶ B` over an arbitrary simply connected space
`B`, basepoint `b₀ : B`, commutative ring `R`, and `n : ℕ`, there exists an isomorphism
`eFib : H_n(p⁻¹(b₀); R) ≅ E²_{0, n}` such that `H_n(p.fiberι b₀)` equals
`eFib.hom ≫ edgeToInfty ≫ arbitraryBaseHomologicalSerreEdgeInftyIso.hom ≫
abutmentFiltrationι 0 (-n) ≫ filtrationAbutmentIso.hom ≫ extendHomologyIso.hom ≫
H_n(pullbackSnd)`. -/
theorem exists_fiberInclusion_eq_edgeComposite [SimplyConnectedSpace B]
    (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [CommRing R] (b₀ : B) (n : ℕ) :
    ∃ eFib : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (p.fiber b₀) ≅ ((arbitraryBaseHomologicalSerreSS p R).page 2 le_rfl).X (0, (n : ℤ)),
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map (p.fiberι b₀) =
        eFib.hom ≫
        edgeToInfty (arbitraryBaseHomologicalSerreSS p R)
          (isFirstQuadrant_arbitraryBaseHomologicalSerreSS hp R) n ≫
        (arbitraryBaseHomologicalSerreEdgeInftyIso hp R n).hom ≫
        (p.arbitraryBaseSerreSpectralObject R).abutmentFiltrationι 0 (-(n : ℤ)) ≫
        (CochainComplex.filtrationAbutmentIso
          (TauCeti.chainFiltration
            ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R))
            (TauCeti.preimageSkeleton (univ : Set (TauCeti.sigmaCWApproximation B))
              (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p)))
          (TauCeti.monotone_chainFiltration
            ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R))
            (TauCeti.monotone_preimageSkeleton (C := (univ : Set (TauCeti.sigmaCWApproximation B)))
              (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p)))
          (-(n : ℤ))).hom ≫
        (extendHomologyIso
          (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj _)
          ComplexShape.embeddingDownNat (j' := -(n : ℤ)) (by simp)).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.pullbackSnd (TauCeti.sigmaCWApproximationMap B) p) := by
  let g := TauCeti.sigmaCWApproximationMap B
  let p₁ := TopCat.pullbackFst g p
  let hp₁ := TauCeti.TopCat.mem_serreFibrations_pullbackFst hp g
  let b₁ : TauCeti.sigmaCWApproximation B := Classical.choice inferInstance
  obtain ⟨eFib₁, hEq₁⟩ := exists_fiberInclusion_eq_edgeComposite_cw hp₁ R b₁ n
  let eFib : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (p.fiber b₀) ≅ ((arbitraryBaseHomologicalSerreSS p R).page 2 le_rfl).X (0, (n : ℤ)) :=
    serreFiberTransportIso hp R b₀ (g b₁) n ≪≫
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).mapIso
        (p.fiberPullbackFstIso g b₁).symm ≪≫
      eFib₁
  refine ⟨eFib, ?_⟩
  rw [← serreFiberTransportIso_hom_comp_fiberIota hp R b₀ (g b₁) n]
  dsimp only [eFib, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc]
  congr 1
  have hfib : (p.fiberPullbackFstIso g b₁).inv ≫ p₁.fiberι b₁ ≫ TopCat.pullbackSnd g p =
      p.fiberι (g b₁) := by
    rw [← p.fiberPullbackFstIso_hom_comp_fiberι g b₁, Iso.inv_hom_id_assoc]
  rw [← hfib, Functor.map_comp, Functor.map_comp, hEq₁]
  congr 1

/-- **Serre-class edge persistence for Serre fibrations (Theorem 3a).**
Let `p : E ⟶ B` be a Serre fibration over a simply connected space `B`, `b₀ : B`, `R` a
commutative ring, and `P` a Serre class of `R`-modules. If every off-edge entry `E²_{k, q}` with
`k, q ≥ 0`, `k + q ∈ {n, n + 1}`, and `(k, q) ≠ (0, n)` lies in `P`, then the fibre inclusion
`H_n(p⁻¹(b₀); R) ⟶ H_n(E; R)` is a `P`-isomorphism. -/
theorem isoModSerre_singularHomologyMap_fiberIota_of_pageTwo [SimplyConnectedSpace B]
    (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [CommRing R]
    (P : ObjectProperty (ModuleCat.{u} R)) [P.IsSerreClass] (b₀ : B) (n : ℕ)
    (hP : ∀ k q : ℤ, 0 ≤ k → 0 ≤ q → (k + q = n ∨ k + q = (n : ℤ) + 1) →
      (k, q) ≠ (0, (n : ℤ)) →
      P (((arbitraryBaseHomologicalSerreSS p R).page 2 le_rfl).X (k, q))) :
    P.isoModSerre (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
      (p.fiberι b₀)) := by
  obtain ⟨eFib, hEq⟩ := exists_fiberInclusion_eq_edgeComposite hp R b₀ n
  rw [hEq]
  let X := p.arbitraryBaseSerreSpectralObject R
  have : IsIso (X.abutmentFiltrationι n (-(n : ℤ))) :=
    TauCeti.TopCat.isIso_arbitraryBaseSerreSpectralObject_abutmentFiltrationι hp R n le_rfl
  have hwhe :
      (TopCat.pullbackSnd (TauCeti.sigmaCWApproximationMap B) p).hom.IsWeakHomotopyEquivalence :=
    TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd hp
      (TauCeti.isWeakHomotopyEquivalence_sigmaCWApproximationMap B)
  have hIsoSnd : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
      (TopCat.pullbackSnd (TauCeti.sigmaCWApproximationMap B) p)) :=
    hwhe.isIso_singularHomologyMap (ModuleCat.of R R) n
  have hcomp := isoModSerre_edgeComposite P
    (isFirstQuadrant_arbitraryBaseHomologicalSerreSS hp R)
    (F := fun q ↦ X.abutmentFiltration q (-(n : ℤ)))
    (ι := fun q ↦ X.abutmentFiltrationι q (-(n : ℤ)))
    (m := fun q ↦ X.abutmentFiltrationMap q (-(n : ℤ)))
    (hm := fun q ↦ X.abutmentFiltrationMap_ι q (-(n : ℤ)))
    n
    (e₀ := arbitraryBaseHomologicalSerreEdgeInftyIso hp R n)
    (eGraded := fun k hk ↦
      arbitraryBaseHomologicalSerreSSPageXIsoGraded hp R (2 + n) (by omega)
        ((k : ℤ) + 1) ((n : ℤ) - ((k : ℤ) + 1)) (by omega) (by omega) ≪≫
        eqToIso (by
          rw [show ((k : ℤ) + 1) - 1 = k by omega,
            show -(((k : ℤ) + 1) + ((n : ℤ) - ((k : ℤ) + 1))) = -(n : ℤ) by omega]))
    hP
  have hfull :
      eFib.hom ≫ edgeToInfty (arbitraryBaseHomologicalSerreSS p R)
          (isFirstQuadrant_arbitraryBaseHomologicalSerreSS hp R) n ≫
        (arbitraryBaseHomologicalSerreEdgeInftyIso hp R n).hom ≫
        X.abutmentFiltrationι 0 (-(n : ℤ)) ≫
        (CochainComplex.filtrationAbutmentIso _ _ (-(n : ℤ))).hom ≫
        (extendHomologyIso _ ComplexShape.embeddingDownNat (j' := -(n : ℤ)) (by simp)).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.pullbackSnd (TauCeti.sigmaCWApproximationMap B) p) =
      eFib.hom ≫ (edgeToInfty (arbitraryBaseHomologicalSerreSS p R)
          (isFirstQuadrant_arbitraryBaseHomologicalSerreSS hp R) n ≫
        (arbitraryBaseHomologicalSerreEdgeInftyIso hp R n).hom ≫
        X.abutmentFiltrationι 0 (-(n : ℤ))) ≫
        ((CochainComplex.filtrationAbutmentIso _ _ (-(n : ℤ))).hom ≫
        (extendHomologyIso _ ComplexShape.embeddingDownNat (j' := -(n : ℤ)) (by simp)).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.pullbackSnd (TauCeti.sigmaCWApproximationMap B) p)) := by
    simp only [Category.assoc]
  rw [hfull]
  let eSnd := @asIso _ _ _ _ _ hIsoSnd
  exact P.isoModSerre.comp_mem _ _ (P.isoModSerre_of_isIso eFib.hom) <|
    P.isoModSerre.comp_mem _ _ hcomp <|
    P.isoModSerre.comp_mem _ _ (P.isoModSerre_of_isIso _) <|
    P.isoModSerre.comp_mem _ _
      (P.isoModSerre_of_isIso
        (extendHomologyIso _ ComplexShape.embeddingDownNat (j' := -(n : ℤ)) (by simp)).hom)
      (P.isoModSerre_of_isIso eSnd.hom)

end EdgeHomomorphism

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
