/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpace.HSpacePontryagin
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod

/-!
# Pontryagin Ring Structure on `H_*(B(E_∞(R)); k)` via Finite-Rank Exhaustion

Building on `PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpace.HSpacePontryagin`, this module proves
finite-rank exhaustion of the group and singular homology of the stable elementary group `E_∞(R)`
and constructs the graded-commutative, associative, unital Pontryagin product `bePontryaginMul` on
`H_*(B(E_∞(R)); k)` for every ring `R` and commutative coefficient ring `k`:

* **Finite-Rank Exhaustion**: Every homology class in `H_n(E_∞(R); k)` (and hence in
  `H_n(B(E_∞(R)); k)`) lifts along `elementaryToStable N R` from some finite rank `N`.
* **Pontryagin Product on `H_*(B(E_∞(R)); k)`**: Composes the singular homology cross product with
  the classifying-space product weak equivalence `classifyingSpaceProdHomologyIso` and
  `stableBlockSumElementary R`, and deduces graded commutativity, associativity, and two-sided
  unitality from finite-rank Whitehead conjugation and the inner-automorphism homotopy lemma.

## Main definitions

* `classifyingSpaceProdHomologyIso`, `bePontryaginProduct`, `bePontryaginMul`

## Main results

* `exists_finiteRank_lift_groupHomology_elementary`,
  `exists_finiteRank_lift_classifyingSpace_elementary`
* `bePontryaginMul_comm`, `bePontryaginMul_assoc`, `bePontryaginMul_one_right`,
  `bePontryaginMul_one_left`

## References

* J.-L. Loday, *K-théorie algébrique et représentations de groupes*, Ann. Sci. ÉNS 9 (1976).
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, GSM 145, AMS, 2013, Ch. IV.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology Topology
open TauCeti
open scoped Topology.Homotopy TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpaceStructure

section StableElementaryPontryagin

universe u

/-- Every group homology class of `E_∞(R)` lifts from some finite-rank `E_N(R)`. -/
theorem exists_finiteRank_lift_groupHomology_elementary (R : Type u) [Ring R]
    (k : Type u) [CommRing k] (n : ℕ)
    (c : groupHomology
      (Rep.trivial k (TauCeti.StableGeneralLinearGroup.elementarySubgroup R) k) n) :
    ∃ (N : ℕ) (c' : groupHomology (Rep.trivial k (TauCeti.elementarySubgroup (Fin N) R) k) n),
      (groupHomology.map (elementaryToStable N R) (𝟙 (Rep.trivial k _ k)) n) c' = c := by
  classical
  let E := TauCeti.StableGeneralLinearGroup.elementarySubgroup R
  let A := Rep.trivial k E k
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((groupHomology.inhomogeneousChains A).homologyπ n)) c
  let x : (Fin n → E) →₀ k := (groupHomology.inhomogeneousChains A).iCycles n z
  let S : Finset E := x.support.biUnion fun t ↦ Finset.univ.image t
  have hS : ∃ N : ℕ, ∀ g ∈ S, g ∈ (elementaryToStable N R).range := by
    refine Finset.induction_on S ⟨0, by simp⟩ fun a s _ ⟨N₀, hN₀⟩ ↦ ?_
    obtain ⟨m, u, hu, hmu⟩ := TauCeti.StableGeneralLinearGroup.mem_elementarySubgroup_iff.1 a.2
    refine ⟨max N₀ m, fun g hg ↦ ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hgs
    · refine ⟨elementaryStabilize R (le_max_right N₀ m) ⟨u, hu⟩, ?_⟩
      rw [← MonoidHom.comp_apply, elementaryToStable_comp_stabilize]
      exact Subtype.ext ((elementaryToStable_val m R ⟨u, hu⟩).trans hmu)
    · obtain ⟨b, hb⟩ := hN₀ g hgs
      refine ⟨elementaryStabilize R (le_max_left N₀ m) b, ?_⟩
      rw [← MonoidHom.comp_apply, elementaryToStable_comp_stabilize, hb]
  obtain ⟨N, hN⟩ := hS
  let EN := TauCeti.elementarySubgroup (Fin N) R
  let AN := Rep.trivial k EN k
  let ι := elementaryToStable N R
  let φ : AN ⟶ Rep.res ι A := 𝟙 (Rep.trivial k EN k)
  let fch : groupHomology.inhomogeneousChains AN ⟶ groupHomology.inhomogeneousChains A :=
    groupHomology.chainsMap ι φ
  let liftTuple : (Fin n → E) → (Fin n → EN) := fun t i ↦
    if h : t i ∈ ι.range then h.choose else 1
  have hlift : ∀ t ∈ x.support, ι ∘ liftTuple t = t := fun t ht ↦ funext fun i ↦ by
    have hmem : t i ∈ ι.range := hN (t i) (Finset.mem_biUnion.2 ⟨t, ht,
      Finset.mem_image_of_mem t (Finset.mem_univ i)⟩)
    simp only [Function.comp_apply, liftTuple, hmem, ↓reduceDIte]
    exact hmem.choose_spec
  let x' : (groupHomology.inhomogeneousChains AN).X n :=
    x.sum fun t r ↦ Finsupp.single (liftTuple t) r
  have hmap_x' : fch.f n x' = x := by
    have hlin : fch.f n x' = x.sum fun t r ↦ fch.f n (Finsupp.single (liftTuple t) r) :=
      map_finsuppSum (fch.f n).hom x _
    rw [hlin]; conv_rhs => rw [← Finsupp.sum_single x]
    refine Finsupp.sum_congr fun t ht ↦ ?_
    dsimp only [fch]
    rw [groupHomology.chainsMap_f_single, hlift t ht]; rfl
  have hinj : ∀ j, Function.Injective (fch.f j) := by
    intro j a b hab
    have hcomp : Function.Injective (fun t : Fin j → EN ↦ ι ∘ t) := fun _ _ ht ↦
      funext fun i ↦ elementaryToStable_injective N R (congrFun ht i)
    have hm : ∀ w : (Fin j → EN) →₀ k,
        fch.f j w = Finsupp.mapDomain (fun t ↦ ι ∘ t) w := fun w ↦ by
      refine Finsupp.induction_linear w (by simp) (fun _ _ h₁ h₂ ↦ by
        simp [map_add, Finsupp.mapDomain_add, h₁, h₂]) fun t r ↦ ?_
      dsimp only [fch]
      rw [groupHomology.chainsMap_f_single, Finsupp.mapDomain_single]; rfl
    rw [hm a, hm b] at hab; exact Finsupp.mapDomain_injective hcomp hab
  have hdx' :
      (groupHomology.inhomogeneousChains AN).d n ((ComplexShape.down ℕ).next n) x' = 0 := by
    apply hinj ((ComplexShape.down ℕ).next n)
    rw [map_zero, ← CategoryTheory.comp_apply, ← fch.comm, CategoryTheory.comp_apply, hmap_x']
    have hdz : ((groupHomology.inhomogeneousChains A).iCycles n ≫
        (groupHomology.inhomogeneousChains A).d n ((ComplexShape.down ℕ).next n)) z = 0 := by
      rw [HomologicalComplex.iCycles_d]; rfl
    exact hdz
  have hlift_eq :
      ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x') ≫
        (groupHomology.inhomogeneousChains AN).d n ((ComplexShape.down ℕ).next n) = 0 := by
    ext; simp [hdx']
  let z' : (groupHomology.inhomogeneousChains AN).cycles n :=
    ((groupHomology.inhomogeneousChains AN).liftCycles
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x'))
      ((ComplexShape.down ℕ).next n) rfl hlift_eq) (1 : k)
  have hz'_val : (groupHomology.inhomogeneousChains AN).iCycles n z' = x' := by
    have h := congrArg (fun f ↦ f (1 : k))
      ((groupHomology.inhomogeneousChains AN).liftCycles_i
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x'))
        ((ComplexShape.down ℕ).next n) rfl hlift_eq)
    simpa only [CategoryTheory.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply, one_smul] using h
  refine ⟨N, (groupHomology.inhomogeneousChains AN).homologyπ n z', ?_⟩
  rw [← hz]
  have hcyc : HomologicalComplex.cyclesMap fch n z' = z := by
    apply (ModuleCat.mono_iff_injective ((groupHomology.inhomogeneousChains A).iCycles n)).1
      inferInstance
    rw [← CategoryTheory.comp_apply, HomologicalComplex.cyclesMap_i, CategoryTheory.comp_apply,
      hz'_val, hmap_x']
  change (HomologicalComplex.homologyMap fch n)
      ((groupHomology.inhomogeneousChains AN).homologyπ n z') = _
  simpa only [CategoryTheory.comp_apply, hcyc] using
    congrArg (fun f ↦ f z') (HomologicalComplex.homologyπ_naturality fch n)

/-- Every singular homology class of `B(E_∞(R))` lifts from `B(E_N(R))` for some finite `N`. -/
theorem exists_finiteRank_lift_classifyingSpace_elementary (R : Type u) [Ring R]
    (k : Type u) [CommRing k] (n : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj
      (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)))) :
    ∃ (N : ℕ) (a' : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj
      (TopCat.of (classifyingSpace (TauCeti.elementarySubgroup (Fin N) R)))),
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
        (TopCat.ofHom (elementaryToStable N R).classifyingSpaceMap) a' = a := by
  let E := TauCeti.StableGeneralLinearGroup.elementarySubgroup R
  let eE := classifyingSpaceSingularHomologyIsoGroupHomology k E n
  obtain ⟨N, c', hc'⟩ := exists_finiteRank_lift_groupHomology_elementary R k n (eE.hom a)
  let eN := classifyingSpaceSingularHomologyIsoGroupHomology k
    (TauCeti.elementarySubgroup (Fin N) R) n
  refine ⟨N, eN.inv c', (ConcreteCategory.bijective_of_isIso eE.hom).1 ?_⟩
  have hnat := congrArg (fun φ ↦ φ (eN.inv c'))
    ((elementaryToStable N R).classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k n)
  exact hnat.trans (by
    simp only [CategoryTheory.comp_apply]; dsimp only [eN]; rw [Iso.inv_hom_id_apply, hc'])

private def classifyingSpaceProdTop (G H : Type u) [Group G] [Group H] :
    TopCat.of (classifyingSpace (G × H)) ⟶
      TopCat.of (classifyingSpace G) ⊗ TopCat.of (classifyingSpace H) :=
  ConcreteCategory.ofHom (C := TopCat) (classifyingSpaceProdMap G H)

private lemma isIso_classifyingSpaceProdTop (G H : Type u) [Group G] [Group H]
    (k : Type u) [CommRing k] (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k))).map
      (classifyingSpaceProdTop G H)) :=
  isIso_singularHomologyMap_classifyingSpaceProdMap G H k n

/-- Canonical weak-equivalence homology isomorphism `H_n(B(G × H); k) ≅ H_n(BG × BH; k)`. -/
def classifyingSpaceProdHomologyIso (G H : Type u) [Group G] [Group H]
    (k : Type u) [CommRing k] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj
        (TopCat.of (classifyingSpace (G × H))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj
        (TopCat.of (classifyingSpace G) ⊗ TopCat.of (classifyingSpace H)) :=
  @asIso _ _ _ _ _ (isIso_classifyingSpaceProdTop G H k n)

private lemma topCat_ofHom_classifyingSpaceMap_comp {G H K : Type u} [Group G] [Group H]
    [Group K] (f : G →* H) (g : H →* K) :
    (TopCat.ofHom f.classifyingSpaceMap :
        TopCat.of (classifyingSpace G) ⟶ TopCat.of (classifyingSpace H)) ≫
      TopCat.ofHom g.classifyingSpaceMap =
    TopCat.ofHom (g.comp f).classifyingSpaceMap := by
  ext x
  exact (congrArg (fun φ : C(_, _) ↦ φ x) (MonoidHom.classifyingSpaceMap_comp g f)).symm

@[reassoc]
private lemma classifyingSpaceProdTop_fst (G H : Type u) [Group G] [Group H] :
    classifyingSpaceProdTop G H ≫
      fst (TopCat.of (classifyingSpace G)) (TopCat.of (classifyingSpace H)) =
    TopCat.ofHom (MonoidHom.fst G H).classifyingSpaceMap := by
  ext x; exact congrArg Prod.fst (classifyingSpaceProdMap_apply G H x)

@[reassoc]
private lemma classifyingSpaceProdTop_snd (G H : Type u) [Group G] [Group H] :
    classifyingSpaceProdTop G H ≫
      snd (TopCat.of (classifyingSpace G)) (TopCat.of (classifyingSpace H)) =
    TopCat.ofHom (MonoidHom.snd G H).classifyingSpaceMap := by
  ext x; exact congrArg Prod.snd (classifyingSpaceProdMap_apply G H x)

private lemma isWeakHomotopyEquivalence_prodMap {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f : C(X₁, Y₁)} {g : C(X₂, Y₂)}
    (hf : f.IsWeakHomotopyEquivalence) (hg : g.IsWeakHomotopyEquivalence) :
    (f.prodMap g).IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨x₁, ⟨γ₁⟩⟩ := hf.exists_joined y.1
    obtain ⟨x₂, ⟨γ₂⟩⟩ := hg.exists_joined y.2
    exact ⟨(x₁, x₂), ⟨{
      toFun := fun t ↦ (γ₁ t, γ₂ t)
      continuous_toFun := γ₁.continuous.prodMk γ₂.continuous
      source' := Prod.ext γ₁.source γ₂.source
      target' := Prod.ext γ₁.target γ₂.target }⟩⟩
  bijective n x := by
    have hpt : (f.prodMap g) x = (f x.1, g x.2) := rfl
    change Function.Bijective (HomotopyGroup.map (N := Fin n) (f.prodMap g) hpt)
    have heq : HomotopyGroup.map (N := Fin n) (f.prodMap g) hpt =
        (HomotopyGroup.prodEquiv (N := Fin n) (f x.1) (g x.2)).symm ∘
          Prod.map (HomotopyGroup.map (N := Fin n) f rfl)
            (HomotopyGroup.map (N := Fin n) g rfl) ∘
          HomotopyGroup.prodEquiv (N := Fin n) x.1 x.2 := by
      funext a
      apply (HomotopyGroup.prodEquiv (N := Fin n) (f x.1) (g x.2)).injective
      rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
        HomotopyGroup.prodEquiv_apply, HomotopyGroup.prodEquiv_apply]
      exact Prod.ext
        ((HomotopyGroup.map_comp_apply ContinuousMap.fst rfl (f.prodMap g) hpt a).trans
          (HomotopyGroup.map_comp_apply f rfl ContinuousMap.fst rfl a).symm)
        ((HomotopyGroup.map_comp_apply ContinuousMap.snd rfl (f.prodMap g) hpt a).trans
          (HomotopyGroup.map_comp_apply g rfl ContinuousMap.snd rfl a).symm)
    rw [heq]
    exact (Equiv.bijective _).comp
      (((hf.bijective n x.1).prodMap (hg.bijective n x.2)).comp (Equiv.bijective _))

private lemma classifyingSpaceProdTop_natural {G₁ G₂ H₁ H₂ : Type u} [Group G₁]
    [Group G₂] [Group H₁] [Group H₂] (φ : G₁ →* H₁) (ψ : G₂ →* H₂) :
    (TopCat.ofHom (φ.prodMap ψ).classifyingSpaceMap :
        TopCat.of (classifyingSpace (G₁ × G₂)) ⟶
          TopCat.of (classifyingSpace (H₁ × H₂))) ≫
      classifyingSpaceProdTop H₁ H₂ =
    classifyingSpaceProdTop G₁ G₂ ≫
      (TopCat.ofHom φ.classifyingSpaceMap ⊗ₘ TopCat.ofHom ψ.classifyingSpaceMap) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, classifyingSpaceProdTop_fst, Category.assoc, tensorHom_fst,
      ← Category.assoc, classifyingSpaceProdTop_fst, topCat_ofHom_classifyingSpaceMap_comp,
      topCat_ofHom_classifyingSpaceMap_comp]; rfl
  · rw [Category.assoc, classifyingSpaceProdTop_snd, Category.assoc, tensorHom_snd,
      ← Category.assoc, classifyingSpaceProdTop_snd, topCat_ofHom_classifyingSpaceMap_comp,
      topCat_ofHom_classifyingSpaceMap_comp]; rfl

private lemma classifyingSpaceProdTop_swap (G H : Type u) [Group G] [Group H] :
    (TopCat.ofHom (MulEquiv.prodComm (M := G) (N := H)).toMonoidHom.classifyingSpaceMap :
        TopCat.of (classifyingSpace (G × H)) ⟶ TopCat.of (classifyingSpace (H × G))) ≫
      classifyingSpaceProdTop H G =
    classifyingSpaceProdTop G H ≫
      (β_ (TopCat.of (classifyingSpace G)) (TopCat.of (classifyingSpace H))).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, classifyingSpaceProdTop_fst, Category.assoc, braiding_hom_fst,
      classifyingSpaceProdTop_snd, topCat_ofHom_classifyingSpaceMap_comp]; rfl
  · rw [Category.assoc, classifyingSpaceProdTop_snd, Category.assoc, braiding_hom_snd,
      classifyingSpaceProdTop_fst, topCat_ofHom_classifyingSpaceMap_comp]; rfl

private def groupHomCrossMap {G₁ G₂ H : Type u} [Group G₁] [Group G₂] [Group H]
    (φ : G₁ × G₂ →* H) (k : Type u) [CommRing k] (p q n : ℕ) (h : p + q = n) :
    ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj
        (TopCat.of (classifyingSpace G₁)) ⊗
      ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj
        (TopCat.of (classifyingSpace G₂)) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj
        (TopCat.of (classifyingSpace H)) :=
  TopCat.singularHomologyCross (TopCat.of (classifyingSpace G₁))
      (TopCat.of (classifyingSpace G₂)) (𝟙_ (ModuleCat.{u} k))
      (𝟙_ (ModuleCat.{u} k)) p q n h ≫
    ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ (𝟙_ _)).hom).app
      (TopCat.of (classifyingSpace G₁) ⊗ TopCat.of (classifyingSpace G₂)) ≫
    (classifyingSpaceProdHomologyIso G₁ G₂ k n).inv ≫
    ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
      (TopCat.ofHom φ.classifyingSpaceMap)

private lemma groupHomCrossMap_def {G₁ G₂ H : Type u} [Group G₁] [Group G₂] [Group H]
    (φ : G₁ × G₂ →* H) (k : Type u) [CommRing k] (p q n : ℕ) (h : p + q = n) :
    groupHomCrossMap φ k p q n h =
      TopCat.singularHomologyCross (TopCat.of (classifyingSpace G₁))
          (TopCat.of (classifyingSpace G₂)) (𝟙_ (ModuleCat.{u} k))
          (𝟙_ (ModuleCat.{u} k)) p q n h ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ (𝟙_ _)).hom).app
          (TopCat.of (classifyingSpace G₁) ⊗ TopCat.of (classifyingSpace G₂)) ≫
        (classifyingSpaceProdHomologyIso G₁ G₂ k n).inv ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
          (TopCat.ofHom φ.classifyingSpaceMap) :=
  rfl

private lemma groupHomCrossMap_natural {G₁ G₂ H₁ H₂ K : Type u} [Group G₁] [Group G₂]
    [Group H₁] [Group H₂] [Group K] (f : G₁ →* H₁) (g : G₂ →* H₂)
    (φ : H₁ × H₂ →* K) (k : Type u) [CommRing k] (p q n : ℕ) (h : p + q = n) :
    (((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
          (TopCat.ofHom f.classifyingSpaceMap) ⊗ₘ
        ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).map
          (TopCat.ofHom g.classifyingSpaceMap)) ≫
      groupHomCrossMap φ k p q n h =
    groupHomCrossMap (φ.comp (f.prodMap g)) k p q n h := by
  have hinv :
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
          (TopCat.ofHom f.classifyingSpaceMap ⊗ₘ TopCat.ofHom g.classifyingSpaceMap) ≫
        (classifyingSpaceProdHomologyIso H₁ H₂ k n).inv =
      (classifyingSpaceProdHomologyIso G₁ G₂ k n).inv ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
          (TopCat.ofHom (f.prodMap g).classifyingSpaceMap) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa only [Functor.map_comp, classifyingSpaceProdHomologyIso, asIso_hom] using
      (congrArg (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map)
        (classifyingSpaceProdTop_natural f g)).symm
  rw [groupHomCrossMap_def, groupHomCrossMap_def, TopCat.singularHomologyCross_naturality_assoc,
    NatTrans.naturality_assoc, reassoc_of% hinv, ← Functor.map_comp]
  congr 4; ext x
  exact (congrArg (fun ψ : C(_, _) ↦ ψ x)
    (MonoidHom.classifyingSpaceMap_comp φ (f.prodMap g))).symm

private lemma groupHomCrossMap_assoc {G₁ G₂ G₃ M₁ M₂ K : Type u}
    [Group G₁] [Group G₂] [Group G₃] [Group M₁] [Group M₂] [Group K]
    (φ₁ : G₁ × G₂ →* M₁) (ψ₁ : M₁ × G₃ →* K)
    (φ₂ : G₂ × G₃ →* M₂) (ψ₂ : G₁ × M₂ →* K)
    (k : Type u) [CommRing k] (p q r pq qr n : ℕ)
    (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n)
    (hH :
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
        (TopCat.ofHom (ψ₁.comp (φ₁.prodMap (MonoidHom.id G₃))).classifyingSpaceMap) =
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
        (TopCat.ofHom (MonoidHom.classifyingSpaceMap
          ((ψ₂.comp ((MonoidHom.id G₁).prodMap φ₂)).comp
            (MulEquiv.prodAssoc (M := G₁) (N := G₂) (P := G₃)).toMonoidHom)))) :
    (groupHomCrossMap φ₁ k p q pq hpq ▷
        ((singularHomologyFunctor (ModuleCat.{u} k) r).obj (𝟙_ _)).obj
          (TopCat.of (classifyingSpace G₃))) ≫ groupHomCrossMap ψ₁ k pq r n hn =
    (α_ _ _ _).hom ≫ (((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj
        (TopCat.of (classifyingSpace G₁)) ◁ groupHomCrossMap φ₂ k q r qr hqr) ≫
      groupHomCrossMap ψ₂ k p qr n hn' := by
  let BG₁ := TopCat.of (classifyingSpace G₁)
  let BG₂ := TopCat.of (classifyingSpace G₂)
  let BG₃ := TopCat.of (classifyingSpace G₃)
  let U : ModuleCat.{u} k := 𝟙_ (ModuleCat.{u} k)
  let μU : (U ⊗ U : ModuleCat.{u} k) ⟶ U := (λ_ U).hom
  let Hf (d : ℕ) := (singularHomologyFunctor (ModuleCat.{u} k) d).obj U
  have hI1 : IsIso ((Hf n).map (classifyingSpaceProdTop G₁ G₂ ▷ BG₃)) :=
    (isWeakHomotopyEquivalence_prodMap (isWeakHomotopyEquivalence_classifyingSpaceProdMap G₁ G₂)
      ContinuousMap.IsWeakHomotopyEquivalence.id).isIso_singularHomologyMap U n
  have hI2 : IsIso ((Hf n).map (BG₁ ◁ classifyingSpaceProdTop G₂ G₃)) :=
    (isWeakHomotopyEquivalence_prodMap ContinuousMap.IsWeakHomotopyEquivalence.id
      (isWeakHomotopyEquivalence_classifyingSpaceProdMap G₂ G₃)).isIso_singularHomologyMap U n
  let isoL := classifyingSpaceProdHomologyIso (G₁ × G₂) G₃ k n ≪≫ @asIso _ _ _ _ _ hI1
  let isoR := classifyingSpaceProdHomologyIso G₁ (G₂ × G₃) k n ≪≫ @asIso _ _ _ _ _ hI2
  let pa := (MulEquiv.prodAssoc (M := G₁) (N := G₂) (P := G₃)).toMonoidHom
  have hassoc_prod : (classifyingSpaceProdTop (G₁ × G₂) G₃ ≫
        (classifyingSpaceProdTop G₁ G₂ ▷ BG₃)) ≫ (α_ BG₁ BG₂ BG₃).hom =
      TopCat.ofHom pa.classifyingSpaceMap ≫
        classifyingSpaceProdTop G₁ (G₂ × G₃) ≫
        (BG₁ ◁ classifyingSpaceProdTop G₂ G₃) := by
    dsimp only [BG₁, BG₂, BG₃]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, associator_hom_fst, whiskerRight_fst_assoc, whiskerLeft_fst,
        classifyingSpaceProdTop_fst, classifyingSpaceProdTop_fst_assoc,
        topCat_ofHom_classifyingSpaceMap_comp]; rfl
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, associator_hom_snd_fst, whiskerRight_fst_assoc,
          whiskerLeft_snd_assoc, classifyingSpaceProdTop_fst, classifyingSpaceProdTop_snd,
          classifyingSpaceProdTop_fst_assoc, classifyingSpaceProdTop_snd_assoc,
          topCat_ofHom_classifyingSpaceMap_comp]; rfl
      · simp only [Category.assoc, associator_hom_snd_snd, whiskerRight_snd,
          whiskerLeft_snd_assoc, classifyingSpaceProdTop_snd, classifyingSpaceProdTop_snd_assoc,
          topCat_ofHom_classifyingSpaceMap_comp]; rfl
  have hisoLR : isoL.inv ≫ (Hf n).map (TopCat.ofHom pa.classifyingSpaceMap) =
      (Hf n).map (α_ BG₁ BG₂ BG₃).hom ≫ isoR.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simpa only [isoL, isoR, Iso.trans_hom, classifyingSpaceProdHomologyIso, asIso_hom,
      Functor.map_comp, Category.assoc] using (congrArg ((Hf n).map) hassoc_prod).symm
  have hL : (groupHomCrossMap φ₁ k p q pq hpq ▷ (Hf r).obj BG₃) ≫
      groupHomCrossMap ψ₁ k pq r n hn =
      TopCat.singularHomologyCross BG₁ BG₂ U U p q pq hpq ▷ (Hf r).obj BG₃ ≫
        TopCat.singularHomologyCross (BG₁ ⊗ BG₂) BG₃
          (U ⊗ U : ModuleCat.{u} k) U pq r n hn ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map ((μU ▷ U) ≫ μU)).app
          ((BG₁ ⊗ BG₂) ⊗ BG₃) ≫ isoL.inv ≫
        (Hf n).map (TopCat.ofHom
          (ψ₁.comp (φ₁.prodMap (MonoidHom.id G₃))).classifyingSpaceMap) := by
    have h1 := groupHomCrossMap_natural φ₁ (MonoidHom.id G₃) ψ₁ k pq r n hn
    simp only [MonoidHom.classifyingSpaceMap_id, TopCat.ofHom_id,
      CategoryTheory.Functor.map_id, tensorHom_id] at h1
    rw [groupHomCrossMap_def φ₁, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight,
      Category.assoc, Category.assoc, Category.assoc, h1, groupHomCrossMap_def]
    have hmid : (classifyingSpaceProdHomologyIso G₁ G₂ k pq).inv ▷ (Hf r).obj BG₃ ≫
        TopCat.singularHomologyCross (TopCat.of (classifyingSpace (G₁ × G₂))) BG₃
          U U pq r n hn ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map μU).app _ ≫
        (classifyingSpaceProdHomologyIso (G₁ × G₂) G₃ k n).inv =
        TopCat.singularHomologyCross (BG₁ ⊗ BG₂) BG₃ U U pq r n hn ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map μU).app
          ((BG₁ ⊗ BG₂) ⊗ BG₃) ≫ isoL.inv := by
      apply (cancel_mono isoL.hom).1
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      dsimp only [isoL, Iso.trans_hom, asIso_hom]
      have hc := TopCat.singularHomologyCross_naturality
        (classifyingSpaceProdTop G₁ G₂) (𝟙 BG₃) U U pq r n hn
      simp only [CategoryTheory.Functor.map_id, tensorHom_id] at hc
      rw [Iso.inv_hom_id_assoc, ← NatTrans.naturality, ← reassoc_of% hc,
        ← comp_whiskerRight_assoc,
        show ((singularHomologyFunctor (ModuleCat.{u} k) pq).obj U).map
            (classifyingSpaceProdTop G₁ G₂) =
          (classifyingSpaceProdHomologyIso G₁ G₂ k pq).hom from rfl,
        Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    rw [reassoc_of% hmid]
    have hcf := TopCat.singularHomologyCross_coefficient_naturality
      (BG₁ ⊗ BG₂) BG₃ μU (𝟙 U) pq r n hn
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, tensorHom_id] at hcf
    dsimp only [BG₁, BG₂, BG₃, U, μU, Hf] at hcf ⊢
    rw [reassoc_of% hcf, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  have hR : ((Hf p).obj BG₁ ◁ groupHomCrossMap φ₂ k q r qr hqr) ≫
      groupHomCrossMap ψ₂ k p qr n hn' =
      (Hf p).obj BG₁ ◁ TopCat.singularHomologyCross BG₂ BG₃ U U q r qr hqr ≫
        TopCat.singularHomologyCross BG₁ (BG₂ ⊗ BG₃)
          U (U ⊗ U : ModuleCat.{u} k) p qr n hn' ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map ((U ◁ μU) ≫ μU)).app
          (BG₁ ⊗ (BG₂ ⊗ BG₃)) ≫ isoR.inv ≫
        (Hf n).map (TopCat.ofHom
          (ψ₂.comp ((MonoidHom.id G₁).prodMap φ₂)).classifyingSpaceMap) := by
    have h1 := groupHomCrossMap_natural (MonoidHom.id G₁) φ₂ ψ₂ k p qr n hn'
    simp only [MonoidHom.classifyingSpaceMap_id, TopCat.ofHom_id,
      CategoryTheory.Functor.map_id, id_tensorHom] at h1
    rw [groupHomCrossMap_def φ₂, whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp,
      Category.assoc, Category.assoc, Category.assoc, h1, groupHomCrossMap_def]
    have hmid : (Hf p).obj BG₁ ◁ (classifyingSpaceProdHomologyIso G₂ G₃ k qr).inv ≫
        TopCat.singularHomologyCross BG₁ (TopCat.of (classifyingSpace (G₂ × G₃)))
          U U p qr n hn' ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map μU).app _ ≫
        (classifyingSpaceProdHomologyIso G₁ (G₂ × G₃) k n).inv =
        TopCat.singularHomologyCross BG₁ (BG₂ ⊗ BG₃) U U p qr n hn' ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map μU).app
          (BG₁ ⊗ (BG₂ ⊗ BG₃)) ≫ isoR.inv := by
      apply (cancel_mono isoR.hom).1
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      dsimp only [isoR, Iso.trans_hom, asIso_hom]
      have hc := TopCat.singularHomologyCross_naturality
        (𝟙 BG₁) (classifyingSpaceProdTop G₂ G₃) U U p qr n hn'
      simp only [CategoryTheory.Functor.map_id, id_tensorHom] at hc
      rw [Iso.inv_hom_id_assoc, ← NatTrans.naturality, ← reassoc_of% hc,
        ← whiskerLeft_comp_assoc,
        show ((singularHomologyFunctor (ModuleCat.{u} k) qr).obj U).map
            (classifyingSpaceProdTop G₂ G₃) =
          (classifyingSpaceProdHomologyIso G₂ G₃ k qr).hom from rfl,
        Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    rw [reassoc_of% hmid]
    have hcf := TopCat.singularHomologyCross_coefficient_naturality
      BG₁ (BG₂ ⊗ BG₃) (𝟙 U) μU p qr n hn'
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, id_tensorHom] at hcf
    dsimp only [BG₁, BG₂, BG₃, U, μU, Hf] at hcf ⊢
    rw [reassoc_of% hcf, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  have hU : (μU ▷ U) ≫ μU = (α_ U U U).hom ≫ (U ◁ μU) ≫ μU := by
    dsimp only [μU, U]
    rw [← Category.assoc, MonoidalCategory.triangle, ← MonoidalCategory.unitors_equal]
  have hcR : (Hf n).map (TopCat.ofHom ((ψ₂.comp ((MonoidHom.id G₁).prodMap φ₂)).comp
      pa).classifyingSpaceMap) =
      (Hf n).map (TopCat.ofHom pa.classifyingSpaceMap) ≫
      (Hf n).map (TopCat.ofHom
        (ψ₂.comp ((MonoidHom.id G₁).prodMap φ₂)).classifyingSpaceMap) := by
    rw [← Functor.map_comp, topCat_ofHom_classifyingSpaceMap_comp]
  rw [hL, hR, hH, hcR, reassoc_of% hisoLR, hU,
    (singularHomologyFunctor (ModuleCat.{u} k) n).map_comp (α_ U U U).hom,
    NatTrans.comp_app_assoc]
  dsimp only [Hf]
  rw [← NatTrans.naturality_assoc, TopCat.singularHomologyCross_assoc_assoc]

/-- **Homological Pontryagin product on `B(E_∞(R))`** induced by `stableBlockSumElementary R`. -/
def bePontryaginProduct (R : Type u) [Ring R] (k : Type u) [CommRing k] (p q n : ℕ)
    (h : p + q = n) :
    ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj
        (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R))) ⊗
      ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj
        (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R))) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj
        (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R))) :=
  groupHomCrossMap (stableBlockSumElementary R) k p q n h

/-- Bilinear Pontryagin multiplication on `H_*(B(E_∞(R)); k)`. -/
def bePontryaginMul (R : Type u) [Ring R] (k : Type u) [CommRing k] (p q n : ℕ) (h : p + q = n) :
    ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj
        (TopCat.of (classifyingSpace
          (TauCeti.StableGeneralLinearGroup.elementarySubgroup R))) →ₗ[k]
      ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj
        (TopCat.of (classifyingSpace
          (TauCeti.StableGeneralLinearGroup.elementarySubgroup R))) →ₗ[k]
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj
          (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R))) :=
  TensorProduct.curry (bePontryaginProduct R k p q n h).hom

private lemma lift_elementaryToStable_map (R : Type u) [Ring R] (k : Type u) [CommRing k]
    {m N d : ℕ} (hm : m ≤ N)
    (x : ((singularHomologyFunctor (ModuleCat.{u} k) d).obj (𝟙_ _)).obj
      (TopCat.of (classifyingSpace (TauCeti.elementarySubgroup (Fin m) R)))) :
    ((singularHomologyFunctor (ModuleCat.{u} k) d).obj (𝟙_ _)).map
      (TopCat.ofHom (elementaryToStable m R).classifyingSpaceMap) x =
    ((singularHomologyFunctor (ModuleCat.{u} k) d).obj (𝟙_ _)).map
      (TopCat.ofHom (elementaryToStable N R).classifyingSpaceMap)
      (((singularHomologyFunctor (ModuleCat.{u} k) d).obj (𝟙_ _)).map
        (TopCat.ofHom (elementaryStabilize R hm).classifyingSpaceMap) x) := by
  have hf : (TopCat.ofHom (elementaryToStable m R).classifyingSpaceMap :
      TopCat.of (classifyingSpace (TauCeti.elementarySubgroup (Fin m) R)) ⟶ _) =
      TopCat.ofHom (elementaryStabilize R hm).classifyingSpaceMap ≫
        TopCat.ofHom (elementaryToStable N R).classifyingSpaceMap := by
    ext z
    change (elementaryToStable m R).classifyingSpaceMap z =
      ((elementaryToStable N R).classifyingSpaceMap.comp
        (elementaryStabilize R hm).classifyingSpaceMap) z
    rw [← MonoidHom.classifyingSpaceMap_comp, elementaryToStable_comp_stabilize]
  rw [hf, Functor.map_comp, CategoryTheory.comp_apply]

/-- **Graded commutativity of `bePontryaginMul`**: `a · b = (-1)^(p * q) • (b · a)`. -/
theorem bePontryaginMul_comm (R : Type u) [Ring R] (k : Type u) [CommRing k]
    (p q n : ℕ) (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj
      (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R))))
    (b : ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj
      (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)))) :
    bePontryaginMul R k p q n h a b =
      ((-1 : ℤ) ^ (p * q)) • bePontryaginMul R k q p n (by omega) b a := by
  obtain ⟨N₁, a₁, rfl⟩ := exists_finiteRank_lift_classifyingSpace_elementary R k p a
  obtain ⟨N₂, b₂, rfl⟩ := exists_finiteRank_lift_classifyingSpace_elementary R k q b
  let N := max N₁ N₂
  rw [lift_elementaryToStable_map R k (le_max_left N₁ N₂) a₁,
    lift_elementaryToStable_map R k (le_max_right N₁ N₂) b₂]
  set a' := ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
    (TopCat.ofHom (elementaryStabilize R (le_max_left N₁ N₂)).classifyingSpaceMap) a₁
  set b' := ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).map
    (TopCat.ofHom (elementaryStabilize R (le_max_right N₁ N₂)).classifyingSpaceMap) b₂
  let EN := TauCeti.elementarySubgroup (Fin N) R
  let BEN := TopCat.of (classifyingSpace EN)
  let ι := elementaryToStable N R
  let μE := stableBlockSumElementary R
  obtain ⟨w, hw⟩ := exists_conj_stableBlockSumElementary_comm N R
  have hconj : (conjHom w).comp (μE.comp (ι.prodMap ι)) =
      (μE.comp (ι.prodMap ι)).comp (MulEquiv.prodComm (M := EN) (N := EN)).toMonoidHom := by
    ext ⟨x, y⟩ : 1; exact hw x y
  have hswap_inv :
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map (β_ BEN BEN).hom ≫
        (classifyingSpaceProdHomologyIso EN EN k n).inv =
      (classifyingSpaceProdHomologyIso EN EN k n).inv ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
          (TopCat.ofHom (MulEquiv.prodComm (M := EN) (N := EN)).toMonoidHom.classifyingSpaceMap)
      := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa only [Functor.map_comp, classifyingSpaceProdHomologyIso, asIso_hom] using
      (congrArg (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map)
        (classifyingSpaceProdTop_swap EN EN)).symm
  have hH : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
        (TopCat.ofHom (μE.comp (ι.prodMap ι)).classifyingSpaceMap) =
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
        (TopCat.ofHom (MulEquiv.prodComm (M := EN) (N := EN)).toMonoidHom.classifyingSpaceMap) ≫
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
        (TopCat.ofHom (μE.comp (ι.prodMap ι)).classifyingSpaceMap) := by
    rw [← Functor.map_comp]
    have hc : (TopCat.ofHom
          (MulEquiv.prodComm (M := EN) (N := EN)).toMonoidHom.classifyingSpaceMap ≫
        TopCat.ofHom (μE.comp (ι.prodMap ι)).classifyingSpaceMap) =
        TopCat.ofHom ((μE.comp (ι.prodMap ι)).comp
          (MulEquiv.prodComm (M := EN) (N := EN)).toMonoidHom).classifyingSpaceMap := by
      ext x
      exact (congrArg (fun φ : C(_, _) ↦ φ x) (MonoidHom.classifyingSpaceMap_comp _ _)).symm
    rw [hc]
    exact (homologyMap_classifyingSpaceMap_eq_of_conj k (μE.comp (ι.prodMap ι)) _ w hconj n).symm
  have hm : (((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
          (TopCat.ofHom ι.classifyingSpaceMap) ⊗ₘ
        ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).map
          (TopCat.ofHom ι.classifyingSpaceMap)) ≫ bePontryaginProduct R k p q n h =
      ((-1 : ℤ) ^ (p * q)) • ((β_ _ _).hom ≫
        (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).map
            (TopCat.ofHom ι.classifyingSpaceMap) ⊗ₘ
          ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
            (TopCat.ofHom ι.classifyingSpaceMap)) ≫
          bePontryaginProduct R k q p n (by omega)) := by
    rw [bePontryaginProduct, bePontryaginProduct, groupHomCrossMap_natural,
      groupHomCrossMap_natural, groupHomCrossMap_def, groupHomCrossMap_def]
    conv_lhs => rw [hH]
    rw [← reassoc_of% hswap_inv]
    dsimp only [BEN]
    rw [TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding_assoc
        (TopCat.of (classifyingSpace EN)) (TopCat.of (classifyingSpace EN)) p q n h,
      Preadditive.zsmul_comp, Category.assoc, Category.assoc]
  simpa [bePontryaginMul, ModuleCat.MonoidalCategory.tensorHom_tmul] using
    congrArg (fun φ ↦ φ (a' ⊗ₜ b')) hm

/-- **Associativity of `bePontryaginMul`**: `(a · b) · c = a · (b · c)`. -/
theorem bePontryaginMul_assoc (R : Type u) [Ring R] (k : Type u) [CommRing k]
    (p q r pq qr n : ℕ) (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj
      (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R))))
    (b : ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj
      (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R))))
    (c : ((singularHomologyFunctor (ModuleCat.{u} k) r).obj (𝟙_ _)).obj
      (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)))) :
    bePontryaginMul R k pq r n hn (bePontryaginMul R k p q pq hpq a b) c =
      bePontryaginMul R k p qr n hn' a (bePontryaginMul R k q r qr hqr b c) := by
  obtain ⟨N₁, a₁, rfl⟩ := exists_finiteRank_lift_classifyingSpace_elementary R k p a
  obtain ⟨N₂, b₂, rfl⟩ := exists_finiteRank_lift_classifyingSpace_elementary R k q b
  obtain ⟨N₃, c₃, rfl⟩ := exists_finiteRank_lift_classifyingSpace_elementary R k r c
  let N := max (max N₁ N₂) N₃
  rw [lift_elementaryToStable_map R k (le_trans (le_max_left N₁ N₂) (le_max_left _ N₃)) a₁,
    lift_elementaryToStable_map R k (le_trans (le_max_right N₁ N₂) (le_max_left _ N₃)) b₂,
    lift_elementaryToStable_map R k (le_max_right (max N₁ N₂) N₃) c₃]
  set a' := ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
    (TopCat.ofHom (elementaryStabilize R
      (le_trans (le_max_left N₁ N₂) (le_max_left _ N₃))).classifyingSpaceMap) a₁
  set b' := ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).map
    (TopCat.ofHom (elementaryStabilize R
      (le_trans (le_max_right N₁ N₂) (le_max_left _ N₃))).classifyingSpaceMap) b₂
  set c' := ((singularHomologyFunctor (ModuleCat.{u} k) r).obj (𝟙_ _)).map
    (TopCat.ofHom (elementaryStabilize R
      (le_max_right (max N₁ N₂) N₃)).classifyingSpaceMap) c₃
  let EN := TauCeti.elementarySubgroup (Fin N) R
  let ι := elementaryToStable N R
  let μE := stableBlockSumElementary R
  obtain ⟨w, hw⟩ := exists_conj_stableBlockSumElementary_assoc N R
  have hconj :
      (conjHom w).comp ((μE.comp ((MonoidHom.id _).prodMap ι)).comp
        ((μE.comp (ι.prodMap ι)).prodMap (MonoidHom.id EN))) =
      ((μE.comp (ι.prodMap (MonoidHom.id _))).comp
        ((MonoidHom.id EN).prodMap (μE.comp (ι.prodMap ι)))).comp
        (MulEquiv.prodAssoc (M := EN) (N := EN) (P := EN)).toMonoidHom := by
    ext ⟨⟨x, y⟩, z⟩ : 1; exact hw x y z
  have hpt := congrArg (fun f ↦ f ((a' ⊗ₜ b') ⊗ₜ c'))
    (groupHomCrossMap_assoc (μE.comp (ι.prodMap ι)) (μE.comp ((MonoidHom.id _).prodMap ι))
      (μE.comp (ι.prodMap ι)) (μE.comp (ι.prodMap (MonoidHom.id _)))
      k p q r pq qr n hpq hqr hn hn'
      (homologyMap_classifyingSpaceMap_eq_of_conj k _ _ w hconj n).symm)
  have hL : ∀ x y, groupHomCrossMap (μE.comp (ι.prodMap ι)) k p q pq hpq (x ⊗ₜ y) =
      bePontryaginMul R k p q pq hpq
        (((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
          (TopCat.ofHom ι.classifyingSpaceMap) x)
        (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).map
          (TopCat.ofHom ι.classifyingSpaceMap) y) := fun x y ↦ by
    rw [← groupHomCrossMap_natural]; rfl
  have hR1 : ∀ x y, groupHomCrossMap (μE.comp (ι.prodMap ι)) k q r qr hqr (x ⊗ₜ y) =
      bePontryaginMul R k q r qr hqr
        (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).map
          (TopCat.ofHom ι.classifyingSpaceMap) x)
        (((singularHomologyFunctor (ModuleCat.{u} k) r).obj (𝟙_ _)).map
          (TopCat.ofHom ι.classifyingSpaceMap) y) := fun x y ↦ by
    rw [← groupHomCrossMap_natural]; rfl
  have hL2 : ∀ u z,
      groupHomCrossMap (μE.comp ((MonoidHom.id _).prodMap ι)) k pq r n hn (u ⊗ₜ z) =
      bePontryaginMul R k pq r n hn u
        (((singularHomologyFunctor (ModuleCat.{u} k) r).obj (𝟙_ _)).map
          (TopCat.ofHom ι.classifyingSpaceMap) z) := fun u z ↦ by
    rw [← groupHomCrossMap_natural]
    simp [bePontryaginMul, bePontryaginProduct, MonoidHom.classifyingSpaceMap_id, μE]
  have hR2 : ∀ x v,
      groupHomCrossMap (μE.comp (ι.prodMap (MonoidHom.id _))) k p qr n hn' (x ⊗ₜ v) =
      bePontryaginMul R k p qr n hn'
        (((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
          (TopCat.ofHom ι.classifyingSpaceMap) x) v := fun x v ↦ by
    rw [← groupHomCrossMap_natural]
    simp [bePontryaginMul, bePontryaginProduct, MonoidHom.classifyingSpaceMap_id, μE]
  simp only [CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply] at hpt
  change groupHomCrossMap (μE.comp ((MonoidHom.id _).prodMap ι)) k pq r n hn
      (groupHomCrossMap (μE.comp (ι.prodMap ι)) k p q pq hpq (a' ⊗ₜ b') ⊗ₜ c') =
    groupHomCrossMap (μE.comp (ι.prodMap (MonoidHom.id _))) k p qr n hn'
      (a' ⊗ₜ groupHomCrossMap (μE.comp (ι.prodMap ι)) k q r qr hqr (b' ⊗ₜ c')) at hpt
  rw [hL, hL2, hR1, hR2] at hpt; exact hpt

/-- **Right unit law of `bePontryaginMul`**: `a · [b₀] = a`. -/
@[simp]
theorem bePontryaginMul_one_right (R : Type u) [Ring R] (k : Type u) [CommRing k] (p : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj
      (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)))) :
    bePontryaginMul R k p 0 p (add_zero p) a
      (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k))
        (classifyingSpaceBasepoint (TauCeti.StableGeneralLinearGroup.elementarySubgroup R))
        (1 : k)) = a := by
  let E := TauCeti.StableGeneralLinearGroup.elementarySubgroup R
  let BE := TopCat.of (classifyingSpace E)
  obtain ⟨N, a', rfl⟩ := exists_finiteRank_lift_classifyingSpace_elementary R k p a
  let ι := elementaryToStable N R
  let μE := stableBlockSumElementary R
  have hH_inl :
      ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
        (TopCat.ofHom (MonoidHom.inl E E).classifyingSpaceMap ≫
          classifyingSpaceProdTop E E : BE ⟶ BE ⊗ BE) =
      ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
        (lift (𝟙 BE) (ConcreteCategory.ofHom (C := TopCat)
          (ContinuousMap.const (classifyingSpace E) (classifyingSpaceBasepoint E)))) := by
    obtain ⟨H1⟩ := classifyingSpaceMap_one_homotopic_const E E
    let cE : BE ⟶ BE := ConcreteCategory.ofHom (C := TopCat)
      (ContinuousMap.const (classifyingSpace E) (classifyingSpaceBasepoint E))
    have h01 : (TopCat.ofHom (MonoidHom.inl E E).classifyingSpaceMap ≫
        classifyingSpaceProdTop E E : BE ⟶ BE ⊗ BE) ≫ fst BE BE = 𝟙 BE := by
      rw [Category.assoc, classifyingSpaceProdTop_fst, topCat_ofHom_classifyingSpaceMap_comp]
      change TopCat.ofHom (MonoidHom.id E).classifyingSpaceMap = 𝟙 BE
      rw [MonoidHom.classifyingSpaceMap_id]; rfl
    have h02 : (TopCat.ofHom (MonoidHom.inl E E).classifyingSpaceMap ≫
        classifyingSpaceProdTop E E : BE ⟶ BE ⊗ BE) ≫ snd BE BE =
        TopCat.ofHom (1 : E →* E).classifyingSpaceMap := by
      rw [Category.assoc, classifyingSpaceProdTop_snd, topCat_ofHom_classifyingSpaceMap_comp]; rfl
    refine TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      { toFun := fun q ↦ (q.2, H1 q)
        continuous_toFun := continuous_snd.prodMk H1.continuous
        map_zero_left := fun x ↦ Prod.ext
          (congrArg (fun φ : BE ⟶ BE ↦ φ x) h01).symm
          ((H1.apply_zero x).trans (congrArg (fun φ : BE ⟶ BE ↦ φ x) h02).symm)
        map_one_left := fun x ↦ Prod.ext
          (congrArg (fun φ : BE ⟶ BE ↦ φ x) (lift_fst (𝟙 BE) cE)).symm
          ((H1.apply_one x).trans
            (congrArg (fun φ : BE ⟶ BE ↦ φ x) (lift_snd (𝟙 BE) cE)).symm) }
      (𝟙_ (ModuleCat.{u} k)) p
  have hcross : bePontryaginMul R k p 0 p (add_zero p)
      (((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
        (TopCat.ofHom ι.classifyingSpaceMap) a')
      (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (classifyingSpaceBasepoint E)
        (1 : k)) =
      ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
        (TopCat.ofHom ((μE.comp (MonoidHom.inl E E)).comp ι).classifyingSpaceMap) a' := by
    change ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
      (TopCat.ofHom μE.classifyingSpaceMap) ((classifyingSpaceProdHomologyIso E E k p).inv
        (((singularHomologyFunctor (ModuleCat.{u} k) p).map (λ_ (𝟙_ _)).hom).app (BE ⊗ BE)
          (TopCat.singularHomologyCross BE BE (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
            p 0 p (add_zero p)
            ((((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
              (TopCat.ofHom ι.classifyingSpaceMap) a') ⊗ₜ[k]
              (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k))
                (classifyingSpaceBasepoint E) (1 : k)))))) = _
    rw [singularHomologyCross_zero_right (X := BE) (Y := BE) (classifyingSpaceBasepoint E) k p _,
      ← hH_inl, Functor.map_comp, CategoryTheory.comp_apply]
    change ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
      (TopCat.ofHom μE.classifyingSpaceMap) ((classifyingSpaceProdHomologyIso E E k p).inv
        ((classifyingSpaceProdHomologyIso E E k p).hom _)) = _
    rw [Iso.hom_inv_id_apply, ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp]
    congr 2; ext x
    simp only [MonoidHom.classifyingSpaceMap_comp]; rfl
  rw [hcross]
  obtain ⟨w, hw⟩ := exists_conj_stableBlockSumElementary_one_right N R
  have hconj : (conjHom w).comp ((μE.comp (MonoidHom.inl E E)).comp ι) = ι := by
    ext x : 1; exact hw x
  exact congrArg (fun φ ↦ φ a')
    (homologyMap_classifyingSpaceMap_eq_of_conj k ((μE.comp (MonoidHom.inl E E)).comp ι)
      ι w hconj p).symm

/-- **Left unit law of `bePontryaginMul`**: `[b₀] · a = a`. -/
@[simp]
theorem bePontryaginMul_one_left (R : Type u) [Ring R] (k : Type u) [CommRing k] (q : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj
      (TopCat.of (classifyingSpace (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)))) :
    bePontryaginMul R k 0 q q (zero_add q)
      (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k))
        (classifyingSpaceBasepoint (TauCeti.StableGeneralLinearGroup.elementarySubgroup R))
        (1 : k)) a = a := by
  rw [bePontryaginMul_comm R k 0 q q (zero_add q)]
  simp

end StableElementaryPontryagin

end PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpaceStructure
