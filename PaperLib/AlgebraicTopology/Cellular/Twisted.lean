module

public import PaperLib.AlgebraicTopology.LocalCoefficient.MonodromyEquivalence
public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients
public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
public import TauCeti.AlgebraicTopology.Singular.Twisted.Additivity.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.Equivalence
public import TauCeti.AlgebraicTopology.Singular.Twisted.Excision
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

import PaperLib.AlgebraicTopology.LocalCoefficient.CharacterSystem
import TauCeti.AlgebraicTopology.ClassifyingSpace.Comparison
import TauCeti.AlgebraicTopology.ClassifyingSpace.Monodromy
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# Twisted Cellular Homology, Twisted Euler–Poincaré, and 2-Skeleton Invariance

Twisted cellular homology on relative and absolute CW complexes, cellular–singular comparison,
twisted Euler–Poincaré over a division ring, and 2-skeleton invariance of `H₀` and `H₁`.

## Main declarations

- **Pairs & skeleta**: `TopPair.twistedHomologyEmptyIso`,
  `TauCeti.twistedHomologyDiskBoundaryPairIso`, `TauCeti.isZero_twistedHomology_skeletonPair_of_ne`,
  `TauCeti.twistedCellularChainGroupIso`.
- **Chain complex & comparison**: `TauCeti.twistedCellularChainComplex`,
  `TauCeti.twistedCellularHomologyIso`, `TauCeti.twistedCellularSingularHomologyIso`,
  `TauCeti.twistedCellularSingularHomologyIsoOfCWComplex`,
  `TauCeti.twistedCellularSingularHomologyIsoUniv`.
- **Euler–Poincaré & 2-complexes**: `TauCeti.finsum_finrank_twistedHomology_of_finite_cwComplex`,
  `TauCeti.finrank_twistedHomology_twoComplex`,
  `TauCeti.cwEulerChar_eq_finrank_twistedHomology_two`,
  `TauCeti.cwEulerChar_eq_zero_iff_isZero_twistedHomology_two`.
- **Group homology & witness**: `TauCeti.twistedHomologyIsoGroupHomologyOfIsAspherical`,
  `TauCeti.twistedHomologyZeroIsoGroupHomology`, `TauCeti.twistedHomologyOneIsoGroupHomology`,
  `TauCeti.sphere1MobiusSystem`, `TauCeti.finsum_finrank_twistedHomology_sphere1MobiusSystem`.
-/

public section
noncomputable section
open CategoryTheory Limits Metric Module Set Topology Topology.RelCWComplex
open scoped Simplicial unitInterval DirectSum

namespace TopPair
section EmptySubspace
universe u w
variable {R : Type u} [Ring R] (P : TopPair.{w})
  (L : TauCeti.LocalCoefficientSystem.{u, w, w} R P.fst)

/-- An isomorphism of local systems induces an isomorphism on relative twisted homology. -/
instance instIsIsoTwistedHomologyCoefficientMap
    {K : TauCeti.LocalCoefficientSystem.{u, w, w} R P.fst} (η : L ⟶ K) [IsIso η] (k : ℕ) :
    IsIso (P.twistedHomologyCoefficientMap η k) :=
  ⟨P.twistedHomologyCoefficientMap (inv η) k,
    by rw [← P.twistedHomologyCoefficientMap_comp, IsIso.hom_inv_id,
      P.twistedHomologyCoefficientMap_id],
    by rw [← P.twistedHomologyCoefficientMap_comp, IsIso.inv_hom_id,
      P.twistedHomologyCoefficientMap_id]⟩

/-- When the subspace `P.snd` is empty, the subspace twisted chain complex is zero. -/
theorem isZero_subspaceTwistedChainComplex_of_isEmpty [IsEmpty P.snd] :
    IsZero (P.subspaceSystem L).twistedChainComplex := by
  have hX (n : ℕ) : IsZero (((P.subspaceSystem L).twistedChainComplex).X n) := by
    have : IsEmpty ((TopCat.toSSet.obj P.snd) _⦋n⦌) :=
      ⟨fun z ↦ isEmptyElim
        (TauCeti.TopCat.simplexMap z (SimplexCategory.toTopInitialVertex ⦋n⦌))⟩
    exact ((P.subspaceSystem L).isColimitTwistedChainComplexXCofan n).isZero_pt
      (Functor.isZero _ fun j ↦ isEmptyElim j.as)
  refine (IsZero.iff_id_eq_zero _).2 ?_; ext n : 1; exact (hX n).eq_of_src _ _

/-- When `P.snd` is empty, the quotient map to relative twisted chains is an isomorphism. -/
instance instIsIsoTwistedChainComplexπOfIsEmpty [IsEmpty P.snd] :
    IsIso (P.twistedChainComplexπ L) :=
  (P.shortExact_twistedChainComplexShortComplex L).isIso_g_iff.2
    (P.isZero_subspaceTwistedChainComplex_of_isEmpty L)

/-- When `P.snd` is empty, the quotient map to relative twisted homology is an isomorphism. -/
instance instIsIsoTwistedHomologyπOfIsEmpty [IsEmpty P.snd] (k : ℕ) :
    IsIso (P.twistedHomologyπ L k) :=
  inferInstanceAs
    (IsIso ((HomologicalComplex.homologyFunctor _ _ k).map (P.twistedChainComplexπ L)))

/-- Canonical isomorphism between ambient and relative twisted homology when `P.snd` is empty. -/
def twistedHomologyEmptyIso [IsEmpty P.snd] (k : ℕ) :
    L.twistedHomology k ≅ P.twistedHomology L k := asIso (P.twistedHomologyπ L k)

@[simp] theorem twistedHomologyEmptyIso_hom [IsEmpty P.snd] (k : ℕ) :
    (P.twistedHomologyEmptyIso L k).hom = P.twistedHomologyπ L k := (rfl)
end EmptySubspace
end TopPair

namespace TauCeti
universe u w
local instance instHasCoproductsModuleCat {R : Type u} [Ring R] :
    HasCoproducts.{w} (ModuleCat.{w} R) := fun J ↦ ModuleCat.hasColimitsOfShape R (Discrete J)

private lemma comp_mid_zero_right {C : Type*} [Category C] [HasZeroMorphisms C] {U V W X Y Z : C}
    (a₁ : U ⟶ V) (a₂ : V ⟶ W) (f : W ⟶ X) (g : X ⟶ Y) (b : Y ⟶ Z) (h : f ≫ g = 0) :
    (a₁ ≫ a₂ ≫ f) ≫ (g ≫ b) = 0 := by
  rw [Category.assoc, Category.assoc, ← Category.assoc f, h, zero_comp, comp_zero, comp_zero]

private lemma comp_cancel_iso_comp {C : Type*} [Category C] [HasZeroMorphisms C] {W X Y Z : C}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ X) (k : X ⟶ Z)
    (hgh : g ≫ h = 𝟙 X) (hfk : f ≫ k = 0) : (f ≫ g) ≫ (h ≫ k) = 0 := by
  rw [Category.assoc, ← Category.assoc g, hgh, Category.id_comp, hfk]

private lemma cancel_iso_comp {C : Type*} [Category C] {X Y Z : C}
    (g : X ⟶ Y) (h : Y ⟶ X) (k : X ⟶ Z) (hgh : g ≫ h = 𝟙 X) : g ≫ (h ≫ k) = k := by
  rw [← Category.assoc, hgh, Category.id_comp]

private lemma comp_zero_right {C : Type*} [Category C] [HasZeroMorphisms C] {X Y Z W : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (hfg : f ≫ g = 0) : f ≫ (g ≫ h) = 0 := by
  rw [← Category.assoc, hfg, zero_comp]

private lemma comp_assoc_eq {C : Type*} [Category C] {V W X Y Z : C}
    (a : V ⟶ W) (b : W ⟶ X) (c : X ⟶ Y) (d : Y ⟶ Z) (f : V ⟶ Y)
    (hf : f = a ≫ b ≫ c) : a ≫ b ≫ c ≫ d = f ≫ d := by rw [hf, Category.assoc, Category.assoc]

private def twistedHomologyCoeffIso {R : Type u} [Ring R] (P : TopPair.{w})
    {L₁ L₂ : LocalCoefficientSystem.{u, w, w} R P.fst} (e : L₁ ≅ L₂) (k : ℕ) :
    P.twistedHomology L₁ k ≅ P.twistedHomology L₂ k where
  hom := P.twistedHomologyCoefficientMap e.hom k
  inv := P.twistedHomologyCoefficientMap e.inv k
  hom_inv_id := by
    rw [← P.twistedHomologyCoefficientMap_comp, Iso.hom_inv_id, P.twistedHomologyCoefficientMap_id]
  inv_hom_id := by
    rw [← P.twistedHomologyCoefficientMap_comp, Iso.inv_hom_id, P.twistedHomologyCoefficientMap_id]

section DiskBoundaryPair
variable {R : Type u} [Ring R]

/-- An isomorphism of local systems induces an isomorphism on absolute twisted homology. -/
instance instIsIsoTwistedHomologyCoefficientMap {Y : TopCat.{w}}
    {L K : LocalCoefficientSystem.{u, w, w} R Y} (η : L ⟶ K) [IsIso η] (k : ℕ) :
    IsIso (LocalCoefficientSystem.twistedHomologyCoefficientMap η k) :=
  ⟨LocalCoefficientSystem.twistedHomologyCoefficientMap (inv η) k,
    by rw [← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp, IsIso.hom_inv_id,
      LocalCoefficientSystem.twistedHomologyCoefficientMap_id],
    by rw [← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp, IsIso.inv_hom_id,
      LocalCoefficientSystem.twistedHomologyCoefficientMap_id]⟩

/-- The Euclidean disk `TopCat.disk n` is contractible and hence simply connected. -/
instance instSimplyConnectedSpaceDisk (n : ℕ) : SimplyConnectedSpace (TopCat.disk.{w} n) := by
  have : ContractibleSpace (TopCat.disk.{w} n) := TauCeti.TopCat.contractibleSpace_disk n
  infer_instance

/-- Relative twisted homology of `(𝔻ⁿ, 𝕊ⁿ⁻¹)` is ordinary relative homology in `L(diskCenter n)`. -/
def twistedHomologyDiskBoundaryPairConstantIso (n : ℕ)
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.disk.{w} n)) (k : ℕ) :
    (diskBoundaryPair.{w} n).twistedHomology L k ≅ (diskBoundaryPair.{w} n).singularHomology
      (L.obj (FundamentalGroupoid.mk (diskCenter.{w} n))) k :=
  twistedHomologyCoeffIso (diskBoundaryPair.{w} n)
    (LocalCoefficientSystem.simplyConnectedTrivializationIso L (diskCenter.{w} n)) k ≪≫
    (diskBoundaryPair.{w} n).twistedHomologyConstantIso
      (L.obj (FundamentalGroupoid.mk (diskCenter.{w} n))) k

/-- **Relative twisted homology of `(𝔻ⁿ, 𝕊ⁿ⁻¹)` vanishes outside degree `n`.** -/
theorem isZero_twistedHomology_diskBoundaryPair_of_ne {n k : ℕ}
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.disk.{w} n)) (hk : k ≠ n) :
    IsZero ((diskBoundaryPair.{w} n).twistedHomology L k) :=
  (isZero_singularHomology_diskBoundaryPair_of_ne
    (L.obj (FundamentalGroupoid.mk (diskCenter.{w} n))) hk).of_iso
    (twistedHomologyDiskBoundaryPairConstantIso n L k)

/-- **Relative twisted homology of `(𝔻ⁿ, 𝕊ⁿ⁻¹)` in degree `n` is the center fibre `L(0)`.** -/
def twistedHomologyDiskBoundaryPairIso (n : ℕ)
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.disk.{w} n)) :
    (diskBoundaryPair.{w} n).twistedHomology L n ≅
      L.obj (FundamentalGroupoid.mk (diskCenter.{w} n)) :=
  twistedHomologyDiskBoundaryPairConstantIso n L n ≪≫
    singularHomologyDiskBoundaryPairIso (L.obj (FundamentalGroupoid.mk (diskCenter.{w} n))) n

/-- Any isomorphism of topological pairs induces an isomorphism on relative twisted homology. -/
instance instIsIsoTwistedHomologyMapOfIsIso {P Q : TopPair.{w}} (f : P ⟶ Q) [IsIso f]
    (L : LocalCoefficientSystem.{u, w, w} R Q.fst) (k : ℕ) :
    IsIso (TopPair.twistedHomologyMap f L k) :=
  L.isIso_relativeTwistedHomologyMap_of_homotopyInverse f (inv f)
    ⟨by rw [IsIso.hom_inv_id]; exact TopPair.Homotopy.refl (𝟙 P)⟩
    ⟨by rw [IsIso.inv_hom_id]; exact TopPair.Homotopy.refl (𝟙 Q)⟩ k

/-- Relative twisted homology of `∐ᵢ (Dⁿ, Sⁿ⁻¹)` vanishes outside degree `n`. -/
theorem isZero_twistedHomology_sigmaDiskPair_of_ne (ι : Type w) {n k : ℕ}
    (L : LocalCoefficientSystem.{u, w, w} R (sigmaDiskPair ι n).fst) (hk : k ≠ n) :
    IsZero ((sigmaDiskPair ι n).twistedHomology L k) := by
  let f := (sigmaDiskBoundaryPairIso ι n).hom
  have hzero : IsZero ((TopPair.sigma fun _ : ι ↦ diskBoundaryPair.{w} n).twistedHomology
      ((LocalCoefficientSystem.pullback (TopPair.Hom.fst f).hom).obj L) k) :=
    (TopPair.isColimitCofanTwistedHomology (fun _ : ι ↦ diskBoundaryPair.{w} n) _ k).isZero_pt
      (Functor.isZero _ fun _ ↦ isZero_twistedHomology_diskBoundaryPair_of_ne _ hk)
  exact hzero.of_iso (asIso (TopPair.twistedHomologyMap f L k)).symm
end DiskBoundaryPair

section CharacteristicMap
variable {R : Type u} [Ring R]
section SigmaShell
variable (ι : Type w) (n : ℕ)

private abbrev twistedSigmaShellPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1))
    {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖}

private abbrev twistedSigmaOpenShellPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Σ _ : ι, ball (0 : Fin n → ℝ) 1))
    {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖}

private lemma mapsTo_sphere_twistedShell :
    MapsTo (𝟙 (TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)))
      {p | ‖(p.2 : Fin n → ℝ)‖ = 1} {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖} :=
  fun _ hp ↦ sigma_sphere_subset_shell ι n hp

private lemma mapsTo_twistedShell_sphere :
    MapsTo (TopCat.ofHom (X := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1))
      (Y := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)) ((sigmaRadialPush ι n).curry 1))
      {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖} {p | ‖(p.2 : Fin n → ℝ)‖ = 1} := fun p hp ↦ by
  change ‖(((sigmaRadialPush ι n).curry 1 p).2 : Fin n → ℝ)‖ = 1
  rw [← (sigmaRadialHomotopy ι n).apply_one p]; exact norm_sigmaRadialHomotopy_one ι n hp

private abbrev sigmaDiskPairToTwistedShellPair :
    sigmaDiskPair ι n ⟶ twistedSigmaShellPair ι n :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)))
    (mapsTo_sphere_twistedShell ι n)

private abbrev twistedShellPairToSigmaDiskPair :
    twistedSigmaShellPair ι n ⟶ sigmaDiskPair ι n :=
  TopPair.ofSubsetMap (TopCat.ofHom ((sigmaRadialPush ι n).curry 1))
    (mapsTo_twistedShell_sphere ι n)

private lemma isIso_twistedHomologyMap_sigmaDiskPairToTwistedShellPair
    (L : LocalCoefficientSystem.{u, w, w} R (twistedSigmaShellPair ι n).fst) (k : ℕ) :
    IsIso (TopPair.twistedHomologyMap (sigmaDiskPairToTwistedShellPair ι n) L k) := by
  have h₁ : MapsTo (𝟙 (TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)) ≫
      TopCat.ofHom ((sigmaRadialPush ι n).curry 1))
      {p | ‖(p.2 : Fin n → ℝ)‖ = 1} {p | ‖(p.2 : Fin n → ℝ)‖ = 1} :=
    fun _ hp ↦ mapsTo_twistedShell_sphere ι n (sigma_sphere_subset_shell ι n hp)
  have h₂ : MapsTo (TopCat.ofHom ((sigmaRadialPush ι n).curry 1) ≫
      𝟙 (TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)))
      {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖} {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖} :=
    fun _ hp ↦ sigma_sphere_subset_shell ι n (mapsTo_twistedShell_sphere ι n hp)
  refine L.isIso_relativeTwistedHomologyMap_of_homotopyInverse
    (sigmaDiskPairToTwistedShellPair ι n) (twistedShellPairToSigmaDiskPair ι n) ⟨?_⟩ ⟨?_⟩ k
  · rw [sigmaDiskPairToTwistedShellPair, twistedShellPairToSigmaDiskPair,
      ← TopPair.ofSubsetMap_comp _ _ _ _ h₁, ← TopPair.ofSubsetMap_id (fun _ hx ↦ hx)]
    refine TopPair.ofSubsetHomotopy (sigmaRadialHomotopy ι n).symm fun t p hp ↦ ?_
    change ‖(((sigmaRadialHomotopy ι n).symm (t, p)).2 : Fin n → ℝ)‖ = 1
    rw [ContinuousMap.Homotopy.symm_apply, coe_sigmaRadialHomotopy_apply,
      radialPush_of_norm_eq_one (by norm_num) (by norm_num) _ hp]; exact hp
  · rw [sigmaDiskPairToTwistedShellPair, twistedShellPairToSigmaDiskPair,
      ← TopPair.ofSubsetMap_comp _ _ _ _ h₂, ← TopPair.ofSubsetMap_id (fun _ hx ↦ hx)]
    refine TopPair.ofSubsetHomotopy (sigmaRadialHomotopy ι n).symm fun t p hp ↦ ?_
    change 2⁻¹ ≤ ‖(((sigmaRadialHomotopy ι n).symm (t, p)).2 : Fin n → ℝ)‖
    rw [ContinuousMap.Homotopy.symm_apply]; rw [mem_ofPred_eq] at hp
    exact hp.trans (norm_le_norm_sigmaRadialHomotopy ι n _ p)

private abbrev twistedOpenShellPairToShellPair :
    twistedSigmaOpenShellPair ι n ⟶ twistedSigmaShellPair ι n :=
  TopPair.ofHom (TopCat.ofHom ⟨Sigma.map id fun _ ↦ inclusion ball_subset_closedBall,
      continuous_sigma_map.2 fun _ ↦ continuous_inclusion ball_subset_closedBall⟩)
    (TopCat.ofHom
      ⟨fun p ↦ ⟨Sigma.map id (fun _ ↦ inclusion ball_subset_closedBall) p.1, p.2⟩,
        (continuous_sigma_map.2 fun _ ↦ continuous_inclusion ball_subset_closedBall).comp
          continuous_subtype_val |>.subtype_mk _⟩) rfl

private lemma isIso_twistedHomologyMap_twistedOpenShellPairToShellPair
    (L : LocalCoefficientSystem.{u, w, w} R (twistedSigmaShellPair ι n).fst) (k : ℕ) :
    IsIso (TopPair.twistedHomologyMap (twistedOpenShellPairToShellPair ι n) L k) := by
  have hcont : Continuous fun p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 ↦ ‖(p.2 : Fin n → ℝ)‖ :=
    continuous_sigma fun _ ↦ continuous_norm.comp continuous_subtype_val
  have hemb : IsEmbedding (@Sigma.map ι ι (fun _ ↦ ball (0 : Fin n → ℝ) 1)
      (fun _ ↦ closedBall (0 : Fin n → ℝ) 1) id fun _ ↦ inclusion ball_subset_closedBall) := by
    rw [isEmbedding_sigmaMap Function.injective_id]; exact fun _ ↦ IsEmbedding.inclusion _
  refine TopPair.isIso_twistedHomologyMap_of_open_cover _ L hemb ?_
    (fun b : Bool ↦ bif b then {p | ‖(p.2 : Fin n → ℝ)‖ < 1}
      else {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖})
    (fun b ↦ by cases b <;> [exact isOpen_lt continuous_const hcont;
      exact isOpen_lt hcont continuous_const])
    (eq_univ_of_forall fun p ↦ mem_iUnion.2 <| by
      rcases lt_or_ge ‖(p.2 : Fin n → ℝ)‖ 1 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, show 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖ by linarith⟩)
    (fun b ↦ by cases b with
      | false => exact Or.inl fun p (hp : 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖) ↦ ⟨⟨p, hp.le⟩, rfl⟩
      | true => exact Or.inr fun p (hp : ‖(p.2 : Fin n → ℝ)‖ < 1) ↦
          ⟨⟨p.1, (p.2 : Fin n → ℝ), mem_ball_zero_iff.2 hp⟩, rfl⟩) k
  rintro ⟨i, y⟩ ⟨⟨q, hqS⟩, hq⟩
  have hq' : q = ⟨i, inclusion ball_subset_closedBall y⟩ := hq
  exact ⟨⟨⟨i, y⟩, by rw [hq'] at hqS; exact hqS⟩, rfl⟩

end SigmaShell

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- **Thickening the lower skeleton induces isomorphisms on relative twisted singular homology.** -/
theorem isIso_twistedHomologyMap_skeletonPairToNeighborhood_twisted (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, w} R (skeletonNeighborhoodPair C n).fst) :
    IsIso (TopPair.twistedHomologyMap (skeletonPairToNeighborhood C n) L k) :=
  L.isIso_relativeTwistedHomologyMap_of_homotopyInverse
    (skeletonPairToNeighborhood C n) (skeletonNeighborhoodToPair C n)
    ⟨skeletonPairToNeighborhoodHomotopy C n⟩ ⟨skeletonNeighborhoodToPairHomotopy C n⟩ k

private abbrev twistedSigmaCharacteristicMap (n : ℕ) :
    C(Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1, skeletonLT C ((n + 1 : ℕ) : ℕ∞)) where
  toFun p := ⟨map n p.1 p.2, map_mem_skeletonLT_succ p.1 (mem_closedBall_zero_iff.1 p.2.2)⟩
  continuous_toFun :=
    (continuous_sigma fun (j : cell C n) ↦ continuous_map_closedBall (C := C) j).subtype_mk _

private abbrev twistedShellPairToNeighborhoodPair (n : ℕ) :
    twistedSigmaShellPair (cell C n) n ⟶ skeletonNeighborhoodPair C n :=
  TopPair.ofHom (TopCat.ofHom (twistedSigmaCharacteristicMap C n))
    (TopCat.ofHom ⟨fun p ↦ ⟨map n p.1.1 p.1.2, (map_mem_skeletonNeighborhood_iff p.1.1
          (mem_closedBall_zero_iff.1 p.1.2.2)).2 p.2⟩,
      (continuous_subtype_val.comp ((twistedSigmaCharacteristicMap C n).continuous.comp
        continuous_subtype_val)).subtype_mk _⟩) rfl

private lemma isIso_twistedHomologyMap_openShellPairToNeighborhoodPair (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, w} R (skeletonNeighborhoodPair C n).fst) :
    IsIso (TopPair.twistedHomologyMap
      (twistedOpenShellPairToShellPair (cell C n) n ≫ twistedShellPairToNeighborhoodPair C n)
      L k) := by
  have hsub : (⋃ j : cell C n, openCell (C := C) n j) ⊆
      (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
    rw [← skeletonLT_succ_diff_skeletonLT n]; exact sdiff_subset
  refine TopPair.isIso_twistedHomologyMap_of_open_cover _ L ?_ ?_
    (fun b : Bool ↦ bif b then (Subtype.val ⁻¹' (skeletonLT C n : Set X))ᶜ else
      interior (Subtype.val ⁻¹' skeletonNeighborhood C n)) (fun b ↦ ?_) ?_ (fun b ↦ ?_) k
  · have h : ⇑(ConcreteCategory.hom (TopPair.Hom.fst
        (twistedOpenShellPairToShellPair (cell C n) n ≫
          twistedShellPairToNeighborhoodPair C n))) =
        inclusion hsub ∘ iUnionOpenCellHomeomorph (C := C) n :=
      funext fun p ↦ Subtype.ext (iUnionOpenCellHomeomorph_apply n p).symm
    rw [h]
    exact (IsEmbedding.inclusion hsub).comp (iUnionOpenCellHomeomorph (C := C) n).isEmbedding
  · rintro ⟨j, y⟩ ⟨⟨q, hqN⟩, hq⟩
    have hy : map n j y ∈ skeletonNeighborhood C n :=
      (show q = map n j y from congrArg Subtype.val hq) ▸ hqN
    exact ⟨⟨⟨j, y⟩,
      (map_mem_skeletonNeighborhood_iff j (mem_ball_zero_iff.1 y.2).le).1 hy⟩, rfl⟩
  · cases b <;> [exact isOpen_interior;
      exact ((skeletonLT C n).closed.preimage continuous_subtype_val).isOpen_compl]
  · refine eq_univ_of_forall fun (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) ↦ mem_iUnion.2 ?_
    by_cases hx : (x : X) ∈ (skeletonLT C n : Set X)
    · exact ⟨false, skeletonLT_subset_interior_skeletonNeighborhood C n hx⟩
    · exact ⟨true, hx⟩
  · cases b with
    | false => exact Or.inl fun (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
        (hx : x ∈ interior (Subtype.val ⁻¹' skeletonNeighborhood C n)) ↦
          ⟨⟨x.1, interior_subset (s := Subtype.val ⁻¹' skeletonNeighborhood C n) hx⟩, rfl⟩
    | true =>
      refine Or.inr fun (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) hx ↦ ?_
      obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_or_exists_map x.2
      · exact (hx hx').elim
      · exact ⟨⟨j, y, mem_ball_zero_iff.2 hy⟩, Subtype.ext hxy⟩

/-- **The characteristic maps of the `n`-cells induce isomorphisms on relative twisted singular
homology in every degree.** -/
instance instIsIsoTwistedHomologyMapCharacteristicPairMap (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, w} R (skeletonPair C n).fst) :
    IsIso (TopPair.twistedHomologyMap (characteristicPairMap C n) L k) := by
  let LN : LocalCoefficientSystem.{u, w, w} R (skeletonNeighborhoodPair C n).fst := L
  have hsq : characteristicPairMap C n ≫ skeletonPairToNeighborhood C n =
      sigmaDiskPairToTwistedShellPair (cell C n) n ≫ twistedShellPairToNeighborhoodPair C n := by
    refine MorphismProperty.Arrow.Hom.ext ?_ ?_
    · ext ⟨⟨j, y⟩, hy⟩; refine Subtype.ext ?_
      have ha :
          (TopPair.Hom.snd (sigmaDiskPairToTwistedShellPair (cell C n) n) ⟨⟨j, y⟩, hy⟩).1 =
            ⟨j, y⟩ := TopPair.ofSubsetMap_snd_apply _ _ _
      exact ((skeletonPairToNeighborhood_snd_apply C n _).trans
        (characteristicPairMap_snd_apply C n ⟨⟨j, y⟩, hy⟩)).trans
        (congrArg (fun p : Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1 ↦ map n p.1 p.2) ha).symm
    · ext x; refine Subtype.ext ?_
      have ha := TopPair.ofSubsetMap_fst_apply (𝟙 _) (mapsTo_sphere_twistedShell (cell C n) n) x
      exact ((congrArg Subtype.val (skeletonPairToNeighborhood_fst_apply C n _)).trans
        (characteristicPairMap_fst_apply C n x)).trans
        (congrArg (fun p : Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1 ↦ map n p.1 p.2) ha).symm
  have hOpen := isIso_twistedHomologyMap_openShellPairToNeighborhoodPair C n k LN
  rw [TopPair.twistedHomologyMap_comp, isIso_comp_left_iff] at hOpen
  have hShellOpen := isIso_twistedHomologyMap_twistedOpenShellPairToShellPair (cell C n) n
    ((LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (twistedShellPairToNeighborhoodPair C n)).hom).obj LN) k
  have hShellNbhd : IsIso (TopPair.twistedHomologyMap (twistedShellPairToNeighborhoodPair C n)
      LN k) := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hShellOpen hOpen
  have hDiskShell := isIso_twistedHomologyMap_sigmaDiskPairToTwistedShellPair (cell C n) n
    ((LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (twistedShellPairToNeighborhoodPair C n)).hom).obj LN) k
  have hNbhd := isIso_twistedHomologyMap_skeletonPairToNeighborhood_twisted C n k LN
  have hcomp : IsIso (TopPair.twistedHomologyMap
      (characteristicPairMap C n ≫ skeletonPairToNeighborhood C n) LN k) := by
    rw [hsq, TopPair.twistedHomologyMap_comp, isIso_comp_left_iff]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hDiskShell hShellNbhd
  rw [TopPair.twistedHomologyMap_comp, isIso_comp_left_iff] at hcomp
  have hfst : TopPair.Hom.fst (skeletonPairToNeighborhood C n) = 𝟙 (skeletonPair C n).fst := by
    ext x; exact skeletonPairToNeighborhood_fst_apply C n x
  have hL : (LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (skeletonPairToNeighborhood C n)).hom).obj LN ≅ L :=
    eqToIso (congrArg (fun g : (skeletonPair C n).fst ⟶ (skeletonPair C n).fst ↦
      (LocalCoefficientSystem.pullback g.hom).obj L) hfst) ≪≫
      (LocalCoefficientSystem.pullbackIdIso _).app L
  have hTarget := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hNbhd hcomp
  have hNat := TopPair.twistedHomologyMap_naturality (characteristicPairMap C n) _ hL.hom k
  have hCompIso : IsIso (TopPair.twistedHomologyMap (characteristicPairMap C n) _ k ≫
      (skeletonPair C n).twistedHomologyCoefficientMap hL.hom k) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hTarget inferInstance
  rwa [hNat, isIso_comp_left_iff] at hCompIso

/-- **Relative twisted homology of consecutive skeleta vanishes outside cell degree**:
`Hₖ(Xⁿ, Xⁿ⁻¹; L) = 0` for `k ≠ n`. -/
theorem isZero_twistedHomology_skeletonPair_of_ne {n k : ℕ}
    (L : LocalCoefficientSystem.{u, w, w} R (skeletonPair C n).fst) (hk : k ≠ n) :
    IsZero ((skeletonPair C n).twistedHomology L k) :=
  (isZero_twistedHomology_sigmaDiskPair_of_ne (cell C n) _ hk).of_iso
    (asIso (TopPair.twistedHomologyMap (characteristicPairMap C n) L k)).symm

/-- With no `n`-cells, the `n`-th relative twisted skeletal homology vanishes in every degree. -/
theorem isZero_twistedHomology_skeletonPair_of_isEmpty_cell (n k : ℕ) [IsEmpty (cell C n)]
    (L : LocalCoefficientSystem.{u, w, w} R (skeletonPair C n).fst) :
    IsZero ((skeletonPair C n).twistedHomology L k) := by
  let f := (sigmaDiskBoundaryPairIso (cell C n) n).hom ≫ characteristicPairMap C n
  have hf : IsIso (TopPair.twistedHomologyMap f L k) := by
    rw [TopPair.twistedHomologyMap_comp]; infer_instance
  have hzero : IsZero ((TopPair.sigma fun _ : cell C n ↦ diskBoundaryPair.{w} n).twistedHomology
      ((LocalCoefficientSystem.pullback (TopPair.Hom.fst f).hom).obj L) k) :=
    (TopPair.isColimitCofanTwistedHomology (fun _ : cell C n ↦ diskBoundaryPair.{w} n) _
      k).isZero_pt (Functor.isZero _ fun j ↦ isEmptyElim j.as)
  exact hzero.of_iso (@asIso _ _ _ _ (TopPair.twistedHomologyMap f L k) hf).symm

end CharacteristicMap

section TwistedCellularHomology
variable {R : Type u} [Ring R]
  {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- Inclusion of `skeletonObj C j` into `TopCat.of C` as a `TopCat` morphism. -/
abbrev skeletonInclusion (j : ℕ) : skeletonObj C j ⟶ TopCat.of C :=
  TopCat.ofHom (ContinuousMap.inclusion (skeletonLT C (j : ℕ∞)).subset_complex)

/-- Inclusion between skeletal stages `skeletonObj C l ⟶ skeletonObj C m` for `l ≤ m`. -/
abbrev skeletonStageInclusion {l m : ℕ} (h : l ≤ m) : skeletonObj C l ⟶ skeletonObj C m :=
  TopCat.ofHom (ContinuousMap.inclusion (skeletonLT_mono (C := C) (Nat.cast_le.mpr h)))

/-- The restriction of a local coefficient system `L` on `C` to `skeletonObj C m`. -/
abbrev skeletonLocalSystem (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (m : ℕ) :
    LocalCoefficientSystem.{u, w, w} R (skeletonObj C m) :=
  (LocalCoefficientSystem.pullback
    (ContinuousMap.inclusion (skeletonLT C (m : ℕ∞)).subset_complex)).obj L

/-- The center point `cellMap j 0 : C` of an `n`-cell `j : cell C n`. -/
def cellCenter {n : ℕ} (j : cell C n) : C :=
  cellMap (C := C) j ⟨0, mem_closedBall_self zero_le_one⟩

omit [T2Space X] in
@[simp]
theorem coe_cellCenter {n : ℕ} (j : cell C n) : (cellCenter C j : X) = map n j 0 :=
  coe_cellMap_apply j ⟨0, mem_closedBall_self zero_le_one⟩

/-- **The twisted cellular chain group in degree `n` is the coproduct of center fibres**:
`Hₙ(Xⁿ, Xⁿ⁻¹; L) ≅ ∐ j : cell C n, L(cellCenter C j)`. -/
def twistedCellularChainGroupIso (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    (skeletonPair C n).twistedHomology (skeletonLocalSystem C L (n + 1)) n ≅
      ∐ fun j : cell C n ↦ L.obj (FundamentalGroupoid.mk (cellCenter C j)) := by
  let L_pair : LocalCoefficientSystem.{u, w, w} R (skeletonPair C n).fst :=
    skeletonLocalSystem C L (n + 1)
  let f : TopPair.sigma (fun _ : cell C n ↦ diskBoundaryPair.{w} n) ⟶ skeletonPair C n :=
    (sigmaDiskBoundaryPairIso (cell C n) n).hom ≫ characteristicPairMap C n
  have hf : IsIso (TopPair.twistedHomologyMap f L_pair n) := by
    rw [TopPair.twistedHomologyMap_comp]; infer_instance
  refine (@asIso _ _ _ _ (TopPair.twistedHomologyMap f L_pair n) hf).symm ≪≫
    (TopPair.isColimitCofanTwistedHomology (fun _ : cell C n ↦ diskBoundaryPair.{w} n) _
      n).coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
    Sigma.mapIso fun j ↦ twistedHomologyDiskBoundaryPairIso n _ ≪≫ eqToIso ?_
  have hpt : (ContinuousMap.inclusion (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)
      (TopPair.Hom.fst (TopPair.sigmaι (fun _ : cell C n ↦ diskBoundaryPair.{w} n) j ≫ f)
        (diskCenter.{w} n)) = cellCenter C j := by
    refine Subtype.ext ?_
    have hval : (ConcreteCategory.hom (X := TopCat.disk.{w} n)
        (Y := TopCat.of (skeletonLT C ((n + 1 : ℕ) : ℕ∞)))
        (TopPair.Hom.fst (TopPair.sigmaι (fun _ : cell C n ↦ diskBoundaryPair.{w} n) j ≫ f))
        (diskCenter.{w} n)).1 =
        map n j ((EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph
          (((diskCenter.{w} n : TopCat.disk.{w} n) :
            ULift.{w} (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
              EuclideanSpace ℝ (Fin n))) := by
      erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, characteristicPairMap_fst_apply,
        sigmaDiskBoundaryPairIso_hom_fst_apply_fst,
        coe_sigmaDiskBoundaryPairIso_hom_fst_apply_snd]; rfl
    have h0 : (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph
        (((diskCenter.{w} n : TopCat.disk.{w} n) :
          ULift.{w} (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
            EuclideanSpace ℝ (Fin n)) = 0 := by
      rw [coe_diskCenter_down, ContinuousLinearEquiv.unitBallHomeomorph_apply, map_zero,
        gaugeRescale_zero]
    exact (hval.trans (congrArg (map n j) h0)).trans (coe_cellCenter C j).symm
  exact congrArg (fun p : C ↦ L.obj (FundamentalGroupoid.mk p)) hpt

/-- Restricting `skeletonLocalSystem C L m` along `l ≤ m` yields `skeletonLocalSystem C L l`. -/
def skeletonPullbackIso (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C))
    {l m : ℕ} (h : l ≤ m) :
    (LocalCoefficientSystem.pullback (skeletonStageInclusion C h).hom).obj
        (skeletonLocalSystem C L m) ≅ skeletonLocalSystem C L l :=
  ((LocalCoefficientSystem.pullbackCompIso (skeletonStageInclusion C h).hom
    (skeletonInclusion C m).hom).app L).symm ≪≫
    eqToIso (congrArg (fun g : skeletonObj C l ⟶ TopCat.of C ↦
      (LocalCoefficientSystem.pullback g.hom).obj L) (by ext; rfl))

private lemma skeletonPullbackIso_inv_app (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C))
    {l m : ℕ} (h : l ≤ m) (x : FundamentalGroupoid (skeletonObj C l)) :
    (skeletonPullbackIso C L h).inv.app x = 𝟙 _ := by
  erw [Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app]; simp; rfl

/-- The degree-`n` twisted cellular chain group `Hₙ(Xⁿ, Xⁿ⁻¹; L)`. -/
abbrev twistedCellularChainGroup (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    ModuleCat.{w} R := (skeletonPair C n).twistedHomology (skeletonLocalSystem C L (n + 1)) n

/-- The twisted cellular differential `Hₙ₊₁(Xⁿ⁺¹, Xⁿ; L) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹; L)`. -/
def twistedCellularDifferential (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    twistedCellularChainGroup C L (n + 1) ⟶ twistedCellularChainGroup C L n :=
  (skeletonPair C (n + 1)).twistedHomologyδ
      (skeletonLocalSystem C L (n + 2) :
        LocalCoefficientSystem.{u, w, w} R (skeletonPair C (n + 1)).fst) (n + 1) n ≫
    LocalCoefficientSystem.twistedHomologyCoefficientMap
      (skeletonPullbackIso C L (n + 1).le_succ).hom n ≫
    (skeletonPair C n).twistedHomologyπ (skeletonLocalSystem C L (n + 1)) n

/-- Two consecutive twisted cellular differentials compose to zero. -/
@[simp]
theorem twistedCellularDifferential_comp_twistedCellularDifferential
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    twistedCellularDifferential C L (n + 1) ≫ twistedCellularDifferential C L n = 0 := by
  let P := skeletonPair C (n + 1)
  let L₂ : LocalCoefficientSystem.{u, w, w} R P.fst := skeletonLocalSystem C L (n + 2)
  exact comp_mid_zero_right _ _ (P.twistedHomologyπ L₂ (n + 1))
    (P.twistedHomologyδ L₂ (n + 1) n) _ (P.twistedHomologyπ_comp_twistedHomologyδ L₂ (n + 1) n)

/-- **The twisted cellular chain complex** of `(C, D)` with local coefficients `L`. -/
def twistedCellularChainComplex (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) :
    ChainComplex (ModuleCat.{w} R) ℕ :=
  ChainComplex.of (twistedCellularChainGroup C L) (twistedCellularDifferential C L)
    (twistedCellularDifferential_comp_twistedCellularDifferential C L)

@[simp]
theorem twistedCellularChainComplex_X (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C))
    (n : ℕ) : (twistedCellularChainComplex C L).X n = twistedCellularChainGroup C L n := (rfl)

@[simp]
theorem twistedCellularChainComplex_d (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C))
    (n : ℕ) : (twistedCellularChainComplex C L).d (n + 1) n =
      eqToHom (twistedCellularChainComplex_X C L (n + 1)) ≫ twistedCellularDifferential C L n ≫
        eqToHom (twistedCellularChainComplex_X C L n).symm := by
  have h : ∀ m : ℕ, twistedCellularChainComplex_X C L m = rfl := fun _ ↦ Subsingleton.elim _ _
  rw [h (n + 1), h n]; unfold twistedCellularChainComplex
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; exact ChainComplex.of_d _ _ n

/-- With no `n`-cells, the `n`-th twisted cellular chain group is zero. -/
theorem isZero_twistedCellularChainGroup (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C))
    (n : ℕ) [IsEmpty (cell C n)] : IsZero (twistedCellularChainGroup C L n) :=
  isZero_twistedHomology_skeletonPair_of_isEmpty_cell C n n (skeletonLocalSystem C L (n + 1))

private abbrev twistedSkeletonBaseToSucc
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n k : ℕ) :
    (skeletonBasePair C n).twistedHomology (skeletonLocalSystem C L (n + 1)) k ⟶
      (skeletonBasePair C (n + 1)).twistedHomology (skeletonLocalSystem C L (n + 2)) k :=
  (TopTriple.innerPair.obj (skeletonBaseTriple C n)).twistedHomologyCoefficientMap
      (skeletonPullbackIso C L (n + 1).le_succ).inv k ≫
    TopPair.twistedHomologyMap (TopTriple.innerToTotal.app (skeletonBaseTriple C n))
      (skeletonLocalSystem C L (n + 2) :
        LocalCoefficientSystem.{u, w, w} R (skeletonBaseTriple C n).fst) k

private def twistedSkeletonBaseToPair
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    (skeletonBasePair C n).twistedHomology (skeletonLocalSystem C L (n + 1)) n ⟶
      (skeletonPair C n).twistedHomology (skeletonLocalSystem C L (n + 1)) n :=
  match n with
  | 0 => 𝟙 _
  | n + 1 => (skeletonBaseTriple C n).twistedHomologyTotalToOuter
      (skeletonLocalSystem C L (n + 2) :
        LocalCoefficientSystem.{u, w, w} R (skeletonBaseTriple C n).fst) (n + 1)

private abbrev twistedSkeletonBaseTripleδ
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    twistedCellularChainGroup C L (n + 1) ⟶
      (skeletonBasePair C n).twistedHomology (skeletonLocalSystem C L (n + 1)) n :=
  (skeletonBaseTriple C n).twistedHomologyδ
    (skeletonLocalSystem C L (n + 2) :
      LocalCoefficientSystem.{u, w, w} R (skeletonBaseTriple C n).fst) (n + 1) n ≫
    (TopTriple.innerPair.obj (skeletonBaseTriple C n)).twistedHomologyCoefficientMap
      (skeletonPullbackIso C L (n + 1).le_succ).hom n

private lemma twistedSkeletonBaseTripleδ_comp_toSucc
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    twistedSkeletonBaseTripleδ C L n ≫ twistedSkeletonBaseToSucc C L n n = 0 := by
  let T := skeletonBaseTriple C n; let P := TopTriple.innerPair.obj T
  let L₂ : LocalCoefficientSystem.{u, w, w} R T.fst := skeletonLocalSystem C L (n + 2)
  let e := skeletonPullbackIso C L (n + 1).le_succ
  exact comp_cancel_iso_comp (T.twistedHomologyδ L₂ (n + 1) n)
    (P.twistedHomologyCoefficientMap e.hom n) (P.twistedHomologyCoefficientMap e.inv n)
    (TopPair.twistedHomologyMap (TopTriple.innerToTotal.app T) L₂ n)
    (twistedHomologyCoeffIso P e n).hom_inv_id (T.twistedHomologyδ_comp L₂ (n + 1) n)

private lemma twistedSkeletonBaseToPair_comp_δ
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    twistedSkeletonBaseToPair C L (n + 1) ≫ twistedSkeletonBaseTripleδ C L n = 0 := by
  let T := skeletonBaseTriple C n
  let L₂ : LocalCoefficientSystem.{u, w, w} R T.fst := skeletonLocalSystem C L (n + 2)
  exact comp_zero_right (T.twistedHomologyTotalToOuter L₂ (n + 1))
    (T.twistedHomologyδ L₂ (n + 1) n) _ (T.comp_twistedHomologyδ L₂ (n + 1) n)

private lemma twistedCellularDifferential_eq_δ_comp
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    twistedCellularDifferential C L n =
      twistedSkeletonBaseTripleδ C L n ≫ twistedSkeletonBaseToPair C L n := by
  let T := skeletonBaseTriple C n; let P := TopTriple.innerPair.obj T
  let L₂ : LocalCoefficientSystem.{u, w, w} R T.fst := skeletonLocalSystem C L (n + 2)
  let LP : LocalCoefficientSystem.{u, w, w} R P.fst := skeletonLocalSystem C L (n + 1)
  let η : (TopTriple.outerPair.obj T).subspaceSystem L₂ ⟶ LP :=
    (skeletonPullbackIso C L (n + 1).le_succ).hom
  have h1 : T.twistedHomologyδ L₂ (n + 1) n ≫ P.twistedHomologyCoefficientMap η n =
      (TopTriple.outerPair.obj T).twistedHomologyδ L₂ (n + 1) n ≫
        (LocalCoefficientSystem.twistedHomologyCoefficientMap η n ≫ P.twistedHomologyπ LP n) := by
    rw [T.twistedHomologyδ_eq_comp_twistedHomologyπ L₂ (n + 1) n, Category.assoc,
      P.twistedHomologyπ_comp_twistedHomologyCoefficientMap η n]
  cases n with
  | zero => exact h1.symm.trans (Category.comp_id _).symm
  | succ m =>
    let T' := skeletonBaseTriple C m
    let L₁ : LocalCoefficientSystem.{u, w, w} R T'.fst := skeletonLocalSystem C L (m + 2)
    have hpi : (TopTriple.totalPair.obj T').twistedHomologyπ L₁ (m + 1) ≫
        T'.twistedHomologyTotalToOuter L₁ (m + 1) =
        (TopTriple.outerPair.obj T').twistedHomologyπ L₁ (m + 1) := by
      simpa only [HomologicalComplex.homologyMap_comp] using
        congrArg (fun φ ↦ HomologicalComplex.homologyMap φ (m + 1))
          (TopTriple.twistedChainComplexπ_comp_totalToOuter.{u, w, w} T' L₁)
    exact (congrArg
      (fun f ↦ (TopTriple.outerPair.obj T).twistedHomologyδ L₂ (m + 2) (m + 1) ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap η (m + 1) ≫ f) hpi.symm).trans
      (comp_assoc_eq ((TopTriple.outerPair.obj T).twistedHomologyδ L₂ (m + 2) (m + 1))
        (LocalCoefficientSystem.twistedHomologyCoefficientMap η (m + 1))
        (P.twistedHomologyπ LP (m + 1)) (T'.twistedHomologyTotalToOuter L₁ (m + 1)) _ h1)

private lemma twistedSkeletonBaseTriple_exact_outer
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    (ShortComplex.mk _ _ (twistedSkeletonBaseToPair_comp_δ C L n)).Exact := by
  let T := skeletonBaseTriple C n; let P := TopTriple.innerPair.obj T
  let L₂ : LocalCoefficientSystem.{u, w, w} R T.fst := skeletonLocalSystem C L (n + 2)
  let e := skeletonPullbackIso C L (n + 1).le_succ
  let S₁ := ShortComplex.mk _ _ (T.comp_twistedHomologyδ L₂ (n + 1) n)
  exact ShortComplex.exact_of_iso (S₁ := S₁)
    (ShortComplex.isoMk (Iso.refl S₁.X₁) (Iso.refl S₁.X₂) (twistedHomologyCoeffIso P e n)
      ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _))
    (T.twistedHomology_exact_outer L₂ (n + 1) n)

private lemma twistedSkeletonBaseTriple_exact_inner
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    (ShortComplex.mk _ _ (twistedSkeletonBaseTripleδ_comp_toSucc C L n)).Exact := by
  let T := skeletonBaseTriple C n; let P := TopTriple.innerPair.obj T
  let L₂ : LocalCoefficientSystem.{u, w, w} R T.fst := skeletonLocalSystem C L (n + 2)
  let e := skeletonPullbackIso C L (n + 1).le_succ
  let S₁ := ShortComplex.mk _ _ (T.twistedHomologyδ_comp L₂ (n + 1) n)
  exact ShortComplex.exact_of_iso (S₁ := S₁)
    (ShortComplex.isoMk (Iso.refl S₁.X₁) (twistedHomologyCoeffIso P e n)
      (Iso.refl S₁.X₃) (Category.id_comp _)
      ((cancel_iso_comp (P.twistedHomologyCoefficientMap e.hom n)
        (P.twistedHomologyCoefficientMap e.inv n)
        (TopPair.twistedHomologyMap (TopTriple.innerToTotal.app T) L₂ n)
        (twistedHomologyCoeffIso P e n).hom_inv_id).trans (Category.comp_id _).symm))
    (T.twistedHomology_exact_inner L₂ (n + 1) n)

private instance instEpiTwistedSkeletonBaseToSucc
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    Epi (twistedSkeletonBaseToSucc C L n n) := by
  let T := skeletonBaseTriple C n; let P := TopTriple.innerPair.obj T
  let L₂ : LocalCoefficientSystem.{u, w, w} R T.fst := skeletonLocalSystem C L (n + 2)
  let e := skeletonPullbackIso C L (n + 1).le_succ
  have h1 : Epi (P.twistedHomologyCoefficientMap e.inv n) :=
    @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv (twistedHomologyCoeffIso P e n))
  have h2 : Epi (TopPair.twistedHomologyMap (TopTriple.innerToTotal.app T) L₂ n) :=
    (T.twistedHomology_exact_total L₂ n).epi_f
      ((isZero_twistedHomology_skeletonPair_of_ne C L₂
        (Nat.ne_of_lt n.lt_succ_self)).eq_of_tgt _ _)
  exact @epi_comp _ _ _ _ _ (P.twistedHomologyCoefficientMap e.inv n) h1
    (TopPair.twistedHomologyMap (TopTriple.innerToTotal.app T) L₂ n) h2

/-- **Twisted homology of `(Xⁿ, X⁻¹)` vanishes above `n`**: `Hₖ(Xⁿ, X⁻¹; L) = 0` for `n < k`. -/
theorem isZero_twistedHomology_skeletonBasePair_of_lt
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) {n k : ℕ} (hk : n < k) :
    IsZero ((skeletonBasePair C n).twistedHomology (skeletonLocalSystem C L (n + 1)) k) := by
  induction n with
  | zero => exact isZero_twistedHomology_skeletonPair_of_ne C (skeletonLocalSystem C L 1) hk.ne'
  | succ n ih =>
    let T := skeletonBaseTriple C n; let P := TopTriple.innerPair.obj T
    let L₂ : LocalCoefficientSystem.{u, w, w} R T.fst := skeletonLocalSystem C L (n + 2)
    let e := skeletonPullbackIso C L (n + 1).le_succ
    have hinner := (ih (Nat.lt_of_succ_lt hk)).of_iso (twistedHomologyCoeffIso P e k)
    exact (T.twistedHomology_exact_total L₂ k).isZero_X₂ (hinner.eq_of_src _ _)
      ((isZero_twistedHomology_skeletonPair_of_ne C L₂ hk.ne').eq_of_tgt _ _)

private instance instMonoTwistedSkeletonBaseToPair
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    Mono (twistedSkeletonBaseToPair C L n) := by
  cases n with
  | zero => change Mono (𝟙 _); infer_instance
  | succ n =>
    let T := skeletonBaseTriple C n; let P := TopTriple.innerPair.obj T
    let L₂ : LocalCoefficientSystem.{u, w, w} R T.fst := skeletonLocalSystem C L (n + 2)
    let e := skeletonPullbackIso C L (n + 1).le_succ
    have hinner := (isZero_twistedHomology_skeletonBasePair_of_lt C L n.lt_succ_self).of_iso
      (twistedHomologyCoeffIso P e (n + 1))
    exact (T.twistedHomology_exact_total L₂ (n + 1)).mono_g (hinner.eq_of_src _ _)

private abbrev twistedCellularCyclesι
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    (skeletonBasePair C n).twistedHomology (skeletonLocalSystem C L (n + 1)) n ⟶
      (twistedCellularChainComplex C L).X n :=
  twistedSkeletonBaseToPair C L n ≫ eqToHom (twistedCellularChainComplex_X C L n).symm

private lemma twistedCellularCyclesι_comp_d
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    twistedCellularCyclesι C L n ≫ (twistedCellularChainComplex C L).d n (n - 1) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    change twistedCellularCyclesι C L (n + 1) ≫ (twistedCellularChainComplex C L).d (n + 1) n = 0
    rw [twistedCellularCyclesι, twistedCellularChainComplex_d,
      twistedCellularDifferential_eq_δ_comp]
    have hc : eqToHom (twistedCellularChainComplex_X C L (n + 1)).symm ≫
        eqToHom (twistedCellularChainComplex_X C L (n + 1)) = 𝟙 _ := by simp
    exact comp_cancel_iso_comp (twistedSkeletonBaseToPair C L (n + 1)) _ _ _ hc
      (comp_zero_right (twistedSkeletonBaseToPair C L (n + 1))
        (twistedSkeletonBaseTripleδ C L n) _ (twistedSkeletonBaseToPair_comp_δ C L n))

private lemma twistedCellularCycles_exact
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    (ShortComplex.mk _ _ (twistedCellularCyclesι_comp_d C L n)).Exact := by
  cases n with
  | zero =>
    rw [ShortComplex.exact_iff_epi _ ((twistedCellularChainComplex C L).shape 0 0 (by simp))]
    have h0 : Epi (twistedSkeletonBaseToPair C L 0) := by change Epi (𝟙 _); infer_instance
    exact @epi_comp _ _ _ _ _ (twistedSkeletonBaseToPair C L 0) h0 _ inferInstance
  | succ n =>
    refine (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      (S₁ := ShortComplex.mk _ _ (twistedSkeletonBaseToPair_comp_δ C L n))
      (S₂ := ShortComplex.mk _ _ (twistedCellularCyclesι_comp_d C L (n + 1)))
      { τ₁ := 𝟙 _, τ₂ := eqToHom (twistedCellularChainComplex_X C L (n + 1)).symm
        τ₃ := twistedCellularCyclesι C L n
        comm₁₂ := by simp [twistedCellularCyclesι]
        comm₂₃ := by simp [twistedCellularCyclesι, twistedCellularDifferential_eq_δ_comp] }).1
      (twistedSkeletonBaseTriple_exact_outer C L n)

private def twistedCellularLeftHomologyData
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    ((twistedCellularChainComplex C L).sc' (n + 1) n (n - 1)).LeftHomologyData := by
  have hlift : (twistedCellularCycles_exact C L n).fIsKernel.lift
      (KernelFork.ofι ((twistedCellularChainComplex C L).d (n + 1) n)
        ((twistedCellularChainComplex C L).d_comp_d (n + 1) n (n - 1))) =
      eqToHom (twistedCellularChainComplex_X C L (n + 1)) ≫ twistedSkeletonBaseTripleδ C L n := by
    rw [← cancel_mono (twistedCellularCyclesι C L n), Category.assoc]
    have hd : (twistedCellularChainComplex C L).d (n + 1) n =
        eqToHom (twistedCellularChainComplex_X C L (n + 1)) ≫
          twistedSkeletonBaseTripleδ C L n ≫ twistedCellularCyclesι C L n := by
      rw [twistedCellularChainComplex_d, twistedCellularDifferential_eq_δ_comp]
      simp only [twistedCellularCyclesι, Category.assoc]
    rw [← hd]; exact Fork.IsLimit.lift_ι _
  exact
    { K := (skeletonBasePair C n).twistedHomology (skeletonLocalSystem C L (n + 1)) n
      H := (skeletonBasePair C (n + 1)).twistedHomology (skeletonLocalSystem C L (n + 2)) n
      i := twistedCellularCyclesι C L n, wi := twistedCellularCyclesι_comp_d C L n
      hi := (twistedCellularCycles_exact C L n).fIsKernel, π := twistedSkeletonBaseToSucc C L n n
      wπ := (congrArg (· ≫ twistedSkeletonBaseToSucc C L n n) hlift).trans
        (by rw [Category.assoc, twistedSkeletonBaseTripleδ_comp_toSucc, comp_zero])
      hπ := isCokernelEpiComp (twistedSkeletonBaseTriple_exact_inner C L n).gIsCokernel
        (eqToHom (twistedCellularChainComplex_X C L (n + 1))) hlift }

/-- **The homology of the twisted cellular chain complex** in degree `n` is `Hₙ(Xⁿ⁺¹, X⁻¹; L)`. -/
def twistedCellularHomologyIso (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    (twistedCellularChainComplex C L).homology n ≅
      (skeletonBasePair C (n + 1)).twistedHomology (skeletonLocalSystem C L (n + 2)) n :=
  (twistedCellularChainComplex C L).homologyIsoSc' (n + 1) n (n - 1) (by simp)
    (by cases n <;> simp) ≪≫ (twistedCellularLeftHomologyData C L n).homologyIso

/-- The morphism of twisted chain complexes from the `j`-th skeletal stage to `C`. -/
def skeletonTwistedChainComplexMap
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (j : ℕ) :
    (skeletonLocalSystem C L j).twistedChainComplex ⟶ L.twistedChainComplex :=
  LocalCoefficientSystem.twistedChainComplexMap (skeletonInclusion C j) L

/-- The morphism of twisted chain complexes between stages `l ≤ m` of the skeletal filtration. -/
def skeletonStageTwistedChainComplexMap
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) {l m : ℕ} (h : l ≤ m) :
    (skeletonLocalSystem C L l).twistedChainComplex ⟶
      (skeletonLocalSystem C L m).twistedChainComplex :=
  LocalCoefficientSystem.twistedChainComplexCoefficientMap (skeletonPullbackIso C L h).inv ≫
    LocalCoefficientSystem.twistedChainComplexMap (skeletonStageInclusion C h)
      (skeletonLocalSystem C L m)

private lemma skeletonStageTwistedChainComplexMap_comp_app
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) {l m : ℕ} (h : l ≤ m) :
    skeletonStageTwistedChainComplexMap C L h ≫ skeletonTwistedChainComplexMap C L m =
      skeletonTwistedChainComplexMap C L l := by
  have hcomm : skeletonStageInclusion C h ≫ skeletonInclusion C m = skeletonInclusion C l := by
    ext x; rfl
  let hEq : (LocalCoefficientSystem.pullback (skeletonInclusion C l).hom).obj L =
      (LocalCoefficientSystem.pullback
        (skeletonStageInclusion C h ≫ skeletonInclusion C m).hom).obj L :=
    congrArg (fun k : skeletonObj C l ⟶ TopCat.of C ↦
      (LocalCoefficientSystem.pullback k.hom).obj L) hcomm.symm
  have hid : (skeletonPullbackIso C L h).inv =
      (eqToIso hEq).hom ≫ (LocalCoefficientSystem.pullbackCompIso (skeletonStageInclusion C h).hom
        (skeletonInclusion C m).hom).hom.app L := by
    refine NatTrans.ext (funext fun x ↦ (skeletonPullbackIso_inv_app C L h x).trans ?_)
    symm; erw [NatTrans.comp_app, eqToIso.hom, eqToHom_app]; simp; rfl
  change (LocalCoefficientSystem.twistedChainComplexCoefficientMap
        (skeletonPullbackIso C L h).inv ≫
      LocalCoefficientSystem.twistedChainComplexMap (skeletonStageInclusion C h)
        ((LocalCoefficientSystem.pullback (skeletonInclusion C m).hom).obj L)) ≫
      LocalCoefficientSystem.twistedChainComplexMap (skeletonInclusion C m) L =
    LocalCoefficientSystem.twistedChainComplexMap (skeletonInclusion C l) L
  rw [LocalCoefficientSystem.twistedChainComplexMap_congr (skeletonInclusion C l) L hcomm.symm,
    LocalCoefficientSystem.twistedChainComplexMap_comp, hid,
    LocalCoefficientSystem.twistedChainComplexCoefficientMap_comp, Category.assoc, Category.assoc]

private lemma skeletonStageTwistedChainComplexMap_refl
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (l : ℕ) :
    skeletonStageTwistedChainComplexMap C L (le_refl l) = 𝟙 _ := by
  have hid : skeletonStageInclusion C (le_refl l) = 𝟙 (skeletonObj C l) := by ext x; rfl
  change LocalCoefficientSystem.twistedChainComplexCoefficientMap
      (skeletonPullbackIso C L (le_refl l)).inv ≫
      LocalCoefficientSystem.twistedChainComplexMap (skeletonStageInclusion C (le_refl l))
        (skeletonLocalSystem C L l) = 𝟙 _
  rw [LocalCoefficientSystem.twistedChainComplexMap_congr _ _ hid,
    LocalCoefficientSystem.twistedChainComplexMap_id,
    ← Category.assoc, ← LocalCoefficientSystem.twistedChainComplexCoefficientMap_comp,
    ← LocalCoefficientSystem.twistedChainComplexCoefficientMap_comp,
    ← LocalCoefficientSystem.twistedChainComplexCoefficientMap_id (skeletonLocalSystem C L l)]
  congr 1; refine NatTrans.ext (funext fun x ↦ ?_)
  erw [NatTrans.comp_app, NatTrans.comp_app, skeletonPullbackIso_inv_app, eqToIso.hom, eqToHom_app]
  simp; rfl

private lemma skeletonStageTwistedChainComplexMap_trans
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) {l m r : ℕ}
    (h₁ : l ≤ m) (h₂ : m ≤ r) :
    skeletonStageTwistedChainComplexMap C L h₁ ≫ skeletonStageTwistedChainComplexMap C L h₂ =
      skeletonStageTwistedChainComplexMap C L (h₁.trans h₂) := by
  have h1 : Mono (skeletonInclusion C r) :=
    (TopCat.mono_iff_injective _).2
      (IsEmbedding.inclusion (skeletonLT C (r : ℕ∞)).subset_complex).injective
  have h2 : Mono (skeletonTwistedChainComplexMap C L r) :=
    @LocalCoefficientSystem.mono_twistedChainComplexMap R _ (skeletonObj C r) (TopCat.of C)
      (skeletonInclusion C r) L h1
  rw [← @cancel_mono _ _ _ _ _ (skeletonTwistedChainComplexMap C L r) h2, Category.assoc,
    skeletonStageTwistedChainComplexMap_comp_app, skeletonStageTwistedChainComplexMap_comp_app,
    skeletonStageTwistedChainComplexMap_comp_app]

private lemma exists_skeletonTwistedChainComplexMap_eq
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (m q : ℕ)
    (x : L.twistedChainComplex.X q) :
    ∃ j : ℕ, ∃ _ : m ≤ j, ∃ y : (skeletonLocalSystem C L j).twistedChainComplex.X q,
      (skeletonTwistedChainComplexMap C L j).f q y = x := by
  let S := (LocalCoefficientSystem.finite_support_twistedChainComplexCoeff L x).toFinset
  let K : Set X := Set.iUnion fun (s : S) ↦
    Subtype.val '' Set.range ((TopCat.of C).toSSetObjEquiv (Opposite.op ⦋q⦌) s.1)
  have _ : Finite S := Finset.finite_toSet S
  have hK : IsCompact K := isCompact_iUnion fun (s : S) ↦
    (isCompact_range ((TopCat.of C).toSSetObjEquiv (Opposite.op ⦋q⦌) s.1).continuous).image
      continuous_subtype_val
  have hKC : K ⊆ C := Set.iUnion_subset fun _ ↦ by rintro _ ⟨p, -, rfl⟩; exact p.2
  obtain ⟨j₀, hj₀⟩ := exists_subset_skeletonLT_of_isCompact (C := C) hK hKC
  let j := max m j₀
  have hemb : IsEmbedding (skeletonInclusion C j) :=
    IsEmbedding.inclusion (skeletonLT C (j : ℕ∞)).subset_complex
  have hxmem : x ∈ LocalCoefficientSystem.smallTwistedChains L
      (fun _ : Unit ↦ Set.range (skeletonInclusion C j)) q := by
    rw [LocalCoefficientSystem.mem_smallTwistedChains_iff]
    intro s hs; by_contra hne
    have hsS : s ∈ S :=
      (LocalCoefficientSystem.finite_support_twistedChainComplexCoeff L x).mem_toFinset.2 hne
    refine hs ((TopCat.mem_smallSingularSubcomplex_iff (TopCat.of C) _ s).2 ⟨(), ?_⟩)
    rintro _ ⟨z, rfl⟩
    let pt := (TopCat.of C).toSSetObjEquiv (Opposite.op ⦋q⦌) s z
    have hzK : (pt : X) ∈ K := Set.mem_iUnion.2 ⟨⟨s, hsS⟩, pt, ⟨z, rfl⟩, rfl⟩
    exact ⟨⟨pt.1, skeletonLT_mono (C := C) (Nat.cast_le.mpr (le_max_right m j₀)) (hj₀ hzK)⟩, rfl⟩
  rw [← LocalCoefficientSystem.range_twistedChainComplexMap_f
      (skeletonInclusion C j) L hemb.isInducing q] at hxmem
  obtain ⟨y, hy⟩ := hxmem; exact ⟨j, le_max_left m j₀, y, hy⟩

/-- Stepwise skeletal stabilization: if `(skeletonPair C j)` has vanishing twisted homology in
degrees `k` and `k + 1`, then `skeletonObj C j ⟶ skeletonObj C (j + 1)` induces an isomorphism on
`Hₖ(-; L)`. -/
theorem isIso_skeletonStageTwistedHomologyMap_succ_of_isZero
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) {j k : ℕ}
    (hk : IsZero ((skeletonPair C j).twistedHomology (skeletonLocalSystem C L (j + 1)) k))
    (hk' : IsZero ((skeletonPair C j).twistedHomology (skeletonLocalSystem C L (j + 1)) (k + 1))) :
    IsIso (HomologicalComplex.homologyMap
      (skeletonStageTwistedChainComplexMap C L j.le_succ) k) := by
  let P := skeletonPair C j
  let L₁ : LocalCoefficientSystem.{u, w, w} R P.fst := skeletonLocalSystem C L (j + 1)
  let L₀ : LocalCoefficientSystem.{u, w, w} R P.snd := skeletonLocalSystem C L j
  let e : L₀ ≅ P.subspaceSystem L₁ := (skeletonPullbackIso C L j.le_succ).symm
  have hmap : HomologicalComplex.homologyMap
      (skeletonStageTwistedChainComplexMap C L j.le_succ) k =
      LocalCoefficientSystem.twistedHomologyCoefficientMap e.hom k ≫
      LocalCoefficientSystem.twistedHomologyMap P.map L₁ k := by
    unfold skeletonStageTwistedChainComplexMap; erw [HomologicalComplex.homologyMap_comp]; rfl
  rw [hmap]
  have hmono : Mono (LocalCoefficientSystem.twistedHomologyMap P.map L₁ k) :=
    (P.twistedHomology_exact_subspace L₁ (k + 1) k).mono_g (hk'.eq_of_src _ _)
  have hepi : Epi (LocalCoefficientSystem.twistedHomologyMap P.map L₁ k) :=
    (P.twistedHomology_exact_space L₁ k).epi_f (hk.eq_of_tgt _ _)
  have h1 : IsIso (LocalCoefficientSystem.twistedHomologyCoefficientMap e.hom k) :=
    @instIsIsoTwistedHomologyCoefficientMap R _ P.snd L₀ _ e.hom (Iso.isIso_hom e) k
  have h2 := @isIso_of_mono_of_epi _ _ _ _ _ (LocalCoefficientSystem.twistedHomologyMap P.map L₁ k)
    hmono hepi
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

/-- **General skeletal stabilization for twisted singular homology**: if from stage `m` onwards all
stepwise skeletal inclusions induce isomorphisms in degree `k`, then `skeletonInclusion C m`
induces an isomorphism on `Hₖ(-; L)`. -/
theorem isIso_twistedHomologyMap_skeletonInclusion_of_forall_succ
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) {m k : ℕ}
    (hstep : ∀ j, m ≤ j →
      IsIso (HomologicalComplex.homologyMap
        (skeletonStageTwistedChainComplexMap C L j.le_succ) k)) :
    IsIso (LocalCoefficientSystem.twistedHomologyMap (skeletonInclusion C m) L k) := by
  have hstage (j : ℕ) (hj : m ≤ j) :
      IsIso (HomologicalComplex.homologyMap (skeletonStageTwistedChainComplexMap C L hj) k) := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [skeletonStageTwistedChainComplexMap_refl, HomologicalComplex.homologyMap_id]
      infer_instance
    | succ j hj ih =>
      rw [← skeletonStageTwistedChainComplexMap_trans C L hj j.le_succ,
        HomologicalComplex.homologyMap_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ ih (hstep j hj)
  have hinj (j q : ℕ) : Function.Injective ((skeletonTwistedChainComplexMap C L j).f q) := by
    have h1 : Mono (skeletonInclusion C j) :=
      (TopCat.mono_iff_injective _).2
        (IsEmbedding.inclusion (skeletonLT C (j : ℕ∞)).subset_complex).injective
    have h2 := @LocalCoefficientSystem.isSplitMono_twistedChainComplexMap_f _ _ _ _
      (skeletonInclusion C j) L h1 q
    exact (ModuleCat.mono_iff_injective _).1 (@IsSplitMono.mono _ _ _ _ _ h2)
  change IsIso (HomologicalComplex.homologyMap (skeletonTwistedChainComplexMap C L m) k)
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro y₁ y₂ hy
    have hsub : (HomologicalComplex.homologyMap (skeletonTwistedChainComplexMap C L m) k)
        (y₁ - y₂) = 0 := by rw [map_sub]; exact sub_eq_zero.2 hy
    obtain ⟨j, hj, hj0⟩ := L.twistedChainComplex.exists_homologyMap_eq_zero_of_injective k
      (fun j ↦ skeletonTwistedChainComplexMap C L j) (fun j ↦ hinj j k) (by simp)
      (fun j hj ↦ skeletonStageTwistedChainComplexMap C L hj)
      (fun j hj ↦ skeletonStageTwistedChainComplexMap_comp_app C L hj)
      (fun x ↦ exists_skeletonTwistedChainComplexMap_eq C L m (k + 1) x) (y₁ - y₂) hsub
    have hbij := (ConcreteCategory.isIso_iff_bijective
      (HomologicalComplex.homologyMap (skeletonStageTwistedChainComplexMap C L hj) k)).1
      (hstage j hj)
    exact sub_eq_zero.1 (hbij.1 (hj0.trans (map_zero _).symm))
  · intro z
    obtain ⟨j₀, y₀, rfl⟩ := L.twistedChainComplex.exists_homologyMap_eq_of_injective k
      (fun j ↦ skeletonTwistedChainComplexMap C L j) (fun j ↦ hinj j _)
      (fun x ↦ by obtain ⟨j, _, y, hy⟩ := exists_skeletonTwistedChainComplexMap_eq C L 0 k x
                  exact ⟨j, y, hy⟩) z
    let j := max m j₀; have hmj : m ≤ j := le_max_left m j₀; have hj₀j : j₀ ≤ j := le_max_right m j₀
    let eStage := @asIso _ _ _ _
      (HomologicalComplex.homologyMap (skeletonStageTwistedChainComplexMap C L hmj) k)
      (hstage j hmj)
    refine ⟨eStage.inv (HomologicalComplex.homologyMap
      (skeletonStageTwistedChainComplexMap C L hj₀j) k y₀), ?_⟩
    change (eStage.inv ≫ HomologicalComplex.homologyMap (skeletonTwistedChainComplexMap C L m) k)
      (HomologicalComplex.homologyMap (skeletonStageTwistedChainComplexMap C L hj₀j) k y₀) = _
    rw [← skeletonStageTwistedChainComplexMap_comp_app C L hmj,
      HomologicalComplex.homologyMap_comp]
    erw [Iso.inv_hom_id_assoc eStage]
    change (HomologicalComplex.homologyMap (skeletonStageTwistedChainComplexMap C L hj₀j) k ≫
      HomologicalComplex.homologyMap (skeletonTwistedChainComplexMap C L j) k) y₀ = _
    rw [← HomologicalComplex.homologyMap_comp,
      skeletonStageTwistedChainComplexMap_comp_app C L hj₀j]

/-- Inclusion of `skeletonObj C (m + 1)` into `C` induces an isomorphism on `Hₖ` for `k < m`. -/
theorem isIso_twistedHomologyMap_skeletonBasePairToComplex_fst
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) {m k : ℕ} (hk : k < m) :
    IsIso (LocalCoefficientSystem.twistedHomologyMap
      (TopPair.Hom.fst (skeletonBasePairToComplex C m))
      (L : LocalCoefficientSystem.{u, w, w} R (complexBasePair C).fst) k) := by
  let f₁ : skeletonObj C (m + 1) ⟶ TopCat.of C := TopPair.Hom.fst (skeletonBasePairToComplex C m)
  let f₂ : skeletonObj C (m + 1) ⟶ TopCat.of C := skeletonInclusion C (m + 1)
  have hfst : f₁ = f₂ := skeletonBasePairToComplex_fst C m
  have hf₂ : IsIso (LocalCoefficientSystem.twistedHomologyMap f₂ L k) :=
    isIso_twistedHomologyMap_skeletonInclusion_of_forall_succ C L fun j hj ↦
      isIso_skeletonStageTwistedHomologyMap_succ_of_isZero C L
        (isZero_twistedHomology_skeletonPair_of_ne C _ (by omega))
        (isZero_twistedHomology_skeletonPair_of_ne C _ (by omega))
  change IsIso (LocalCoefficientSystem.twistedHomologyMap f₁ L k)
  rw [LocalCoefficientSystem.twistedHomologyMap,
    LocalCoefficientSystem.twistedChainComplexMap_congr f₁ L hfst,
    HomologicalComplex.homologyMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hf₂

/-- **Inclusion of `(Xᵐ, X⁻¹) ⟶ (X, X⁻¹)` induces an isomorphism on relative twisted homology in
degrees `k < m`**, with no dimension bound on `C`. -/
theorem isIso_twistedHomologyMap_skeletonBasePairToComplex
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) {m k : ℕ} (hk : k < m) :
    IsIso (TopPair.twistedHomologyMap (skeletonBasePairToComplex C m)
      (L : LocalCoefficientSystem.{u, w, w} R (complexBasePair C).fst) k) := by
  let LC : LocalCoefficientSystem.{u, w, w} R (complexBasePair C).fst := L
  let φ := TopPair.twistedChainComplexShortComplexMap (skeletonBasePairToComplex C m) LC
  have hτ₁ (i : ℕ) : IsIso (HomologicalComplex.homologyMap φ.τ₁ i) := by
    let f₀ : (skeletonBasePair C m).snd ⟶ (complexBasePair C).snd :=
      TopCat.ofHom (ContinuousMap.HomotopyEquiv.refl (skeletonObj C 0)).toFun
    let f₁ : (skeletonBasePair C m).snd ⟶ (complexBasePair C).snd :=
      TopPair.Hom.snd (skeletonBasePairToComplex C m)
    have hsnd : f₀ = f₁ := (skeletonBasePairToComplex_snd C m).symm
    have hg : IsIso (LocalCoefficientSystem.twistedHomologyMap f₁
        ((complexBasePair C).subspaceSystem LC) i) := by
      have h : IsIso (HomologicalComplex.homologyMap
          (LocalCoefficientSystem.twistedChainComplexMap f₀ ((complexBasePair C).subspaceSystem LC))
          i) :=
        (ContinuousMap.HomotopyEquiv.refl (skeletonObj C 0)).isIso_twistedHomologyMap
          ((complexBasePair C).subspaceSystem LC) i
      rw [LocalCoefficientSystem.twistedChainComplexMap_congr f₀ _ hsnd,
        HomologicalComplex.homologyMap_comp] at h
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h
    rw [TopPair.twistedChainComplexShortComplexMap_τ₁,
      TopPair.homologyMap_twistedSubspaceChainComplexMap]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hg
  have h₂ (i : ℕ) (hi : i ≤ k) : IsIso (HomologicalComplex.homologyMap φ.τ₂ i) := by
    rw [TopPair.twistedChainComplexShortComplexMap_τ₂]
    exact isIso_twistedHomologyMap_skeletonBasePairToComplex_fst C L (by omega)
  have h₃ := HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃ φ
    ((skeletonBasePair C m).shortExact_twistedChainComplexShortComplex _)
    ((complexBasePair C).shortExact_twistedChainComplexShortComplex LC) k
    (@IsIso.epi_of_iso _ _ _ _ _ (hτ₁ k)) (h₂ k le_rfl) (fun i _ ↦ hτ₁ i)
    (fun i hi ↦ @IsIso.mono_of_iso _ _ _ _ _ (h₂ i (by simp at hi; omega)))
  rwa [TopPair.twistedChainComplexShortComplexMap_τ₃] at h₃

/-- **Twisted cellular–singular homology isomorphism (relative)**: the homology of
`twistedCellularChainComplex C L` in degree `n` is canonically isomorphic to `Hₙ(C, D; L)`. -/
def twistedCellularSingularHomologyIso
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    (twistedCellularChainComplex C L).homology n ≅ (complexBasePair C).twistedHomology L n := by
  let P := skeletonBasePair C (n + 1)
  let LC : LocalCoefficientSystem.{u, w, w} R (complexBasePair C).fst := L
  have heq : (skeletonLocalSystem C L (n + 2) : LocalCoefficientSystem.{u, w, w} R P.fst) =
      (LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (skeletonBasePairToComplex C (n + 1))).hom).obj LC :=
    congrArg (fun g : skeletonObj C (n + 2) ⟶ TopCat.of C ↦
      (LocalCoefficientSystem.pullback g.hom).obj L) (skeletonBasePairToComplex_fst C (n + 1)).symm
  exact twistedCellularHomologyIso C L n ≪≫ twistedHomologyCoeffIso P (eqToIso heq) n ≪≫
    @asIso _ _ _ _ (TopPair.twistedHomologyMap (skeletonBasePairToComplex C (n + 1)) LC n)
      (isIso_twistedHomologyMap_skeletonBasePairToComplex C L (Nat.lt_succ_self n))

/-- If a relative CW complex `C` has no cells in degree `n`, then `Hₙ(C, D; L)` is zero. -/
theorem isZero_twistedHomology_complexBasePair_of_isEmpty_cell
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) [IsEmpty (cell C n)] :
    IsZero ((complexBasePair C).twistedHomology L n) := by
  have hX : IsZero ((twistedCellularChainComplex C L).X n) := by
    rw [twistedCellularChainComplex_X]; exact isZero_twistedCellularChainGroup C L n
  exact (HomologicalComplex.ExactAt.of_isZero hX).isZero_homology.of_iso
    (twistedCellularSingularHomologyIso C L n).symm

end TwistedCellularHomology

section TwistedCellularHomologyCW
variable {R : Type u} [Ring R] {X : Type w} [TopologicalSpace X] [T2Space X]

/-- **Twisted cellular–singular homology isomorphism (absolute)**:
`(twistedCellularChainComplex C L).homology n ≅ L.twistedHomology n`. -/
def twistedCellularSingularHomologyIsoOfCWComplex (C : Set X) [CWComplex C]
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) :
    (twistedCellularChainComplex C L).homology n ≅ L.twistedHomology n :=
  twistedCellularSingularHomologyIso C L n ≪≫ ((complexBasePair C).twistedHomologyEmptyIso L n).symm

/-- **Twisted cellular–singular homology isomorphism on `Set.univ`** for a CW structure on `X`. -/
def twistedCellularSingularHomologyIsoUniv [CWComplex (Set.univ : Set X)]
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of X)) (n : ℕ) :
    (twistedCellularChainComplex (Set.univ : Set X)
      ((LocalCoefficientSystem.pullback
        (TopCat.isoOfHomeo (X := TopCat.of (Set.univ : Set X))
          (Y := TopCat.of X) (Homeomorph.Set.univ X)).hom.hom).obj L)).homology n ≅
      L.twistedHomology n := by
  let h : (Set.univ : Set X) ≃ₜ X := Homeomorph.Set.univ X
  let e : TopCat.of (Set.univ : Set X) ≅ TopCat.of X := TopCat.isoOfHomeo h
  exact twistedCellularSingularHomologyIsoOfCWComplex (Set.univ : Set X) _ n ≪≫
    @asIso _ _ _ _ (LocalCoefficientSystem.twistedHomologyMap e.hom L n)
      (h.toHomotopyEquiv.isIso_twistedHomologyMap L n)

/-- If a CW complex `C` has no cells in degree `n`, then `L.twistedHomology n` is zero. -/
theorem isZero_twistedHomology_of_isEmpty_cell (C : Set X) [CWComplex C]
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C)) (n : ℕ) [IsEmpty (cell C n)] :
    IsZero (L.twistedHomology n) :=
  (isZero_twistedHomology_complexBasePair_of_isEmpty_cell C L n).of_iso
    ((complexBasePair C).twistedHomologyEmptyIso L n)

end TwistedCellularHomologyCW

section TwistedEulerPoincare
variable {k : Type w} [DivisionRing k]
  {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- On a path-connected space `Y`, all fibres of a local coefficient system `L` are isomorphic. -/
def localSystemFiberIsoOfPathConnected {Y : TopCat.{w}} [PathConnectedSpace Y]
    (L : LocalCoefficientSystem.{w, w, w} k Y) (y₀ y : Y) :
    L.obj (FundamentalGroupoid.mk y₀) ≅ L.obj (FundamentalGroupoid.mk y) :=
  let p : FundamentalGroupoid.mk y₀ ⟶ FundamentalGroupoid.mk y := ⟦PathConnectedSpace.somePath y₀ y⟧
  L.mapIso ⟨p, Groupoid.inv p, Groupoid.comp_inv p, Groupoid.inv_comp p⟩

/-- On a path-connected space `Y`, every fibre of `L` has the same dimension as `L.obj ⟨y₀⟩`. -/
theorem finrank_obj_eq_of_pathConnected {Y : TopCat.{w}} [PathConnectedSpace Y]
    (L : LocalCoefficientSystem.{w, w, w} k Y) (y₀ y : Y) :
    finrank k (L.obj (FundamentalGroupoid.mk y)) = finrank k (L.obj (FundamentalGroupoid.mk y₀)) :=
  (localSystemFiberIsoOfPathConnected L y₀ y).symm.toLinearEquiv.finrank_eq

private def twistedCellularChainGroupLinearEquiv
    (L : LocalCoefficientSystem.{w, w, w} k (TopCat.of C)) (n : ℕ) :
    (twistedCellularChainGroup C L n : ModuleCat k) ≃ₗ[k]
      ⨁ j : cell C n, L.obj (FundamentalGroupoid.mk (cellCenter C j)) := by
  classical
  exact (twistedCellularChainGroupIso C L n ≪≫ ModuleCat.coprodIsoDirectSum _).toLinearEquiv

/-- On a path-connected relative CW complex with finite-dimensional basepoint fibre, each twisted
cellular chain group with finitely many `n`-cells is finite-dimensional. -/
theorem finite_twistedCellularChainGroup [PathConnectedSpace C]
    (L : LocalCoefficientSystem.{w, w, w} k (TopCat.of C)) (x₀ : C)
    [Module.Finite k (L.obj (FundamentalGroupoid.mk x₀))] (n : ℕ) [Finite (cell C n)] :
    Module.Finite k (twistedCellularChainGroup C L n : ModuleCat k) := by
  let _ (j : cell C n) : Module.Finite k (L.obj (FundamentalGroupoid.mk (cellCenter C j))) :=
    Module.Finite.equiv (localSystemFiberIsoOfPathConnected L x₀ (cellCenter C j)).toLinearEquiv
  exact Module.Finite.equiv (twistedCellularChainGroupLinearEquiv C L n).symm

/-- On a path-connected relative CW complex, `dim Cₙ(C; L) = Nat.card (cell C n) * dim L(x₀)`. -/
theorem finrank_twistedCellularChainGroup [PathConnectedSpace C]
    (L : LocalCoefficientSystem.{w, w, w} k (TopCat.of C)) (x₀ : C)
    [Module.Finite k (L.obj (FundamentalGroupoid.mk x₀))] (n : ℕ) [Finite (cell C n)] :
    finrank k (twistedCellularChainGroup C L n : ModuleCat k) =
      Nat.card (cell C n) * finrank k (L.obj (FundamentalGroupoid.mk x₀)) := by
  let _ := Fintype.ofFinite (cell C n)
  let _ (j : cell C n) : Module.Finite k (L.obj (FundamentalGroupoid.mk (cellCenter C j))) :=
    Module.Finite.equiv (localSystemFiberIsoOfPathConnected L x₀ (cellCenter C j)).toLinearEquiv
  rw [(twistedCellularChainGroupLinearEquiv C L n).finrank_eq, finrank_directSum]
  simp_rw [finrank_obj_eq_of_pathConnected L x₀]
  rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]

/-- The Euler characteristic of `twistedCellularChainComplex C L` equals `dim L(x₀) * χ(C)`. -/
theorem eulerChar_twistedCellularChainComplex [RelCWComplex.Finite C] [PathConnectedSpace C]
    (L : LocalCoefficientSystem.{w, w, w} k (TopCat.of C)) (x₀ : C)
    [Module.Finite k (L.obj (FundamentalGroupoid.mk x₀))] :
    (twistedCellularChainComplex C L).eulerChar =
      finrank k (L.obj (FundamentalGroupoid.mk x₀)) * cwEulerChar C := by
  obtain ⟨n, hn⟩ :=
    Filter.eventually_atTop.1 (FiniteDimensional.eventually_isEmpty_cell (C := C) (D := D))
  have hcell : ∀ i ∉ Finset.range n, IsEmpty (cell C i) := fun i hi ↦ hn i (by simpa using hi)
  rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ (Finset.range n)
      ((GradedObject.finrankSupport_subset_iff _ _).2 fun i hi ↦
        let _ := hcell i hi
        ModuleCat.finrank_eq_zero_of_isZero
          (by rw [twistedCellularChainComplex_X]; exact isZero_twistedCellularChainGroup C L i)),
    cwEulerChar_eq_sum_range C hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let _ := FiniteType.finite_cell (C := C) (D := D) i
  rw [twistedCellularChainComplex_X, finrank_twistedCellularChainGroup C L x₀]
  simp only [ComplexShape.eulerCharSignsDownNat_χ, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]; push_cast; ring

/-- The homology Euler characteristic of `twistedCellularChainComplex C L` equals
`dim L(x₀) * cwEulerChar C`. -/
theorem homologyEulerChar_twistedCellularChainComplex [RelCWComplex.Finite C] [PathConnectedSpace C]
    (L : LocalCoefficientSystem.{w, w, w} k (TopCat.of C)) (x₀ : C)
    [Module.Finite k (L.obj (FundamentalGroupoid.mk x₀))] :
    (twistedCellularChainComplex C L).homologyEulerChar =
      finrank k (L.obj (FundamentalGroupoid.mk x₀)) * cwEulerChar C := by
  let _ (i : ℕ) : Module.Finite k ((twistedCellularChainComplex C L).X i) := by
    let _ := FiniteType.finite_cell (C := C) (D := D) i
    rw [twistedCellularChainComplex_X]; exact finite_twistedCellularChainGroup C L x₀ i
  have hev : ∀ᶠ i in Filter.atTop, IsZero ((twistedCellularChainComplex C L).X i) :=
    (FiniteDimensional.eventually_isEmpty_cell (C := C) (D := D)).mono fun i hi ↦ by
      let _ := hi; rw [twistedCellularChainComplex_X]; exact isZero_twistedCellularChainGroup C L i
  rw [← ChainComplex.eulerChar_eq_homologyEulerChar _ hev,
    eulerChar_twistedCellularChainComplex C L x₀]

/-- **Twisted Euler–Poincaré formula (relative)**:
`∑ᶠ i, (-1)ⁱ · dim Hᵢ(C, D; L) = dim L(x₀) · cwEulerChar C`. -/
theorem finsum_finrank_twistedHomology_complexBasePair [RelCWComplex.Finite C]
    [PathConnectedSpace C] (L : LocalCoefficientSystem.{w, w, w} k (TopCat.of C)) (x₀ : C)
    [Module.Finite k (L.obj (FundamentalGroupoid.mk x₀))] :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i *
        finrank k ((complexBasePair C).twistedHomology L i : ModuleCat k) =
      finrank k (L.obj (FundamentalGroupoid.mk x₀)) * cwEulerChar C := by
  simp_rw [← (twistedCellularSingularHomologyIso C L _).toLinearEquiv.finrank_eq]
  simpa only [HomologicalComplex.homologyEulerChar, GradedObject.eulerChar,
    ComplexShape.eulerCharSignsDownNat_χ, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one] using homologyEulerChar_twistedCellularChainComplex C L x₀

end TwistedEulerPoincare

section TwistedEulerPoincareCW
variable {k : Type w} [DivisionRing k] {X : Type w} [TopologicalSpace X] [T2Space X]
  (C : Set X) [CWComplex C]

/-- **Twisted Euler–Poincaré theorem for finite CW complexes**:
`∑ᶠ i, (-1)ⁱ · dimₖ Hᵢ(C; L) = dimₖ L(x₀) · χ(C)`. -/
theorem finsum_finrank_twistedHomology_of_finite_cwComplex [RelCWComplex.Finite C]
    [PathConnectedSpace C] (L : LocalCoefficientSystem.{w, w, w} k (TopCat.of C)) (x₀ : C)
    [Module.Finite k (L.obj (FundamentalGroupoid.mk x₀))] :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank k (L.twistedHomology i : ModuleCat k) =
      finrank k (L.obj (FundamentalGroupoid.mk x₀)) * cwEulerChar C := by
  have hfr (i : ℕ) : finrank k (L.twistedHomology i : ModuleCat k) =
      finrank k ((complexBasePair C).twistedHomology L i : ModuleCat k) :=
    ((complexBasePair C).twistedHomologyEmptyIso L i).toLinearEquiv.finrank_eq
  simp_rw [hfr]; exact finsum_finrank_twistedHomology_complexBasePair C L x₀

/-- Twisted homology of a 2-dimensional CW complex vanishes in degrees `n ≥ 3`. -/
theorem isZero_twistedHomology_of_ge_three {R : Type u} [Ring R]
    (L : LocalCoefficientSystem.{u, w, w} R (TopCat.of C))
    (hdim : ∀ n, 3 ≤ n → IsEmpty (cell C n)) {n : ℕ} (hn : 3 ≤ n) :
    IsZero (L.twistedHomology n) := by
  let _ := hdim n hn; exact isZero_twistedHomology_of_isEmpty_cell C L n

/-- **Twisted Euler–Poincaré formula for finite 2-complexes**:
`dim H₀(C; L) - dim H₁(C; L) + dim H₂(C; L) = dim L(x₀) · χ(C)`. -/
theorem finrank_twistedHomology_twoComplex [RelCWComplex.Finite C] [PathConnectedSpace C]
    (L : LocalCoefficientSystem.{w, w, w} k (TopCat.of C)) (x₀ : C)
    [Module.Finite k (L.obj (FundamentalGroupoid.mk x₀))]
    (hdim : ∀ n, 3 ≤ n → IsEmpty (cell C n)) :
    (finrank k (L.twistedHomology 0 : ModuleCat k) : ℤ) -
        finrank k (L.twistedHomology 1 : ModuleCat k) +
        finrank k (L.twistedHomology 2 : ModuleCat k) =
      finrank k (L.obj (FundamentalGroupoid.mk x₀)) * cwEulerChar C := by
  have hsum := finsum_finrank_twistedHomology_of_finite_cwComplex C L x₀
  rw [ModuleCat.finsum_neg_one_pow_finrank_eq_sum_range
      (fun n hn ↦ isZero_twistedHomology_of_ge_three C L hdim hn)] at hsum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hsum; linarith

/-- For a finite connected 2-complex with rank-1 `L` and `H₀ = H₁ = 0`, `χ(C) = dim H₂(C; L)`. -/
theorem cwEulerChar_eq_finrank_twistedHomology_two [RelCWComplex.Finite C] [PathConnectedSpace C]
    (L : LocalCoefficientSystem.{w, w, w} k (TopCat.of C)) (x₀ : C)
    [Module.Finite k (L.obj (FundamentalGroupoid.mk x₀))]
    (hdim : ∀ n, 3 ≤ n → IsEmpty (cell C n))
    (hrank : finrank k (L.obj (FundamentalGroupoid.mk x₀)) = 1)
    (h0 : IsZero (L.twistedHomology 0)) (h1 : IsZero (L.twistedHomology 1)) :
    cwEulerChar C = (finrank k (L.twistedHomology 2 : ModuleCat k) : ℤ) := by
  have h := finrank_twistedHomology_twoComplex C L x₀ hdim
  rw [ModuleCat.finrank_eq_zero_of_isZero h0, ModuleCat.finrank_eq_zero_of_isZero h1, hrank] at h
  simp only [Nat.cast_zero, Nat.cast_one, one_mul, sub_zero, zero_add] at h; exact h.symm

/-- For a finite connected 2-complex with rank-1 `L` and `H₀ = H₁ = 0`, `0 ≤ cwEulerChar C`. -/
theorem cwEulerChar_nonneg_of_twoComplex [RelCWComplex.Finite C] [PathConnectedSpace C]
    (L : LocalCoefficientSystem.{w, w, w} k (TopCat.of C)) (x₀ : C)
    [Module.Finite k (L.obj (FundamentalGroupoid.mk x₀))]
    (hdim : ∀ n, 3 ≤ n → IsEmpty (cell C n))
    (hrank : finrank k (L.obj (FundamentalGroupoid.mk x₀)) = 1)
    (h0 : IsZero (L.twistedHomology 0)) (h1 : IsZero (L.twistedHomology 1)) :
    0 ≤ cwEulerChar C := by
  rw [cwEulerChar_eq_finrank_twistedHomology_two C L x₀ hdim hrank h0 h1]; exact Nat.cast_nonneg _

/-- For a finite connected 2-complex with rank-1 `L` and `H₀ = H₁ = 0`,
`cwEulerChar C = 0 ↔ IsZero (L.twistedHomology 2)`. -/
theorem cwEulerChar_eq_zero_iff_isZero_twistedHomology_two [RelCWComplex.Finite C]
    [PathConnectedSpace C] (L : LocalCoefficientSystem.{w, w, w} k (TopCat.of C)) (x₀ : C)
    [Module.Finite k (L.obj (FundamentalGroupoid.mk x₀))]
    (hdim : ∀ n, 3 ≤ n → IsEmpty (cell C n))
    (hrank : finrank k (L.obj (FundamentalGroupoid.mk x₀)) = 1)
    (h0 : IsZero (L.twistedHomology 0)) (h1 : IsZero (L.twistedHomology 1)) :
    cwEulerChar C = 0 ↔ IsZero (L.twistedHomology 2) := by
  let _ : Module.Finite k (L.twistedHomology 2 : ModuleCat k) := by
    let _ := FiniteType.finite_cell (C := C) (D := ∅) 2
    let _ : Module.Finite k ((twistedCellularChainComplex C L).sc 2).X₂ := by
      rw [HomologicalComplex.shortComplexFunctor_obj_X₂, twistedCellularChainComplex_X]
      exact finite_twistedCellularChainGroup C L x₀ 2
    let _ : Module.Finite k ((twistedCellularChainComplex C L).homology 2) :=
      ((twistedCellularChainComplex C L).sc 2).finite_homology
    exact Module.Finite.equiv (twistedCellularSingularHomologyIsoOfCWComplex C L 2).toLinearEquiv
  rw [cwEulerChar_eq_finrank_twistedHomology_two C L x₀ hdim hrank h0 h1, Nat.cast_eq_zero]
  exact ⟨fun hfr ↦ let _ := finrank_zero_iff.mp hfr; ModuleCat.isZero_of_subsingleton _,
    ModuleCat.finrank_eq_zero_of_isZero⟩
end TwistedEulerPoincareCW

section GroupHomologyComparison
variable {k : Type u} [CommRing k] {G : Type u} [Group G]

private def isoOfMonodromyIso {X : TopCat.{u}} [PathConnectedSpace X] (x₀ : X)
    {L₁ L₂ : LocalCoefficientSystem.{u, u, u} k X}
    (h : (LocalCoefficientSystem.monodromyFunctor k X x₀).obj L₁ ≅
      (LocalCoefficientSystem.monodromyFunctor k X x₀).obj L₂) : L₁ ≅ L₂ :=
  (LocalCoefficientSystem.monodromyCompOfRepIso k X x₀).app L₁ ≪≫
    (LocalCoefficientSystem.ofRepFunctor k X x₀).mapIso h ≪≫
    ((LocalCoefficientSystem.monodromyCompOfRepIso k X x₀).app L₂).symm

private lemma ofRepresentation_pullback_map_apply {Y : Type u} [TopologicalSpace Y]
    [PathConnectedSpace Y] {y₀ : Y} {V : Type u} [AddCommGroup V] [Module k V]
    (ρ : Representation k (FundamentalGroup Y y₀) V) {X : Type u} [TopologicalSpace X] {x₀ : X}
    (f : C(X, Y)) (hf : f x₀ = y₀) (γ : FundamentalGroup X x₀) (v : V) :
    ((LocalCoefficientSystem.pullback (TopCat.ofHom f).hom).obj
      (LocalCoefficientSystem.ofRepresentation (X := TopCat.of Y) y₀ ρ)).map γ.asHom v =
    ρ (FundamentalGroup.mapOfEq f hf γ) v := by
  cases hf; rw [FundamentalGroup.mapOfEq_rfl]
  change LocalCoefficientSystem.monodromyRepresentation
      (LocalCoefficientSystem.ofRepresentation (X := TopCat.of Y) (f x₀) ρ) (f x₀)
      (FundamentalGroup.map f x₀ γ) v = _
  rw [LocalCoefficientSystem.monodromyRepresentation_ofRepresentation]; rfl

private lemma pullback_map_basepointIso_apply {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    (L : LocalCoefficientSystem.{u, u, u} k (TopCat.of Y)) {M : ModuleCat.{u} k}
    (e₀ : L.obj (FundamentalGroupoid.mk y₀) ≅ M) {X : Type u} [TopologicalSpace X] {x₀ : X}
    (f : C(X, Y)) (hf : f x₀ = y₀) (γ : FundamentalGroup X x₀) (v : M) :
    (eqToIso (congrArg (fun y ↦ L.obj (FundamentalGroupoid.mk y)) hf) ≪≫ e₀).hom.hom
      (((LocalCoefficientSystem.pullback (TopCat.ofHom f).hom).obj L).map γ.asHom
        ((eqToIso (congrArg (fun y ↦ L.obj (FundamentalGroupoid.mk y)) hf) ≪≫
          e₀).inv.hom v)) =
    (e₀.inv ≫ L.map (FundamentalGroup.mapOfEq f hf γ).asHom ≫ e₀.hom) v := by
  cases hf; rw [FundamentalGroup.mapOfEq_rfl]; rfl

private lemma isIso_twistedHomologyMap_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : LocalCoefficientSystem.{u, u, u} k Z) (i : ℕ)
    (hf : IsIso (LocalCoefficientSystem.twistedHomologyMap f
      ((LocalCoefficientSystem.pullback g.hom).obj L) i))
    (hg : IsIso (LocalCoefficientSystem.twistedHomologyMap g L i)) :
    IsIso (LocalCoefficientSystem.twistedHomologyMap (f ≫ g) L i) := by
  rw [LocalCoefficientSystem.twistedHomologyMap, LocalCoefficientSystem.twistedChainComplexMap_comp,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@IsIso.comp_isIso _ _ _ _ _ _ _ hf hg)

/-- **Twisted homology of any aspherical space is group homology**:
`Hₙ(K; L_A) ≅ groupHomology A n`. -/
def twistedHomologyIsoGroupHomologyOfIsAspherical {K : Type u} [TopologicalSpace K]
    [PathConnectedSpace K] {k₀ : K} (hK : IsAspherical K k₀)
    (e : FundamentalGroup K k₀ ≃* G) (A : Rep.{u} k G) (n : ℕ) :
    (LocalCoefficientSystem.ofRepresentation (X := TopCat.of K) k₀
      (A.ρ.comp e.toMonoidHom)).twistedHomology n ≅ groupHomology A n := by
  let hEx := exists_isEilenbergMacLaneSpaceOne_cellularClassifyingSpace G
  let R : Set (FreeGroup G) := hEx.choose; have hEM := hEx.choose_spec.2.2
  let X := cellularClassifyingSpace R; let x₀ := cellularClassifyingSpaceBasepoint R
  let eX : FundamentalGroup X x₀ ≃* G := Classical.choice hEM.nonempty_fundamentalGroupMulEquiv
  have hC := (isEilenbergMacLaneSpaceOne_cellularClassifyingSpace R).isAspherical
  have hmapsK := exists_mapOfEq_cellularClassifyingSpace R
    (fun m hm ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; exact hK.subsingleton_homotopyGroup r)
    (eX.trans e.symm).toMonoidHom
  let fK : C(X, K) := hmapsK.choose; have hfK_pt : fK x₀ = k₀ := hmapsK.choose_spec.choose
  have hfK_pi1 := hmapsK.choose_spec.choose_spec
  have hfK_whe := (hC.isWeakHomotopyEquivalence_iff hK hfK_pt).2
    (hfK_pi1 ▸ (eX.trans e.symm).bijective)
  let eR := (cellularClassifyingSpaceFundamentalGroupMulEquiv R).symm.trans eX
  let fBG : C(X, classifyingSpace G) := (cellularHomotopyEquivClassifyingSpace R eR).toFun
  have hfBG_pt := cellularHomotopyEquivClassifyingSpace_toFun_basepoint R eR
  have hfBG_whe := (cellularHomotopyEquivClassifyingSpace R eR).isWeakHomotopyEquivalence
  let LK : LocalCoefficientSystem.{u, u, u} k (TopCat.of K) :=
    LocalCoefficientSystem.ofRepresentation (X := TopCat.of K) k₀ (A.ρ.comp e.toMonoidHom)
  let LBG : LocalCoefficientSystem.{u, u, u} k (TopCat.of (classifyingSpace G)) :=
    classifyingSpaceLocalSystem k A
  let LX₁ := (LocalCoefficientSystem.pullback (TopCat.ofHom fK).hom).obj LK
  let LX₂ := (LocalCoefficientSystem.pullback (TopCat.ofHom fBG).hom).obj LBG
  let eBase : LX₂.obj (FundamentalGroupoid.mk x₀) ≅ ModuleCat.of k A :=
    eqToIso (congrArg (fun y : classifyingSpace G ↦
      LBG.obj (FundamentalGroupoid.mk y)) hfBG_pt) ≪≫ classifyingSpaceLocalSystemBasepointIso k A
  have hmon_iso : (LocalCoefficientSystem.monodromyFunctor k (TopCat.of X) x₀).obj LX₁ ≅
      (LocalCoefficientSystem.monodromyFunctor k (TopCat.of X) x₀).obj LX₂ := by
    refine Rep.mkIso (.mk eBase.symm.toLinearEquiv fun γ ↦ ?_); ext (v : A)
    change eBase.inv.hom (LX₁.map γ.asHom v) = LX₂.map γ.asHom (eBase.inv.hom v)
    apply ((ConcreteCategory.isIso_iff_bijective eBase.hom).1 inferInstance).1
    have hL1 : LX₁.map γ.asHom v = A.ρ (eX γ) v := by
      dsimp only [LX₁, LK]
      rw [ofRepresentation_pullback_map_apply _ fK hfK_pt γ v, hfK_pi1]; simp; rfl
    have hL2 : eBase.hom.hom (LX₂.map γ.asHom (eBase.inv.hom v)) = A.ρ (eX γ) v := by
      refine (pullback_map_basepointIso_apply LBG (classifyingSpaceLocalSystemBasepointIso k A)
          fBG hfBG_pt γ v).trans ?_
      rw [classifyingSpaceLocalSystem_map_comp_basepointIso, Iso.inv_hom_id_assoc]
      have hpi : classifyingSpaceFundamentalGroupMulEquiv G
          (FundamentalGroup.mapOfEq fBG hfBG_pt γ) = eX γ := by
        rw [classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_cellularHomotopyEquivClassifyingSpace]
        simp [eR]
      change A.ρ (classifyingSpaceFundamentalGroupMulEquiv G
        (FundamentalGroup.mapOfEq fBG hfBG_pt γ)) v = A.ρ (eX γ) v
      rw [hpi]
    rw [hL1, hL2]; change (eBase.inv ≫ eBase.hom) (A.ρ (eX γ) v) = A.ρ (eX γ) v
    rw [Iso.inv_hom_id]; rfl
  let η : LX₁ ≅ LX₂ := isoOfMonodromyIso (X := TopCat.of X) x₀ hmon_iso
  exact (@asIso _ _ _ _ (LocalCoefficientSystem.twistedHomologyMap (TopCat.ofHom fK) LK n)
      (hfK_whe.isIso_twistedHomologyMap LK n)).symm ≪≫
    asIso (LocalCoefficientSystem.twistedHomologyCoefficientMap η.hom n) ≪≫
    @asIso _ _ _ _ (LocalCoefficientSystem.twistedHomologyMap (TopCat.ofHom fBG) LBG n)
      (hfBG_whe.isIso_twistedHomologyMap LBG n) ≪≫
    classifyingSpaceTwistedHomologyIsoGroupHomology k A n

private def twistedHomologyIsoGroupHomologyOfLtTwo {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [PathConnectedSpace Z] (z₀ : Z) (e : FundamentalGroup Z z₀ ≃* G) (A : Rep.{u} k G)
    {i : ℕ} (hi : i < 2) :
    (LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
      (A.ρ.comp e.toMonoidHom)).twistedHomology i ≅ groupHomology A i := by
  let K : TopCat.{u} := killHomotopyGroups 2 (TopCat.of Z) z₀
  let incl : TopCat.of Z ⟶ K := killHomotopyGroupsIncl 2 (TopCat.of Z) z₀
  let k₀ : K := incl z₀
  have hEM := isEilenbergMacLaneSpaceOne_killHomotopyGroups (TopCat.of Z) z₀
  let eKill := killHomotopyGroupsFundamentalGroupMulEquiv 2 (TopCat.of Z) z₀ (by decide)
  let eK : FundamentalGroup K k₀ ≃* G := eKill.symm.trans e
  let LK := LocalCoefficientSystem.ofRepresentation (X := K) k₀ (A.ρ.comp eK.toMonoidHom)
  let LZ := LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀ (A.ρ.comp e.toMonoidHom)
  have hmon : (LocalCoefficientSystem.monodromyFunctor k (TopCat.of Z) z₀).obj
      ((LocalCoefficientSystem.pullback incl.hom).obj LK) ≅
      (LocalCoefficientSystem.monodromyFunctor k (TopCat.of Z) z₀).obj LZ := by
    refine Rep.mkIso (.mk (LinearEquiv.refl k A) fun γ ↦ ?_); ext (v : A)
    refine (ofRepresentation_pullback_map_apply
      (A.ρ.comp eK.toMonoidHom) incl.hom rfl γ v).trans ?_
    change A.ρ (eK (FundamentalGroup.mapOfEq incl.hom rfl γ)) v =
      LocalCoefficientSystem.monodromyRepresentation LZ z₀ γ v
    rw [LocalCoefficientSystem.monodromyRepresentation_ofRepresentation]
    have hmap := (killHomotopyGroupsFundamentalGroupMulEquiv_apply 2 (TopCat.of Z) z₀
      (by decide) γ).symm
    have hγ : eK (FundamentalGroup.mapOfEq incl.hom rfl γ) = e γ := by
      rw [hmap]; exact e.congr_arg (eKill.symm_apply_apply γ)
    exact congrArg (fun g ↦ A.ρ g v) hγ
  let η := isoOfMonodromyIso (X := TopCat.of Z) z₀ hmon
  let c := killHomotopyGroupsRelativeCWComplex 2 (TopCat.of Z) z₀
  let _ : RelCWComplex (Set.univ : Set K) (Set.range incl) := c.toRelCWComplex
  have hskel3 : (skeletonLT (Set.univ : Set K) (3 : ℕ) : Set K) = Set.range incl :=
    c.skeletonLT_toRelCWComplex_eq_range fun m hm ↦
      isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι 2 (TopCat.of Z) z₀ (by omega)
  let hIncl : Z ≃ₜ (skeletonLT (Set.univ : Set K) (3 : ℕ) : Set K) :=
    (isClosedEmbedding_killHomotopyGroupsIncl 2 (TopCat.of Z) z₀).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hskel3.symm)
  let hUniv : (Set.univ : Set K) ≃ₜ K := Homeomorph.Set.univ K
  let LK_univ : LocalCoefficientSystem.{u, u, u} k (TopCat.of (Set.univ : Set K)) :=
    (LocalCoefficientSystem.pullback (TopCat.isoOfHomeo hUniv).hom.hom).obj LK
  have hstab : IsIso (LocalCoefficientSystem.twistedHomologyMap
      (skeletonInclusion (Set.univ : Set K) 3) LK_univ i) :=
    isIso_twistedHomologyMap_skeletonInclusion_of_forall_succ (Set.univ : Set K) LK_univ
      fun j hj ↦ isIso_skeletonStageTwistedHomologyMap_succ_of_isZero (Set.univ : Set K) LK_univ
        (isZero_twistedHomology_skeletonPair_of_ne (Set.univ : Set K) _ (by omega))
        (isZero_twistedHomology_skeletonPair_of_ne (Set.univ : Set K) _ (by omega))
  let fIncl : TopCat.of Z ⟶ skeletonObj (Set.univ : Set K) 3 := (TopCat.isoOfHomeo hIncl).hom
  let fMid : skeletonObj (Set.univ : Set K) 3 ⟶ TopCat.of (Set.univ : Set K) :=
    skeletonInclusion (Set.univ : Set K) 3
  let fUniv : TopCat.of (Set.univ : Set K) ⟶ K := (TopCat.isoOfHomeo hUniv).hom
  have hfac : incl = fIncl ≫ fMid ≫ fUniv := by ext z; rfl
  have hincl_iso : IsIso (LocalCoefficientSystem.twistedHomologyMap incl LK i) := by
    have hcomp := isIso_twistedHomologyMap_comp fIncl (fMid ≫ fUniv) LK i
      (hIncl.toHomotopyEquiv.isIso_twistedHomologyMap _ i)
      (isIso_twistedHomologyMap_comp fMid fUniv LK i hstab
        (hUniv.toHomotopyEquiv.isIso_twistedHomologyMap LK i))
    rw [LocalCoefficientSystem.twistedHomologyMap,
      LocalCoefficientSystem.twistedChainComplexMap_congr incl LK hfac,
      HomologicalComplex.homologyMap_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hcomp
  exact (asIso (LocalCoefficientSystem.twistedHomologyCoefficientMap η.hom i)).symm ≪≫
    @asIso _ _ _ _ (LocalCoefficientSystem.twistedHomologyMap incl LK i) hincl_iso ≪≫
    twistedHomologyIsoGroupHomologyOfIsAspherical hEM.isAspherical eK A i

/-- **2-skeleton / `π₁`-invariance of `H₀` with local coefficients**: for any path-connected
Hausdorff space `Z`, `H₀(Z; L_A) ≅ groupHomology A 0`. -/
def twistedHomologyZeroIsoGroupHomology {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [PathConnectedSpace Z] (z₀ : Z) (e : FundamentalGroup Z z₀ ≃* G) (A : Rep.{u} k G) :
    (LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
      (A.ρ.comp e.toMonoidHom)).twistedHomology 0 ≅ groupHomology A 0 :=
  twistedHomologyIsoGroupHomologyOfLtTwo z₀ e A (by decide)

/-- **2-skeleton / `π₁`-invariance of `H₁` with local coefficients**: for any path-connected
Hausdorff space `Z`, `H₁(Z; L_A) ≅ groupHomology A 1`. -/
def twistedHomologyOneIsoGroupHomology {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [PathConnectedSpace Z] (z₀ : Z) (e : FundamentalGroup Z z₀ ≃* G) (A : Rep.{u} k G) :
    (LocalCoefficientSystem.ofRepresentation (X := TopCat.of Z) z₀
      (A.ρ.comp e.toMonoidHom)).twistedHomology 1 ≅ groupHomology A 1 :=
  twistedHomologyIsoGroupHomologyOfLtTwo z₀ e A (by decide)

end GroupHomologyComparison

section ConcreteWitness

/-- The rational Möbius local system pulled back to `Sphere1` with `sphereCWComplex`. -/
def sphere1MobiusSystem : LocalCoefficientSystem.{0, 0, 0} ℚ (TopCat.of Sphere1) :=
  (LocalCoefficientSystem.pullback
    (TopCat.isoOfHomeo EuclideanSpace.sphereHomeomorphCircle).hom.hom).obj
    (LocalCoefficientSystem.circleMobiusSystem ℚ)

/-- Non-vacuity witness: the fibre of `sphere1MobiusSystem` over `Sphere1.east` is nontrivial. -/
instance instNontrivialSphere1MobiusSystemFiber :
    Nontrivial (sphere1MobiusSystem.obj (FundamentalGroupoid.mk Sphere1.east)) :=
  inferInstanceAs (Nontrivial ℚ)

/-- Concrete twisted Euler–Poincaré verification on `Sphere1` with `sphereCWComplex` and the
nontrivial rational Möbius local system `sphere1MobiusSystem`. -/
theorem finsum_finrank_twistedHomology_sphere1MobiusSystem :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i *
        finrank ℚ (sphere1MobiusSystem.twistedHomology i : ModuleCat ℚ) = 0 := by
  have h2 : Fintype.card (Fin 2) = 1 + 1 := rfl; let _ := sphereCWComplex h2
  let _ : RelCWComplex.Finite (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := finite_sphereCWComplex h2
  let _ : PathConnectedSpace Sphere1 :=
    EuclideanSpace.sphereHomeomorphCircle.symm.surjective.pathConnectedSpace
      EuclideanSpace.sphereHomeomorphCircle.symm.continuous
  let _ : Module.Finite ℚ (sphere1MobiusSystem.obj (FundamentalGroupoid.mk Sphere1.east)) :=
    inferInstanceAs (Module.Finite ℚ ℚ)
  rw [finsum_finrank_twistedHomology_of_finite_cwComplex
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) sphere1MobiusSystem Sphere1.east]
  have hchi : cwEulerChar (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
    rw [cwEulerChar_eq_sum_range _ (fun n hn ↦ isEmpty_cell_sphereCWComplex h2 hn)]
    simp [Finset.sum_range_succ, nat_card_cell_sphereCWComplex h2]
  rw [hchi, mul_zero]

end ConcreteWitness
end TauCeti
