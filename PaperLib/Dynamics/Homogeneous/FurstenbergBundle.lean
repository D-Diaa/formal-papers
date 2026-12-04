/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Left Coset Quotients and Twisted Furstenberg Bundles

This module provides the topological, compactness, and Borel-measurability foundations for left
coset quotients `Γ₁ \ G` and twisted Furstenberg bundles `Γ₁ \ (G × X)` over general topological
groups:

1. **Left coset space `LeftCosetSpace Γ₁ = Γ₁ \ G`**: equipped with its continuous right `G`-action
   `leftCosetMulRight`, homeomorphism `leftCosetHomeomorphQuotientGroup` to `G ⧸ Γ₁` via
   inversion, `T2`, locally compact, second-countable topology, and a global Borel section
   `exists_measurable_section_leftCosetMk` for discrete subgroups of second-countable
   topological groups.
2. **Twisted Furstenberg bundle `FurstenbergBundle X φ = Γ₁ \ (G × X)`**: associated to a group
   homomorphism `φ : Γ₁ →* H` and a continuous `H`-action on `X`, equipped with its continuous
   projection `furstenbergProj φ : FurstenbergBundle X φ → LeftCosetSpace Γ₁`, continuous right
   `G`-action `furstenbergMulRight φ`, `T2`/locally-compact/second-countable topology, compactness
   of preimages of compact base sets (`isCompact_preimage_furstenbergProj`), and Borel measurability
   descent along the quotient map (`measurable_of_comp_furstenbergMk`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Dynamics.Homogeneous.LeftCosetSpace`
* `PaperLib.Dynamics.Homogeneous.leftCosetMk`
* `PaperLib.Dynamics.Homogeneous.leftCosetMulRight`
* `PaperLib.Dynamics.Homogeneous.leftCosetHomeomorphQuotientGroup`
* `PaperLib.Dynamics.Homogeneous.FurstenbergBundle`
* `PaperLib.Dynamics.Homogeneous.furstenbergMk`
* `PaperLib.Dynamics.Homogeneous.furstenbergProj`
* `PaperLib.Dynamics.Homogeneous.furstenbergMulRight`

## Main results

* `PaperLib.Dynamics.Homogeneous.isOpenQuotientMap_leftCosetMk`
* `PaperLib.Dynamics.Homogeneous.continuous_leftCosetMulRight`
* `PaperLib.Dynamics.Homogeneous.t2Space_leftCosetSpace`
* `PaperLib.Dynamics.Homogeneous.exists_measurable_section_leftCosetMk`
* `PaperLib.Dynamics.Homogeneous.isOpenQuotientMap_furstenbergMk`
* `PaperLib.Dynamics.Homogeneous.continuous_furstenbergMulRight`
* `PaperLib.Dynamics.Homogeneous.t2Space_furstenbergBundle`
* `PaperLib.Dynamics.Homogeneous.isCompact_preimage_furstenbergProj`
* `PaperLib.Dynamics.Homogeneous.measurable_of_comp_furstenbergMk`

## References

* R. J. Zimmer, *Ergodic Theory and Semisimple Groups*, Monographs in Mathematics, Birkhäuser
  Boston, 1984 (doi:10.1007/978-1-4684-9488-4).
* H. Furstenberg, *A Poisson formula for semi-simple Lie groups*, Ann. of Math. (2) 77 (1963),
  335–386 (doi:10.2307/1970220).
* H. Furstenberg, *Boundary theory and stochastic processes on homogeneous spaces*, Harmonic
  Analysis on Homogeneous Spaces, Proc. Sympos. Pure Math., Vol. 26, Amer. Math. Soc., 1973,
  pp. 193–229 (doi:10.1090/pspum/026/0352328).
* M. B. Bekka and M. Mayer, *Ergodic Theory and Topological Dynamics of Group Actions on
  Homogeneous Spaces*, London Math. Soc. Lecture Note Ser., Cambridge Univ. Press, 2000
  (doi:10.1017/cbo9780511758898).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace PaperLib.Dynamics.Homogeneous

section LeftCosetQuotient

variable {G : Type*} [Group G]

/-- Equivalence relation on `G` for left-quotient cosets `Γ₁ \ G`:
`g₁ ≈ g₂ ↔ ∃ γ : Γ₁, γ.1 * g₁ = g₂`. -/
@[expose]
def leftCosetSetoid (Γ₁ : Subgroup G) : Setoid G where
  r g₁ g₂ := ∃ γ : Γ₁, γ.1 * g₁ = g₂
  iseqv :=
    ⟨fun g ↦ ⟨1, one_mul g⟩,
      fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, by rw [← hγ, Subgroup.coe_inv, inv_mul_cancel_left]⟩,
      fun ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ ↦ ⟨γ₂ * γ₁, by rw [Subgroup.coe_mul, mul_assoc, h₁, h₂]⟩⟩

/-- Left-quotient coset space `Γ₁ \ G` with right `G`-action. -/
@[expose]
def LeftCosetSpace (Γ₁ : Subgroup G) : Type _ := Quotient (leftCosetSetoid Γ₁)

/-- Quotient projection `G → Γ₁ \ G`. -/
@[expose]
def leftCosetMk (Γ₁ : Subgroup G) (g : G) : LeftCosetSpace Γ₁ :=
  Quotient.mk (leftCosetSetoid Γ₁) g

/-- Surjectivity of the left-quotient projection `leftCosetMk Γ₁`. -/
theorem leftCosetMk_surjective (Γ₁ : Subgroup G) : Function.Surjective (leftCosetMk Γ₁) :=
  Quotient.mk_surjective

/-- Characterization of equality in `LeftCosetSpace Γ₁`. -/
theorem leftCosetMk_eq_iff (Γ₁ : Subgroup G) {g₁ g₂ : G} :
    leftCosetMk Γ₁ g₁ = leftCosetMk Γ₁ g₂ ↔ ∃ γ : Γ₁, γ.1 * g₁ = g₂ :=
  Quotient.eq (r := leftCosetSetoid Γ₁)

/-- Left invariance of `leftCosetMk Γ₁` under left multiplication by elements of `Γ₁`. -/
theorem leftCosetMk_mul_left (Γ₁ : Subgroup G) (γ : Γ₁) (g : G) :
    leftCosetMk Γ₁ (γ.1 * g) = leftCosetMk Γ₁ g :=
  (leftCosetMk_eq_iff Γ₁).mpr ⟨γ⁻¹, by simp⟩

/-- Right `G`-action on `Γ₁ \ G`: `⟦g⟧ • h = ⟦g * h⟧`. -/
@[expose]
def leftCosetMulRight {Γ₁ : Subgroup G} (x : LeftCosetSpace Γ₁) (h : G) : LeftCosetSpace Γ₁ :=
  Quotient.liftOn x (fun g ↦ leftCosetMk Γ₁ (g * h)) fun _ _ ⟨γ, hγ⟩ ↦
    (leftCosetMk_eq_iff Γ₁).mpr ⟨γ, by rw [← mul_assoc, hγ]⟩

/-- Action of `leftCosetMulRight` on coset representatives. -/
@[simp]
theorem leftCosetMulRight_mk (Γ₁ : Subgroup G) (g h : G) :
    leftCosetMulRight (leftCosetMk Γ₁ g) h = leftCosetMk Γ₁ (g * h) := rfl

/-- Right multiplication by `1` acts trivially on `LeftCosetSpace Γ₁`. -/
theorem leftCosetMulRight_one {Γ₁ : Subgroup G} (x : LeftCosetSpace Γ₁) :
    leftCosetMulRight x 1 = x :=
  Quotient.inductionOn x fun g ↦
    show leftCosetMk Γ₁ (g * 1) = leftCosetMk Γ₁ g by rw [mul_one]

/-- Associativity of the right `G`-action `leftCosetMulRight`. -/
theorem leftCosetMulRight_mul {Γ₁ : Subgroup G} (x : LeftCosetSpace Γ₁) (h₁ h₂ : G) :
    leftCosetMulRight (leftCosetMulRight x h₁) h₂ = leftCosetMulRight x (h₁ * h₂) :=
  Quotient.inductionOn x fun g ↦
    show leftCosetMk Γ₁ (g * h₁ * h₂) = leftCosetMk Γ₁ (g * (h₁ * h₂)) by rw [mul_assoc]

section LeftCosetTopology

variable [TopologicalSpace G]

instance instTopologicalSpaceLeftCosetSpace (Γ₁ : Subgroup G) :
    TopologicalSpace (LeftCosetSpace Γ₁) :=
  instTopologicalSpaceQuotient

instance instMeasurableSpaceLeftCosetSpace (Γ₁ : Subgroup G) :
    MeasurableSpace (LeftCosetSpace Γ₁) :=
  borel (LeftCosetSpace Γ₁)

instance instBorelSpaceLeftCosetSpace (Γ₁ : Subgroup G) :
    BorelSpace (LeftCosetSpace Γ₁) := ⟨rfl⟩

/-- Continuity of the left-quotient projection `leftCosetMk Γ₁`. -/
theorem continuous_leftCosetMk (Γ₁ : Subgroup G) : Continuous (leftCosetMk Γ₁) :=
  continuous_quot_mk

variable [IsTopologicalGroup G]

/-- Homeomorphism `Γ₁ \ G ≃ₜ G ⧸ Γ₁` via inversion `⟦g⟧ ↦ QuotientGroup.mk g⁻¹`. -/
@[expose]
def leftCosetHomeomorphQuotientGroup (Γ₁ : Subgroup G) :
    LeftCosetSpace Γ₁ ≃ₜ (G ⧸ Γ₁) where
  toFun := Quotient.lift (fun g ↦ QuotientGroup.mk g⁻¹) fun g₁ g₂ ⟨γ, hγ⟩ ↦ by
    apply QuotientGroup.eq.mpr
    have hmul : g₁ * g₂⁻¹ = γ.1⁻¹ := by
      rw [← hγ, mul_inv_rev, mul_inv_cancel_left]
    change (g₁⁻¹)⁻¹ * g₂⁻¹ ∈ Γ₁
    rw [inv_inv, hmul]
    exact inv_mem γ.2
  invFun := Quotient.lift (fun g ↦ leftCosetMk Γ₁ g⁻¹) fun g₁ g₂ h ↦ by
    apply (leftCosetMk_eq_iff Γ₁).mpr
    have hmem : g₁⁻¹ * g₂ ∈ Γ₁ := QuotientGroup.leftRel_apply.mp h
    refine ⟨⟨(g₁⁻¹ * g₂)⁻¹, inv_mem hmem⟩, ?_⟩
    simp [mul_inv_rev]
  left_inv := fun x ↦ Quotient.inductionOn x fun g ↦
    show leftCosetMk Γ₁ (g⁻¹)⁻¹ = leftCosetMk Γ₁ g by rw [inv_inv]
  right_inv := fun x ↦ Quotient.inductionOn x fun g ↦
    show QuotientGroup.mk (g⁻¹)⁻¹ = QuotientGroup.mk g by rw [inv_inv]
  continuous_toFun := continuous_quot_lift _ (QuotientGroup.continuous_mk.comp continuous_inv)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_inv)

/-- The left-quotient projection `leftCosetMk Γ₁` is an open quotient map. -/
theorem isOpenQuotientMap_leftCosetMk (Γ₁ : Subgroup G) :
    IsOpenQuotientMap (leftCosetMk Γ₁) := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, fun U hU ↦ ?_⟩
  change IsOpen (leftCosetMk Γ₁ ⁻¹' (leftCosetMk Γ₁ '' U))
  have hpre : leftCosetMk Γ₁ ⁻¹' (leftCosetMk Γ₁ '' U) = ⋃ γ : Γ₁, (γ.1 * ·) ⁻¹' U := by
    ext g
    simp only [mem_preimage, mem_image, leftCosetMk_eq_iff, mem_iUnion]
    constructor
    · rintro ⟨u, hu, γ, rfl⟩
      exact ⟨γ⁻¹, by simpa using hu⟩
    · rintro ⟨γ, hγ⟩
      exact ⟨γ.1 * g, hγ, γ⁻¹, by simp⟩
  rw [hpre]
  exact isOpen_iUnion fun γ ↦ hU.preimage (continuous_const_mul γ.1)

/-- Joint continuity of the right `G`-action `leftCosetMulRight` on `LeftCosetSpace Γ₁`. -/
theorem continuous_leftCosetMulRight (Γ₁ : Subgroup G) :
    Continuous (fun p : LeftCosetSpace Γ₁ × G ↦ leftCosetMulRight p.1 p.2) := by
  have hq : IsOpenQuotientMap (Prod.map (leftCosetMk Γ₁) (id : G → G)) :=
    (isOpenQuotientMap_leftCosetMk Γ₁).prodMap IsOpenQuotientMap.id
  exact hq.isQuotientMap.continuous_iff.mpr
    (continuous_quot_mk.comp (continuous_fst.mul continuous_snd))

/-- Hausdorffness of `LeftCosetSpace Γ₁` for a closed subgroup `Γ₁ ≤ G`. -/
theorem t2Space_leftCosetSpace_of_isClosed (Γ₁ : Subgroup G) (hΓ : IsClosed (Γ₁ : Set G)) :
    T2Space (LeftCosetSpace Γ₁) := by
  have hopen := isOpenQuotientMap_leftCosetMk Γ₁
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨g₂, rfl⟩ := Quotient.mk_surjective y
  have hnotmem : g₂ * g₁⁻¹ ∉ (Γ₁ : Set G) := fun hmem ↦
    hxy ((leftCosetMk_eq_iff Γ₁).mpr ⟨⟨g₂ * g₁⁻¹, hmem⟩, by simp⟩)
  have hnhds : (Γ₁ : Set G)ᶜ ∈ nhds (g₂ * g₁⁻¹) := hΓ.isOpen_compl.mem_nhds hnotmem
  have hcont : Continuous (fun p : G × G ↦ p.2 * p.1⁻¹) := continuous_snd.mul continuous_fst.inv
  obtain ⟨U₁, hU₁_nhds, U₂, hU₂_nhds, hU_sub⟩ :=
    mem_nhds_prod_iff.mp (hcont.continuousAt.preimage_mem_nhds hnhds)
  obtain ⟨O₁, hO₁_sub, hO₁_open, hg₁⟩ := mem_nhds_iff.mp hU₁_nhds
  obtain ⟨O₂, hO₂_sub, hO₂_open, hg₂⟩ := mem_nhds_iff.mp hU₂_nhds
  refine ⟨leftCosetMk Γ₁ '' O₁, leftCosetMk Γ₁ '' O₂,
    hopen.isOpenMap _ hO₁_open, hopen.isOpenMap _ hO₂_open,
    ⟨g₁, hg₁, rfl⟩, ⟨g₂, hg₂, rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  obtain ⟨γ, hγ⟩ := (leftCosetMk_eq_iff Γ₁).mp hab.symm
  have hba : b * a⁻¹ ∈ (Γ₁ : Set G) := by
    have : b * a⁻¹ = γ.1 := by rw [← hγ, mul_inv_cancel_right]
    rw [this]; exact γ.2
  exact hU_sub (show (a, b) ∈ U₁ ×ˢ U₂ from ⟨hO₁_sub ha, hO₂_sub hb⟩) hba

private lemma exists_open_nhds_one_mul_inv_eq_one
    (Γ₁ : Subgroup G) [DiscreteTopology Γ₁] :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ {x y : G}, x ∈ U → y ∈ U → ∀ γ : Γ₁, γ.1 * x = y → γ = 1 := by
  have h1_open : IsOpen ({(1 : Γ₁)} : Set Γ₁) := isOpen_discrete _
  obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp h1_open
  have h1W₀ : (1 : G) ∈ W₀ := by
    have : (1 : Γ₁) ∈ (Subtype.val : Γ₁ → G) ⁻¹' W₀ := by rw [hW₀_eq]; rfl
    exact this
  have hcont : Continuous (fun p : G × G ↦ p.1 * p.2⁻¹) := continuous_fst.mul continuous_snd.inv
  have hpre1 : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' W₀ ∈ 𝓝 ((1 : G), (1 : G)) :=
    hcont.continuousAt.preimage_mem_nhds (hW₀_open.mem_nhds (by simpa using h1W₀))
  rw [nhds_prod_eq] at hpre1
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.mp hpre1
  obtain ⟨O₁, hO₁_sub, hO₁_open, h1O₁⟩ := mem_nhds_iff.mp hU₁
  obtain ⟨O₂, hO₂_sub, hO₂_open, h1O₂⟩ := mem_nhds_iff.mp hU₂
  refine ⟨O₁ ∩ O₂, hO₁_open.inter hO₂_open, ⟨h1O₁, h1O₂⟩, fun {x y} hx hy γ hγ ↦ ?_⟩
  have hγ_eq : γ.1 = y * x⁻¹ := by rw [← hγ, mul_inv_cancel_right]
  have hγW : γ ∈ (Subtype.val : Γ₁ → G) ⁻¹' W₀ := by
    change γ.1 ∈ W₀
    rw [hγ_eq]
    exact hU₁₂ (show (y, x) ∈ U₁ ×ˢ U₂ from ⟨hO₁_sub hy.1, hO₂_sub hx.2⟩)
  rw [hW₀_eq, mem_singleton_iff] at hγW
  exact hγW

private lemma isClosed_subgroup_of_discreteTopology [T2Space G]
    (Γ₁ : Subgroup G) [DiscreteTopology Γ₁] : IsClosed (Γ₁ : Set G) := by
  rw [← closure_subset_iff_isClosed]
  intro g hg
  obtain ⟨U, hU_open, h1U, hU_inj⟩ := exists_open_nhds_one_mul_inv_eq_one Γ₁
  let V : Set G := (· * g⁻¹) ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage (continuous_mul_const g⁻¹)
  have hgV : g ∈ V := by simp [V, h1U]
  obtain ⟨γ₀, hγ₀V, hγ₀Γ⟩ := mem_closure_iff.mp hg V hV_open hgV
  by_cases hgg : g = γ₀
  · rwa [hgg]
  · exfalso
    have hV'_open : IsOpen (V \ {γ₀}) := hV_open.sdiff isClosed_singleton
    have hgV' : g ∈ V \ {γ₀} := ⟨hgV, hgg⟩
    obtain ⟨γ₁, ⟨hγ₁V, hγ₁ne⟩, hγ₁Γ⟩ := mem_closure_iff.mp hg (V \ {γ₀}) hV'_open hgV'
    let γ : Γ₁ := ⟨γ₁, hγ₁Γ⟩ * ⟨γ₀, hγ₀Γ⟩⁻¹
    have hmul : γ.1 * (γ₀ * g⁻¹) = γ₁ * g⁻¹ := by
      change (γ₁ * γ₀⁻¹) * (γ₀ * g⁻¹) = γ₁ * g⁻¹
      simp [mul_assoc]
    have hγ1 : γ = 1 := hU_inj hγ₀V hγ₁V γ hmul
    have heq : (⟨γ₁, hγ₁Γ⟩ : Γ₁) = ⟨γ₀, hγ₀Γ⟩ := mul_inv_eq_one.mp hγ1
    exact hγ₁ne (congrArg Subtype.val heq)

/-- Hausdorffness of `LeftCosetSpace Γ₁` for a discrete subgroup `Γ₁` of a `T2` group `G`. -/
theorem t2Space_leftCosetSpace [T2Space G] (Γ₁ : Subgroup G) [DiscreteTopology Γ₁] :
    T2Space (LeftCosetSpace Γ₁) :=
  t2Space_leftCosetSpace_of_isClosed Γ₁ (isClosed_subgroup_of_discreteTopology Γ₁)

/-- Local compactness of `LeftCosetSpace Γ₁` when `G` is locally compact. -/
theorem locallyCompactSpace_leftCosetSpace [LocallyCompactSpace G] (Γ₁ : Subgroup G) :
    LocallyCompactSpace (LeftCosetSpace Γ₁) :=
  (isOpenQuotientMap_leftCosetMk Γ₁).locallyCompactSpace

instance instSecondCountableTopologyLeftCosetSpace [SecondCountableTopology G]
    (Γ₁ : Subgroup G) :
    SecondCountableTopology (LeftCosetSpace Γ₁) :=
  (isOpenQuotientMap_leftCosetMk Γ₁).secondCountableTopology

/-- Global Borel measurable section `σ : Γ₁ \ G → G` for a discrete subgroup `Γ₁ ≤ G`. -/
theorem exists_measurable_section_leftCosetMk [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Γ₁ : Subgroup G) [DiscreteTopology Γ₁] :
    ∃ σ : LeftCosetSpace Γ₁ → G, Measurable σ ∧ ∀ x, leftCosetMk Γ₁ (σ x) = x := by
  classical
  have hopen := isOpenQuotientMap_leftCosetMk Γ₁
  obtain ⟨U, hU_open, h1U, hU_inj⟩ := exists_open_nhds_one_mul_inv_eq_one Γ₁
  have hinj_on : ∀ g : G, Set.InjOn (leftCosetMk Γ₁) ((· * g) '' U) := by
    rintro g _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    obtain ⟨γ, hγ⟩ := (leftCosetMk_eq_iff Γ₁).mp hxy
    have h1 : γ.1 * x = y := mul_right_cancel (by simpa [mul_assoc] using hγ)
    have hγ1 : γ = 1 := hU_inj hx hy γ h1
    rw [hγ1, Subgroup.coe_one, one_mul] at hγ
    exact hγ
  obtain ⟨t, ht_cnt, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun g : G ↦ (· * g) '' U) fun g ↦ (Homeomorph.mulRight g).isOpenMap _ hU_open
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : (1 : G) ∈ ⋃ g : G, (· * g) '' U := mem_iUnion.mpr ⟨1, 1, h1U, mul_one 1⟩
    rw [← hcover, hemp] at h1
    simp at h1
  obtain ⟨seq, hseq⟩ := ht_cnt.exists_eq_range ht_ne
  let O : ℕ → Set G := fun n ↦ (· * seq n) '' U
  have hO_open : ∀ n, IsOpen (O n) := fun n ↦ (Homeomorph.mulRight (seq n)).isOpenMap _ hU_open
  let Vset : ℕ → Set (LeftCosetSpace Γ₁) := fun n ↦ leftCosetMk Γ₁ '' O n
  have hV_open : ∀ n, IsOpen (Vset n) := fun n ↦ hopen.isOpenMap _ (hO_open n)
  have hV_cover : ⋃ n : ℕ, Vset n = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
    have hg : g ∈ ⋃ u ∈ t, (· * u) '' U := by
      rw [hcover]; exact mem_iUnion.mpr ⟨g, 1, h1U, one_mul g⟩
    rw [hseq] at hg
    simp only [mem_iUnion, mem_range, exists_prop] at hg
    obtain ⟨_, ⟨n, rfl⟩, hmem⟩ := hg
    exact ⟨n, g, hmem, rfl⟩
  let s : ℕ → LeftCosetSpace Γ₁ → G := fun n x ↦
    if hx : x ∈ Vset n then hx.choose else 1
  have hs_mem : ∀ n x (hx : x ∈ Vset n), s n x ∈ O n ∧ leftCosetMk Γ₁ (s n x) = x :=
    fun n x hx ↦ by simp only [s]; split_ifs; exact hx.choose_spec
  have hs_meas : ∀ n, Measurable (s n) := fun n ↦ by
    refine measurable_of_isOpen fun W hW ↦ ?_
    have hpre_eq : s n ⁻¹' W =
        (leftCosetMk Γ₁ '' (O n ∩ W)) ∪ ((Vset n)ᶜ ∩ if (1 : G) ∈ W then Set.univ else ∅) := by
      ext x
      by_cases hx : x ∈ Vset n
      · have hsx : s n x = hx.choose := by simp only [s]; split_ifs; rfl
        simp only [mem_preimage, hsx, mem_union, mem_inter_iff, mem_compl_iff, hx,
          not_true_eq_false, false_and, or_false, mem_image]
        constructor
        · intro hmem; exact ⟨hx.choose, ⟨hx.choose_spec.1, hmem⟩, hx.choose_spec.2⟩
        · rintro ⟨y, ⟨hyO, hyW⟩, hyx⟩
          have heq := hinj_on (seq n) hx.choose_spec.1 hyO (hx.choose_spec.2.trans hyx.symm)
          rwa [heq]
      · have hsx : s n x = 1 := by simp only [s]; split_ifs; rfl
        simp only [mem_preimage, hsx, mem_union, mem_inter_iff, mem_compl_iff, hx,
          not_false_eq_true, true_and, mem_image]
        constructor
        · intro h1; right; simp [h1]
        · rintro (⟨y, ⟨hyO, _⟩, rfl⟩ | h1)
          · exact absurd ⟨y, hyO, rfl⟩ hx
          · by_contra hnot; simp [hnot] at h1
    rw [hpre_eq]
    refine MeasurableSet.union (hopen.isOpenMap _ ((hO_open n).inter hW)).measurableSet ?_
    exact (hV_open n).measurableSet.compl.inter (by split_ifs <;> simp)
  let Wpiece : ℕ → Set (LeftCosetSpace Γ₁) := disjointed Vset
  have hW_meas : ∀ n, MeasurableSet (Wpiece n) :=
    MeasurableSet.disjointed fun n ↦ (hV_open n).measurableSet
  have hW_union : ⋃ n, Wpiece n = Set.univ := by rw [iUnion_disjointed, hV_cover]
  have hW_disj : Pairwise (Function.onFun Disjoint Wpiece) := disjoint_disjointed Vset
  have h_ex : ∀ x : LeftCosetSpace Γ₁, ∃ n, x ∈ Wpiece n := fun x ↦
    mem_iUnion.mp (by rw [hW_union]; trivial)
  let idx : LeftCosetSpace Γ₁ → ℕ := fun x ↦ (h_ex x).choose
  let σ : LeftCosetSpace Γ₁ → G := fun x ↦ s (idx x) x
  refine ⟨σ, ?_, ?_⟩
  · intro A hA
    have hpre : σ ⁻¹' A = ⋃ n : ℕ, Wpiece n ∩ s n ⁻¹' A := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, σ]
      constructor
      · intro hx; exact ⟨idx x, (h_ex x).choose_spec, hx⟩
      · rintro ⟨n, hxn, hxA⟩
        have heq : idx x = n := by
          by_contra hne
          exact Set.disjoint_left.mp (hW_disj hne) (h_ex x).choose_spec hxn
        rwa [heq]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦ (hW_meas n).inter (hs_meas n hA)
  · intro x
    have hmem : x ∈ Vset (idx x) := disjointed_subset Vset (idx x) (h_ex x).choose_spec
    exact (hs_mem (idx x) x hmem).2

end LeftCosetTopology

end LeftCosetQuotient

section TwistedBundle

variable {G H : Type*} [Group G] [Group H]

/-- Equivalence relation on `G × X` defining the twisted bundle `Γ₁ \ (G × X)` associated to a
homomorphism `φ : Γ₁ →* H` and an action of `H` on `X`. -/
@[expose]
def furstenbergSetoid (X : Type*) [MulAction H X] {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    Setoid (G × X) where
  r p q := ∃ γ : Γ₁, γ.1 * p.1 = q.1 ∧ φ γ • p.2 = q.2
  iseqv :=
    ⟨fun p ↦ ⟨1, one_mul p.1, by simp⟩,
      fun ⟨γ, h₁, h₂⟩ ↦ ⟨γ⁻¹, by rw [← h₁, Subgroup.coe_inv, inv_mul_cancel_left],
        by rw [← h₂, map_inv, inv_smul_smul]⟩,
      fun ⟨γ₁, h₁, k₁⟩ ⟨γ₂, h₂, k₂⟩ ↦ ⟨γ₂ * γ₁,
        by rw [Subgroup.coe_mul, mul_assoc, h₁, h₂],
        by rw [map_mul, mul_smul, k₁, k₂]⟩⟩

/-- The twisted Furstenberg bundle `Γ₁ \ (G × X)` associated to `φ : Γ₁ →* H`. -/
@[expose]
def FurstenbergBundle (X : Type*) [MulAction H X] {Γ₁ : Subgroup G} (φ : Γ₁ →* H) : Type _ :=
  Quotient (furstenbergSetoid X φ)

variable {X : Type*} [MulAction H X]

/-- Quotient projection `G × X → FurstenbergBundle X φ`. -/
@[expose]
def furstenbergMk {Γ₁ : Subgroup G} (φ : Γ₁ →* H) (p : G × X) : FurstenbergBundle X φ :=
  Quotient.mk (furstenbergSetoid X φ) p

/-- Surjectivity of the bundle quotient map `furstenbergMk φ`. -/
theorem furstenbergMk_surjective {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    Function.Surjective (furstenbergMk (X := X) φ) :=
  Quotient.mk_surjective

/-- Characterization of equality in `FurstenbergBundle X φ`. -/
theorem furstenbergMk_eq_iff {Γ₁ : Subgroup G} (φ : Γ₁ →* H) {p q : G × X} :
    furstenbergMk φ p = furstenbergMk φ q ↔
      ∃ γ : Γ₁, γ.1 * p.1 = q.1 ∧ φ γ • p.2 = q.2 :=
  Quotient.eq (r := furstenbergSetoid X φ)

/-- Bundle projection `π : FurstenbergBundle X φ → LeftCosetSpace Γ₁`. -/
@[expose]
def furstenbergProj {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    FurstenbergBundle X φ → LeftCosetSpace Γ₁ :=
  Quotient.lift (fun p : G × X ↦ leftCosetMk Γ₁ p.1) fun _ _ ⟨γ, h₁, _⟩ ↦
    (leftCosetMk_eq_iff Γ₁).mpr ⟨γ, h₁⟩

/-- Value of `furstenbergProj φ` on quotient representatives. -/
@[simp]
theorem furstenbergProj_mk {Γ₁ : Subgroup G} (φ : Γ₁ →* H) (p : G × X) :
    furstenbergProj φ (furstenbergMk φ p) = leftCosetMk Γ₁ p.1 := rfl

/-- Right `G`-action on `FurstenbergBundle X φ`: `⟦(g, ξ)⟧ • h = ⟦(g * h, ξ)⟧`. -/
@[expose]
def furstenbergMulRight {Γ₁ : Subgroup G} (φ : Γ₁ →* H)
    (z : FurstenbergBundle X φ) (h : G) : FurstenbergBundle X φ :=
  Quotient.liftOn z (fun p ↦ furstenbergMk φ (p.1 * h, p.2)) fun _ _ ⟨γ, h₁, h₂⟩ ↦
    (furstenbergMk_eq_iff φ).mpr ⟨γ, by rw [← mul_assoc, h₁], h₂⟩

/-- Value of `furstenbergMulRight φ` on quotient representatives. -/
@[simp]
theorem furstenbergMulRight_mk {Γ₁ : Subgroup G} (φ : Γ₁ →* H) (p : G × X) (h : G) :
    furstenbergMulRight φ (furstenbergMk φ p) h = furstenbergMk φ (p.1 * h, p.2) := rfl

/-- Right multiplication by `1` acts trivially on `FurstenbergBundle X φ`. -/
theorem furstenbergMulRight_one {Γ₁ : Subgroup G} (φ : Γ₁ →* H) (z : FurstenbergBundle X φ) :
    furstenbergMulRight φ z 1 = z :=
  Quotient.inductionOn z fun ⟨g, ξ⟩ ↦
    show furstenbergMk φ (g * 1, ξ) = furstenbergMk φ (g, ξ) by rw [mul_one]

/-- Associativity of the right `G`-action `furstenbergMulRight φ`. -/
theorem furstenbergMulRight_mul {Γ₁ : Subgroup G} (φ : Γ₁ →* H) (z : FurstenbergBundle X φ)
    (h₁ h₂ : G) :
    furstenbergMulRight φ (furstenbergMulRight φ z h₁) h₂ =
      furstenbergMulRight φ z (h₁ * h₂) :=
  Quotient.inductionOn z fun ⟨g, ξ⟩ ↦
    show furstenbergMk φ (g * h₁ * h₂, ξ) = furstenbergMk φ (g * (h₁ * h₂), ξ) by rw [mul_assoc]

/-- Equivariance of `furstenbergProj φ` with respect to the right `G`-actions. -/
theorem furstenbergProj_mulRight {Γ₁ : Subgroup G} (φ : Γ₁ →* H)
    (z : FurstenbergBundle X φ) (h : G) :
    furstenbergProj φ (furstenbergMulRight φ z h) =
      leftCosetMulRight (furstenbergProj φ z) h :=
  Quotient.inductionOn z fun _ ↦ rfl

section FurstenbergTopology

variable [TopologicalSpace G] [TopologicalSpace X]

instance instTopologicalSpaceFurstenbergBundle {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    TopologicalSpace (FurstenbergBundle X φ) :=
  instTopologicalSpaceQuotient

instance instMeasurableSpaceFurstenbergBundle {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    MeasurableSpace (FurstenbergBundle X φ) :=
  borel (FurstenbergBundle X φ)

instance instBorelSpaceFurstenbergBundle {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    BorelSpace (FurstenbergBundle X φ) := ⟨rfl⟩

/-- Continuity of the bundle quotient map `furstenbergMk φ`. -/
theorem continuous_furstenbergMk {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    Continuous (furstenbergMk (X := X) φ) :=
  continuous_quot_mk

/-- Continuity of the bundle projection `furstenbergProj φ`. -/
theorem continuous_furstenbergProj {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    Continuous (furstenbergProj (X := X) φ) :=
  continuous_quot_lift _ (continuous_quot_mk.comp continuous_fst)

variable [IsTopologicalGroup G]

/-- The bundle quotient map `furstenbergMk φ` is an open quotient map. -/
theorem isOpenQuotientMap_furstenbergMk [ContinuousConstSMul H X]
    {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    IsOpenQuotientMap (furstenbergMk (X := X) φ) := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, fun U hU ↦ ?_⟩
  change IsOpen (furstenbergMk φ ⁻¹' (furstenbergMk φ '' U))
  have hpre : furstenbergMk φ ⁻¹' (furstenbergMk φ '' U) =
      ⋃ γ : Γ₁, (fun p : G × X ↦ (γ.1 * p.1, φ γ • p.2)) ⁻¹' U := by
    ext ⟨g, ξ⟩
    simp only [mem_preimage, mem_image, furstenbergMk_eq_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨g', ξ'⟩, hu, γ, h₁, h₂⟩
      refine ⟨γ⁻¹, ?_⟩
      have hg' : γ.1⁻¹ * g = g' := by rw [← h₁, inv_mul_cancel_left]
      have hξ' : φ γ⁻¹ • ξ = ξ' := by rw [← h₂, map_inv, inv_smul_smul]
      change (γ.1⁻¹ * g, φ γ⁻¹ • ξ) ∈ U
      rw [hg', hξ']
      exact hu
    · rintro ⟨γ, hγ⟩
      refine ⟨(γ.1 * g, φ γ • ξ), hγ, γ⁻¹, by simp, ?_⟩
      simp [map_inv, inv_smul_smul]
  rw [hpre]
  exact isOpen_iUnion fun γ ↦ hU.preimage
    (((continuous_const_mul γ.1).comp continuous_fst).prodMk
      ((continuous_const_smul (φ γ)).comp continuous_snd))

/-- Joint continuity of the right `G`-action `furstenbergMulRight φ`. -/
theorem continuous_furstenbergMulRight [ContinuousConstSMul H X]
    {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    Continuous (fun p : FurstenbergBundle X φ × G ↦ furstenbergMulRight φ p.1 p.2) := by
  have hq : IsOpenQuotientMap (Prod.map (furstenbergMk (X := X) φ) (id : G → G)) :=
    (isOpenQuotientMap_furstenbergMk φ).prodMap IsOpenQuotientMap.id
  exact hq.isQuotientMap.continuous_iff.mpr <| continuous_quot_mk.comp
    (((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))

/-- Hausdorffness of `FurstenbergBundle X φ` for discrete `Γ₁` and `T2` spaces `G`, `X`. -/
theorem t2Space_furstenbergBundle [T2Space G] [T2Space X] [ContinuousConstSMul H X]
    {Γ₁ : Subgroup G} (φ : Γ₁ →* H) [DiscreteTopology Γ₁] :
    T2Space (FurstenbergBundle X φ) := by
  have _ : T2Space (LeftCosetSpace Γ₁) := t2Space_leftCosetSpace Γ₁
  have hopen := isOpenQuotientMap_furstenbergMk (X := X) φ
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  by_cases hproj : furstenbergProj φ z₁ ≠ furstenbergProj φ z₂
  · obtain ⟨U₁, U₂, hU₁, hU₂, hz₁, hz₂, hdisj⟩ := t2_separation hproj
    exact ⟨furstenbergProj φ ⁻¹' U₁, furstenbergProj φ ⁻¹' U₂,
      hU₁.preimage (continuous_furstenbergProj φ), hU₂.preimage (continuous_furstenbergProj φ),
      hz₁, hz₂, hdisj.preimage _⟩
  · push Not at hproj
    obtain ⟨⟨g₁, ξ₁⟩, rfl⟩ := Quotient.mk_surjective z₁
    obtain ⟨⟨g₂, ξ₂⟩, rfl⟩ := Quotient.mk_surjective z₂
    obtain ⟨γ₀, hγ₀⟩ := (leftCosetMk_eq_iff Γ₁).mp hproj
    have hξ_ne : φ γ₀ • ξ₁ ≠ ξ₂ := fun hξ ↦
      hne ((furstenbergMk_eq_iff φ).mpr ⟨γ₀, hγ₀, hξ⟩)
    obtain ⟨V₁', V₂, hV₁'_open, hV₂_open, hξ₁_in, hξ₂_in, hV_disj⟩ := t2_separation hξ_ne
    let V₁ : Set X := (φ γ₀ • ·) ⁻¹' V₁'
    have hV₁_open : IsOpen V₁ := hV₁'_open.preimage (continuous_const_smul _)
    have h1_open : IsOpen ({(1 : Γ₁)} : Set Γ₁) := isOpen_discrete _
    obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp h1_open
    have h1W₀ : (1 : G) ∈ W₀ := by
      have : (1 : Γ₁) ∈ (Subtype.val : Γ₁ → G) ⁻¹' W₀ := by rw [hW₀_eq]; rfl
      exact this
    let fconj : G × G → G := fun p ↦ (γ₀.1⁻¹ * p.2 * γ₀.1) * p.1⁻¹
    have hcont : Continuous fconj :=
      ((continuous_mul_const γ₀.1).comp ((continuous_const_mul γ₀.1⁻¹).comp continuous_snd)).mul
        continuous_fst.inv
    have hpre1 : fconj ⁻¹' W₀ ∈ 𝓝 ((1 : G), (1 : G)) :=
      hcont.continuousAt.preimage_mem_nhds (hW₀_open.mem_nhds (by simpa [fconj] using h1W₀))
    rw [nhds_prod_eq] at hpre1
    obtain ⟨A₁, hA₁, A₂, hA₂, hA₁₂⟩ := Filter.mem_prod_iff.mp hpre1
    obtain ⟨O₁, hO₁_sub, hO₁_open, h1O₁⟩ := mem_nhds_iff.mp hA₁
    obtain ⟨O₂, hO₂_sub, hO₂_open, h1O₂⟩ := mem_nhds_iff.mp hA₂
    let U₁ : Set G := (· * g₁) '' O₁
    let U₂ : Set G := (· * g₂) '' O₂
    have hU₁_open : IsOpen U₁ := (Homeomorph.mulRight g₁).isOpenMap _ hO₁_open
    have hU₂_open : IsOpen U₂ := (Homeomorph.mulRight g₂).isOpenMap _ hO₂_open
    refine ⟨furstenbergMk φ '' (U₁ ×ˢ V₁), furstenbergMk φ '' (U₂ ×ˢ V₂),
      hopen.isOpenMap _ (hU₁_open.prod hV₁_open), hopen.isOpenMap _ (hU₂_open.prod hV₂_open),
      ⟨(g₁, ξ₁), ⟨⟨1, h1O₁, one_mul g₁⟩, hξ₁_in⟩, rfl⟩,
      ⟨(g₂, ξ₂), ⟨⟨1, h1O₂, one_mul g₂⟩, hξ₂_in⟩, rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨⟨_, η₁⟩, ⟨⟨u₁, hu₁, rfl⟩, hη₁⟩, rfl⟩ ⟨⟨_, η₂⟩, ⟨⟨u₂, hu₂, rfl⟩, hη₂⟩, heq⟩
    obtain ⟨γ, hγ_g, hγ_s⟩ := (furstenbergMk_eq_iff φ).mp heq.symm
    dsimp only at hγ₀ hγ_g hγ_s hη₁ hη₂
    have hγ_eq : γ = γ₀ := by
      have h1 : γ.1 * u₁ = u₂ * γ₀.1 :=
        mul_right_cancel (b := g₁) (by rw [mul_assoc, hγ_g, ← hγ₀, mul_assoc])
      have h2 : (γ₀⁻¹ * γ).1 = fconj (u₁, u₂) := by
        change γ₀.1⁻¹ * γ.1 = (γ₀.1⁻¹ * u₂ * γ₀.1) * u₁⁻¹
        calc γ₀.1⁻¹ * γ.1 = γ₀.1⁻¹ * (γ.1 * u₁) * u₁⁻¹ := by simp [mul_assoc]
          _ = γ₀.1⁻¹ * (u₂ * γ₀.1) * u₁⁻¹ := by rw [h1]
          _ = (γ₀.1⁻¹ * u₂ * γ₀.1) * u₁⁻¹ := by simp [mul_assoc]
      have hmemW : γ₀⁻¹ * γ ∈ (Subtype.val : Γ₁ → G) ⁻¹' W₀ := by
        change (γ₀⁻¹ * γ).1 ∈ W₀
        rw [h2]
        exact hA₁₂ (show (u₁, u₂) ∈ A₁ ×ˢ A₂ from ⟨hO₁_sub hu₁, hO₂_sub hu₂⟩)
      rw [hW₀_eq, mem_singleton_iff] at hmemW
      exact (inv_mul_eq_one.mp hmemW).symm
    subst hγ_eq
    have hη₁' : φ γ • η₁ ∈ V₁' := hη₁
    have hη₂' : φ γ • η₁ ∈ V₂ := by rwa [hγ_s]
    exact Set.disjoint_left.mp hV_disj hη₁' hη₂'

/-- Local compactness of `FurstenbergBundle X φ` when `G` and `X` are locally compact. -/
theorem locallyCompactSpace_furstenbergBundle [LocallyCompactSpace G] [LocallyCompactSpace X]
    [ContinuousConstSMul H X] {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    LocallyCompactSpace (FurstenbergBundle X φ) :=
  (isOpenQuotientMap_furstenbergMk φ).locallyCompactSpace

instance instSecondCountableTopologyFurstenbergBundle [SecondCountableTopology G]
    [SecondCountableTopology X] [ContinuousConstSMul H X] {Γ₁ : Subgroup G} (φ : Γ₁ →* H) :
    SecondCountableTopology (FurstenbergBundle X φ) :=
  (isOpenQuotientMap_furstenbergMk φ).secondCountableTopology

/-- Preimages of compact base sets under `furstenbergProj φ` are compact when `X` is compact. -/
theorem isCompact_preimage_furstenbergProj [T2Space G] [LocallyCompactSpace G] [CompactSpace X]
    {Γ₁ : Subgroup G} (φ : Γ₁ →* H) [DiscreteTopology Γ₁]
    {K : Set (LeftCosetSpace Γ₁)} (hK : IsCompact K) :
    IsCompact (furstenbergProj (X := X) φ ⁻¹' K) := by
  have _ : T2Space (LeftCosetSpace Γ₁) := t2Space_leftCosetSpace Γ₁
  have hopen := isOpenQuotientMap_leftCosetMk Γ₁
  have hcov : ∀ x ∈ K, ∃ C : Set G, IsCompact C ∧ x ∈ leftCosetMk Γ₁ '' interior C := by
    intro x _
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds g
    exact ⟨C, hC_comp, g, mem_interior_iff_mem_nhds.mpr hC_nhds, rfl⟩
  choose C hC_comp hC_mem using fun x : K ↦ hcov x.1 x.2
  have hK_cov : K ⊆ ⋃ x : K, leftCosetMk Γ₁ '' interior (C x) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hC_mem ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : K ↦ leftCosetMk Γ₁ '' interior (C x))
    (fun x ↦ hopen.isOpenMap _ isOpen_interior) hK_cov
  let C_tot : Set G := ⋃ x ∈ F, C x
  have hC_tot_comp : IsCompact C_tot := F.isCompact_biUnion fun x _ ↦ hC_comp x
  have hsub : furstenbergProj (X := X) φ ⁻¹' K ⊆ furstenbergMk φ '' (C_tot ×ˢ Set.univ) := by
    intro z hz
    obtain ⟨⟨g, ξ⟩, rfl⟩ := Quotient.mk_surjective z
    have hx : leftCosetMk Γ₁ g ∈ ⋃ x ∈ F, leftCosetMk Γ₁ '' interior (C x) := hF hz
    simp only [mem_iUnion, exists_prop, mem_image] at hx
    obtain ⟨x, hxF, g', hg', hgg'⟩ := hx
    obtain ⟨γ, hγ⟩ := (leftCosetMk_eq_iff Γ₁).mp hgg'.symm
    refine ⟨(g', φ γ • ξ), ⟨mem_biUnion hxF (interior_subset hg'), trivial⟩, ?_⟩
    exact (furstenbergMk_eq_iff φ).mpr ⟨γ⁻¹, by rw [← hγ, Subgroup.coe_inv, inv_mul_cancel_left],
      by simp [map_inv, inv_smul_smul]⟩
  exact ((hC_tot_comp.prod isCompact_univ).image continuous_quot_mk).of_isClosed_subset
    (hK.isClosed.preimage (continuous_furstenbergProj φ)) hsub

/-- Measurability descent along the open quotient `furstenbergMk φ : G × X → FurstenbergBundle X φ`
for a discrete subgroup `Γ₁ ≤ G`. -/
theorem measurable_of_comp_furstenbergMk [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [ContinuousConstSMul H X]
    [MeasurableSpace X] [BorelSpace X]
    {Γ₁ : Subgroup G} (φ : Γ₁ →* H) [DiscreteTopology Γ₁]
    {α : Type*} [MeasurableSpace α] {f : FurstenbergBundle X φ → α}
    (hf : Measurable (f ∘ furstenbergMk φ)) : Measurable f := by
  have hopen := isOpenQuotientMap_furstenbergMk (X := X) φ
  obtain ⟨U, hU_open, h1U, hU_inj⟩ := exists_open_nhds_one_mul_inv_eq_one Γ₁
  have hinj_on : ∀ g : G, Set.InjOn (furstenbergMk (X := X) φ) (((· * g) '' U) ×ˢ Set.univ) := by
    rintro g ⟨_, ξ₁⟩ ⟨⟨x, hx, rfl⟩, _⟩ ⟨_, ξ₂⟩ ⟨⟨y, hy, rfl⟩, _⟩ hxy
    obtain ⟨γ, hγ_g, hγ_s⟩ := (furstenbergMk_eq_iff φ).mp hxy
    have h1 : γ.1 * x = y := mul_right_cancel (by simpa [mul_assoc] using hγ_g)
    have hγ1 : γ = 1 := hU_inj hx hy γ h1
    subst hγ1
    simp only [Subgroup.coe_one, one_mul, map_one, one_smul] at hγ_g hγ_s
    exact Prod.ext hγ_g hγ_s
  obtain ⟨t, ht_cnt, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun g : G ↦ (· * g) '' U) fun g ↦ (Homeomorph.mulRight g).isOpenMap _ hU_open
  intro A hA
  have hA_pre : MeasurableSet (furstenbergMk φ ⁻¹' (f ⁻¹' A)) := hf hA
  have hdecomp : f ⁻¹' A =
      ⋃ g ∈ t, f ⁻¹' A ∩ furstenbergMk φ '' (((· * g) '' U) ×ˢ Set.univ) := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · intro hz
      obtain ⟨⟨g, ξ⟩, rfl⟩ := Quotient.mk_surjective z
      have hg : g ∈ ⋃ u ∈ t, (· * u) '' U := by
        rw [hcover]; exact mem_iUnion.mpr ⟨g, 1, h1U, one_mul g⟩
      simp only [mem_iUnion, exists_prop] at hg
      obtain ⟨u, hut, hgu⟩ := hg
      exact ⟨u, hut, hz, (g, ξ), ⟨hgu, trivial⟩, rfl⟩
    · rintro ⟨_, _, hz, _⟩; exact hz
  rw [hdecomp]
  refine MeasurableSet.biUnion ht_cnt fun g _ ↦ ?_
  let Og : Set (G × X) := ((· * g) '' U) ×ˢ Set.univ
  have hOg_open : IsOpen Og := ((Homeomorph.mulRight g).isOpenMap _ hU_open).prod isOpen_univ
  let Vg : Set (FurstenbergBundle X φ) := furstenbergMk φ '' Og
  have hVg_open : IsOpen Vg := hopen.isOpenMap _ hOg_open
  let e : Og ≃ₜ Vg :=
    { toFun := fun x ↦ ⟨furstenbergMk φ x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext <| by
        let y : Vg := ⟨furstenbergMk φ x.1, x.1, x.2, rfl⟩
        exact hinj_on g y.2.choose_spec.1 x.2 y.2.choose_spec.2
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2
      continuous_toFun := (hopen.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        rw [continuous_def]
        intro W hW
        obtain ⟨W', hW'_open, hWW'⟩ := isOpen_induced_iff.mp hW
        have himg : ((fun y : Vg ↦ (⟨y.2.choose, y.2.choose_spec.1⟩ : Og)) ⁻¹' W) =
            Subtype.val ⁻¹' (furstenbergMk φ '' (Og ∩ W')) := by
          ext ⟨y, hy⟩
          simp only [mem_preimage, ← hWW']
          constructor
          · intro hW''; exact ⟨hy.choose, ⟨hy.choose_spec.1, hW''⟩, hy.choose_spec.2⟩
          · rintro ⟨z, ⟨hzO, hzW⟩, hzy⟩
            have heq := hinj_on g hy.choose_spec.1 hzO (hy.choose_spec.2.trans hzy.symm)
            rwa [heq]
        rw [himg]
        exact (hopen.isOpenMap _ (hOg_open.inter hW'_open)).preimage continuous_subtype_val }
  have hsub_meas : MeasurableSet (e.symm ⁻¹' ((Subtype.val : Og → G × X) ⁻¹'
      (furstenbergMk φ ⁻¹' (f ⁻¹' A)))) :=
    (hA_pre.preimage continuous_subtype_val.measurable).preimage e.symm.continuous.measurable
  have himg_eq : (Subtype.val : Vg → FurstenbergBundle X φ) ''
      (e.symm ⁻¹' ((Subtype.val : Og → G × X) ⁻¹' (furstenbergMk φ ⁻¹' (f ⁻¹' A)))) =
      f ⁻¹' A ∩ Vg := by
    ext z
    constructor
    · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
      have hmem' : f (furstenbergMk φ hy.choose) ∈ A := hmem
      rw [hy.choose_spec.2] at hmem'
      exact ⟨hmem', hy⟩
    · rintro ⟨hzA, hzV⟩
      refine ⟨⟨z, hzV⟩, ?_, rfl⟩
      change f (furstenbergMk φ hzV.choose) ∈ A
      rwa [hzV.choose_spec.2]
  rw [← himg_eq]
  exact hVg_open.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hsub_meas

end FurstenbergTopology

end TwistedBundle

section Examples

private def zPowersOneSubgroup : Subgroup (Multiplicative ℝ) :=
  Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))

private lemma zPowersOneSubgroup_discrete : DiscreteTopology zPowersOneSubgroup := by
  have h1 : IsOpen ({(1 : zPowersOneSubgroup)} : Set zPowersOneSubgroup) := by
    rw [isOpen_induced_iff]
    refine ⟨Multiplicative.toAdd ⁻¹' Ioo (-1 / 2 : ℝ) (1 / 2),
      isOpen_Ioo.preimage continuous_toAdd, ?_⟩
    ext ⟨x, hx⟩
    simp only [mem_preimage, mem_Ioo, mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one]
    constructor
    · rintro ⟨hlo, hhi⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hn : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℝ)) ^ n) = (n : ℝ) := by
        simp [toAdd_zpow]
      rw [hn] at hlo hhi
      have h0 : n = 0 := by
        have h1' : (-1 : ℝ) < (n : ℝ) := by linarith
        have h2' : (n : ℝ) < 1 := by linarith
        have h1i : (-1 : ℤ) < n := by exact_mod_cast h1'
        have h2i : n < (1 : ℤ) := by exact_mod_cast h2'
        omega
      subst h0; simp
    · intro h
      rw [h, toAdd_one]
      norm_num
  have hx_open : ∀ x : zPowersOneSubgroup, IsOpen ({x} : Set zPowersOneSubgroup) := fun x ↦ by
    have heq : ({x} : Set zPowersOneSubgroup) = (x⁻¹ * ·) ⁻¹' {(1 : zPowersOneSubgroup)} := by
      ext y; simp
    rw [heq]
    exact h1.preimage (continuous_const_mul x⁻¹)
  exact discreteTopology_iff_isOpen_singleton.mpr hx_open

private def zPowersParityHom : zPowersOneSubgroup →* Equiv.Perm Bool where
  toFun x := (Equiv.swap false true) ^ Int.floor (Multiplicative.toAdd x.1)
  map_one' := by simp
  map_mul' x y := by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.2
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp y.2
    have hxn : Multiplicative.toAdd x.1 = (n : ℝ) := by simp [← hn, toAdd_zpow]
    have hym : Multiplicative.toAdd y.1 = (m : ℝ) := by simp [← hm, toAdd_zpow]
    have hxy : Multiplicative.toAdd (x * y).1 = ((n + m : ℤ) : ℝ) := by
      simp [Subgroup.coe_mul, toAdd_mul, hxn, hym]
    rw [hxy, hxn, hym, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast, zpow_add]

example :
    let _ : DiscreteTopology zPowersOneSubgroup := zPowersOneSubgroup_discrete
    let _ : ContinuousConstSMul (Equiv.Perm Bool) Bool := ⟨fun _ ↦ continuous_of_discreteTopology⟩
    (furstenbergMk zPowersParityHom (Multiplicative.ofAdd (1 : ℝ), false) =
        furstenbergMk zPowersParityHom (1, true)) ∧
      (furstenbergMk zPowersParityHom (1, false) ≠
        furstenbergMk zPowersParityHom (1, true)) ∧
      T2Space (LeftCosetSpace zPowersOneSubgroup) ∧
      LocallyCompactSpace (LeftCosetSpace zPowersOneSubgroup) ∧
      (∃ σ : LeftCosetSpace zPowersOneSubgroup → Multiplicative ℝ,
        Measurable σ ∧ ∀ x, leftCosetMk zPowersOneSubgroup (σ x) = x) ∧
      T2Space (FurstenbergBundle Bool zPowersParityHom) ∧
      LocallyCompactSpace (FurstenbergBundle Bool zPowersParityHom) ∧
      IsCompact (furstenbergProj (X := Bool) zPowersParityHom ⁻¹'
        (leftCosetMk zPowersOneSubgroup '' (Multiplicative.ofAdd '' Icc (0 : ℝ) 1))) ∧
      Measurable (furstenbergProj (X := Bool) zPowersParityHom) := by
  let _ : DiscreteTopology zPowersOneSubgroup := zPowersOneSubgroup_discrete
  let _ : ContinuousConstSMul (Equiv.Perm Bool) Bool := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have htwist : furstenbergMk zPowersParityHom (Multiplicative.ofAdd (1 : ℝ), false) =
      furstenbergMk zPowersParityHom (1, true) := by
    refine (furstenbergMk_eq_iff zPowersParityHom).mpr
      ⟨⟨Multiplicative.ofAdd (-1 : ℝ), Subgroup.mem_zpowers_iff.mpr ⟨-1, by simp⟩⟩, ?_, ?_⟩
    · change Multiplicative.ofAdd (-1 : ℝ) * Multiplicative.ofAdd (1 : ℝ) = 1
      rw [← ofAdd_add]; simp
    · change ((Equiv.swap false true) ^ Int.floor (Multiplicative.toAdd
          (Multiplicative.ofAdd (-1 : ℝ)))) • false = true
      simp [Int.floor_neg]
  have hneq : furstenbergMk zPowersParityHom (1, false) ≠
      furstenbergMk zPowersParityHom (1, true) := by
    intro h
    obtain ⟨γ, hγ1, hγ2⟩ := (furstenbergMk_eq_iff zPowersParityHom).mp h
    have h1 : γ.1 = 1 := by simpa using hγ1
    have hγone : γ = 1 := Subtype.ext h1
    rw [hγone, map_one, one_smul] at hγ2
    simp at hγ2
  have hK : IsCompact (leftCosetMk zPowersOneSubgroup ''
      (Multiplicative.ofAdd '' Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.image continuous_ofAdd).image (continuous_leftCosetMk zPowersOneSubgroup)
  have hmeas : Measurable (furstenbergProj (X := Bool) zPowersParityHom) :=
    measurable_of_comp_furstenbergMk zPowersParityHom
      ((continuous_furstenbergProj _).comp (continuous_furstenbergMk _)).measurable
  exact ⟨htwist, hneq, t2Space_leftCosetSpace zPowersOneSubgroup,
    locallyCompactSpace_leftCosetSpace zPowersOneSubgroup,
    exists_measurable_section_leftCosetMk zPowersOneSubgroup,
    t2Space_furstenbergBundle zPowersParityHom,
    locallyCompactSpace_furstenbergBundle zPowersParityHom,
    isCompact_preimage_furstenbergProj zPowersParityHom hK, hmeas⟩

end Examples

end PaperLib.Dynamics.Homogeneous
