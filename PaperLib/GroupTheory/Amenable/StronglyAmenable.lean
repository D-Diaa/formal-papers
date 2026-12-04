/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Minimal.EllisSemigroup.Basic
public import PaperLib.Dynamics.Minimal.Gottschalk
public import PaperLib.Dynamics.Minimal.ProximalDistal
public import PaperLib.Topology.Compactification.StoneCechSemigroup
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Nilpotent

import PaperLib.Dynamics.Minimal.EllisSemigroup.AuslanderEllis
import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Topology.UniformSpace.OfCompactT2
import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Strongly Amenable Groups, Minimal Proximal Flows, and Completely Syndetic Return Times

This module develops the theory of strongly amenable discrete groups
(`PaperLib.Group.IsStronglyAmenable`) under standard Lean axioms:

1. **Definition and characterizations**: a discrete group $G : \mathrm{Type}\ u$ is *strongly
   amenable* if every nonempty compact Hausdorff uniform space $X : \mathrm{Type}\ u$ carrying a
   pointwise continuous proximal $G$-action has a $G$-fixed point. Via Birkhoff's minimal-set
   theorem and Stone–Čech quotient reduction, this is equivalent both to every nonempty minimal
   proximal compact Hausdorff flow of $G$ (in any universe $\mathrm{Type}\ v$) being a
   subsingleton, and to the fixed-point property for topological proximality on arbitrary compact
   Hausdorff $G$-spaces.
2. **Algebraic permanence**: finite groups, abelian groups, nilpotent groups, and virtually
   nilpotent groups are strongly amenable; strong amenability is preserved under surjective
   homomorphisms, quotients, and group isomorphisms.
3. **Return times and Stone–Čech dichotomy**: in any minimal proximal compact Hausdorff $G$-flow
   $(X, G)$, return-time sets `MulAction.returnTimes G x₀ U` into nonempty open sets `U` are
   completely syndetic (`Set.IsCompleteSyndeticSet`). Consequently, every non-strongly-amenable
   group admits a countably infinite sequence of pairwise disjoint completely syndetic subsets and
   infinitely many minimal closed right ideals in `StoneCech G`.
4. **Separation witnesses**: `FreeGroup (Fin 2)` is shown not to be strongly amenable via its
   proximal fixed-point-free Möbius action on `OnePoint ℝ`.

## Main definitions

- `PaperLib.Group.IsStronglyAmenable`, `PaperLib.Group.isStronglyAmenable_def`,
  `PaperLib.Group.isStronglyAmenable_iff`,
  `PaperLib.Group.isStronglyAmenable_iff_forall_isMinimal_isProximal`,
  `PaperLib.Group.isStronglyAmenable_iff_forall_compact_t2_proximal`,
  `PaperLib.Group.IsStronglyAmenable.subsingleton_of_isMinimal_isProximal`,
  `PaperLib.Group.IsStronglyAmenable.exists_fixedPoint_of_isProximal`.

## Main results

- `PaperLib.Group.IsStronglyAmenable.of_commGroup`, `PaperLib.Group.IsStronglyAmenable.of_finite`,
  `PaperLib.Group.IsStronglyAmenable.of_surjective`, `PaperLib.Group.IsStronglyAmenable.quotient`,
  `PaperLib.Group.isStronglyAmenable_congr`, `PaperLib.Group.IsStronglyAmenable.of_isNilpotent`,
  `PaperLib.Group.IsStronglyAmenable.of_isVirtuallyNilpotent`.
- `PaperLib.MulAction.exists_ellisSemigroup_eq_of_isProximalAction`,
  `PaperLib.MulAction.isCompleteSyndeticSet_returnTimes_of_isMinimal_isProximal`,
  `PaperLib.Group.exists_disjoint_completeSyndeticSet_of_not_isStronglyAmenable`,
  `PaperLib.Group.exists_infinite_isMinimalClosedRightIdeal_of_not_isStronglyAmenable`.
- `PaperLib.Group.not_isStronglyAmenable_freeGroup_fin_two`.

## References

- S. Glasner, *Proximal Flows*, Lecture Notes in Mathematics, vol. 517, Springer-Verlag, Berlin,
  1976, doi:10.1007/bfb0080139.
- A. L. T. Paterson, *Amenability*, Mathematical Surveys and Monographs, vol. 29, American
  Mathematical Society, Providence, RI, 1988, doi:10.1090/surv/029.
-/

public section

open Filter Function Set Topology TopologicalSpace UniformSpace
open scoped Pointwise Uniformity StoneCechSemigroup

namespace PaperLib

namespace Group

universe u v

/-! ### 1. Definition, Quotient Reduction, and Characterizations -/

section DefAndChar

/-- A discrete group `G : Type u` is *strongly amenable* if every nonempty compact Hausdorff uniform
space `X : Type u` equipped with a pointwise continuous proximal `G`-action admits a `G`-fixed
point. -/
@[expose]
def IsStronglyAmenable (G : Type u) [_root_.Group G] : Prop :=
  ∀ (X : Type u) [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MulAction G X] [ContinuousConstSMul G X] [_root_.MulAction.IsProximalAction G X],
    ∃ x : X, ∀ g : G, g • x = x

/-- Definitional unfolding of `PaperLib.Group.IsStronglyAmenable`. -/
theorem isStronglyAmenable_def (G : Type u) [_root_.Group G] :
    IsStronglyAmenable G =
      ∀ (X : Type u) [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MulAction G X] [ContinuousConstSMul G X] [_root_.MulAction.IsProximalAction G X],
        ∃ x : X, ∀ g : G, g • x = x := rfl

/-- Characterization of `PaperLib.Group.IsStronglyAmenable`. -/
theorem isStronglyAmenable_iff {G : Type u} [_root_.Group G] :
    IsStronglyAmenable G ↔
      ∀ (X : Type u) [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MulAction G X] [ContinuousConstSMul G X] [_root_.MulAction.IsProximalAction G X],
        ∃ x : X, ∀ g : G, g • x = x := Iff.rfl

private lemma isProximalAction_subMulAction {G X : Type*} [Monoid G] [UniformSpace X]
    [CompactSpace X] [MulAction G X] [_root_.MulAction.IsProximalAction G X]
    (K : SubMulAction G X) (hKcl : IsClosed (K : Set X)) :
    _root_.MulAction.IsProximalAction G K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKcl.isCompact
  refine ⟨fun x y ↦ _root_.MulAction.proximal_iff_exists_mem_closure_orbit_diagonal.mpr ?_⟩
  obtain ⟨z, hz⟩ := _root_.MulAction.proximal_iff_exists_mem_closure_orbit_diagonal.mp
    (_root_.MulAction.IsProximalAction.proximal (M := G) (x : X) (y : X))
  have horb_sub : _root_.MulAction.orbit G ((x : X), (y : X)) ⊆ (K : Set X) ×ˢ (K : Set X) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨K.smul_mem g x.2, K.smul_mem g y.2⟩
  have hzK : (z, z) ∈ (K : Set X) ×ˢ (K : Set X) :=
    closure_minimal horb_sub (hKcl.prod hKcl) hz
  refine ⟨⟨z, hzK.1⟩, ?_⟩
  let emb : ↥K × ↥K → X × X := Prod.map Subtype.val Subtype.val
  have hemb_ind : IsInducing emb := IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
  have himg : emb '' _root_.MulAction.orbit G ((x, y) : ↥K × ↥K) =
      _root_.MulAction.orbit G ((x : X), (y : X)) := by
    ext p
    simp only [Set.mem_image, _root_.MulAction.mem_orbit_iff, emb]
    exact ⟨fun ⟨q, ⟨g, hgq⟩, hqp⟩ ↦ ⟨g, hqp ▸ congrArg emb hgq⟩,
      fun ⟨g, hg⟩ ↦ ⟨g • (x, y), ⟨g, rfl⟩, hg⟩⟩
  rw [hemb_ind.closure_eq_preimage_closure_image, Set.mem_preimage, himg]
  exact hz

private lemma subsingleton_of_isMinimal_of_fixed {G X : Type*} [_root_.Group G] [TopologicalSpace X]
    [T2Space X] [MulAction G X] [_root_.MulAction.IsMinimal G X] (x₀ : X)
    (hfix : ∀ g : G, g • x₀ = x₀) : Subsingleton X := by
  have horb : _root_.MulAction.orbit G x₀ = {x₀} := by
    ext y
    simp only [_root_.MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ hfix g, fun hy ↦ ⟨1, by simp [hy]⟩⟩
  have hdense : ({x₀} : Set X) = Set.univ := by
    rw [← isClosed_singleton.closure_eq, ← horb]
    exact (_root_.MulAction.dense_orbit G x₀).closure_eq
  exact ⟨fun a b ↦ by
    have ha : a ∈ ({x₀} : Set X) := hdense ▸ Set.mem_univ a
    have hb : b ∈ ({x₀} : Set X) := hdense ▸ Set.mem_univ b
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]⟩

private lemma exists_fixedPoint_of_subsingleton_isMinimal_isProximal {G : Type*} {X : Type*}
    [_root_.Group G] [UniformSpace X] [CompactSpace X] [Nonempty X]
    [MulAction G X] [ContinuousConstSMul G X]
    (hmin : ∀ (K : SubMulAction G X), IsClosed (K : Set X) → Nonempty K →
      _root_.MulAction.IsMinimal G K → Subsingleton K) :
    ∃ x : X, ∀ g : G, g • x = x := by
  obtain ⟨Kset, hK⟩ := _root_.MulAction.exists_isMinimalSet_univ G X
  let K : SubMulAction G X := ⟨Kset, fun g _ hx ↦ hK.smul_mem g hx⟩
  have : Nonempty K := hK.nonempty.to_subtype
  have hKcl : IsClosed (K : Set X) := hK.isClosed
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKcl.isCompact
  have hKmin : _root_.MulAction.IsMinimal G K := by
    refine ⟨fun x ↦ dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun y ↦ ?_)⟩
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    have himg : (Subtype.val : ↥K → X) '' _root_.MulAction.orbit G x =
        _root_.MulAction.orbit G (x : X) := by
      ext z
      simp only [Set.mem_image, _root_.MulAction.mem_orbit_iff]
      exact ⟨fun ⟨w, ⟨g, hg⟩, hw⟩ ↦ ⟨g, hw ▸ congrArg Subtype.val hg⟩,
        fun ⟨g, hg⟩ ↦ ⟨g • x, ⟨g, rfl⟩, hg⟩⟩
    exact (himg ▸ hK.closure_orbit_eq x.2).symm ▸ y.2
  have hsub : Subsingleton K := hmin K hKcl ‹Nonempty K› hKmin
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty K›
  exact ⟨x, fun g ↦ congrArg Subtype.val (hsub.elim (g • ⟨x, hx⟩) ⟨x, hx⟩)⟩

private theorem isStronglyAmenable_equiv_minimal_same_univ {G : Type u} [_root_.Group G] :
    IsStronglyAmenable G ↔
      ∀ (X : Type u) [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MulAction G X] [ContinuousConstSMul G X] [_root_.MulAction.IsMinimal G X]
        [_root_.MulAction.IsProximalAction G X], Subsingleton X := by
  constructor
  · intro hSA X _ _ _ _ _ _ _ _
    obtain ⟨x, hx⟩ := hSA X
    exact subsingleton_of_isMinimal_of_fixed x hx
  · intro hmin X _ _ _ _ _ _ _
    refine exists_fixedPoint_of_subsingleton_isMinimal_isProximal fun K hKcl _ _ ↦ ?_
    have : CompactSpace K := isCompact_iff_compactSpace.mp hKcl.isCompact
    have : _root_.MulAction.IsProximalAction G K := isProximalAction_subMulAction K hKcl
    exact hmin K

/-- Every nonempty minimal proximal compact Hausdorff uniform `G`-flow in any universe `Type v` is
a subsingleton whenever `G : Type u` is strongly amenable. -/
theorem IsStronglyAmenable.subsingleton_of_isMinimal_isProximal {G : Type u} [_root_.Group G]
    (hSA : IsStronglyAmenable G) (X : Type v) [UniformSpace X] [CompactSpace X] [T2Space X]
    [Nonempty X] [MulAction G X] [ContinuousConstSMul G X] [_root_.MulAction.IsMinimal G X]
    [_root_.MulAction.IsProximalAction G X] : Subsingleton X := by
  -- Step 1: Extend the orbit map `g ↦ g • x₀` to a continuous surjection `StoneCech G → X`.
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let f : G → X := fun g ↦ g • x₀
  let F : StoneCech G → X := stoneCechExtend (continuous_of_discreteTopology (f := f))
  have hF_cont : Continuous F := continuous_stoneCechExtend continuous_of_discreteTopology
  have hF_eval : ∀ g : G, F (stoneCechUnit g) = f g :=
    congrFun (stoneCechExtend_extends (continuous_of_discreteTopology (f := f)))
  have hF_surj : Surjective F := by
    have hcl : IsClosed (Set.range F) := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image hF_cont).isClosed
    have horb : _root_.MulAction.orbit G x₀ ⊆ Set.range F := by
      rintro _ ⟨g, rfl⟩
      exact ⟨stoneCechUnit g, hF_eval g⟩
    have huniv : Set.range F = Set.univ :=
      Set.Subset.antisymm (Set.subset_univ _)
        ((_root_.MulAction.dense_orbit G x₀).closure_eq ▸ closure_minimal horb hcl)
    exact Set.range_eq_univ.mp huniv
  have hF_eqv : ∀ (g : G) (p : StoneCech G), F (stoneCechUnit g * p) = g • F p := fun g p ↦ by
    have h₁ : Continuous (fun z : StoneCech G ↦ F (stoneCechUnit g * z)) :=
      hF_cont.comp (StoneCech.continuous_stoneCechUnit_mul g)
    have h₂ : Continuous (fun z : StoneCech G ↦ g • F z) :=
      (continuous_const_smul g).comp hF_cont
    refine congrFun (stoneCech_hom_ext h₁ h₂ (funext fun h ↦ ?_)) p
    dsimp only [Function.comp_apply]
    rw [← StoneCech.stoneCechUnit_mul, hF_eval, hF_eval]
    simp [f, mul_smul]
  -- Step 2: Form the `Type u` compact Hausdorff quotient `Q = StoneCech G ⧸ ker F ≃ₜ X`.
  let s : Setoid (StoneCech G) := Setoid.ker F
  let Q : Type u := Quotient s
  have : CompactSpace Q := Quotient.compactSpace
  have : Nonempty Q := ⟨Quotient.mk s 1⟩
  let qbar : Q → X := Quotient.lift F fun _ _ h ↦ h
  have hqbar_bij : Bijective qbar :=
    ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun _ _ h ↦ Quotient.sound h) hab,
      fun x ↦ let ⟨p, hp⟩ := hF_surj x; ⟨Quotient.mk s p, hp⟩⟩
  have hqbar_cont : Continuous qbar := hF_cont.quotient_liftOn' fun _ _ h ↦ h
  have : T2Space Q := ⟨fun {a b} hab ↦ by
    obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ :=
      t2_separation (mt (fun h ↦ hqbar_bij.1 h) hab)
    exact ⟨qbar ⁻¹' U, qbar ⁻¹' V, hUo.preimage hqbar_cont, hVo.preimage hqbar_cont,
      haU, hbV, hUV.preimage _⟩⟩
  let e : Q ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective qbar hqbar_bij)
    hqbar_cont
  -- Step 3: Transport the continuous minimal proximal `G`-action to `Q` and apply `hSA`.
  let _ : MulAction G Q :=
    { smul := fun g q ↦ Quotient.liftOn q (fun p ↦ Quotient.mk s (stoneCechUnit g * p))
        fun a b hab ↦ Quotient.sound (by
          change F (stoneCechUnit g * a) = F (stoneCechUnit g * b)
          rw [hF_eqv, hF_eqv, hab])
      one_smul := fun q ↦ Quotient.inductionOn q fun p ↦ by
        change Quotient.mk s (stoneCechUnit 1 * p) = Quotient.mk s p
        rw [StoneCech.stoneCechUnit_one, one_mul]
      mul_smul := fun g h q ↦ Quotient.inductionOn q fun p ↦ by
        change Quotient.mk s (stoneCechUnit (g * h) * p) =
          Quotient.mk s (stoneCechUnit g * (stoneCechUnit h * p))
        rw [StoneCech.stoneCechUnit_mul, mul_assoc] }
  have he_smul : ∀ (g : G) (q : Q), e (g • q) = g • e q := fun g q ↦
    Quotient.inductionOn q fun p ↦ by
      change qbar (Quotient.mk s (stoneCechUnit g * p)) = g • qbar (Quotient.mk s p)
      exact hF_eqv g p
  have : ContinuousConstSMul G Q :=
    ⟨fun g ↦ (e.symm.continuous.comp ((continuous_const_smul g).comp e.continuous)).congr
      fun q ↦ by simp [← he_smul g q]⟩
  have : _root_.MulAction.IsMinimal G Q := ⟨fun q ↦ by
    have horb : _root_.MulAction.orbit G q = e.symm '' _root_.MulAction.orbit G (e q) := by
      ext r
      simp only [_root_.MulAction.mem_orbit_iff, Set.mem_image]
      exact ⟨fun ⟨g, hg⟩ ↦ ⟨g • e q, ⟨g, rfl⟩, e.symm_apply_eq.mpr (hg ▸ (he_smul g q).symm)⟩,
        fun ⟨_, ⟨g, rfl⟩, hgr⟩ ↦ ⟨g, by rwa [← he_smul g q, e.symm_apply_apply] at hgr⟩⟩
    rw [dense_iff_closure_eq, horb, ← e.symm.image_closure, (_root_.MulAction.dense_orbit G
      (e q)).closure_eq, Set.image_univ, e.symm.surjective.range_eq]⟩
  let _ : UniformSpace Q := uniformSpaceOfCompactR1
  have : _root_.MulAction.IsProximalAction G Q := ⟨fun q₁ q₂ ↦
    _root_.MulAction.proximal_iff_exists_mem_closure_orbit_diagonal.mpr <| by
      obtain ⟨z, hz⟩ := _root_.MulAction.proximal_iff_exists_mem_closure_orbit_diagonal.mp
        (_root_.MulAction.IsProximalAction.proximal (M := G) (e q₁) (e q₂))
      let e₂ : Q × Q ≃ₜ X × X := e.prodCongr e
      have horb : e₂ '' _root_.MulAction.orbit G (q₁, q₂) =
          _root_.MulAction.orbit G (e q₁, e q₂) := by
        ext p
        simp only [Set.mem_image, _root_.MulAction.mem_orbit_iff, e₂, Homeomorph.coe_prodCongr]
        exact ⟨fun ⟨_, ⟨g, rfl⟩, hgp⟩ ↦
            ⟨g, hgp ▸ Prod.ext (he_smul g q₁).symm (he_smul g q₂).symm⟩,
          fun ⟨g, hg⟩ ↦
            ⟨g • (q₁, q₂), ⟨g, rfl⟩, hg ▸ Prod.ext (he_smul g q₁) (he_smul g q₂)⟩⟩
      refine ⟨e.symm z, ?_⟩
      have hmem : e₂ (e.symm z, e.symm z) ∈
          closure (_root_.MulAction.orbit G (e q₁, e q₂)) := by
        simpa [e₂] using hz
      rw [← horb, ← e₂.image_closure] at hmem
      rcases hmem with ⟨w, hw, hwe⟩
      exact e₂.injective hwe ▸ hw⟩
  have hsubQ : Subsingleton Q := (isStronglyAmenable_equiv_minimal_same_univ.mp hSA) Q
  exact e.symm.injective.subsingleton

/-- Every nonempty compact Hausdorff uniform `G`-flow in any universe `Type v` with a proximal
`G`-action admits a `G`-fixed point whenever `G : Type u` is strongly amenable. -/
theorem IsStronglyAmenable.exists_fixedPoint_of_isProximal {G : Type u} [_root_.Group G]
    (hSA : IsStronglyAmenable G) (X : Type v) [UniformSpace X] [CompactSpace X] [T2Space X]
    [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [_root_.MulAction.IsProximalAction G X] :
    ∃ x : X, ∀ g : G, g • x = x :=
  exists_fixedPoint_of_subsingleton_isMinimal_isProximal fun K hKcl _ _ ↦ by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hKcl.isCompact
    have : _root_.MulAction.IsProximalAction G K := isProximalAction_subMulAction K hKcl
    exact hSA.subsingleton_of_isMinimal_isProximal K

/-- Strong amenability is equivalent to requiring every nonempty minimal proximal compact Hausdorff
uniform `G`-flow in `Type u` to be a subsingleton. -/
theorem isStronglyAmenable_iff_forall_isMinimal_isProximal {G : Type u} [_root_.Group G] :
    IsStronglyAmenable G ↔
      ∀ (X : Type u) [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MulAction G X] [ContinuousConstSMul G X] [_root_.MulAction.IsMinimal G X]
        [_root_.MulAction.IsProximalAction G X], Subsingleton X :=
  isStronglyAmenable_equiv_minimal_same_univ

/-- Topological characterization of strong amenability on compact Hausdorff `G`-spaces without an
explicit `UniformSpace` instance, using diagonal orbit-closure proximality. -/
theorem isStronglyAmenable_iff_forall_compact_t2_proximal {G : Type u} [_root_.Group G] :
    IsStronglyAmenable G ↔
      ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MulAction G X] [ContinuousConstSMul G X],
        (∀ x y : X, ∃ z : X, (z, z) ∈ closure (_root_.MulAction.orbit G (x, y))) →
        ∃ x : X, ∀ g : G, g • x = x := by
  constructor
  · intro hSA X _ _ _ _ _ _ hprox
    let _ : UniformSpace X := uniformSpaceOfCompactR1
    have : _root_.MulAction.IsProximalAction G X :=
      ⟨fun x y ↦ _root_.MulAction.proximal_iff_exists_mem_closure_orbit_diagonal.mpr (hprox x y)⟩
    exact hSA X
  · intro htop X _ _ _ _ _ _ hprox
    exact htop X fun x y ↦
      _root_.MulAction.proximal_iff_exists_mem_closure_orbit_diagonal.mp (hprox.proximal x y)

end DefAndChar

/-! ### 2. Algebraic Permanence of Strong Amenability -/

section Permanence

private lemma isMinimalSet_fixedSet_of_mem_center {G X : Type*} [_root_.Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [_root_.MulAction.IsMinimal G X] [_root_.MulAction.IsProximalAction G X] {z : G}
    (hz : z ∈ Subgroup.center G) : ∀ x : X, z • x = x := by
  have hcomm : ∀ g : G, g * z = z * g := fun g ↦ Subgroup.mem_center_iff.mp hz g
  have hex_fix : ∃ w : X, z • w = w := by
    obtain ⟨w₀⟩ := ‹Nonempty X›
    obtain ⟨w, hw⟩ := _root_.MulAction.proximal_iff_exists_mem_closure_orbit_diagonal.mp
      (_root_.MulAction.IsProximalAction.proximal (M := G) w₀ (z • w₀))
    let S : Set (X × X) := {p : X × X | z • p.1 = p.2}
    have hS_cl : IsClosed S :=
      isClosed_eq ((continuous_const_smul z).comp continuous_fst) continuous_snd
    have horb_sub : _root_.MulAction.orbit G (w₀, z • w₀) ⊆ S := by
      rintro _ ⟨g, rfl⟩
      change z • (g • w₀) = g • (z • w₀)
      rw [← mul_smul, ← hcomm g, mul_smul]
    exact ⟨w, closure_minimal horb_sub hS_cl hw⟩
  let F : Set X := {x : X | z • x = x}
  have hFne : F.Nonempty := hex_fix
  have hFcl : IsClosed F := isClosed_eq (continuous_const_smul z) continuous_id
  have hFinv : ∀ g : G, g • F ⊆ F := by
    rintro g _ ⟨x, hx, rfl⟩
    change z • (g • x) = g • x
    rw [← mul_smul, ← hcomm g, mul_smul, hx]
  have hFuniv : F = Set.univ :=
    (_root_.MulAction.isMinimalSet_univ_iff.mpr ⟨‹Nonempty X›, ‹_›⟩).eq_of_subset
      (Set.subset_univ _) hFne hFcl hFinv
  intro x
  change x ∈ F
  exact hFuniv.symm ▸ Set.mem_univ x

private lemma subsingleton_of_finite_isProximal {G X : Type*} [_root_.Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [_root_.MulAction.IsProximalAction G X]
    [Finite X] : Subsingleton X := by
  have : DiscreteTopology X := Finite.instDiscreteTopology
  have hdiag_mem : Set.diagonal X ∈ 𝓤 X := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    exact (isOpen_discrete (Set.diagonal X)).mem_nhdsSet.mpr Set.Subset.rfl
  exact ⟨fun x y ↦ by
    obtain ⟨g, hg⟩ :=
      (_root_.MulAction.IsProximalAction.proximal (M := G) x y) (Set.diagonal X) hdiag_mem
    exact (smul_left_cancel_iff g).mp hg⟩

private lemma subsingleton_of_quotient_isStronglyAmenable {G : Type*} {X : Type v} [_root_.Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
    [ContinuousConstSMul G X] [_root_.MulAction.IsMinimal G X]
    [_root_.MulAction.IsProximalAction G X] (N : Subgroup G) [N.Normal]
    (hN : ∀ n ∈ N, ∀ x : X, n • x = x) (hQ : IsStronglyAmenable (G ⧸ N)) :
    Subsingleton X := by
  let Q := G ⧸ N
  let _ : MulAction Q X :=
    { smul := fun q x ↦ Quotient.liftOn q (fun g ↦ g • x) fun a b hab ↦ by
        have hmem : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.mp hab
        calc a • x = a • ((a⁻¹ * b) • x) := by rw [hN _ hmem x]
          _ = (a * (a⁻¹ * b)) • x := (mul_smul a (a⁻¹ * b) x).symm
          _ = b • x := by simp
      one_smul := fun x ↦ one_smul G x
      mul_smul := fun q₁ q₂ x ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦ mul_smul a b x }
  have : ContinuousConstSMul Q X :=
    ⟨fun q ↦ Quotient.inductionOn q fun g ↦ continuous_const_smul g⟩
  have : _root_.MulAction.IsMinimal Q X := ⟨fun x ↦ by
    have heq : Set.range (fun q : Q ↦ q • x) = Set.range (fun g : G ↦ g • x) := by
      ext y
      simp only [Set.mem_range]
      exact ⟨fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun g hg ↦ ⟨g, hg⟩) hq,
        fun ⟨g, hg⟩ ↦ ⟨QuotientGroup.mk g, hg⟩⟩
    change DenseRange (fun q : Q ↦ q • x)
    rw [denseRange_iff_closure_range, heq]
    exact (_root_.MulAction.dense_orbit G x).closure_eq⟩
  have : _root_.MulAction.IsProximalAction Q X := ⟨fun x y V hV ↦ by
    obtain ⟨g, hg⟩ := _root_.MulAction.IsProximalAction.proximal (M := G) x y V hV
    exact ⟨QuotientGroup.mk g, hg⟩⟩
  exact hQ.subsingleton_of_isMinimal_isProximal X

/-- Every commutative group is strongly amenable. -/
theorem IsStronglyAmenable.of_commGroup {G : Type u} [CommGroup G] : IsStronglyAmenable G :=
  isStronglyAmenable_iff_forall_isMinimal_isProximal.mpr fun X _ _ _ _ _ _ _ _ ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hfix : ∀ (g : G) (x : X), g • x = x := fun g x ↦
      isMinimalSet_fixedSet_of_mem_center (Subgroup.center_eq_top (G := G) ▸ Subgroup.mem_top g) x
    exact subsingleton_of_isMinimal_of_fixed x₀ fun g ↦ hfix g x₀

/-- Every finite group is strongly amenable. -/
theorem IsStronglyAmenable.of_finite {G : Type u} [_root_.Group G] [Finite G] :
    IsStronglyAmenable G :=
  isStronglyAmenable_iff_forall_isMinimal_isProximal.mpr fun X _ _ _ _ _ _ _ _ ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hfin_orb : (_root_.MulAction.orbit G x₀).Finite := Set.finite_range _
    have huniv : _root_.MulAction.orbit G x₀ = Set.univ :=
      hfin_orb.isClosed.closure_eq.symm.trans (_root_.MulAction.dense_orbit G x₀).closure_eq
    have : Finite X := by
      rw [← Set.finite_univ_iff, ← huniv]
      exact hfin_orb
    exact subsingleton_of_finite_isProximal (G := G)

/-- Surjective group homomorphisms preserve strong amenability. -/
theorem IsStronglyAmenable.of_surjective {G : Type u} {H : Type v} [_root_.Group G] [_root_.Group H]
    (hSA : IsStronglyAmenable G) (φ : G →* H) (hφ : Surjective φ) :
    IsStronglyAmenable H :=
  isStronglyAmenable_iff_forall_isMinimal_isProximal.mpr fun X _ _ _ _ _ _ hmin hprox ↦ by
    let _ : MulAction G X := MulAction.compHom X φ
    have : ContinuousConstSMul G X := ⟨fun g ↦ continuous_const_smul (φ g)⟩
    have : _root_.MulAction.IsMinimal G X := ⟨fun x ↦ by
      have heq : Set.range (fun g : G ↦ g • x) = Set.range (fun h : H ↦ h • x) := by
        ext y
        simp only [Set.mem_range]
        exact ⟨fun ⟨g, hg⟩ ↦ ⟨φ g, hg⟩,
          fun ⟨h, hh⟩ ↦ let ⟨g, hg⟩ := hφ h; ⟨g, by change φ g • x = y; rwa [hg]⟩⟩
      change DenseRange (fun g : G ↦ g • x)
      rw [denseRange_iff_closure_range, heq]
      exact (_root_.MulAction.dense_orbit H x).closure_eq⟩
    have : _root_.MulAction.IsProximalAction G X := ⟨fun x y V hV ↦ by
      obtain ⟨h, hh⟩ := hprox.proximal x y V hV
      obtain ⟨g, rfl⟩ := hφ h
      exact ⟨g, hh⟩⟩
    exact hSA.subsingleton_of_isMinimal_isProximal X

/-- Every quotient of a strongly amenable group by a normal subgroup is strongly amenable. -/
theorem IsStronglyAmenable.quotient {G : Type u} [_root_.Group G] (hSA : IsStronglyAmenable G)
    (N : Subgroup G) [N.Normal] : IsStronglyAmenable (G ⧸ N) :=
  hSA.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Strong amenability is invariant under group isomorphism. -/
theorem isStronglyAmenable_congr {G : Type u} {H : Type v} [_root_.Group G] [_root_.Group H]
    (e : G ≃* H) : IsStronglyAmenable G ↔ IsStronglyAmenable H :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

private lemma isStronglyAmenable_of_upperCentralSeries_eq_top {n : ℕ} :
    ∀ {G : Type u} [_root_.Group G], Subgroup.upperCentralSeries G n = ⊤ →
      IsStronglyAmenable G := by
  induction n with
  | zero =>
    intro G _ h0
    have hbot : (⊤ : Subgroup G) = ⊥ := by rw [← h0, Subgroup.upperCentralSeries_zero]
    have : Subsingleton G := ⟨fun a b ↦
      (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top a)).trans
        (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top b)).symm⟩
    exact IsStronglyAmenable.of_finite
  | succ k ih =>
    intro G _ hk
    refine isStronglyAmenable_iff_forall_isMinimal_isProximal.mpr fun X _ _ _ _ _ _ _ _ ↦ ?_
    have hZ : ∀ z ∈ Subgroup.center G, ∀ x : X, z • x = x :=
      fun z hz x ↦ isMinimalSet_fixedSet_of_mem_center hz x
    have hupper : Subgroup.upperCentralSeries (G ⧸ Subgroup.center G) k = ⊤ := by
      apply Subgroup.comap_injective (QuotientGroup.mk'_surjective (Subgroup.center G))
      rw [Subgroup.comap_upperCentralSeries_quotient_center, Subgroup.comap_top]
      exact hk
    exact subsingleton_of_quotient_isStronglyAmenable (Subgroup.center G) hZ (ih hupper)

/-- Every nilpotent group is strongly amenable. -/
theorem IsStronglyAmenable.of_isNilpotent {G : Type u} [_root_.Group G]
    [_root_.Group.IsNilpotent G] : IsStronglyAmenable G := by
  obtain ⟨n, hn⟩ := ‹_root_.Group.IsNilpotent G›
  exact isStronglyAmenable_of_upperCentralSeries_eq_top hn

private lemma isProximalAction_of_finiteIndex {G X : Type*} [_root_.Group G] [UniformSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [_root_.MulAction.IsProximalAction G X] (K : Subgroup G) [K.FiniteIndex] :
    @_root_.MulAction.IsProximalAction K X _ (_root_.MulAction.compHom X K.subtype).toSMul := by
  classical
  let _ : MulAction K X := _root_.MulAction.compHom X K.subtype
  refine ⟨fun x y ↦ _root_.MulAction.proximal_iff_exists_mem_closure_orbit_diagonal.mpr ?_⟩
  have : Fintype (G ⧸ K) := Subgroup.fintypeQuotientOfFiniteIndex
  let R : Finset G := Finset.univ.image (Quotient.out : G ⧸ K → G)
  have hRcov : (⋃ r ∈ R, (r : G) • (K : Set G)) = Set.univ := by
    refine Set.eq_univ_of_forall fun g ↦ ?_
    refine Set.mem_iUnion₂.mpr ⟨(QuotientGroup.mk g : G ⧸ K).out,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hq : QuotientGroup.mk (QuotientGroup.mk g : G ⧸ K).out = (QuotientGroup.mk g : G ⧸ K) :=
      QuotientGroup.out_eq' _
    have hk : ((QuotientGroup.mk g : G ⧸ K).out)⁻¹ * g ∈ K :=
      QuotientGroup.eq.mp hq
    exact ⟨((QuotientGroup.mk g : G ⧸ K).out)⁻¹ * g, hk, by simp⟩
  obtain ⟨z, hz⟩ := _root_.MulAction.proximal_iff_exists_mem_closure_orbit_diagonal.mp
    (_root_.MulAction.IsProximalAction.proximal (M := G) x y)
  have horb_eq : _root_.MulAction.orbit G (x, y) =
      ⋃ r ∈ (R : Set G), (r • ·) '' _root_.MulAction.orbit K (x, y) := by
    ext p
    simp only [_root_.MulAction.mem_orbit_iff, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨g, rfl⟩
      have hg : g ∈ ⋃ r ∈ R, (r : G) • (K : Set G) := hRcov.symm ▸ Set.mem_univ g
      rcases Set.mem_iUnion₂.mp hg with ⟨r, hrR, k, hkK, rfl⟩
      exact ⟨r, hrR, (⟨k, hkK⟩ : K) • (x, y), ⟨⟨k, hkK⟩, rfl⟩, (mul_smul r k (x, y)).symm⟩
    · rintro ⟨r, _, q, ⟨k, rfl⟩, rfl⟩
      exact ⟨r * k, mul_smul r k (x, y)⟩
  have hcl_eq : closure (_root_.MulAction.orbit G (x, y)) =
      ⋃ r ∈ (R : Set G), (r • ·) '' closure (_root_.MulAction.orbit K (x, y)) := by
    rw [horb_eq, R.finite_toSet.closure_biUnion]
    refine Set.iUnion₂_congr fun r _ ↦ ?_
    let hr : (X × X) ≃ₜ (X × X) :=
      { toFun := (r • ·)
        invFun := (r⁻¹ • ·)
        left_inv := inv_smul_smul r
        right_inv := smul_inv_smul r
        continuous_toFun := continuous_const_smul r
        continuous_invFun := continuous_const_smul r⁻¹ }
    exact hr.image_closure _ |>.symm
  rw [hcl_eq] at hz
  rcases Set.mem_iUnion₂.mp hz with ⟨r, _, p, hpK, hpz⟩
  refine ⟨r⁻¹ • z, ?_⟩
  have heq : p = (r⁻¹ • z, r⁻¹ • z) := by
    have hinv : r⁻¹ • (r • p) = r⁻¹ • (z, z) := congrArg (r⁻¹ • ·) hpz
    simpa [inv_smul_smul] using hinv
  exact heq ▸ hpK

/-- Every virtually nilpotent group is strongly amenable. -/
theorem IsStronglyAmenable.of_isVirtuallyNilpotent {G : Type u} [_root_.Group G]
    (hG : _root_.Group.IsVirtuallyNilpotent G) : IsStronglyAmenable G := by
  -- Step 1: Pass to the normal core `K` of a finite-index nilpotent subgroup `N`.
  obtain ⟨N, hNnil, hNfi⟩ := hG
  let K := N.normalCore
  have : K.Normal := Subgroup.normalCore_normal N
  have : K.FiniteIndex := Subgroup.finiteIndex_normalCore N
  let eK : (K.subgroupOf N) ≃* K :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, N.normalCore_le hx⟩, hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hKnil : _root_.Group.IsNilpotent K := (_root_.Group.isNilpotent_congr eK).mp inferInstance
  have hKSA : IsStronglyAmenable K := IsStronglyAmenable.of_isNilpotent
  -- Step 2: Show the closed `G`-invariant set of `K`-fixed points is nonempty, hence all of `X`.
  refine isStronglyAmenable_iff_forall_isMinimal_isProximal.mpr fun X _ _ _ _ _ _ hmin hprox ↦ ?_
  let F : Set X := {x : X | ∀ k ∈ K, k • x = x}
  have hFne : F.Nonempty := by
    let _ : MulAction K X := _root_.MulAction.compHom X K.subtype
    have : ContinuousConstSMul K X := ⟨fun k ↦ continuous_const_smul (k : G)⟩
    have : _root_.MulAction.IsProximalAction K X := isProximalAction_of_finiteIndex K
    obtain ⟨x, hx⟩ := hKSA.exists_fixedPoint_of_isProximal X
    exact ⟨x, fun k hk ↦ hx ⟨k, hk⟩⟩
  have hFcl : IsClosed F := by
    have heq : F = ⋂ k : K, {x : X | (k : G) • x = x} := by
      ext x
      simp [F]
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_eq (continuous_const_smul (k : G)) continuous_id
  have hFinv : ∀ g : G, g • F ⊆ F := by
    rintro g _ ⟨x, hx, rfl⟩ k hk
    have hconj : g⁻¹ * k * g ∈ K := Subgroup.Normal.conj_mem' ‹_› k hk g
    calc k • (g • x) = g • ((g⁻¹ * k * g) • x) := by simp [mul_smul]
      _ = g • x := by rw [hx _ hconj]
  have hFuniv : F = Set.univ :=
    (_root_.MulAction.isMinimalSet_univ_iff.mpr ⟨‹Nonempty X›, hmin⟩).eq_of_subset
      (Set.subset_univ _) hFne hFcl hFinv
  have hKfix : ∀ k ∈ K, ∀ x : X, k • x = x := fun k hk x ↦
    (show x ∈ F from hFuniv.symm ▸ Set.mem_univ x) k hk
  -- Step 3: Factor the action through the finite quotient `G ⧸ K`.
  have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  exact subsingleton_of_quotient_isStronglyAmenable K hKfix IsStronglyAmenable.of_finite

end Permanence

end Group

/-! ### 3. Minimal Proximal Return Times and Stone–Čech Ideal Dichotomy -/

namespace MulAction

section ReturnTimesCS

/-- In any proximal compact Hausdorff uniform `M`-action, every finite subset `F : Finset X` is
collapsed to a single point `z : X` by some element `p : _root_.MulAction.EllisSemigroup M X`. -/
theorem exists_ellisSemigroup_eq_of_isProximalAction {M X : Type*} [Monoid M] [UniformSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [_root_.MulAction M X] [ContinuousConstSMul M X]
    [_root_.MulAction.IsProximalAction M X] (F : Finset X) :
    ∃ (p : _root_.MulAction.EllisSemigroup M X) (z : X), ∀ x ∈ F, p x = z := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, Classical.arbitrary X, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  | @insert a F _ ih =>
    obtain ⟨q, z₀, hq⟩ := ih
    obtain ⟨r, hr⟩ := _root_.MulAction.proximal_iff_exists_ellisSemigroup_eq.mp
      (_root_.MulAction.IsProximalAction.proximal (M := M) (q a) z₀)
    refine ⟨r * q, r z₀, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · simpa [_root_.MulAction.EllisSemigroup.mul_apply] using hr
    · simp only [_root_.MulAction.EllisSemigroup.mul_apply, hq x hxF]

private lemma exists_smul_forall_mem_of_isMinimal_isProximal {G X : Type*} [_root_.Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [_root_.MulAction G X]
    [ContinuousConstSMul G X] [_root_.MulAction.IsMinimal G X]
    [_root_.MulAction.IsProximalAction G X]
    (F : Finset X) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ g : G, ∀ x ∈ F, g • x ∈ U := by
  obtain ⟨p, z, hp⟩ := exists_ellisSemigroup_eq_of_isProximalAction (M := G) F
  obtain ⟨_, hhU, h, rfl⟩ :=
    (_root_.MulAction.dense_orbit G z).inter_open_nonempty U hUo hUne
  let W : Set (_root_.MulAction.EllisSemigroup G X) :=
    {q : _root_.MulAction.EllisSemigroup G X | ∀ x ∈ F, q x ∈ U}
  have hW_eq : W = ⋂ x ∈ F, (fun q : _root_.MulAction.EllisSemigroup G X ↦ q x) ⁻¹' U := by
    ext q
    simp [W]
  have hW_open : IsOpen W := by
    rw [hW_eq]
    exact isOpen_biInter_finset fun x _ ↦
      hUo.preimage (_root_.MulAction.EllisSemigroup.continuous_eval x)
  have hpW : _root_.MulAction.EllisSemigroup.toEllisSemigroup (X := X) h * p ∈ W := fun x hx ↦ by
    simpa [_root_.MulAction.EllisSemigroup.mul_apply,
      _root_.MulAction.EllisSemigroup.toEllisSemigroup_apply, hp x hx] using hhU
  obtain ⟨_, hgW, g, rfl⟩ :=
    (_root_.MulAction.EllisSemigroup.denseRange_toEllisSemigroup).inter_open_nonempty
      W hW_open ⟨_, hpW⟩
  exact ⟨g, fun x hx ↦ by
    simpa [_root_.MulAction.EllisSemigroup.toEllisSemigroup_apply] using hgW x hx⟩

/-- In a minimal proximal compact Hausdorff uniform `G`-action, return-time sets
`_root_.MulAction.returnTimes G x₀ U` into any nonempty open subset `U ⊆ X` are completely
syndetic. -/
theorem isCompleteSyndeticSet_returnTimes_of_isMinimal_isProximal {G X : Type*} [_root_.Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [_root_.MulAction G X]
    [ContinuousConstSMul G X] [_root_.MulAction.IsMinimal G X]
    [_root_.MulAction.IsProximalAction G X] (x₀ : X) {U : Set X} (hUo : IsOpen U)
    (hUne : U.Nonempty) :
    Set.IsCompleteSyndeticSet (_root_.MulAction.returnTimes G x₀ U) := by
  classical
  intro n
  -- Step 1: Cover the compact product `Fin n → X` by `V f` and extract a finite subcover `F`.
  let V : G → Set (Fin n → X) := fun f ↦ {y : Fin n → X | ∀ i : Fin n, f⁻¹ • y i ∈ U}
  have hV_open : ∀ f : G, IsOpen (V f) := fun f ↦ by
    have heq : V f = ⋂ i : Fin n,
        (fun y : Fin n → X ↦ y i) ⁻¹' ((fun x : X ↦ f⁻¹ • x) ⁻¹' U) := by
      ext y
      simp [V]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      (hUo.preimage (continuous_const_smul f⁻¹)).preimage (continuous_apply i)
  have hcov : (Set.univ : Set (Fin n → X)) ⊆ ⋃ f : G, V f := fun y _ ↦ by
    obtain ⟨g, hg⟩ := exists_smul_forall_mem_of_isMinimal_isProximal (G := G)
      (Finset.univ.image y) hUo hUne
    refine Set.mem_iUnion.mpr ⟨g⁻¹, fun i ↦ ?_⟩
    simpa only [inv_inv] using hg (y i) (Finset.mem_image_of_mem y (Finset.mem_univ i))
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover V hV_open hcov
  -- Step 2: Evaluate the cover at a `Fin n`-tuple enumerating any `S : Finset G` with `S.card ≤ n`.
  refine ⟨F, fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, _hs₀⟩
  · have hy₀ : (fun _ : Fin n ↦ x₀) ∈ ⋃ f ∈ F, V f := hFcov (Set.mem_univ _)
    rcases Set.mem_iUnion₂.mp hy₀ with ⟨f, hfF, _⟩
    exact ⟨f, hfF, by simp⟩
  · let eS := Fintype.equivFin S
    have hcard_eq : Fintype.card S = S.card := Fintype.card_coe S
    let s : Fin n → G := fun i ↦
      if h : i.1 < Fintype.card S then (eS.symm ⟨i.1, h⟩).1 else s₀
    have hs_range : (S : Set G) ⊆ Set.range s := fun x hxS ↦ by
      have hx_lt : (eS ⟨x, hxS⟩).1 < Fintype.card S := (eS ⟨x, hxS⟩).2
      have hx_n : (eS ⟨x, hxS⟩).1 < n := by
        calc (eS ⟨x, hxS⟩).1 < Fintype.card S := hx_lt
          _ = S.card := hcard_eq
          _ ≤ n := hS
      refine ⟨⟨(eS ⟨x, hxS⟩).1, hx_n⟩, ?_⟩
      dsimp only [s]
      split_ifs
      have hfin_eq : (⟨(eS ⟨x, hxS⟩).1, hx_lt⟩ : Fin (Fintype.card S)) = eS ⟨x, hxS⟩ :=
        Fin.ext rfl
      rw [hfin_eq, Equiv.symm_apply_apply]
    have hy_cov : (fun i : Fin n ↦ s i • x₀) ∈ ⋃ f ∈ F, V f := hFcov (Set.mem_univ _)
    rcases Set.mem_iUnion₂.mp hy_cov with ⟨f, hfF, hfy⟩
    refine ⟨f, hfF, fun g hgS ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hs_range hgS
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
    change (f⁻¹ * s i) • x₀ ∈ U
    rw [mul_smul]
    exact hfy i

end ReturnTimesCS

end MulAction

namespace Group

section DisjointCSAndIdeals

private lemma infinite_of_isMinimal_isProximal_nontrivial {G X : Type*} [_root_.Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [Nontrivial X] [_root_.MulAction G X]
    [_root_.MulAction.IsProximalAction G X] : Infinite X := by
  by_contra hnot
  have : Finite X := not_infinite_iff_finite.mp hnot
  have : Subsingleton X := subsingleton_of_finite_isProximal (G := G)
  exact false_of_nontrivial_of_subsingleton X

private lemma exists_split_open_of_infinite_t2 {X : Type*} [TopologicalSpace X] [T2Space X]
    {W : Set X} (hWo : IsOpen W) (hWinf : W.Infinite) :
    ∃ U W' : Set X, U ⊆ W ∧ W' ⊆ W ∧ IsOpen U ∧ U.Nonempty ∧ IsOpen W' ∧ W'.Infinite ∧
      Disjoint U W' := by
  have : Infinite W := hWinf.to_subtype
  obtain ⟨⟨a, haW⟩, ⟨b, hbW⟩, hab_sub⟩ := exists_pair_ne W
  have hab : a ≠ b := fun h ↦ hab_sub (Subtype.ext h)
  obtain ⟨A, B, hAo, hBo, haA, hbB, hAB⟩ := t2_separation hab
  let A' : Set X := A ∩ W
  let B' : Set X := B ∩ W
  have hA'o : IsOpen A' := hAo.inter hWo
  have hB'o : IsOpen B' := hBo.inter hWo
  have hdisj : Disjoint A' B' := hAB.mono Set.inter_subset_left Set.inter_subset_left
  have hB'sub : B' ⊆ W \ closure A' := fun x hxB ↦
    ⟨hxB.2, (hdisj.closure_left hB'o).notMem_of_mem_right hxB⟩
  by_cases hinf : (W \ closure A').Infinite
  · exact ⟨A', W \ closure A', Set.inter_subset_right, Set.sdiff_subset, hA'o, ⟨a, haA, haW⟩,
      hWo.sdiff isClosed_closure, hinf,
      Set.disjoint_left.mpr fun _ hxA hxW ↦ hxW.2 (subset_closure hxA)⟩
  · have hB'fin : B'.Finite := (Set.not_infinite.mp hinf).subset hB'sub
    exact ⟨B', W \ B', Set.inter_subset_right, Set.sdiff_subset, hB'o, ⟨b, hbB, hbW⟩,
      hWo.sdiff hB'fin.isClosed, hWinf.sdiff hB'fin,
      Set.disjoint_left.mpr fun _ hxB hxW ↦ hxW.2 hxB⟩

private structure SplitState (X : Type*) [TopologicalSpace X] where
  U : Set X
  W : Set X
  hUo : IsOpen U
  hUne : U.Nonempty
  hWo : IsOpen W
  hWinf : W.Infinite
  hdisj : Disjoint U W

private noncomputable def splitNext {X : Type*} [TopologicalSpace X] [T2Space X]
    {W : Set X} (hWo : IsOpen W) (hWinf : W.Infinite) : SplitState X :=
  let h := exists_split_open_of_infinite_t2 hWo hWinf
  { U := h.choose
    W := h.choose_spec.choose
    hUo := h.choose_spec.choose_spec.2.2.1
    hUne := h.choose_spec.choose_spec.2.2.2.1
    hWo := h.choose_spec.choose_spec.2.2.2.2.1
    hWinf := h.choose_spec.choose_spec.2.2.2.2.2.1
    hdisj := h.choose_spec.choose_spec.2.2.2.2.2.2 }

private lemma splitNext_U_sub {X : Type*} [TopologicalSpace X] [T2Space X]
    {W : Set X} (hWo : IsOpen W) (hWinf : W.Infinite) :
    (splitNext hWo hWinf).U ⊆ W :=
  (exists_split_open_of_infinite_t2 hWo hWinf).choose_spec.choose_spec.1

private lemma splitNext_W_sub {X : Type*} [TopologicalSpace X] [T2Space X]
    {W : Set X} (hWo : IsOpen W) (hWinf : W.Infinite) :
    (splitNext hWo hWinf).W ⊆ W :=
  (exists_split_open_of_infinite_t2 hWo hWinf).choose_spec.choose_spec.2.1

private lemma exists_seq_pairwiseDisjoint_nonempty_open {X : Type*} [TopologicalSpace X]
    [T2Space X] [Infinite X] :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ (U n).Nonempty) ∧
      Pairwise (fun m n ↦ Disjoint (U m) (U n)) := by
  let seq : ℕ → SplitState X :=
    Nat.rec (splitNext isOpen_univ Set.infinite_univ) fun _ s ↦ splitNext s.hWo s.hWinf
  have hsub_le : ∀ m k : ℕ, (seq (m + 1 + k)).U ⊆ (seq m).W ∧
      (seq (m + 1 + k)).W ⊆ (seq m).W := fun m k ↦ by
    induction k with
    | zero =>
      exact ⟨splitNext_U_sub (seq m).hWo (seq m).hWinf,
        splitNext_W_sub (seq m).hWo (seq m).hWinf⟩
    | succ k ih =>
      exact ⟨(splitNext_U_sub _ _).trans ih.2, (splitNext_W_sub _ _).trans ih.2⟩
  refine ⟨fun n ↦ (seq n).U, fun n ↦ ⟨(seq n).hUo, (seq n).hUne⟩, ?_⟩
  have hlt_disj : ∀ m n : ℕ, m < n → Disjoint (seq m).U (seq n).U := fun m n hmn ↦ by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + 1 + k := ⟨n - (m + 1), by omega⟩
    exact (seq m).hdisj.mono_right (hsub_le m k).1
  intro m n hne
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact hlt_disj m n hlt
  · exact absurd rfl hne
  · exact (hlt_disj n m hgt).symm

/-- Every group that is not strongly amenable admits an infinite sequence of pairwise disjoint
completely syndetic subsets. -/
theorem exists_disjoint_completeSyndeticSet_of_not_isStronglyAmenable {G : Type*} [_root_.Group G]
    (hnot : ¬ IsStronglyAmenable G) :
    ∃ A : ℕ → Set G, (∀ n : ℕ, Set.IsCompleteSyndeticSet (A n)) ∧
      Pairwise (fun m n ↦ Disjoint (A m) (A n)) := by
  rw [isStronglyAmenable_iff_forall_isMinimal_isProximal] at hnot
  push Not at hnot
  rcases hnot with ⟨X, _, _, _, ⟨x₀⟩, _, _, _, _, hnot_sub⟩
  have : Nontrivial X := hnot_sub
  have : Infinite X := infinite_of_isMinimal_isProximal_nontrivial (G := G)
  obtain ⟨U, hUprop, hUdisj⟩ := exists_seq_pairwiseDisjoint_nonempty_open (X := X)
  refine ⟨fun n ↦ _root_.MulAction.returnTimes G x₀ (U n),
    fun n ↦ PaperLib.MulAction.isCompleteSyndeticSet_returnTimes_of_isMinimal_isProximal x₀
      (hUprop n).1 (hUprop n).2, fun m n hne ↦ ?_⟩
  exact Set.disjoint_left.mpr fun g hgm hgn ↦
    (Set.disjoint_left.mp (hUdisj hne)) hgm hgn

/-- Every group that is not strongly amenable admits infinitely many minimal closed right ideals in
`StoneCech G`. -/
theorem exists_infinite_isMinimalClosedRightIdeal_of_not_isStronglyAmenable {G : Type*}
    [_root_.Group G] [TopologicalSpace G] [DiscreteTopology G] (hnot : ¬ IsStronglyAmenable G) :
    {R : Set (StoneCech G) | Semigroup.IsMinimalClosedRightIdeal (StoneCech G) R}.Infinite := by
  obtain ⟨A, hACS, hAdisj⟩ := exists_disjoint_completeSyndeticSet_of_not_isStronglyAmenable hnot
  choose R hRmin hRsub using fun n ↦
    Set.isCompleteSyndeticSet_iff_exists_isMinimalClosedRightIdeal_subset_closure.mp (hACS n)
  refine Set.infinite_of_injective_forall_mem (fun m n heq ↦ by
    by_contra hne
    obtain ⟨p, hp⟩ := (hRmin m).isRightIdeal.nonempty
    have hpm : p ∈ closure (stoneCechUnit '' A m) := hRsub m hp
    have hpn : p ∈ closure (stoneCechUnit '' A n) := hRsub n (heq ▸ hp)
    exact (Set.disjoint_left.mp (StoneCech.disjoint_closure_stoneCechUnit_image_iff.mpr
      (hAdisj hne))) hpm hpn) hRmin

end DisjointCSAndIdeals

/-! ### 4. Non-Strong-Amenability of `FreeGroup (Fin 2)` -/

section FreeGroupAndWitnesses

private noncomputable def mobA : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(2 : ℝ), 0], ![0, 1]]) (by
    rw [Matrix.det_fin_two_of]
    norm_num)

private noncomputable def mobR : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(1 : ℝ), 1], ![-1, 1]]) (by
    rw [Matrix.det_fin_two_of]
    norm_num)

private lemma mobA_entry (i j : Fin 2) :
    (mobA : Matrix (Fin 2) (Fin 2) ℝ) i j = ![![(2 : ℝ), 0], ![0, 1]] i j := rfl

private lemma mobR_entry (i j : Fin 2) :
    (mobR : Matrix (Fin 2) (Fin 2) ℝ) i j = ![![(1 : ℝ), 1], ![-1, 1]] i j := rfl

private lemma mobA_smul_coe (t : ℝ) : mobA • (t : OnePoint ℝ) = ((2 * t : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [mobA_entry]

private lemma mobA_smul_infty : mobA • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_ite]
  simp [mobA_entry]

private lemma mobR_smul_zero : mobR • ((0 : ℝ) : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [mobR_entry]

private lemma mobR_smul_one : mobR • ((1 : ℝ) : OnePoint ℝ) = OnePoint.infty := by
  rw [OnePoint.smul_some_eq_ite]
  simp [mobR_entry]

private lemma mobR_smul_infty : mobR • (OnePoint.infty : OnePoint ℝ) = ((-1 : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.smul_infty_eq_ite]
  simp [mobR_entry]

private lemma mobA_pow_smul_coe (n : ℕ) (t : ℝ) :
    (mobA ^ n) • (t : OnePoint ℝ) = (((2 : ℝ) ^ n * t : ℝ) : OnePoint ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, mobA_smul_coe]
    congr 1
    ring

private lemma mobA_pow_smul_infty (n : ℕ) :
    (mobA ^ n) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, mobA_smul_infty]

private lemma tendsto_mobA_pow_smul (u : OnePoint ℝ) (hu : u ≠ ((0 : ℝ) : OnePoint ℝ)) :
    Tendsto (fun n : ℕ ↦ (mobA ^ n) • u) atTop (𝓝 (OnePoint.infty : OnePoint ℝ)) := by
  induction u using OnePoint.rec with
  | infty =>
    simp [mobA_pow_smul_infty]
  | coe t =>
    have ht : t ≠ 0 := fun h ↦ hu (congrArg _ h)
    have hnorm : Tendsto (fun n : ℕ ↦ ‖(2 : ℝ) ^ n * t‖) atTop atTop := by
      simpa [norm_mul, norm_pow] using
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (norm_pos_iff.mpr ht)
    have hcob : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * t) atTop (coclosedCompact ℝ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_atTop_iff_cobounded.mp hnorm
    have htend : Tendsto (fun n : ℕ ↦ (((2 : ℝ) ^ n * t : ℝ) : OnePoint ℝ)) atTop
        (𝓝 (OnePoint.infty : OnePoint ℝ)) :=
      OnePoint.tendsto_coe_infty.comp hcob
    simpa only [mobA_pow_smul_coe] using htend

private lemma exists_mobR_pow_ne_zero (x y : OnePoint ℝ) :
    ∃ k : ℕ, (mobR ^ k) • x ≠ ((0 : ℝ) : OnePoint ℝ) ∧
      (mobR ^ k) • y ≠ ((0 : ℝ) : OnePoint ℝ) := by
  by_cases h0 : x ≠ ((0 : ℝ) : OnePoint ℝ) ∧ y ≠ ((0 : ℝ) : OnePoint ℝ)
  · exact ⟨0, by simpa using h0⟩
  · by_cases h1 : mobR • x ≠ ((0 : ℝ) : OnePoint ℝ) ∧ mobR • y ≠ ((0 : ℝ) : OnePoint ℝ)
    · exact ⟨1, by simpa using h1⟩
    · refine ⟨2, ?_⟩
      have hstep : ∀ z : OnePoint ℝ,
          (z = ((0 : ℝ) : OnePoint ℝ) ∨ mobR • z = ((0 : ℝ) : OnePoint ℝ)) →
          (mobR ^ 2) • z ≠ ((0 : ℝ) : OnePoint ℝ) := by
        rintro z (rfl | hz)
        · rw [pow_two, mul_smul, mobR_smul_zero, mobR_smul_one]
          exact OnePoint.infty_ne_coe 0
        · rw [pow_two, mul_smul, hz, mobR_smul_zero]
          exact fun h ↦ one_ne_zero (OnePoint.coe_injective h)
      have hne10 : ((1 : ℝ) : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) :=
        fun h ↦ one_ne_zero (OnePoint.coe_injective h)
      have h0' : x = ((0 : ℝ) : OnePoint ℝ) ∨ y = ((0 : ℝ) : OnePoint ℝ) := by
        by_contra h
        push Not at h
        exact h0 h
      have h1' : mobR • x = ((0 : ℝ) : OnePoint ℝ) ∨ mobR • y = ((0 : ℝ) : OnePoint ℝ) := by
        by_contra h
        push Not at h
        exact h1 h
      have hx : x = ((0 : ℝ) : OnePoint ℝ) ∨ mobR • x = ((0 : ℝ) : OnePoint ℝ) := by
        rcases h0' with rfl | rfl
        · exact Or.inl rfl
        · rcases h1' with hmx | hmy
          · exact Or.inr hmx
          · rw [mobR_smul_zero] at hmy
            exact absurd hmy hne10
      have hy : y = ((0 : ℝ) : OnePoint ℝ) ∨ mobR • y = ((0 : ℝ) : OnePoint ℝ) := by
        rcases h0' with rfl | rfl
        · rcases h1' with hmx | hmy
          · rw [mobR_smul_zero] at hmx
            exact absurd hmx hne10
          · exact Or.inr hmy
        · exact Or.inl rfl
      exact ⟨hstep x hx, hstep y hy⟩

/-- The nonabelian free group `FreeGroup (Fin 2)` is not strongly amenable, witnessed by its
proximal fixed-point-free Möbius action on the compact Hausdorff projective line `OnePoint ℝ`. -/
theorem not_isStronglyAmenable_freeGroup_fin_two :
    ¬ IsStronglyAmenable (FreeGroup (Fin 2)) := by
  rw [isStronglyAmenable_iff_forall_compact_t2_proximal]
  push Not
  -- Step 1: Lift `mobA` and `mobR` to a continuous `FreeGroup (Fin 2)`-action on `OnePoint ℝ`.
  let φ : FreeGroup (Fin 2) →* GL (Fin 2) ℝ := FreeGroup.lift fun
    | 0 => mobA
    | 1 => mobR
  let _ : MulAction (FreeGroup (Fin 2)) (OnePoint ℝ) := _root_.MulAction.compHom (OnePoint ℝ) φ
  have hφ0 : φ (FreeGroup.of 0) = mobA := FreeGroup.lift_apply_of
  have hφ1 : φ (FreeGroup.of 1) = mobR := FreeGroup.lift_apply_of
  have : ContinuousConstSMul (FreeGroup (Fin 2)) (OnePoint ℝ) :=
    ⟨fun g ↦ continuous_const_smul (φ g)⟩
  refine ⟨OnePoint ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun x y ↦ ?_, fun x ↦ ?_⟩
  -- Step 2: Move both points away from `0` via `mobR ^ k`, then drive both to `∞` via `mobA ^ n`.
  · obtain ⟨k, hkx, hky⟩ := exists_mobR_pow_ne_zero x y
    let rk : FreeGroup (Fin 2) := FreeGroup.of 1 ^ k
    have hrkx : rk • x = (mobR ^ k) • x := by
      change φ (FreeGroup.of 1 ^ k) • x = _
      rw [map_pow, hφ1]
    have hrky : rk • y = (mobR ^ k) • y := by
      change φ (FreeGroup.of 1 ^ k) • y = _
      rw [map_pow, hφ1]
    have hx_t : Tendsto (fun n : ℕ ↦ (FreeGroup.of 0 ^ n * rk) • x) atTop
        (𝓝 (OnePoint.infty : OnePoint ℝ)) := by
      have heq : (fun n : ℕ ↦ (FreeGroup.of 0 ^ n * rk) • x) =
          fun n : ℕ ↦ (mobA ^ n) • ((mobR ^ k) • x) := by
        ext n
        rw [mul_smul, hrkx]
        change φ (FreeGroup.of 0 ^ n) • ((mobR ^ k) • x) = _
        rw [map_pow, hφ0]
      rw [heq]
      exact tendsto_mobA_pow_smul _ hkx
    have hy_t : Tendsto (fun n : ℕ ↦ (FreeGroup.of 0 ^ n * rk) • y) atTop
        (𝓝 (OnePoint.infty : OnePoint ℝ)) := by
      have heq : (fun n : ℕ ↦ (FreeGroup.of 0 ^ n * rk) • y) =
          fun n : ℕ ↦ (mobA ^ n) • ((mobR ^ k) • y) := by
        ext n
        rw [mul_smul, hrky]
        change φ (FreeGroup.of 0 ^ n) • ((mobR ^ k) • y) = _
        rw [map_pow, hφ0]
      rw [heq]
      exact tendsto_mobA_pow_smul _ hky
    refine ⟨OnePoint.infty, mem_closure_of_tendsto (hx_t.prodMk_nhds hy_t)
      (Eventually.of_forall fun n ↦ ?_)⟩
    exact ⟨FreeGroup.of 0 ^ n * rk, rfl⟩
  -- Step 3: Verify no point of `OnePoint ℝ` is fixed by both generators.
  · by_cases hinf : x = OnePoint.infty
    · refine ⟨FreeGroup.of 1, ?_⟩
      change φ (FreeGroup.of 1) • x = x → False
      rw [hinf, hφ1, mobR_smul_infty]
      exact OnePoint.coe_ne_infty _
    · induction x using OnePoint.rec with
      | infty => exact absurd rfl hinf
      | coe t =>
        by_cases ht0 : t = 0
        · refine ⟨FreeGroup.of 1, ?_⟩
          change φ (FreeGroup.of 1) • (t : OnePoint ℝ) = (t : OnePoint ℝ) → False
          rw [ht0, hφ1, mobR_smul_zero]
          exact fun h ↦ one_ne_zero (OnePoint.coe_injective h)
        · refine ⟨FreeGroup.of 0, ?_⟩
          change φ (FreeGroup.of 0) • (t : OnePoint ℝ) = (t : OnePoint ℝ) → False
          rw [hφ0, mobA_smul_coe]
          intro h
          have : 2 * t = t := OnePoint.coe_injective h
          exact ht0 (by linarith)

private theorem exists_nontrivial_stronglyAmenable_witnesses :
    (Nontrivial (Multiplicative ℤ) ∧ IsStronglyAmenable (Multiplicative ℤ)) ∧
      (Nontrivial (DihedralGroup 0) ∧ ¬ IsMulCommutative (DihedralGroup 0) ∧
        IsStronglyAmenable (DihedralGroup 0)) ∧
      (Nontrivial (FreeGroup (Fin 2)) ∧ ¬ IsStronglyAmenable (FreeGroup (Fin 2))) := by
  have hne : FreeGroup.of (0 : Fin 2) ≠ 1 := fun h ↦ by
    have h' := congrArg (FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ))) h
    simp only [FreeGroup.lift_apply_of, map_one] at h'
    exact one_ne_zero (Multiplicative.ofAdd.injective h')
  have : Nontrivial (FreeGroup (Fin 2)) := ⟨⟨FreeGroup.of 0, 1, hne⟩⟩
  refine ⟨⟨inferInstance, IsStronglyAmenable.of_commGroup⟩,
    ⟨inferInstance, ?_, IsStronglyAmenable.of_isVirtuallyNilpotent ?_⟩,
    ⟨inferInstance, not_isStronglyAmenable_freeGroup_fin_two⟩⟩
  · exact DihedralGroup.not_isMulCommutative_zero
  · exact _root_.Group.IsVirtuallyCommutative.isVirtuallyNilpotent

end FreeGroupAndWitnesses

end Group

end PaperLib
