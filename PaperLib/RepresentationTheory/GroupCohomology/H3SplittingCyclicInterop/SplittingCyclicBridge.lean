/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SplittingModule
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.DegreeThree
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CyclicAutomorphism
public import TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Homology.ShortComplex.LeftHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Exact
import TauCeti.RepresentationTheory.Cyclic.Automorphism
import TauCeti.RepresentationTheory.Cyclic.Norm
import TauCeti.RepresentationTheory.Homological.Augmentation.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.DimensionShift
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.Augmentation
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic
import TauCeti.RepresentationTheory.Invariants

/-!
# Splitting Modules, Degree-Three Cocycles, Cyclic Cohomology, and Herbrand Quotients

This module provides an interoperable bridge across four parts of group and Tate cohomology:

1. **Splitting-module bridge (`Rep.splittingModule`)**: action transport on `A(u)`, the cocycle
   relation connecting `Rep.splittingTwist_mul` and `Rep.splittingModuleCochain_coboundary`,
   annihilation of `u ∈ H²(G, A)` in `H²(G, A(u))` and under arbitrary restrictions, unconditional
   lifting of `u` along the connecting homomorphism `H¹(G, I_G) → H²(G, A)`, and the degree-`2` to
   degree-`3` dimension-shifting map `H²(G, I_G) ⟶ H³(G, A)`.
2. **Explicit degree-three inhomogeneous cochain API**: `shortComplexH3`, `isoShortComplexH3`,
   `isoCocycles₃`, `H3Iso`, `H3π`, the linear equivalence `H3EquivQuot` with `Z³(G, A) / B³(G, A)`,
   the cocycle and exactness identities (`d34_comp_cocycles3_subtype`,
   `exact_coboundaries3_inclusion_H3π`), and multiplicative `3`-cocycle normalization at the level
   of `H³(G, M)`.
3. **Finite cyclic groups in degree three**: explicit periodic-resolution identifications of
   `H³(G, A)` with the homology of `subCompNormHom A g`, with `ker(N) / im(ρ(g) - 𝟙)`, and with
   `H¹(G, A)`; compatibility with `AddEquiv.cyclicRep`, `Submodule.torsionBy`, and
   `AddMonoidHom.cyclicRepShortComplex`; and vanishing of `H³(G, A)` for trivial torsion-free
   representations, in particular `H³(Cₙ, ℤ) = 0`.
4. **Herbrand quotients and explicit examples**: identification of `Nat.card (Hⁱ(G, M))` with
   `Nat.card (tateCohomology M (-1))` for all odd `i`, the Herbrand quotient formula
   `#H²(G, M) / #H³(G, M)`, multiplicativity on `Rep.splittingModule A u`, and explicit
   computations over `C₂ = Multiplicative (ZMod 2)` with coefficients in `ZMod 2` and `ℤ`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits

namespace RepresentationTheory.H3SplittingCyclicInterop

section SplittingModuleBridge

variable {k G : Type u} [CommRing k] [Group G]

/-- The explicit short complex `A ⟶ A(u) ⟶ I_G` presenting `Rep.splittingModuleSES A u` with
definitionally visible endpoints `A`, `Rep.splittingModule A u`, and `Rep.augmentationIdeal k G`. -/
theorem splittingModuleShortExact (A : Rep k G) (u : groupCohomology A 2) :
    (ShortComplex.mk (Rep.splittingModuleIncl A u) (Rep.splittingModuleProj A u)
      (Rep.splittingModuleIncl_comp_splittingModuleProj A u)).ShortExact := by
  simpa only [← Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact A u

/-- The restricted short complex `Res_f A ⟶ Res_f A(u) ⟶ Res_f I_G` is short exact for every
group homomorphism `f : H →* G`. -/
theorem splittingModuleResShortExact (A : Rep k G) (u : groupCohomology A 2)
    {H : Type u} [Group H] (f : H →* G) :
    ((ShortComplex.mk (Rep.splittingModuleIncl A u) (Rep.splittingModuleProj A u)
      (Rep.splittingModuleIncl_comp_splittingModuleProj A u)).map
        (Rep.resFunctor f)).ShortExact := by
  simpa only [← Rep.splittingModuleSES_def] using Rep.splittingModuleSES_res_shortExact A u f

/-- Action transport on `Rep.splittingModule A u` under `Rep.splittingModuleEquiv A u`: the first
coordinate transforms via `Rep.augmentationIdeal k G`, and the second via `A.ρ` twisted by
`Rep.splittingTwist`. -/
theorem splittingModule_action_transport (A : Rep k G) (u : groupCohomology A 2)
    (g : G) (x : Rep.splittingModule A u) :
    Rep.splittingModuleEquiv A u ((Rep.splittingModule A u).ρ g x) =
      ((Rep.augmentationIdeal k G).ρ g (Rep.splittingModuleEquiv A u x).1,
        A.ρ g (Rep.splittingModuleEquiv A u x).2 +
          Rep.splittingTwist A u g (Rep.splittingModuleEquiv A u x).1) :=
  Rep.splittingModuleEquiv_ρ_apply A u g x

/-- Action transport on `Rep.splittingModuleMk A u y a` under `Rep.splittingModuleEquiv A u`. -/
theorem splittingModule_action_transport_mk (A : Rep k G) (u : groupCohomology A 2)
    (g : G) (y : Rep.augmentationIdeal k G) (a : A) :
    Rep.splittingModuleEquiv A u
        ((Rep.splittingModule A u).ρ g (Rep.splittingModuleMk A u y a)) =
      ((Rep.augmentationIdeal k G).ρ g y,
        A.ρ g a + Rep.splittingTwist A u g y) := by
  simp [Rep.splittingModuleEquiv_ρ_apply, Rep.splittingModuleEquiv_mk]

/-- The projection `Rep.splittingModuleProj A u` is `G`-equivariant. -/
theorem splittingModule_action_transport_proj (A : Rep k G) (u : groupCohomology A 2)
    (g : G) (x : Rep.splittingModule A u) :
    Rep.splittingModuleProj A u ((Rep.splittingModule A u).ρ g x) =
      (Rep.augmentationIdeal k G).ρ g (Rep.splittingModuleProj A u x) :=
  Rep.hom_comm_apply (Rep.splittingModuleProj A u) g x

/-- Evaluating `Rep.splittingTwist A u g` on `singleSub k G 1 h` recovers `c(g, h) - g • c(1, 1)`
for the chosen cocycle representative `c = Rep.h2Representative A u`. -/
theorem splittingTwist_singleSub (A : Rep k G) (u : groupCohomology A 2) (g h : G) :
    Rep.splittingTwist A u g (TauCeti.AugmentationIdeal.singleSub k G 1 h) =
      Rep.h2Representative A u (g, h) - A.ρ g (Rep.h2Representative A u (1, 1)) := by
  rw [Rep.splittingTwist_apply, TauCeti.AugmentationIdeal.ι_singleSub]
  simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single]
  rw [Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _),
    Finsupp.sum_single_index, Finsupp.sum_single_index]
  · rw [one_smul, one_smul, groupCohomology.cocycles₂_map_one_snd]
  · simp
  · simp

/-- The cocycle law for `Rep.splittingTwist` (`Rep.splittingTwist_mul`) together with the explicit
splitting coboundary identity (`Rep.splittingModuleCochain_coboundary`). -/
theorem splittingTwist_mul_cocycle (A : Rep k G) (u : groupCohomology A 2)
    (g h : G) (x : Rep.augmentationIdeal k G) :
    Rep.splittingTwist A u (g * h) x =
      A.ρ g (Rep.splittingTwist A u h x) +
        Rep.splittingTwist A u g ((Rep.augmentationIdeal k G).ρ h x) ∧
      (Rep.splittingModule A u).ρ g (Rep.splittingModuleCochain A u h) -
          Rep.splittingModuleCochain A u (g * h) +
          Rep.splittingModuleCochain A u g =
        Rep.splittingModuleIncl A u (Rep.h2Representative A u (g, h)) :=
  ⟨Rep.splittingTwist_mul A u g h x, Rep.splittingModuleCochain_coboundary A u g h⟩

/-- The inclusion `Rep.splittingModuleIncl A u : A ⟶ Rep.splittingModule A u` annihilates `u` in
`H²(G, A(u))` as well as after restriction along any group homomorphism `f : H →* G`. -/
theorem splittingModule_annihilates_secondCohomology (A : Rep k G) (u : groupCohomology A 2) :
    groupCohomology.map (MonoidHom.id G) (Rep.splittingModuleIncl A u) 2 u = 0 ∧
      ∀ {H : Type u} [Group H] (f : H →* G),
        groupCohomology.map f ((Rep.resFunctor f).map (Rep.splittingModuleIncl A u)) 2 u = 0 :=
  ⟨Rep.map_splittingModuleIncl_eq_zero A u, fun f ↦ Rep.map_splittingModuleIncl_res_eq_zero A u f⟩

/-- Unconditionally, `u ∈ H²(G, A)` lies in the image of the connecting homomorphism
`H¹(G, I_G) ⟶ H²(G, A)` of the splitting-module short exact sequence. -/
theorem mem_range_connecting_splittingModuleSES (A : Rep k G) (u : groupCohomology A 2) :
    ∃ x : groupCohomology (Rep.augmentationIdeal k G) 1,
      groupCohomology.δ (splittingModuleShortExact A u) 1 2 rfl x = u := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    (groupCohomology.mapShortComplex₁_exact (splittingModuleShortExact A u) (i := 1) (j := 2) rfl)
  exact hex u (splittingModule_annihilates_secondCohomology A u).1

/-- After restriction along any `f : H →* G`, the restricted class `res_f(u) ∈ H²(H, Res_f A)`
lies in the image of the restricted connecting homomorphism `H¹(H, Res_f I_G) ⟶ H²(H, Res_f A)`. -/
theorem splittingModule_res_mem_range_connecting (A : Rep k G) (u : groupCohomology A 2)
    {H : Type u} [Group H] (f : H →* G) :
    ∃ x : groupCohomology (Rep.res f (Rep.augmentationIdeal k G)) 1,
      groupCohomology.δ (splittingModuleResShortExact A u f) 1 2 rfl x =
        groupCohomology.map f (𝟙 (Rep.res f A)) 2 u := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    (groupCohomology.mapShortComplex₁_exact (splittingModuleResShortExact A u f)
      (i := 1) (j := 2) rfl)
  have hcomp := groupCohomology.map_comp f (MonoidHom.id H) (𝟙 (Rep.res f A))
    ((Rep.resFunctor f).map (Rep.splittingModuleIncl A u)) 2
  have hzero : groupCohomology.map (MonoidHom.id H)
      ((Rep.resFunctor f).map (Rep.splittingModuleIncl A u)) 2
      (groupCohomology.map f (𝟙 (Rep.res f A)) 2 u) = 0 :=
    (ConcreteCategory.congr_hom hcomp u).symm.trans
      ((splittingModule_annihilates_secondCohomology A u).2 f)
  exact hex (groupCohomology.map f (𝟙 (Rep.res f A)) 2 u) hzero

private theorem splittingModuleSES_δ_eq (A : Rep k G) (u : groupCohomology A 2) :
    ∀ {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
      (h1 : S.X₁ = A) (h3 : S.X₃ = Rep.augmentationIdeal k G)
      (_ : S = ShortComplex.mk (Rep.splittingModuleIncl A u) (Rep.splittingModuleProj A u)
        (Rep.splittingModuleIncl_comp_splittingModuleProj A u)),
      eqToHom (congrArg (fun X ↦ groupCohomology X 1) h3.symm) ≫
        groupCohomology.δ hS 1 2 rfl ≫
        eqToHom (congrArg (fun X ↦ groupCohomology X 2) h1) =
        groupCohomology.δ (splittingModuleShortExact A u) 1 2 rfl := by
  rintro S hS h1 h3 rfl
  simp

/-- Variant of `mem_range_connecting_splittingModuleSES` stated directly against the opaque short
complex `Rep.splittingModuleSES A u` via `eqToHom`. -/
theorem mem_range_connecting_splittingModuleSES_raw (A : Rep k G) (u : groupCohomology A 2) :
    ∃ x : groupCohomology (Rep.splittingModuleSES A u).X₃ 1,
      eqToHom (congrArg (fun X ↦ groupCohomology X 2) (Rep.splittingModuleSES_X₁ A u))
        (groupCohomology.δ (Rep.splittingModuleSES_shortExact A u) 1 2 rfl x) = u := by
  obtain ⟨x, hx⟩ := mem_range_connecting_splittingModuleSES A u
  have hδ := splittingModuleSES_δ_eq A u (Rep.splittingModuleSES_shortExact A u)
    (Rep.splittingModuleSES_X₁ A u) (Rep.splittingModuleSES_X₃ A u)
    (Rep.splittingModuleSES_def A u)
  refine ⟨eqToHom (congrArg (fun X ↦ groupCohomology X 1)
    (Rep.splittingModuleSES_X₃ A u).symm) x, ?_⟩
  have happ := ConcreteCategory.congr_hom hδ x
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using happ.trans hx

/-- The connecting homomorphism `H²(G, I_G) ⟶ H³(G, A)` of the splitting-module short exact
sequence `0 ⟶ A ⟶ A(u) ⟶ I_G ⟶ 0`. -/
def splittingModuleDimensionShiftH2H3 (A : Rep k G) (u : groupCohomology A 2) :
    groupCohomology (Rep.augmentationIdeal k G) 2 ⟶ groupCohomology A 3 :=
  groupCohomology.δ (splittingModuleShortExact A u) 2 3 rfl

/-- Unfolding equation for `splittingModuleDimensionShiftH2H3`. -/
theorem splittingModuleDimensionShiftH2H3_def (A : Rep k G) (u : groupCohomology A 2) :
    splittingModuleDimensionShiftH2H3 A u =
      groupCohomology.δ (splittingModuleShortExact A u) 2 3 rfl := by
  simp [splittingModuleDimensionShiftH2H3]

/-- Exactness of `H²(G, A(u)) ⟶ H²(G, I_G) ⟶ H³(G, A)` and
`H²(G, I_G) ⟶ H³(G, A) ⟶ H³(G, A(u))` from `Rep.splittingModuleSES A u`. -/
theorem exact_splittingModule_h2_h3 (A : Rep k G) (u : groupCohomology A 2) :
    (groupCohomology.mapShortComplex₃ (splittingModuleShortExact A u) (i := 2) (j := 3) rfl).Exact ∧
      (groupCohomology.mapShortComplex₁ (splittingModuleShortExact A u)
        (i := 2) (j := 3) rfl).Exact :=
  ⟨groupCohomology.mapShortComplex₃_exact (splittingModuleShortExact A u) (i := 2) (j := 3) rfl,
    groupCohomology.mapShortComplex₁_exact (splittingModuleShortExact A u) (i := 2) (j := 3) rfl⟩

/-- When `H²(G, A(u))` and `H³(G, A(u))` vanish, `splittingModuleDimensionShiftH2H3 A u` is an
isomorphism `H²(G, I_G) ≅ H³(G, A)`. -/
theorem isIso_splittingModuleDimensionShiftH2H3_of_isZero (A : Rep k G)
    (u : groupCohomology A 2)
    (h2 : IsZero (groupCohomology (Rep.splittingModule A u) 2))
    (h3 : IsZero (groupCohomology (Rep.splittingModule A u) 3)) :
    IsIso (splittingModuleDimensionShiftH2H3 A u) :=
  groupCohomology.isIso_δ_of_isZero (splittingModuleShortExact A u) 2 h2 h3

/-- For a finite group `G` and a torsion-free coefficient ring `k`, `H²(G, I_G)` vanishes and the
inclusion `A ⟶ A(u)` induces a monomorphism `H³(G, A) ⟶ H³(G, A(u))`. -/
theorem mono_splittingModuleIncl_three_of_finite_of_isAddTorsionFree [Finite G]
    [IsAddTorsionFree k] (A : Rep k G) (u : groupCohomology A 2) :
    IsZero (groupCohomology (Rep.augmentationIdeal k G) 2) ∧
      Mono (groupCohomology.map (MonoidHom.id G) (Rep.splittingModuleIncl A u) 3) := by
  have hres := TauCeti.groupCohomology.isZero_H2_augmentationIdeal_res
    (k := k) (G := G) (⊤ : Subgroup G)
  have he : groupCohomology (Rep.res (⊤ : Subgroup G).subtype (Rep.augmentationIdeal k G)) 2 ≅
      groupCohomology (Rep.augmentationIdeal k G) 2 :=
    groupCohomology.mapIso Subgroup.topEquiv (LinearEquiv.refl k _) (fun _ ↦ rfl) 2
  have hzero : IsZero (groupCohomology (Rep.augmentationIdeal k G) 2) := hres.of_iso he.symm
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    (groupCohomology.mapShortComplex₁_exact (splittingModuleShortExact A u) (i := 2) (j := 3) rfl)
  refine ⟨hzero, (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun y hy ↦ ?_)⟩
  obtain ⟨x, hx⟩ := hex y hy
  have hsub : Subsingleton (groupCohomology (Rep.augmentationIdeal k G) 2) :=
    ModuleCat.subsingleton_of_isZero hzero
  have hx0 : (x : groupCohomology (Rep.augmentationIdeal k G) 2) = 0 := hsub.elim _ _
  rw [← hx, hx0, map_zero]
  rfl

end SplittingModuleBridge

section DegreeThreeBridge

variable {k G : Type u} [CommRing k] [Group G]

/-- The explicit degree-3 short complex `Fun(G², A) --d₂₃--> Fun(G³, A) --d₃₄--> Fun(G⁴, A)`
matching Mathlib's `groupCohomology.shortComplexH2`. -/
@[expose]
def shortComplexH3 (A : Rep k G) : ShortComplex (ModuleCat k) :=
  ShortComplex.mk (groupCohomology.d₂₃ A) (TauCeti.groupCohomology.d₃₄ A)
    (TauCeti.groupCohomology.d₂₃_comp_d₃₄ A)

/-- Unfolding equation for `shortComplexH3`. -/
theorem shortComplexH3_def (A : Rep k G) :
    shortComplexH3 A =
      ShortComplex.mk (groupCohomology.d₂₃ A) (TauCeti.groupCohomology.d₃₄ A)
        (TauCeti.groupCohomology.d₂₃_comp_d₃₄ A) :=
  rfl

/-- The first object of `shortComplexH3 A` is `Fun(G², A)`. -/
@[simp]
theorem shortComplexH3_X₁ (A : Rep k G) :
    (shortComplexH3 A).X₁ = ModuleCat.of k (G × G → A) :=
  rfl

/-- The middle object of `shortComplexH3 A` is `Fun(G³, A)`. -/
@[simp]
theorem shortComplexH3_X₂ (A : Rep k G) :
    (shortComplexH3 A).X₂ = ModuleCat.of k (G × G × G → A) :=
  rfl

/-- The third object of `shortComplexH3 A` is `Fun(G⁴, A)`. -/
@[simp]
theorem shortComplexH3_X₃ (A : Rep k G) :
    (shortComplexH3 A).X₃ = ModuleCat.of k (G × G × G × G → A) :=
  rfl

/-- The first differential of `shortComplexH3 A` is `groupCohomology.d₂₃ A`. -/
@[simp]
theorem shortComplexH3_f (A : Rep k G) : (shortComplexH3 A).f = groupCohomology.d₂₃ A := rfl

/-- The second differential of `shortComplexH3 A` is `TauCeti.groupCohomology.d₃₄ A`. -/
@[simp]
theorem shortComplexH3_g (A : Rep k G) :
    (shortComplexH3 A).g = TauCeti.groupCohomology.d₃₄ A :=
  rfl

/-- Isomorphism between the degree-3 short complex of `groupCohomology.inhomogeneousCochains A` and
`shortComplexH3 A`. -/
def isoShortComplexH3 (A : Rep k G) :
    (groupCohomology.inhomogeneousCochains A).sc 3 ≅ shortComplexH3 A :=
  (groupCohomology.inhomogeneousCochains A).isoSc' 2 3 4 (by simp) (by simp) ≪≫
    ShortComplex.isoMk (groupCohomology.cochainsIso₂ A) (groupCohomology.cochainsIso₃ A)
      (TauCeti.groupCohomology.cochainsIso₄ A)
      (groupCohomology.comp_d₂₃_eq A) (TauCeti.groupCohomology.comp_d₃₄_eq A)

/-- The middle component of `isoShortComplexH3 A` is `(groupCohomology.cochainsIso₃ A).hom`. -/
@[simp]
theorem isoShortComplexH3_hom_τ₂ (A : Rep k G) :
    (isoShortComplexH3 A).hom.τ₂ = (groupCohomology.cochainsIso₃ A).hom := by
  simp [isoShortComplexH3]
  rfl

/-- The inverse middle component of `isoShortComplexH3 A` is `(groupCohomology.cochainsIso₃ A).inv`.
-/
@[simp]
theorem isoShortComplexH3_inv_τ₂ (A : Rep k G) :
    (isoShortComplexH3 A).inv.τ₂ = (groupCohomology.cochainsIso₃ A).inv := by
  simp [isoShortComplexH3]
  rfl

private theorem ker_d₃₄_eq_cocycles₃ (A : Rep k G) :
    LinearMap.ker (shortComplexH3 A).g.hom =
      TauCeti.groupCohomology.cocycles₃ A := by
  change LinearMap.ker (TauCeti.groupCohomology.d₃₄ A).hom = TauCeti.groupCohomology.cocycles₃ A
  ext f
  rw [TauCeti.groupCohomology.mem_cocycles₃_def, LinearMap.mem_ker]
  simp [funext_iff, TauCeti.groupCohomology.d₃₄_hom_apply]
  rfl

private theorem range_d₂₃_eq_coboundaries₃ (A : Rep k G) :
    LinearMap.range (groupCohomology.d₂₃ A).hom =
      TauCeti.groupCohomology.coboundaries₃ A := by
  ext f
  rw [TauCeti.groupCohomology.mem_coboundaries₃_iff, LinearMap.mem_range]
  simp [funext_iff, groupCohomology.d₂₃_hom_apply]

/-- The 3-cocycles of `groupCohomology.inhomogeneousCochains A` are isomorphic to
`TauCeti.groupCohomology.cocycles₃ A`. -/
def isoCocycles₃ (A : Rep k G) :
    (groupCohomology.inhomogeneousCochains A).cycles 3 ≅
      ModuleCat.of k (TauCeti.groupCohomology.cocycles₃ A) :=
  ShortComplex.cyclesMapIso (isoShortComplexH3 A) ≪≫
    (shortComplexH3 A).moduleCatCyclesIso ≪≫
    (LinearEquiv.ofEq _ _ (ker_d₃₄_eq_cocycles₃ A)).toModuleIso

/-- Under `isoCocycles₃ A`, inclusion of `cocycles₃ A` into `Fun(G³, A)` matches `iCocycles` and
`cochainsIso₃`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem isoCocycles₃_hom_comp_subtype (A : Rep k G) :
    (isoCocycles₃ A).hom ≫ ModuleCat.ofHom (TauCeti.groupCohomology.cocycles₃ A).subtype =
      groupCohomology.iCocycles A 3 ≫ (groupCohomology.cochainsIso₃ A).hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  have hA :
      ((isoCocycles₃ A).hom ≫
          ModuleCat.ofHom (TauCeti.groupCohomology.cocycles₃ A).subtype) x =
        ((shortComplexH3 A).moduleCatLeftHomologyData.i
          ((shortComplexH3 A).moduleCatCyclesIso.hom
            ((ShortComplex.cyclesMapIso (isoShortComplexH3 A)).hom x)) :
          G × G × G → A) :=
    rfl
  have hB :
      ((shortComplexH3 A).moduleCatLeftHomologyData.i
          ((shortComplexH3 A).moduleCatCyclesIso.hom
            ((ShortComplex.cyclesMapIso (isoShortComplexH3 A)).hom x)) :
          G × G × G → A) =
        ((shortComplexH3 A).iCycles
          ((ShortComplex.cyclesMapIso (isoShortComplexH3 A)).hom x) :
          G × G × G → A) :=
    ConcreteCategory.congr_hom (ShortComplex.moduleCatCyclesIso_hom_i (shortComplexH3 A))
      ((ShortComplex.cyclesMapIso (isoShortComplexH3 A)).hom x)
  have hC :
      ((shortComplexH3 A).iCycles
          ((ShortComplex.cyclesMapIso (isoShortComplexH3 A)).hom x) :
          G × G × G → A) =
        ((isoShortComplexH3 A).hom.τ₂
          (((groupCohomology.inhomogeneousCochains A).sc 3).iCycles x) :
          G × G × G → A) :=
    ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i (isoShortComplexH3 A).hom) x
  refine hA.trans (hB.trans (hC.trans ?_))
  simp [groupCohomology.iCocycles, HomologicalComplex.iCycles]
  rfl

/-- The inverse of `isoCocycles₃ A` embeds `cocycles₃ A` into `(inhomogeneousCochains A).cycles 3`.
-/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem isoCocycles₃_inv_comp_iCocycles (A : Rep k G) :
    (isoCocycles₃ A).inv ≫ groupCohomology.iCocycles A 3 =
      ModuleCat.ofHom (TauCeti.groupCohomology.cocycles₃ A).subtype ≫
        (groupCohomology.cochainsIso₃ A).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact (isoCocycles₃_hom_comp_subtype A).symm

/-- The quotient map from explicit 3-cocycles `TauCeti.groupCohomology.cocycles₃ A` to
`groupCohomology A 3`. -/
def H3π (A : Rep k G) :
    ModuleCat.of k (TauCeti.groupCohomology.cocycles₃ A) ⟶ groupCohomology A 3 :=
  (isoCocycles₃ A).inv ≫ groupCohomology.π A 3

/-- Unfolding equation for `H3π`. -/
theorem H3π_def (A : Rep k G) :
    H3π A = (isoCocycles₃ A).inv ≫ groupCohomology.π A 3 := by
  simp [H3π]

/-- Isomorphism between `groupCohomology A 3` and the explicit left homology quotient of
`shortComplexH3 A`. -/
def H3Iso (A : Rep k G) :
    groupCohomology A 3 ≅ (shortComplexH3 A).moduleCatLeftHomologyData.H :=
  ShortComplex.homologyMapIso (isoShortComplexH3 A) ≪≫
    (shortComplexH3 A).moduleCatHomologyIso

/-- Passing from 3-cocycles to `H³(G, A)` and then to the left homology quotient of
`shortComplexH3 A` is the canonical quotient map on `cocycles₃ A`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem π_comp_H3Iso_hom (A : Rep k G) :
    groupCohomology.π A 3 ≫ (H3Iso A).hom =
      (ShortComplex.cyclesMapIso (isoShortComplexH3 A)).hom ≫
        (shortComplexH3 A).moduleCatCyclesIso.hom ≫
        (shortComplexH3 A).moduleCatLeftHomologyData.π := by
  rw [H3Iso, Iso.trans_hom, ← Category.assoc]
  have h1 : groupCohomology.π A 3 ≫ (ShortComplex.homologyMapIso (isoShortComplexH3 A)).hom =
      (ShortComplex.cyclesMapIso (isoShortComplexH3 A)).hom ≫ (shortComplexH3 A).homologyπ := by
    simp [groupCohomology.π, HomologicalComplex.homologyπ]
  rw [h1, Category.assoc, ShortComplex.π_moduleCatCyclesIso_hom]

/-- `H3π A` is an epimorphism in `ModuleCat k`. -/
theorem epi_H3π (A : Rep k G) : Epi (H3π A) :=
  epi_comp _ ((groupCohomology.inhomogeneousCochains A).homologyπ 3)

/-- `H3π A` is surjective on underlying 3-cocycles. -/
theorem H3π_surjective (A : Rep k G) : Function.Surjective (H3π A) :=
  (ModuleCat.epi_iff_surjective _).1 (epi_H3π A)

/-- A 3-cocycle represents `0 ∈ H³(G, A)` if and only if it lies in
`TauCeti.groupCohomology.coboundaries₃ A`. -/
@[simp]
theorem H3π_eq_zero_iff {A : Rep k G} (f : TauCeti.groupCohomology.cocycles₃ A) :
    H3π A f = 0 ↔ (f : G × G × G → A) ∈ TauCeti.groupCohomology.coboundaries₃ A := by
  have hinj : Function.Injective (H3Iso A).hom.hom :=
    (ModuleCat.mono_iff_injective (H3Iso A).hom).1 inferInstance
  rw [← map_eq_zero_iff (H3Iso A).hom.hom hinj, H3π]
  have hcomp :
      (isoCocycles₃ A).inv ≫ groupCohomology.π A 3 ≫ (H3Iso A).hom =
        (LinearEquiv.ofEq (LinearMap.ker (shortComplexH3 A).g.hom)
          (TauCeti.groupCohomology.cocycles₃ A) (ker_d₃₄_eq_cocycles₃ A)).toModuleIso.inv ≫
          (shortComplexH3 A).moduleCatLeftHomologyData.π := by
    rw [π_comp_H3Iso_hom, isoCocycles₃, Iso.trans_inv, Iso.trans_inv, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  have happly :
      (H3Iso A).hom.hom (((isoCocycles₃ A).inv ≫ groupCohomology.π A 3) f) =
        (shortComplexH3 A).moduleCatLeftHomologyData.π.hom
          ((LinearEquiv.ofEq (LinearMap.ker (shortComplexH3 A).g.hom)
            (TauCeti.groupCohomology.cocycles₃ A) (ker_d₃₄_eq_cocycles₃ A)).toModuleIso.inv
            f) := by
    have h0 := congrArg (fun φ : ModuleCat.of k (TauCeti.groupCohomology.cocycles₃ A) ⟶
        (shortComplexH3 A).moduleCatLeftHomologyData.H ↦ φ.hom f) hcomp
    rw [← Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply] at h0
    exact h0
  rw [happly, ShortComplex.moduleCatLeftHomologyData_π_hom, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  have hr :
      (∃ x : G × G → A, (shortComplexH3 A).moduleCatToCycles x =
          (LinearEquiv.ofEq (LinearMap.ker (shortComplexH3 A).g.hom)
            (TauCeti.groupCohomology.cocycles₃ A) (ker_d₃₄_eq_cocycles₃ A)).toModuleIso.inv
            f) ↔
        ∃ x : G × G → A, (groupCohomology.d₂₃ A).hom x = (f : G × G × G → A) :=
    exists_congr fun x ↦ Subtype.ext_iff
  refine hr.trans ?_
  rw [← LinearMap.mem_range, range_d₂₃_eq_coboundaries₃ A]

/-- Two 3-cocycles represent the same class in `H³(G, A)` if and only if their difference is a
3-coboundary. -/
@[simp]
theorem H3π_eq_iff {A : Rep k G} (f₁ f₂ : TauCeti.groupCohomology.cocycles₃ A) :
    H3π A f₁ = H3π A f₂ ↔
      (f₁ : G × G × G → A) - (f₂ : G × G × G → A) ∈ TauCeti.groupCohomology.coboundaries₃ A := by
  rw [← sub_eq_zero, ← map_sub, H3π_eq_zero_iff]
  rfl

/-- Elimination principle for `H³(G, A)` along `H3π A`. -/
@[elab_as_elim]
theorem H3_induction_on {A : Rep k G} {C : groupCohomology A 3 → Prop}
    (x : groupCohomology A 3) (h : ∀ f : TauCeti.groupCohomology.cocycles₃ A, C (H3π A f)) :
    C x := by
  obtain ⟨f, rfl⟩ := H3π_surjective A x
  exact h f

private theorem ker_H3π_eq_submoduleOf (A : Rep k G) :
    LinearMap.ker (H3π A).hom =
      (TauCeti.groupCohomology.coboundaries₃ A).submoduleOf
        (TauCeti.groupCohomology.cocycles₃ A) := by
  ext f
  rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap]
  exact H3π_eq_zero_iff f

/-- Explicit linear equivalence between `groupCohomology A 3` and the quotient `Z³(G, A) / B³(G, A)`
of 3-cocycles by 3-coboundaries. -/
def H3EquivQuot (A : Rep k G) :
    groupCohomology A 3 ≃ₗ[k]
      (TauCeti.groupCohomology.cocycles₃ A) ⧸
        (TauCeti.groupCohomology.coboundaries₃ A).submoduleOf
          (TauCeti.groupCohomology.cocycles₃ A) :=
  ((Submodule.quotEquivOfEq _ _ (ker_H3π_eq_submoduleOf A).symm).trans
    ((H3π A).hom.quotKerEquivOfSurjective (H3π_surjective A))).symm

/-- Applying `H3EquivQuot A` to the class `H3π A f` returns the coset of `f`. -/
@[simp]
theorem H3EquivQuot_H3π (A : Rep k G) (f : TauCeti.groupCohomology.cocycles₃ A) :
    H3EquivQuot A (H3π A f) = Submodule.Quotient.mk f := by
  have h1 : (H3π A).hom f =
      ((H3π A).hom.quotKerEquivOfSurjective (H3π_surjective A))
        (Submodule.Quotient.mk f) := by
    rw [LinearMap.quotKerEquivOfSurjective_apply_mk]
  have h2 :
      ((H3π A).hom.quotKerEquivOfSurjective (H3π_surjective A)).symm ((H3π A).hom f) =
        Submodule.Quotient.mk f := by
    conv_lhs => rw [h1]
    exact LinearEquiv.symm_apply_apply _ _
  change (Submodule.quotEquivOfEq _ _ (ker_H3π_eq_submoduleOf A).symm).symm
      (((H3π A).hom.quotKerEquivOfSurjective (H3π_surjective A)).symm ((H3π A).hom f)) = _
  rw [h2]
  rfl

/-- Applying `(H3EquivQuot A).symm` to the coset of `f` returns `H3π A f`. -/
@[simp]
theorem H3EquivQuot_symm_mk (A : Rep k G) (f : TauCeti.groupCohomology.cocycles₃ A) :
    (H3EquivQuot A).symm (Submodule.Quotient.mk f) = H3π A f :=
  (LinearEquiv.symm_apply_eq _).mpr (H3EquivQuot_H3π A f).symm

/-- The differential `d₃₄` vanishes on `cocycles₃ A`, and the inclusion `B³(G, A) → Z³(G, A)` is
exact before `H3π A`. -/
theorem d34_comp_cocycles3_zero_exact (A : Rep k G) :
    ((TauCeti.groupCohomology.d₃₄ A).hom.comp
        (TauCeti.groupCohomology.cocycles₃ A).subtype = 0) ∧
      Function.Exact
        ((TauCeti.groupCohomology.coboundaries₃ A).inclusion
          (TauCeti.groupCohomology.coboundaries₃_le_cocycles₃ A))
        (H3π A).hom := by
  constructor
  · ext f g
    rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply]
    have hf := (TauCeti.groupCohomology.mem_cocycles₃_def (f : G × G × G → A)).1 f.2
      g.1 g.2.1 g.2.2.1 g.2.2.2
    simp only [TauCeti.groupCohomology.d₃₄_hom_apply]
    exact hf
  · intro f
    change H3π A f = 0 ↔
      f ∈ Set.range ((TauCeti.groupCohomology.coboundaries₃ A).inclusion
        (TauCeti.groupCohomology.coboundaries₃_le_cocycles₃ A))
    rw [H3π_eq_zero_iff]
    constructor
    · intro hf
      exact ⟨⟨f.1, hf⟩, Subtype.ext rfl⟩
    · rintro ⟨⟨b, hb⟩, hbf⟩
      have hval : b = (f : G × G × G → A) := congrArg Subtype.val hbf
      exact hval ▸ hb

end DegreeThreeBridge

section MulDistribMulActionBridge

/-- Every multiplicative 3-cocycle `f : G × G × G → M` with values in a `G`-module `M` is
cohomologous in `H³(G, Rep.ofMulDistribMulAction G M)` to a normalized multiplicative 3-cocycle
`f'` satisfying `f' (g, h, j) = 1` whenever `g = 1`, `h = 1`, or `j = 1`. -/
theorem H3_ofMulDistribMulAction_normalized {G M : Type} [Group G] [CommGroup M]
    [MulDistribMulAction G M] (f : G × G × G → M)
    (hf : TauCeti.groupCohomology.IsMulCocycle₃ f) :
    ∃ (f' : G × G × G → M) (hf' : TauCeti.groupCohomology.IsMulCocycle₃ f'),
      (∀ g h j : G, g = 1 ∨ h = 1 ∨ j = 1 → f' (g, h, j) = 1) ∧
      H3π (Rep.ofMulDistribMulAction G M)
          ⟨Additive.ofMul ∘ f,
            (TauCeti.groupCohomology.mem_cocycles₃_ofMulDistribMulAction_iff f).2 hf⟩ =
        H3π (Rep.ofMulDistribMulAction G M)
          ⟨Additive.ofMul ∘ f',
            (TauCeti.groupCohomology.mem_cocycles₃_ofMulDistribMulAction_iff f').2 hf'⟩ := by
  obtain ⟨f', hf', hcob, hnorm⟩ :=
    TauCeti.groupCohomology.exists_normalized_of_isMulCocycle₃ hf
  refine ⟨f', hf', hnorm, ?_⟩
  rw [H3π_eq_iff]
  have hsub :
      (Additive.ofMul ∘ f : G × G × G → Rep.ofMulDistribMulAction G M) -
          (Additive.ofMul ∘ f' : G × G × G → Rep.ofMulDistribMulAction G M) =
        Additive.ofMul ∘ (f / f') := by
    ext x
    exact (ofMul_div (f x) (f' x)).symm
  rw [hsub]
  exact (TauCeti.groupCohomology.mem_coboundaries₃_ofMulDistribMulAction_iff (f / f')).2 hcob

/-- Every cohomology class in `H³(G, Rep.ofMulDistribMulAction G M)` is represented by a
normalized multiplicative 3-cocycle. -/
theorem exists_normalized_rep_ofMulDistribMulAction_H3 {G M : Type} [Group G] [CommGroup M]
    [MulDistribMulAction G M] (u : groupCohomology (Rep.ofMulDistribMulAction G M) 3) :
    ∃ (f' : G × G × G → M) (hf' : TauCeti.groupCohomology.IsMulCocycle₃ f'),
      (∀ g h j : G, g = 1 ∨ h = 1 ∨ j = 1 → f' (g, h, j) = 1) ∧
      H3π (Rep.ofMulDistribMulAction G M)
          ⟨Additive.ofMul ∘ f',
            (TauCeti.groupCohomology.mem_cocycles₃_ofMulDistribMulAction_iff f').2 hf'⟩ = u := by
  obtain ⟨c, rfl⟩ := H3π_surjective (Rep.ofMulDistribMulAction G M) u
  let f : G × G × G → M := fun x ↦ Additive.toMul (c.1 x)
  have hf : TauCeti.groupCohomology.IsMulCocycle₃ f :=
    (TauCeti.groupCohomology.mem_cocycles₃_ofMulDistribMulAction_iff f).1 c.2
  obtain ⟨f', hf', hnorm, heq⟩ := H3_ofMulDistribMulAction_normalized f hf
  refine ⟨f', hf', hnorm, heq.symm.trans ?_⟩
  rfl

end MulDistribMulActionBridge

section CyclicDegreeThreeBridge

/-- For a finite cyclic group `G` generated by `g`, `H³(G, A)` is isomorphic to the homology of
the periodic short complex `A --(ρ(g) - 𝟙)--> A --N--> A`. -/
def cyclicGroupDegreeThreeIsoHomology {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (A : Rep k G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    groupCohomology A 3 ≅ (Rep.FiniteCyclicGroup.subCompNormHom A g).homology :=
  Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg 3 (by decide)

/-- The homology of `subCompNormHom A g` is linearly equivalent to `ker(N) / im(ρ(g) - 𝟙)`. -/
def cyclicGroupSubCompNormHomHomologyEquiv {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (A : Rep k G) (g : G) :
    (Rep.FiniteCyclicGroup.subCompNormHom A g).homology ≃ₗ[k]
      LinearMap.ker A.norm.asHom.hom.toLinearMap ⧸
        (LinearMap.range (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap).submoduleOf _ :=
  (ShortComplex.moduleCatHomologyIso
    (Rep.FiniteCyclicGroup.subCompNormHom A g)).toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict _ _ _))

/-- For a finite cyclic group `G`, `H³(G, A)` is `k`-linearly isomorphic to `H¹(G, A)`. -/
def cyclicGroupDegreeThreeLinearEquivFirstCohomology {k G : Type u} [CommRing k] [Group G]
    [Fintype G] [IsCyclic G] (A : Rep k G) :
    groupCohomology A 3 ≃ₗ[k] groupCohomology A 1 := by
  let hgen := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  let g := hgen.choose
  have hg : ∀ x : G, x ∈ Subgroup.zpowers g := fun x ↦ hgen.choose_spec.ge (Subgroup.mem_top x)
  let _inst : CommGroup G := IsCyclic.commGroup
  exact ((Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg 3 (by decide)).trans
    (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg 1 odd_one).symm).toLinearEquiv

/-- For a finite cyclic group `G`, `H³(G, A)` is additively isomorphic to `H¹(G, A)`. -/
def cyclicGroupDegreeThreeEquivFirstCohomology {k G : Type u} [CommRing k] [Group G]
    [Fintype G] [IsCyclic G] (A : Rep k G) :
    groupCohomology A 3 ≃+ groupCohomology A 1 :=
  (cyclicGroupDegreeThreeLinearEquivFirstCohomology A).toAddEquiv

/-- For a finite cyclic group `G` generated by `g`, `H³(G, A)` is additively isomorphic to
`ker(N) / im(ρ(g) - 𝟙)`. -/
def cyclicGroupDegreeThreeEquivNormKerQuot {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (A : Rep k G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    groupCohomology A 3 ≃+
      LinearMap.ker A.norm.asHom.hom.toLinearMap ⧸
        (LinearMap.range (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap).submoduleOf _ :=
  ((cyclicGroupDegreeThreeIsoHomology A g hg).toLinearEquiv.trans
    (cyclicGroupSubCompNormHomHomologyEquiv A g)).toAddEquiv

/-- For the trivial representation of `C_m` on `T`, `H³(C_m, T)` is `ℤ`-linearly isomorphic to
the `m`-torsion submodule `Submodule.torsionBy ℤ T m`. -/
def cyclicRepDegreeThreeEquivTorsionBy (T : Type) [AddCommGroup T] (m : ℕ) [NeZero m] :
    groupCohomology ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m)) 3 ≃ₗ[ℤ]
      Submodule.torsionBy ℤ T m :=
  TauCeti.groupCohomologyOddEquivTorsionBy T m 3 (by decide)

/-- Compatibility of `cyclicRepDegreeThreeEquivTorsionBy` with the degree-3 periodic quotient
map `groupCohomologyπOdd`. -/
theorem cyclicRepDegreeThreeEquivTorsionBy_symm_apply (T : Type) [AddCommGroup T]
    (m : ℕ) [NeZero m] (x : Submodule.torsionBy ℤ T m) :
    (cyclicRepDegreeThreeEquivTorsionBy T m).symm x =
      Rep.FiniteCyclicGroup.groupCohomologyπOdd
        ((AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m)) (.ofAdd 1)
        Multiplicative.mem_zpowers_ofAdd_one 3 (by decide)
        ⟨x, (AddEquiv.mem_ker_cyclicRep_refl_norm_iff _).2 x.2⟩ := by
  simp [cyclicRepDegreeThreeEquivTorsionBy, TauCeti.groupCohomologyOddEquivTorsionBy_symm_apply]

/-- For an equivariant short exact sequence `0 → Λ → E → T → 0` of `C_m`-modules where
multiplication by `m` is bijective on `E`, periodicity together with the connecting homomorphism
identifies `H³(C_m, T)` with `H²(C_m, Λ)`. -/
def cyclicRepShortComplexDegreeThreeEquivSecondCohomology {Λ E T : Type}
    [AddCommGroup Λ] [AddCommGroup E] [AddCommGroup T] {m : ℕ} [NeZero m]
    {AΛ : Λ ≃+ Λ} {AE : E ≃+ E} {AT : T ≃+ T} {i : Λ →+ E} {p : E →+ T}
    {hΛ : (⇑AΛ)^[m] = _root_.id} {hE : (⇑AE)^[m] = _root_.id}
    {hT : (⇑AT)^[m] = _root_.id} {hi : ∀ x, i (AΛ x) = AE (i x)}
    {hp : ∀ x, p (AE x) = AT (p x)} {hpi : ∀ x, p (i x) = 0}
    (hS : (i.cyclicRepShortComplex p hΛ hE hT hi hp hpi).ShortExact)
    (hm : Function.Bijective fun x : E ↦ m • x) :
    groupCohomology (AT.cyclicRep hT) 3 ≃ₗ[ℤ] groupCohomology (AΛ.cyclicRep hΛ) 2 :=
  (cyclicGroupDegreeThreeLinearEquivFirstCohomology (AT.cyclicRep hT)).trans
    (TauCeti.cyclicConnectingEquiv hS hm)

/-- Evaluating `cyclicRepShortComplexDegreeThreeEquivSecondCohomology` factors through
`groupCohomology.δ hS 1 2 rfl`. -/
theorem cyclicRepShortComplexDegreeThreeEquivSecondCohomology_apply {Λ E T : Type}
    [AddCommGroup Λ] [AddCommGroup E] [AddCommGroup T] {m : ℕ} [NeZero m]
    {AΛ : Λ ≃+ Λ} {AE : E ≃+ E} {AT : T ≃+ T} {i : Λ →+ E} {p : E →+ T}
    {hΛ : (⇑AΛ)^[m] = _root_.id} {hE : (⇑AE)^[m] = _root_.id}
    {hT : (⇑AT)^[m] = _root_.id} {hi : ∀ x, i (AΛ x) = AE (i x)}
    {hp : ∀ x, p (AE x) = AT (p x)} {hpi : ∀ x, p (i x) = 0}
    (hS : (i.cyclicRepShortComplex p hΛ hE hT hi hp hpi).ShortExact)
    (hm : Function.Bijective fun x : E ↦ m • x)
    (x : groupCohomology (AT.cyclicRep hT) 3) :
    cyclicRepShortComplexDegreeThreeEquivSecondCohomology hS hm x =
      groupCohomology.δ hS 1 2 rfl
        (cyclicGroupDegreeThreeLinearEquivFirstCohomology (AT.cyclicRep hT) x) := by
  rw [cyclicRepShortComplexDegreeThreeEquivSecondCohomology, LinearEquiv.trans_apply,
    TauCeti.cyclicConnectingEquiv_apply]

private def moduleCatIsoOfLinearEquiv {R : Type*} [Ring R] {M N : ModuleCat R}
    (e : M ≃ₗ[R] N) : M ≅ N where
  hom := ModuleCat.ofHom e.toLinearMap
  inv := ModuleCat.ofHom e.symm.toLinearMap
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext x; simp

/-- For a finite cyclic group `G` and a trivial torsion-free representation `A`, `H³(G, A) = 0`. -/
theorem isZero_degreeThree_of_isTrivial_of_isAddTorsionFree {k G : Type u} [CommRing k] [Group G]
    [Finite G] [IsCyclic G] (A : Rep k G) [A.IsTrivial] [IsAddTorsionFree A] :
    IsZero (groupCohomology A 3) := by
  have : Fintype G := Fintype.ofFinite G
  exact (TauCeti.groupCohomology.isZero_H1_of_isTrivial A).of_iso
    (moduleCatIsoOfLinearEquiv (cyclicGroupDegreeThreeLinearEquivFirstCohomology A))

/-- Every element of `H³(G, ℤ)` is zero for a finite cyclic group `G` acting trivially on `ℤ`. -/
theorem degreeThree_trivial_int_eq_zero {G : Type} [Group G] [Finite G] [IsCyclic G]
    (x : groupCohomology (Rep.trivial ℤ G ℤ) 3) :
    x = 0 :=
  (ModuleCat.subsingleton_of_isZero
    (isZero_degreeThree_of_isTrivial_of_isAddTorsionFree (Rep.trivial ℤ G ℤ))).elim x 0

/-- For every `n ≠ 0`, `H³(Cₙ, ℤ)` is subsingleton. -/
theorem subsingleton_degreeThree_trivial_int_zmod (n : ℕ) [NeZero n] :
    Subsingleton (groupCohomology (Rep.trivial ℤ (Multiplicative (ZMod n)) ℤ) 3) :=
  subsingleton_of_forall_eq 0 fun x ↦ degreeThree_trivial_int_eq_zero x

/-- For a finite cyclic group `G` generated by `g`, the partial norm cocycle of `a ∈ ker N` at
`g ^ i` agrees with its value at `g ^ (i % orderOf g)`. -/
theorem partialNormCocycle_apply_pow_mod {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (A : Rep k G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (a : LinearMap.ker A.norm.asHom.hom.toLinearMap) (i : ℕ) :
    (Rep.FiniteCyclicGroup.partialNormCocycle A g hg a : G → A) (g ^ i) =
      (Rep.FiniteCyclicGroup.partialNormCocycle A g hg a : G → A) (g ^ (i % orderOf g)) := by
  rw [Rep.FiniteCyclicGroup.partialNormCocycle_apply_pow,
    Rep.FiniteCyclicGroup.partialNormCocycle_apply_pow]
  exact (Representation.sum_range_mod_orderOf_apply A.ρ hg a.2 i).symm

end CyclicDegreeThreeBridge

section HerbrandAndWitnesses

/-- For a finite cyclic group `G` and any odd degree `i : ℕ`, `Nat.card (Hⁱ(G, M))` equals
`Nat.card (Ĥ⁻¹(G, M))`. -/
theorem cyclicOddCohomology_herbrandOrder_eq {R G : Type u} [CommRing R] [Group G] [Fintype G]
    [IsCyclic G] (M : Rep R G) {i : ℕ} (hi : Odd i) :
    Nat.card (groupCohomology M i) = Nat.card (tateCohomology M (-1)) := by
  have : NeZero i := ⟨hi.pos.ne'⟩
  have hiso : Nat.card (groupCohomology M i) = Nat.card (tateCohomology M i) :=
    Nat.card_congr ((TateCohomology.isoGroupCohomology i).app M).toLinearEquiv.toEquiv.symm
  have hmod : (i : ℤ) ≡ (-1 : ℤ) [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨k, rfl⟩ := hi
    exact ⟨-(k : ℤ) - 1, by push_cast; ring⟩
  exact hiso.trans (Rep.FiniteCyclicGroup.natCard_tateCohomology_eq_of_modEq M (i : ℤ) (-1) hmod)

/-- For a finite cyclic group `G` and any nonzero even degree `j : ℕ`, `Nat.card (Hʲ(G, M))`
equals `Nat.card (Ĥ⁰(G, M))`. -/
theorem cyclicEvenCohomology_herbrandOrder_eq {R G : Type u} [CommRing R] [Group G] [Fintype G]
    [IsCyclic G] (M : Rep R G) {j : ℕ} [NeZero j] (hj : Even j) :
    Nat.card (groupCohomology M j) = Nat.card (tateCohomology M 0) := by
  have hiso : Nat.card (groupCohomology M j) = Nat.card (tateCohomology M j) :=
    Nat.card_congr ((TateCohomology.isoGroupCohomology j).app M).toLinearEquiv.toEquiv.symm
  have hmod : (j : ℤ) ≡ (0 : ℤ) [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨k, rfl⟩ := hj
    exact ⟨-(k : ℤ), by push_cast; ring⟩
  exact hiso.trans (Rep.FiniteCyclicGroup.natCard_tateCohomology_eq_of_modEq M (j : ℤ) 0 hmod)

/-- For a finite cyclic group `G`, any nonzero even `j` and any odd `i`, the Herbrand quotient of
`M` is `Nat.card (Hʲ(G, M)) / Nat.card (Hⁱ(G, M))`. -/
theorem herbrandQuotient_eq_natCard_even_div_natCard_odd {R G : Type u} [CommRing R] [Group G]
    [Fintype G] [IsCyclic G] (M : Rep R G) {j i : ℕ} [NeZero j] (hj : Even j) (hi : Odd i) :
    TauCeti.TateCohomology.herbrandQuotient M =
      Nat.card (groupCohomology M j) / Nat.card (groupCohomology M i) := by
  rw [TauCeti.TateCohomology.herbrandQuotient_def,
    cyclicEvenCohomology_herbrandOrder_eq M hj,
    cyclicOddCohomology_herbrandOrder_eq M hi]

/-- For a finite cyclic group `G`, the Herbrand quotient of `M` equals `#H²(G, M) / #H³(G, M)`. -/
theorem herbrandQuotient_eq_natCard_H2_div_natCard_H3 {R G : Type u} [CommRing R] [Group G]
    [Fintype G] [IsCyclic G] (M : Rep R G) :
    TauCeti.TateCohomology.herbrandQuotient M =
      Nat.card (groupCohomology M 2) / Nat.card (groupCohomology M 3) :=
  herbrandQuotient_eq_natCard_even_div_natCard_odd M even_two (by decide)

/-- Multiplicativity of the Herbrand quotient on the splitting module:
`h(A(u)) = h(A) * h(I_G)`. -/
theorem herbrandQuotient_splittingModule {R G : Type u} [CommRing R] [Group G] [Fintype G]
    [IsCyclic G] (A : Rep R G) (u : groupCohomology A 2)
    [Finite (tateCohomology A (-1))]
    [Finite (tateCohomology (Rep.augmentationIdeal R G) (-1))] :
    TauCeti.TateCohomology.herbrandQuotient (Rep.splittingModule A u) =
      TauCeti.TateCohomology.herbrandQuotient A *
        TauCeti.TateCohomology.herbrandQuotient (Rep.augmentationIdeal R G) := by
  have h1 : Finite (tateCohomology (Rep.splittingModuleSES A u).X₁ (-1)) := by
    simpa only [Rep.splittingModuleSES_X₁] using ‹Finite (tateCohomology A (-1))›
  have h3 : Finite (tateCohomology (Rep.splittingModuleSES A u).X₃ (-1)) := by
    simpa only [Rep.splittingModuleSES_X₃] using
      ‹Finite (tateCohomology (Rep.augmentationIdeal R G) (-1))›
  simpa only [Rep.splittingModuleSES_X₁, Rep.splittingModuleSES_X₂, Rep.splittingModuleSES_X₃]
    using TauCeti.TateCohomology.herbrandQuotient_eq_mul_of_shortExact
      (Rep.splittingModuleSES_shortExact A u)

private def cyclicRepReflIsoTrivial (T : Type) [AddCommGroup T] (m : ℕ) [NeZero m] :
    (AddEquiv.refl T).cyclicRep (AddEquiv.iterate_refl m) ≅
      Rep.trivial ℤ (Multiplicative (ZMod m)) T where
  hom := Rep.ofHom
    { toLinearMap := LinearMap.id
      isIntertwining' g := LinearMap.ext fun x ↦ by
        change ((AddEquiv.refl T).cyclicRepresentation (AddEquiv.iterate_refl m) g) x = x
        rw [← ofAdd_toAdd g, AddEquiv.cyclicRepresentation_ofAdd_apply]
        simp }
  inv := Rep.ofHom
    { toLinearMap := LinearMap.id
      isIntertwining' g := LinearMap.ext fun x ↦ by
        change x = ((AddEquiv.refl T).cyclicRepresentation (AddEquiv.iterate_refl m) g) x
        rw [← ofAdd_toAdd g, AddEquiv.cyclicRepresentation_ofAdd_apply]
        simp }
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

/-- Concrete non-vacuity witness for degree-three cohomology of finite cyclic groups:
`#H³(C₂, ZMod 2) = 2` while `H³(C₂, ℤ)` is subsingleton. -/
theorem exists_nontrivial_cyclic_degreeThree_witness :
    Nat.card (groupCohomology (Rep.trivial ℤ (Multiplicative (ZMod 2)) (ZMod 2)) 3) = 2 ∧
      Subsingleton (groupCohomology (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ) 3) := by
  refine ⟨?_, subsingleton_degreeThree_trivial_int_zmod 2⟩
  have h1 :
      Nat.card (groupCohomology (Rep.trivial ℤ (Multiplicative (ZMod 2)) (ZMod 2)) 3) =
        Nat.card (groupCohomology
          ((AddEquiv.refl (ZMod 2)).cyclicRep (AddEquiv.iterate_refl 2)) 3) :=
    Nat.card_congr
      ((groupCohomology.functor ℤ (Multiplicative (ZMod 2)) 3).mapIso
        (cyclicRepReflIsoTrivial (ZMod 2) 2)).toLinearEquiv.toEquiv.symm
  have h2 :
      Nat.card (groupCohomology ((AddEquiv.refl (ZMod 2)).cyclicRep (AddEquiv.iterate_refl 2)) 3) =
        Nat.card (Submodule.torsionBy ℤ (ZMod 2) 2) :=
    Nat.card_congr (cyclicRepDegreeThreeEquivTorsionBy (ZMod 2) 2).toEquiv
  have htop : Submodule.torsionBy ℤ (ZMod 2) 2 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_torsionBy_iff]
    fin_cases x <;> decide
  have h3 : Nat.card (Submodule.torsionBy ℤ (ZMod 2) 2) = Nat.card (ZMod 2) := by
    rw [htop]
    exact Nat.card_congr (Submodule.topEquiv (R := ℤ) (M := ZMod 2)).toEquiv
  rw [h1, h2, h3, Nat.card_eq_fintype_card, ZMod.card]

/-- Concrete non-vacuity witness for the splitting module: over `C₂ = Multiplicative (ZMod 2)`
acting trivially on `ZMod 2`, there exists `u ≠ 0` in `H²(C₂, ZMod 2)` mapped to `0` in
`H²(C₂, A(u))`. -/
theorem exists_nontrivial_splittingModule_annihilating_h2 :
    ∃ u : groupCohomology (Rep.trivial ℤ (Multiplicative (ZMod 2)) (ZMod 2)) 2,
      u ≠ 0 ∧
        groupCohomology.map (MonoidHom.id (Multiplicative (ZMod 2)))
          (Rep.splittingModuleIncl (Rep.trivial ℤ (Multiplicative (ZMod 2)) (ZMod 2)) u) 2 u =
          0 := by
  let A : Rep ℤ (Multiplicative (ZMod 2)) := Rep.trivial ℤ (Multiplicative (ZMod 2)) (ZMod 2)
  have hfix :
      (1 : ZMod 2) ∈
        LinearMap.ker (Rep.applyAsHom A (.ofAdd 1) - 𝟙 A).hom.toLinearMap := by
    rw [LinearMap.mem_ker, Rep.sub_hom, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.IntertwiningMap.coe_sub, Pi.sub_apply, Rep.applyAsHom_apply]
    simp [A]
  let u : groupCohomology A 2 :=
    Rep.FiniteCyclicGroup.groupCohomologyπEven A (.ofAdd 1)
      Multiplicative.mem_zpowers_ofAdd_one 2 even_two ⟨1, hfix⟩
  refine ⟨u, ?_, (splittingModule_annihilates_secondCohomology A u).1⟩
  intro hu
  rw [Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff] at hu
  obtain ⟨y, hy⟩ := hu
  have hnorm : A.norm.asHom.hom.toLinearMap y = 0 := by
    change (Representation.trivial ℤ (Multiplicative (ZMod 2)) (ZMod 2)).norm y = 0
    rw [Representation.norm_trivial_apply, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
    fin_cases y <;> decide
  rw [hnorm] at hy
  exact (by decide : (0 : ZMod 2) ≠ 1) hy

end HerbrandAndWitnesses

end RepresentationTheory.H3SplittingCyclicInterop

end

end
