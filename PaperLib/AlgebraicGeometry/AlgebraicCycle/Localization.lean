module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FundamentalCycle
public import PaperLib.AlgebraicGeometry.OpenImmersion.ClosedComplement
public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Chow.DivisorClass

import PaperLib.AlgebraicGeometry.OpenImmersion.OpenSubscheme
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Open Restriction of Chow Groups and the Localization Exact Sequence

Over a base field `κ`, open immersions `j : U ⟶ X` between schemes locally of finite type over
`Spec κ` preserve specialization heights (`Order.height (j u) = Order.height u`), so open
restriction preserves the dimension grading on algebraic cycles without quasi-compactness, preserves
rational equivalence by pulling back integral closed subschemes, and descends to `CH_n(X) →+
CH_n(U)`. When `X` is Noetherian and `i : Z ⟶ X` is a complementary closed immersion, lifting
rational equivalences from `U` to `X` via reduced schematic closures yields Fulton's right-exact
localization sequence `CH_n(Z) →[i_*] CH_n(X) →[j^*] CH_n(U) → 0`, low-dimension excision
isomorphisms, and explicit computations on `𝔸¹_κ` and `𝔾_{m,κ}` witnessing non-injectivity of
closed pushforward on `CH_0`.

## Main declarations
- `TauCeti.AlgebraicGeometry.Chow.height_apply_eq_height_of_isOpenImmersion`,
  `TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_of_isOpenImmersion`.
- `TauCeti.AlgebraicGeometry.Chow.cyclesOpenPullback`, `cyclesExtendByZero`,
  `RatEquivFamily.openPullback`, `ChowGroup.openPullback`.
- `TauCeti.AlgebraicGeometry.Chow.ChowGroup.openPullback_surjective`,
  `ChowGroup.ker_openPullback_eq_range_pushforward`, `ChowGroup.exact_pushforward_openPullback`,
  `ChowGroup.quotientRangePushforwardEquiv`, `ChowGroup.openPullbackEquiv`,
  `ChowGroup.openPullbackEquivOfTopologicalKrullDimLt`.
- `TauCeti.AlgebraicGeometry.Chow.ChowGroup.instNontrivialZeroOfUnique`,
  `chowGroupSpecPolynomialOneEquivInt`, `openPullbackPuncturedAffineLineOneEquiv`,
  `chowGroupPuncturedAffineLineOneEquivInt`, `subsingleton_chowGroup_spec_polynomial_zero`,
  `subsingleton_chowGroup_puncturedAffineLine_zero`, `affineLineZeroSection`,
  `not_injective_pushforward_affineLineOriginι_zero`,
  `not_injective_pushforward_affineLineZeroSection_zero`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace
open scoped Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.Chow

/-! ### 1. Dimension preservation and Noetherianity over a base field -/
section Dimension

/-- Any scheme locally of finite type over a base field `κ` is locally Noetherian. -/
theorem isLocallyNoetherian_of_locallyOfFiniteType_over (κ : Type u) [Field κ] (X : Scheme.{u})
    [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of κ))

/-- Any closed subscheme `i : Z ⟶ X` of a Noetherian scheme `X` is Noetherian. -/
theorem isNoetherian_of_isClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [AlgebraicGeometry.IsNoetherian X] : AlgebraicGeometry.IsNoetherian Z where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian i
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace i

variable (κ : Type u) [Field κ] {U X : Scheme.{u}}
  [Scheme.Over U (Spec (.of κ))] [Scheme.Over X (Spec (.of κ))]
  [LocallyOfFiniteType (U ↘ Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

include κ in
/-- Along an open immersion `j : U ⟶ X` over `Spec κ` between schemes locally of finite type over
a field `κ`, every point `u : U` has the same specialization height in `X` and in `U`. -/
theorem height_apply_eq_height_of_isOpenImmersion (j : U ⟶ X) [j.IsOver (Spec (.of κ))]
    [IsOpenImmersion j] (u : U) : Order.height (j u) = Order.height u :=
  TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero κ j (by simp)

include κ in
/-- Along an open immersion `j : U ⟶ X` over `Spec κ` between schemes locally of finite type over
a field `κ`, `u ∈ U_{(n)}` if and only if `j(u) ∈ X_{(n)}`. -/
theorem mem_pointsOfDimension_iff_of_isOpenImmersion (j : U ⟶ X) [j.IsOver (Spec (.of κ))]
    [IsOpenImmersion j] {n : ℤ} {u : U} :
    u ∈ pointsOfDimension U n ↔ j u ∈ pointsOfDimension X n := by
  simp [height_apply_eq_height_of_isOpenImmersion κ j u]

end Dimension

/-! ### 2. Graded cycle-level open restriction, extension by zero, and exactness -/
section CyclesOpenPullback

variable (κ : Type u) [Field κ] {U X Y : Scheme.{u}}
  [Scheme.Over U (Spec (.of κ))] [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
  [LocallyOfFiniteType (U ↘ Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of κ))]

/-- Graded open restriction `j^* : Z_n(X) →+ Z_n(U)` of `n`-cycles along an open immersion
`j : U ⟶ X` over `Spec κ`. -/
def cyclesOpenPullback (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] {n : ℤ} :
    cyclesOfDimension X n →+ cyclesOfDimension U n :=
  AddMonoidHom.mk' (fun α ↦ ⟨AlgebraicCycle.openPullback j (α : AlgebraicCycle X ℤ), by
      rw [mem_cyclesOfDimension_iff, AlgebraicCycle.support_openPullback]; intro u hu
      exact (mem_pointsOfDimension_iff_of_isOpenImmersion κ j).mpr
        (mem_cyclesOfDimension_iff.mp α.2 hu)⟩)
    fun _ _ ↦ Subtype.ext (map_add (AlgebraicCycle.openPullback j) _ _)

/-- The underlying cycle of `cyclesOpenPullback κ j α` is `AlgebraicCycle.openPullback j α`. -/
theorem coe_cyclesOpenPullback (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] {n : ℤ}
    (α : cyclesOfDimension X n) :
    (cyclesOpenPullback κ j α : AlgebraicCycle U ℤ) =
      AlgebraicCycle.openPullback j (α : AlgebraicCycle X ℤ) := (rfl)

@[simp, grind =] lemma cyclesOpenPullback_apply (j : U ⟶ X) [j.IsOver (Spec (.of κ))]
    [IsOpenImmersion j] {n : ℤ} (α : cyclesOfDimension X n) (u : U) :
    (cyclesOpenPullback κ j α : AlgebraicCycle U ℤ) u = (α : AlgebraicCycle X ℤ) (j u) :=
  AlgebraicCycle.openPullback_apply j _ u

/-- Graded extension by zero `j_! : Z_n(U) →+ Z_n(X)` of `n`-cycles from a quasi-compact open
subscheme `j : U ⟶ X` over `Spec κ`. -/
noncomputable def cyclesExtendByZero [CompactSpace U] (j : U ⟶ X) [j.IsOver (Spec (.of κ))]
    [IsOpenImmersion j] {n : ℤ} : cyclesOfDimension U n →+ cyclesOfDimension X n :=
  AddMonoidHom.mk' (fun β ↦ ⟨AlgebraicCycle.extendByZero j (β : AlgebraicCycle U ℤ), by
      rw [mem_cyclesOfDimension_iff, AlgebraicCycle.support_extendByZero]
      rintro _ ⟨u, hu, rfl⟩
      exact (mem_pointsOfDimension_iff_of_isOpenImmersion κ j).mp
        (mem_cyclesOfDimension_iff.mp β.2 hu)⟩)
    fun _ _ ↦ Subtype.ext (map_add (AlgebraicCycle.extendByZero j) _ _)

/-- The underlying cycle of `cyclesExtendByZero κ j β` is `AlgebraicCycle.extendByZero j β`. -/
theorem coe_cyclesExtendByZero [CompactSpace U] (j : U ⟶ X) [j.IsOver (Spec (.of κ))]
    [IsOpenImmersion j] {n : ℤ} (β : cyclesOfDimension U n) :
    (cyclesExtendByZero κ j β : AlgebraicCycle X ℤ) =
      AlgebraicCycle.extendByZero j (β : AlgebraicCycle U ℤ) := (rfl)

@[simp, grind =] lemma cyclesExtendByZero_apply_apply [CompactSpace U] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] {n : ℤ} (β : cyclesOfDimension U n) (u : U) :
    (cyclesExtendByZero κ j β : AlgebraicCycle X ℤ) (j u) = (β : AlgebraicCycle U ℤ) u :=
  AlgebraicCycle.extendByZero_apply_apply j _ u

/-- Outside `Set.range j`, `cyclesExtendByZero κ j β` evaluates to `0`. -/
theorem cyclesExtendByZero_apply_of_notMem_range [CompactSpace U] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] {n : ℤ} (β : cyclesOfDimension U n) {x : X}
    (hx : x ∉ Set.range j) : (cyclesExtendByZero κ j β : AlgebraicCycle X ℤ) x = 0 :=
  AlgebraicCycle.extendByZero_apply_of_notMem_range j _ hx

/-- Graded open restriction along the identity is the identity on `Z_n(X)`. -/
@[simp] theorem cyclesOpenPullback_id {n : ℤ} :
    cyclesOpenPullback κ (𝟙 X) (n := n) = AddMonoidHom.id (cyclesOfDimension X n) := by
  ext α u; simp

/-- Graded open restriction is contravariantly functorial: `(j ≫ j')^* = j^* ∘ (j')^*`. -/
theorem cyclesOpenPullback_comp (j : U ⟶ X) (j' : X ⟶ Y) [Scheme.Hom.IsOver j (Spec (.of κ))]
    [Scheme.Hom.IsOver j' (Spec (.of κ))] [IsOpenImmersion j] [IsOpenImmersion j'] {n : ℤ} :
    cyclesOpenPullback κ (j ≫ j') (n := n) =
      (cyclesOpenPullback κ j).comp (cyclesOpenPullback κ j') := by ext α u; simp

/-- When `Set.range i` and `Set.range j` are disjoint, `j^* ∘ i_* = 0` on `n`-cycles. -/
theorem cyclesOpenPullback_comp_cyclesPushforward_eq_zero {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    (hdj : Disjoint (Set.range i) (Set.range j)) {n : ℤ} :
    (cyclesOpenPullback κ j (n := n)).comp (cyclesPushforward i) = 0 := by
  ext γ u; simp [cyclesPushforward_apply_of_notMem_range γ
    (Set.disjoint_right.mp hdj (Set.mem_range_self u))]

/-- Disjoint closed-immersion cycle pushforwards restrict to zero under `cyclesOpenPullback`. -/
theorem cyclesOpenPullback_cyclesPushforward_eq_zero {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    (hdj : Disjoint (Set.range i) (Set.range j)) {n : ℤ} (γ : cyclesOfDimension Z n) :
    cyclesOpenPullback κ j (cyclesPushforward i γ) = 0 :=
  DFunLike.congr_fun (cyclesOpenPullback_comp_cyclesPushforward_eq_zero κ i j hdj) γ

/-- When `Set.range i` and `Set.range j` form a complementary partition of `X`, the kernel of
`j^* : Z_n(X) →+ Z_n(U)` equals the range of `i_* : Z_n(Z) →+ Z_n(X)`. -/
theorem ker_cyclesOpenPullback_eq_range_cyclesPushforward {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {n : ℤ} :
    (cyclesOpenPullback κ j (n := n)).ker = (cyclesPushforward i).range := by
  ext α; rw [AddMonoidHom.mem_ker, mem_range_cyclesPushforward_iff, hij.eq_compl]
  refine ⟨fun h0 x hx hxU ↦ ?_, fun hsupp ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hxU
    have hu := DFunLike.congr_fun (congrArg Subtype.val h0) u
    rw [cyclesOpenPullback_apply] at hu; exact hx hu
  · ext u
    simp only [cyclesOpenPullback_apply, AddSubgroup.coe_zero,
      Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
    by_contra hne; exact hsupp hne (Set.mem_range_self u)

/-- Exactness of `Z_n(Z) →[i_*] Z_n(X) →[j^*] Z_n(U)` for complementary closed and open
immersions (`Function.Exact`). -/
theorem exact_cyclesPushforward_cyclesOpenPullback {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {n : ℤ} :
    Function.Exact (cyclesPushforward i (k := n)) (cyclesOpenPullback κ j) :=
  AddMonoidHom.exact_iff.mpr (ker_cyclesOpenPullback_eq_range_cyclesPushforward κ i j hij)

/-- On a quasi-compact open subscheme `U`, `j^* ∘ j_! = id` on `Z_n(U)`. -/
@[simp] theorem cyclesOpenPullback_cyclesExtendByZero [CompactSpace U] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] {n : ℤ} (β : cyclesOfDimension U n) :
    cyclesOpenPullback κ j (cyclesExtendByZero κ j β) = β := by ext u; simp

/-- When `U` is quasi-compact, `j^* : Z_n(X) →+ Z_n(U)` is surjective. -/
theorem cyclesOpenPullback_surjective_of_compactSpace [CompactSpace U] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] {n : ℤ} :
    Function.Surjective (cyclesOpenPullback κ j (n := n)) :=
  fun β ↦ ⟨cyclesExtendByZero κ j β, cyclesOpenPullback_cyclesExtendByZero κ j β⟩

/-- When `X` is a Noetherian scheme, `U` is automatically quasi-compact and
`j^* : Z_n(X) →+ Z_n(U)` is surjective. -/
theorem cyclesOpenPullback_surjective [AlgebraicGeometry.IsNoetherian X] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] {n : ℤ} :
    Function.Surjective (cyclesOpenPullback κ j (n := n)) :=
  have := (IsOpenImmersion.isNoetherian j).toCompactSpace
  cyclesOpenPullback_surjective_of_compactSpace κ j

end CyclesOpenPullback

/-! ### 3. Restriction of rational equivalence families and Chow open restriction -/
section RatEquivOpenPullback

namespace RatEquivFamily
private lemma nonempty_pullback_of_preimage_nonempty {U X : Scheme.{u}} (j : U ⟶ X) {n : ℤ}
    (F : RatEquivFamily X n) (m : F.ι) (hm : ((F.i m) ⁻¹' Set.range j).Nonempty) :
    Nonempty ↥(pullback (F.i m) j) := by
  obtain ⟨w, u, hwu⟩ := hm
  obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback w u hwu.symm; exact ⟨z⟩

private lemma isIntegral_pullback_of_preimage_nonempty {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] {n : ℤ} (F : RatEquivFamily X n) (m : F.ι)
    (hm : ((F.i m) ⁻¹' Set.range j).Nonempty) : IsIntegral (pullback (F.i m) j) :=
  have := nonempty_pullback_of_preimage_nonempty j F m hm
  have := isReduced_of_isOpenImmersion (pullback.fst (F.i m) j)
  have := IsOpenImmersion.irreducibleSpace (pullback.fst (F.i m) j)
  isIntegral_of_irreducibleSpace_of_isReduced _

variable (κ : Type u) [Field κ] {U X : Scheme.{u}}
  [Scheme.Over U (Spec (.of κ))] [Scheme.Over X (Spec (.of κ))]
  [LocallyOfFiniteType (U ↘ Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]

include κ in
/-- Restriction of a rational equivalence family `F` on `X` along an open immersion `j : U ⟶ X`
over `Spec κ`, retaining indices `m : F.ι` whose subscheme meets `Set.range j` and pulling back
both `F.W m` and `F.r m` to `pullback (F.i m) j`. -/
noncomputable def openPullback {n : ℤ} (F : RatEquivFamily X n) : RatEquivFamily U n where
  ι := {m : F.ι // ((F.i m) ⁻¹' Set.range j).Nonempty}
  W m := pullback (F.i m.1) j
  i m := pullback.snd (F.i m.1) j
  isIntegral m := isIntegral_pullback_of_preimage_nonempty j F m.1 m.2
  genericPoint_mem m := by
    let P : Scheme.{u} := pullback (F.i m.1) j
    have : IsIntegral P := isIntegral_pullback_of_preimage_nonempty j F m.1 m.2
    have : Nonempty P := nonempty_pullback_of_preimage_nonempty j F m.1 m.2
    have : IsDominant (pullback.fst (F.i m.1) j) := IsOpenImmersion.isDominant _
    have hcomm : j (pullback.snd (F.i m.1) j (genericPoint P)) =
        F.i m.1 (genericPoint (F.W m.1)) := by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply,
        (pullback.fst (F.i m.1) j).genericPoint_eq_of_isDominant]
    have hm := F.genericPoint_mem m.1
    rwa [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height (F.i m.1), ← hcomm,
      height_apply_eq_height_of_isOpenImmersion κ j, Scheme.Hom.height_apply_eq_height,
      ← mem_pointsOfDimension] at hm
  r m :=
    let : IsIntegral (pullback (F.i m.1) j) := isIntegral_pullback_of_preimage_nonempty j F m.1 m.2
    have := nonempty_pullback_of_preimage_nonempty j F m.1 m.2
    have : IsDominant (pullback.fst (F.i m.1) j) := IsOpenImmersion.isDominant _
    Units.map (pullback.fst (F.i m.1) j).functionFieldMap.hom.toMonoidHom (F.r m.1)
  locallyFinite u := by
    obtain ⟨t, ht, hfin⟩ := F.locallyFinite (j u)
    refine ⟨j ⁻¹' t, j.continuous.continuousAt.preimage_mem_nhds ht,
      (hfin.preimage Subtype.val_injective.injOn).subset fun m ⟨_, ⟨z, rfl⟩, hvt⟩ ↦
        ⟨j (pullback.snd (F.i m.1) j z), ⟨pullback.fst (F.i m.1) j z, ?_⟩, hvt⟩⟩
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]

/-- At every `u : U`, the cycle of `F.openPullback κ j` agrees with `F.cycle (j u)`. -/
theorem cycle_openPullback_apply [IsLocallyNoetherian U] [IsLocallyNoetherian X] {n : ℤ}
    (F : RatEquivFamily X n) (u : U) : (F.openPullback κ j).cycle u = F.cycle (j u) := by
  rw [cycle_apply, cycle_apply]
  have hcomp_eq : ∀ m : {m : F.ι // ((F.i m) ⁻¹' Set.range j).Nonempty},
      (F.openPullback κ j).component m u = F.component m.1 (j u) := by
    intro m
    have : IsIntegral (pullback (F.i m.1) j) := isIntegral_pullback_of_preimage_nonempty j F m.1 m.2
    have := nonempty_pullback_of_preimage_nonempty j F m.1 m.2
    have : IsDominant (pullback.fst (F.i m.1) j) := IsOpenImmersion.isDominant _
    by_cases hu : u ∈ Set.range (pullback.snd (F.i m.1) j)
    · rcases hu with ⟨z, rfl⟩
      have hz : j (pullback.snd (F.i m.1) j z) = F.i m.1 (pullback.fst (F.i m.1) j z) := by
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      refine ((F.openPullback κ j).component_apply m z).trans ?_; rw [hz, F.component_apply m.1]
      exact TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap (pullback.fst (F.i m.1) j) _ z
    · rw [(F.openPullback κ j).component_apply_eq_zero_of_notMem_range m hu,
        F.component_apply_eq_zero_of_notMem_range m.1]
      rintro ⟨w, hw⟩; rcases Scheme.Pullback.exists_preimage_pullback w u hw with ⟨z, -, hz₂⟩
      exact hu ⟨z, hz₂⟩
  have hzero_off : ∀ m : F.ι, ¬ ((F.i m) ⁻¹' Set.range j).Nonempty → F.component m (j u) = 0 :=
    fun m hm ↦ F.component_apply_eq_zero_of_notMem_range m fun ⟨w, hw⟩ ↦ hm ⟨w, u, hw.symm⟩
  have hfin : (Function.support fun m : F.ι ↦ F.component m (j u)).Finite :=
    F.locallyFinite_support_component.point_finite (j u)
  classical
  let s : Finset F.ι := hfin.toFinset
  change (∑ᶠ m : {m : F.ι // ((F.i m) ⁻¹' Set.range j).Nonempty},
    (F.openPullback κ j).component m u) = ∑ᶠ m : F.ι, F.component m (j u)
  rw [finsum_eq_sum_of_support_subset _
      (s := s.subtype fun m ↦ ((F.i m) ⁻¹' Set.range j).Nonempty) (fun m hm ↦ by
        rw [Finset.mem_coe, Finset.mem_subtype, Set.Finite.mem_toFinset]
        rwa [Function.mem_support, hcomp_eq] at hm),
    finsum_eq_sum_of_support_subset _ (s := s) (fun m hm ↦ hfin.mem_toFinset.mpr hm)]
  exact Finset.sum_bij (fun m _ ↦ m.1) (fun _ hm ↦ Finset.mem_subtype.mp hm)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun m hm ↦ ⟨⟨m, by by_contra hnot; exact (hfin.mem_toFinset.mp hm) (hzero_off m hnot)⟩,
      Finset.mem_subtype.mpr hm, rfl⟩)
    fun m _ ↦ hcomp_eq m

end RatEquivFamily

variable (κ : Type u) [Field κ] {U X : Scheme.{u}}
  [Scheme.Over U (Spec (.of κ))] [Scheme.Over X (Spec (.of κ))]
  [LocallyOfFiniteType (U ↘ Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  [IsLocallyNoetherian U] [IsLocallyNoetherian X]

/-- Graded open restriction preserves cycles rationally equivalent to zero. -/
theorem cyclesOpenPullback_mem_ratEquiv (j : U ⟶ X) [j.IsOver (Spec (.of κ))]
    [IsOpenImmersion j] {n : ℤ} {α : cyclesOfDimension X n} (hα : α ∈ RatEquiv X n) :
    cyclesOpenPullback κ j α ∈ RatEquiv U n := by
  rcases mem_ratEquiv_iff.mp hα with ⟨F, hF⟩; refine mem_ratEquiv_iff.mpr ⟨F.openPullback κ j, ?_⟩
  ext u; rw [RatEquivFamily.cycle_openPullback_apply κ j F u, hF, cyclesOpenPullback_apply]

namespace ChowGroup

/-- Open restriction homomorphism `j^* : CH_n(X) →+ CH_n(U)` on Chow groups along an open
immersion `j : U ⟶ X` over `Spec κ`. -/
noncomputable def openPullback (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    {n : ℤ} : ChowGroup X n →+ ChowGroup U n :=
  lift (cycleClass.comp (cyclesOpenPullback κ j)) fun _ hα ↦
    cycleClass_eq_zero_iff.mpr (cyclesOpenPullback_mem_ratEquiv κ j hα)

/-- Defining equation for `ChowGroup.openPullback`. -/
theorem openPullback_def (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] {n : ℤ} :
    openPullback κ j (n := n) =
      lift (cycleClass.comp (cyclesOpenPullback κ j)) fun _ hα ↦
        cycleClass_eq_zero_iff.mpr (cyclesOpenPullback_mem_ratEquiv κ j hα) := (rfl)

@[simp] lemma openPullback_cycleClass (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    {n : ℤ} (α : cyclesOfDimension X n) :
    openPullback κ j (cycleClass α) = cycleClass (cyclesOpenPullback κ j α) :=
  lift_cycleClass _ _ α

end ChowGroup

end RatEquivOpenPullback

/-! ### 4. Right-exact localization sequence and low-dimension excision for Chow groups -/
section LocalizationExact

/-- On any scheme `Z`, if `topologicalKrullDim Z < n` (`n : ℕ`), then `Z_{(n)} = ∅`. -/
theorem pointsOfDimension_eq_empty_of_topologicalKrullDim_lt {Z : Scheme.{u}} {n : ℕ}
    (hdim : topologicalKrullDim Z < n) : pointsOfDimension Z n = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  rcases mem_pointsOfDimension.mp hz with ⟨m, hm, hmn⟩; obtain rfl := Int.ofNat.inj hmn
  have hle : (Order.height z : WithBot ℕ∞) ≤ topologicalKrullDim Z :=
    (TauCeti.height_eq_topologicalKrullDim_closure_singleton z).trans_le
      isClosed_closure.isClosedEmbedding_subtypeVal.isInducing.topologicalKrullDim_le
  rw [hm] at hle; exact not_lt_of_ge hle hdim

namespace ChowGroup

/-- If `Z_{(n)} = ∅`, then `CH_n(Z)` is trivial (`Subsingleton`). -/
theorem subsingleton_of_pointsOfDimension_eq_empty {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    {n : ℤ} (hZ : pointsOfDimension Z n = ∅) : Subsingleton (ChowGroup Z n) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨α, rfl⟩ := cycleClass_surjective a; obtain ⟨β, rfl⟩ := cycleClass_surjective b
  congr 1; apply Subtype.ext; ext z
  have hαz : z ∉ (α : AlgebraicCycle Z ℤ).support := fun hz ↦
    (hZ ▸ mem_cyclesOfDimension_iff.mp α.2 hz : z ∈ (∅ : Set Z))
  have hβz : z ∉ (β : AlgebraicCycle Z ℤ).support := fun hz ↦
    (hZ ▸ mem_cyclesOfDimension_iff.mp β.2 hz : z ∈ (∅ : Set Z))
  rw [Function.notMem_support.mp hαz, Function.notMem_support.mp hβz]

/-- If `topologicalKrullDim Z < n` (`n : ℕ`), then `CH_n(Z)` is trivial (`Subsingleton`). -/
theorem subsingleton_of_topologicalKrullDim_lt {Z : Scheme.{u}} [IsLocallyNoetherian Z] {n : ℕ}
    (hdim : topologicalKrullDim Z < n) : Subsingleton (ChowGroup Z n) :=
  subsingleton_of_pointsOfDimension_eq_empty
    (pointsOfDimension_eq_empty_of_topologicalKrullDim_lt hdim)
section Functoriality

variable (κ : Type u) [Field κ] {U X Y : Scheme.{u}}
  [Scheme.Over U (Spec (.of κ))] [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
  [LocallyOfFiniteType (U ↘ Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
  [IsLocallyNoetherian U] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- Chow open restriction along the identity is the identity on `CH_n(X)`. -/
@[simp] theorem openPullback_id {n : ℤ} :
    openPullback κ (𝟙 X) (n := n) = AddMonoidHom.id (ChowGroup X n) := by ext α; simp

/-- Chow open restriction is contravariantly functorial: `(j ≫ j')^* = j^* ∘ (j')^*`. -/
theorem openPullback_comp (j : U ⟶ X) (j' : X ⟶ Y) [Scheme.Hom.IsOver j (Spec (.of κ))]
    [Scheme.Hom.IsOver j' (Spec (.of κ))] [IsOpenImmersion j] [IsOpenImmersion j'] {n : ℤ} :
    openPullback κ (j ≫ j') (n := n) = (openPullback κ j).comp (openPullback κ j') := by
  ext α; simp [cyclesOpenPullback_comp]

/-- If `Set.range i` and `Set.range j` are disjoint, then `j^* ∘ i_* = 0 : CH_n(Z) →+ CH_n(U)`. -/
theorem openPullback_comp_pushforward_eq_zero {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    (hdj : Disjoint (Set.range i) (Set.range j)) {n : ℤ} :
    (openPullback κ j (n := n)).comp (pushforward i) = 0 := by
  ext γ; simp [cyclesOpenPullback_cyclesPushforward_eq_zero κ i j hdj]

/-- Disjoint closed-immersion Chow pushforwards restrict to zero under `ChowGroup.openPullback`. -/
theorem openPullback_pushforward_eq_zero {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    (hdj : Disjoint (Set.range i) (Set.range j)) {n : ℤ} (c : ChowGroup Z n) :
    openPullback κ j (pushforward i c) = 0 :=
  DFunLike.congr_fun (openPullback_comp_pushforward_eq_zero κ i j hdj) c

end Functoriality
section NoetherianExact

variable (κ : Type u) [Field κ] {Z U X : Scheme.{u}}
  [Scheme.Over U (Spec (.of κ))] [Scheme.Over X (Spec (.of κ))]
  [LocallyOfFiniteType (U ↘ Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  [IsLocallyNoetherian Z] [IsLocallyNoetherian U] [AlgebraicGeometry.IsNoetherian X]

/-- On a Noetherian scheme `X` over `Spec κ`, Chow open restriction `j^* : CH_n(X) →+ CH_n(U)` is
surjective. -/
theorem openPullback_surjective (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    {n : ℤ} : Function.Surjective (openPullback κ j (n := n)) := by
  intro c; obtain ⟨β, rfl⟩ := cycleClass_surjective c
  obtain ⟨α, rfl⟩ := cyclesOpenPullback_surjective κ j β
  exact ⟨cycleClass α, openPullback_cycleClass κ j α⟩

private noncomputable def functionFieldEquivOfIsOpenImmersion {V W : Scheme.{u}} [IsIntegral V]
    [IsIntegral W] (g : V ⟶ W) [IsOpenImmersion g] [IsDominant g] :
    W.functionField ≃+* V.functionField :=
  RingEquiv.ofBijective g.functionFieldMap.hom ⟨g.functionFieldMap.hom.injective, fun s ↦ by
    obtain ⟨a, ha⟩ := g.stalkMap_surjective (genericPoint V) s
    refine ⟨algebraMap (W.presheaf.stalk (g (genericPoint V))) W.functionField a, ?_⟩
    rw [g.functionFieldMap_algebraMap_stalk (genericPoint V) a, ha]
    change (V.presheaf.stalkSpecializes (specializes_rfl (x := genericPoint V))).hom s = s
    simp⟩

omit [IsLocallyNoetherian U] in
private lemma exists_mem_ratEquiv_component_eq (j : U ⟶ X) [j.IsOver (Spec (.of κ))]
    [IsOpenImmersion j] {n : ℤ} {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V]
    (ι : V ⟶ U) [IsClosedImmersion ι] (hV : genericPoint V ∈ pointsOfDimension V (n + 1))
    (s : V.functionFieldˣ) :
    ∃ γ : cyclesOfDimension X n, γ ∈ RatEquiv X n ∧
      ∀ u : U, (γ : AlgebraicCycle X ℤ) (j u) =
        AlgebraicCycle.map ι height height (AlgebraicCycle.div s) u := by
  let ξ : X := j (ι (genericPoint V))
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {ξ}, isClosed_closure⟩
  have hrange : Set.range (ι ≫ j) ⊆ (⟨closure {ξ}, isClosed_closure⟩ : Closeds X) := by
    rintro _ ⟨v, rfl⟩; exact specializes_iff_mem_closure.mp
      (((genericPoint_specializes v).map ι.continuous).map j.continuous)
  have hker : I.subschemeι.ker ≤ (ι ≫ j).ker :=
    I.ker_subschemeι.trans_le (Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ hrange)
  let g : V ⟶ I.subscheme := IsClosedImmersion.lift I.subschemeι (ι ≫ j) hker
  have hg_fac : g ≫ I.subschemeι = ι ≫ j := IsClosedImmersion.lift_fac I.subschemeι (ι ≫ j) hker
  let p₁ : pullback I.subschemeι j ⟶ I.subscheme := pullback.fst I.subschemeι j
  let p₂ : pullback I.subschemeι j ⟶ U := pullback.snd I.subschemeι j
  let h : V ⟶ pullback I.subschemeι j := pullback.lift g ι hg_fac
  have hh₂ : h ≫ p₂ = ι := pullback.lift_snd g ι hg_fac
  have : IsClosedImmersion (h ≫ p₂) := by rw [hh₂]; infer_instance
  have : IsClosedImmersion h := IsClosedImmersion.of_comp h p₂
  have : IsReduced (pullback I.subschemeι j) := isReduced_of_isOpenImmersion p₁
  have : Surjective h := ⟨fun z ↦ by
    have hzX : j (p₂ z) ∈ closure {ξ} := by
      have heq : I.subschemeι (p₁ z) = j (p₂ z) := by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      have hmem : I.subschemeι (p₁ z) ∈ Set.range I.subschemeι := ⟨p₁ z, rfl⟩
      rw [← heq]; rwa [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
    have hzU : p₂ z ∈ j ⁻¹' closure {j (ι (genericPoint V))} := hzX
    rw [j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous,
      ← Set.image_singleton, j.isOpenEmbedding.injective.preimage_image] at hzU
    obtain ⟨v, hv⟩ : p₂ z ∈ Set.range ι :=
      ι.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨genericPoint V, rfl⟩) hzU
    exact ⟨v, p₂.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hh₂, hv])⟩⟩
  have : IsIso h := isIso_of_isClosedImmersion_of_surjective h
  have hg_eq : g = h ≫ p₁ := (pullback.lift_fst g ι hg_fac).symm
  have : IsOpenImmersion g := by rw [hg_eq]; infer_instance
  have : IsDominant g := IsOpenImmersion.isDominant g
  let eFF := functionFieldEquivOfIsOpenImmersion g
  let sBar : I.subscheme.functionFieldˣ := (Units.mapEquiv eFF.toMulEquiv).symm s
  have hsBar : g.functionFieldMap (sBar : I.subscheme.functionField) = (s : V.functionField) :=
    congrArg Units.val ((Units.mapEquiv eFF.toMulEquiv).apply_symm_apply s)
  have hgenI : genericPoint I.subscheme ∈ pointsOfDimension I.subscheme (n + 1) := by
    have hξ : I.subschemeι (genericPoint I.subscheme) = ξ :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton ξ
    rwa [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height I.subschemeι, hξ,
      height_apply_eq_height_of_isOpenImmersion κ j, Scheme.Hom.height_apply_eq_height ι,
      ← mem_pointsOfDimension]
  let _ : I.subscheme.Over (Spec (.of κ)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of κ))⟩
  have : LocallyOfFiniteType (I.subscheme ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType I.subschemeι (X ↘ Spec (.of κ))
      inferInstance inferInstance
  obtain ⟨d, hd_ht, hd_eq⟩ := mem_pointsOfDimension.mp hgenI
  have hdimI : topologicalKrullDim I.subscheme = d := by
    have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
      κ (X := I.subscheme) (genericPoint I.subscheme)
    rw [coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint, hd_ht] at hsum
    simpa using hsum.symm
  have hmemX : AlgebraicCycle.map I.subschemeι height height (AlgebraicCycle.div sBar) ∈
      cyclesOfDimension X n := by
    rw [mem_cyclesOfDimension_iff, AlgebraicCycle.support_map_height_of_isClosedImmersion]
    rintro _ ⟨y, hy, rfl⟩
    have hy1 : Order.coheight y = 1 := by
      by_contra hne; exact hy ((AlgebraicCycle.div_apply sBar y).trans
        (Scheme.ord_eq_zero_of_coheight_neq_one hne _))
    have hmem_y : y ∈ pointsOfDimension I.subscheme (d - 1) :=
      (coheight_eq_one_iff_mem_pointsOfDimension κ hdimI).mp hy1
    rw [show (d : ℤ) - 1 = n by omega] at hmem_y
    rwa [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height, ← mem_pointsOfDimension]
  refine ⟨⟨_, hmemX⟩, mem_ratEquiv_of_coe_eq_map_div I.subschemeι hgenI sBar rfl, fun u ↦ ?_⟩
  by_cases hu : u ∈ Set.range ι
  · obtain ⟨v, rfl⟩ := hu
    have hgv : I.subschemeι (g v) = j (ι v) := by
      rw [← Scheme.Hom.comp_apply, hg_fac, Scheme.Hom.comp_apply]
    rw [← hgv, AlgebraicCycle.map_height_apply_of_isClosedImmersion,
      AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
      AlgebraicCycle.div_apply, ← hsBar, TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap g]
  · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hu,
      AlgebraicCycle.map_apply_eq_zero_of_notMem_range]
    rintro ⟨y, hy⟩; obtain ⟨z, -, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback y u hy
    obtain ⟨v, rfl⟩ := ‹Surjective h›.surj z
    exact hu ⟨v, by rw [← hh₂, Scheme.Hom.comp_apply, hz₂]⟩

/-- On a Noetherian scheme `X` over `Spec κ`, every `n`-cycle on `U` rationally equivalent to zero
is the open restriction of an `n`-cycle on `X` rationally equivalent to zero. -/
theorem exists_mem_ratEquiv_cyclesOpenPullback_eq (j : U ⟶ X) [j.IsOver (Spec (.of κ))]
    [IsOpenImmersion j] {n : ℤ} {β : cyclesOfDimension U n} (hβ : β ∈ RatEquiv U n) :
    ∃ γ ∈ RatEquiv X n, cyclesOpenPullback κ j γ = β := by
  have : CompactSpace U := (IsOpenImmersion.isNoetherian j).toCompactSpace
  obtain ⟨G, hG⟩ := mem_ratEquiv_iff.mp hβ
  have hfinG : Finite G.ι :=
    Set.finite_univ_iff.mp (G.locallyFinite.finite_nonempty_of_compact.subset fun m _ ↦
      ⟨G.i m (genericPoint (G.W m)), genericPoint (G.W m), rfl⟩)
  let _ := Fintype.ofFinite G.ι
  choose γ hγ_rat hγ_eq using fun m : G.ι ↦
    exists_mem_ratEquiv_component_eq κ j (G.i m) (G.genericPoint_mem m) (G.r m)
  refine ⟨∑ m : G.ι, γ m, sum_mem fun m _ ↦ hγ_rat m, ?_⟩
  ext u
  change ((cyclesOfDimension U n).subtype (cyclesOpenPullback κ j (∑ m : G.ι, γ m))) u =
    (β : AlgebraicCycle U ℤ) u
  rw [map_sum, map_sum, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply, ← hG,
    RatEquivFamily.cycle_apply, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [AddSubgroup.subtype_apply, cyclesOpenPullback_apply, hγ_eq m u, G.component_def]

/-- **Chow Localization Exactness (Kernel Equals Image).** On a Noetherian scheme `X` locally of
finite type over `Spec κ`, if `i : Z ⟶ X` is a closed immersion and `j : U ⟶ X` is a complementary
open immersion over `Spec κ`, then `ker(j^*) = range(i_*)` in `CH_n(X)`. -/
theorem ker_openPullback_eq_range_pushforward (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (hij : IsCompl (Set.range i) (Set.range j))
    {n : ℤ} : (openPullback κ j (n := n)).ker = (pushforward i).range := by
  refine le_antisymm ?_ ?_
  · intro c hc; obtain ⟨α, rfl⟩ := cycleClass_surjective c
    rw [AddMonoidHom.mem_ker, openPullback_cycleClass, cycleClass_eq_zero_iff] at hc
    obtain ⟨γ, hγ_rat, hγ_eq⟩ := exists_mem_ratEquiv_cyclesOpenPullback_eq κ j hc
    obtain ⟨δ, hδ⟩ : α - γ ∈ (cyclesPushforward i).range := by
      rw [← ker_cyclesOpenPullback_eq_range_cyclesPushforward κ i j hij, AddMonoidHom.mem_ker,
        map_sub, hγ_eq, sub_self]
    exact ⟨cycleClass δ, by
      rw [pushforward_cycleClass, hδ, map_sub, cycleClass_eq_zero_iff.mpr hγ_rat, sub_zero]⟩
  · rintro _ ⟨d, rfl⟩; exact openPullback_pushforward_eq_zero κ i j hij.disjoint d

/-- Exactness of `CH_n(Z) →[i_*] CH_n(X) →[j^*] CH_n(U)` (`Function.Exact`). -/
theorem exact_pushforward_openPullback (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (hij : IsCompl (Set.range i) (Set.range j))
    {n : ℤ} : Function.Exact (pushforward i (k := n)) (openPullback κ j) :=
  AddMonoidHom.exact_iff.mpr (ker_openPullback_eq_range_pushforward κ i j hij)

/-- Canonical isomorphism `(CH_n(X) ⧸ range(i_*)) ≃+ CH_n(U)` induced by the right-exact Chow
localization sequence. -/
noncomputable def quotientRangePushforwardEquiv (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (hij : IsCompl (Set.range i) (Set.range j))
    {n : ℤ} : (ChowGroup X n ⧸ (pushforward i (k := n)).range) ≃+ ChowGroup U n :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (ker_openPullback_eq_range_pushforward κ i j hij).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (openPullback κ j) (openPullback_surjective κ j))

/-- Defining equation for `ChowGroup.quotientRangePushforwardEquiv`. -/
theorem quotientRangePushforwardEquiv_def (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (hij : IsCompl (Set.range i) (Set.range j))
    {n : ℤ} : quotientRangePushforwardEquiv κ i j hij (n := n) =
      (QuotientAddGroup.quotientAddEquivOfEq
        (ker_openPullback_eq_range_pushforward κ i j hij).symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective (openPullback κ j)
          (openPullback_surjective κ j)) := (rfl)

@[simp] lemma quotientRangePushforwardEquiv_mk (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (hij : IsCompl (Set.range i) (Set.range j))
    {n : ℤ} (c : ChowGroup X n) :
    quotientRangePushforwardEquiv κ i j hij (QuotientAddGroup.mk c) = openPullback κ j c := (rfl)

/-- **Low-Dimension Excision Isomorphism.** When `Z_{(n)} = ∅`, open restriction induces an
isomorphism of Chow groups `j^* : CH_n(X) ≃+ CH_n(U)`. -/
noncomputable def openPullbackEquiv (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (hij : IsCompl (Set.range i) (Set.range j))
    {n : ℤ} (hZ : pointsOfDimension Z n = ∅) : ChowGroup X n ≃+ ChowGroup U n :=
  AddEquiv.ofBijective (openPullback κ j) ⟨by
    rw [injective_iff_map_eq_zero]; intro c hc
    obtain ⟨d, rfl⟩ : c ∈ (pushforward i (k := n)).range := by
      rwa [← ker_openPullback_eq_range_pushforward κ i j hij]
    have := subsingleton_of_pointsOfDimension_eq_empty hZ
    rw [Subsingleton.elim d 0, map_zero], openPullback_surjective κ j⟩

/-- Defining equation for `ChowGroup.openPullbackEquiv`. -/
theorem openPullbackEquiv_def (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (hij : IsCompl (Set.range i) (Set.range j))
    {n : ℤ} (hZ : pointsOfDimension Z n = ∅) :
    (openPullbackEquiv κ i j hij hZ : ChowGroup X n →+ ChowGroup U n) = openPullback κ j := (rfl)

@[simp] lemma openPullbackEquiv_apply (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (hij : IsCompl (Set.range i) (Set.range j))
    {n : ℤ} (hZ : pointsOfDimension Z n = ∅) (c : ChowGroup X n) :
    openPullbackEquiv κ i j hij hZ c = openPullback κ j c := (rfl)

/-- Low-dimension excision isomorphism `CH_n(X) ≃+ CH_n(U)` when `topologicalKrullDim Z < n`. -/
noncomputable def openPullbackEquivOfTopologicalKrullDimLt (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {n : ℕ} (hdim : topologicalKrullDim Z < n) :
    ChowGroup X n ≃+ ChowGroup U n :=
  openPullbackEquiv κ i j hij (pointsOfDimension_eq_empty_of_topologicalKrullDim_lt hdim)

/-- Defining equation for `ChowGroup.openPullbackEquivOfTopologicalKrullDimLt`. -/
theorem openPullbackEquivOfTopologicalKrullDimLt_def (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {n : ℕ} (hdim : topologicalKrullDim Z < n) :
    openPullbackEquivOfTopologicalKrullDimLt κ i j hij hdim =
      openPullbackEquiv κ i j hij
        (pointsOfDimension_eq_empty_of_topologicalKrullDim_lt hdim) := (rfl)

@[simp] lemma openPullbackEquivOfTopologicalKrullDimLt_apply (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {n : ℕ} (hdim : topologicalKrullDim Z < n)
    (c : ChowGroup X n) :
    openPullbackEquivOfTopologicalKrullDimLt κ i j hij hdim c = openPullback κ j c := (rfl)

end NoetherianExact
end ChowGroup
end LocalizationExact
end TauCeti.AlgebraicGeometry.Chow

/-! ### 5. Structural instances on `𝔸¹_κ`, `𝔾_{m,κ}`, and the origin subscheme -/

namespace AlgebraicGeometry
/-- Canonical `Spec κ`-scheme structure on the punctured affine line `𝔾_{m,κ}`. -/
noncomputable instance instOverPuncturedAffineLine (κ : Type u) [Field κ] :
    (puncturedAffineLine κ).Over (Spec (.of κ)) := ⟨puncturedAffineLineHom κ⟩

/-- `puncturedAffineLineι κ` is a morphism over `Spec κ`. -/
instance instIsOverPuncturedAffineLineι (κ : Type u) [Field κ] :
    (puncturedAffineLineι κ).IsOver (Spec (.of κ)) where
  comp_over := by rw [specOverSpec_over]; exact (puncturedAffineLineHom_def κ).symm

/-- The structure morphism of `𝔾_{m,κ}` over `Spec κ` is locally of finite type. -/
instance instLocallyOfFiniteTypePuncturedAffineLine (κ : Type u) [Field κ] :
    LocallyOfFiniteType (puncturedAffineLine κ ↘ Spec (.of κ)) := by
  change LocallyOfFiniteType (puncturedAffineLineHom κ); infer_instance

/-- Over any field `κ`, the punctured affine line `𝔾_{m,κ}` is a Noetherian scheme. -/
instance instIsNoetherianPuncturedAffineLine (κ : Type u) [Field κ] :
    AlgebraicGeometry.IsNoetherian (puncturedAffineLine κ) :=
  IsOpenImmersion.isNoetherian (puncturedAffineLineι κ)

/-- Over any field `κ`, the punctured affine line `𝔾_{m,κ}` is an integral scheme. -/
instance instIsIntegralPuncturedAffineLine (κ : Type u) [Field κ] :
    IsIntegral (puncturedAffineLine κ) := by
  have := isReduced_of_isOpenImmersion (puncturedAffineLineι κ)
  have := IsOpenImmersion.irreducibleSpace (puncturedAffineLineι κ)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The origin subscheme `Spec (κ[X] ⧸ (X))` has a unique point. -/
noncomputable scoped instance instUniqueSpecQuotientSpanX (κ : Type u) [Field κ] :
    Unique (Spec (.of (κ[X] ⧸ Ideal.span ({Polynomial.X} : Set κ[X])))) :=
  let e := (Ideal.quotientEquivAlgOfEq κ (by simp : Ideal.span ({Polynomial.X} : Set κ[X]) =
    Ideal.span {Polynomial.X - Polynomial.C 0})).toRingEquiv.trans
    (Polynomial.quotientSpanXSubCAlgEquiv (0 : κ)).toRingEquiv
  let _ : Unique ↥(Scheme.Spec.obj (Opposite.op (.of κ))) :=
    inferInstanceAs (Unique (PrimeSpectrum κ))
  (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom.homeomorph.symm.unique
end AlgebraicGeometry

/-! ### 6. Chow groups of `𝔸¹_κ` and `𝔾_{m,κ}` and non-injectivity of closed pushforward -/

namespace TauCeti.AlgebraicGeometry.Chow
/-- For any locally Noetherian scheme `X` with a unique point, `CH_0(X) ≃+ ℤ` is nontrivial. -/
instance ChowGroup.instNontrivialZeroOfUnique {X : Scheme.{u}} [IsLocallyNoetherian X] [Unique X] :
    Nontrivial (ChowGroup X 0) := (ChowGroup.equivIntOfUnique X).toEquiv.nontrivial

section AffineLineWitness
open scoped AlgebraicGeometry
private noncomputable def evalAtGenericPoint (X : Scheme.{u}) [IrreducibleSpace X] {n : ℤ} :
    cyclesOfDimension X n →+ ℤ :=
  { toFun α := (α : AlgebraicCycle X ℤ) (genericPoint X), map_zero' := rfl, map_add' _ _ := rfl }

@[simp] private lemma evalAtGenericPoint_apply (X : Scheme.{u}) [IrreducibleSpace X] {n : ℤ}
    (α : cyclesOfDimension X n) :
    evalAtGenericPoint X α = (α : AlgebraicCycle X ℤ) (genericPoint X) := (rfl)

variable (κ : Type u) [Field κ]

/-- The affine line `Spec κ[X]` over a field `κ` has topological Krull dimension `1`. -/
theorem topologicalKrullDim_spec_polynomial : topologicalKrullDim (Spec (.of κ[X])) = 1 := by
  change topologicalKrullDim (PrimeSpectrum κ[X]) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- The generic-point prime cycle `[η]` of `Spec κ[X]` has dimension `1`. -/
theorem primeCycle_genericPoint_spec_polynomial_mem_cyclesOfDimension_one :
    AlgebraicCycle.primeCycle (genericPoint (Spec (.of κ[X]))) ∈
      cyclesOfDimension (Spec (.of κ[X])) 1 := by
  rw [mem_cyclesOfDimension_iff, AlgebraicCycle.support_primeCycle, Set.singleton_subset_iff]
  exact (mem_pointsOfDimension_iff_eq_genericPoint κ (topologicalKrullDim_spec_polynomial κ)).mpr
    rfl

/-- Isomorphism `CH_1(𝔸¹_κ) ≃+ ℤ` evaluating `1`-cycles at the generic point of `Spec κ[X]`. -/
noncomputable def chowGroupSpecPolynomialOneEquivInt : ChowGroup (Spec (.of κ[X])) 1 ≃+ ℤ :=
  let A : Scheme.{u} := Spec (.of κ[X])
  have hdim : topologicalKrullDim A = 1 := topologicalKrullDim_spec_polynomial κ
  have hrat : RatEquiv A 1 = ⊥ := ratEquiv_eq_bot_of_pointsOfDimension_eq_empty A <|
    pointsOfDimension_eq_empty_of_topologicalKrullDim_lt (n := 2) (by rw [hdim]; decide)
  have hpt (x : A) : x ∈ pointsOfDimension A 1 ↔ x = genericPoint A :=
    mem_pointsOfDimension_iff_eq_genericPoint κ hdim (n := 1) (x := x)
  AddMonoidHom.toAddEquiv
    (ChowGroup.lift (evalAtGenericPoint A) (by rw [hrat]; exact bot_le))
    (zmultiplesHom (ChowGroup A 1) (cycleClass ⟨AlgebraicCycle.primeCycle (genericPoint A),
      primeCycle_genericPoint_spec_polynomial_mem_cyclesOfDimension_one κ⟩))
    (ChowGroup.hom_ext <| by
      ext α; rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        ChowGroup.lift_cycleClass, evalAtGenericPoint_apply, zmultiplesHom_apply, ← map_zsmul,
        AddMonoidHom.id_apply]
      congr 1; apply Subtype.ext; ext x
      rw [AddSubgroup.coe_zsmul, Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply,
        smul_eq_mul]
      by_cases hx : x = genericPoint A
      · subst hx; simp
      · rw [AlgebraicCycle.primeCycle_apply_of_ne hx, mul_zero]; by_contra hne
        exact hx ((hpt x).mp (mem_cyclesOfDimension_iff.mp α.2 (Ne.symm hne))))
    (by ext; rw [AddMonoidHom.comp_apply, zmultiplesHom_apply, one_smul, ChowGroup.lift_cycleClass,
      evalAtGenericPoint_apply, AlgebraicCycle.primeCycle_apply_self, AddMonoidHom.id_apply])

/-- Defining evaluation of `chowGroupSpecPolynomialOneEquivInt` on `cycleClass α`. -/
@[simp] theorem chowGroupSpecPolynomialOneEquivInt_cycleClass
    (α : cyclesOfDimension (Spec (.of κ[X])) 1) :
    chowGroupSpecPolynomialOneEquivInt κ (cycleClass α) =
      (α : AlgebraicCycle (Spec (.of κ[X])) ℤ) (genericPoint (Spec (.of κ[X]))) :=
  ChowGroup.lift_cycleClass (evalAtGenericPoint (Spec (.of κ[X]))) _ α

/-- Inverse of `chowGroupSpecPolynomialOneEquivInt`, sending `m : ℤ` to `m • [η]`. -/
@[simp] theorem chowGroupSpecPolynomialOneEquivInt_symm_apply (m : ℤ) :
    (chowGroupSpecPolynomialOneEquivInt κ).symm m =
      m • cycleClass ⟨AlgebraicCycle.primeCycle (genericPoint (Spec (.of κ[X]))),
        primeCycle_genericPoint_spec_polynomial_mem_cyclesOfDimension_one κ⟩ := (rfl)

/-- `CH_1(𝔸¹_κ)` is nontrivial over every field `κ`. -/
@[instance] theorem nontrivial_chowGroup_spec_polynomial_one :
    Nontrivial (ChowGroup (Spec (.of κ[X])) 1) :=
  (chowGroupSpecPolynomialOneEquivInt κ).symm.toEquiv.injective.nontrivial

/-- Low-dimension excision isomorphism `j_0^* : CH_1(𝔸¹_κ) ≃+ CH_1(𝔾_{m,κ})`. -/
noncomputable def openPullbackPuncturedAffineLineOneEquiv :
    ChowGroup (Spec (.of κ[X])) 1 ≃+ ChowGroup (puncturedAffineLine κ) 1 :=
  ChowGroup.openPullbackEquiv κ (affineLineOriginι κ) (puncturedAffineLineι κ)
    (isCompl_range_puncturedAffineLineι_affineLineOriginι κ).symm <| by
      refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
      obtain ⟨m, hm, hm1⟩ := mem_pointsOfDimension.mp hz
      have hz0 : Order.height z = 0 := height_eq_zero.mpr fun y _ ↦ (Subsingleton.elim z y).le
      rw [hz0] at hm; norm_cast at hm; omega

/-- Defining equation for `Chow.openPullbackPuncturedAffineLineOneEquiv`. -/
theorem openPullbackPuncturedAffineLineOneEquiv_def :
    (openPullbackPuncturedAffineLineOneEquiv κ :
      ChowGroup (Spec (.of κ[X])) 1 →+ ChowGroup (puncturedAffineLine κ) 1) =
      ChowGroup.openPullback κ (puncturedAffineLineι κ) := (rfl)

@[simp] lemma openPullbackPuncturedAffineLineOneEquiv_apply (c : ChowGroup (Spec (.of κ[X])) 1) :
    openPullbackPuncturedAffineLineOneEquiv κ c =
      ChowGroup.openPullback κ (puncturedAffineLineι κ) c := (rfl)

/-- Open restriction `j_0^* : CH_1(𝔸¹_κ) → CH_1(𝔾_{m,κ})` is bijective. -/
theorem bijective_openPullback_puncturedAffineLineι_one :
    Function.Bijective (ChowGroup.openPullback κ (puncturedAffineLineι κ) (n := 1)) :=
  (openPullbackPuncturedAffineLineOneEquiv κ).bijective

/-- Isomorphism `CH_1(𝔾_{m,κ}) ≃+ ℤ`. -/
noncomputable def chowGroupPuncturedAffineLineOneEquivInt :
    ChowGroup (puncturedAffineLine κ) 1 ≃+ ℤ :=
  (openPullbackPuncturedAffineLineOneEquiv κ).symm.trans (chowGroupSpecPolynomialOneEquivInt κ)

/-- Defining equation for `Chow.chowGroupPuncturedAffineLineOneEquivInt`. -/
theorem chowGroupPuncturedAffineLineOneEquivInt_def :
    chowGroupPuncturedAffineLineOneEquivInt κ =
      (openPullbackPuncturedAffineLineOneEquiv κ).symm.trans
        (chowGroupSpecPolynomialOneEquivInt κ) := (rfl)

/-- Evaluation of `chowGroupPuncturedAffineLineOneEquivInt` via excision and `CH_1(𝔸¹_κ) ≃+ ℤ`. -/
@[simp] theorem chowGroupPuncturedAffineLineOneEquivInt_apply
    (c : ChowGroup (puncturedAffineLine κ) 1) :
    chowGroupPuncturedAffineLineOneEquivInt κ c =
      chowGroupSpecPolynomialOneEquivInt κ ((openPullbackPuncturedAffineLineOneEquiv κ).symm c) :=
  (rfl)

/-- Inverse of `chowGroupPuncturedAffineLineOneEquivInt` via `CH_1(𝔸¹_κ) ≃+ ℤ` and excision. -/
@[simp] theorem chowGroupPuncturedAffineLineOneEquivInt_symm_apply (m : ℤ) :
    (chowGroupPuncturedAffineLineOneEquivInt κ).symm m =
      openPullbackPuncturedAffineLineOneEquiv κ ((chowGroupSpecPolynomialOneEquivInt κ).symm m) :=
  (rfl)

/-- `CH_1(𝔾_{m,κ})` is nontrivial over every field `κ`. -/
@[instance] theorem nontrivial_chowGroup_puncturedAffineLine_one :
    Nontrivial (ChowGroup (puncturedAffineLine κ) 1) :=
  (chowGroupPuncturedAffineLineOneEquivInt κ).symm.toEquiv.injective.nontrivial

/-- The Weil divisor class group `Cl(𝔸¹_κ)` of `Spec κ[X]` is trivial (`Subsingleton`). -/
theorem subsingleton_classGroup_spec_polynomial :
    Subsingleton (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme
      (Spec (.of κ[X]))).ClassGroup := by
  let A : Scheme.{u} := Spec (.of κ[X])
  let S := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme A
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  suffices h0 : ∀ c : S.ClassGroup, c = 0 by rw [h0 c₁, h0 c₂]
  intro c; obtain ⟨D, rfl⟩ := S.divisorClass_surjective c
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add d₁ d₂ hd₁ hd₂ => rw [map_add, hd₁, hd₂, add_zero]
  | single y m =>
    rw [show Finsupp.single y m = m • Finsupp.single y (1 : ℤ) by ext z; simp, map_zsmul]
    suffices hy : S.divisorClass (Finsupp.single y 1) = 0 by rw [hy, smul_zero]
    let p : PrimeSpectrum κ[X] := y.1
    have hp_ne_bot : p.asIdeal ≠ ⊥ := fun hbot ↦ by
      have hmax : IsMax (y.1 : A) := fun z hyz ↦ by
        have hsub : z.asIdeal ≤ p.asIdeal :=
          (PrimeSpectrum.le_iff_specializes (z : PrimeSpectrum κ[X]) p).mpr hyz
        have hzeq : z = y.1 := PrimeSpectrum.ext ((le_bot_iff.mp (hbot ▸ hsub)).trans hbot.symm)
        exact le_of_eq hzeq
      exact zero_ne_one ((coheight_eq_zero.mpr hmax).symm.trans y.2)
    obtain ⟨f, hf_span⟩ := IsPrincipalIdealRing.principal p.asIdeal
    have hf_ideal : Ideal.span ({f} : Set κ[X]) = p.asIdeal := hf_span.symm
    have hf_ne : f ≠ 0 := by rintro rfl; exact hp_ne_bot (by simpa using hf_span)
    let e := (Scheme.ΓSpecIso (.of κ[X])).symm.commRingCatIsoToRingEquiv
    let a : Γ(A, ⊤) := e f
    have ha_ne : a ≠ 0 := (map_ne_zero_iff e e.injective).mpr hf_ne
    let r_a : A.functionFieldˣ :=
      Units.mk0 (A.germToFunctionField ⊤ a) (AlgebraicCycle.germToFunctionField_top_ne_zero ha_ne)
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.divisorClass_eq_zero_iff,
      S.mem_principalSubgroup]
    refine ⟨Additive.ofMul r_a,
      TauCeti.AlgebraicGeometry.SchemeWeilDivisor.toAlgebraicCycle_injective ?_⟩
    rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.toAlgebraicCycle_principalDivisor,
      ← AlgebraicCycle.subschemeCycle_ofIdealTop_span_singleton ha_ne]
    have hI : Scheme.IdealSheafData.ofIdealTop (X := A) (Ideal.span {a}) =
        Scheme.IdealSheafData.vanishingIdeal ⟨closure {y.1}, isClosed_closure⟩ := by
      have hsupp : (Scheme.IdealSheafData.ofIdealTop (X := A) (Ideal.span {a})).support =
          ⟨closure {y.1}, isClosed_closure⟩ := by
        ext z
        let q : PrimeSpectrum κ[X] := z
        have hzbo : z ∈ A.basicOpen a ↔ f ∉ q.asIdeal := by
          have heq : q ∈ (Spec (.of κ[X])).basicOpen ((Scheme.ΓSpecIso (.of κ[X])).inv f) ↔
              q ∈ PrimeSpectrum.basicOpen f :=
            of_eq (congrArg (q ∈ ·) (basicOpen_eq_of_affine (R := .of κ[X]) f))
          exact heq.trans (PrimeSpectrum.mem_basicOpen f q)
        rw [Scheme.IdealSheafData.coe_support_ofIdealTop, A.zeroLocus_span,
          Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe, hzbo, not_not,
          ← Ideal.span_singleton_le_iff_mem, hf_ideal]
        exact (PrimeSpectrum.le_iff_specializes p q).trans specializes_iff_mem_closure
      have hrad : (Ideal.span {a}).IsRadical := fun b ⟨k, hbk⟩ ↦ by
        rw [Ideal.mem_span_singleton] at hbk ⊢; obtain ⟨c, hc⟩ := hbk
        have hmem : e.symm b ^ k ∈ p.asIdeal := by
          rw [← map_pow, hc, map_mul, e.symm_apply_apply, ← hf_ideal, Ideal.mem_span_singleton]
          exact ⟨e.symm c, rfl⟩
        have hmem1 := p.isPrime.mem_of_pow_mem k hmem
        rw [← hf_ideal, Ideal.mem_span_singleton] at hmem1; obtain ⟨d, hd⟩ := hmem1
        exact ⟨e d, by rw [← e.apply_symm_apply b, hd, map_mul]⟩
      rw [← hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
      exact Scheme.IdealSheafData.ext_of_isAffine (by simpa using hrad.radical.symm)
    rw [hI, AlgebraicCycle.subschemeCycle_vanishingIdeal_closure_singleton]
    ext z; by_cases hzy : z = y.1
    · subst hzy
      rw [AlgebraicCycle.primeCycle_apply_self, show (y.1 : A) = y from rfl,
        TauCeti.AlgebraicGeometry.SchemeWeilDivisor.toAlgebraicCycle_apply, Finsupp.single_eq_same]
    · rw [AlgebraicCycle.primeCycle_apply_of_ne hzy]
      by_cases hz1 : Order.coheight z = 1
      · rw [show z = (⟨z, hz1⟩ : TauCeti.AlgebraicGeometry.CodimensionOnePoint A) from rfl,
          TauCeti.AlgebraicGeometry.SchemeWeilDivisor.toAlgebraicCycle_apply]
        exact (Finsupp.single_eq_of_ne fun h ↦ hzy (congrArg Subtype.val h)).symm
      · exact (TauCeti.AlgebraicGeometry.SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one
          (Finsupp.single y 1) z hz1).symm

/-- `CH_0(𝔸¹_κ) = 0` (`Subsingleton`) over every field `κ`. -/
@[instance] theorem subsingleton_chowGroup_spec_polynomial_zero :
    Subsingleton (ChowGroup (Spec (.of κ[X])) 0) := by
  have := subsingleton_classGroup_spec_polynomial κ
  have hsub : Subsingleton (ChowGroup (Spec (.of κ[X])) ((1 : ℕ) - 1)) :=
    (classGroupEquivChowGroup κ (topologicalKrullDim_spec_polynomial κ)).symm.injective.subsingleton
  simpa using hsub

/-- `CH_0(𝔾_{m,κ}) = 0` (`Subsingleton`) over every field `κ`. -/
@[instance] theorem subsingleton_chowGroup_puncturedAffineLine_zero :
    Subsingleton (ChowGroup (puncturedAffineLine κ) 0) :=
  (ChowGroup.openPullback_surjective κ (puncturedAffineLineι κ) (n := 0)).subsingleton

/-- `CH_0(Spec κ)` is nontrivial (`CH_0(Spec κ) ≃+ ℤ`). -/
theorem nontrivial_chowGroup_spec_field_zero : Nontrivial (ChowGroup (Spec (.of κ)) 0) :=
  inferInstance

/-- `CH_0(Spec (κ[X] ⧸ (X)))` is nontrivial (`CH_0 ≃+ ℤ`). -/
theorem nontrivial_chowGroup_affineLineOrigin_zero :
    Nontrivial (ChowGroup (Spec (.of (κ[X] ⧸ Ideal.span ({Polynomial.X} : Set κ[X])))) 0) :=
  inferInstance

/-- Cycle-level pushforward `(affineLineOriginι κ)_* : Z_0 → Z_0` is injective. -/
theorem injective_cyclesPushforward_affineLineOriginι_zero :
    Function.Injective (cyclesPushforward (affineLineOriginι κ) (k := 0)) :=
  cyclesPushforward_injective

/-- Chow group pushforward `(affineLineOriginι κ)_* : CH_0 →+ CH_0(𝔸¹_κ)` is the zero map. -/
@[simp] theorem pushforward_affineLineOriginι_zero_eq_zero :
    ChowGroup.pushforward (affineLineOriginι κ) (k := 0) = 0 :=
  AddMonoidHom.ext fun _ ↦ Subsingleton.elim _ _

/-- Chow group pushforward `(affineLineOriginι κ)_* : CH_0 →+ CH_0(𝔸¹_κ)` is not injective. -/
theorem not_injective_pushforward_affineLineOriginι_zero :
    ¬ Function.Injective (ChowGroup.pushforward (affineLineOriginι κ) (k := 0)) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne
    (ChowGroup (Spec (.of (κ[X] ⧸ Ideal.span ({Polynomial.X} : Set κ[X])))) 0)
  exact fun hinj ↦ hab (hinj (Subsingleton.elim _ _))

/-- Closed immersion `ι_0 : Spec κ ⟶ Spec κ[X]` of the origin `T ↦ 0` into `𝔸¹_κ`. -/
noncomputable def affineLineZeroSection : Spec (.of κ) ⟶ Spec (.of κ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

/-- Defining equation for `Chow.affineLineZeroSection`. -/
theorem affineLineZeroSection_def :
    affineLineZeroSection κ = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) := (rfl)

/-- `affineLineZeroSection κ` is a closed immersion of schemes. -/
instance instIsClosedImmersionAffineLineZeroSection :
    IsClosedImmersion (affineLineZeroSection κ) :=
  IsClosedImmersion.spec_of_surjective _ fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩

/-- Cycle-level pushforward `(affineLineZeroSection κ)_* : Z_0(Spec κ) → Z_0(𝔸¹_κ)` is injective. -/
theorem injective_cyclesPushforward_affineLineZeroSection_zero :
    Function.Injective (cyclesPushforward (affineLineZeroSection κ) (k := 0)) :=
  cyclesPushforward_injective

/-- Chow group pushforward `(affineLineZeroSection κ)_* : CH_0(Spec κ) →+ CH_0(𝔸¹_κ)` is zero. -/
@[simp] theorem pushforward_affineLineZeroSection_zero_eq_zero :
    ChowGroup.pushforward (affineLineZeroSection κ) (k := 0) = 0 :=
  AddMonoidHom.ext fun _ ↦ Subsingleton.elim _ _

/-- Chow group pushforward `(affineLineZeroSection κ)_* : CH_0(Spec κ) →+ CH_0(𝔸¹_κ)` is not
injective, contrasting with cycle-level injectivity. -/
theorem not_injective_pushforward_affineLineZeroSection_zero :
    ¬ Function.Injective (ChowGroup.pushforward (affineLineZeroSection κ) (k := 0)) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne (ChowGroup (Spec (.of κ)) 0)
  exact fun hinj ↦ hab (hinj (Subsingleton.elim _ _))

end AffineLineWitness
end TauCeti.AlgebraicGeometry.Chow
