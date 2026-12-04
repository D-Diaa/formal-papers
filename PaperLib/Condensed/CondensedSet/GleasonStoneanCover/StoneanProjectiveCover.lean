/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Condensed.Basic
public import Mathlib.Topology.Category.Stonean.Adjunctions
public import Mathlib.Topology.Category.Stonean.EffectiveEpi
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Condensed.Explicit

/-!
# Gleason's Projective Characterization, Stone–Čech Covers, and Coherent Sheaves on Stonean Spaces

This module develops foundational results connecting extremally disconnected compact Hausdorff
(Stonean) spaces, Gleason's characterization of projective objects in compact Hausdorff spaces,
Stone–Čech projective covers, and the Clausen–Scholze finite-product criterion for coherent sheaves
on `Stonean`, proved under standard Lean axioms:

1. **Extremally disconnected compact Hausdorff spaces**:
   `PaperLib.Condensed.CondensedSet.IsExtremallyDisconnectedCompact`, projection and homeomorphism
   invariance API, bridge to Mathlib's `Stonean`, stability under finite discrete spaces,
   Stone–Čech compactifications of discrete spaces, finite disjoint unions, and finite products with
   discrete spaces, together with positive witnesses (`Bool`, `StoneCech ℕ`) and the negative
   witness that `[0, 1]` is compact Hausdorff yet not extremally disconnected.
2. **Gleason's theorem and Stone–Čech projective covers**:
   minimal closed surjective preimages, Gleason's lifting characterization in same and arbitrary
   universes, the canonical Stone–Čech projective cover `β(S_disc) ↠ S` (`stoneCechCoverMap`,
   `stoneCechCoverHom`), functorial lifting (`stoneCechCoverLift`), and Gleason's retract
   characterization.
3. **Coherent sheaves on `Stonean` and condensed sets**:
   the Clausen–Scholze finite-product sheaf criterion on `Stonean`
   (`extrDiscSheaf_finiteProduct_condition`, explicit `Sum` formulation
   `extrDiscSheaf_sum_condition`), the bridge to `CondensedSet`, and positive/negative sheaf
   examples (`C(-, Bool)` vs. the constant presheaf `ULift Bool`).

## Main definitions

- `PaperLib.Condensed.CondensedSet.IsExtremallyDisconnectedCompact`: predicate for compact
  Hausdorff extremally disconnected topological spaces.
- `PaperLib.Condensed.CondensedSet.IsExtremallyDisconnectedCompact.toStonean`: packages an
  extremally disconnected compact Hausdorff space as an object of `Stonean`.
- `PaperLib.Condensed.CondensedSet.stoneCechCoverMap`,
  `PaperLib.Condensed.CondensedSet.stoneCechCoverHom`,
  `PaperLib.Condensed.CondensedSet.stoneCechCoverLift`: canonical Stone–Čech projective cover
  `β(S_disc) ↠ S` and its functorial lift.
- `PaperLib.Condensed.CondensedSet.stoneanSum`,
  `PaperLib.Condensed.CondensedSet.stoneanSumIsoCoprod`: explicit binary disjoint union in
  `Stonean` and its isomorphism with `S₁ ⨿ S₂`.
- `PaperLib.Condensed.CondensedSet.condensedSetOfFiniteProductPresheaf`: constructs a
  `CondensedSet` from a presheaf on `Stonean` sending `∅` to a singleton and binary coproducts to
  binary products.

## Main results

- `PaperLib.Condensed.CondensedSet.gleason_projective_surjection_lift`,
  `PaperLib.Condensed.CondensedSet.gleason_lift_continuous_surjection`,
  `PaperLib.Condensed.CondensedSet.gleason_compHaus_projective_iff`: Gleason's projective
  lifting characterizations in `CompHaus` and across arbitrary universes.
- `PaperLib.Condensed.CondensedSet.isExtremallyDisconnectedCompact_iff_stoneCechCover_hasSection`:
  Gleason's retract characterization via the canonical Stone–Čech cover.
- `PaperLib.Condensed.CondensedSet.not_isExtremallyDisconnectedCompact_unitInterval`: `[0, 1]` is
  not extremally disconnected.
- `PaperLib.Condensed.CondensedSet.extrDiscSheaf_finiteProduct_condition`,
  `PaperLib.Condensed.CondensedSet.extrDiscSheaf_sum_condition`: Clausen–Scholze finite-product
  and binary disjoint-union criteria for coherent sheaves on `Stonean`.
- `PaperLib.Condensed.CondensedSet.condensedSet_preserves_empty_and_binary_coproduct`:
  restriction of a condensed set to `Stonean` sends `∅` to a singleton and binary coproducts to
  binary products.
- `PaperLib.Condensed.CondensedSet.isSheaf_continuousBoolPresheaf`,
  `PaperLib.Condensed.CondensedSet.not_isSheaf_constBoolPresheaf`: positive and negative sheaf
  witnesses on `Stonean`.

## References

* [A. M. Gleason, *Projective topological spaces*][gleason1958] (1958), Illinois Journal of
  Mathematics 2, 482--489, Lemmas 2.1--2.4, Theorem 2.5, MR121775.
* [B. Bhatt and P. Scholze, *The pro-étale topology for schemes*][proetale2015] (2015), Astérisque,
  99--201, Sections 2--4, ISBN 978-2-85629-805-3, Zbl 1351.19001.
* [R. Engelking, *General Topology*][engelking1989] (1989), Heldermann Verlag, Berlin, Ch. 3,
  Section 3.6; Ch. 6, Section 6.2, ISBN 3-88538-006-4, MR1039321.

## Tags

Stonean, extremally disconnected, Gleason theorem, Stone-Cech compactification, condensed set,
coherent sheaf
-/

public section

universe u v w

open CategoryTheory Limits Topology

namespace PaperLib.Condensed.CondensedSet

/-! ## Section 1: Extremally Disconnected Compact Hausdorff Spaces -/

/-- A topological space is extremally disconnected compact Hausdorff (Stonean) if it is compact,
Hausdorff, and extremally disconnected (the closure of every open set is open). -/
def IsExtremallyDisconnectedCompact (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ T2Space X ∧ ExtremallyDisconnected X

/-- Characterization of `IsExtremallyDisconnectedCompact` as a conjunction of compactness,
the Hausdorff property, and extremal disconnectedness. -/
theorem isExtremallyDisconnectedCompact_iff (X : Type*) [TopologicalSpace X] :
    IsExtremallyDisconnectedCompact X ↔
      CompactSpace X ∧ T2Space X ∧ ExtremallyDisconnected X :=
  Iff.rfl

/-- An extremally disconnected compact Hausdorff space is compact. -/
theorem IsExtremallyDisconnectedCompact.compactSpace {X : Type*} [TopologicalSpace X]
    (hX : IsExtremallyDisconnectedCompact X) : CompactSpace X :=
  hX.1

/-- An extremally disconnected compact Hausdorff space is Hausdorff. -/
theorem IsExtremallyDisconnectedCompact.t2Space {X : Type*} [TopologicalSpace X]
    (hX : IsExtremallyDisconnectedCompact X) : T2Space X :=
  hX.2.1

/-- An extremally disconnected compact Hausdorff space is extremally disconnected. -/
theorem IsExtremallyDisconnectedCompact.extremallyDisconnected {X : Type*} [TopologicalSpace X]
    (hX : IsExtremallyDisconnectedCompact X) : ExtremallyDisconnected X :=
  hX.2.2

/-- Every extremally disconnected compact Hausdorff space is totally separated. -/
theorem IsExtremallyDisconnectedCompact.totallySeparatedSpace {X : Type*} [TopologicalSpace X]
    (hX : IsExtremallyDisconnectedCompact X) : TotallySeparatedSpace X :=
  have := hX.t2Space
  have := hX.extremallyDisconnected
  inferInstance

/-- Every extremally disconnected compact Hausdorff space is totally disconnected. -/
theorem IsExtremallyDisconnectedCompact.totallyDisconnectedSpace {X : Type*} [TopologicalSpace X]
    (hX : IsExtremallyDisconnectedCompact X) : TotallyDisconnectedSpace X :=
  have := hX.totallySeparatedSpace
  inferInstance

/-- Extremal disconnectedness and compact Hausdorffness are preserved under homeomorphisms. -/
theorem isExtremallyDisconnectedCompact_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsExtremallyDisconnectedCompact X) (e : X ≃ₜ Y) :
    IsExtremallyDisconnectedCompact Y :=
  have := hX.compactSpace
  have := hX.t2Space
  have := hX.extremallyDisconnected
  ⟨e.compactSpace, e.t2Space, extremallyDisconnected_of_homeo e⟩

/-- Extremal disconnectedness and compact Hausdorffness are invariant under homeomorphisms. -/
theorem isExtremallyDisconnectedCompact_iff_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsExtremallyDisconnectedCompact X ↔ IsExtremallyDisconnectedCompact Y :=
  ⟨fun h ↦ isExtremallyDisconnectedCompact_of_homeomorph h e,
    fun h ↦ isExtremallyDisconnectedCompact_of_homeomorph h e.symm⟩

/-- Every object of Mathlib's category `Stonean` is extremally disconnected compact Hausdorff. -/
theorem isExtremallyDisconnectedCompact_of_stonean (S : Stonean.{u}) :
    IsExtremallyDisconnectedCompact S :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Package an extremally disconnected compact Hausdorff space as an object of `Stonean`. -/
@[expose] def IsExtremallyDisconnectedCompact.toStonean {X : Type u} [TopologicalSpace X]
    (hX : IsExtremallyDisconnectedCompact X) : Stonean.{u} :=
  let _ : CompactSpace X := hX.compactSpace
  let _ : T2Space X := hX.t2Space
  let _ : ExtremallyDisconnected X := hX.extremallyDisconnected
  Stonean.of X

/-- The underlying `Stonean` object built from `hX : IsExtremallyDisconnectedCompact X` agrees
with `Stonean.of X` once the constituent typeclass instances are in scope. -/
theorem IsExtremallyDisconnectedCompact.toStonean_eq_of {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ExtremallyDisconnected X]
    (hX : IsExtremallyDisconnectedCompact X) :
    hX.toStonean = Stonean.of X :=
  rfl

/-- Every finite discrete topological space is extremally disconnected compact Hausdorff. -/
theorem isExtremallyDisconnectedCompact_of_finite_discrete (X : Type*) [TopologicalSpace X]
    [Finite X] [DiscreteTopology X] :
    IsExtremallyDisconnectedCompact X :=
  ⟨inferInstance, inferInstance, ⟨fun U _ ↦ isOpen_discrete (closure U)⟩⟩

/-- The Stone–Čech compactification of any discrete space is extremally disconnected compact
Hausdorff. -/
theorem isExtremallyDisconnectedCompact_stoneCech_discrete (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] :
    IsExtremallyDisconnectedCompact (StoneCech X) :=
  ⟨inferInstance, inferInstance,
    CompactT2.Projective.extremallyDisconnected StoneCech.projective⟩

/-- A finite disjoint union (`Sigma`) of extremally disconnected compact Hausdorff spaces is
extremally disconnected compact Hausdorff. -/
theorem isExtremallyDisconnectedCompact_sigma {ι : Type*} [Finite ι]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, IsExtremallyDisconnectedCompact (X i)) :
    IsExtremallyDisconnectedCompact (Σ i, X i) :=
  have : ∀ i, CompactSpace (X i) := fun i ↦ (hX i).compactSpace
  have : ∀ i, T2Space (X i) := fun i ↦ (hX i).t2Space
  have : ∀ i, ExtremallyDisconnected (X i) := fun i ↦ (hX i).extremallyDisconnected
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The binary disjoint union (`Sum`) of two extremally disconnected compact Hausdorff spaces is
extremally disconnected compact Hausdorff. -/
theorem isExtremallyDisconnectedCompact_sum {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsExtremallyDisconnectedCompact X) (hY : IsExtremallyDisconnectedCompact Y) :
    IsExtremallyDisconnectedCompact (X ⊕ Y) := by
  have := hX.compactSpace
  have := hX.t2Space
  have := hX.extremallyDisconnected
  have := hY.compactSpace
  have := hY.t2Space
  have := hY.extremallyDisconnected
  refine ⟨inferInstance, inferInstance, ⟨fun U hU ↦ ?_⟩⟩
  rw [isOpen_sum_iff] at hU ⊢
  refine ⟨?_, ?_⟩
  · rw [isOpenMap_inl.preimage_closure_eq_closure_preimage continuous_inl]
    exact ExtremallyDisconnected.open_closure _ hU.1
  · rw [isOpenMap_inr.preimage_closure_eq_closure_preimage continuous_inr]
    exact ExtremallyDisconnected.open_closure _ hU.2

/-- The product of an extremally disconnected compact Hausdorff space with a finite discrete
space is extremally disconnected compact Hausdorff. -/
theorem isExtremallyDisconnectedCompact_prod_finite_discrete {X : Type*} [TopologicalSpace X]
    (hX : IsExtremallyDisconnectedCompact X) (ι : Type*) [TopologicalSpace ι]
    [Finite ι] [DiscreteTopology ι] :
    IsExtremallyDisconnectedCompact (X × ι) := by
  have hsig : IsExtremallyDisconnectedCompact (Σ _ : ι, X) :=
    isExtremallyDisconnectedCompact_sigma (fun _ ↦ hX)
  let e : (Σ _ : ι, X) ≃ₜ X × ι :=
    { toFun := fun p ↦ (p.2, p.1)
      invFun := fun p ↦ ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      continuous_toFun :=
        continuous_sigma fun _ ↦ continuous_id.prodMk continuous_const
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        rw [isOpen_sigma_iff] at hU
        have hpre : (fun p : X × ι ↦ (⟨p.2, p.1⟩ : Σ _ : ι, X)) ⁻¹' U =
            ⋃ i : ι, (Sigma.mk i ⁻¹' U) ×ˢ ({i} : Set ι) := by
          ext ⟨x, i⟩
          simp
        rw [hpre]
        exact isOpen_iUnion fun i ↦ (hU i).prod (isOpen_discrete _) }
  exact isExtremallyDisconnectedCompact_of_homeomorph hsig e

/-- The product of a finite discrete space with an extremally disconnected compact Hausdorff
space is extremally disconnected compact Hausdorff. -/
theorem isExtremallyDisconnectedCompact_finite_discrete_prod (ι : Type*) [TopologicalSpace ι]
    [Finite ι] [DiscreteTopology ι] {X : Type*} [TopologicalSpace X]
    (hX : IsExtremallyDisconnectedCompact X) :
    IsExtremallyDisconnectedCompact (ι × X) :=
  isExtremallyDisconnectedCompact_of_homeomorph
    (isExtremallyDisconnectedCompact_prod_finite_discrete hX ι) (Homeomorph.prodComm X ι)

/-- Positive witness: `Bool` is extremally disconnected compact Hausdorff. -/
theorem isExtremallyDisconnectedCompact_bool :
    IsExtremallyDisconnectedCompact Bool :=
  isExtremallyDisconnectedCompact_of_finite_discrete Bool

/-- Positive witness: the Stone–Čech compactification `StoneCech ℕ` is extremally disconnected
compact Hausdorff. -/
theorem isExtremallyDisconnectedCompact_stoneCech_nat :
    IsExtremallyDisconnectedCompact (StoneCech ℕ) :=
  isExtremallyDisconnectedCompact_stoneCech_discrete ℕ

/-- In the closed unit interval `[0, 1]`, the closure of the open subset `(0, 1/2)` is `[0, 1/2]`.
-/
theorem closure_Ioo_zero_half_in_unitInterval :
    closure (Subtype.val ⁻¹' Set.Ioo (0 : ℝ) (1 / 2) : Set (Set.Icc (0 : ℝ) 1)) =
      Subtype.val ⁻¹' Set.Icc (0 : ℝ) (1 / 2) := by
  ext ⟨x, hx0, hx1⟩
  simp only [Set.mem_preimage, Set.mem_Icc]
  constructor
  -- Step 1: Any point in the closure lies in `[0, 1/2]`.
  · intro hx
    refine ⟨hx0, ?_⟩
    by_contra hgt
    push Not at hgt
    have hopen : IsOpen (Subtype.val ⁻¹' Set.Ioi (1 / 2 : ℝ) : Set (Set.Icc (0 : ℝ) 1)) :=
      isOpen_Ioi.preimage continuous_subtype_val
    obtain ⟨⟨y, _, _⟩, hyV, hyU⟩ := mem_closure_iff.mp hx _ hopen hgt
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo] at hyV hyU
    linarith
  -- Step 2: Every point of `[0, 1/2]` is approximated inside `(0, 1/2)`.
  · rintro ⟨_, hxhalf⟩
    rw [mem_closure_iff]
    intro V hV hxV
    rw [isOpen_induced_iff] at hV
    obtain ⟨W, hWopen, rfl⟩ := hV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWopen x hxV
    by_cases hpos : (0 : ℝ) < x
    · let δ : ℝ := min (x / 2) (ε / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
      let y : ℝ := x - δ
      have hy0 : 0 < y := by
        have : δ ≤ x / 2 := min_le_left _ _
        linarith
      have hyhalf : y < 1 / 2 := by linarith
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hyW : y ∈ W := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
        have : δ ≤ ε / 2 := min_le_right _ _
        linarith)
      exact ⟨⟨y, hyIcc⟩, hyW, ⟨hy0, hyhalf⟩⟩
    · have hxzero : x = 0 := le_antisymm (not_lt.mp hpos) hx0
      let y : ℝ := min (1 / 4) (ε / 2)
      have hy0 : 0 < y := lt_min (by norm_num) (by linarith)
      have hyhalf : y < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hyW : y ∈ W := hball (by
        rw [Metric.mem_ball, hxzero, Real.dist_eq, sub_zero, abs_of_pos hy0]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
      exact ⟨⟨y, hyIcc⟩, hyW, ⟨hy0, hyhalf⟩⟩

/-- Negative sharpness witness: the closed unit interval `[0, 1]` is compact Hausdorff, yet not
extremally disconnected, because the closure of the open subset `(0, 1/2)` is `[0, 1/2]`, which is
not open in `[0, 1]`. -/
theorem not_isExtremallyDisconnectedCompact_unitInterval :
    ¬ IsExtremallyDisconnectedCompact (Set.Icc (0 : ℝ) 1) := by
  intro h
  have hed : ExtremallyDisconnected (Set.Icc (0 : ℝ) 1) := h.extremallyDisconnected
  let U : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Ioo (0 : ℝ) (1 / 2)
  have hUopen : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hclOpen : IsOpen (closure U) := hed.open_closure U hUopen
  rw [closure_Ioo_zero_half_in_unitInterval, isOpen_induced_iff] at hclOpen
  obtain ⟨W, hWopen, hWeq⟩ := hclOpen
  have hhalf_mem : (1 / 2 : ℝ) ∈ W := by
    have hmem : (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈
        Subtype.val ⁻¹' Set.Icc (0 : ℝ) (1 / 2) := by
      simp only [Set.mem_preimage, Set.mem_Icc]
      norm_num
    rwa [← hWeq] at hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWopen (1 / 2 : ℝ) hhalf_mem
  let y : ℝ := 1 / 2 + min (1 / 4) (ε / 2)
  have hy_def : y = 1 / 2 + min (1 / 4) (ε / 2) := rfl
  have hmin_pos : 0 < min (1 / 4 : ℝ) (ε / 2) := lt_min (by norm_num) (by linarith)
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : min (1 / 4 : ℝ) (ε / 2) ≤ 1 / 4 := min_le_left _ _
    constructor <;> linarith
  have hyW : y ∈ W := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : y - 1 / 2 = min (1 / 4 : ℝ) (ε / 2) := by linarith
    rw [hsub, abs_of_pos hmin_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hy_in : (⟨y, hyIcc⟩ : Set.Icc (0 : ℝ) 1) ∈
      Subtype.val ⁻¹' Set.Icc (0 : ℝ) (1 / 2) := by
    rw [← hWeq]
    exact hyW
  simp only [Set.mem_preimage, Set.mem_Icc] at hy_in
  linarith [hy_in.2]

/-! ## Section 2: Gleason's Theorem and Stone–Čech Projective Covers -/

/-- Minimal closed preimage lemma (Zorn's lemma): every continuous surjection from a compact
Hausdorff space onto a `T1` space restricts to a minimal closed (hence compact) subset that still
maps onto the codomain. -/
theorem exists_minimal_closed_surjection_preimage {D A : Type u}
    [TopologicalSpace D] [TopologicalSpace A] [CompactSpace D] [T2Space D] [T1Space A]
    (f : C(D, A)) (hf : Function.Surjective f) :
    ∃ E : Set D, IsClosed E ∧ IsCompact E ∧ f '' E = Set.univ ∧
      ∀ E₀ : Set E, E₀ ≠ Set.univ → IsClosed E₀ → E.domRestrict f '' E₀ ≠ Set.univ := by
  obtain ⟨E, hEcomp, hEonto, hEmin⟩ :=
    exists_compact_surjective_zorn_subset f.continuous hf
  have hEisComp : IsCompact E := isCompact_iff_compactSpace.mpr hEcomp
  exact ⟨E, hEisComp.isClosed, hEisComp, hEonto, hEmin⟩

/-- Gleason's irreducibility-to-homeomorphism criterion: a continuous surjection from a compact
Hausdorff space onto an extremally disconnected Hausdorff space that maps no proper closed subset
onto the codomain is a homeomorphism. -/
theorem isHomeomorph_minimal_closed_surjection_to_extrDisc {E A : Type u}
    [TopologicalSpace E] [TopologicalSpace A]
    [CompactSpace E] [T2Space E] [T2Space A] [ExtremallyDisconnected A]
    (ρ : C(E, A)) (hsurj : Function.Surjective ρ)
    (hmin : ∀ E₀ : Set E, E₀ ≠ Set.univ → IsClosed E₀ → ρ '' E₀ ≠ Set.univ) :
    IsHomeomorph ρ := by
  let e : E ≃ₜ A := ExtremallyDisconnected.homeoCompactToT2 ρ.continuous hsurj hmin
  have he : (e : E → A) = ρ := rfl
  rw [← he]
  exact e.isHomeomorph

/-- Gleason's characterization of projective compact Hausdorff spaces: a compact Hausdorff space `S`
is extremally disconnected if and only if every continuous map `S → Z` lifts continuously along
every continuous surjection `Y ↠ Z` between compact Hausdorff spaces. -/
theorem gleason_projective_surjection_lift {S : Type u} [TopologicalSpace S]
    [CompactSpace S] [T2Space S] :
    IsExtremallyDisconnectedCompact S ↔
      ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
        [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z]
        (f : C(S, Z)) (g : C(Y, Z)), Function.Surjective g →
          ∃ h : C(S, Y), g.comp h = f := by
  rw [isExtremallyDisconnectedCompact_iff]
  constructor
  · rintro ⟨_, _, hED⟩ Y Z _ _ _ _ _ _ f g hg
    have hProj : CompactT2.Projective S :=
      (CompactT2.projective_iff_extremallyDisconnected (A := S)).mpr hED
    obtain ⟨h, hcont, hcomp⟩ := hProj f.continuous g.continuous hg
    exact ⟨⟨h, hcont⟩, ContinuousMap.ext fun s ↦ congrFun hcomp s⟩
  · intro hLift
    refine ⟨inferInstance, inferInstance, ?_⟩
    apply CompactT2.Projective.extremallyDisconnected
    intro Y Z _ _ _ _ _ _ f g hf hg hsurj
    obtain ⟨h, hh⟩ := hLift ⟨f, hf⟩ ⟨g, hg⟩ hsurj
    exact ⟨h, h.continuous, funext fun s ↦ ContinuousMap.congr_fun hh s⟩

/-- Cross-universe Gleason lifting lemma: an extremally disconnected compact Hausdorff space `S`
in universe `u` lifts continuous maps along continuous surjections between compact Hausdorff spaces
in arbitrary universes `v` and `w`. -/
theorem gleason_lift_continuous_surjection {S : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z]
    (hS : IsExtremallyDisconnectedCompact S)
    (f : C(S, Z)) (g : C(Y, Z)) (hg : Function.Surjective g) :
    ∃ h : C(S, Y), g.comp h = f := by
  have := hS.compactSpace
  have := hS.t2Space
  let eS : ULift.{max v w} S ≃ₜ S := Homeomorph.ulift
  let eY : ULift.{max u w} Y ≃ₜ Y := Homeomorph.ulift
  let eZ : ULift.{max u v} Z ≃ₜ Z := Homeomorph.ulift
  have hS' : IsExtremallyDisconnectedCompact (ULift.{max v w} S) :=
    isExtremallyDisconnectedCompact_of_homeomorph hS eS.symm
  have hY' : CompactSpace (ULift.{max u w} Y) := eY.symm.compactSpace
  have hYT2 : T2Space (ULift.{max u w} Y) := eY.symm.t2Space
  have hZ' : CompactSpace (ULift.{max u v} Z) := eZ.symm.compactSpace
  have hZT2 : T2Space (ULift.{max u v} Z) := eZ.symm.t2Space
  have := hS'.compactSpace
  have := hS'.t2Space
  let f' : C(ULift.{max v w} S, ULift.{max u v} Z) :=
    (eZ.symm : C(Z, ULift.{max u v} Z)).comp (f.comp (eS : C(ULift.{max v w} S, S)))
  let g' : C(ULift.{max u w} Y, ULift.{max u v} Z) :=
    (eZ.symm : C(Z, ULift.{max u v} Z)).comp (g.comp (eY : C(ULift.{max u w} Y, Y)))
  have hg' : Function.Surjective g' :=
    eZ.symm.surjective.comp (hg.comp eY.surjective)
  obtain ⟨h', hh'⟩ := (gleason_projective_surjection_lift.mp hS') f' g' hg'
  refine ⟨(eY : C(ULift.{max u w} Y, Y)).comp (h'.comp (eS.symm : C(S, ULift.{max v w} S))), ?_⟩
  ext s
  have hpt := ContinuousMap.congr_fun hh' (eS.symm s)
  have hpt' := congrArg eZ hpt
  simpa [f', g'] using hpt'

/-- Categorical Gleason characterization in `CompHaus`: an object of `CompHaus` is projective if
and only if it is extremally disconnected compact Hausdorff. -/
theorem gleason_compHaus_projective_iff (S : CompHaus.{u}) :
    Projective S ↔ IsExtremallyDisconnectedCompact S := by
  rw [CompHaus.Gleason, isExtremallyDisconnectedCompact_iff]
  exact ⟨fun h ↦ ⟨inferInstance, inferInstance, h⟩, fun h ↦ h.2.2⟩

private noncomputable def stoneCechExtendFromBot {X Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] (f : X → Y) : @StoneCech X ⊥ → Y :=
  let _ : TopologicalSpace X := ⊥
  have _ : DiscreteTopology X := ⟨rfl⟩
  stoneCechExtend (continuous_of_discreteTopology (f := f))

private lemma continuous_stoneCechExtendFromBot {X Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] (f : X → Y) :
    @Continuous (@StoneCech X ⊥) Y (let _ : TopologicalSpace X := ⊥; inferInstance) _
      (stoneCechExtendFromBot f) :=
  let _ : TopologicalSpace X := ⊥
  have _ : DiscreteTopology X := ⟨rfl⟩
  continuous_stoneCechExtend (continuous_of_discreteTopology (f := f))

private lemma stoneCechExtendFromBot_unit {X Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] (f : X → Y) (x : X) :
    stoneCechExtendFromBot f (@stoneCechUnit X ⊥ x) = f x :=
  let _ : TopologicalSpace X := ⊥
  have _ : DiscreteTopology X := ⟨rfl⟩
  stoneCechExtend_stoneCechUnit (continuous_of_discreteTopology (f := f)) x

private lemma stoneCechFromBot_hom_ext {X Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {g₁ g₂ : @StoneCech X ⊥ → Y}
    (h₁ : @Continuous (@StoneCech X ⊥) Y (let _ : TopologicalSpace X := ⊥; inferInstance) _ g₁)
    (h₂ : @Continuous (@StoneCech X ⊥) Y (let _ : TopologicalSpace X := ⊥; inferInstance) _ g₂)
    (h : ∀ x : X, g₁ (@stoneCechUnit X ⊥ x) = g₂ (@stoneCechUnit X ⊥ x)) :
    g₁ = g₂ :=
  let _ : TopologicalSpace X := ⊥
  stoneCech_hom_ext h₁ h₂ (funext h)

/-- The canonical continuous surjection `β(S_disc) ↠ S` from the Stone–Čech compactification of
the discrete space underlying `S` onto a compact Hausdorff space `S`. -/
noncomputable def stoneCechCoverMap (S : Type u) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] :
    C(Stonean.stoneCechObj S, S) :=
  ⟨stoneCechExtendFromBot (id : S → S), continuous_stoneCechExtendFromBot (id : S → S)⟩

/-- On principal points `stoneCechUnit x`, the Stone–Čech cover map evaluates to `x`. -/
@[simp]
theorem stoneCechCoverMap_unit (S : Type u) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] (x : S) :
    stoneCechCoverMap S (@stoneCechUnit S ⊥ x) = x :=
  stoneCechExtendFromBot_unit (id : S → S) x

/-- The Stone–Čech cover map `β(S_disc) → S` is surjective. -/
theorem stoneCechCoverMap_surjective (S : Type u) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] :
    Function.Surjective (stoneCechCoverMap S) :=
  fun x ↦ ⟨@stoneCechUnit S ⊥ x, stoneCechCoverMap_unit S x⟩

/-- The canonical Stone–Čech projective cover morphism `β(S_disc) ⟶ S` in `CompHaus`. -/
noncomputable def stoneCechCoverHom (S : CompHaus.{u}) :
    Stonean.toCompHaus.obj (Stonean.stoneCechObj S) ⟶ S :=
  ConcreteCategory.ofHom (stoneCechCoverMap S)

/-- Pointwise evaluation of `stoneCechCoverHom`. -/
@[simp]
theorem stoneCechCoverHom_apply (S : CompHaus.{u}) (x : Stonean.stoneCechObj S) :
    stoneCechCoverHom S x = stoneCechCoverMap S x := by
  rfl

/-- The Stone–Čech projective cover morphism in `CompHaus` is surjective. -/
theorem stoneCechCoverHom_surjective (S : CompHaus.{u}) :
    Function.Surjective (stoneCechCoverHom S) :=
  stoneCechCoverMap_surjective S

/-- The Stone–Čech projective cover morphism is an epimorphism in `CompHaus`. -/
theorem stoneCechCoverHom_epi (S : CompHaus.{u}) :
    Epi (stoneCechCoverHom S) :=
  (CompHaus.epi_iff_surjective (stoneCechCoverHom S)).mpr (stoneCechCoverHom_surjective S)

/-- The Stone–Čech projective cover morphism is an effective epimorphism in `CompHaus`. -/
theorem stoneCechCoverHom_effectiveEpi (S : CompHaus.{u}) :
    EffectiveEpi (stoneCechCoverHom S) :=
  ((CompHaus.effectiveEpi_tfae (stoneCechCoverHom S)).out 1 3).mpr
    (stoneCechCoverHom_surjective S)

/-- Every compact Hausdorff space admits a Stonean projective cover that is a surjective effective
epimorphism in `CompHaus`. -/
theorem exists_stoneCech_projective_cover (S : CompHaus.{u}) :
    ∃ (P : Stonean.{u}) (π : Stonean.toCompHaus.obj P ⟶ S),
      Projective (Stonean.toCompHaus.obj P) ∧ EffectiveEpi π ∧ Function.Surjective π :=
  ⟨Stonean.stoneCechObj S, stoneCechCoverHom S, inferInstance,
    stoneCechCoverHom_effectiveEpi S, stoneCechCoverHom_surjective S⟩

/-- Functorial lift of a morphism `f : S ⟶ T` in `CompHaus` to a morphism between Stone–Čech
projective covers `β(S_disc) ⟶ β(T_disc)`. -/
noncomputable def stoneCechCoverLift {S T : CompHaus.{u}} (f : S ⟶ T) :
    Stonean.stoneCechObj S ⟶ Stonean.stoneCechObj T :=
  let g : S → Stonean.stoneCechObj T := fun x ↦ @stoneCechUnit T ⊥ (f x)
  ConcreteCategory.ofHom ⟨stoneCechExtendFromBot g, continuous_stoneCechExtendFromBot g⟩

/-- On principal points, `stoneCechCoverLift f` sends `stoneCechUnit x` to `stoneCechUnit (f x)`.
-/
@[simp]
theorem stoneCechCoverLift_unit {S T : CompHaus.{u}} (f : S ⟶ T) (x : S) :
    stoneCechCoverLift f (@stoneCechUnit S ⊥ x) = @stoneCechUnit T ⊥ (f x) :=
  stoneCechExtendFromBot_unit
    (fun s : S ↦ (@stoneCechUnit T ⊥ (f s) : Stonean.stoneCechObj T)) x

/-- The functorial lift `stoneCechCoverLift f` commutes with the Stone–Čech cover morphisms. -/
@[reassoc]
theorem stoneCechCoverLift_comm {S T : CompHaus.{u}} (f : S ⟶ T) :
    Stonean.toCompHaus.map (stoneCechCoverLift f) ≫ stoneCechCoverHom T =
      stoneCechCoverHom S ≫ f := by
  ext x
  have hEq : (fun z : Stonean.stoneCechObj S ↦
      stoneCechCoverHom T (Stonean.toCompHaus.map (stoneCechCoverLift f) z)) =
      (fun z : Stonean.stoneCechObj S ↦ f (stoneCechCoverHom S z)) := by
    refine stoneCechFromBot_hom_ext (X := S) (Y := T)
      ((stoneCechCoverHom T).hom.hom.continuous.comp
        (Stonean.toCompHaus.map (stoneCechCoverLift f)).hom.hom.continuous)
      (f.hom.hom.continuous.comp (stoneCechCoverHom S).hom.hom.continuous) ?_
    intro s
    change stoneCechCoverMap T (stoneCechCoverLift f (@stoneCechUnit S ⊥ s)) =
      f (stoneCechCoverMap S (@stoneCechUnit S ⊥ s))
    rw [stoneCechCoverLift_unit, stoneCechCoverMap_unit, stoneCechCoverMap_unit]
  exact congrFun hEq x

/-- `stoneCechCoverLift` preserves identity morphisms. -/
@[simp]
theorem stoneCechCoverLift_id (S : CompHaus.{u}) :
    stoneCechCoverLift (𝟙 S) = 𝟙 (Stonean.stoneCechObj S) := by
  ext x
  have hEq : (stoneCechCoverLift (𝟙 S) : Stonean.stoneCechObj S → Stonean.stoneCechObj S) =
      (𝟙 (Stonean.stoneCechObj S) : Stonean.stoneCechObj S → Stonean.stoneCechObj S) := by
    refine stoneCechFromBot_hom_ext (X := S) (Y := Stonean.stoneCechObj S)
      (stoneCechCoverLift (𝟙 S)).hom.hom.continuous
      (continuous_id (X := Stonean.stoneCechObj S)) ?_
    intro s
    exact stoneCechCoverLift_unit (𝟙 S) s
  exact congrFun hEq x

/-- `stoneCechCoverLift` preserves composition of morphisms. -/
@[simp, reassoc]
theorem stoneCechCoverLift_comp {R S T : CompHaus.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    stoneCechCoverLift (f ≫ g) = stoneCechCoverLift f ≫ stoneCechCoverLift g := by
  ext x
  have hEq : (stoneCechCoverLift (f ≫ g) : Stonean.stoneCechObj R → Stonean.stoneCechObj T) =
      (stoneCechCoverLift f ≫ stoneCechCoverLift g :
        Stonean.stoneCechObj R → Stonean.stoneCechObj T) := by
    refine stoneCechFromBot_hom_ext (X := R) (Y := Stonean.stoneCechObj T)
      (stoneCechCoverLift (f ≫ g)).hom.hom.continuous
      (stoneCechCoverLift f ≫ stoneCechCoverLift g).hom.hom.continuous ?_
    intro r
    change stoneCechCoverLift (f ≫ g) (@stoneCechUnit R ⊥ r) =
      stoneCechCoverLift g (stoneCechCoverLift f (@stoneCechUnit R ⊥ r))
    rw [stoneCechCoverLift_unit, stoneCechCoverLift_unit, stoneCechCoverLift_unit]
    rfl
  exact congrFun hEq x

/-- Gleason's retract characterization: a compact Hausdorff space `S` is extremally disconnected
if and only if its canonical Stone–Čech cover `β(S_disc) ↠ S` admits a continuous section. -/
theorem isExtremallyDisconnectedCompact_iff_stoneCechCover_hasSection
    {S : Type u} [TopologicalSpace S] [CompactSpace S] [T2Space S] :
    IsExtremallyDisconnectedCompact S ↔
      ∃ s : C(S, Stonean.stoneCechObj S), (stoneCechCoverMap S).comp s = ContinuousMap.id S := by
  constructor
  · intro hS
    exact (gleason_projective_surjection_lift.mp hS) (ContinuousMap.id S)
      (stoneCechCoverMap S) (stoneCechCoverMap_surjective S)
  · rintro ⟨s, hs⟩
    rw [gleason_projective_surjection_lift]
    intro Y Z _ _ _ _ _ _ f g hg
    have hCover : IsExtremallyDisconnectedCompact (Stonean.stoneCechObj S) :=
      isExtremallyDisconnectedCompact_of_stonean (Stonean.stoneCechObj S)
    obtain ⟨h₀, hh₀⟩ :=
      (gleason_projective_surjection_lift.mp hCover) (f.comp (stoneCechCoverMap S)) g hg
    refine ⟨h₀.comp s, ?_⟩
    calc
      g.comp (h₀.comp s) = (g.comp h₀).comp s := rfl
      _ = (f.comp (stoneCechCoverMap S)).comp s := by rw [hh₀]
      _ = f.comp ((stoneCechCoverMap S).comp s) := rfl
      _ = f.comp (ContinuousMap.id S) := by rw [hs]
      _ = f := ContinuousMap.comp_id f

/-! ## Section 3: Clausen–Scholze Coherent Sheaf Criterion on `Stonean` and Condensed Sets -/

private def isInitialStoneanPEmpty : IsInitial (Stonean.of PEmpty.{u + 1}) :=
  IsInitial.ofUniqueHom
    (fun _ ↦ CompHausLike.ofHom _ ⟨PEmpty.elim, continuous_of_discreteTopology⟩)
    (fun _ f ↦ by
      ext x
      exact x.elim)

private def isTerminalOpStoneanPEmpty :
    IsTerminal (Opposite.op (Stonean.of PEmpty.{u + 1})) :=
  terminalOpOfInitial isInitialStoneanPEmpty

private noncomputable def binaryFanOpCoprodIsLimit (S₁ S₂ : Stonean.{u}) :
    IsLimit (BinaryFan.mk (coprod.inl (X := S₁) (Y := S₂)).op coprod.inr.op) :=
  BinaryFan.IsLimit.mk _
    (fun {T} f g ↦ (coprod.desc f.unop g.unop).op)
    (fun f g ↦ by
      dsimp only [BinaryFan.mk_fst]
      rw [← op_comp, coprod.inl_desc, Quiver.Hom.op_unop])
    (fun f g ↦ by
      dsimp only [BinaryFan.mk_snd]
      rw [← op_comp, coprod.inr_desc, Quiver.Hom.op_unop])
    (fun f g m hm₁ hm₂ ↦ by
      apply Quiver.Hom.unop_inj
      apply coprod.hom_ext
      · simpa using congrArg Quiver.Hom.unop hm₁
      · simpa using congrArg Quiver.Hom.unop hm₂)

private lemma isLimit_binaryFan_type_iff_bijective {P X Y : Type v} (f : P ⟶ X) (g : P ⟶ Y) :
    Nonempty (IsLimit (BinaryFan.mk f g)) ↔ Function.Bijective (fun p : P ↦ (f p, g p)) := by
  constructor
  · rintro ⟨hc⟩
    let iso : P ≅ X × Y := hc.conePointUniqueUpToIso (Types.binaryProductLimit X Y)
    have hhom : iso.hom = (↾fun p : P ↦ (f p, g p)) := by
      ext p
      · simpa [iso, Types.binaryProductCone] using ConcreteCategory.congr_hom
          (hc.conePointUniqueUpToIso_hom_comp (Types.binaryProductLimit X Y)
            ⟨WalkingPair.left⟩) p
      · simpa [iso, Types.binaryProductCone] using ConcreteCategory.congr_hom
          (hc.conePointUniqueUpToIso_hom_comp (Types.binaryProductLimit X Y)
            ⟨WalkingPair.right⟩) p
    have hiso : IsIso (↾fun p : P ↦ (f p, g p)) := hhom ▸ inferInstance
    exact (isIso_iff_bijective (↾fun p : P ↦ (f p, g p))).mp hiso
  · intro hbij
    let e : P ≃ X × Y := Equiv.ofBijective (fun p : P ↦ (f p, g p)) hbij
    let iso : P ≅ X × Y := e.toIso
    refine ⟨IsLimit.ofIsoLimit (Types.binaryProductLimit X Y) ?_⟩
    refine Cone.ext iso.symm ?_
    rintro ⟨j⟩
    cases j
    · ext p
      exact (congrArg Prod.fst (e.apply_symm_apply p)).symm
    · ext p
      exact (congrArg Prod.snd (e.apply_symm_apply p)).symm

/-- Clausen–Scholze finite-product criterion for coherent sheaves on `Stonean` (`ExtrDisc`):
a presheaf `F : Stoneanᵒᵖ ⥤ Type v` is a coherent sheaf if and only if `F(∅)` is a singleton and
for all Stonean spaces `S₁, S₂`, the restriction map `F(S₁ ⨿ S₂) → F(S₁) × F(S₂)` is bijective. -/
theorem extrDiscSheaf_finiteProduct_condition (F : Stonean.{u}ᵒᵖ ⥤ Type v) :
    Presheaf.IsSheaf (coherentTopology Stonean.{u}) F ↔
      Nonempty (Unique (F.obj ⟨Stonean.of PEmpty.{u + 1}⟩)) ∧
        ∀ S₁ S₂ : Stonean.{u},
          Function.Bijective (fun x : F.obj ⟨S₁ ⨿ S₂⟩ ↦
            (F.map coprod.inl.op x, F.map coprod.inr.op x)) := by
  rw [Presheaf.isSheaf_iff_preservesFiniteProducts_of_projective]
  constructor
  -- Step 1: Finite product preservation implies `F(∅)` is terminal and `F(S₁ ⨿ S₂)` is a binary
  -- product.
  · intro hP
    constructor
    · have : PreservesLimit (Functor.empty.{0} Stonean.{u}ᵒᵖ) F := by
        have : PreservesLimitsOfShape (Discrete (Fin 0)) F := hP.preserves 0
        have : PreservesLimitsOfShape (Discrete.{0} PEmpty) F :=
          preservesLimitsOfShape_of_equiv.{0, 0} (Discrete.equivalence finZeroEquiv') F
        exact preservesLimit_of_iso_diagram F (Functor.emptyExt (Functor.empty _) _)
      have hterm : IsTerminal (F.obj ⟨Stonean.of PEmpty.{u + 1}⟩) :=
        isTerminalOpStoneanPEmpty.isTerminalObj F
      exact ⟨(Types.isTerminalEquivUnique _).toFun hterm⟩
    · intro S₁ S₂
      have : PreservesLimitsOfShape (Discrete WalkingPair) F := inferInstance
      have hlim : IsLimit (BinaryFan.mk (F.map (coprod.inl (X := S₁) (Y := S₂)).op)
          (F.map coprod.inr.op)) :=
        mapIsLimitOfPreservesOfIsLimit F _ _ (binaryFanOpCoprodIsLimit S₁ S₂)
      exact (isLimit_binaryFan_type_iff_bijective _ _).mp ⟨hlim⟩
  -- Step 2: Conversely, preservation of empty and binary products induces finite product
  -- preservation.
  · rintro ⟨⟨huniq⟩, hbin⟩
    have hTermObj : IsTerminal (F.obj ⟨Stonean.of PEmpty.{u + 1}⟩) :=
      (Types.isTerminalEquivUnique _).symm huniq
    have hPresEmpty : PreservesLimit (Functor.empty.{0} Stonean.{u}ᵒᵖ) F := by
      refine preservesLimit_of_preserves_limit_cone isTerminalOpStoneanPEmpty ?_
      exact (isLimitMapConeEmptyConeEquiv F _).symm hTermObj
    have hPresPEmpty : PreservesLimitsOfShape (Discrete.{0} PEmpty) F :=
      preservesLimitsOfShape_pempty_of_preservesTerminal F
    have hPresPair : ∀ X Y : Stonean.{u}ᵒᵖ, PreservesLimit (pair X Y) F := by
      intro X Y
      obtain ⟨S₁⟩ := X
      obtain ⟨S₂⟩ := Y
      refine preservesLimit_of_preserves_limit_cone (binaryFanOpCoprodIsLimit S₁ S₂) ?_
      refine (isLimitMapConeBinaryFanEquiv F _ _).symm ?_
      exact Classical.choice ((isLimit_binaryFan_type_iff_bijective _ _).mpr (hbin S₁ S₂))
    have hPresBin : PreservesLimitsOfShape (Discrete WalkingPair) F := by
      refine ⟨fun {K} ↦ ?_⟩
      exact preservesLimit_of_iso_diagram F (diagramIsoPair K).symm
    have : CompHausLike.HasExplicitFiniteCoproducts.{0, u}
        (fun Y ↦ ExtremallyDisconnected Y) := inferInstance
    have : HasFiniteCoproducts Stonean.{u} := inferInstance
    have : HasFiniteProducts Stonean.{u}ᵒᵖ := inferInstance
    exact PreservesFiniteProducts.of_preserves_binary_and_terminal F

/-- Explicit binary disjoint union `S₁ ⊕ S₂` packaged as an object of `Stonean`. -/
@[expose] def stoneanSum (S₁ S₂ : Stonean.{u}) : Stonean.{u} where
  toTop := TopCat.of (S₁ ⊕ S₂)
  is_compact := inferInstance
  is_hausdorff := inferInstance
  prop := (isExtremallyDisconnectedCompact_sum
    (isExtremallyDisconnectedCompact_of_stonean S₁)
    (isExtremallyDisconnectedCompact_of_stonean S₂)).extremallyDisconnected

/-- Left inclusion `S₁ ⟶ stoneanSum S₁ S₂` into the explicit disjoint union in `Stonean`. -/
def stoneanSumInl (S₁ S₂ : Stonean.{u}) : S₁ ⟶ stoneanSum S₁ S₂ :=
  ConcreteCategory.ofHom ⟨Sum.inl, continuous_inl⟩

/-- Right inclusion `S₂ ⟶ stoneanSum S₁ S₂` into the explicit disjoint union in `Stonean`. -/
def stoneanSumInr (S₁ S₂ : Stonean.{u}) : S₂ ⟶ stoneanSum S₁ S₂ :=
  ConcreteCategory.ofHom ⟨Sum.inr, continuous_inr⟩

/-- Universal elimination from `stoneanSum S₁ S₂` in `Stonean`. -/
def stoneanSumDesc {S₁ S₂ T : Stonean.{u}} (f : S₁ ⟶ T) (g : S₂ ⟶ T) :
    stoneanSum S₁ S₂ ⟶ T :=
  ConcreteCategory.ofHom ⟨Sum.elim f g, f.hom.hom.continuous.sumElim g.hom.hom.continuous⟩

/-- Left inclusion composed with universal elimination `stoneanSumDesc f g` recovers `f`. -/
@[reassoc (attr := simp)]
theorem stoneanSumInl_desc {S₁ S₂ T : Stonean.{u}} (f : S₁ ⟶ T) (g : S₂ ⟶ T) :
    stoneanSumInl S₁ S₂ ≫ stoneanSumDesc f g = f := by
  rfl

/-- Right inclusion composed with universal elimination `stoneanSumDesc f g` recovers `g`. -/
@[reassoc (attr := simp)]
theorem stoneanSumInr_desc {S₁ S₂ T : Stonean.{u}} (f : S₁ ⟶ T) (g : S₂ ⟶ T) :
    stoneanSumInr S₁ S₂ ≫ stoneanSumDesc f g = g := by
  rfl

/-- Extensionality for morphisms out of `stoneanSum S₁ S₂`. -/
theorem stoneanSum_hom_ext {S₁ S₂ T : Stonean.{u}} {f g : stoneanSum S₁ S₂ ⟶ T}
    (hl : stoneanSumInl S₁ S₂ ≫ f = stoneanSumInl S₁ S₂ ≫ g)
    (hr : stoneanSumInr S₁ S₂ ≫ f = stoneanSumInr S₁ S₂ ≫ g) : f = g := by
  ext x
  cases x with
  | inl a => exact ConcreteCategory.congr_hom hl a
  | inr b => exact ConcreteCategory.congr_hom hr b

/-- Canonical isomorphism `stoneanSum S₁ S₂ ≅ S₁ ⨿ S₂` identifying the explicit disjoint union
with the categorical binary coproduct in `Stonean`. -/
noncomputable def stoneanSumIsoCoprod (S₁ S₂ : Stonean.{u}) :
    stoneanSum S₁ S₂ ≅ S₁ ⨿ S₂ where
  hom := stoneanSumDesc coprod.inl coprod.inr
  inv := coprod.desc (stoneanSumInl S₁ S₂) (stoneanSumInr S₁ S₂)
  hom_inv_id := by
    apply stoneanSum_hom_ext
    · rw [stoneanSumInl_desc_assoc, coprod.inl_desc, Category.comp_id]
    · rw [stoneanSumInr_desc_assoc, coprod.inr_desc, Category.comp_id]
  inv_hom_id := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, stoneanSumInl_desc, Category.comp_id]
    · rw [coprod.inr_desc_assoc, stoneanSumInr_desc, Category.comp_id]

/-- The left inclusion into `stoneanSum S₁ S₂` corresponds to `coprod.inl` under
`stoneanSumIsoCoprod`. -/
@[reassoc (attr := simp)]
theorem stoneanSumInl_comp_iso_hom (S₁ S₂ : Stonean.{u}) :
    stoneanSumInl S₁ S₂ ≫ (stoneanSumIsoCoprod S₁ S₂).hom = coprod.inl :=
  stoneanSumInl_desc coprod.inl coprod.inr

/-- The right inclusion into `stoneanSum S₁ S₂` corresponds to `coprod.inr` under
`stoneanSumIsoCoprod`. -/
@[reassoc (attr := simp)]
theorem stoneanSumInr_comp_iso_hom (S₁ S₂ : Stonean.{u}) :
    stoneanSumInr S₁ S₂ ≫ (stoneanSumIsoCoprod S₁ S₂).hom = coprod.inr :=
  stoneanSumInr_desc coprod.inl coprod.inr

/-- Explicit disjoint-union (`Sum`) formulation of the coherent sheaf condition on `Stonean`:
a presheaf `F : Stoneanᵒᵖ ⥤ Type v` is a coherent sheaf iff `F(∅)` is a singleton and
`F(S₁ ⊕ S₂) → F(S₁) × F(S₂)` is bijective for all `S₁, S₂ : Stonean`. -/
theorem extrDiscSheaf_sum_condition (F : Stonean.{u}ᵒᵖ ⥤ Type v) :
    Presheaf.IsSheaf (coherentTopology Stonean.{u}) F ↔
      Nonempty (Unique (F.obj ⟨Stonean.of PEmpty.{u + 1}⟩)) ∧
        ∀ S₁ S₂ : Stonean.{u},
          Function.Bijective (fun x : F.obj ⟨stoneanSum S₁ S₂⟩ ↦
            (F.map (stoneanSumInl S₁ S₂).op x, F.map (stoneanSumInr S₁ S₂).op x)) := by
  rw [extrDiscSheaf_finiteProduct_condition]
  refine and_congr_right fun _ ↦ forall₂_congr fun S₁ S₂ ↦ ?_
  let e : F.obj ⟨S₁ ⨿ S₂⟩ ≅ F.obj ⟨stoneanSum S₁ S₂⟩ :=
    F.mapIso (stoneanSumIsoCoprod S₁ S₂).op
  have heBij : Function.Bijective e.hom :=
    (isIso_iff_bijective e.hom).mp inferInstance
  have hcomp :
      (fun x : F.obj ⟨S₁ ⨿ S₂⟩ ↦ (F.map coprod.inl.op x, F.map coprod.inr.op x)) =
      (fun y : F.obj ⟨stoneanSum S₁ S₂⟩ ↦
        (F.map (stoneanSumInl S₁ S₂).op y, F.map (stoneanSumInr S₁ S₂).op y)) ∘ e.hom := by
    funext x
    apply Prod.ext
    · change F.map coprod.inl.op x =
        (F.map (stoneanSumIsoCoprod S₁ S₂).hom.op ≫ F.map (stoneanSumInl S₁ S₂).op) x
      rw [← F.map_comp, ← op_comp, stoneanSumInl_comp_iso_hom]
    · change F.map coprod.inr.op x =
        (F.map (stoneanSumIsoCoprod S₁ S₂).hom.op ≫ F.map (stoneanSumInr S₁ S₂).op) x
      rw [← F.map_comp, ← op_comp, stoneanSumInr_comp_iso_hom]
  rw [hcomp]
  exact ⟨fun h ↦ (Function.Bijective.of_comp_iff _ heBij).mp h,
    fun h ↦ h.comp heBij⟩

/-- Bridge to `CondensedSet`: restricting any condensed set along `Stonean.toCompHaus` yields a
presheaf sending `∅` to a singleton and binary coproducts in `Stonean` to binary products of sets.
-/
theorem condensedSet_preserves_empty_and_binary_coproduct (X : CondensedSet.{u}) :
    Nonempty (Unique (X.obj.obj ⟨Stonean.toCompHaus.obj (Stonean.of PEmpty.{u + 1})⟩)) ∧
      ∀ S₁ S₂ : Stonean.{u},
        Function.Bijective (fun x : X.obj.obj ⟨Stonean.toCompHaus.obj (S₁ ⨿ S₂)⟩ ↦
          (X.obj.map (Stonean.toCompHaus.map coprod.inl).op x,
            X.obj.map (Stonean.toCompHaus.map coprod.inr).op x)) :=
  (extrDiscSheaf_finiteProduct_condition (Stonean.toCompHaus.op ⋙ X.obj)).mp
    (_root_.Condensed.isSheafStonean X)

/-- Construct a `CondensedSet` from any presheaf `F : Stoneanᵒᵖ ⥤ Type (u + 1)` sending `∅` to a
singleton and binary coproducts in `Stonean` to binary products of sets. -/
noncomputable def condensedSetOfFiniteProductPresheaf
    (F : Stonean.{u}ᵒᵖ ⥤ Type (u + 1))
    (hEmpty : Nonempty (Unique (F.obj ⟨Stonean.of PEmpty.{u + 1}⟩)))
    (hBin : ∀ S₁ S₂ : Stonean.{u},
      Function.Bijective (fun x : F.obj ⟨S₁ ⨿ S₂⟩ ↦
        (F.map coprod.inl.op x, F.map coprod.inr.op x))) :
    CondensedSet.{u} :=
  have : PreservesFiniteProducts F :=
    (Presheaf.isSheaf_iff_preservesFiniteProducts_of_projective F).mp
      ((extrDiscSheaf_finiteProduct_condition F).mpr ⟨hEmpty, hBin⟩)
  _root_.CondensedSet.ofSheafStonean F

/-- Positive sheaf witness: the presheaf `S ↦ C(S, Bool)` of continuous Boolean-valued functions on
`Stonean`. -/
@[expose] def continuousBoolPresheaf : Stonean.{u}ᵒᵖ ⥤ Type u where
  obj S := C(S.unop, Bool)
  map f := ↾fun g ↦ g.comp f.unop.hom.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The continuous-function presheaf `S ↦ C(S, Bool)` satisfies the empty-singleton and binary
disjoint-union bijection conditions, and is therefore a coherent sheaf on `Stonean`. -/
theorem isSheaf_continuousBoolPresheaf :
    Presheaf.IsSheaf (coherentTopology Stonean.{u}) continuousBoolPresheaf.{u} := by
  rw [extrDiscSheaf_sum_condition]
  constructor
  · refine ⟨⟨⟨⟨PEmpty.elim, continuous_of_discreteTopology⟩⟩, fun g ↦ ?_⟩⟩
    exact ContinuousMap.ext fun x ↦ x.elim
  · intro S₁ S₂
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine ContinuousMap.ext fun x ↦ ?_
      cases x with
      | inl x₁ => exact ContinuousMap.congr_fun h1 x₁
      | inr x₂ => exact ContinuousMap.congr_fun h2 x₂
    · rintro ⟨g₁, g₂⟩
      let g₁' : C(S₁, Bool) := g₁
      let g₂' : C(S₂, Bool) := g₂
      refine ⟨⟨Sum.elim g₁' g₂', g₁'.continuous.sumElim g₂'.continuous⟩, ?_⟩
      apply Prod.ext
      · exact ContinuousMap.ext fun _ ↦ rfl
      · exact ContinuousMap.ext fun _ ↦ rfl

/-- Negative sharpness witness: the constant presheaf on `Stonean` with value `ULift Bool`. -/
@[expose] def constBoolPresheaf : Stonean.{u}ᵒᵖ ⥤ Type v :=
  (Functor.const Stonean.{u}ᵒᵖ).obj (ULift.{v} Bool)

/-- The constant presheaf `S ↦ ULift Bool` fails the empty-set singleton condition and is therefore
not a coherent sheaf on `Stonean`. -/
theorem not_isSheaf_constBoolPresheaf :
    ¬ Presheaf.IsSheaf (coherentTopology Stonean.{u}) constBoolPresheaf.{u, v} := by
  intro hSheaf
  obtain ⟨⟨huniq⟩, _⟩ :=
    (extrDiscSheaf_finiteProduct_condition constBoolPresheaf.{u, v}).mp hSheaf
  have heq : (ULift.up true : ULift.{v} Bool) = ULift.up false :=
    (huniq.uniq _).trans (huniq.uniq _).symm
  cases heq

end PaperLib.Condensed.CondensedSet
