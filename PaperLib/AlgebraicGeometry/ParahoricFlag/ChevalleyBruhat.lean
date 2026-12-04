/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ChevalleyCollect
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.RankOne
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Generation
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl

/-!
# Finite Bruhat Decomposition and Big-Cell Covering for Chevalley Groups

This module proves the finite Bruhat decomposition and open big-cell covering for the generated
Chevalley subgroup `chevalleyGenPoints D F ≤ D.points F` over an arbitrary field `F` and arbitrary
valid `ChevalleyDatum D`.

## Main declarations

- `AlgebraicGeometry.Parahoric.chevalleyGenPoints`, `chevalleyGenPoints_def`,
  `rootSubgroupPoints_mem_chevalleyGenPoints`, `torusPoints_mem_chevalleyGenPoints`,
  `borelSubgroup_le_chevalleyGenPoints`, `weylSubgroup_le_chevalleyGenPoints`: the generated
  Chevalley subgroup `⟨U_γ(A), T_D(A)⟩ ≤ D.points A` and its basic inclusions.
- `AlgebraicGeometry.Parahoric.chevalleyBigCell`, `chevalleyBigCell_def`,
  `mem_chevalleyBigCell_iff`, `one_mem_chevalleyBigCell`, `chevalleyBigCell_nonempty`,
  `chevalleyBigCell_subset_chevalleyGenPoints`: the open big cell
  `Ω(A) = U⁻(A) · T_D(A) · U⁺(A) ⊆ D.points A`, its non-vacuity, and containment in
  `chevalleyGenPoints D A`.
- `AlgebraicGeometry.Parahoric.mem_weylSubgroup_iff_exists_word_mul_torus`: every element of
  `D.weylSubgroup A` factors as a simple-Weyl word times a torus element.
- `AlgebraicGeometry.Parahoric.weylSubgroup_conj_rootSubgroupPoints`: conjugation of root subgroups
  by elements of `D.weylSubgroup F` over a field `F`.
- `AlgebraicGeometry.Parahoric.mem_chevalleyGenPoints_iff_exists_bruhat`: the finite Bruhat
  decomposition `G_gen(F) = ⋃_{n ∈ N} B(F) n B(F)` over any field `F`.
- `AlgebraicGeometry.Parahoric.chevalleyGenPoints_subset_iUnion_weylWord_mul_bigCell`: every
  element of `G_gen(F)` lies in a Weyl-word translate `n_l · Ω(F)` of the open big cell.
-/

public section

open Multiplicative TauCeti TauCeti.DynkinType

namespace AlgebraicGeometry.Parahoric

universe v

variable {t : DynkinType} {ht : t.Valid}

/-- The generated Chevalley subgroup `G_gen(A) = ⟨U_γ(A), T_D(A)⟩ ≤ D.points A`. -/
noncomputable def chevalleyGenPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    Subgroup (D.points A) :=
  Subgroup.closure
    ((⋃ γ : Fin t.numRoots, Set.range (D.rootSubgroupPoints γ A)) ∪ Set.range (D.torusPoints A))

/-- Definitional unfolding of `chevalleyGenPoints D A` as a subgroup closure. -/
theorem chevalleyGenPoints_def (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    chevalleyGenPoints D A =
      Subgroup.closure
        ((⋃ γ : Fin t.numRoots, Set.range (D.rootSubgroupPoints γ A)) ∪
          Set.range (D.torusPoints A)) := by
  rfl

/-- Every root subgroup element `D.rootSubgroupPoints γ A u` lies in `chevalleyGenPoints D A`. -/
@[simp]
theorem rootSubgroupPoints_mem_chevalleyGenPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] (γ : Fin t.numRoots) (u : Multiplicative A) :
    D.rootSubgroupPoints γ A u ∈ chevalleyGenPoints D A :=
  Subgroup.subset_closure (Or.inl (Set.mem_iUnion.mpr ⟨γ, u, rfl⟩))

/-- Every torus point `D.torusPoints A s` lies in `chevalleyGenPoints D A`. -/
@[simp]
theorem torusPoints_mem_chevalleyGenPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] (s : Fin t.rank → Aˣ) :
    D.torusPoints A s ∈ chevalleyGenPoints D A :=
  Subgroup.subset_closure (Or.inr ⟨s, rfl⟩)

/-- The Borel subgroup `D.borelSubgroup A` is contained in `chevalleyGenPoints D A`. -/
theorem borelSubgroup_le_chevalleyGenPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    D.borelSubgroup A ≤ chevalleyGenPoints D A :=
  (D.borelSubgroup_le_iff A).mpr
    ⟨fun γ _ u => rootSubgroupPoints_mem_chevalleyGenPoints D A γ u,
     fun s => torusPoints_mem_chevalleyGenPoints D A s⟩

/-- The monomial Weyl subgroup `D.weylSubgroup A` is contained in `chevalleyGenPoints D A`. -/
theorem weylSubgroup_le_chevalleyGenPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    D.weylSubgroup A ≤ chevalleyGenPoints D A := by
  rw [D.weylSubgroup_def, Subgroup.closure_le]
  rintro _ (⟨s, rfl⟩ | ⟨i, rfl⟩)
  · exact torusPoints_mem_chevalleyGenPoints D A s
  · dsimp only
    rw [D.weylElement_def]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (rootSubgroupPoints_mem_chevalleyGenPoints D A _ _)
      (rootSubgroupPoints_mem_chevalleyGenPoints D A _ _))
      (rootSubgroupPoints_mem_chevalleyGenPoints D A _ _)

/-- The open big cell `Ω(A) = U⁻(A) · T_D(A) · U⁺(A)` inside `D.points A`. -/
def chevalleyBigCell (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] : Set (D.points A) :=
  {g | ∃ uNeg ∈ chevalleyNegPoints D A, ∃ s : Fin t.rank → Aˣ, ∃ uPos ∈ D.positivePoints A,
    g = uNeg * D.torusPoints A s * uPos}

/-- Definitional unfolding of `chevalleyBigCell D A` as the product set
`U⁻(A) · T_D(A) · U⁺(A)`. -/
theorem chevalleyBigCell_def (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    chevalleyBigCell D A =
      {g | ∃ uNeg ∈ chevalleyNegPoints D A, ∃ s : Fin t.rank → Aˣ, ∃ uPos ∈ D.positivePoints A,
        g = uNeg * D.torusPoints A s * uPos} := by
  rfl

/-- Characterization of membership in `chevalleyBigCell D A` as a factorization
`uNeg * D.torusPoints A s * uPos`. -/
@[grind =]
theorem mem_chevalleyBigCell_iff (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (g : D.points A) :
    g ∈ chevalleyBigCell D A ↔
      ∃ uNeg ∈ chevalleyNegPoints D A, ∃ s : Fin t.rank → Aˣ, ∃ uPos ∈ D.positivePoints A,
        g = uNeg * D.torusPoints A s * uPos := Iff.rfl

/-- The identity element belongs to the open big cell `chevalleyBigCell D A`. -/
@[simp]
theorem one_mem_chevalleyBigCell (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    (1 : D.points A) ∈ chevalleyBigCell D A :=
  ⟨1, Subgroup.one_mem _, 1, 1, Subgroup.one_mem _, by simp⟩

/-- The open big cell `chevalleyBigCell D A` is nonempty for every commutative ring `A`. -/
theorem chevalleyBigCell_nonempty (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    (chevalleyBigCell D A).Nonempty :=
  ⟨1, one_mem_chevalleyBigCell D A⟩

/-- The open big cell `chevalleyBigCell D A` is contained in `chevalleyGenPoints D A`. -/
theorem chevalleyBigCell_subset_chevalleyGenPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] :
    chevalleyBigCell D A ⊆ (chevalleyGenPoints D A : Set (D.points A)) := by
  rintro _ ⟨uNeg, huNeg, s, uPos, huPos, rfl⟩
  have hneg : chevalleyNegPoints D A ≤ chevalleyGenPoints D A :=
    (chevalleyNegPoints_le_iff D).mpr fun γ _ u => rootSubgroupPoints_mem_chevalleyGenPoints D A γ u
  have hpos : D.positivePoints A ≤ chevalleyGenPoints D A :=
    (D.positivePoints_le_iff).mpr fun γ _ u => rootSubgroupPoints_mem_chevalleyGenPoints D A γ u
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hneg huNeg)
    (torusPoints_mem_chevalleyGenPoints D A s)) (hpos huPos)

/-- Every element of `D.weylSubgroup A` equals `n_l * t` for a Weyl word `l : List (Fin t.rank)`
and a torus element `t ∈ (D.torusPoints A).range`. -/
theorem mem_weylSubgroup_iff_exists_word_mul_torus (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] (n : D.points A) :
    n ∈ D.weylSubgroup A ↔
      ∃ (l : List (Fin t.rank)) (s : Fin t.rank → Aˣ),
        n = (l.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod * D.torusPoints A s := by
  constructor
  · intro hn
    have hnorm := D.weylSubgroup_le_normalizer_range_torusPoints A
    rw [D.weylSubgroup_def] at hn
    induction hn using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨s, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨[], s, by simp⟩
      · exact ⟨[i], 1, by simp⟩
    | one => exact ⟨[], 1, by simp⟩
    | mul a b ha hb iha ihb =>
      obtain ⟨l₁, s₁, rfl⟩ := iha
      obtain ⟨l₂, s₂, rfl⟩ := ihb
      let w₂ := (l₂.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod
      have hw₂_W : w₂ ∈ D.weylSubgroup A :=
        Subgroup.list_prod_mem _ fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
          exact D.weylElement_mem_weylSubgroup A i
      have hconj : w₂⁻¹ * D.torusPoints A s₁ * w₂ ∈ (D.torusPoints A).range := by
        have := (Subgroup.mem_normalizer_iff.mp (hnorm (Subgroup.inv_mem _ hw₂_W))
          (D.torusPoints A s₁)).mp ⟨s₁, rfl⟩
        simpa only [inv_inv] using this
      obtain ⟨s₁', hs₁'⟩ := hconj
      refine ⟨l₁ ++ l₂, s₁' * s₂, ?_⟩
      rw [List.map_append, List.prod_append, map_mul, hs₁']
      dsimp only [w₂]
      group
    | inv a ha iha =>
      obtain ⟨l, s, rfl⟩ := iha
      have hword_inv : ∀ (l' : List (Fin t.rank)),
          ∃ (l'' : List (Fin t.rank)) (s' : Fin t.rank → Aˣ),
            ((l'.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod)⁻¹ =
              (l''.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod *
                D.torusPoints A s' := by
        intro l'
        induction l' with
        | nil => exact ⟨[], 1, by simp⟩
        | cons i tl ih =>
          obtain ⟨l'', s', htl⟩ := ih
          have hinv_i : (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ =
              D.weylElement (t.simpleIndex ht i) A 1 *
                D.torusPoints A (D.simpleCorootParameter i A (-1)) := by
            rw [← D.simpleCorootPoints_eq_torusPoints]
            apply inv_eq_of_mul_eq_one_right
            rw [← mul_assoc, D.weylElement_mul_self, ← map_mul]; simp
          have hni_W : D.weylElement (t.simpleIndex ht i) A 1 ∈ D.weylSubgroup A :=
            D.weylElement_mem_weylSubgroup A i
          have hconj : (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ * D.torusPoints A s' *
              D.weylElement (t.simpleIndex ht i) A 1 ∈ (D.torusPoints A).range := by
            have := (Subgroup.mem_normalizer_iff.mp (hnorm (Subgroup.inv_mem _ hni_W))
              (D.torusPoints A s')).mp ⟨s', rfl⟩
            simpa only [inv_inv] using this
          obtain ⟨s'', hs''⟩ := hconj
          refine ⟨l'' ++ [i], s'' * D.simpleCorootParameter i A (-1), ?_⟩
          rw [List.map_cons, List.prod_cons, mul_inv_rev, htl, hinv_i, List.map_append,
            List.prod_append, List.map_singleton, List.prod_singleton, map_mul, hs'']
          group
      obtain ⟨l'', s', hl''⟩ := hword_inv l
      let w'' := (l''.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod
      have hw''_W : w'' ∈ D.weylSubgroup A :=
        Subgroup.list_prod_mem _ fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
          exact D.weylElement_mem_weylSubgroup A i
      have hconj : w''⁻¹ * (D.torusPoints A s)⁻¹ * w'' ∈ (D.torusPoints A).range := by
        have := (Subgroup.mem_normalizer_iff.mp (hnorm (Subgroup.inv_mem _ hw''_W))
          (D.torusPoints A s)⁻¹).mp ⟨s⁻¹, map_inv _ _⟩
        simpa only [inv_inv] using this
      obtain ⟨s₀, hs₀⟩ := hconj
      refine ⟨l'', s₀ * s', ?_⟩
      rw [mul_inv_rev, hl'', map_mul, hs₀]
      dsimp only [w'']
      group
  · rintro ⟨l, s, rfl⟩
    refine Subgroup.mul_mem _ (Subgroup.list_prod_mem _ fun x hx => ?_)
      (D.torusPoints_mem_weylSubgroup A s)
    rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
    exact D.weylElement_mem_weylSubgroup A i

/-- Conjugation by any element `r ∈ D.weylSubgroup F` maps `x_γ(c)` into the root subgroup
`x_{w γ}` where `w = D.weylProjection F ⟨r, hr⟩`. -/
theorem weylSubgroup_conj_rootSubgroupPoints (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (r : D.points F) (hr : r ∈ D.weylSubgroup F) (γ : Fin t.numRoots) (c : F) :
    ∃ c' : F, r * D.rootSubgroupPoints γ F (ofAdd c) * r⁻¹ =
      D.rootSubgroupPoints
        ((t.simplyConnectedRootDatum ht).weylGroupToPerm (D.weylProjection F ⟨r, hr⟩) γ) F
        (ofAdd c') := by
  obtain ⟨l, s, rfl⟩ := (mem_weylSubgroup_iff_exists_word_mul_torus D F r).mp hr
  have hword_conj : ∀ (l' : List (Fin t.rank))
      (hl' : (l'.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod ∈ D.weylSubgroup F)
      (β : Fin t.numRoots) (x : F),
      ∃ x' : F,
        (l'.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod *
          D.rootSubgroupPoints β F (ofAdd x) *
          ((l'.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod)⁻¹ =
        D.rootSubgroupPoints
          ((t.simplyConnectedRootDatum ht).weylGroupToPerm (D.weylProjection F ⟨_, hl'⟩) β) F
          (ofAdd x') := by
    intro l'
    induction l' with
    | nil =>
      intro hl' β x
      refine ⟨x, ?_⟩
      have h1 : (⟨(List.map (fun i => D.weylElement (t.simpleIndex ht i) F 1) []).prod, hl'⟩ :
          D.weylSubgroup F) = 1 := by ext; simp
      rw [h1, map_one, map_one, Equiv.Perm.one_apply]
      simp
    | cons i tl ih =>
      intro hl' β x
      have htl : (tl.map fun j => D.weylElement (t.simpleIndex ht j) F 1).prod ∈
          D.weylSubgroup F :=
        Subgroup.list_prod_mem _ fun y hy => by
          rw [List.mem_map] at hy; obtain ⟨j, _, rfl⟩ := hy
          exact D.weylElement_mem_weylSubgroup F j
      obtain ⟨x₁, hx₁⟩ := ih htl β x
      let δ := (t.simplyConnectedRootDatum ht).weylGroupToPerm (D.weylProjection F ⟨_, htl⟩) β
      refine ⟨((t.chevalleyWeylSign ht (t.simpleIndex ht i) δ : ℤ) : F) * x₁, ?_⟩
      have hcons : (⟨((i :: tl).map fun j => D.weylElement (t.simpleIndex ht j) F 1).prod, hl'⟩ :
          D.weylSubgroup F) =
          ⟨D.weylElement (t.simpleIndex ht i) F 1, D.weylElement_mem_weylSubgroup F i⟩ *
            ⟨_, htl⟩ := by ext; simp
      rw [hcons, map_mul, map_mul, Equiv.Perm.mul_apply, D.weylProjection_weylElement]
      rw [List.map_cons, List.prod_cons, mul_inv_rev]
      have hassoc : D.weylElement (t.simpleIndex ht i) F 1 *
            (tl.map fun j => D.weylElement (t.simpleIndex ht j) F 1).prod *
            D.rootSubgroupPoints β F (ofAdd x) *
            (((tl.map fun j => D.weylElement (t.simpleIndex ht j) F 1).prod)⁻¹ *
              (D.weylElement (t.simpleIndex ht i) F 1)⁻¹) =
          D.weylElement (t.simpleIndex ht i) F 1 *
            ((tl.map fun j => D.weylElement (t.simpleIndex ht j) F 1).prod *
              D.rootSubgroupPoints β F (ofAdd x) *
              ((tl.map fun j => D.weylElement (t.simpleIndex ht j) F 1).prod)⁻¹) *
            (D.weylElement (t.simpleIndex ht i) F 1)⁻¹ := by group
      rw [hassoc, hx₁, D.weylElement_conj_rootSubgroupPoints]
      rfl
  have hwl : (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod ∈ D.weylSubgroup F :=
    Subgroup.list_prod_mem _ fun y hy => by
      rw [List.mem_map] at hy; obtain ⟨j, _, rfl⟩ := hy
      exact D.weylElement_mem_weylSubgroup F j
  have hprod : (⟨(l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod *
      D.torusPoints F s, hr⟩ : D.weylSubgroup F) =
      ⟨_, hwl⟩ * ⟨D.torusPoints F s, D.torusPoints_mem_weylSubgroup F s⟩ := rfl
  rw [hprod, map_mul, D.weylProjection_torusPoints, mul_one]
  obtain ⟨c', hc'⟩ := hword_conj l hwl γ ((torusCharacter s (D.coordinateRoot γ) : F) * c)
  refine ⟨c', ?_⟩
  have hstep : (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod * D.torusPoints F s *
        D.rootSubgroupPoints γ F (ofAdd c) *
        ((l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod * D.torusPoints F s)⁻¹ =
      (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod *
        (D.torusPoints F s * D.rootSubgroupPoints γ F (ofAdd c) * (D.torusPoints F s)⁻¹) *
        ((l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod)⁻¹ := by group
  rw [hstep, D.torusPoints_conj_rootSubgroupPoints, hc']

/-- The finite Bruhat union `⋃_{n ∈ N} B n B` over a field `F` is left-stable under every simple
Weyl representative `nᵢ`. -/
private theorem simpleWeyl_mul_bruhat_mem (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (i : Fin t.rank) (n : D.points F) (hn : n ∈ D.weylSubgroup F)
    (b₁ : D.points F) (hb₁ : b₁ ∈ D.borelSubgroup F)
    (b₂ : D.points F) (hb₂ : b₂ ∈ D.borelSubgroup F) :
    ∃ n' ∈ D.weylSubgroup F, ∃ b₁' ∈ D.borelSubgroup F, ∃ b₂' ∈ D.borelSubgroup F,
      D.weylElement (t.simpleIndex ht i) F 1 * (b₁ * n * b₂) = b₁' * n' * b₂' := by
  let α := t.simpleIndex ht i
  let ni := D.weylElement α F 1
  have hni_W : ni ∈ D.weylSubgroup F := D.weylElement_mem_weylSubgroup F i
  obtain ⟨u, hu, s, rfl⟩ := (D.mem_borelSubgroup_iff F).mp hb₁
  obtain ⟨a, u', hu', rfl⟩ := (mem_positivePoints_iff_exists_simple_mul_diff D i F u).mp hu
  have hdiff_le_B : posPointsDiffSimple D i F ≤ D.borelSubgroup F := by
    rw [posPointsDiffSimple_def]
    refine iSup₂_le fun γ hγ => ?_
    rintro _ ⟨v, rfl⟩
    exact D.positivePoints_le_borelSubgroup F (D.rootSubgroupPoints_mem_positivePoints F hγ.1 v)
  let m := D.torusPoints F s * n
  have hm : m ∈ D.weylSubgroup F := Subgroup.mul_mem _ (D.torusPoints_mem_weylSubgroup F s) hn
  have hu''_mem : D.rootSubgroupPoints α F (ofAdd a) * u' *
      (D.rootSubgroupPoints α F (ofAdd a))⁻¹ ∈ posPointsDiffSimple D i F :=
    (Subgroup.mem_normalizer_iff.mp (simpleRoot_mem_normalizer_posPointsDiffSimple D i F a).1 u').mp
      hu'
  set u'' := D.rootSubgroupPoints α F (ofAdd a) * u' * (D.rootSubgroupPoints α F (ofAdd a))⁻¹
  have hswap : D.rootSubgroupPoints α F (ofAdd a) * u' =
      u'' * D.rootSubgroupPoints α F (ofAdd a) := by
    dsimp only [u'']; group
  have hni_u'' : ni * u'' * ni⁻¹ ∈ D.borelSubgroup F :=
    hdiff_le_B ((Subgroup.mem_normalizer_iff.mp
      (weylElement_mem_normalizer_posPointsDiffSimple D i F) u'').mp hu''_mem)
  let δ := (t.simplyConnectedRootDatum ht).weylGroupToPerm
    (D.weylProjection F ⟨m⁻¹, Subgroup.inv_mem _ hm⟩) α
  by_cases hδpos : δ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
  · obtain ⟨c', hc'⟩ := weylSubgroup_conj_rootSubgroupPoints D F m⁻¹ (Subgroup.inv_mem _ hm) α a
    have hmem_B : m⁻¹ * D.rootSubgroupPoints α F (ofAdd a) * m ∈ D.borelSubgroup F := by
      have : m⁻¹ * D.rootSubgroupPoints α F (ofAdd a) * (m⁻¹)⁻¹ =
          D.rootSubgroupPoints δ F (ofAdd c') := hc'
      rw [inv_inv] at this
      rw [this]
      exact D.positivePoints_le_borelSubgroup F (D.rootSubgroupPoints_mem_positivePoints F hδpos _)
    refine ⟨ni * m, Subgroup.mul_mem _ hni_W hm,
      ni * u'' * ni⁻¹, hni_u'',
      (m⁻¹ * D.rootSubgroupPoints α F (ofAdd a) * m) * b₂,
      Subgroup.mul_mem _ hmem_B hb₂, ?_⟩
    rw [hswap]
    dsimp only [m, ni, α]
    group
  · by_cases ha0 : a = 0
    · refine ⟨ni * m, Subgroup.mul_mem _ hni_W hm,
        ni * u'' * ni⁻¹, hni_u'', b₂, hb₂, ?_⟩
      rw [hswap, ha0, ofAdd_zero, map_one, mul_one]
      dsimp only [m, ni, α]
      group
    · let au : Fˣ := Units.mk0 a ha0
      have hexch := D.weylElement_mul_rootSubgroup_mul_weylElement i F au
      dsimp only at hexch
      have hmα_pos : (t.simplyConnectedRootDatum ht).weylGroupToPerm
          (D.weylProjection F ⟨m⁻¹, Subgroup.inv_mem _ hm⟩)
          ((t.simplyConnectedRootDatum ht).reflectionPerm α α) ∈
          posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
        have hnegδ : δ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
          rw [mem_negRoots]; rwa [mem_posRoots] at hδpos
        have hEq : (t.simplyConnectedRootDatum ht).weylGroupToPerm
            (D.weylProjection F ⟨m⁻¹, Subgroup.inv_mem _ hm⟩)
            ((t.simplyConnectedRootDatum ht).reflectionPerm α α) =
            (t.simplyConnectedRootDatum ht).reflectionPerm δ δ := by
          apply (t.simplyConnectedRootDatum ht).root.injective
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
          rw [← RootPairing.weylGroup_apply_root, RootPairing.root_reflectionPerm,
            RootPairing.reflection_apply_self, smul_neg, ← RootPairing.weylGroup_apply_root]
        rw [hEq, mem_posRoots, ← DynkinType.reflectionPerm_rationalRootSystem]
        exact (isPos_reflectionPerm_self_iff_mem_negRoots (t.rationalRootSystem ht)
          (t.rationalBase ht) δ).mpr hnegδ
      have hconj_ni := D.weylElement_conj_rootSubgroupPoints i α F (-((au⁻¹ : Fˣ) : F))
      obtain ⟨c', hc'⟩ := weylSubgroup_conj_rootSubgroupPoints D F m⁻¹ (Subgroup.inv_mem _ hm)
        ((t.simplyConnectedRootDatum ht).reflectionPerm α α)
        (((t.chevalleyWeylSign ht α α : ℤ) : F) * -((au⁻¹ : Fˣ) : F))
      have hmem_B : m⁻¹ * (ni * D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) * ni⁻¹) * m ∈
          D.borelSubgroup F := by
        rw [hconj_ni]
        have : m⁻¹ * D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm α α) F
            (ofAdd (((t.chevalleyWeylSign ht α α : ℤ) : F) * -((au⁻¹ : Fˣ) : F))) * (m⁻¹)⁻¹ = _ :=
          hc'
        rw [inv_inv] at this
        rw [this]
        exact D.positivePoints_le_borelSubgroup F
          (D.rootSubgroupPoints_mem_positivePoints F hmα_pos _)
      have hni_x : ni * D.rootSubgroupPoints α F (ofAdd a) =
          (D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) *
            D.simpleCorootPoints i F (-au⁻¹)) *
          (ni * D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) * ni⁻¹) := by
        have h1 : ni * D.rootSubgroupPoints α F (ofAdd (au : F)) * ni * ni⁻¹ =
            D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) *
              D.simpleCorootPoints i F (-au⁻¹) * ni *
              D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) * ni⁻¹ :=
          congrArg (· * ni⁻¹) hexch
        rw [mul_inv_cancel_right] at h1
        simpa only [au, Units.val_mk0, mul_assoc] using h1
      have hleft_B : (ni * u'' * ni⁻¹) *
          (D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) *
            D.simpleCorootPoints i F (-au⁻¹)) ∈ D.borelSubgroup F :=
        Subgroup.mul_mem _ hni_u'' (Subgroup.mul_mem _
          (D.positivePoints_le_borelSubgroup F (D.rootSubgroupPoints_mem_positivePoints F
            ((mem_posRoots _ _ _).mpr (RootPairing.Base.isPos_of_mem_support
              (DynkinType.simpleIndex_mem_support i))) _))
          (by rw [D.simpleCorootPoints_eq_torusPoints]
              exact D.range_torusPoints_le_borelSubgroup F ⟨_, rfl⟩))
      refine ⟨m, hm,
        (ni * u'' * ni⁻¹) *
          (D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) *
            D.simpleCorootPoints i F (-au⁻¹)), hleft_B,
        (m⁻¹ * (ni * D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) * ni⁻¹) * m) * b₂,
        Subgroup.mul_mem _ hmem_B hb₂, ?_⟩
      rw [hswap]
      have hstep1 : ni * (u'' * D.rootSubgroupPoints α F (ofAdd a) * D.torusPoints F s * n * b₂) =
          (ni * u'' * ni⁻¹) * (ni * D.rootSubgroupPoints α F (ofAdd a)) * m * b₂ := by
        dsimp only [m]; group
      rw [hstep1, hni_x]
      group

/-- **Finite Bruhat decomposition** for the generated Chevalley subgroup `chevalleyGenPoints D F`
over every field `F`: `G_gen(F) = ⋃_{n ∈ N} B(F) n B(F)`. -/
theorem mem_chevalleyGenPoints_iff_exists_bruhat (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (g : D.points F) :
    g ∈ chevalleyGenPoints D F ↔
      ∃ n ∈ D.weylSubgroup F, ∃ b₁ ∈ D.borelSubgroup F, ∃ b₂ ∈ D.borelSubgroup F,
        g = b₁ * n * b₂ := by
  constructor
  · intro hg
    let S : Set (D.points F) :=
      {x | ∃ n ∈ D.weylSubgroup F, ∃ b₁ ∈ D.borelSubgroup F, ∃ b₂ ∈ D.borelSubgroup F,
        x = b₁ * n * b₂}
    have h1 : (1 : D.points F) ∈ S :=
      ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
    have hB_mul : ∀ b ∈ D.borelSubgroup F, ∀ x ∈ S, b * x ∈ S := by
      rintro b hb _ ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩
      exact ⟨n, hn, b * b₁, Subgroup.mul_mem _ hb hb₁, b₂, hb₂, by group⟩
    have hni_mul : ∀ i : Fin t.rank, ∀ x ∈ S,
        D.weylElement (t.simpleIndex ht i) F 1 * x ∈ S := by
      rintro i _ ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩
      obtain ⟨n', hn', b₁', hb₁', b₂', hb₂', heq⟩ :=
        simpleWeyl_mul_bruhat_mem D F i n hn b₁ hb₁ b₂ hb₂
      exact ⟨n', hn', b₁', hb₁', b₂', hb₂', heq⟩
    have hW_mul : ∀ n ∈ D.weylSubgroup F, ∀ x ∈ S, n * x ∈ S := by
      intro n hn x hx
      obtain ⟨l, s, rfl⟩ := (mem_weylSubgroup_iff_exists_word_mul_torus D F n).mp hn
      rw [mul_assoc]
      have hts : D.torusPoints F s * x ∈ S :=
        hB_mul _ (D.range_torusPoints_le_borelSubgroup F ⟨s, rfl⟩) x hx
      have hword : ∀ (l' : List (Fin t.rank)) (y : D.points F), y ∈ S →
          (l'.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod * y ∈ S := by
        intro l'
        induction l' with
        | nil => intro y hy; simpa using hy
        | cons i tl ih =>
          intro y hy
          rw [List.map_cons, List.prod_cons, mul_assoc]
          exact hni_mul i _ (ih y hy)
      exact hword l _ hts
    have hS_mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
      rintro _ ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩ y hy
      rw [mul_assoc, mul_assoc]
      exact hB_mul b₁ hb₁ _ (hW_mul n hn _ (hB_mul b₂ hb₂ y hy))
    have hS_inv : ∀ x ∈ S, x⁻¹ ∈ S := by
      rintro _ ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩
      refine ⟨n⁻¹, Subgroup.inv_mem _ hn, b₂⁻¹, Subgroup.inv_mem _ hb₂,
        b₁⁻¹, Subgroup.inv_mem _ hb₁, ?_⟩
      group
    let G_S : Subgroup (D.points F) :=
      { carrier := S
        one_mem' := h1
        mul_mem' := fun hx hy => hS_mul _ hx _ hy
        inv_mem' := fun hx => hS_inv _ hx }
    have hle : chevalleyGenPoints D F ≤ G_S := by
      rw [chevalleyGenPoints_def, Subgroup.closure_le]
      rintro x (hx | ⟨s, rfl⟩)
      · obtain ⟨γ, u, rfl⟩ := Set.mem_iUnion.mp hx
        have hmem := D.rootSubgroupPoints_mem_closure γ F u
        refine ((Subgroup.closure_le G_S).mpr ?_) hmem
        rintro _ h
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
        rcases hi with ⟨v, rfl⟩ | ⟨v, rfl⟩
        · exact ⟨1, Subgroup.one_mem _, D.rootSubgroupPoints (t.simpleIndex ht i) F v,
            D.positivePoints_le_borelSubgroup F (D.rootSubgroupPoints_mem_positivePoints F
              ((mem_posRoots _ _ _).mpr (RootPairing.Base.isPos_of_mem_support
                (DynkinType.simpleIndex_mem_support i))) v),
            1, Subgroup.one_mem _, by simp⟩
        · let ε := t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i)
          have hε : ((ε : ℤ) : F) * ((ε : ℤ) : F) = 1 := by
            rw [← Int.cast_mul, ← Units.val_mul]; simp
          have hconj := D.weylElement_conj_rootSubgroupPoints i (t.simpleIndex ht i) F
            (((ε : ℤ) : F) * v.toAdd)
          rw [← mul_assoc, hε, one_mul, ofAdd_toAdd] at hconj
          rw [← hconj]
          have hni_S : D.weylElement (t.simpleIndex ht i) F 1 ∈ G_S :=
            ⟨D.weylElement (t.simpleIndex ht i) F 1, D.weylElement_mem_weylSubgroup F i,
              1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
          have hx_S : D.rootSubgroupPoints (t.simpleIndex ht i) F
              (ofAdd (((ε : ℤ) : F) * v.toAdd)) ∈ G_S :=
            ⟨1, Subgroup.one_mem _,
              D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (((ε : ℤ) : F) * v.toAdd)),
              D.positivePoints_le_borelSubgroup F (D.rootSubgroupPoints_mem_positivePoints F
                ((mem_posRoots _ _ _).mpr (RootPairing.Base.isPos_of_mem_support
                  (DynkinType.simpleIndex_mem_support i))) _),
              1, Subgroup.one_mem _, by simp⟩
          exact G_S.mul_mem (G_S.mul_mem hni_S hx_S) (G_S.inv_mem hni_S)
      · exact ⟨1, Subgroup.one_mem _, D.torusPoints F s,
          D.range_torusPoints_le_borelSubgroup F ⟨s, rfl⟩, 1, Subgroup.one_mem _, by simp⟩
    exact hle hg
  · rintro ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (borelSubgroup_le_chevalleyGenPoints D F hb₁)
      (weylSubgroup_le_chevalleyGenPoints D F hn)) (borelSubgroup_le_chevalleyGenPoints D F hb₂)

/-- **Big-cell covering of `chevalleyGenPoints D F`**: over every field `F`, every element of
`chevalleyGenPoints D F` lies in a Weyl-word translate `n_l · Ω(F)` of the open big cell
`Ω(F) = U⁻(F) · T_D(F) · U⁺(F)`. -/
theorem chevalleyGenPoints_subset_iUnion_weylWord_mul_bigCell (D : t.ChevalleyDatum ht)
    (F : Type v) [Field F] {g : D.points F} (hg : g ∈ chevalleyGenPoints D F) :
    ∃ (l : List (Fin t.rank)) (h : D.points F), h ∈ chevalleyBigCell D F ∧
      g = (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod * h := by
  classical
  obtain ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩ :=
    (mem_chevalleyGenPoints_iff_exists_bruhat D F g).mp hg
  obtain ⟨u₁, hu₁, s₁, rfl⟩ := (D.mem_borelSubgroup_iff F).mp hb₁
  obtain ⟨u₂, hu₂, s₂, rfl⟩ := (D.mem_borelSubgroup_iff F).mp hb₂
  let m := D.torusPoints F s₁ * n
  have hm : m ∈ D.weylSubgroup F := Subgroup.mul_mem _ (D.torusPoints_mem_weylSubgroup F s₁) hn
  obtain ⟨l, sₘ, hml⟩ := (mem_weylSubgroup_iff_exists_word_mul_torus D F m).mp hm
  let nl := (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod
  have hnl_W : nl ∈ D.weylSubgroup F :=
    Subgroup.list_prod_mem _ fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
      exact D.weylElement_mem_weylSubgroup F i
  let w := D.weylProjection F ⟨nl, hnl_W⟩
  let S_pos := posRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)
  let S₁ : Finset (Fin t.numRoots) := S_pos.filter fun γ =>
    ((t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ γ) ∈
      negRoots (t.rationalRootSystem ht) (t.rationalBase ht)
  let S₂ : Finset (Fin t.numRoots) := S_pos.filter fun γ =>
    ((t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ γ) ∈
      posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
  let list_pos : List (Fin t.numRoots) := S₁.toList ++ S₂.toList
  have hlist_nodup : list_pos.Nodup := by
    rw [List.nodup_append]
    refine ⟨S₁.nodup_toList, S₂.nodup_toList, fun γ h₁ γ' h₂ heq => ?_⟩
    subst heq
    rw [Finset.mem_toList] at h₁ h₂
    have hn1 := (Finset.mem_filter.mp h₁).2
    have hp2 := (Finset.mem_filter.mp h₂).2
    rw [mem_negRoots] at hn1; rw [mem_posRoots] at hp2
    exact hn1 hp2
  have hlist_cover : ∀ γ, γ ∈ list_pos ↔
      γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
    intro γ
    simp only [list_pos, List.mem_append, Finset.mem_toList, S₁, S₂, Finset.mem_filter, S_pos,
      mem_posRootsFinset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h' : (t.rationalBase ht).IsPos
          ((t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ γ)
      · exact Or.inr ⟨h, (mem_posRoots _ _ _).mpr h'⟩
      · exact Or.inl ⟨h, (mem_negRoots _ _ _).mpr h'⟩
  obtain ⟨u, hu_eq⟩ := (mem_positivePoints_iff_exists_prod D F hlist_nodup hlist_cover u₁).mp hu₁
  let p₁ := (S₁.toList.map fun γ => D.rootSubgroupPoints γ F (ofAdd (u γ))).prod
  let p₂ := (S₂.toList.map fun γ => D.rootSubgroupPoints γ F (ofAdd (u γ))).prod
  have hu₁_split : u₁ = p₁ * p₂ := by
    rw [← hu_eq, List.map_append, List.prod_append]
  have hw_inv : D.weylProjection F ⟨nl⁻¹, Subgroup.inv_mem _ hnl_W⟩ = w⁻¹ := by
    have hinv : (⟨nl⁻¹, Subgroup.inv_mem _ hnl_W⟩ : D.weylSubgroup F) = ⟨nl, hnl_W⟩⁻¹ := rfl
    rw [hinv, map_inv]
  have hp₁_neg : nl⁻¹ * p₁ * nl ∈ chevalleyNegPoints D F := by
    have hmem : ∀ xs : List (Fin t.numRoots), (∀ γ ∈ xs, γ ∈ S₁) →
        nl⁻¹ * (xs.map fun γ => D.rootSubgroupPoints γ F (ofAdd (u γ))).prod * nl ∈
          chevalleyNegPoints D F := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons γ tl ih =>
        rw [List.map_cons, List.prod_cons]
        have hrew : nl⁻¹ * (D.rootSubgroupPoints γ F (ofAdd (u γ)) *
              (tl.map fun γ => D.rootSubgroupPoints γ F (ofAdd (u γ))).prod) * nl =
            (nl⁻¹ * D.rootSubgroupPoints γ F (ofAdd (u γ)) * nl) *
              (nl⁻¹ * (tl.map fun γ => D.rootSubgroupPoints γ F (ofAdd (u γ))).prod * nl) := by
          group
        rw [hrew]
        refine Subgroup.mul_mem _ ?_ (ih fun δ hδ => hxs δ (List.mem_cons_of_mem γ hδ))
        obtain ⟨c', hc'⟩ := weylSubgroup_conj_rootSubgroupPoints D F nl⁻¹ (Subgroup.inv_mem _ hnl_W)
          γ (u γ)
        rw [inv_inv, hw_inv] at hc'
        rw [hc']
        exact rootSubgroupPoints_mem_chevalleyNegPoints D F
          (Finset.mem_filter.mp (hxs γ List.mem_cons_self)).2 _
    exact hmem S₁.toList fun γ hγ => Finset.mem_toList.mp hγ
  have hp₂_pos : nl⁻¹ * p₂ * nl ∈ D.positivePoints F := by
    have hmem : ∀ xs : List (Fin t.numRoots), (∀ γ ∈ xs, γ ∈ S₂) →
        nl⁻¹ * (xs.map fun γ => D.rootSubgroupPoints γ F (ofAdd (u γ))).prod * nl ∈
          D.positivePoints F := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons γ tl ih =>
        rw [List.map_cons, List.prod_cons]
        have hrew : nl⁻¹ * (D.rootSubgroupPoints γ F (ofAdd (u γ)) *
              (tl.map fun γ => D.rootSubgroupPoints γ F (ofAdd (u γ))).prod) * nl =
            (nl⁻¹ * D.rootSubgroupPoints γ F (ofAdd (u γ)) * nl) *
              (nl⁻¹ * (tl.map fun γ => D.rootSubgroupPoints γ F (ofAdd (u γ))).prod * nl) := by
          group
        rw [hrew]
        refine Subgroup.mul_mem _ ?_ (ih fun δ hδ => hxs δ (List.mem_cons_of_mem γ hδ))
        obtain ⟨c', hc'⟩ := weylSubgroup_conj_rootSubgroupPoints D F nl⁻¹ (Subgroup.inv_mem _ hnl_W)
          γ (u γ)
        rw [inv_inv, hw_inv] at hc'
        rw [hc']
        exact D.rootSubgroupPoints_mem_positivePoints F
          (Finset.mem_filter.mp (hxs γ List.mem_cons_self)).2 _
    exact hmem S₂.toList fun γ hγ => Finset.mem_toList.mp hγ
  let s_tot := sₘ * s₂
  have hpos_final : (D.torusPoints F s_tot)⁻¹ *
      ((nl⁻¹ * p₂ * nl) * D.torusPoints F sₘ * u₂ * D.torusPoints F s₂) ∈ D.positivePoints F := by
    have h1 : (D.torusPoints F s_tot)⁻¹ * (nl⁻¹ * p₂ * nl) * D.torusPoints F s_tot ∈
        D.positivePoints F := by
      have := (Subgroup.mem_normalizer_iff.mp (D.range_torusPoints_le_normalizer_positivePoints F
        ⟨s_tot⁻¹, map_inv _ _⟩) (nl⁻¹ * p₂ * nl)).mp hp₂_pos
      simpa only [inv_inv] using this
    have h2 : (D.torusPoints F s₂)⁻¹ * u₂ * D.torusPoints F s₂ ∈ D.positivePoints F := by
      have := (Subgroup.mem_normalizer_iff.mp (D.range_torusPoints_le_normalizer_positivePoints F
        ⟨s₂⁻¹, map_inv _ _⟩) u₂).mp hu₂
      simpa only [inv_inv] using this
    have heq : (D.torusPoints F s_tot)⁻¹ *
        ((nl⁻¹ * p₂ * nl) * D.torusPoints F sₘ * u₂ * D.torusPoints F s₂) =
        ((D.torusPoints F s_tot)⁻¹ * (nl⁻¹ * p₂ * nl) * D.torusPoints F s_tot) *
          ((D.torusPoints F s₂)⁻¹ * u₂ * D.torusPoints F s₂) := by
      dsimp only [s_tot]
      rw [map_mul]
      group
    rw [heq]
    exact Subgroup.mul_mem _ h1 h2
  refine ⟨l, (nl⁻¹ * p₁ * nl) * D.torusPoints F s_tot *
    ((D.torusPoints F s_tot)⁻¹ *
      ((nl⁻¹ * p₂ * nl) * D.torusPoints F sₘ * u₂ * D.torusPoints F s₂)),
    (mem_chevalleyBigCell_iff D F _).mpr ⟨nl⁻¹ * p₁ * nl, hp₁_neg, s_tot, _, hpos_final, rfl⟩, ?_⟩
  have hml' : D.torusPoints F s₁ * n = nl * D.torusPoints F sₘ := hml
  calc
    u₁ * D.torusPoints F s₁ * n * (u₂ * D.torusPoints F s₂)
        = (p₁ * p₂) * (D.torusPoints F s₁ * n) * u₂ * D.torusPoints F s₂ := by
          rw [hu₁_split]; group
    _ = (p₁ * p₂) * (nl * D.torusPoints F sₘ) * u₂ * D.torusPoints F s₂ := by rw [hml']
    _ = nl * ((nl⁻¹ * p₁ * nl) * D.torusPoints F s_tot *
          ((D.torusPoints F s_tot)⁻¹ *
            ((nl⁻¹ * p₂ * nl) * D.torusPoints F sₘ * u₂ * D.torusPoints F s₂))) := by
          group

end AlgebraicGeometry.Parahoric
