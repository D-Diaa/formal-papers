/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs
public import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.Theorem
public import PaperLib.GroupTheory.Growth.Nilpotent
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Geometry.Group.WordMetric
import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.Degree

/-!
# Separation Profiles of Graphs of Polynomial Growth and Virtually Nilpotent Groups

This module establishes matching asymptotic upper and lower bounds for the combinatorial
separation profile `PaperLib.SimpleGraph.separationProfile` under two-sided polynomial volume
growth, and deduces the exact asymptotic separation profile of every finitely generated virtually
nilpotent group:

1. **Upper bound for graphs of two-sided polynomial ball growth**
   (`PaperLib.SimpleGraph.asympLE_separationProfile_of_polynomialBallGrowth`): if every closed
   metric ball of radius `r ≥ 1` in `X` is finite with cardinality between `c₁ * r ^ d` and
   `c₂ * r ^ d` (`d ≥ 1`, `0 < c₁ ≤ c₂`), then greedy thin-annulus ball peeling yields
   `separationProfile X ≲ (1 + v) ^ (1 - 1 / d)`.
2. **Lower bound for Cayley graphs of two-sided polynomial growth**
   (`PaperLib.SimpleGraph.asympLE_rpow_separationProfile_of_cayley_polynomialGrowth`): for a Cayley
   graph `SimpleGraph.mulCayley S` (`Group.IsFiniteSymmGenSet S`) with two-sided degree-`d` Cayley
   ball growth (`d ≥ 1`), an iterated multi-cut decomposition combined with left-invariant geodesic
   path double counting yields `(1 + v) ^ (1 - 1 / d) ≲ separationProfile (mulCayley S)`.
3. **Exact separation profiles of virtually nilpotent and finite groups**: combining both bounds
   with the Bass–Guivarc'h exact polynomial growth degree theorem yields
   `sep_{Cay(G, S)}(v) ≃ (1 + v) ^ (1 - 1 / d)` for every infinite finitely generated virtually
   nilpotent group of growth degree `d ≥ 1`, constant profile `≃ 1` for finite groups, and
   concrete evaluations on `Multiplicative ℤ` (`d = 1`), `Fin d → Multiplicative ℤ` (`d ≥ 1`),
   and `TauCeti.HeisenbergGroup ℤ` (`d = 4`, exponent `3 / 4`).

## Main declarations

- **General polynomial growth bounds**:
  `PaperLib.SimpleGraph.asympLE_separationProfile_of_polynomialBallGrowth`,
  `PaperLib.SimpleGraph.asympLE_rpow_separationProfile_of_cayley_polynomialGrowth`,
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_of_cayley_polynomialGrowth`.
- **Virtually nilpotent and finite groups**:
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_of_fg_isVirtuallyNilpotent`,
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_of_isVirtuallyNilpotent_of_degree`,
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_of_finite`.
- **Concrete witnesses**:
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_mulCayley_multiplicative_int`,
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_mulCayley_intSymmGenSet`,
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_mulCayley_pi_multiplicative_int`,
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_mulCayley_heisenbergGroup_int`,
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_mulCayley_heisenberg_stdGen`.
-/

public section

open Finset
open _root_.SimpleGraph
open scoped BigOperators ENNReal Pointwise

namespace PaperLib.SimpleGraph

/-! ### 1. Analytic and Cayley-Metric Helpers -/

section Helpers

private lemma one_sub_inv_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ 1 - 1 / (d : ℝ) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdiv : 1 / (d : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hd1
  linarith

private lemma monotoneOn_rpow_one_sub_inv {d : ℕ} (hd : 1 ≤ d) :
    MonotoneOn (fun v : ℝ ↦ (1 + v) ^ (1 - 1 / (d : ℝ))) (Set.Ici 0) :=
  fun _ hx _ _ hxy ↦ Real.rpow_le_rpow (by linarith [Set.mem_Ici.mp hx]) (by linarith)
    (one_sub_inv_nonneg hd)

private lemma rpow_inv_pow_pred {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / (d : ℝ))) ^ (d - 1) = x ^ (1 - 1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul hx.le]
  congr 1; rw [Nat.cast_sub hd, Nat.cast_one]; field_simp [hd_pos.ne']

private lemma edist_le_one_of_adj {V : Type*} {X : SimpleGraph V} {u v : V} (h : X.Adj u v) :
    X.edist u v ≤ 1 :=
  (Walk.cons h .nil).edist_le

private lemma walk_inv_mul_mem_cayleyBall_aux {G : Type*} [Group G] {S : Set G}
    (hSymm : S⁻¹ = S) {x y : G} (w : (mulCayley S).Walk x y) :
    x⁻¹ * y ∈ Group.cayleyBall S w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj _ ih =>
    rw [Walk.length_cons, Group.cayleyBall_def, pow_succ']
    have huv : u⁻¹ * v ∈ S := by
      rcases (mulCayley_adj S u v).mp hadj with ⟨-, h₁ | h₂⟩
      · exact h₁
      · rw [← hSymm, Set.mem_inv, mul_inv_rev, inv_inv]; exact h₂
    exact ⟨u⁻¹ * v, huv, v⁻¹ * z, ih, by group⟩

private lemma edist_mulCayley_le_of_inv_mul_mem_aux {G : Type*} [Group G] {S : Set G} :
    ∀ (n : ℕ) {x y : G}, x⁻¹ * y ∈ Group.cayleyBall S n →
      (mulCayley S).edist x y ≤ (n : ℕ)
  | 0, x, y, hmem => by
    obtain rfl : x = y := inv_mul_eq_one.mp (by simpa [Group.cayleyBall_zero] using hmem); simp
  | n + 1, x, y, hmem => by
    rcases (Group.cayleyBall_succ S n ▸ hmem) with ⟨a, ha, s, hs, has⟩
    have hxz : (mulCayley S).edist x (x * a) ≤ (n : ℕ) :=
      edist_mulCayley_le_of_inv_mul_mem_aux n (by simpa using ha)
    have hzy_mem : (x * a)⁻¹ * y ∈ S := by
      have hcalc : (x * a)⁻¹ * y = s :=
        calc (x * a)⁻¹ * y = a⁻¹ * (x⁻¹ * y) := by group
          _ = a⁻¹ * (a * s) := by rw [← (has : a * s = x⁻¹ * y)]
          _ = s := inv_mul_cancel_left a s
      rwa [hcalc]
    have hzy : (mulCayley S).edist (x * a) y ≤ 1 := by
      by_cases hEq : x * a = y
      · subst hEq; simp
      · exact (Walk.cons ((mulCayley_adj S (x * a) y).mpr ⟨hEq, Or.inl hzy_mem⟩) .nil).edist_le
    calc (mulCayley S).edist x y
        ≤ (mulCayley S).edist x (x * a) + (mulCayley S).edist (x * a) y :=
          (mulCayley S).edist_triangle
      _ ≤ (n : ℕ) + 1 := add_le_add hxz hzy
      _ = ((n + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private lemma edist_mulCayley_le_iff_mem_cayleyBall {G : Type*} [Group G] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (n : ℕ) (x y : G) :
    (mulCayley S).edist x y ≤ (n : ℕ) ↔ x⁻¹ * y ∈ Group.cayleyBall S n := by
  refine ⟨fun h ↦ ?_, edist_mulCayley_le_of_inv_mul_mem_aux n⟩
  obtain ⟨w, hw⟩ := (edist_ne_top_iff_reachable.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)).exists_walk_length_eq_edist
  exact Group.cayleyBall_mono hS.one_mem (Nat.cast_le.mp (hw ▸ h))
    (walk_inv_mul_mem_cayleyBall_aux hS.inv_eq_self w)

private lemma setOf_edist_mulCayley_eq {G : Type*} [Group G] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (n : ℕ) (x : G) :
    {y : G | (mulCayley S).edist x y ≤ (n : ℕ)} = (x * ·) '' Group.cayleyBall S n := by
  ext y
  rw [Set.mem_ofPred_eq, edist_mulCayley_le_iff_mem_cayleyBall hS n x y]
  exact ⟨fun h ↦ ⟨x⁻¹ * y, h, mul_inv_cancel_left x y⟩,
    fun ⟨g, hg, hgx⟩ ↦ by simpa [← hgx] using hg⟩

end Helpers

/-! ### 2. Upper Bound for Graphs of Two-Sided Polynomial Ball Growth -/

section PolynomialBallGrowthUpper

private lemma edist_add_one_le_of_lt_natCast {a : ℕ∞} {r : ℕ} (h : a < (r : ℕ∞)) :
    a + 1 ≤ (r : ℕ∞) := by
  have hne : a ≠ ⊤ := ne_top_of_lt h
  rw [← ENat.natCast_toNat hne] at h ⊢
  exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp h)

private lemma exists_thin_annulus_peeling {V : Type*} [DecidableEq V] (X : SimpleGraph V)
    (F₀ : Finset V) {v R : ℕ} (hR : 1 ≤ R)
    (hball : ∀ x : V, 2 * (F₀.filter fun y ↦ X.edist x y ≤ (2 * R : ℕ)).card ≤ v) :
    ∀ F : Finset V, F ⊆ F₀ →
      ∃ C xs : Finset V,
        C ⊆ F ∧ xs ⊆ F ∧
        (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ ≠ x₂ → (R : ℕ∞) < X.edist x₁ x₂) ∧
        R * C.card ≤ ∑ x ∈ xs, (F₀.filter fun y ↦ X.edist x y ≤ (2 * R : ℕ)).card ∧
        ∀ u ∈ F \ C, ∃ P : Finset V,
          P ⊆ F \ C ∧ u ∈ P ∧ 2 * P.card ≤ v ∧
          ∀ a ∈ P, ∀ b ∈ F \ C, X.Adj a b → b ∈ P := by
  classical
  intro F
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    intro hF_sub
    by_cases hsmall : 2 * F.card ≤ v
    · refine ⟨∅, ∅, empty_subset _, empty_subset _, by simp, by simp, fun u hu ↦ ?_⟩
      rw [sdiff_empty] at hu ⊢; exact ⟨F, Subset.rfl, hu, hsmall, fun _ _ _ hb _ ↦ hb⟩
    · obtain ⟨x, hxF⟩ := card_pos.mp (by omega : 0 < F.card)
      let I : Finset ℕ := Icc (R + 1) (2 * R)
      have hI_card : I.card = R := by rw [Nat.card_Icc]; omega
      let shell : ℕ → Finset V := fun r ↦ F.filter fun y ↦ X.edist x y = (r : ℕ∞)
      obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
        I.exists_min_image (fun r ↦ (shell r).card) ⟨R + 1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      have hr₀_ge : R + 1 ≤ r₀ := (mem_Icc.mp hr₀_mem).1
      have hr₀_le : r₀ ≤ 2 * R := (mem_Icc.mp hr₀_mem).2
      let D : Finset V := F.filter fun y ↦ X.edist x y < (r₀ : ℕ∞)
      let S : Finset V := shell r₀
      let F' : Finset V := F.filter fun y ↦ (r₀ : ℕ∞) < X.edist x y
      have hx_notF' : x ∉ F' := fun hx' ↦ by
        have hlt := (mem_filter.mp hx').2; rw [X.edist_self] at hlt; exact not_lt_of_ge zero_le hlt
      have hF'_lt : F'.card < n := hn ▸ card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ F, fun hEq ↦ hx_notF' (hEq ▸ hxF)⟩)
      obtain ⟨C', xs', hC'_sub, hxs'_sub, hsep', hshell', hcomp'⟩ :=
        ih F'.card hF'_lt F' rfl ((filter_subset _ F).trans hF_sub)
      have hR_S : R * S.card ≤ (F₀.filter fun y ↦ X.edist x y ≤ (2 * R : ℕ)).card := by
        have hdisj : (I : Set ℕ).PairwiseDisjoint shell := fun r₁ _ r₂ _ hne ↦ by
          rw [Function.onFun, Finset.disjoint_left]; intro y hy₁ hy₂
          exact hne (Nat.cast_injective
            ((mem_filter.mp hy₁).2.symm.trans (mem_filter.mp hy₂).2))
        have hbi_sub : I.biUnion shell ⊆ F₀.filter fun y ↦ X.edist x y ≤ (2 * R : ℕ) := by
          intro y hy; obtain ⟨r, hrI, hyr⟩ := mem_biUnion.mp hy
          refine mem_filter.mpr ⟨hF_sub (mem_filter.mp hyr).1, ?_⟩
          rw [(mem_filter.mp hyr).2]; exact_mod_cast (mem_Icc.mp hrI).2
        calc R * S.card = ∑ _r ∈ I, (shell r₀).card := by rw [sum_const, hI_card, smul_eq_mul]
          _ ≤ ∑ r ∈ I, (shell r).card := sum_le_sum fun r hr ↦ hr₀_min r hr
          _ = (I.biUnion shell).card := (card_biUnion hdisj).symm
          _ ≤ (F₀.filter fun y ↦ X.edist x y ≤ (2 * R : ℕ)).card := card_le_card hbi_sub
      have hno_cross : ∀ a ∈ D, ∀ b ∈ F', ¬ X.Adj a b := fun a ha b hb hadj ↦
        not_lt_of_ge (calc X.edist x b ≤ X.edist x a + X.edist a b := X.edist_triangle
          _ ≤ X.edist x a + 1 := add_le_add le_rfl (edist_le_one_of_adj hadj)
          _ ≤ (r₀ : ℕ∞) := edist_add_one_le_of_lt_natCast (mem_filter.mp ha).2)
          (mem_filter.mp hb).2
      have hD_sub_sdiff : D ⊆ F \ (S ∪ C') := fun y hyD ↦ mem_sdiff.mpr
        ⟨(mem_filter.mp hyD).1, fun hySC ↦ (mem_union.mp hySC).elim
          (fun hyS ↦ ne_of_lt (mem_filter.mp hyD).2 (mem_filter.mp hyS).2)
          (fun hyC' ↦ lt_asymm (mem_filter.mp hyD).2 (mem_filter.mp (hC'_sub hyC')).2)⟩
      have hF'_sdiff_sub : F' \ C' ⊆ F \ (S ∪ C') := fun y hy ↦ by
        obtain ⟨hyF', hyC'⟩ := mem_sdiff.mp hy
        exact mem_sdiff.mpr ⟨(mem_filter.mp hyF').1, fun hySC ↦ (mem_union.mp hySC).elim
          (fun hyS ↦ ne_of_gt (mem_filter.mp hyF').2 (mem_filter.mp hyS).2) hyC'⟩
      have hsdiff_mem : ∀ y ∈ F \ (S ∪ C'), y ∈ D ∨ y ∈ F' \ C' := fun y hy ↦ by
        obtain ⟨hyF, hySC⟩ := mem_sdiff.mp hy
        rcases lt_trichotomy (X.edist x y) (r₀ : ℕ∞) with hlt | heq | hgt
        · exact Or.inl (mem_filter.mpr ⟨hyF, hlt⟩)
        · exact absurd (mem_filter.mpr ⟨hyF, heq⟩) (fun h ↦ hySC (mem_union_left C' h))
        · exact Or.inr (mem_sdiff.mpr
            ⟨mem_filter.mpr ⟨hyF, hgt⟩, fun h ↦ hySC (mem_union_right S h)⟩)
      refine ⟨S ∪ C', insert x xs',
        union_subset (filter_subset _ F) (hC'_sub.trans (filter_subset _ F)),
        insert_subset_iff.mpr ⟨hxF, hxs'_sub.trans (filter_subset _ F)⟩, ?_, ?_, ?_⟩
      · intro x₁ hx₁ x₂ hx₂ hne
        rcases mem_insert.mp hx₁ with rfl | hx₁' <;> rcases mem_insert.mp hx₂ with rfl | hx₂'
        · exact absurd rfl hne
        · exact lt_trans (by exact_mod_cast (by omega : R < r₀))
            (mem_filter.mp (hxs'_sub hx₂')).2
        · rw [X.edist_comm]
          exact lt_trans (by exact_mod_cast (by omega : R < r₀)) (mem_filter.mp (hxs'_sub hx₁')).2
        · exact hsep' x₁ hx₁' x₂ hx₂' hne
      · rw [sum_insert (fun h ↦ hx_notF' (hxs'_sub h))]
        calc R * (S ∪ C').card ≤ R * (S.card + C'.card) :=
              Nat.mul_le_mul_left R (card_union_le S C')
          _ = R * S.card + R * C'.card := Nat.mul_add R S.card C'.card
          _ ≤ (F₀.filter fun y ↦ X.edist x y ≤ (2 * R : ℕ)).card +
                ∑ x' ∈ xs', (F₀.filter fun y ↦ X.edist x' y ≤ (2 * R : ℕ)).card :=
              Nat.add_le_add hR_S hshell'
      · intro u hu
        rcases hsdiff_mem u hu with huD | huF'
        · refine ⟨D, hD_sub_sdiff, huD, ?_, fun a ha b hb hadj ↦ ?_⟩
          · have hD_sub : D ⊆ F₀.filter fun y ↦ X.edist x y ≤ (2 * R : ℕ) := fun y hy ↦
              mem_filter.mpr ⟨hF_sub (mem_filter.mp hy).1,
                (le_of_lt (mem_filter.mp hy).2).trans (by exact_mod_cast hr₀_le)⟩
            exact (Nat.mul_le_mul_left 2 (card_le_card hD_sub)).trans (hball x)
          · exact (hsdiff_mem b hb).elim id fun hbF' ↦
              absurd hadj (hno_cross a ha b (mem_sdiff.mp hbF').1)
        · obtain ⟨P, hP_sub, huP, hP_card, hP_closed⟩ := hcomp' u huF'
          refine ⟨P, hP_sub.trans hF'_sdiff_sub, huP, hP_card, fun a ha b hb hadj ↦ ?_⟩
          exact (hsdiff_mem b hb).elim
            (fun hbD ↦ absurd hadj.symm (hno_cross b hbD a (mem_sdiff.mp (hP_sub ha)).1))
            (fun hbF' ↦ hP_closed a ha b hbF' hadj)

private lemma card_centers_covering_le {V : Type*} {X : SimpleGraph V} {d : ℕ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hgrowth : ∀ (x : V) (r : ℕ), 1 ≤ r →
      ({y : V | X.edist x y ≤ r}).Finite ∧
      c₁ * (r : ℝ) ^ d ≤ (({y : V | X.edist x y ≤ r}).ncard : ℝ) ∧
      (({y : V | X.edist x y ≤ r}).ncard : ℝ) ≤ c₂ * (r : ℝ) ^ d)
    {R : ℕ} (hR : 2 ≤ R) {xs : Finset V}
    (hsep : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ ≠ x₂ → (R : ℕ∞) < X.edist x₁ x₂) (y : V) :
    ((xs.filter fun x ↦ X.edist x y ≤ (2 * R : ℕ)).card : ℝ) ≤ (c₂ / c₁) * (9 : ℝ) ^ d := by
  classical
  have hR2 : 1 ≤ R / 2 := by omega
  have h3R : 1 ≤ 3 * R := by omega
  let I : Finset V := xs.filter fun x ↦ X.edist x y ≤ (2 * R : ℕ)
  let Bhalf : V → Finset V := fun x ↦ (hgrowth x (R / 2) hR2).1.toFinset
  let B3 : Finset V := (hgrowth y (3 * R) h3R).1.toFinset
  have hdisj : (I : Set V).PairwiseDisjoint Bhalf := fun x₁ hx₁ x₂ hx₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro z hz₁ hz₂
    have h12 : X.edist x₁ x₂ ≤ (R : ℕ∞) := by
      calc X.edist x₁ x₂ ≤ X.edist x₁ z + X.edist z x₂ := X.edist_triangle
        _ = X.edist x₁ z + X.edist x₂ z := congrArg (X.edist x₁ z + ·) X.edist_comm
        _ ≤ ((R / 2 : ℕ) : ℕ∞) + ((R / 2 : ℕ) : ℕ∞) :=
            add_le_add ((Set.Finite.mem_toFinset _).mp hz₁) ((Set.Finite.mem_toFinset _).mp hz₂)
        _ ≤ (R : ℕ∞) := by exact_mod_cast (by omega : R / 2 + R / 2 ≤ R)
    exact not_lt_of_ge h12 (hsep x₁ (mem_filter.mp hx₁).1 x₂ (mem_filter.mp hx₂).1 hne)
  have hbi_sub : I.biUnion Bhalf ⊆ B3 := fun z hz ↦ by
    obtain ⟨x, hxI, hzx⟩ := mem_biUnion.mp hz
    refine (Set.Finite.mem_toFinset _).mpr ?_
    calc X.edist y z ≤ X.edist y x + X.edist x z := X.edist_triangle
      _ = X.edist x y + X.edist x z := by rw [X.edist_comm]
      _ ≤ ((2 * R : ℕ) : ℕ∞) + ((R / 2 : ℕ) : ℕ∞) :=
          add_le_add (mem_filter.mp hxI).2 ((Set.Finite.mem_toFinset _).mp hzx)
      _ ≤ ((3 * R : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 2 * R + R / 2 ≤ 3 * R)
  have hsum_real : (∑ x ∈ I, ((Bhalf x).card : ℝ)) ≤ (B3.card : ℝ) := by
    exact_mod_cast ((card_biUnion hdisj).symm.trans_le (card_le_card hbi_sub))
  have hBhalf_ge : ∀ x ∈ I, c₁ * ((R / 2 : ℕ) : ℝ) ^ d ≤ ((Bhalf x).card : ℝ) := fun x _ ↦ by
    rw [show (Bhalf x).card = ({z : V | X.edist x z ≤ (R / 2 : ℕ)}).ncard by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]]
    exact (hgrowth x (R / 2) hR2).2.1
  have hB3_le : (B3.card : ℝ) ≤ c₂ * ((3 * R : ℕ) : ℝ) ^ d := by
    rw [show B3.card = ({z : V | X.edist y z ≤ (3 * R : ℕ)}).ncard by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]]
    exact (hgrowth y (3 * R) h3R).2.2
  have h3R_le : ((3 * R : ℕ) : ℝ) ^ d ≤ (9 : ℝ) ^ d * ((R / 2 : ℕ) : ℝ) ^ d := by
    rw [← mul_pow]
    have hnat : ((3 * R : ℕ) : ℝ) ≤ 9 * ((R / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * R ≤ 9 * (R / 2))
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnat d
  have hc₂_nn : 0 ≤ c₂ := by
    have h1 := (hgrowth y 1 le_rfl).2.1.trans (hgrowth y 1 le_rfl).2.2
    simp only [Nat.cast_one, one_pow, mul_one] at h1; linarith
  have hchain : (I.card : ℝ) * (c₁ * ((R / 2 : ℕ) : ℝ) ^ d) ≤
      ((c₂ / c₁) * (9 : ℝ) ^ d) * (c₁ * ((R / 2 : ℕ) : ℝ) ^ d) := by
    calc (I.card : ℝ) * (c₁ * ((R / 2 : ℕ) : ℝ) ^ d)
        = ∑ _x ∈ I, (c₁ * ((R / 2 : ℕ) : ℝ) ^ d) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ I, ((Bhalf x).card : ℝ) := sum_le_sum hBhalf_ge
      _ ≤ (B3.card : ℝ) := hsum_real
      _ ≤ c₂ * ((3 * R : ℕ) : ℝ) ^ d := hB3_le
      _ ≤ c₂ * ((9 : ℝ) ^ d * ((R / 2 : ℕ) : ℝ) ^ d) := mul_le_mul_of_nonneg_left h3R_le hc₂_nn
      _ = ((c₂ / c₁) * (9 : ℝ) ^ d) * (c₁ * ((R / 2 : ℕ) : ℝ) ^ d) := by field_simp [hc₁.ne']
  exact le_of_mul_le_mul_right hchain (by positivity)

private lemma isCutSet_of_closed_pieces {V : Type*} [DecidableEq V] {X : SimpleGraph V}
    (H : X.Subgraph) [Fintype H.verts] (C : Finset V)
    (hcomp : ∀ u ∈ Finset.univ.image (Subtype.val : H.verts → V) \ C, ∃ P : Finset V,
      P ⊆ Finset.univ.image (Subtype.val : H.verts → V) \ C ∧ u ∈ P ∧
      2 * P.card ≤ Fintype.card H.verts ∧
      ∀ a ∈ P, ∀ b ∈ Finset.univ.image (Subtype.val : H.verts → V) \ C, X.Adj a b → b ∈ P) :
    IsCutSet H.coe (Finset.univ.filter fun u : H.verts ↦ u.1 ∈ C) := by
  classical
  let C_H : Finset H.verts := Finset.univ.filter fun u ↦ u.1 ∈ C
  rw [isCutSet_iff]; intro c
  obtain ⟨⟨u₀, hu₀⟩, hu₀_mem⟩ := c.exists_rep
  obtain ⟨P, _, hu₀P, hP_card, hP_closed⟩ := hcomp u₀.1 <| mem_sdiff.mpr
    ⟨mem_image.mpr ⟨u₀, mem_univ u₀, rfl⟩, fun h ↦ hu₀ (mem_filter.mpr ⟨mem_univ u₀, h⟩)⟩
  have hwalk : ∀ {p q : {u : H.verts | u ∉ C_H}},
      (H.coe.induce {u : H.verts | u ∉ C_H}).Walk p q → p.1.1 ∈ P → q.1.1 ∈ P := by
    intro p q w; induction w with
    | nil => exact id
    | @cons a b _ hadj _ ih =>
      intro haP
      exact ih (hP_closed a.1.1 haP b.1.1 (mem_sdiff.mpr
        ⟨mem_image.mpr ⟨b.1, mem_univ b.1, rfl⟩,
          fun h ↦ b.2 (mem_filter.mpr ⟨mem_univ b.1, h⟩)⟩) (H.adj_sub hadj))
  let g : c.supp → P := fun z ↦
    ⟨z.1.1.1, by obtain ⟨w⟩ := c.reachable_of_mem_supp hu₀_mem z.2; exact hwalk w hu₀P⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x : P ↦ x.1) h)))
  have hcard_c : Nat.card c.supp ≤ P.card := by
    have h1 : Nat.card c.supp ≤ Nat.card P := Nat.card_le_card_of_injective g hg_inj
    have h2 : Nat.card P = P.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    omega
  exact (Nat.mul_le_mul_left 2 hcard_c).trans hP_card

private lemma cutNumber_subgraph_le_of_polynomialBallGrowth {V : Type*} (X : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hgrowth : ∀ (x : V) (r : ℕ), 1 ≤ r →
      ({y : V | X.edist x y ≤ r}).Finite ∧
      c₁ * (r : ℝ) ^ d ≤ (({y : V | X.edist x y ≤ r}).ncard : ℝ) ∧
      (({y : V | X.edist x y ≤ r}).ncard : ℝ) ≤ c₂ * (r : ℝ) ^ d)
    (H : X.Subgraph) [Fintype H.verts] :
    (cutNumber H.coe : ℝ) ≤
      (4 * ((c₂ / c₁) * (9 : ℝ) ^ d) * (2 * c₂) ^ (1 / (d : ℝ))) *
          (1 + (Fintype.card H.verts : ℝ)) ^ (1 - 1 / (d : ℝ)) +
        2 * c₂ * (4 : ℝ) ^ d := by
  classical
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set v : ℕ := Fintype.card H.verts
  let M : ℝ := (c₂ / c₁) * (9 : ℝ) ^ d
  let A : ℝ := 4 * M * (2 * c₂) ^ (1 / (d : ℝ))
  let B : ℝ := 2 * c₂ * (4 : ℝ) ^ d
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  by_cases hv_small : (v : ℝ) < B
  · have hcut : (cutNumber H.coe : ℝ) ≤ (v : ℝ) := by exact_mod_cast cutNumber_le_card H.coe
    have hg_nn : 0 ≤ (1 + (v : ℝ)) ^ (1 - 1 / (d : ℝ)) := Real.rpow_nonneg (by positivity) _
    nlinarith
  · have hv_ge : B ≤ (v : ℝ) := not_lt.mp hv_small
    have hv_pos : (0 : ℝ) < (v : ℝ) := lt_of_lt_of_le hB_pos hv_ge
    let t : ℝ := ((v : ℝ) / (2 * c₂)) ^ (1 / (d : ℝ)) / 2
    have ht_ge : 2 ≤ t := by
      have hB_eq : B = (4 : ℝ) ^ d * (2 * c₂) := by dsimp [B]; ring
      have hdiv_ge : (4 : ℝ) ^ d ≤ (v : ℝ) / (2 * c₂) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hrpow_ge : 4 ≤ ((v : ℝ) / (2 * c₂)) ^ (1 / (d : ℝ)) := by
        have h1 := Real.rpow_le_rpow (by positivity) hdiv_ge (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
        rwa [← Real.rpow_natCast (4 : ℝ) d, ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h1
      dsimp [t]; linarith
    let R : ℕ := Nat.floor t
    have hR2 : 2 ≤ R := Nat.le_floor ht_ge
    have hR_le : (R : ℝ) ≤ t := Nat.floor_le (by linarith)
    have ht_le_2R : t ≤ 2 * (R : ℝ) := by
      have hlt : t < (R : ℝ) + 1 := Nat.lt_floor_add_one t
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
      linarith
    let F₀ : Finset V := univ.image (Subtype.val : H.verts → V)
    have hF₀_card : F₀.card = v := by
      rw [card_image_of_injective _ Subtype.val_injective, card_univ]
    have hball_half : ∀ x : V, 2 * (F₀.filter fun y ↦ X.edist x y ≤ (2 * R : ℕ)).card ≤ v := by
      intro x
      have h2R_le : (2 * (R : ℝ)) ^ d ≤ (v : ℝ) / (2 * c₂) :=
        (pow_le_pow_left₀ (by positivity) (by dsimp [t] at hR_le; linarith) d).trans_eq (by
          rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
            one_div_mul_cancel hd_pos.ne', Real.rpow_one])
      have hncard_le : (({y : V | X.edist x y ≤ (2 * R : ℕ)}).ncard : ℝ) ≤ (v : ℝ) / 2 := by
        calc (({y : V | X.edist x y ≤ (2 * R : ℕ)}).ncard : ℝ)
            ≤ c₂ * ((2 * R : ℕ) : ℝ) ^ d := (hgrowth x (2 * R) (by omega)).2.2
          _ = c₂ * (2 * (R : ℝ)) ^ d := by push_cast; rfl
          _ ≤ c₂ * ((v : ℝ) / (2 * c₂)) := mul_le_mul_of_nonneg_left h2R_le hc₂_pos.le
          _ = (v : ℝ) / 2 := by field_simp [hc₂_pos.ne']
      have hnat : (F₀.filter fun y ↦ X.edist x y ≤ (2 * R : ℕ)).card ≤
          ({y : V | X.edist x y ≤ (2 * R : ℕ)}).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun y hy ↦ (mem_filter.mp hy).2) (hgrowth x (2 * R) (by omega)).1
      exact_mod_cast (by linarith [(Nat.cast_le.mpr hnat).trans hncard_le] :
        (2 * (F₀.filter fun y ↦ X.edist x y ≤ (2 * R : ℕ)).card : ℝ) ≤ (v : ℝ))
    obtain ⟨C, xs, _, _, hsep, hshell, hcomp⟩ :=
      exists_thin_annulus_peeling X F₀ (by omega : 1 ≤ R) hball_half F₀ Subset.rfl
    let C_H : Finset H.verts := univ.filter fun u ↦ u.1 ∈ C
    have hCH_card : C_H.card ≤ C.card := by
      rw [← card_image_of_injective C_H Subtype.val_injective]
      exact card_le_card fun y hy ↦ by
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hy; exact (mem_filter.mp hu).2
    have hsum_swap : ∑ x ∈ xs, (F₀.filter fun y ↦ X.edist x y ≤ (2 * R : ℕ)).card =
        ∑ y ∈ F₀, (xs.filter fun x ↦ X.edist x y ≤ (2 * R : ℕ)).card := by
      simp_rw [card_filter]; exact sum_comm
    have hRC_real : (R : ℝ) * (C.card : ℝ) ≤ M * (v : ℝ) :=
      (by exact_mod_cast (hsum_swap ▸ hshell) : (R : ℝ) * (C.card : ℝ) ≤ _).trans
        ((sum_le_sum fun y _ ↦ card_centers_covering_le hc₁ hgrowth hR2 hsep y).trans_eq
          (by rw [sum_const, hF₀_card, nsmul_eq_mul, mul_comm]))
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have hC_le : (C.card : ℝ) ≤ A * (v : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      have ht_eq : t / 2 = (v : ℝ) ^ (1 / (d : ℝ)) / (4 * (2 * c₂) ^ (1 / (d : ℝ))) := by
        dsimp [t]; rw [Real.div_rpow hv_pos.le (by positivity)]; ring
      calc (C.card : ℝ) ≤ M * (v : ℝ) / (R : ℝ) := (le_div_iff₀ hR_pos).mpr (by linarith)
        _ ≤ M * (v : ℝ) / (t / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
        _ = A * ((v : ℝ) / (v : ℝ) ^ (1 / (d : ℝ))) := by
            rw [ht_eq]; dsimp [A]
            have hvr_ne : (v : ℝ) ^ (1 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hv_pos _).ne'
            have hc2r_ne : (2 * c₂) ^ (1 / (d : ℝ)) ≠ 0 :=
              (Real.rpow_pos_of_pos (by positivity) _).ne'
            field_simp [hvr_ne, hc2r_ne]
        _ = A * (v : ℝ) ^ (1 - 1 / (d : ℝ)) := by congr 1; rw [Real.rpow_sub hv_pos, Real.rpow_one]
    calc (cutNumber H.coe : ℝ) ≤ (C_H.card : ℝ) := by
          exact_mod_cast cutNumber_le_of_isCutSet (isCutSet_of_closed_pieces H C hcomp)
      _ ≤ (C.card : ℝ) := by exact_mod_cast hCH_card
      _ ≤ A * (v : ℝ) ^ (1 - 1 / (d : ℝ)) := hC_le
      _ ≤ A * (1 + (v : ℝ)) ^ (1 - 1 / (d : ℝ)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hv_pos.le (by linarith) (one_sub_inv_nonneg hd)) hA_pos.le
      _ ≤ A * (1 + (v : ℝ)) ^ (1 - 1 / (d : ℝ)) + B := le_add_of_nonneg_right hB_pos.le

/-- **Upper bound for graphs of two-sided polynomial ball growth**: if every closed metric ball of
radius `r ≥ 1` in `X` is finite with cardinality between `c₁ * r ^ d` and `c₂ * r ^ d` (`d ≥ 1`,
`0 < c₁ ≤ c₂`), then `separationProfile X ≲ (1 + v) ^ (1 - 1 / d)`. -/
theorem asympLE_separationProfile_of_polynomialBallGrowth {V : Type*} (X : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hgrowth : ∀ (x : V) (r : ℕ), 1 ≤ r →
      ({y : V | X.edist x y ≤ r}).Finite ∧
      c₁ * (r : ℝ) ^ d ≤ (({y : V | X.edist x y ≤ r}).ncard : ℝ) ∧
      (({y : V | X.edist x y ≤ r}).ncard : ℝ) ≤ c₂ * (r : ℝ) ^ d) :
    AsympLE (separationProfile X) (fun v ↦ (1 + v) ^ (1 - 1 / (d : ℝ))) := by
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  let A : ℝ := 4 * ((c₂ / c₁) * (9 : ℝ) ^ d) * (2 * c₂) ^ (1 / (d : ℝ))
  let B : ℝ := 2 * c₂ * (4 : ℝ) ^ d
  let C : ℝ := max A 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine AsympLE.of_le_add hC_pos (fun _ hx ↦ Real.rpow_nonneg (by linarith) _)
    (monotoneOn_rpow_one_sub_inv hd) (D := B) fun r hr ↦ ?_
  have hg_mono : (1 + r) ^ (1 - 1 / (d : ℝ)) ≤ (1 + C * r) ^ (1 - 1 / (d : ℝ)) :=
    monotoneOn_rpow_one_sub_inv hd (Set.mem_Ici.mpr hr)
      (Set.mem_Ici.mpr (mul_nonneg hC_pos.le hr)) (le_mul_of_one_le_left hr (le_max_right _ _))
  have hg_nn : 0 ≤ (1 + C * r) ^ (1 - 1 / (d : ℝ)) :=
    Real.rpow_nonneg (by nlinarith) _
  by_cases hr1 : r < 1
  · rw [separationProfile_of_lt_one X hr1]
    have hB_nn : 0 ≤ B := by positivity
    nlinarith
  · obtain ⟨H, _, hcard, hcut⟩ := exists_subgraph_cutNumber_eq_separationProfile X (not_lt.mp hr1)
    rw [← hcut]
    have hH_mono : (1 + (Fintype.card H.verts : ℝ)) ^ (1 - 1 / (d : ℝ)) ≤
        (1 + r) ^ (1 - 1 / (d : ℝ)) :=
      monotoneOn_rpow_one_sub_inv hd (Set.mem_Ici.mpr (Nat.cast_nonneg _))
        (Set.mem_Ici.mpr hr) hcard
    have hA_nn : 0 ≤ A := by positivity
    calc (cutNumber H.coe : ℝ)
        ≤ A * (1 + (Fintype.card H.verts : ℝ)) ^ (1 - 1 / (d : ℝ)) + B :=
          cutNumber_subgraph_le_of_polynomialBallGrowth X hd hc₁ hc₂ hgrowth H
      _ ≤ A * (1 + r) ^ (1 - 1 / (d : ℝ)) + B :=
          add_le_add (mul_le_mul_of_nonneg_left hH_mono hA_nn) le_rfl
      _ ≤ A * (1 + C * r) ^ (1 - 1 / (d : ℝ)) + B :=
          add_le_add (mul_le_mul_of_nonneg_left hg_mono hA_nn) le_rfl
      _ ≤ C * (1 + C * r) ^ (1 - 1 / (d : ℝ)) + B :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hg_nn) le_rfl

end PolynomialBallGrowthUpper

/-! ### 3. Lower Bound for Cayley Graphs of Two-Sided Polynomial Growth -/

section CayleyPolynomialGrowthLower

private lemma reachable_induce_of_walk {V : Type*} {X : SimpleGraph V} {P : Set V}
    {a b : V} (w : X.Walk a b) (hw : ∀ v ∈ w.support, v ∈ P) :
    (X.induce P).Reachable ⟨a, hw a w.start_mem_support⟩ ⟨b, hw b w.end_mem_support⟩ := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons u v _ hadj p ih =>
    have hv : v ∈ P := hw v (List.mem_cons.mpr (Or.inr p.start_mem_support))
    have hadj' : (X.induce P).Adj ⟨u, hw u List.mem_cons_self⟩ ⟨v, hv⟩ := hadj
    exact hadj'.reachable.trans (ih fun x hx ↦ hw x (List.mem_cons_of_mem _ hx))

private lemma card_subcomp_le_half_of_isCutSet {U : Type*} {Γ : SimpleGraph U}
    {W' : Finset U} {C : Finset U} {S_c : Finset (C : Set U)}
    (hS_cut : IsCutSet (Γ.induce (C : Set U)) S_c)
    {d : (Γ.induce {u : U | u ∉ W'}).ConnectedComponent}
    (hd_sub : ∀ z ∈ d.supp, z.1 ∈ C)
    (hd_notSc : ∀ (z : {u : U | u ∉ W'}) (hz : z ∈ d.supp), (⟨z.1, hd_sub z hz⟩ : C) ∉ S_c) :
    2 * Nat.card d.supp ≤ C.card := by
  classical
  obtain ⟨⟨u₀, hu₀'⟩, hu₀_mem⟩ := d.exists_rep
  let Γ_c := Γ.induce (C : Set U)
  let z₀ : {x : C | x ∉ S_c} := ⟨⟨u₀, hd_sub ⟨u₀, hu₀'⟩ hu₀_mem⟩, hd_notSc ⟨u₀, hu₀'⟩ hu₀_mem⟩
  let d_c := (Γ_c.induce {x : C | x ∉ S_c}).connectedComponentMk z₀
  have hwalk_lift : ∀ {p q : {u : U | u ∉ W'}}
      (w : (Γ.induce {u : U | u ∉ W'}).Walk p q) (hp : p ∈ d.supp),
      (Γ_c.induce {x : C | x ∉ S_c}).Reachable
        ⟨⟨p.1, hd_sub p hp⟩, hd_notSc p hp⟩
        ⟨⟨q.1, hd_sub q (by
          rw [ConnectedComponent.mem_supp_iff] at hp ⊢
          exact (ConnectedComponent.sound ⟨w⟩).symm.trans hp)⟩,
          hd_notSc q (by
            rw [ConnectedComponent.mem_supp_iff] at hp ⊢
            exact (ConnectedComponent.sound ⟨w⟩).symm.trans hp)⟩ := by
    intro p q w; induction w with
    | nil => intro _; exact Reachable.refl _
    | @cons a b _ hadj _ ih =>
      intro ha
      have hb : b ∈ d.supp := by
        rw [ConnectedComponent.mem_supp_iff] at ha ⊢
        exact (ConnectedComponent.sound hadj.reachable).symm.trans ha
      have hadj_c : (Γ_c.induce {x : C | x ∉ S_c}).Adj
          ⟨⟨a.1, hd_sub a ha⟩, hd_notSc a ha⟩ ⟨⟨b.1, hd_sub b hb⟩, hd_notSc b hb⟩ := hadj
      exact hadj_c.reachable.trans (ih hb)
  let g : d.supp → d_c.supp := fun z ↦
    ⟨⟨⟨z.1.1, hd_sub z.1 z.2⟩, hd_notSc z.1 z.2⟩, by
      rw [ConnectedComponent.mem_supp_iff]; apply ConnectedComponent.sound
      obtain ⟨w⟩ := d.reachable_of_mem_supp hu₀_mem z.2; exact (hwalk_lift w hu₀_mem).symm⟩
  have hd_le_dc : Nat.card d.supp ≤ Nat.card d_c.supp :=
    Nat.card_le_card_of_injective g fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1.1) h))
  have hdc_bound : 2 * Nat.card d_c.supp ≤ C.card := by
    have h1 := (isCutSet_iff Γ_c S_c).mp hS_cut d_c
    have hfc : Fintype.card (C : Set U) = C.card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rwa [hfc] at h1
  exact (Nat.mul_le_mul_left 2 hd_le_dc).trans hdc_bound

private lemma exists_multicut_step {U VX : Type*} [Fintype U] {Γ : SimpleGraph U}
    {X : SimpleGraph VX} (f : Γ →g X) (hf : Function.Injective f) {K T k : ℕ}
    (hT : 1 ≤ T) (hU : Fintype.card U ≤ K * T) (W : Finset U)
    (hW_comp : ∀ c : (Γ.induce {u : U | u ∉ W}).ConnectedComponent,
      2 * Nat.card c.supp ≤ T ∨ 2 ^ k * Nat.card c.supp ≤ Fintype.card U) :
    ∃ W' : Finset U,
      (W'.card : ℝ) ≤ (W.card : ℝ) + (2 * K : ℝ) * separationProfile X (Fintype.card U : ℝ) ∧
      ∀ d : (Γ.induce {u : U | u ∉ W'}).ConnectedComponent,
        2 * Nat.card d.supp ≤ T ∨ 2 ^ (k + 1) * Nat.card d.supp ≤ Fintype.card U := by
  classical
  let G_W := Γ.induce {u : U | u ∉ W}
  let compVerts : G_W.ConnectedComponent → Finset U := fun c ↦
    univ.filter fun u ↦ ∃ hu : u ∉ W, G_W.connectedComponentMk ⟨u, hu⟩ = c
  have hcomp_card : ∀ c : G_W.ConnectedComponent, (compVerts c).card = Nat.card c.supp := by
    intro c
    let eC : compVerts c ≃ c.supp :=
      { toFun := fun x ↦ ⟨⟨x.1, (mem_filter.mp x.2).2.choose⟩,
          (c.mem_supp_iff _).mpr (mem_filter.mp x.2).2.choose_spec⟩
        invFun := fun y ↦ ⟨y.1.1, mem_filter.mpr ⟨mem_univ _, y.1.2, (c.mem_supp_iff _).mp y.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe (compVerts c), Fintype.card_congr eC, Nat.card_eq_fintype_card]
  have hcomp_disj : ∀ c₁ c₂ : G_W.ConnectedComponent, c₁ ≠ c₂ →
      Disjoint (compVerts c₁) (compVerts c₂) := fun c₁ c₂ hne ↦ by
    rw [Finset.disjoint_left]; intro u hu₁ hu₂
    exact hne ((mem_filter.mp hu₁).2.choose_spec.symm.trans (mem_filter.mp hu₂).2.choose_spec)
  let allComps : Finset G_W.ConnectedComponent :=
    (Wᶜ : Finset U).attach.image fun ⟨u, hu⟩ ↦ G_W.connectedComponentMk ⟨u, mem_compl.mp hu⟩
  let heavy : Finset G_W.ConnectedComponent := allComps.filter fun c ↦ T < 2 * Nat.card c.supp
  have hmem_allComps : ∀ c : G_W.ConnectedComponent, c ∈ allComps := fun c ↦ by
    obtain ⟨⟨u, hu⟩, huc⟩ := c.exists_rep
    exact mem_image.mpr ⟨⟨u, mem_compl.mpr hu⟩, mem_attach _ _, (c.mem_supp_iff _).mp huc⟩
  have hheavy_card : heavy.card ≤ 2 * K := by
    have hsum_le : ∑ c ∈ heavy, (compVerts c).card ≤ Fintype.card U := by
      rw [← card_biUnion fun c₁ _ c₂ _ hne ↦ hcomp_disj c₁ c₂ hne]; exact card_le_univ _
    have hlo : heavy.card * T ≤ 2 * ∑ c ∈ heavy, (compVerts c).card := by
      rw [mul_sum]
      calc heavy.card * T = ∑ _c ∈ heavy, T := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ heavy, 2 * (compVerts c).card := sum_le_sum fun c hc ↦ by
            have hgt : T < 2 * Nat.card c.supp := (mem_filter.mp hc).2
            rw [hcomp_card c]; omega
    exact Nat.le_of_mul_le_mul_right (by
      calc heavy.card * T ≤ 2 * ∑ c ∈ heavy, (compVerts c).card := hlo
        _ ≤ 2 * Fintype.card U := Nat.mul_le_mul_left 2 hsum_le
        _ ≤ 2 * (K * T) := Nat.mul_le_mul_left 2 hU
        _ = (2 * K) * T := by ring) hT
  have hcut_ex : ∀ c : G_W.ConnectedComponent,
      ∃ S : Finset (compVerts c),
        (S.card : ℝ) ≤ separationProfile X (Fintype.card U : ℝ) ∧
        IsCutSet (Γ.induce (compVerts c : Set U)) S := fun c ↦ by
    obtain ⟨S, hS_card, hS_cut⟩ :=
      exists_isCutSet_card_eq_cutNumber (Γ.induce (compVerts c : Set U))
    refine ⟨S, hS_card ▸ ?_, hS_cut⟩
    have hcard_le : (Fintype.card (compVerts c : Set U) : ℝ) ≤ (Fintype.card U : ℝ) := by
      have hnat : Fintype.card (compVerts c : Set U) ≤ Fintype.card U := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      exact_mod_cast hnat
    exact separationProfile_le_of_subgraph_embed
      (f.comp (Embedding.induce (compVerts c : Set U)).toHom)
      (hf.comp Subtype.val_injective) hcard_le
  choose S_c hS_c_card hS_c_cut using hcut_ex
  let ΔW : Finset U := heavy.biUnion fun c ↦ (S_c c).image Subtype.val
  refine ⟨W ∪ ΔW, ?_, ?_⟩
  · have hΔW : (ΔW.card : ℝ) ≤ (2 * K : ℝ) * separationProfile X (Fintype.card U : ℝ) :=
      (by exact_mod_cast (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)) :
        (ΔW.card : ℝ) ≤ _).trans
        (((sum_le_sum fun c _ ↦ hS_c_card c).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hheavy_card)
            (separationProfile_nonneg X _)))
    exact (by exact_mod_cast card_union_le W ΔW : ((W ∪ ΔW).card : ℝ) ≤ _).trans
      (add_le_add le_rfl hΔW)
  · intro d
    obtain ⟨⟨u₀, hu₀'⟩, hu₀_mem⟩ := d.exists_rep
    have hu₀W : u₀ ∉ W := fun h ↦ hu₀' (mem_union_left ΔW h)
    let c : G_W.ConnectedComponent := G_W.connectedComponentMk ⟨u₀, hu₀W⟩
    have hd_sub_c : ∀ z ∈ d.supp, z.1 ∈ compVerts c := fun z hz ↦ by
      have hzW : z.1 ∉ W := fun h ↦ z.2 (mem_union_left ΔW h)
      refine mem_filter.mpr ⟨mem_univ z.1, hzW, ?_⟩
      obtain ⟨w⟩ := d.reachable_of_mem_supp hu₀_mem hz
      have hw_ind : ∀ v ∈ (w.map (Embedding.induce _).toHom).support, v ∈ {u : U | u ∉ W} := by
        intro v hv; rw [Walk.support_map, List.mem_map] at hv
        obtain ⟨⟨_, hv'⟩, _, rfl⟩ := hv; exact fun h ↦ hv' (mem_union_left ΔW h)
      exact (ConnectedComponent.sound
        (reachable_induce_of_walk (w.map (Embedding.induce _).toHom) hw_ind)).symm
    by_cases hc_heavy : T < 2 * Nat.card c.supp
    · right
      have hc_mem : c ∈ heavy := mem_filter.mpr ⟨hmem_allComps c, hc_heavy⟩
      have hc_bound : 2 ^ k * Nat.card c.supp ≤ Fintype.card U :=
        (hW_comp c).elim (fun h ↦ absurd h (not_le_of_gt hc_heavy)) id
      have h2d : 2 * Nat.card d.supp ≤ Nat.card c.supp :=
        hcomp_card c ▸ card_subcomp_le_half_of_isCutSet (hS_c_cut c) hd_sub_c fun z _ hmem ↦
          z.2 (mem_union_right W (mem_biUnion.mpr ⟨c, hc_mem, mem_image.mpr ⟨_, hmem, rfl⟩⟩))
      calc 2 ^ (k + 1) * Nat.card d.supp = 2 ^ k * (2 * Nat.card d.supp) := by ring
        _ ≤ 2 ^ k * Nat.card c.supp := Nat.mul_le_mul_left (2 ^ k) h2d
        _ ≤ Fintype.card U := hc_bound
    · left
      have hle : Nat.card d.supp ≤ Nat.card c.supp := by
        rw [← hcomp_card c]
        let g' : d.supp → compVerts c := fun z ↦ ⟨z.1.1, hd_sub_c z.1 z.2⟩
        have h1 : Nat.card d.supp ≤ Nat.card (compVerts c) :=
          Nat.card_le_card_of_injective g' fun _ _ h ↦
            Subtype.ext (Subtype.ext (congrArg (fun x : compVerts c ↦ x.1) h))
        have h2 : Nat.card (compVerts c) = (compVerts c).card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        omega
      omega

private lemma exists_multicut_of_card_le_mul {U VX : Type*} [Fintype U] {Γ : SimpleGraph U}
    {X : SimpleGraph VX} (f : Γ →g X) (hf : Function.Injective f) {K T : ℕ}
    (hK : 1 ≤ K) (hT : 1 ≤ T) (hU : Fintype.card U ≤ K * T) :
    ∃ W : Finset U,
      (W.card : ℝ) ≤
        ((Nat.clog 2 (2 * K) * (2 * K) : ℕ) : ℝ) * separationProfile X (Fintype.card U : ℝ) ∧
      ∀ c : (Γ.induce {u : U | u ∉ W}).ConnectedComponent, 2 * Nat.card c.supp ≤ T := by
  have hround : ∀ k : ℕ, ∃ W : Finset U,
      (W.card : ℝ) ≤ ((k * (2 * K) : ℕ) : ℝ) * separationProfile X (Fintype.card U : ℝ) ∧
      ∀ c : (Γ.induce {u : U | u ∉ W}).ConnectedComponent,
        2 * Nat.card c.supp ≤ T ∨ 2 ^ k * Nat.card c.supp ≤ Fintype.card U := by
    intro k; induction k with
    | zero =>
      refine ⟨∅, by simp, fun c ↦ Or.inr ?_⟩
      rw [pow_zero, one_mul]
      exact (Nat.card_le_card_of_injective (fun z : c.supp ↦ z.1.1)
        fun _ _ h ↦ Subtype.ext (Subtype.ext h)).trans_eq Nat.card_eq_fintype_card
    | succ k ih =>
      obtain ⟨W, hW_card, hW_comp⟩ := ih
      obtain ⟨W', hW'_card, hW'_comp⟩ := exists_multicut_step f hf hT hU W hW_comp
      refine ⟨W', hW'_card.trans ?_, hW'_comp⟩
      calc (W.card : ℝ) + (2 * K : ℝ) * separationProfile X (Fintype.card U : ℝ)
          ≤ ((k * (2 * K) : ℕ) : ℝ) * separationProfile X (Fintype.card U : ℝ) +
              (2 * K : ℝ) * separationProfile X (Fintype.card U : ℝ) := add_le_add hW_card le_rfl
        _ = (((k + 1) * (2 * K) : ℕ) : ℝ) * separationProfile X (Fintype.card U : ℝ) := by
            push_cast; ring
  let m : ℕ := Nat.clog 2 (2 * K)
  obtain ⟨W, hW_card, hW_comp⟩ := hround m
  refine ⟨W, hW_card, fun c ↦ (hW_comp c).elim id fun hbig ↦ Nat.le_of_mul_le_mul_right (by
    calc (2 * Nat.card c.supp) * K = (2 * K) * Nat.card c.supp := by ring
      _ ≤ 2 ^ m * Nat.card c.supp :=
          Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) (2 * K))
      _ ≤ Fintype.card U := hbig
      _ ≤ K * T := hU
      _ = T * K := by ring) hK⟩

private lemma edist_getVert_le {V : Type*} {X : SimpleGraph V} {a b : V}
    (w : X.Walk a b) (t : ℕ) : X.edist a (w.getVert t) ≤ (w.length : ℕ∞) := by
  induction w generalizing t with
  | nil => simp
  | @cons u v z hadj p ih =>
    cases t with
    | zero => simp
    | succ t =>
      calc X.edist u (p.getVert t) ≤ X.edist u v + X.edist v (p.getVert t) := X.edist_triangle
        _ ≤ 1 + (p.length : ℕ∞) := add_le_add (edist_le_one_of_adj hadj) (ih t)
        _ = ((Walk.cons hadj p).length : ℕ∞) := by
            rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private lemma mem_support_exists_getVert {V : Type*} {X : SimpleGraph V} {a b : V}
    (w : X.Walk a b) {v : V} (hv : v ∈ w.support) :
    ∃ t : ℕ, t ≤ w.length ∧ w.getVert t = v := by
  induction w with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hv; exact ⟨0, le_rfl, hv.symm⟩
  | @cons _ _ _ _ _ ih =>
    simp only [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨t, ht, hvt⟩ := ih hv'; exact ⟨t + 1, Nat.succ_le_succ ht, hvt⟩

private lemma card_cayleyBall_toFinset {G : Type*} [Group G] {S : Set G}
    (hfin : S.Finite) (n : ℕ) :
    (Group.finite_cayleyBall hfin n).toFinset.card = Group.cayleyGrowth S n := by
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, Group.cayleyBall_def, Group.cayleyGrowth_def]

private lemma reachable_induce_rem_of_walk {V : Type*} [DecidableEq V] {X : SimpleGraph V}
    {B : Finset V} {W_sub : Finset (B : Set V)} {a b : V} (p : X.Walk a b)
    (hpB : ∀ z ∈ p.support, z ∈ (B : Set V))
    (hpW : ∀ z ∈ p.support, z ∉ W_sub.image Subtype.val) :
    ((X.induce (B : Set V)).induce {u : (B : Set V) | u ∉ W_sub}).Reachable
      ⟨⟨a, hpB a p.start_mem_support⟩, fun h ↦
        hpW a p.start_mem_support (mem_image.mpr ⟨_, h, rfl⟩)⟩
      ⟨⟨b, hpB b p.end_mem_support⟩, fun h ↦
        hpW b p.end_mem_support (mem_image.mpr ⟨_, h, rfl⟩)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v _ hadj q ih =>
    have hadj_rem : ((X.induce (B : Set V)).induce {u : (B : Set V) | u ∉ W_sub}).Adj
        ⟨⟨u, hpB u List.mem_cons_self⟩,
          fun h ↦ hpW u List.mem_cons_self (mem_image.mpr ⟨_, h, rfl⟩)⟩
        ⟨⟨v, hpB v (List.mem_cons.mpr (Or.inr q.start_mem_support))⟩,
          fun h ↦ hpW v (List.mem_cons.mpr (Or.inr q.start_mem_support))
            (mem_image.mpr ⟨_, h, rfl⟩)⟩ := hadj
    exact hadj_rem.reachable.trans (ih (fun w hw ↦ hpB w (List.mem_cons_of_mem _ hw))
      (fun w hw ↦ hpW w (List.mem_cons_of_mem _ hw)))

private lemma cayley_ball_path_double_counting {G : Type*} [Group G] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (R : ℕ)
    (W_sub : Finset ((Group.finite_cayleyBall hS.finite (3 * R)).toFinset : Set G))
    (hW_comp : ∀ c : (((mulCayley S).induce
        ((Group.finite_cayleyBall hS.finite (3 * R)).toFinset : Set G)).induce
        {u | u ∉ W_sub}).ConnectedComponent,
      2 * Nat.card c.supp ≤ Group.cayleyGrowth S R) :
    Group.cayleyGrowth S R * Group.cayleyGrowth S R ≤
      2 * (W_sub.card * Group.cayleyGrowth S (2 * R) * (2 * R + 1)) := by
  classical
  let X := mulCayley S
  let B₁ : Finset G := (Group.finite_cayleyBall hS.finite R).toFinset
  let B₂ : Finset G := (Group.finite_cayleyBall hS.finite (2 * R)).toFinset
  let B₃ : Finset G := (Group.finite_cayleyBall hS.finite (3 * R)).toFinset
  let W : Finset G := W_sub.image Subtype.val
  have hB₁_card : B₁.card = Group.cayleyGrowth S R := card_cayleyBall_toFinset hS.finite R
  have hB₂_card : B₂.card = Group.cayleyGrowth S (2 * R) := card_cayleyBall_toFinset hS.finite _
  have hW_card : W.card = W_sub.card := card_image_of_injective W_sub Subtype.val_injective
  have hB₁_sub_B₃ : B₁ ⊆ B₃ := fun g hg ↦ (Set.Finite.mem_toFinset _).mpr
    (Group.cayleyBall_mono hS.one_mem (by omega : R ≤ 3 * R) ((Set.Finite.mem_toFinset _).mp hg))
  have hwalk_ex : ∀ g : G, g ∈ B₂ → ∃ w : X.Walk 1 g, w.length ≤ 2 * R := fun g hg ↦ by
    have hed : X.edist 1 g ≤ ((2 * R : ℕ) : ℕ∞) :=
      (edist_mulCayley_le_iff_mem_cayleyBall hS (2 * R) 1 g).mpr
        (by simpa using (Set.Finite.mem_toFinset _).mp hg)
    obtain ⟨w, hw⟩ := (edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top (2 * R)) hed)).exists_walk_length_eq_edist
    exact ⟨w, Nat.cast_le.mp (hw ▸ hed)⟩
  let γ : ∀ g : G, g ∈ B₂ → X.Walk 1 g := fun g hg ↦ (hwalk_ex g hg).choose
  have hγ_len : ∀ (g : G) (hg : g ∈ B₂), (γ g hg).length ≤ 2 * R :=
    fun g hg ↦ (hwalk_ex g hg).choose_spec
  let vPath : G → Fin (2 * R + 1) → G := fun g t ↦
    if hg : g ∈ B₂ then (γ g hg).getVert t.1 else 1
  have hinv_mul_B₂ : ∀ x ∈ B₁, ∀ y ∈ B₁, x⁻¹ * y ∈ B₂ := fun x hx y hy ↦ by
    refine (Set.Finite.mem_toFinset _).mpr ?_; rw [← hS.cayleyWordLength_le_iff]
    have hx' := hS.cayleyWordLength_le_iff.mpr ((Set.Finite.mem_toFinset _).mp hx)
    have hy' := hS.cayleyWordLength_le_iff.mpr ((Set.Finite.mem_toFinset _).mp hy)
    calc Group.cayleyWordLength S (x⁻¹ * y)
        ≤ Group.cayleyWordLength S x⁻¹ + Group.cayleyWordLength S y :=
          hS.cayleyWordLength_mul_le x⁻¹ y
      _ = Group.cayleyWordLength S x + Group.cayleyWordLength S y := by rw [hS.cayleyWordLength_inv]
      _ ≤ 2 * R := by omega
  let hitPairs : Finset (G × G) :=
    (B₁ ×ˢ B₁).filter fun p ↦ ∃ t : Fin (2 * R + 1), p.1 * vPath (p.1⁻¹ * p.2) t ∈ W
  have hhit_ge : B₁.card * B₁.card ≤ 2 * hitPairs.card := by
    let hitY : G → Finset G := fun x ↦
      B₁.filter fun y ↦ ∃ t : Fin (2 * R + 1), x * vPath (x⁻¹ * y) t ∈ W
    have hhitPairs_eq : hitPairs.card = ∑ x ∈ B₁, (hitY x).card := by
      rw [card_filter, sum_product]; exact sum_congr rfl fun _ _ ↦ by rw [card_filter]
    have hhitY_ge : ∀ x ∈ B₁, B₁.card ≤ 2 * (hitY x).card := fun x hxB₁ ↦ by
      by_cases hxW : x ∈ W
      · have hall : hitY x = B₁ := by
          ext y; simp only [hitY, mem_filter, and_iff_left_iff_imp]; intro hyB₁
          have hg : x⁻¹ * y ∈ B₂ := hinv_mul_B₂ x hxB₁ y hyB₁
          exact ⟨⟨0, Nat.succ_pos _⟩, by simpa [vPath, hg] using hxW⟩
        rw [hall]; omega
      · let G_rem := (X.induce (B₃ : Set G)).induce {u : (B₃ : Set G) | u ∉ W_sub}
        have hx_notWsub : (⟨x, hB₁_sub_B₃ hxB₁⟩ : (B₃ : Set G)) ∉ W_sub := fun h ↦
          hxW (mem_image.mpr ⟨_, h, rfl⟩)
        let c_x : G_rem.ConnectedComponent :=
          G_rem.connectedComponentMk ⟨⟨x, hB₁_sub_B₃ hxB₁⟩, hx_notWsub⟩
        let unhitY : Finset G :=
          B₁.filter fun y ↦ ¬ ∃ t : Fin (2 * R + 1), x * vPath (x⁻¹ * y) t ∈ W
        have hunhit_sub : ∀ (y : G) (hyU : y ∈ unhitY),
            ∃ hyW : (⟨y, hB₁_sub_B₃ (mem_filter.mp hyU).1⟩ : (B₃ : Set G)) ∉ W_sub,
              (⟨⟨y, hB₁_sub_B₃ (mem_filter.mp hyU).1⟩, hyW⟩ :
                {u : (B₃ : Set G) | u ∉ W_sub}) ∈ c_x.supp := fun y hyU ↦ by
          have hyB₁ : y ∈ B₁ := (mem_filter.mp hyU).1
          have hno : ∀ t : Fin (2 * R + 1), x * vPath (x⁻¹ * y) t ∉ W := by
            simpa [unhitY] using (mem_filter.mp hyU).2
          have hg : x⁻¹ * y ∈ B₂ := hinv_mul_B₂ x hxB₁ y hyB₁
          let w_tr : X.Walk x y := ((γ (x⁻¹ * y) hg).map (mulCayleyLeftIso S x).toHom).copy
            (by simp [mulCayleyLeftIso_apply]) (by simp [mulCayleyLeftIso_apply])
          have hw_B₃ : ∀ z ∈ w_tr.support, z ∈ (B₃ : Set G) := fun z hz ↦ by
            rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
            obtain ⟨_, hu_supp, rfl⟩ := hz
            obtain ⟨t, _, rfl⟩ := mem_support_exists_getVert (γ (x⁻¹ * y) hg) hu_supp
            have hu_B₂ : (γ (x⁻¹ * y) hg).getVert t ∈ Group.cayleyBall S (2 * R) := by
              have hed : X.edist 1 ((γ (x⁻¹ * y) hg).getVert t) ≤ ((2 * R : ℕ) : ℕ∞) :=
                (edist_getVert_le (γ (x⁻¹ * y) hg) t).trans (by exact_mod_cast hγ_len _ hg)
              simpa using (edist_mulCayley_le_iff_mem_cayleyBall hS (2 * R) 1 _).mp hed
            change x * (γ (x⁻¹ * y) hg).getVert t ∈ (B₃ : Set G)
            rw [mem_coe, Set.Finite.mem_toFinset, show 3 * R = R + 2 * R by omega,
              Group.cayleyBall_add]
            exact ⟨x, (Set.Finite.mem_toFinset _).mp hxB₁, _, hu_B₂, rfl⟩
          have hw_notW : ∀ z ∈ w_tr.support, z ∉ W := fun z hz ↦ by
            rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
            obtain ⟨_, hu_supp, rfl⟩ := hz
            obtain ⟨t, ht_le, rfl⟩ := mem_support_exists_getVert (γ (x⁻¹ * y) hg) hu_supp
            have ht_lt : t < 2 * R + 1 := Nat.lt_succ_of_le (ht_le.trans (hγ_len _ hg))
            have hvt : vPath (x⁻¹ * y) ⟨t, ht_lt⟩ = (γ (x⁻¹ * y) hg).getVert t := by
              simp [vPath, hg]
            simpa [mulCayleyLeftIso_apply, hvt] using hno ⟨t, ht_lt⟩
          refine ⟨fun h ↦ hw_notW y w_tr.end_mem_support (mem_image.mpr ⟨_, h, rfl⟩), ?_⟩
          rw [ConnectedComponent.mem_supp_iff]
          exact ConnectedComponent.sound (reachable_induce_rem_of_walk w_tr hw_B₃ hw_notW).symm
        let g_u : unhitY → c_x.supp := fun y ↦
          ⟨⟨⟨y.1, hB₁_sub_B₃ (mem_filter.mp y.2).1⟩, (hunhit_sub y.1 y.2).choose⟩,
            (hunhit_sub y.1 y.2).choose_spec⟩
        have hunhit_le : unhitY.card ≤ Nat.card c_x.supp := by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
          exact Nat.card_le_card_of_injective g_u fun _ _ h ↦
            Subtype.ext (congrArg (fun z ↦ z.1.1.1) h)
        have hcomp_half : 2 * Nat.card c_x.supp ≤ B₁.card := hB₁_card ▸ hW_comp c_x
        have hpart : (hitY x).card + unhitY.card = B₁.card := card_filter_add_card_filter_not _
        omega
    rw [hhitPairs_eq, mul_sum]
    calc B₁.card * B₁.card = ∑ _x ∈ B₁, B₁.card := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ B₁, 2 * (hitY x).card := sum_le_sum hhitY_ge
  have hhit_le : hitPairs.card ≤ W.card * B₂.card * (2 * R + 1) := by
    let Φ : hitPairs → W × B₂ × Fin (2 * R + 1) := fun p ↦
      let hmem := (mem_filter.mp p.2).1
      let hex := (mem_filter.mp p.2).2
      (⟨p.1.1 * vPath (p.1.1⁻¹ * p.1.2) hex.choose, hex.choose_spec⟩,
        ⟨p.1.1⁻¹ * p.1.2, hinv_mul_B₂ p.1.1 (mem_product.mp hmem).1
          p.1.2 (mem_product.mp hmem).2⟩, hex.choose)
    have hΦ_inj : Function.Injective Φ := fun p₁ p₂ h ↦ by
      have h1 : p₁.1.1 * vPath (p₁.1.1⁻¹ * p₁.1.2) (mem_filter.mp p₁.2).2.choose =
          p₂.1.1 * vPath (p₂.1.1⁻¹ * p₂.1.2) (mem_filter.mp p₂.2).2.choose :=
        congrArg (fun q ↦ q.1.1) h
      have h2 : p₁.1.1⁻¹ * p₁.1.2 = p₂.1.1⁻¹ * p₂.1.2 := congrArg (fun q ↦ q.2.1.1) h
      have h3 : (mem_filter.mp p₁.2).2.choose = (mem_filter.mp p₂.2).2.choose :=
        congrArg (fun q ↦ q.2.2) h
      rw [congr (congrArg vPath h2) h3] at h1
      have hx : p₁.1.1 = p₂.1.1 := mul_right_cancel h1
      rw [hx] at h2
      exact Subtype.ext (Prod.ext hx (mul_left_cancel h2))
    simpa [Fintype.card_coe, mul_assoc] using Fintype.card_le_of_injective Φ hΦ_inj
  rw [← hB₁_card, ← hB₂_card, ← hW_card]
  exact hhit_ge.trans (Nat.mul_le_mul_left 2 hhit_le)

private lemma separationProfile_mulCayley_ge_at_ball {G : Type*} [Group G] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) {d : ℕ} (hd : 1 ≤ d) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : c₁ ≤ c₂)
    (hgrowth : ∀ r : ℕ, 1 ≤ r →
      c₁ * (r : ℝ) ^ d ≤ (Group.cayleyGrowth S r : ℝ) ∧
      (Group.cayleyGrowth S r : ℝ) ≤ c₂ * (r : ℝ) ^ d)
    {R : ℕ} (hR : 1 ≤ R) :
    (c₁ ^ 2 / (6 * ((Nat.clog 2 (2 * ⌈(c₂ / c₁) * (3 : ℝ) ^ d⌉₊) *
        (2 * ⌈(c₂ / c₁) * (3 : ℝ) ^ d⌉₊) : ℕ) : ℝ) * c₂ * (2 : ℝ) ^ d)) *
        (R : ℝ) ^ (d - 1) ≤
      separationProfile (mulCayley S) (Group.cayleyGrowth S (3 * R) : ℝ) := by
  classical
  let X := mulCayley S
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  let B₃ : Finset G := (Group.finite_cayleyBall hS.finite (3 * R)).toFinset
  have hB₃_card : B₃.card = Group.cayleyGrowth S (3 * R) := card_cayleyBall_toFinset hS.finite _
  let K : ℕ := ⌈(c₂ / c₁) * (3 : ℝ) ^ d⌉₊
  have hK_ge3 : 3 ≤ K := by
    have hratio : 1 ≤ c₂ / c₁ := (one_le_div hc₁).mpr hc₂
    have h3d : (3 : ℝ) ≤ (3 : ℝ) ^ d := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hd)
    have h3 : (3 : ℝ) ≤ (K : ℝ) :=
      (by nlinarith : (3 : ℝ) ≤ (c₂ / c₁) * (3 : ℝ) ^ d).trans (Nat.le_ceil _)
    exact_mod_cast h3
  let M_cut : ℕ := Nat.clog 2 (2 * K) * (2 * K)
  have hM_cut_pos : 0 < M_cut :=
    Nat.mul_pos (Nat.clog_pos (by norm_num) (by omega)) (by omega)
  have hB₃_fcard : Fintype.card (B₃ : Set G) = Group.cayleyGrowth S (3 * R) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hB₃_card]
  have hB₃_le : Fintype.card (B₃ : Set G) ≤ K * Group.cayleyGrowth S R := by
    rw [hB₃_fcard]
    have hreal : (Group.cayleyGrowth S (3 * R) : ℝ) ≤ (K : ℝ) * (Group.cayleyGrowth S R : ℝ) :=
      calc (Group.cayleyGrowth S (3 * R) : ℝ)
          ≤ c₂ * ((3 * R : ℕ) : ℝ) ^ d := (hgrowth (3 * R) (by omega)).2
        _ = ((c₂ / c₁) * (3 : ℝ) ^ d) * (c₁ * (R : ℝ) ^ d) := by
            push_cast; rw [mul_pow]; field_simp [hc₁.ne']
        _ ≤ (K : ℝ) * (Group.cayleyGrowth S R : ℝ) :=
            mul_le_mul (Nat.le_ceil _) (hgrowth R hR).1 (by positivity) (Nat.cast_nonneg K)
    exact_mod_cast hreal
  let embB₃ : X.induce (B₃ : Set G) →g X := (Embedding.induce (B₃ : Set G) (G := X)).toHom
  obtain ⟨W_sub, hW_sub_card, hW_sub_comp⟩ := exists_multicut_of_card_le_mul embB₃
    Subtype.val_injective (by omega : 1 ≤ K) (Group.one_le_cayleyGrowth hS.finite hS.one_mem R)
    hB₃_le
  rw [hB₃_fcard] at hW_sub_card
  have hcomb_real : (Group.cayleyGrowth S R : ℝ) ^ 2 ≤
      2 * (W_sub.card : ℝ) * (Group.cayleyGrowth S (2 * R) : ℝ) * (2 * (R : ℝ) + 1) := by
    have h1 : ((Group.cayleyGrowth S R * Group.cayleyGrowth S R : ℕ) : ℝ) ≤
        ((2 * (W_sub.card * Group.cayleyGrowth S (2 * R) * (2 * R + 1)) : ℕ) : ℝ) := by
      exact_mod_cast cayley_ball_path_double_counting hS R W_sub hW_sub_comp
    push_cast at h1
    linarith [show (Group.cayleyGrowth S R : ℝ) ^ 2 =
      (Group.cayleyGrowth S R : ℝ) * (Group.cayleyGrowth S R : ℝ) by ring]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hB₁_lo : c₁ ^ 2 * ((R : ℝ) ^ d) ^ 2 ≤ (Group.cayleyGrowth S R : ℝ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hgrowth R hR).1 2
  have hB₂_hi : (Group.cayleyGrowth S (2 * R) : ℝ) ≤ c₂ * (2 : ℝ) ^ d * (R : ℝ) ^ d :=
    (hgrowth (2 * R) (by omega)).2.trans_eq (by push_cast; rw [mul_pow]; ring)
  have h2R1_le : 2 * (R : ℝ) + 1 ≤ 3 * (R : ℝ) := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hupper : 2 * (W_sub.card : ℝ) * (Group.cayleyGrowth S (2 * R) : ℝ) * (2 * (R : ℝ) + 1) ≤
      (6 * (M_cut : ℝ) * c₂ * (2 : ℝ) ^ d) * (R : ℝ) ^ (d + 1) *
        separationProfile X (Group.cayleyGrowth S (3 * R) : ℝ) := by
    have hsep_nn := separationProfile_nonneg X (Group.cayleyGrowth S (3 * R) : ℝ)
    calc 2 * (W_sub.card : ℝ) * (Group.cayleyGrowth S (2 * R) : ℝ) * (2 * (R : ℝ) + 1)
        ≤ 2 * ((M_cut : ℝ) * separationProfile X (Group.cayleyGrowth S (3 * R) : ℝ)) *
            (c₂ * (2 : ℝ) ^ d * (R : ℝ) ^ d) * (3 * (R : ℝ)) := by gcongr
      _ = (6 * (M_cut : ℝ) * c₂ * (2 : ℝ) ^ d) * ((R : ℝ) ^ d * (R : ℝ)) *
            separationProfile X (Group.cayleyGrowth S (3 * R) : ℝ) := by ring
      _ = (6 * (M_cut : ℝ) * c₂ * (2 : ℝ) ^ d) * (R : ℝ) ^ (d + 1) *
            separationProfile X (Group.cayleyGrowth S (3 * R) : ℝ) := by rw [pow_succ]
  have hpow_split : ((R : ℝ) ^ d) ^ 2 = (R : ℝ) ^ (d - 1) * (R : ℝ) ^ (d + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hchain : c₁ ^ 2 * (R : ℝ) ^ (d - 1) * (R : ℝ) ^ (d + 1) ≤
      (6 * (M_cut : ℝ) * c₂ * (2 : ℝ) ^ d) *
        separationProfile X (Group.cayleyGrowth S (3 * R) : ℝ) * (R : ℝ) ^ (d + 1) := by
    have h1 := hB₁_lo.trans (hcomb_real.trans hupper); rw [hpow_split] at h1; linarith
  have hcancel := le_of_mul_le_mul_right hchain (pow_pos hR_pos (d + 1))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (separationProfile (mulCayley S) _)]
  exact hcancel

/-- **Lower bound for Cayley graphs of two-sided polynomial growth**: if `S` is a finite symmetric
generating set (`1 ∈ S`) of `G` with `c₁ * r ^ d ≤ cayleyGrowth S r ≤ c₂ * r ^ d` for all `r ≥ 1`
(`d ≥ 1`, `0 < c₁ ≤ c₂`), then `(1 + v) ^ (1 - 1 / d) ≲ separationProfile (mulCayley S)`. -/
theorem asympLE_rpow_separationProfile_of_cayley_polynomialGrowth {G : Type*} [Group G]
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {d : ℕ} (hd : 1 ≤ d)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hgrowth : ∀ r : ℕ, 1 ≤ r →
      c₁ * (r : ℝ) ^ d ≤ (Group.cayleyGrowth S r : ℝ) ∧
      (Group.cayleyGrowth S r : ℝ) ≤ c₂ * (r : ℝ) ^ d) :
    AsympLE (fun v ↦ (1 + v) ^ (1 - 1 / (d : ℝ))) (separationProfile (mulCayley S)) := by
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let K : ℕ := ⌈(c₂ / c₁) * (3 : ℝ) ^ d⌉₊
  have hK_ge3 : 3 ≤ K := by
    have hratio : 1 ≤ c₂ / c₁ := (one_le_div hc₁).mpr hc₂
    have h3d : (3 : ℝ) ≤ (3 : ℝ) ^ d := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hd)
    have h3 : (3 : ℝ) ≤ (K : ℝ) :=
      (by nlinarith : (3 : ℝ) ≤ (c₂ / c₁) * (3 : ℝ) ^ d).trans (Nat.le_ceil _)
    exact_mod_cast h3
  let M_cut : ℕ := Nat.clog 2 (2 * K) * (2 * K)
  have hM_cut_pos : 0 < M_cut :=
    Nat.mul_pos (Nat.clog_pos (by norm_num) (by omega)) (by omega)
  let α : ℝ := c₁ ^ 2 / (6 * (M_cut : ℝ) * c₂ * (2 : ℝ) ^ d)
  let β : ℝ := α / ((6 : ℝ) ^ (d - 1) * c₂ ^ (1 - 1 / (d : ℝ)))
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  let x₀ : ℝ := max 1 (c₂ * (6 : ℝ) ^ d)
  let C : ℝ := max ((2 : ℝ) ^ (1 - 1 / (d : ℝ)) / β) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine AsympLE.of_le_eventually (x₀ := x₀) (M := (1 + x₀) ^ (1 - 1 / (d : ℝ))) hC_pos
    (fun x _ ↦ separationProfile_nonneg _ x) (fun _ _ _ _ h ↦ separationProfile_mono _ h)
    (fun v hv hv_le ↦ monotoneOn_rpow_one_sub_inv hd (Set.mem_Ici.mpr hv)
      (Set.mem_Ici.mpr (by positivity)) hv_le) fun v hv_ge ↦ ?_
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hv_ge
  have hv_c2 : c₂ * (6 : ℝ) ^ d ≤ v := (le_max_right _ _).trans hv_ge
  have hv_pos : 0 < v := by linarith
  let t : ℝ := (v / c₂) ^ (1 / (d : ℝ)) / 3
  have ht_ge2 : 2 ≤ t := by
    have hdiv : (6 : ℝ) ^ d ≤ v / c₂ := (le_div_iff₀ hc₂_pos).mpr (by linarith)
    have hrpow : 6 ≤ (v / c₂) ^ (1 / (d : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
      rwa [← Real.rpow_natCast (6 : ℝ) d, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h1
    dsimp [t]; linarith
  let R : ℕ := Nat.floor t
  have hR2 : 2 ≤ R := Nat.le_floor ht_ge2
  have hR1 : 1 ≤ R := by omega
  have hR_le : (R : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hball_le_v : (Group.cayleyGrowth S (3 * R) : ℝ) ≤ v := by
    have h3R_le : 3 * (R : ℝ) ≤ (v / c₂) ^ (1 / (d : ℝ)) := by dsimp [t] at hR_le; linarith
    calc (Group.cayleyGrowth S (3 * R) : ℝ) ≤ c₂ * ((3 * R : ℕ) : ℝ) ^ d :=
          (hgrowth (3 * R) (by omega)).2
      _ = c₂ * (3 * (R : ℝ)) ^ d := by push_cast; rfl
      _ ≤ c₂ * ((v / c₂) ^ (1 / (d : ℝ))) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3R_le d) hc₂_pos.le
      _ = c₂ * (v / c₂) := by
          rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
            one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      _ = v := mul_div_cancel₀ v hc₂_pos.ne'
  have hR_ge : (v / c₂) ^ (1 / (d : ℝ)) / 6 ≤ (R : ℝ) := by
    have hlt : t < (R : ℝ) + 1 := Nat.lt_floor_add_one t
    have hR1' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    dsimp [t] at hlt; linarith
  have hR_pow_ge : v ^ (1 - 1 / (d : ℝ)) / ((6 : ℝ) ^ (d - 1) * c₂ ^ (1 - 1 / (d : ℝ))) ≤
      (R : ℝ) ^ (d - 1) := by
    have hpow := pow_le_pow_left₀ (by positivity) hR_ge (d - 1)
    rwa [div_pow, rpow_inv_pow_pred hd (div_pos hv_pos hc₂_pos),
      Real.div_rpow hv_pos.le hc₂_pos.le, div_div, mul_comm (c₂ ^ (1 - 1 / (d : ℝ)))] at hpow
  have hsep_ge : β * v ^ (1 - 1 / (d : ℝ)) ≤ separationProfile (mulCayley S) v := by
    calc β * v ^ (1 - 1 / (d : ℝ))
        = α * (v ^ (1 - 1 / (d : ℝ)) / ((6 : ℝ) ^ (d - 1) * c₂ ^ (1 - 1 / (d : ℝ)))) := by
          dsimp [β]; ring
      _ ≤ α * (R : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_left hR_pow_ge hα_pos.le
      _ ≤ separationProfile (mulCayley S) (Group.cayleyGrowth S (3 * R) : ℝ) := by
          dsimp only [α, M_cut, K]
          exact separationProfile_mulCayley_ge_at_ball hS hd hc₁ hc₂ hgrowth hR1
      _ ≤ separationProfile (mulCayley S) v := separationProfile_mono _ hball_le_v
  have h1v_le : (1 + v) ^ (1 - 1 / (d : ℝ)) ≤
      (2 : ℝ) ^ (1 - 1 / (d : ℝ)) * v ^ (1 - 1 / (d : ℝ)) := by
    rw [← Real.mul_rpow (by norm_num) hv_pos.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (one_sub_inv_nonneg hd)
  have hsep_mono : separationProfile (mulCayley S) v ≤ separationProfile (mulCayley S) (C * v) :=
    separationProfile_mono _ (le_mul_of_one_le_left hv_pos.le (le_max_right _ _))
  calc (1 + v) ^ (1 - 1 / (d : ℝ))
      ≤ (2 : ℝ) ^ (1 - 1 / (d : ℝ)) * v ^ (1 - 1 / (d : ℝ)) := h1v_le
    _ = ((2 : ℝ) ^ (1 - 1 / (d : ℝ)) / β) * (β * v ^ (1 - 1 / (d : ℝ))) := by
        field_simp [hβ_pos.ne']
    _ ≤ ((2 : ℝ) ^ (1 - 1 / (d : ℝ)) / β) * separationProfile (mulCayley S) v :=
        mul_le_mul_of_nonneg_left hsep_ge (by positivity)
    _ ≤ ((2 : ℝ) ^ (1 - 1 / (d : ℝ)) / β) * separationProfile (mulCayley S) (C * v) :=
        mul_le_mul_of_nonneg_left hsep_mono (by positivity)
    _ ≤ C * separationProfile (mulCayley S) (C * v) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (separationProfile_nonneg _ _)
    _ ≤ C * separationProfile (mulCayley S) (C * v) + C := le_add_of_nonneg_right hC_pos.le

end CayleyPolynomialGrowthLower

/-! ### 4. Exact Separation Profiles of Virtually Nilpotent Groups and Concrete Witnesses -/

section VirtuallyNilpotentAndWitnesses

/-- **Exact separation profile for Cayley graphs of two-sided polynomial growth**: if `S` is a
finite symmetric generating set (`1 ∈ S`) of `G` with two-sided degree-`d` Cayley ball growth
(`d ≥ 1`, `0 < c₁ ≤ c₂`), then `separationProfile (mulCayley S) ≃ (1 + v) ^ (1 - 1 / d)`. -/
theorem asympEquiv_separationProfile_of_cayley_polynomialGrowth {G : Type*} [Group G]
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {d : ℕ} (hd : 1 ≤ d)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hgrowth : ∀ r : ℕ, 1 ≤ r →
      c₁ * (r : ℝ) ^ d ≤ (Group.cayleyGrowth S r : ℝ) ∧
      (Group.cayleyGrowth S r : ℝ) ≤ c₂ * (r : ℝ) ^ d) :
    AsympEquiv (separationProfile (mulCayley S)) (fun v ↦ (1 + v) ^ (1 - 1 / (d : ℝ))) := by
  rw [asympEquiv_def]
  refine ⟨?_, asympLE_rpow_separationProfile_of_cayley_polynomialGrowth hS hd hc₁ hc₂ hgrowth⟩
  refine asympLE_separationProfile_of_polynomialBallGrowth (mulCayley S) hd hc₁ hc₂ fun x r hr ↦ ?_
  rw [setOf_edist_mulCayley_eq hS r x, Set.ncard_image_of_injective _ (mul_right_injective x),
    Group.cayleyBall_def, ← Group.cayleyGrowth_def]
  exact ⟨(Group.finite_cayleyBall hS.finite r).image (x * ·), (hgrowth r hr).1, (hgrowth r hr).2⟩

/-- **Exact separation profile of infinite finitely generated virtually nilpotent groups**: for
every infinite virtually nilpotent group `G` and finite symmetric generating set `S` (`1 ∈ S`),
there exists `d ≥ 1` equal to `Group.polynomialGrowthDegree S` such that
`separationProfile (mulCayley S) ≃ (1 + v) ^ (1 - 1 / d)`. -/
theorem asympEquiv_separationProfile_of_fg_isVirtuallyNilpotent {G : Type*} [Group G]
    [Infinite G] {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    (hVN : Group.IsVirtuallyNilpotent G) :
    ∃ d : ℕ, 1 ≤ d ∧ Group.polynomialGrowthDegree S = (d : ℝ≥0∞) ∧
      AsympEquiv (separationProfile (mulCayley S)) (fun v ↦ (1 + v) ^ (1 - 1 / (d : ℝ))) := by
  obtain ⟨Γ, s, hΓfi, hΓstep⟩ := (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mp hVN
  let d : ℕ := Group.bassGuivarchStepSum Γ s
  have hdeg : Group.polynomialGrowthDegree S = (d : ℝ≥0∞) :=
    Group.polynomialGrowthDegree_eq_bassGuivarchStepSum hS Γ hΓstep
  have hd : 1 ≤ d := by
    have h1 : (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) :=
      hdeg ▸ Group.one_le_polynomialGrowthDegree_of_infinite hS
    exact_mod_cast h1
  obtain ⟨c₁, c₂, hc₁, hc₂, hgrowth⟩ :=
    Group.exists_cayleyGrowth_bounds_bassGuivarchStepSum hS Γ hΓstep
  exact ⟨d, hd, hdeg,
    asympEquiv_separationProfile_of_cayley_polynomialGrowth hS hd hc₁ hc₂ hgrowth⟩

/-- **Explicit degree-indexed separation profile of virtually nilpotent groups**: if `G` is
virtually nilpotent, `S` is a finite symmetric generating set (`1 ∈ S`), and
`Group.polynomialGrowthDegree S = d` with `1 ≤ d`, then
`separationProfile (mulCayley S) ≃ (1 + v) ^ (1 - 1 / d)`. -/
theorem asympEquiv_separationProfile_of_isVirtuallyNilpotent_of_degree {G : Type*} [Group G]
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S) (hVN : Group.IsVirtuallyNilpotent G)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : Group.polynomialGrowthDegree S = (d : ℝ≥0∞)) :
    AsympEquiv (separationProfile (mulCayley S)) (fun v ↦ (1 + v) ^ (1 - 1 / (d : ℝ))) := by
  have : Infinite G := not_finite_iff_infinite.mp fun _ ↦ by
    have h0 : Group.polynomialGrowthDegree S = 0 := Group.polynomialGrowthDegree_eq_zero_of_finite S
    rw [h0] at hdeg
    have hd0 : d = 0 := Nat.cast_eq_zero.mp hdeg.symm
    omega
  obtain ⟨d', _, hdeg', hequiv⟩ := asympEquiv_separationProfile_of_fg_isVirtuallyNilpotent hS hVN
  have hdd' : d = d' := Nat.cast_injective (R := ℝ≥0∞) (hdeg.symm.trans hdeg')
  exact hdd' ▸ hequiv

/-- **Separation profile of finite groups**: for any finite group `G` and any subset `S ⊆ G`,
`separationProfile (mulCayley S) ≃ 1`. -/
theorem asympEquiv_separationProfile_of_finite {G : Type*} [Group G] [Finite G] (S : Set G) :
    AsympEquiv (separationProfile (mulCayley S)) (fun _ ↦ 1) := by
  rw [asympEquiv_def]
  constructor
  · have hpos : (0 : ℝ) < (Nat.card G : ℝ) := by exact_mod_cast Nat.card_pos (α := G)
    refine (asympLE_def _ _).mpr ⟨(Nat.card G : ℝ), hpos, fun r _ ↦ ?_⟩
    by_cases hr : r < 1
    · rw [separationProfile_of_lt_one _ hr]; linarith
    · obtain ⟨H, _, _, hcut⟩ :=
        exists_subgraph_cutNumber_eq_separationProfile (mulCayley S) (not_lt.mp hr)
      rw [← hcut]
      have hcard_H : cutNumber H.coe ≤ Nat.card G :=
        (cutNumber_le_card H.coe).trans
          ((Nat.card_eq_fintype_card (α := H.verts)).symm ▸
            Nat.card_le_card_of_injective (Subtype.val : H.verts → G) Subtype.val_injective)
      have hreal : (cutNumber H.coe : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hcard_H
      linarith
  · exact (asympLE_def _ _).mpr ⟨1, zero_lt_one, fun r _ ↦ by
      linarith [separationProfile_nonneg (mulCayley S) (1 * r)]⟩

/-- Concrete abelian witness (`d = 1`): every Cayley graph of `Multiplicative ℤ` with respect to a
finite symmetric generating set (`1 ∈ S`) has constant separation profile `≃ 1`. -/
theorem asympEquiv_separationProfile_mulCayley_multiplicative_int
    {S : Set (Multiplicative ℤ)} (hS : Group.IsFiniteSymmGenSet S) :
    AsympEquiv (separationProfile (mulCayley S)) (fun _ ↦ 1) := by
  have hVN : Group.IsVirtuallyNilpotent (Multiplicative ℤ) := ⟨⊤, inferInstance, inferInstance⟩
  have hdeg : Group.polynomialGrowthDegree S = ((1 : ℕ) : ℝ≥0∞) := by
    simpa using Group.polynomialGrowthDegree_multiplicative_int hS
  have heq := asympEquiv_separationProfile_of_isVirtuallyNilpotent_of_degree hS hVN le_rfl hdeg
  have hfun : (fun v : ℝ ↦ (1 + v) ^ (1 - 1 / ((1 : ℕ) : ℝ))) = (fun _ ↦ 1) := by
    funext v; norm_num
  rwa [hfun] at heq

/-- Concrete witness on `Group.intSymmGenSet` in `Multiplicative ℤ`. -/
theorem asympEquiv_separationProfile_mulCayley_intSymmGenSet :
    AsympEquiv (separationProfile (mulCayley Group.intSymmGenSet)) (fun _ ↦ 1) :=
  asympEquiv_separationProfile_mulCayley_multiplicative_int Group.isFiniteSymmGenSet_intSymmGenSet

/-- Concrete free-abelian witness (`d ≥ 1`): every Cayley graph of `Fin d → Multiplicative ℤ` with
respect to a finite symmetric generating set (`1 ∈ S`) has separation profile
`≃ (1 + v) ^ (1 - 1 / d)`. -/
theorem asympEquiv_separationProfile_mulCayley_pi_multiplicative_int {d : ℕ} (hd : 1 ≤ d)
    {S : Set (Fin d → Multiplicative ℤ)} (hS : Group.IsFiniteSymmGenSet S) :
    AsympEquiv (separationProfile (mulCayley S)) (fun v ↦ (1 + v) ^ (1 - 1 / (d : ℝ))) :=
  asympEquiv_separationProfile_of_isVirtuallyNilpotent_of_degree hS
    ⟨⊤, ((Group.isNilpotentOfStep_congr Subgroup.topEquiv).mpr
      (Group.isNilpotentOfStep_one_of_commGroup _)).isNilpotent, inferInstance⟩
    hd (Group.polynomialGrowthDegree_pi_multiplicative_int hS)

/-- Concrete non-abelian step-`2` nilpotent witness (`d = 4`): every Cayley graph of the discrete
Heisenberg group `TauCeti.HeisenbergGroup ℤ` with respect to a finite symmetric generating set
(`1 ∈ S`) has exact separation profile `≃ (1 + v) ^ (3 / 4)`. -/
theorem asympEquiv_separationProfile_mulCayley_heisenbergGroup_int
    {S : Set (TauCeti.HeisenbergGroup ℤ)} (hS : Group.IsFiniteSymmGenSet S) :
    AsympEquiv (separationProfile (mulCayley S)) (fun v ↦ (1 + v) ^ (3 / 4 : ℝ)) := by
  have hVN : Group.IsVirtuallyNilpotent (TauCeti.HeisenbergGroup ℤ) :=
    ⟨⊤, ((Group.isNilpotentOfStep_congr Subgroup.topEquiv).mpr
      (Group.isNilpotentOfStep_two_heisenbergGroup ℤ)).isNilpotent, inferInstance⟩
  have hdeg : Group.polynomialGrowthDegree S = ((4 : ℕ) : ℝ≥0∞) := by
    simpa using Group.polynomialGrowthDegree_heisenbergGroup_int hS
  have heq := asympEquiv_separationProfile_of_isVirtuallyNilpotent_of_degree hS hVN (by decide) hdeg
  have hfun : (fun v : ℝ ↦ (1 + v) ^ (1 - 1 / ((4 : ℕ) : ℝ))) =
      (fun v : ℝ ↦ (1 + v) ^ (3 / 4 : ℝ)) := by
    funext v; norm_num
  rwa [hfun] at heq

/-- Concrete witness on the symmetrized standard generating set of `TauCeti.HeisenbergGroup ℤ`
(`sep ≃ (1 + v) ^ (3 / 4)`). -/
theorem asympEquiv_separationProfile_mulCayley_heisenberg_stdGen :
    AsympEquiv
      (separationProfile (mulCayley (Group.symmUnit
        (TauCeti.HeisenbergGroup.stdGenFinset :
          Set (TauCeti.HeisenbergGroup ℤ)))))
      (fun v ↦ (1 + v) ^ (3 / 4 : ℝ)) :=
  asympEquiv_separationProfile_mulCayley_heisenbergGroup_int
    (Group.isFiniteSymmGenSet_symmUnit TauCeti.HeisenbergGroup.stdGenFinset.finite_toSet
      TauCeti.HeisenbergGroup.closure_stdGenFinset_eq_top)

end VirtuallyNilpotentAndWitnesses

end PaperLib.SimpleGraph
