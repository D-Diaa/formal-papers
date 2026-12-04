/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.WeakPPoint
public import PaperLib.Order.Filter.RapidUltrafilter

/-!
# P-Points and Selective Ultrafilters on Arbitrary Types

Under standard Lean axioms, this module defines P-point (`Ultrafilter.IsPPointOn`) and selective
(`Ultrafilter.IsSelectiveOn`) ultrafilters on arbitrary types `α : Type*`, establishes their
equivalence with `Ultrafilter.IsPPoint` and `Ultrafilter.IsSelective` on `ℕ`, proves bijection
pushforward invariance, proves that every selective ultrafilter is a P-point and every P-point is
a weak P-point (`Ultrafilter.IsWeakPPoint`), and records basic separation and Continuum Hypothesis
existence witnesses.

## Main definitions

- `Ultrafilter.IsPPointOn`: free ultrafilters with countable pseudo-intersections on `α`.
- `Ultrafilter.IsSelectiveOn`: free ultrafilters admitting a selector on every countable partition
  into sets outside the ultrafilter.

## Main results

- `Ultrafilter.IsPPointOn.isWeakPPoint`: every P-point on `α` is a weak P-point.
- `Ultrafilter.isPPointOn_nat_iff`, `Ultrafilter.isSelectiveOn_nat_iff`: equivalence with
  `Ultrafilter.IsPPoint` and `Ultrafilter.IsSelective` on `ℕ`.
- `Ultrafilter.isPPointOn_map_equiv_iff`, `Ultrafilter.isSelectiveOn_map_equiv_iff`: bijection
  pushforward invariance.
- `Ultrafilter.IsSelectiveOn.isPPointOn`: every selective ultrafilter on `α` is a P-point on `α`.
- `Ultrafilter.not_isPPointOn_pure`, `Ultrafilter.not_isSelectiveOn_pure`,
  `Ultrafilter.exists_isFree_and_not_isPPointOn`,
  `Ultrafilter.exists_isPPointOn_of_continuum_eq_aleph_one`,
  `Ultrafilter.exists_isSelectiveOn_of_continuum_eq_aleph_one`: separation and Continuum
  Hypothesis witnesses.

## References

- W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Springer (1974),
  doi:10.1007/978-3-642-65780-1, ISBN 3-540-06604-7.
- D. Booth, *Ultrafilters on a countable set*, Ann. Math. Logic 2 (1970), 1–24,
  doi:10.1016/0003-4843(70)90005-7.
- W. Rudin, *Homogeneity problems in the theory of Čech compactifications*, Duke Math. J. 23
  (1956), 409–419, doi:10.1215/s0012-7094-56-02337-7.
- J. van Mill, *An introduction to $\beta\omega$*, in *Handbook of Set-Theoretic Topology*,
  North-Holland (1984), 503–567, doi:10.1016/b978-0-444-86580-9.50014-8.
- K. Kunen, *Weak P-Points in $\mathbb{N}^*$*, in *Topology*, Birkhäuser (1993),
  doi:10.1007/978-3-0348-7524-0_10.
- T. Jech, *Set Theory*, Springer (2003), doi:10.1007/3-540-44761-x, ISBN 978-3-540-44085-7.

## Tags

ultrafilter, P-point, selective ultrafilter, weak P-point
-/

public section

open Cardinal Filter Function Set

section SelectiveUltrafilter

namespace Ultrafilter

private lemma isFree_map_equiv_iff {α β : Type*} (e : α ≃ β) (u : Ultrafilter α) :
    (u.map e).IsFree ↔ u.IsFree := by
  rw [Ultrafilter.isFree_iff, Ultrafilter.isFree_iff]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · have hfin : (e '' s)ᶜ.Finite :=
      e.image_compl s ▸ (Filter.mem_cofinite.mp hs).image e
    have hmem : e '' s ∈ u.map e := h (Filter.mem_cofinite.mpr hfin)
    rwa [Ultrafilter.mem_map, e.preimage_image] at hmem
  · rw [Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact h (Filter.mem_cofinite.mpr ((Filter.mem_cofinite.mp hs).preimage e.injective.injOn))

/-- A free ultrafilter `u` on `α` is a *P-point* (`Ultrafilter.IsPPointOn`) if `u` is free and
every countable family of members of `u` admits a pseudo-intersection in `u`. -/
def IsPPointOn {α : Type*} (u : Ultrafilter α) : Prop :=
  u.IsFree ∧ (u : Filter α).HasCountablePseudointersections

/-- Definitional unfolding of `Ultrafilter.IsPPointOn`. -/
theorem isPPointOn_def {α : Type*} (u : Ultrafilter α) :
    u.IsPPointOn = (u.IsFree ∧ (u : Filter α).HasCountablePseudointersections) := by rfl

/-- Logical equivalence unfolding `Ultrafilter.IsPPointOn`. -/
@[simp, grind =]
theorem isPPointOn_iff {α : Type*} {u : Ultrafilter α} :
    u.IsPPointOn ↔ u.IsFree ∧ (u : Filter α).HasCountablePseudointersections := by rfl

/-- Every P-point ultrafilter on `α` is free. -/
theorem IsPPointOn.isFree {α : Type*} {u : Ultrafilter α} (hu : u.IsPPointOn) : u.IsFree := hu.1

/-- Every P-point ultrafilter on `α` has countable pseudo-intersections. -/
theorem IsPPointOn.hasCountablePseudointersections {α : Type*} {u : Ultrafilter α}
    (hu : u.IsPPointOn) : (u : Filter α).HasCountablePseudointersections := hu.2

/-- Every P-point ultrafilter on `α` is a weak P-point (`Ultrafilter.IsWeakPPoint`). -/
theorem IsPPointOn.isWeakPPoint {α : Type*} {u : Ultrafilter α} (hu : u.IsPPointOn) :
    u.IsWeakPPoint :=
  hu.isFree.isWeakPPoint_of_hasCountablePseudointersections hu.hasCountablePseudointersections

/-- On `ℕ`, `Ultrafilter.IsPPointOn` coincides with `Ultrafilter.IsPPoint`. -/
theorem isPPointOn_nat_iff {u : Ultrafilter ℕ} : u.IsPPointOn ↔ u.IsPPoint :=
  isPPoint_iff_isFree_and_hasCountablePseudointersections.symm

/-- Bijection pushforward invariance of `Ultrafilter.IsPPointOn`. -/
theorem isPPointOn_map_equiv_iff {α β : Type*} (e : α ≃ β) (u : Ultrafilter α) :
    (u.map e).IsPPointOn ↔ u.IsPPointOn := by
  refine and_congr (isFree_map_equiv_iff e u) ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · obtain ⟨B, hBu, hfin⟩ := h (fun n ↦ e '' S n) fun n ↦
      Ultrafilter.mem_map.mpr (Filter.mem_of_superset (hS n) (Set.subset_preimage_image e (S n)))
    refine ⟨e ⁻¹' B, Ultrafilter.mem_map.mp hBu, fun n ↦
      ((hfin n).preimage e.injective.injOn).subset ?_⟩
    intro x ⟨hxB, hxS⟩
    exact ⟨hxB, fun ⟨y, hyS, hyx⟩ ↦ hxS (e.injective hyx ▸ hyS)⟩
  · obtain ⟨B, hBu, hfin⟩ := h (fun n ↦ e ⁻¹' S n) fun n ↦ Ultrafilter.mem_map.mp (hS n)
    refine ⟨e '' B, Ultrafilter.mem_map.mpr
      (Filter.mem_of_superset hBu (Set.subset_preimage_image e B)),
      fun n ↦ ((hfin n).image e).subset ?_⟩
    rintro y ⟨⟨x, hxB, rfl⟩, hyS⟩
    exact ⟨x, ⟨hxB, hyS⟩, rfl⟩

/-- A free ultrafilter `u` on `α` is *selective* (`Ultrafilter.IsSelectiveOn`) if for every
partition `{C n | n : ℕ}` of `α` into pairwise disjoint sets with `C n ∉ u` for all `n`, there
exists `U ∈ u` such that `U ∩ C n` has cardinality at most `1` (`Set.Subsingleton`) for all
`n`. -/
def IsSelectiveOn {α : Type*} (u : Ultrafilter α) : Prop :=
  u.IsFree ∧ ∀ C : ℕ → Set α, Pairwise (Disjoint on C) → (⋃ n : ℕ, C n) = Set.univ →
    (∀ n : ℕ, C n ∉ u) → ∃ U ∈ u, ∀ n : ℕ, (U ∩ C n).Subsingleton

/-- Definitional unfolding of `Ultrafilter.IsSelectiveOn`. -/
theorem isSelectiveOn_def {α : Type*} (u : Ultrafilter α) :
    u.IsSelectiveOn =
      (u.IsFree ∧ ∀ C : ℕ → Set α, Pairwise (Disjoint on C) → (⋃ n : ℕ, C n) = Set.univ →
        (∀ n : ℕ, C n ∉ u) → ∃ U ∈ u, ∀ n : ℕ, (U ∩ C n).Subsingleton) := by rfl

/-- Logical equivalence unfolding `Ultrafilter.IsSelectiveOn`. -/
@[simp, grind =]
theorem isSelectiveOn_iff {α : Type*} {u : Ultrafilter α} :
    u.IsSelectiveOn ↔
      u.IsFree ∧ ∀ C : ℕ → Set α, Pairwise (Disjoint on C) → (⋃ n : ℕ, C n) = Set.univ →
        (∀ n : ℕ, C n ∉ u) → ∃ U ∈ u, ∀ n : ℕ, (U ∩ C n).Subsingleton := by rfl

/-- Every selective ultrafilter on `α` is free. -/
theorem IsSelectiveOn.isFree {α : Type*} {u : Ultrafilter α} (hu : u.IsSelectiveOn) : u.IsFree :=
  hu.1

/-- On `ℕ`, `Ultrafilter.IsSelectiveOn` coincides with `Ultrafilter.IsSelective`. -/
theorem isSelectiveOn_nat_iff {u : Ultrafilter ℕ} : u.IsSelectiveOn ↔ u.IsSelective := by
  classical
  rw [isSelectiveOn_iff, isSelective_iff_isFree_and_forall]
  refine and_congr_right fun _ ↦ ⟨fun h g ↦ ?_, fun h C hdisj hcov hnot ↦ ?_⟩
  -- Forward: test the partition of `ℕ` into the fibers `g ⁻¹' {n}`.
  · by_cases hex : ∃ n : ℕ, g ⁻¹' {n} ∈ u
    · obtain ⟨n, hn⟩ := hex
      exact Or.inl (Filter.isBoundedMod_iff.mpr ⟨n, Filter.mem_of_superset hn fun x hx ↦
        le_of_eq (Set.mem_singleton_iff.mp hx)⟩)
    · push Not at hex
      have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ g ⁻¹' {n}) := fun i j hij ↦
        Set.disjoint_left.mpr fun x hxi hxj ↦ hij (hxi.symm.trans hxj)
      have hcov : (⋃ n : ℕ, g ⁻¹' {n}) = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨g x, rfl⟩
      obtain ⟨U, hUu, hsub⟩ := h (fun n ↦ g ⁻¹' {n}) hdisj hcov hex
      exact Or.inr (Filter.isInjMod_iff.mpr ⟨U, hUu, fun x hx y hy hxy ↦
        hsub (g x) ⟨hx, rfl⟩ ⟨hy, hxy.symm⟩⟩)
  -- Backward: apply selectiveness on `ℕ` to the least-index function `g x = min {n | x ∈ C n}`.
  · have hex : ∀ x : ℕ, ∃ n : ℕ, x ∈ C n := fun x ↦ Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
    let g : ℕ → ℕ := fun x ↦ Nat.find (hex x)
    have hg_mem : ∀ x : ℕ, x ∈ C (g x) := fun x ↦ Nat.find_spec (hex x)
    rcases h g with hb | hinj
    · obtain ⟨M, hMu⟩ := Filter.isBoundedMod_iff.mp hb
      have hsub : {x : ℕ | g x ≤ M} ⊆ ⋃ n ∈ Finset.range (M + 1), C n := fun x hx ↦
        Set.mem_iUnion₂.mpr ⟨g x, Finset.mem_range.mpr (Nat.lt_succ_of_le hx), hg_mem x⟩
      have hunion_mem : (⋃ n ∈ Finset.range (M + 1), C n) ∈ u :=
        Filter.mem_of_superset hMu hsub
      obtain ⟨n, _, hn⟩ :=
        (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).mp hunion_mem
      exact absurd hn (hnot n)
    · obtain ⟨U, hUu, hinjU⟩ := Filter.isInjMod_iff.mp hinj
      refine ⟨U, hUu, fun n x hx y hy ↦ hinjU hx.1 hy.1 ?_⟩
      have hgx : g x = n := Classical.byContradiction fun hne ↦
        Set.disjoint_left.mp (hdisj hne) (hg_mem x) hx.2
      have hgy : g y = n := Classical.byContradiction fun hne ↦
        Set.disjoint_left.mp (hdisj hne) (hg_mem y) hy.2
      exact hgx.trans hgy.symm

/-- Bijection pushforward invariance of `Ultrafilter.IsSelectiveOn`. -/
theorem isSelectiveOn_map_equiv_iff {α β : Type*} (e : α ≃ β) (u : Ultrafilter α) :
    (u.map e).IsSelectiveOn ↔ u.IsSelectiveOn := by
  refine and_congr (isFree_map_equiv_iff e u)
    ⟨fun h C hdisj hcov hnot ↦ ?_, fun h C hdisj hcov hnot ↦ ?_⟩
  · have hdisj' : Pairwise (Disjoint on fun n ↦ e '' C n) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact Set.disjoint_left.mp (hdisj hij) hx (e.injective hyx ▸ hy)
    have hcov' : (⋃ n : ℕ, e '' C n) = Set.univ := by
      rw [← Set.image_iUnion, hcov, Set.image_univ_of_surjective e.surjective]
    have hnot' : ∀ n, e '' C n ∉ u.map e := by
      intro n hmem
      rw [Ultrafilter.mem_map, e.preimage_image] at hmem
      exact hnot n hmem
    obtain ⟨U, hUu, hsub⟩ := h (fun n ↦ e '' C n) hdisj' hcov' hnot'
    refine ⟨e ⁻¹' U, Ultrafilter.mem_map.mp hUu, fun n x hx y hy ↦ e.injective ?_⟩
    exact hsub n ⟨hx.1, ⟨x, hx.2, rfl⟩⟩ ⟨hy.1, ⟨y, hy.2, rfl⟩⟩
  · have hdisj' : Pairwise (Disjoint on fun n ↦ e ⁻¹' C n) := fun i j hij ↦
      (hdisj hij).preimage e
    have hcov' : (⋃ n : ℕ, e ⁻¹' C n) = Set.univ := by
      rw [← Set.preimage_iUnion, hcov, Set.preimage_univ]
    have hnot' : ∀ n, e ⁻¹' C n ∉ u := fun n hmem ↦
      hnot n (Ultrafilter.mem_map.mpr hmem)
    obtain ⟨U, hUu, hsub⟩ := h (fun n ↦ e ⁻¹' C n) hdisj' hcov' hnot'
    refine ⟨e '' U, Ultrafilter.mem_map.mpr
      (Filter.mem_of_superset hUu (Set.subset_preimage_image e U)), fun n x hx y hy ↦ ?_⟩
    rcases hx with ⟨⟨x₀, hx₀, rfl⟩, hxC⟩
    rcases hy with ⟨⟨y₀, hy₀, rfl⟩, hyC⟩
    exact congrArg e (hsub n ⟨hx₀, hxC⟩ ⟨hy₀, hyC⟩)

/-- Every selective ultrafilter on `α` is a P-point on `α`. -/
theorem IsSelectiveOn.isPPointOn {α : Type*} {u : Ultrafilter α} (hu : u.IsSelectiveOn) :
    u.IsPPointOn := by
  classical
  refine ⟨hu.isFree, fun S hSu ↦ ?_⟩
  -- Step 1: form the decreasing family `A n = ⋂ k ≤ n, S k` of members of `u`.
  let A : ℕ → Set α := fun n ↦ ⋂ k ∈ Finset.range (n + 1), S k
  have hAu : ∀ n : ℕ, A n ∈ u := fun n ↦
    (Filter.biInter_mem (Finset.finite_toSet _)).mpr fun k _ ↦ hSu k
  have hmem_A : ∀ {x : α} {n k : ℕ}, x ∈ A n → k ≤ n → x ∈ S k := fun {x n k} hx hkn ↦
    Set.mem_iInter.mp (Set.mem_iInter.mp hx k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  have hsub_mono : ∀ {a b : ℕ}, a ≤ b → A b ⊆ A a := fun hab y hy ↦
    Set.mem_iInter₂.mpr fun k hk ↦
      hmem_A hy ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hab)
  by_cases hinter : (⋂ n : ℕ, A n) ∈ u
  · exact ⟨⋂ n : ℕ, A n, hinter, fun n ↦ Set.finite_empty.subset fun x ⟨hx, hnot⟩ ↦
      hnot (hmem_A (Set.mem_iInter.mp hx n) le_rfl)⟩
  -- Step 2: when `⋂ n, A n ∉ u`, partition `α` via `C 0 = (⋂ m, A m) ∪ (A 0)ᶜ` and `A (n-1) \ A n`.
  · have hcompl : (⋂ n : ℕ, A n)ᶜ ∈ u := Ultrafilter.compl_mem_iff_notMem.mpr hinter
    have hex : ∀ x : α, x ∈ (⋂ n : ℕ, A n)ᶜ → ∃ n : ℕ, x ∉ A n := fun x hx ↦ by
      simpa only [Set.mem_compl_iff, Set.mem_iInter, not_forall] using hx
    let C : ℕ → Set α := fun n ↦
      if n = 0 then (⋂ m : ℕ, A m) ∪ (Set.univ \ A 0) else A (n - 1) \ A n
    have hdisj : Pairwise (Disjoint on C) := by
      intro i j hij
      wlog hlt : i < j generalizing i j hij
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      change Disjoint (C i) (C j)
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hjpos : j ≠ 0 := by omega
      simp only [C, hjpos, ↓reduceIte, Set.mem_sdiff] at hxj
      by_cases hi0 : i = 0
      · subst hi0
        simp only [C, ↓reduceIte, Set.mem_union, Set.mem_iInter, Set.mem_sdiff,
          Set.mem_univ, true_and] at hxi
        rcases hxi with hxall | hxnot0
        · exact hxj.2 (hxall j)
        · exact hxnot0 (hsub_mono (Nat.zero_le (j - 1)) hxj.1)
      · simp only [C, hi0, ↓reduceIte, Set.mem_sdiff] at hxi
        exact hxi.2 (hsub_mono (by omega : i ≤ j - 1) hxj.1)
    have hcov : (⋃ n : ℕ, C n) = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
      by_cases hxall : x ∈ ⋂ m : ℕ, A m
      · exact ⟨0, by simp [C, hxall]⟩
      · have hex' : ∃ n : ℕ, x ∉ A n := hex x hxall
        let n₀ := Nat.find hex'
        by_cases hn0 : n₀ = 0
        · refine ⟨0, ?_⟩
          simp only [C, ↓reduceIte, Set.mem_union, Set.mem_sdiff, Set.mem_univ, true_and]
          exact Or.inr (hn0 ▸ Nat.find_spec hex')
        · refine ⟨n₀, ?_⟩
          simp only [C, hn0, ↓reduceIte, Set.mem_sdiff]
          have hprev : x ∈ A (n₀ - 1) :=
            Classical.byContradiction fun hnot ↦ Nat.find_min hex' (by omega) hnot
          exact ⟨hprev, Nat.find_spec hex'⟩
    have hnot : ∀ n : ℕ, C n ∉ u := by
      intro n hn
      by_cases hn0 : n = 0
      · subst hn0
        simp only [C, ↓reduceIte] at hn
        rcases Ultrafilter.union_mem_iff.mp hn with hall | hdiff
        · exact hinter hall
        · exact Ultrafilter.compl_notMem_iff.mpr (hAu 0)
            (Filter.mem_of_superset hdiff fun x hx ↦ hx.2)
      · simp only [C, hn0, ↓reduceIte] at hn
        exact Ultrafilter.compl_notMem_iff.mpr (hAu n)
          (Filter.mem_of_superset hn fun x hx ↦ hx.2)
    -- Step 3: apply selectiveness to `C` and restrict to `(⋂ m, A m)ᶜ` for a pseudo-intersection.
    obtain ⟨U, hUu, hsub⟩ := hu.2 C hdisj hcov hnot
    refine ⟨U ∩ (⋂ m : ℕ, A m)ᶜ, Filter.inter_mem hUu hcompl, fun n ↦ ?_⟩
    have hsub_fin : ((U ∩ (⋂ m : ℕ, A m)ᶜ) \ A n).Finite := by
      have hsub_union : (U ∩ (⋂ m : ℕ, A m)ᶜ) \ A n ⊆
          ⋃ k ∈ Finset.range (n + 1), (U ∩ C k) := by
        intro x ⟨⟨hxU, _⟩, hxnotAn⟩
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
        refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr ?_, ⟨hxU, hxk⟩⟩
        by_contra! hgt
        have hkpos : k ≠ 0 := by omega
        simp only [C, hkpos, ↓reduceIte, Set.mem_sdiff] at hxk
        exact hxnotAn (hsub_mono (by omega : n ≤ k - 1) hxk.1)
      exact ((Finset.range (n + 1)).finite_toSet.biUnion fun k _ ↦
        (hsub k).finite).subset hsub_union
    exact hsub_fin.subset fun x ⟨hx, hxnotSn⟩ ↦
      ⟨hx, fun hxAn ↦ hxnotSn (hmem_A hxAn le_rfl)⟩

/-- No principal ultrafilter on `α` is a P-point (`Ultrafilter.IsPPointOn`). -/
theorem not_isPPointOn_pure {α : Type*} (a : α) : ¬ (pure a : Ultrafilter α).IsPPointOn :=
  fun h ↦ not_isFree_pure a h.isFree

/-- No principal ultrafilter on `α` is selective (`Ultrafilter.IsSelectiveOn`). -/
theorem not_isSelectiveOn_pure {α : Type*} (a : α) : ¬ (pure a : Ultrafilter α).IsSelectiveOn :=
  fun h ↦ not_isFree_pure a h.isFree

/-- There exists a free ultrafilter on `ℕ` that is not a P-point (`Ultrafilter.IsPPointOn`). -/
theorem exists_isFree_and_not_isPPointOn : ∃ u : Ultrafilter ℕ, u.IsFree ∧ ¬ u.IsPPointOn := by
  obtain ⟨u, hfree, hnp⟩ := exists_isFree_and_not_isPPoint
  exact ⟨u, hfree, mt isPPointOn_nat_iff.mp hnp⟩

/-- Assuming the Continuum Hypothesis, there exists a P-point on `ℕ` in the sense of
`Ultrafilter.IsPPointOn`. -/
theorem exists_isPPointOn_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ u : Ultrafilter ℕ, u.IsPPointOn := by
  obtain ⟨u, hu⟩ := exists_isPPoint_of_continuum_eq_aleph_one hCH
  exact ⟨u, isPPointOn_nat_iff.mpr hu⟩

/-- Assuming the Continuum Hypothesis, there exists a selective ultrafilter on `ℕ` in the sense of
`Ultrafilter.IsSelectiveOn`. -/
theorem exists_isSelectiveOn_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ u : Ultrafilter ℕ, u.IsSelectiveOn := by
  obtain ⟨u, hu⟩ := exists_isSelective_of_continuum_eq_aleph_one hCH
  exact ⟨u, isSelectiveOn_nat_iff.mpr hu⟩

end Ultrafilter

end SelectiveUltrafilter
