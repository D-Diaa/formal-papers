module

public import PaperLib.Optimization.Combinatorial.PCenter.Basic

import Mathlib.Data.Finset.Card

/-!
# Site Domination and Non-Dominated Reduction for the p-Center Problem

Reusable site-elimination infrastructure for the discrete $p$-center problem over finite client
sets `R : Finset ι`, candidate facility sets `J : Finset κ`, site budget `p : ℕ`, and ordered
distance matrices `d : ι → κ → α`:

1. **Church's strict site-domination partial order (`PaperLib.PCenter.IsDominatedSite`)**: strict
   site-domination relation `IsDominatedSite d R j₁ j₂` requiring weak distance dominance
   `∀ i ∈ R, d i j₂ ≤ d i j₁` together with either strict improvement `∃ i ∈ R, d i j₂ < d i j₁`
   or lexicographic index tie-breaking `j₁ < j₂`, along with irreflexivity, asymmetry, and
   transitivity over any `[LinearOrder κ]` and `[Preorder α]`.
2. **Non-dominated candidate site reduction (`PaperLib.PCenter.nonDominatedSites`)**: classical
   filter of `J` retaining all `IsDominatedSite d R`-maximal candidate sites without requiring
   decidability typeclasses, proving containment `nonDominatedSites d R J ⊆ J`, pairwise
   column distinctness on `R`, the finite dominating-set property `exists_nonDominatedSite_le`,
   and nonemptiness preservation `nonDominatedSites_nonempty`.
3. **Optimality preservation under non-dominated reduction
   (`PaperLib.PCenter.exists_subset_nonDominatedSites_radius_le`,
   `PaperLib.PCenter.exists_isPCenterOptimalOn_subset_nonDominatedSites`,
   `PaperLib.PCenter.exists_isPCenterOptimal_subset_nonDominatedSites`,
   `PaperLib.PCenter.isPCenterOptimalOn_nonDominatedSites_iff`)**: compressing any nonempty subset
   `S ⊆ J` via a domination selector into `nonDominatedSites d R J` without increasing cardinality
   or `pCenterRadius`, and establishing equivalence of restricted $p$-center optimality on `J` and
   on `nonDominatedSites d R J`.

All results are proved under standard Lean axioms.

## Main definitions

- **Site-domination order**: `PaperLib.PCenter.IsDominatedSite`.
- **Non-dominated candidate sites**: `PaperLib.PCenter.nonDominatedSites`.

## Main results

- **Site-domination order**: `PaperLib.PCenter.isDominatedSite_def`,
  `PaperLib.PCenter.isDominatedSite_iff`, `PaperLib.PCenter.isDominatedSite_le`,
  `PaperLib.PCenter.isDominatedSite_irrefl`, `PaperLib.PCenter.isDominatedSite_asymm`,
  `PaperLib.PCenter.isDominatedSite_trans`.
- **Non-dominated candidate sites**: `PaperLib.PCenter.nonDominatedSites_def`,
  `PaperLib.PCenter.mem_nonDominatedSites_iff`, `PaperLib.PCenter.nonDominatedSites_subset`,
  `PaperLib.PCenter.card_nonDominatedSites_le`,
  `PaperLib.PCenter.eq_of_eq_on_mem_nonDominatedSites`,
  `PaperLib.PCenter.exists_eq_or_isDominatedSite_mem_nonDominatedSites`,
  `PaperLib.PCenter.exists_nonDominatedSite_le`, `PaperLib.PCenter.nonDominatedSites_nonempty`.
- **Optimality preservation**: `PaperLib.PCenter.exists_subset_nonDominatedSites_radius_le`,
  `PaperLib.PCenter.isPCenterOptimalOn_nonDominatedSites_iff`,
  `PaperLib.PCenter.exists_isPCenterOptimalOn_subset_nonDominatedSites`,
  `PaperLib.PCenter.exists_isPCenterOptimal_subset_nonDominatedSites`.

## References

- S. Elloumi, M. Labbé, and Y. Pochet, *A new formulation and resolution method for the
  $p$-center problem*, INFORMS J. Comput. 16 (2004), no. 1, 84–94.
  DOI `10.1287/ijoc.1030.0028`.
- D. S. Hochbaum and D. B. Shmoys, *A best possible heuristic for the $k$-center problem*,
  Math. Oper. Res. 10 (1985), no. 2, 180–184. DOI `10.1287/moor.10.2.180`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, 5th ed.,
  Algorithms and Combinatorics, Springer, 2012. DOI `10.1007/978-3-642-24488-9`.
- W. J. Cook, W. H. Cunningham, W. R. Pulleyblank, and A. Schrijver,
  *Combinatorial Optimization*, John Wiley & Sons, 1997. DOI `10.1002/9781118033142`.
-/

public section

namespace PaperLib.PCenter

/-! ### 1. Church's strict site-domination partial order -/

section ChurchDomination

variable {ι κ α : Type*}

/-- Church's strict site-domination relation on client set `R`: site `j₁` is strictly dominated
by site `j₂` if `d i j₂ ≤ d i j₁` for all `i ∈ R`, and either `d i j₂ < d i j₁` for some
`i ∈ R` or `j₁ < j₂` breaks ties lexicographically in favor of the larger site index. -/
def IsDominatedSite [LinearOrder κ] [Preorder α] (d : ι → κ → α) (R : Finset ι)
    (j₁ j₂ : κ) : Prop :=
  (∀ i ∈ R, d i j₂ ≤ d i j₁) ∧ ((∃ i ∈ R, d i j₂ < d i j₁) ∨ j₁ < j₂)

/-- Definitional expansion of `PaperLib.PCenter.IsDominatedSite`. -/
theorem isDominatedSite_def [LinearOrder κ] [Preorder α] (d : ι → κ → α) (R : Finset ι)
    (j₁ j₂ : κ) :
    IsDominatedSite d R j₁ j₂ =
      ((∀ i ∈ R, d i j₂ ≤ d i j₁) ∧ ((∃ i ∈ R, d i j₂ < d i j₁) ∨ j₁ < j₂)) := by rfl

/-- Biconditional characterization of `PaperLib.PCenter.IsDominatedSite`. -/
theorem isDominatedSite_iff [LinearOrder κ] [Preorder α] (d : ι → κ → α) (R : Finset ι)
    (j₁ j₂ : κ) :
    IsDominatedSite d R j₁ j₂ ↔
      (∀ i ∈ R, d i j₂ ≤ d i j₁) ∧ ((∃ i ∈ R, d i j₂ < d i j₁) ∨ j₁ < j₂) := Iff.rfl

/-- Weak distance dominance implied by `IsDominatedSite d R j₁ j₂`: every client `i ∈ R` is
at least as close to `j₂` as to `j₁`. -/
theorem isDominatedSite_le [LinearOrder κ] [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {j₁ j₂ : κ} (h : IsDominatedSite d R j₁ j₂) :
    ∀ i ∈ R, d i j₂ ≤ d i j₁ :=
  h.1

/-- Church's strict site-domination relation is irreflexive. -/
theorem isDominatedSite_irrefl [LinearOrder κ] [Preorder α] (d : ι → κ → α) (R : Finset ι)
    (j : κ) :
    ¬ IsDominatedSite d R j j := by
  rw [isDominatedSite_iff]
  rintro ⟨_, ⟨i, _, hlt⟩ | hlt⟩
  · exact lt_irrefl _ hlt
  · exact lt_irrefl _ hlt

/-- Church's strict site-domination relation is transitive. -/
theorem isDominatedSite_trans [LinearOrder κ] [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {j₁ j₂ j₃ : κ} (h₁₂ : IsDominatedSite d R j₁ j₂) (h₂₃ : IsDominatedSite d R j₂ j₃) :
    IsDominatedSite d R j₁ j₃ := by
  rw [isDominatedSite_iff] at h₁₂ h₂₃ ⊢
  refine ⟨fun i hi ↦ le_trans (h₂₃.1 i hi) (h₁₂.1 i hi), ?_⟩
  rcases h₁₂.2 with ⟨i, hi, hlt⟩ | hlt₁₂
  · exact Or.inl ⟨i, hi, lt_of_le_of_lt (h₂₃.1 i hi) hlt⟩
  · rcases h₂₃.2 with ⟨i, hi, hlt⟩ | hlt₂₃
    · exact Or.inl ⟨i, hi, lt_of_lt_of_le hlt (h₁₂.1 i hi)⟩
    · exact Or.inr (lt_trans hlt₁₂ hlt₂₃)

/-- Church's strict site-domination relation is asymmetric. -/
theorem isDominatedSite_asymm [LinearOrder κ] [Preorder α] {d : ι → κ → α} {R : Finset ι}
    {j₁ j₂ : κ} (h : IsDominatedSite d R j₁ j₂) :
    ¬ IsDominatedSite d R j₂ j₁ := by
  intro h'
  exact isDominatedSite_irrefl d R j₁ (isDominatedSite_trans h h')

end ChurchDomination

/-! ### 2. Non-dominated candidate site reduction -/

section NonDominated

variable {ι κ α : Type*} [LinearOrder κ] [Preorder α]

/-- Subset of candidate sites in `J` that are maximal (not strictly dominated by any site in `J`)
under Church's site-domination relation `IsDominatedSite d R`. -/
noncomputable def nonDominatedSites (d : ι → κ → α) (R : Finset ι) (J : Finset κ) : Finset κ := by
  classical
  exact J.filter (fun j ↦ ¬ ∃ j' ∈ J, IsDominatedSite d R j j')

/-- Definitional expansion of `PaperLib.PCenter.nonDominatedSites`. -/
theorem nonDominatedSites_def (d : ι → κ → α) (R : Finset ι) (J : Finset κ) :
    nonDominatedSites d R J =
      @Finset.filter _ (fun j ↦ ¬ ∃ j' ∈ J, IsDominatedSite d R j j')
        (Classical.decPred _) J := by
  ext j
  simp [nonDominatedSites]

/-- Membership in `nonDominatedSites d R J` characterizes elements of `J` that are not strictly
dominated on `R` by any site in `J`. -/
theorem mem_nonDominatedSites_iff (d : ι → κ → α) (R : Finset ι) (J : Finset κ) (j : κ) :
    j ∈ nonDominatedSites d R J ↔ j ∈ J ∧ ¬ ∃ j' ∈ J, IsDominatedSite d R j j' := by
  rw [nonDominatedSites_def]
  simp

/-- The non-dominated site set `nonDominatedSites d R J` is a subset of `J`. -/
theorem nonDominatedSites_subset (d : ι → κ → α) (R : Finset ι) (J : Finset κ) :
    nonDominatedSites d R J ⊆ J := by
  intro j hj
  exact ((mem_nonDominatedSites_iff d R J j).mp hj).1

/-- The cardinality of `nonDominatedSites d R J` is at most `J.card`. -/
theorem card_nonDominatedSites_le (d : ι → κ → α) (R : Finset ι) (J : Finset κ) :
    (nonDominatedSites d R J).card ≤ J.card :=
  Finset.card_le_card (nonDominatedSites_subset d R J)

/-- Distinct sites in `nonDominatedSites d R J` have distinct distance columns on `R`: if
`j₁, j₂ ∈ nonDominatedSites d R J` satisfy `d i j₁ = d i j₂` for all `i ∈ R`, then `j₁ = j₂`. -/
theorem eq_of_eq_on_mem_nonDominatedSites {d : ι → κ → α} {R : Finset ι} {J : Finset κ}
    {j₁ j₂ : κ} (hj₁ : j₁ ∈ nonDominatedSites d R J) (hj₂ : j₂ ∈ nonDominatedSites d R J)
    (heq : ∀ i ∈ R, d i j₁ = d i j₂) :
    j₁ = j₂ := by
  rw [mem_nonDominatedSites_iff] at hj₁ hj₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exfalso
    apply hj₁.2
    refine ⟨j₂, hj₂.1, ?_⟩
    rw [isDominatedSite_iff]
    exact ⟨fun i hi ↦ le_of_eq (heq i hi).symm, Or.inr hlt⟩
  · rfl
  · exfalso
    apply hj₂.2
    refine ⟨j₁, hj₁.1, ?_⟩
    rw [isDominatedSite_iff]
    exact ⟨fun i hi ↦ le_of_eq (heq i hi), Or.inr hgt⟩

/-- Every candidate site `j ∈ J` is either already in `nonDominatedSites d R J` or is strictly
dominated on `R` by some site `j' ∈ nonDominatedSites d R J`. -/
theorem exists_eq_or_isDominatedSite_mem_nonDominatedSites (d : ι → κ → α) (R : Finset ι)
    {J : Finset κ} {j : κ} (hj : j ∈ J) :
    ∃ j' ∈ nonDominatedSites d R J, j' = j ∨ IsDominatedSite d R j j' := by
  classical
  let upper : κ → Finset κ := fun x ↦ J.filter (fun k ↦ IsDominatedSite d R x k)
  suffices h : ∀ n : ℕ, ∀ x ∈ J, (upper x).card = n →
      ∃ j' ∈ nonDominatedSites d R J, j' = x ∨ IsDominatedSite d R x j' from
    h (upper j).card j hj rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hcard
    by_cases hdom : ∃ y ∈ J, IsDominatedSite d R x y
    · obtain ⟨y, hyJ, hxy⟩ := hdom
      have hsub : upper y ⊂ upper x := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, isDominatedSite_trans hxy hz.2⟩
        · have hy_mem : y ∈ upper x := Finset.mem_filter.mpr ⟨hyJ, hxy⟩
          rw [← heq, Finset.mem_filter] at hy_mem
          exact isDominatedSite_irrefl d R y hy_mem.2
      have hlt : (upper y).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      obtain ⟨j', hj', hrel⟩ := ih (upper y).card hlt y hyJ rfl
      refine ⟨j', hj', Or.inr ?_⟩
      rcases hrel with rfl | hyj'
      · exact hxy
      · exact isDominatedSite_trans hxy hyj'
    · refine ⟨x, ?_, Or.inl rfl⟩
      rw [mem_nonDominatedSites_iff]
      exact ⟨hx, hdom⟩

/-- Dominating-set property of `nonDominatedSites d R J`: for every `j ∈ J`, there exists
`j' ∈ nonDominatedSites d R J` whose distances to all clients in `R` are at most those of `j`. -/
theorem exists_nonDominatedSite_le (d : ι → κ → α) (R : Finset ι) {J : Finset κ} {j : κ}
    (hj : j ∈ J) :
    ∃ j' ∈ nonDominatedSites d R J, ∀ i ∈ R, d i j' ≤ d i j := by
  obtain ⟨j', hj', hrel⟩ := exists_eq_or_isDominatedSite_mem_nonDominatedSites d R hj
  refine ⟨j', hj', ?_⟩
  rcases hrel with rfl | hdom
  · intro _ _
    exact le_rfl
  · exact isDominatedSite_le hdom

/-- If `J` is nonempty, then `nonDominatedSites d R J` is nonempty. -/
theorem nonDominatedSites_nonempty (d : ι → κ → α) (R : Finset ι) {J : Finset κ}
    (hJ : J.Nonempty) :
    (nonDominatedSites d R J).Nonempty := by
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨j', hj', _⟩ := exists_nonDominatedSite_le d R hj
  exact ⟨j', hj'⟩

end NonDominated

/-! ### 3. Optimality preservation under non-dominated reduction -/

section OptimalityPreservation

variable {ι κ α : Type*} [LinearOrder κ] [LinearOrder α]

/-- Any nonempty facility subset `S ⊆ J` can be compressed into `nonDominatedSites d R J`
without increasing its cardinality or worst-case service radius `pCenterRadius d R`. -/
theorem exists_subset_nonDominatedSites_radius_le (d : ι → κ → α) (R : Finset ι)
    {J S : Finset κ} (hSJ : S ⊆ J) (hS : S.Nonempty) :
    ∃ S' ⊆ nonDominatedSites d R J,
      S'.Nonempty ∧ S'.card ≤ S.card ∧ pCenterRadius d R S' ≤ pCenterRadius d R S := by
  classical
  let φ : κ → κ := fun j ↦
    if hj : j ∈ J then (exists_nonDominatedSite_le d R hj).choose else j
  have hφ_mem : ∀ j ∈ J, φ j ∈ nonDominatedSites d R J := by
    intro j hj
    simp only [φ, dite_eq_left hj]
    exact (exists_nonDominatedSite_le d R hj).choose_spec.1
  have hφ_le : ∀ j ∈ J, ∀ i ∈ R, d i (φ j) ≤ d i j := by
    intro j hj i hi
    simp only [φ, dite_eq_left hj]
    exact (exists_nonDominatedSite_le d R hj).choose_spec.2 i hi
  refine ⟨S.image φ, ?_, hS.image φ, Finset.card_image_le, ?_⟩
  · intro j' hj'
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hj'
    exact hφ_mem j (hSJ hjS)
  · by_cases hR : R.Nonempty
    · rw [pCenterRadius_of_nonempty d hR, pCenterRadius_of_nonempty d hR]
      refine Finset.sup'_le hR _ fun i hi ↦ ?_
      have halloc : allocDist d (S.image φ) i ≤ allocDist d S i := by
        rw [allocDist_def, allocDist_def]
        refine Finset.le_inf fun j hj ↦ ?_
        exact le_trans (Finset.inf_le (Finset.mem_image_of_mem φ hj))
          (WithTop.coe_le_coe.mpr (hφ_le j (hSJ hj) i hi))
      exact le_trans halloc (Finset.le_sup' (allocDist d S) hi)
    · have hR_empty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
      rw [hR_empty, pCenterRadius_empty, pCenterRadius_empty]

/-- For a subset `S' ⊆ nonDominatedSites d R J`, `p`-center optimality on `nonDominatedSites d R J`
is equivalent to `p`-center optimality on the full candidate set `J`. -/
theorem isPCenterOptimalOn_nonDominatedSites_iff {d : ι → κ → α} {R : Finset ι}
    {J S' : Finset κ} (hS' : S' ⊆ nonDominatedSites d R J) (p : ℕ) :
    IsPCenterOptimalOn d R (nonDominatedSites d R J) p S' ↔ IsPCenterOptimalOn d R J p S' := by
  rw [isPCenterOptimalOn_iff, isPCenterOptimalOn_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(isPCenterFeasibleOn_iff J p S').mpr
      ⟨Finset.Subset.trans hS' (nonDominatedSites_subset d R J),
        hfeas.nonempty, hfeas.card_le⟩, fun T hT ↦ ?_⟩
    obtain ⟨T', hT'_sub, hT'_ne, hT'_card, hT'_rad⟩ :=
      exists_subset_nonDominatedSites_radius_le d R hT.subset hT.nonempty
    exact le_trans
      (hmin T' ((isPCenterFeasibleOn_iff (nonDominatedSites d R J) p T').mpr
        ⟨hT'_sub, hT'_ne, le_trans hT'_card hT.card_le⟩))
      hT'_rad
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(isPCenterFeasibleOn_iff (nonDominatedSites d R J) p S').mpr
      ⟨hS', hfeas.nonempty, hfeas.card_le⟩, fun T hT ↦ ?_⟩
    exact hmin T ((isPCenterFeasibleOn_iff J p T).mpr
      ⟨Finset.Subset.trans hT.subset (nonDominatedSites_subset d R J),
        hT.nonempty, hT.card_le⟩)

/-- Any optimal restricted `p`-center solution `S` on `(R, J)` can be replaced by a subset
`S' ⊆ nonDominatedSites d R J` that is optimal both on `(R, J)` and on
`(R, nonDominatedSites d R J)`. -/
theorem exists_isPCenterOptimalOn_subset_nonDominatedSites {d : ι → κ → α} {R : Finset ι}
    {J : Finset κ} {p : ℕ} {S : Finset κ} (hopt : IsPCenterOptimalOn d R J p S) :
    ∃ S' ⊆ nonDominatedSites d R J,
      IsPCenterOptimalOn d R J p S' ∧ IsPCenterOptimalOn d R (nonDominatedSites d R J) p S' := by
  obtain ⟨S', hS'_sub, hS'_ne, hS'_card, hS'_rad⟩ :=
    exists_subset_nonDominatedSites_radius_le d R hopt.subset hopt.nonempty
  have hopt_J : IsPCenterOptimalOn d R J p S' := by
    rw [isPCenterOptimalOn_iff]
    refine ⟨(isPCenterFeasibleOn_iff J p S').mpr
      ⟨Finset.Subset.trans hS'_sub (nonDominatedSites_subset d R J),
        hS'_ne, le_trans hS'_card hopt.card_le⟩, fun T hT ↦ ?_⟩
    exact le_trans hS'_rad (hopt.radius_le hT)
  exact ⟨S', hS'_sub, hopt_J, (isPCenterOptimalOn_nonDominatedSites_iff hS'_sub p).mpr hopt_J⟩

/-- Any globally optimal `p`-center solution `S` can be replaced by a subset
`S' ⊆ nonDominatedSites d R Finset.univ` that is both globally optimal and optimal on
`(R, nonDominatedSites d R Finset.univ)`. -/
theorem exists_isPCenterOptimal_subset_nonDominatedSites [Fintype κ] {d : ι → κ → α}
    {R : Finset ι} {p : ℕ} {S : Finset κ} (hopt : IsPCenterOptimal d R p S) :
    ∃ S' ⊆ nonDominatedSites d R Finset.univ,
      IsPCenterOptimal d R p S' ∧
        IsPCenterOptimalOn d R (nonDominatedSites d R Finset.univ) p S' := by
  simp only [isPCenterOptimal_def] at hopt ⊢
  exact exists_isPCenterOptimalOn_subset_nonDominatedSites hopt

end OptimalityPreservation

end PaperLib.PCenter
