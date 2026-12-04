module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

public section

namespace PaperLib.Combinatorics.SpectralGraph.AlevLauExpansion

open scoped BigOperators

/-!
# Weighted Pure Simplicial Complexes and Garland's Local-to-Global Identities

This module develops finite weighted pure `d`-dimensional simplicial complexes, their link
distributions, higher-order random walk operators (down, up, down-up, up-down, and non-lazy upper
walks), and Garland's local-to-global inner-product, Dirichlet form, and variance localization
identities over links.

Faces are indexed by cardinality `r` (`0 ≤ r ≤ d + 1`), so a `k`-dimensional face corresponds to
cardinality `r = k + 1`, the empty face `∅` has cardinality `0` (dimension `-1`), and facets have
cardinality `d + 1` (dimension `d`).

## Main definitions

* `WeightedPureComplex`: finite weighted pure `d`-dimensional simplicial complex with strictly
  positive facet weights.
* `WeightedPureComplex.faces`, `WeightedPureComplex.prob`: `r`-element faces and induced
  probability distribution `π_r`.
* `WeightedPureComplex.downOp`, `WeightedPureComplex.upOp`, `WeightedPureComplex.downUpOp`,
  `WeightedPureComplex.upDownOp`, `WeightedPureComplex.upperWalkOp`: higher-order walk operators.
* `WeightedPureComplex.link`, `WeightedPureComplex.linkWalkOp`, `localize`: links and localized
  functions.

## Main results

* `garland_dirichlet_upperWalk`: Garland's Dirichlet form localization for the non-lazy upper walk.
* `garland_dirichlet_upDown`: Garland's Dirichlet form localization for the up-down walk.
* `garland_variance_eq_dirichlet_downUp`: variance localization for the down-up walk.

## References

* H. Garland, *p-adic curvature and the cohomology of discrete subgroups of p-adic groups*,
  Ann. of Math. (2) 97 (1973), 375–423.
* I. Oppenheim, *Local spectral expansion approach to high dimensional expanders Part I: Descent
  of spectral gaps*, Discrete Comput. Geom. 59 (2018), no. 2, 293–330.
* V. L. Alev and L. C. Lau, *Improved analysis of higher order random walks and applications*,
  STOC 2020, 1198–1211.
-/

section WeightedPureComplex

/-- A finite weighted pure `d`-dimensional simplicial complex on vertex type `V`.
Facets have cardinality `d + 1` and carry strictly positive real weights. -/
@[ext]
structure WeightedPureComplex (V : Type*) [DecidableEq V] (d : ℕ) where
  /-- The nonempty finite collection of facets (top-dimensional faces of cardinality `d + 1`). -/
  facets : Finset (Finset V)
  /-- The complex contains at least one facet. -/
  facets_nonempty : facets.Nonempty
  /-- Purity: every facet has cardinality `d + 1`. -/
  card_eq : ∀ σ ∈ facets, σ.card = d + 1
  /-- Weight function on faces, supported strictly positively on facets. -/
  weight : Finset V → ℝ
  /-- Facets carry strictly positive weights. -/
  weight_pos : ∀ σ ∈ facets, 0 < weight σ
  /-- Non-facets carry zero weight. -/
  weight_eq_zero : ∀ σ, σ ∉ facets → weight σ = 0

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The finite set of faces of cardinality `r` (i.e., dimension `r - 1`). -/
def WeightedPureComplex.faces (X : WeightedPureComplex V d) (r : ℕ) : Finset (Finset V) :=
  X.facets.biUnion (fun σ => σ.powersetCard r)

lemma WeightedPureComplex.mem_faces_iff (X : WeightedPureComplex V d) {r : ℕ} {τ : Finset V} :
    τ ∈ X.faces r ↔ ∃ σ ∈ X.facets, τ ⊆ σ ∧ τ.card = r := by
  simp [WeightedPureComplex.faces, Finset.mem_biUnion, Finset.mem_powersetCard]

lemma WeightedPureComplex.card_of_mem_faces (X : WeightedPureComplex V d) {r : ℕ} {τ : Finset V}
    (hτ : τ ∈ X.faces r) : τ.card = r :=
  (X.mem_faces_iff.mp hτ).choose_spec.2.2

lemma WeightedPureComplex.filter_faces_subset_eq_powersetCard (X : WeightedPureComplex V d)
    {r s : ℕ} {η : Finset V} (hη : η ∈ X.faces r) :
    (X.faces s).filter (fun τ => τ ⊆ η) = η.powersetCard s := by
  obtain ⟨σ, hσ, hησ, _⟩ := X.mem_faces_iff.mp hη
  ext τ
  simp only [Finset.mem_filter, X.mem_faces_iff, Finset.mem_powersetCard]
  exact ⟨fun ⟨⟨_, _, _, hc⟩, hsub⟩ => ⟨hsub, hc⟩,
    fun ⟨hsub, hc⟩ => ⟨⟨σ, hσ, hsub.trans hησ, hc⟩, hsub⟩⟩

@[simp]
lemma WeightedPureComplex.faces_zero (X : WeightedPureComplex V d) :
    X.faces 0 = {∅} := by
  ext τ
  rw [X.mem_faces_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, _, hcard⟩
    exact Finset.card_eq_zero.mp hcard
  · rintro rfl
    obtain ⟨σ, hσ⟩ := X.facets_nonempty
    exact ⟨σ, hσ, Finset.empty_subset σ, Finset.card_empty⟩

@[simp]
lemma WeightedPureComplex.faces_top (X : WeightedPureComplex V d) :
    X.faces (d + 1) = X.facets := by
  ext τ
  rw [X.mem_faces_iff]
  constructor
  · rintro ⟨σ, hσ, hsub, hcard⟩
    have heq : τ = σ := Finset.eq_of_subset_of_card_le hsub (by rw [X.card_eq σ hσ, hcard])
    rwa [heq]
  · intro hτ
    exact ⟨τ, hτ, Finset.Subset.rfl, X.card_eq τ hτ⟩

lemma WeightedPureComplex.faces_nonempty (X : WeightedPureComplex V d) {r : ℕ}
    (hr : r ≤ d + 1) : (X.faces r).Nonempty := by
  obtain ⟨σ, hσ⟩ := X.facets_nonempty
  have hle : r ≤ σ.card := by rw [X.card_eq σ hσ]; exact hr
  obtain ⟨τ, hτσ, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨τ, X.mem_faces_iff.mpr ⟨σ, hσ, hτσ, hcard⟩⟩

lemma WeightedPureComplex.card_faces_ge_two (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d) : 2 ≤ (X.faces r).card := by
  obtain ⟨σ, hσ⟩ := X.facets_nonempty
  have hsub : σ.powersetCard r ⊆ X.faces r :=
    Finset.subset_biUnion_of_mem (fun τ => τ.powersetCard r) hσ
  calc
    2 ≤ r + 1 := by omega
    _ = (r + 1).choose r := (Nat.choose_succ_self_right r).symm
    _ ≤ (d + 1).choose r := Nat.choose_le_choose r (by omega)
    _ = (σ.powersetCard r).card := by rw [Finset.card_powersetCard, X.card_eq σ hσ]
    _ ≤ (X.faces r).card := Finset.card_le_card hsub

/-- Total facet weight of `X`. -/
def WeightedPureComplex.totalWeight (X : WeightedPureComplex V d) : ℝ :=
  ∑ σ ∈ X.facets, X.weight σ

lemma WeightedPureComplex.totalWeight_pos (X : WeightedPureComplex V d) :
    0 < X.totalWeight :=
  Finset.sum_pos X.weight_pos X.facets_nonempty

/-- Total weight of all facets containing `τ`. -/
def WeightedPureComplex.faceMass (X : WeightedPureComplex V d) (τ : Finset V) : ℝ :=
  ∑ σ ∈ X.facets with τ ⊆ σ, X.weight σ

lemma WeightedPureComplex.faceMass_pos (X : WeightedPureComplex V d) {r : ℕ} {τ : Finset V}
    (hτ : τ ∈ X.faces r) : 0 < X.faceMass τ := by
  obtain ⟨σ, hσ, hτσ, _⟩ := X.mem_faces_iff.mp hτ
  exact Finset.sum_pos (fun η hη => X.weight_pos η (Finset.mem_filter.mp hη).1)
    ⟨σ, Finset.mem_filter.mpr ⟨hσ, hτσ⟩⟩

@[simp]
lemma WeightedPureComplex.faceMass_empty (X : WeightedPureComplex V d) :
    X.faceMass ∅ = X.totalWeight := by
  simp [WeightedPureComplex.faceMass, WeightedPureComplex.totalWeight]

/-- Induced probability distribution `π_r` on faces of cardinality `r`, obtained by sampling a
facet proportional to `weight` and then a uniformly random `r`-element subset. -/
noncomputable def WeightedPureComplex.prob (X : WeightedPureComplex V d) (r : ℕ)
    (τ : Finset V) : ℝ :=
  if τ ∈ X.faces r then
    X.faceMass τ / (X.totalWeight * ((d + 1).choose r : ℝ))
  else 0

lemma WeightedPureComplex.prob_pos (X : WeightedPureComplex V d) {r : ℕ} {τ : Finset V}
    (hr : r ≤ d + 1) (hτ : τ ∈ X.faces r) : 0 < X.prob r τ := by
  simp only [WeightedPureComplex.prob, ite_eq_left hτ]
  exact div_pos (X.faceMass_pos hτ)
    (mul_pos X.totalWeight_pos (Nat.cast_pos.mpr (Nat.choose_pos hr)))

lemma WeightedPureComplex.prob_nonneg (X : WeightedPureComplex V d) (r : ℕ) (τ : Finset V) :
    0 ≤ X.prob r τ := by
  unfold WeightedPureComplex.prob
  split_ifs with hτ
  · have h1 := X.faceMass_pos hτ
    have h2 := X.totalWeight_pos
    positivity
  · exact le_rfl

@[simp]
lemma WeightedPureComplex.prob_zero_empty (X : WeightedPureComplex V d) :
    X.prob 0 ∅ = 1 := by
  rw [WeightedPureComplex.prob, X.faces_zero, ite_eq_left (Finset.mem_singleton_self ∅),
    X.faceMass_empty, Nat.choose_zero_right, Nat.cast_one, mul_one,
    div_self X.totalWeight_pos.ne']

lemma WeightedPureComplex.sum_prob (X : WeightedPureComplex V d) {r : ℕ} (hr : r ≤ d + 1) :
    ∑ τ ∈ X.faces r, X.prob r τ = 1 := by
  have hsum : ∑ τ ∈ X.faces r, X.faceMass τ =
      X.totalWeight * ((d + 1).choose r : ℝ) := by
    calc ∑ τ ∈ X.faces r, X.faceMass τ
        = ∑ τ ∈ X.faces r, ∑ σ ∈ X.facets, if τ ⊆ σ then X.weight σ else 0 := by
          simp only [WeightedPureComplex.faceMass, Finset.sum_filter]
      _ = ∑ σ ∈ X.facets, ∑ τ ∈ X.faces r, if τ ⊆ σ then X.weight σ else 0 :=
          Finset.sum_comm
      _ = ∑ σ ∈ X.facets, ∑ _ ∈ (X.faces r).filter (fun τ => τ ⊆ σ), X.weight σ := by
          simp only [Finset.sum_filter]
      _ = ∑ σ ∈ X.facets, ((d + 1).choose r : ℝ) * X.weight σ := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          have hσ' : σ ∈ X.faces (d + 1) := by rwa [X.faces_top]
          rw [X.filter_faces_subset_eq_powersetCard hσ', Finset.sum_const,
            Finset.card_powersetCard, X.card_eq σ hσ, nsmul_eq_mul]
      _ = ((d + 1).choose r : ℝ) * X.totalWeight := by
          rw [← Finset.mul_sum, WeightedPureComplex.totalWeight]
      _ = X.totalWeight * ((d + 1).choose r : ℝ) := mul_comm _ _
  have hden : X.totalWeight * ((d + 1).choose r : ℝ) ≠ 0 := by
    have h1 : 0 < X.totalWeight := X.totalWeight_pos
    have h2 : (0 : ℝ) < ((d + 1).choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos hr
    exact ne_of_gt (mul_pos h1 h2)
  calc ∑ τ ∈ X.faces r, X.prob r τ
      = ∑ τ ∈ X.faces r, X.faceMass τ / (X.totalWeight * ((d + 1).choose r : ℝ)) := by
        refine Finset.sum_congr rfl fun τ hτ => ?_
        simp [WeightedPureComplex.prob, hτ]
    _ = (∑ τ ∈ X.faces r, X.faceMass τ) / (X.totalWeight * ((d + 1).choose r : ℝ)) := by
        rw [Finset.sum_div]
    _ = 1 := by
        rw [hsum, div_self hden]

/-- Marginal consistency between consecutive face levels:
`∑_{η ∈ X.faces (r + 1), τ ⊆ η} π_{r + 1}(η) = (r + 1) * π_r(τ)`. -/
lemma WeightedPureComplex.sum_prob_superset (X : WeightedPureComplex V d) {r : ℕ} {τ : Finset V}
    (hr : r ≤ d) (hτ : τ ∈ X.faces r) :
    ∑ η ∈ X.faces (r + 1) with τ ⊆ η, X.prob (r + 1) η = ((r + 1 : ℕ) : ℝ) * X.prob r τ := by
  have hτ_card : τ.card = r := X.card_of_mem_faces hτ
  have hsum : ∑ η ∈ X.faces (r + 1) with τ ⊆ η, X.faceMass η =
      ((d + 1 - r : ℕ) : ℝ) * X.faceMass τ := by
    simp_rw [WeightedPureComplex.faceMass, Finset.sum_filter]
    have h_push : ∀ η : Finset V,
        (if τ ⊆ η then ∑ σ ∈ X.facets, if η ⊆ σ then X.weight σ else 0 else 0) =
        ∑ σ ∈ X.facets, if τ ⊆ η then if η ⊆ σ then X.weight σ else 0 else 0 := fun η => by
      split_ifs <;> simp
    simp_rw [h_push]
    rw [Finset.sum_comm]
    trans ∑ σ ∈ X.facets with τ ⊆ σ, ((d + 1 - r : ℕ) : ℝ) * X.weight σ
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      by_cases hτσ : τ ⊆ σ
      · simp only [hτσ, ↓reduceIte]
        have hEq : (∑ η ∈ X.faces (r + 1), if τ ⊆ η then if η ⊆ σ then X.weight σ else 0 else 0) =
            ∑ _ ∈ (X.faces (r + 1)).filter (fun η => τ ⊆ η ∧ η ⊆ σ), X.weight σ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun η _ => ?_
          split_ifs <;> simp_all
        rw [hEq, Finset.sum_const, nsmul_eq_mul]
        congr 1
        norm_cast
        have hImg : (X.faces (r + 1)).filter (fun η => τ ⊆ η ∧ η ⊆ σ) =
            (σ \ τ).image (fun v => insert v τ) := by
          ext η
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
          constructor
          · rintro ⟨hη, hτη, hησ⟩
            have hη_card : η.card = r + 1 := X.card_of_mem_faces hη
            have hsdiff_card : (η \ τ).card = 1 := by
              have h1 : (η \ τ ∪ τ).card = (η \ τ).card + τ.card :=
                Finset.card_union_of_disjoint Finset.sdiff_disjoint
              rw [Finset.sdiff_union_of_subset hτη, hη_card, hτ_card] at h1
              omega
            obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hsdiff_card
            have hv_mem : v ∈ η \ τ := by rw [hv]; exact Finset.mem_singleton_self v
            rw [Finset.mem_sdiff] at hv_mem
            refine ⟨v, ⟨hησ hv_mem.1, hv_mem.2⟩, ?_⟩
            rw [← Finset.singleton_union, ← hv, Finset.sdiff_union_of_subset hτη]
          · rintro ⟨v, ⟨hvσ, hvτ⟩, rfl⟩
            refine ⟨X.mem_faces_iff.mpr ⟨σ, hσ, Finset.insert_subset hvσ hτσ, ?_⟩,
              Finset.subset_insert v τ, Finset.insert_subset hvσ hτσ⟩
            rw [Finset.card_insert_of_notMem hvτ, hτ_card]
        rw [hImg, Finset.card_image_of_injOn]
        · have h1 : (σ \ τ ∪ τ).card = (σ \ τ).card + τ.card :=
            Finset.card_union_of_disjoint Finset.sdiff_disjoint
          rw [Finset.sdiff_union_of_subset hτσ, X.card_eq σ hσ, hτ_card] at h1
          omega
        · intro v₁ hv₁ v₂ hv₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_sdiff] at hv₁ hv₂
          have hmem : v₁ ∈ insert v₂ τ := by rw [← heq]; exact Finset.mem_insert_self v₁ τ
          rw [Finset.mem_insert] at hmem
          exact hmem.resolve_right hv₁.2
      · simp only [hτσ, ↓reduceIte]
        refine Finset.sum_eq_zero fun η _ => ?_
        split_ifs with h1 h2
        · exact absurd (h1.trans h2) hτσ
        · rfl
        · rfl
    · rw [← Finset.mul_sum, Finset.sum_filter]
  have hLHS : ∑ η ∈ X.faces (r + 1) with τ ⊆ η, X.prob (r + 1) η =
      (∑ η ∈ X.faces (r + 1) with τ ⊆ η, X.faceMass η) /
        (X.totalWeight * ((d + 1).choose (r + 1) : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun η hη => ?_
    rw [Finset.mem_filter] at hη
    simp [WeightedPureComplex.prob, hη.1]
  rw [hLHS, hsum]
  simp only [WeightedPureComplex.prob, hτ, ↓reduceIte]
  have hW : X.totalWeight ≠ 0 := X.totalWeight_pos.ne'
  have hc1 : ((d + 1).choose (r + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc0 : ((d + 1).choose r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hchoose : ((d + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      ((d + 1).choose r : ℝ) * ((d + 1 - r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (d + 1) r
  field_simp
  linear_combination -X.faceMass τ * hchoose

end WeightedPureComplex

section InnerProductAndForms

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The `π_r`-weighted inner product on real-valued functions on `r`-element faces. -/
noncomputable def WeightedPureComplex.inner (X : WeightedPureComplex V d) (r : ℕ)
    (f g : Finset V → ℝ) : ℝ :=
  ∑ τ ∈ X.faces r, X.prob r τ * f τ * g τ

/-- The `π_r`-weighted squared `L²`-norm. -/
noncomputable def WeightedPureComplex.normSq (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) : ℝ :=
  X.inner r f f

/-- The `π_r`-expectation of a function on `r`-element faces. -/
noncomputable def WeightedPureComplex.expect (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) : ℝ :=
  ∑ τ ∈ X.faces r, X.prob r τ * f τ

/-- The `π_r`-variance of a function on `r`-element faces. -/
noncomputable def WeightedPureComplex.variance (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) : ℝ :=
  X.normSq r f - (X.expect r f) ^ 2

/-- The Dirichlet form `⟨f, (I - M) f⟩_r` of an operator `M` on `r`-element faces. -/
noncomputable def WeightedPureComplex.dirichlet (X : WeightedPureComplex V d) (r : ℕ)
    (M : (Finset V → ℝ) → (Finset V → ℝ)) (f : Finset V → ℝ) : ℝ :=
  X.normSq r f - X.inner r f (M f)

lemma WeightedPureComplex.inner_eq_sum (X : WeightedPureComplex V d) (r : ℕ)
    (f g : Finset V → ℝ) :
    X.inner r f g = ∑ τ ∈ X.faces r, X.prob r τ * f τ * g τ := by rfl

lemma WeightedPureComplex.normSq_eq_inner (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) :
    X.normSq r f = X.inner r f f := by rfl

lemma WeightedPureComplex.expect_eq_sum (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) :
    X.expect r f = ∑ τ ∈ X.faces r, X.prob r τ * f τ := by rfl

lemma WeightedPureComplex.variance_eq_sub_sq (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) :
    X.variance r f = X.normSq r f - (X.expect r f) ^ 2 := by rfl

lemma WeightedPureComplex.dirichlet_eq_sub (X : WeightedPureComplex V d) (r : ℕ)
    (M : (Finset V → ℝ) → (Finset V → ℝ)) (f : Finset V → ℝ) :
    X.dirichlet r M f = X.normSq r f - X.inner r f (M f) := by rfl

lemma WeightedPureComplex.inner_symm (X : WeightedPureComplex V d) (r : ℕ)
    (f g : Finset V → ℝ) : X.inner r f g = X.inner r g f := by
  simp only [WeightedPureComplex.inner]
  refine Finset.sum_congr rfl fun τ _ => by ring

lemma WeightedPureComplex.normSq_nonneg (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) : 0 ≤ X.normSq r f := by
  refine Finset.sum_nonneg fun τ _ => ?_
  have h := X.prob_nonneg r τ
  nlinarith [sq_nonneg (f τ)]

lemma WeightedPureComplex.inner_sq_le (X : WeightedPureComplex V d) (r : ℕ)
    (f g : Finset V → ℝ) : (X.inner r f g) ^ 2 ≤ X.normSq r f * X.normSq r g := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (X.faces r)
    (fun τ => Real.sqrt (X.prob r τ) * f τ)
    (fun τ => Real.sqrt (X.prob r τ) * g τ)
  have h1 : ∑ τ ∈ X.faces r, (Real.sqrt (X.prob r τ) * f τ) * (Real.sqrt (X.prob r τ) * g τ) =
      X.inner r f g := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    calc (Real.sqrt (X.prob r τ) * f τ) * (Real.sqrt (X.prob r τ) * g τ)
        = (Real.sqrt (X.prob r τ) * Real.sqrt (X.prob r τ)) * f τ * g τ := by ring
      _ = X.prob r τ * f τ * g τ := by rw [Real.mul_self_sqrt (X.prob_nonneg r τ)]
  have h2 : ∑ τ ∈ X.faces r, (Real.sqrt (X.prob r τ) * f τ) ^ 2 = X.normSq r f := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    calc (Real.sqrt (X.prob r τ) * f τ) ^ 2
        = Real.sqrt (X.prob r τ) ^ 2 * f τ * f τ := by ring
      _ = X.prob r τ * f τ * f τ := by rw [Real.sq_sqrt (X.prob_nonneg r τ)]
  have h3 : ∑ τ ∈ X.faces r, (Real.sqrt (X.prob r τ) * g τ) ^ 2 = X.normSq r g := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    calc (Real.sqrt (X.prob r τ) * g τ) ^ 2
        = Real.sqrt (X.prob r τ) ^ 2 * g τ * g τ := by ring
      _ = X.prob r τ * g τ * g τ := by rw [Real.sq_sqrt (X.prob_nonneg r τ)]
  rwa [h1, h2, h3] at h

lemma WeightedPureComplex.expect_const (X : WeightedPureComplex V d) {r : ℕ} (hr : r ≤ d + 1)
    (c : ℝ) : X.expect r (fun _ => c) = c := by
  simp only [WeightedPureComplex.expect, ← Finset.sum_mul, X.sum_prob hr, one_mul]

lemma WeightedPureComplex.variance_eq_normSq_sub (X : WeightedPureComplex V d) {r : ℕ}
    (hr : r ≤ d + 1) (f : Finset V → ℝ) :
    X.variance r f = X.normSq r (fun τ => f τ - X.expect r f) := by
  set c := X.expect r f
  have hsum : ∑ τ ∈ X.faces r, X.prob r τ = 1 := X.sum_prob hr
  have hexp : ∑ τ ∈ X.faces r, X.prob r τ * f τ = c := rfl
  simp only [WeightedPureComplex.variance, WeightedPureComplex.normSq, WeightedPureComplex.inner]
  have h : ∑ τ ∈ X.faces r, X.prob r τ * (f τ - c) * (f τ - c) =
      (∑ τ ∈ X.faces r, X.prob r τ * f τ * f τ) -
      2 * c * (∑ τ ∈ X.faces r, X.prob r τ * f τ) +
      c ^ 2 * (∑ τ ∈ X.faces r, X.prob r τ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => by ring
  rw [h, hexp, hsum]
  ring

lemma WeightedPureComplex.variance_nonneg (X : WeightedPureComplex V d) {r : ℕ}
    (hr : r ≤ d + 1) (f : Finset V → ℝ) : 0 ≤ X.variance r f := by
  rw [X.variance_eq_normSq_sub hr]
  exact X.normSq_nonneg r _

end InnerProductAndForms

section HigherOrderOperators

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The down transition operator `D_r` from `r`-faces to `(r - 1)`-faces, acting on functions on
`(r - 1)`-faces by averaging over codimension-1 subfaces. -/
noncomputable def WeightedPureComplex.downOp (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) (η : Finset V) : ℝ :=
  (1 / (r : ℝ)) * ∑ τ ∈ X.faces (r - 1) with τ ⊆ η, f τ

/-- The up transition operator `U_r` from `r`-faces to `(r + 1)`-faces, acting on functions on
`(r + 1)`-faces by conditional expectation under `π_{r + 1}`. -/
noncomputable def WeightedPureComplex.upOp (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) (τ : Finset V) : ℝ :=
  (1 / (((r + 1 : ℕ) : ℝ) * X.prob r τ)) *
    ∑ η ∈ X.faces (r + 1) with τ ⊆ η, X.prob (r + 1) η * f η

/-- The down-up random walk operator `P_r^∨ = D_r U_{r - 1}` on `r`-faces. -/
noncomputable def WeightedPureComplex.downUpOp (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) : Finset V → ℝ :=
  X.downOp r (X.upOp (r - 1) f)

/-- The up-down random walk operator `P_r^∧ = U_r D_{r + 1}` on `r`-faces. -/
noncomputable def WeightedPureComplex.upDownOp (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) : Finset V → ℝ :=
  X.upOp r (X.downOp (r + 1) f)

/-- The non-lazy upper random walk operator `N_r` on `r`-faces (stepping up to an `(r + 1)`-face
and then down to a distinct `r`-face). For `r = 1`, this is the 1-skeleton walk on vertices. -/
noncomputable def WeightedPureComplex.upperWalkOp (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) (τ : Finset V) : ℝ :=
  (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * X.prob r τ)) *
    ∑ η ∈ X.faces (r + 1) with τ ⊆ η,
      X.prob (r + 1) η * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, f τ'

lemma WeightedPureComplex.downOp_apply (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) (η : Finset V) :
    X.downOp r f η = (1 / (r : ℝ)) * ∑ τ ∈ X.faces (r - 1) with τ ⊆ η, f τ := by rfl

lemma WeightedPureComplex.upOp_apply (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) (τ : Finset V) :
    X.upOp r f τ =
      (1 / (((r + 1 : ℕ) : ℝ) * X.prob r τ)) *
        ∑ η ∈ X.faces (r + 1) with τ ⊆ η, X.prob (r + 1) η * f η := by rfl

lemma WeightedPureComplex.downUpOp_eq (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) :
    X.downUpOp r f = X.downOp r (X.upOp (r - 1) f) := by rfl

lemma WeightedPureComplex.downUpOp_apply (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) (τ : Finset V) :
    X.downUpOp r f τ = X.downOp r (X.upOp (r - 1) f) τ := by rfl

lemma WeightedPureComplex.upDownOp_eq (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) :
    X.upDownOp r f = X.upOp r (X.downOp (r + 1) f) := by rfl

lemma WeightedPureComplex.upDownOp_apply (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) (τ : Finset V) :
    X.upDownOp r f τ = X.upOp r (X.downOp (r + 1) f) τ := by rfl

lemma WeightedPureComplex.upperWalkOp_apply (X : WeightedPureComplex V d) (r : ℕ)
    (f : Finset V → ℝ) (τ : Finset V) :
    X.upperWalkOp r f τ =
      (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * X.prob r τ)) *
        ∑ η ∈ X.faces (r + 1) with τ ⊆ η,
          X.prob (r + 1) η * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, f τ' := by rfl

lemma WeightedPureComplex.downOp_const (X : WeightedPureComplex V d) {r : ℕ} (hr1 : 1 ≤ r)
    (_hrd : r ≤ d + 1) {η : Finset V} (hη : η ∈ X.faces r) (c : ℝ) :
    X.downOp r (fun _ => c) η = c := by
  simp only [WeightedPureComplex.downOp, X.filter_faces_subset_eq_powersetCard hη,
    Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, X.card_of_mem_faces hη,
    Nat.choose_symm hr1, Nat.choose_one_right]
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hr]

lemma WeightedPureComplex.upOp_const (X : WeightedPureComplex V d) {r : ℕ} (hrd : r ≤ d)
    {τ : Finset V} (hτ : τ ∈ X.faces r) (c : ℝ) :
    X.upOp r (fun _ => c) τ = c := by
  have hpos : 0 < ((r + 1 : ℕ) : ℝ) * X.prob r τ :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos r)) (X.prob_pos (Nat.le_succ_of_le hrd) hτ)
  simp only [WeightedPureComplex.upOp, ← Finset.sum_mul, X.sum_prob_superset hrd hτ]
  rw [← mul_assoc, one_div_mul_cancel hpos.ne', one_mul]

/-- Exact adjointness between `downOp r` and `upOp (r - 1)` with respect to `π_r` and
`π_{r - 1}`. -/
lemma WeightedPureComplex.inner_downOp (X : WeightedPureComplex V d) {r : ℕ} (hr1 : 1 ≤ r)
    (hrd : r ≤ d + 1) (f g : Finset V → ℝ) :
    X.inner r (X.downOp r f) g = X.inner (r - 1) f (X.upOp (r - 1) g) := by
  have hr_eq : r - 1 + 1 = r := Nat.sub_add_cancel hr1
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [WeightedPureComplex.inner, WeightedPureComplex.downOp, WeightedPureComplex.upOp, hr_eq]
  have hLHS :
      ∑ η ∈ X.faces r, X.prob r η * ((1 / (r : ℝ)) * ∑ τ ∈ X.faces (r - 1) with τ ⊆ η, f τ) * g η =
      (1 / (r : ℝ)) * ∑ τ ∈ X.faces (r - 1),
        ∑ η ∈ X.faces r with τ ⊆ η, X.prob r η * f τ * g η := by
    calc
      ∑ η ∈ X.faces r, X.prob r η * ((1 / (r : ℝ)) * ∑ τ ∈ X.faces (r - 1) with τ ⊆ η, f τ) * g η
        = ∑ η ∈ X.faces r, (1 / (r : ℝ)) *
            ∑ τ ∈ X.faces (r - 1) with τ ⊆ η, X.prob r η * f τ * g η := by
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by ring
      _ = (1 / (r : ℝ)) * ∑ η ∈ X.faces r,
            ∑ τ ∈ X.faces (r - 1) with τ ⊆ η, X.prob r η * f τ * g η := by
          rw [← Finset.mul_sum]
      _ = (1 / (r : ℝ)) * ∑ τ ∈ X.faces (r - 1),
            ∑ η ∈ X.faces r with τ ⊆ η, X.prob r η * f τ * g η := by
          congr 1
          simp only [Finset.sum_filter]
          exact Finset.sum_comm
  rw [hLHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hprob_ne : X.prob (r - 1) τ ≠ 0 := (X.prob_pos (by omega) hτ).ne'
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  field_simp [hprob_ne, hr_ne]

lemma WeightedPureComplex.inner_downUpOp (X : WeightedPureComplex V d) {r : ℕ} (hr1 : 1 ≤ r)
    (hrd : r ≤ d + 1) (f g : Finset V → ℝ) :
    X.inner r f (X.downUpOp r g) = X.inner (r - 1) (X.upOp (r - 1) f) (X.upOp (r - 1) g) := by
  rw [WeightedPureComplex.downUpOp, X.inner_symm, X.inner_downOp hr1 hrd, X.inner_symm]

lemma WeightedPureComplex.inner_upDownOp (X : WeightedPureComplex V d) {r : ℕ} (hrd : r ≤ d)
    (f g : Finset V → ℝ) :
    X.inner r f (X.upDownOp r g) = X.inner (r + 1) (X.downOp (r + 1) f) (X.downOp (r + 1) g) := by
  have h := X.inner_downOp (r := r + 1) (by omega) (by omega) f (X.downOp (r + 1) g)
  simpa [WeightedPureComplex.upDownOp] using h.symm

lemma WeightedPureComplex.expect_upOp (X : WeightedPureComplex V d) {r : ℕ} (hrd : r ≤ d)
    (f : Finset V → ℝ) : X.expect r (X.upOp r f) = X.expect (r + 1) f := by
  have h := X.inner_downOp (r := r + 1) (by omega) (by omega) (fun _ => 1) f
  simp only [Nat.add_sub_cancel] at h
  calc
    X.expect r (X.upOp r f)
      = X.inner r (fun _ => 1) (X.upOp r f) := by
          simp [WeightedPureComplex.expect, WeightedPureComplex.inner]
    _ = X.inner (r + 1) (X.downOp (r + 1) (fun _ => 1)) f := h.symm
    _ = X.expect (r + 1) f := by
          simp only [WeightedPureComplex.inner, WeightedPureComplex.expect]
          refine Finset.sum_congr rfl fun η hη => ?_
          rw [X.downOp_const (by omega) (by omega) hη 1, mul_one]

lemma WeightedPureComplex.inner_downUpOp_one (X : WeightedPureComplex V d)
    (f g : Finset V → ℝ) :
    X.inner 1 f (X.downUpOp 1 g) = X.expect 1 f * X.expect 1 g := by
  rw [X.inner_downUpOp (by omega) (by omega)]
  have hf : X.upOp 0 f ∅ = X.expect 1 f := by
    have h := X.expect_upOp (Nat.zero_le d) f
    simpa [WeightedPureComplex.expect, X.faces_zero, X.prob_zero_empty] using h
  have hg : X.upOp 0 g ∅ = X.expect 1 g := by
    have h := X.expect_upOp (Nat.zero_le d) g
    simpa [WeightedPureComplex.expect, X.faces_zero, X.prob_zero_empty] using h
  simp [WeightedPureComplex.inner, X.faces_zero, X.prob_zero_empty, hf, hg]

/-- Decomposition of the up-down walk into lazy part and non-lazy upper walk:
`P_r^∧ = (1 / (r + 1)) I + (r / (r + 1)) N_r`. -/
lemma WeightedPureComplex.upDownOp_eq_lazy (X : WeightedPureComplex V d) {r : ℕ} (hr1 : 1 ≤ r)
    (hrd : r ≤ d) (f : Finset V → ℝ) {τ : Finset V} (hτ : τ ∈ X.faces r) :
    X.upDownOp r f τ =
      (1 / ((r + 1 : ℕ) : ℝ)) * f τ +
        ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * X.upperWalkOp r f τ := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr10 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : X.prob r τ ≠ 0 := (X.prob_pos (by omega) hτ).ne'
  simp only [WeightedPureComplex.upDownOp, WeightedPureComplex.upOp, WeightedPureComplex.downOp,
    WeightedPureComplex.upperWalkOp, Nat.add_sub_cancel]
  have hsplit : ∀ η ∈ (X.faces (r + 1)).filter (fun η => τ ⊆ η),
      X.prob (r + 1) η * ((1 / ((r + 1 : ℕ) : ℝ)) * ∑ τ' ∈ X.faces r with τ' ⊆ η, f τ') =
      (1 / ((r + 1 : ℕ) : ℝ)) * (X.prob (r + 1) η * f τ) +
      (1 / ((r + 1 : ℕ) : ℝ)) *
        (X.prob (r + 1) η * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, f τ') := by
    intro η hη
    have hτη : τ ⊆ η := (Finset.mem_filter.mp hη).2
    have hmem : τ ∈ (X.faces r).filter (fun τ' => τ' ⊆ η) := Finset.mem_filter.mpr ⟨hτ, hτη⟩
    have herase : ((X.faces r).filter (fun τ' => τ' ⊆ η)).erase τ =
        (X.faces r).filter (fun τ' => τ' ⊆ η ∧ τ' ≠ τ) := by
      ext τ'
      simp only [Finset.mem_erase, Finset.mem_filter]
      tauto
    have hsum : ∑ τ' ∈ X.faces r with τ' ⊆ η, f τ' =
        f τ + ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, f τ' := by
      rw [← herase, Finset.add_sum_erase _ _ hmem]
    rw [hsum]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, X.sum_prob_superset hrd hτ]
  field_simp

lemma WeightedPureComplex.inner_upDownOp_eq_lazy (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (f g : Finset V → ℝ) :
    X.inner r f (X.upDownOp r g) =
      (1 / ((r + 1 : ℕ) : ℝ)) * X.inner r f g +
        ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * X.inner r f (X.upperWalkOp r g) := by
  simp only [WeightedPureComplex.inner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [X.upDownOp_eq_lazy hr1 hrd g hτ]
  ring

lemma WeightedPureComplex.upperWalkOp_const (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d) {τ : Finset V} (hτ : τ ∈ X.faces r) (c : ℝ) :
    X.upperWalkOp r (fun _ => c) τ = c := by
  have h1 : X.upDownOp r (fun _ => c) τ = c := by
    rw [WeightedPureComplex.upDownOp, WeightedPureComplex.upOp]
    have hsum : ∑ η ∈ X.faces (r + 1) with τ ⊆ η,
        X.prob (r + 1) η * X.downOp (r + 1) (fun _ => c) η =
        ∑ η ∈ X.faces (r + 1) with τ ⊆ η, X.prob (r + 1) η * c := by
      refine Finset.sum_congr rfl fun η hη => ?_
      rw [X.downOp_const (by omega) (by omega) (Finset.mem_filter.mp hη).1 c]
    rw [hsum]
    exact X.upOp_const hrd hτ c
  have h2 := X.upDownOp_eq_lazy hr1 hrd (fun _ => c) hτ
  have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
  rw [h1, hcast] at h2
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hr1_ne] at h2
  have h3 : (r : ℝ) * X.upperWalkOp r (fun _ => c) τ = (r : ℝ) * c := by linarith
  exact mul_left_cancel₀ hr_pos.ne' h3

/-- Expanded bilinear form of the non-lazy upper walk `N_r` over `(r + 1)`-faces and ordered
distinct pairs of `r`-subfaces. -/
lemma WeightedPureComplex.inner_upperWalkOp_eq (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (f g : Finset V → ℝ) :
    X.inner r f (X.upperWalkOp r g) =
      (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) *
        ∑ η ∈ X.faces (r + 1), X.prob (r + 1) η *
          ∑ τ ∈ η.powersetCard r, ∑ τ' ∈ η.powersetCard r with τ' ≠ τ, f τ * g τ' := by
  simp only [WeightedPureComplex.inner, WeightedPureComplex.upperWalkOp]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1' : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 :
      ∑ τ ∈ X.faces r,
        X.prob r τ * f τ *
          (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * X.prob r τ) *
            ∑ η ∈ X.faces (r + 1) with τ ⊆ η,
              X.prob (r + 1) η * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, g τ') =
      (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) *
        ∑ τ ∈ X.faces r, ∑ η ∈ X.faces (r + 1) with τ ⊆ η,
          X.prob (r + 1) η * (f τ * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, g τ') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hprob : X.prob r τ ≠ 0 := (X.prob_pos (by omega) hτ).ne'
    calc
      X.prob r τ * f τ *
          (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * X.prob r τ) *
            ∑ η ∈ X.faces (r + 1) with τ ⊆ η,
              X.prob (r + 1) η * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, g τ')
        = (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) *
            (f τ * ∑ η ∈ X.faces (r + 1) with τ ⊆ η,
              X.prob (r + 1) η * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, g τ') := by
          field_simp [hprob, hr0, hr1']
      _ = (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) *
            ∑ η ∈ X.faces (r + 1) with τ ⊆ η,
              X.prob (r + 1) η * (f τ * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, g τ') := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ => by ring
  rw [h1]
  congr 1
  calc
    ∑ τ ∈ X.faces r, ∑ η ∈ X.faces (r + 1) with τ ⊆ η,
        X.prob (r + 1) η * (f τ * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, g τ')
      = ∑ τ ∈ X.faces r, ∑ η ∈ X.faces (r + 1),
          if τ ⊆ η then
            X.prob (r + 1) η * (f τ * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, g τ')
          else 0 := by
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_filter _ _
    _ = ∑ η ∈ X.faces (r + 1), ∑ τ ∈ X.faces r,
          if τ ⊆ η then
            X.prob (r + 1) η * (f τ * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, g τ')
          else 0 := Finset.sum_comm
    _ = ∑ η ∈ X.faces (r + 1), ∑ τ ∈ X.faces r with τ ⊆ η,
          X.prob (r + 1) η * (f τ * ∑ τ' ∈ X.faces r with τ' ⊆ η ∧ τ' ≠ τ, g τ') := by
        refine Finset.sum_congr rfl fun η _ => (Finset.sum_filter _ _).symm
    _ = ∑ η ∈ X.faces (r + 1), X.prob (r + 1) η *
          ∑ τ ∈ η.powersetCard r, ∑ τ' ∈ η.powersetCard r with τ' ≠ τ, f τ * g τ' := by
        refine Finset.sum_congr rfl fun η hη => ?_
        rw [← Finset.mul_sum, X.filter_faces_subset_eq_powersetCard hη]
        congr 1
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hfilt : (X.faces r).filter (fun τ' => τ' ⊆ η ∧ τ' ≠ τ) =
            (η.powersetCard r).filter (fun τ' => τ' ≠ τ) := by
          rw [← X.filter_faces_subset_eq_powersetCard hη, Finset.filter_filter]
        rw [hfilt, Finset.mul_sum]

lemma WeightedPureComplex.inner_upperWalkOp_symm (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (f g : Finset V → ℝ) :
    X.inner r f (X.upperWalkOp r g) = X.inner r (X.upperWalkOp r f) g := by
  rw [X.inner_symm r (X.upperWalkOp r f) g, X.inner_upperWalkOp_eq hr1 hrd f g,
    X.inner_upperWalkOp_eq hr1 hrd g f]
  congr 1
  refine Finset.sum_congr rfl fun η _ => ?_
  congr 1
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun τ' _ => ?_
  by_cases h : τ' = τ
  · simp [h]
  · simp [h, Ne.symm h, mul_comm]

lemma WeightedPureComplex.abs_inner_upperWalkOp_le (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (f : Finset V → ℝ) :
    |X.inner r f (X.upperWalkOp r f)| ≤ X.normSq r f := by
  have hS : ∀ S : Finset (Finset V),
      |∑ τ ∈ S, ∑ τ' ∈ S with τ' ≠ τ, f τ * f τ'| ≤
        ∑ τ ∈ S, ∑ τ' ∈ S with τ' ≠ τ, (f τ) ^ 2 := by
    intro S
    calc |∑ τ ∈ S, ∑ τ' ∈ S with τ' ≠ τ, f τ * f τ'|
        ≤ ∑ τ ∈ S, |∑ τ' ∈ S with τ' ≠ τ, f τ * f τ'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ τ ∈ S, ∑ τ' ∈ S with τ' ≠ τ, |f τ * f τ'| :=
          Finset.sum_le_sum fun τ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ τ ∈ S, ∑ τ' ∈ S with τ' ≠ τ, ((f τ) ^ 2 + (f τ') ^ 2) / 2 := by
          refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun τ' _ => ?_
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (f τ - f τ'), sq_nonneg (f τ + f τ')]
      _ = ∑ τ ∈ S, ∑ τ' ∈ S with τ' ≠ τ, (f τ) ^ 2 := by
          have hswap : ∑ τ ∈ S, ∑ τ' ∈ S with τ' ≠ τ, (f τ') ^ 2 =
              ∑ τ ∈ S, ∑ τ' ∈ S with τ' ≠ τ, (f τ) ^ 2 := by
            simp only [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun τ' _ => ?_
            by_cases h : τ = τ'
            · subst h; simp
            · simp [h, Ne.symm h]
          have hsplit : ∑ τ ∈ S, ∑ τ' ∈ S with τ' ≠ τ, ((f τ) ^ 2 + (f τ') ^ 2) / 2 =
              (∑ τ ∈ S, ∑ τ' ∈ S with τ' ≠ τ, (f τ) ^ 2) / 2 +
              (∑ τ ∈ S, ∑ τ' ∈ S with τ' ≠ τ, (f τ') ^ 2) / 2 := by
            simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
          linarith
  have hnorm : X.normSq r f =
      (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) *
        ∑ η ∈ X.faces (r + 1), X.prob (r + 1) η *
          ∑ τ ∈ η.powersetCard r, ∑ τ' ∈ η.powersetCard r with τ' ≠ τ, (f τ) ^ 2 := by
    have h1 : X.normSq r f = X.inner r (fun τ => (f τ) ^ 2) (X.upperWalkOp r (fun _ => 1)) := by
      simp only [WeightedPureComplex.normSq, WeightedPureComplex.inner]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [X.upperWalkOp_const hr1 hrd hτ 1]
      ring
    rw [h1, X.inner_upperWalkOp_eq hr1 hrd (fun τ => (f τ) ^ 2) (fun _ => 1)]
    simp only [mul_one]
  rw [X.inner_upperWalkOp_eq hr1 hrd f f, hnorm]
  have hc : 0 ≤ 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by positivity
  rw [abs_mul, abs_of_nonneg hc]
  gcongr
  calc |∑ η ∈ X.faces (r + 1), X.prob (r + 1) η *
          ∑ τ ∈ η.powersetCard r, ∑ τ' ∈ η.powersetCard r with τ' ≠ τ, f τ * f τ'|
      ≤ ∑ η ∈ X.faces (r + 1), |X.prob (r + 1) η *
          ∑ τ ∈ η.powersetCard r, ∑ τ' ∈ η.powersetCard r with τ' ≠ τ, f τ * f τ'| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ η ∈ X.faces (r + 1), X.prob (r + 1) η *
          ∑ τ ∈ η.powersetCard r, ∑ τ' ∈ η.powersetCard r with τ' ≠ τ, (f τ) ^ 2 := by
        refine Finset.sum_le_sum fun η _ => ?_
        rw [abs_mul, abs_of_nonneg (X.prob_nonneg (r + 1) η)]
        exact mul_le_mul_of_nonneg_left (hS (η.powersetCard r)) (X.prob_nonneg (r + 1) η)

end HigherOrderOperators

section Links

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The link `X_α` of an `s`-element face `α ∈ X.faces s` (`s ≤ d`), which is a weighted pure
`(d - s)`-dimensional simplicial complex whose facets are `σ \ α` for facets `σ ⊇ α`. -/
def WeightedPureComplex.link (X : WeightedPureComplex V d) (s : ℕ) (hs : s ≤ d)
    (α : Finset V) (hα : α ∈ X.faces s) : WeightedPureComplex V (d - s) where
  facets := (X.facets.filter (fun σ => α ⊆ σ)).image (fun σ => σ \ α)
  facets_nonempty := by
    obtain ⟨σ, hσ, hsub, _⟩ := X.mem_faces_iff.mp hα
    exact ⟨σ \ α, Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ, hsub⟩, rfl⟩⟩
  card_eq := by
    intro β hβ
    rcases Finset.mem_image.mp hβ with ⟨σ, hσ, rfl⟩
    rcases Finset.mem_filter.mp hσ with ⟨hσf, hsub⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      X.card_eq σ hσf, X.card_of_mem_faces hα]
    omega
  weight := fun β => if Disjoint α β then X.weight (α ∪ β) else 0
  weight_pos := by
    intro β hβ
    rcases Finset.mem_image.mp hβ with ⟨σ, hσ, rfl⟩
    rcases Finset.mem_filter.mp hσ with ⟨hσf, hsub⟩
    have hdisj : Disjoint α (σ \ α) := Finset.disjoint_sdiff
    rw [ite_eq_left hdisj, Finset.union_sdiff_of_subset hsub]
    exact X.weight_pos σ hσf
  weight_eq_zero := by
    intro β hβ
    by_cases hdisj : Disjoint α β
    · rw [ite_eq_left hdisj]
      apply X.weight_eq_zero
      intro hmem
      apply hβ
      refine Finset.mem_image.mpr
        ⟨α ∪ β, Finset.mem_filter.mpr ⟨hmem, Finset.subset_union_left⟩, ?_⟩
      exact Finset.union_sdiff_cancel_left hdisj
    · rw [ite_eq_right hdisj]

@[simp]
lemma WeightedPureComplex.link_facets (X : WeightedPureComplex V d) (s : ℕ) (hs : s ≤ d)
    (α : Finset V) (hα : α ∈ X.faces s) :
    (X.link s hs α hα).facets =
      (X.facets.filter (fun σ => α ⊆ σ)).image (fun σ => σ \ α) := by rfl

@[simp]
lemma WeightedPureComplex.link_weight (X : WeightedPureComplex V d) (s : ℕ) (hs : s ≤ d)
    (α : Finset V) (hα : α ∈ X.faces s) (β : Finset V) :
    (X.link s hs α hα).weight β = if Disjoint α β then X.weight (α ∪ β) else 0 := by rfl

lemma WeightedPureComplex.mem_link_faces_iff (X : WeightedPureComplex V d) {s : ℕ}
    (hs : s ≤ d) {α : Finset V} (hα : α ∈ X.faces s) {t : ℕ} {β : Finset V} :
    β ∈ (X.link s hs α hα).faces t ↔
      Disjoint α β ∧ α ∪ β ∈ X.faces (s + t) ∧ β.card = t := by
  rw [WeightedPureComplex.mem_faces_iff, X.mem_faces_iff]
  constructor
  · rintro ⟨γ, hγ, hβγ, hβcard⟩
    rcases Finset.mem_image.mp hγ with ⟨σ, hσ, rfl⟩
    rcases Finset.mem_filter.mp hσ with ⟨hσf, hασ⟩
    have hdisj : Disjoint α β := Disjoint.mono_right hβγ Finset.disjoint_sdiff
    refine ⟨hdisj, ⟨σ, hσf, Finset.union_subset hασ (hβγ.trans Finset.sdiff_subset), ?_⟩, hβcard⟩
    rw [Finset.card_union_of_disjoint hdisj, X.card_of_mem_faces hα, hβcard]
  · rintro ⟨hdisj, ⟨σ, hσf, hsub, _⟩, hβcard⟩
    rcases Finset.union_subset_iff.mp hsub with ⟨hασ, hβσ⟩
    refine ⟨σ \ α, Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσf, hασ⟩, rfl⟩, ?_, hβcard⟩
    exact Finset.subset_sdiff.mpr ⟨hβσ, hdisj.symm⟩

lemma WeightedPureComplex.link_totalWeight (X : WeightedPureComplex V d) {s : ℕ}
    (hs : s ≤ d) {α : Finset V} (hα : α ∈ X.faces s) :
    (X.link s hs α hα).totalWeight = X.faceMass α := by
  simp only [WeightedPureComplex.totalWeight, WeightedPureComplex.faceMass,
    WeightedPureComplex.link]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    have hsub : α ⊆ σ := (Finset.mem_filter.mp hσ).2
    rw [ite_eq_left Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hσ₁ hσ₂
    dsimp only at heq
    rw [← Finset.union_sdiff_of_subset hσ₁.2, ← Finset.union_sdiff_of_subset hσ₂.2, heq]

lemma WeightedPureComplex.link_faceMass (X : WeightedPureComplex V d) {s : ℕ}
    (hs : s ≤ d) {α : Finset V} (hα : α ∈ X.faces s) {β : Finset V} (hdisj : Disjoint α β) :
    (X.link s hs α hα).faceMass β = X.faceMass (α ∪ β) := by
  symm
  simp only [WeightedPureComplex.faceMass, WeightedPureComplex.link]
  refine Finset.sum_bij (fun σ _ => σ \ α) ?_ ?_ ?_ ?_
  · intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hσf, hsub⟩
    rcases Finset.union_subset_iff.mp hsub with ⟨hαs, hβs⟩
    refine Finset.mem_filter.mpr ⟨?_, Finset.subset_sdiff.mpr ⟨hβs, hdisj.symm⟩⟩
    exact Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσf, hαs⟩, rfl⟩
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hα₁ : α ⊆ σ₁ := (Finset.union_subset_iff.mp (Finset.mem_filter.mp hσ₁).2).1
    have hα₂ : α ⊆ σ₂ := (Finset.union_subset_iff.mp (Finset.mem_filter.mp hσ₂).2).1
    calc
      σ₁ = α ∪ (σ₁ \ α) := (Finset.union_sdiff_of_subset hα₁).symm
      _ = α ∪ (σ₂ \ α) := by rw [heq]
      _ = σ₂ := Finset.union_sdiff_of_subset hα₂
  · intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hγim, hβγ⟩
    rcases Finset.mem_image.mp hγim with ⟨σ, hσ, rfl⟩
    rcases Finset.mem_filter.mp hσ with ⟨hσf, hαs⟩
    refine ⟨σ, Finset.mem_filter.mpr ⟨hσf,
        Finset.union_subset hαs (hβγ.trans Finset.sdiff_subset)⟩, rfl⟩
  · intro σ hσ
    have hαs : α ⊆ σ := (Finset.union_subset_iff.mp (Finset.mem_filter.mp hσ).2).1
    rw [ite_eq_left Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hαs]

/-- Induced probability distribution on `t`-element faces of the link `X_α`:
`π_t^{X_α}(β) = π_{s + t}(α ∪ β) / (C(s + t, t) * π_s(α))`. -/
lemma WeightedPureComplex.link_prob (X : WeightedPureComplex V d) {s t : ℕ}
    (hs : s ≤ d) (hst : s + t ≤ d + 1) {α : Finset V} (hα : α ∈ X.faces s)
    {β : Finset V} (hβ : β ∈ (X.link s hs α hα).faces t) :
    (X.link s hs α hα).prob t β =
      X.prob (s + t) (α ∪ β) / (((s + t).choose t : ℝ) * X.prob s α) := by
  obtain ⟨hdisj, hαβ, _⟩ := (X.mem_link_faces_iff hs hα).mp hβ
  rw [WeightedPureComplex.prob, ite_eq_left hβ, WeightedPureComplex.prob, ite_eq_left hαβ,
    WeightedPureComplex.prob, ite_eq_left hα, X.link_totalWeight hs hα, X.link_faceMass hs hα hdisj]
  have hbinom_nat :
      (d + 1).choose (s + t) * (s + t).choose t =
        (d + 1).choose s * (d - s + 1).choose t := by
    have h1 : (d + 1).choose (s + t) * (s + t).choose s =
        (d + 1).choose s * (d + 1 - s).choose (s + t - s) :=
      Nat.choose_mul (Nat.le_add_right s t)
    have h2 : (s + t).choose s = (s + t).choose t := by
      simpa [Nat.add_sub_cancel] using Nat.choose_symm (Nat.le_add_left t s)
    have h3 : d + 1 - s = d - s + 1 := by omega
    rw [h2, Nat.add_sub_cancel_left, h3] at h1
    exact h1
  have hbinom :
      ((d + 1).choose (s + t) : ℝ) * ((s + t).choose t : ℝ) =
        ((d + 1).choose s : ℝ) * ((d - s + 1).choose t : ℝ) := by
    exact_mod_cast hbinom_nat
  have hW : X.totalWeight ≠ 0 := ne_of_gt X.totalWeight_pos
  have hM : X.faceMass α ≠ 0 := ne_of_gt (X.faceMass_pos hα)
  have hc2 : ((d + 1).choose s : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hc3 : ((d - s + 1).choose t : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hc4 : ((s + t).choose t : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hc1_eq : ((d + 1).choose (s + t) : ℝ) =
      ((d + 1).choose s : ℝ) * ((d - s + 1).choose t : ℝ) / ((s + t).choose t : ℝ) := by
    rw [eq_div_iff hc4]
    exact hbinom
  rw [hc1_eq]
  field_simp [hW, hM, hc2, hc3, hc4]

/-- The local 1-skeleton random walk operator `P_α` on the vertices of the link `X_α`
(for `α ∈ X.faces s` with `s + 1 ≤ d`). -/
@[expose]
noncomputable def WeightedPureComplex.linkWalkOp (X : WeightedPureComplex V d) (s : ℕ)
    (hs : s + 1 ≤ d) (α : Finset V) (hα : α ∈ X.faces s) :
    (Finset V → ℝ) → (Finset V → ℝ) :=
  (X.link s (by omega) α hα).upperWalkOp 1

/-- Localization of a function `f` on `X` to the link `X_α`, sending `β` to `f (α ∪ β)`. -/
def localize (α : Finset V) (f : Finset V → ℝ) : Finset V → ℝ :=
  fun β => f (α ∪ β)

lemma WeightedPureComplex.link_expect_localize_eq_upOp (X : WeightedPureComplex V d)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) {α : Finset V} (hα : α ∈ X.faces (r - 1))
    (f : Finset V → ℝ) :
    (X.link (r - 1) (by omega) α hα).expect 1 (localize α f) = X.upOp (r - 1) f α := by
  simp only [WeightedPureComplex.expect, WeightedPureComplex.upOp, localize, Finset.mul_sum]
  refine Finset.sum_bij (fun β _ => α ∪ β) ?_ ?_ ?_ ?_
  · intro β hβ
    rcases (X.mem_link_faces_iff (by omega) hα).mp hβ with ⟨_, hmem, _⟩
    exact Finset.mem_filter.mpr ⟨hmem, Finset.subset_union_left⟩
  · intro β₁ hβ₁ β₂ hβ₂ heq
    rcases (X.mem_link_faces_iff (by omega) hα).mp hβ₁ with ⟨hdisj₁, _, _⟩
    rcases (X.mem_link_faces_iff (by omega) hα).mp hβ₂ with ⟨hdisj₂, _, _⟩
    have := congrArg (fun s => s \ α) heq
    simpa [Finset.union_sdiff_cancel_left hdisj₁, Finset.union_sdiff_cancel_left hdisj₂] using this
  · intro η hη
    rcases Finset.mem_filter.mp hη with ⟨hηf, hsub⟩
    refine ⟨η \ α, ?_, Finset.union_sdiff_of_subset hsub⟩
    rw [X.mem_link_faces_iff (by omega) hα]
    refine ⟨Finset.disjoint_sdiff, ?_, ?_⟩
    · rwa [Finset.union_sdiff_of_subset hsub]
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        X.card_of_mem_faces hηf, X.card_of_mem_faces hα]
      omega
  · intro β hβ
    rw [X.link_prob (by omega) (by omega) hα hβ, Nat.choose_one_right]
    ring

end Links

section GarlandLocalization

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Garland's inner-product localization identity: the global `π_r`-inner product equals the
`π_{r - 1}`-average of local vertex inner products on links `X_α`. -/
lemma WeightedPureComplex.garland_inner_eq (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) (f g : Finset V → ℝ) :
    ∑ α : X.faces (r - 1),
      X.prob (r - 1) α.1 *
        (X.link (r - 1) (by omega) α.1 α.2).inner 1 (localize α.1 f) (localize α.1 g) =
      X.inner r f g := by
  calc ∑ α : X.faces (r - 1),
          X.prob (r - 1) α.1 *
            (X.link (r - 1) (by omega) α.1 α.2).inner 1 (localize α.1 f) (localize α.1 g)
      = ∑ α : X.faces (r - 1),
          X.prob (r - 1) α.1 * X.upOp (r - 1) (fun η => f η * g η) α.1 := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← X.link_expect_localize_eq_upOp hr1 hrd α.2 (fun η => f η * g η)]
        simp only [WeightedPureComplex.inner, WeightedPureComplex.expect, localize, mul_assoc]
    _ = X.expect (r - 1) (X.upOp (r - 1) (fun η => f η * g η)) := by
        exact Finset.sum_coe_sort (X.faces (r - 1))
          (fun α => X.prob (r - 1) α * X.upOp (r - 1) (fun η => f η * g η) α)
    _ = X.expect (r - 1 + 1) (fun η => f η * g η) :=
        X.expect_upOp (r := r - 1) (by omega) (fun η => f η * g η)
    _ = X.inner r f g := by
        have hr : r - 1 + 1 = r := by omega
        rw [hr]
        simp only [WeightedPureComplex.expect, WeightedPureComplex.inner, mul_assoc]

/-- Garland's down-up localization identity: the quadratic form of the down-up walk `P_r^∨` equals
the `π_{r - 1}`-average of products of local expectations on links `X_α`. -/
lemma WeightedPureComplex.garland_expect_eq_downUp (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) (f g : Finset V → ℝ) :
    ∑ α : X.faces (r - 1),
      X.prob (r - 1) α.1 *
        (X.link (r - 1) (by omega) α.1 α.2).expect 1 (localize α.1 f) *
        (X.link (r - 1) (by omega) α.1 α.2).expect 1 (localize α.1 g) =
      X.inner r f (X.downUpOp r g) := by
  rw [X.inner_downUpOp hr1 hrd, WeightedPureComplex.inner]
  calc
    ∑ α : X.faces (r - 1),
        X.prob (r - 1) α.1 *
          (X.link (r - 1) (by omega) α.1 α.2).expect 1 (localize α.1 f) *
          (X.link (r - 1) (by omega) α.1 α.2).expect 1 (localize α.1 g)
      = ∑ α : X.faces (r - 1),
          X.prob (r - 1) α.1 * X.upOp (r - 1) f α.1 * X.upOp (r - 1) g α.1 := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [X.link_expect_localize_eq_upOp hr1 hrd α.2 f,
            X.link_expect_localize_eq_upOp hr1 hrd α.2 g]
    _ = ∑ α ∈ X.faces (r - 1),
          X.prob (r - 1) α * X.upOp (r - 1) f α * X.upOp (r - 1) g α :=
        Finset.sum_coe_sort (X.faces (r - 1))
          (fun α => X.prob (r - 1) α * X.upOp (r - 1) f α * X.upOp (r - 1) g α)

/-- Garland's upper-walk localization identity: the bilinear form of the non-lazy upper walk `N_r`
equals the `π_{r - 1}`-average of local 1-skeleton walk bilinear forms on links `X_α`. -/
lemma WeightedPureComplex.garland_walk_eq_upperWalk (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (f g : Finset V → ℝ) :
    ∑ α : X.faces (r - 1),
      X.prob (r - 1) α.1 *
        (X.link (r - 1) (by omega) α.1 α.2).inner 1 (localize α.1 f)
          (X.linkWalkOp (r - 1) (by omega) α.1 α.2 (localize α.1 g)) =
      X.inner r f (X.upperWalkOp r g) := by
  have hr_add : r - 1 + 2 = r + 1 := by omega
  have hch : 2 * (r + 1).choose 2 = r * (r + 1) := by
    have : ∀ n : ℕ, 2 * (n + 1).choose 2 = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add]
        linarith
    exact this r
  have hch_real : (2 : ℝ) * ((r + 1).choose 2 : ℝ) = (r : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast hch
  rw [X.inner_upperWalkOp_eq hr1 hrd]
  have h_lhs_step1 :
      ∑ α : X.faces (r - 1),
        X.prob (r - 1) α.1 *
          (X.link (r - 1) (by omega) α.1 α.2).inner 1 (localize α.1 f)
            (X.linkWalkOp (r - 1) (by omega) α.1 α.2 (localize α.1 g)) =
      (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) *
        ∑ α ∈ X.faces (r - 1),
          ∑ η ∈ X.faces (r + 1) with α ⊆ η,
            X.prob (r + 1) η *
              ∑ u ∈ (η \ α).powersetCard 1, ∑ v ∈ (η \ α).powersetCard 1 with v ≠ u,
                f (α ∪ u) * g (α ∪ v) := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (X.faces (r - 1))]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [WeightedPureComplex.linkWalkOp]
    rw [(X.link (r - 1) (by omega) α.1 α.2).inner_upperWalkOp_eq (r := 1) le_rfl (by omega)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hprob_ne : X.prob (r - 1) α.1 ≠ 0 := ne_of_gt (X.prob_pos (by omega) α.2)
    have hch_ne : ((r + 1).choose 2 : ℝ) ≠ 0 := by
      have hpos : (0 : ℝ) < (r : ℝ) * ((r + 1 : ℕ) : ℝ) := by positivity
      linarith
    refine Finset.sum_bij (fun β _ => α.1 ∪ β) ?_ ?_ ?_ ?_
    · intro β hβ
      rcases (X.mem_link_faces_iff (by omega) α.2).mp hβ with ⟨_, hmem, _⟩
      rw [hr_add] at hmem
      exact Finset.mem_filter.mpr ⟨hmem, Finset.subset_union_left⟩
    · intro β₁ hβ₁ β₂ hβ₂ heq
      have hd₁ : Disjoint α.1 β₁ := ((X.mem_link_faces_iff (by omega) α.2).mp hβ₁).1
      have hd₂ : Disjoint α.1 β₂ := ((X.mem_link_faces_iff (by omega) α.2).mp hβ₂).1
      have h1 := congrArg (fun s => s \ α.1) heq
      simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using h1
    · intro η hη
      rcases Finset.mem_filter.mp hη with ⟨hηf, hsub⟩
      refine ⟨η \ α.1, ?_, Finset.union_sdiff_of_subset hsub⟩
      rw [X.mem_link_faces_iff (by omega) α.2]
      refine ⟨Finset.disjoint_sdiff, ?_, ?_⟩
      · rw [Finset.union_sdiff_of_subset hsub, hr_add]
        exact hηf
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          X.card_of_mem_faces hηf, X.card_of_mem_faces α.2]
        omega
    · intro β hβ
      have hd : Disjoint α.1 β := ((X.mem_link_faces_iff (by omega) α.2).mp hβ).1
      rw [Finset.union_sdiff_cancel_left hd]
      rw [X.link_prob (s := r - 1) (t := 2) (by omega) (by omega) α.2 hβ]
      simp only [hr_add, localize]
      rw [← hch_real]
      push_cast
      field_simp
  rw [h_lhs_step1]
  congr 1
  have h_swap :
      ∑ α ∈ X.faces (r - 1),
        ∑ η ∈ X.faces (r + 1) with α ⊆ η,
          X.prob (r + 1) η *
            ∑ u ∈ (η \ α).powersetCard 1, ∑ v ∈ (η \ α).powersetCard 1 with v ≠ u,
              f (α ∪ u) * g (α ∪ v) =
      ∑ η ∈ X.faces (r + 1),
        X.prob (r + 1) η *
          ∑ α ∈ η.powersetCard (r - 1),
            ∑ u ∈ (η \ α).powersetCard 1, ∑ v ∈ (η \ α).powersetCard 1 with v ≠ u,
              f (α ∪ u) * g (α ∪ v) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η hη => ?_
    rw [← Finset.sum_filter, X.filter_faces_subset_eq_powersetCard hη, Finset.mul_sum]
  rw [h_swap]
  refine Finset.sum_congr rfl fun η hη => ?_
  congr 1
  have hη_card : η.card = r + 1 := X.card_of_mem_faces hη
  have h_rhs :
      ∑ τ ∈ η.powersetCard r, ∑ τ' ∈ η.powersetCard r with τ' ≠ τ, f τ * g τ' =
      ∑ x ∈ η, ∑ y ∈ η with y ≠ x, f (η.erase x) * g (η.erase y) := by
    symm
    refine Finset.sum_bij (fun x _ => η.erase x) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset x η, by rw [Finset.card_erase_of_mem hx, hη_card]; omega⟩
    · intro x₁ hx₁ x₂ _ heq
      by_contra hne
      have hmem : x₁ ∈ η.erase x₂ := Finset.mem_erase.mpr ⟨hne, hx₁⟩
      rw [← heq] at hmem
      exact (Finset.notMem_erase x₁ η) hmem
    · intro τ hτ
      rcases Finset.mem_powersetCard.mp hτ with ⟨hsub, hcard⟩
      have hsdiff_card : (η \ τ).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hη_card, hcard]
        omega
      rcases Finset.card_eq_one.mp hsdiff_card with ⟨x, hx⟩
      have hxmem : x ∈ η \ τ := by rw [hx]; exact Finset.mem_singleton_self x
      rcases Finset.mem_sdiff.mp hxmem with ⟨hxη, hxτ⟩
      refine ⟨x, hxη, ?_⟩
      ext z
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hzx, hzη⟩
        by_contra hzτ
        have : z ∈ η \ τ := Finset.mem_sdiff.mpr ⟨hzη, hzτ⟩
        rw [hx, Finset.mem_singleton] at this
        exact hzx this
      · intro hzτ
        exact ⟨fun h => hxτ (h ▸ hzτ), hsub hzτ⟩
    · intro x _
      refine Finset.sum_bij (fun y _ => η.erase y) ?_ ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyη, hyx⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset y η, by rw [Finset.card_erase_of_mem hyη, hη_card]; omega⟩, ?_⟩
        intro heq
        have hmem : y ∈ η.erase x := Finset.mem_erase.mpr ⟨hyx, hyη⟩
        rw [← heq] at hmem
        exact (Finset.notMem_erase y η) hmem
      · intro y₁ hy₁ y₂ _ heq
        have hy₁η := (Finset.mem_filter.mp hy₁).1
        by_contra hne
        have hmem : y₁ ∈ η.erase y₂ := Finset.mem_erase.mpr ⟨hne, hy₁η⟩
        rw [← heq] at hmem
        exact (Finset.notMem_erase y₁ η) hmem
      · intro τ' hτ'
        rcases Finset.mem_filter.mp hτ' with ⟨hτ'p, hτ'ne⟩
        rcases Finset.mem_powersetCard.mp hτ'p with ⟨hsub, hcard⟩
        have hsdiff_card : (η \ τ').card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hη_card, hcard]
          omega
        rcases Finset.card_eq_one.mp hsdiff_card with ⟨y, hy⟩
        have hymem : y ∈ η \ τ' := by rw [hy]; exact Finset.mem_singleton_self y
        rcases Finset.mem_sdiff.mp hymem with ⟨hyη, hyτ'⟩
        have heq : η.erase y = τ' := by
          ext z
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨hzy, hzη⟩
            by_contra hzτ'
            have : z ∈ η \ τ' := Finset.mem_sdiff.mpr ⟨hzη, hzτ'⟩
            rw [hy, Finset.mem_singleton] at this
            exact hzy this
          · intro hzτ'
            exact ⟨fun h => hyτ' (h ▸ hzτ'), hsub hzτ'⟩
        refine ⟨y, Finset.mem_filter.mpr ⟨hyη, fun h => hτ'ne (by rw [← heq, h])⟩, heq⟩
      · intro y _
        rfl
  rw [h_rhs]
  have h_sing : ∀ α ∈ η.powersetCard (r - 1),
      ∑ u ∈ (η \ α).powersetCard 1, ∑ v ∈ (η \ α).powersetCard 1 with v ≠ u,
        f (α ∪ u) * g (α ∪ v) =
      ∑ a ∈ η \ α, ∑ b ∈ η \ α with b ≠ a, f (α ∪ {a}) * g (α ∪ {b}) := by
    intro α _
    symm
    refine Finset.sum_bij (fun a _ => {a}) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.singleton_subset_iff.mpr ha, Finset.card_singleton a⟩
    · intro a₁ _ a₂ _ heq
      exact Finset.singleton_injective heq
    · intro u hu
      rcases Finset.mem_powersetCard.mp hu with ⟨hsub, hcard⟩
      rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
      exact ⟨a, Finset.singleton_subset_iff.mp hsub, rfl⟩
    · intro a _
      refine Finset.sum_bij (fun b _ => {b}) ?_ ?_ ?_ ?_
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbmem, hbne⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.singleton_subset_iff.mpr hbmem, Finset.card_singleton b⟩,
           fun h => hbne (Finset.singleton_injective h)⟩
      · intro b₁ _ b₂ _ heq
        exact Finset.singleton_injective heq
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvp, hvne⟩
        rcases Finset.mem_powersetCard.mp hvp with ⟨hsub, hcard⟩
        rcases Finset.card_eq_one.mp hcard with ⟨b, rfl⟩
        exact ⟨b, Finset.mem_filter.mpr
          ⟨Finset.singleton_subset_iff.mp hsub, fun h => hvne (by rw [h])⟩, rfl⟩
      · intro b _
        rfl
  rw [Finset.sum_congr rfl h_sing]
  have h_rewrite :
      ∑ α ∈ η.powersetCard (r - 1),
        ∑ a ∈ η \ α, ∑ b ∈ η \ α with b ≠ a, f (α ∪ {a}) * g (α ∪ {b}) =
      ∑ α ∈ η.powersetCard (r - 1),
        ∑ a ∈ η, ∑ b ∈ η with b ≠ a,
          if a ∉ α ∧ b ∉ α then f (η.erase b) * g (η.erase a) else 0 := by
    refine Finset.sum_congr rfl fun α hα => ?_
    rcases Finset.mem_powersetCard.mp hα with ⟨hαsub, hαcard⟩
    have h1 : ∀ a ∈ η,
        (if a ∉ α then ∑ b ∈ η \ α with b ≠ a, f (α ∪ {a}) * g (α ∪ {b}) else 0) =
        ∑ b ∈ η with b ≠ a, if a ∉ α ∧ b ∉ α then f (η.erase b) * g (η.erase a) else 0 := by
      intro a haη
      by_cases haα : a ∉ α
      · rw [ite_eq_left haα]
        have hsdiff : (η \ α).filter (fun b => b ≠ a) =
            (η.filter (fun b => b ≠ a)).filter (fun b => b ∉ α) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          tauto
        rw [hsdiff, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b hb => ?_
        rcases Finset.mem_filter.mp hb with ⟨hbη, hba⟩
        by_cases hbα : b ∉ α
        · rw [ite_eq_left hbα, ite_eq_left ⟨haα, hbα⟩]
          have h_au : α ∪ {a} = η.erase b := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              rcases Finset.mem_union.mp hz with hzα | hza
              · exact Finset.mem_erase.mpr ⟨fun h => hbα (h ▸ hzα), hαsub hzα⟩
              · rw [Finset.mem_singleton.mp hza]
                exact Finset.mem_erase.mpr ⟨hba.symm, haη⟩
            · rw [Finset.card_erase_of_mem hbη, hη_card,
                Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr haα),
                hαcard, Finset.card_singleton]
              omega
          have h_bu : α ∪ {b} = η.erase a := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              rcases Finset.mem_union.mp hz with hzα | hzb
              · exact Finset.mem_erase.mpr ⟨fun h => haα (h ▸ hzα), hαsub hzα⟩
              · rw [Finset.mem_singleton.mp hzb]
                exact Finset.mem_erase.mpr ⟨hba, hbη⟩
            · rw [Finset.card_erase_of_mem haη, hη_card,
                Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hbα),
                hαcard, Finset.card_singleton]
              omega
          rw [h_au, h_bu]
        · rw [ite_eq_right hbα, ite_eq_right (by tauto)]
      · rw [ite_eq_right haα]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right (by tauto)]
    have hsdiff_a : η \ α = η.filter (fun a => a ∉ α) := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_filter]
    trans (∑ a ∈ η, if a ∉ α then ∑ b ∈ η \ α with b ≠ a, f (α ∪ {a}) * g (α ∪ {b}) else 0)
    · rw [← Finset.sum_filter, ← hsdiff_a]
    · exact Finset.sum_congr rfl h1
  rw [h_rewrite, Finset.sum_comm]
  have h_inner_comm :
      ∑ a ∈ η, ∑ α ∈ η.powersetCard (r - 1),
        ∑ b ∈ η with b ≠ a,
          (if a ∉ α ∧ b ∉ α then f (η.erase b) * g (η.erase a) else 0) =
      ∑ a ∈ η, ∑ b ∈ η with b ≠ a,
        ∑ α ∈ η.powersetCard (r - 1),
          (if a ∉ α ∧ b ∉ α then f (η.erase b) * g (η.erase a) else 0) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h_inner_comm]
  have h_collapse :
      ∑ a ∈ η, ∑ b ∈ η with b ≠ a,
        ∑ α ∈ η.powersetCard (r - 1),
          (if a ∉ α ∧ b ∉ α then f (η.erase b) * g (η.erase a) else 0) =
      ∑ a ∈ η, ∑ b ∈ η with b ≠ a, f (η.erase b) * g (η.erase a) := by
    refine Finset.sum_congr rfl fun a haη => Finset.sum_congr rfl fun b hb => ?_
    rcases Finset.mem_filter.mp hb with ⟨hbη, hba⟩
    have hmem_ab : (η.erase a).erase b ∈ η.powersetCard (r - 1) := by
      refine Finset.mem_powersetCard.mpr
        ⟨(Finset.erase_subset b _).trans (Finset.erase_subset a η), ?_⟩
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbη⟩),
        Finset.card_erase_of_mem haη, hη_card]
      omega
    rw [Finset.sum_eq_single ((η.erase a).erase b)]
    · rw [ite_eq_left]
      exact ⟨fun h => (Finset.notMem_erase a η) (Finset.erase_subset b _ h),
             Finset.notMem_erase b _⟩
    · intro α hα hne
      rw [ite_eq_right]
      rintro ⟨haα, hbα⟩
      apply hne
      rcases Finset.mem_powersetCard.mp hα with ⟨hαsub, hαcard⟩
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        exact Finset.mem_erase.mpr
          ⟨fun h => hbα (h ▸ hz), Finset.mem_erase.mpr ⟨fun h => haα (h ▸ hz), hαsub hz⟩⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbη⟩),
          Finset.card_erase_of_mem haη, hη_card, hαcard]
        omega
    · intro hnot
      exact absurd hmem_ab hnot
  rw [h_collapse]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : b ≠ a
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]

/-- **Garland's Dirichlet Form Localization Identity (Non-Lazy Upper Walk)**:
the global Dirichlet form of `N_r` on `r`-faces equals the `π_{r - 1}`-average of local 1-skeleton
Dirichlet forms over `(r - 1)`-face links `X_α`. -/
theorem garland_dirichlet_upperWalk (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (f : Finset V → ℝ) :
    X.dirichlet r (X.upperWalkOp r) f =
      ∑ α : X.faces (r - 1),
        X.prob (r - 1) α.1 *
          (X.link (r - 1) (by omega) α.1 α.2).dirichlet 1
            (X.linkWalkOp (r - 1) (by omega) α.1 α.2) (localize α.1 f) := by
  simp only [WeightedPureComplex.dirichlet, WeightedPureComplex.normSq, mul_sub,
    Finset.sum_sub_distrib]
  rw [X.garland_inner_eq hr1 (by omega) f f, X.garland_walk_eq_upperWalk hr1 hrd f f]

/-- **Garland's Dirichlet Form Localization Identity (Up-Down Walk)**:
the global Dirichlet form of `P_r^∧` on `r`-faces equals `r / (r + 1)` times the `π_{r - 1}`-average
of local 1-skeleton Dirichlet forms over `(r - 1)`-face links `X_α`. -/
theorem garland_dirichlet_upDown (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (f : Finset V → ℝ) :
    X.dirichlet r (X.upDownOp r) f =
      ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) *
        ∑ α : X.faces (r - 1),
          X.prob (r - 1) α.1 *
            (X.link (r - 1) (by omega) α.1 α.2).dirichlet 1
              (X.linkWalkOp (r - 1) (by omega) α.1 α.2) (localize α.1 f) := by
  rw [← garland_dirichlet_upperWalk X hr1 hrd f,
    WeightedPureComplex.dirichlet, WeightedPureComplex.dirichlet,
    X.inner_upDownOp_eq_lazy hr1 hrd f f, ← WeightedPureComplex.normSq]
  have hr_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hr_ne]
  push_cast
  ring

/-- **Garland's Variance Localization Identity (Down-Up Walk)**:
the Dirichlet form of `P_r^∨` on `r`-faces equals the `π_{r - 1}`-average of local variances
over `(r - 1)`-face links `X_α`. -/
theorem garland_variance_eq_dirichlet_downUp (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) (f : Finset V → ℝ) :
    X.dirichlet r (X.downUpOp r) f =
      ∑ α : X.faces (r - 1),
        X.prob (r - 1) α.1 *
          (X.link (r - 1) (by omega) α.1 α.2).variance 1 (localize α.1 f) := by
  simp only [WeightedPureComplex.dirichlet, WeightedPureComplex.variance,
    WeightedPureComplex.normSq]
  rw [← X.garland_inner_eq hr1 hrd f f, ← X.garland_expect_eq_downUp hr1 hrd f f,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => by ring

end GarlandLocalization

end PaperLib.Combinatorics.SpectralGraph.AlevLauExpansion
