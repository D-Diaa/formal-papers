module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Half-Ball Besicovitch Covering and Measure Extraction in Normed Spaces

This module establishes a compactness packing bound and a finite-dimensional Besicovitch-type
covering and coloring theorem for families of closed balls in an arbitrary finite-dimensional real
normed space `E` whose half-radius balls cover a target set, together with a single-round finite
pairwise-disjoint measure-extraction principle for `limsup` families of half-balls under an
arbitrary finite Borel measure `μ`. Unlike Vitali covering arguments, the covering constant depends
only on the geometry of `E` and requires no doubling hypothesis on `μ`. All results are proved
under standard Lean axioms.

## Main results

- `PaperLib.MeasureTheory.exists_card_le_of_pairwise_dist_ge`: compactness packing bound for
  `(δ * ρ)`-separated finite subsets of a closed ball of radius `R * ρ` in `E`.
- `PaperLib.MeasureTheory.exists_halfBall_besicovitch_coloring_const`: finite half-ball Besicovitch
  extraction and `K`-coloring with a constant `K ≥ 1` depending only on `E`.
- `PaperLib.MeasureTheory.exists_finset_pairwiseDisjoint_closedBall_measure_ge`: single-round
  extraction of finitely many pairwise disjoint closed balls inside an open set `U` capturing at
  least a `1 / (2 * K)` fraction of `μ U` from a `μ`-almost-everywhere half-ball `limsup` cover.

## References

- Z. Füredi and P. A. Loeb, *On the best constant for the Besicovitch covering theorem*,
  Proc. Amer. Math. Soc. 121 (1994), no. 4, 1063–1073.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, 1995, Theorem 2.7.
- É. Daviaud, *A dimensional mass transference principle for Borel probability measures and
  applications*, Adv. Math. 474 (2025), 110304, Section 3.
-/

public section

open Filter Metric Set
open scoped ENNReal MeasureTheory Topology

namespace PaperLib.MeasureTheory

/-! ### Compactness Packing Bounds -/

/-- Compactness packing bound in a finite-dimensional real normed space: for any `R > 0` and
`δ > 0`, there is a constant `N ≥ 1` bounding the cardinality of every `(δ * ρ)`-separated finite
subset of any closed ball of radius `R * ρ`. -/
theorem exists_card_le_of_pairwise_dist_ge
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (x₀ : E) {ρ : ℝ}, 0 < ρ →
      ∀ (S : Finset E), (∀ y ∈ S, y ∈ Metric.closedBall x₀ (R * ρ)) →
        (∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ * ρ ≤ dist y z) →
        S.card ≤ N := by
  classical
  have hcomp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hcov : Metric.closedBall (0 : E) R ⊆ ⋃ c : E, Metric.ball c (δ / 2) := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos hδ)⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun c : E ↦ Metric.ball c (δ / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    have h0 : (0 : E) ∈ ⋃ c ∈ t, Metric.ball c (δ / 2) := ht (Metric.mem_closedBall_self hR.le)
    rcases Set.mem_iUnion₂.mp h0 with ⟨c, hc, _⟩
    exact ⟨c, hc⟩
  refine ⟨t.card, Finset.one_le_card.mpr ht_ne, ?_⟩
  intro x₀ ρ hρ S hS_ball hS_dist
  have hscaled : ∀ y ∈ S, ∃ c ∈ t, ρ⁻¹ • (y - x₀) ∈ Metric.ball c (δ / 2) := by
    intro y hy
    have hmem : ρ⁻¹ • (y - x₀) ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      have hdist : ‖y - x₀‖ ≤ R * ρ := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hS_ball y hy)
      calc ρ⁻¹ * ‖y - x₀‖ ≤ ρ⁻¹ * (R * ρ) :=
            mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hρ.le)
        _ = R := by field_simp [hρ.ne']
    rcases Set.mem_iUnion₂.mp (ht hmem) with ⟨c, hc, hball⟩
    exact ⟨c, hc, hball⟩
  choose f hf_mem hf_ball using hscaled
  have hinj : ∀ (y : E) (hy : y ∈ S) (z : E) (hz : z ∈ S), f y hy = f z hz → y = z := by
    intro y hy z hz hfz
    by_contra hyz
    have hy' : dist (ρ⁻¹ • (y - x₀)) (f y hy) < δ / 2 := Metric.mem_ball.mp (hf_ball y hy)
    have hz' : dist (ρ⁻¹ • (z - x₀)) (f y hy) < δ / 2 := by
      rw [hfz]
      exact Metric.mem_ball.mp (hf_ball z hz)
    have hlt : dist (ρ⁻¹ • (y - x₀)) (ρ⁻¹ • (z - x₀)) < δ := by
      calc dist (ρ⁻¹ • (y - x₀)) (ρ⁻¹ • (z - x₀))
          ≤ dist (ρ⁻¹ • (y - x₀)) (f y hy) + dist (f y hy) (ρ⁻¹ • (z - x₀)) :=
            dist_triangle _ _ _
        _ = dist (ρ⁻¹ • (y - x₀)) (f y hy) + dist (ρ⁻¹ • (z - x₀)) (f y hy) := by
            rw [dist_comm (f y hy)]
        _ < δ / 2 + δ / 2 := add_lt_add hy' hz'
        _ = δ := add_halves δ
    have hge : δ ≤ dist (ρ⁻¹ • (y - x₀)) (ρ⁻¹ • (z - x₀)) := by
      have hsub : ρ⁻¹ • (y - x₀) - ρ⁻¹ • (z - x₀) = ρ⁻¹ • (y - z) := by
        rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← dist_eq_norm]
      calc δ = ρ⁻¹ * (δ * ρ) := by field_simp [hρ.ne']
        _ ≤ ρ⁻¹ * dist y z :=
            mul_le_mul_of_nonneg_left (hS_dist y hy z hz hyz) (inv_nonneg.mpr hρ.le)
    exact not_lt_of_ge hge hlt
  let g : E → E := fun y ↦ if hy : y ∈ S then f y hy else 0
  refine Finset.card_le_card_of_injOn g (fun y hy ↦ ?_) (fun y hy z hz hgz ↦ ?_)
  · have hy' : y ∈ S := Finset.mem_coe.mp hy
    simp only [g, hy', ↓reduceDIte, Finset.mem_coe]
    exact hf_mem y hy'
  · have hy' : y ∈ S := Finset.mem_coe.mp hy
    have hz' : z ∈ S := Finset.mem_coe.mp hz
    simp only [g, hy', hz', ↓reduceDIte] at hgz
    exact hinj y hy' z hz' hgz

/-! ### Private Helpers for Half-Ball Besicovitch Coloring -/

section ColoringHelpers

private lemma pairwise_or_of_ne {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    R a b ∨ R b a := by
  induction hl with
  | nil => simp at ha
  | @cons c cs h1 _ ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact Or.inl (h1 b hb)
    · exact Or.inr (h1 a ha)
    · exact ih ha hb

private lemma dist_gt_of_not_halfBall_subset {E : Type*} [PseudoMetricSpace E]
    {x₁ x₂ : E} {r₁ r₂ : ℝ}
    (hnot : ¬ Metric.closedBall x₁ (r₁ / 2) ⊆ Metric.closedBall x₂ r₂) :
    r₂ - r₁ / 2 < dist x₁ x₂ := by
  rw [Set.not_subset] at hnot
  rcases hnot with ⟨y, hy₁, hy₂⟩
  rw [Metric.mem_closedBall] at hy₁ hy₂
  push Not at hy₂
  have htri : dist y x₂ ≤ dist y x₁ + dist x₁ x₂ := dist_triangle y x₁ x₂
  linarith

private noncomputable def greedySelectAux {E ι : Type*} [PseudoMetricSpace E]
    (x : ι → E) (r : ι → ℝ) : List ι → List ι → List ι
  | acc, [] => acc
  | acc, i :: rest =>
    have := Classical.propDecidable
    if Metric.closedBall (x i) (r i / 2) ⊆ ⋃ j ∈ acc, Metric.closedBall (x j) (r j) then
      greedySelectAux x r acc rest
    else
      greedySelectAux x r (i :: acc) rest

private lemma mem_greedySelectAux_of_mem_acc {E ι : Type*} [PseudoMetricSpace E]
    (x : ι → E) (r : ι → ℝ) (acc rest : List ι) {j : ι} (hj : j ∈ acc) :
    j ∈ greedySelectAux x r acc rest := by
  induction rest generalizing acc with
  | nil => exact hj
  | cons i rest ih =>
    simp only [greedySelectAux]
    split_ifs
    · exact ih acc hj
    · exact ih (i :: acc) (List.mem_cons_of_mem i hj)

private lemma greedySelectAux_subset {E ι : Type*} [PseudoMetricSpace E]
    (x : ι → E) (r : ι → ℝ) (acc rest : List ι) {j : ι}
    (hj : j ∈ greedySelectAux x r acc rest) : j ∈ acc ∨ j ∈ rest := by
  induction rest generalizing acc with
  | nil => exact Or.inl hj
  | cons i rest ih =>
    simp only [greedySelectAux] at hj
    split_ifs at hj with h
    · rcases ih acc hj with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem i h2)
    · rcases ih (i :: acc) hj with h1 | h2
      · simp only [List.mem_cons] at h1
        rcases h1 with rfl | h1
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem i h2)

private lemma greedySelectAux_covers {E ι : Type*} [PseudoMetricSpace E]
    (x : ι → E) (r : ι → ℝ) (acc rest : List ι) (hr : ∀ i ∈ rest, 0 < r i)
    {i : ι} (hi : i ∈ rest) :
    Metric.closedBall (x i) (r i / 2) ⊆
      ⋃ j ∈ greedySelectAux x r acc rest, Metric.closedBall (x j) (r j) := by
  induction rest generalizing acc with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.mem_cons] at hi
    simp only [greedySelectAux]
    split_ifs with hcov
    · rcases hi with rfl | hi
      · refine hcov.trans ?_
        exact Set.iUnion₂_subset fun j hj ↦
          Set.subset_iUnion₂_of_subset j (mem_greedySelectAux_of_mem_acc x r acc rest hj)
            subset_rfl
      · exact ih acc (fun k hk ↦ hr k (List.mem_cons_of_mem a hk)) hi
    · rcases hi with rfl | hi
      · have hha : r i / 2 ≤ r i := by linarith [hr i List.mem_cons_self]
        refine (Metric.closedBall_subset_closedBall hha).trans ?_
        exact Set.subset_iUnion₂_of_subset i
          (mem_greedySelectAux_of_mem_acc x r (i :: acc) rest List.mem_cons_self) subset_rfl
      · exact ih (a :: acc) (fun k hk ↦ hr k (List.mem_cons_of_mem a hk)) hi

private lemma greedySelectAux_nodup_pairwise {E ι : Type*} [PseudoMetricSpace E]
    (x : ι → E) (r : ι → ℝ) (acc rest : List ι)
    (hacc_nd : acc.Nodup) (hrest_nd : rest.Nodup) (hdisj : ∀ a ∈ acc, a ∉ rest)
    (hord : ∀ a ∈ acc, ∀ b ∈ rest, r b ≤ r a)
    (hrest_ord : rest.Pairwise (fun a b ↦ r b ≤ r a))
    (hacc_pw : acc.Pairwise (fun a b ↦
      r a ≤ r b ∧ ¬ Metric.closedBall (x a) (r a / 2) ⊆ Metric.closedBall (x b) (r b))) :
    (greedySelectAux x r acc rest).Nodup ∧
      (greedySelectAux x r acc rest).Pairwise (fun a b ↦
        r a ≤ r b ∧ ¬ Metric.closedBall (x a) (r a / 2) ⊆ Metric.closedBall (x b) (r b)) := by
  induction rest generalizing acc with
  | nil => exact ⟨hacc_nd, hacc_pw⟩
  | cons i rest ih =>
    have hi_not_rest : i ∉ rest := (List.nodup_cons.mp hrest_nd).1
    have hrest'_nd : rest.Nodup := (List.nodup_cons.mp hrest_nd).2
    have hi_ord_rest : ∀ b ∈ rest, r b ≤ r i := (List.pairwise_cons.mp hrest_ord).1
    have hrest'_ord : rest.Pairwise (fun a b ↦ r b ≤ r a) := (List.pairwise_cons.mp hrest_ord).2
    simp only [greedySelectAux]
    split_ifs with hcov
    · exact ih acc hacc_nd hrest'_nd
        (fun a ha hmem ↦ hdisj a ha (List.mem_cons_of_mem i hmem))
        (fun a ha b hb ↦ hord a ha b (List.mem_cons_of_mem i hb))
        hrest'_ord hacc_pw
    · have hi_not_acc : i ∉ acc := fun hi ↦ hdisj i hi List.mem_cons_self
      have hacc'_nd : (i :: acc).Nodup := List.nodup_cons.mpr ⟨hi_not_acc, hacc_nd⟩
      have hdisj' : ∀ a ∈ i :: acc, a ∉ rest := by
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hi_not_rest
        · exact fun hmem ↦ hdisj a ha (List.mem_cons_of_mem i hmem)
      have hord' : ∀ a ∈ i :: acc, ∀ b ∈ rest, r b ≤ r a := by
        intro a ha b hb
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hi_ord_rest b hb
        · exact hord a ha b (List.mem_cons_of_mem i hb)
      have hacc'_pw : (i :: acc).Pairwise (fun a b ↦
          r a ≤ r b ∧ ¬ Metric.closedBall (x a) (r a / 2) ⊆ Metric.closedBall (x b) (r b)) := by
        refine List.pairwise_cons.mpr ⟨?_, hacc_pw⟩
        intro b hb
        refine ⟨hord b hb i List.mem_cons_self, ?_⟩
        intro hsub
        exact hcov (hsub.trans (Set.subset_iUnion₂_of_subset b hb subset_rfl))
      exact ih (i :: acc) hacc'_nd hrest'_nd hdisj' hord' hrest'_ord hacc'_pw

private lemma angular_sep_ge_one_eighth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₁ x₂ xq : E} {r₁ r₂ rq : ℝ}
    (hrq : 0 < rq) (hr₂_le : r₂ ≤ r₁) (hr₁_big : 12 * rq < r₁) (hr₂_big : 12 * rq < r₂)
    (hsep₁₂ : r₁ - r₂ / 2 < dist x₂ x₁)
    (hsep₁q : r₁ - rq / 2 < dist xq x₁) (hsep₂q : r₂ - rq / 2 < dist xq x₂)
    (hclose₁ : dist x₁ xq ≤ r₁ + rq) (hclose₂ : dist x₂ xq ≤ r₂ + rq) :
    (1 / 8 : ℝ) ≤ dist ((‖x₁ - xq‖)⁻¹ • (x₁ - xq)) ((‖x₂ - xq‖)⁻¹ • (x₂ - xq)) := by
  set v₁ : E := x₁ - xq
  set v₂ : E := x₂ - xq
  set a₁ : ℝ := ‖v₁‖
  set a₂ : ℝ := ‖v₂‖
  set u₁ : E := a₁⁻¹ • v₁
  set u₂ : E := a₂⁻¹ • v₂
  have ha₁_gt : r₁ - rq / 2 < a₁ := by
    simpa [a₁, v₁, dist_eq_norm, norm_sub_rev] using hsep₁q
  have ha₂_gt : r₂ - rq / 2 < a₂ := by
    simpa [a₂, v₂, dist_eq_norm, norm_sub_rev] using hsep₂q
  have ha₁_pos : 0 < a₁ := by linarith
  have ha₂_pos : 0 < a₂ := by linarith
  have ha₁_le : a₁ ≤ r₁ + rq := by simpa [a₁, v₁, dist_eq_norm] using hclose₁
  have ha₂_le : a₂ ≤ r₂ + rq := by simpa [a₂, v₂, dist_eq_norm] using hclose₂
  have hv₁ : a₁ • u₁ = v₁ := smul_inv_smul₀ ha₁_pos.ne' v₁
  have hv₂ : a₂ • u₂ = v₂ := smul_inv_smul₀ ha₂_pos.ne' v₂
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha₁_pos.le), inv_mul_cancel₀ ha₁_pos.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha₂_pos.le), inv_mul_cancel₀ ha₂_pos.ne']
  have hv_diff : ‖v₂ - v₁‖ = dist x₂ x₁ := by
    rw [dist_eq_norm]
    congr 1
    simp [v₁, v₂]
  by_contra hlt
  push Not at hlt
  have hnorm_u : ‖u₂ - u₁‖ < 1 / 8 := by
    simpa [dist_eq_norm, norm_sub_rev] using hlt
  rcases le_or_gt a₂ a₁ with hle | hgt
  · have hdecomp : v₂ - v₁ = (a₂ - a₁) • u₁ + a₂ • (u₂ - u₁) := by
      rw [← hv₁, ← hv₂, sub_smul, smul_sub]
      abel
    have hbound : dist x₂ x₁ ≤ a₁ - a₂ + a₂ * (1 / 8) := by
      rw [← hv_diff, hdecomp]
      calc ‖(a₂ - a₁) • u₁ + a₂ • (u₂ - u₁)‖
          ≤ ‖(a₂ - a₁) • u₁‖ + ‖a₂ • (u₂ - u₁)‖ := norm_add_le _ _
        _ = |a₂ - a₁| * ‖u₁‖ + |a₂| * ‖u₂ - u₁‖ := by simp [norm_smul]
        _ = (a₁ - a₂) + a₂ * ‖u₂ - u₁‖ := by
            rw [hu₁, mul_one, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub,
              abs_of_pos ha₂_pos]
        _ ≤ a₁ - a₂ + a₂ * (1 / 8) := by
            gcongr
    linarith
  · have hdecomp : v₂ - v₁ = (a₂ - a₁) • u₂ + a₁ • (u₂ - u₁) := by
      rw [← hv₁, ← hv₂, sub_smul, smul_sub]
      abel
    have hbound : dist x₂ x₁ ≤ a₂ - a₁ + a₁ * (1 / 8) := by
      rw [← hv_diff, hdecomp]
      calc ‖(a₂ - a₁) • u₂ + a₁ • (u₂ - u₁)‖
          ≤ ‖(a₂ - a₁) • u₂‖ + ‖a₁ • (u₂ - u₁)‖ := norm_add_le _ _
        _ = |a₂ - a₁| * ‖u₂‖ + |a₁| * ‖u₂ - u₁‖ := by simp [norm_smul]
        _ = (a₂ - a₁) + a₁ * ‖u₂ - u₁‖ := by
            rw [hu₂, mul_one, abs_of_pos (sub_pos.mpr hgt), abs_of_pos ha₁_pos]
        _ ≤ a₂ - a₁ + a₁ * (1 / 8) := by
            gcongr
    linarith

private lemma predecessor_inter_card_le {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N₁ N₂ : ℕ}
    (hN₁ : ∀ (x₀ : E) {ρ : ℝ}, 0 < ρ →
      ∀ (S : Finset E), (∀ y ∈ S, y ∈ Metric.closedBall x₀ (13 * ρ)) →
        (∀ y ∈ S, ∀ z ∈ S, y ≠ z → (1 / 2) * ρ ≤ dist y z) → S.card ≤ N₁)
    (hN₂ : ∀ (x₀ : E) {ρ : ℝ}, 0 < ρ →
      ∀ (S : Finset E), (∀ y ∈ S, y ∈ Metric.closedBall x₀ (1 * ρ)) →
        (∀ y ∈ S, ∀ z ∈ S, y ≠ z → (1 / 8) * ρ ≤ dist y z) → S.card ≤ N₂)
    {x : ι → E} {r : ι → ℝ} {q : ι} {tail : List ι} {P : Finset ι}
    (hpos : ∀ i ∈ q :: tail, 0 < r i)
    (hpair : (q :: tail).Pairwise (fun a b ↦
      r a ≤ r b ∧ ¬ Metric.closedBall (x a) (r a / 2) ⊆ Metric.closedBall (x b) (r b)))
    (hP_tail : ∀ p ∈ P, p ∈ tail)
    (hP_inter : ∀ p ∈ P,
      ¬ Disjoint (Metric.closedBall (x p) (r p)) (Metric.closedBall (x q) (r q))) :
    P.card ≤ N₁ + N₂ := by
  classical
  set P₁ : Finset ι := P.filter (fun p ↦ r p ≤ 12 * r q)
  set P₂ : Finset ι := P.filter (fun p ↦ ¬ r p ≤ 12 * r q)
  have hpart : P₁.card + P₂.card = P.card :=
    Finset.card_filter_add_card_filter_not (s := P) (p := fun p ↦ r p ≤ 12 * r q)
  have hrq : 0 < r q := hpos q List.mem_cons_self
  have hq_tail : ∀ p ∈ tail,
      r q ≤ r p ∧ ¬ Metric.closedBall (x q) (r q / 2) ⊆ Metric.closedBall (x p) (r p) :=
    (List.pairwise_cons.mp hpair).1
  have htail_pw : tail.Pairwise (fun a b ↦
      r a ≤ r b ∧ ¬ Metric.closedBall (x a) (r a / 2) ⊆ Metric.closedBall (x b) (r b)) :=
    (List.pairwise_cons.mp hpair).2
  have hinter_dist : ∀ p ∈ P, dist (x p) (x q) ≤ r p + r q := by
    intro p hp
    have hnd := hP_inter p hp
    rw [Set.not_disjoint_iff] at hnd
    rcases hnd with ⟨w, hwp, hwq⟩
    calc dist (x p) (x q) ≤ dist (x p) w + dist w (x q) := dist_triangle _ _ _
      _ = dist w (x p) + dist w (x q) := by rw [dist_comm (x p) w]
      _ ≤ r p + r q := add_le_add (Metric.mem_closedBall.mp hwp) (Metric.mem_closedBall.mp hwq)
  have hP₁ : P₁.card ≤ N₁ := by
    have hsep : ∀ p₁ ∈ P₁, ∀ p₂ ∈ P₁, p₁ ≠ p₂ → (1 / 2) * r q < dist (x p₁) (x p₂) := by
      intro p₁ hp₁ p₂ hp₂ hne
      have ht₁ : p₁ ∈ tail := hP_tail p₁ (Finset.mem_filter.mp hp₁).1
      have ht₂ : p₂ ∈ tail := hP_tail p₂ (Finset.mem_filter.mp hp₂).1
      rcases pairwise_or_of_ne htail_pw ht₁ ht₂ hne with ⟨hle, hnot⟩ | ⟨hle, hnot⟩
      · have hd := dist_gt_of_not_halfBall_subset hnot
        have hq₂ := (hq_tail p₂ ht₂).1
        linarith
      · have hd := dist_gt_of_not_halfBall_subset hnot
        rw [dist_comm] at hd
        have hq₁ := (hq_tail p₁ ht₁).1
        linarith
    have hinj : Set.InjOn x P₁ := by
      intro p₁ hp₁ p₂ hp₂ heq
      by_contra hne
      have hd := hsep p₁ hp₁ p₂ hp₂ hne
      rw [heq, dist_self] at hd
      linarith
    rw [← Finset.card_image_of_injOn hinj]
    refine hN₁ (x q) hrq (P₁.image x) ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hp_le : r p ≤ 12 * r q := (Finset.mem_filter.mp hp).2
      rw [Metric.mem_closedBall]
      linarith [hinter_dist p hpP]
    · intro y hy z hz hyz
      rcases Finset.mem_image.mp hy with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨p₂, hp₂, rfl⟩
      have hne : p₁ ≠ p₂ := fun h ↦ hyz (congrArg x h)
      exact (hsep p₁ hp₁ p₂ hp₂ hne).le
  have hP₂ : P₂.card ≤ N₂ := by
    let u : ι → E := fun p ↦ (‖x p - x q‖)⁻¹ • (x p - x q)
    have hsep_u : ∀ p₁ ∈ P₂, ∀ p₂ ∈ P₂, p₁ ≠ p₂ → (1 / 8 : ℝ) ≤ dist (u p₁) (u p₂) := by
      intro p₁ hp₁ p₂ hp₂ hne
      have hp₁P : p₁ ∈ P := (Finset.mem_filter.mp hp₁).1
      have hp₂P : p₂ ∈ P := (Finset.mem_filter.mp hp₂).1
      have hbig₁ : 12 * r q < r p₁ := lt_of_not_ge (Finset.mem_filter.mp hp₁).2
      have hbig₂ : 12 * r q < r p₂ := lt_of_not_ge (Finset.mem_filter.mp hp₂).2
      have ht₁ : p₁ ∈ tail := hP_tail p₁ hp₁P
      have ht₂ : p₂ ∈ tail := hP_tail p₂ hp₂P
      have hq₁ := dist_gt_of_not_halfBall_subset (hq_tail p₁ ht₁).2
      have hq₂ := dist_gt_of_not_halfBall_subset (hq_tail p₂ ht₂).2
      rcases pairwise_or_of_ne htail_pw ht₁ ht₂ hne with ⟨hle, hnot⟩ | ⟨hle, hnot⟩
      · rw [dist_comm]
        exact angular_sep_ge_one_eighth hrq hle hbig₂ hbig₁
          (dist_gt_of_not_halfBall_subset hnot) hq₂ hq₁
          (hinter_dist p₂ hp₂P) (hinter_dist p₁ hp₁P)
      · exact angular_sep_ge_one_eighth hrq hle hbig₁ hbig₂
          (dist_gt_of_not_halfBall_subset hnot) hq₁ hq₂
          (hinter_dist p₁ hp₁P) (hinter_dist p₂ hp₂P)
    have hinj : Set.InjOn u P₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      by_contra hne
      have hd := hsep_u p₁ hp₁ p₂ hp₂ hne
      rw [heq, dist_self] at hd
      norm_num at hd
    rw [← Finset.card_image_of_injOn hinj]
    refine hN₂ (0 : E) zero_lt_one (P₂.image u) ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have ht : p ∈ tail := hP_tail p hpP
      have hbig : 12 * r q < r p := lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hqp : r p - r q / 2 < dist (x q) (x p) :=
        dist_gt_of_not_halfBall_subset (hq_tail p ht).2
      have hpos_norm : 0 < ‖x p - x q‖ := by
        rw [← dist_eq_norm, dist_comm]
        linarith
      rw [Metric.mem_closedBall, dist_zero_right, mul_one]
      simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos_norm.le),
        inv_mul_cancel₀ hpos_norm.ne', le_refl]
    · intro y hy z hz hyz
      rcases Finset.mem_image.mp hy with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨p₂, hp₂, rfl⟩
      have hne : p₁ ≠ p₂ := fun h ↦ hyz (congrArg u h)
      simpa using hsep_u p₁ hp₁ p₂ hp₂ hne
  omega

private lemma exists_coloring_of_pairwise {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N₁ N₂ : ℕ}
    (hN₁ : ∀ (x₀ : E) {ρ : ℝ}, 0 < ρ →
      ∀ (S : Finset E), (∀ y ∈ S, y ∈ Metric.closedBall x₀ (13 * ρ)) →
        (∀ y ∈ S, ∀ z ∈ S, y ≠ z → (1 / 2) * ρ ≤ dist y z) → S.card ≤ N₁)
    (hN₂ : ∀ (x₀ : E) {ρ : ℝ}, 0 < ρ →
      ∀ (S : Finset E), (∀ y ∈ S, y ∈ Metric.closedBall x₀ (1 * ρ)) →
        (∀ y ∈ S, ∀ z ∈ S, y ≠ z → (1 / 8) * ρ ≤ dist y z) → S.card ≤ N₂)
    {x : ι → E} {r : ι → ℝ} (l : List ι)
    (hpos : ∀ i ∈ l, 0 < r i) (hnd : l.Nodup)
    (hpair : l.Pairwise (fun a b ↦
      r a ≤ r b ∧ ¬ Metric.closedBall (x a) (r a / 2) ⊆ Metric.closedBall (x b) (r b))) :
    ∃ c : ι → Fin (N₁ + N₂ + 1),
      ∀ j₁ ∈ l, ∀ j₂ ∈ l, j₁ ≠ j₂ → c j₁ = c j₂ →
        Disjoint (Metric.closedBall (x j₁) (r j₁)) (Metric.closedBall (x j₂) (r j₂)) := by
  classical
  induction l with
  | nil =>
    exact ⟨fun _ ↦ ⟨0, Nat.succ_pos _⟩, by simp⟩
  | cons q tail ih =>
    have hq_not_tail : q ∉ tail := (List.nodup_cons.mp hnd).1
    have htail_nd : tail.Nodup := (List.nodup_cons.mp hnd).2
    have htail_pw := (List.pairwise_cons.mp hpair).2
    obtain ⟨c, hc⟩ := ih (fun i hi ↦ hpos i (List.mem_cons_of_mem q hi)) htail_nd htail_pw
    set P : Finset ι := tail.toFinset.filter (fun p ↦
      ¬ Disjoint (Metric.closedBall (x p) (r p)) (Metric.closedBall (x q) (r q)))
    have hP_card : P.card ≤ N₁ + N₂ :=
      predecessor_inter_card_le hN₁ hN₂ hpos hpair
        (fun p hp ↦ List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    have himg_lt : (P.image c).card < (Finset.univ : Finset (Fin (N₁ + N₂ + 1))).card := by
      calc (P.image c).card ≤ P.card := Finset.card_image_le
        _ ≤ N₁ + N₂ := hP_card
        _ < N₁ + N₂ + 1 := Nat.lt_succ_self _
        _ = (Finset.univ : Finset (Fin (N₁ + N₂ + 1))).card := by simp
    have hex : ∃ a : Fin (N₁ + N₂ + 1), a ∉ P.image c := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin (N₁ + N₂ + 1))) ⊆ P.image c :=
        fun a _ ↦ hall a
      exact not_le_of_gt himg_lt (Finset.card_le_card hsub)
    rcases hex with ⟨a, ha⟩
    refine ⟨Function.update c q a, ?_⟩
    intro j₁ hj₁ j₂ hj₂ hne heq
    simp only [List.mem_cons] at hj₁ hj₂
    rcases hj₁ with rfl | hj₁ <;> rcases hj₂ with rfl | hj₂
    · exact absurd rfl hne
    · have hne' : j₂ ≠ j₁ := hne.symm
      rw [Function.update_self, Function.update_of_ne hne'] at heq
      by_contra hndisj
      have hj₂P : j₂ ∈ P := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hj₂, fun hd ↦ hndisj hd.symm⟩
      exact ha (Finset.mem_image.mpr ⟨j₂, hj₂P, heq.symm⟩)
    · rw [Function.update_self, Function.update_of_ne hne] at heq
      by_contra hndisj
      have hj₁P : j₁ ∈ P := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj₁, hndisj⟩
      exact ha (Finset.mem_image.mpr ⟨j₁, hj₁P, heq⟩)
    · have h1 : j₁ ≠ q := fun h ↦ hq_not_tail (h ▸ hj₁)
      have h2 : j₂ ≠ q := fun h ↦ hq_not_tail (h ▸ hj₂)
      rw [Function.update_of_ne h1, Function.update_of_ne h2] at heq
      exact hc j₁ hj₁ j₂ hj₂ hne heq

end ColoringHelpers

/-! ### Finite Half-Ball Besicovitch Extraction and Coloring -/

/-- Finite half-ball Besicovitch covering and coloring theorem in a finite-dimensional real normed
space `E`: there exists a constant `K ≥ 1` depending only on `E` such that every finite family of
closed balls of positive radii admits a `K`-colorable subfamily whose full balls cover the union of
the original half-balls and whose same-color balls are pairwise disjoint. -/
theorem exists_halfBall_besicovitch_coloring_const
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {ι : Type*} (I : Finset ι) (x : ι → E) (r : ι → ℝ),
      (∀ i ∈ I, 0 < r i) →
      ∃ (L : Finset ι) (c : ι → Fin K),
        L ⊆ I ∧
        (⋃ i ∈ I, Metric.closedBall (x i) (r i / 2)) ⊆
          (⋃ j ∈ L, Metric.closedBall (x j) (r j)) ∧
        ∀ j₁ ∈ L, ∀ j₂ ∈ L, j₁ ≠ j₂ → c j₁ = c j₂ →
          Disjoint (Metric.closedBall (x j₁) (r j₁)) (Metric.closedBall (x j₂) (r j₂)) := by
  obtain ⟨N₁, _, hN₁⟩ :=
    exists_card_le_of_pairwise_dist_ge E (R := 13) (δ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨N₂, _, hN₂⟩ :=
    exists_card_le_of_pairwise_dist_ge E (R := 1) (δ := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨N₁ + N₂ + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  intro ι I x r hr
  classical
  let le : ι → ι → Bool := fun a b ↦ decide (r b ≤ r a)
  let sorted : List ι := I.toList.mergeSort le
  have hperm : sorted.Perm I.toList := List.mergeSort_perm I.toList le
  have hmem_sorted : ∀ i, i ∈ sorted ↔ i ∈ I := fun i ↦ by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hsorted_nd : sorted.Nodup := hperm.nodup_iff.mpr I.nodup_toList
  have hsorted_ord : sorted.Pairwise (fun a b ↦ r b ≤ r a) := by
    have hpw := List.pairwise_mergeSort (le := le)
      (by
        intro a b c hab hbc
        simp only [le, decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hbc hab)
      (by
        intro a b
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (r b) (r a))
      I.toList
    exact hpw.imp (by intro a b h; simpa [le] using h)
  let sel : List ι := greedySelectAux x r [] sorted
  have hsel_sub : ∀ j ∈ sel, j ∈ I := fun j hj ↦ by
    rcases greedySelectAux_subset x r [] sorted hj with h | h
    · simp at h
    · exact (hmem_sorted j).mp h
  have hsel_nd_pw := greedySelectAux_nodup_pairwise x r [] sorted List.nodup_nil hsorted_nd
    (by simp) (by simp) hsorted_ord List.Pairwise.nil
  obtain ⟨c, hc⟩ := exists_coloring_of_pairwise hN₁ hN₂ sel
    (fun j hj ↦ hr j (hsel_sub j hj)) hsel_nd_pw.1 hsel_nd_pw.2
  refine ⟨sel.toFinset, c, fun j hj ↦ hsel_sub j (List.mem_toFinset.mp hj), ?_, ?_⟩
  · refine Set.iUnion₂_subset fun i hi ↦ ?_
    have hcov := greedySelectAux_covers x r [] sorted
      (fun k hk ↦ hr k ((hmem_sorted k).mp hk)) ((hmem_sorted i).mpr hi)
    refine hcov.trans ?_
    exact Set.iUnion₂_subset fun j hj ↦
      Set.subset_iUnion₂_of_subset j (List.mem_toFinset.mpr hj) subset_rfl
  · intro j₁ hj₁ j₂ hj₂ hne heq
    exact hc j₁ (List.mem_toFinset.mp hj₁) j₂ (List.mem_toFinset.mp hj₂) hne heq

/-! ### Single-Round Measure Extraction from Half-Ball Limsup Covers -/

/-- Single-round measure extraction from a `μ`-almost-everywhere half-ball `limsup` cover of an
open set `U` in a finite-dimensional real normed space `E`: there exists a constant `K ≥ 1`
depending only on `E` such that for any finite Borel measure `μ`, any sequence of closed balls
with radii `r n → 0` whose half-balls cover `μ`-almost all of `U`, any `N₀ : ℕ`, and any `δ > 0`,
one can extract finitely many pairwise disjoint closed balls contained in `U` with index `≥ N₀` and
radius `< δ` whose total measure is at least `μ U / (2 * K)`. -/
theorem exists_finset_pairwiseDisjoint_closedBall_measure_ge
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (μ : MeasureTheory.Measure E) [MeasureTheory.IsFiniteMeasure μ]
        (x : ℕ → E) (r : ℕ → ℝ), (∀ n, 0 < r n) →
        Filter.Tendsto r Filter.atTop (nhds 0) →
        ∀ (U : Set E), IsOpen U →
        μ (U \ Filter.limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) Filter.atTop) = 0 →
        ∀ (N₀ : ℕ) {δ : ℝ}, 0 < δ →
        ∃ J : Finset ℕ,
          (∀ n ∈ J, N₀ ≤ n ∧ r n < δ ∧ Metric.closedBall (x n) (r n) ⊆ U) ∧
          (J : Set ℕ).PairwiseDisjoint (fun n ↦ Metric.closedBall (x n) (r n)) ∧
          μ U ≤ 2 * (K : ℝ≥0∞) * ∑ n ∈ J, μ (Metric.closedBall (x n) (r n)) := by
  obtain ⟨K, hK, hcolor⟩ := exists_halfBall_besicovitch_coloring_const E
  refine ⟨K, hK, ?_⟩
  intro μ _ x r hr hr0 U hU hnull N₀ δ hδ
  classical
  by_cases hμU : μ U = 0
  · refine ⟨∅, by simp, by simp, ?_⟩
    simp [hμU]
  have hμU_top : μ U ≠ ⊤ := MeasureTheory.measure_ne_top μ U
  let Iset : Set ℕ := {n : ℕ | N₀ ≤ n ∧ r n < δ ∧ Metric.closedBall (x n) (r n) ⊆ U}
  have hcover_lim :
      U ∩ Filter.limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) Filter.atTop ⊆
        ⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2) := by
    intro z ⟨hzU, hzlim⟩
    rw [Filter.mem_limsup_iff_frequently_mem] at hzlim
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    have hmin_pos : 0 < min δ (2 / 3 * ε) := lt_min hδ (by linarith)
    have hev_r : ∀ᶠ n in Filter.atTop, r n < min δ (2 / 3 * ε) :=
      hr0.eventually (Iio_mem_nhds hmin_pos)
    have hev_all : ∀ᶠ n in Filter.atTop, N₀ ≤ n ∧ r n < min δ (2 / 3 * ε) :=
      (Filter.eventually_ge_atTop N₀).and hev_r
    obtain ⟨n, hz_mem, hN₀_le, hr_lt⟩ := (hzlim.and_eventually hev_all).exists
    refine Set.mem_iUnion₂.mpr ⟨n, ⟨hN₀_le, lt_of_lt_of_le hr_lt (min_le_left _ _), ?_⟩, hz_mem⟩
    intro w hw
    apply hball
    rw [Metric.mem_ball]
    have h1 : dist w (x n) ≤ r n := Metric.mem_closedBall.mp hw
    have h2 : dist (x n) z ≤ r n / 2 := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hz_mem
    have h3 : r n < 2 / 3 * ε := lt_of_lt_of_le hr_lt (min_le_right _ _)
    have htri : dist w z ≤ dist w (x n) + dist (x n) z := dist_triangle _ _ _
    linarith
  have hdiff_null : μ (U \ ⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2)) = 0 := by
    refine MeasureTheory.measure_mono_null ?_ hnull
    intro z ⟨hzU, hznot⟩
    refine ⟨hzU, fun hzlim ↦ hznot (hcover_lim ⟨hzU, hzlim⟩)⟩
  have hμU_le : μ U ≤ μ (⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2)) := by
    have hsub : U ⊆ (⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2)) ∪
        (U \ ⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2)) := fun z hz ↦ by
      by_cases h : z ∈ ⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2)
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
    calc μ U ≤ μ ((⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2)) ∪
            (U \ ⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2))) := MeasureTheory.measure_mono hsub
      _ ≤ μ (⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2)) +
            μ (U \ ⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2)) :=
          MeasureTheory.measure_union_le _ _
      _ = μ (⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2)) := by rw [hdiff_null, add_zero]
  let A : ℕ → Set E := fun M ↦
    ⋃ n ∈ (Finset.range M).filter (fun n ↦ n ∈ Iset), Metric.closedBall (x n) (r n / 2)
  have hA_mono : Monotone A := by
    intro M₁ M₂ hle
    refine Set.biUnion_subset_biUnion_left fun n hn ↦ ?_
    rcases Finset.mem_filter.mp hn with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp h1) hle), h2⟩
  have hA_union : (⋃ M : ℕ, A M) = ⋃ n ∈ Iset, Metric.closedBall (x n) (r n / 2) := by
    ext z
    simp only [A, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, n, ⟨_, hn⟩, hz⟩
      exact ⟨n, hn, hz⟩
    · rintro ⟨n, hn, hz⟩
      exact ⟨n + 1, n, ⟨Nat.lt_succ_self n, hn⟩, hz⟩
  have htend : Filter.Tendsto (fun M ↦ μ (A M)) Filter.atTop (nhds (μ (⋃ M, A M))) :=
    MeasureTheory.tendsto_measure_iUnion_atTop hA_mono
  have hhalf_lt : μ U / 2 < μ (⋃ M, A M) := by
    rw [hA_union]
    exact lt_of_lt_of_le (ENNReal.half_lt_self hμU hμU_top) hμU_le
  obtain ⟨M, hM⟩ := (htend.eventually (Ioi_mem_nhds hhalf_lt)).exists
  have hU_le_2A : μ U ≤ 2 * μ (A M) := by
    calc μ U = 2 * (μ U / 2) := (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).symm
      _ ≤ 2 * μ (A M) := mul_le_mul_right hM.le 2
  set F : Finset ℕ := (Finset.range M).filter (fun n ↦ n ∈ Iset)
  obtain ⟨L, c, hLF, hcovL, hdisjL⟩ := hcolor F x r (fun n _ ↦ hr n)
  let J : Fin K → Finset ℕ := fun a ↦ L.filter (fun j ↦ c j = a)
  have hJ_disj : ∀ a : Fin K,
      ((J a : Set ℕ)).PairwiseDisjoint (fun n ↦ Metric.closedBall (x n) (r n)) := by
    intro a j₁ hj₁ j₂ hj₂ hne
    rcases Finset.mem_filter.mp hj₁ with ⟨hj₁L, hc₁⟩
    rcases Finset.mem_filter.mp hj₂ with ⟨hj₂L, hc₂⟩
    exact hdisjL j₁ hj₁L j₂ hj₂L hne (hc₁.trans hc₂.symm)
  have hA_le_sum : μ (A M) ≤ ∑ a : Fin K, ∑ j ∈ J a, μ (Metric.closedBall (x j) (r j)) := by
    have hL_eq : (⋃ j ∈ L, Metric.closedBall (x j) (r j)) =
        ⋃ a : Fin K, ⋃ j ∈ J a, Metric.closedBall (x j) (r j) := by
      ext z
      simp only [J, Set.mem_iUnion, Finset.mem_filter]
      constructor
      · rintro ⟨j, hjL, hz⟩
        exact ⟨c j, j, ⟨hjL, rfl⟩, hz⟩
      · rintro ⟨_, j, ⟨hjL, _⟩, hz⟩
        exact ⟨j, hjL, hz⟩
    calc μ (A M) ≤ μ (⋃ j ∈ L, Metric.closedBall (x j) (r j)) := MeasureTheory.measure_mono hcovL
      _ = μ (⋃ a : Fin K, ⋃ j ∈ J a, Metric.closedBall (x j) (r j)) := by rw [hL_eq]
      _ ≤ ∑ a : Fin K, μ (⋃ j ∈ J a, Metric.closedBall (x j) (r j)) :=
          MeasureTheory.measure_iUnion_fintype_le μ _
      _ = ∑ a : Fin K, ∑ j ∈ J a, μ (Metric.closedBall (x j) (r j)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact MeasureTheory.measure_biUnion_finset (hJ_disj a)
            (fun j _ ↦ Metric.isClosed_closedBall.measurableSet)
  have hfin_ne : (Finset.univ : Finset (Fin K)).Nonempty := by
    exact ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin K))
    (fun a ↦ ∑ j ∈ J a, μ (Metric.closedBall (x j) (r j))) hfin_ne
  have hsum_le :
      (∑ b : Fin K, ∑ j ∈ J b, μ (Metric.closedBall (x j) (r j))) ≤
        (K : ℝ≥0∞) * ∑ j ∈ J a, μ (Metric.closedBall (x j) (r j)) := by
    calc (∑ b : Fin K, ∑ j ∈ J b, μ (Metric.closedBall (x j) (r j)))
        ≤ ∑ _b : Fin K, ∑ j ∈ J a, μ (Metric.closedBall (x j) (r j)) :=
          Finset.sum_le_sum fun b _ ↦ ha_max b (Finset.mem_univ b)
      _ = (K : ℝ≥0∞) * ∑ j ∈ J a, μ (Metric.closedBall (x j) (r j)) := by
          simp
  refine ⟨J a, ?_, hJ_disj a, ?_⟩
  · intro n hn
    have hnF : n ∈ F := hLF (Finset.mem_filter.mp hn).1
    exact (Finset.mem_filter.mp hnF).2
  · calc μ U ≤ 2 * μ (A M) := hU_le_2A
      _ ≤ 2 * ((K : ℝ≥0∞) * ∑ j ∈ J a, μ (Metric.closedBall (x j) (r j))) := by
          have hle := hA_le_sum.trans hsum_le
          gcongr
      _ = 2 * (K : ℝ≥0∞) * ∑ j ∈ J a, μ (Metric.closedBall (x j) (r j)) := by
          rw [mul_assoc]

end PaperLib.MeasureTheory
