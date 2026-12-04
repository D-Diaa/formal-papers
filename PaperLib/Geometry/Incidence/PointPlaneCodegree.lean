/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PointPlaneIncidence.Basic

import Mathlib.Algebra.Field.ULift
import Mathlib.Combinatorics.Configuration

/-!
# Codegree Cauchy–Schwarz Bounds, Kővári–Sós–Turán Bounds, and Small-Cutoff Characterizations

This module develops universal codegree / Kővári–Sós–Turán point–hyperplane incidence bounds over
arbitrary fields and exact constant characterizations of `Projectivization.RudnevPointPlaneBound`
at small characteristic cutoffs:

1. **General bipartite codegree Cauchy–Schwarz bounds**: when every pair of distinct hyperplanes in
   `Q ⊆ ℙ F (m → F)` shares at most `t` orthogonal points in `P`, double counting common orthogonal
   pairs gives `I(P, Q)² ≤ #P * (I(P, Q) + t * (#Q * (#Q - 1)))` and
   `I(P, Q) ≤ √t * #Q * √(#P) + #P`.
2. **Projective plane and three-space Kővári–Sós–Turán bounds**: specializing to `ℙ F (Fin 3 → F)`
   (`t = 1` via unique projective line intersection) and `ℙ F (Fin 4 → F)` (`t = maxCollinear P`
   via collinearity of the intersection of two distinct projective planes) recovers the classical
   planar and spatial Kővári–Sós–Turán bounds over any field `F`, with a coordinate-basis witness
   on `ℙ F (Fin 3 → F)`.
3. **Line-pencil realizations and small-cutoff characterizations**: exact characterizations of
   `RudnevPointPlaneBound F 0 C_rud` (`0 < C_rud`) and `RudnevPointPlaneBound F 1 C_rud`
   (`1 / 2 ≤ C_rud`), refutation of `RudnevPointPlaneBound` and universe-polymorphic
   `RudnevUniformPointPlaneBound.{u}` below `1 / 2`, and unconditional validity of
   `RudnevPointPlaneBound F p C_rud` whenever `1 ≤ p` and `(p : ℝ) ≤ C_rud` (including `p = 2` for
   `2 ≤ C_rud`).

## Main results

- `PaperLib.Projectivization.hyperplaneIncidences_sq_le_of_ncard_commonOrthogonal_le`,
  `PaperLib.Projectivization.hyperplaneIncidences_le_sqrt_mul_add_card_of_ncard_commonOrthogonal_le`
  : general bipartite codegree Cauchy–Schwarz and Kővári–Sós–Turán bounds in `ℙ F (m → F)`.
- `PaperLib.Projectivization.subsingleton_commonOrthogonal_fin_three`,
  `PaperLib.Projectivization.hyperplaneIncidences_le_card_mul_sqrt_add_card_fin_three`,
  `PaperLib.Projectivization.hyperplaneIncidences_le_sqrt_mul_card_add_card_fin_three`,
  `PaperLib.Projectivization.exists_fin_three_hyperplaneIncidences_eq_six`,
  `PaperLib.Projectivization.exists_fin_three_hyperplaneIncidences_pos_rat`:
  projective plane `ℙ²(F)` Kővári–Sós–Turán bounds and coordinate-basis witnesses.
- `PaperLib.Projectivization.isCollinear_commonOrthogonal_fin_four`,
  `PaperLib.Projectivization.ncard_commonOrthogonal_mem_le_maxCollinear`,
  `PaperLib.Projectivization.hyperplaneIncidences_le_sqrt_maxCollinear_add_card`,
  `PaperLib.Projectivization.hyperplaneIncidences_le_sqrt_maxCollinear_of_card_le`:
  common-orthogonal collinearity and Kővári–Sós–Turán bounds in projective three-space `ℙ³(F)`.
- `PaperLib.Projectivization.hyperplaneIncidences_dual_lines_eq_card_mul_card`,
  `PaperLib.Projectivization.rudnevPointPlaneBound_zero_iff`,
  `PaperLib.Projectivization.rudnevPointPlaneBound_one_iff`,
  `PaperLib.Projectivization.not_rudnevPointPlaneBound_of_lt_half`,
  `PaperLib.Projectivization.not_rudnevUniformPointPlaneBound_of_lt_half`,
  `PaperLib.Projectivization.rudnevPointPlaneBound_of_le`,
  `PaperLib.Projectivization.rudnevPointPlaneBound_two_of_two_le`:
  dual coordinate-line realization, exact small-cutoff characterizations, `1 / 2` lower bounds,
  and unconditional cutoff bounds.

## References

* T. Kővári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. **3**
  (1954), 50–57.
* [J. Matoušek, *Lectures on Discrete Geometry*][matousek2002] (2002), Graduate Texts in Mathematics
  212, Ch. 4, doi:10.1007/978-1-4613-0039-7, ISBN 978-0-387-95373-1.
* [T. Tao and V. H. Vu, *Additive Combinatorics*][tao-vu] (2006), Cambridge Studies in Advanced
  Mathematics 105, Ch. 8, ISBN 0-521-85386-9, Zbl 1127.11002.
* M. Rudnev, *On the number of incidences between points and planes in three dimensions*,
  Combinatorica **38** (2018), no. 1, 219–254, Theorem 3.

## Tags

projective geometry, point-hyperplane incidence, codegree, Kovari-Sos-Turan, Cauchy-Schwarz
-/

public section

open Finset

namespace PaperLib.Projectivization

open _root_.Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### General bipartite codegree Cauchy–Schwarz incidence bounds -/

section CodegreeCauchySchwarz

variable {F m : Type*} [Field F] [Fintype m]

/-- Quadratic codegree Cauchy–Schwarz bound on `ℙ F (m → F)`: if every pair of distinct hyperplanes
`q₁ ≠ q₂` in `Q` is orthogonal to at most `t` points of `P`, then
`I(P, Q) ^ 2 ≤ #P * (I(P, Q) + t * (#Q * (#Q - 1)))`. -/
theorem hyperplaneIncidences_sq_le_of_ncard_commonOrthogonal_le
    {P Q : Finset (ℙ F (m → F))} {t : ℕ}
    (ht : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
      {p : ℙ F (m → F) | p ∈ P ∧ p.orthogonal q₁ ∧ p.orthogonal q₂}.ncard ≤ t) :
    hyperplaneIncidences P Q ^ 2 ≤ #P * (hyperplaneIncidences P Q + t * (#Q * (#Q - 1))) := by
  classical
  -- Step 1: Double-count ordered incident triples across diagonal and off-diagonal pairs in `Q`.
  have hsum_sq : ∑ p ∈ P, incidentDegree Q p ^ 2 =
      hyperplaneIncidences P Q +
        ∑ x ∈ Q.offDiag, #{p ∈ P | p.orthogonal x.1 ∧ p.orthogonal x.2} := by
    have hp_sq : ∀ p ∈ P, incidentDegree Q p ^ 2 =
        ∑ x ∈ Q ×ˢ Q, if p.orthogonal x.1 ∧ p.orthogonal x.2 then 1 else 0 := fun p _ ↦ by
      have hprod : {q ∈ Q | p.orthogonal q} ×ˢ {q ∈ Q | p.orthogonal q} =
          {x ∈ Q ×ˢ Q | p.orthogonal x.1 ∧ p.orthogonal x.2} := by
        ext ⟨q₁, q₂⟩
        simp only [Finset.mem_product, Finset.mem_filter]
        tauto
      rw [incidentDegree_eq_card_filter, sq, ← Finset.card_product, hprod, Finset.card_filter]
    have hswap : ∑ p ∈ P, ∑ x ∈ Q ×ˢ Q, (if p.orthogonal x.1 ∧ p.orthogonal x.2 then 1 else 0) =
        ∑ x ∈ Q ×ˢ Q, #{p ∈ P | p.orthogonal x.1 ∧ p.orthogonal x.2} := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    have hdiag_sum : ∑ x ∈ Q.diag, #{p ∈ P | p.orthogonal x.1 ∧ p.orthogonal x.2} =
        hyperplaneIncidences P Q := by
      rw [← sum_incidentDegree_right P Q]
      refine Finset.sum_bij (fun x _ ↦ x.1) (fun x hx ↦ (Finset.mem_diag.mp hx).1)
        (fun ⟨q₁, q₂⟩ hx ⟨r₁, r₂⟩ hy hqr ↦ ?_)
        (fun q hq ↦ ⟨(q, q), Finset.mem_diag.mpr ⟨hq, rfl⟩, rfl⟩)
        (fun ⟨q₁, q₂⟩ hx ↦ ?_)
      · dsimp at hqr
        exact Prod.ext hqr ((Finset.mem_diag.mp hx).2.symm.trans
          (hqr.trans (Finset.mem_diag.mp hy).2))
      · obtain ⟨_, hq⟩ := Finset.mem_diag.mp hx
        dsimp at hq ⊢
        subst hq
        rw [incidentDegree_eq_card_filter]
        congr 1
        ext p
        simp only [Finset.mem_filter, and_self, orthogonal_comm]
    rw [Finset.sum_congr rfl hp_sq, hswap, ← Finset.diag_union_offDiag,
      Finset.sum_union Q.disjoint_diag_offDiag, hdiag_sum]
  -- Step 2: Apply Cauchy–Schwarz over `P`.
  have hcs : (∑ p ∈ P, incidentDegree Q p) ^ 2 ≤ #P * ∑ p ∈ P, incidentDegree Q p ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) P 1 fun p ↦ incidentDegree Q p
  rw [sum_incidentDegree_left, hsum_sq] at hcs
  -- Step 3: Bound each off-diagonal common-orthogonal fiber by `t`.
  have hoff_le : ∑ x ∈ Q.offDiag, #{p ∈ P | p.orthogonal x.1 ∧ p.orthogonal x.2} ≤
      t * (#Q * (#Q - 1)) := by
    have hterm : ∀ x ∈ Q.offDiag, #{p ∈ P | p.orthogonal x.1 ∧ p.orthogonal x.2} ≤ t := by
      rintro ⟨q₁, q₂⟩ hx
      rw [Finset.mem_offDiag] at hx
      have hset : {p : ℙ F (m → F) | p ∈ P ∧ p.orthogonal q₁ ∧ p.orthogonal q₂} =
          ↑({p ∈ P | p.orthogonal q₁ ∧ p.orthogonal q₂} : Finset (ℙ F (m → F))) := by
        ext p; simp
      rw [← Set.ncard_coe_finset, ← hset]
      exact ht q₁ hx.1 q₂ hx.2.1 hx.2.2
    have hoff_card : #Q.offDiag * t = t * (#Q * (#Q - 1)) := by
      have hcard_off : #Q.offDiag = #Q * (#Q - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      rw [hcard_off, Nat.mul_comm]
    exact (Finset.sum_le_card_nsmul Q.offDiag _ t hterm).trans_eq
      ((smul_eq_mul _ _).trans hoff_card)
  exact hcs.trans (Nat.mul_le_mul_left #P (Nat.add_le_add_left hoff_le _))

/-- Explicit Kővári–Sós–Turán square-root incidence bound on `ℙ F (m → F)`: if every pair of
distinct hyperplanes `q₁ ≠ q₂` in `Q` is orthogonal to at most `t` points of `P`, then
`I(P, Q) ≤ √t * #Q * √(#P) + #P`. -/
theorem hyperplaneIncidences_le_sqrt_mul_add_card_of_ncard_commonOrthogonal_le
    {P Q : Finset (ℙ F (m → F))} {t : ℕ}
    (ht : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
      {p : ℙ F (m → F) | p ∈ P ∧ p.orthogonal q₁ ∧ p.orthogonal q₂}.ncard ≤ t) :
    (hyperplaneIncidences P Q : ℝ) ≤
      Real.sqrt (t : ℝ) * (#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) := by
  let I : ℝ := (hyperplaneIncidences P Q : ℝ)
  let pCard : ℝ := (#P : ℝ)
  let qCard : ℝ := (#Q : ℝ)
  let S : ℝ := Real.sqrt (t : ℝ) * qCard * Real.sqrt pCard
  have hS_nonneg : 0 ≤ S := by positivity
  by_cases hIP : I ≤ pCard
  · change I ≤ S + pCard
    linarith
  · have hIP_gt : pCard < I := not_le.mp hIP
    have hsq_nat : hyperplaneIncidences P Q ^ 2 ≤
        #P * (hyperplaneIncidences P Q + t * #Q ^ 2) := by
      refine (hyperplaneIncidences_sq_le_of_ncard_commonOrthogonal_le ht).trans ?_
      refine Nat.mul_le_mul_left #P (Nat.add_le_add_left (Nat.mul_le_mul_left t ?_) _)
      rw [sq]
      exact Nat.mul_le_mul_left #Q (Nat.sub_le #Q 1)
    have hsq_real : I ^ 2 ≤ pCard * (I + (t : ℝ) * qCard ^ 2) := by
      dsimp [I, pCard, qCard]
      exact_mod_cast hsq_nat
    have hp_nonneg : 0 ≤ pCard := Nat.cast_nonneg #P
    have hS_sq : S ^ 2 = (t : ℝ) * pCard * qCard ^ 2 := by
      have ht_sq : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
      have hp_sq : Real.sqrt pCard ^ 2 = pCard := Real.sq_sqrt hp_nonneg
      calc
        S ^ 2 = Real.sqrt (t : ℝ) ^ 2 * qCard ^ 2 * Real.sqrt pCard ^ 2 := by dsimp [S]; ring
        _ = (t : ℝ) * pCard * qCard ^ 2 := by rw [ht_sq, hp_sq]; ring
    have hdiff_sq : (I - pCard) ^ 2 ≤ S ^ 2 := by
      have hprod_nonneg : 0 ≤ pCard * (I - pCard) :=
        mul_nonneg hp_nonneg (sub_nonneg.mpr hIP_gt.le)
      nlinarith
    have hdiff_le : I - pCard ≤ S := by nlinarith
    change I ≤ S + pCard
    linarith

end CodegreeCauchySchwarz

/-! ### Kővári–Sós–Turán incidence bounds in the projective plane `ℙ²(F)` -/

section ProjectivePlaneBounds

/-- Any two distinct projective lines `q₁ ≠ q₂` in `ℙ F (Fin 3 → F)` intersect in at most one
point. -/
theorem subsingleton_commonOrthogonal_fin_three {F : Type*} [Field F]
    {q₁ q₂ : ℙ F (Fin 3 → F)} (hq : q₁ ≠ q₂) :
    {p : ℙ F (Fin 3 → F) | p.orthogonal q₁ ∧ p.orthogonal q₂}.Subsingleton := fun _ hp₁ _ hp₂ ↦
  (Configuration.ofField.eq_or_eq_of_orthogonal hp₁.1 hp₂.1 hp₁.2 hp₂.2).resolve_right hq

/-- Universal Kővári–Sós–Turán point–line incidence bound in the projective plane
`ℙ F (Fin 3 → F)`: `I(P, Q) ≤ #Q * √(#P) + #P` over any field `F`. -/
theorem hyperplaneIncidences_le_card_mul_sqrt_add_card_fin_three {F : Type*} [Field F]
    (P Q : Finset (ℙ F (Fin 3 → F))) :
    (hyperplaneIncidences P Q : ℝ) ≤ (#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) := by
  have h := hyperplaneIncidences_le_sqrt_mul_add_card_of_ncard_commonOrthogonal_le
    (P := P) (Q := Q) (t := 1) fun q₁ _ q₂ _ hq ↦ by
      have hsub :
          {p : ℙ F (Fin 3 → F) | p ∈ P ∧ p.orthogonal q₁ ∧ p.orthogonal q₂}.Subsingleton :=
        (subsingleton_commonOrthogonal_fin_three hq).anti fun _ hp ↦ hp.2
      rcases hsub.eq_empty_or_singleton with h | ⟨p, hp⟩
      · simp only [h, Set.ncard_empty, Nat.zero_le]
      · simp only [hp, Set.ncard_singleton, le_rfl]
  simpa only [Nat.cast_one, Real.sqrt_one, one_mul] using h

/-- Dual Kővári–Sós–Turán point–line incidence bound in the projective plane `ℙ F (Fin 3 → F)`:
`I(P, Q) ≤ #P * √(#Q) + #Q` over any field `F`. -/
theorem hyperplaneIncidences_le_sqrt_mul_card_add_card_fin_three {F : Type*} [Field F]
    (P Q : Finset (ℙ F (Fin 3 → F))) :
    (hyperplaneIncidences P Q : ℝ) ≤ (#P : ℝ) * Real.sqrt (#Q : ℝ) + (#Q : ℝ) := by
  rw [hyperplaneIncidences_comm P Q]
  exact hyperplaneIncidences_le_card_mul_sqrt_add_card_fin_three Q P

/-- Coordinate-basis witness in `ℙ F (Fin 3 → F)` over any field `F`: the three standard
coordinate points and lines form 3-element families `P = Q` with `6` incidences (versus
`#Q * √(#P) + #P = 3 * √3 + 3`). -/
theorem exists_fin_three_hyperplaneIncidences_eq_six (F : Type*) [Field F] :
    ∃ P Q : Finset (ℙ F (Fin 3 → F)), #P = 3 ∧ #Q = 3 ∧ hyperplaneIncidences P Q = 6 := by
  classical
  have he : ∀ i : Fin 3, (Pi.single i 1 : Fin 3 → F) ≠ 0 := fun i h ↦
    (one_ne_zero (α := F)) (by simpa using congr_fun h i)
  let emb : Fin 3 ↪ ℙ F (Fin 3 → F) :=
    ⟨fun i ↦ mk F _ (he i), fun i j hij ↦ by
      by_contra hne
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ (he i) (he j)).mp hij
      exact (one_ne_zero (α := F)) (by simpa [hne] using (congr_fun ha i).symm)⟩
  let P : Finset (ℙ F (Fin 3 → F)) := Finset.univ.map emb
  have hcard : #P = 3 := by simp [P]
  have horth_iff : ∀ i j : Fin 3, (emb i).orthogonal (emb j) ↔ i ≠ j := fun i j ↦ by
    change (mk F _ (he i)).orthogonal (mk F _ (he j)) ↔ i ≠ j
    rw [orthogonal_mk]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdeg : ∀ i : Fin 3, incidentDegree P (emb i) = 2 := fun i ↦ by
    rw [incidentDegree_eq_card_filter]
    have hmap : {q ∈ P | (emb i).orthogonal q} =
        ({j ∈ (Finset.univ : Finset (Fin 3)) | i ≠ j}).map emb := by
      ext q
      simp only [P, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, horth⟩
        exact ⟨j, (horth_iff i j).mp horth, rfl⟩
      · rintro ⟨j, hij, rfl⟩
        exact ⟨⟨j, rfl⟩, (horth_iff i j).mpr hij⟩
    rw [hmap, Finset.card_map]
    fin_cases i <;> decide
  refine ⟨P, P, hcard, hcard, ?_⟩
  rw [← sum_incidentDegree_left, Finset.sum_map]
  simp [hdeg]

/-- Non-vacuity witness in `ℙ ℚ (Fin 3 → ℚ)`: specialization of
`exists_fin_three_hyperplaneIncidences_eq_six` to `ℚ`. -/
theorem exists_fin_three_hyperplaneIncidences_pos_rat :
    ∃ P Q : Finset (ℙ ℚ (Fin 3 → ℚ)), #P = 3 ∧ #Q = 3 ∧ hyperplaneIncidences P Q = 6 :=
  exists_fin_three_hyperplaneIncidences_eq_six ℚ

end ProjectivePlaneBounds

/-! ### Common-orthogonal collinearity and Kővári–Sós–Turán bounds in `ℙ³(F)` -/

section ProjectiveThreeSpaceBounds

private def pairDotLinearMap {F : Type*} [Field F] {d : ℕ} (w₁ w₂ : Fin d → F) :
    (Fin d → F) →ₗ[F] F × F where
  toFun x := (x ⬝ᵥ w₁, x ⬝ᵥ w₂)
  map_add' x y := by simp [add_dotProduct]
  map_smul' c x := by simp [smul_dotProduct]

private lemma surjective_pairDotLinearMap {F : Type*} [Field F] {d : ℕ}
    {w₁ w₂ : Fin d → F} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hq : mk F w₁ hw₁ ≠ mk F w₂ hw₂) :
    Function.Surjective (pairDotLinearMap w₁ w₂) := by
  classical
  obtain ⟨i, hw₁i⟩ : ∃ i : Fin d, w₁ i ≠ 0 := by by_contra! h; exact hw₁ (funext h)
  let u₁ : Fin d → F := (w₁ i)⁻¹ • Pi.single i 1
  have hu₁w₁ : u₁ ⬝ᵥ w₁ = 1 := by
    simp [u₁, smul_dotProduct, inv_mul_cancel₀ hw₁i]
  let w₂' : Fin d → F := w₂ - (u₁ ⬝ᵥ w₂) • w₁
  have hw₂'_ne : w₂' ≠ 0 := by
    intro h0
    have hw₂_eq : (u₁ ⬝ᵥ w₂) • w₁ = w₂ := (sub_eq_zero.mp h0).symm
    have hc : u₁ ⬝ᵥ w₂ ≠ 0 := fun hc0 ↦ hw₂ (by simpa [hc0] using hw₂_eq.symm)
    exact hq.symm ((mk_eq_mk_iff' F w₂ w₁ hw₂ hw₁).mpr ⟨Units.mk0 (u₁ ⬝ᵥ w₂) hc, hw₂_eq⟩)
  obtain ⟨j, hw₂'j⟩ : ∃ j : Fin d, w₂' j ≠ 0 := by by_contra! h; exact hw₂'_ne (funext h)
  have hu₁w₂' : u₁ ⬝ᵥ w₂' = 0 := by
    simp [w₂', dotProduct_sub, dotProduct_smul, hu₁w₁]
  let v₂ : Fin d → F := Pi.single j 1 - (w₁ j) • u₁
  have hv₂w₁ : v₂ ⬝ᵥ w₁ = 0 := by
    simp [v₂, sub_dotProduct, smul_dotProduct, hu₁w₁]
  have hv₂w₂ : v₂ ⬝ᵥ w₂ = w₂' j := by
    have hv₂w₂' : v₂ ⬝ᵥ w₂' = w₂' j := by
      simp [v₂, sub_dotProduct, smul_dotProduct, hu₁w₂']
    have hw₂_decomp : w₂ = w₂' + (u₁ ⬝ᵥ w₂) • w₁ := by simp [w₂']
    rw [hw₂_decomp, dotProduct_add, dotProduct_smul, hv₂w₂', hv₂w₁, smul_zero, add_zero]
  let u₂ : Fin d → F := (w₂' j)⁻¹ • v₂
  have hu₂w₁ : u₂ ⬝ᵥ w₁ = 0 := by simp [u₂, smul_dotProduct, hv₂w₁]
  have hu₂w₂ : u₂ ⬝ᵥ w₂ = 1 := by simp [u₂, smul_dotProduct, hv₂w₂, inv_mul_cancel₀ hw₂'j]
  rintro ⟨a, b⟩
  refine ⟨a • u₁ + (b - a * (u₁ ⬝ᵥ w₂)) • u₂, Prod.ext ?_ ?_⟩
  · simp [pairDotLinearMap, add_dotProduct, smul_dotProduct, hu₁w₁, hu₂w₁]
  · simp [pairDotLinearMap, add_dotProduct, smul_dotProduct, hu₂w₂]

/-- In projective three-space `ℙ F (Fin 4 → F)` over any field `F`, the common orthogonal locus
`{p | p.orthogonal q₁ ∧ p.orthogonal q₂}` of two distinct planes `q₁ ≠ q₂` is a projective line
and is therefore projectively collinear. -/
theorem isCollinear_commonOrthogonal_fin_four {F : Type*} [Field F]
    {q₁ q₂ : ℙ F (Fin 4 → F)} (hq : q₁ ≠ q₂) :
    IsCollinear {p : ℙ F (Fin 4 → F) | p.orthogonal q₁ ∧ p.orthogonal q₂} := by
  induction q₁ using _root_.Projectivization.ind with | h w₁ hw₁ =>
  induction q₂ using _root_.Projectivization.ind with | h w₂ hw₂ =>
  let φ := pairDotLinearMap w₁ w₂
  have hsurj : Function.Surjective φ := surjective_pairDotLinearMap hw₁ hw₂ hq
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim_sum := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun] at hdim_sum
  refine ⟨(LinearMap.ker φ).projectivization, ?_, ?_, ?_⟩
  · rw [Subspace.submodule.apply_symm_apply]
    infer_instance
  · rw [Subspace.submodule.apply_symm_apply]
    omega
  · intro p hp
    induction p using _root_.Projectivization.ind with | h v hv =>
    change (mk F v hv).orthogonal (mk F w₁ hw₁) ∧ (mk F v hv).orthogonal (mk F w₂ hw₂) at hp
    rw [orthogonal_mk, orthogonal_mk] at hp
    rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker]
    exact Prod.ext hp.1 hp.2

/-- For any finite point set `P` and any two distinct planes `q₁ ≠ q₂` in `ℙ F (Fin 4 → F)`, the
number of points in `P` orthogonal to both `q₁` and `q₂` is at most `maxCollinear P`. -/
theorem ncard_commonOrthogonal_mem_le_maxCollinear {F : Type*} [Field F]
    (P : Finset (ℙ F (Fin 4 → F))) {q₁ q₂ : ℙ F (Fin 4 → F)} (hq : q₁ ≠ q₂) :
    {p : ℙ F (Fin 4 → F) | p ∈ P ∧ p.orthogonal q₁ ∧ p.orthogonal q₂}.ncard ≤ maxCollinear P := by
  classical
  let L : Finset (ℙ F (Fin 4 → F)) := {p ∈ P | p.orthogonal q₁ ∧ p.orthogonal q₂}
  have hset : {p : ℙ F (Fin 4 → F) | p ∈ P ∧ p.orthogonal q₁ ∧ p.orthogonal q₂} =
      (L : Set (ℙ F (Fin 4 → F))) := by ext p; simp [L]
  rw [hset, Set.ncard_coe_finset]
  refine card_le_maxCollinear (Finset.filter_subset _ P) ?_
  refine isCollinear_subset _ _ ?_ (isCollinear_commonOrthogonal_fin_four hq)
  intro p hp
  simp only [L, Finset.mem_coe, Finset.mem_filter] at hp
  exact hp.2

/-- Universal Kővári–Sós–Turán point–plane incidence bound in `ℙ F (Fin 4 → F)` over any field `F`:
`I(P, Q) ≤ √(maxCollinear P) * #Q * √(#P) + #P`. -/
theorem hyperplaneIncidences_le_sqrt_maxCollinear_add_card {F : Type*} [Field F]
    (P Q : Finset (ℙ F (Fin 4 → F))) :
    (hyperplaneIncidences P Q : ℝ) ≤
      Real.sqrt (maxCollinear P : ℝ) * (#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) :=
  hyperplaneIncidences_le_sqrt_mul_add_card_of_ncard_commonOrthogonal_le fun _ _ _ _ hq ↦
    ncard_commonOrthogonal_mem_le_maxCollinear P hq

/-- Universal Kővári–Sós–Turán point–plane incidence bound in `ℙ F (Fin 4 → F)` under `#P ≤ #Q`:
`I(P, Q) ≤ √(maxCollinear P) * #Q * √(#P) + maxCollinear P * #Q`. -/
theorem hyperplaneIncidences_le_sqrt_maxCollinear_of_card_le {F : Type*} [Field F]
    {P Q : Finset (ℙ F (Fin 4 → F))} (hPQ : #P ≤ #Q) :
    (hyperplaneIncidences P Q : ℝ) ≤
      Real.sqrt (maxCollinear P : ℝ) * (#Q : ℝ) * Real.sqrt (#P : ℝ) +
        (maxCollinear P : ℝ) * (#Q : ℝ) := by
  refine (hyperplaneIncidences_le_sqrt_maxCollinear_add_card P Q).trans ?_
  refine add_le_add_right ?_ _
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · simp
  · have hnat : #P ≤ maxCollinear P * #Q :=
      calc
        #P ≤ #Q := hPQ
        _ = 1 * #Q := (one_mul #Q).symm
        _ ≤ maxCollinear P * #Q := Nat.mul_le_mul_right #Q (one_le_maxCollinear hPne)
    exact_mod_cast hnat

end ProjectiveThreeSpaceBounds

/-! ### Orthogonal line-pencil realizations and small-cutoff characterizations -/

section SmallCutoffCharacterizations

universe u

/-- Orthogonal coordinate-line realization in `ℙ F (Fin 4 → F)`: for any finite subsets
`P ⊆ span {e₀, e₁}` and `Q ⊆ span {e₂, e₃}`, every point of `P` is incident to every plane of `Q`,
giving `I(P, Q) = #P * #Q` alongside `maxCollinear P = #P`. -/
theorem hyperplaneIncidences_dual_lines_eq_card_mul_card
    {F : Type*} [Field F] {P Q : Finset (ℙ F (Fin 4 → F))}
    (hP : (P : Set (ℙ F (Fin 4 → F))) ⊆
      (Submodule.span F ({Pi.single (0 : Fin 4) 1, Pi.single 1 1} :
        Set (Fin 4 → F))).projectivization)
    (hQ : (Q : Set (ℙ F (Fin 4 → F))) ⊆
      (Submodule.span F ({Pi.single (2 : Fin 4) 1, Pi.single 3 1} :
        Set (Fin 4 → F))).projectivization) :
    hyperplaneIncidences P Q = #P * #Q := by
  obtain ⟨-, hM, hI⟩ := hyperplaneIncidences_dual_lines_eq_maxCollinear_mul_card hP hQ
  rwa [hM] at hI

/-- Exact characterization at cutoff `p = 0`: since `#P ≤ 0 ^ 2` forces `P = ∅`,
`RudnevPointPlaneBound F 0 C_rud` holds if and only if `0 < C_rud`. -/
@[simp, grind =]
theorem rudnevPointPlaneBound_zero_iff (F : Type*) [Field F] (C_rud : ℝ) :
    RudnevPointPlaneBound F 0 C_rud ↔ 0 < C_rud := by
  rw [rudnevPointPlaneBound_iff]
  refine ⟨fun h ↦ h.1, fun hC ↦ ⟨hC, fun P Q _ hP ↦ ?_⟩⟩
  have hP0 : P = ∅ := Finset.card_eq_zero.mp (by simpa using hP)
  subst hP0
  simp

/-- Exact characterization at cutoff `p = 1`: `RudnevPointPlaneBound F 1 C_rud` holds over any
field `F` if and only if `1 / 2 ≤ C_rud`. -/
@[simp, grind =]
theorem rudnevPointPlaneBound_one_iff (F : Type*) [Field F] (C_rud : ℝ) :
    RudnevPointPlaneBound F 1 C_rud ↔ (1 : ℝ) / 2 ≤ C_rud := by
  refine ⟨fun h ↦ h.one_half_le le_rfl, fun hC ↦ ?_⟩
  rw [rudnevPointPlaneBound_iff]
  refine ⟨by linarith, fun P Q _ hP ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hP) with hP0 | hP1
  · obtain rfl := Finset.card_eq_zero.mp hP0
    simp
  · obtain ⟨p₀, rfl⟩ := Finset.card_eq_one.mp hP1
    have hinc_le : (hyperplaneIncidences {p₀} Q : ℝ) ≤ (#Q : ℝ) := by
      rw [hyperplaneIncidences_singleton_left]
      exact_mod_cast incidentDegree_le_card Q p₀
    rw [Finset.card_singleton, maxCollinear_singleton]
    have hq_nonneg : 0 ≤ (#Q : ℝ) := Nat.cast_nonneg #Q
    norm_num
    nlinarith [hq_nonneg]

/-- For every cutoff `1 ≤ p` and constant `C_rud < 1 / 2`, `RudnevPointPlaneBound F p C_rud` fails
over every field `F`. -/
theorem not_rudnevPointPlaneBound_of_lt_half {F : Type*} [Field F] {p : ℕ} (hp : 1 ≤ p)
    {C_rud : ℝ} (hC : C_rud < 1 / 2) : ¬ RudnevPointPlaneBound F p C_rud :=
  fun h ↦ not_le_of_gt hC (h.one_half_le hp)

/-- Universe-polymorphic constant lower bound: for every `C_rud < 1 / 2`,
`RudnevUniformPointPlaneBound.{u} C_rud` fails (witnessed by `ULift.{u} (ZMod 2)` in
characteristic `2`). -/
theorem not_rudnevUniformPointPlaneBound_of_lt_half {C_rud : ℝ} (hC : C_rud < 1 / 2) :
    ¬ RudnevUniformPointPlaneBound.{u} C_rud := by
  intro hU
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_rudnevPointPlaneBound_of_lt_half (F := ULift.{u} (ZMod 2)) (by decide : 1 ≤ 2) hC
    (hU.rudnevPointPlaneBound (ULift.{u} (ZMod 2)) 2 two_ne_zero)

/-- Unconditional cutoff bound: for every field `F`, integer `1 ≤ p`, and real `(p : ℝ) ≤ C_rud`,
`RudnevPointPlaneBound F p C_rud` holds unconditionally. -/
theorem rudnevPointPlaneBound_of_le (F : Type*) [Field F] {p : ℕ} (hp : 1 ≤ p)
    {C_rud : ℝ} (hC : (p : ℝ) ≤ C_rud) : RudnevPointPlaneBound F p C_rud :=
  (rudnevPointPlaneBound_max_one F p).mono_const
    (max_le hC ((Nat.one_le_cast.mpr hp).trans hC))

/-- At characteristic cutoff `p = 2` (`#P ≤ 4`), `RudnevPointPlaneBound F 2 C_rud` holds over every
field `F` whenever `2 ≤ C_rud`. -/
theorem rudnevPointPlaneBound_two_of_two_le (F : Type*) [Field F] {C_rud : ℝ} (hC : 2 ≤ C_rud) :
    RudnevPointPlaneBound F 2 C_rud :=
  rudnevPointPlaneBound_of_le F (by decide) (by exact_mod_cast hC)

end SmallCutoffCharacterizations

end PaperLib.Projectivization
