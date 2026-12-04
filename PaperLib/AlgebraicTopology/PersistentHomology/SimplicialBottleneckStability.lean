/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialDiagram

import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialBottleneckOrder

/-!
# Bottleneck Stability Theorem for Filtered Simplicial Precomplexes

This module proves the Bottleneck Stability Theorem under standard Lean axioms for finite filtered
abstract simplicial precomplexes (`PreAbstractSimplicialComplex`), both in a single homological
degree (`PreAbstractSimplicialComplex.linftyBottleneckDist_persistenceDiagram_le`) and across the
total persistence diagram
(`PreAbstractSimplicialComplex.linftyBottleneckDist_totalPersistenceDiagram_le`):
$$d_{B,\infty}(\mathcal{D}_k(K, w_1), \mathcal{D}_k(K, w_2)) \le
\max_{\sigma \in K} |w_1(\sigma) - w_2(\sigma)|.$$
The proof interpolates linearly from $w_1$ to $w_2$, partitions $[0, 1]$ at all critical-order
crossings of face pairs, and transports diagrams across order-compatible midpoint intervals using
`PreAbstractSimplicialComplex.offDiagMultiset_pushed_eq_of_order_compat`.

## Main results

- `PreAbstractSimplicialComplex.linftyBottleneckDist_persistenceDiagram_le`: Bottleneck Stability
  Theorem for degree-$k$ finite persistence diagrams.
- `PreAbstractSimplicialComplex.linftyBottleneckDist_totalPersistenceDiagram_le`: Bottleneck
  Stability Theorem across all homological degrees.

## References

* [D. Cohen-Steiner, H. Edelsbrunner, and J. Harer, *Stability of Persistence Diagrams*][cohen2006],
  *Discrete & Computational Geometry* **37** (2007), 103--120, `doi:10.1007/s00454-006-1276-5`.
* [H. Edelsbrunner and J. Harer, *Computational Topology: An Introduction*][edelsbrunner2010],
  American Mathematical Society, 2010.
-/

public section

open AlgebraicTopology

universe u

namespace PreAbstractSimplicialComplex

section BottleneckStability

variable {V : Type u}

private def interpWeight (w₁ w₂ : Finset V → ℝ) (θ : ℝ) (σ : Finset V) : ℝ :=
  (1 - θ) * w₁ σ + θ * w₂ σ

private lemma isFaceMonotone_interpWeight {K : PreAbstractSimplicialComplex V}
    {w₁ w₂ : Finset V → ℝ} (hw₁ : K.IsFaceMonotone w₁) (hw₂ : K.IsFaceMonotone w₂)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    K.IsFaceMonotone (interpWeight w₁ w₂ θ) := by
  intro σ τ hσ hτ hτσ
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hw₁ hσ hτ hτσ) h1)
    (mul_le_mul_of_nonneg_left (hw₂ hσ hτ hτσ) hθ0)

private lemma abs_interpWeight_sub_le {w₁ w₂ : Finset V → ℝ} {ε : ℝ}
    {σ : Finset V} (hσ : |w₁ σ - w₂ σ| ≤ ε) (θ₁ θ₂ : ℝ) :
    |interpWeight w₁ w₂ θ₁ σ - interpWeight w₁ w₂ θ₂ σ| ≤ |θ₁ - θ₂| * ε := by
  have heq : interpWeight w₁ w₂ θ₁ σ - interpWeight w₁ w₂ θ₂ σ =
      (θ₁ - θ₂) * (w₂ σ - w₁ σ) := by
    simp only [interpWeight]; ring
  rw [heq, abs_mul, abs_sub_comm (w₂ σ) (w₁ σ)]
  exact mul_le_mul_of_nonneg_left hσ (abs_nonneg _)

private lemma interpWeight_eq_forall_of_two_eq {w₁ w₂ : Finset V → ℝ} {σ τ : Finset V}
    {θ₁ θ₂ : ℝ} (hne : θ₁ ≠ θ₂)
    (h₁ : interpWeight w₁ w₂ θ₁ σ = interpWeight w₁ w₂ θ₁ τ)
    (h₂ : interpWeight w₁ w₂ θ₂ σ = interpWeight w₁ w₂ θ₂ τ) (θ : ℝ) :
    interpWeight w₁ w₂ θ σ = interpWeight w₁ w₂ θ τ := by
  have hd₁ : interpWeight w₁ w₂ θ₁ σ - interpWeight w₁ w₂ θ₁ τ = 0 := sub_eq_zero.mpr h₁
  have hd₂ : interpWeight w₁ w₂ θ₂ σ - interpWeight w₁ w₂ θ₂ τ = 0 := sub_eq_zero.mpr h₂
  have hslope : (θ₂ - θ₁) * ((w₂ σ - w₂ τ) - (w₁ σ - w₁ τ)) = 0 := by
    have hlin : interpWeight w₁ w₂ θ₂ σ - interpWeight w₁ w₂ θ₂ τ -
        (interpWeight w₁ w₂ θ₁ σ - interpWeight w₁ w₂ θ₁ τ) =
        (θ₂ - θ₁) * ((w₂ σ - w₂ τ) - (w₁ σ - w₁ τ)) := by
      simp only [interpWeight]; ring
    rw [hd₂, hd₁, sub_self] at hlin
    exact hlin.symm
  have hzero : (w₂ σ - w₂ τ) - (w₁ σ - w₁ τ) = 0 :=
    (mul_eq_zero.mp hslope).resolve_left (sub_ne_zero.mpr hne.symm)
  have hdiff : interpWeight w₁ w₂ θ σ - interpWeight w₁ w₂ θ τ =
      (interpWeight w₁ w₂ θ₁ σ - interpWeight w₁ w₂ θ₁ τ) +
        (θ - θ₁) * ((w₂ σ - w₂ τ) - (w₁ σ - w₁ τ)) := by
    simp only [interpWeight]; ring
  rw [hd₁, hzero, mul_zero, add_zero] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma interpWeight_order_compat_of_nocross {K : PreAbstractSimplicialComplex V}
    {w₁ w₂ : Finset V → ℝ} {θ_a θ_m θ_b θ_c : ℝ}
    (ham : θ_a < θ_m) (hmb : θ_m < θ_b) (hac : θ_a ≤ θ_c) (hcb : θ_c ≤ θ_b)
    (hnocross : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, ∀ θ : ℝ,
      θ_a < θ → θ < θ_b → interpWeight w₁ w₂ θ σ = interpWeight w₁ w₂ θ τ →
        interpWeight w₁ w₂ θ_a σ = interpWeight w₁ w₂ θ_a τ) :
    ∀ σ ∈ K.faces, ∀ τ ∈ K.faces,
      interpWeight w₁ w₂ θ_m σ ≤ interpWeight w₁ w₂ θ_m τ →
        interpWeight w₁ w₂ θ_c σ ≤ interpWeight w₁ w₂ θ_c τ := by
  intro σ hσ τ hτ hle
  by_contra hnot
  push Not at hnot
  rcases eq_or_lt_of_le hle with heq_m | hlt_m
  · have heq_a := hnocross σ hσ τ hτ θ_m ham hmb heq_m
    have heq_c := interpWeight_eq_forall_of_two_eq ham.ne heq_a heq_m θ_c
    linarith
  · let δm := interpWeight w₁ w₂ θ_m σ - interpWeight w₁ w₂ θ_m τ
    let δc := interpWeight w₁ w₂ θ_c σ - interpWeight w₁ w₂ θ_c τ
    have hδ_pos : 0 < δc - δm := by dsimp [δc, δm]; linarith
    let s := (-δm) / (δc - δm)
    have hs0 : 0 < s := div_pos (by dsimp [δm]; linarith) hδ_pos
    have hs1 : s < 1 := (div_lt_one hδ_pos).mpr (by dsimp [δc, δm]; linarith)
    let θ₀ := (1 - s) * θ_m + s * θ_c
    have hθa_lt : θ_a < θ₀ := by
      have h1 : (1 - s) * θ_a < (1 - s) * θ_m := mul_lt_mul_of_pos_left ham (sub_pos.mpr hs1)
      have h2 : s * θ_a ≤ s * θ_c := mul_le_mul_of_nonneg_left hac hs0.le
      dsimp [θ₀]; linarith
    have hθb_lt : θ₀ < θ_b := by
      have h1 : (1 - s) * θ_m < (1 - s) * θ_b := mul_lt_mul_of_pos_left hmb (sub_pos.mpr hs1)
      have h2 : s * θ_c ≤ s * θ_b := mul_le_mul_of_nonneg_left hcb hs0.le
      dsimp [θ₀]; linarith
    have hroot : interpWeight w₁ w₂ θ₀ σ = interpWeight w₁ w₂ θ₀ τ := by
      have haff : interpWeight w₁ w₂ θ₀ σ - interpWeight w₁ w₂ θ₀ τ =
          (1 - s) * δm + s * δc := by
        simp only [interpWeight, δm, δc, θ₀]; ring
      have hzero : (1 - s) * δm + s * δc = 0 := by
        dsimp [s]; field_simp [hδ_pos.ne']; ring
      linarith
    have heq_a := hnocross σ hσ τ hτ θ₀ hθa_lt hθb_lt hroot
    have heq_m := interpWeight_eq_forall_of_two_eq hθa_lt.ne heq_a hroot θ_m
    linarith

private lemma linftyBottleneckDist_interpWeight_step_le {K : PreAbstractSimplicialComplex V}
    (hfin : K.faces.Finite) {w₁ w₂ : Finset V → ℝ}
    (hw₁ : K.IsFaceMonotone w₁) (hw₂ : K.IsFaceMonotone w₂)
    {ε : ℝ} (hε : 0 ≤ ε) (hdiff : ∀ σ ∈ K.faces, |w₁ σ - w₂ σ| ≤ ε)
    (k : ℕ) {θ_a θ_b : ℝ} (h0a : 0 ≤ θ_a) (hab : θ_a ≤ θ_b) (hb1 : θ_b ≤ 1)
    (hnocross : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, ∀ θ : ℝ,
      θ_a < θ → θ < θ_b → interpWeight w₁ w₂ θ σ = interpWeight w₁ w₂ θ τ →
        interpWeight w₁ w₂ θ_a σ = interpWeight w₁ w₂ θ_a τ) :
    linftyBottleneckDist
      (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂ h0a (hab.trans hb1)) hfin k)
      (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂ (h0a.trans hab) hb1) hfin k) ≤
      (θ_b - θ_a) * ε := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · -- Step 1: Take the midpoint θ_m and verify order-compatibility of endpoints with θ_m.
    let θ_m := (θ_a + θ_b) / 2
    have ham : θ_a < θ_m := by dsimp [θ_m]; linarith
    have hmb : θ_m < θ_b := by dsimp [θ_m]; linarith
    have h0m : 0 ≤ θ_m := by dsimp [θ_m]; linarith
    have hm1 : θ_m ≤ 1 := by dsimp [θ_m]; linarith
    let w_a := interpWeight w₁ w₂ θ_a
    let w_b := interpWeight w₁ w₂ θ_b
    let w_m := interpWeight w₁ w₂ θ_m
    let hw_a := isFaceMonotone_interpWeight hw₁ hw₂ h0a (hab.trans hb1)
    let hw_b := isFaceMonotone_interpWeight hw₁ hw₂ (h0a.trans hab) hb1
    let hw_m := isFaceMonotone_interpWeight hw₁ hw₂ h0m hm1
    have hcompat_a : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, w_m σ ≤ w_m τ → w_a σ ≤ w_a τ :=
      interpWeight_order_compat_of_nocross ham hmb le_rfl hab hnocross
    have hcompat_b : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, w_m σ ≤ w_m τ → w_b σ ≤ w_b τ :=
      interpWeight_order_compat_of_nocross ham hmb hab le_rfl hnocross
    -- Step 2: Push the midpoint diagram to the endpoints and bound the pushed matching cost.
    have hrep_ex : ∀ r : Fin (critValues K hfin w_m).card,
        ∃ σ ∈ K, w_m σ = critThreshold K hfin w_m r :=
      exists_mem_critThreshold_eq K hfin w_m
    classical
    choose rep hrep using hrep_ex
    let pushed_a : DiagramIndex K hw_m hfin k → ℝ × ℝ :=
      fun idx ↦ (w_a (rep idx.1.1.1), w_a (rep idx.1.1.2))
    let pushed_b : DiagramIndex K hw_m hfin k → ℝ × ℝ :=
      fun idx ↦ (w_b (rep idx.1.1.1), w_b (rep idx.1.1.2))
    have h0a_dist : linftyBottleneckDist (K.persistenceDiagram hw_a hfin k) pushed_a = 0 :=
      (linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq _ _).mpr
        (offDiagMultiset_pushed_eq_of_order_compat hfin hw_a hw_m k hcompat_a rep
          (fun r ↦ (hrep r).1) (fun r ↦ (hrep r).2))
    have h0b_dist : linftyBottleneckDist pushed_b (K.persistenceDiagram hw_b hfin k) = 0 := by
      rw [linftyBottleneckDist_comm]
      exact (linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq _ _).mpr
        (offDiagMultiset_pushed_eq_of_order_compat hfin hw_b hw_m k hcompat_b rep
          (fun r ↦ (hrep r).1) (fun r ↦ (hrep r).2))
    have hmid_dist : linftyBottleneckDist pushed_a pushed_b ≤ (θ_b - θ_a) * ε := by
      refine (linftyBottleneckDist_le_linftyMatchingCost pushed_a pushed_b (PEquiv.refl _)).trans ?_
      refine linftyMatchingCost_le_of_bounds (mul_nonneg (sub_nonneg.mpr hab) hε)
        (fun idx jdx hij ↦ ?_) (by simp) (by simp)
      simp only [PEquiv.refl_apply, Option.some.injEq] at hij
      subst hij
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 := abs_interpWeight_sub_le (hdiff (rep idx.1.1.1) (hrep idx.1.1.1).1) θ_a θ_b
      have h2 := abs_interpWeight_sub_le (hdiff (rep idx.1.1.2) (hrep idx.1.1.2).1) θ_a θ_b
      rw [abs_sub_comm θ_a θ_b, abs_of_pos (sub_pos.mpr hlt)] at h1 h2
      exact max_le h1 h2
    -- Step 3: Combine via the triangle inequality.
    calc linftyBottleneckDist (K.persistenceDiagram hw_a hfin k) (K.persistenceDiagram hw_b hfin k)
        ≤ linftyBottleneckDist (K.persistenceDiagram hw_a hfin k) pushed_a +
            linftyBottleneckDist pushed_a (K.persistenceDiagram hw_b hfin k) :=
          linftyBottleneckDist_triangle _ _ _
      _ ≤ linftyBottleneckDist (K.persistenceDiagram hw_a hfin k) pushed_a +
            (linftyBottleneckDist pushed_a pushed_b +
              linftyBottleneckDist pushed_b (K.persistenceDiagram hw_b hfin k)) :=
          add_le_add_right (linftyBottleneckDist_triangle _ _ _) _
      _ ≤ (θ_b - θ_a) * ε := by linarith

/-- **Bottleneck Stability Theorem** for finite filtered simplicial precomplexes: if `w₁, w₂` are
face-monotone weight functions on a finite precomplex `K` satisfying `|w₁ σ - w₂ σ| ≤ ε` for all
`σ ∈ K.faces` (with `0 ≤ ε`), then for every homological degree `k`,
$$d_{B,\infty}(\mathcal{D}_k(K, w_1), \mathcal{D}_k(K, w_2)) \le \varepsilon.$$ -/
theorem linftyBottleneckDist_persistenceDiagram_le {K : PreAbstractSimplicialComplex V}
    (hfin : K.faces.Finite) {w₁ w₂ : Finset V → ℝ}
    (hw₁ : K.IsFaceMonotone w₁) (hw₂ : K.IsFaceMonotone w₂)
    {ε : ℝ} (hε : 0 ≤ ε) (hdiff : ∀ σ ∈ K.faces, |w₁ σ - w₂ σ| ≤ ε) (k : ℕ) :
    linftyBottleneckDist
      (K.persistenceDiagram hw₁ hfin k) (K.persistenceDiagram hw₂ hfin k) ≤ ε := by
  -- Step 1: Partition `[0, 1]` at `0`, `1`, and all affine crossing roots in `[0, 1]`.
  classical
  let rawRoots : Finset ℝ :=
    (hfin.toFinset ×ˢ hfin.toFinset).image fun p ↦
      (w₁ p.1 - w₁ p.2) / ((w₁ p.1 - w₁ p.2) - (w₂ p.1 - w₂ p.2))
  let gridSet : Finset ℝ :=
    insert 0 (insert 1 (rawRoots.filter fun θ ↦ 0 ≤ θ ∧ θ ≤ 1))
  have h0_mem : (0 : ℝ) ∈ gridSet := Finset.mem_insert_self 0 _
  have h1_mem : (1 : ℝ) ∈ gridSet := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hgrid_card : 2 ≤ gridSet.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ gridSet := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0_mem
      · exact h1_mem
    have h12 : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair zero_ne_one
    linarith [Finset.card_le_card hsub]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, gridSet.card = N + 1 := ⟨gridSet.card - 1, by omega⟩
  let θ : Fin (N + 1) ↪o ℝ := gridSet.orderEmbOfFin hN
  have hθ_mem : ∀ j : Fin (N + 1), θ j ∈ gridSet := fun j ↦ gridSet.orderEmbOfFin_mem hN j
  have hθ_bounds : ∀ j : Fin (N + 1), 0 ≤ θ j ∧ θ j ≤ 1 := by
    intro j
    have hj := hθ_mem j
    simp only [gridSet, Finset.mem_insert, Finset.mem_filter] at hj
    rcases hj with h0 | h1 | ⟨_, h0, h1⟩
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨h0, h1⟩
  have hθ_zero : θ 0 = 0 := by
    apply le_antisymm _ (hθ_bounds 0).1
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (N + 1), θ j₀ = 0 := by
      have hm := h0_mem
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin gridSet hN] at hm
      exact hm
    rw [← hj₀]
    exact θ.monotone (Fin.zero_le j₀)
  have hθ_last : θ (Fin.last N) = 1 := by
    apply le_antisymm (hθ_bounds (Fin.last N)).2
    obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin (N + 1), θ j₁ = 1 := by
      have hm := h1_mem
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin gridSet hN] at hm
      exact hm
    rw [← hj₁]
    exact θ.monotone (Fin.le_last j₁)
  -- Step 2: Induct over subintervals `[θ j, θ (j + 1)]`, where no open crossing occurs.
  have hind : ∀ (m : ℕ) (hm : m ≤ N),
      linftyBottleneckDist
        (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
          (hθ_bounds 0).1 (hθ_bounds 0).2) hfin k)
        (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
          (hθ_bounds ⟨m, by omega⟩).1 (hθ_bounds ⟨m, by omega⟩).2) hfin k) ≤
        (θ ⟨m, by omega⟩ - θ 0) * ε := by
    intro m hm
    induction m with
    | zero =>
      change linftyBottleneckDist
        (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
          (hθ_bounds 0).1 (hθ_bounds 0).2) hfin k)
        (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
          (hθ_bounds 0).1 (hθ_bounds 0).2) hfin k) ≤ (θ 0 - θ 0) * ε
      rw [linftyBottleneckDist_self]
      simp
    | succ m ih =>
      let j_prev : Fin (N + 1) := ⟨m, by omega⟩
      let j_curr : Fin (N + 1) := ⟨m + 1, by omega⟩
      have hj_lt : j_prev < j_curr := Fin.lt_def.mpr (Nat.lt_succ_self m)
      have hstep := linftyBottleneckDist_interpWeight_step_le hfin hw₁ hw₂ hε hdiff k
        (hθ_bounds j_prev).1 (θ.monotone hj_lt.le) (hθ_bounds j_curr).2
        (fun σ hσ τ hτ t ht1 ht2 heq ↦ by
          by_cases hslope : (w₁ σ - w₁ τ) - (w₂ σ - w₂ τ) = 0
          · have hlin_t : interpWeight w₁ w₂ t σ - interpWeight w₁ w₂ t τ =
                (w₁ σ - w₁ τ) - t * ((w₁ σ - w₁ τ) - (w₂ σ - w₂ τ)) := by
              simp only [interpWeight]; ring
            rw [hslope, mul_zero, sub_zero] at hlin_t
            have hconst : w₁ σ - w₁ τ = 0 := by linarith
            have hlin_prev : interpWeight w₁ w₂ (θ j_prev) σ - interpWeight w₁ w₂ (θ j_prev) τ =
                (w₁ σ - w₁ τ) - θ j_prev * ((w₁ σ - w₁ τ) - (w₂ σ - w₂ τ)) := by
              simp only [interpWeight]; ring
            rw [hslope, hconst] at hlin_prev
            linarith
          · exfalso
            have ht_eq : t = (w₁ σ - w₁ τ) / ((w₁ σ - w₁ τ) - (w₂ σ - w₂ τ)) := by
              have : interpWeight w₁ w₂ t σ - interpWeight w₁ w₂ t τ =
                  (w₁ σ - w₁ τ) - t * ((w₁ σ - w₁ τ) - (w₂ σ - w₂ τ)) := by
                simp only [interpWeight]; ring
              rw [eq_div_iff hslope]
              linarith
            have ht_mem : t ∈ gridSet := by
              simp only [gridSet, Finset.mem_insert, Finset.mem_filter, rawRoots,
                Finset.mem_image, Finset.mem_product, Set.Finite.mem_toFinset]
              right; right
              refine ⟨⟨⟨σ, τ⟩, ⟨hσ, hτ⟩, ht_eq.symm⟩, ?_, ?_⟩
              · linarith [(hθ_bounds j_prev).1]
              · linarith [(hθ_bounds j_curr).2]
            rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin gridSet hN] at ht_mem
            rcases ht_mem with ⟨j_mid, rfl⟩
            have h1 : j_prev < j_mid := (θ.lt_iff_lt).mp ht1
            have h2 : j_mid < j_curr := (θ.lt_iff_lt).mp ht2
            have h1' : m < j_mid.1 := h1
            have h2' : j_mid.1 < m + 1 := h2
            omega)
      have ih' := ih (Nat.le_of_succ_le hm)
      calc linftyBottleneckDist
            (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
              (hθ_bounds 0).1 (hθ_bounds 0).2) hfin k)
            (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
              (hθ_bounds j_curr).1 (hθ_bounds j_curr).2) hfin k)
          ≤ linftyBottleneckDist
              (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
                (hθ_bounds 0).1 (hθ_bounds 0).2) hfin k)
              (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
                (hθ_bounds j_prev).1 (hθ_bounds j_prev).2) hfin k) +
            linftyBottleneckDist
              (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
                (hθ_bounds j_prev).1 (hθ_bounds j_prev).2) hfin k)
              (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
                (hθ_bounds j_curr).1 (hθ_bounds j_curr).2) hfin k) :=
            linftyBottleneckDist_triangle _ _ _
        _ ≤ (θ j_prev - θ 0) * ε + (θ j_curr - θ j_prev) * ε := add_le_add ih' hstep
        _ = (θ j_curr - θ 0) * ε := by ring
  -- Step 3: Identify the endpoint weights at `θ 0 = 0` and `θ (Fin.last N) = 1` with `w₁` and `w₂`.
  have htotal := hind N le_rfl
  have hlast_idx : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
  have hrhs_eq : (θ (Fin.last N) - θ 0) * ε = ε := by
    rw [hθ_zero, hθ_last, sub_zero, one_mul]
  rw [hlast_idx, hrhs_eq] at htotal
  have hw0 : interpWeight w₁ w₂ (θ 0) = w₁ := by
    ext σ; simp [interpWeight, hθ_zero]
  have hw1_eq : interpWeight w₁ w₂ (θ (Fin.last N)) = w₂ := by
    ext σ; simp [interpWeight, hθ_last]
  have hcongr : ∀ {w w' : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hw' : K.IsFaceMonotone w'),
      w = w' → linftyBottleneckDist (K.persistenceDiagram hw hfin k)
        (K.persistenceDiagram hw' hfin k) = 0 := by
    rintro w _ hw hw' rfl
    exact linftyBottleneckDist_self _
  have hcongr0 := hcongr hw₁
    (isFaceMonotone_interpWeight hw₁ hw₂ (hθ_bounds 0).1 (hθ_bounds 0).2) hw0.symm
  have hcongr1 := hcongr
    (isFaceMonotone_interpWeight hw₁ hw₂ (hθ_bounds (Fin.last N)).1 (hθ_bounds (Fin.last N)).2)
    hw₂ hw1_eq
  calc linftyBottleneckDist (K.persistenceDiagram hw₁ hfin k) (K.persistenceDiagram hw₂ hfin k)
      ≤ linftyBottleneckDist (K.persistenceDiagram hw₁ hfin k)
          (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
            (hθ_bounds 0).1 (hθ_bounds 0).2) hfin k) +
        linftyBottleneckDist
          (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
            (hθ_bounds 0).1 (hθ_bounds 0).2) hfin k)
          (K.persistenceDiagram hw₂ hfin k) := linftyBottleneckDist_triangle _ _ _
    _ ≤ linftyBottleneckDist (K.persistenceDiagram hw₁ hfin k)
          (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
            (hθ_bounds 0).1 (hθ_bounds 0).2) hfin k) +
        (linftyBottleneckDist
          (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
            (hθ_bounds 0).1 (hθ_bounds 0).2) hfin k)
          (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
            (hθ_bounds (Fin.last N)).1 (hθ_bounds (Fin.last N)).2) hfin k) +
         linftyBottleneckDist
          (K.persistenceDiagram (isFaceMonotone_interpWeight hw₁ hw₂
            (hθ_bounds (Fin.last N)).1 (hθ_bounds (Fin.last N)).2) hfin k)
          (K.persistenceDiagram hw₂ hfin k)) :=
        add_le_add_right (linftyBottleneckDist_triangle _ _ _) _
    _ ≤ ε := by linarith

/-- **Total Bottleneck Stability Theorem** across all homological degrees of `K`: if `w₁, w₂` are
face-monotone weight functions on a finite precomplex `K` satisfying `|w₁ σ - w₂ σ| ≤ ε` for all
`σ ∈ K.faces` (with `0 ≤ ε`), then
$$d_{B,\infty}(\mathcal{D}(K, w_1), \mathcal{D}(K, w_2)) \le \varepsilon.$$ -/
theorem linftyBottleneckDist_totalPersistenceDiagram_le {K : PreAbstractSimplicialComplex V}
    (hfin : K.faces.Finite) {w₁ w₂ : Finset V → ℝ}
    (hw₁ : K.IsFaceMonotone w₁) (hw₂ : K.IsFaceMonotone w₂)
    {ε : ℝ} (hε : 0 ≤ ε) (hdiff : ∀ σ ∈ K.faces, |w₁ σ - w₂ σ| ≤ ε) :
    linftyBottleneckDist
      (K.totalPersistenceDiagram hw₁ hfin) (K.totalPersistenceDiagram hw₂ hfin) ≤ ε := by
  -- Step 1: Obtain a degreewise `PEquiv` matching of cost at most `ε` for each `deg < maxFaceCard`.
  rw [linftyBottleneckDist_le_iff, isDiagBottleneckMatched_iff]
  have hdeg : ∀ deg : Fin (maxFaceCard K hfin),
      ∃ m : DiagramIndex K hw₁ hfin deg.1 ≃. DiagramIndex K hw₂ hfin deg.1,
        linftyMatchingCost (K.persistenceDiagram hw₁ hfin deg.1)
          (K.persistenceDiagram hw₂ hfin deg.1) m ≤ ε := by
    intro deg
    rw [← linftyBottleneckDist_le_iff_exists]
    exact K.linftyBottleneckDist_persistenceDiagram_le hfin hw₁ hw₂ hε hdiff deg.1
  classical
  choose m hm using hdeg
  -- Step 2: Assemble the disjoint-union `PEquiv` across degrees and verify the matching bounds.
  let M : (Σ deg : Fin (maxFaceCard K hfin), DiagramIndex K hw₁ hfin deg.1) ≃.
      (Σ deg : Fin (maxFaceCard K hfin), DiagramIndex K hw₂ hfin deg.1) :=
    { toFun := fun x ↦ (m x.1 x.2).map fun y ↦ ⟨x.1, y⟩
      invFun := fun y ↦ ((m y.1).symm y.2).map fun x ↦ ⟨y.1, x⟩
      inv := fun x y ↦ by
        rcases x with ⟨d₁, i⟩
        rcases y with ⟨d₂, j⟩
        dsimp only
        cases h : m d₁ i <;> cases h' : (m d₂).symm j
        · simp
        · simp only [Option.map_none, Option.map_some, Option.some.injEq, Sigma.mk.injEq,
            reduceCtorEq]
          rw [iff_false]
          rintro ⟨hd, hi⟩
          subst d₂
          cases eq_of_heq hi
          have h1 := ((m d₁).eq_some_iff).mp h'
          rw [h] at h1
          cases h1
        · simp only [Option.map_none, Option.map_some, Option.some.injEq, Sigma.mk.injEq,
            reduceCtorEq]
          rw [false_iff]
          rintro ⟨hd, hj⟩
          subst d₂
          cases eq_of_heq hj
          have h1 := ((m d₁).eq_some_iff).mpr h
          rw [h'] at h1
          cases h1
        · simp only [Option.map_some, Option.some.injEq, Sigma.mk.injEq]
          constructor
          · rintro ⟨hd, hj⟩
            subst d₂
            cases eq_of_heq hj
            have h1 := ((m d₁).eq_some_iff).mpr h
            exact ⟨rfl, heq_of_eq ((m d₁).symm.inj h1 h')⟩
          · rintro ⟨hd, hi⟩
            subst d₂
            cases eq_of_heq hi
            have h1 := ((m d₁).eq_some_iff).mp h'
            exact ⟨rfl, heq_of_eq ((m d₁).inj h1 h)⟩ }
  refine ⟨hε, M, ?_, ?_, ?_⟩
  · rintro ⟨d₁, i⟩ ⟨d₂, j⟩ hij
    dsimp only [M, PEquiv.coe_mk] at hij
    cases h : m d₁ i with
    | none => rw [h] at hij; cases hij
    | some j' =>
      rw [h] at hij
      simp only [Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hij
      rcases hij with ⟨rfl, rfl⟩
      rcases (linftyMatchingCost_le_iff _ _ (m d₁) ε).mp (hm d₁) with ⟨_, hL, _⟩
      have h0 := hL i
      rw [linftyMatchingLeftCost_of_eq_some _ _ _ h] at h0
      simp only [totalPersistenceDiagram_apply]
      exact h0
  · rintro ⟨d₁, i⟩ hi
    dsimp only [M, PEquiv.coe_mk] at hi
    cases h : m d₁ i with
    | none =>
      rcases (linftyMatchingCost_le_iff _ _ (m d₁) ε).mp (hm d₁) with ⟨_, hL, _⟩
      have h0 := hL i
      rw [linftyMatchingLeftCost_of_eq_none _ _ _ h] at h0
      simp only [totalPersistenceDiagram_apply]
      exact h0
    | some j' => rw [h] at hi; cases hi
  · rintro ⟨d₂, j⟩ hj
    change Option.map
      (fun x ↦ (⟨d₂, x⟩ : Σ deg : Fin (maxFaceCard K hfin), DiagramIndex K hw₁ hfin deg.1))
      ((m d₂).symm j) = none at hj
    cases h : (m d₂).symm j with
    | none =>
      rcases (linftyMatchingCost_le_iff _ _ (m d₂) ε).mp (hm d₂) with ⟨_, _, hR⟩
      have h0 := hR j
      rw [linftyMatchingRightCost_of_symm_eq_none _ _ _ h] at h0
      simp only [totalPersistenceDiagram_apply]
      exact h0
    | some i' => rw [h] at hj; cases hj

end BottleneckStability

end PreAbstractSimplicialComplex

end
